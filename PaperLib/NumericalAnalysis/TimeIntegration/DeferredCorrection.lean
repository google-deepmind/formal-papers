module

public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun

import Mathlib.Topology.Algebra.Polynomial

/-!
# Non-Autonomous Runge–Kutta Methods, Abstract Deferred Correction, and Dahlquist Stability

Non-autonomous Runge–Kutta stage equations and Butcher simplifying assumptions $B(p)$ / $C(q)$,
abstract Banach-space deferred correction (DeC) contraction and accuracy-order theory, and
Dahlquist boundedness / non-$A$-stability for nonconstant polynomial amplification factors
including truncated exponential Taylor polynomials.

## Main declarations

- `ButcherTableau.stageMapNonauto`, `ButcherTableau.stageOutNonauto`,
  `ButcherTableau.IsStageSolutionNonauto`, `ButcherTableau.explicitStagesNonauto`,
  `ButcherTableau.explicitStepNonauto`, `ButcherTableau.stageMapNonauto_const`,
  `ButcherTableau.stageOutNonauto_const`, `ButcherTableau.explicitStagesNonauto_const`,
  `ButcherTableau.explicitStepNonauto_const`,
  `ButcherTableau.isStageSolutionNonauto_explicitStagesNonauto`,
  `ButcherTableau.eq_explicitStagesNonauto_of_isStageSolutionNonauto`,
  `ButcherTableau.existsUnique_isStageSolutionNonauto_of_isExplicit`,
  `ButcherTableau.contractingWith_stageMapNonauto`,
  `ButcherTableau.existsUnique_isStageSolutionNonauto`.
- `ButcherTableau.HasQuadratureOrder`, `ButcherTableau.HasStageOrder`,
  `ButcherTableau.HasQuadratureOrder.mono`, `ButcherTableau.HasQuadratureOrder.isOrderOne`,
  `ButcherTableau.HasQuadratureOrder.isOrderTwo`,
  `ButcherTableau.HasQuadratureOrder.isOrderThree`, `ButcherTableau.HasStageOrder.mono`,
  `ButcherTableau.HasStageOrder.isNodeConsistent`,
  `ButcherTableau.isOrderThree_of_hasStageOrder_two`,
  `forwardEulerTableau_hasQuadratureOrder_one`, `not_forwardEulerTableau_hasQuadratureOrder_two`,
  `forwardEulerTableau_hasStageOrder`, `implicitMidpointTableau_hasQuadratureOrder_two`,
  `not_implicitMidpointTableau_hasQuadratureOrder_three`,
  `implicitMidpointTableau_hasStageOrder_one`, `not_implicitMidpointTableau_hasStageOrder_two`,
  `heunTableau_hasQuadratureOrder_two`, `not_heunTableau_hasQuadratureOrder_three`,
  `heunTableau_hasStageOrder_one`, `not_heunTableau_hasStageOrder_two`.
- `DeferredCorrection.IsIteration`, `DeferredCorrection.isIteration_const_of_eq_zero`,
  `DeferredCorrection.resolvedStep`, `DeferredCorrection.resolvedIter`,
  `DeferredCorrection.isIteration_resolvedIter`, `DeferredCorrection.IsIteration.eq_resolvedIter`,
  `DeferredCorrection.IsIteration.eq_of_injective`, `DeferredCorrection.norm_step_sub_le`,
  `DeferredCorrection.norm_iter_sub_le`, `DeferredCorrection.tendsto_of_lt_one`,
  `DeferredCorrection.unique_zero`, `DeferredCorrection.contractingWith_resolvedStep`,
  `DeferredCorrection.existsUnique_zero`, `DeferredCorrection.norm_iter_sub_exact_min_le`,
  `DeferredCorrection.norm_iter_sub_exact_succ_min_le`, `DeferredCorrection.norm_iter_sub_le_pow`,
  `DeferredCorrection.exists_isIteration_and_not`.
- `Dahlquist.expTaylorPolynomial`, `Dahlquist.expTaylorPoly`,
  `Dahlquist.expTaylorPoly_eq_eval`, `Dahlquist.natDegree_expTaylorPolynomial`,
  `Dahlquist.leadingCoeff_expTaylorPolynomial`, `Dahlquist.stabilityRegion`,
  `Dahlquist.IsAStableAmplification`, `ButcherTableau.IsAStable.isAStableAmplification`,
  `Dahlquist.isBounded_stabilityRegion_poly`, `Dahlquist.not_isAStableAmplification_poly`,
  `Dahlquist.isBounded_stabilityRegion_expTaylorPoly`,
  `Dahlquist.not_isAStableAmplification_expTaylorPoly`,
  `Dahlquist.isAStableAmplification_expTaylorPoly_zero`.
-/

@[expose] public section

open scoped Topology

/-! ### Non-Autonomous Runge–Kutta Stage Equations and Contraction Solvability -/

namespace ButcherTableau

section NonautoStages
variable {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
/-- Non-autonomous Runge–Kutta stage fixed-point map
`Y ↦ (i ↦ y₀ + h • ∑ j, a_{ij} • f (t₀ + h * c_j) (Y j))` over any real module `E`. -/
def stageMapNonauto (T : ButcherTableau s) (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) (Y : Fin s → E)
    (i : Fin s) : E :=
  y₀ + h • ∑ j : Fin s, T.matrix i j • f (t₀ + h * T.nodes j) (Y j)

lemma stageMapNonauto_def (T : ButcherTableau s) (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E)
    (Y : Fin s → E) :
    T.stageMapNonauto f t₀ h y₀ Y =
      fun i ↦ y₀ + h • ∑ j : Fin s, T.matrix i j • f (t₀ + h * T.nodes j) (Y j) := rfl

@[simp, grind =] lemma stageMapNonauto_apply (T : ButcherTableau s) (f : ℝ → E → E) (t₀ h : ℝ)
    (y₀ : E) (Y : Fin s → E) (i : Fin s) :
    T.stageMapNonauto f t₀ h y₀ Y i =
      y₀ + h • ∑ j : Fin s, T.matrix i j • f (t₀ + h * T.nodes j) (Y j) := rfl

/-- For a time-independent vector field `fun _ ↦ f`, `stageMapNonauto` reduces to `stageMap`. -/
theorem stageMapNonauto_const (T : ButcherTableau s) (f : E → E) (t₀ h : ℝ) (y₀ : E)
    (Y : Fin s → E) : T.stageMapNonauto (fun _ ↦ f) t₀ h y₀ Y = T.stageMap f h y₀ Y := rfl

/-- Non-autonomous Runge–Kutta stage readout map
`y₀ + h • ∑ i, b_i • f (t₀ + h * c_i) (Y i)` over any real module `E`. -/
def stageOutNonauto (T : ButcherTableau s) (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E)
    (Y : Fin s → E) : E :=
  y₀ + h • ∑ i : Fin s, T.weights i • f (t₀ + h * T.nodes i) (Y i)

lemma stageOutNonauto_def (T : ButcherTableau s) (f : ℝ → E → E) (t₀ h : ℝ) :
    T.stageOutNonauto f t₀ h =
      fun y₀ Y ↦ y₀ + h • ∑ i : Fin s, T.weights i • f (t₀ + h * T.nodes i) (Y i) := rfl

@[simp, grind =] lemma stageOutNonauto_apply (T : ButcherTableau s) (f : ℝ → E → E) (t₀ h : ℝ)
    (y₀ : E) (Y : Fin s → E) :
    T.stageOutNonauto f t₀ h y₀ Y =
      y₀ + h • ∑ i : Fin s, T.weights i • f (t₀ + h * T.nodes i) (Y i) := rfl

/-- For a time-independent vector field `fun _ ↦ f`, `stageOutNonauto` reduces to `stageOut`. -/
theorem stageOutNonauto_const (T : ButcherTableau s) (f : E → E) (t₀ h : ℝ) (y₀ : E)
    (Y : Fin s → E) : T.stageOutNonauto (fun _ ↦ f) t₀ h y₀ Y = T.stageOut f h y₀ Y := rfl

/-- A tuple `Y : Fin s → E` is a non-autonomous Runge–Kutta stage solution at `(t₀, h, y₀)` if
`T.stageMapNonauto f t₀ h y₀ Y = Y`. -/
def IsStageSolutionNonauto (T : ButcherTableau s) (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E)
    (Y : Fin s → E) : Prop :=
  T.stageMapNonauto f t₀ h y₀ Y = Y

lemma isStageSolutionNonauto_def (T : ButcherTableau s) (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E)
    (Y : Fin s → E) :
    T.IsStageSolutionNonauto f t₀ h y₀ Y = (T.stageMapNonauto f t₀ h y₀ Y = Y) := rfl

@[simp, grind =] lemma isStageSolutionNonauto_iff {T : ButcherTableau s} {f : ℝ → E → E}
    {t₀ h : ℝ} {y₀ : E} {Y : Fin s → E} :
    T.IsStageSolutionNonauto f t₀ h y₀ Y ↔ T.stageMapNonauto f t₀ h y₀ Y = Y := Iff.rfl

/-- Componentwise characterization of a non-autonomous Runge–Kutta stage solution. -/
theorem isStageSolutionNonauto_iff_forall {T : ButcherTableau s} {f : ℝ → E → E} {t₀ h : ℝ}
    {y₀ : E} {Y : Fin s → E} :
    T.IsStageSolutionNonauto f t₀ h y₀ Y ↔
      ∀ i : Fin s, y₀ + h • ∑ j : Fin s, T.matrix i j • f (t₀ + h * T.nodes j) (Y j) = Y i :=
  funext_iff

/-- For a time-independent vector field `fun _ ↦ f`, `IsStageSolutionNonauto` coincides with
`IsStageSolution`. -/
theorem isStageSolutionNonauto_const {T : ButcherTableau s} {f : E → E} {t₀ h : ℝ} {y₀ : E}
    {Y : Fin s → E} :
    T.IsStageSolutionNonauto (fun _ ↦ f) t₀ h y₀ Y ↔ T.IsStageSolution f h y₀ Y := Iff.rfl

/-- Recursive stage vector of a non-autonomous explicit Runge–Kutta tableau `T` over any real
module `E`, evaluated purely from strict lower-triangular entries `j.1 < i.1`. -/
def explicitStagesNonauto (T : ButcherTableau s) (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) :
    Fin s → E
  | i =>
    y₀ + h • ∑ j : Fin s,
      if _ : j.val < i.val then
        T.matrix i j • f (t₀ + h * T.nodes j) (T.explicitStagesNonauto f t₀ h y₀ j)
      else 0
termination_by i => i.val

lemma explicitStagesNonauto_def (T : ButcherTableau s) (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) :
    T.explicitStagesNonauto f t₀ h y₀ = fun i ↦
      y₀ + h • ∑ j : Fin s,
        if j.val < i.val then
          T.matrix i j • f (t₀ + h * T.nodes j) (T.explicitStagesNonauto f t₀ h y₀ j)
        else 0 := by
  ext i; conv_lhs => rw [explicitStagesNonauto]
  rfl

@[grind =] lemma explicitStagesNonauto_apply (T : ButcherTableau s) (f : ℝ → E → E) (t₀ h : ℝ)
    (y₀ : E) (i : Fin s) :
    T.explicitStagesNonauto f t₀ h y₀ i =
      y₀ + h • ∑ j : Fin s,
        if j.val < i.val then
          T.matrix i j • f (t₀ + h * T.nodes j) (T.explicitStagesNonauto f t₀ h y₀ j)
        else 0 :=
  congrFun (T.explicitStagesNonauto_def f t₀ h y₀) i

@[simp, grind =] lemma explicitStagesNonauto_zero [NeZero s] (T : ButcherTableau s) (f : ℝ → E → E)
    (t₀ h : ℝ) (y₀ : E) : T.explicitStagesNonauto f t₀ h y₀ 0 = y₀ := by
  rw [explicitStagesNonauto_apply]; simp

@[simp, grind =] lemma explicitStagesNonauto_zero_step (T : ButcherTableau s) (f : ℝ → E → E)
    (t₀ : ℝ) (y₀ : E) (i : Fin s) : T.explicitStagesNonauto f t₀ 0 y₀ i = y₀ := by
  rw [explicitStagesNonauto_apply]; simp

/-- For a time-independent vector field `fun _ ↦ f`, `explicitStagesNonauto` reduces to
`explicitStages`. -/
theorem explicitStagesNonauto_const (T : ButcherTableau s) (f : E → E) (t₀ h : ℝ) (y₀ : E) :
    T.explicitStagesNonauto (fun _ ↦ f) t₀ h y₀ = T.explicitStages f h y₀ := by
  ext i
  suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.val = k →
      T.explicitStagesNonauto (fun _ ↦ f) t₀ h y₀ m = T.explicitStages f h y₀ m from
    hrec i.val i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm
    rw [explicitStagesNonauto_apply, explicitStages_apply]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.val < m.val
    · simp [hj, ih j.val (hm ▸ hj) j rfl]
    · simp [hj]

/-- For an explicit Butcher tableau `T`, `T.explicitStagesNonauto f t₀ h y₀` solves the
non-autonomous stage equation `T.IsStageSolutionNonauto f t₀ h y₀` over any real module `E`. -/
theorem isStageSolutionNonauto_explicitStagesNonauto {T : ButcherTableau s} (hT : T.IsExplicit)
    (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) :
    T.IsStageSolutionNonauto f t₀ h y₀ (T.explicitStagesNonauto f t₀ h y₀) := by
  rw [isStageSolutionNonauto_iff_forall]
  intro i
  conv_rhs => rw [explicitStagesNonauto_apply]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j.val < i.val
  · simp [hj]
  · have hij : i ≤ j := Fin.le_def.mpr (Nat.le_of_not_lt hj)
    simp [hj, (isExplicit_iff.mp hT) i j hij]

/-- Uniqueness of non-autonomous stage solutions for any explicit Butcher tableau over an arbitrary
real module `E`. -/
theorem eq_explicitStagesNonauto_of_isStageSolutionNonauto {T : ButcherTableau s}
    (hT : T.IsExplicit) {f : ℝ → E → E} {t₀ h : ℝ} {y₀ : E} {Y : Fin s → E}
    (hY : T.IsStageSolutionNonauto f t₀ h y₀ Y) :
    Y = T.explicitStagesNonauto f t₀ h y₀ := by
  ext i
  suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.val = k → Y m = T.explicitStagesNonauto f t₀ h y₀ m from
    hrec i.val i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm
    rw [(isStageSolutionNonauto_iff_forall.mp hY m).symm, explicitStagesNonauto_apply]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.val < m.val
    · simp [hj, ih j.val (hm ▸ hj) j rfl]
    · have hij : m ≤ j := Fin.le_def.mpr (Nat.le_of_not_lt hj)
      simp [hj, (isExplicit_iff.mp hT) m j hij]

/-- Existence and uniqueness (`∃!`) of non-autonomous stage solutions for any explicit Butcher
tableau over an arbitrary real module `E`. -/
theorem existsUnique_isStageSolutionNonauto_of_isExplicit {T : ButcherTableau s}
    (hT : T.IsExplicit) (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) :
    ∃! Y : Fin s → E, T.IsStageSolutionNonauto f t₀ h y₀ Y :=
  ⟨T.explicitStagesNonauto f t₀ h y₀,
    T.isStageSolutionNonauto_explicitStagesNonauto hT f t₀ h y₀,
    fun _ hY ↦ T.eq_explicitStagesNonauto_of_isStageSolutionNonauto hT hY⟩

/-- The non-autonomous explicit Runge–Kutta one-step map
`T.stageOutNonauto f t₀ h y₀ (T.explicitStagesNonauto f t₀ h y₀)`. -/
def explicitStepNonauto (T : ButcherTableau s) (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) : E :=
  T.stageOutNonauto f t₀ h y₀ (T.explicitStagesNonauto f t₀ h y₀)

lemma explicitStepNonauto_def (T : ButcherTableau s) (f : ℝ → E → E) (t₀ h : ℝ) :
    T.explicitStepNonauto f t₀ h =
      fun y₀ ↦ T.stageOutNonauto f t₀ h y₀ (T.explicitStagesNonauto f t₀ h y₀) := rfl

lemma explicitStepNonauto_apply (T : ButcherTableau s) (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) :
    T.explicitStepNonauto f t₀ h y₀ =
      T.stageOutNonauto f t₀ h y₀ (T.explicitStagesNonauto f t₀ h y₀) := rfl

/-- Expanded weighted sum formula for `ButcherTableau.explicitStepNonauto`. -/
theorem explicitStepNonauto_eq_add_smul (T : ButcherTableau s) (f : ℝ → E → E) (t₀ h : ℝ)
    (y₀ : E) :
    T.explicitStepNonauto f t₀ h y₀ =
      y₀ + h • ∑ i : Fin s,
        T.weights i • f (t₀ + h * T.nodes i) (T.explicitStagesNonauto f t₀ h y₀ i) :=
  T.stageOutNonauto_apply f t₀ h y₀ (T.explicitStagesNonauto f t₀ h y₀)

@[simp, grind =] lemma explicitStepNonauto_zero_step (T : ButcherTableau s) (f : ℝ → E → E)
    (t₀ : ℝ) (y₀ : E) : T.explicitStepNonauto f t₀ 0 y₀ = y₀ := by
  rw [explicitStepNonauto_eq_add_smul, zero_smul, add_zero]

/-- For a time-independent vector field `fun _ ↦ f`, `explicitStepNonauto` reduces to
`explicitStep`. -/
theorem explicitStepNonauto_const (T : ButcherTableau s) (f : E → E) (t₀ h : ℝ) (y₀ : E) :
    T.explicitStepNonauto (fun _ ↦ f) t₀ h y₀ = T.explicitStep f h y₀ := by
  rw [explicitStepNonauto_apply, explicitStep_apply, stageOutNonauto_const,
    explicitStagesNonauto_const]
end NonautoStages

section NonautoContraction
variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma norm_stageMapNonauto_sub_le (T : ButcherTableau s) {f : ℝ → E → E} {L θ t₀ h : ℝ}
    (hf : ∀ j : Fin s, ∀ u v : E,
      ‖f (t₀ + h * T.nodes j) u - f (t₀ + h * T.nodes j) v‖ ≤ L * ‖u - v‖)
    (hL : 0 ≤ L) (hh : |h| * T.rowSumNorm * L ≤ θ) (y₀ : E) (Y Z : Fin s → E) (i : Fin s) :
    ‖T.stageMapNonauto f t₀ h y₀ Y i - T.stageMapNonauto f t₀ h y₀ Z i‖ ≤ θ * ‖Y - Z‖ := by
  have hdiff : T.stageMapNonauto f t₀ h y₀ Y i - T.stageMapNonauto f t₀ h y₀ Z i =
      h • ∑ j : Fin s, T.matrix i j •
        (f (t₀ + h * T.nodes j) (Y j) - f (t₀ + h * T.nodes j) (Z j)) := by
    rw [stageMapNonauto_apply, stageMapNonauto_apply, add_sub_add_left_eq_sub, ← smul_sub,
      ← Finset.sum_sub_distrib]
    simp_rw [← smul_sub]
  rw [hdiff, norm_smul, Real.norm_eq_abs]
  calc
    |h| * ‖∑ j : Fin s, T.matrix i j •
        (f (t₀ + h * T.nodes j) (Y j) - f (t₀ + h * T.nodes j) (Z j))‖
        ≤ |h| * ∑ j : Fin s, ‖T.matrix i j •
            (f (t₀ + h * T.nodes j) (Y j) - f (t₀ + h * T.nodes j) (Z j))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg h)
    _ = |h| * ∑ j : Fin s,
          |T.matrix i j| * ‖f (t₀ + h * T.nodes j) (Y j) - f (t₀ + h * T.nodes j) (Z j)‖ := by
          simp [norm_smul]
    _ ≤ |h| * ∑ j : Fin s, |T.matrix i j| * (L * ‖Y - Z‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            ((hf j (Y j) (Z j)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (Y - Z) j) hL))
            (abs_nonneg _)) (abs_nonneg h)
    _ = |h| * (∑ j : Fin s, |T.matrix i j|) * L * ‖Y - Z‖ := by rw [← Finset.sum_mul]; ring
    _ ≤ |h| * T.rowSumNorm * L * ‖Y - Z‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (T.sum_abs_matrix_le_rowSumNorm i) (abs_nonneg h)) hL)
          (norm_nonneg _)
    _ ≤ θ * ‖Y - Z‖ := mul_le_mul_of_nonneg_right hh (norm_nonneg _)

/-- Under stage-time `L`-Lipschitz continuity of `f` (`0 ≤ L`), `θ ∈ [0, 1)`, and
`|h| * T.rowSumNorm * L ≤ θ`, `T.stageMapNonauto f t₀ h y₀` is a `θ`-contraction on `Fin s → E`
equipped with the supremum norm. -/
theorem contractingWith_stageMapNonauto (T : ButcherTableau s) {f : ℝ → E → E} {L θ t₀ h : ℝ}
    (hf : ∀ j : Fin s, ∀ u v : E,
      ‖f (t₀ + h * T.nodes j) u - f (t₀ + h * T.nodes j) v‖ ≤ L * ‖u - v‖)
    (hL : 0 ≤ L) (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hh : |h| * T.rowSumNorm * L ≤ θ) (y₀ : E) :
    ContractingWith ⟨θ, hθ.1⟩ (T.stageMapNonauto f t₀ h y₀) := by
  refine ⟨by exact_mod_cast hθ.2, LipschitzWith.of_dist_le_mul fun Y Z ↦ ?_⟩
  change dist (T.stageMapNonauto f t₀ h y₀ Y) (T.stageMapNonauto f t₀ h y₀ Z) ≤ θ * dist Y Z
  rw [dist_eq_norm, dist_eq_norm]
  exact (pi_norm_le_iff_of_nonneg (mul_nonneg hθ.1 (norm_nonneg _))).2 fun i ↦
    T.norm_stageMapNonauto_sub_le hf hL hh y₀ Y Z i

/-- Existence and uniqueness (`∃!`) of non-autonomous Runge–Kutta stage solutions on a Banach
space `E` under the contraction bound `|h| * T.rowSumNorm * L ≤ θ < 1`. -/
theorem existsUnique_isStageSolutionNonauto [CompleteSpace E] (T : ButcherTableau s)
    {f : ℝ → E → E} {L θ t₀ h : ℝ}
    (hf : ∀ j : Fin s, ∀ u v : E,
      ‖f (t₀ + h * T.nodes j) u - f (t₀ + h * T.nodes j) v‖ ≤ L * ‖u - v‖)
    (hL : 0 ≤ L) (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hh : |h| * T.rowSumNorm * L ≤ θ) (y₀ : E) :
    ∃! Y : Fin s → E, T.IsStageSolutionNonauto f t₀ h y₀ Y :=
  let hc := T.contractingWith_stageMapNonauto hf hL hθ hh y₀
  ⟨hc.fixedPoint (T.stageMapNonauto f t₀ h y₀), hc.fixedPoint_isFixedPt,
    fun _ hY ↦ hc.fixedPoint_unique hY⟩
end NonautoContraction

/-! ### Butcher Simplifying Assumptions $B(p)$ and $C(q)$ -/

section SimplifyingAssumptions
variable {s : ℕ}
/-- Butcher simplifying assumption $B(p)$ (quadrature order $p$):
`∑ i, b_i * c_i ^ (k - 1) = k⁻¹` for all `1 ≤ k ≤ p`. -/
def HasQuadratureOrder (T : ButcherTableau s) (p : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ p → (∑ i : Fin s, T.weights i * T.nodes i ^ (k - 1)) = (k : ℝ)⁻¹

lemma hasQuadratureOrder_def (T : ButcherTableau s) (p : ℕ) :
    T.HasQuadratureOrder p =
      ∀ k : ℕ, 1 ≤ k → k ≤ p → (∑ i : Fin s, T.weights i * T.nodes i ^ (k - 1)) = (k : ℝ)⁻¹ :=
  rfl

@[simp, grind =] lemma hasQuadratureOrder_iff {T : ButcherTableau s} {p : ℕ} :
    T.HasQuadratureOrder p ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ p → (∑ i : Fin s, T.weights i * T.nodes i ^ (k - 1)) = (k : ℝ)⁻¹ :=
  Iff.rfl

/-- Quadrature order $B(p)$ is downward-monotone in `p`. -/
theorem HasQuadratureOrder.mono {T : ButcherTableau s} {p q : ℕ} (h : T.HasQuadratureOrder p)
    (hqp : q ≤ p) : T.HasQuadratureOrder q :=
  fun k hk1 hkq ↦ h k hk1 (hkq.trans hqp)

/-- Quadrature order $B(p)$ with `1 ≤ p` implies the classical order-1 condition `IsOrderOne`. -/
theorem HasQuadratureOrder.isOrderOne {T : ButcherTableau s} {p : ℕ} (h : T.HasQuadratureOrder p)
    (hp : 1 ≤ p) : T.IsOrderOne := by
  simpa [isOrderOne_iff] using h 1 le_rfl hp

/-- Quadrature order $B(p)$ with `2 ≤ p` implies the classical order-2 conditions `IsOrderTwo`. -/
theorem HasQuadratureOrder.isOrderTwo {T : ButcherTableau s} {p : ℕ} (h : T.HasQuadratureOrder p)
    (hp : 2 ≤ p) : T.IsOrderTwo := by
  refine ⟨h.isOrderOne (by omega), ?_⟩
  simpa [one_div] using h 2 (by omega) hp

/-- Quadrature order $B(p)$ with `3 ≤ p` together with the cubic tall-tree condition
`∑ i, b_i * (∑ j, a_{ij} * c_j) = 1 / 6` implies the classical order-3 conditions
`IsOrderThree`. -/
theorem HasQuadratureOrder.isOrderThree {T : ButcherTableau s} {p : ℕ}
    (h : T.HasQuadratureOrder p) (hp : 3 ≤ p)
    (htree : (∑ i : Fin s, T.weights i * (∑ j : Fin s, T.matrix i j * T.nodes j)) = 1 / 6) :
    T.IsOrderThree := by
  refine ⟨h.isOrderTwo (by omega), ?_, ?_⟩
  · simpa [one_div] using h 3 (by omega) hp
  · simpa only [Finset.mul_sum, mul_assoc] using htree

/-- Butcher simplifying assumption $C(q)$ (stage order $q$):
`∑ j, a_{ij} * c_j ^ (k - 1) = c_i ^ k / k` for every stage `i : Fin s` and `1 ≤ k ≤ q`. -/
def HasStageOrder (T : ButcherTableau s) (q : ℕ) : Prop :=
  ∀ i : Fin s, ∀ k : ℕ, 1 ≤ k → k ≤ q →
    (∑ j : Fin s, T.matrix i j * T.nodes j ^ (k - 1)) = T.nodes i ^ k / k

lemma hasStageOrder_def (T : ButcherTableau s) (q : ℕ) :
    T.HasStageOrder q =
      ∀ i : Fin s, ∀ k : ℕ, 1 ≤ k → k ≤ q →
        (∑ j : Fin s, T.matrix i j * T.nodes j ^ (k - 1)) = T.nodes i ^ k / k := rfl

@[simp, grind =] lemma hasStageOrder_iff {T : ButcherTableau s} {q : ℕ} :
    T.HasStageOrder q ↔
      ∀ i : Fin s, ∀ k : ℕ, 1 ≤ k → k ≤ q →
        (∑ j : Fin s, T.matrix i j * T.nodes j ^ (k - 1)) = T.nodes i ^ k / k := Iff.rfl

/-- Stage order $C(q)$ is downward-monotone in `q`. -/
theorem HasStageOrder.mono {T : ButcherTableau s} {q r : ℕ} (h : T.HasStageOrder q)
    (hrq : r ≤ q) : T.HasStageOrder r :=
  fun i k hk1 hkr ↦ h i k hk1 (hkr.trans hrq)

/-- Stage order $C(q)$ with `1 ≤ q` implies node consistency `c_i = ∑ j, a_{ij}`. -/
theorem HasStageOrder.isNodeConsistent {T : ButcherTableau s} {q : ℕ} (h : T.HasStageOrder q)
    (hq : 1 ≤ q) : T.IsNodeConsistent := fun i ↦ by
  simpa using (h i 1 le_rfl hq).symm

/-- Butcher simplifying assumptions $B(3)$ and $C(2)$ together imply classical order 3
(`T.IsOrderThree`). -/
theorem isOrderThree_of_hasStageOrder_two {T : ButcherTableau s} (hB : T.HasQuadratureOrder 3)
    (hC : T.HasStageOrder 2) : T.IsOrderThree := by
  refine hB.isOrderThree le_rfl ?_
  have hB3 : (∑ i : Fin s, T.weights i * T.nodes i ^ 2) = 1 / 3 := by
    simpa [one_div] using hB 3 (by omega) le_rfl
  calc
    (∑ i : Fin s, T.weights i * (∑ j : Fin s, T.matrix i j * T.nodes j))
        = ∑ i : Fin s, T.weights i * (T.nodes i ^ 2 / 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hCi : (∑ j : Fin s, T.matrix i j * T.nodes j) = T.nodes i ^ 2 / 2 := by
            simpa using hC i 2 (by omega) le_rfl
          rw [hCi]
    _ = (1 / 2 : ℝ) * (∑ i : Fin s, T.weights i * T.nodes i ^ 2) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 1 / 6 := by rw [hB3]; norm_num
end SimplifyingAssumptions

end ButcherTableau

section ButcherSimplifyingWitnesses
/-- Forward Euler satisfies quadrature order $B(1)$. -/
theorem forwardEulerTableau_hasQuadratureOrder_one : forwardEulerTableau.HasQuadratureOrder 1 := by
  intro k hk1 hkp; have hk : k = 1 := by omega
  subst hk; simp

/-- Forward Euler violates quadrature order $B(2)$. -/
theorem not_forwardEulerTableau_hasQuadratureOrder_two :
    ¬ forwardEulerTableau.HasQuadratureOrder 2 := fun h ↦ by
  have h2 := h 2 (by omega) le_rfl; norm_num at h2

/-- Forward Euler satisfies stage order $C(q)$ for every `q : ℕ`. -/
theorem forwardEulerTableau_hasStageOrder (q : ℕ) : forwardEulerTableau.HasStageOrder q := by
  intro i k hk1 _; have hk0 : k ≠ 0 := by omega
  simp [zero_pow hk0]

/-- Implicit Midpoint satisfies quadrature order $B(2)$. -/
theorem implicitMidpointTableau_hasQuadratureOrder_two :
    implicitMidpointTableau.HasQuadratureOrder 2 := by
  intro k hk1 hkp; interval_cases k <;> norm_num

/-- Implicit Midpoint violates quadrature order $B(3)$. -/
theorem not_implicitMidpointTableau_hasQuadratureOrder_three :
    ¬ implicitMidpointTableau.HasQuadratureOrder 3 := fun h ↦ by
  have h3 := h 3 (by omega) le_rfl; norm_num at h3

/-- Implicit Midpoint satisfies stage order $C(1)$. -/
theorem implicitMidpointTableau_hasStageOrder_one : implicitMidpointTableau.HasStageOrder 1 := by
  intro i k hk1 hkq; have hk : k = 1 := by omega
  subst hk; simp

/-- Implicit Midpoint violates stage order $C(2)$. -/
theorem not_implicitMidpointTableau_hasStageOrder_two :
    ¬ implicitMidpointTableau.HasStageOrder 2 := fun h ↦ by
  have h2 := h 0 2 (by omega) le_rfl; norm_num at h2

/-- The 2-stage explicit Heun tableau satisfies quadrature order $B(2)$. -/
theorem heunTableau_hasQuadratureOrder_two : heunTableau.HasQuadratureOrder 2 := by
  intro k hk1 hkp; interval_cases k <;> norm_num [Fin.sum_univ_two]

/-- The 2-stage explicit Heun tableau violates quadrature order $B(3)$. -/
theorem not_heunTableau_hasQuadratureOrder_three : ¬ heunTableau.HasQuadratureOrder 3 := fun h ↦ by
  have h3 := h 3 (by omega) le_rfl; norm_num [Fin.sum_univ_two] at h3

/-- The 2-stage explicit Heun tableau satisfies stage order $C(1)$. -/
theorem heunTableau_hasStageOrder_one : heunTableau.HasStageOrder 1 := by
  intro i k hk1 hkq; have hk : k = 1 := by omega
  subst hk; fin_cases i <;> norm_num [Fin.sum_univ_two]

/-- The 2-stage explicit Heun tableau violates stage order $C(2)$. -/
theorem not_heunTableau_hasStageOrder_two : ¬ heunTableau.HasStageOrder 2 := fun h ↦ by
  have h2 := h 1 2 (by omega) le_rfl; norm_num [Fin.sum_univ_two] at h2
end ButcherSimplifyingWitnesses

/-! ### Abstract Deferred Correction (DeC) Contraction and Accuracy Theory -/

namespace DeferredCorrection

section Algebraic
variable {E : Type*} [AddCommGroup E]
/-- A sequence `c : ℕ → E` is a deferred correction (DeC) iteration for the operator pair
`(L₁, L₂)` if `L₁ (c (k + 1)) = L₁ (c k) - L₂ (c k)` for all `k : ℕ`. -/
def IsIteration (L₁ L₂ : E → E) (c : ℕ → E) : Prop :=
  ∀ k : ℕ, L₁ (c (k + 1)) = L₁ (c k) - L₂ (c k)

lemma isIteration_def (L₁ L₂ : E → E) (c : ℕ → E) :
    IsIteration L₁ L₂ c = ∀ k : ℕ, L₁ (c (k + 1)) = L₁ (c k) - L₂ (c k) := rfl

@[simp, grind =] lemma isIteration_iff {L₁ L₂ : E → E} {c : ℕ → E} :
    IsIteration L₁ L₂ c ↔ ∀ k : ℕ, L₁ (c (k + 1)) = L₁ (c k) - L₂ (c k) := Iff.rfl

/-- Any zero `cStar` of `L₂` generates a constant DeC iteration `fun _ ↦ cStar`. -/
theorem isIteration_const_of_eq_zero {L₁ L₂ : E → E} {cStar : E} (h : L₂ cStar = 0) :
    IsIteration L₁ L₂ (fun _ ↦ cStar) := fun _ ↦ by simp [h]

/-- Resolved one-step DeC update `x ↦ L₁Inv (L₁ x - L₂ x)` given a solver `L₁Inv` for `L₁`. -/
def resolvedStep (L₁Inv L₁ L₂ : E → E) (x : E) : E := L₁Inv (L₁ x - L₂ x)

lemma resolvedStep_def (L₁Inv L₁ L₂ : E → E) :
    resolvedStep L₁Inv L₁ L₂ = fun x ↦ L₁Inv (L₁ x - L₂ x) := rfl

@[simp, grind =] lemma resolvedStep_apply (L₁Inv L₁ L₂ : E → E) (x : E) :
    resolvedStep L₁Inv L₁ L₂ x = L₁Inv (L₁ x - L₂ x) := rfl

/-- Resolved DeC iterate sequence `k ↦ (resolvedStep L₁Inv L₁ L₂)^[k] c₀`. -/
def resolvedIter (L₁Inv L₁ L₂ : E → E) (c₀ : E) (k : ℕ) : E :=
  (resolvedStep L₁Inv L₁ L₂)^[k] c₀

lemma resolvedIter_def (L₁Inv L₁ L₂ : E → E) (c₀ : E) :
    resolvedIter L₁Inv L₁ L₂ c₀ = fun k ↦ (resolvedStep L₁Inv L₁ L₂)^[k] c₀ := rfl

@[simp, grind =] lemma resolvedIter_zero (L₁Inv L₁ L₂ : E → E) (c₀ : E) :
    resolvedIter L₁Inv L₁ L₂ c₀ 0 = c₀ := rfl

@[simp, grind =] lemma resolvedIter_succ (L₁Inv L₁ L₂ : E → E) (c₀ : E) (k : ℕ) :
    resolvedIter L₁Inv L₁ L₂ c₀ (k + 1) =
      resolvedStep L₁Inv L₁ L₂ (resolvedIter L₁Inv L₁ L₂ c₀ k) :=
  Function.iterate_succ_apply' _ k c₀

/-- Whenever `L₁Inv` is a right inverse of `L₁`, `resolvedIter L₁Inv L₁ L₂ c₀` is a DeC
iteration for `(L₁, L₂)`. -/
theorem isIteration_resolvedIter {L₁Inv L₁ L₂ : E → E} (hR : Function.RightInverse L₁Inv L₁)
    (c₀ : E) : IsIteration L₁ L₂ (resolvedIter L₁Inv L₁ L₂ c₀) := fun k ↦ by
  rw [resolvedIter_succ, resolvedStep_apply, hR]

/-- Whenever `L₁Inv` is a left inverse of `L₁`, every DeC iteration `c` coincides with
`resolvedIter L₁Inv L₁ L₂ (c 0)`. -/
theorem IsIteration.eq_resolvedIter {L₁Inv L₁ L₂ : E → E} {c : ℕ → E}
    (hL : Function.LeftInverse L₁Inv L₁) (hc : IsIteration L₁ L₂ c) :
    c = resolvedIter L₁Inv L₁ L₂ (c 0) := by
  ext k
  induction k with
  | zero => rfl
  | succ m ih => rw [resolvedIter_succ, resolvedStep_apply, ← ih, ← hc m, hL]

/-- When `L₁` is injective, two DeC iterations sharing the same initial iterate are equal. -/
theorem IsIteration.eq_of_injective {L₁ L₂ : E → E} {c d : ℕ → E} (hL₁ : Function.Injective L₁)
    (hc : IsIteration L₁ L₂ c) (hd : IsIteration L₁ L₂ d) (h0 : c 0 = d 0) : c = d := by
  ext k
  induction k with
  | zero => exact h0
  | succ m ih => exact hL₁ (by rw [hc m, hd m, ih])

/-- Positive and negative witnesses for `DeferredCorrection.IsIteration` on any nontrivial
additive commutative group `E`. -/
theorem exists_isIteration_and_not [Nontrivial E] :
    (∃ c : ℕ → E, IsIteration (id : E → E) id c) ∧
      (∃ c : ℕ → E, ¬ IsIteration (id : E → E) id c) := by
  refine ⟨⟨fun _ ↦ 0, isIteration_const_of_eq_zero rfl⟩, ?_⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  refine ⟨fun _ ↦ x, fun h ↦ ?_⟩
  have h0 := h 0
  simp only [id_eq, sub_self] at h0
  exact hx h0
end Algebraic

section Normed
variable {E : Type*} [NormedAddCommGroup E]
/-- One-step abstract DeC contraction bound: under coercivity `γ₁ * ‖u - v‖ ≤ ‖L₁ u - L₁ v‖`
(`0 < γ₁`) and defect Lipschitz bound `‖(L₁ u - L₂ u) - (L₁ v - L₂ v)‖ ≤ η * ‖u - v‖`, any DeC
iteration satisfies `‖c (k + 1) - cStar‖ ≤ (η / γ₁) * ‖c k - cStar‖` for `L₂ cStar = 0`. -/
theorem norm_step_sub_le {L₁ L₂ : E → E} {c : ℕ → E} {cStar : E} {γ₁ η : ℝ} (hγ₁ : 0 < γ₁)
    (hL₁ : ∀ u v : E, γ₁ * ‖u - v‖ ≤ ‖L₁ u - L₁ v‖)
    (hdiff : ∀ u v : E, ‖(L₁ u - L₂ u) - (L₁ v - L₂ v)‖ ≤ η * ‖u - v‖)
    (hstar : L₂ cStar = 0) (hc : IsIteration L₁ L₂ c) (k : ℕ) :
    ‖c (k + 1) - cStar‖ ≤ (η / γ₁) * ‖c k - cStar‖ := by
  have hmul : γ₁ * ‖c (k + 1) - cStar‖ ≤ η * ‖c k - cStar‖ := calc
    γ₁ * ‖c (k + 1) - cStar‖ ≤ ‖L₁ (c (k + 1)) - L₁ cStar‖ := hL₁ (c (k + 1)) cStar
    _ = ‖(L₁ (c k) - L₂ (c k)) - (L₁ cStar - L₂ cStar)‖ := by rw [hc k, hstar, sub_zero]
    _ ≤ η * ‖c k - cStar‖ := hdiff (c k) cStar
  rw [div_mul_eq_mul_div, le_div_iff₀ hγ₁, mul_comm _ γ₁]
  exact hmul

/-- Iterated geometric contraction bound `‖c k - cStar‖ ≤ (η / γ₁) ^ k * ‖c 0 - cStar‖` for an
abstract DeC iteration (`0 < γ₁`, `0 ≤ η`). -/
theorem norm_iter_sub_le {L₁ L₂ : E → E} {c : ℕ → E} {cStar : E} {γ₁ η : ℝ} (hγ₁ : 0 < γ₁)
    (hη : 0 ≤ η) (hL₁ : ∀ u v : E, γ₁ * ‖u - v‖ ≤ ‖L₁ u - L₁ v‖)
    (hdiff : ∀ u v : E, ‖(L₁ u - L₂ u) - (L₁ v - L₂ v)‖ ≤ η * ‖u - v‖)
    (hstar : L₂ cStar = 0) (hc : IsIteration L₁ L₂ c) (k : ℕ) :
    ‖c k - cStar‖ ≤ (η / γ₁) ^ k * ‖c 0 - cStar‖ := by
  induction k with
  | zero => simp
  | succ m ih =>
    calc
      ‖c (m + 1) - cStar‖ ≤ (η / γ₁) * ‖c m - cStar‖ :=
        norm_step_sub_le hγ₁ hL₁ hdiff hstar hc m
      _ ≤ (η / γ₁) * ((η / γ₁) ^ m * ‖c 0 - cStar‖) :=
        mul_le_mul_of_nonneg_left ih (div_nonneg hη hγ₁.le)
      _ = (η / γ₁) ^ (m + 1) * ‖c 0 - cStar‖ := by rw [pow_succ', mul_assoc]

/-- Convergence `c k → cStar` as `k → ∞` for an abstract DeC iteration when `0 ≤ η / γ₁ < 1`. -/
theorem tendsto_of_lt_one {L₁ L₂ : E → E} {c : ℕ → E} {cStar : E} {γ₁ η : ℝ} (hγ₁ : 0 < γ₁)
    (hη : 0 ≤ η) (hlt : η / γ₁ < 1) (hL₁ : ∀ u v : E, γ₁ * ‖u - v‖ ≤ ‖L₁ u - L₁ v‖)
    (hdiff : ∀ u v : E, ‖(L₁ u - L₂ u) - (L₁ v - L₂ v)‖ ≤ η * ‖u - v‖)
    (hstar : L₂ cStar = 0) (hc : IsIteration L₁ L₂ c) :
    Filter.Tendsto c Filter.atTop (𝓝 cStar) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k ↦ norm_nonneg (c k - cStar))
    (norm_iter_sub_le hγ₁ hη hL₁ hdiff hstar hc) ?_
  have hpow : Filter.Tendsto (fun k : ℕ ↦ (η / γ₁) ^ k) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hη hγ₁.le) hlt
  simpa using hpow.mul_const ‖c 0 - cStar‖

/-- Uniqueness of zeros of `L₂` under coercivity of `L₁` (`0 < γ₁`) and strict contraction
`η / γ₁ < 1`. -/
theorem unique_zero {L₁ L₂ : E → E} {u v : E} {γ₁ η : ℝ} (hγ₁ : 0 < γ₁) (hlt : η / γ₁ < 1)
    (hL₁ : ∀ x y : E, γ₁ * ‖x - y‖ ≤ ‖L₁ x - L₁ y‖)
    (hdiff : ∀ x y : E, ‖(L₁ x - L₂ x) - (L₁ y - L₂ y)‖ ≤ η * ‖x - y‖)
    (hu : L₂ u = 0) (hv : L₂ v = 0) : u = v := by
  have hη_lt : η < γ₁ := (div_lt_one hγ₁).mp hlt
  have hmul : γ₁ * ‖u - v‖ ≤ η * ‖u - v‖ := calc
    γ₁ * ‖u - v‖ ≤ ‖L₁ u - L₁ v‖ := hL₁ u v
    _ = ‖(L₁ u - L₂ u) - (L₁ v - L₂ v)‖ := by rw [hu, hv, sub_zero, sub_zero]
    _ ≤ η * ‖u - v‖ := hdiff u v
  have hnorm0 : ‖u - v‖ ≤ 0 := by nlinarith [norm_nonneg (u - v)]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0)

/-- When `L₁Equiv : E ≃ E` is coercive with constant `γ₁ > 0` and `0 ≤ η / γ₁ < 1`, the resolved
DeC step map `resolvedStep L₁Equiv.symm L₁Equiv L₂` is a `ContractingWith` map with constant
`η / γ₁`. -/
theorem contractingWith_resolvedStep (L₁Equiv : E ≃ E) {L₂ : E → E} {γ₁ η : ℝ} (hγ₁ : 0 < γ₁)
    (hη : 0 ≤ η) (hlt : η / γ₁ < 1)
    (hL₁ : ∀ u v : E, γ₁ * ‖u - v‖ ≤ ‖L₁Equiv u - L₁Equiv v‖)
    (hdiff : ∀ u v : E, ‖(L₁Equiv u - L₂ u) - (L₁Equiv v - L₂ v)‖ ≤ η * ‖u - v‖) :
    ContractingWith ⟨η / γ₁, div_nonneg hη hγ₁.le⟩ (resolvedStep L₁Equiv.symm L₁Equiv L₂) := by
  refine ⟨by exact_mod_cast hlt, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  change dist (resolvedStep L₁Equiv.symm L₁Equiv L₂ u) (resolvedStep L₁Equiv.symm L₁Equiv L₂ v) ≤
    (η / γ₁) * dist u v
  rw [dist_eq_norm, dist_eq_norm]
  have hmul : γ₁ * ‖resolvedStep L₁Equiv.symm L₁Equiv L₂ u -
        resolvedStep L₁Equiv.symm L₁Equiv L₂ v‖ ≤ η * ‖u - v‖ := calc
    γ₁ * ‖resolvedStep L₁Equiv.symm L₁Equiv L₂ u - resolvedStep L₁Equiv.symm L₁Equiv L₂ v‖
        ≤ ‖L₁Equiv (resolvedStep L₁Equiv.symm L₁Equiv L₂ u) -
            L₁Equiv (resolvedStep L₁Equiv.symm L₁Equiv L₂ v)‖ := hL₁ _ _
    _ = ‖(L₁Equiv u - L₂ u) - (L₁Equiv v - L₂ v)‖ := by
          rw [resolvedStep_apply, resolvedStep_apply, L₁Equiv.apply_symm_apply,
            L₁Equiv.apply_symm_apply]
    _ ≤ η * ‖u - v‖ := hdiff u v
  rw [div_mul_eq_mul_div, le_div_iff₀ hγ₁, mul_comm _ γ₁]
  exact hmul

/-- Existence and uniqueness (`∃!`) of a zero `cStar : E` of `L₂` on a Banach space `E` when
`L₁Equiv : E ≃ E` is coercive (`γ₁ > 0`) and `0 ≤ η / γ₁ < 1`. -/
theorem existsUnique_zero [CompleteSpace E] (L₁Equiv : E ≃ E) {L₂ : E → E} {γ₁ η : ℝ}
    (hγ₁ : 0 < γ₁) (hη : 0 ≤ η) (hlt : η / γ₁ < 1)
    (hL₁ : ∀ u v : E, γ₁ * ‖u - v‖ ≤ ‖L₁Equiv u - L₁Equiv v‖)
    (hdiff : ∀ u v : E, ‖(L₁Equiv u - L₂ u) - (L₁Equiv v - L₂ v)‖ ≤ η * ‖u - v‖) :
    ∃! cStar : E, L₂ cStar = 0 := by
  let hc := contractingWith_resolvedStep L₁Equiv hγ₁ hη hlt hL₁ hdiff
  let cStar := hc.fixedPoint (resolvedStep L₁Equiv.symm L₁Equiv L₂)
  have hstar : L₂ cStar = 0 := by
    have hfp : L₁Equiv.symm (L₁Equiv cStar - L₂ cStar) = cStar := hc.fixedPoint_isFixedPt
    have happ := congrArg L₁Equiv hfp
    rw [L₁Equiv.apply_symm_apply] at happ
    exact sub_eq_self.mp happ
  exact ⟨cStar, hstar, fun y hy ↦ unique_zero hγ₁ hlt hL₁ hdiff hy hstar⟩

/-- Accuracy order `min R K` for `K` deferred correction iterations against an exact reference
`cExact` when `‖cStar - cExact‖ ≤ C_L2 * Δ ^ R`, `‖c 0 - cStar‖ ≤ C_0`, and
`‖c K - cStar‖ ≤ (β * Δ) ^ K * ‖c 0 - cStar‖` (`0 ≤ Δ ≤ 1`). -/
theorem norm_iter_sub_exact_min_le {c : ℕ → E} {cStar cExact : E} {Δ C_L2 C_0 β : ℝ} {R K : ℕ}
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hC_L2 : 0 ≤ C_L2) (hC_0 : 0 ≤ C_0) (hβ : 0 ≤ β)
    (hL2 : ‖cStar - cExact‖ ≤ C_L2 * Δ ^ R) (h0 : ‖c 0 - cStar‖ ≤ C_0)
    (hiter : ‖c K - cStar‖ ≤ (β * Δ) ^ K * ‖c 0 - cStar‖) :
    ‖c K - cExact‖ ≤ (C_L2 + β ^ K * C_0) * Δ ^ (min R K) := by
  have htri : ‖c K - cExact‖ ≤ ‖c K - cStar‖ + ‖cStar - cExact‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (c K - cStar) (cStar - cExact)
  have h1 : ‖c K - cStar‖ ≤ β ^ K * C_0 * Δ ^ (min R K) := calc
    ‖c K - cStar‖ ≤ (β * Δ) ^ K * ‖c 0 - cStar‖ := hiter
    _ ≤ (β * Δ) ^ K * C_0 := mul_le_mul_of_nonneg_left h0 (pow_nonneg (mul_nonneg hβ hΔ0) K)
    _ = β ^ K * C_0 * Δ ^ K := by rw [mul_pow]; ring
    _ ≤ β ^ K * C_0 * Δ ^ (min R K) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hΔ0 hΔ1 (min_le_right R K))
        (mul_nonneg (pow_nonneg hβ K) hC_0)
  have h2 : ‖cStar - cExact‖ ≤ C_L2 * Δ ^ (min R K) :=
    hL2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hΔ0 hΔ1 (min_le_left R K)) hC_L2)
  linarith

/-- Local-error accuracy order `min R K + 1` for `K` deferred correction iterations when
`‖cStar - cExact‖ ≤ C_L2 * Δ ^ (R + 1)` and `‖c 0 - cStar‖ ≤ C_0 * Δ` (`0 ≤ Δ ≤ 1`). -/
theorem norm_iter_sub_exact_succ_min_le {c : ℕ → E} {cStar cExact : E} {Δ C_L2 C_0 β : ℝ} {R K : ℕ}
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hC_L2 : 0 ≤ C_L2) (hC_0 : 0 ≤ C_0) (hβ : 0 ≤ β)
    (hL2 : ‖cStar - cExact‖ ≤ C_L2 * Δ ^ (R + 1)) (h0 : ‖c 0 - cStar‖ ≤ C_0 * Δ)
    (hiter : ‖c K - cStar‖ ≤ (β * Δ) ^ K * ‖c 0 - cStar‖) :
    ‖c K - cExact‖ ≤ (C_L2 + β ^ K * C_0) * Δ ^ (min R K + 1) := by
  have htri : ‖c K - cExact‖ ≤ ‖c K - cStar‖ + ‖cStar - cExact‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (c K - cStar) (cStar - cExact)
  have h1 : ‖c K - cStar‖ ≤ β ^ K * C_0 * Δ ^ (min R K + 1) := calc
    ‖c K - cStar‖ ≤ (β * Δ) ^ K * ‖c 0 - cStar‖ := hiter
    _ ≤ (β * Δ) ^ K * (C_0 * Δ) := mul_le_mul_of_nonneg_left h0 (pow_nonneg (mul_nonneg hβ hΔ0) K)
    _ = β ^ K * C_0 * Δ ^ (K + 1) := by rw [mul_pow, pow_succ]; ring
    _ ≤ β ^ K * C_0 * Δ ^ (min R K + 1) :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hΔ0 hΔ1 (Nat.add_le_add_right (min_le_right R K) 1))
        (mul_nonneg (pow_nonneg hβ K) hC_0)
  have h2 : ‖cStar - cExact‖ ≤ C_L2 * Δ ^ (min R K + 1) :=
    hL2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hΔ0 hΔ1 (Nat.add_le_add_right (min_le_left R K) 1)) hC_L2)
  linarith

/-- Higher-order predictor acceleration for abstract DeC iterations: when
`‖(L₁ u - L₂ u) - (L₁ v - L₂ v)‖ ≤ γ₂ * Δ ^ p * ‖u - v‖`, `k` iterations gain `k * p` powers
of `Δ`, yielding `‖c k - cStar‖ ≤ ((γ₂ / γ₁) * Δ ^ p) ^ k * ‖c 0 - cStar‖`. -/
theorem norm_iter_sub_le_pow {L₁ L₂ : E → E} {c : ℕ → E} {cStar : E} {γ₁ γ₂ Δ : ℝ} {p : ℕ}
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 ≤ γ₂) (hΔ : 0 ≤ Δ)
    (hL₁ : ∀ u v : E, γ₁ * ‖u - v‖ ≤ ‖L₁ u - L₁ v‖)
    (hdiff : ∀ u v : E, ‖(L₁ u - L₂ u) - (L₁ v - L₂ v)‖ ≤ γ₂ * Δ ^ p * ‖u - v‖)
    (hstar : L₂ cStar = 0) (hc : IsIteration L₁ L₂ c) (k : ℕ) :
    ‖c k - cStar‖ ≤ ((γ₂ / γ₁) * Δ ^ p) ^ k * ‖c 0 - cStar‖ := by
  have h := norm_iter_sub_le hγ₁ (mul_nonneg hγ₂ (pow_nonneg hΔ p)) hL₁ hdiff hstar hc k
  simpa [mul_div_right_comm] using h
end Normed

end DeferredCorrection

/-! ### Dahlquist Linear Stability Regions and Polynomial Non-$A$-Stability -/

namespace Dahlquist

/-- The `K`-th complex truncated exponential Taylor polynomial `∑_{j=0}^K (j!)⁻¹ X^j`. -/
noncomputable def expTaylorPolynomial (K : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (K + 1), Polynomial.C (((j.factorial : ℂ))⁻¹) * Polynomial.X ^ j

lemma expTaylorPolynomial_def (K : ℕ) :
    expTaylorPolynomial K =
      ∑ j ∈ Finset.range (K + 1), Polynomial.C (((j.factorial : ℂ))⁻¹) * Polynomial.X ^ j := rfl

@[simp, grind =] lemma expTaylorPolynomial_zero : expTaylorPolynomial 0 = 1 := by
  simp [expTaylorPolynomial]

@[simp, grind =] lemma expTaylorPolynomial_succ (K : ℕ) :
    expTaylorPolynomial (K + 1) =
      expTaylorPolynomial K +
        Polynomial.C ((((K + 1).factorial : ℂ))⁻¹) * Polynomial.X ^ (K + 1) := by
  simp [expTaylorPolynomial, Finset.sum_range_succ]

/-- Explicit coefficient formula for `expTaylorPolynomial K`. -/
theorem coeff_expTaylorPolynomial (K j : ℕ) :
    (expTaylorPolynomial K).coeff j = if j ≤ K then ((j.factorial : ℂ))⁻¹ else 0 := by
  induction K with
  | zero =>
    rw [expTaylorPolynomial_zero, Polynomial.coeff_one]
    by_cases hj : j = 0 <;> simp [hj]
  | succ K ih =>
    rw [expTaylorPolynomial_succ, Polynomial.coeff_add, ih, Polynomial.coeff_C_mul_X_pow]
    by_cases h1 : j ≤ K
    · have h2 : j ≤ K + 1 := Nat.le_succ_of_le h1
      have h3 : j ≠ K + 1 := by omega
      simp [h1, h2, h3]
    · by_cases h2 : j = K + 1
      · subst h2; simp
      · have h3 : ¬ j ≤ K + 1 := by omega
        simp [h1, h2, h3]

/-- The natural degree of `expTaylorPolynomial K` is `K`. -/
theorem natDegree_expTaylorPolynomial (K : ℕ) : (expTaylorPolynomial K).natDegree = K := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
    rw [coeff_expTaylorPolynomial, ite_eq_right (not_le.mpr hj)]
  · rw [coeff_expTaylorPolynomial, ite_eq_left le_rfl]
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K))

/-- The leading coefficient of `expTaylorPolynomial K` is `(K! : ℂ)⁻¹`. -/
theorem leadingCoeff_expTaylorPolynomial (K : ℕ) :
    (expTaylorPolynomial K).leadingCoeff = ((K.factorial : ℂ))⁻¹ := by
  rw [Polynomial.leadingCoeff, natDegree_expTaylorPolynomial, coeff_expTaylorPolynomial,
    ite_eq_left le_rfl]

/-- Evaluation function `z ↦ ∑_{j=0}^K z^j / j!` of the `K`-th truncated exponential Taylor
polynomial. -/
noncomputable def expTaylorPoly (K : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (K + 1), z ^ j / (j.factorial : ℂ)

lemma expTaylorPoly_def (K : ℕ) :
    expTaylorPoly K = fun z ↦ ∑ j ∈ Finset.range (K + 1), z ^ j / (j.factorial : ℂ) := rfl

@[simp, grind =] lemma expTaylorPoly_zero (z : ℂ) : expTaylorPoly 0 z = 1 := by
  simp [expTaylorPoly]

@[simp, grind =] lemma expTaylorPoly_succ (K : ℕ) (z : ℂ) :
    expTaylorPoly (K + 1) z = expTaylorPoly K z + z ^ (K + 1) / (((K + 1).factorial : ℂ)) := by
  simp [expTaylorPoly, Finset.sum_range_succ]

/-- `expTaylorPoly K z` agrees with polynomial evaluation `(expTaylorPolynomial K).eval z`. -/
theorem expTaylorPoly_eq_eval (K : ℕ) (z : ℂ) :
    expTaylorPoly K z = (expTaylorPolynomial K).eval z := by
  induction K with
  | zero => simp
  | succ K ih => simp [ih, div_eq_inv_mul]

/-- The linear stability region `{z : ℂ | ‖R z‖ ≤ 1}` of an amplification function `R : ℂ → ℂ`. -/
def stabilityRegion (R : ℂ → ℂ) : Set ℂ := {z : ℂ | ‖R z‖ ≤ 1}

lemma stabilityRegion_def (R : ℂ → ℂ) : stabilityRegion R = {z : ℂ | ‖R z‖ ≤ 1} := rfl

@[simp, grind =] lemma mem_stabilityRegion_iff {R : ℂ → ℂ} {z : ℂ} :
    z ∈ stabilityRegion R ↔ ‖R z‖ ≤ 1 := Iff.rfl

/-- An amplification function `R : ℂ → ℂ` is $A$-stable if `‖R z‖ ≤ 1` throughout the closed left
half-plane `z.re ≤ 0`. -/
def IsAStableAmplification (R : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, z.re ≤ 0 → ‖R z‖ ≤ 1

lemma isAStableAmplification_def (R : ℂ → ℂ) :
    IsAStableAmplification R = ∀ z : ℂ, z.re ≤ 0 → ‖R z‖ ≤ 1 := rfl

@[simp, grind =] lemma isAStableAmplification_iff {R : ℂ → ℂ} :
    IsAStableAmplification R ↔ ∀ z : ℂ, z.re ≤ 0 → ‖R z‖ ≤ 1 := Iff.rfl

/-- Every nonconstant complex polynomial (`1 ≤ p.natDegree`) has a bounded linear stability region
`stabilityRegion p.eval`. -/
theorem isBounded_stabilityRegion_poly {p : Polynomial ℂ} (hp : 1 ≤ p.natDegree) :
    Bornology.IsBounded (stabilityRegion p.eval) := by
  have hdeg : 0 < p.degree := Polynomial.natDegree_pos_iff_degree_pos.mp hp
  have htend : Filter.Tendsto (fun z : ℂ ↦ ‖p.eval z‖) (Bornology.cobounded ℂ) Filter.atTop :=
    p.tendsto_norm_atTop hdeg tendsto_norm_cobounded_atTop
  have hev : {z : ℂ | 1 < ‖p.eval z‖} ∈ Bornology.cobounded ℂ :=
    htend (Filter.Ioi_mem_atTop (1 : ℝ))
  have hcompl : (stabilityRegion p.eval)ᶜ = {z : ℂ | 1 < ‖p.eval z‖} := by
    ext z; simp [stabilityRegion_def]
  exact Bornology.isBounded_def.mpr (hcompl ▸ hev)

/-- No nonconstant complex polynomial (`1 ≤ p.natDegree`) is an $A$-stable amplification
function. -/
theorem not_isAStableAmplification_poly {p : Polynomial ℂ} (hp : 1 ≤ p.natDegree) :
    ¬ IsAStableAmplification p.eval := fun hA ↦ by
  obtain ⟨R, hR⟩ := (isBounded_stabilityRegion_poly hp).subset_closedBall (0 : ℂ)
  let t : ℝ := max R 0 + 1
  have ht_pos : 0 < t := by positivity
  let z : ℂ := ((-t : ℝ) : ℂ)
  have hz_mem : z ∈ stabilityRegion p.eval := hA z (by simp [z]; linarith)
  have hz_norm : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hz_mem
  have hz_eq : ‖z‖ = t := by simp [z, abs_of_pos ht_pos]
  linarith [le_max_left R 0]

/-- For every `K ≥ 1`, the truncated exponential Taylor polynomial `expTaylorPoly K` has a
bounded stability region. -/
theorem isBounded_stabilityRegion_expTaylorPoly {K : ℕ} (hK : 1 ≤ K) :
    Bornology.IsBounded (stabilityRegion (expTaylorPoly K)) := by
  have hdeg : 1 ≤ (expTaylorPolynomial K).natDegree := by
    rw [natDegree_expTaylorPolynomial]; exact hK
  have heq : stabilityRegion (expTaylorPoly K) = stabilityRegion (expTaylorPolynomial K).eval := by
    ext z; simp [expTaylorPoly_eq_eval]
  rw [heq]
  exact isBounded_stabilityRegion_poly hdeg

/-- For every `K ≥ 1`, the truncated exponential Taylor polynomial `expTaylorPoly K` is not
$A$-stable. -/
theorem not_isAStableAmplification_expTaylorPoly {K : ℕ} (hK : 1 ≤ K) :
    ¬ IsAStableAmplification (expTaylorPoly K) := by
  have hdeg : 1 ≤ (expTaylorPolynomial K).natDegree := by
    rw [natDegree_expTaylorPolynomial]; exact hK
  have heq : expTaylorPoly K = (expTaylorPolynomial K).eval := funext (expTaylorPoly_eq_eval K)
  rw [heq]
  exact not_isAStableAmplification_poly hdeg

/-- Positive witness: the degree-0 constant exponential Taylor polynomial `expTaylorPoly 0 = 1` is
$A$-stable. -/
theorem isAStableAmplification_expTaylorPoly_zero :
    IsAStableAmplification (expTaylorPoly 0) := fun _ _ ↦ by simp

end Dahlquist

namespace ButcherTableau

/-- Every $A$-stable Butcher tableau has an $A$-stable linear stability amplification function in
the sense of `Dahlquist.IsAStableAmplification`. -/
theorem IsAStable.isAStableAmplification {s : ℕ} {T : ButcherTableau s} (hT : T.IsAStable) :
    Dahlquist.IsAStableAmplification T.stabilityFunction :=
  fun z hz ↦ (hT z hz).2

end ButcherTableau
