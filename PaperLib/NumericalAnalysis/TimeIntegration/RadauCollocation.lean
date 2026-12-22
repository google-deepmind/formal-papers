module

public import PaperLib.NumericalAnalysis.TimeIntegration.IMEXRungeKutta
public import PaperLib.NumericalAnalysis.TimeIntegration.RadauCollocationExt

/-!
# Radau IIA Collocation Runge–Kutta Methods

Right-endpoint collocation nodes, stiff accuracy and last-stage readout collapse for autonomous and
non-autonomous Runge–Kutta schemes, and the canonical 1-, 2-, and 3-stage Radau IIA implicit
Runge–Kutta collocation Butcher tableaus (Hairer and Wanner, *Solving Ordinary Differential
Equations II: Stiff and Differential-Algebraic Problems*, 1991, §IV.5, Table 5.5), factored onto
`Quadrature.radauRightUnitNodes`, `Quadrature.radauRightUnitRule`, and
`ButcherTableau.radauCollocation` from `RadauCollocationExt`:
Butcher simplifying assumptions $C(s)$ and $B(2s - 1)$, classical order conditions up to order 3,
and single-step $O(h^4)$ superconvergence for the 2-stage Radau IIA scheme.

## Main declarations

* `ButcherTableau.HasRightEndpointNode`, `ButcherTableau.hasRightEndpointNode_def`,
  `ButcherTableau.hasRightEndpointNode_iff`, `ButcherTableau.collocation_hasRightEndpointNode`,
  `ButcherTableau.collocation_isStifflyAccurate`,
  `ButcherTableau.HasRightEndpointNode.isStifflyAccurate_collocation`,
  `ButcherTableau.IsStifflyAccurate.stageOut_eq_last_stage`,
  `ButcherTableau.IsStifflyAccurate.stageOutNonauto_eq_last_stage`: right-endpoint node predicate,
  stiff accuracy of collocation tableaus with right endpoint `1`, and last-stage readout collapse.
* `ButcherTableau.radauIIA1Nodes`, `ButcherTableau.radauIIA1`,
  `ButcherTableau.radauIIA1_eq_backwardEulerTableau`,
  `ButcherTableau.radauIIA1_hasRightEndpointNode`, `ButcherTableau.radauIIA1_isStifflyAccurate`,
  `ButcherTableau.radauIIA1_isOrderOne`, `ButcherTableau.not_radauIIA1_isOrderTwo`: 1-stage
  Radau IIA collocation method ($s = 1$, order 1).
* `ButcherTableau.radauIIA2Nodes`, `ButcherTableau.radauIIA2`,
  `ButcherTableau.radauIIA2_isExactOfDegree_two`, `ButcherTableau.radauIIA2_weights`,
  `ButcherTableau.radauIIA2_matrix`, `ButcherTableau.radauIIA2_hasRightEndpointNode`,
  `ButcherTableau.radauIIA2_isStifflyAccurate`, `ButcherTableau.radauIIA2_hasStageOrder`,
  `ButcherTableau.radauIIA2_hasQuadratureOrder`, `ButcherTableau.radauIIA2_isOrderOne`,
  `ButcherTableau.radauIIA2_isOrderTwo`, `ButcherTableau.radauIIA2_isOrderThree`,
  `ButcherTableau.norm_radauIIA2_stageOut_sub_exact_le`: 2-stage Radau IIA collocation method
  ($s = 2$, $C(2)$, $B(3)$, order 3, $O(h^4)$ single-step superconvergence).
* `ButcherTableau.radauIIA3Nodes`, `ButcherTableau.radauIIA3`,
  `ButcherTableau.strictMono_radauIIA3Nodes`, `ButcherTableau.injective_radauIIA3Nodes`,
  `ButcherTableau.radauIIA3Nodes_mem_Icc`, `ButcherTableau.radauIIA3_isExactOfDegree_four`,
  `ButcherTableau.radauIIA3_weights`, `ButcherTableau.radauIIA3_hasRightEndpointNode`,
  `ButcherTableau.radauIIA3_isStifflyAccurate`, `ButcherTableau.radauIIA3_hasStageOrder`,
  `ButcherTableau.radauIIA3_hasQuadratureOrder`, `ButcherTableau.radauIIA3_isOrderOne`,
  `ButcherTableau.radauIIA3_isOrderTwo`, `ButcherTableau.radauIIA3_isOrderThree`: 3-stage
  Radau IIA collocation method ($s = 3$, $C(3)$, $B(5)$, order 3).

## References

* Armin Nurkanović, Jonathan Frey, Anton Pozharskiy, Moritz Diehl, *Finite Elements with Switch
  Detection for Direct Optimal Control of Nonsmooth Systems with Set-Valued Step Functions*,
  arXiv:2303.18066 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace ButcherTableau

/-! ### Right-Endpoint Collocation and Stiff Accuracy -/

section StiffAccuracy

/-- An `(M + 1)`-stage Butcher tableau `T` has a right-endpoint node if its final abscissa equals
`1`: `c_M = 1`. -/
@[expose] def HasRightEndpointNode {M : ℕ} (T : ButcherTableau (M + 1)) : Prop :=
  T.nodes (Fin.last M) = 1

/-- Definitional unfolding of `HasRightEndpointNode`. -/
lemma hasRightEndpointNode_def {M : ℕ} (T : ButcherTableau (M + 1)) :
    T.HasRightEndpointNode = (T.nodes (Fin.last M) = 1) := rfl

/-- Characterization of `HasRightEndpointNode` as `T.nodes (Fin.last M) = 1`. -/
@[simp, grind =]
lemma hasRightEndpointNode_iff {M : ℕ} {T : ButcherTableau (M + 1)} :
    T.HasRightEndpointNode ↔ T.nodes (Fin.last M) = 1 := Iff.rfl

/-- Every `(M + 1)`-stage collocation tableau whose final abscissa satisfies `ξ (Fin.last M) = 1`
has a right-endpoint node. -/
theorem collocation_hasRightEndpointNode {M : ℕ} {ξ : Fin (M + 1) → ℝ}
    (hξ : ξ (Fin.last M) = 1) : (collocation ξ).HasRightEndpointNode := hξ

/-- Every `(M + 1)`-stage collocation tableau whose final abscissa satisfies `ξ (Fin.last M) = 1`
is stiffly accurate (`a_{M, j} = b_j` for all `j : Fin (M + 1)`). -/
theorem collocation_isStifflyAccurate {M : ℕ} {ξ : Fin (M + 1) → ℝ}
    (hξ : ξ (Fin.last M) = 1) : (collocation ξ).IsStifflyAccurate :=
  collocation_isStifflyAccurate_of_last_eq_one hξ

/-- Any `(M + 1)`-stage collocation tableau with a right-endpoint node is stiffly accurate. -/
theorem HasRightEndpointNode.isStifflyAccurate_collocation {M : ℕ} {ξ : Fin (M + 1) → ℝ}
    (hξ : (collocation ξ).HasRightEndpointNode) : (collocation ξ).IsStifflyAccurate :=
  collocation_isStifflyAccurate hξ

/-- For a stiffly accurate `(M + 1)`-stage Butcher tableau, the autonomous stage readout
`stageOut` at any stage solution `Y` coincides with the final internal stage `Y (Fin.last M)`. -/
theorem IsStifflyAccurate.stageOut_eq_last_stage {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {T : ButcherTableau (M + 1)} (hSA : T.IsStifflyAccurate) {f : E → E} {h : ℝ} {y₀ : E}
    {Y : Fin (M + 1) → E} (hY : T.IsStageSolution f h y₀ Y) :
    T.stageOut f h y₀ Y = Y (Fin.last M) :=
  stageOut_eq_last_of_isStageSolution hSA hY

/-- For a stiffly accurate `(M + 1)`-stage Butcher tableau, the non-autonomous stage readout
`stageOutNonauto` at any non-autonomous stage solution `Y` coincides with the final internal stage
`Y (Fin.last M)`. -/
theorem IsStifflyAccurate.stageOutNonauto_eq_last_stage {M : ℕ} {E : Type*}
    [AddCommMonoid E] [Module ℝ E] {T : ButcherTableau (M + 1)} (hSA : T.IsStifflyAccurate)
    {f : ℝ → E → E} {t₀ h : ℝ} {y₀ : E} {Y : Fin (M + 1) → E}
    (hY : T.IsStageSolutionNonauto f t₀ h y₀ Y) :
    T.stageOutNonauto f t₀ h y₀ Y = Y (Fin.last M) := by
  have hlast := isStageSolutionNonauto_iff_forall.mp hY (Fin.last M)
  rw [stageOutNonauto_apply, ← hlast]
  congr 2
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hSA j]

end StiffAccuracy

/-! ### 1-Stage Radau IIA Collocation Method -/

section RadauIIA1

/-- The 1-point Radau IIA collocation node vector `c = (1)` on `[0, 1]`. -/
@[expose] noncomputable def radauIIA1Nodes : Fin 1 → ℝ := Quadrature.radauRightUnitNodes 0

/-- Definitional unfolding of `radauIIA1Nodes`. -/
lemma radauIIA1Nodes_def : radauIIA1Nodes = ![1] := by
  ext j
  fin_cases j
  exact Quadrature.radauRightUnitNodes_zero_eq

/-- Evaluation formula for `radauIIA1Nodes`. -/
@[simp, grind =]
lemma radauIIA1Nodes_apply (j : Fin 1) : radauIIA1Nodes j = 1 := by
  fin_cases j
  exact Quadrature.radauRightUnitNodes_zero_eq

/-- The 1-stage Radau IIA collocation Runge–Kutta Butcher tableau (`s = 1`, order 1). -/
@[expose] noncomputable def radauIIA1 : ButcherTableau 1 := radauCollocation 0

/-- Definitional unfolding of `radauIIA1`. -/
lemma radauIIA1_def : radauIIA1 = collocation radauIIA1Nodes := rfl

/-- The 1-stage Radau IIA collocation tableau coincides identically with
`backwardEulerTableau`. -/
theorem radauIIA1_eq_backwardEulerTableau : radauIIA1 = backwardEulerTableau :=
  radauCollocation_zero_eq_backwardEuler

/-- `radauIIA1` has a right-endpoint node (`c_0 = 1`). -/
theorem radauIIA1_hasRightEndpointNode : radauIIA1.HasRightEndpointNode :=
  Quadrature.radauRightUnitNodes_last 0

/-- `radauIIA1` is stiffly accurate. -/
theorem radauIIA1_isStifflyAccurate : radauIIA1.IsStifflyAccurate :=
  fun r ↦ congrFun (radauCollocation_last_row_eq_weights 0) r

/-- `radauIIA1` satisfies the classical order-1 Butcher condition. -/
theorem radauIIA1_isOrderOne : radauIIA1.IsOrderOne :=
  radauCollocation_isOrderOne 0

/-- `radauIIA1` does not satisfy the classical order-2 Butcher conditions. -/
theorem not_radauIIA1_isOrderTwo : ¬ radauIIA1.IsOrderTwo := by
  rw [radauIIA1_eq_backwardEulerTableau]
  exact not_backwardEulerTableau_isOrderTwo

end RadauIIA1

/-! ### 2-Stage Radau IIA Collocation Method -/

section RadauIIA2

/-- The 2-point Radau IIA collocation node vector `c = (1/3, 1)` on `[0, 1]`. -/
@[expose] noncomputable def radauIIA2Nodes : Fin 2 → ℝ := Quadrature.radauRightUnitNodes 1

/-- Definitional unfolding of `radauIIA2Nodes`. -/
lemma radauIIA2Nodes_def : radauIIA2Nodes = ![1 / 3, 1] := by
  ext j
  fin_cases j
  · exact Quadrature.radauRightUnitNodes_one_eq.1
  · exact Quadrature.radauRightUnitNodes_one_eq.2

/-- First node `c_0 = 1 / 3` of `radauIIA2Nodes`. -/
@[simp, grind =]
lemma radauIIA2Nodes_zero : radauIIA2Nodes 0 = 1 / 3 :=
  Quadrature.radauRightUnitNodes_one_eq.1

/-- Second node `c_1 = 1` of `radauIIA2Nodes`. -/
@[simp, grind =]
lemma radauIIA2Nodes_one : radauIIA2Nodes 1 = 1 :=
  Quadrature.radauRightUnitNodes_one_eq.2

/-- The 2-point Radau IIA nodes `(1/3, 1)` are pairwise distinct. -/
theorem injective_radauIIA2Nodes : Function.Injective radauIIA2Nodes :=
  Quadrature.injective_radauRightUnitNodes 1

/-- Every 2-point Radau IIA node belongs to `[0, 1]`. -/
theorem radauIIA2Nodes_mem_Icc (j : Fin 2) : radauIIA2Nodes j ∈ Set.Icc (0 : ℝ) 1 :=
  Quadrature.radauRightUnitNodes_mem_Icc 1 j

/-- The 2-stage Radau IIA collocation Runge–Kutta Butcher tableau (`s = 2`, $C(2)$, $B(3)$,
order 3). -/
@[expose] noncomputable def radauIIA2 : ButcherTableau 2 := radauCollocation 1

/-- Definitional unfolding of `radauIIA2`. -/
lemma radauIIA2_def : radauIIA2 = collocation radauIIA2Nodes := rfl

/-- The interpolatory unit quadrature rule on `radauIIA2Nodes` is exact of degree `2` ($B(3)$). -/
theorem radauIIA2_isExactOfDegree_two :
    (Quadrature.interpolatoryUnitRule radauIIA2Nodes).IsExactOfDegree 2 :=
  Quadrature.isExactOfDegree_radauRightUnitRule 1

/-- Exact quadrature weight vector `b = (3/4, 1/4)` of `radauIIA2`. -/
theorem radauIIA2_weights : radauIIA2.weights = ![3 / 4, 1 / 4] := by
  rw [radauIIA2, radauCollocation_one_eq]

/-- First quadrature weight `b_0 = 3 / 4` of `radauIIA2`. -/
@[simp, grind =]
lemma radauIIA2_weights_zero : radauIIA2.weights 0 = 3 / 4 :=
  congrFun radauIIA2_weights 0

/-- Second quadrature weight `b_1 = 1 / 4` of `radauIIA2`. -/
@[simp, grind =]
lemma radauIIA2_weights_one : radauIIA2.weights 1 = 1 / 4 :=
  congrFun radauIIA2_weights 1

/-- Exact Butcher coefficient matrix `A = [[5/12, -1/12], [3/4, 1/4]]` of `radauIIA2`. -/
theorem radauIIA2_matrix :
    radauIIA2.matrix = Matrix.of ![![5 / 12, -1 / 12], ![3 / 4, 1 / 4]] := by
  rw [radauIIA2, radauCollocation_one_eq]

/-- Matrix entry `a_{0,0} = 5 / 12` of `radauIIA2`. -/
@[simp, grind =]
lemma radauIIA2_matrix_zero_zero : radauIIA2.matrix 0 0 = 5 / 12 := by
  rw [radauIIA2_matrix]; rfl

/-- Matrix entry `a_{0,1} = -1 / 12` of `radauIIA2`. -/
@[simp, grind =]
lemma radauIIA2_matrix_zero_one : radauIIA2.matrix 0 1 = -1 / 12 := by
  rw [radauIIA2_matrix]; rfl

/-- Matrix entry `a_{1,0} = 3 / 4` of `radauIIA2`. -/
@[simp, grind =]
lemma radauIIA2_matrix_one_zero : radauIIA2.matrix 1 0 = 3 / 4 := by
  rw [radauIIA2_matrix]; rfl

/-- Matrix entry `a_{1,1} = 1 / 4` of `radauIIA2`. -/
@[simp, grind =]
lemma radauIIA2_matrix_one_one : radauIIA2.matrix 1 1 = 1 / 4 := by
  rw [radauIIA2_matrix]; rfl

/-- The `ℓ¹` weight norm of `radauIIA2` equals `1`. -/
@[simp, grind =]
lemma radauIIA2_weightNorm : radauIIA2.weightNorm = 1 :=
  radauCollocation_weightNorm 1

/-- The `ℓ^∞` row-sum norm of `radauIIA2` equals `1`. -/
@[simp, grind =]
lemma radauIIA2_rowSumNorm : radauIIA2.rowSumNorm = 1 := by
  have hle : radauIIA2.rowSumNorm ≤ 1 := by
    rw [rowSumNorm_def, NNReal.coe_le_one]
    refine Finset.sup_le fun i _ ↦ ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_sum, NNReal.coe_one]
    simp only [coe_nnNorm, Real.norm_eq_abs, Fin.sum_univ_two]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, radauIIA2_matrix_zero_zero, radauIIA2_matrix_zero_one]
      norm_num
    · simp only [Fin.mk_one, Fin.isValue, radauIIA2_matrix_one_zero, radauIIA2_matrix_one_one]
      norm_num
  have hge : 1 ≤ radauIIA2.rowSumNorm := by
    have h1 := radauIIA2.sum_abs_matrix_le_rowSumNorm 1
    simp only [Fin.sum_univ_two, Fin.isValue, radauIIA2_matrix_one_zero,
      radauIIA2_matrix_one_one] at h1
    linarith [show |(3 / 4 : ℝ)| + |(1 / 4 : ℝ)| = 1 by norm_num]
  exact le_antisymm hle hge

/-- `radauIIA2` has a right-endpoint node (`c_1 = 1`). -/
theorem radauIIA2_hasRightEndpointNode : radauIIA2.HasRightEndpointNode :=
  Quadrature.radauRightUnitNodes_last 1

/-- `radauIIA2` is stiffly accurate. -/
theorem radauIIA2_isStifflyAccurate : radauIIA2.IsStifflyAccurate :=
  fun r ↦ congrFun (radauCollocation_last_row_eq_weights 1) r

/-- `radauIIA2` satisfies the Butcher simplifying assumption $C(2)$ (`HasStageOrder 2`). -/
theorem radauIIA2_hasStageOrder : radauIIA2.HasStageOrder 2 :=
  radauCollocation_hasStageOrder 1

/-- `radauIIA2` satisfies the Butcher simplifying assumption $B(3)$ (`HasQuadratureOrder 3`). -/
theorem radauIIA2_hasQuadratureOrder : radauIIA2.HasQuadratureOrder 3 :=
  radauCollocation_hasQuadratureOrder 1

/-- `radauIIA2` satisfies the classical order-1 Butcher condition. -/
theorem radauIIA2_isOrderOne : radauIIA2.IsOrderOne :=
  radauCollocation_isOrderOne 1

/-- `radauIIA2` satisfies the classical order-2 Butcher conditions. -/
theorem radauIIA2_isOrderTwo : radauIIA2.IsOrderTwo :=
  radauCollocation_isOrderTwo (M := 1) le_rfl

/-- `radauIIA2` satisfies the classical order-3 Butcher conditions. -/
theorem radauIIA2_isOrderThree : radauIIA2.IsOrderThree :=
  radauCollocation_isOrderThree (M := 1) le_rfl

/-- **Single-step $O(h^4)$ superconvergence of 2-stage Radau IIA**: combining stage order $C(2)$
and quadrature order $B(3)$ yields local truncation error $O(h^4)$ on `0 < h ≤ 1`. -/
theorem norm_radauIIA2_stageOut_sub_exact_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E → E} {y : ℝ → E} {t₀ h B_stage B_quad L θ : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1)
    (hy_stage : ContDiffOn ℝ 3 y (Set.Icc t₀ (t₀ + h)))
    (hy_quad : ContDiffOn ℝ 4 y (Set.Icc t₀ (t₀ + h)))
    (hode : ∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt y (f t (y t)) t)
    (hB_stage : ∀ s ∈ Set.Icc t₀ (t₀ + h),
      ‖iteratedDerivWithin 3 y (Set.Icc t₀ (t₀ + h)) s‖ ≤ B_stage)
    (hB_quad : ∀ s ∈ Set.Icc t₀ (t₀ + h),
      ‖iteratedDerivWithin 4 y (Set.Icc t₀ (t₀ + h)) s‖ ≤ B_quad)
    (hf : ∀ j : Fin 2, ∀ u v : E,
      ‖f (t₀ + h * radauIIA2Nodes j) u - f (t₀ + h * radauIIA2Nodes j) v‖ ≤ L * ‖u - v‖)
    (hL : 0 ≤ L) (hθ : θ < 1) (hstep : h * L ≤ θ)
    {Y : Fin 2 → E} (hY : radauIIA2.IsStageSolutionNonauto f t₀ h (y t₀) Y) :
    ‖radauIIA2.stageOutNonauto f t₀ h (y t₀) Y - y (t₀ + h)‖ ≤
      (B_quad / 3 + L * (1 - θ)⁻¹ * (B_stage / 2)) * h ^ 4 := by
  have hstep' : h * (collocation radauIIA2Nodes).rowSumNorm * L ≤ θ := by
    rw [← radauIIA2_def, radauIIA2_rowSumNorm, mul_one]
    exact hstep
  have hsup := norm_collocation_superconvergence_le (M := 1) (d := 2)
    injective_radauIIA2Nodes radauIIA2Nodes_mem_Icc radauIIA2_isExactOfDegree_two
    hh hh1 hy_stage hy_quad hode hB_stage hB_quad hf hL hθ hstep' hY
  have hqw : (Quadrature.interpolatoryUnitRule radauIIA2Nodes).weightNorm = 1 := by
    rw [← collocation_weightNorm_eq_interpolatoryUnitRule, ← radauIIA2_def, radauIIA2_weightNorm]
  rw [← radauIIA2_def, radauIIA2_weightNorm, hqw] at hsup
  have hfact3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
  have hfact2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
  have hmin : min (1 + 2) (2 + 1) + 1 = 4 := rfl
  rw [hmin, hfact3, hfact2] at hsup
  convert hsup using 2
  ring

end RadauIIA2

/-! ### 3-Stage Radau IIA Collocation Method -/

section RadauIIA3

/-- The 3-point Radau IIA collocation node vector
`c = ((4 - √6) / 10, (4 + √6) / 10, 1)` on `[0, 1]`. -/
@[expose] noncomputable def radauIIA3Nodes : Fin 3 → ℝ := Quadrature.radauRightUnitNodes 2

/-- Definitional unfolding of `radauIIA3Nodes`. -/
lemma radauIIA3Nodes_def :
    radauIIA3Nodes = ![(4 - Real.sqrt 6) / 10, (4 + Real.sqrt 6) / 10, 1] :=
  Quadrature.radauRightUnitNodes_two_eq

/-- First node `c_0 = (4 - √6) / 10` of `radauIIA3Nodes`. -/
@[simp, grind =]
lemma radauIIA3Nodes_zero : radauIIA3Nodes 0 = (4 - Real.sqrt 6) / 10 := by
  rw [radauIIA3Nodes_def]; rfl

/-- Second node `c_1 = (4 + √6) / 10` of `radauIIA3Nodes`. -/
@[simp, grind =]
lemma radauIIA3Nodes_one : radauIIA3Nodes 1 = (4 + Real.sqrt 6) / 10 := by
  rw [radauIIA3Nodes_def]; rfl

/-- Third node `c_2 = 1` of `radauIIA3Nodes`. -/
@[simp, grind =]
lemma radauIIA3Nodes_two : radauIIA3Nodes 2 = 1 :=
  Quadrature.radauRightUnitNodes_last 2

/-- The 3-point Radau IIA nodes are strictly increasing (`c_0 < c_1 < c_2`). -/
theorem strictMono_radauIIA3Nodes : StrictMono radauIIA3Nodes :=
  Quadrature.strictMono_radauRightUnitNodes 2

/-- The 3-point Radau IIA nodes are pairwise distinct. -/
theorem injective_radauIIA3Nodes : Function.Injective radauIIA3Nodes :=
  Quadrature.injective_radauRightUnitNodes 2

/-- Every 3-point Radau IIA node belongs to `[0, 1]`. -/
theorem radauIIA3Nodes_mem_Icc (j : Fin 3) : radauIIA3Nodes j ∈ Set.Icc (0 : ℝ) 1 :=
  Quadrature.radauRightUnitNodes_mem_Icc 2 j

/-- The 3-stage Radau IIA collocation Runge–Kutta Butcher tableau (`s = 3`, $C(3)$, $B(5)$,
order 3). -/
@[expose] noncomputable def radauIIA3 : ButcherTableau 3 := radauCollocation 2

/-- Definitional unfolding of `radauIIA3`. -/
lemma radauIIA3_def : radauIIA3 = collocation radauIIA3Nodes := rfl

/-- The interpolatory unit quadrature rule on `radauIIA3Nodes` is exact of degree `4` ($B(5)$). -/
theorem radauIIA3_isExactOfDegree_four :
    (Quadrature.interpolatoryUnitRule radauIIA3Nodes).IsExactOfDegree 4 :=
  Quadrature.isExactOfDegree_radauRightUnitRule 2

/-- Exact quadrature weight vector `b = ((16 - √6) / 36, (16 + √6) / 36, 1 / 9)` of `radauIIA3`. -/
theorem radauIIA3_weights :
    radauIIA3.weights = ![(16 - Real.sqrt 6) / 36, (16 + Real.sqrt 6) / 36, 1 / 9] :=
  (radauCollocation_weights_eq_radauRightUnitRule 2).trans Quadrature.radauRightUnitRule_two_weights

/-- `radauIIA3` has a right-endpoint node (`c_2 = 1`). -/
theorem radauIIA3_hasRightEndpointNode : radauIIA3.HasRightEndpointNode :=
  Quadrature.radauRightUnitNodes_last 2

/-- `radauIIA3` is stiffly accurate. -/
theorem radauIIA3_isStifflyAccurate : radauIIA3.IsStifflyAccurate :=
  fun r ↦ congrFun (radauCollocation_last_row_eq_weights 2) r

/-- `radauIIA3` satisfies the Butcher simplifying assumption $C(3)$ (`HasStageOrder 3`). -/
theorem radauIIA3_hasStageOrder : radauIIA3.HasStageOrder 3 :=
  radauCollocation_hasStageOrder 2

/-- `radauIIA3` satisfies the Butcher simplifying assumption $B(5)$ (`HasQuadratureOrder 5`). -/
theorem radauIIA3_hasQuadratureOrder : radauIIA3.HasQuadratureOrder 5 :=
  radauCollocation_hasQuadratureOrder 2

/-- `radauIIA3` satisfies the classical order-1 Butcher condition. -/
theorem radauIIA3_isOrderOne : radauIIA3.IsOrderOne :=
  radauCollocation_isOrderOne 2

/-- `radauIIA3` satisfies the classical order-2 Butcher conditions. -/
theorem radauIIA3_isOrderTwo : radauIIA3.IsOrderTwo :=
  radauCollocation_isOrderTwo (M := 2) (by omega)

/-- `radauIIA3` satisfies the classical order-3 Butcher conditions. -/
theorem radauIIA3_isOrderThree : radauIIA3.IsOrderThree :=
  radauCollocation_isOrderThree (M := 2) (by omega)

end RadauIIA3

end ButcherTableau
