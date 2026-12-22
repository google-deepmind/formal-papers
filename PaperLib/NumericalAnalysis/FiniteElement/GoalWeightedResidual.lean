module

public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Goal-Weighted Residual Error Estimation, ERM Polarization, and Ball Mollifiers

Domain-agnostic Layer 3 infrastructure for dual-weighted residual (DWR) error estimation, element
residual method (ERM) parallelogram decompositions, and radial ball step-function mollifiers:
primal–dual DWR Lagrangian & variational stationarity (`HasDerivAt`/`HasFDerivAt`), linear weak
residual & Galerkin orthogonality collapse / enriched-space projection, sharp nonlinear quadratic
DWR remainder bounds, coupled split two-space DWR Lagrangian, symmetric/scaled parallelogram
identities & local ERM flux cancellation, radial ball step-function mollifier convergence as
`σ → 0+`, and active `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)`, `ℝ`, and
`EuclideanSpace ℝ (Fin 3)`.

## Main declarations

* Definitions: `ContinuousLinearMap.dwrLagrangian`, `ContinuousLinearMap.weakResidual`,
  `ContinuousLinearMap.dwrRemainder`, `ContinuousLinearMap.coupledDwrLagrangian`,
  `ContinuousLinearMap.ermGoalIndicator`, `MeasureTheory.ballStepMollifier`.
* Stationarity & linear DWR: `forall_deriv_dwrLagrangian_primal_eq_zero_iff`,
  `forall_deriv_dwrLagrangian_dual_eq_zero_iff`,
  `forall_deriv_dwrLagrangian_primal_of_hasFDerivAt_iff`,
  `deriv_dwrLagrangian_weakResidual_eq_zero_iff`, `dwr_linear_error_eq_bilinear`,
  `dwr_linear_error_eq_weakResidual`, `galerkin_orthogonality_sub_right`,
  `dwr_linear_error_eq_weakResidual_sub`, `dwr_equal_space_collapse`,
  `weakResidual_enriched_projection`, `abs_weakResidual_le_sum`,
  `IsCoercive.dwr_error_solutionOfFunctional_sub_galerkinSolution`,
  `IsCoercive.dwr_equal_space_collapse_galerkinSolution`,
  `IsCoercive.weakResidual_galerkinSolution_sub_galerkinProjector`.
* Nonlinear, coupled & ERM: `dwr_nonlinear_error_eq`, `abs_sub_dwrLagrangian_le_half_mul_sq`,
  `abs_dwr_nonlinear_remainder_le`, `abs_dwr_linear_goal_nonlinear_res_remainder_le`,
  `forall_deriv_coupledDwrLagrangian_eq_zero_iff`, `dwr_coupled_linear_error_eq`,
  `parallelogram_eq`, `parallelogram_scaled_eq`, `abs_apply_le_sqrt_mul_sqrt`,
  `parallelogram_sum_eq`, `dwr_goal_error_eq_sum_ermGoalIndicator`,
  `ermGoalIndicator_eq_residual_add_flux`, `sum_ermGoalIndicator_eq_sum_residual_of_flux_cancel`,
  `abs_sum_ermGoalIndicator_le`.
* Mollifiers & witnesses: `measureReal_closedBall_pos`, `hasCompactSupport_ballStepMollifier`,
  `integrable_ballStepMollifier`, `integral_ballStepMollifier`, `integral_ballStepMollifier_mul`,
  `abs_integral_ballStepMollifier_mul_le_of_bound`, `abs_integral_ballStepMollifier_mul_le_l1`,
  `abs_integral_ballStepMollifier_mul_le_l2`, `tendsto_integral_ballStepMollifier_nhdsWithin_zero`,
  `tendsto_sum_integral_ballStepMollifier_nhdsWithin_zero`,
  `exists_dwr_collapse_vs_enriched_witness`, `exists_dwr_nonlinear_quadratic_sharpness_witness`,
  `ballStepMollifier_real_witness`, `ballStepMollifier_fin_three_witness`.
-/

public section
noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace ContinuousLinearMap

/-! ### 1. Primal–Dual DWR Lagrangian and Variational Stationarity -/

section DwrLagrangian
variable {V W : Type*}
/-- Generic primal–dual **DWR Lagrangian** `L(u, w) = J(u) + res(u, w)`. -/
def dwrLagrangian (J : V → ℝ) (res : V → W → ℝ) (u : V) (w : W) : ℝ := J u + res u w

/-- Definitional unfolding of `ContinuousLinearMap.dwrLagrangian`. -/
theorem dwrLagrangian_def (J : V → ℝ) (res : V → W → ℝ) (u : V) (w : W) :
    dwrLagrangian J res u w = J u + res u w := by rfl

/-- Evaluating `dwrLagrangian` with zero goal functional reduces to `res u w`. -/
@[simp, grind =] theorem dwrLagrangian_zero_goal (res : V → W → ℝ) (u : V) (w : W) :
    dwrLagrangian 0 res u w = res u w := by simp [dwrLagrangian_def]

/-- Evaluating `dwrLagrangian` with zero residual reduces to `J u`. -/
@[simp, grind =] theorem dwrLagrangian_zero_res (J : V → ℝ) (u : V) (w : W) :
    dwrLagrangian J 0 u w = J u := by simp [dwrLagrangian_def]

/-- Subtracting `J u` from `dwrLagrangian J res u w` recovers `res u w`. -/
@[simp, grind =] theorem dwrLagrangian_sub_goal (J : V → ℝ) (res : V → W → ℝ) (u : V) (w : W) :
    dwrLagrangian J res u w - J u = res u w := by simp [dwrLagrangian_def]

/-- When `res u w = 0`, the DWR Lagrangian coincides with the goal value `J u`. -/
theorem dwrLagrangian_eq_goal_of_res_eq_zero {J : V → ℝ} {res : V → W → ℝ} {u : V} {w : W}
    (hres : res u w = 0) : dwrLagrangian J res u w = J u := by simp [dwrLagrangian_def, hres]

private lemma hasDerivAt_affine_real (a b : ℝ) : HasDerivAt (fun t : ℝ ↦ a + t * b) b 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a

/-- Dual first-variation stationarity w.r.t. `w + t • z` recovers `res u z = 0`. -/
theorem forall_deriv_dwrLagrangian_dual_eq_zero_iff [AddCommGroup W] [Module ℝ W]
    (J : V → ℝ) (res : V → W →ₗ[ℝ] ℝ) (u : V) (w : W) :
    (∀ z : W, deriv (fun t : ℝ ↦ dwrLagrangian J (fun x y ↦ res x y) u (w + t • z)) 0 = 0) ↔
      ∀ z : W, res u z = 0 := by
  refine forall_congr' fun z ↦ ?_
  have hf : (fun t : ℝ ↦ dwrLagrangian J (fun x y ↦ res x y) u (w + t • z)) =
      fun t : ℝ ↦ (J u + res u w) + t * res u z := by
    ext t; simp only [dwrLagrangian_def, map_add, map_smul, smul_eq_mul]; ring
  rw [hf, (hasDerivAt_affine_real (J u + res u w) (res u z)).deriv]
end DwrLagrangian

section DwrStationarity
variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
/-- Directional derivative of `dwrLagrangian J res (u + t • v) w` at `t = 0`. -/
theorem hasDerivAt_dwrLagrangian_primal {J : V → ℝ} {res : V → W → ℝ} {u v : V} {w : W}
    {dJ dRes : ℝ} (hJ : HasDerivAt (fun t : ℝ ↦ J (u + t • v)) dJ 0)
    (hRes : HasDerivAt (fun t : ℝ ↦ res (u + t • v) w) dRes 0) :
    HasDerivAt (fun t : ℝ ↦ dwrLagrangian J res (u + t • v) w) (dJ + dRes) 0 := hJ.fun_add hRes

/-- Primal first-variation stationarity: `d/dt L(u + t • v, w)|_{t=0} = 0 ↔ dRes = -dJ`. -/
theorem deriv_dwrLagrangian_primal_eq_zero_iff {J : V → ℝ} {res : V → W → ℝ} {u v : V} {w : W}
    {dJ dRes : ℝ} (hJ : HasDerivAt (fun t : ℝ ↦ J (u + t • v)) dJ 0)
    (hRes : HasDerivAt (fun t : ℝ ↦ res (u + t • v) w) dRes 0) :
    deriv (fun t : ℝ ↦ dwrLagrangian J res (u + t • v) w) 0 = 0 ↔ dRes = -dJ := by
  rw [(hasDerivAt_dwrLagrangian_primal hJ hRes).deriv]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Universal primal stationarity characterizes the dual problem `D_u res(u; v, w) = -DJ(u)(v)`. -/
theorem forall_deriv_dwrLagrangian_primal_eq_zero_iff {J : V → ℝ} {res : V → W → ℝ} {u : V} {w : W}
    {dJ dRes : V → ℝ} (hJ : ∀ v : V, HasDerivAt (fun t : ℝ ↦ J (u + t • v)) (dJ v) 0)
    (hRes : ∀ v : V, HasDerivAt (fun t : ℝ ↦ res (u + t • v) w) (dRes v) 0) :
    (∀ v : V, deriv (fun t : ℝ ↦ dwrLagrangian J res (u + t • v) w) 0 = 0) ↔
      ∀ v : V, dRes v = -dJ v :=
  forall_congr' fun v ↦ deriv_dwrLagrangian_primal_eq_zero_iff (hJ v) (hRes v)
end DwrStationarity

section DwrStationarityFrechet
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- Fréchet-derivative characterization of primal stationarity (`dRes = -dJ`). -/
theorem forall_deriv_dwrLagrangian_primal_of_hasFDerivAt_iff {J : V → ℝ} {res : V → W → ℝ}
    {u : V} {w : W} {dJ dRes : StrongDual ℝ V}
    (hJ : HasFDerivAt J dJ u) (hRes : HasFDerivAt (fun x ↦ res x w) dRes u) :
    (∀ v : V, deriv (fun t : ℝ ↦ dwrLagrangian J res (u + t • v) w) 0 = 0) ↔ dRes = -dJ := by
  have hline (v : V) : HasDerivAt (fun t : ℝ ↦ u + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  have hJ' (v : V) : HasDerivAt (fun t : ℝ ↦ J (u + t • v)) (dJ v) 0 := by
    have h0 : HasFDerivAt J dJ (u + (0 : ℝ) • v) := by simpa using hJ
    exact h0.comp_hasDerivAt 0 (hline v)
  have hR' (v : V) : HasDerivAt (fun t : ℝ ↦ res (u + t • v) w) (dRes v) 0 := by
    have h0 : HasFDerivAt (fun x ↦ res x w) dRes (u + (0 : ℝ) • v) := by simpa using hRes
    exact h0.comp_hasDerivAt 0 (hline v)
  rw [forall_deriv_dwrLagrangian_primal_eq_zero_iff hJ' hR']
  exact ⟨fun h ↦ ext fun v ↦ by simpa using h v, fun h v ↦ by simp [h]⟩
end DwrStationarityFrechet

/-! ### 2. Linear Weak Residual, Exact DWR Identity, and Galerkin Orthogonality Collapse -/

section LinearDwr
variable {U V : Type*} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
/-- The **weak residual functional** `R(u) = ℓ - B u` in `StrongDual ℝ V`. -/
def weakResidual (B : U →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V) (u : U) : StrongDual ℝ V := ℓ - B u

/-- Definitional unfolding of `ContinuousLinearMap.weakResidual`. -/
theorem weakResidual_def (B : U →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V) (u : U) :
    weakResidual B ℓ u = ℓ - B u := by rfl

/-- Evaluation formula `weakResidual B ℓ u v = ℓ v - B u v`. -/
@[simp, grind =] theorem weakResidual_apply (B : U →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V)
    (u : U) (v : V) : weakResidual B ℓ u v = ℓ v - B u v := by rfl

/-- Evaluating `weakResidual` at `u = 0` yields the forcing functional `ℓ`. -/
@[simp, grind =] theorem weakResidual_zero_trial (B : U →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V) :
    weakResidual B ℓ 0 = ℓ := by ext v; simp [weakResidual_apply]

/-- When `B u v = ℓ v`, the weak residual at `u_h` equals `B (u - u_h) v`. -/
theorem weakResidual_eq_sub_of_exact (B : U →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V)
    {u u_h : U} {v : V} (hexact : B u v = ℓ v) : weakResidual B ℓ u_h v = B (u - u_h) v := by
  rw [weakResidual_apply, ← hexact, map_sub, sub_apply]

/-- Primal stationarity of `J u + (ℓ w - B u w)` recovers the adjoint equation `B v w = J v`. -/
theorem deriv_dwrLagrangian_weakResidual_eq_zero_iff (B : U →L[ℝ] V →L[ℝ] ℝ)
    (ℓ : StrongDual ℝ V) (J : StrongDual ℝ U) (u : U) (w : V) :
    (∀ v : U, deriv (fun t : ℝ ↦
        dwrLagrangian J (fun x y ↦ weakResidual B ℓ x y) (u + t • v) w) 0 = 0) ↔
      ∀ v : U, B v w = J v := by
  have hJ (v : U) : HasDerivAt (fun t : ℝ ↦ J (u + t • v)) (J v) 0 := by
    have hf : (fun t : ℝ ↦ J (u + t • v)) = fun t : ℝ ↦ J u + t * J v := by
      ext t; simp [map_add, map_smul, smul_eq_mul]
    rw [hf]; exact hasDerivAt_affine_real (J u) (J v)
  have hR (v : U) : HasDerivAt (fun t : ℝ ↦ weakResidual B ℓ (u + t • v) w) (-(B v w)) 0 := by
    have hf : (fun t : ℝ ↦ weakResidual B ℓ (u + t • v) w) =
        fun t : ℝ ↦ (ℓ w - B u w) + t * (-(B v w)) := by
      ext t; simp only [weakResidual_apply, map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
      ring
    rw [hf]; exact hasDerivAt_affine_real (ℓ w - B u w) (-(B v w))
  rw [forall_deriv_dwrLagrangian_primal_eq_zero_iff hJ hR]
  exact forall_congr' fun v ↦ ⟨fun h ↦ neg_inj.mp h, fun h ↦ by rw [h]⟩

/-- **Exact linear DWR error identity (bilinear form)**: `J (u - u_h) = B (u - u_h) w`. -/
theorem dwr_linear_error_eq_bilinear (B : U →L[ℝ] V →L[ℝ] ℝ) (J : StrongDual ℝ U)
    {w : V} (hdual : ∀ v : U, B v w = J v) (u u_h : U) :
    J (u - u_h) = B (u - u_h) w := (hdual (u - u_h)).symm

/-- **Exact linear DWR error identity (residual form)**: `J (u - u_h) = weakResidual B ℓ u_h w`. -/
theorem dwr_linear_error_eq_weakResidual (B : U →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V)
    (J : StrongDual ℝ U) {u : U} {w : V} (hprimal : B u w = ℓ w)
    (hdual : ∀ v : U, B v w = J v) (u_h : U) : J (u - u_h) = weakResidual B ℓ u_h w := by
  rw [dwr_linear_error_eq_bilinear B J hdual u u_h, weakResidual_eq_sub_of_exact B ℓ hprimal]

/-- **Galerkin orthogonality shift**: `B (u - u_h) w = B (u - u_h) (w - w_h)` for `w_h ∈ V_h`. -/
theorem galerkin_orthogonality_sub_right (B : U →L[ℝ] V →L[ℝ] ℝ) (V_h : Submodule ℝ V)
    {u u_h : U} (horth : ∀ v_h ∈ V_h, B (u - u_h) v_h = 0)
    (w : V) {w_h : V} (hw_h : w_h ∈ V_h) : B (u - u_h) w = B (u - u_h) (w - w_h) := by
  rw [(B (u - u_h)).map_sub, horth w_h hw_h, sub_zero]

/-- **Weak residual orthogonality shift** subtracting any `w_h ∈ V_h` from `w`. -/
theorem weakResidual_sub_of_galerkin_orth (B : U →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V)
    (V_h : Submodule ℝ V) {u_h : U} (horth : ∀ v_h ∈ V_h, weakResidual B ℓ u_h v_h = 0)
    (w : V) {w_h : V} (hw_h : w_h ∈ V_h) :
    weakResidual B ℓ u_h w = weakResidual B ℓ u_h (w - w_h) := by
  rw [(weakResidual B ℓ u_h).map_sub, horth w_h hw_h, sub_zero]

/-- **DWR error identity with dual test-space subtraction** for every `w_h ∈ V_h`. -/
theorem dwr_linear_error_eq_weakResidual_sub (B : U →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V)
    (J : StrongDual ℝ U) (V_h : Submodule ℝ V) {u u_h : U} {w : V}
    (hprimal : ∀ v : V, B u v = ℓ v) (hdual : ∀ v : U, B v w = J v)
    (horth : ∀ v_h ∈ V_h, B (u - u_h) v_h = 0) {w_h : V} (hw_h : w_h ∈ V_h) :
    J (u - u_h) = weakResidual B ℓ u_h (w - w_h) := by
  rw [dwr_linear_error_eq_bilinear B J hdual u u_h,
    galerkin_orthogonality_sub_right B V_h horth w hw_h,
    ← weakResidual_eq_sub_of_exact B ℓ (hprimal (w - w_h))]

/-- **Equal-space DWR collapse**: evaluating residual and error pairing at `w_h ∈ V_h` gives `0`. -/
theorem dwr_equal_space_collapse (B : U →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V)
    (V_h : Submodule ℝ V) {u u_h : U} (hprimal : ∀ v_h ∈ V_h, B u v_h = ℓ v_h)
    (horth : ∀ v_h ∈ V_h, B (u - u_h) v_h = 0) {w_h : V} (hw_h : w_h ∈ V_h) :
    weakResidual B ℓ u_h w_h = 0 ∧ B (u - u_h) w_h = 0 :=
  ⟨by rw [weakResidual_eq_sub_of_exact B ℓ (hprimal w_h hw_h), horth w_h hw_h], horth w_h hw_h⟩

/-- **Enriched-space projection residual** isolating `w_fine - P w_fine` for `P w_fine ∈ V_h`. -/
theorem weakResidual_enriched_projection (B : U →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V)
    (V_h : Submodule ℝ V) {u_h : U} (horth : ∀ v_h ∈ V_h, weakResidual B ℓ u_h v_h = 0)
    (P : V → V) (w_fine : V) (hP : P w_fine ∈ V_h) :
    weakResidual B ℓ u_h w_fine = ℓ (w_fine - P w_fine) - B u_h (w_fine - P w_fine) := by
  rw [weakResidual_sub_of_galerkin_orth B ℓ V_h horth w_fine hP, weakResidual_apply]

/-- **Elementwise additive DWR upper bound** over `s : Finset ι`. -/
theorem abs_weakResidual_le_sum {ι : Type*} (s : Finset ι)
    (B : U →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V) (V_h : Submodule ℝ V) (r : ι → V → ℝ) {u_h : U}
    (hdecomp : ∀ v : V, weakResidual B ℓ u_h v = ∑ K ∈ s, r K v)
    (horth : ∀ v_h ∈ V_h, weakResidual B ℓ u_h v_h = 0) (w : V) {w_h : V} (hw_h : w_h ∈ V_h) :
    |weakResidual B ℓ u_h w| ≤ ∑ K ∈ s, |r K (w - w_h)| := by
  rw [weakResidual_sub_of_galerkin_orth B ℓ V_h horth w hw_h, hdecomp (w - w_h)]
  exact Finset.abs_sum_le_sum_abs _ _
end LinearDwr
end ContinuousLinearMap

namespace IsCoercive
section CoerciveDwr
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {B : V →L[ℝ] V →L[ℝ] ℝ}
/-- Equal-space DWR collapse for coercive Galerkin solutions on `W`. -/
theorem dwr_equal_space_collapse_galerkinSolution (hB : IsCoercive B) (W : Submodule ℝ V)
    [CompleteSpace W] (ℓ J : StrongDual ℝ V) :
    ContinuousLinearMap.weakResidual B ℓ (hB.galerkinSolution W ℓ)
      (hB.flip.galerkinSolution W J) = 0 := by
  rw [ContinuousLinearMap.weakResidual_apply,
    hB.apply_galerkinSolution_eq W ℓ (hB.flip.galerkinSolution W J).property, sub_self]

/-- Enriched-space Galerkin projector DWR residual on `W`. -/
theorem weakResidual_galerkinSolution_sub_galerkinProjector (hB : IsCoercive B)
    (W : Submodule ℝ V) [CompleteSpace W] (ℓ : StrongDual ℝ V) (w_fine : V) :
    ContinuousLinearMap.weakResidual B ℓ (hB.galerkinSolution W ℓ) w_fine =
      ContinuousLinearMap.weakResidual B ℓ (hB.galerkinSolution W ℓ)
        (w_fine - hB.galerkinProjector W w_fine) := by
  refine ContinuousLinearMap.weakResidual_sub_of_galerkin_orth B ℓ W (fun v_h hv_h ↦ ?_) w_fine
    (hB.galerkinProjector_mem W w_fine)
  rw [ContinuousLinearMap.weakResidual_apply, hB.apply_galerkinSolution_eq W ℓ hv_h, sub_self]
variable [CompleteSpace V]
/-- **Coercive Hilbert-space DWR error identity** with `w = hB.flip.solutionOfFunctional J`. -/
theorem dwr_error_solutionOfFunctional_sub_galerkinSolution (hB : IsCoercive B)
    (W : Submodule ℝ V) [CompleteSpace W] (ℓ J : StrongDual ℝ V) {w_h : V} (hw_h : w_h ∈ W) :
    J (hB.solutionOfFunctional ℓ - hB.galerkinSolution W ℓ) =
      ContinuousLinearMap.weakResidual B ℓ (hB.galerkinSolution W ℓ)
        (hB.flip.solutionOfFunctional J - w_h) :=
  ContinuousLinearMap.dwr_linear_error_eq_weakResidual_sub B ℓ J W
    (fun v ↦ hB.apply_solutionOfFunctional_eq ℓ v)
    (fun v ↦ by simpa only [ContinuousLinearMap.flip_apply] using
      hB.flip.apply_solutionOfFunctional_eq J v)
    (fun _ hv_h ↦ hB.apply_solutionOfFunctional_sub_galerkinSolution_eq_zero W ℓ hv_h) hw_h
end CoerciveDwr
end IsCoercive

namespace ContinuousLinearMap

/-! ### 3. Nonlinear DWR Remainder and Sharp Quadratic Error Bounds -/

section NonlinearDwr
variable {V W : Type*}
/-- The **nonlinear DWR remainder** `(J u - J u_h) - res u_h w`. -/
def dwrRemainder (J : V → ℝ) (res : V → W → ℝ) (u u_h : V) (w : W) : ℝ := (J u - J u_h) - res u_h w

/-- Definitional unfolding of `ContinuousLinearMap.dwrRemainder`. -/
theorem dwrRemainder_def (J : V → ℝ) (res : V → W → ℝ) (u u_h : V) (w : W) :
    dwrRemainder J res u u_h w = (J u - J u_h) - res u_h w := by rfl

/-- Evaluating `dwrRemainder` on equal arguments `u = u_h` yields `-res u w`. -/
@[simp, grind =] theorem dwrRemainder_self (J : V → ℝ) (res : V → W → ℝ) (u : V) (w : W) :
    dwrRemainder J res u u w = -res u w := by simp [dwrRemainder_def]

/-- Exact algebraic splitting `J u - J u_h = res u_h w + dwrRemainder J res u u_h w`. -/
theorem dwr_nonlinear_error_split (J : V → ℝ) (res : V → W → ℝ) (u u_h : V) (w : W) :
    J u - J u_h = res u_h w + dwrRemainder J res u u_h w := by rw [dwrRemainder_def]; ring

/-- When `res u w = 0`, `dwrRemainder J res u u_h w = L(u, w) - L(u_h, w)`. -/
theorem dwrRemainder_eq_sub_dwrLagrangian {J : V → ℝ} {res : V → W → ℝ} {u u_h : V} {w : W}
    (hres : res u w = 0) :
    dwrRemainder J res u u_h w = dwrLagrangian J res u w - dwrLagrangian J res u_h w := by
  rw [dwrRemainder_def, dwrLagrangian_def, dwrLagrangian_def, hres]; ring

/-- Exact nonlinear DWR error identity when `res u w = 0`. -/
theorem dwr_nonlinear_error_eq {J : V → ℝ} {res : V → W → ℝ} {u : V} {w : W}
    (hres : res u w = 0) (u_h : V) :
    J u - J u_h = res u_h w + (dwrLagrangian J res u w - dwrLagrangian J res u_h w) := by
  rw [← dwrRemainder_eq_sub_dwrLagrangian hres]; exact dwr_nonlinear_error_split J res u u_h w
end NonlinearDwr

section NonlinearDwrBound
private lemma sub_le_half_of_hasDerivAt_le {φ φ' : ℝ → ℝ} {K : ℝ}
    (hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t)
    (hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ' t ≤ K * t) : φ 1 - φ 0 ≤ K / 2 := by
  have hcont : ContinuousOn φ (Set.Icc 0 1) :=
    fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt
  have hquad (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (K / 2) * s ^ 2) (K * t) t := by
    convert (hasDerivAt_pow 2 t).const_mul (K / 2) using 1; ring
  let g : ℝ → ℝ := fun t ↦ φ t - (K / 2) * t ^ 2
  have hg (t : ℝ) (ht : t ∈ interior (Set.Icc (0 : ℝ) 1)) : HasDerivAt g (φ' t - K * t) t :=
    (hφ t (interior_subset ht)).fun_sub (hquad t)
  have hanti : AntitoneOn g (Set.Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (hcont.sub ((continuousOn_pow 2).const_mul (K / 2)))
      (fun t ht ↦ (hg t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by rw [(hg t ht).deriv]; linarith [hbd t (interior_subset ht)])
  have hle := hanti (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  simp only [g, one_pow, mul_one, zero_pow two_ne_zero, mul_zero, sub_zero] at hle; linarith
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- **Sharp quadratic bound on the DWR Lagrangian increment** via 1D monotonicity. -/
theorem abs_sub_dwrLagrangian_le_half_mul_sq {J : V → ℝ} {res : V → W → ℝ} {u u_h : V} {w : W}
    {φ' : ℝ → ℝ} {M : ℝ} (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ dwrLagrangian J res (u + s • (u_h - u)) w) (φ' t) t)
    (hlip : ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ' t| ≤ M * t * ‖u - u_h‖ ^ 2) :
    |dwrLagrangian J res u w - dwrLagrangian J res u_h w| ≤ (M / 2) * ‖u - u_h‖ ^ 2 := by
  let K : ℝ := M * ‖u - u_h‖ ^ 2
  have hK (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : |φ' t| ≤ K * t := by
    simpa [K, mul_assoc, mul_comm, mul_left_comm] using hlip t ht
  have hup := sub_le_half_of_hasDerivAt_le hderiv fun t ht ↦ (le_abs_self _).trans (hK t ht)
  have hlo := sub_le_half_of_hasDerivAt_le (K := K) (φ' := fun t ↦ -φ' t)
    (fun t ht ↦ (hderiv t ht).fun_neg) (fun t ht ↦ (neg_le_abs _).trans (hK t ht))
  have h1 : |dwrLagrangian J res (u + (1 : ℝ) • (u_h - u)) w -
      dwrLagrangian J res (u + (0 : ℝ) • (u_h - u)) w| ≤ K / 2 := abs_le.mpr ⟨by linarith, hup⟩
  rw [zero_smul, add_zero, one_smul, add_sub_cancel, abs_sub_comm] at h1
  simpa [K, div_mul_eq_mul_div, mul_div_assoc] using h1

/-- **Quadratic nonlinear DWR remainder bound (Fréchet form)**: if `res u w = 0`, `dRes u = -dJ u`,
and `dJ`, `dRes` are `M_J`- and `M_R`-Lipschitz from `u` along `u + t • (u_h - u)`, then
`|dwrRemainder J res u u_h w| ≤ ((M_J + M_R) / 2) * ‖u - u_h‖ ^ 2`. -/
theorem abs_dwr_nonlinear_remainder_le {J : V → ℝ} {res : V → W → ℝ} {u u_h : V} {w : W}
    {dJ dRes : V → StrongDual ℝ V} {M_J M_R : ℝ} (hres : res u w = 0) (hdual : dRes u = -dJ u)
    (hJ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasFDerivAt J (dJ (u + t • (u_h - u))) (u + t • (u_h - u)))
    (hR : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasFDerivAt (fun x ↦ res x w) (dRes (u + t • (u_h - u))) (u + t • (u_h - u)))
    (hlipJ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖dJ (u + t • (u_h - u)) - dJ u‖ ≤ M_J * ‖(u + t • (u_h - u)) - u‖)
    (hlipR : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖dRes (u + t • (u_h - u)) - dRes u‖ ≤ M_R * ‖(u + t • (u_h - u)) - u‖) :
    |dwrRemainder J res u u_h w| ≤ ((M_J + M_R) / 2) * ‖u - u_h‖ ^ 2 := by
  rw [dwrRemainder_eq_sub_dwrLagrangian hres]
  refine abs_sub_dwrLagrangian_le_half_mul_sq
    (φ' := fun t ↦ (dJ (u + t • (u_h - u)) + dRes (u + t • (u_h - u))) (u_h - u))
    (fun t ht ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ u + s • (u_h - u)) (u_h - u) t := by
        simpa using ((hasDerivAt_id t).smul_const (u_h - u)).const_add u
      exact ((hJ t ht).fun_add (hR t ht)).comp_hasDerivAt t hline) (fun t ht ↦ ?_)
  have hc : dJ (u + t • (u_h - u)) + dRes (u + t • (u_h - u)) =
      (dJ (u + t • (u_h - u)) - dJ u) + (dRes (u + t • (u_h - u)) - dRes u) := by rw [hdual]; abel
  have hpt : ‖(u + t • (u_h - u)) - u‖ = t * ‖u - u_h‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1, norm_sub_rev]
  have hop : ‖dJ (u + t • (u_h - u)) + dRes (u + t • (u_h - u))‖ ≤
      (M_J + M_R) * t * ‖u - u_h‖ := by
    rw [hc]; have h1 := hlipJ t ht; have h2 := hlipR t ht; rw [hpt] at h1 h2
    linarith [norm_add_le (dJ (u + t • (u_h - u)) - dJ u) (dRes (u + t • (u_h - u)) - dRes u)]
  calc |(dJ (u + t • (u_h - u)) + dRes (u + t • (u_h - u))) (u_h - u)|
      ≤ ‖dJ (u + t • (u_h - u)) + dRes (u + t • (u_h - u))‖ * ‖u_h - u‖ :=
        (dJ (u + t • (u_h - u)) + dRes (u + t • (u_h - u))).le_opNorm (u_h - u)
    _ ≤ (M_J + M_R) * t * ‖u - u_h‖ ^ 2 := by
        rw [norm_sub_rev u_h u]
        exact (mul_le_mul_of_nonneg_right hop (norm_nonneg _)).trans_eq (by ring)

/-- **Linear-goal, nonlinear-residual quadratic remainder bound** (`M_J = 0`). -/
theorem abs_dwr_linear_goal_nonlinear_res_remainder_le (J : StrongDual ℝ V)
    {res : V → W → ℝ} {u u_h : V} {w : W} {dRes : V → StrongDual ℝ V} {M_R : ℝ}
    (hres : res u w = 0) (hdual : dRes u = -J)
    (hR : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasFDerivAt (fun x ↦ res x w) (dRes (u + t • (u_h - u))) (u + t • (u_h - u)))
    (hlipR : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖dRes (u + t • (u_h - u)) - dRes u‖ ≤ M_R * ‖(u + t • (u_h - u)) - u‖) :
    |J (u - u_h) - res u_h w| ≤ (M_R / 2) * ‖u - u_h‖ ^ 2 := by
  simpa [dwrRemainder_def, map_sub] using abs_dwr_nonlinear_remainder_le (J := J) (res := res)
    (dJ := fun _ ↦ J) (dRes := dRes) (M_J := 0) (M_R := M_R) hres hdual (fun _ _ ↦ J.hasFDerivAt)
    hR (fun _ _ ↦ by simp) hlipR
end NonlinearDwrBound

/-! ### 4. Coupled / Split Two-Space DWR Lagrangian -/

section CoupledDwr
variable {V₁ V₂ : Type*}
/-- Coupled two-space DWR Lagrangian `J₁ u₁ + J₂ u₂ + g u₂ w₁ - r₁ u₁ w₁ - r₂ u₂ w₂`. -/
def coupledDwrLagrangian (J₁ : V₁ → ℝ) (J₂ : V₂ → ℝ) (r₁ : V₁ → V₁ → ℝ) (r₂ : V₂ → V₂ → ℝ)
    (g : V₂ → V₁ → ℝ) (u₁ : V₁) (u₂ : V₂) (w₁ : V₁) (w₂ : V₂) : ℝ :=
  J₁ u₁ + J₂ u₂ + g u₂ w₁ - r₁ u₁ w₁ - r₂ u₂ w₂

/-- Definitional unfolding of `ContinuousLinearMap.coupledDwrLagrangian`. -/
theorem coupledDwrLagrangian_def (J₁ : V₁ → ℝ) (J₂ : V₂ → ℝ) (r₁ : V₁ → V₁ → ℝ) (r₂ : V₂ → V₂ → ℝ)
    (g : V₂ → V₁ → ℝ) (u₁ : V₁) (u₂ : V₂) (w₁ : V₁) (w₂ : V₂) :
    coupledDwrLagrangian J₁ J₂ r₁ r₂ g u₁ u₂ w₁ w₂ =
      J₁ u₁ + J₂ u₂ + g u₂ w₁ - r₁ u₁ w₁ - r₂ u₂ w₂ := by rfl

/-- With zero coupling `g = 0`, `coupledDwrLagrangian` splits into two uncoupled terms. -/
@[simp, grind =] theorem coupledDwrLagrangian_zero_coupling (J₁ : V₁ → ℝ) (J₂ : V₂ → ℝ)
    (r₁ : V₁ → V₁ → ℝ) (r₂ : V₂ → V₂ → ℝ) (u₁ : V₁) (u₂ : V₂) (w₁ : V₁) (w₂ : V₂) :
    coupledDwrLagrangian J₁ J₂ r₁ r₂ 0 u₁ u₂ w₁ w₂ =
      (J₁ u₁ - r₁ u₁ w₁) + (J₂ u₂ - r₂ u₂ w₂) := by
  simp only [coupledDwrLagrangian_def, Pi.zero_apply]; ring

/-- `coupledDwrLagrangian` coincides with `dwrLagrangian` on `V₁ × V₂`. -/
theorem coupledDwrLagrangian_eq_dwrLagrangian (J₁ : V₁ → ℝ) (J₂ : V₂ → ℝ)
    (r₁ : V₁ → V₁ → ℝ) (r₂ : V₂ → V₂ → ℝ) (g : V₂ → V₁ → ℝ)
    (u₁ : V₁) (u₂ : V₂) (w₁ : V₁) (w₂ : V₂) :
    coupledDwrLagrangian J₁ J₂ r₁ r₂ g u₁ u₂ w₁ w₂ =
      dwrLagrangian (fun p : V₁ × V₂ ↦ J₁ p.1 + J₂ p.2)
        (fun p q : V₁ × V₂ ↦ g p.2 q.1 - r₁ p.1 q.1 - r₂ p.2 q.2) (u₁, u₂) (w₁, w₂) := by
  simp only [coupledDwrLagrangian_def, dwrLagrangian_def]; ring

/-- Directional derivative of `coupledDwrLagrangian` w.r.t. the first primal variable `u₁`. -/
theorem hasDerivAt_coupledDwrLagrangian_fst [AddCommGroup V₁] [Module ℝ V₁]
    {J₁ : V₁ → ℝ} {J₂ : V₂ → ℝ} {r₁ : V₁ → V₁ → ℝ} {r₂ : V₂ → V₂ → ℝ} {g : V₂ → V₁ → ℝ}
    {u₁ v₁ w₁ : V₁} {u₂ w₂ : V₂} {dJ₁ dr₁ : ℝ}
    (hJ₁ : HasDerivAt (fun t : ℝ ↦ J₁ (u₁ + t • v₁)) dJ₁ 0)
    (hr₁ : HasDerivAt (fun t : ℝ ↦ r₁ (u₁ + t • v₁) w₁) dr₁ 0) :
    HasDerivAt (fun t : ℝ ↦ coupledDwrLagrangian J₁ J₂ r₁ r₂ g (u₁ + t • v₁) u₂ w₁ w₂)
      (dJ₁ - dr₁) 0 := by
  have hf : (fun t : ℝ ↦ coupledDwrLagrangian J₁ J₂ r₁ r₂ g (u₁ + t • v₁) u₂ w₁ w₂) =
      fun t : ℝ ↦ (J₁ (u₁ + t • v₁) - r₁ (u₁ + t • v₁) w₁) + (J₂ u₂ + g u₂ w₁ - r₂ u₂ w₂) := by
    ext t; simp only [coupledDwrLagrangian_def]; ring
  rw [hf]; exact (hJ₁.fun_sub hr₁).add_const (J₂ u₂ + g u₂ w₁ - r₂ u₂ w₂)

/-- Directional derivative of `coupledDwrLagrangian` w.r.t. the second primal variable `u₂`. -/
theorem hasDerivAt_coupledDwrLagrangian_snd [AddCommGroup V₂] [Module ℝ V₂]
    {J₁ : V₁ → ℝ} {J₂ : V₂ → ℝ} {r₁ : V₁ → V₁ → ℝ} {r₂ : V₂ → V₂ → ℝ} {g : V₂ → V₁ → ℝ}
    {u₁ w₁ : V₁} {u₂ v₂ w₂ : V₂} {dJ₂ dg dr₂ : ℝ}
    (hJ₂ : HasDerivAt (fun t : ℝ ↦ J₂ (u₂ + t • v₂)) dJ₂ 0)
    (hg : HasDerivAt (fun t : ℝ ↦ g (u₂ + t • v₂) w₁) dg 0)
    (hr₂ : HasDerivAt (fun t : ℝ ↦ r₂ (u₂ + t • v₂) w₂) dr₂ 0) :
    HasDerivAt (fun t : ℝ ↦ coupledDwrLagrangian J₁ J₂ r₁ r₂ g u₁ (u₂ + t • v₂) w₁ w₂)
      (dJ₂ + dg - dr₂) 0 := by
  have hf : (fun t : ℝ ↦ coupledDwrLagrangian J₁ J₂ r₁ r₂ g u₁ (u₂ + t • v₂) w₁ w₂) =
      fun t : ℝ ↦ ((J₂ (u₂ + t • v₂) + g (u₂ + t • v₂) w₁) - r₂ (u₂ + t • v₂) w₂) +
        (J₁ u₁ - r₁ u₁ w₁) := by ext t; simp only [coupledDwrLagrangian_def]; ring
  rw [hf]; exact ((hJ₂.fun_add hg).fun_sub hr₂).add_const (J₁ u₁ - r₁ u₁ w₁)

/-- **First-variation dual system characterization** for `coupledDwrLagrangian`. -/
theorem forall_deriv_coupledDwrLagrangian_eq_zero_iff
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {J₁ : V₁ → ℝ} {J₂ : V₂ → ℝ} {r₁ : V₁ → V₁ → ℝ} {r₂ : V₂ → V₂ → ℝ} {g : V₂ → V₁ → ℝ}
    {u₁ w₁ : V₁} {u₂ w₂ : V₂} {dJ₁ dr₁ : V₁ → ℝ} {dJ₂ dg dr₂ : V₂ → ℝ}
    (hJ₁ : ∀ v₁ : V₁, HasDerivAt (fun t : ℝ ↦ J₁ (u₁ + t • v₁)) (dJ₁ v₁) 0)
    (hr₁ : ∀ v₁ : V₁, HasDerivAt (fun t : ℝ ↦ r₁ (u₁ + t • v₁) w₁) (dr₁ v₁) 0)
    (hJ₂ : ∀ v₂ : V₂, HasDerivAt (fun t : ℝ ↦ J₂ (u₂ + t • v₂)) (dJ₂ v₂) 0)
    (hg : ∀ v₂ : V₂, HasDerivAt (fun t : ℝ ↦ g (u₂ + t • v₂) w₁) (dg v₂) 0)
    (hr₂ : ∀ v₂ : V₂, HasDerivAt (fun t : ℝ ↦ r₂ (u₂ + t • v₂) w₂) (dr₂ v₂) 0) :
    ((∀ v₁, deriv (fun t : ℝ ↦ coupledDwrLagrangian J₁ J₂ r₁ r₂ g (u₁ + t • v₁) u₂ w₁ w₂) 0 = 0) ∧
      (∀ v₂, deriv (fun t : ℝ ↦ coupledDwrLagrangian J₁ J₂ r₁ r₂ g u₁ (u₂ + t • v₂) w₁ w₂) 0 = 0))
      ↔ (∀ v₁ : V₁, dr₁ v₁ = dJ₁ v₁) ∧ (∀ v₂ : V₂, dr₂ v₂ = dJ₂ v₂ + dg v₂) := by
  refine and_congr (forall_congr' fun v₁ ↦ ?_) (forall_congr' fun v₂ ↦ ?_)
  · rw [(hasDerivAt_coupledDwrLagrangian_fst (hJ₁ v₁) (hr₁ v₁)).deriv]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [(hasDerivAt_coupledDwrLagrangian_snd (hJ₂ v₂) (hg v₂) (hr₂ v₂)).deriv]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Exact coupled linear DWR error identity** for continuous bilinear forms `r₁, r₂, g`. -/
theorem dwr_coupled_linear_error_eq [AddCommGroup V₁] [Module ℝ V₁] [TopologicalSpace V₁]
    [AddCommGroup V₂] [Module ℝ V₂] [TopologicalSpace V₂]
    (r₁ : V₁ →L[ℝ] V₁ →L[ℝ] ℝ) (r₂ : V₂ →L[ℝ] V₂ →L[ℝ] ℝ) (g : V₂ →L[ℝ] V₁ →L[ℝ] ℝ)
    (ℓ₁ J₁ : StrongDual ℝ V₁) (ℓ₂ J₂ : StrongDual ℝ V₂) {u₁ u₁_h w₁ : V₁} {u₂ u₂_h w₂ : V₂}
    (hprimal₁ : r₁ u₁ w₁ - g u₂ w₁ = ℓ₁ w₁) (hprimal₂ : r₂ u₂ w₂ = ℓ₂ w₂)
    (hdual₁ : ∀ v₁ : V₁, r₁ v₁ w₁ = J₁ v₁) (hdual₂ : ∀ v₂ : V₂, r₂ v₂ w₂ = J₂ v₂ + g v₂ w₁) :
    J₁ (u₁ - u₁_h) + J₂ (u₂ - u₂_h) = (ℓ₁ w₁ + g u₂_h w₁ - r₁ u₁_h w₁) + (ℓ₂ w₂ - r₂ u₂_h w₂) := by
  have hd1 := hdual₁ (u₁ - u₁_h); have hd2 := hdual₂ (u₂ - u₂_h)
  simp only [map_sub, sub_apply] at hd1 hd2 ⊢; linarith
end CoupledDwr

/-! ### 5. Parallelogram Identity and Local Element Residual Method (ERM) Decomposition -/

section ParallelogramErm
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
/-- Symmetric ERM polarization indicator
`(1 / 4) * E (e_u + e_w) (e_u + e_w) - (1 / 4) * E (e_u - e_w) (e_u - e_w)`. -/
def ermGoalIndicator (E : V →L[ℝ] V →L[ℝ] ℝ) (e_u e_w : V) : ℝ :=
  (1 / 4 : ℝ) * E (e_u + e_w) (e_u + e_w) - (1 / 4 : ℝ) * E (e_u - e_w) (e_u - e_w)

/-- Definitional unfolding of `ContinuousLinearMap.ermGoalIndicator`. -/
theorem ermGoalIndicator_def (E : V →L[ℝ] V →L[ℝ] ℝ) (e_u e_w : V) : ermGoalIndicator E e_u e_w =
    (1 / 4 : ℝ) * E (e_u + e_w) (e_u + e_w) - (1 / 4 : ℝ) * E (e_u - e_w) (e_u - e_w) := by rfl

/-- `ermGoalIndicator E 0 e_w = 0`. -/
@[simp, grind =] theorem ermGoalIndicator_zero_left (E : V →L[ℝ] V →L[ℝ] ℝ) (e_w : V) :
    ermGoalIndicator E 0 e_w = 0 := by simp [ermGoalIndicator_def]

/-- `ermGoalIndicator E e_u 0 = 0`. -/
@[simp, grind =] theorem ermGoalIndicator_zero_right (E : V →L[ℝ] V →L[ℝ] ℝ) (e_u : V) :
    ermGoalIndicator E e_u 0 = 0 := by simp [ermGoalIndicator_def]

/-- Sign negation `ermGoalIndicator E e_u (-e_w) = -ermGoalIndicator E e_u e_w`. -/
@[simp, grind =] theorem ermGoalIndicator_neg_right (E : V →L[ℝ] V →L[ℝ] ℝ) (e_u e_w : V) :
    ermGoalIndicator E e_u (-e_w) = -ermGoalIndicator E e_u e_w := by
  simp only [ermGoalIndicator_def, sub_neg_eq_add, ← sub_eq_add_neg]; ring

/-- Symmetry `ermGoalIndicator E e_w e_u = ermGoalIndicator E e_u e_w`. -/
theorem ermGoalIndicator_comm (E : V →L[ℝ] V →L[ℝ] ℝ) (e_u e_w : V) :
    ermGoalIndicator E e_w e_u = ermGoalIndicator E e_u e_w := by
  have hsub : e_w - e_u = -(e_u - e_w) := by abel
  simp only [ermGoalIndicator_def, add_comm e_w e_u, hsub, map_neg, neg_apply, neg_neg]

/-- Without symmetry, `ermGoalIndicator E e_u e_w = (1 / 2) * (E e_u e_w + E e_w e_u)`. -/
theorem ermGoalIndicator_eq_half_symm (E : V →L[ℝ] V →L[ℝ] ℝ) (e_u e_w : V) :
    ermGoalIndicator E e_u e_w = (1 / 2 : ℝ) * (E e_u e_w + E e_w e_u) := by
  simp only [ermGoalIndicator_def, map_add, add_apply, map_sub, sub_apply]; ring

/-- For symmetric `E`, `ermGoalIndicator E e_u e_w = E e_u e_w`. -/
theorem ermGoalIndicator_eq_apply {E : V →L[ℝ] V →L[ℝ] ℝ} (hSymm : ∀ x y : V, E x y = E y x)
    (e_u e_w : V) : ermGoalIndicator E e_u e_w = E e_u e_w := by
  rw [ermGoalIndicator_eq_half_symm, hSymm e_w e_u]; ring

/-- **Goal-error parallelogram identity** for a real symmetric bilinear form `E`. -/
theorem parallelogram_eq {E : V →L[ℝ] V →L[ℝ] ℝ} (hSymm : ∀ x y : V, E x y = E y x) (e_u e_w : V) :
    E e_u e_w = (1 / 4 : ℝ) * E (e_u + e_w) (e_u + e_w) -
      (1 / 4 : ℝ) * E (e_u - e_w) (e_u - e_w) := (ermGoalIndicator_eq_apply hSymm e_u e_w).symm

/-- **Scaled parallelogram identity** balancing primal and dual error norms by `α ≠ 0`. -/
theorem parallelogram_scaled_eq {E : V →L[ℝ] V →L[ℝ] ℝ} (hSymm : ∀ x y : V, E x y = E y x)
    {α : ℝ} (hα : α ≠ 0) (e_u e_w : V) : E e_u e_w = ermGoalIndicator E (α • e_u) (α⁻¹ • e_w) := by
  rw [ermGoalIndicator_eq_apply hSymm]; simp only [map_smul, smul_apply, smul_eq_mul]; field_simp

/-- **Cauchy–Schwarz inequality** `|E x y| ≤ √(E x x) * √(E y y)` for symmetric PSD `E`. -/
theorem abs_apply_le_sqrt_mul_sqrt {E : V →L[ℝ] V →L[ℝ] ℝ}
    (hSymm : ∀ x y : V, E x y = E y x) (hPos : ∀ v : V, 0 ≤ E v v) (x y : V) :
    |E x y| ≤ Real.sqrt (E x x) * Real.sqrt (E y y) := by
  have hexp (t : ℝ) : E (x + t • y) (x + t • y) = E x x + 2 * t * E x y + t ^ 2 * E y y := by
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, hSymm y x]; ring
  have hdisc : (E x y) ^ 2 ≤ E x x * E y y := by
    rcases eq_or_lt_of_le (hPos y) with hy | hy
    · by_contra hgt; rw [← hy, mul_zero] at hgt
      have hne : E x y ≠ 0 := fun h0 ↦ by rw [h0] at hgt; norm_num at hgt
      have hv := hPos (x + (-(E x x + 1) / (2 * E x y)) • y)
      rw [hexp, ← hy, mul_zero, add_zero] at hv
      have hs : E x x + 2 * (-(E x x + 1) / (2 * E x y)) * E x y = -1 := by field_simp [hne]; ring
      linarith
    · have hv := hPos (x + (-(E x y) / E y y) • y); rw [hexp] at hv
      have hs : (E x x + 2 * (-(E x y) / E y y) * E x y +
          (-(E x y) / E y y) ^ 2 * E y y) * E y y = E x x * E y y - (E x y) ^ 2 := by
        field_simp [hy.ne']; ring
      linarith [mul_nonneg hv (hPos y)]
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp <| by
    rw [sq_abs, mul_pow, Real.sq_sqrt (hPos x), Real.sq_sqrt (hPos y)]; exact hdisc

/-- **Elementwise additive parallelogram decomposition** over `s : Finset ι`. -/
theorem parallelogram_sum_eq {ι : Type*} (s : Finset ι)
    (E : V →L[ℝ] V →L[ℝ] ℝ) (E_K : ι → V →L[ℝ] V →L[ℝ] ℝ)
    (hdecomp : ∀ x y : V, E x y = ∑ K ∈ s, E_K K x y)
    (hSymm : ∀ K ∈ s, ∀ x y : V, E_K K x y = E_K K y x) (e_u e_w : V) :
    E e_u e_w = ∑ K ∈ s, ((1 / 4 : ℝ) * E_K K (e_u + e_w) (e_u + e_w) -
      (1 / 4 : ℝ) * E_K K (e_u - e_w) (e_u - e_w)) := by
  rw [hdecomp e_u e_w]; exact Finset.sum_congr rfl fun K hK ↦ parallelogram_eq (hSymm K hK) e_u e_w

/-- **Goal-error ERM decomposition**: `J (u - u_h) = ∑ K ∈ s, ermGoalIndicator (E_K K) e_u e_w`. -/
theorem dwr_goal_error_eq_sum_ermGoalIndicator {ι : Type*} (s : Finset ι)
    (E : V →L[ℝ] V →L[ℝ] ℝ) (E_K : ι → V →L[ℝ] V →L[ℝ] ℝ) (J : StrongDual ℝ V)
    (V_h : Submodule ℝ V) (hdecomp : ∀ x y : V, E x y = ∑ K ∈ s, E_K K x y)
    (hSymm : ∀ K ∈ s, ∀ x y : V, E_K K x y = E_K K y x) {u u_h w : V}
    (hdual : ∀ v : V, E v w = J v) (horth : ∀ v_h ∈ V_h, E (u - u_h) v_h = 0)
    {w_h : V} (hw_h : w_h ∈ V_h) :
    J (u - u_h) = ∑ K ∈ s, ermGoalIndicator (E_K K) (u - u_h) (w - w_h) := by
  rw [dwr_linear_error_eq_bilinear E J hdual u u_h,
    galerkin_orthogonality_sub_right E V_h horth w hw_h,
    parallelogram_sum_eq s E E_K hdecomp hSymm (u - u_h) (w - w_h)]; rfl

/-- Local primal ERM indicator evaluation in terms of residual `r_u` and boundary flux `f_u`. -/
theorem ermGoalIndicator_eq_residual_add_flux {E_K : V →L[ℝ] V →L[ℝ] ℝ}
    (hSymm : ∀ x y : V, E_K x y = E_K y x) (r_u f_u : V → ℝ) {φ_K : V}
    (hlocal : ∀ v : V, E_K φ_K v = r_u v + f_u v) (ψ_K : V) :
    ermGoalIndicator E_K φ_K ψ_K = r_u ψ_K + f_u ψ_K := by
  rw [ermGoalIndicator_eq_apply hSymm, hlocal ψ_K]

/-- Local dual ERM indicator evaluation in terms of residual `r_w` and boundary flux `f_w`. -/
theorem ermGoalIndicator_eq_dual_residual_add_flux {E_K : V →L[ℝ] V →L[ℝ] ℝ}
    (hSymm : ∀ x y : V, E_K x y = E_K y x) (r_w f_w : V → ℝ) {ψ_K : V}
    (hlocal : ∀ v : V, E_K v ψ_K = r_w v + f_w v) (φ_K : V) :
    ermGoalIndicator E_K φ_K ψ_K = r_w φ_K + f_w φ_K := by
  rw [ermGoalIndicator_eq_apply hSymm, hlocal φ_K]

/-- **Global ERM flux-cancellation identity** when `∑ K ∈ s, f_u K (ψ K) = 0`. -/
theorem sum_ermGoalIndicator_eq_sum_residual_of_flux_cancel {ι : Type*} (s : Finset ι)
    {V_K : ι → Type*} [∀ K, AddCommGroup (V_K K)] [∀ K, Module ℝ (V_K K)]
    [∀ K, TopologicalSpace (V_K K)] (E_K : ∀ K, V_K K →L[ℝ] V_K K →L[ℝ] ℝ)
    (r_u f_u : ∀ K, V_K K → ℝ) (φ ψ : ∀ K, V_K K)
    (hSymm : ∀ K ∈ s, ∀ x y : V_K K, E_K K x y = E_K K y x)
    (hlocal : ∀ K ∈ s, ∀ v : V_K K, E_K K (φ K) v = r_u K v + f_u K v)
    (hflux : ∑ K ∈ s, f_u K (ψ K) = 0) :
    ∑ K ∈ s, ermGoalIndicator (E_K K) (φ K) (ψ K) = ∑ K ∈ s, r_u K (ψ K) := by
  calc ∑ K ∈ s, ermGoalIndicator (E_K K) (φ K) (ψ K)
      = ∑ K ∈ s, (r_u K (ψ K) + f_u K (ψ K)) := Finset.sum_congr rfl fun K hK ↦
        ermGoalIndicator_eq_residual_add_flux (hSymm K hK) (r_u K) (f_u K) (hlocal K hK) (ψ K)
    _ = ∑ K ∈ s, r_u K (ψ K) := by rw [Finset.sum_add_distrib, hflux, add_zero]

/-- **Global Cauchy–Schwarz bound on summed ERM indicators** for local symmetric PSD forms. -/
theorem abs_sum_ermGoalIndicator_le {ι : Type*} (s : Finset ι)
    {V_K : ι → Type*} [∀ K, AddCommGroup (V_K K)] [∀ K, Module ℝ (V_K K)]
    [∀ K, TopologicalSpace (V_K K)] (E_K : ∀ K, V_K K →L[ℝ] V_K K →L[ℝ] ℝ) (φ ψ : ∀ K, V_K K)
    (hSymm : ∀ K ∈ s, ∀ x y : V_K K, E_K K x y = E_K K y x)
    (hPos : ∀ K ∈ s, ∀ v : V_K K, 0 ≤ E_K K v v) :
    |∑ K ∈ s, ermGoalIndicator (E_K K) (φ K) (ψ K)| ≤
      ∑ K ∈ s, Real.sqrt (E_K K (φ K) (φ K)) * Real.sqrt (E_K K (ψ K) (ψ K)) :=
  (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun K hK ↦ by
    rw [ermGoalIndicator_eq_apply (hSymm K hK)]
    exact abs_apply_le_sqrt_mul_sqrt (hSymm K hK) (hPos K hK) (φ K) (ψ K)
end ParallelogramErm
end ContinuousLinearMap

/-! ### 6. Ball Step-Function Mollifier Convergence -/

namespace MeasureTheory

section BallStepMollifierDef
variable {E : Type*} [PseudoMetricSpace E] [MeasureSpace E]
/-- Radial **ball step-function mollifier**: `(volume.real (closedBall x₀ σ))⁻¹` on the closed ball
and `0` outside. -/
def ballStepMollifier (x₀ : E) (σ : ℝ) (y : E) : ℝ :=
  Set.indicator (Metric.closedBall x₀ σ) (fun _ ↦ (volume.real (Metric.closedBall x₀ σ))⁻¹) y

/-- Definitional unfolding of `MeasureTheory.ballStepMollifier`. -/
theorem ballStepMollifier_def (x₀ : E) (σ : ℝ) (y : E) :
    ballStepMollifier x₀ σ y = Set.indicator (Metric.closedBall x₀ σ)
      (fun _ ↦ (volume.real (Metric.closedBall x₀ σ))⁻¹) y := by rfl

/-- Inside `closedBall x₀ σ`, `ballStepMollifier` equals `(volume.real (closedBall x₀ σ))⁻¹`. -/
@[simp, grind =] theorem ballStepMollifier_of_mem {x₀ y : E} {σ : ℝ}
    (hy : y ∈ Metric.closedBall x₀ σ) :
    ballStepMollifier x₀ σ y = (volume.real (Metric.closedBall x₀ σ))⁻¹ := by
  simp [ballStepMollifier_def, hy]

/-- Outside `closedBall x₀ σ`, `ballStepMollifier` vanishes. -/
@[simp, grind =] theorem ballStepMollifier_of_notMem {x₀ y : E} {σ : ℝ}
    (hy : y ∉ Metric.closedBall x₀ σ) : ballStepMollifier x₀ σ y = 0 := by
  simp [ballStepMollifier_def, hy]

/-- For negative radius `σ < 0`, `ballStepMollifier` vanishes identically. -/
@[grind =] theorem ballStepMollifier_of_neg {x₀ y : E} {σ : ℝ} (hσ : σ < 0) :
    ballStepMollifier x₀ σ y = 0 := by
  rw [ballStepMollifier_def, Metric.closedBall_eq_empty.mpr hσ, Set.indicator_empty]

/-- Pointwise nonnegativity of `MeasureTheory.ballStepMollifier`. -/
theorem ballStepMollifier_nonneg (x₀ : E) (σ : ℝ) (y : E) : 0 ≤ ballStepMollifier x₀ σ y := by
  by_cases hy : y ∈ Metric.closedBall x₀ σ
  · rw [ballStepMollifier_of_mem hy]; exact inv_nonneg.mpr ENNReal.toReal_nonneg
  · rw [ballStepMollifier_of_notMem hy]

/-- Support containment `Function.support (ballStepMollifier x₀ σ) ⊆ Metric.closedBall x₀ σ`. -/
theorem support_ballStepMollifier_subset (x₀ : E) (σ : ℝ) :
    Function.support (ballStepMollifier x₀ σ) ⊆ Metric.closedBall x₀ σ := fun _ hy ↦ by
  by_contra hnot; exact hy (ballStepMollifier_of_notMem hnot)

/-- Topological support containment `tsupport (ballStepMollifier x₀ σ) ⊆ Metric.closedBall x₀ σ`. -/
theorem tsupport_ballStepMollifier_subset (x₀ : E) (σ : ℝ) :
    tsupport (ballStepMollifier x₀ σ) ⊆ Metric.closedBall x₀ σ :=
  closure_minimal (support_ballStepMollifier_subset x₀ σ) Metric.isClosed_closedBall

/-- In a proper space, `ballStepMollifier x₀ σ` has compact support. -/
theorem hasCompactSupport_ballStepMollifier [ProperSpace E] (x₀ : E) (σ : ℝ) :
    HasCompactSupport (ballStepMollifier x₀ σ) :=
  (isCompact_closedBall x₀ σ).of_isClosed_subset isClosed_closure
    (tsupport_ballStepMollifier_subset x₀ σ)

private lemma ballStepMollifier_mul_eq_indicator (x₀ : E) (σ : ℝ) (f : E → ℝ) :
    (fun y ↦ ballStepMollifier x₀ σ y * f y) = Set.indicator (Metric.closedBall x₀ σ)
      (fun y ↦ (volume.real (Metric.closedBall x₀ σ))⁻¹ * f y) := by
  ext y; by_cases hy : y ∈ Metric.closedBall x₀ σ <;> simp [hy]

/-- Measurability of `ballStepMollifier x₀ σ` under `[BorelSpace E]`. -/
theorem measurable_ballStepMollifier [BorelSpace E] (x₀ : E) (σ : ℝ) :
    Measurable (ballStepMollifier x₀ σ) := measurable_const.indicator measurableSet_closedBall
end BallStepMollifierDef

section BallStepMollifierIntegral
variable {E : Type*} [PseudoMetricSpace E] [MeasureSpace E] [BorelSpace E]
/-- Pairing `ballStepMollifier x₀ σ` with `f` equals `⨍ y in Metric.closedBall x₀ σ, f y`. -/
theorem integral_ballStepMollifier_mul (x₀ : E) (σ : ℝ) (f : E → ℝ) :
    ∫ y, ballStepMollifier x₀ σ y * f y = ⨍ y in Metric.closedBall x₀ σ, f y := by
  rw [ballStepMollifier_mul_eq_indicator, integral_indicator measurableSet_closedBall,
    integral_const_mul, setAverage_eq, smul_eq_mul]

/-- Integrability of `y ↦ ballStepMollifier x₀ σ y * f y` from `IntegrableOn` on the ball. -/
theorem integrable_ballStepMollifier_mul {x₀ : E} {σ : ℝ} {f : E → ℝ}
    (hf : IntegrableOn f (Metric.closedBall x₀ σ) volume) :
    Integrable (fun y ↦ ballStepMollifier x₀ σ y * f y) volume := by
  rw [ballStepMollifier_mul_eq_indicator]
  exact IntegrableOn.integrable_indicator (hf.const_mul _) measurableSet_closedBall

/-- **`L^1` bounded-functional estimate** for `ballStepMollifier` on `closedBall x₀ σ`. -/
theorem abs_integral_ballStepMollifier_mul_le_l1 (x₀ : E) (σ : ℝ) (f : E → ℝ) :
    |∫ y, ballStepMollifier x₀ σ y * f y| ≤
      (volume.real (Metric.closedBall x₀ σ))⁻¹ * ∫ y in Metric.closedBall x₀ σ, |f y| := by
  have hnn : 0 ≤ (volume.real (Metric.closedBall x₀ σ))⁻¹ := inv_nonneg.mpr ENNReal.toReal_nonneg
  rw [integral_ballStepMollifier_mul, setAverage_eq, smul_eq_mul, abs_mul, abs_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hnn
variable [ProperSpace E] [IsLocallyFiniteMeasure (@volume E _)]
/-- Integrability of `ballStepMollifier x₀ σ` on a proper locally finite measure space. -/
theorem integrable_ballStepMollifier (x₀ : E) (σ : ℝ) :
    Integrable (ballStepMollifier x₀ σ) volume :=
  IntegrableOn.integrable_indicator (integrableOn_const measure_closedBall_lt_top.ne)
    measurableSet_closedBall
variable [Measure.IsOpenPosMeasure (@volume E _)]
/-- Positivity `0 < volume.real (Metric.closedBall x₀ σ)` for `σ > 0`. -/
theorem measureReal_closedBall_pos (x₀ : E) {σ : ℝ} (hσ : 0 < σ) :
    0 < volume.real (Metric.closedBall x₀ σ) :=
  ENNReal.toReal_pos (Metric.measure_closedBall_pos volume x₀ hσ).ne' measure_closedBall_lt_top.ne

/-- Unit-mass normalization: `∫ y, ballStepMollifier x₀ σ y = 1` for `σ > 0`. -/
theorem integral_ballStepMollifier (x₀ : E) {σ : ℝ} (hσ : 0 < σ) :
    ∫ y, ballStepMollifier x₀ σ y = 1 := by
  have hpos := measureReal_closedBall_pos x₀ hσ
  have heq : (fun y ↦ ballStepMollifier x₀ σ y) = Set.indicator (Metric.closedBall x₀ σ)
      (fun _ ↦ (volume.real (Metric.closedBall x₀ σ))⁻¹) := rfl
  rw [heq, integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
    mul_inv_cancel₀ hpos.ne']

/-- **`L^∞` continuity bound**: `|f y| ≤ C` on `closedBall x₀ σ` gives
`|∫ y, ballStepMollifier x₀ σ y * f y| ≤ C`. -/
theorem abs_integral_ballStepMollifier_mul_le_of_bound {x₀ : E} {σ C : ℝ} (hσ : 0 < σ)
    {f : E → ℝ} (hf : IntegrableOn f (Metric.closedBall x₀ σ) volume)
    (hbd : ∀ y ∈ Metric.closedBall x₀ σ, |f y| ≤ C) :
    |∫ y, ballStepMollifier x₀ σ y * f y| ≤ C := by
  calc |∫ y, ballStepMollifier x₀ σ y * f y|
      ≤ ∫ y, |ballStepMollifier x₀ σ y * f y| := abs_integral_le_integral_abs
    _ ≤ ∫ y, ballStepMollifier x₀ σ y * C :=
        integral_mono (integrable_ballStepMollifier_mul hf).abs
          ((integrable_ballStepMollifier x₀ σ).mul_const C) fun y ↦ by
            by_cases hy : y ∈ Metric.closedBall x₀ σ
            · rw [abs_mul, abs_of_nonneg (ballStepMollifier_nonneg x₀ σ y)]
              exact mul_le_mul_of_nonneg_left (hbd y hy) (ballStepMollifier_nonneg x₀ σ y)
            · simp [ballStepMollifier_of_notMem hy]
    _ = C := by rw [integral_mul_const, integral_ballStepMollifier x₀ hσ, one_mul]

/-- **`L^2` Cauchy–Schwarz continuity bound** for `ballStepMollifier` on `closedBall x₀ σ`. -/
theorem abs_integral_ballStepMollifier_mul_le_l2 {x₀ : E} {σ : ℝ} (hσ : 0 < σ) {f : E → ℝ}
    (hf : IntegrableOn f (Metric.closedBall x₀ σ) volume)
    (hf2 : IntegrableOn (fun y ↦ (f y) ^ 2) (Metric.closedBall x₀ σ) volume) :
    |∫ y, ballStepMollifier x₀ σ y * f y| ≤ (Real.sqrt (volume.real (Metric.closedBall x₀ σ)))⁻¹ *
      Real.sqrt (∫ y in Metric.closedBall x₀ σ, (f y) ^ 2) := by
  set B := Metric.closedBall x₀ σ; set V_B := volume.real B
  have hV_pos : 0 < V_B := measureReal_closedBall_pos x₀ hσ
  have hsq_nn : 0 ≤ ∫ y in B, (f y) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hcs : (∫ y in B, f y) ^ 2 ≤ V_B * ∫ y in B, (f y) ^ 2 := by
    let c : ℝ := (∫ y in B, f y) / V_B
    have hIc : IntegrableOn (fun _ : E ↦ c ^ 2) B volume :=
      integrableOn_const measure_closedBall_lt_top.ne
    have hlin : IntegrableOn (fun y ↦ 2 * c * f y) B volume := hf.const_mul (2 * c)
    have hsub : IntegrableOn (fun y ↦ (f y) ^ 2 - 2 * c * f y) B volume := hf2.sub hlin
    have hnn : 0 ≤ ∫ y in B, ((f y) ^ 2 - 2 * c * f y + c ^ 2) :=
      integral_nonneg fun y ↦ show (0 : ℝ) ≤ _ by nlinarith [sq_nonneg (f y - c)]
    rw [integral_add hsub hIc, integral_sub hf2 hlin, integral_const_mul,
      setIntegral_const, smul_eq_mul] at hnn
    have halg : ((∫ y in B, (f y) ^ 2) - 2 * c * (∫ y in B, f y) + V_B * c ^ 2) * V_B =
        V_B * (∫ y in B, (f y) ^ 2) - (∫ y in B, f y) ^ 2 := by
      dsimp [c]; field_simp [hV_pos.ne']; ring
    linarith [mul_nonneg hnn hV_pos.le]
  rw [integral_ballStepMollifier_mul, setAverage_eq, smul_eq_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hV_pos.le)]
  have hle : |∫ y in B, f y| ≤ Real.sqrt V_B * Real.sqrt (∫ y in B, (f y) ^ 2) :=
    (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp <| by
      rw [sq_abs, mul_pow, Real.sq_sqrt hV_pos.le, Real.sq_sqrt hsq_nn]; exact hcs
  refine (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hV_pos.le)).trans_eq ?_
  have hne : Real.sqrt V_B ≠ 0 := (Real.sqrt_pos.mpr hV_pos).ne'
  field_simp [hne, hV_pos.ne']; rw [Real.sq_sqrt hV_pos.le]

/-- **Convergence of the ball step-function mollifier (`σ → 0+`)**: if `f` is continuous at `x₀`
and locally integrable, then `∫ y, ballStepMollifier x₀ σ y * f y → f x₀`. -/
theorem tendsto_integral_ballStepMollifier_nhdsWithin_zero {f : E → ℝ} {x₀ : E}
    (hf_cont : ContinuousAt f x₀) (hf_loc : LocallyIntegrable f volume) :
    Tendsto (fun σ : ℝ ↦ ∫ y, ballStepMollifier x₀ σ y * f y)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (f x₀)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hf_cont (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun σ hσ hσ_lt ↦ ?_⟩
  have hσ_delta : σ < δ := by simpa [Real.dist_eq, abs_of_pos hσ] using hσ_lt
  have hf_int := hf_loc.integrableOn_isCompact (isCompact_closedBall x₀ σ)
  have hc_int : IntegrableOn (fun _ : E ↦ f x₀) (Metric.closedBall x₀ σ) volume :=
    integrableOn_const measure_closedBall_lt_top.ne
  have hdiff : (∫ y, ballStepMollifier x₀ σ y * f y) - f x₀ =
      ∫ y, ballStepMollifier x₀ σ y * (f y - f x₀) := by
    have hs : (fun y ↦ ballStepMollifier x₀ σ y * (f y - f x₀)) =
        fun y ↦ ballStepMollifier x₀ σ y * f y - ballStepMollifier x₀ σ y * f x₀ := by ext y; ring
    rw [hs, integral_sub (integrable_ballStepMollifier_mul hf_int)
      ((integrable_ballStepMollifier x₀ σ).mul_const (f x₀)),
      integral_mul_const, integral_ballStepMollifier x₀ hσ, one_mul]
  rw [Real.dist_eq, hdiff]
  have hbd : |∫ y, ballStepMollifier x₀ σ y * (f y - f x₀)| ≤ ε / 2 :=
    abs_integral_ballStepMollifier_mul_le_of_bound hσ (hf_int.sub hc_int) fun y hy ↦ by
      have hlt := hclose (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) hσ_delta)
      rw [Real.dist_eq] at hlt; exact hlt.le
  linarith

/-- **Finite weighted-sum mollifier convergence** as `σ → 0+`. -/
theorem tendsto_sum_integral_ballStepMollifier_nhdsWithin_zero {ι : Type*} (s : Finset ι)
    (q : ι → ℝ) (x : ι → E) {f : E → ℝ} (hf_cont : ∀ i ∈ s, ContinuousAt f (x i))
    (hf_loc : LocallyIntegrable f volume) :
    Tendsto (fun σ : ℝ ↦ ∑ i ∈ s, q i * ∫ y, ballStepMollifier (x i) σ y * f y)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ i ∈ s, q i * f (x i))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simpa [Finset.sum_insert ha] using
      ((tendsto_integral_ballStepMollifier_nhdsWithin_zero
          (hf_cont a (Finset.mem_insert_self a t)) hf_loc).const_mul (q a)).add
        (ih fun i hi ↦ hf_cont i (Finset.mem_insert_of_mem hi))
end BallStepMollifierIntegral
end MeasureTheory

/-! ### 7. Nontrivial Witnesses -/

namespace ContinuousLinearMap
section DwrWitnesses

/-- **Active `[Nontrivial]` witness separating equal-space DWR collapse (`0`) from enriched-space
DWR (`1`)** on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_dwr_collapse_vs_enriched_witness :
    ∃ (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (hB : IsCoercive B)
      (W : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (ℓ J : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))),
      (hB.galerkinSolution W ℓ : EuclideanSpace ℝ (Fin 2)) ≠ 0 ∧
      (hB.flip.galerkinSolution W J : EuclideanSpace ℝ (Fin 2)) ≠ 0 ∧
      J (hB.solutionOfFunctional ℓ - hB.galerkinSolution W ℓ) = 1 ∧
      weakResidual B ℓ (hB.galerkinSolution W ℓ) (hB.flip.galerkinSolution W J) = 0 ∧
      weakResidual B ℓ (hB.galerkinSolution W ℓ) (hB.flip.solutionOfFunctional J) = 1 ∧
      weakResidual B ℓ (hB.galerkinSolution W ℓ) (hB.flip.solutionOfFunctional J -
        hB.galerkinProjector W (hB.flip.solutionOfFunctional J)) = 1 ∧
      ermGoalIndicator B (hB.solutionOfFunctional ℓ - hB.galerkinSolution W ℓ)
        (hB.flip.solutionOfFunctional J - hB.flip.galerkinSolution W J) = 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
  let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ
  have hB : IsCoercive B := ⟨1, zero_lt_one, fun v ↦ by
    change 1 * ‖v‖ * ‖v‖ ≤ ⟪v, v⟫_ℝ; rw [real_inner_self_eq_norm_mul_norm, one_mul]⟩
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ ({e₀} : Set _)
  let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := innerSL ℝ (e₀ + e₁)
  have he₀ : ⟪e₀, e₀⟫_ℝ = 1 := by simp [e₀]
  have he₁ : ⟪e₁, e₁⟫_ℝ = 1 := by simp [e₁]
  have h01 : ⟪e₀, e₁⟫_ℝ = 0 := by rw [EuclideanSpace.inner_single_left]; simp [e₁]
  have h10 : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact h01
  have hsymm : ∀ x y : EuclideanSpace ℝ (Fin 2), B x y = B y x := fun x y ↦ real_inner_comm y x
  have hsu : hB.solutionOfFunctional ℓ = e₀ + e₁ := (hB.eq_solutionOfFunctional fun _ ↦ rfl).symm
  have hsw : hB.flip.solutionOfFunctional ℓ = e₀ + e₁ :=
    (hB.flip.eq_solutionOfFunctional fun v ↦ hsymm v (e₀ + e₁)).symm
  have hmem : e₀ ∈ W := Submodule.subset_span (Set.mem_singleton e₀)
  have hgu : (hB.galerkinSolution W ℓ : EuclideanSpace ℝ (Fin 2)) = e₀ :=
    congrArg Subtype.val (hB.eq_galerkinSolution W (u_W := ⟨e₀, hmem⟩) fun w hw ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      change ⟪e₀, c • e₀⟫_ℝ = ⟪e₀ + e₁, c • e₀⟫_ℝ
      rw [inner_add_left, inner_smul_right, inner_smul_right, h10, mul_zero, add_zero]).symm
  have hgw : (hB.flip.galerkinSolution W ℓ : EuclideanSpace ℝ (Fin 2)) = e₀ :=
    congrArg Subtype.val (hB.flip.eq_galerkinSolution W (u_W := ⟨e₀, hmem⟩) fun w hw ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      change ⟪c • e₀, e₀⟫_ℝ = ⟪e₀ + e₁, c • e₀⟫_ℝ
      rw [real_inner_comm e₀ (c • e₀), inner_add_left, inner_smul_right, inner_smul_right, h10,
        mul_zero, add_zero]).symm
  have hne : e₀ ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun v ↦ ⟪v, e₀⟫_ℝ) h0; rw [he₀, inner_zero_left] at h; norm_num at h
  have hgoal : ℓ (hB.solutionOfFunctional ℓ - hB.galerkinSolution W ℓ) = 1 := by
    rw [hsu, hgu, add_sub_cancel_left]; change ⟪e₀ + e₁, e₁⟫_ℝ = 1
    rw [inner_add_left, h01, he₁, zero_add]
  have henr : weakResidual B ℓ (hB.galerkinSolution W ℓ) (hB.flip.solutionOfFunctional ℓ) = 1 := by
    have h := hB.dwr_error_solutionOfFunctional_sub_galerkinSolution W ℓ ℓ W.zero_mem
    rw [sub_zero] at h; exact h.symm.trans hgoal
  exact ⟨B, hB, W, ℓ, ℓ, hgu.symm ▸ hne, hgw.symm ▸ hne, hgoal,
    hB.dwr_equal_space_collapse_galerkinSolution W ℓ ℓ, henr,
    (hB.weakResidual_galerkinSolution_sub_galerkinProjector W ℓ _).symm.trans henr, by
      rw [ermGoalIndicator_eq_apply hsymm, hsu, hgu, hsw, hgw, add_sub_cancel_left]; exact he₁⟩

/-- **Sharpness witness for the nonlinear DWR quadratic remainder bound** on `ℝ`: satisfies all
hypotheses of `abs_dwr_linear_goal_nonlinear_res_remainder_le` with `M_R = 2` and attains exact
equality for every `u_h : ℝ`. -/
theorem exists_dwr_nonlinear_quadratic_sharpness_witness :
    ∃ (J : StrongDual ℝ ℝ) (res : ℝ → ℝ → ℝ) (dRes : ℝ → StrongDual ℝ ℝ) (u w M_R : ℝ),
      M_R = 2 ∧ res u w = 0 ∧ dRes u = -J ∧
      (∀ x : ℝ, HasFDerivAt (fun z ↦ res z w) (dRes x) x) ∧
      (∀ x : ℝ, ‖dRes x - dRes u‖ = M_R * ‖x - u‖) ∧
      (∀ u_h : ℝ, |J (u - u_h) - res u_h w| = (M_R / 2) * ‖u - u_h‖ ^ 2) ∧
      |J (u - 1) - res 1 w| = 1 := by
  let J : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
  let res : ℝ → ℝ → ℝ := fun x y ↦ (-x - x ^ 2) * y
  let dRes : ℝ → StrongDual ℝ ℝ := fun x ↦ (-1 - 2 * x) • J
  refine ⟨J, res, dRes, 0, 1, 2, rfl, by simp [res], by ext; simp [dRes, J],
    fun x ↦ ?_, fun x ↦ ?_, fun u_h ↦ ?_, by norm_num [J, res]⟩
  · have hfn : (fun z : ℝ ↦ res z 1) = fun z : ℝ ↦ -z - z ^ 2 := by ext z; simp [res]
    have hd : HasDerivAt (fun z : ℝ ↦ -z - z ^ 2) (-1 - 2 * x) x := by
      have h := ((hasDerivAt_id x).fun_neg).fun_sub (hasDerivAt_pow 2 x)
      simpa [pow_one] using h
    rw [hfn]
    convert hd.hasFDerivAt using 1
    ext; simp [dRes, J]
  · have hsub : dRes x - dRes 0 = (-2 * x) • J := by ext; simp [dRes, J]; ring
    rw [hsub, norm_smul, ContinuousLinearMap.norm_id, mul_one, sub_zero, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, abs_neg, abs_two]
  · simp only [J, res, id_apply, zero_sub, mul_one, norm_neg, Real.norm_eq_abs, sq_abs]
    have halg : -u_h - (-u_h - u_h ^ 2) = u_h ^ 2 := by ring
    rw [halg, abs_of_nonneg (sq_nonneg u_h)]; norm_num
end DwrWitnesses
end ContinuousLinearMap

namespace MeasureTheory
section MollifierWitnesses
/-- Concrete 1D witness for `ballStepMollifier` on `ℝ` (`volume.real (closedBall 0 σ) = 2 * σ`). -/
theorem ballStepMollifier_real_witness :
    (∀ {σ : ℝ}, 0 < σ → ballStepMollifier (0 : ℝ) σ 0 = (2 * σ)⁻¹ ∧
      ballStepMollifier (0 : ℝ) σ (2 * σ) = 0 ∧ ∫ y : ℝ, ballStepMollifier (0 : ℝ) σ y = 1) ∧
    Tendsto (fun σ : ℝ ↦ ∫ y : ℝ, ballStepMollifier (0 : ℝ) σ y * (y ^ 2 + 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 : ℝ)) := by
  refine ⟨fun {σ} hσ ↦ ?_, ?_⟩
  · have hvol : volume.real (Metric.closedBall (0 : ℝ) σ) = 2 * σ := by
      rw [Real.closedBall_eq_Icc, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith)]; ring
    refine ⟨by rw [ballStepMollifier_of_mem (Metric.mem_closedBall_self hσ.le), hvol],
      ballStepMollifier_of_notMem fun hmem ↦ by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos (by linarith)] at hmem
        linarith, integral_ballStepMollifier (0 : ℝ) hσ⟩
  · have hc : Continuous (fun y : ℝ ↦ y ^ 2 + 1) := by fun_prop
    simpa using tendsto_integral_ballStepMollifier_nhdsWithin_zero (x₀ := (0 : ℝ))
      hc.continuousAt hc.locallyIntegrable

/-- Concrete 3D witness for `ballStepMollifier` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem ballStepMollifier_fin_three_witness (x₀ : EuclideanSpace ℝ (Fin 3)) :
    (∀ {σ : ℝ}, 0 < σ → volume.real (Metric.closedBall x₀ σ) = σ ^ 3 * (Real.pi * 4 / 3) ∧
      ballStepMollifier x₀ σ x₀ = (σ ^ 3 * (Real.pi * 4 / 3))⁻¹ ∧ 0 < ballStepMollifier x₀ σ x₀ ∧
      ∫ y : EuclideanSpace ℝ (Fin 3), ballStepMollifier x₀ σ y = 1) ∧
    Tendsto (fun σ : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin 3),
        ballStepMollifier x₀ σ y * (‖y‖ ^ 2 + 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (‖x₀‖ ^ 2 + 1)) := by
  refine ⟨fun {σ} hσ ↦ ?_, ?_⟩
  · have hvol : volume.real (Metric.closedBall x₀ σ) = σ ^ 3 * (Real.pi * 4 / 3) := by
      rw [Measure.real_def, EuclideanSpace.volume_closedBall_fin_three x₀ σ, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal hσ.le, ENNReal.toReal_ofReal (by positivity)]
    have hval : ballStepMollifier x₀ σ x₀ = (σ ^ 3 * (Real.pi * 4 / 3))⁻¹ := by
      rw [ballStepMollifier_of_mem (Metric.mem_closedBall_self hσ.le), hvol]
    refine ⟨hvol, hval, ?_, integral_ballStepMollifier x₀ hσ⟩
    rw [hval]; have hpi : 0 < Real.pi := Real.pi_pos; positivity
  · have hc : Continuous (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2 + 1) := by fun_prop
    exact tendsto_integral_ballStepMollifier_nhdsWithin_zero (x₀ := x₀)
      hc.continuousAt hc.locallyIntegrable
end MollifierWitnesses
end MeasureTheory

end
