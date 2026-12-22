module

public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Optimization.Control.Controllability.Steering
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Continuous-Time LTI Minimum-Energy Gramian Steering and Reachable Ellipsoids

This module develops continuous-time linear time-invariant (LTI) weighted controllability
Gramians, minimum-energy Gramian steering controls, and unit-energy reachable ellipsoid
characterizations on finite-dimensional real state and input spaces:

1. **Weighted continuous-time controllability Gramian**: the matrix-weighted Gramian
   `PaperLib.Dynamics.weightedGramian A B R t = ∫ τ in 0..t, e^{τ A} B R⁻¹ Bᵀ e^{τ Aᵀ} dτ`,
   its symmetry under `R.IsSymm` and `IsUnit R`, positive semidefiniteness for `R.PosDef` and
   `0 ≤ t`, positive definiteness and invertibility under Kalman controllability
   `Matrix.IsControllable A B` and `R.PosDef` via functional-calculus square-root factorization
   `CFC.sqrt R⁻¹` and `Matrix.posDef_weightedControllabilityGramian_of_isControllable`, Loewner
   monotonicity in the horizon `t ≤ T`, and Loewner antitonicity of the inverse Gramian
   `P_T⁻¹ ≤ P_t⁻¹` for `0 < t ≤ T`.
2. **Zero-initial-state LTI trajectories and minimum-energy steering**: the zero-initial-state
   forced trajectory `PaperLib.Dynamics.ltiZeroInitState`, its variation-of-constants equivalence
   and differentiability `PaperLib.Dynamics.hasDerivAt_ltiZeroInitState`, the Gramian
   minimum-energy input `PaperLib.Dynamics.minEnergySteeringInput`, exact terminal steering,
   Pythagorean energy decomposition `PaperLib.Dynamics.energy_eq_add_sub_minEnergySteeringInput`,
   minimum-energy optimality, and exact identification
   `PaperLib.Dynamics.reachableSet_eq_terminalEllipsoid` of both the continuous-control and
   `IntervalIntegrable`-control unit-energy reachable sets with the terminal Gramian ellipsoid
   `{xf | xf ⬝ᵥ ((weightedGramian A B R T)⁻¹ *ᵥ xf) ≤ 1}`.
3. **Concrete `Fin 2` double-integrator evaluations**: closed-form matrix exponential, Gramian,
   inverse Gramian, boundary unit-energy steering
   `PaperLib.Dynamics.doubleIntegrator_boundary_steering_fin_two`, and horizon-separation
   `PaperLib.Dynamics.doubleIntegrator_ellipsoid_separation_fin_two` for the `Fin 2` double
   integrator.

## Main declarations

- `PaperLib.Dynamics.weightedGramian`, `PaperLib.Dynamics.weightedGramian_def`,
  `PaperLib.Dynamics.weightedGramian_zero`, `PaperLib.Dynamics.transpose_weightedGramian`,
  `PaperLib.Dynamics.isSymm_weightedGramian`, `PaperLib.Dynamics.posSemidef_weightedGramian`,
  `PaperLib.Dynamics.posDef_weightedGramian_of_isControllable`,
  `PaperLib.Dynamics.isControllable_of_posDef_weightedGramian`,
  `PaperLib.Dynamics.isControllable_iff_posDef_weightedGramian`,
  `PaperLib.Dynamics.isUnit_weightedGramian_of_isControllable`,
  `PaperLib.Dynamics.isUnit_weightedGramian_iff_isControllable`,
  `PaperLib.Dynamics.weightedGramian_mono`, `PaperLib.Dynamics.weightedGramian_inv_anti`.
- `PaperLib.Dynamics.ltiZeroInitState`, `PaperLib.Dynamics.ltiZeroInitState_def`,
  `PaperLib.Dynamics.ltiZeroInitState_zero`, `PaperLib.Dynamics.ltiZeroInitState_zero_control`,
  `PaperLib.Dynamics.ltiZeroInitState_eq_linearVariationOfConstants`,
  `PaperLib.Dynamics.hasDerivAt_ltiZeroInitState`.
- `PaperLib.Dynamics.minEnergySteeringInput`, `PaperLib.Dynamics.minEnergySteeringInput_def`,
  `PaperLib.Dynamics.minEnergySteeringInput_zero_right`,
  `PaperLib.Dynamics.continuous_minEnergySteeringInput`,
  `PaperLib.Dynamics.ltiZeroInitState_minEnergySteeringInput`,
  `PaperLib.Dynamics.energy_minEnergySteeringInput`,
  `PaperLib.Dynamics.energy_eq_add_sub_minEnergySteeringInput`,
  `PaperLib.Dynamics.le_energy_of_ltiZeroInitState_eq`,
  `PaperLib.Dynamics.energy_eq_min_iff_of_ltiZeroInitState_eq`,
  `PaperLib.Dynamics.reachableSet_eq_terminalEllipsoid`.
- `PaperLib.Dynamics.doubleIntegratorA`, `PaperLib.Dynamics.doubleIntegratorA_def`,
  `PaperLib.Dynamics.doubleIntegratorA_apply`, `PaperLib.Dynamics.doubleIntegratorB`,
  `PaperLib.Dynamics.doubleIntegratorB_def`, `PaperLib.Dynamics.doubleIntegratorB_apply`,
  `PaperLib.Dynamics.isControllable_doubleIntegrator`,
  `PaperLib.Dynamics.exp_doubleIntegratorA`, `PaperLib.Dynamics.weightedGramian_doubleIntegrator`,
  `PaperLib.Dynamics.inv_weightedGramian_doubleIntegrator`,
  `PaperLib.Dynamics.doubleIntegrator_boundary_steering_fin_two`,
  `PaperLib.Dynamics.doubleIntegrator_ellipsoid_separation_fin_two`.

## Implementation notes

Built on the linear variation-of-constants and weighted controllability Gramian framework of
`PaperLib.Optimization.Control.Controllability.ContinuousGramian`. All results in this module are
proved using only standard Lean axioms.

## References

* R. W. Brockett, *Finite Dimensional Linear Systems*, Society for Industrial and Applied
  Mathematics, 2015, doi:10.1137/1.9781611973884.
* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  doi:10.1017/CBO9780511804441.
* Alexey Peregudin, *Sharp Quadratic Majorants of Weighted Power Means of Quadratic Forms*,
  arXiv:2609.39921 (2026) (source licensed under CC BY 4.0).
-/

public section

open Matrix MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace PaperLib.Dynamics

/-! ### Auxiliary continuous-linear-map and matrix-order helpers -/

section Helpers

private lemma continuous_exp_smul {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • A) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const A t).continuousAt

private noncomputable def evalMulVecCLM {n : Type*} [Fintype n] (v : n → ℝ) :
    Matrix n n ℝ →L[ℝ] (n → ℝ) :=
  (LinearMap.mk₂ ℝ (fun (M : Matrix n n ℝ) (w : n → ℝ) ↦ M *ᵥ w)
    (fun _ _ _ ↦ add_mulVec _ _ _) (fun _ _ _ ↦ smul_mulVec _ _ _)
    (fun _ _ _ ↦ mulVec_add _ _ _) (fun _ _ _ ↦ mulVec_smul _ _ _)).flip v
    |>.toContinuousLinearMap

private noncomputable def dotProductCLM {n : Type*} [Fintype n] (η : n → ℝ) :
    (n → ℝ) →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (fun a b : n → ℝ ↦ a ⬝ᵥ b)
    add_dotProduct (fun c a b ↦ by simp [smul_dotProduct])
    dotProduct_add (fun c a b ↦ by simp [dotProduct_smul]) η).toContinuousLinearMap

private noncomputable def transposeLinearIsometry {n : Type*} [Fintype n] [DecidableEq n] :
    Matrix n n ℝ →ₗᵢ[ℝ] Matrix n n ℝ where
  toLinearMap := (Matrix.transposeLinearEquiv n n ℝ ℝ).toLinearMap
  norm_map' M := by
    change ‖Mᵀ‖ = ‖M‖
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M

private lemma intervalIntegrable_continuous_dotProduct {r : Type*} [Fintype r]
    {f g : ℝ → r → ℝ} {a b : ℝ} (hf : Continuous f) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun τ ↦ f τ ⬝ᵥ g τ) volume a b := by
  have heq : (fun τ ↦ f τ ⬝ᵥ g τ) = ∑ j : r, fun τ ↦ f τ j * g τ j := by
    ext τ
    simp [dotProduct]
  rw [heq]
  refine IntervalIntegrable.sum Finset.univ fun j _ ↦ ?_
  have hfj : ContinuousOn (fun τ ↦ f τ j) (Set.uIcc a b) :=
    ((continuous_apply j).comp hf).continuousOn
  let proj : (r → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) j
  have hgj : IntervalIntegrable (fun τ ↦ g τ j) volume a b :=
    ⟨proj.integrable_comp hg.1, proj.integrable_comp hg.2⟩
  exact hgj.continuousOn_smul hfj

private lemma intervalIntegrable_exp_sub_mulVec {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] (A : Matrix n n ℝ) (B : Matrix n r ℝ) {u : ℝ → r → ℝ} {a b t : ℝ}
    (hu : IntervalIntegrable u volume a b) :
    IntervalIntegrable (fun τ ↦ NormedSpace.exp ((t - τ) • A) *ᵥ (B *ᵥ u τ)) volume a b := by
  have hBu : IntervalIntegrable (fun τ ↦ B *ᵥ u τ) volume a b :=
    ⟨B.mulVecLin.toContinuousLinearMap.integrable_comp hu.1,
      B.mulVecLin.toContinuousLinearMap.integrable_comp hu.2⟩
  have heq : (fun τ ↦ NormedSpace.exp ((t - τ) • A) *ᵥ (B *ᵥ u τ)) =
      ∑ i : n, ∑ j : n, fun τ ↦
        NormedSpace.exp ((t - τ) • A) i j • Pi.single i ((B *ᵥ u τ) j) := by
    ext τ i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [heq]
  refine IntervalIntegrable.sum Finset.univ fun i _ ↦ ?_
  refine IntervalIntegrable.sum Finset.univ fun j _ ↦ ?_
  have hMcont : Continuous fun τ : ℝ ↦ NormedSpace.exp ((t - τ) • A) :=
    (continuous_exp_smul A).comp (continuous_const.sub continuous_id)
  have hMij : ContinuousOn (fun τ ↦ NormedSpace.exp ((t - τ) • A) i j) (Set.uIcc a b) :=
    ((continuous_apply j).comp (continuous_apply i : Continuous fun N : Matrix n n ℝ ↦ N i)
      |>.comp hMcont).continuousOn
  let L : (n → ℝ) →L[ℝ] (n → ℝ) :=
    (LinearMap.single ℝ (fun _ : n ↦ ℝ) i).toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) j)
  have hBij : IntervalIntegrable (fun τ ↦ Pi.single (M := fun _ : n ↦ ℝ) i ((B *ᵥ u τ) j))
      volume a b :=
    ⟨L.integrable_comp hBu.1, L.integrable_comp hBu.2⟩
  exact hBij.continuousOn_smul hMij

private lemma continuousOn_dotProduct_mulVec {r : Type*} [Fintype r]
    {w : ℝ → r → ℝ} {a b : ℝ} (hw : ContinuousOn w (Set.Icc a b)) (R : Matrix r r ℝ) :
    ContinuousOn (fun τ ↦ w τ ⬝ᵥ (R *ᵥ w τ)) (Set.Icc a b) := by
  have hRw : ContinuousOn (fun τ ↦ R *ᵥ w τ) (Set.Icc a b) := by
    change ContinuousOn (fun τ ↦ R.mulVecLin.toContinuousLinearMap (w τ)) (Set.Icc a b)
    exact R.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn hw
  have hsum : ContinuousOn (∑ j : r, fun τ ↦ w τ j * (R *ᵥ w τ) j) (Set.Icc a b) :=
    Finset.sum_induction (fun j τ ↦ w τ j * (R *ᵥ w τ) j)
      (fun f ↦ ContinuousOn f (Set.Icc a b))
      (fun _ _ ha hb ↦ ha.add hb) continuousOn_const fun j _ ↦
      ((continuous_apply j).comp_continuousOn hw).mul
        ((continuous_apply j).comp_continuousOn hRw)
  convert hsum using 1
  ext τ
  simp [dotProduct]

private lemma integral_eq_zero_iff_of_continuousOn_nonneg {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg_cont : ContinuousOn g (Set.Icc a b)) (hg_nonneg : ∀ τ ∈ Set.Icc a b, 0 ≤ g τ) :
    (∫ τ in a..b, g τ) = 0 ↔ ∀ τ ∈ Set.Icc a b, g τ = 0 := by
  refine ⟨fun hint_zero ↦ ?_, fun hzero ↦ ?_⟩
  · have hg_int : IntervalIntegrable g volume a b := hg_cont.intervalIntegrable_of_Icc hab.le
    have hg_Ioo : ∀ s ∈ Set.Ioo a b, g s = 0 := by
      intro s hs
      by_contra hne
      have hpos : 0 < g s :=
        lt_of_le_of_ne (hg_nonneg s (Set.Ioo_subset_Icc_self hs)) (Ne.symm hne)
      have hcontAt : ContinuousAt g s := hg_cont.continuousAt (Icc_mem_nhds hs.1 hs.2)
      have hev : ∀ᶠ r in nhds s, 0 < g r ∧ r ∈ Set.Ioo a b :=
        (hcontAt.eventually (Ioi_mem_nhds hpos)).and (Ioo_mem_nhds hs.1 hs.2)
      obtain ⟨δ, _, hδ⟩ := Metric.eventually_nhds_iff.mp hev
      have hsub : Set.Ioo (s - δ) (s + δ) ⊆ Function.support g ∩ Set.Ioc a b := by
        intro r hr
        have hdist : dist r s < δ := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
        obtain ⟨hgr, hrIoo⟩ := hδ hdist
        exact ⟨Function.mem_support.mpr hgr.ne', Set.Ioo_subset_Ioc_self hrIoo⟩
      have h0ae : 0 ≤ᵐ[volume.restrict (Set.uIoc a b)] g := by
        rw [Filter.EventuallyLE, Set.uIoc_of_le hab.le, ae_restrict_iff' measurableSet_Ioc]
        exact Filter.Eventually.of_forall fun r hr ↦ hg_nonneg r (Set.Ioc_subset_Icc_self hr)
      have hmeas_pos : 0 < volume (Function.support g ∩ Set.Ioc a b) := by
        have hIoo_pos : 0 < volume (Set.Ioo (s - δ) (s + δ)) := by
          rw [Real.volume_Ioo]
          exact ENNReal.ofReal_pos.mpr (by linarith)
        exact hIoo_pos.trans_le (measure_mono hsub)
      have hpos_int : 0 < ∫ r in a..b, g r :=
        (intervalIntegral.integral_pos_iff_support_of_nonneg_ae' h0ae hg_int).mpr ⟨hab, hmeas_pos⟩
      linarith
    exact Set.EqOn.of_subset_closure (fun s hs ↦ hg_Ioo s hs) hg_cont continuousOn_const
      Set.Ioo_subset_Icc_self (by rw [closure_Ioo hab.ne])
  · rw [intervalIntegral.integral_of_le hab.le]
    exact setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ hzero τ (Set.Ioc_subset_Icc_self hτ)

private lemma inv_le_inv_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef) (hPQ : P ≤ Q) :
    Q⁻¹ ≤ P⁻¹ := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hP.inv.isHermitian.sub hQ.inv.isHermitian, fun x ↦ ?_⟩
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
  let y : n → ℝ := Q⁻¹ *ᵥ x
  have hP_symm : Pᵀ = P := hP.isHermitian
  have hPPinv : P *ᵥ (P⁻¹ *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit), one_mulVec]
  have hQQinv : Q *ᵥ y = x := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit), one_mulVec]
  have hsq : 0 ≤ (y - P⁻¹ *ᵥ x) ⬝ᵥ (P *ᵥ (y - P⁻¹ *ᵥ x)) := by
    simpa [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg (y - P⁻¹ *ᵥ x)
  have hcross : (P⁻¹ *ᵥ x) ⬝ᵥ (P *ᵥ y) = y ⬝ᵥ x := by
    rw [← Matrix.dotProduct_transpose_mulVec, hP_symm, hPPinv, dotProduct_comm]
  have hPinvx : (P⁻¹ *ᵥ x) ⬝ᵥ x = x ⬝ᵥ (P⁻¹ *ᵥ x) := dotProduct_comm _ _
  have hexp : (y - P⁻¹ *ᵥ x) ⬝ᵥ (P *ᵥ (y - P⁻¹ *ᵥ x)) =
      y ⬝ᵥ (P *ᵥ y) - 2 * (x ⬝ᵥ y) + x ⬝ᵥ (P⁻¹ *ᵥ x) := by
    rw [Matrix.mulVec_sub, hPPinv, sub_dotProduct, dotProduct_sub, dotProduct_sub, hcross, hPinvx,
      dotProduct_comm y x]
    ring
  have hmono : y ⬝ᵥ (P *ᵥ y) ≤ y ⬝ᵥ (Q *ᵥ y) := by
    have h0 : 0 ≤ y ⬝ᵥ ((Q - P) *ᵥ y) := by
      simpa [star_trivial] using hPQ.dotProduct_mulVec_nonneg y
    rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at h0
    exact h0
  have hQy : y ⬝ᵥ (Q *ᵥ y) = x ⬝ᵥ (Q⁻¹ *ᵥ x) := by
    rw [hQQinv, dotProduct_comm y x]
  linarith

end Helpers

/-! ### Weighted continuous-time controllability Gramian -/

section WeightedGramian

/-- The matrix-weighted continuous-time controllability Gramian on $[0, t]$:
$W(A, B, R, t) = \int_0^t e^{\tau A} B R^{-1} B^\top e^{\tau A^\top}\,d\tau$. -/
noncomputable def weightedGramian {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    (A : Matrix n n ℝ) (B : Matrix n r ℝ) (R : Matrix r r ℝ) (t : ℝ) : Matrix n n ℝ :=
  ∫ τ in 0..t, NormedSpace.exp (τ • A) * B * R⁻¹ * Bᵀ * NormedSpace.exp (τ • Aᵀ)

/-- Defining integral formula for `PaperLib.Dynamics.weightedGramian`. -/
theorem weightedGramian_def {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    (A : Matrix n n ℝ) (B : Matrix n r ℝ) (R : Matrix r r ℝ) (t : ℝ) :
    weightedGramian A B R t =
      ∫ τ in 0..t, NormedSpace.exp (τ • A) * B * R⁻¹ * Bᵀ * NormedSpace.exp (τ • Aᵀ) := by
  rfl

/-- At horizon $t = 0$, `PaperLib.Dynamics.weightedGramian` vanishes. -/
@[simp, grind =]
lemma weightedGramian_zero {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    (A : Matrix n n ℝ) (B : Matrix n r ℝ) (R : Matrix r r ℝ) :
    weightedGramian A B R 0 = 0 := by
  simp [weightedGramian]

/-- When $R$ is symmetric and invertible, transposing `PaperLib.Dynamics.weightedGramian A B R t`
leaves it unchanged. -/
@[simp]
lemma transpose_weightedGramian {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    (A : Matrix n n ℝ) (B : Matrix n r ℝ) {R : Matrix r r ℝ}
    (hR : R.IsSymm) (hR_unit : IsUnit R) (t : ℝ) :
    (weightedGramian A B R t)ᵀ = weightedGramian A B R t := by
  have hRinvT : (R⁻¹)ᵀ = R⁻¹ := by
    have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_unit
    have hmul : R * (R⁻¹)ᵀ = 1 := by
      calc
        R * (R⁻¹)ᵀ = Rᵀ * (R⁻¹)ᵀ := by rw [hR.eq]
        _ = (R⁻¹ * R)ᵀ := (Matrix.transpose_mul R⁻¹ R).symm
        _ = (1 : Matrix r r ℝ)ᵀ := by rw [Matrix.nonsing_inv_mul R hdet]
        _ = 1 := Matrix.transpose_one
    exact (Matrix.inv_eq_right_inv hmul).symm
  change transposeLinearIsometry (weightedGramian A B R t) = _
  rw [weightedGramian_def, ← transposeLinearIsometry.intervalIntegral_comp_comm]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  change (NormedSpace.exp (τ • A) * B * R⁻¹ * Bᵀ * NormedSpace.exp (τ • Aᵀ))ᵀ = _
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hRinvT, ← Matrix.exp_transpose,
    ← Matrix.exp_transpose, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

/-- When $R$ is symmetric and invertible, `PaperLib.Dynamics.weightedGramian A B R t` is
symmetric. -/
theorem isSymm_weightedGramian {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    (A : Matrix n n ℝ) (B : Matrix n r ℝ) {R : Matrix r r ℝ}
    (hR : R.IsSymm) (hR_unit : IsUnit R) (t : ℝ) :
    (weightedGramian A B R t).IsSymm :=
  transpose_weightedGramian A B hR hR_unit t

private lemma continuous_weightedGramianIntegrand {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] (A : Matrix n n ℝ) (B : Matrix n r ℝ) (R : Matrix r r ℝ) :
    Continuous fun τ : ℝ ↦ NormedSpace.exp (τ • A) * B * R⁻¹ * Bᵀ * NormedSpace.exp (τ • Aᵀ) :=
  ((((continuous_exp_smul A).matrix_mul continuous_const).matrix_mul continuous_const).matrix_mul
    continuous_const).matrix_mul (continuous_exp_smul Aᵀ)

private lemma integral_weightedGramian_eq_weightedControllabilityGramian {n r : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    (A : Matrix n n ℝ) (B : Matrix n r ℝ) {R : Matrix r r ℝ} (hR : R.PosDef)
    (a b : ℝ) :
    (∫ τ in a..b, NormedSpace.exp (τ • A) * B * R⁻¹ * Bᵀ * NormedSpace.exp (τ • Aᵀ)) =
      Matrix.weightedControllabilityGramian A (B * CFC.sqrt R⁻¹) 1 (-b) (-a) := by
  let S : Matrix r r ℝ := CFC.sqrt R⁻¹
  have hS_sq : S * S = R⁻¹ := CFC.sqrt_mul_sqrt_self R⁻¹ hR.inv.posSemidef.nonneg
  have hS_symm : Sᵀ = S := (CFC.sqrt_nonneg R⁻¹).posSemidef.isHermitian
  have hBS : (B * S) * (B * S)ᵀ = B * R⁻¹ * Bᵀ := by
    rw [Matrix.transpose_mul, hS_symm, Matrix.mul_assoc B S (S * Bᵀ), ← Matrix.mul_assoc S S Bᵀ,
      hS_sq, ← Matrix.mul_assoc]
  rw [Matrix.weightedControllabilityGramian_def]
  have hneg := intervalIntegral.integral_comp_neg
    (fun s : ℝ ↦ NormedSpace.exp (s • A) * B * R⁻¹ * Bᵀ * NormedSpace.exp (s • Aᵀ))
    (a := -b) (b := -a)
  rw [neg_neg, neg_neg] at hneg
  rw [← hneg]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [Pi.one_apply, one_smul]
  rw [Matrix.mul_assoc (NormedSpace.exp ((-s) • A)) (B * S) (B * S)ᵀ, hBS]
  simp only [Matrix.mul_assoc]

private lemma weightedGramian_eq_weightedControllabilityGramian {n r : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    (A : Matrix n n ℝ) (B : Matrix n r ℝ) {R : Matrix r r ℝ} (hR : R.PosDef) (t : ℝ) :
    weightedGramian A B R t =
      Matrix.weightedControllabilityGramian A (B * CFC.sqrt R⁻¹) 1 (-t) 0 := by
  rw [weightedGramian_def,
    integral_weightedGramian_eq_weightedControllabilityGramian A B hR 0 t, neg_zero]

private lemma isControllable_mul_of_isUnit {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {B : Matrix n r ℝ} {U : Matrix r r ℝ}
    (hctrl : Matrix.IsControllable A B) (hU : IsUnit U) :
    Matrix.IsControllable A (B * U) := by
  rw [Matrix.isControllable_iff, Matrix.reachableSubmodule_def, Submodule.eq_top_iff']
  rw [Matrix.isControllable_iff, Matrix.reachableSubmodule_def, Submodule.eq_top_iff'] at hctrl
  have hrange : ∀ k : ℕ,
      LinearMap.range ((A ^ k * (B * U)).mulVecLin) =
        LinearMap.range ((A ^ k * B).mulVecLin) := by
    intro k
    ext x
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨U *ᵥ v, by rw [← Matrix.mul_assoc, Matrix.mulVec_mulVec]⟩
    · rintro ⟨v, rfl⟩
      refine ⟨U⁻¹ *ᵥ v, ?_⟩
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc (A ^ k) B U, Matrix.mul_assoc (A ^ k * B) U U⁻¹,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU), Matrix.mul_one]
  intro x
  simpa only [hrange] using hctrl x

private lemma isUnit_cfcSqrt_inv {r : Type*} [Fintype r] [DecidableEq r]
    {R : Matrix r r ℝ} (hR : R.PosDef) :
    IsUnit (CFC.sqrt R⁻¹) :=
  isUnit_of_mul_isUnit_left
    ((CFC.sqrt_mul_sqrt_self R⁻¹ hR.inv.posSemidef.nonneg).symm ▸ hR.inv.isUnit)

/-- When $R$ is positive definite and $0 \le t$, `PaperLib.Dynamics.weightedGramian A B R t`
is positive semidefinite. -/
theorem posSemidef_weightedGramian {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    (A : Matrix n n ℝ) (B : Matrix n r ℝ) {R : Matrix r r ℝ} {t : ℝ}
    (hR : R.PosDef) (ht : 0 ≤ t) :
    (weightedGramian A B R t).PosSemidef := by
  rw [weightedGramian_eq_weightedControllabilityGramian A B hR t]
  exact Matrix.posSemidef_weightedControllabilityGramian A (B * CFC.sqrt R⁻¹)
    (neg_nonpos.mpr ht) continuousOn_const (fun _ _ ↦ zero_le_one)

/-- When $(A, B)$ is controllable, $R$ is positive definite, and $0 < t$,
`PaperLib.Dynamics.weightedGramian A B R t` is positive definite. -/
theorem posDef_weightedGramian_of_isControllable {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {B : Matrix n r ℝ} {R : Matrix r r ℝ} {t : ℝ}
    (hctrl : Matrix.IsControllable A B) (hR : R.PosDef) (ht : 0 < t) :
    (weightedGramian A B R t).PosDef := by
  rw [weightedGramian_eq_weightedControllabilityGramian A B hR t]
  have hctrl' : Matrix.IsControllable A (B * CFC.sqrt R⁻¹) :=
    isControllable_mul_of_isUnit hctrl (isUnit_cfcSqrt_inv hR)
  exact Matrix.posDef_weightedControllabilityGramian_of_isControllable hctrl'
    (neg_lt_zero.mpr ht) continuousOn_const (fun _ _ ↦ zero_le_one)
    ⟨-t / 2, ⟨by linarith, by linarith⟩, zero_lt_one⟩

/-- Conversely, positive definiteness of `PaperLib.Dynamics.weightedGramian A B R t` for
$R \succ 0$ and $0 \le t$ implies Kalman controllability of $(A, B)$. -/
theorem isControllable_of_posDef_weightedGramian {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {B : Matrix n r ℝ} {R : Matrix r r ℝ} {t : ℝ}
    (hR : R.PosDef) (ht : 0 ≤ t) (hW : (weightedGramian A B R t).PosDef) :
    Matrix.IsControllable A B := by
  rw [weightedGramian_eq_weightedControllabilityGramian A B hR t] at hW
  have hctrl' : Matrix.IsControllable A (B * CFC.sqrt R⁻¹) :=
    Matrix.isControllable_of_posDef_weightedControllabilityGramian (neg_nonpos.mpr ht)
      continuousOn_const hW
  have hU : IsUnit (CFC.sqrt R⁻¹) := isUnit_cfcSqrt_inv hR
  have hctrl'' : Matrix.IsControllable A ((B * CFC.sqrt R⁻¹) * (CFC.sqrt R⁻¹)⁻¹) :=
    isControllable_mul_of_isUnit hctrl' (Matrix.isUnit_nonsing_inv_iff.mpr hU)
  rwa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU),
    Matrix.mul_one] at hctrl''

/-- Kalman controllability characterization via `PaperLib.Dynamics.weightedGramian`: for
$R \succ 0$ and $t > 0$, $(A, B)$ is controllable if and only if
`PaperLib.Dynamics.weightedGramian A B R t` is positive definite. -/
theorem isControllable_iff_posDef_weightedGramian {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {B : Matrix n r ℝ} {R : Matrix r r ℝ} {t : ℝ}
    (hR : R.PosDef) (ht : 0 < t) :
    Matrix.IsControllable A B ↔ (weightedGramian A B R t).PosDef :=
  ⟨fun h ↦ posDef_weightedGramian_of_isControllable h hR ht,
    isControllable_of_posDef_weightedGramian hR ht.le⟩

/-- When $(A, B)$ is controllable, $R$ is positive definite, and $0 < t$,
`PaperLib.Dynamics.weightedGramian A B R t` is invertible (`IsUnit`). -/
theorem isUnit_weightedGramian_of_isControllable {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {B : Matrix n r ℝ} {R : Matrix r r ℝ} {t : ℝ}
    (hctrl : Matrix.IsControllable A B) (hR : R.PosDef) (ht : 0 < t) :
    IsUnit (weightedGramian A B R t) :=
  (posDef_weightedGramian_of_isControllable hctrl hR ht).isUnit

/-- For $R \succ 0$ and $t > 0$, invertibility (`IsUnit`) of
`PaperLib.Dynamics.weightedGramian A B R t` is equivalent to Kalman controllability of $(A, B)$. -/
theorem isUnit_weightedGramian_iff_isControllable {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {B : Matrix n r ℝ} {R : Matrix r r ℝ} {t : ℝ}
    (hR : R.PosDef) (ht : 0 < t) :
    IsUnit (weightedGramian A B R t) ↔ Matrix.IsControllable A B :=
  (posSemidef_weightedGramian A B hR ht.le).posDef_iff_isUnit.symm.trans
    (isControllable_iff_posDef_weightedGramian hR ht).symm

/-- Loewner monotonicity of `PaperLib.Dynamics.weightedGramian` in the horizon: when $R$ is
positive definite and $0 \le t \le T$, $W(A, B, R, t) \le W(A, B, R, T)$. -/
@[gcongr]
theorem weightedGramian_mono {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    (A : Matrix n n ℝ) (B : Matrix n r ℝ) {R : Matrix r r ℝ} {t T : ℝ}
    (hR : R.PosDef) (ht : 0 ≤ t) (htT : t ≤ T) :
    weightedGramian A B R t ≤ weightedGramian A B R T := by
  rw [Matrix.le_iff]
  have hint0t : IntervalIntegrable
      (fun τ : ℝ ↦ NormedSpace.exp (τ • A) * B * R⁻¹ * Bᵀ * NormedSpace.exp (τ • Aᵀ))
      volume 0 t :=
    (continuous_weightedGramianIntegrand A B R).continuousOn.intervalIntegrable_of_Icc ht
  have hinttT : IntervalIntegrable
      (fun τ : ℝ ↦ NormedSpace.exp (τ • A) * B * R⁻¹ * Bᵀ * NormedSpace.exp (τ • Aᵀ))
      volume t T :=
    (continuous_weightedGramianIntegrand A B R).continuousOn.intervalIntegrable_of_Icc htT
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint0t hinttT
  rw [weightedGramian_def, weightedGramian_def, ← hadd, add_sub_cancel_left,
    integral_weightedGramian_eq_weightedControllabilityGramian A B hR t T]
  exact Matrix.posSemidef_weightedControllabilityGramian A (B * CFC.sqrt R⁻¹)
    (neg_le_neg htT) continuousOn_const (fun _ _ ↦ zero_le_one)

/-- Loewner antitonicity of the inverse weighted Gramian: when $(A, B)$ is controllable, $R$ is
positive definite, and $0 < t \le T$, $W(A, B, R, T)^{-1} \le W(A, B, R, t)^{-1}$. -/
theorem weightedGramian_inv_anti {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {B : Matrix n r ℝ} {R : Matrix r r ℝ} {t T : ℝ}
    (hctrl : Matrix.IsControllable A B) (hR : R.PosDef) (ht : 0 < t) (htT : t ≤ T) :
    (weightedGramian A B R T)⁻¹ ≤ (weightedGramian A B R t)⁻¹ :=
  inv_le_inv_of_posDef
    (posDef_weightedGramian_of_isControllable hctrl hR ht)
    (posDef_weightedGramian_of_isControllable hctrl hR (ht.trans_le htT))
    (weightedGramian_mono A B hR ht.le htT)

end WeightedGramian

/-! ### Zero-initial-state LTI trajectories and minimum-energy Gramian steering -/

section MinimumEnergySteering

/-- Zero-initial-state forced LTI state trajectory at time $t$:
$x(t; u) = \int_0^t e^{(t - \tau) A} B u(\tau)\,d\tau$. -/
noncomputable def ltiZeroInitState {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    (A : Matrix n n ℝ) (B : Matrix n r ℝ) (u : ℝ → r → ℝ) (t : ℝ) : n → ℝ :=
  ∫ τ in 0..t, NormedSpace.exp ((t - τ) • A) *ᵥ (B *ᵥ u τ)

/-- Defining integral formula for `PaperLib.Dynamics.ltiZeroInitState`. -/
theorem ltiZeroInitState_def {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    (A : Matrix n n ℝ) (B : Matrix n r ℝ) (u : ℝ → r → ℝ) (t : ℝ) :
    ltiZeroInitState A B u t =
      ∫ τ in 0..t, NormedSpace.exp ((t - τ) • A) *ᵥ (B *ᵥ u τ) := by
  rfl

/-- At $t = 0$, `PaperLib.Dynamics.ltiZeroInitState` equals $0$. -/
@[simp, grind =]
lemma ltiZeroInitState_zero {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    (A : Matrix n n ℝ) (B : Matrix n r ℝ) (u : ℝ → r → ℝ) :
    ltiZeroInitState A B u 0 = 0 := by
  simp [ltiZeroInitState]

/-- Under identically zero control $u = 0$, `PaperLib.Dynamics.ltiZeroInitState` vanishes
identically. -/
@[simp, grind =]
lemma ltiZeroInitState_zero_control {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    (A : Matrix n n ℝ) (B : Matrix n r ℝ) (t : ℝ) :
    ltiZeroInitState A B 0 t = 0 := by
  simp [ltiZeroInitState]

/-- Identification of `PaperLib.Dynamics.ltiZeroInitState` with
`Matrix.linearVariationOfConstants` from zero initial state on $[0, t]$. -/
theorem ltiZeroInitState_eq_linearVariationOfConstants {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] (A : Matrix n n ℝ) (B : Matrix n r ℝ) (u : ℝ → r → ℝ) (t : ℝ) :
    ltiZeroInitState A B u t =
      Matrix.linearVariationOfConstants A (fun τ ↦ B *ᵥ u τ) 0 0 t := by
  rw [Matrix.linearVariationOfConstants_def, mulVec_zero, zero_add, ltiZeroInitState_def]

/-- Differentiability of `PaperLib.Dynamics.ltiZeroInitState A B u` on $(0, T)$ when $u$ is
continuous on $[0, T]$: $\frac{d}{dt} x(t; u) = A x(t; u) + B u(t)$. -/
theorem hasDerivAt_ltiZeroInitState {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    (A : Matrix n n ℝ) (B : Matrix n r ℝ) {u : ℝ → r → ℝ} {T t : ℝ}
    (hu : ContinuousOn u (Set.Icc 0 T)) (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (ltiZeroInitState A B u) (A *ᵥ ltiZeroInitState A B u t + B *ᵥ u t) t := by
  have hT : 0 ≤ T := ht.1.le.trans ht.2.le
  set f : ℝ → n → ℝ := fun τ ↦ B *ᵥ u τ
  have hf_cont : ContinuousOn f (Set.Icc 0 T) := by
    change ContinuousOn (fun τ ↦ B.mulVecLin.toContinuousLinearMap (u τ)) (Set.Icc 0 T)
    exact B.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn hu
  have hf_int : IntervalIntegrable f volume 0 T := hf_cont.intervalIntegrable_of_Icc hT
  have hx_eq : ltiZeroInitState A B u = Matrix.linearVariationOfConstants A f 0 0 :=
    funext fun s ↦ ltiZeroInitState_eq_linearVariationOfConstants A B u s
  have hx_cont : ContinuousOn (ltiZeroInitState A B u) (Set.Icc 0 T) := by
    rw [hx_eq]
    exact Matrix.continuousOn_linearVariationOfConstants A 0 hT hf_int
  set g : ℝ → n → ℝ := fun s ↦ A *ᵥ ltiZeroInitState A B u s + f s
  have hg_cont : ContinuousOn g (Set.Icc 0 T) := by
    change ContinuousOn (fun s ↦ A.mulVecLin.toContinuousLinearMap (ltiZeroInitState A B u s) + f s)
      (Set.Icc 0 T)
    exact (A.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn hx_cont).add hf_cont
  have hev : ltiZeroInitState A B u =ᶠ[nhds t] fun s ↦ ∫ r in 0..s, g r := by
    refine Filter.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2) fun s hs ↦ ?_
    rw [ltiZeroInitState_eq_linearVariationOfConstants]
    simpa [g, f, ltiZeroInitState_eq_linearVariationOfConstants] using
      Matrix.integralEq_linearVariationOfConstants A 0 hT hf_int s hs
  have hg_int : IntervalIntegrable g volume 0 t :=
    (hg_cont.mono (Set.Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
  have hg_meas : StronglyMeasurableAtFilter g (nhds t) volume :=
    (hg_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
  have hg_at : ContinuousAt g t := hg_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
  exact (intervalIntegral.integral_hasDerivAt_right hg_int hg_meas hg_at).congr_of_eventuallyEq
    hev

/-- Minimum-energy Gramian steering input on $[0, t]$ toward target state $x_f$:
$u^\star(\tau) = R^{-1} B^\top e^{(t - \tau) A^\top} W(A, B, R, t)^{-1} x_f$. -/
noncomputable def minEnergySteeringInput {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    (A : Matrix n n ℝ) (B : Matrix n r ℝ) (R : Matrix r r ℝ) (t : ℝ) (xf : n → ℝ)
    (τ : ℝ) : r → ℝ :=
  R⁻¹ *ᵥ (Bᵀ *ᵥ (NormedSpace.exp ((t - τ) • Aᵀ) *ᵥ ((weightedGramian A B R t)⁻¹ *ᵥ xf)))

/-- Defining formula for `PaperLib.Dynamics.minEnergySteeringInput`. -/
theorem minEnergySteeringInput_def {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    (A : Matrix n n ℝ) (B : Matrix n r ℝ) (R : Matrix r r ℝ) (t : ℝ) (xf : n → ℝ)
    (τ : ℝ) :
    minEnergySteeringInput A B R t xf τ =
      R⁻¹ *ᵥ (Bᵀ *ᵥ (NormedSpace.exp ((t - τ) • Aᵀ) *ᵥ ((weightedGramian A B R t)⁻¹ *ᵥ xf))) := by
  rfl

/-- For zero target state $x_f = 0$, `PaperLib.Dynamics.minEnergySteeringInput` vanishes
identically. -/
@[simp, grind =]
lemma minEnergySteeringInput_zero_right {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    (A : Matrix n n ℝ) (B : Matrix n r ℝ) (R : Matrix r r ℝ) (t τ : ℝ) :
    minEnergySteeringInput A B R t 0 τ = 0 := by
  simp [minEnergySteeringInput]

/-- Global continuity of `PaperLib.Dynamics.minEnergySteeringInput A B R t xf` in
$\tau \in \mathbb{R}$. -/
@[fun_prop]
theorem continuous_minEnergySteeringInput {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    (A : Matrix n n ℝ) (B : Matrix n r ℝ) (R : Matrix r r ℝ) (t : ℝ) (xf : n → ℝ) :
    Continuous (minEnergySteeringInput A B R t xf) := by
  have h1 : Continuous fun τ : ℝ ↦
      NormedSpace.exp ((t - τ) • Aᵀ) *ᵥ ((weightedGramian A B R t)⁻¹ *ᵥ xf) :=
    (evalMulVecCLM ((weightedGramian A B R t)⁻¹ *ᵥ xf)).continuous.comp
      ((continuous_exp_smul Aᵀ).comp (continuous_const.sub continuous_id))
  have h2 : Continuous fun τ : ℝ ↦
      Bᵀ *ᵥ (NormedSpace.exp ((t - τ) • Aᵀ) *ᵥ ((weightedGramian A B R t)⁻¹ *ᵥ xf)) := by
    change Continuous fun τ : ℝ ↦ Bᵀ.mulVecLin.toContinuousLinearMap
      (NormedSpace.exp ((t - τ) • Aᵀ) *ᵥ ((weightedGramian A B R t)⁻¹ *ᵥ xf))
    exact Bᵀ.mulVecLin.toContinuousLinearMap.continuous.comp h1
  change Continuous fun τ : ℝ ↦ R⁻¹.mulVecLin.toContinuousLinearMap
    (Bᵀ *ᵥ (NormedSpace.exp ((t - τ) • Aᵀ) *ᵥ ((weightedGramian A B R t)⁻¹ *ᵥ xf)))
  exact R⁻¹.mulVecLin.toContinuousLinearMap.continuous.comp h2

private lemma ltiZeroInitState_gramianInput {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    (A : Matrix n n ℝ) (B : Matrix n r ℝ) (R : Matrix r r ℝ) (t : ℝ) (η : n → ℝ) :
    ltiZeroInitState A B
      (fun τ ↦ R⁻¹ *ᵥ (Bᵀ *ᵥ (NormedSpace.exp ((t - τ) • Aᵀ) *ᵥ η))) t =
      weightedGramian A B R t *ᵥ η := by
  rw [ltiZeroInitState_def]
  have hsub : (∫ τ in 0..t,
      NormedSpace.exp ((t - τ) • A) *ᵥ
        (B *ᵥ (R⁻¹ *ᵥ (Bᵀ *ᵥ (NormedSpace.exp ((t - τ) • Aᵀ) *ᵥ η))))) =
      ∫ s in 0..t,
        (NormedSpace.exp (s • A) * B * R⁻¹ * Bᵀ * NormedSpace.exp (s • Aᵀ)) *ᵥ η := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun s : ℝ ↦ (NormedSpace.exp (s • A) * B * R⁻¹ * Bᵀ * NormedSpace.exp (s • Aᵀ)) *ᵥ η)
      t (a := 0) (b := t)
    rw [sub_self, sub_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hsub, weightedGramian_def]
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ NormedSpace.exp (s • A) * B * R⁻¹ * Bᵀ * NormedSpace.exp (s • Aᵀ))
      volume 0 t :=
    (continuous_weightedGramianIntegrand A B R).intervalIntegrable 0 t
  change (∫ s in 0..t, evalMulVecCLM η
      (NormedSpace.exp (s • A) * B * R⁻¹ * Bᵀ * NormedSpace.exp (s • Aᵀ))) =
    evalMulVecCLM η (∫ τ in 0..t, NormedSpace.exp (τ • A) * B * R⁻¹ * Bᵀ *
      NormedSpace.exp (τ • Aᵀ))
  exact ContinuousLinearMap.intervalIntegral_comp_comm (evalMulVecCLM η) hint

private lemma integral_gramianInput_dotProduct_mulVec {n r : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    (A : Matrix n n ℝ) (B : Matrix n r ℝ) {R : Matrix r r ℝ}
    (hR_symm : Rᵀ = R) (hR_unit : IsUnit R) (t : ℝ) (η : n → ℝ)
    {w : ℝ → r → ℝ} (hw : IntervalIntegrable w volume 0 t) :
    (∫ τ in 0..t,
        (R⁻¹ *ᵥ (Bᵀ *ᵥ (NormedSpace.exp ((t - τ) • Aᵀ) *ᵥ η))) ⬝ᵥ (R *ᵥ w τ)) =
      η ⬝ᵥ ltiZeroInitState A B w t := by
  have hint : IntervalIntegrable (fun τ ↦ NormedSpace.exp ((t - τ) • A) *ᵥ (B *ᵥ w τ))
      volume 0 t :=
    intervalIntegrable_exp_sub_mulVec A B hw
  have hcomm := (dotProductCLM η).intervalIntegral_comp_comm hint
  change _ = dotProductCLM η (ltiZeroInitState A B w t)
  rw [ltiZeroInitState_def, ← hcomm]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  change (R⁻¹ *ᵥ (Bᵀ *ᵥ (NormedSpace.exp ((t - τ) • Aᵀ) *ᵥ η))) ⬝ᵥ (R *ᵥ w τ) =
    η ⬝ᵥ (NormedSpace.exp ((t - τ) • A) *ᵥ (B *ᵥ w τ))
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hR_symm, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hR_unit), one_mulVec,
    ← Matrix.transpose_smul, Matrix.exp_transpose, Matrix.mulVec_transpose, ← dotProduct_mulVec,
    Matrix.mulVec_transpose, ← dotProduct_mulVec]

/-- Exact terminal steering: when $(A, B)$ is controllable, $R \succ 0$, and $t > 0$,
`PaperLib.Dynamics.minEnergySteeringInput A B R t xf` steers $0$ to $x_f$ at time $t$. -/
theorem ltiZeroInitState_minEnergySteeringInput {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {B : Matrix n r ℝ} {R : Matrix r r ℝ} {t : ℝ}
    (hctrl : Matrix.IsControllable A B) (hR : R.PosDef) (ht : 0 < t) (xf : n → ℝ) :
    ltiZeroInitState A B (minEnergySteeringInput A B R t xf) t = xf := by
  have hW : IsUnit (weightedGramian A B R t) :=
    isUnit_weightedGramian_of_isControllable hctrl hR ht
  have hmin : minEnergySteeringInput A B R t xf =
      fun τ ↦ R⁻¹ *ᵥ (Bᵀ *ᵥ (NormedSpace.exp ((t - τ) • Aᵀ) *ᵥ
        ((weightedGramian A B R t)⁻¹ *ᵥ xf))) := rfl
  rw [hmin, ltiZeroInitState_gramianInput, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hW), one_mulVec]

/-- Exact quadratic control energy of `PaperLib.Dynamics.minEnergySteeringInput A B R t xf` on
$[0, t]$:
$\int_0^t u^\star(\tau) \cdot (R u^\star(\tau))\,d\tau = x_f \cdot (W(A, B, R, t)^{-1} x_f)$. -/
theorem energy_minEnergySteeringInput {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {B : Matrix n r ℝ} {R : Matrix r r ℝ} {t : ℝ}
    (hctrl : Matrix.IsControllable A B) (hR : R.PosDef) (ht : 0 < t) (xf : n → ℝ) :
    (∫ τ in 0..t, minEnergySteeringInput A B R t xf τ ⬝ᵥ
        (R *ᵥ minEnergySteeringInput A B R t xf τ)) =
      xf ⬝ᵥ ((weightedGramian A B R t)⁻¹ *ᵥ xf) := by
  have huStar_int : IntervalIntegrable (minEnergySteeringInput A B R t xf) volume 0 t :=
    (continuous_minEnergySteeringInput A B R t xf).intervalIntegrable 0 t
  have hR_symm : Rᵀ = R := hR.isHermitian
  change (∫ τ in 0..t, (R⁻¹ *ᵥ (Bᵀ *ᵥ (NormedSpace.exp ((t - τ) • Aᵀ) *ᵥ
      ((weightedGramian A B R t)⁻¹ *ᵥ xf)))) ⬝ᵥ
    (R *ᵥ minEnergySteeringInput A B R t xf τ)) = _
  rw [integral_gramianInput_dotProduct_mulVec A B hR_symm hR.isUnit t _ huStar_int,
    ltiZeroInitState_minEnergySteeringInput hctrl hR ht xf, dotProduct_comm]

/-- Pythagorean energy decomposition: for every interval-integrable control $u$ on $[0, t]$ with
interval-integrable quadratic integrand steering $0$ to $x_f$ at time $t > 0$,
$\int_0^t u \cdot R u = x_f \cdot W(t)^{-1} x_f + \int_0^t (u - u^\star) \cdot R (u - u^\star)$. -/
theorem energy_eq_add_sub_minEnergySteeringInput {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {B : Matrix n r ℝ} {R : Matrix r r ℝ} {t : ℝ} {xf : n → ℝ}
    {u : ℝ → r → ℝ}
    (hctrl : Matrix.IsControllable A B) (hR : R.PosDef) (ht : 0 < t)
    (hu_int : IntervalIntegrable u volume 0 t)
    (hE_int : IntervalIntegrable (fun τ ↦ u τ ⬝ᵥ (R *ᵥ u τ)) volume 0 t)
    (hu : ltiZeroInitState A B u t = xf) :
    (∫ τ in 0..t, u τ ⬝ᵥ (R *ᵥ u τ)) =
      xf ⬝ᵥ ((weightedGramian A B R t)⁻¹ *ᵥ xf) +
        ∫ τ in 0..t, (u τ - minEnergySteeringInput A B R t xf τ) ⬝ᵥ
          (R *ᵥ (u τ - minEnergySteeringInput A B R t xf τ)) := by
  set uStar : ℝ → r → ℝ := minEnergySteeringInput A B R t xf
  have huStar_cont : Continuous uStar := continuous_minEnergySteeringInput A B R t xf
  have huStar_int : IntervalIntegrable uStar volume 0 t := huStar_cont.intervalIntegrable 0 t
  have hdiff_int : IntervalIntegrable (fun τ ↦ u τ - uStar τ) volume 0 t :=
    hu_int.sub huStar_int
  have hRuStar_cont : Continuous fun τ ↦ R *ᵥ uStar τ := by
    change Continuous fun τ ↦ R.mulVecLin.toContinuousLinearMap (uStar τ)
    exact R.mulVecLin.toContinuousLinearMap.continuous.comp huStar_cont
  have hEStar_int : IntervalIntegrable (fun τ ↦ uStar τ ⬝ᵥ (R *ᵥ uStar τ)) volume 0 t :=
    intervalIntegrable_continuous_dotProduct huStar_cont (hRuStar_cont.intervalIntegrable 0 t)
  have hR_symm : Rᵀ = R := hR.isHermitian
  have hcross_eq : (fun τ ↦ uStar τ ⬝ᵥ (R *ᵥ (u τ - uStar τ))) =
      fun τ ↦ (R *ᵥ uStar τ) ⬝ᵥ (u τ - uStar τ) := by
    ext τ
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hR_symm]
  have hcross_int : IntervalIntegrable (fun τ ↦ uStar τ ⬝ᵥ (R *ᵥ (u τ - uStar τ))) volume 0 t := by
    rw [hcross_eq]
    exact intervalIntegrable_continuous_dotProduct hRuStar_cont hdiff_int
  have hexpand : ∀ τ : ℝ, u τ ⬝ᵥ (R *ᵥ u τ) =
      uStar τ ⬝ᵥ (R *ᵥ uStar τ) + (u τ - uStar τ) ⬝ᵥ (R *ᵥ (u τ - uStar τ)) +
        2 * (uStar τ ⬝ᵥ (R *ᵥ (u τ - uStar τ))) := by
    intro τ
    have hu_split : u τ = uStar τ + (u τ - uStar τ) := (add_sub_cancel _ _).symm
    have hsym : (u τ - uStar τ) ⬝ᵥ (R *ᵥ uStar τ) = uStar τ ⬝ᵥ (R *ᵥ (u τ - uStar τ)) := by
      rw [dotProduct_comm (u τ - uStar τ), dotProduct_mulVec, ← Matrix.mulVec_transpose, hR_symm]
    conv_lhs => rw [hu_split]
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsym]
    ring
  have hdiff_E_int : IntervalIntegrable
      (fun τ ↦ (u τ - uStar τ) ⬝ᵥ (R *ᵥ (u τ - uStar τ))) volume 0 t := by
    have hsub : (fun τ ↦ (u τ - uStar τ) ⬝ᵥ (R *ᵥ (u τ - uStar τ))) =
        fun τ ↦ u τ ⬝ᵥ (R *ᵥ u τ) - uStar τ ⬝ᵥ (R *ᵥ uStar τ) -
          2 * (uStar τ ⬝ᵥ (R *ᵥ (u τ - uStar τ))) := by
      ext τ
      linarith [hexpand τ]
    rw [hsub]
    exact (hE_int.sub hEStar_int).sub (hcross_int.const_mul 2)
  have hstate_diff : ltiZeroInitState A B (fun τ ↦ u τ - uStar τ) t = 0 := by
    rw [ltiZeroInitState_def]
    have hsub : (fun τ ↦ NormedSpace.exp ((t - τ) • A) *ᵥ (B *ᵥ (u τ - uStar τ))) =
        fun τ ↦ NormedSpace.exp ((t - τ) • A) *ᵥ (B *ᵥ u τ) -
          NormedSpace.exp ((t - τ) • A) *ᵥ (B *ᵥ uStar τ) := by
      ext τ i
      simp [Matrix.mulVec_sub]
    rw [hsub, intervalIntegral.integral_sub (intervalIntegrable_exp_sub_mulVec A B hu_int)
      (intervalIntegrable_exp_sub_mulVec A B huStar_int)]
    change ltiZeroInitState A B u t - ltiZeroInitState A B uStar t = 0
    rw [hu, ltiZeroInitState_minEnergySteeringInput hctrl hR ht xf, sub_self]
  have horth : (∫ τ in 0..t, uStar τ ⬝ᵥ (R *ᵥ (u τ - uStar τ))) = 0 := by
    change (∫ τ in 0..t, (R⁻¹ *ᵥ (Bᵀ *ᵥ (NormedSpace.exp ((t - τ) • Aᵀ) *ᵥ
        ((weightedGramian A B R t)⁻¹ *ᵥ xf)))) ⬝ᵥ (R *ᵥ (u τ - uStar τ))) = 0
    rw [integral_gramianInput_dotProduct_mulVec A B hR_symm hR.isUnit t _ hdiff_int,
      hstate_diff, dotProduct_zero]
  simp_rw [hexpand]
  rw [intervalIntegral.integral_add (hEStar_int.add hdiff_E_int) (hcross_int.const_mul 2),
    intervalIntegral.integral_add hEStar_int hdiff_E_int, intervalIntegral.integral_const_mul,
    horth, mul_zero, add_zero, energy_minEnergySteeringInput hctrl hR ht xf]

/-- Minimum-energy lower bound: every control $u$ steering $0$ to $x_f$ at time $t > 0$ has
quadratic energy at least $x_f \cdot (W(A, B, R, t)^{-1} x_f)$. -/
theorem le_energy_of_ltiZeroInitState_eq {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {B : Matrix n r ℝ} {R : Matrix r r ℝ} {t : ℝ} {xf : n → ℝ}
    {u : ℝ → r → ℝ}
    (hctrl : Matrix.IsControllable A B) (hR : R.PosDef) (ht : 0 < t)
    (hu_int : IntervalIntegrable u volume 0 t)
    (hE_int : IntervalIntegrable (fun τ ↦ u τ ⬝ᵥ (R *ᵥ u τ)) volume 0 t)
    (hu : ltiZeroInitState A B u t = xf) :
    xf ⬝ᵥ ((weightedGramian A B R t)⁻¹ *ᵥ xf) ≤ ∫ τ in 0..t, u τ ⬝ᵥ (R *ᵥ u τ) := by
  rw [energy_eq_add_sub_minEnergySteeringInput hctrl hR ht hu_int hE_int hu]
  refine le_add_of_nonneg_right ?_
  refine intervalIntegral.integral_nonneg ht.le fun τ _ ↦ ?_
  simpa [star_trivial] using
    hR.posSemidef.dotProduct_mulVec_nonneg (u τ - minEnergySteeringInput A B R t xf τ)

/-- Uniqueness of minimum-energy steering: a continuous control $u$ on $[0, t]$ ($t > 0$) steering
$0$ to $x_f$ attains the minimum energy $x_f \cdot (W(A, B, R, t)^{-1} x_f)$ if and only if $u$
agrees with `PaperLib.Dynamics.minEnergySteeringInput A B R t xf` everywhere on $[0, t]$. -/
theorem energy_eq_min_iff_of_ltiZeroInitState_eq {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {B : Matrix n r ℝ} {R : Matrix r r ℝ} {t : ℝ} {xf : n → ℝ}
    {u : ℝ → r → ℝ}
    (hctrl : Matrix.IsControllable A B) (hR : R.PosDef) (ht : 0 < t)
    (hu_cont : ContinuousOn u (Set.Icc 0 t))
    (hu : ltiZeroInitState A B u t = xf) :
    (∫ τ in 0..t, u τ ⬝ᵥ (R *ᵥ u τ)) = xf ⬝ᵥ ((weightedGramian A B R t)⁻¹ *ᵥ xf) ↔
      ∀ τ ∈ Set.Icc 0 t, u τ = minEnergySteeringInput A B R t xf τ := by
  have hu_int : IntervalIntegrable u volume 0 t := hu_cont.intervalIntegrable_of_Icc ht.le
  have hE_int : IntervalIntegrable (fun τ ↦ u τ ⬝ᵥ (R *ᵥ u τ)) volume 0 t :=
    (continuousOn_dotProduct_mulVec hu_cont R).intervalIntegrable_of_Icc ht.le
  rw [energy_eq_add_sub_minEnergySteeringInput hctrl hR ht hu_int hE_int hu, add_eq_left]
  set w : ℝ → r → ℝ := fun τ ↦ u τ - minEnergySteeringInput A B R t xf τ
  have hw_cont : ContinuousOn w (Set.Icc 0 t) :=
    hu_cont.sub (continuous_minEnergySteeringInput A B R t xf).continuousOn
  have hq_cont : ContinuousOn (fun τ ↦ w τ ⬝ᵥ (R *ᵥ w τ)) (Set.Icc 0 t) :=
    continuousOn_dotProduct_mulVec hw_cont R
  have hq_nonneg : ∀ τ ∈ Set.Icc 0 t, 0 ≤ w τ ⬝ᵥ (R *ᵥ w τ) := fun τ _ ↦ by
    simpa [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg (w τ)
  rw [integral_eq_zero_iff_of_continuousOn_nonneg ht hq_cont hq_nonneg]
  refine forall₂_congr fun τ _ ↦ ?_
  have hsub : (u τ = minEnergySteeringInput A B R t xf τ) ↔ w τ = 0 := sub_eq_zero.symm
  rw [hsub]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  by_contra hne
  have hpos : 0 < w τ ⬝ᵥ (R *ᵥ w τ) := by
    simpa [star_trivial] using hR.dotProduct_mulVec_pos hne
  linarith

/-- Reachable ellipsoid characterization: for $T > 0$, $(A, B)$ controllable, and $R \succ 0$,
both the continuous-control unit-energy reachable set on $[0, T]$ and the
`IntervalIntegrable`-control unit-energy reachable set on $[0, T]$ equal the Gramian ellipsoid
$\{x_f \in \mathbb{R}^n : x_f \cdot (W(A, B, R, T)^{-1} x_f) \le 1\}$. -/
theorem reachableSet_eq_terminalEllipsoid {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {B : Matrix n r ℝ} {R : Matrix r r ℝ} {T : ℝ}
    (hctrl : Matrix.IsControllable A B) (hR : R.PosDef) (hT : 0 < T) :
    {xf : n → ℝ | ∃ u : ℝ → r → ℝ, ContinuousOn u (Set.Icc 0 T) ∧
      (∫ τ in 0..T, u τ ⬝ᵥ (R *ᵥ u τ)) ≤ 1 ∧
      ∃ t ∈ Set.Icc 0 T, ltiZeroInitState A B u t = xf} =
      {xf : n → ℝ | xf ⬝ᵥ ((weightedGramian A B R T)⁻¹ *ᵥ xf) ≤ 1} ∧
    {xf : n → ℝ | ∃ u : ℝ → r → ℝ,
      IntervalIntegrable u volume 0 T ∧
      IntervalIntegrable (fun τ ↦ u τ ⬝ᵥ (R *ᵥ u τ)) volume 0 T ∧
      (∫ τ in 0..T, u τ ⬝ᵥ (R *ᵥ u τ)) ≤ 1 ∧
      ∃ t ∈ Set.Icc 0 T, ltiZeroInitState A B u t = xf} =
      {xf : n → ℝ | xf ⬝ᵥ ((weightedGramian A B R T)⁻¹ *ᵥ xf) ≤ 1} := by
  let SCont : Set (n → ℝ) :=
    {xf : n → ℝ | ∃ u : ℝ → r → ℝ, ContinuousOn u (Set.Icc 0 T) ∧
      (∫ τ in 0..T, u τ ⬝ᵥ (R *ᵥ u τ)) ≤ 1 ∧
      ∃ t ∈ Set.Icc 0 T, ltiZeroInitState A B u t = xf}
  let SInt : Set (n → ℝ) :=
    {xf : n → ℝ | ∃ u : ℝ → r → ℝ,
      IntervalIntegrable u volume 0 T ∧
      IntervalIntegrable (fun τ ↦ u τ ⬝ᵥ (R *ᵥ u τ)) volume 0 T ∧
      (∫ τ in 0..T, u τ ⬝ᵥ (R *ᵥ u τ)) ≤ 1 ∧
      ∃ t ∈ Set.Icc 0 T, ltiZeroInitState A B u t = xf}
  let Ell : Set (n → ℝ) :=
    {xf : n → ℝ | xf ⬝ᵥ ((weightedGramian A B R T)⁻¹ *ᵥ xf) ≤ 1}
  have hEll_sub_Cont : Ell ⊆ SCont := by
    intro xf hxf
    refine ⟨minEnergySteeringInput A B R T xf,
      (continuous_minEnergySteeringInput A B R T xf).continuousOn, ?_,
      T, ⟨hT.le, le_rfl⟩, ltiZeroInitState_minEnergySteeringInput hctrl hR hT xf⟩
    rw [energy_minEnergySteeringInput hctrl hR hT xf]
    exact hxf
  have hCont_sub_Int : SCont ⊆ SInt := by
    rintro xf ⟨u, hu_cont, hbudget, t, ht, hu_eq⟩
    exact ⟨u, hu_cont.intervalIntegrable_of_Icc hT.le,
      (continuousOn_dotProduct_mulVec hu_cont R).intervalIntegrable_of_Icc hT.le,
      hbudget, t, ht, hu_eq⟩
  have hInt_sub_Ell : SInt ⊆ Ell := by
    rintro xf ⟨u, hu_int, hE_int, hbudget, t, ht, hu_eq⟩
    change xf ⬝ᵥ ((weightedGramian A B R T)⁻¹ *ᵥ xf) ≤ 1
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [ltiZeroInitState_zero] at hu_eq
      subst hu_eq
      simp
    · have hsub0t : Set.uIcc 0 t ⊆ Set.uIcc 0 T := by
        rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT.le]
        exact Set.Icc_subset_Icc_right ht.2
      have hsubtT : Set.uIcc t T ⊆ Set.uIcc 0 T := by
        rw [Set.uIcc_of_le ht.2, Set.uIcc_of_le hT.le]
        exact Set.Icc_subset_Icc_left ht.1
      have hu_int_t : IntervalIntegrable u volume 0 t := hu_int.mono_set hsub0t
      have hE_int_t : IntervalIntegrable (fun τ ↦ u τ ⬝ᵥ (R *ᵥ u τ)) volume 0 t :=
        hE_int.mono_set hsub0t
      have hE_int_tT : IntervalIntegrable (fun τ ↦ u τ ⬝ᵥ (R *ᵥ u τ)) volume t T :=
        hE_int.mono_set hsubtT
      have hmin_t : xf ⬝ᵥ ((weightedGramian A B R t)⁻¹ *ᵥ xf) ≤
          ∫ τ in 0..t, u τ ⬝ᵥ (R *ᵥ u τ) :=
        le_energy_of_ltiZeroInitState_eq hctrl hR ht_pos hu_int_t hE_int_t hu_eq
      have htail_nonneg : 0 ≤ ∫ τ in t..T, u τ ⬝ᵥ (R *ᵥ u τ) :=
        intervalIntegral.integral_nonneg ht.2 fun τ _ ↦ by
          simpa [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg (u τ)
      have hint_mono : (∫ τ in 0..t, u τ ⬝ᵥ (R *ᵥ u τ)) ≤
          ∫ τ in 0..T, u τ ⬝ᵥ (R *ᵥ u τ) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals hE_int_t hE_int_tT]
        exact le_add_of_nonneg_right htail_nonneg
      have hanti : (weightedGramian A B R T)⁻¹ ≤ (weightedGramian A B R t)⁻¹ :=
        weightedGramian_inv_anti hctrl hR ht_pos ht.2
      have hell_mono : xf ⬝ᵥ ((weightedGramian A B R T)⁻¹ *ᵥ xf) ≤
          xf ⬝ᵥ ((weightedGramian A B R t)⁻¹ *ᵥ xf) := by
        have h0 : 0 ≤ xf ⬝ᵥ (((weightedGramian A B R t)⁻¹ -
            (weightedGramian A B R T)⁻¹) *ᵥ xf) := by
          simpa [star_trivial] using hanti.dotProduct_mulVec_nonneg xf
        rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at h0
        exact h0
      exact hell_mono.trans ((hmin_t.trans hint_mono).trans hbudget)
  exact ⟨Set.Subset.antisymm (hCont_sub_Int.trans hInt_sub_Ell) hEll_sub_Cont,
    Set.Subset.antisymm hInt_sub_Ell (hEll_sub_Cont.trans hCont_sub_Int)⟩

end MinimumEnergySteering

/-! ### Concrete `Fin 2` double-integrator controllability and ellipsoid steering witness -/

section DoubleIntegratorWitness

/-- Double-integrator state transition matrix
$A_{\mathrm{di}} = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ on $\mathbb{R}^2$. -/
def doubleIntegratorA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Defining entry formula for `PaperLib.Dynamics.doubleIntegratorA`. -/
theorem doubleIntegratorA_def :
    doubleIntegratorA =
      Matrix.of fun (i j : Fin 2) ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0 := by
  rfl

/-- Entrywise evaluation of `PaperLib.Dynamics.doubleIntegratorA`. -/
@[simp, grind =]
lemma doubleIntegratorA_apply (i j : Fin 2) :
    doubleIntegratorA i j = if i = 0 ∧ j = 1 then 1 else 0 := by
  rfl

/-- Single-channel double-integrator input matrix
$B_{\mathrm{di}} = \begin{pmatrix} 0 \\ 1 \end{pmatrix}$ on $\mathbb{R}^2$. -/
def doubleIntegratorB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0

/-- Defining entry formula for `PaperLib.Dynamics.doubleIntegratorB`. -/
theorem doubleIntegratorB_def :
    doubleIntegratorB =
      Matrix.of fun (i : Fin 2) (j : Fin 1) ↦ if i = 1 ∧ j = 0 then (1 : ℝ) else 0 := by
  rfl

/-- Entrywise evaluation of `PaperLib.Dynamics.doubleIntegratorB`. -/
@[simp, grind =]
lemma doubleIntegratorB_apply (i : Fin 2) (j : Fin 1) :
    doubleIntegratorB i j = if i = 1 ∧ j = 0 then 1 else 0 := by
  rfl

/-- The `Fin 2` double integrator `(doubleIntegratorA, doubleIntegratorB)` is Kalman controllable
over $\mathbb{R}$. -/
theorem isControllable_doubleIntegrator :
    Matrix.IsControllable doubleIntegratorA doubleIntegratorB := by
  have hA : doubleIntegratorA = Matrix.shiftMatrixFinTwo := by
    ext i j
    rw [doubleIntegratorA_apply, Matrix.shiftMatrixFinTwo_apply]
  have hB : doubleIntegratorB = Matrix.singleInputFinTwo := by
    ext i j
    rw [doubleIntegratorB_apply, Matrix.singleInputFinTwo_apply]
  rw [hA, hB]
  exact Matrix.isControllable_shiftMatrixFinTwo

/-- Explicit matrix exponential of the `Fin 2` double integrator:
$e^{\tau A_{\mathrm{di}}} = \begin{pmatrix} 1 & \tau \\ 0 & 1 \end{pmatrix}$. -/
theorem exp_doubleIntegratorA (τ : ℝ) :
    NormedSpace.exp (τ • doubleIntegratorA) =
      Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 0 ∧ j = 1 then τ else 0 := by
  have hA2 : doubleIntegratorA ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply]
  have hvanish : ∀ k : ℕ, k ∉ Finset.range 2 →
      (Nat.factorial k : ℝ)⁻¹ • (τ • doubleIntegratorA) ^ k = 0 := by
    intro k hk
    have hk2 : 2 ≤ k := by
      rw [Finset.mem_range] at hk
      omega
    have hpow : (τ • doubleIntegratorA) ^ k = 0 := by
      rw [smul_pow, show k = 2 + (k - 2) by omega, pow_add doubleIntegratorA 2,
        hA2, zero_mul, smul_zero]
    rw [hpow, smul_zero]
  have hexp : NormedSpace.exp (τ • doubleIntegratorA) =
      ∑ k ∈ Finset.range 2, (Nat.factorial k : ℝ)⁻¹ • (τ • doubleIntegratorA) ^ k := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    refine tsum_eq_sum fun k hk ↦ ?_
    simpa [NormedSpace.expSeries_apply_eq] using hvanish k hk
  rw [hexp, Finset.sum_range_succ, Finset.sum_range_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Closed-form weighted controllability Gramian of the `Fin 2` double integrator with unit input
weight $R = I_1$ on $[0, t]$:
$W(A_{\mathrm{di}}, B_{\mathrm{di}}, I_1, t) =
\begin{pmatrix} t^3 / 3 & t^2 / 2 \\ t^2 / 2 & t \end{pmatrix}$. -/
theorem weightedGramian_doubleIntegrator (t : ℝ) :
    weightedGramian doubleIntegratorA doubleIntegratorB (1 : Matrix (Fin 1) (Fin 1) ℝ) t =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then t ^ 3 / 3
        else if i = 1 ∧ j = 1 then t
        else t ^ 2 / 2 := by
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun τ ↦
    NormedSpace.exp (τ • doubleIntegratorA) * doubleIntegratorB *
      (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * doubleIntegratorBᵀ *
      NormedSpace.exp (τ • doubleIntegratorAᵀ)
  have hM : ∀ τ : ℝ, M τ = Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then τ ^ 2 else if i = 1 ∧ j = 1 then 1 else τ := by
    intro τ
    have hexpT : NormedSpace.exp (τ • doubleIntegratorAᵀ) =
        (NormedSpace.exp (τ • doubleIntegratorA))ᵀ := by
      rw [← Matrix.transpose_smul, Matrix.exp_transpose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, hexpT, exp_doubleIntegratorA, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hM_int : IntervalIntegrable M volume 0 t :=
    (continuous_weightedGramianIntegrand doubleIntegratorA doubleIntegratorB 1).intervalIntegrable
      0 t
  ext i j
  let entryCLM : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun N : Matrix (Fin 2) (Fin 2) ℝ ↦ N i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  change entryCLM (weightedGramian doubleIntegratorA doubleIntegratorB 1 t) = _
  rw [weightedGramian_def, ← ContinuousLinearMap.intervalIntegral_comp_comm entryCLM hM_int]
  have hentry : (∫ τ in 0..t, entryCLM (M τ)) = ∫ τ in 0..t,
      (if i = 0 ∧ j = 0 then τ ^ 2 else if i = 1 ∧ j = 1 then 1 else τ) :=
    intervalIntegral.integral_congr fun τ _ ↦ by
      change (M τ) i j = _
      rw [hM τ, Matrix.of_apply]
  rw [hentry]
  fin_cases i <;> fin_cases j <;> simp; norm_num

/-- Closed-form inverse of the `Fin 2` double-integrator controllability Gramian on $[0, t]$ for
$t \ne 0$:
$W(A_{\mathrm{di}}, B_{\mathrm{di}}, I_1, t)^{-1} =
\begin{pmatrix} 12 / t^3 & -6 / t^2 \\ -6 / t^2 & 4 / t \end{pmatrix}$. -/
theorem inv_weightedGramian_doubleIntegrator {t : ℝ} (ht : t ≠ 0) :
    (weightedGramian doubleIntegratorA doubleIntegratorB (1 : Matrix (Fin 1) (Fin 1) ℝ) t)⁻¹ =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then 12 / t ^ 3
        else if i = 1 ∧ j = 1 then 4 / t
        else -6 / t ^ 2 := by
  rw [weightedGramian_doubleIntegrator]
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

/-- Boundary steering evaluation for the `Fin 2` double integrator on $[0, 1]$:
the state $x_{f,1} = (0, 1/2)^\top$ satisfies
$x_{f,1}^\top W(A_{\mathrm{di}}, B_{\mathrm{di}}, I_1, 1)^{-1} x_{f,1} = 1$, is steered from $0$
to $x_{f,1}$ at $t = 1$ by `PaperLib.Dynamics.minEnergySteeringInput`, and has unit control energy
on $[0, 1]$. -/
theorem doubleIntegrator_boundary_steering_fin_two :
    ![(0 : ℝ), 1 / 2] ⬝ᵥ
        ((weightedGramian doubleIntegratorA doubleIntegratorB
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 1)⁻¹ *ᵥ ![(0 : ℝ), 1 / 2]) = 1 ∧
      ltiZeroInitState doubleIntegratorA doubleIntegratorB
        (minEnergySteeringInput doubleIntegratorA doubleIntegratorB
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 ![(0 : ℝ), 1 / 2]) 1 = ![(0 : ℝ), 1 / 2] ∧
      (∫ τ in (0 : ℝ)..1,
        minEnergySteeringInput doubleIntegratorA doubleIntegratorB
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 ![(0 : ℝ), 1 / 2] τ ⬝ᵥ
          ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
            minEnergySteeringInput doubleIntegratorA doubleIntegratorB
              (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 ![(0 : ℝ), 1 / 2] τ)) = 1 := by
  have hctrl := isControllable_doubleIntegrator
  have hR : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hq₁ : ![(0 : ℝ), 1 / 2] ⬝ᵥ
      ((weightedGramian doubleIntegratorA doubleIntegratorB 1 1)⁻¹ *ᵥ ![(0 : ℝ), 1 / 2]) = 1 := by
    rw [inv_weightedGramian_doubleIntegrator one_ne_zero]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    norm_num
  refine ⟨hq₁, ltiZeroInitState_minEnergySteeringInput hctrl hR zero_lt_one ![(0 : ℝ), 1 / 2], ?_⟩
  rw [energy_minEnergySteeringInput hctrl hR zero_lt_one ![(0 : ℝ), 1 / 2], hq₁]

/-- Ellipsoid separation evaluation for the `Fin 2` double integrator:
the state $x_{f,2} = (1, 0)^\top$ has Gramian quadratic form $12$ at $T = 1$ and $4/9$ at $T = 3$,
lies outside the continuous unit-energy reachable set on $[0, 1]$, and lies inside the continuous
unit-energy reachable set on $[0, 3]$. -/
theorem doubleIntegrator_ellipsoid_separation_fin_two :
    ![(1 : ℝ), 0] ⬝ᵥ
        ((weightedGramian doubleIntegratorA doubleIntegratorB
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 1)⁻¹ *ᵥ ![(1 : ℝ), 0]) = 12 ∧
      ![(1 : ℝ), 0] ⬝ᵥ
        ((weightedGramian doubleIntegratorA doubleIntegratorB
            (1 : Matrix (Fin 1) (Fin 1) ℝ) 3)⁻¹ *ᵥ ![(1 : ℝ), 0]) = 4 / 9 ∧
      ![(1 : ℝ), 0] ∉ {xf : Fin 2 → ℝ | ∃ u : ℝ → Fin 1 → ℝ, ContinuousOn u (Set.Icc 0 1) ∧
        (∫ τ in (0 : ℝ)..1, u τ ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ u τ)) ≤ 1 ∧
        ∃ t ∈ Set.Icc (0 : ℝ) 1,
          ltiZeroInitState doubleIntegratorA doubleIntegratorB u t = xf} ∧
      ![(1 : ℝ), 0] ∈ {xf : Fin 2 → ℝ | ∃ u : ℝ → Fin 1 → ℝ, ContinuousOn u (Set.Icc 0 3) ∧
        (∫ τ in (0 : ℝ)..3, u τ ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ u τ)) ≤ 1 ∧
        ∃ t ∈ Set.Icc (0 : ℝ) 3,
          ltiZeroInitState doubleIntegratorA doubleIntegratorB u t = xf} := by
  have hctrl := isControllable_doubleIntegrator
  have hR : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hq1 : ![(1 : ℝ), 0] ⬝ᵥ
      ((weightedGramian doubleIntegratorA doubleIntegratorB 1 1)⁻¹ *ᵥ ![(1 : ℝ), 0]) = 12 := by
    rw [inv_weightedGramian_doubleIntegrator one_ne_zero]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hq3 : ![(1 : ℝ), 0] ⬝ᵥ
      ((weightedGramian doubleIntegratorA doubleIntegratorB 1 3)⁻¹ *ᵥ ![(1 : ℝ), 0]) = 4 / 9 := by
    rw [inv_weightedGramian_doubleIntegrator (by norm_num : (3 : ℝ) ≠ 0)]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    norm_num
  refine ⟨hq1, hq3, ?_, ?_⟩
  · rw [(reachableSet_eq_terminalEllipsoid hctrl hR zero_lt_one).1, Set.mem_ofPred_eq, hq1]
    norm_num
  · rw [(reachableSet_eq_terminalEllipsoid hctrl hR (by norm_num : (0 : ℝ) < 3)).1,
      Set.mem_ofPred_eq, hq3]
    norm_num

private theorem exists_doubleIntegrator_ellipsoid_steering_fin_two :
    Matrix.IsControllable doubleIntegratorA doubleIntegratorB ∧
      (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧
      (weightedGramian doubleIntegratorA doubleIntegratorB 1 1).PosDef ∧
      (∃ xf₁ : Fin 2 → ℝ,
        xf₁ ⬝ᵥ ((weightedGramian doubleIntegratorA doubleIntegratorB 1 1)⁻¹ *ᵥ xf₁) = 1 ∧
        ltiZeroInitState doubleIntegratorA doubleIntegratorB
          (minEnergySteeringInput doubleIntegratorA doubleIntegratorB 1 1 xf₁) 1 = xf₁ ∧
        (∫ τ in (0 : ℝ)..1,
          minEnergySteeringInput doubleIntegratorA doubleIntegratorB 1 1 xf₁ τ ⬝ᵥ
            ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
              minEnergySteeringInput doubleIntegratorA doubleIntegratorB 1 1 xf₁ τ)) = 1) ∧
      (∃ xf₂ : Fin 2 → ℝ,
        xf₂ ∉ {xf : Fin 2 → ℝ | ∃ u : ℝ → Fin 1 → ℝ, ContinuousOn u (Set.Icc 0 1) ∧
          (∫ τ in (0 : ℝ)..1, u τ ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ u τ)) ≤ 1 ∧
          ∃ t ∈ Set.Icc (0 : ℝ) 1, ltiZeroInitState doubleIntegratorA doubleIntegratorB u t = xf} ∧
        xf₂ ∈ {xf : Fin 2 → ℝ | ∃ u : ℝ → Fin 1 → ℝ, ContinuousOn u (Set.Icc 0 3) ∧
          (∫ τ in (0 : ℝ)..3, u τ ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ u τ)) ≤ 1 ∧
          ∃ t ∈ Set.Icc (0 : ℝ) 3,
            ltiZeroInitState doubleIntegratorA doubleIntegratorB u t = xf}) := by
  have hctrl := isControllable_doubleIntegrator
  have hR : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hW1 : (weightedGramian doubleIntegratorA doubleIntegratorB 1 1).PosDef :=
    posDef_weightedGramian_of_isControllable hctrl hR zero_lt_one
  obtain ⟨_, _, hnot, hmem⟩ := doubleIntegrator_ellipsoid_separation_fin_two
  exact ⟨hctrl, hR, hW1, ⟨![(0 : ℝ), 1 / 2], doubleIntegrator_boundary_steering_fin_two⟩,
    ⟨![(1 : ℝ), 0], hnot, hmem⟩⟩

end DoubleIntegratorWitness

end PaperLib.Dynamics
