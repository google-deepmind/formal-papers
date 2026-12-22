module

public import PaperLib.Dynamics.CenterManifoldReduction.WeightedSpace.CenterDuhamel
public import PaperLib.Dynamics.SingularPerturbation.GreenResolventSmooth

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Smooth Dependence of Coupled Slow-Fast Weighted Trajectories

Zero-generator Duhamel slow integration (`Dynamics.zeroConstCLM`, `Dynamics.zeroDuhamelCLM`),
$C^{m+1}$ scale-of-Banach-spaces smoothness (`Dynamics.contDiff_modifiedSlowFast_evalZero`), and
`[Nontrivial]` witnesses (`Dynamics.exists_nontrivial_contDiff_modifiedSlowFast_witness`,
`Dynamics.not_exists_expWeightedZero_of_const_drift_of_nontrivial`)
.
-/

@[expose] public section

namespace Dynamics

open Set Filter Topology Metric
open scoped NNReal

/-! ### Part 1: Zero-generator Duhamel evolution on `ExpWeightedMap` -/

section ZeroDuhamelEvolution

/-- Constant-curve embedding `Es →L[ℝ] ExpWeightedMap η Es` (`0 ≤ η`) for generator `0`. -/
noncomputable def zeroConstCLM {Es : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es]
    [CompleteSpace Es] {η : ℝ} (hη : 0 ≤ η) : Es →L[ℝ] ExpWeightedMap η Es :=
  centerHomogeneousCLM (0 : Es →L[ℝ] Es) zero_le_one (fun _ ↦ by
    simpa only [smul_zero, NormedSpace.exp_zero, ContinuousLinearMap.one_def, zero_mul,
      Real.exp_zero, mul_one] using ContinuousLinearMap.norm_id_le) hη

/-- Pointwise evaluation of `Dynamics.zeroConstCLM`. -/
@[simp] theorem zeroConstCLM_apply {Es : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es]
    [CompleteSpace Es] {η : ℝ} (hη : 0 ≤ η) (y : Es) (τ : ℝ) : zeroConstCLM hη y τ = y := by
  simp [zeroConstCLM]

/-- Norm bound `‖zeroConstCLM hη y‖ ≤ ‖y‖` for `0 ≤ η`. -/
theorem norm_zeroConstCLM_apply_le {Es : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es]
    [CompleteSpace Es] {η : ℝ} (hη : 0 ≤ η) (y : Es) : ‖zeroConstCLM hη y‖ ≤ ‖y‖ := by
  refine ExpWeightedMap.norm_le.2 fun τ ↦ ?_
  rw [zeroConstCLM_apply]
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg τ]))
    (norm_nonneg y)).trans_eq (one_mul ‖y‖)

/-- Scale compatibility of `Dynamics.zeroConstCLM` under `ExpWeightedMap.castLE`. -/
theorem castLE_zeroConstCLM {Es : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es]
    [CompleteSpace Es] {η₁ η₂ : ℝ} (h₁ : 0 ≤ η₁) (h₁₂ : η₁ ≤ η₂) (y : Es) :
    ExpWeightedMap.castLE h₁₂ (zeroConstCLM h₁ y) = zeroConstCLM (h₁.trans h₁₂) y := by
  ext τ
  simp [zeroConstCLM_apply]

/-- Zero-generator Duhamel operator `f ↦ (τ ↦ ∫_0^τ f σ dσ)` on `ExpWeightedMap η Es` (`0 < η`). -/
noncomputable def zeroDuhamelCLM {Es : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es]
    [CompleteSpace Es] {η : ℝ} (hη : 0 < η) : ExpWeightedMap η Es →L[ℝ] ExpWeightedMap η Es :=
  centerDuhamelCLM (0 : Es →L[ℝ] Es) zero_le_one (fun _ ↦ by
    simpa only [smul_zero, NormedSpace.exp_zero, ContinuousLinearMap.one_def, zero_mul,
      Real.exp_zero, mul_one] using ContinuousLinearMap.norm_id_le) hη

/-- Operator norm bound `‖zeroDuhamelCLM hη‖ ≤ 1 / η` for `0 < η`. -/
theorem norm_zeroDuhamelCLM_le {Es : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es]
    [CompleteSpace Es] {η : ℝ} (hη : 0 < η) : ‖zeroDuhamelCLM (Es := Es) hη‖ ≤ 1 / η := by
  simpa [zeroDuhamelCLM] using norm_centerDuhamelCLM_le (0 : Es →L[ℝ] Es) zero_le_one (fun _ ↦ by
    simpa only [smul_zero, NormedSpace.exp_zero, ContinuousLinearMap.one_def, zero_mul,
      Real.exp_zero, mul_one] using ContinuousLinearMap.norm_id_le) hη

/-- Applied norm bound `‖zeroDuhamelCLM hη f‖ ≤ (1 / η) * ‖f‖` for `0 < η`. -/
theorem norm_zeroDuhamelCLM_apply_le {Es : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es]
    [CompleteSpace Es] {η : ℝ} (hη : 0 < η) (f : ExpWeightedMap η Es) :
    ‖zeroDuhamelCLM hη f‖ ≤ (1 / η) * ‖f‖ :=
  ((zeroDuhamelCLM hη).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (norm_zeroDuhamelCLM_le (Es := Es) hη) (norm_nonneg f))

/-- Initial-value characterization in `ExpWeightedMap η Es` (`0 < η`). -/
theorem eq_zeroConst_add_zeroDuhamel_iff {Es : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es]
    [CompleteSpace Es] {η : ℝ} (hη : 0 < η) (f u : ExpWeightedMap η Es) (y : Es) :
    (u 0 = y ∧ ∀ τ : ℝ, HasDerivAt u (f τ) τ) ↔ u = zeroConstCLM hη.le y + zeroDuhamelCLM hη f := by
  simpa [zeroConstCLM, zeroDuhamelCLM] using
    eq_centerHomogeneousCLM_add_centerDuhamelCLM_iff (0 : Es →L[ℝ] Es) zero_le_one (fun _ ↦ by
      simpa only [smul_zero, NormedSpace.exp_zero, ContinuousLinearMap.one_def, zero_mul,
        Real.exp_zero, mul_one] using ContinuousLinearMap.norm_id_le) hη f u y

/-- Scale compatibility of `Dynamics.zeroDuhamelCLM` under `ExpWeightedMap.castLE`. -/
theorem castLE_zeroDuhamelCLM {Es : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es]
    [CompleteSpace Es] {η₁ η₂ : ℝ} (h₁ : 0 < η₁) (h₁₂ : η₁ ≤ η₂) (f : ExpWeightedMap η₁ Es) :
    ExpWeightedMap.castLE h₁₂ (zeroDuhamelCLM h₁ f) =
      zeroDuhamelCLM (h₁.trans_le h₁₂) (ExpWeightedMap.castLE h₁₂ f) :=
  ExpWeightedMap.ext fun _ ↦ rfl

end ZeroDuhamelEvolution

/-! ### Part 2: $C^{m+1}$ scale-of-Banach-spaces smoothness of modified slow-fast solutions -/

section ModifiedSystemSmoothness

private lemma contractingWith_of_norm_sub_le_sfs
    {E : Type*} [NormedAddCommGroup E] {Φ : E → E} {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hlip : ∀ y₁ y₂ : E, ‖Φ y₁ - Φ y₂‖ ≤ κ * ‖y₁ - y₂‖) :
    ContractingWith (Real.toNNReal κ) Φ := by
  refine ⟨by exact_mod_cast (Real.coe_toNNReal κ hκ0).symm ▸ hκ1,
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
  rw [Real.coe_toNNReal κ hκ0, dist_eq_norm, dist_eq_norm]
  exact hlip y₁ y₂

private noncomputable def mapExpCLM {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (η : ℝ) (T : X →L[ℝ] W) :
    ExpWeightedMap η X →L[ℝ] ExpWeightedMap η W :=
  let hbd : ∀ (γ : ExpWeightedMap η X) (t : ℝ),
      Real.exp (-η * |t|) * ‖T (γ t)‖ ≤ ‖T‖ * ‖γ‖ := fun γ t ↦ by
    calc Real.exp (-η * |t|) * ‖T (γ t)‖
        ≤ Real.exp (-η * |t|) * (‖T‖ * ‖γ t‖) :=
          mul_le_mul_of_nonneg_left (T.le_opNorm _) (Real.exp_nonneg _)
      _ = ‖T‖ * (Real.exp (-η * |t|) * ‖γ t‖) := by ring
      _ ≤ ‖T‖ * ‖γ‖ :=
          mul_le_mul_of_nonneg_left (γ.exp_neg_mul_norm_apply_le t) (norm_nonneg T)
  LinearMap.mkContinuous
    { toFun := fun γ ↦ ExpWeightedMap.mkOfBound (fun t ↦ T (γ t))
        (T.continuous.comp (map_continuous γ)) (‖T‖ * ‖γ‖) (hbd γ)
      map_add' := fun _ _ ↦ ExpWeightedMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ ExpWeightedMap.ext fun _ ↦ by simp }
    ‖T‖ fun γ ↦ ExpWeightedMap.norm_mkOfBound_le _ _ _ (hbd γ)

@[simp]
private lemma mapExpCLM_apply {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (η : ℝ) (T : X →L[ℝ] W)
    (γ : ExpWeightedMap η X) (t : ℝ) : mapExpCLM η T γ t = T (γ t) := rfl

private lemma supp_fderiv_of_supp {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {F : E → W}
    (hsupp : ∃ R > 0, ∀ x : E, R ≤ ‖x‖ → F x = 0) :
    ∃ R' > 0, ∀ x : E, R' ≤ ‖x‖ → fderiv ℝ F x = 0 := by
  obtain ⟨R, hR_pos, hR0⟩ := hsupp
  refine ⟨R + 1, by positivity, fun x hx ↦ ?_⟩
  have hx_lt : x ∈ {y : E | R < ‖y‖} := show R < ‖x‖ by linarith
  have hev : F =ᶠ[𝓝 x] (0 : E → W) := Filter.eventually_of_mem
    ((isOpen_lt continuous_const continuous_norm).mem_nhds hx_lt) fun y hy ↦ hR0 y (le_of_lt hy)
  simpa using hev.fderiv.self_of_nhds

private lemma norm_rescaledVarPointwise_le
    {Ef Es : Type*} [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es]
    {F_raw : ℝ × Ef × Es → Ef} {G_raw : ℝ × Ef × Es → Es} {L₀ : Ef →L[ℝ] Ef}
    {M_K M_Fd M_Gd e_max e₀ : ℝ} {z₀ : Ef} {u₀ : Es}
    (hMK : 1 ≤ M_K) (hMFd : 0 ≤ M_Fd) (hMGd : 0 ≤ M_Gd) (he_max : 0 ≤ e_max) (he₀ : |e₀| ≤ e_max)
    (hF_diff : Differentiable ℝ F_raw) (hG_diff : Differentiable ℝ G_raw)
    (hFd_bd : ‖fderiv ℝ F_raw (e₀, z₀, u₀)‖ ≤ M_Fd) (hGd_bd : ‖fderiv ℝ G_raw (e₀, z₀, u₀)‖ ≤ M_Gd)
    (hR_zd : ‖fderiv ℝ (fun z' ↦ F_raw (e₀, z', u₀) - L₀ z') z₀‖ ≤ 1 / (8 * M_K))
    (v : Ef × Es) :
    let cs_wt : ℝ := 4 * M_K * (M_Fd + 1)
    let scaleX := (ContinuousLinearMap.fst ℝ Ef Es).prod (cs_wt⁻¹ • ContinuousLinearMap.snd ℝ Ef Es)
    let scaleCLM := (ContinuousLinearMap.fst ℝ ℝ (Ef × Es)).prod
      (scaleX.comp (ContinuousLinearMap.snd ℝ ℝ (Ef × Es)))
    let H_comb (q : ℝ × (Ef × Es)) := (F_raw (scaleCLM q), (cs_wt * q.1) • G_raw (scaleCLM q))
    ‖(fderiv ℝ H_comb (e₀, z₀, cs_wt • u₀) (0, v)).1 - L₀ v.1‖ ≤ (3 / (8 * M_K)) * ‖v‖ ∧
      ‖(fderiv ℝ H_comb (e₀, z₀, cs_wt • u₀) (0, v)).2‖ ≤ (cs_wt * e_max * M_Gd) * ‖v‖ := by
  intro cs_wt scaleX scaleCLM H_comb
  have hMK_pos : 0 < M_K := zero_lt_one.trans_le hMK
  have hcs_ge4 : 4 ≤ cs_wt := by nlinarith
  have hcs_pos : 0 < cs_wt := by linarith
  have hcs_inv_le1 : cs_wt⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  let q₀ : ℝ × (Ef × Es) := (e₀, z₀, cs_wt • u₀)
  have hsc₀ : scaleCLM q₀ = (e₀, z₀, u₀) := by
    change (e₀, z₀, cs_wt⁻¹ • (cs_wt • u₀)) = (e₀, z₀, u₀)
    rw [smul_smul, inv_mul_cancel₀ hcs_pos.ne', one_smul]
  have hH_diff : DifferentiableAt ℝ H_comb q₀ :=
    (hF_diff.differentiableAt.comp q₀ scaleCLM.differentiableAt).prodMk
      ((differentiableAt_const cs_wt |>.mul differentiableAt_fst).smul
        (hG_diff.differentiableAt.comp q₀ scaleCLM.differentiableAt))
  refine ⟨?_, ?_⟩
  · have hH1_diff : HasFDerivAt (fun q : ℝ × (Ef × Es) ↦ (H_comb q).1)
        ((ContinuousLinearMap.fst ℝ Ef Es).comp (fderiv ℝ H_comb q₀)) q₀ :=
      (ContinuousLinearMap.fst ℝ Ef Es).hasFDerivAt.comp q₀ hH_diff.hasFDerivAt
    have hF_comp : HasFDerivAt (fun q : ℝ × (Ef × Es) ↦ F_raw (scaleCLM q))
        ((fderiv ℝ F_raw (e₀, z₀, u₀)).comp scaleCLM) q₀ := by
      have hdF : HasFDerivAt F_raw (fderiv ℝ F_raw (e₀, z₀, u₀)) (scaleCLM q₀) := by
        rw [hsc₀]
        exact (hF_diff (e₀, z₀, u₀)).hasFDerivAt
      exact hdF.comp q₀ scaleCLM.hasFDerivAt
    have hd1 := DFunLike.congr_fun (hH1_diff.unique hF_comp) (0, v)
    have hz_slice : HasFDerivAt (fun z' : Ef ↦ F_raw (e₀, z', u₀) - L₀ z')
        ((fderiv ℝ F_raw (e₀, z₀, u₀)).comp
          ((0 : Ef →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ Ef).prod (0 : Ef →L[ℝ] Es))) -
          L₀) z₀ :=
      (((hF_diff (e₀, z₀, u₀)).hasFDerivAt.comp z₀
        ((hasFDerivAt_const e₀ z₀).prodMk ((hasFDerivAt_id z₀).prodMk
          (hasFDerivAt_const u₀ z₀)))).sub L₀.hasFDerivAt)
    have hlin : fderiv ℝ F_raw (e₀, z₀, u₀) (scaleCLM (0, v)) =
        fderiv ℝ F_raw (e₀, z₀, u₀) (0, v.1, 0) +
          fderiv ℝ F_raw (e₀, z₀, u₀) (0, 0, cs_wt⁻¹ • v.2) := by
      rw [← map_add]
      exact congrArg _ (by simp [scaleCLM, scaleX])
    have hval : (fderiv ℝ H_comb q₀ (0, v)).1 - L₀ v.1 =
        fderiv ℝ (fun z' : Ef ↦ F_raw (e₀, z', u₀) - L₀ z') z₀ v.1 +
          fderiv ℝ F_raw (e₀, z₀, u₀) (0, 0, cs_wt⁻¹ • v.2) := by
      rw [hz_slice.fderiv]
      change ((ContinuousLinearMap.fst ℝ Ef Es).comp (fderiv ℝ H_comb q₀)) (0, v) - L₀ v.1 = _
      rw [hd1, ContinuousLinearMap.comp_apply, hlin]
      simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.id_apply]
      abel
    have hp1 : ‖fderiv ℝ (fun z' : Ef ↦ F_raw (e₀, z', u₀) - L₀ z') z₀ v.1‖ ≤
        (1 / (8 * M_K)) * ‖v‖ :=
      ((fderiv ℝ _ z₀).le_opNorm _).trans
        (mul_le_mul hR_zd (norm_fst_le v) (norm_nonneg _) (by positivity))
    have hvec : ‖((0 : ℝ), (0 : Ef), cs_wt⁻¹ • v.2)‖ ≤ cs_wt⁻¹ * ‖v‖ := by
      change max ‖(0 : ℝ)‖ (max ‖(0 : Ef)‖ ‖cs_wt⁻¹ • v.2‖) ≤ cs_wt⁻¹ * ‖v‖
      rw [norm_zero, norm_zero, max_eq_right (norm_nonneg _), max_eq_right (norm_nonneg _),
        norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hcs_pos.le)]
      exact mul_le_mul_of_nonneg_left (norm_snd_le v) (inv_nonneg.2 hcs_pos.le)
    have hcoeff : M_Fd * cs_wt⁻¹ ≤ 1 / (4 * M_K) := by
      dsimp only [cs_wt]
      rw [le_div_iff₀ (by positivity)]
      have h1 : M_Fd * (4 * M_K * (M_Fd + 1))⁻¹ * (4 * M_K) = M_Fd / (M_Fd + 1) := by
        field_simp [hMK_pos.ne', (show (0 : ℝ) < M_Fd + 1 by linarith).ne']
      rw [h1, div_le_one (by linarith)]
      linarith
    have hp2 : ‖fderiv ℝ F_raw (e₀, z₀, u₀) (0, 0, cs_wt⁻¹ • v.2)‖ ≤ (1 / (4 * M_K)) * ‖v‖ :=
      ((fderiv ℝ F_raw (e₀, z₀, u₀)).le_opNorm _).trans
        (((mul_le_mul hFd_bd hvec (norm_nonneg _) hMFd).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)))
    rw [hval]
    exact (norm_add_le _ _).trans ((add_le_add hp1 hp2).trans_eq (by ring))
  · have hH2_diff : HasFDerivAt (fun x : Ef × Es ↦ (H_comb (e₀, x)).2)
        (((ContinuousLinearMap.snd ℝ Ef Es).comp (fderiv ℝ H_comb q₀)).comp
          (ContinuousLinearMap.inr ℝ ℝ (Ef × Es))) (z₀, cs_wt • u₀) :=
      ((ContinuousLinearMap.snd ℝ Ef Es).hasFDerivAt.comp q₀ hH_diff.hasFDerivAt).comp
        (z₀, cs_wt • u₀) (hasFDerivAt_prodMk_right e₀ (z₀, cs_wt • u₀))
    have hG_comp : HasFDerivAt
        (fun x : Ef × Es ↦ (cs_wt * e₀) • G_raw (e₀, (scaleX x).1, (scaleX x).2))
        ((cs_wt * e₀) • ((fderiv ℝ G_raw (e₀, z₀, u₀)).comp
          ((0 : (Ef × Es) →L[ℝ] ℝ).prod scaleX))) (z₀, cs_wt • u₀) := by
      have hdG : HasFDerivAt G_raw (fderiv ℝ G_raw (e₀, z₀, u₀)) (scaleCLM q₀) := by
        rw [hsc₀]
        exact (hG_diff (e₀, z₀, u₀)).hasFDerivAt
      exact (hdG.comp (z₀, cs_wt • u₀)
        ((hasFDerivAt_const e₀ (z₀, cs_wt • u₀)).prodMk scaleX.hasFDerivAt)).const_smul
          (cs_wt * e₀)
    have hDH2_eq := DFunLike.congr_fun (hH2_diff.unique hG_comp) v
    have hval : (fderiv ℝ H_comb q₀ (0, v)).2 =
        (cs_wt * e₀) • fderiv ℝ G_raw (e₀, z₀, u₀) (0, (scaleX v).1, (scaleX v).2) :=
      hDH2_eq
    have hvec : ‖((0 : ℝ), (scaleX v).1, (scaleX v).2)‖ ≤ ‖v‖ := by
      change max ‖(0 : ℝ)‖ (max ‖v.1‖ ‖cs_wt⁻¹ • v.2‖) ≤ max ‖v.1‖ ‖v.2‖
      rw [norm_zero, max_eq_right (by positivity), norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hcs_pos.le)]
      exact max_le_max le_rfl (mul_le_of_le_one_left (norm_nonneg _) hcs_inv_le1)
    have he₀_abs : |cs_wt * e₀| ≤ cs_wt * e_max := by
      rw [abs_mul, abs_of_pos hcs_pos]
      exact mul_le_mul_of_nonneg_left he₀ hcs_pos.le
    rw [hval, norm_smul, Real.norm_eq_abs]
    have hg1 : ‖fderiv ℝ G_raw (e₀, z₀, u₀) (0, (scaleX v).1, (scaleX v).2)‖ ≤ M_Gd * ‖v‖ :=
      ((fderiv ℝ G_raw (e₀, z₀, u₀)).le_opNorm _).trans
        (mul_le_mul hGd_bd hvec (norm_nonneg _) hMGd)
    exact (mul_le_mul he₀_abs hg1 (norm_nonneg _) (mul_nonneg hcs_pos.le he_max)).trans_eq
      (by ring)

private lemma contDiff_stage_of_varSmooth
    {P X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {m : ℕ} {η_min α₀ : ℝ}
    (hη_min : 0 < η_min) (hscale_top : η_min * (32 * (8 : ℝ) ^ m) ^ (m + 1) ≤ α₀)
    {γ_base : P → ExpWeightedMap η_min X} (hγ_base_cont : Continuous γ_base)
    {B_var : ∀ (η : ℝ), η ∈ Icc 0 α₀ → 0 < η → P → (P →L[ℝ] ExpWeightedMap η X)}
    {A_var : ∀ (η : ℝ), η ∈ Icc 0 α₀ → 0 < η → P → (ExpWeightedMap η X →L[ℝ] ExpWeightedMap η X)}
    {W_var : ∀ (η : ℝ), η ∈ Icc 0 α₀ → η_min ≤ η → P → (P →L[ℝ] ExpWeightedMap η X)}
    (hB_comm : ∀ {η₁ η₂ : ℝ} (h₁ : η₁ ∈ Icc 0 α₀) (h₂ : η₂ ∈ Icc 0 α₀) (h₁_pos : 0 < η₁)
      (h₁₂ : η₁ ≤ η₂) (p : P),
      (ExpWeightedMap.castLE h₁₂).comp (B_var η₁ h₁ h₁_pos p) = B_var η₂ h₂ (h₁_pos.trans_le h₁₂) p)
    (hA_comm : ∀ {η₁ η₂ : ℝ} (h₁ : η₁ ∈ Icc 0 α₀) (h₂ : η₂ ∈ Icc 0 α₀) (h₁_pos : 0 < η₁)
      (h₁₂ : η₁ ≤ η₂) (p : P), (ExpWeightedMap.castLE h₁₂).comp (A_var η₁ h₁ h₁_pos p) =
        (A_var η₂ h₂ (h₁_pos.trans_le h₁₂) p).comp (ExpWeightedMap.castLE h₁₂))
    (hA_norm : ∀ (η : ℝ) (hη : η ∈ Icc 0 α₀) (hη_min_le : η_min ≤ η) (p : P),
      ‖A_var η hη (hη_min.trans_le hη_min_le) p‖ ≤ 1 / 2)
    (hW_fix : ∀ (η : ℝ) (hη : η ∈ Icc 0 α₀) (hη_min_le : η_min ≤ η) (p : P),
      B_var η hη (hη_min.trans_le hη_min_le) p +
        (A_var η hη (hη_min.trans_le hη_min_le) p).comp (W_var η hη hη_min_le p) =
        W_var η hη hη_min_le p)
    (hW_uniq : ∀ (η : ℝ) (hη : η ∈ Icc 0 α₀) (hη_min_le : η_min ≤ η) (p : P)
      (W' : P →L[ℝ] ExpWeightedMap η X),
      B_var η hη (hη_min.trans_le hη_min_le) p +
        (A_var η hη (hη_min.trans_le hη_min_le) p).comp W' = W' → W' = W_var η hη hη_min_le p)
    (hγ_fderiv : ∀ (η : ℝ) (hη : η ∈ Icc 0 α₀) (h2η : 2 * η_min ≤ η) (p₀ : P),
      HasFDerivAt (fun p ↦ ExpWeightedMap.castLE (by linarith : η_min ≤ η) (γ_base p))
        (W_var η hη (by linarith) p₀) p₀)
    (hBA_smooth : ∀ {k : ℕ}, k ≤ m → ∀ {η_prev : ℝ} (hprev_min : η_min ≤ η_prev),
      ContDiff ℝ ((k : ℕ) : WithTop ℕ∞) (fun p ↦ ExpWeightedMap.castLE hprev_min (γ_base p)) →
      (∀ {η₂ : ℝ} (h₂ : η₂ ∈ Icc 0 α₀) (hgap : 4 * (4 : ℝ) ^ (k + 1) * η_prev ≤ η₂),
        ContDiff ℝ ((k : ℕ) : WithTop ℕ∞)
          (B_var η₂ h₂ (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) (k + 1)]))) ∧
      (∀ {η₁ η₂ : ℝ} (h₁ : η₁ ∈ Icc 0 α₀) (_h₂ : η₂ ∈ Icc 0 α₀) (h₁_prev : η_prev ≤ η₁)
        (h₁₂ : η₁ ≤ η₂), η₁ + 4 * (4 : ℝ) ^ (k + 1) * η_prev ≤ η₂ →
        ContDiff ℝ ((k : ℕ) : WithTop ℕ∞) (fun p ↦ (ExpWeightedMap.castLE h₁₂).comp
          (A_var η₁ h₁ (hη_min.trans_le (hprev_min.trans h₁_prev)) p)))) :
    ∃ (η_top : ℝ) (htop : η_min ≤ η_top),
      ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (fun p ↦ ExpWeightedMap.castLE htop (γ_base p)) := by
  let M_ratio : ℝ := 32 * (8 : ℝ) ^ m
  have hM_ratio_ge : 32 ≤ M_ratio := by linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 8) (n := m)]
  let η_st : ℕ → ℝ := fun j ↦ η_min * M_ratio ^ j
  have hst_min : ∀ j : ℕ, η_min ≤ η_st j := fun j ↦ by
    nlinarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ M_ratio) (n := j)]
  have hst_le_top : ∀ j ≤ m + 1, η_st j ≤ α₀ := fun j hj ↦
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hj) hη_min.le).trans hscale_top
  have hstage_cd : ∀ k : ℕ, k ≤ m + 1 →
      ContDiff ℝ ((k : ℕ) : WithTop ℕ∞) (fun p ↦ ExpWeightedMap.castLE (hst_min k) (γ_base p)) := by
    intro k
    induction k with
    | zero => exact fun _ ↦ contDiff_zero.2 ((ExpWeightedMap.castLE (hst_min 0)).continuous.comp
        hγ_base_cont)
    | succ j ih =>
        intro hj_le
        have hj_m : j ≤ m := Nat.le_of_succ_le_succ hj_le
        obtain ⟨hB_j, hJA_j⟩ := hBA_smooth hj_m (hst_min j) (ih (Nat.le_of_succ_le hj_le))
        have hst_next_Icc : η_st (j + 1) ∈ Icc 0 α₀ :=
          ⟨(hη_min.trans_le (hst_min (j + 1))).le, hst_le_top (j + 1) hj_le⟩
        have h2η_next : 2 * η_min ≤ η_st (j + 1) := by
          have h1 : η_st (j + 1) = η_st j * M_ratio := by
            dsimp only [η_st]
            ring
          nlinarith [hst_min j]
        have hW_cd : ContDiff ℝ ((j : ℕ) : WithTop ℕ∞)
            (W_var (η_st (j + 1)) hst_next_Icc (hst_min (j + 1))) := by
          rcases Nat.eq_zero_or_pos j with rfl | hj_pos
          · let η₁ : ℝ := 2 * η_st 0
            let η₂ : ℝ := η_st 1
            have h₁_min : η_min ≤ η₁ := by
              simp only [η₁, η_st, pow_zero, mul_one]
              linarith
            have h₁₂ : η₁ ≤ η₂ := by
              simp only [η₁, η₂, η_st, pow_zero, pow_one, mul_one]
              nlinarith
            have h₁_Icc : η₁ ∈ Icc 0 α₀ := ⟨(hη_min.trans_le h₁_min).le, h₁₂.trans hst_next_Icc.2⟩
            have hB₂_c := contDiff_zero.1 (hB_j hst_next_Icc (by
              dsimp only [η_st]
              norm_num
              nlinarith))
            have hJA_c := contDiff_zero.1 (hJA_j h₁_Icc hst_next_Icc (by linarith [hst_min 0]) h₁₂
              (by
                dsimp only [η₁, η_st]
                norm_num
                nlinarith))
            exact contDiff_zero.2 (continuous_affineTwoStepFixedPoint (κ := 1 / 2)
              (by norm_num) (by norm_num) (hA_norm η₁ h₁_Icc h₁_min)
              (hA_norm η₂ hst_next_Icc (hst_min 1))
              (hB_comm h₁_Icc hst_next_Icc (hη_min.trans_le h₁_min) h₁₂)
              (hA_comm h₁_Icc hst_next_Icc (hη_min.trans_le h₁_min) h₁₂)
              hB₂_c hJA_c (hW_fix η₂ hst_next_Icc (hst_min 1)))
          · let step_w : ℝ := 4 * (4 : ℝ) ^ (j + 1) * η_st j
            have hstep_pos : 0 < step_w := mul_pos (mul_pos (by norm_num)
              (pow_pos (by norm_num) (j + 1))) (hη_min.trans_le (hst_min j))
            let α_r : Fin (4 * 2 ^ (j - 1)) → ℝ := fun i ↦ ((i : ℝ) + 1) * step_w
            have hα_le_next : ∀ i : Fin (4 * 2 ^ (j - 1)), α_r i ≤ η_st (j + 1) := fun i ↦ by
              have hi_le : (i : ℝ) + 1 ≤ (4 * 2 ^ (j - 1) : ℝ) := by exact_mod_cast i.isLt
              have hprod_le : (4 * 2 ^ (j - 1) : ℝ) * (4 * (4 : ℝ) ^ (j + 1)) ≤ M_ratio := by
                have h1 : (4 * 2 ^ (j - 1) : ℝ) * (4 * (4 : ℝ) ^ (j + 1)) = 32 * (8 : ℝ) ^ j := by
                  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hj_pos
                  simp only [Nat.add_sub_cancel]
                  have h4 : (4 : ℝ) ^ (l + 1 + 1) = 16 * (4 : ℝ) ^ l := by ring
                  rw [h4, pow_succ, show (8 : ℝ) = 2 * 4 by norm_num, mul_pow]
                  ring
                rw [h1]
                exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj_m) (by norm_num)
              calc α_r i ≤ (4 * 2 ^ (j - 1) : ℝ) * step_w :=
                    mul_le_mul_of_nonneg_right hi_le hstep_pos.le
                _ ≤ M_ratio * η_st j := (by ring : (4 * 2 ^ (j - 1) : ℝ) * step_w =
                    ((4 * 2 ^ (j - 1) : ℝ) * (4 * (4 : ℝ) ^ (j + 1))) * η_st j).le.trans
                      (mul_le_mul_of_nonneg_right hprod_le (hη_min.trans_le (hst_min j)).le)
                _ = η_st (j + 1) := by
                    dsimp only [η_st]
                    ring
            have hα_prev : ∀ i, η_st j ≤ α_r i := fun i ↦ by
              nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := j + 1),
                Nat.cast_nonneg (α := ℝ) i, hη_min.trans_le (hst_min j)]
            have hα_min : ∀ i, η_min ≤ α_r i := fun i ↦ (hst_min j).trans (hα_prev i)
            have hα_Icc : ∀ i, α_r i ∈ Icc 0 α₀ := fun i ↦
              ⟨(hη_min.trans_le (hα_min i)).le, (hα_le_next i).trans hst_next_Icc.2⟩
            have hα_mono : ∀ {i l : Fin (4 * 2 ^ (j - 1))}, i ≤ l → α_r i ≤ α_r l :=
              fun hil ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hil)
                hstep_pos.le
            let top_i : Fin (4 * 2 ^ (j - 1)) :=
              ⟨4 * 2 ^ (j - 1) - 1, Nat.sub_lt (by positivity) one_pos⟩
            have hW_top_cd := contDiff_affineRungFixedPoint hj_pos
              (Y := fun i ↦ ExpWeightedMap (α_r i) X)
              (J := fun hil ↦ ExpWeightedMap.castLE (hα_mono hil))
              (fun i ↦ ExpWeightedMap.castLE_refl (α_r i))
              (fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl)
              (B := fun i ↦ B_var (α_r i) (hα_Icc i) (hη_min.trans_le (hα_min i)))
              (A := fun i ↦ A_var (α_r i) (hα_Icc i) (hη_min.trans_le (hα_min i)))
              (κ := 1 / 2) (by norm_num) (by norm_num)
              (fun i p ↦ hA_norm (α_r i) (hα_Icc i) (hα_min i) p)
              (fun hil p ↦ hB_comm (hα_Icc _) (hα_Icc _) (hη_min.trans_le (hα_min _))
                (hα_mono hil) p)
              (fun hil p ↦ hA_comm (hα_Icc _) (hα_Icc _) (hη_min.trans_le (hα_min _))
                (hα_mono hil) p)
              (fun l ↦ hB_j (hα_Icc l) (by nlinarith [Nat.cast_nonneg (α := ℝ) l]))
              (fun {i l} hil ↦ hJA_j (hα_Icc i) (hα_Icc l) (hα_prev i) (hα_mono hil.le) (by
                have hil1 : (i : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast hil
                nlinarith))
              (W_top := W_var (α_r top_i) (hα_Icc top_i) (hα_min top_i))
              (hW_fix (α_r top_i) (hα_Icc top_i) (hα_min top_i))
            let castTop := ContinuousLinearMap.compL ℝ P (ExpWeightedMap (α_r top_i) X)
              (ExpWeightedMap (η_st (j + 1)) X) (ExpWeightedMap.castLE (hα_le_next top_i))
            have hW_eq : W_var (η_st (j + 1)) hst_next_Icc (hst_min (j + 1)) =
                fun p ↦ castTop (W_var (α_r top_i) (hα_Icc top_i) (hα_min top_i) p) := by
              funext p
              refine (hW_uniq (η_st (j + 1)) hst_next_Icc (hst_min (j + 1)) p _ ?_).symm
              refine ContinuousLinearMap.ext fun dp ↦ ?_
              have h1 := congrArg (fun T : P →L[ℝ] _ ↦
                ExpWeightedMap.castLE (hα_le_next top_i) (T dp))
                (hW_fix (α_r top_i) (hα_Icc top_i) (hα_min top_i) p)
              have hb := DFunLike.congr_fun (hB_comm (hα_Icc top_i) hst_next_Icc
                (hη_min.trans_le (hα_min top_i)) (hα_le_next top_i) p) dp
              have ha := DFunLike.congr_fun (hA_comm (hα_Icc top_i) hst_next_Icc
                (hη_min.trans_le (hα_min top_i)) (hα_le_next top_i) p)
                (W_var (α_r top_i) (hα_Icc top_i) (hα_min top_i) p dp)
              simp only [castTop, ContinuousLinearMap.compL_apply, FunLike.coe_add,
                Pi.add_apply, ContinuousLinearMap.comp_apply, map_add] at h1 hb ha ⊢
              rw [← hb, ← ha]
              exact h1
            rw [hW_eq]
            exact castTop.contDiff.comp hW_top_cd
        rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
        have hhas := hγ_fderiv (η_st (j + 1)) hst_next_Icc h2η_next
        refine ⟨fun p₀ ↦ (hhas p₀).differentiableAt, fun htop ↦ by simp at htop, ?_⟩
        rwa [show fderiv ℝ (fun p ↦ ExpWeightedMap.castLE (hst_min (j + 1)) (γ_base p)) =
          W_var (η_st (j + 1)) hst_next_Icc (hst_min (j + 1)) from funext fun p₀ ↦ (hhas p₀).fderiv]
  exact ⟨η_st (m + 1), hst_min (m + 1), hstage_cd (m + 1) le_rfl⟩

private lemma contDiff_var_step
    {Ef Es : Type*} [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es] [FiniteDimensional ℝ Es] {m k : ℕ}
    (hm : 1 ≤ m) (hk : k ≤ m) {L_ext : Es → (Ef →L[ℝ] Ef)}
    (hL_cd : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) L_ext)
    (hL_supp : ∃ R > 0, ∀ y : Es, R ≤ ‖y‖ → L_ext y = 0)
    {DH_map : ℝ × (Ef × Es) → ((ℝ × (Ef × Es)) →L[ℝ] Ef × Es)}
    (hDH_cd : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) DH_map)
    (hDH_bdd_uc : ∀ l : ℕ, l ≤ m →
      (∃ M ≥ 0, ∀ q : ℝ × (Ef × Es), ‖iteratedFDeriv ℝ l DH_map q‖ ≤ M) ∧
        UniformContinuous (iteratedFDeriv ℝ l DH_map))
    {M_DH0 : ℝ} (hMDH0 : 0 ≤ M_DH0) (hDH_norm : ∀ q, ‖DH_map q‖ ≤ M_DH0)
    {α₀ M_K cs_wt η_min η_prev : ℝ} (hMK_nn : 0 ≤ M_K) (hcs_pos : 0 < cs_wt)
    (hη_min : 0 < η_min) (hprev_min : η_min ≤ η_prev)
    {y_map : Es → Es} (hy_cd : ContDiff ℝ (⊤ : ℕ∞) y_map)
    {e_map : ℝ → ℝ} (he_cd : ContDiff ℝ (⊤ : ℕ∞) e_map)
    {z_base : Es × ℝ → ExpWeightedMap η_min Ef} {u_base : Es × ℝ → ExpWeightedMap η_min Es}
    (hγ_prev : ContDiff ℝ ((k : ℕ) : WithTop ℕ∞) (fun p ↦ ExpWeightedMap.castLE hprev_min
      (mapExpCLM η_min (ContinuousLinearMap.inl ℝ Ef Es) (z_base p) +
        mapExpCLM η_min (ContinuousLinearMap.inr ℝ Ef Es) (cs_wt • u_base p))))
    {G_p : Es × ℝ → ∀ (η : ℝ), η ∈ Icc 0 α₀ → (ExpWeightedMap η Ef →L[ℝ] ExpWeightedMap η Ef)}
    (hGp_spec : ∀ p η hη, ‖G_p p η hη‖ ≤ M_K ∧
      (∀ (ξ : ExpWeightedMap η Ef) (τ : ℝ),
        HasDerivAt (G_p p η hη ξ) (L_ext (u_base p τ) (G_p p η hη ξ τ) + ξ τ) τ) ∧
      (∀ (z ξ : ExpWeightedMap η Ef),
        (∀ τ : ℝ, HasDerivAt z (L_ext (u_base p τ) (z τ) + ξ τ) τ) ↔ z = G_p p η hη ξ))
    {evolCLM : Es × ℝ → ∀ (η : ℝ), η ∈ Icc 0 α₀ → 0 < η →
      (ExpWeightedMap η (Ef × Es) →L[ℝ] ExpWeightedMap η (Ef × Es))}
    (hevol_def : ∀ p η hη hη_pos, evolCLM p η hη hη_pos =
      ((mapExpCLM η (ContinuousLinearMap.inl ℝ Ef Es)).comp (G_p p η hη)).comp
        (mapExpCLM η (ContinuousLinearMap.fst ℝ Ef Es)) +
      ((mapExpCLM η (ContinuousLinearMap.inr ℝ Ef Es)).comp (zeroDuhamelCLM hη_pos)).comp
        (mapExpCLM η (ContinuousLinearMap.snd ℝ Ef Es)))
    (hcast_evol : ∀ {η₁ η₂ : ℝ} (h₁ : η₁ ∈ Icc 0 α₀) (h₂ : η₂ ∈ Icc 0 α₀) (h₁_pos : 0 < η₁)
      (h₁₂ : η₁ ≤ η₂) (p : Es × ℝ) (ξ : ExpWeightedMap η₁ (Ef × Es)),
      ExpWeightedMap.castLE h₁₂ (evolCLM p η₁ h₁ h₁_pos ξ) =
        evolCLM p η₂ h₂ (h₁_pos.trans_le h₁₂) (ExpWeightedMap.castLE h₁₂ ξ))
    {dh_e_0 : Es × ℝ → ExpWeightedMap 0 (ℝ →L[ℝ] Ef × Es)}
    (hdh_e_pt : ∀ p τ, dh_e_0 p τ =
      ((ContinuousLinearMap.compL ℝ ℝ (ℝ × (Ef × Es)) (Ef × Es)).flip
        (ContinuousLinearMap.inl ℝ ℝ (Ef × Es))) (DH_map (e_map p.2,
          (mapExpCLM η_min (ContinuousLinearMap.inl ℝ Ef Es) (z_base p) +
            mapExpCLM η_min (ContinuousLinearMap.inr ℝ Ef Es) (cs_wt • u_base p)) τ)))
    {dh_x_0 : Es × ℝ → ExpWeightedMap 0 ((Ef × Es) →L[ℝ] Ef × Es)}
    (hdh_x_pt : ∀ p τ, dh_x_0 p τ =
      ((ContinuousLinearMap.compL ℝ (Ef × Es) (ℝ × (Ef × Es)) (Ef × Es)).flip
        (ContinuousLinearMap.inr ℝ ℝ (Ef × Es))) (DH_map (e_map p.2,
          (mapExpCLM η_min (ContinuousLinearMap.inl ℝ Ef Es) (z_base p) +
            mapExpCLM η_min (ContinuousLinearMap.inr ℝ Ef Es) (cs_wt • u_base p)) τ)))
    {L_0 : Es × ℝ → ExpWeightedMap 0 (Ef →L[ℝ] Ef)} (hL0_pt : ∀ p τ, L_0 p τ = L_ext (u_base p τ))
    {B_var : ∀ (η : ℝ), η ∈ Icc 0 α₀ → 0 < η → Es × ℝ → ((Es × ℝ) →L[ℝ] ExpWeightedMap η (Ef × Es))}
    (hB_def : ∀ η hη hη_pos p, B_var η hη hη_pos p =
      (((mapExpCLM η (ContinuousLinearMap.inr ℝ Ef Es)).comp (zeroConstCLM hη_pos.le)).comp
        (cs_wt • (fderiv ℝ y_map p.1).comp (ContinuousLinearMap.fst ℝ Es ℝ))) +
      (evolCLM p η hη hη_pos).comp ((expWeightedApplyCLM (add_zero η).le
        (ExpWeightedMap.castLE hη_pos.le (dh_e_0 p))).comp ((zeroConstCLM (Es := ℝ) le_rfl).comp
          ((fderiv ℝ e_map p.2).comp (ContinuousLinearMap.snd ℝ Es ℝ)))))
    (hB_comm : ∀ {η₁ η₂ : ℝ} (h₁ : η₁ ∈ Icc 0 α₀) (h₂ : η₂ ∈ Icc 0 α₀) (h₁_pos : 0 < η₁)
      (h₁₂ : η₁ ≤ η₂) (p : Es × ℝ), (ExpWeightedMap.castLE h₁₂).comp (B_var η₁ h₁ h₁_pos p) =
        B_var η₂ h₂ (h₁_pos.trans_le h₁₂) p)
    {A_var : ∀ (η : ℝ), η ∈ Icc 0 α₀ → 0 < η →
      Es × ℝ → (ExpWeightedMap η (Ef × Es) →L[ℝ] ExpWeightedMap η (Ef × Es))}
    (hA_def : ∀ η hη hη_pos p, A_var η hη hη_pos p =
      (evolCLM p η hη hη_pos).comp (expWeightedApplyCLM (zero_add η).le (dh_x_0 p) -
        (((mapExpCLM η (ContinuousLinearMap.inl ℝ Ef Es)).comp
          (expWeightedApplyCLM (zero_add η).le (L_0 p))).comp
          (mapExpCLM η (ContinuousLinearMap.fst ℝ Ef Es))))) :
    (∀ {η₂ : ℝ} (h₂ : η₂ ∈ Icc 0 α₀) (hgap : 4 * (4 : ℝ) ^ (k + 1) * η_prev ≤ η₂),
      ContDiff ℝ ((k : ℕ) : WithTop ℕ∞)
        (B_var η₂ h₂ (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) (k + 1)]))) ∧
    (∀ {η₁ η₂ : ℝ} (h₁ : η₁ ∈ Icc 0 α₀) (_h₂ : η₂ ∈ Icc 0 α₀) (h₁_prev : η_prev ≤ η₁)
      (h₁₂ : η₁ ≤ η₂), η₁ + 4 * (4 : ℝ) ^ (k + 1) * η_prev ≤ η₂ →
      ContDiff ℝ ((k : ℕ) : WithTop ℕ∞) (fun p ↦ (ExpWeightedMap.castLE h₁₂).comp
        (A_var η₁ h₁ (hη_min.trans_le (hprev_min.trans h₁_prev)) p))) := by
  let inlE (η : ℝ) := mapExpCLM η (ContinuousLinearMap.inl ℝ Ef Es)
  let inrE (η : ℝ) := mapExpCLM η (ContinuousLinearMap.inr ℝ Ef Es)
  let fstE (η : ℝ) := mapExpCLM η (ContinuousLinearMap.fst ℝ Ef Es)
  let sndE (η : ℝ) := mapExpCLM η (ContinuousLinearMap.snd ℝ Ef Es)
  let γ_prev (p : Es × ℝ) :=
    ExpWeightedMap.castLE hprev_min (inlE η_min (z_base p) + inrE η_min (cs_wt • u_base p))
  let compInl := (ContinuousLinearMap.compL ℝ ℝ (ℝ × (Ef × Es)) (Ef × Es)).flip
    (ContinuousLinearMap.inl ℝ ℝ (Ef × Es))
  let compInr := (ContinuousLinearMap.compL ℝ (Ef × Es) (ℝ × (Ef × Es)) (Ef × Es)).flip
    (ContinuousLinearMap.inr ℝ ℝ (Ef × Es))
  let dy_clm (p : Es × ℝ) := cs_wt • (fderiv ℝ y_map p.1).comp (ContinuousLinearMap.fst ℝ Es ℝ)
  let de_clm (p : Es × ℝ) := (zeroConstCLM (Es := ℝ) le_rfl).comp
    ((fderiv ℝ e_map p.2).comp (ContinuousLinearMap.snd ℝ Es ℝ))
  let FL_map : Unit × Es → (Ef →L[ℝ] Ef) := fun q ↦ L_ext q.2
  have hFL_cd : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) FL_map := hL_cd.comp contDiff_snd
  have hFL_supp : ∃ R > 0, ∀ q : Unit × Es, R ≤ ‖q‖ → FL_map q = 0 := by
    obtain ⟨R_L, hRL_pos, hRL0⟩ := hL_supp
    exact ⟨R_L + 1, by positivity, fun q hq ↦ hRL0 q.2 (by
      have h1 : ‖q‖ = ‖q.2‖ := by simp [Prod.norm_def]
      linarith)⟩
  have hFL_bdd_uc := fun l (hl : l ≤ m) ↦
    iteratedFDeriv_bdd_and_uniformContinuous_of_eq_zero_outside_ball hFL_cd hFL_supp hl
  have hprev_pos : 0 < η_prev := hη_min.trans_le hprev_min
  let η_d : ℝ := 2 * (4 : ℝ) ^ (k + 1) * η_prev
  have hη_d_pos : 0 < η_d := mul_pos (mul_pos (by norm_num) (pow_pos (by norm_num) (k + 1)))
    hprev_pos
  have hprev_le_d : η_prev ≤ η_d := by
    nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := k + 1)]
  have hmax_lt_d : max 0 ((k : ℝ) * η_prev) < η_d := by
    refine max_lt hη_d_pos ?_
    have hnat : ∀ n : ℕ, n < 2 * 4 ^ (n + 1) := fun n ↦ by
      induction n with
      | zero => norm_num
      | succ j ih =>
          calc j + 1 < 2 * 4 ^ (j + 1) + 1 := Nat.add_lt_add_right ih 1
            _ ≤ 2 * (4 * 4 ^ (j + 1)) := by
                have hp0 : 1 ≤ 4 ^ (j + 1) := Nat.one_le_pow (j + 1) 4 (by norm_num)
                linarith
            _ = 2 * 4 ^ (j + 1 + 1) := by rw [← pow_succ' 4 (j + 1)]
    have hk_lt : (k : ℝ) < 2 * (4 : ℝ) ^ (k + 1) := by exact_mod_cast hnat k
    nlinarith
  let u_prev : Es × ℝ → ExpWeightedMap η_prev Es := fun p ↦ cs_wt⁻¹ • sndE η_prev (γ_prev p)
  have hu_prev_eq : ∀ p τ, u_prev p τ = u_base p τ := fun p τ ↦ by
    simp [u_prev, γ_prev, sndE, inlE, inrE, smul_smul, inv_mul_cancel₀ hcs_pos.ne']
  have hu_prev_cd : ContDiff ℝ ((k : ℕ) : WithTop ℕ∞) u_prev :=
    ((sndE η_prev).contDiff.comp hγ_prev).const_smul cs_wt⁻¹
  have hDH_k : ContDiff ℝ ((k : ℕ) : WithTop ℕ∞) DH_map := hDH_cd.of_le (by exact_mod_cast hk)
  have hDH_nem_cd := contDiff_expWeightedSuperposition hDH_k
    (fun l hl ↦ hDH_bdd_uc l (hl.trans hk)) hprev_pos.le hprev_le_d hmax_lt_d
  let hgr_DH : ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ q, ‖DH_map q‖ ≤ C₀ + C₁ * ‖q‖ :=
    ⟨M_DH0, 0, hMDH0, le_rfl, fun q ↦ by simpa using hDH_norm q⟩
  let N_DH : Es × ℝ → ExpWeightedMap η_d ((ℝ × (Ef × Es)) →L[ℝ] Ef × Es) := fun p ↦
    nemytskiiExpWeighted DH_map hDH_k.continuous hgr_DH hprev_pos.le hprev_le_d
      (e_map p.2, γ_prev p)
  have he_k : ContDiff ℝ ((k : ℕ) : WithTop ℕ∞) (fun p : Es × ℝ ↦ e_map p.2) :=
    (he_cd.of_le (WithTop.coe_le_coe.2 le_top)).comp contDiff_snd
  have hNDH_cd : ContDiff ℝ ((k : ℕ) : WithTop ℕ∞) N_DH := hDH_nem_cd.comp (he_k.prodMk hγ_prev)
  have hFL_k : ContDiff ℝ ((k : ℕ) : WithTop ℕ∞) FL_map := hFL_cd.of_le (by exact_mod_cast hk)
  have hFL_nem_cd := contDiff_expWeightedSuperposition hFL_k
    (fun l hl ↦ hFL_bdd_uc l (hl.trans hk)) hprev_pos.le hprev_le_d hmax_lt_d
  let hM0_FL := hFL_bdd_uc 0 (Nat.zero_le m)
  let hgr_FL : ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ q, ‖FL_map q‖ ≤ C₀ + C₁ * ‖q‖ :=
    ⟨hM0_FL.1.choose, 0, hM0_FL.1.choose_spec.1, le_rfl, fun q ↦ by
      simpa [norm_iteratedFDeriv_zero] using hM0_FL.1.choose_spec.2 q⟩
  let N_FL : Es × ℝ → ExpWeightedMap η_d (Ef →L[ℝ] Ef) := fun p ↦
    nemytskiiExpWeighted FL_map hFL_k.continuous hgr_FL hprev_pos.le hprev_le_d ((), u_prev p)
  have hNFL_cd : ContDiff ℝ ((k : ℕ) : WithTop ℕ∞) N_FL :=
    hFL_nem_cd.comp (contDiff_const.prodMk hu_prev_cd)
  have hevol_cd : ∀ {η_a η_b : ℝ} (ha : η_a ∈ Icc 0 α₀) (hb : η_b ∈ Icc 0 α₀)
      (ha_pos : 0 < η_a) (hab : η_a ≤ η_b), η_a + (4 : ℝ) ^ (k + 1) * η_prev ≤ η_b →
      ContDiff ℝ ((k : ℕ) : WithTop ℕ∞)
        (fun p ↦ (ExpWeightedMap.castLE hab).comp (evolCLM p η_a ha ha_pos)) := by
    intro η_a η_b ha hb ha_pos hab hgap_ab
    have hG_cd := contDiff_greenCastCLM hm hL_cd hL_supp hMK_nn hprev_pos
      (fun p η hη ↦ (hGp_spec p η hη).1)
      (fun p η hη ξ τ ↦ (hu_prev_eq p τ).symm ▸ (hGp_spec p η hη).2.1 ξ τ)
      (fun p η hη z ξ ↦ by
        simp_rw [hu_prev_eq p]
        exact (hGp_spec p η hη).2.2 z ξ)
      hk hu_prev_cd ha hb hab hgap_ab
    let postInl := ContinuousLinearMap.compL ℝ (ExpWeightedMap η_a Ef)
      (ExpWeightedMap η_b Ef) (ExpWeightedMap η_b (Ef × Es)) (inlE η_b)
    let preFst := (ContinuousLinearMap.compL ℝ (ExpWeightedMap η_a (Ef × Es))
      (ExpWeightedMap η_a Ef) (ExpWeightedMap η_b (Ef × Es))).flip (fstE η_a)
    let c_snd : ExpWeightedMap η_a (Ef × Es) →L[ℝ] ExpWeightedMap η_b (Ef × Es) :=
      ((inrE η_b).comp (zeroDuhamelCLM (ha_pos.trans_le hab))).comp
        ((ExpWeightedMap.castLE hab).comp (sndE η_a))
    have hfun : (fun p ↦ (ExpWeightedMap.castLE hab).comp (evolCLM p η_a ha ha_pos)) =
        fun p ↦ preFst (postInl ((ExpWeightedMap.castLE hab).comp (G_p p η_a ha))) + c_snd := by
      funext p
      refine ContinuousLinearMap.ext fun ξ ↦ ExpWeightedMap.ext fun τ ↦ ?_
      have hd := congrArg (fun w : ExpWeightedMap η_b Es ↦ w τ)
        (castLE_zeroDuhamelCLM ha_pos hab (sndE η_a ξ))
      simp only [hevol_def, c_snd, preFst, postInl, FunLike.coe_add, Pi.add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.compL_apply, ExpWeightedMap.castLE_apply, ExpWeightedMap.add_apply,
        inlE, inrE, fstE, sndE, mapExpCLM_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] at hd ⊢
      exact Prod.ext rfl hd
    rw [hfun]
    exact ((preFst.comp postInl).contDiff.comp hG_cd).add contDiff_const
  have hdy_cd : ContDiff ℝ ((k : ℕ) : WithTop ℕ∞) dy_clm := by
    have hfd_y := (hy_cd.of_le (WithTop.coe_le_coe.2 le_top) :
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) y_map).fderiv_right (m := (k : ℕ))
      (by exact_mod_cast le_rfl)
    let preF := (ContinuousLinearMap.compL ℝ (Es × ℝ) Es Es).flip (ContinuousLinearMap.fst ℝ Es ℝ)
    exact (preF.contDiff.comp (hfd_y.comp contDiff_fst)).const_smul cs_wt
  have hde_cd : ContDiff ℝ ((k : ℕ) : WithTop ℕ∞) de_clm := by
    have hfd_e := (he_cd.of_le (WithTop.coe_le_coe.2 le_top) :
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) e_map).fderiv_right (m := (k : ℕ))
      (by exact_mod_cast le_rfl)
    let preS := (ContinuousLinearMap.compL ℝ (Es × ℝ) ℝ ℝ).flip (ContinuousLinearMap.snd ℝ Es ℝ)
    let postZ := ContinuousLinearMap.compL ℝ (Es × ℝ) ℝ (ExpWeightedMap 0 ℝ)
      (zeroConstCLM (Es := ℝ) le_rfl)
    exact postZ.contDiff.comp (preS.contDiff.comp (hfd_e.comp contDiff_snd))
  refine ⟨?_, ?_⟩
  · intro η₂ h₂ hgap
    have h_d_2 : η_d ≤ η₂ := by linarith
    have h_d_Icc : η_d ∈ Icc 0 α₀ := ⟨hη_d_pos.le, h_d_2.trans h₂.2⟩
    let dhe_d (p : Es × ℝ) := mapExpCLM η_d compInl (N_DH p)
    let apply_d := expWeightedApplyCLM (U := ℝ) (W := Ef × Es) (add_zero η_d).le
    let term_d (p : Es × ℝ) := (apply_d (dhe_d p)).comp (de_clm p)
    have hterm_d_cd : ContDiff ℝ ((k : ℕ) : WithTop ℕ∞) term_d :=
      (apply_d.contDiff.comp ((mapExpCLM η_d compInl).contDiff.comp hNDH_cd)).clm_comp hde_cd
    have hev_d2 := hevol_cd h_d_Icc h₂ hη_d_pos h_d_2 (by linarith)
    let postY := ContinuousLinearMap.compL ℝ (Es × ℝ) Es (ExpWeightedMap η₂ (Ef × Es))
      ((inrE η₂).comp (zeroConstCLM (hη_d_pos.trans_le h_d_2).le))
    have hB_eq : B_var η₂ h₂ (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) (k + 1)]) =
        fun p ↦ postY (dy_clm p) + ((ExpWeightedMap.castLE h_d_2).comp
          (evolCLM p η_d h_d_Icc hη_d_pos)).comp (term_d p) := by
      funext p
      refine ContinuousLinearMap.ext fun dp ↦ ?_
      rw [← DFunLike.congr_fun (hB_comm h_d_Icc h₂ hη_d_pos h_d_2 p) dp, hB_def]
      dsimp only [postY, term_d, dhe_d, apply_d, dy_clm, de_clm, compInl, γ_prev, inlE, inrE]
      simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.compL_apply, map_add]
      refine congrArg₂ HAdd.hAdd (ExpWeightedMap.ext fun _ ↦ by simp [zeroConstCLM_apply])
        (congrArg _ (congrArg _ (ExpWeightedMap.ext fun τ ↦ ?_)))
      simp [hdh_e_pt, N_DH, γ_prev, inlE, inrE]
    rw [hB_eq]
    exact (postY.contDiff.comp hdy_cd).add (hev_d2.clm_comp hterm_d_cd)
  · intro η₁ η₂ h₁ h₂ h₁_prev h₁₂ hgap
    let η_mid : ℝ := η₁ + η_d
    have h₁_mid : η₁ ≤ η_mid := by linarith
    have h_mid_2 : η_mid ≤ η₂ := by linarith
    have h_mid_pos : 0 < η_mid := by linarith
    have h_mid_Icc : η_mid ∈ Icc 0 α₀ := ⟨h_mid_pos.le, h_mid_2.trans h₂.2⟩
    have hle_d1 : η_d + η₁ ≤ η_mid := by linarith
    let app_X := expWeightedApplyCLM (U := Ef × Es) (W := Ef × Es) hle_d1
    let app_L := expWeightedApplyCLM (U := Ef) (W := Ef) hle_d1
    let postInl_m := ContinuousLinearMap.compL ℝ (ExpWeightedMap η₁ Ef)
      (ExpWeightedMap η_mid Ef) (ExpWeightedMap η_mid (Ef × Es)) (inlE η_mid)
    let preFst_1 := (ContinuousLinearMap.compL ℝ (ExpWeightedMap η₁ (Ef × Es))
      (ExpWeightedMap η₁ Ef) (ExpWeightedMap η_mid (Ef × Es))).flip (fstE η₁)
    let M_mid (p : Es × ℝ) :=
      app_X (mapExpCLM η_d compInr (N_DH p)) - preFst_1 (postInl_m (app_L (N_FL p)))
    have hM_mid_cd : ContDiff ℝ ((k : ℕ) : WithTop ℕ∞) M_mid :=
      (app_X.contDiff.comp ((mapExpCLM η_d compInr).contDiff.comp hNDH_cd)).sub
        ((preFst_1.comp postInl_m).contDiff.comp (app_L.contDiff.comp hNFL_cd))
    have hev_m2 := hevol_cd h_mid_Icc h₂ h_mid_pos h_mid_2 (by linarith)
    have hA_eq : (fun p ↦ (ExpWeightedMap.castLE h₁₂).comp
          (A_var η₁ h₁ (hη_min.trans_le (hprev_min.trans h₁_prev)) p)) =
        fun p ↦ ((ExpWeightedMap.castLE h_mid_2).comp
          (evolCLM p η_mid h_mid_Icc h_mid_pos)).comp (M_mid p) := by
      funext p
      refine ContinuousLinearMap.ext fun w ↦ ?_
      let h₁_pos := hη_min.trans_le (hprev_min.trans h₁_prev)
      let w₀ := (expWeightedApplyCLM (zero_add η₁).le (dh_x_0 p) -
        ((inlE η₁).comp (expWeightedApplyCLM (zero_add η₁).le (L_0 p))).comp (fstE η₁)) w
      simp only [hA_def, ContinuousLinearMap.comp_apply]
      have hcast_tr : ExpWeightedMap.castLE h₁₂ (evolCLM p η₁ h₁ h₁_pos w₀) =
          ExpWeightedMap.castLE h_mid_2 (ExpWeightedMap.castLE h₁_mid
            (evolCLM p η₁ h₁ h₁_pos w₀)) := rfl
      rw [hcast_tr, hcast_evol h₁ h_mid_Icc h₁_pos h₁_mid p w₀]
      refine congrArg _ (congrArg _ (ExpWeightedMap.ext fun τ ↦ ?_))
      dsimp only [M_mid, app_X, app_L, preFst_1, postInl_m, N_DH, N_FL, w₀,
        inlE, inrE, fstE, compInr, γ_prev]
      simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
        ExpWeightedMap.castLE_apply, ExpWeightedMap.sub_apply, expWeightedApplyCLM_apply,
        mapExpCLM_apply, nemytskiiExpWeighted_apply, hdh_x_pt, hL0_pt, FL_map, hu_prev_eq p τ]
    rw [hA_eq]
    exact hev_m2.clm_comp hM_mid_cd

/-- **$C^{m+1}$ parameter smoothness of coupled slow-fast solutions**: given $C^{m+1}$ fast and slow
vector fields `F_raw` and `G_raw` vanishing outside a ball, a $C^m$ fast linearizer `L_ext`
vanishing outside a ball (`1 ≤ m`), slowly-varying Green's operators up to weight `α₀` with
`η_min * (32 * 8 ^ m) ^ (m + 1) ≤ α₀`, and a Lipschitz solution family `(z_base, u_base)` in
`ExpWeightedMap η_min` parametrized by $C^\infty$ maps `(y_map, e_map)`, the initial fast value
`p ↦ z_base p 0` is `ContDiff ℝ (m + 1)` on `Es × ℝ`. -/
theorem contDiff_modifiedSlowFast_evalZero
    {Ef Es : Type*} [NormedAddCommGroup Ef] [NormedSpace ℝ Ef] [FiniteDimensional ℝ Ef]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es] [FiniteDimensional ℝ Es] {m : ℕ} (hm : 1 ≤ m)
    {W_outer K_base : Set Es} (hW_sub_K : W_outer ⊆ K_base)
    {L_ext : Es → (Ef →L[ℝ] Ef)} (hL_cd : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) L_ext)
    (hL_supp : ∃ R > 0, ∀ y : Es, R ≤ ‖y‖ → L_ext y = 0)
    {F_raw : ℝ × Ef × Es → Ef} (hF_cd : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) F_raw)
    (hF_supp : ∃ R > 0, ∀ q : ℝ × Ef × Es, R ≤ ‖q‖ → F_raw q = 0)
    {M_Fd : ℝ} (hMFd : 0 ≤ M_Fd) (_hFd_bd : ∀ q : ℝ × Ef × Es, ‖fderiv ℝ F_raw q‖ ≤ M_Fd)
    {G_raw : ℝ × Ef × Es → Es} (hG_cd : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) G_raw)
    (hG_supp : ∃ R > 0, ∀ q : ℝ × Ef × Es, R ≤ ‖q‖ → G_raw q = 0)
    {M_Gd : ℝ} (hMGd : 0 ≤ M_Gd) (hGd_bd : ∀ q : ℝ × Ef × Es, ‖fderiv ℝ G_raw q‖ ≤ M_Gd)
    {α₀ M_K c_slow r_star η_min e_max : ℝ}
    (_hα₀ : 0 < α₀) (hMK : 1 ≤ M_K) (hη_min : 0 < η_min) (_he_max : 0 < e_max)
    (hscale_top : η_min * (32 * (8 : ℝ) ^ m) ^ (m + 1) ≤ α₀)
    (hgreen : ∀ {u : ℝ → Es}, Differentiable ℝ u → (∀ τ : ℝ, u τ ∈ K_base) →
      (∀ τ : ℝ, ‖deriv u τ‖ ≤ c_slow) → ∀ η ∈ Icc 0 α₀,
      ∃ G_op : ExpWeightedMap η Ef →L[ℝ] ExpWeightedMap η Ef, ‖G_op‖ ≤ M_K ∧
        (∀ (ξ : ExpWeightedMap η Ef) (τ : ℝ),
          HasDerivAt (G_op ξ) (L_ext (u τ) (G_op ξ τ) + ξ τ) τ) ∧
        (∀ (z ξ : ExpWeightedMap η Ef),
          (∀ τ : ℝ, HasDerivAt z (L_ext (u τ) (z τ) + ξ τ) τ) ↔ z = G_op ξ))
    (hR_zderiv : ∀ e ∈ Icc (-e_max) e_max, ∀ y ∈ W_outer, ∀ z : Ef,
      ‖z‖ ≤ r_star → ‖fderiv ℝ (fun z' ↦ F_raw (e, z', y) - L_ext y z') z‖ ≤ 1 / (8 * M_K))
    (hκ_var_slow : (1 / η_min) * (4 * M_K * (M_Fd + 1)) * e_max * M_Gd ≤ 1 / 4)
    {y_map : Es → Es} (hy_cd : ContDiff ℝ (⊤ : ℕ∞) y_map)
    {e_map : ℝ → ℝ} (he_cd : ContDiff ℝ (⊤ : ℕ∞) e_map) (he_mem : ∀ s, e_map s ∈ Icc (-e_max) e_max)
    {z_base : Es × ℝ → ExpWeightedMap η_min Ef} {u_base : Es × ℝ → ExpWeightedMap η_min Es}
    (hz_bd : ∀ p τ, ‖z_base p τ‖ ≤ r_star)
    (hz_ode : ∀ p τ, HasDerivAt (z_base p) (F_raw (e_map p.2, z_base p τ, u_base p τ)) τ)
    (hu_0 : ∀ p, u_base p 0 = y_map p.1)
    (hu_ode : ∀ p τ, HasDerivAt (u_base p)
      (e_map p.2 • G_raw (e_map p.2, z_base p τ, u_base p τ)) τ)
    (hu_diff : ∀ p, Differentiable ℝ (u_base p)) (hu_vel : ∀ p τ, ‖deriv (u_base p) τ‖ ≤ c_slow)
    (hu_conf : ∀ p τ, u_base p τ ∈ W_outer)
    (hzu_lip : ∃ C_zu ≥ 0, ∀ p₁ p₂ : Es × ℝ,
      ‖z_base p₁ - z_base p₂‖ ≤ C_zu * (‖y_map p₁.1 - y_map p₂.1‖ + |e_map p₁.2 - e_map p₂.2|) ∧
      ‖u_base p₁ - u_base p₂‖ ≤ C_zu * (‖y_map p₁.1 - y_map p₂.1‖ + |e_map p₁.2 - e_map p₂.2|)) :
    ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (fun p : Es × ℝ ↦ z_base p 0) := by
  have hMK_pos : 0 < M_K := zero_lt_one.trans_le hMK
  let cs_wt : ℝ := 4 * M_K * (M_Fd + 1)
  have hcs_ge4 : 4 ≤ cs_wt := by nlinarith
  have hcs_pos : 0 < cs_wt := by linarith
  let scaleX : Ef × Es →L[ℝ] Ef × Es :=
    (ContinuousLinearMap.fst ℝ Ef Es).prod (cs_wt⁻¹ • ContinuousLinearMap.snd ℝ Ef Es)
  let scaleCLM : ℝ × (Ef × Es) →L[ℝ] ℝ × Ef × Es :=
    (ContinuousLinearMap.fst ℝ ℝ (Ef × Es)).prod
      (scaleX.comp (ContinuousLinearMap.snd ℝ ℝ (Ef × Es)))
  let H_comb : ℝ × (Ef × Es) → Ef × Es := fun q ↦
    (F_raw (scaleCLM q), (cs_wt * q.1) • G_raw (scaleCLM q))
  have hH_cd : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) H_comb :=
    (hF_cd.comp scaleCLM.contDiff).prodMk
      ((contDiff_const.mul contDiff_fst).smul (hG_cd.comp scaleCLM.contDiff))
  have hH_supp : ∃ R > 0, ∀ q : ℝ × (Ef × Es), R ≤ ‖q‖ → H_comb q = 0 := by
    obtain ⟨R_F, hRF_pos, hRF0⟩ := hF_supp
    obtain ⟨R_G, _, hRG0⟩ := hG_supp
    let R₀ : ℝ := max R_F R_G
    have hR₀_pos : 0 < R₀ := lt_max_of_lt_left hRF_pos
    refine ⟨cs_wt * R₀ + 1, by positivity, fun q hq ↦ ?_⟩
    have hq_le : ‖q‖ ≤ cs_wt * ‖scaleCLM q‖ := by
      have h2 : ‖q.2‖ ≤ cs_wt * ‖scaleX q.2‖ := by
        change max ‖q.2.1‖ ‖q.2.2‖ ≤ cs_wt * max ‖q.2.1‖ ‖cs_wt⁻¹ • q.2.2‖
        refine max_le ((one_mul ‖q.2.1‖).symm.le.trans
          (mul_le_mul (by linarith) (le_max_left _ _) (norm_nonneg _) hcs_pos.le)) ?_
        have heq : q.2.2 = cs_wt • (cs_wt⁻¹ • q.2.2) := by
          rw [smul_smul, mul_inv_cancel₀ hcs_pos.ne', one_smul]
        calc ‖q.2.2‖ = cs_wt * ‖cs_wt⁻¹ • q.2.2‖ := by
              conv_lhs => rw [heq]
              rw [norm_smul, Real.norm_of_nonneg hcs_pos.le]
          _ ≤ cs_wt * max ‖q.2.1‖ ‖cs_wt⁻¹ • q.2.2‖ :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) hcs_pos.le
      change max ‖q.1‖ ‖q.2‖ ≤ cs_wt * max ‖q.1‖ ‖scaleX q.2‖
      exact max_le ((one_mul ‖q.1‖).symm.le.trans
        (mul_le_mul (by linarith) (le_max_left _ _) (norm_nonneg _) hcs_pos.le))
        (h2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hcs_pos.le))
    have hsc_ge : R₀ ≤ ‖scaleCLM q‖ := by nlinarith
    simp [H_comb, hRF0 _ ((le_max_left R_F R_G).trans hsc_ge),
      hRG0 _ ((le_max_right R_F R_G).trans hsc_ge)]
  have hH_bdd_uc : ∀ l : ℕ, l ≤ m + 1 →
      (∃ M ≥ 0, ∀ q : ℝ × (Ef × Es), ‖iteratedFDeriv ℝ l H_comb q‖ ≤ M) ∧
        UniformContinuous (iteratedFDeriv ℝ l H_comb) :=
    fun l hl ↦ iteratedFDeriv_bdd_and_uniformContinuous_of_eq_zero_outside_ball hH_cd hH_supp hl
  let DH_map : ℝ × (Ef × Es) → ((ℝ × (Ef × Es)) →L[ℝ] Ef × Es) := fderiv ℝ H_comb
  have hDH_cd : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) DH_map :=
    hH_cd.fderiv_right (m := (m : ℕ)) (by exact_mod_cast le_rfl)
  have hDH_bdd_uc : ∀ l : ℕ, l ≤ m →
      (∃ M ≥ 0, ∀ q : ℝ × (Ef × Es), ‖iteratedFDeriv ℝ l DH_map q‖ ≤ M) ∧
        UniformContinuous (iteratedFDeriv ℝ l DH_map) :=
    fun l hl ↦ iteratedFDeriv_bdd_and_uniformContinuous_of_eq_zero_outside_ball
      hDH_cd (supp_fderiv_of_supp hH_supp) hl
  obtain ⟨⟨M_DH0, hMDH0, hDH0_bd⟩, _⟩ := hDH_bdd_uc 0 (Nat.zero_le m)
  obtain ⟨⟨M_L0, _, hL0_bd⟩, _⟩ :=
    iteratedFDeriv_bdd_and_uniformContinuous_of_eq_zero_outside_ball hL_cd hL_supp (Nat.zero_le m)
  have hDH_norm : ∀ q, ‖DH_map q‖ ≤ M_DH0 := fun q ↦ by
    simpa [norm_iteratedFDeriv_zero] using hDH0_bd q
  have hL_norm : ∀ y, ‖L_ext y‖ ≤ M_L0 := fun y ↦ by
    simpa [norm_iteratedFDeriv_zero] using hL0_bd y
  let inlE (η : ℝ) := mapExpCLM η (ContinuousLinearMap.inl ℝ Ef Es)
  let inrE (η : ℝ) := mapExpCLM η (ContinuousLinearMap.inr ℝ Ef Es)
  let fstE (η : ℝ) := mapExpCLM η (ContinuousLinearMap.fst ℝ Ef Es)
  let sndE (η : ℝ) := mapExpCLM η (ContinuousLinearMap.snd ℝ Ef Es)
  let γ_base (p : Es × ℝ) := inlE η_min (z_base p) + inrE η_min (cs_wt • u_base p)
  have hsc_base : ∀ (p : Es × ℝ) (τ : ℝ),
      scaleCLM (e_map p.2, γ_base p τ) = (e_map p.2, z_base p τ, u_base p τ) := fun p τ ↦ by
    have hγ : γ_base p τ = (z_base p τ, cs_wt • u_base p τ) := by simp [γ_base, inlE, inrE]
    rw [hγ]
    change (e_map p.2, z_base p τ, cs_wt⁻¹ • (cs_wt • u_base p τ)) = _
    rw [smul_smul, inv_mul_cancel₀ hcs_pos.ne', one_smul]
  let γ_loc (η : ℝ) (hη : η_min ≤ η) (p : Es × ℝ) := ExpWeightedMap.castLE hη (γ_base p)
  obtain ⟨G_p, hGp_spec⟩ : ∃ G_p : Es × ℝ → ∀ (η : ℝ), η ∈ Icc 0 α₀ →
      (ExpWeightedMap η Ef →L[ℝ] ExpWeightedMap η Ef), ∀ (p : Es × ℝ) (η : ℝ) (hη : η ∈ Icc 0 α₀),
      ‖G_p p η hη‖ ≤ M_K ∧ (∀ (ξ : ExpWeightedMap η Ef) (τ : ℝ),
        HasDerivAt (G_p p η hη ξ) (L_ext (u_base p τ) (G_p p η hη ξ τ) + ξ τ) τ) ∧
      (∀ (z ξ : ExpWeightedMap η Ef),
        (∀ τ : ℝ, HasDerivAt z (L_ext (u_base p τ) (z τ) + ξ τ) τ) ↔ z = G_p p η hη ξ) :=
    ⟨fun p η hη ↦ (hgreen (hu_diff p) (fun τ ↦ hW_sub_K (hu_conf p τ)) (hu_vel p) η hη).choose,
     fun p η hη ↦
       (hgreen (hu_diff p) (fun τ ↦ hW_sub_K (hu_conf p τ)) (hu_vel p) η hη).choose_spec⟩
  obtain ⟨evolCLM, hevol_def⟩ : ∃ evolCLM : Es × ℝ → ∀ (η : ℝ), η ∈ Icc 0 α₀ → 0 < η →
      (ExpWeightedMap η (Ef × Es) →L[ℝ] ExpWeightedMap η (Ef × Es)), ∀ p η hη hη_pos,
      evolCLM p η hη hη_pos = ((inlE η).comp (G_p p η hη)).comp (fstE η) +
        ((inrE η).comp (zeroDuhamelCLM hη_pos)).comp (sndE η) :=
    ⟨fun p η hη hη_pos ↦ ((inlE η).comp (G_p p η hη)).comp (fstE η) +
      ((inrE η).comp (zeroDuhamelCLM hη_pos)).comp (sndE η), fun _ _ _ _ ↦ rfl⟩
  let compInl := (ContinuousLinearMap.compL ℝ ℝ (ℝ × (Ef × Es)) (Ef × Es)).flip
    (ContinuousLinearMap.inl ℝ ℝ (Ef × Es))
  let compInr := (ContinuousLinearMap.compL ℝ (Ef × Es) (ℝ × (Ef × Es)) (Ef × Es)).flip
    (ContinuousLinearMap.inr ℝ ℝ (Ef × Es))
  let dh_e_0 (p : Es × ℝ) : ExpWeightedMap 0 (ℝ →L[ℝ] Ef × Es) :=
    ExpWeightedMap.mkOfBound (fun τ ↦ compInl (DH_map (e_map p.2, γ_base p τ)))
      (compInl.continuous.comp (hDH_cd.continuous.comp
        (continuous_const.prodMk (map_continuous (γ_base p))))) (‖compInl‖ * M_DH0) fun τ ↦ by
        simpa using (compInl.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hDH_norm _) (norm_nonneg _))
  let dh_x_0 (p : Es × ℝ) : ExpWeightedMap 0 ((Ef × Es) →L[ℝ] Ef × Es) :=
    ExpWeightedMap.mkOfBound (fun τ ↦ compInr (DH_map (e_map p.2, γ_base p τ)))
      (compInr.continuous.comp (hDH_cd.continuous.comp
        (continuous_const.prodMk (map_continuous (γ_base p))))) (‖compInr‖ * M_DH0) fun τ ↦ by
        simpa using (compInr.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hDH_norm _) (norm_nonneg _))
  let L_0 (p : Es × ℝ) : ExpWeightedMap 0 (Ef →L[ℝ] Ef) :=
    ExpWeightedMap.mkOfBound (fun τ ↦ L_ext (u_base p τ))
      (hL_cd.continuous.comp (map_continuous (u_base p))) M_L0 fun τ ↦ by simpa using hL_norm _
  have hdh_e_pt : ∀ p τ, dh_e_0 p τ = compInl (DH_map (e_map p.2, γ_base p τ)) := fun _ _ ↦ rfl
  have hdh_x_pt : ∀ p τ, dh_x_0 p τ = compInr (DH_map (e_map p.2, γ_base p τ)) := fun _ _ ↦ rfl
  have hL0_pt : ∀ p τ, L_0 p τ = L_ext (u_base p τ) := fun _ _ ↦ rfl
  let dy_clm (p : Es × ℝ) := cs_wt • (fderiv ℝ y_map p.1).comp (ContinuousLinearMap.fst ℝ Es ℝ)
  let de_clm (p : Es × ℝ) := (zeroConstCLM (Es := ℝ) le_rfl).comp
    ((fderiv ℝ e_map p.2).comp (ContinuousLinearMap.snd ℝ Es ℝ))
  obtain ⟨B_var, hB_def⟩ : ∃ B_var : ∀ (η : ℝ), η ∈ Icc 0 α₀ → 0 < η →
      Es × ℝ → ((Es × ℝ) →L[ℝ] ExpWeightedMap η (Ef × Es)), ∀ η hη hη_pos p,
      B_var η hη hη_pos p = ((inrE η).comp (zeroConstCLM hη_pos.le)).comp (dy_clm p) +
        (evolCLM p η hη hη_pos).comp ((expWeightedApplyCLM (add_zero η).le
          (ExpWeightedMap.castLE hη_pos.le (dh_e_0 p))).comp (de_clm p)) :=
    ⟨fun η hη hη_pos p ↦ ((inrE η).comp (zeroConstCLM hη_pos.le)).comp (dy_clm p) +
      (evolCLM p η hη hη_pos).comp ((expWeightedApplyCLM (add_zero η).le
        (ExpWeightedMap.castLE hη_pos.le (dh_e_0 p))).comp (de_clm p)), fun _ _ _ _ ↦ rfl⟩
  obtain ⟨A_var, hA_def⟩ : ∃ A_var : ∀ (η : ℝ), η ∈ Icc 0 α₀ → 0 < η →
      Es × ℝ → (ExpWeightedMap η (Ef × Es) →L[ℝ] ExpWeightedMap η (Ef × Es)), ∀ η hη hη_pos p,
      A_var η hη hη_pos p = (evolCLM p η hη hη_pos).comp
        (expWeightedApplyCLM (zero_add η).le (dh_x_0 p) -
          ((inlE η).comp (expWeightedApplyCLM (zero_add η).le (L_0 p))).comp (fstE η)) :=
    ⟨fun η hη hη_pos p ↦ (evolCLM p η hη hη_pos).comp
      (expWeightedApplyCLM (zero_add η).le (dh_x_0 p) -
        ((inlE η).comp (expWeightedApplyCLM (zero_add η).le (L_0 p))).comp (fstE η)),
      fun _ _ _ _ ↦ rfl⟩
  have hcast_evol : ∀ {η₁ η₂ : ℝ} (h₁ : η₁ ∈ Icc 0 α₀) (h₂ : η₂ ∈ Icc 0 α₀)
      (h₁_pos : 0 < η₁) (h₁₂ : η₁ ≤ η₂) (p : Es × ℝ) (ξ : ExpWeightedMap η₁ (Ef × Es)),
      ExpWeightedMap.castLE h₁₂ (evolCLM p η₁ h₁ h₁_pos ξ) =
        evolCLM p η₂ h₂ (h₁_pos.trans_le h₁₂) (ExpWeightedMap.castLE h₁₂ ξ) := by
    intro η₁ η₂ h₁ h₂ h₁_pos h₁₂ p ξ
    have hcast_fst : fstE η₂ (ExpWeightedMap.castLE h₁₂ ξ) =
        ExpWeightedMap.castLE h₁₂ (fstE η₁ ξ) := rfl
    have hg := castLE_eq_of_hasDerivAt_expWeighted h₁₂
      (hGp_spec p η₁ h₁).2.1 (hGp_spec p η₂ h₂).2.2 (fstE η₁ ξ)
    have hd := castLE_zeroDuhamelCLM h₁_pos h₁₂ (sndE η₁ ξ)
    refine ExpWeightedMap.ext fun τ ↦ ?_
    have hg_τ := congrArg (fun w : ExpWeightedMap η₂ Ef ↦ w τ) hg
    have hd_τ := congrArg (fun w : ExpWeightedMap η₂ Es ↦ w τ) hd
    simp only [hevol_def, hcast_fst, FunLike.coe_add, Pi.add_apply,
      ContinuousLinearMap.comp_apply, ExpWeightedMap.castLE_apply,
      ExpWeightedMap.add_apply, inlE, inrE, sndE, mapExpCLM_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
      Prod.mk_add_mk, add_zero, zero_add] at hg_τ hd_τ ⊢
    exact Prod.ext hg_τ hd_τ
  have hB_comm : ∀ {η₁ η₂ : ℝ} (h₁ : η₁ ∈ Icc 0 α₀) (h₂ : η₂ ∈ Icc 0 α₀)
      (h₁_pos : 0 < η₁) (h₁₂ : η₁ ≤ η₂) (p : Es × ℝ),
      (ExpWeightedMap.castLE h₁₂).comp (B_var η₁ h₁ h₁_pos p) =
        B_var η₂ h₂ (h₁_pos.trans_le h₁₂) p := by
    intro η₁ η₂ h₁ h₂ h₁_pos h₁₂ p
    refine ContinuousLinearMap.ext fun dp ↦ ?_
    simp only [hB_def, FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply, map_add]
    rw [hcast_evol h₁ h₂ h₁_pos h₁₂ p]
    exact congrArg₂ HAdd.hAdd (ExpWeightedMap.ext fun _ ↦ by simp [inrE, zeroConstCLM_apply])
      (congrArg _ (ExpWeightedMap.ext fun _ ↦ rfl))
  have hA_comm : ∀ {η₁ η₂ : ℝ} (h₁ : η₁ ∈ Icc 0 α₀) (h₂ : η₂ ∈ Icc 0 α₀)
      (h₁_pos : 0 < η₁) (h₁₂ : η₁ ≤ η₂) (p : Es × ℝ),
      (ExpWeightedMap.castLE h₁₂).comp (A_var η₁ h₁ h₁_pos p) =
        (A_var η₂ h₂ (h₁_pos.trans_le h₁₂) p).comp (ExpWeightedMap.castLE h₁₂) := by
    intro η₁ η₂ h₁ h₂ h₁_pos h₁₂ p
    refine ContinuousLinearMap.ext fun w ↦ ?_
    simp only [hA_def, ContinuousLinearMap.comp_apply]
    rw [hcast_evol h₁ h₂ h₁_pos h₁₂ p]
    rfl
  have hA_norm : ∀ (η : ℝ) (hη : η ∈ Icc 0 α₀) (hη_min_le : η_min ≤ η) (p : Es × ℝ),
      ‖A_var η hη (hη_min.trans_le hη_min_le) p‖ ≤ 1 / 2 := by
    intro η hη hη_min_le p
    have hη_pos : 0 < η := hη_min.trans_le hη_min_le
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w ↦ ?_
    set inner : ExpWeightedMap η (Ef × Es) :=
      (expWeightedApplyCLM (zero_add η).le (dh_x_0 p) -
        ((inlE η).comp (expWeightedApplyCLM (zero_add η).le (L_0 p))).comp (fstE η)) w
    have hpt_bd : ∀ τ : ℝ,
        ‖fstE η inner τ‖ ≤ (3 / (8 * M_K)) * ‖w τ‖ ∧
          ‖sndE η inner τ‖ ≤ (cs_wt * e_max * M_Gd) * ‖w τ‖ := fun τ ↦ by
      have hγ_τ : γ_base p τ = (z_base p τ, cs_wt • u_base p τ) := by simp [γ_base, inlE, inrE]
      have hboth := norm_rescaledVarPointwise_le hMK hMFd hMGd _he_max.le
        (abs_le.2 (he_mem p.2)) (hF_cd.differentiable (by positivity))
        (hG_cd.differentiable (by positivity)) (_hFd_bd _) (hGd_bd _)
        (hR_zderiv (e_map p.2) (he_mem p.2) (u_base p τ) (hu_conf p τ)
          (z_base p τ) (hz_bd p τ)) (w τ)
      have hf_eq : fstE η inner τ =
          (fderiv ℝ H_comb (e_map p.2, z_base p τ, cs_wt • u_base p τ) (0, w τ)).1 -
            L_ext (u_base p τ) (w τ).1 := by
        simp [inner, fstE, inlE, hdh_x_pt, hL0_pt, compInr, DH_map, hγ_τ]
      have hs_eq : sndE η inner τ =
          (fderiv ℝ H_comb (e_map p.2, z_base p τ, cs_wt • u_base p τ) (0, w τ)).2 := by
        simp [inner, sndE, inlE, hdh_x_pt, compInr, DH_map, hγ_τ]
      rw [hf_eq, hs_eq]
      exact hboth
    have hfst_bd : ‖fstE η inner‖ ≤ (3 / (8 * M_K)) * ‖w‖ :=
      ExpWeightedMap.norm_le.2 fun τ ↦
        ((mul_le_mul_of_nonneg_left (hpt_bd τ).1 (Real.exp_nonneg _)).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_left (w.exp_neg_mul_norm_apply_le τ) (by positivity))
    have hsnd_bd : ‖sndE η inner‖ ≤ (cs_wt * e_max * M_Gd) * ‖w‖ :=
      ExpWeightedMap.norm_le.2 fun τ ↦
        ((mul_le_mul_of_nonneg_left (hpt_bd τ).2 (Real.exp_nonneg _)).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_left (w.exp_neg_mul_norm_apply_le τ)
            (mul_nonneg (mul_nonneg hcs_pos.le _he_max.le) hMGd))
    have hg1_norm : ‖G_p p η hη (fstE η inner)‖ ≤ (1 / 2) * ‖w‖ := by
      have h1 := ((G_p p η hη).le_opNorm _).trans
        (mul_le_mul (hGp_spec p η hη).1 hfst_bd (norm_nonneg _) hMK_pos.le)
      have h2 : M_K * ((3 / (8 * M_K)) * ‖w‖) = (3 / 8) * ‖w‖ := by field_simp [hMK_pos.ne']
      linarith [norm_nonneg w]
    have hg2_norm : ‖zeroDuhamelCLM hη_pos (sndE η inner)‖ ≤ (1 / 2) * ‖w‖ := by
      have hinv : 1 / η ≤ 1 / η_min := one_div_le_one_div_of_le hη_min hη_min_le
      have h1 := (norm_zeroDuhamelCLM_apply_le hη_pos _).trans
        (mul_le_mul hinv hsnd_bd (norm_nonneg _) (by positivity))
      have h3 : (1 / η_min) * (cs_wt * e_max * M_Gd) ≤ 1 / 4 := by
        dsimp only [cs_wt]
        linarith
      have h2 : (1 / η_min) * ((cs_wt * e_max * M_Gd) * ‖w‖) ≤ (1 / 4) * ‖w‖ :=
        (by ring : (1 / η_min) * ((cs_wt * e_max * M_Gd) * ‖w‖) =
          ((1 / η_min) * (cs_wt * e_max * M_Gd)) * ‖w‖).le.trans
          (mul_le_mul_of_nonneg_right h3 (norm_nonneg w))
      linarith [norm_nonneg w]
    refine ExpWeightedMap.norm_le.2 fun τ ↦ ?_
    have hAw : A_var η hη hη_pos p w τ =
        (G_p p η hη (fstE η inner) τ, zeroDuhamelCLM hη_pos (sndE η inner) τ) := by
      simp [hA_def, hevol_def, inner, inlE, inrE]
    rw [hAw, Prod.norm_def, mul_max_of_nonneg _ _ (Real.exp_nonneg _)]
    exact max_le
      (((G_p p η hη (fstE η inner)).exp_neg_mul_norm_apply_le τ).trans hg1_norm)
      (((zeroDuhamelCLM hη_pos (sndE η inner)).exp_neg_mul_norm_apply_le τ).trans hg2_norm)
  have hW_contr : ∀ (η : ℝ) (hη : η ∈ Icc 0 α₀) (hη_min_le : η_min ≤ η) (p : Es × ℝ),
      ContractingWith (Real.toNNReal (1 / 2)) (fun W : (Es × ℝ) →L[ℝ] ExpWeightedMap η (Ef × Es) ↦
        B_var η hη (hη_min.trans_le hη_min_le) p +
          (A_var η hη (hη_min.trans_le hη_min_le) p).comp W) :=
    fun η hη hη_min_le p ↦ contractingWith_of_norm_sub_le_sfs (by norm_num) (by norm_num)
      fun W₁ W₂ ↦ by
        let hη_pos := hη_min.trans_le hη_min_le
        have hsub : (B_var η hη hη_pos p + (A_var η hη hη_pos p).comp W₁) -
            (B_var η hη hη_pos p + (A_var η hη hη_pos p).comp W₂) =
            (A_var η hη hη_pos p).comp (W₁ - W₂) := ContinuousLinearMap.ext fun dp ↦ by
          simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_sub, Pi.sub_apply,
            ContinuousLinearMap.comp_apply, map_sub]
          abel
        rw [hsub]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (hA_norm η hη hη_min_le p) (norm_nonneg _))
  obtain ⟨W_var, hW_fix, hW_uniq⟩ : ∃ W_var : ∀ (η : ℝ), η ∈ Icc 0 α₀ → η_min ≤ η →
      Es × ℝ → ((Es × ℝ) →L[ℝ] ExpWeightedMap η (Ef × Es)),
      (∀ (η : ℝ) (hη : η ∈ Icc 0 α₀) (hη_min_le : η_min ≤ η) (p : Es × ℝ),
        B_var η hη (hη_min.trans_le hη_min_le) p +
          (A_var η hη (hη_min.trans_le hη_min_le) p).comp (W_var η hη hη_min_le p) =
          W_var η hη hη_min_le p) ∧
      (∀ (η : ℝ) (hη : η ∈ Icc 0 α₀) (hη_min_le : η_min ≤ η) (p : Es × ℝ)
        (W' : (Es × ℝ) →L[ℝ] ExpWeightedMap η (Ef × Es)),
        B_var η hη (hη_min.trans_le hη_min_le) p +
          (A_var η hη (hη_min.trans_le hη_min_le) p).comp W' = W' → W' = W_var η hη hη_min_le p) :=
    ⟨fun η hη hη_min_le p ↦ (hW_contr η hη hη_min_le p).fixedPoint _,
     fun η hη hη_min_le p ↦ (hW_contr η hη hη_min_le p).fixedPoint_isFixedPt,
     fun η hη hη_min_le p _ hfix ↦ (hW_contr η hη hη_min_le p).fixedPoint_unique hfix⟩
  have hrem_y_o : ∀ p₀ : Es × ℝ,
      (fun dp : Es × ℝ ↦ y_map (p₀ + dp).1 - y_map p₀.1 - fderiv ℝ y_map p₀.1 dp.1)
        =o[𝓝 0] (fun dp ↦ dp) := fun p₀ ↦ hasFDerivAt_iff_isLittleO_nhds_zero.1
    (((hy_cd.of_le (WithTop.coe_le_coe.2 le_top) : ContDiff ℝ 1 y_map).differentiable
      one_ne_zero p₀.1).hasFDerivAt.comp p₀ (ContinuousLinearMap.fst ℝ Es ℝ).hasFDerivAt)
  have hrem_e_o : ∀ p₀ : Es × ℝ,
      (fun dp : Es × ℝ ↦ e_map (p₀ + dp).2 - e_map p₀.2 - fderiv ℝ e_map p₀.2 dp.2)
        =o[𝓝 0] (fun dp ↦ dp) := fun p₀ ↦ hasFDerivAt_iff_isLittleO_nhds_zero.1
    (((he_cd.of_le (WithTop.coe_le_coe.2 le_top) : ContDiff ℝ 1 e_map).differentiable
      one_ne_zero p₀.2).hasFDerivAt.comp p₀ (ContinuousLinearMap.snd ℝ Es ℝ).hasFDerivAt)
  have hγ_O : ∀ p₀ : Es × ℝ,
      (fun dp : Es × ℝ ↦ (e_map (p₀ + dp).2 - e_map p₀.2, γ_base (p₀ + dp) - γ_base p₀))
        =O[𝓝 0] (fun dp ↦ dp) := fun p₀ ↦ by
    obtain ⟨C_zu, hCzu_nn, hzu_bd⟩ := hzu_lip
    let Ly := (fderiv ℝ y_map p₀.1).comp (ContinuousLinearMap.fst ℝ Es ℝ)
    let Le := (fderiv ℝ e_map p₀.2).comp (ContinuousLinearMap.snd ℝ Es ℝ)
    have hy_O : (fun dp : Es × ℝ ↦ y_map (p₀ + dp).1 - y_map p₀.1) =O[𝓝 0] (fun dp ↦ dp) :=
      ((hrem_y_o p₀).isBigO.add (Ly.isBigO_id (𝓝 0))).congr_left fun _ ↦ sub_add_cancel _ _
    have he_O : (fun dp : Es × ℝ ↦ e_map (p₀ + dp).2 - e_map p₀.2) =O[𝓝 0] (fun dp ↦ dp) :=
      ((hrem_e_o p₀).isBigO.add (Le.isBigO_id (𝓝 0))).congr_left fun _ ↦ sub_add_cancel _ _
    refine he_O.prod_left (Asymptotics.IsBigO.trans (g := fun dp : Es × ℝ ↦
        ‖y_map (p₀ + dp).1 - y_map p₀.1‖ + |e_map (p₀ + dp).2 - e_map p₀.2|) ?_
      (hy_O.norm_left.add he_O.norm_left))
    refine Asymptotics.isBigO_of_le' (c := (1 + cs_wt) * C_zu) (𝓝 0) fun dp ↦ ?_
    have hsum_nn : 0 ≤ ‖y_map (p₀ + dp).1 - y_map p₀.1‖ + |e_map (p₀ + dp).2 - e_map p₀.2| := by
      positivity
    rw [Real.norm_of_nonneg hsum_nn]
    refine ExpWeightedMap.norm_le.2 fun τ ↦ ?_
    have hγ_sub : (γ_base (p₀ + dp) - γ_base p₀) τ =
        ((z_base (p₀ + dp) - z_base p₀) τ, (cs_wt • (u_base (p₀ + dp) - u_base p₀)) τ) := by
      simp [γ_base, inlE, inrE, smul_sub]
    rw [hγ_sub, Prod.norm_def, mul_max_of_nonneg _ _ (Real.exp_nonneg _)]
    have hz_τ := ((z_base (p₀ + dp) - z_base p₀).exp_neg_mul_norm_apply_le τ).trans
      (hzu_bd (p₀ + dp) p₀).1
    have hu_τ : Real.exp (-η_min * |τ|) * ‖(cs_wt • (u_base (p₀ + dp) - u_base p₀)) τ‖ ≤
        (cs_wt * C_zu) * (‖y_map (p₀ + dp).1 - y_map p₀.1‖ + |e_map (p₀ + dp).2 - e_map p₀.2|) := by
      have h1 : Real.exp (-η_min * |τ|) * ‖(cs_wt • (u_base (p₀ + dp) - u_base p₀)) τ‖ =
          cs_wt * (Real.exp (-η_min * |τ|) * ‖(u_base (p₀ + dp) - u_base p₀) τ‖) := by
        rw [ExpWeightedMap.smul_apply, norm_smul, Real.norm_of_nonneg hcs_pos.le]
        ring
      rw [h1]
      exact (mul_le_mul_of_nonneg_left
        (((u_base (p₀ + dp) - u_base p₀).exp_neg_mul_norm_apply_le τ).trans
          (hzu_bd (p₀ + dp) p₀).2) hcs_pos.le).trans_eq (by ring)
    exact max_le (hz_τ.trans (mul_le_mul_of_nonneg_right (by nlinarith) hsum_nn))
      (hu_τ.trans (mul_le_mul_of_nonneg_right (by linarith) hsum_nn))
  have hγ_base_cont : Continuous γ_base := continuous_iff_continuousAt.2 fun p₀ ↦ by
    have h0 : Tendsto (fun dp : Es × ℝ ↦
        (e_map (p₀ + dp).2 - e_map p₀.2, γ_base (p₀ + dp) - γ_base p₀)) (𝓝 0) (𝓝 0) := by
      simpa using (hγ_O p₀).trans_tendsto tendsto_id
    have hc : Tendsto (fun p : Es × ℝ ↦ p - p₀) (𝓝 p₀) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 p₀)).sub_const p₀
    have hsub_p : Tendsto (fun p : Es × ℝ ↦ γ_base p - γ_base p₀) (𝓝 p₀) (𝓝 0) :=
      ((continuous_snd.continuousAt.tendsto.comp h0).comp hc).congr fun p ↦ by
        simp [Function.comp_apply]
    exact show Tendsto γ_base (𝓝 p₀) (𝓝 (γ_base p₀)) by simpa using hsub_p.add_const (γ_base p₀)
  have hγ_fderiv : ∀ (η : ℝ) (hη : η ∈ Icc 0 α₀) (h2η : 2 * η_min ≤ η) (p₀ : Es × ℝ),
      HasFDerivAt (γ_loc η (by linarith)) (W_var η hη (by linarith) p₀) p₀ := by
    intro η hη h2η p₀
    have hη_min_le : η_min ≤ η := by linarith
    have hη_lt : η_min < η := by linarith
    have hη_pos : 0 < η := hη_min.trans_le hη_min_le
    let hM0_H := hH_bdd_uc 0 (Nat.zero_le (m + 1))
    let hgrowth_H : ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ q, ‖H_comb q‖ ≤ C₀ + C₁ * ‖q‖ :=
      ⟨hM0_H.1.choose, 0, hM0_H.1.choose_spec.1, le_rfl, fun q ↦ by
        simpa [norm_iteratedFDeriv_zero] using hM0_H.1.choose_spec.2 q⟩
    have hH_c1 : ContDiff ℝ 1 H_comb := hH_cd.of_le (by exact_mod_cast Nat.le_add_left 1 m)
    have hHx_bd : ∀ (e : ℝ) (x : Ef × Es),
        ‖fderiv ℝ (fun x' ↦ H_comb (e, x')) x‖ ≤ M_DH0 * ‖ContinuousLinearMap.inr ℝ ℝ (Ef × Es)‖ :=
      fun e x ↦ by
        have hd : HasFDerivAt (fun x' ↦ H_comb (e, x'))
            ((DH_map (e, x)).comp (ContinuousLinearMap.inr ℝ ℝ (Ef × Es))) x :=
          (hH_c1.differentiable one_ne_zero (e, x)).hasFDerivAt.comp x
            (hasFDerivAt_prodMk_right e x)
        rw [hd.fderiv]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (hDH_norm _) (norm_nonneg _))
    obtain ⟨D_NH, hDNH_has, hDNH_pt, _⟩ := hasFDerivAt_expWeightedSuperposition hH_c1
      (hH_bdd_uc 1 (by omega)) hgrowth_H (by positivity) hHx_bd hη_min.le hη_lt
      (e_map p₀.2, γ_base p₀)
    let dq_fn (dp : Es × ℝ) := (e_map (p₀ + dp).2 - e_map p₀.2, γ_base (p₀ + dp) - γ_base p₀)
    have hdq_O : dq_fn =O[𝓝 0] (fun dp : Es × ℝ ↦ dp) := hγ_O p₀
    have hdq_tendsto : Tendsto dq_fn (𝓝 0) (𝓝 0) := by simpa using hdq_O.trans_tendsto tendsto_id
    have hrem_NH_o : (fun dp : Es × ℝ ↦
        nemytskiiExpWeighted H_comb hH_c1.continuous hgrowth_H hη_min.le hη_lt.le
          (e_map (p₀ + dp).2, γ_base (p₀ + dp)) -
        nemytskiiExpWeighted H_comb hH_c1.continuous hgrowth_H hη_min.le hη_lt.le
          (e_map p₀.2, γ_base p₀) - D_NH (dq_fn dp)) =o[𝓝 0] (fun dp ↦ dp) := by
      have ho := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hDNH_has).comp_tendsto hdq_tendsto
      refine (ho.trans_isBigO hdq_O).congr' (Filter.Eventually.of_forall fun dp ↦ ?_)
        EventuallyEq.rfl
      have harg : (e_map p₀.2, γ_base p₀) + dq_fn dp = (e_map (p₀ + dp).2, γ_base (p₀ + dp)) :=
        Prod.ext (add_sub_cancel _ _) (add_sub_cancel _ _)
      dsimp only [Function.comp_apply]
      rw [harg]
    let inl_R := ContinuousLinearMap.inl ℝ ℝ (ExpWeightedMap η_min (Ef × Es))
    let err_tot (dp : Es × ℝ) : ExpWeightedMap η (Ef × Es) :=
      inrE η (zeroConstCLM hη_pos.le
        (cs_wt • (y_map (p₀ + dp).1 - y_map p₀.1 - fderiv ℝ y_map p₀.1 dp.1))) +
        evolCLM p₀ η hη hη_pos
          ((nemytskiiExpWeighted H_comb hH_c1.continuous hgrowth_H hη_min.le hη_lt.le
              (e_map (p₀ + dp).2, γ_base (p₀ + dp)) -
            nemytskiiExpWeighted H_comb hH_c1.continuous hgrowth_H hη_min.le hη_lt.le
              (e_map p₀.2, γ_base p₀) - D_NH (dq_fn dp)) +
            D_NH (inl_R (e_map (p₀ + dp).2 - e_map p₀.2 - fderiv ℝ e_map p₀.2 dp.2)))
    have herr_o : err_tot =o[𝓝 0] (fun dp : Es × ℝ ↦ dp) := by
      let L_y := ((inrE η).comp (zeroConstCLM hη_pos.le)).comp (cs_wt • ContinuousLinearMap.id ℝ Es)
      have h1 := (L_y.isBigO_comp _ (𝓝 0)).trans_isLittleO (hrem_y_o p₀)
      have h2 := ((D_NH.comp inl_R).isBigO_comp _ (𝓝 0)).trans_isLittleO (hrem_e_o p₀)
      exact h1.add (((evolCLM p₀ η hη hη_pos).isBigO_comp _ (𝓝 0)).trans_isLittleO
        (hrem_NH_o.add h2))
    have hΔ_eq : ∀ dp : Es × ℝ,
        (γ_loc η hη_min_le (p₀ + dp) - γ_loc η hη_min_le p₀ - W_var η hη hη_min_le p₀ dp) -
          A_var η hη hη_pos p₀
            (γ_loc η hη_min_le (p₀ + dp) - γ_loc η hη_min_le p₀ - W_var η hη hη_min_le p₀ dp) =
          err_tot dp := by
      intro dp
      let N_p := nemytskiiExpWeighted H_comb hH_c1.continuous hgrowth_H hη_min.le hη_lt.le
        (e_map (p₀ + dp).2, γ_base (p₀ + dp))
      let N_0 := nemytskiiExpWeighted H_comb hH_c1.continuous hgrowth_H hη_min.le hη_lt.le
        (e_map p₀.2, γ_base p₀)
      let Δγ := γ_loc η hη_min_le (p₀ + dp) - γ_loc η hη_min_le p₀
      have hfst_Δγ : (fstE η Δγ : ℝ → Ef) = fun τ ↦ z_base (p₀ + dp) τ - z_base p₀ τ :=
        funext fun τ ↦ by simp [Δγ, γ_loc, γ_base, fstE, inlE, inrE]
      have hsnd_Δγ : (sndE η Δγ : ℝ → Es) =
          fun τ ↦ cs_wt • u_base (p₀ + dp) τ - cs_wt • u_base p₀ τ :=
        funext fun τ ↦ by simp [Δγ, γ_loc, γ_base, sndE, inlE, inrE]
      have hΔz_eq : fstE η Δγ = G_p p₀ η hη
          (fstE η (N_p - N_0) - expWeightedApplyCLM (zero_add η).le (L_0 p₀) (fstE η Δγ)) :=
        (hGp_spec p₀ η hη).2.2 _ _ |>.mp fun τ ↦ by
          have hd_z : HasDerivAt (fstE η Δγ)
              (F_raw (e_map (p₀ + dp).2, z_base (p₀ + dp) τ, u_base (p₀ + dp) τ) -
                F_raw (e_map p₀.2, z_base p₀ τ, u_base p₀ τ)) τ := by
            rw [hfst_Δγ]
            exact (hz_ode (p₀ + dp) τ).sub (hz_ode p₀ τ)
          refine hd_z.congr_deriv ?_
          dsimp only [N_p, N_0, L_0, fstE, H_comb]
          simp only [ExpWeightedMap.sub_apply, expWeightedApplyCLM_apply,
            ExpWeightedMap.mkOfBound_apply, mapExpCLM_apply, nemytskiiExpWeighted_apply,
            ContinuousLinearMap.coe_fst', Prod.fst_sub, hsc_base (p₀ + dp) τ, hsc_base p₀ τ]
          abel
      have hΔu_eq : sndE η Δγ = zeroConstCLM hη_pos.le (cs_wt • (y_map (p₀ + dp).1 - y_map p₀.1)) +
          zeroDuhamelCLM hη_pos (sndE η (N_p - N_0)) :=
        (eq_zeroConst_add_zeroDuhamel_iff hη_pos (sndE η (N_p - N_0)) (sndE η Δγ) _).mp
          ⟨by rw [congrFun hsnd_Δγ 0, hu_0 (p₀ + dp), hu_0 p₀, smul_sub], fun τ ↦ by
            have hd_u : HasDerivAt (sndE η Δγ) (cs_wt • (e_map (p₀ + dp).2 •
                G_raw (e_map (p₀ + dp).2, z_base (p₀ + dp) τ, u_base (p₀ + dp) τ)) -
              cs_wt • (e_map p₀.2 • G_raw (e_map p₀.2, z_base p₀ τ, u_base p₀ τ))) τ := by
              rw [hsnd_Δγ]
              exact ((hu_ode (p₀ + dp) τ).const_smul cs_wt).sub ((hu_ode p₀ τ).const_smul cs_wt)
            refine hd_u.congr_deriv ?_
            dsimp only [N_p, N_0, sndE, H_comb]
            simp only [mapExpCLM_apply, ExpWeightedMap.sub_apply, nemytskiiExpWeighted_apply,
              ContinuousLinearMap.coe_snd', Prod.snd_sub, hsc_base (p₀ + dp) τ, hsc_base p₀ τ,
              smul_smul]⟩
      have hΔγ_id : Δγ =
          inrE η (zeroConstCLM hη_pos.le (cs_wt • (y_map (p₀ + dp).1 - y_map p₀.1))) +
          evolCLM p₀ η hη hη_pos ((N_p - N_0) -
            ((inlE η).comp (expWeightedApplyCLM (zero_add η).le (L_0 p₀))) (fstE η Δγ)) := by
        refine ExpWeightedMap.ext fun τ ↦ ?_
        have hz_τ := congrArg (fun w : ExpWeightedMap η Ef ↦ w τ) hΔz_eq
        have hu_τ := congrArg (fun w : ExpWeightedMap η Es ↦ w τ) hΔu_eq
        have hf_eq : fstE η ((N_p - N_0) -
            inlE η (expWeightedApplyCLM (zero_add η).le (L_0 p₀) (fstE η Δγ))) =
            fstE η (N_p - N_0) - expWeightedApplyCLM (zero_add η).le (L_0 p₀) (fstE η Δγ) :=
          ExpWeightedMap.ext fun _ ↦ rfl
        have hs_eq : sndE η ((N_p - N_0) -
            inlE η (expWeightedApplyCLM (zero_add η).le (L_0 p₀) (fstE η Δγ))) =
            sndE η (N_p - N_0) := ExpWeightedMap.ext fun _ ↦ by simp [sndE, inlE]
        simp only [hevol_def, FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply]
        rw [hf_eq, hs_eq, show Δγ τ = (fstE η Δγ τ, sndE η Δγ τ) from rfl, hz_τ, hu_τ]
        simp [inlE, inrE]
      have hDNH_decomp : D_NH (dq_fn dp) =
          expWeightedApplyCLM (add_zero η).le
            (ExpWeightedMap.castLE hη_pos.le (dh_e_0 p₀)) (de_clm p₀ dp) +
          D_NH (inl_R (e_map (p₀ + dp).2 - e_map p₀.2 - fderiv ℝ e_map p₀.2 dp.2)) +
          expWeightedApplyCLM (zero_add η).le (dh_x_0 p₀) Δγ := by
        refine ExpWeightedMap.ext fun τ ↦ ?_
        rw [ExpWeightedMap.add_apply, ExpWeightedMap.add_apply, hDNH_pt (dq_fn dp) τ,
          hDNH_pt (inl_R (e_map (p₀ + dp).2 - e_map p₀.2 - fderiv ℝ e_map p₀.2 dp.2)) τ,
          expWeightedApplyCLM_apply, ExpWeightedMap.castLE_apply, hdh_e_pt,
          expWeightedApplyCLM_apply, hdh_x_pt]
        dsimp only [de_clm, compInl, compInr, inl_R, dq_fn, DH_map, Δγ, γ_loc]
        simp only [ExpWeightedMap.castLE_apply, ExpWeightedMap.sub_apply, zeroConstCLM_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
          ContinuousLinearMap.compL_apply, ContinuousLinearMap.inl_apply,
          ContinuousLinearMap.inr_apply, ContinuousLinearMap.coe_snd']
        rw [← map_add, ← map_add]
        congr 1
        simp only [Prod.mk_add_mk, ExpWeightedMap.zero_apply]
        exact Prod.ext (by abel_nf) (by abel_nf)
      have hW_dp := (DFunLike.congr_fun (hW_fix η hη hη_min_le p₀) dp).symm
      simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply] at hW_dp
      have hy_split : inrE η (zeroConstCLM hη_pos.le (cs_wt • (y_map (p₀ + dp).1 - y_map p₀.1))) =
          ((inrE η).comp (zeroConstCLM hη_pos.le)).comp (dy_clm p₀) dp + inrE η (zeroConstCLM
            hη_pos.le (cs_wt • (y_map (p₀ + dp).1 - y_map p₀.1 - fderiv ℝ y_map p₀.1 dp.1))) := by
        have h1 : cs_wt • (y_map (p₀ + dp).1 - y_map p₀.1) = dy_clm p₀ dp +
            cs_wt • (y_map (p₀ + dp).1 - y_map p₀.1 - fderiv ℝ y_map p₀.1 dp.1) := by
          dsimp only [dy_clm]
          simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.coe_fst', ← smul_add]
          exact congrArg (cs_wt • ·) (by abel)
        rw [h1, map_add, map_add]
        rfl
      have hΔγ_B_A : Δγ = B_var η hη hη_pos p₀ dp + A_var η hη hη_pos p₀ Δγ + err_tot dp := by
        conv_lhs => rw [hΔγ_id]
        rw [hy_split, hB_def, hA_def]
        dsimp only [err_tot, N_p, N_0]
        rw [hDNH_decomp]
        generalize evolCLM p₀ η hη hη_pos = E₀
        simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
          FunLike.coe_sub, Pi.sub_apply, E₀.map_add, E₀.map_sub]
        abel
      change (Δγ - W_var η hη hη_min_le p₀ dp) -
          A_var η hη hη_pos p₀ (Δγ - W_var η hη hη_min_le p₀ dp) = err_tot dp
      generalize hA₀ : A_var η hη hη_pos p₀ = A₀
      rw [hA₀] at hΔγ_B_A hW_dp
      have hdiff : Δγ - W_var η hη hη_min_le p₀ dp =
          (A₀ Δγ - A₀ (W_var η hη hη_min_le p₀ dp)) + err_tot dp := by
        calc Δγ - W_var η hη hη_min_le p₀ dp
            = (B_var η hη hη_pos p₀ dp + A₀ Δγ + err_tot dp) -
                (B_var η hη hη_pos p₀ dp + A₀ (W_var η hη hη_min_le p₀ dp)) :=
              congrArg₂ Sub.sub hΔγ_B_A hW_dp
          _ = (A₀ Δγ - A₀ (W_var η hη hη_min_le p₀ dp)) + err_tot dp := by abel
      rw [A₀.map_sub, hdiff, add_sub_cancel_left]
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_
    filter_upwards [Asymptotics.isLittleO_iff.1 herr_o (half_pos hε)] with dp hdp
    let v := γ_loc η hη_min_le (p₀ + dp) - γ_loc η hη_min_le p₀ - W_var η hη hη_min_le p₀ dp
    have htri : ‖v‖ ≤ ‖v - A_var η hη hη_pos p₀ v‖ + ‖A_var η hη hη_pos p₀ v‖ := by
      simpa only [sub_add_cancel] using norm_add_le (v - A_var η hη hη_pos p₀ v)
        (A_var η hη hη_pos p₀ v)
    have hAv := ((A_var η hη hη_pos p₀).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hA_norm η hη hη_min_le p₀) (norm_nonneg v))
    linarith [congrArg norm (hΔ_eq dp)]
  obtain ⟨η_top, htop_min, htop_cd⟩ := contDiff_stage_of_varSmooth hη_min hscale_top
    hγ_base_cont hB_comm hA_comm hA_norm hW_fix hW_uniq hγ_fderiv
    (fun hk _ hprev_min hγ_prev ↦ contDiff_var_step hm hk hL_cd hL_supp hDH_cd hDH_bdd_uc
      hMDH0 hDH_norm hMK_pos.le hcs_pos hη_min hprev_min hy_cd he_cd hγ_prev hGp_spec
      hevol_def hcast_evol hdh_e_pt hdh_x_pt hL0_pt hB_def hB_comm hA_def)
  let evalFst : ExpWeightedMap η_top (Ef × Es) →L[ℝ] Ef :=
    (ExpWeightedMap.evalZeroCLM η_top Ef).comp (fstE η_top)
  have hfun_z0 : (fun p : Es × ℝ ↦ z_base p 0) =
      fun p ↦ evalFst (ExpWeightedMap.castLE htop_min (γ_base p)) :=
    funext fun p ↦ by simp [evalFst, γ_base, fstE, inlE, inrE]
  rw [hfun_z0]
  exact evalFst.contDiff.comp htop_cd

end ModifiedSystemSmoothness

/-! ### Part 3: Positive and sharpness `[Nontrivial]` witnesses -/

section SlowFlowWitnesses

/-- **Positive `[Nontrivial]` $C^{m+1}$ slow-fast fiber smoothness witness**: on a nontrivial
finite-dimensional space `Ef` and finite-dimensional `Es`, for every `1 ≤ m`,
`contDiff_modifiedSlowFast_evalZero` yields a `ContDiff ℝ (m + 1)` initial fast fiber map
`H : Es × ℝ → Ef` with nonzero parameter derivative at `(0, 0)`. -/
theorem exists_nontrivial_contDiff_modifiedSlowFast_witness
    (Ef Es : Type*) [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
    [FiniteDimensional ℝ Ef] [Nontrivial Ef]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es]
    [FiniteDimensional ℝ Es] {m : ℕ} (hm : 1 ≤ m) :
    ∃ H : Es × ℝ → Ef,
      ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) H ∧
      H (0, 0) = 0 ∧
      fderiv ℝ (fun s : ℝ ↦ H (0, s)) 0 ≠ 0 := by
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : Ef)
  have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.2 hu₀
  let v₀ : Ef := (‖u₀‖⁻¹ : ℝ) • u₀
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hu₀_pos.le), inv_mul_cancel₀ hu₀_pos.ne']
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hv₀_norm
    norm_num at hv₀_norm
  let b_s : ContDiffBump (0 : Es) := ⟨2, 3, by norm_num, by norm_num⟩
  let b_all : ContDiffBump (0 : ℝ × Ef × Es) := ⟨2, 3, by norm_num, by norm_num⟩
  let L_ext : Es → (Ef →L[ℝ] Ef) := fun y ↦ (-2 * b_s y) • ContinuousLinearMap.id ℝ Ef
  have hL_top : ContDiff ℝ (⊤ : ℕ∞) L_ext :=
    (contDiff_const.mul (b_s.contDiff (n := (⊤ : ℕ∞)))).smul contDiff_const
  have hL_supp : ∃ R > 0, ∀ y : Es, R ≤ ‖y‖ → L_ext y = 0 := ⟨3, by norm_num, fun y hy ↦ by
    simp [L_ext, b_s.zero_of_le_dist (by simpa [b_s] using hy)]⟩
  have hspec : ∀ y ∈ closedBall (0 : Es) 1,
      ∀ z ∈ complexifiedSpectrum (L_ext y).toLinearMap, z.re ≠ 0 := by
    intro y hy z hz
    have hb1 : b_s y = 1 :=
      b_s.one_of_mem_closedBall (closedBall_subset_closedBall (by norm_num) hy)
    have hLy : (L_ext y).toLinearMap = (-2 : ℝ) • (LinearMap.id : Ef →ₗ[ℝ] Ef) := by
      ext x
      simp [L_ext, hb1]
    rw [hLy] at hz
    rw [eq_coe_of_mem_complexifiedSpectrum_smul_id hz, Complex.ofReal_re]
    norm_num
  obtain ⟨α₀, M_K, c_slow, hα₀, hMK, hc_slow, hgreen⟩ :=
    exists_slowlyVarying_expWeightedGreenCLM (isCompact_closedBall (0 : Es) 1)
      hL_top.continuous.continuousOn hspec
  let F_raw : ℝ × Ef × Es → Ef := fun q ↦ b_all q • ((-2 : ℝ) • q.2.1 + q.1 • v₀)
  have hF_top : ContDiff ℝ (⊤ : ℕ∞) F_raw :=
    (b_all.contDiff (n := (⊤ : ℕ∞))).smul
      ((contDiff_const.smul (contDiff_fst.comp contDiff_snd)).add
        (contDiff_fst.smul contDiff_const))
  have hF_supp : ∃ R > 0, ∀ q : ℝ × Ef × Es, R ≤ ‖q‖ → F_raw q = 0 :=
    ⟨3, by norm_num, fun q hq ↦ by simp [F_raw, b_all.zero_of_le_dist (by simpa [b_all] using hq)]⟩
  have hF_m1 : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) F_raw :=
    hF_top.of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨⟨M_Fd, hMFd, hFd_iter⟩, _⟩ :=
    iteratedFDeriv_bdd_and_uniformContinuous_of_eq_zero_outside_ball hF_m1 hF_supp
      (show 1 ≤ m + 1 by omega)
  have hFd_bd : ∀ q, ‖fderiv ℝ F_raw q‖ ≤ M_Fd := fun q ↦ by
    simpa [norm_iteratedFDeriv_one] using hFd_iter q
  let G_raw : ℝ × Ef × Es → Es := fun _ ↦ 0
  let M_ratio : ℝ := 32 * (8 : ℝ) ^ m
  have hMr_pos : 0 < M_ratio := by positivity
  let η_min : ℝ := α₀ / M_ratio ^ (m + 1)
  have hη_min : 0 < η_min := by positivity
  have hscale_top : η_min * M_ratio ^ (m + 1) ≤ α₀ := by
    rw [div_mul_cancel₀ _ (pow_pos hMr_pos (m + 1)).ne']
  let y_map : Es → Es := fun _ ↦ 0
  let e_map : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * Real.sin s
  have he_mem : ∀ s : ℝ, e_map s ∈ Icc (-1 : ℝ) 1 := fun s ↦ by
    dsimp only [e_map]
    exact ⟨by linarith [Real.neg_one_le_sin s], by linarith [Real.sin_le_one s]⟩
  let z_base : Es × ℝ → ExpWeightedMap η_min Ef :=
    fun p ↦ zeroConstCLM hη_min.le (((1 / 2 : ℝ) * e_map p.2) • v₀)
  let u_base : Es × ℝ → ExpWeightedMap η_min Es :=
    fun p ↦ zeroConstCLM hη_min.le (y_map p.1)
  have hz_fn : ∀ p, (z_base p : ℝ → Ef) = fun _ ↦ ((1 / 2 : ℝ) * e_map p.2) • v₀ :=
    fun p ↦ funext (zeroConstCLM_apply hη_min.le _)
  have hu_fn : ∀ p, (u_base p : ℝ → Es) = fun _ ↦ 0 :=
    fun _ ↦ funext (zeroConstCLM_apply hη_min.le 0)
  have hz_bd : ∀ p τ, ‖z_base p τ‖ ≤ 1 := fun p τ ↦ by
    rw [zeroConstCLM_apply, norm_smul, hv₀_norm, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith [abs_le.2 (he_mem p.2)]
  have hball_one : ∀ {e : ℝ} {z : Ef} {y : Es}, |e| ≤ 1 → ‖z‖ < 2 → ‖y‖ ≤ 1 →
      b_all (e, z, y) = 1 := fun he hz hy ↦
    b_all.one_of_mem_closedBall (mem_closedBall.2 (by
      rw [dist_zero_right, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs]
      exact max_le (by linarith) (max_le hz.le (by linarith))))
  have hR_zderiv : ∀ e ∈ Icc (-1 : ℝ) 1, ∀ y ∈ ball (0 : Es) 1, ∀ z : Ef,
      ‖z‖ ≤ 1 → ‖fderiv ℝ (fun z' ↦ F_raw (e, z', y) - L_ext y z') z‖ ≤ 1 / (8 * M_K) := by
    intro e he y hy z hz
    have hbs1 : b_s y = 1 :=
      b_s.one_of_mem_closedBall (ball_subset_closedBall (ball_subset_ball (by norm_num) hy))
    have hy_le : ‖y‖ ≤ 1 := (mem_ball_zero_iff.1 hy).le
    have hev : (fun z' : Ef ↦ F_raw (e, z', y) - L_ext y z') =ᶠ[𝓝 z] fun _ ↦ e • v₀ := by
      filter_upwards [isOpen_ball.mem_nhds (show z ∈ ball (0 : Ef) 2 by
        simpa [mem_ball, dist_zero_right] using lt_of_le_of_lt hz one_lt_two)] with z' hz'
      simp [F_raw, L_ext, hbs1, hball_one (abs_le.2 he) (mem_ball_zero_iff.1 hz') hy_le]
    rw [hev.fderiv.self_of_nhds, fderiv_const_apply, norm_zero]
    positivity
  have hz_ode : ∀ p τ, HasDerivAt (z_base p) (F_raw (e_map p.2, z_base p τ, u_base p τ)) τ :=
    fun p τ ↦ by
      have hb1 : b_all (e_map p.2, ((1 / 2 : ℝ) * e_map p.2) • v₀, 0) = 1 :=
        hball_one (abs_le.2 (he_mem p.2))
          (lt_of_le_of_lt (by simpa [z_base] using hz_bd p τ) one_lt_two) (by simp)
      rw [hz_fn p, hu_fn p]
      refine (hasDerivAt_const τ (((1 / 2 : ℝ) * e_map p.2) • v₀)).congr_deriv ?_
      dsimp only [F_raw]
      rw [hb1, one_smul, smul_smul, ← add_smul]
      have h0_c : (-2 : ℝ) * ((1 / 2 : ℝ) * e_map p.2) + e_map p.2 = 0 := by ring
      rw [h0_c, zero_smul]
  have hzu_lip : ∃ C_zu ≥ 0, ∀ p₁ p₂ : Es × ℝ,
      ‖z_base p₁ - z_base p₂‖ ≤ C_zu * (‖y_map p₁.1 - y_map p₂.1‖ + |e_map p₁.2 - e_map p₂.2|) ∧
      ‖u_base p₁ - u_base p₂‖ ≤ C_zu * (‖y_map p₁.1 - y_map p₂.1‖ + |e_map p₁.2 - e_map p₂.2|) := by
    refine ⟨1, zero_le_one, fun p₁ p₂ ↦ ⟨?_, ?_⟩⟩
    · have h1 : z_base p₁ - z_base p₂ =
          zeroConstCLM hη_min.le (((1 / 2 : ℝ) * (e_map p₁.2 - e_map p₂.2)) • v₀) := by
        refine ExpWeightedMap.ext fun _ ↦ ?_
        simp only [z_base, ExpWeightedMap.sub_apply, zeroConstCLM_apply, ← sub_smul]
        congr 1
        ring
      rw [h1, one_mul]
      refine (norm_zeroConstCLM_apply_le hη_min.le _).trans ?_
      rw [norm_smul, hv₀_norm, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [norm_nonneg (y_map p₁.1 - y_map p₂.1), abs_nonneg (e_map p₁.2 - e_map p₂.2)]
    · have h1 : u_base p₁ - u_base p₂ = 0 := ExpWeightedMap.ext fun _ ↦ by simp [u_base, y_map]
      rw [h1, norm_zero]
      positivity
  have hH_cd := contDiff_modifiedSlowFast_evalZero (W_outer := ball (0 : Es) 1)
    hm ball_subset_closedBall
    (hL_top.of_le (WithTop.coe_le_coe.2 le_top)) hL_supp hF_m1 hF_supp hMFd hFd_bd
    contDiff_const ⟨1, zero_lt_one, fun _ _ ↦ rfl⟩ le_rfl (fun _ ↦ by simp)
    hα₀ hMK hη_min zero_lt_one hscale_top hgreen hR_zderiv
    (by simp) contDiff_const (contDiff_const.mul (Real.contDiff_sin.of_le le_rfl)) he_mem
    hz_bd hz_ode (fun _ ↦ zeroConstCLM_apply hη_min.le 0 0)
    (fun p τ ↦ (hu_fn p).symm ▸ (hasDerivAt_const τ (0 : Es) |>.congr_deriv (by simp)))
    (fun p ↦ (hu_fn p).symm ▸ differentiable_const 0)
    (fun p τ ↦ by
      rw [hu_fn p, deriv_const]
      simpa using hc_slow.le)
    (fun _ _ ↦ by simp [u_base, y_map]) hzu_lip
  refine ⟨fun p ↦ z_base p 0, hH_cd, by simp [z_base, e_map], ?_⟩
  intro hfd0
  have hd_exact : HasDerivAt (fun s : ℝ ↦ z_base (0, s) 0) ((1 / 4 : ℝ) • v₀) 0 := by
    have hfun : (fun s : ℝ ↦ z_base (0, s) 0) = fun s : ℝ ↦ ((1 / 4 : ℝ) * Real.sin s) • v₀ :=
      funext fun s ↦ by
        simp only [z_base, zeroConstCLM_apply, e_map]
        exact congrArg (· • v₀) (by ring)
    rw [hfun]
    simpa [Real.cos_zero] using ((Real.hasDerivAt_sin 0).const_mul (1 / 4 : ℝ)).smul_const v₀
  have hv_zero : ((1 / 4 : ℝ) • v₀) = 0 := by
    have hclm := hd_exact.hasFDerivAt.fderiv.symm.trans (by simpa using hfd0)
    simpa using DFunLike.congr_fun hclm (1 : ℝ)
  exact hv₀_ne ((smul_eq_zero.1 hv_zero).resolve_left (by norm_num))

/-- **Hypothesis-sharpness `[Nontrivial]` witness (secular drift when normal hyperbolicity
fails)**: on any nontrivial real normed space `Ef`, when the fast linear generator vanishes
(`0 ∈ complexifiedSpectrum`), no bounded trajectory `z : ExpWeightedMap 0 Ef` can solve the
perturbed fast equation `z' τ = e • v₀` for any nonzero `e : ℝ` and nonzero `v₀ : Ef`. -/
theorem not_exists_expWeightedZero_of_const_drift_of_nontrivial
    (Ef : Type*) [NormedAddCommGroup Ef] [NormedSpace ℝ Ef] [Nontrivial Ef]
    {e : ℝ} (he : e ≠ 0) :
    ∃ v₀ : Ef, v₀ ≠ 0 ∧ ¬ ∃ z : ExpWeightedMap 0 Ef, ∀ τ : ℝ, HasDerivAt z (e • v₀) τ := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : Ef)
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.2 hv₀
  have he_pos : 0 < |e| := abs_pos.2 he
  refine ⟨v₀, hv₀, ?_⟩
  rintro ⟨z, hz⟩
  let φ : ℝ → Ef := fun τ ↦ z τ - z 0 - (τ * e) • v₀
  let T : ℝ := (‖z‖ + ‖z 0‖ + 1) / (|e| * ‖v₀‖)
  have hT_pos : 0 < T := by positivity
  have hφ_d : ∀ s ∈ Icc 0 T, HasDerivWithinAt φ 0 (Icc 0 T) s := fun s _ ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ (r * e) • v₀) (e • v₀) s := by
      simpa [one_mul] using ((hasDerivAt_id s).mul_const e).smul_const v₀
    exact (((hz s).sub_const (z 0)).sub hlin |>.congr_deriv (sub_self _)).hasDerivWithinAt
  have hmvt := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
    hφ_d (C := 0) (fun _ _ ↦ by simp) ⟨le_rfl, hT_pos.le⟩ ⟨hT_pos.le, le_rfl⟩
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, show φ 0 = 0 by simp [φ]] at hmvt
  have hz_T : z T = z 0 + (T * e) • v₀ := eq_add_of_sub_eq' (sub_eq_zero.1 hmvt)
  have hbd_T : ‖z T‖ ≤ ‖z‖ := by simpa using z.exp_neg_mul_norm_apply_le T
  have hnorm_drift : ‖(T * e) • v₀‖ = ‖z‖ + ‖z 0‖ + 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hT_pos]
    dsimp only [T]
    field_simp [he_pos.ne', hv₀_pos.ne']
  have htri : ‖(T * e) • v₀‖ ≤ ‖z T‖ + ‖z 0‖ := by
    rw [show (T * e) • v₀ = z T - z 0 by simp [hz_T]]
    exact norm_sub_le _ _
  linarith

end SlowFlowWitnesses

end Dynamics
