module

public import PaperLib.Dynamics.SingularPerturbation.SlowFlowSmooth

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
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Fenichel Slow-Manifold Persistence and $C^{r+2}$ Regularity

Core nonlinear existence, $C^{r+2}$ regularity, tangency PDE invariance, and $O(|\epsilon|)$
proximity for Fenichel geometric singular perturbation theory (
 in `SlowManifoldPersistence.tex`).
-/

@[expose] public section
namespace Dynamics
open Set Filter Topology Metric
open scoped NNReal

section CutoffAndDuhamelHelpers

private lemma contDiff_and_zero_outside_ball_of_tsupport_subset
    {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set E} (hU : IsOpen U) {m : ℕ}
    {φ : E → ℝ} (hφ : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) φ) (hφ_cpt : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ U) {F : E → W} (hF : ContDiffOn ℝ ((m : ℕ) : WithTop ℕ∞) F U) :
    ∃ F_ext : E → W, ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) F_ext ∧
      (∃ R > 0, ∀ x : E, R ≤ ‖x‖ → F_ext x = 0) ∧
      (∀ x ∈ U, F_ext x = φ x • F x) ∧ (∀ x : E, φ x = 0 → F_ext x = 0) := by
  classical
  let F_ext : E → W := fun x ↦ if x ∈ U then φ x • F x else 0
  refine ⟨F_ext, ?_, ?_, fun x hx ↦ by simp [F_ext, hx], fun x h0 ↦ by simp [F_ext, h0]⟩
  · rw [contDiff_iff_contDiffAt]
    intro x₀
    by_cases hx₀ : x₀ ∈ U
    · refine (hφ.contDiffAt.smul (hF.contDiffAt (hU.mem_nhds hx₀))).congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds hx₀] with x hx
      simp [F_ext, hx]
    · refine (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds fun hm ↦ hx₀ (hφ_sub hm)]
        with x hx
      simp [F_ext, Function.notMem_support.1 fun hs ↦ hx (subset_tsupport φ hs)]
  · obtain ⟨R₀, hR₀_sub⟩ := hφ_cpt.isCompact.isBounded.subset_closedBall (0 : E)
    refine ⟨max R₀ 1 + 1, by positivity, fun x hx ↦ ?_⟩
    have hx_not : x ∉ tsupport φ := fun hm ↦ by
      have hle : ‖x‖ ≤ R₀ := by simpa [mem_closedBall, dist_zero_right] using hR₀_sub hm
      linarith [le_max_left R₀ 1]
    simp [F_ext, Function.notMem_support.1 fun hs ↦ hx_not (subset_tsupport φ hs)]

private lemma exists_ball_retraction {Es : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es]
    [FiniteDimensional ℝ Es] (y_star : Es) {r_loc : ℝ} (hr_loc : 0 < r_loc) :
    ∃ ρ : Es → Es, ContDiff ℝ (⊤ : ℕ∞) ρ ∧ (∀ y : Es, ρ y ∈ closedBall y_star (2 * r_loc)) ∧
      (∀ y ∈ ball y_star r_loc, ρ y = y) := by
  let b : ContDiffBump (0 : Es) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let ρ : Es → Es := fun y ↦ y_star + b (r_loc⁻¹ • (y - y_star)) • (y - y_star)
  refine ⟨ρ, contDiff_const.add (((b.contDiff (n := (⊤ : ℕ∞))).comp
    (contDiff_const.smul (contDiff_id.sub contDiff_const))).smul
    (contDiff_id.sub contDiff_const)), fun y ↦ ?_, fun y hy ↦ ?_⟩
  · rw [mem_closedBall, dist_eq_norm, show ρ y - y_star = b (r_loc⁻¹ • (y - y_star)) • (y - y_star)
      from add_sub_cancel_left _ _]
    by_cases hlt : ‖y - y_star‖ < 2 * r_loc
    · rw [norm_smul, Real.norm_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans hlt.le
    · push Not at hlt
      have hge2 : 2 ≤ ‖r_loc⁻¹ • (y - y_star)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_loc.le)]
        exact (le_inv_mul_iff₀ hr_loc).2 (by linarith)
      rw [b.zero_of_le_dist (by simpa [b] using hge2), zero_smul, norm_zero]
      positivity
  · have hle1 : ‖r_loc⁻¹ • (y - y_star)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_loc.le)]
      have hy_lt : ‖y - y_star‖ < r_loc := by simpa [mem_ball, dist_eq_norm] using hy
      exact (inv_mul_le_iff₀ hr_loc).2 (by linarith)
    dsimp only [ρ]
    rw [b.one_of_mem_closedBall (mem_closedBall.2 (by simpa using hle1)), one_smul, add_sub_cancel]

private lemma contractingWith_of_norm_sub_le' {E : Type*} [NormedAddCommGroup E] {Φ : E → E}
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hlip : ∀ y₁ y₂ : E, ‖Φ y₁ - Φ y₂‖ ≤ κ * ‖y₁ - y₂‖) :
    ContractingWith (Real.toNNReal κ) Φ := ⟨by
  exact_mod_cast (Real.coe_toNNReal κ hκ0).symm ▸ hκ1,
  LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    rw [Real.coe_toNNReal κ hκ0, dist_eq_norm, dist_eq_norm]
    exact hlip y₁ y₂⟩

private lemma dite_pos_eq {α : Sort*} {P : Prop} [Decidable P] (hp : P) (a : P → α) (b : ¬ P → α) :
    dite P a b = a hp := by
  cases ‹Decidable P› with
  | isTrue _ => rfl
  | isFalse h => exact absurd hp h

private lemma continuous_eval_expWeighted {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (η τ : ℝ) : Continuous (fun γ : ExpWeightedMap η X ↦ γ τ) :=
  (LinearMap.mkContinuous
    ({ toFun := fun γ ↦ γ τ, map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } : ExpWeightedMap η X →ₗ[ℝ] X)
    (Real.exp (η * |τ|)) fun γ ↦ γ.norm_apply_le_exp_mul_norm τ).continuous

private lemma exists_slow_ivp_solution {Ef Es : Type*} [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es] [CompleteSpace Es] {W_outer : Set Es}
    {χs : Es → ℝ} (htsupp : tsupport χs ⊆ W_outer) {G_inner : ℝ × Ef × Es → Es}
    (hG_c1 : ContDiff ℝ 1 (fun q : ℝ × Ef × Es ↦ χs q.2.2 • G_inner q)) {M_G0 M_Gd : ℝ}
    (hMG0 : 0 ≤ M_G0) (hMGd : 0 ≤ M_Gd) (hG0_bd : ∀ q, ‖χs q.2.2 • G_inner q‖ ≤ M_G0)
    (hGd_bd : ∀ q, ‖fderiv ℝ (fun q' : ℝ × Ef × Es ↦ χs q'.2.2 • G_inner q') q‖ ≤ M_Gd)
    {c_slow η_min e_max : ℝ} (hη_min : 0 < η_min) (he_max : 0 < e_max)
    (hc_vel : e_max * M_G0 ≤ c_slow) (hκ_slow : (1 / η_min) * e_max * M_Gd ≤ 1 / 4) :
    let G_raw : ℝ × Ef × Es → Es := fun q ↦ χs q.2.2 • G_inner q
    ∃ u_slow : Es → ∀ e ∈ Icc (-e_max) e_max, ExpWeightedMap η_min Ef → ExpWeightedMap η_min Es,
      (∀ (y : Es) e (he : e ∈ Icc (-e_max) e_max) (z : ExpWeightedMap η_min Ef),
        u_slow y e he z 0 = y ∧
        (∀ τ : ℝ, HasDerivAt (u_slow y e he z) (e • G_raw (e, z τ, u_slow y e he z τ)) τ) ∧
        Differentiable ℝ (u_slow y e he z) ∧ (∀ τ : ℝ, ‖deriv (u_slow y e he z) τ‖ ≤ c_slow) ∧
        (y ∈ W_outer → ∀ τ : ℝ, u_slow y e he z τ ∈ W_outer) ∧
        (∀ u : ExpWeightedMap η_min Es,
          (u 0 = y ∧ ∀ τ : ℝ, HasDerivAt u (e • G_raw (e, z τ, u τ)) τ) ↔ u = u_slow y e he z)) ∧
      (∀ (y₁ y₂ : Es) e₁ (he₁ : e₁ ∈ Icc (-e_max) e_max) e₂ (he₂ : e₂ ∈ Icc (-e_max) e_max)
        (z₁ z₂ : ExpWeightedMap η_min Ef), ‖u_slow y₁ e₁ he₁ z₁ - u_slow y₂ e₂ he₂ z₂‖ ≤
        2 * ‖y₁ - y₂‖ + (2 * (M_G0 + e_max * M_Gd) / η_min) * |e₁ - e₂| +
          (2 * e_max * M_Gd / η_min) * ‖z₁ - z₂‖) := by
  classical
  intro G_raw
  have hG_lip : ∀ q₁ q₂ : ℝ × Ef × Es, ‖G_raw q₁ - G_raw q₂‖ ≤ M_Gd * ‖q₁ - q₂‖ := fun q₁ q₂ ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun q _ ↦ hG_c1.differentiable one_ne_zero q) (fun q _ ↦ hGd_bd q) (mem_univ q₂)
      (mem_univ q₁)
  let forceMap (e : ℝ) (z : ExpWeightedMap η_min Ef) (u : ExpWeightedMap η_min Es) :=
    ExpWeightedMap.mkOfBound (fun τ ↦ e • G_raw (e, z τ, u τ))
      (continuous_const.smul (hG_c1.continuous.comp
        (continuous_const.prodMk ((map_continuous z).prodMk (map_continuous u))))) (|e| * M_G0)
      fun τ ↦ by
        have hexp1 := Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg τ] : -η_min * |τ| ≤ 0)
        have hpt : ‖e • G_raw (e, z τ, u τ)‖ ≤ |e| * M_G0 := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hG0_bd _) (abs_nonneg e)
        exact (mul_le_mul hexp1 hpt (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  let T_op (y : Es) (e : ℝ) (z : ExpWeightedMap η_min Ef) (u : ExpWeightedMap η_min Es) :=
    zeroConstCLM hη_min.le y + zeroDuhamelCLM hη_min (forceMap e z u)
  have hT_lip : ∀ (y : Es) e (he : e ∈ Icc (-e_max) e_max) (z : ExpWeightedMap η_min Ef)
      (u₁ u₂ : ExpWeightedMap η_min Es),
      ‖T_op y e z u₁ - T_op y e z u₂‖ ≤ (1 / 4) * ‖u₁ - u₂‖ := by
    intro y e he z u₁ u₂
    have hsub : T_op y e z u₁ - T_op y e z u₂ =
        zeroDuhamelCLM hη_min (forceMap e z u₁ - forceMap e z u₂) := by
      dsimp only [T_op]
      rw [map_sub]
      abel
    have hf_diff : ‖forceMap e z u₁ - forceMap e z u₂‖ ≤ (e_max * M_Gd) * ‖u₁ - u₂‖ :=
      ExpWeightedMap.norm_le.2 fun τ ↦ by
        change Real.exp (-η_min * |τ|) * ‖e • G_raw (e, z τ, u₁ τ) - e • G_raw (e, z τ, u₂ τ)‖ ≤ _
        rw [← smul_sub, norm_smul, Real.norm_eq_abs]
        have hq_le : ‖(e, z τ, u₁ τ) - (e, z τ, u₂ τ)‖ ≤ ‖(u₁ - u₂) τ‖ := by simp
        have heG_le : |e| * ‖G_raw (e, z τ, u₁ τ) - G_raw (e, z τ, u₂ τ)‖ ≤
            (e_max * M_Gd) * ‖(u₁ - u₂) τ‖ :=
          (mul_le_mul (abs_le.2 he)
            ((hG_lip _ _).trans (mul_le_mul_of_nonneg_left hq_le hMGd))
            (norm_nonneg _) he_max.le).trans_eq (by ring)
        exact ((mul_le_mul_of_nonneg_left heG_le (Real.exp_nonneg _)).trans_eq
          (mul_left_comm _ _ _)).trans
          (mul_le_mul_of_nonneg_left ((u₁ - u₂).exp_neg_mul_norm_apply_le τ) (by positivity))
    rw [hsub]
    calc ‖zeroDuhamelCLM hη_min (forceMap e z u₁ - forceMap e z u₂)‖
        ≤ (1 / η_min) * ((e_max * M_Gd) * ‖u₁ - u₂‖) :=
          (norm_zeroDuhamelCLM_apply_le hη_min _).trans
            (mul_le_mul_of_nonneg_left hf_diff (by positivity))
      _ = ((1 / η_min) * e_max * M_Gd) * ‖u₁ - u₂‖ := by ring
      _ ≤ (1 / 4) * ‖u₁ - u₂‖ := mul_le_mul_of_nonneg_right hκ_slow (norm_nonneg _)
  let u_slow : Es → ∀ e ∈ Icc (-e_max) e_max, ExpWeightedMap η_min Ef → ExpWeightedMap η_min Es :=
    fun y e he z ↦ (contractingWith_of_norm_sub_le' (by norm_num) (by norm_num)
      (hT_lip y e he z)).fixedPoint (T_op y e z)
  have hu_fix : ∀ y e he z, T_op y e z (u_slow y e he z) = u_slow y e he z := fun y e he z ↦
    (contractingWith_of_norm_sub_le' (by norm_num) (by norm_num)
      (hT_lip y e he z)).fixedPoint_isFixedPt
  refine ⟨u_slow, fun y e he z ↦ ?_, fun y₁ y₂ e₁ he₁ e₂ he₂ z₁ z₂ ↦ ?_⟩
  · obtain ⟨hu0, hu_deriv⟩ := (eq_zeroConst_add_zeroDuhamel_iff hη_min
      (forceMap e z (u_slow y e he z)) (u_slow y e he z) y).mpr (hu_fix y e he z).symm
    have hu_vel : ∀ τ : ℝ, ‖deriv (u_slow y e he z) τ‖ ≤ c_slow := fun τ ↦ by
      rw [(hu_deriv τ).deriv]
      change ‖e • G_raw (e, z τ, u_slow y e he z τ)‖ ≤ c_slow
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (abs_le.2 he) (hG0_bd _) (norm_nonneg _) he_max.le).trans hc_vel
    refine ⟨hu0, hu_deriv, fun τ ↦ (hu_deriv τ).differentiableAt, hu_vel,
      fun hy τ ↦ mem_of_hasDerivAt_tsupport_smul htsupp
        (fun s ↦ (hu_deriv s).congr_deriv (smul_comm e _ _)) (hu0.symm ▸ hy) τ,
      fun u ↦ ⟨fun h ↦ (contractingWith_of_norm_sub_le' (by norm_num) (by norm_num)
        (hT_lip y e he z)).fixedPoint_unique
          (((eq_zeroConst_add_zeroDuhamel_iff hη_min (forceMap e z u) u y).mp h).symm),
        fun hEq ↦ hEq ▸ ⟨hu0, hu_deriv⟩⟩⟩
  · set u₁ := u_slow y₁ e₁ he₁ z₁
    set u₂ := u_slow y₂ e₂ he₂ z₂
    have hforce_sub : ‖forceMap e₁ z₁ u₂ - forceMap e₂ z₂ u₂‖ ≤
        (M_G0 + e_max * M_Gd) * |e₁ - e₂| + (e_max * M_Gd) * ‖z₁ - z₂‖ :=
      ExpWeightedMap.norm_le.2 fun τ ↦ by
        change Real.exp (-η_min * |τ|) *
          ‖e₁ • G_raw (e₁, z₁ τ, u₂ τ) - e₂ • G_raw (e₂, z₂ τ, u₂ τ)‖ ≤ _
        have hsplit : e₁ • G_raw (e₁, z₁ τ, u₂ τ) - e₂ • G_raw (e₂, z₂ τ, u₂ τ) =
            (e₁ - e₂) • G_raw (e₁, z₁ τ, u₂ τ) +
              e₂ • (G_raw (e₁, z₁ τ, u₂ τ) - G_raw (e₂, z₂ τ, u₂ τ)) := by
          rw [sub_smul, smul_sub]
          abel
        have h1 : ‖(e₁ - e₂) • G_raw (e₁, z₁ τ, u₂ τ)‖ ≤ |e₁ - e₂| * M_G0 := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hG0_bd _) (abs_nonneg _)
        have hq_le : ‖(e₁, z₁ τ, u₂ τ) - (e₂, z₂ τ, u₂ τ)‖ ≤ |e₁ - e₂| + ‖(z₁ - z₂) τ‖ := by simp
        have h2 : ‖e₂ • (G_raw (e₁, z₁ τ, u₂ τ) - G_raw (e₂, z₂ τ, u₂ τ))‖ ≤
            (e_max * M_Gd) * (|e₁ - e₂| + ‖(z₁ - z₂) τ‖) := by
          rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul (abs_le.2 he₂)
            ((hG_lip _ _).trans (mul_le_mul_of_nonneg_left hq_le hMGd))
            (norm_nonneg _) he_max.le).trans_eq (by ring)
        have hexp1 := Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg τ] : -η_min * |τ| ≤ 0)
        have hsum_pt : ‖e₁ • G_raw (e₁, z₁ τ, u₂ τ) - e₂ • G_raw (e₂, z₂ τ, u₂ τ)‖ ≤
            (M_G0 + e_max * M_Gd) * |e₁ - e₂| + (e_max * M_Gd) * ‖(z₁ - z₂) τ‖ := by
          rw [hsplit]
          exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
        have ht1 : Real.exp (-η_min * |τ|) * ((M_G0 + e_max * M_Gd) * |e₁ - e₂|) ≤
            (M_G0 + e_max * M_Gd) * |e₁ - e₂| :=
          (mul_le_mul_of_nonneg_right hexp1 (by positivity)).trans_eq (one_mul _)
        have ht2 : Real.exp (-η_min * |τ|) * ((e_max * M_Gd) * ‖(z₁ - z₂) τ‖) ≤
            (e_max * M_Gd) * ‖z₁ - z₂‖ :=
          (Eq.le (mul_left_comm _ _ _)).trans
            (mul_le_mul_of_nonneg_left ((z₁ - z₂).exp_neg_mul_norm_apply_le τ) (by positivity))
        exact ((mul_le_mul_of_nonneg_left hsum_pt (Real.exp_nonneg _)).trans_eq
          (mul_add _ _ _)).trans (add_le_add ht1 ht2)
    have hT_shift : ‖T_op y₁ e₁ z₁ u₂ - T_op y₂ e₂ z₂ u₂‖ ≤ ‖y₁ - y₂‖ +
        ((M_G0 + e_max * M_Gd) / η_min) * |e₁ - e₂| + (e_max * M_Gd / η_min) * ‖z₁ - z₂‖ := by
      have hid_T : T_op y₁ e₁ z₁ u₂ - T_op y₂ e₂ z₂ u₂ = zeroConstCLM hη_min.le (y₁ - y₂) +
          zeroDuhamelCLM hη_min (forceMap e₁ z₁ u₂ - forceMap e₂ z₂ u₂) := by
        dsimp only [T_op]
        rw [map_sub, map_sub]
        abel
      rw [hid_T]
      exact (norm_add_le _ _).trans ((add_le_add (norm_zeroConstCLM_apply_le hη_min.le _)
        ((norm_zeroDuhamelCLM_apply_le hη_min _).trans
          (mul_le_mul_of_nonneg_left hforce_sub (by positivity)))).trans_eq (by ring))
    have hu_tri : ‖u₁ - u₂‖ ≤ (1 / 4) * ‖u₁ - u₂‖ + ‖T_op y₁ e₁ z₁ u₂ - T_op y₂ e₂ z₂ u₂‖ := by
      have hid_u : u₁ - u₂ = (T_op y₁ e₁ z₁ u₁ - T_op y₁ e₁ z₁ u₂) +
          (T_op y₁ e₁ z₁ u₂ - T_op y₂ e₂ z₂ u₂) := by
        rw [hu_fix y₁ e₁ he₁ z₁, hu_fix y₂ e₂ he₂ z₂]
        abel
      exact (congrArg norm hid_u).le.trans ((norm_add_le _ _).trans
        (add_le_add (hT_lip y₁ e₁ he₁ z₁ u₁ u₂) le_rfl))
    have h_nn : 0 ≤ ‖y₁ - y₂‖ + ((M_G0 + e_max * M_Gd) / η_min) * |e₁ - e₂| +
        (e_max * M_Gd / η_min) * ‖z₁ - z₂‖ := by positivity
    have h2mul : 2 * (‖y₁ - y₂‖ + ((M_G0 + e_max * M_Gd) / η_min) * |e₁ - e₂| +
        (e_max * M_Gd / η_min) * ‖z₁ - z₂‖) = 2 * ‖y₁ - y₂‖ +
        (2 * (M_G0 + e_max * M_Gd) / η_min) * |e₁ - e₂| +
        (2 * e_max * M_Gd / η_min) * ‖z₁ - z₂‖ := by ring
    linarith

private lemma exists_unique_fixedPoint_on_isClosed
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {s : Set E} (hs : IsClosed s)
    {x₀ : E} (hx₀ : x₀ ∈ s) {Φ : E → E} (hmaps : MapsTo Φ s s) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hlip : ∀ x ∈ s, ∀ y ∈ s, ‖Φ x - Φ y‖ ≤ κ * ‖x - y‖) :
    ∃ z ∈ s, Φ z = z ∧ ∀ w ∈ s, Φ w = w → w = z := by
  let Φs : s → s := hmaps.restrict Φ s s
  have hc : ContractingWith (Real.toNNReal κ) Φs := ⟨by
    exact_mod_cast (Real.coe_toNNReal κ hκ0).symm ▸ hκ1,
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [Real.coe_toNNReal κ hκ0, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      exact hlip a.val a.property b.val b.property⟩
  let z_sub : s := @ContractingWith.fixedPoint s _ _ Φs hc ⟨⟨x₀, hx₀⟩⟩ hs.completeSpace_coe
  have hz_fix : Φ z_sub.val = z_sub.val := congrArg Subtype.val
    (@ContractingWith.fixedPoint_isFixedPt s _ _ Φs hc ⟨⟨x₀, hx₀⟩⟩ hs.completeSpace_coe)
  refine ⟨z_sub.val, z_sub.property, hz_fix, fun w hw hfw ↦ ?_⟩
  have hle : ‖w - z_sub.val‖ ≤ κ * ‖w - z_sub.val‖ := by
    simpa only [hfw, hz_fix] using hlip w hw z_sub.val z_sub.property
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith [norm_nonneg (w - z_sub.val)]))

private lemma exists_modified_slowFast_solution {Ef Es : Type*}
    [NormedAddCommGroup Ef] [NormedSpace ℝ Ef] [CompleteSpace Ef]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es] [CompleteSpace Es]
    {W_outer K_base : Set Es} (hW_sub_K : W_outer ⊆ K_base) {χs : Es → ℝ}
    (htsupp : tsupport χs ⊆ W_outer) {G_inner : ℝ × Ef × Es → Es}
    (hG_c1 : ContDiff ℝ 1 (fun q : ℝ × Ef × Es ↦ χs q.2.2 • G_inner q)) {M_G0 M_Gd : ℝ}
    (hMG0 : 0 ≤ M_G0) (hMGd : 0 ≤ M_Gd) (hG0_bd : ∀ q, ‖χs q.2.2 • G_inner q‖ ≤ M_G0)
    (hGd_bd : ∀ q, ‖fderiv ℝ (fun q' : ℝ × Ef × Es ↦ χs q'.2.2 • G_inner q') q‖ ≤ M_Gd)
    {L_ext : Es → (Ef →L[ℝ] Ef)} (hL_c1 : ContDiff ℝ 1 L_ext) {C_L : ℝ} (hCL : 0 ≤ C_L)
    (hL_lip : ∀ y : Es, ‖fderiv ℝ L_ext y‖ ≤ C_L) {α₀ M_K c_slow : ℝ} (hα₀ : 0 < α₀) (hMK : 1 ≤ M_K)
    (hgreen : ∀ {u : ℝ → Es}, Differentiable ℝ u → (∀ τ, u τ ∈ K_base) →
      (∀ τ, ‖deriv u τ‖ ≤ c_slow) → ∀ η ∈ Icc 0 α₀,
      ∃ G_op : ExpWeightedMap η Ef →L[ℝ] ExpWeightedMap η Ef, ‖G_op‖ ≤ M_K ∧
        (∀ (ξ : ExpWeightedMap η Ef) (τ : ℝ),
          HasDerivAt (G_op ξ) (L_ext (u τ) (G_op ξ τ) + ξ τ) τ) ∧
        (∀ (z ξ : ExpWeightedMap η Ef),
          (∀ τ, HasDerivAt z (L_ext (u τ) (z τ) + ξ τ) τ) ↔ z = G_op ξ))
    {F_raw : ℝ × Ef × Es → Ef} (hF_c1 : ContDiff ℝ 1 F_raw) {M_Fd : ℝ} (hMFd : 0 ≤ M_Fd)
    (hFd_bd : ∀ q, ‖fderiv ℝ F_raw q‖ ≤ M_Fd) {r_star η_min e_max : ℝ} (hr_star : 0 < r_star)
    (hη_min : 0 < η_min) (hη_le_α : η_min ≤ α₀) (he_max : 0 < e_max)
    (hR_bd : ∀ e ∈ Icc (-e_max) e_max, ∀ y ∈ W_outer, ∀ z, ‖z‖ ≤ r_star →
      ‖F_raw (e, z, y) - L_ext y z‖ ≤ r_star / M_K)
    (hR_zlip : ∀ e ∈ Icc (-e_max) e_max, ∀ y ∈ W_outer, ∀ z₁ z₂, ‖z₁‖ ≤ r_star → ‖z₂‖ ≤ r_star →
      ‖(F_raw (e, z₁, y) - L_ext y z₁) - (F_raw (e, z₂, y) - L_ext y z₂)‖ ≤
        (1 / (8 * M_K)) * ‖z₁ - z₂‖)
    (hc_vel : e_max * M_G0 ≤ c_slow) (hκ_slow : (1 / η_min) * e_max * M_Gd ≤ 1 / 4)
    (hκ_couple : M_K * (M_Fd + 2 * C_L * r_star) * (2 * e_max * M_Gd / η_min) ≤ 1 / 4) :
    let G_raw : ℝ × Ef × Es → Es := fun q ↦ χs q.2.2 • G_inner q
    ∃ (z_star : ∀ y ∈ W_outer, ∀ e ∈ Icc (-e_max) e_max, ExpWeightedMap η_min Ef)
      (u_star : ∀ y ∈ W_outer, ∀ e ∈ Icc (-e_max) e_max, ExpWeightedMap η_min Es) (L_lip : ℝ),
      0 ≤ L_lip ∧
      (∀ y (hy : y ∈ W_outer) e (he : e ∈ Icc (-e_max) e_max),
        (∀ τ : ℝ, ‖z_star y hy e he τ‖ ≤ r_star) ∧
        (∀ τ : ℝ, HasDerivAt (z_star y hy e he)
          (F_raw (e, z_star y hy e he τ, u_star y hy e he τ)) τ) ∧ u_star y hy e he 0 = y ∧
        (∀ τ : ℝ, HasDerivAt (u_star y hy e he)
          (e • G_raw (e, z_star y hy e he τ, u_star y hy e he τ)) τ) ∧
        Differentiable ℝ (u_star y hy e he) ∧ (∀ τ : ℝ, ‖deriv (u_star y hy e he) τ‖ ≤ c_slow) ∧
        (∀ τ : ℝ, u_star y hy e he τ ∈ W_outer) ∧
        (∀ (z : ExpWeightedMap η_min Ef) (u : ExpWeightedMap η_min Es),
          (∀ τ, ‖z τ‖ ≤ r_star) → u 0 = y → (∀ τ, HasDerivAt u (e • G_raw (e, z τ, u τ)) τ) →
          (∀ τ, HasDerivAt z (F_raw (e, z τ, u τ)) τ) →
          z = z_star y hy e he ∧ u = u_star y hy e he)) ∧
      (∀ y₁ (hy₁ : y₁ ∈ W_outer) e₁ (he₁ : e₁ ∈ Icc (-e_max) e_max)
        y₂ (hy₂ : y₂ ∈ W_outer) e₂ (he₂ : e₂ ∈ Icc (-e_max) e_max),
        ‖z_star y₁ hy₁ e₁ he₁ - z_star y₂ hy₂ e₂ he₂‖ ≤ L_lip * (‖y₁ - y₂‖ + |e₁ - e₂|) ∧
        ‖u_star y₁ hy₁ e₁ he₁ - u_star y₂ hy₂ e₂ he₂‖ ≤ L_lip * (‖y₁ - y₂‖ + |e₁ - e₂|)) := by
  classical
  intro G_raw
  have hMK_pos : 0 < M_K := zero_lt_one.trans_le hMK
  have hF_lip : ∀ q₁ q₂ : ℝ × Ef × Es, ‖F_raw q₁ - F_raw q₂‖ ≤ M_Fd * ‖q₁ - q₂‖ := fun q₁ q₂ ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun q _ ↦ hF_c1.differentiable one_ne_zero q) (fun q _ ↦ hFd_bd q) (mem_univ q₂)
      (mem_univ q₁)
  have hL_dist : ∀ u₁ u₂ : Es, ‖L_ext u₁ - L_ext u₂‖ ≤ C_L * ‖u₁ - u₂‖ := fun u₁ u₂ ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun u _ ↦ hL_c1.differentiable one_ne_zero u) (fun u _ ↦ hL_lip u) (mem_univ u₂)
      (mem_univ u₁)
  obtain ⟨u_slow, hu_props, hu_lip⟩ := exists_slow_ivp_solution htsupp hG_c1
    hMG0 hMGd hG0_bd hGd_bd hη_min he_max hc_vel hκ_slow
  let K_ball : Set (ExpWeightedMap η_min Ef) := {z | ∀ τ : ℝ, ‖z τ‖ ≤ r_star}
  have hK_closed : IsClosed K_ball := by
    have heq : K_ball = ⋂ τ : ℝ, {z : ExpWeightedMap η_min Ef | ‖z τ‖ ≤ r_star} := by
      ext z
      simp [K_ball]
    rw [heq]
    exact isClosed_iInter fun τ ↦
      isClosed_le (continuous_norm.comp (continuous_eval_expWeighted η_min τ)) continuous_const
  have h0_mem_K : (0 : ExpWeightedMap η_min Ef) ∈ K_ball := fun _ ↦ by simp [hr_star.le]
  have h0_Icc : (0 : ℝ) ∈ Icc 0 α₀ := ⟨le_rfl, hα₀.le⟩
  have hη_Icc : η_min ∈ Icc 0 α₀ := ⟨hη_min.le, hη_le_α⟩
  let ξ0_of (y : Es) (hy : y ∈ W_outer) (e : ℝ) (he : e ∈ Icc (-e_max) e_max)
      (z : ExpWeightedMap η_min Ef) (hz : z ∈ K_ball) : ExpWeightedMap 0 Ef :=
    let u := u_slow y e he z
    ExpWeightedMap.mkOfBound (fun τ ↦ F_raw (e, z τ, u τ) - L_ext (u τ) (z τ))
      ((hF_c1.continuous.comp (continuous_const.prodMk
        ((map_continuous z).prodMk (map_continuous u)))).sub
        ((hL_c1.continuous.comp (map_continuous u)).clm_apply (map_continuous z)))
      (r_star / M_K) fun τ ↦ by
        simpa using hR_bd e he (u τ) ((hu_props y e he z).2.2.2.2.1 hy τ) (z τ) (hz τ)
  let G_u (y : Es) (hy : y ∈ W_outer) (e : ℝ) (he : e ∈ Icc (-e_max) e_max)
      (z : ExpWeightedMap η_min Ef) (η : ℝ) (hη : η ∈ Icc 0 α₀) :=
    (hgreen (hu_props y e he z).2.2.1
      (fun τ ↦ hW_sub_K ((hu_props y e he z).2.2.2.2.1 hy τ))
      (hu_props y e he z).2.2.2.1 η hη).choose
  have hGu_spec : ∀ y (hy : y ∈ W_outer) e (he : e ∈ Icc (-e_max) e_max)
      (z : ExpWeightedMap η_min Ef) (η : ℝ) (hη : η ∈ Icc 0 α₀), ‖G_u y hy e he z η hη‖ ≤ M_K ∧
      (∀ (ξ : ExpWeightedMap η Ef) (τ : ℝ), HasDerivAt (G_u y hy e he z η hη ξ)
        (L_ext (u_slow y e he z τ) (G_u y hy e he z η hη ξ τ) + ξ τ) τ) ∧
      (∀ (w ξ : ExpWeightedMap η Ef),
        (∀ τ : ℝ, HasDerivAt w (L_ext (u_slow y e he z τ) (w τ) + ξ τ) τ) ↔
          w = G_u y hy e he z η hη ξ) :=
    fun y hy e he z η hη ↦ (hgreen (hu_props y e he z).2.2.1
      (fun τ ↦ hW_sub_K ((hu_props y e he z).2.2.2.2.1 hy τ))
      (hu_props y e he z).2.2.2.1 η hη).choose_spec
  let T_fast (y : Es) (hy : y ∈ W_outer) (e : ℝ) (he : e ∈ Icc (-e_max) e_max)
      (z : ExpWeightedMap η_min Ef) : ExpWeightedMap η_min Ef :=
    if hz : z ∈ K_ball then
      ExpWeightedMap.castLE hη_min.le (G_u y hy e he z 0 h0_Icc (ξ0_of y hy e he z hz))
    else 0
  have hT_maps : ∀ y (hy : y ∈ W_outer) e (he : e ∈ Icc (-e_max) e_max),
      MapsTo (T_fast y hy e he) K_ball K_ball := by
    intro y hy e he z hz τ
    rw [show T_fast y hy e he z =
      ExpWeightedMap.castLE hη_min.le (G_u y hy e he z 0 h0_Icc (ξ0_of y hy e he z hz))
      from dite_pos_eq hz _ _, ExpWeightedMap.castLE_apply]
    have hpt : ‖G_u y hy e he z 0 h0_Icc (ξ0_of y hy e he z hz) τ‖ ≤
        ‖G_u y hy e he z 0 h0_Icc (ξ0_of y hy e he z hz)‖ := by
      simpa using (G_u y hy e he z 0 h0_Icc (ξ0_of y hy e he z hz)).exp_neg_mul_norm_apply_le τ
    exact hpt.trans (((G_u y hy e he z 0 h0_Icc).le_opNorm _).trans
      ((mul_le_mul (hGu_spec y hy e he z 0 h0_Icc).1 (ExpWeightedMap.norm_mkOfBound_le _ _ _ _)
        (norm_nonneg _) hMK_pos.le).trans_eq (mul_div_cancel₀ r_star hMK_pos.ne')))
  have hT_diff_est : ∀ y₁ (hy₁ : y₁ ∈ W_outer) e₁ (he₁ : e₁ ∈ Icc (-e_max) e_max)
      (z₁ : ExpWeightedMap η_min Ef) (_ : z₁ ∈ K_ball)
      y₂ (hy₂ : y₂ ∈ W_outer) e₂ (he₂ : e₂ ∈ Icc (-e_max) e_max)
      (z₂ : ExpWeightedMap η_min Ef) (_ : z₂ ∈ K_ball),
      ‖T_fast y₁ hy₁ e₁ he₁ z₁ - T_fast y₂ hy₂ e₂ he₂ z₂‖ ≤
        (1 / 8) * ‖z₁ - z₂‖ + (M_K * M_Fd) * |e₁ - e₂| +
          (M_K * (M_Fd + 2 * C_L * r_star)) * ‖u_slow y₁ e₁ he₁ z₁ - u_slow y₂ e₂ he₂ z₂‖ := by
    intro y₁ hy₁ e₁ he₁ z₁ hz₁ y₂ hy₂ e₂ he₂ z₂ hz₂
    set u₁ := u_slow y₁ e₁ he₁ z₁
    set u₂ := u_slow y₂ e₂ he₂ z₂
    set ξ₁ := ξ0_of y₁ hy₁ e₁ he₁ z₁ hz₁
    set ξ₂ := ξ0_of y₂ hy₂ e₂ he₂ z₂ hz₂
    set G₁_η := G_u y₁ hy₁ e₁ he₁ z₁ η_min hη_Icc
    set G₂_0 := G_u y₂ hy₂ e₂ he₂ z₂ 0 h0_Icc
    have hT₁_eq : T_fast y₁ hy₁ e₁ he₁ z₁ = G₁_η (ExpWeightedMap.castLE hη_min.le ξ₁) :=
      (dite_pos_eq hz₁ _ _).trans (castLE_eq_of_hasDerivAt_expWeighted hη_min.le
        (hGu_spec y₁ hy₁ e₁ he₁ z₁ 0 h0_Icc).2.1 (hGu_spec y₁ hy₁ e₁ he₁ z₁ η_min hη_Icc).2.2 ξ₁)
    have hT₂_eq : T_fast y₂ hy₂ e₂ he₂ z₂ = ExpWeightedMap.castLE hη_min.le (G₂_0 ξ₂) :=
      dite_pos_eq hz₂ _ _
    have hΔA_bd : ∀ τ : ℝ, Real.exp (-η_min * |τ|) * ‖L_ext (u₁ τ) - L_ext (u₂ τ)‖ ≤
        C_L * ‖u₁ - u₂‖ := fun τ ↦
      ((mul_le_mul_of_nonneg_left (hL_dist (u₁ τ) (u₂ τ)) (Real.exp_nonneg _)).trans_eq
        (mul_left_comm _ _ _)).trans
        (mul_le_mul_of_nonneg_left ((u₁ - u₂).exp_neg_mul_norm_apply_le τ) hCL)
    let ΔA : ExpWeightedMap η_min (Ef →L[ℝ] Ef) :=
      ExpWeightedMap.mkOfBound (fun τ ↦ L_ext (u₁ τ) - L_ext (u₂ τ))
        ((hL_c1.continuous.comp (map_continuous u₁)).sub
          (hL_c1.continuous.comp (map_continuous u₂))) (C_L * ‖u₁ - u₂‖) hΔA_bd
    have hres := DFunLike.congr_fun
      (greenSecondResolvent_sub_eq hη_min.le (add_zero η_min).le ΔA (fun _ ↦ rfl)
        (hGu_spec y₂ hy₂ e₂ he₂ z₂ 0 h0_Icc).2.1
        (hGu_spec y₁ hy₁ e₁ he₁ z₁ η_min hη_Icc).2.2) ξ₂
    simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply] at hres
    have hsplit_T : T_fast y₁ hy₁ e₁ he₁ z₁ - T_fast y₂ hy₂ e₂ he₂ z₂ =
        G₁_η (ExpWeightedMap.castLE hη_min.le ξ₁ - ExpWeightedMap.castLE hη_min.le ξ₂) +
          G₁_η (expWeightedApplyCLM (add_zero η_min).le ΔA (G₂_0 ξ₂)) := by
      rw [hT₁_eq, hT₂_eq, map_sub, ← hres]
      abel
    have hξ_sub_norm : ‖ExpWeightedMap.castLE hη_min.le ξ₁ -
          ExpWeightedMap.castLE hη_min.le ξ₂‖ ≤ (1 / (8 * M_K)) * ‖z₁ - z₂‖ +
        M_Fd * |e₁ - e₂| + (M_Fd + C_L * r_star) * ‖u₁ - u₂‖ :=
      ExpWeightedMap.norm_le.2 fun τ ↦ by
        change Real.exp (-η_min * |τ|) * ‖(F_raw (e₁, z₁ τ, u₁ τ) - L_ext (u₁ τ) (z₁ τ)) -
          (F_raw (e₂, z₂ τ, u₂ τ) - L_ext (u₂ τ) (z₂ τ))‖ ≤ _
        have hdecomp : (F_raw (e₁, z₁ τ, u₁ τ) - L_ext (u₁ τ) (z₁ τ)) -
            (F_raw (e₂, z₂ τ, u₂ τ) - L_ext (u₂ τ) (z₂ τ)) =
            ((F_raw (e₁, z₁ τ, u₁ τ) - L_ext (u₁ τ) (z₁ τ)) -
              (F_raw (e₁, z₂ τ, u₁ τ) - L_ext (u₁ τ) (z₂ τ))) +
            (F_raw (e₁, z₂ τ, u₁ τ) - F_raw (e₂, z₂ τ, u₂ τ)) -
            (L_ext (u₁ τ) - L_ext (u₂ τ)) (z₂ τ) := by
          simp only [FunLike.coe_sub, Pi.sub_apply]
          abel
        have hp1 : ‖(F_raw (e₁, z₁ τ, u₁ τ) - L_ext (u₁ τ) (z₁ τ)) -
            (F_raw (e₁, z₂ τ, u₁ τ) - L_ext (u₁ τ) (z₂ τ))‖ ≤ (1 / (8 * M_K)) * ‖(z₁ - z₂) τ‖ :=
          hR_zlip e₁ he₁ (u₁ τ) ((hu_props y₁ e₁ he₁ z₁).2.2.2.2.1 hy₁ τ)
            (z₁ τ) (z₂ τ) (hz₁ τ) (hz₂ τ)
        have hp2 : ‖F_raw (e₁, z₂ τ, u₁ τ) - F_raw (e₂, z₂ τ, u₂ τ)‖ ≤
            M_Fd * (|e₁ - e₂| + ‖(u₁ - u₂) τ‖) := by
          have hq : ‖(e₁, z₂ τ, u₁ τ) - (e₂, z₂ τ, u₂ τ)‖ ≤ |e₁ - e₂| + ‖(u₁ - u₂) τ‖ := by simp
          exact (hF_lip _ _).trans (mul_le_mul_of_nonneg_left hq hMFd)
        have hp3 : ‖(L_ext (u₁ τ) - L_ext (u₂ τ)) (z₂ τ)‖ ≤ (C_L * r_star) * ‖(u₁ - u₂) τ‖ :=
          ((L_ext (u₁ τ) - L_ext (u₂ τ)).le_opNorm (z₂ τ)).trans
            ((mul_le_mul (hL_dist (u₁ τ) (u₂ τ)) (hz₂ τ) (norm_nonneg _) (by positivity)).trans_eq
              (mul_right_comm C_L ‖(u₁ - u₂) τ‖ r_star))
        have hpt_tot : ‖(F_raw (e₁, z₁ τ, u₁ τ) - L_ext (u₁ τ) (z₁ τ)) -
            (F_raw (e₂, z₂ τ, u₂ τ) - L_ext (u₂ τ) (z₂ τ))‖ ≤
            (1 / (8 * M_K)) * ‖(z₁ - z₂) τ‖ + M_Fd * |e₁ - e₂| +
              (M_Fd + C_L * r_star) * ‖(u₁ - u₂) τ‖ := by
          rw [hdecomp]
          exact (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
            ((add_le_add (add_le_add hp1 hp2) hp3).trans_eq (by ring)))
        have hexp1 := Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg τ] : -η_min * |τ| ≤ 0)
        have hq1 : Real.exp (-η_min * |τ|) * ((1 / (8 * M_K)) * ‖(z₁ - z₂) τ‖) ≤
            (1 / (8 * M_K)) * ‖z₁ - z₂‖ :=
          (Eq.le (mul_left_comm _ _ _)).trans
            (mul_le_mul_of_nonneg_left ((z₁ - z₂).exp_neg_mul_norm_apply_le τ) (by positivity))
        have hq2 : Real.exp (-η_min * |τ|) * (M_Fd * |e₁ - e₂|) ≤ M_Fd * |e₁ - e₂| :=
          (mul_le_mul_of_nonneg_right hexp1 (by positivity)).trans_eq (one_mul _)
        have hq3 : Real.exp (-η_min * |τ|) * ((M_Fd + C_L * r_star) * ‖(u₁ - u₂) τ‖) ≤
            (M_Fd + C_L * r_star) * ‖u₁ - u₂‖ :=
          (Eq.le (mul_left_comm _ _ _)).trans
            (mul_le_mul_of_nonneg_left ((u₁ - u₂).exp_neg_mul_norm_apply_le τ) (by positivity))
        refine (mul_le_mul_of_nonneg_left hpt_tot (Real.exp_nonneg _)).trans ?_
        linarith
    have hterm1 : ‖G₁_η (ExpWeightedMap.castLE hη_min.le ξ₁ -
          ExpWeightedMap.castLE hη_min.le ξ₂)‖ ≤ (1 / 8) * ‖z₁ - z₂‖ +
        (M_K * M_Fd) * |e₁ - e₂| + M_K * (M_Fd + C_L * r_star) * ‖u₁ - u₂‖ := by
      refine ((G₁_η.le_opNorm _).trans (mul_le_mul
        (hGu_spec y₁ hy₁ e₁ he₁ z₁ η_min hη_Icc).1 hξ_sub_norm (norm_nonneg _)
          hMK_pos.le)).trans_eq ?_
      field_simp [hMK_pos.ne']
    have hterm2 : ‖G₁_η (expWeightedApplyCLM (add_zero η_min).le ΔA (G₂_0 ξ₂))‖ ≤
        (M_K * C_L * r_star) * ‖u₁ - u₂‖ := by
      have hG₂ξ₂ : ‖G₂_0 ξ₂‖ ≤ r_star := ((G₂_0.le_opNorm ξ₂).trans
        (mul_le_mul (hGu_spec y₂ hy₂ e₂ he₂ z₂ 0 h0_Icc).1
          (ExpWeightedMap.norm_mkOfBound_le _ _ _ _) (norm_nonneg _) hMK_pos.le)).trans_eq
        (mul_div_cancel₀ r_star hMK_pos.ne')
      have happ_le : ‖expWeightedApplyCLM (add_zero η_min).le ΔA (G₂_0 ξ₂)‖ ≤
          (C_L * ‖u₁ - u₂‖) * r_star := ExpWeightedMap.norm_le.2 fun τ ↦ by
        rw [expWeightedApplyCLM_apply]
        have h2 : ‖G₂_0 ξ₂ τ‖ ≤ r_star :=
          (by simpa using (G₂_0 ξ₂).exp_neg_mul_norm_apply_le τ : ‖G₂_0 ξ₂ τ‖ ≤ _).trans hG₂ξ₂
        exact (((mul_le_mul_of_nonneg_left (((ΔA τ).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))) (Real.exp_nonneg _)).trans_eq
            (mul_assoc _ _ _).symm).trans (mul_le_mul_of_nonneg_right (hΔA_bd τ) hr_star.le))
      exact ((G₁_η.le_opNorm _).trans (mul_le_mul (hGu_spec y₁ hy₁ e₁ he₁ z₁ η_min hη_Icc).1
        happ_le (norm_nonneg _) hMK_pos.le)).trans_eq (by ring)
    rw [hsplit_T]
    exact (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))
  have hT_contr : ∀ y (hy : y ∈ W_outer) e (he : e ∈ Icc (-e_max) e_max),
      ∀ z₁ ∈ K_ball, ∀ z₂ ∈ K_ball,
      ‖T_fast y hy e he z₁ - T_fast y hy e he z₂‖ ≤ (1 / 2) * ‖z₁ - z₂‖ := by
    intro y hy e he z₁ hz₁ z₂ hz₂
    have h1 := hT_diff_est y hy e he z₁ hz₁ y hy e he z₂ hz₂
    simp only [sub_self, abs_zero, mul_zero, add_zero] at h1
    have hu_le := hu_lip y y e he e he z₁ z₂
    simp only [sub_self, norm_zero, abs_zero, mul_zero, zero_add] at hu_le
    have h2 : (M_K * (M_Fd + 2 * C_L * r_star)) * ‖u_slow y e he z₁ - u_slow y e he z₂‖ ≤
        (1 / 4) * ‖z₁ - z₂‖ :=
      ((mul_le_mul_of_nonneg_left hu_le
        (show 0 ≤ M_K * (M_Fd + 2 * C_L * r_star) by positivity)).trans_eq
        (mul_assoc _ _ _).symm).trans (mul_le_mul_of_nonneg_right hκ_couple (norm_nonneg _))
    linarith [norm_nonneg (z₁ - z₂)]
  have hex_z : ∀ y (hy : y ∈ W_outer) e (he : e ∈ Icc (-e_max) e_max),
      ∃ z ∈ K_ball, T_fast y hy e he z = z ∧ ∀ w ∈ K_ball, T_fast y hy e he w = w → w = z :=
    fun y hy e he ↦ exists_unique_fixedPoint_on_isClosed hK_closed h0_mem_K
      (hT_maps y hy e he) (by norm_num) (by norm_num) (hT_contr y hy e he)
  let z_star (y : Es) (hy : y ∈ W_outer) (e : ℝ) (he : e ∈ Icc (-e_max) e_max) :=
    (hex_z y hy e he).choose
  let u_star (y : Es) (hy : y ∈ W_outer) (e : ℝ) (he : e ∈ Icc (-e_max) e_max) :=
    u_slow y e he (z_star y hy e he)
  let C_u_e : ℝ := 2 * (M_G0 + e_max * M_Gd) / η_min
  let K_coup : ℝ := M_K * (M_Fd + 2 * C_L * r_star)
  let L_z : ℝ := 2 * max (2 * K_coup) (M_K * M_Fd + K_coup * C_u_e)
  let L_lip : ℝ := max L_z (2 + C_u_e + (2 * e_max * M_Gd / η_min) * L_z)
  refine ⟨z_star, u_star, L_lip, by positivity, fun y hy e he ↦ ?_,
    fun y₁ hy₁ e₁ he₁ y₂ hy₂ e₂ he₂ ↦ ?_⟩
  · obtain ⟨hz_mem, hz_fix, hz_uniq⟩ := (hex_z y hy e he).choose_spec
    obtain ⟨hu0, hu_d, hu_diff, hu_vel, hu_conf, _⟩ := hu_props y e he (z_star y hy e he)
    have hz_d : ∀ τ : ℝ, HasDerivAt (z_star y hy e he)
        (F_raw (e, z_star y hy e he τ, u_star y hy e he τ)) τ := fun τ ↦ by
      have h0_d := (hGu_spec y hy e he (z_star y hy e he) 0 h0_Icc).2.1
        (ξ0_of y hy e he (z_star y hy e he) hz_mem) τ
      have hfun_eq : (z_star y hy e he : ℝ → Ef) =
          G_u y hy e he (z_star y hy e he) 0 h0_Icc
            (ξ0_of y hy e he (z_star y hy e he) hz_mem) := funext fun s ↦ by
        have hpt := congrArg (fun γ : ExpWeightedMap η_min Ef ↦ γ s) hz_fix.symm
        dsimp only [T_fast] at hpt
        rw [dite_pos_eq hz_mem, ExpWeightedMap.castLE_apply] at hpt
        exact hpt
      rw [hfun_eq]
      refine h0_d.congr_deriv ?_
      change L_ext (u_star y hy e he τ) (G_u y hy e he (z_star y hy e he) 0 h0_Icc
        (ξ0_of y hy e he (z_star y hy e he) hz_mem) τ) +
        (F_raw (e, z_star y hy e he τ, u_star y hy e he τ) -
          L_ext (u_star y hy e he τ) (z_star y hy e he τ)) = _
      rw [← congrFun hfun_eq τ]
      abel
    refine ⟨hz_mem, hz_d, hu0, hu_d, hu_diff, hu_vel, hu_conf hy,
      fun z u hz_b hu_0 hu_ode hz_ode ↦ ?_⟩
    have hu_eq : u = u_slow y e he z := (hu_props y e he z).2.2.2.2.2 u |>.mp ⟨hu_0, hu_ode⟩
    let z0 : ExpWeightedMap 0 Ef :=
      ExpWeightedMap.mkOfBound z (map_continuous z) r_star fun τ ↦ by simpa using hz_b τ
    have hz0_eq : z0 = G_u y hy e he z 0 h0_Icc (ξ0_of y hy e he z hz_b) :=
      (hGu_spec y hy e he z 0 h0_Icc).2.2 z0 (ξ0_of y hy e he z hz_b) |>.mp fun τ ↦ by
        refine (hz_ode τ).congr_deriv ?_
        change F_raw (e, z τ, u τ) = L_ext (u_slow y e he z τ) (z τ) +
          (F_raw (e, z τ, u_slow y e he z τ) - L_ext (u_slow y e he z τ) (z τ))
        rw [← hu_eq]
        abel
    have hz_T : T_fast y hy e he z = z := by
      rw [show T_fast y hy e he z =
        ExpWeightedMap.castLE hη_min.le (G_u y hy e he z 0 h0_Icc (ξ0_of y hy e he z hz_b))
        from dite_pos_eq hz_b _ _, ← hz0_eq]
      exact ExpWeightedMap.ext fun _ ↦ rfl
    have hzeq : z = z_star y hy e he := hz_uniq z hz_b hz_T
    exact ⟨hzeq, hu_eq.trans (congrArg (u_slow y e he) hzeq)⟩
  · obtain ⟨hz₁_mem, hz₁_fix, _⟩ := (hex_z y₁ hy₁ e₁ he₁).choose_spec
    obtain ⟨hz₂_mem, hz₂_fix, _⟩ := (hex_z y₂ hy₂ e₂ he₂).choose_spec
    let z₁ := z_star y₁ hy₁ e₁ he₁
    let z₂ := z_star y₂ hy₂ e₂ he₂
    let u₁ := u_star y₁ hy₁ e₁ he₁
    let u₂ := u_star y₂ hy₂ e₂ he₂
    have hz_est := hT_diff_est y₁ hy₁ e₁ he₁ z₁ hz₁_mem y₂ hy₂ e₂ he₂ z₂ hz₂_mem
    rw [show T_fast y₁ hy₁ e₁ he₁ z₁ = z₁ from hz₁_fix,
      show T_fast y₂ hy₂ e₂ he₂ z₂ = z₂ from hz₂_fix] at hz_est
    have h_coup_u : K_coup * ‖u₁ - u₂‖ ≤ (2 * K_coup) * ‖y₁ - y₂‖ +
        (K_coup * C_u_e) * |e₁ - e₂| + (1 / 4) * ‖z₁ - z₂‖ := by
      have hmul : K_coup * ‖u₁ - u₂‖ ≤ (2 * K_coup) * ‖y₁ - y₂‖ +
          (K_coup * C_u_e) * |e₁ - e₂| + (K_coup * (2 * e_max * M_Gd / η_min)) * ‖z₁ - z₂‖ :=
        (mul_le_mul_of_nonneg_left (hu_lip y₁ y₂ e₁ he₁ e₂ he₂ z₁ z₂) (by positivity)).trans_eq
          (by ring)
      exact hmul.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hκ_couple (norm_nonneg _)))
    have hz_half : (5 / 8 : ℝ) * ‖z₁ - z₂‖ ≤
        (2 * K_coup) * ‖y₁ - y₂‖ + (M_K * M_Fd + K_coup * C_u_e) * |e₁ - e₂| := by
      dsimp only [K_coup] at h_coup_u ⊢
      linarith
    have hz_bound : ‖z₁ - z₂‖ ≤ L_z * (‖y₁ - y₂‖ + |e₁ - e₂|) := by
      have h1 : 2 * K_coup ≤ L_z / 2 := by
        dsimp only [L_z]
        linarith [le_max_left (2 * K_coup) (M_K * M_Fd + K_coup * C_u_e)]
      have h2 : M_K * M_Fd + K_coup * C_u_e ≤ L_z / 2 := by
        dsimp only [L_z]
        linarith [le_max_right (2 * K_coup) (M_K * M_Fd + K_coup * C_u_e)]
      nlinarith [norm_nonneg (y₁ - y₂), abs_nonneg (e₁ - e₂), norm_nonneg (z₁ - z₂)]
    have hu_bound : ‖u₁ - u₂‖ ≤
        (2 + C_u_e + (2 * e_max * M_Gd / η_min) * L_z) * (‖y₁ - y₂‖ + |e₁ - e₂|) := by
      have hcz : (2 * e_max * M_Gd / η_min) * ‖z₁ - z₂‖ ≤
          ((2 * e_max * M_Gd / η_min) * L_z) * (‖y₁ - y₂‖ + |e₁ - e₂|) :=
        (mul_le_mul_of_nonneg_left hz_bound
          (show 0 ≤ 2 * e_max * M_Gd / η_min by positivity)).trans_eq (mul_assoc _ _ _).symm
      have hCue_nn : 0 ≤ C_u_e := by positivity
      have hu_est := hu_lip y₁ y₂ e₁ he₁ e₂ he₂ z₁ z₂
      nlinarith [norm_nonneg (y₁ - y₂), abs_nonneg (e₁ - e₂)]
    exact ⟨hz_bound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      hu_bound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

end CutoffAndDuhamelHelpers

section PersistingSlowManifoldTheorem

private lemma supp_fderiv_of_supp_smp {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {F : E → W}
    (hsupp : ∃ R > 0, ∀ x : E, R ≤ ‖x‖ → F x = 0) :
    ∃ R' > 0, ∀ x : E, R' ≤ ‖x‖ → fderiv ℝ F x = 0 := by
  obtain ⟨R, hR_pos, hR0⟩ := hsupp
  refine ⟨R + 1, by positivity, fun x hx ↦ ?_⟩
  have hev : F =ᶠ[𝓝 x] (0 : E → W) := Filter.eventually_of_mem
    ((isOpen_lt continuous_const continuous_norm).mem_nhds (show R < ‖x‖ by linarith))
    fun y hy ↦ hR0 y hy.le
  simpa using hev.fderiv.self_of_nhds

private lemma exists_globalized_fastLinearizer {Ef Es : Type*}
    [NormedAddCommGroup Ef] [NormedSpace ℝ Ef] [FiniteDimensional ℝ Ef]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es] [FiniteDimensional ℝ Es]
    {f : Ef → Es → ℝ → Ef} {Uf : Set Ef} {Us W_outer : Set Es} {I : Set ℝ} {h0 : Es → Ef} {r : ℕ}
    (hUf : IsOpen Uf) (hUs : IsOpen Us) (h0I : (0 : ℝ) ∈ I)
    (hW_outer_cpt : IsCompact (closure W_outer)) (hW_outer_Us : closure W_outer ⊆ Us)
    (hf : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞) (fun q : Ef × Es × ℝ ↦ f q.1 q.2.1 q.2.2)
      (Uf ×ˢ Us ×ˢ I)) (hh0 : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞) h0 Us)
    (hnh : IsNormallyHyperbolicFast f Uf Us h0) :
    ∃ (W_top : Set Es) (r_tube : ℝ) (χf : Ef → ℝ) (χ_top : Es → ℝ) (L_ext : Es → (Ef →L[ℝ] Ef)),
      IsOpen W_top ∧ closure W_outer ⊆ W_top ∧ closure W_top ⊆ Us ∧ 0 < r_tube ∧
      (∀ y ∈ closure W_top, closedBall (h0 y) (2 * r_tube) ⊆ Uf) ∧ ContDiff ℝ (⊤ : ℕ∞) χf ∧
      (∀ z, ‖z‖ ≤ 1 → χf z = 1) ∧ (∀ z, 2 ≤ ‖z‖ → χf z = 0) ∧ ContDiff ℝ (⊤ : ℕ∞) χ_top ∧
      (∀ y ∈ closure W_outer, χ_top y = 1) ∧ HasCompactSupport χ_top ∧ tsupport χ_top ⊆ W_top ∧
      (∀ δ₀ > 0, ∃ h_ref : Es → Ef, ContDiff ℝ (⊤ : ℕ∞) h_ref ∧ HasCompactSupport h_ref ∧
        ∀ y ∈ closure W_top, ‖h_ref y - h0 y‖ ≤ δ₀) ∧
      ContDiff ℝ ((r + 1 : ℕ) : WithTop ℕ∞) L_ext ∧ (∃ R > 0, ∀ y, R ≤ ‖y‖ → L_ext y = 0) ∧
      (∀ y ∈ closure W_outer, L_ext y = fderiv ℝ (fun x ↦ f x y 0) (h0 y)) ∧
      (∀ ε_lip > 0, ∃ r_cut > 0, r_cut ≤ r_tube / 16 ∧ ∀ y ∈ closure W_outer, ∀ w : Ef,
        ‖w‖ ≤ 2 * r_cut → ‖fderiv ℝ (fun x ↦ f x y 0) (h0 y + w) - L_ext y‖ ≤ ε_lip) := by
  obtain ⟨V_mid, W_top, r_tube, χ_top, χf, _, hW_top_open, hcl_Wo_Vm, hcl_Vm_Wt, hcl_Wt_Us,
    _, _, hr_tube, htube_Uf, hχ_top_cd, _, hχ_top_one_Vm, hχ_top_cpt, htsupp_top, _,
    hχf_cd, _, hχf_one, hχf_zero, _, hhref_b⟩ :=
    exists_precompact_cutoff_and_smooth_approx hUs hW_outer_cpt hW_outer_Us hUf
      hh0.continuousOn hnh.1.2.2.1
  have hχ_top_one : ∀ y ∈ closure W_outer, χ_top y = 1 :=
    fun y hy ↦ hχ_top_one_Vm y (subset_closure (hcl_Wo_Vm hy))
  let f0_xy : Ef × Es → Ef := fun p ↦ f p.1 p.2 0
  have hf0_xy : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞) f0_xy (Uf ×ˢ Us) :=
    hf.comp ((contDiff_fst.prodMk (contDiff_snd.prodMk (contDiff_const (c := (0 : ℝ))))).of_le
      (WithTop.coe_le_coe.2 le_top)).contDiffOn fun p hp ↦ ⟨hp.1, hp.2, h0I⟩
  have hf0_fd : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) (fderiv ℝ f0_xy) (Uf ×ˢ Us) :=
    hf0_xy.fderiv_of_isOpen (hUf.prod hUs) (by exact_mod_cast le_rfl)
  let preInl := (ContinuousLinearMap.compL ℝ Ef (Ef × Es) Ef).flip (ContinuousLinearMap.inl ℝ Ef Es)
  have hf0_slice : ∀ {x : Ef} {y : Es}, x ∈ Uf → y ∈ Us →
      preInl (fderiv ℝ f0_xy (x, y)) = fderiv ℝ (fun x' ↦ f x' y 0) x := fun {x y} hx hy ↦ by
    have hf0_c1 : ContDiffOn ℝ 1 f0_xy (Uf ×ˢ Us) :=
      hf0_xy.of_le (by exact_mod_cast (show 1 ≤ r + 2 by omega))
    exact (((hf0_c1.contDiffAt ((hUf.prod hUs).mem_nhds
      (show (x, y) ∈ Uf ×ˢ Us from ⟨hx, hy⟩))).differentiableAt one_ne_zero).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)).fderiv.symm
  let L_on : Es → (Ef →L[ℝ] Ef) := fun y ↦ preInl (fderiv ℝ f0_xy (h0 y, y))
  have hL_on_cd : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) L_on Us :=
    (preInl.contDiff.of_le (WithTop.coe_le_coe.2 le_top)).comp_contDiffOn
      (hf0_fd.comp ((hh0.of_le (WithTop.coe_le_coe.2 (Nat.cast_le.2 (by omega)))).prodMk
        contDiffOn_id) fun y hy ↦ ⟨hnh.1.2.2.1 y hy, hy⟩)
  obtain ⟨L_ext, hL_cd, hL_supp, hL_on_Us, _⟩ :=
    contDiff_and_zero_outside_ball_of_tsupport_subset hUs
      (hχ_top_cd.of_le (WithTop.coe_le_coe.2 le_top)) hχ_top_cpt
      (htsupp_top.trans (subset_closure.trans hcl_Wt_Us)) hL_on_cd
  have hL_on_Wo : ∀ y ∈ closure W_outer, L_ext y = fderiv ℝ (fun x ↦ f x y 0) (h0 y) :=
    fun y hy ↦ by
      rw [hL_on_Us y (hW_outer_Us hy), hχ_top_one y hy, one_smul]
      exact hf0_slice (hnh.1.2.2.1 y (hW_outer_Us hy)) (hW_outer_Us hy)
  have hcl_Wo_Wt : closure W_outer ⊆ W_top := hcl_Wo_Vm.trans (subset_closure.trans hcl_Vm_Wt)
  refine ⟨W_top, r_tube, χf, χ_top, L_ext, hW_top_open, hcl_Wo_Wt, hcl_Wt_Us, hr_tube, htube_Uf,
    hχf_cd, hχf_one, hχf_zero, hχ_top_cd, hχ_top_one, hχ_top_cpt, htsupp_top, hhref_b,
    hL_cd, hL_supp, hL_on_Wo, fun ε_lip hε_lip ↦ ?_⟩
  let K_uc : Set (Ef × Es) := closedBall (0 : Ef) r_tube ×ˢ closure W_outer
  let Ψ : Ef × Es → (Ef →L[ℝ] Ef) := fun p ↦ preInl (fderiv ℝ f0_xy (h0 p.2 + p.1, p.2)) - L_ext p.2
  have hΨ_maps : MapsTo (fun p : Ef × Es ↦ (h0 p.2 + p.1, p.2)) K_uc (Uf ×ˢ Us) := fun p hp ↦ by
    have hw_le : ‖p.1‖ ≤ r_tube := mem_closedBall_zero_iff.1 hp.1
    refine ⟨htube_Uf p.2 (subset_closure (hcl_Wo_Wt hp.2)) (mem_closedBall.2 ?_), hW_outer_Us hp.2⟩
    rw [dist_eq_norm, add_sub_cancel_left]
    linarith
  have hΨ_cont : ContinuousOn Ψ K_uc :=
    ((preInl.continuous.comp_continuousOn hf0_fd.continuousOn).comp
      ((((hh0.continuousOn.mono hW_outer_Us).comp continuousOn_snd
        fun _ hp ↦ (mem_prod.1 hp).2).add continuousOn_fst).prodMk continuousOn_snd)
      hΨ_maps).sub (hL_cd.continuous.comp continuous_snd).continuousOn
  obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.1
    (((isCompact_closedBall 0 r_tube).prod hW_outer_cpt).uniformContinuousOn_of_continuous hΨ_cont)
    ε_lip hε_lip
  let r_cut : ℝ := min (r_tube / 16) (δ_uc / 4)
  refine ⟨r_cut, lt_min (by positivity) (by positivity), min_le_left _ _, fun y hy w hw ↦ ?_⟩
  have hw_le_t : ‖w‖ ≤ r_tube := hw.trans (by linarith [min_le_left (r_tube / 16) (δ_uc / 4)])
  have hw_lt_δ : dist (w, y) ((0 : Ef), y) < δ_uc := by
    rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_left (norm_nonneg w)]
    exact hw.trans_lt (by linarith [min_le_right (r_tube / 16) (δ_uc / 4)])
  have hy_Us : y ∈ Us := hW_outer_Us hy
  have hΨ0 : Ψ (0, y) = 0 := by
    simp [Ψ, hf0_slice (hnh.1.2.2.1 y hy_Us) hy_Us, hL_on_Wo y hy]
  have hdist_le : ‖Ψ (w, y)‖ ≤ ε_lip := by
    simpa [hΨ0, dist_zero_right] using (hδ_uc (w, y) ⟨mem_closedBall_zero_iff.2 hw_le_t, hy⟩
      (0, y) ⟨mem_closedBall_self hr_tube.le, hy⟩ hw_lt_δ).le
  have hwy_Uf : h0 y + w ∈ Uf := (@hΨ_maps (w, y) ⟨mem_closedBall_zero_iff.2 hw_le_t, hy⟩).1
  simpa only [Ψ, hf0_slice hwy_Uf hy_Us] using hdist_le

private lemma exists_globalized_modified_fields {Ef Es : Type*}
    [NormedAddCommGroup Ef] [NormedSpace ℝ Ef] [FiniteDimensional ℝ Ef]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es]
    {f : Ef → Es → ℝ → Ef} {g : Ef → Es → ℝ → Es} {Uf : Set Ef} {Us W_outer W_top : Set Es}
    {I : Set ℝ} {h0 h_ref : Es → Ef} {χf : Ef → ℝ} {χ_top : Es → ℝ} {r_tube r_cut : ℝ} {r : ℕ}
    (hUf : IsOpen Uf) (hW_top_open : IsOpen W_top) (hcl_Wt_Us : closure W_top ⊆ Us)
    (hI : IsOpen I) (h0I : (0 : ℝ) ∈ I)
    (hf : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞) (fun q : Ef × Es × ℝ ↦ f q.1 q.2.1 q.2.2)
      (Uf ×ˢ Us ×ˢ I))
    (hg : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞) (fun q : Ef × Es × ℝ ↦ g q.1 q.2.1 q.2.2)
      (Uf ×ˢ Us ×ˢ I)) (htube_Uf : ∀ y ∈ closure W_top, closedBall (h0 y) (2 * r_tube) ⊆ Uf)
    (hχf_cd : ContDiff ℝ (⊤ : ℕ∞) χf) (hχf_one : ∀ z, ‖z‖ ≤ 1 → χf z = 1)
    (hχf_zero : ∀ z, 2 ≤ ‖z‖ → χf z = 0) (hχ_top_cd : ContDiff ℝ (⊤ : ℕ∞) χ_top)
    (hχ_top_one : ∀ y ∈ closure W_outer, χ_top y = 1) (hχ_top_cpt : HasCompactSupport χ_top)
    (htsupp_top : tsupport χ_top ⊆ W_top) (hr_cut_pos : 0 < r_cut) (hr_cut_le : r_cut ≤ r_tube / 4)
    (hhref_cd : ContDiff ℝ (⊤ : ℕ∞) h_ref)
    (hhref_dist : ∀ y ∈ closure W_top, ‖h_ref y - h0 y‖ ≤ r_cut) :
    ∃ (ε_I : ℝ) (F_raw : ℝ × Ef × Es → Ef) (G_inner : ℝ × Ef × Es → Es),
      0 < ε_I ∧ closedBall (0 : ℝ) (2 * ε_I) ⊆ I ∧ ContDiff ℝ ((r + 2 : ℕ) : WithTop ℕ∞) F_raw ∧
      (∃ R > 0, ∀ q, R ≤ ‖q‖ → F_raw q = 0) ∧ ContDiff ℝ ((r + 2 : ℕ) : WithTop ℕ∞) G_inner ∧
      (∃ R > 0, ∀ q, R ≤ ‖q‖ → G_inner q = 0) ∧
      (∀ e : ℝ, |e| ≤ ε_I → ∀ y ∈ closure W_outer, ∀ z : Ef, ‖z‖ ≤ r_cut →
        F_raw (e, z, y) = f (h_ref y + z) y e - e • fderiv ℝ h_ref y (g (h_ref y + z) y e) ∧
        G_inner (e, z, y) = g (h_ref y + z) y e) := by
  obtain ⟨r_I, hr_I_pos, hr_I_sub⟩ := Metric.isOpen_iff.1 hI 0 h0I
  let ε_I : ℝ := r_I / 3
  have hε_I_def : ε_I = r_I / 3 := rfl
  have hε_I_pos : 0 < ε_I := by positivity
  have hε_I_sub : closedBall (0 : ℝ) (2 * ε_I) ⊆ I := fun e he ↦
    hr_I_sub (mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 he) (by linarith)))
  let b_I : ContDiffBump (0 : ℝ) := ⟨ε_I, 2 * ε_I, hε_I_pos, by linarith⟩
  let U_3 : Set (ℝ × Ef × Es) := {q | h_ref q.2.2 + q.2.1 ∈ Uf ∧ q.2.2 ∈ W_top ∧ q.1 ∈ I}
  have hU_3_open : IsOpen U_3 :=
    (hUf.preimage ((hhref_cd.continuous.comp (continuous_snd.comp continuous_snd)).add
      (continuous_fst.comp continuous_snd))).inter
      ((hW_top_open.preimage (continuous_snd.comp continuous_snd)).inter
        (hI.preimage continuous_fst))
  let coord3 : ℝ × Ef × Es → Ef × Es × ℝ := fun q ↦ (h_ref q.2.2 + q.2.1, q.2.2, q.1)
  have hcoord3_cd : ContDiff ℝ ((r + 2 : ℕ) : WithTop ℕ∞) coord3 :=
    (((hhref_cd.comp (contDiff_snd.comp contDiff_snd)).add (contDiff_fst.comp contDiff_snd)).prodMk
      ((contDiff_snd.comp contDiff_snd).prodMk contDiff_fst)).of_le (WithTop.coe_le_coe.2 le_top)
  have hmaps3 : MapsTo coord3 U_3 (Uf ×ˢ Us ×ˢ I) := fun q hq ↦
    ⟨hq.1, hcl_Wt_Us (subset_closure hq.2.1), hq.2.2⟩
  let G_on : ℝ × Ef × Es → Es := fun q ↦ g (h_ref q.2.2 + q.2.1) q.2.2 q.1
  have hG_on_cd : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞) G_on U_3 :=
    hg.comp hcoord3_cd.contDiffOn hmaps3
  have hdhref_cd : ContDiff ℝ ((r + 2 : ℕ) : WithTop ℕ∞) (fderiv ℝ h_ref) :=
    (hhref_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).of_le (WithTop.coe_le_coe.2 le_top)
  let F_on : ℝ × Ef × Es → Ef :=
    fun q ↦ f (h_ref q.2.2 + q.2.1) q.2.2 q.1 - q.1 • fderiv ℝ h_ref q.2.2 (G_on q)
  have hF_on_cd : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞) F_on U_3 :=
    (hf.comp hcoord3_cd.contDiffOn hmaps3).sub (contDiffOn_fst.smul
      (((hdhref_cd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn).clm_apply hG_on_cd))
  let φ₃ : ℝ × Ef × Es → ℝ := fun q ↦ b_I q.1 * χf (r_cut⁻¹ • q.2.1) * χ_top q.2.2
  have hφ₃_cd : ContDiff ℝ ((r + 2 : ℕ) : WithTop ℕ∞) φ₃ :=
    (((b_I.contDiff (n := (⊤ : ℕ∞))).comp contDiff_fst).mul
      (hχf_cd.comp (contDiff_const.smul (contDiff_fst.comp contDiff_snd)))
      |>.mul (hχ_top_cd.comp (contDiff_snd.comp contDiff_snd))).of_le
      (WithTop.coe_le_coe.2 le_top)
  let K₃ : Set (ℝ × Ef × Es) :=
    closedBall (0 : ℝ) (2 * ε_I) ×ˢ (closedBall (0 : Ef) (2 * r_cut) ×ˢ tsupport χ_top)
  have hK₃_cpt : IsCompact K₃ :=
    (isCompact_closedBall 0 (2 * ε_I)).prod ((isCompact_closedBall 0 (2 * r_cut)).prod hχ_top_cpt)
  have hsupp_φ₃ : Function.support φ₃ ⊆ K₃ := fun q hq ↦ by
    have h1 : b_I q.1 ≠ 0 := fun h0 ↦ hq (by simp [φ₃, h0])
    have h2 : χf (r_cut⁻¹ • q.2.1) ≠ 0 := fun h0 ↦ hq (by simp [φ₃, h0])
    have h3 : χ_top q.2.2 ≠ 0 := fun h0 ↦ hq (by simp [φ₃, h0])
    have hlt_e : dist q.1 0 < 2 * ε_I := by
      by_contra hge
      exact h1 (b_I.zero_of_le_dist (not_lt.1 hge))
    have hlt_z : ‖r_cut⁻¹ • q.2.1‖ < 2 := by
      by_contra hge
      exact h2 (hχf_zero _ (not_lt.1 hge))
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_cut_pos.le)] at hlt_z
    exact ⟨mem_closedBall.2 hlt_e.le, mem_closedBall_zero_iff.2
      (((inv_mul_lt_iff₀ hr_cut_pos).1 hlt_z).le.trans_eq (mul_comm _ _)),
      subset_tsupport _ (Function.mem_support.2 h3)⟩
  have hK₃_sub : K₃ ⊆ U_3 := fun q hq ↦ by
    have hy_Wt : q.2.2 ∈ W_top := htsupp_top hq.2.2
    have hdist := hhref_dist q.2.2 (subset_closure hy_Wt)
    have hz_le : ‖q.2.1‖ ≤ 2 * r_cut := mem_closedBall_zero_iff.1 hq.2.1
    refine ⟨htube_Uf q.2.2 (subset_closure hy_Wt) (mem_closedBall.2 ?_), hy_Wt, hε_I_sub hq.1⟩
    rw [dist_eq_norm,
      show h_ref q.2.2 + q.2.1 - h0 q.2.2 = (h_ref q.2.2 - h0 q.2.2) + q.2.1 by abel]
    exact (norm_add_le _ _).trans (by linarith)
  have hφ₃_cpt : HasCompactSupport φ₃ :=
    HasCompactSupport.of_support_subset_isCompact hK₃_cpt hsupp_φ₃
  have htsupp_φ₃ : tsupport φ₃ ⊆ U_3 := (closure_minimal hsupp_φ₃ hK₃_cpt.isClosed).trans hK₃_sub
  obtain ⟨F_raw, hF_cd, hF_supp, hF_on, _⟩ :=
    contDiff_and_zero_outside_ball_of_tsupport_subset hU_3_open hφ₃_cd hφ₃_cpt htsupp_φ₃ hF_on_cd
  obtain ⟨G_inner, hG_cd, hG_supp, hG_on, _⟩ :=
    contDiff_and_zero_outside_ball_of_tsupport_subset hU_3_open hφ₃_cd hφ₃_cpt htsupp_φ₃ hG_on_cd
  refine ⟨ε_I, F_raw, G_inner, hε_I_pos, hε_I_sub, hF_cd, hF_supp, hG_cd, hG_supp,
    fun e he y hy z hz ↦ ?_⟩
  have hone_ne : χ_top y ≠ 0 := (hχ_top_one y hy) ▸ one_ne_zero
  have he2 : dist e 0 ≤ 2 * ε_I := by simpa [dist_zero_right] using he.trans (by linarith)
  have hq_K : (e, z, y) ∈ K₃ := ⟨mem_closedBall.2 he2, mem_closedBall_zero_iff.2 (by linarith),
    subset_tsupport _ (Function.mem_support.2 hone_ne)⟩
  have hb1 : b_I e = 1 :=
    b_I.one_of_mem_closedBall (mem_closedBall.2 (by simpa [dist_zero_right] using he))
  have hχz1 : χf (r_cut⁻¹ • z) = 1 := hχf_one _ (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_cut_pos.le)]
    exact (inv_mul_le_iff₀ hr_cut_pos).2 (by linarith))
  have hφ1 : φ₃ (e, z, y) = 1 := by simp [φ₃, hb1, hχz1, hχ_top_one y hy]
  rw [hF_on (e, z, y) (hK₃_sub hq_K), hG_on (e, z, y) (hK₃_sub hq_K), hφ1, one_smul, one_smul]
  exact ⟨rfl, rfl⟩

private lemma exists_small_emax
    {ε_I M_K r_star c_slow η_min M_F2 M_Fd M_G0 M_Gd C_L : ℝ}
    (hε_I : 0 < ε_I) (hMK : 1 ≤ M_K) (hr_star : 0 < r_star) (hc_slow : 0 < c_slow)
    (hη_min : 0 < η_min) (hMF2 : 0 ≤ M_F2) (hMFd : 0 ≤ M_Fd) (hMG0 : 0 ≤ M_G0)
    (hMGd : 0 ≤ M_Gd) (hCL : 0 ≤ C_L) :
    ∃ e_max > 0, e_max ≤ ε_I ∧ e_max * M_F2 ≤ 1 / (16 * M_K) ∧
      e_max * M_Fd ≤ r_star / (4 * M_K) ∧ e_max * M_G0 ≤ c_slow ∧
      (1 / η_min) * (4 * M_K * (M_Fd + 1)) * e_max * M_Gd ≤ 1 / 4 ∧
      (1 / η_min) * e_max * M_Gd ≤ 1 / 4 ∧
      M_K * (M_Fd + 2 * C_L * r_star) * (2 * e_max * M_Gd / η_min) ≤ 1 / 4 := by
  let K_c : ℝ := M_K * (M_Fd + 2 * C_L * r_star) + 1
  have hKc_pos : 0 < K_c := by positivity
  let e₂ : ℝ := (1 / (16 * M_K)) / (M_F2 + 1)
  let e₃ : ℝ := (r_star / (4 * M_K)) / (M_Fd + 1)
  let e₄ : ℝ := c_slow / (M_G0 + 1)
  let e₅ : ℝ := (1 / 4) / ((1 / η_min) * (4 * M_K * (M_Fd + 1)) * (M_Gd + 1))
  let e₆ : ℝ := (1 / 4) / (K_c * (2 * (M_Gd + 1) / η_min))
  obtain ⟨e_max, he_def⟩ : ∃ e_max : ℝ,
      e_max = min ε_I (min e₂ (min e₃ (min e₄ (min e₅ e₆)))) := ⟨_, rfl⟩
  have he_pos : 0 < e_max := he_def ▸ lt_min hε_I (lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))
  have hm : e_max ≤ min e₂ (min e₃ (min e₄ (min e₅ e₆))) := he_def.le.trans (min_le_right _ _)
  have he1 : e_max ≤ ε_I := he_def.le.trans (min_le_left _ _)
  have he2 : e_max ≤ e₂ := hm.trans (min_le_left _ _)
  have he3 : e_max ≤ e₃ := hm.trans ((min_le_right _ _).trans (min_le_left _ _))
  have he4 : e_max ≤ e₄ := hm.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have he5 : e_max ≤ e₅ := hm.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have he6 : e_max ≤ e₆ := hm.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  have hb5 : (1 / η_min) * (4 * M_K * (M_Fd + 1)) * e_max * M_Gd ≤ 1 / 4 := by
    have h1 := (le_div_iff₀ (show 0 < (1 / η_min) * (4 * M_K * (M_Fd + 1)) * (M_Gd + 1) by
      positivity)).1 he5
    nlinarith [show 0 ≤ (1 / η_min) * (4 * M_K * (M_Fd + 1)) * e_max by positivity]
  have hb6 : M_K * (M_Fd + 2 * C_L * r_star) * (2 * e_max * M_Gd / η_min) ≤ 1 / 4 := by
    have h1 := (le_div_iff₀ (show 0 < K_c * (2 * (M_Gd + 1) / η_min) by positivity)).1 he6
    have hA : M_K * (M_Fd + 2 * C_L * r_star) ≤ K_c := le_add_of_nonneg_right zero_le_one
    have hB : 2 * e_max * M_Gd / η_min ≤ e_max * (2 * (M_Gd + 1) / η_min) := by
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hη_min]
      nlinarith [he_pos.le]
    exact ((mul_le_mul hA hB (by positivity) hKc_pos.le).trans_eq (mul_left_comm _ _ _)).trans h1
  refine ⟨e_max, he_pos, he1, ?_, ?_, ?_, hb5, ?_, hb6⟩
  · nlinarith [(le_div_iff₀ (show 0 < M_F2 + 1 by positivity)).1 he2]
  · nlinarith [(le_div_iff₀ (show 0 < M_Fd + 1 by positivity)).1 he3]
  · nlinarith [(le_div_iff₀ (show 0 < M_G0 + 1 by positivity)).1 he4]
  · nlinarith [show 1 ≤ 4 * M_K * (M_Fd + 1) by nlinarith,
      show 0 ≤ (1 / η_min) * e_max * M_Gd by positivity]

private lemma modified_fastRemainder_bounds {Ef Es : Type*} [NormedAddCommGroup Ef]
    [NormedSpace ℝ Ef] [NormedAddCommGroup Es] [NormedSpace ℝ Es]
    {f : Ef → Es → ℝ → Ef} {g : Ef → Es → ℝ → Es} {Uf : Set Ef} {Us W_outer W_top : Set Es}
    {I : Set ℝ} {h0 h_ref : Es → Ef} {L_ext : Es → (Ef →L[ℝ] Ef)} {F_raw : ℝ × Ef × Es → Ef}
    {r_tube r_cut δ₀ ε_I e_max M_K M_L0 M_Fd M_F2 : ℝ} {r : ℕ}
    (hUf : IsOpen Uf) (hUs : IsOpen Us) (hI : IsOpen I) (h0I : (0 : ℝ) ∈ I)
    (hcl_Wo_Wt : closure W_outer ⊆ W_top) (hcl_Wt_Us : closure W_top ⊆ Us)
    (hf : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞) (fun q : Ef × Es × ℝ ↦ f q.1 q.2.1 q.2.2)
      (Uf ×ˢ Us ×ˢ I)) (hnh : IsNormallyHyperbolicFast f Uf Us h0)
    (htube_Uf : ∀ y ∈ closure W_top, closedBall (h0 y) (2 * r_tube) ⊆ Uf)
    (hr_cut_pos : 0 < r_cut) (hr_cut_le16 : r_cut ≤ r_tube / 16)
    (hrcut_bd : ∀ y ∈ closure W_outer, ∀ w, ‖w‖ ≤ 2 * r_cut →
      ‖fderiv ℝ (fun x ↦ f x y 0) (h0 y + w) - L_ext y‖ ≤ 1 / (16 * M_K))
    (hδ₀_le4 : δ₀ ≤ r_cut / 4) (hδ₀_ML : δ₀ ≤ (r_cut / 2) / (4 * M_K * (M_L0 + 1)))
    (hhref_dist : ∀ y ∈ closure W_top, ‖h_ref y - h0 y‖ ≤ δ₀) (hε_I_pos : 0 < ε_I)
    (hF_on0 : ∀ e, |e| ≤ ε_I → ∀ y ∈ closure W_outer, ∀ z, ‖z‖ ≤ r_cut →
      F_raw (e, z, y) = f (h_ref y + z) y e - e • fderiv ℝ h_ref y (g (h_ref y + z) y e))
    (hMK : 1 ≤ M_K) (hML0 : 0 ≤ M_L0) (hL_norm : ∀ y, ‖L_ext y‖ ≤ M_L0)
    (hF_c1 : ContDiff ℝ 1 F_raw) (hFd_diff : Differentiable ℝ (fderiv ℝ F_raw))
    (hMFd : 0 ≤ M_Fd) (hFd_bd : ∀ q, ‖fderiv ℝ F_raw q‖ ≤ M_Fd) (hMF2 : 0 ≤ M_F2)
    (hF2_bd : ∀ q, ‖fderiv ℝ (fderiv ℝ F_raw) q‖ ≤ M_F2)
    (he_MF2 : e_max * M_F2 ≤ 1 / (16 * M_K)) (he_MFd : e_max * M_Fd ≤ (r_cut / 2) / (4 * M_K)) :
    (∀ e ∈ Icc (-e_max) e_max, ∀ y ∈ W_outer, ∀ z, ‖z‖ ≤ r_cut / 2 →
      ‖fderiv ℝ (fun z' ↦ F_raw (e, z', y) - L_ext y z') z‖ ≤ 1 / (8 * M_K)) ∧
    (∀ e ∈ Icc (-e_max) e_max, ∀ y ∈ W_outer, ∀ z₁ z₂, ‖z₁‖ ≤ r_cut / 2 → ‖z₂‖ ≤ r_cut / 2 →
      ‖(F_raw (e, z₁, y) - L_ext y z₁) - (F_raw (e, z₂, y) - L_ext y z₂)‖ ≤
        (1 / (8 * M_K)) * ‖z₁ - z₂‖) ∧
    (∀ e ∈ Icc (-e_max) e_max, ∀ y ∈ W_outer, ∀ z, ‖z‖ ≤ r_cut / 2 →
      ‖F_raw (e, z, y) - L_ext y z‖ ≤ (r_cut / 2) / M_K) := by
  have hMK_pos : 0 < M_K := zero_lt_one.trans_le hMK
  have hr_star_pos : 0 < r_cut / 2 := by positivity
  have hFd_lip : ∀ q₁ q₂ : ℝ × Ef × Es, ‖fderiv ℝ F_raw q₁ - fderiv ℝ F_raw q₂‖ ≤
      M_F2 * ‖q₁ - q₂‖ := fun q₁ q₂ ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun q _ ↦ hFd_diff q)
      (fun q _ ↦ hF2_bd q) (mem_univ q₂) (mem_univ q₁)
  have hF_lip : ∀ q₁ q₂ : ℝ × Ef × Es, ‖F_raw q₁ - F_raw q₂‖ ≤ M_Fd * ‖q₁ - q₂‖ := fun q₁ q₂ ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun q _ ↦ hF_c1.differentiable one_ne_zero q) (fun q _ ↦ hFd_bd q) (mem_univ q₂)
      (mem_univ q₁)
  let inr_z : Ef →L[ℝ] ℝ × Ef × Es :=
    (0 : Ef →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ Ef).prod (0 : Ef →L[ℝ] Es))
  have hinr_z_norm : ∀ v : Ef, ‖inr_z v‖ = ‖v‖ := fun v ↦ by
    change max ‖(0 : ℝ)‖ (max ‖v‖ ‖(0 : Es)‖) = ‖v‖
    simp
  have hR_zd : ∀ e ∈ Icc (-e_max) e_max, ∀ y ∈ W_outer, ∀ z : Ef, ‖z‖ ≤ r_cut / 2 →
      ‖fderiv ℝ (fun z' ↦ F_raw (e, z', y) - L_ext y z') z‖ ≤ 1 / (8 * M_K) := by
    intro e he y hy z hz
    have hy_cl : y ∈ closure W_outer := subset_closure hy
    have hy_Wt : y ∈ closure W_top := subset_closure (hcl_Wo_Wt hy_cl)
    have hy_Us : y ∈ Us := hcl_Wt_Us hy_Wt
    have hslice : ∀ e' : ℝ, HasFDerivAt (fun z' : Ef ↦ F_raw (e', z', y))
        ((fderiv ℝ F_raw (e', z, y)).comp inr_z) z := fun e' ↦
      (hF_c1.differentiable one_ne_zero (e', z, y)).hasFDerivAt.comp z
        ((hasFDerivAt_const e' z).prodMk ((hasFDerivAt_id z).prodMk (hasFDerivAt_const y z)))
    have hfd_R : fderiv ℝ (fun z' ↦ F_raw (e, z', y) - L_ext y z') z =
        ((fderiv ℝ F_raw (e, z, y)).comp inr_z - (fderiv ℝ F_raw (0, z, y)).comp inr_z) +
          ((fderiv ℝ F_raw (0, z, y)).comp inr_z - L_ext y) := by
      have hsub_d := ((hslice e).sub (L_ext y).hasFDerivAt).fderiv
      change fderiv ℝ (fun z' ↦ F_raw (e, z', y) - L_ext y z') z = _ at hsub_d
      rw [hsub_d]
      abel
    have hdiff_e : ‖(fderiv ℝ F_raw (e, z, y)).comp inr_z -
        (fderiv ℝ F_raw (0, z, y)).comp inr_z‖ ≤ 1 / (16 * M_K) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      change ‖(fderiv ℝ F_raw (e, z, y) - fderiv ℝ F_raw (0, z, y)) (inr_z v)‖ ≤ _
      have hq : ‖(e, z, y) - (0, z, y)‖ ≤ e_max :=
        (by simp : ‖(e, z, y) - (0, z, y)‖ ≤ |e|).trans (abs_le.2 he)
      have hDF := (hFd_lip _ _).trans
        (((mul_le_mul_of_nonneg_left hq hMF2).trans_eq (mul_comm _ _)).trans he_MF2)
      exact (((fderiv ℝ F_raw (e, z, y) - fderiv ℝ F_raw (0, z, y)).le_opNorm _).trans
        (by rw [hinr_z_norm])).trans (mul_le_mul_of_nonneg_right hDF (norm_nonneg v))
    let w : Ef := h_ref y - h0 y + z
    have hw_le : ‖w‖ ≤ 2 * r_cut :=
      (norm_add_le _ _).trans (by linarith [(hhref_dist y hy_Wt).trans hδ₀_le4])
    have h0_eq : (fderiv ℝ F_raw (0, z, y)).comp inr_z = fderiv ℝ (fun x ↦ f x y 0) (h0 y + w) := by
      have hev : (fun z' : Ef ↦ F_raw (0, z', y)) =ᶠ[𝓝 z] (fun z' ↦ f (h_ref y + z') y 0) := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr_star_pos)] with z' hz'
        have hz'_lt : ‖z' - z‖ < r_cut / 2 := by simpa [mem_ball, dist_eq_norm] using hz'
        simpa using hF_on0 0 (by simp [hε_I_pos.le]) y hy_cl z'
          (by linarith [norm_sub_norm_le z' z])
      have hx_Uf : h0 y + w ∈ Uf := htube_Uf y hy_Wt (mem_closedBall.2 ((dist_eq_norm _ _).trans_le
        ((congrArg norm (add_sub_cancel_left (h0 y) w)).le.trans (by linarith))))
      have hf_c1 : ContDiffOn ℝ 1 (fun q : Ef × Es × ℝ ↦ f q.1 q.2.1 q.2.2) (Uf ×ˢ Us ×ˢ I) :=
        hf.of_le (by exact_mod_cast (show 1 ≤ r + 2 by omega))
      have hf_at := (hf_c1.contDiffAt ((hUf.prod (hUs.prod hI)).mem_nhds
        (show (h0 y + w, y, (0 : ℝ)) ∈ Uf ×ˢ Us ×ˢ I from ⟨hx_Uf, hy_Us, h0I⟩)))
        |>.differentiableAt one_ne_zero
      have hd_fx : DifferentiableAt ℝ (fun x : Ef ↦ f x y 0) (h0 y + w) :=
        show DifferentiableAt ℝ ((fun q : Ef × Es × ℝ ↦ f q.1 q.2.1 q.2.2) ∘
          fun x : Ef ↦ (x, y, (0 : ℝ))) (h0 y + w) from hf_at.comp (h0 y + w)
            ((differentiableAt_id (𝕜 := ℝ)).prodMk
              ((differentiableAt_const y).prodMk (differentiableAt_const (0 : ℝ))))
      have hd_rhs : HasFDerivAt (fun z' : Ef ↦ f (h_ref y + z') y 0)
          (fderiv ℝ (fun x ↦ f x y 0) (h0 y + w)) z := by
        have h1 := (show HasFDerivAt (fun x ↦ f x y 0) (fderiv ℝ (fun x ↦ f x y 0) (h0 y + w))
          (h_ref y + z) from (show h_ref y + z = h0 y + (h_ref y - h0 y + z) by abel) ▸
            hd_fx.hasFDerivAt).comp z ((hasFDerivAt_id z).const_add (h_ref y))
        simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using h1
      exact ((hslice 0).congr_of_eventuallyEq hev.symm).unique hd_rhs
    have hdiff_0 : ‖(fderiv ℝ F_raw (0, z, y)).comp inr_z - L_ext y‖ ≤ 1 / (16 * M_K) :=
      h0_eq.symm ▸ hrcut_bd y hy_cl w hw_le
    have h16 : 1 / (16 * M_K) + 1 / (16 * M_K) = 1 / (8 * M_K) := by ring
    rw [hfd_R]
    exact (norm_add_le _ _).trans (by linarith)
  have hR_zl : ∀ e ∈ Icc (-e_max) e_max, ∀ y ∈ W_outer, ∀ z₁ z₂ : Ef,
      ‖z₁‖ ≤ r_cut / 2 → ‖z₂‖ ≤ r_cut / 2 →
      ‖(F_raw (e, z₁, y) - L_ext y z₁) - (F_raw (e, z₂, y) - L_ext y z₂)‖ ≤
        (1 / (8 * M_K)) * ‖z₁ - z₂‖ :=
    fun e he y hy z₁ z₂ hz₁ hz₂ ↦ (convex_closedBall (0 : Ef) (r_cut / 2))
      |>.norm_image_sub_le_of_norm_fderiv_le
      (fun z' _ ↦ ((hF_c1.differentiable one_ne_zero (e, z', y)).comp z'
        ((differentiableAt_const e).prodMk (differentiableAt_id.prodMk
          (differentiableAt_const y)))).sub (L_ext y).differentiableAt)
      (fun z' hz' ↦ hR_zd e he y hy z' (mem_closedBall_zero_iff.1 hz'))
      (mem_closedBall_zero_iff.2 hz₂) (mem_closedBall_zero_iff.2 hz₁)
  refine ⟨hR_zd, hR_zl, fun e he y hy z hz ↦ ?_⟩
  have hy_cl : y ∈ closure W_outer := subset_closure hy
  have hy_Wt : y ∈ closure W_top := subset_closure (hcl_Wo_Wt hy_cl)
  let z₂ : Ef := h0 y - h_ref y
  have hz₂_δ : ‖z₂‖ ≤ δ₀ := (norm_sub_rev (h0 y) (h_ref y)).trans_le (hhref_dist y hy_Wt)
  have hz₂_star : ‖z₂‖ ≤ r_cut / 2 := hz₂_δ.trans (hδ₀_le4.trans (by linarith))
  have hF0_z₂ : F_raw (0, z₂, y) = 0 := by
    rw [hF_on0 0 (by simp [hε_I_pos.le]) y hy_cl z₂ (hz₂_star.trans (by linarith)),
      zero_smul, sub_zero, show h_ref y + z₂ = h0 y from add_sub_cancel _ _]
    exact hnh.1.2.2.2 y (hcl_Wt_Us hy_Wt)
  have hFe_z₂ : ‖F_raw (e, z₂, y)‖ ≤ (r_cut / 2) / (4 * M_K) := by
    have hq : ‖(e, z₂, y) - (0, z₂, y)‖ ≤ e_max :=
      (by simp : ‖(e, z₂, y) - (0, z₂, y)‖ ≤ |e|).trans (abs_le.2 he)
    have hlip := (hF_lip (e, z₂, y) (0, z₂, y)).trans
      (((mul_le_mul_of_nonneg_left hq hMFd).trans_eq (mul_comm _ _)).trans he_MFd)
    simpa [hF0_z₂] using hlip
  have hLz₂ : ‖L_ext y z₂‖ ≤ (r_cut / 2) / (4 * M_K) := by
    have h1 : ‖L_ext y z₂‖ ≤ δ₀ * (M_L0 + 1) :=
      ((L_ext y).le_opNorm z₂).trans ((mul_le_mul (hL_norm y) hz₂_δ (norm_nonneg _) hML0).trans
        (by nlinarith [norm_nonneg z₂]))
    exact h1.trans ((le_div_iff₀ (show 0 < M_L0 + 1 by positivity)).1
      (hδ₀_ML.trans_eq (div_mul_eq_div_div (r_cut / 2) (4 * M_K) (M_L0 + 1))))
  have hdiff_zz₂ : ‖(F_raw (e, z, y) - L_ext y z) - (F_raw (e, z₂, y) - L_ext y z₂)‖ ≤
      (r_cut / 2) / (4 * M_K) := by
    have hzz₂ : ‖z - z₂‖ ≤ 2 * (r_cut / 2) := (norm_sub_le z z₂).trans (by linarith)
    refine (hR_zl e he y hy z z₂ hz hz₂_star).trans
      ((mul_le_mul_of_nonneg_left hzz₂ (by positivity)).trans_eq ?_)
    field_simp [hMK_pos.ne']
    ring
  have htri : ‖F_raw (e, z, y) - L_ext y z‖ ≤
      ‖(F_raw (e, z, y) - L_ext y z) - (F_raw (e, z₂, y) - L_ext y z₂)‖ +
        ‖F_raw (e, z₂, y)‖ + ‖L_ext y z₂‖ := by
    calc ‖F_raw (e, z, y) - L_ext y z‖
        = ‖((F_raw (e, z, y) - L_ext y z) - (F_raw (e, z₂, y) - L_ext y z₂)) +
            (F_raw (e, z₂, y) - L_ext y z₂)‖ := congrArg norm (by abel)
      _ ≤ ‖(F_raw (e, z, y) - L_ext y z) - (F_raw (e, z₂, y) - L_ext y z₂)‖ +
            ‖F_raw (e, z₂, y) - L_ext y z₂‖ := norm_add_le _ _
      _ ≤ _ := by linarith [norm_sub_le (F_raw (e, z₂, y)) (L_ext y z₂)]
  have hsum : 3 * ((r_cut / 2) / (4 * M_K)) ≤ (r_cut / 2) / M_K := by
    rw [show 3 * ((r_cut / 2) / (4 * M_K)) = (3 / 4) * ((r_cut / 2) / M_K) by ring]
    nlinarith [div_pos hr_star_pos hMK_pos]
  linarith

/-- **Persistence and $C^{r+2}$ regularity of normally hyperbolic Fenichel slow manifolds**:
given $C^{r+2}$ slow-fast vector fields `f, g` (`1 ≤ r`), a $C^{r+2}$ normally hyperbolic critical
manifold `h0` over `Us`, and a compact `Ks ⊆ Us`, there exist precompact open `Vs ⊆ closure Vs ⊆
Ws ⊆ Us`, `ε₀ > 0`, `C₀ ≥ 0`, and `h : Es → ℝ → Ef` satisfying `IsPersistingSlowManifold` with
full `ContDiffOn ℝ (r + 2)` joint smoothness on `Ws ×ˢ Metric.ball 0 ε₀`. -/
theorem exists_isPersistingSlowManifold_and_contDiff_succ
    {Ef Es : Type*}
    [NormedAddCommGroup Ef] [NormedSpace ℝ Ef] [FiniteDimensional ℝ Ef]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es] [FiniteDimensional ℝ Es]
    {f : Ef → Es → ℝ → Ef} {g : Ef → Es → ℝ → Es}
    {Uf : Set Ef} {Us Ks : Set Es} {I : Set ℝ} {h0 : Es → Ef} {r : ℕ} (hr : 1 ≤ r)
    (hUf : IsOpen Uf) (hUs : IsOpen Us) (hI : IsOpen I) (h0I : (0 : ℝ) ∈ I)
    (hKs_comp : IsCompact Ks) (hKs_sub : Ks ⊆ Us)
    (hf : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : Ef × Es × ℝ ↦ f q.1 q.2.1 q.2.2) (Uf ×ˢ Us ×ˢ I))
    (hg : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun q : Ef × Es × ℝ ↦ g q.1 q.2.1 q.2.2) (Uf ×ˢ Us ×ˢ I))
    (hh0 : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞) h0 Us)
    (hnh : IsNormallyHyperbolicFast f Uf Us h0) :
    ∃ (Vs Ws : Set Es) (ε₀ C₀ : ℝ) (h : Es → ℝ → Ef),
      IsCompact (closure Vs) ∧ closure Vs ⊆ Ws ∧ IsOpen Ws ∧ Ws ⊆ Us ∧
      IsPersistingSlowManifold f g Uf Us Ks I h0 r Vs ε₀ C₀ h ∧
      ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
        (fun p : Es × ℝ ↦ h p.1 p.2) (Ws ×ˢ Metric.ball 0 ε₀) := by
  classical
  obtain ⟨Vs, Ws0, _, _, _, hVs_open, _, hKs_Vs, hcl_Vs_Ws0, hcl_Ws0_Us, hVs_cpt, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _⟩ := exists_precompact_cutoff_and_smooth_approx hUs hKs_comp
      hKs_sub hUf hh0.continuousOn hnh.1.2.2.1
  have hcl_Vs_Us : closure Vs ⊆ Us := hcl_Vs_Ws0.trans (subset_closure.trans hcl_Ws0_Us)
  obtain ⟨Ws, W_outer, _, χs, _, hWs_open, _, hcl_Vs_Ws, hcl_Ws_Wo, hcl_Wo_Us, _, hWo_cpt, _,
    _, hχs_cd, _, hχs_one_Ws, _, htsupp_χs, _, _, _, _, _, _, _⟩ :=
    exists_precompact_cutoff_and_smooth_approx hUs hVs_cpt hcl_Vs_Us hUf
      hh0.continuousOn hnh.1.2.2.1
  obtain ⟨W_top, r_tube, χf, χ_top, L_ext, hW_top_open, hcl_Wo_Wt, hcl_Wt_Us, hr_tube,
    htube_Uf, hχf_cd, hχf_one, hχf_zero, hχ_top_cd, hχ_top_one, hχ_top_cpt, htsupp_top,
    hhref_b, hL_cd, hL_supp, hL_on_Wo, hrcut_ex⟩ :=
    exists_globalized_fastLinearizer hUf hUs h0I hWo_cpt hcl_Wo_Us hf hh0 hnh
  obtain ⟨α₀, M_K, c_slow, hα₀, hMK, hc_slow, hgreen⟩ :=
    exists_slowlyVarying_expWeightedGreenCLM hWo_cpt hL_cd.continuous.continuousOn
      fun y hy z hz ↦ by
        rw [hL_on_Wo y hy] at hz
        exact (hnh.2 y (hcl_Wo_Us hy)).2 z hz
  obtain ⟨⟨M_L0, hML0, hL0_it⟩, _⟩ :=
    iteratedFDeriv_bdd_and_uniformContinuous_of_eq_zero_outside_ball hL_cd hL_supp (Nat.zero_le _)
  obtain ⟨⟨C_L, hCL, hL1_it⟩, _⟩ :=
    iteratedFDeriv_bdd_and_uniformContinuous_of_eq_zero_outside_ball hL_cd hL_supp
      (show 1 ≤ r + 1 by omega)
  have hL_norm : ∀ y : Es, ‖L_ext y‖ ≤ M_L0 := fun y ↦ by
    simpa [norm_iteratedFDeriv_zero] using hL0_it y
  have hL_lip : ∀ y : Es, ‖fderiv ℝ L_ext y‖ ≤ C_L := fun y ↦ by
    simpa [norm_iteratedFDeriv_one] using hL1_it y
  obtain ⟨r_cut, hr_cut_pos, hr_cut_le16, hrcut_bd⟩ := hrcut_ex (1 / (16 * M_K)) (by positivity)
  let δ₀ : ℝ := min (r_cut / 4) ((r_cut / 2) / (4 * M_K * (M_L0 + 1)))
  have hδ₀_le4 : δ₀ ≤ r_cut / 4 := min_le_left _ _
  obtain ⟨h_ref, hhref_cd, _, hhref_dist⟩ := hhref_b δ₀ (lt_min (by positivity) (by positivity))
  obtain ⟨ε_I, F_raw, G_inner, hε_I_pos, hε_I_sub, hF_cd, hF_supp, hG_in_cd, hG_in_supp,
    hFG_on⟩ := exists_globalized_modified_fields hUf hW_top_open hcl_Wt_Us hI h0I hf hg
      htube_Uf hχf_cd hχf_one hχf_zero hχ_top_cd hχ_top_one hχ_top_cpt htsupp_top hr_cut_pos
      (hr_cut_le16.trans (by linarith)) hhref_cd
      fun y hy ↦ (hhref_dist y hy).trans (hδ₀_le4.trans (by linarith))
  let G_raw : ℝ × Ef × Es → Es := fun q ↦ χs q.2.2 • G_inner q
  have hG_cd : ContDiff ℝ ((r + 2 : ℕ) : WithTop ℕ∞) G_raw :=
    ((hχs_cd.of_le (WithTop.coe_le_coe.2 le_top)).comp
      (contDiff_snd.comp contDiff_snd)).smul hG_in_cd
  have hG_supp : ∃ R > 0, ∀ q : ℝ × Ef × Es, R ≤ ‖q‖ → G_raw q = 0 :=
    let ⟨R_G, hRG_pos, hRG0⟩ := hG_in_supp
    ⟨R_G, hRG_pos, fun q hq ↦ by simp [G_raw, hRG0 q hq]⟩
  obtain ⟨⟨M_Fd, hMFd, hFd_it⟩, _⟩ :=
    iteratedFDeriv_bdd_and_uniformContinuous_of_eq_zero_outside_ball hF_cd hF_supp
      (show 1 ≤ r + 2 by omega)
  have hFd_cd : ContDiff ℝ ((r + 1 : ℕ) : WithTop ℕ∞) (fderiv ℝ F_raw) :=
    hF_cd.fderiv_right (m := (r + 1 : ℕ)) (by exact_mod_cast le_rfl)
  obtain ⟨⟨M_F2, hMF2, hF2_it⟩, _⟩ :=
    iteratedFDeriv_bdd_and_uniformContinuous_of_eq_zero_outside_ball hFd_cd
      (supp_fderiv_of_supp_smp hF_supp) (show 1 ≤ r + 1 by omega)
  obtain ⟨⟨M_G0, hMG0, hG0_it⟩, _⟩ :=
    iteratedFDeriv_bdd_and_uniformContinuous_of_eq_zero_outside_ball hG_cd hG_supp (Nat.zero_le _)
  obtain ⟨⟨M_Gd, hMGd, hGd_it⟩, _⟩ :=
    iteratedFDeriv_bdd_and_uniformContinuous_of_eq_zero_outside_ball hG_cd hG_supp
      (show 1 ≤ r + 2 by omega)
  have hFd_bd : ∀ q, ‖fderiv ℝ F_raw q‖ ≤ M_Fd := fun q ↦ by
    simpa [norm_iteratedFDeriv_one] using hFd_it q
  have hF2_bd : ∀ q, ‖fderiv ℝ (fderiv ℝ F_raw) q‖ ≤ M_F2 := fun q ↦ by
    simpa [norm_iteratedFDeriv_one] using hF2_it q
  have hG0_bd : ∀ q, ‖G_raw q‖ ≤ M_G0 := fun q ↦ by
    simpa [norm_iteratedFDeriv_zero] using hG0_it q
  have hGd_bd : ∀ q, ‖fderiv ℝ G_raw q‖ ≤ M_Gd := fun q ↦ by
    simpa [norm_iteratedFDeriv_one] using hGd_it q
  let M_ratio : ℝ := 32 * (8 : ℝ) ^ (r + 1)
  have hMr_pos : 0 < M_ratio := by positivity
  let η_min : ℝ := α₀ / M_ratio ^ (r + 2)
  have hη_min : 0 < η_min := by positivity
  have hscale_top : η_min * M_ratio ^ (r + 2) ≤ α₀ := by
    rw [div_mul_cancel₀ _ (pow_pos hMr_pos (r + 2)).ne']
  have hη_le_α : η_min ≤ α₀ := div_le_self hα₀.le (one_le_pow₀ (by
    have h8 : (1 : ℝ) ≤ (8 : ℝ) ^ (r + 1) := one_le_pow₀ (by norm_num)
    dsimp only [M_ratio]
    linarith))
  obtain ⟨e_max, he_max, he_le_I, he_MF2, he_MFd, hc_vel, hκ_var_slow, hκ_slow, hκ_couple⟩ :=
    exists_small_emax hε_I_pos hMK (by positivity : 0 < r_cut / 2) hc_slow hη_min
      hMF2 hMFd hMG0 hMGd hCL
  have hF_c1 : ContDiff ℝ 1 F_raw := hF_cd.of_le (WithTop.coe_le_coe.2 (Nat.cast_le.2 (by omega)))
  have hG_c1 : ContDiff ℝ 1 G_raw := hG_cd.of_le (WithTop.coe_le_coe.2 (Nat.cast_le.2 (by omega)))
  have hL_c1 : ContDiff ℝ 1 L_ext := hL_cd.of_le (WithTop.coe_le_coe.2 (Nat.cast_le.2 (by omega)))
  obtain ⟨hR_zderiv, hR_zlip, hR_bd⟩ := modified_fastRemainder_bounds hUf hUs hI h0I
    hcl_Wo_Wt hcl_Wt_Us hf hnh htube_Uf hr_cut_pos hr_cut_le16 hrcut_bd hδ₀_le4
    (min_le_right _ _) hhref_dist hε_I_pos (fun e he y hy z hz ↦ (hFG_on e he y hy z hz).1)
    hMK hML0 hL_norm hF_c1 (hFd_cd.differentiable (by positivity)) hMFd hFd_bd hMF2 hF2_bd
    he_MF2 he_MFd
  obtain ⟨z_star, u_star, L_lip, hL_lip_nn, hzu_sol, hzu_lip⟩ :=
    exists_modified_slowFast_solution subset_closure htsupp_χs hG_c1 hMG0 hMGd hG0_bd hGd_bd
      hL_c1 hCL hL_lip hα₀ hMK hgreen hF_c1 hMFd hFd_bd (by positivity : 0 < r_cut / 2)
      hη_min hη_le_α he_max hR_bd hR_zlip hc_vel hκ_slow hκ_couple
  let ε_1 : ℝ := e_max / 2
  have hε_1_def : ε_1 = e_max / 2 := rfl
  have hε_1_pos : 0 < ε_1 := by positivity
  have hε_1_le_e : ε_1 ≤ e_max := by linarith
  let ε₀ : ℝ := ε_1 / 2
  have hε₀_def : ε₀ = ε_1 / 2 := rfl
  have hε₀_pos : 0 < ε₀ := by positivity
  have hWs_Wo : Ws ⊆ W_outer := subset_closure.trans hcl_Ws_Wo
  have hVs_Ws : Vs ⊆ Ws := subset_closure.trans hcl_Vs_Ws
  let h : Es → ℝ → Ef := fun y ε ↦
    if hm : y ∈ Ws ∧ ε ∈ ball (0 : ℝ) ε_1 then
      h_ref y + z_star y (hWs_Wo hm.1) ε (by
        obtain ⟨hl, hu⟩ := abs_lt.1 (by simpa [mem_ball, dist_zero_right] using hm.2)
        exact ⟨by linarith, by linarith⟩) 0
    else h0 y
  have hh_on : ∀ y ∈ Ws, ∀ ε ∈ ball (0 : ℝ) ε_1,
      ∀ (hy' : y ∈ W_outer) (hε' : ε ∈ Icc (-e_max) e_max),
        h y ε = h_ref y + z_star y hy' ε hε' 0 := fun y hy ε hε _ _ ↦ by
    dsimp only [h]
    simp [hy, hε]
  have hh_cd_1 : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun p : Es × ℝ ↦ h p.1 p.2) (Ws ×ˢ ball (0 : ℝ) ε_1) := by
    rintro ⟨y₀, e₀⟩ ⟨hy₀, he₀⟩
    obtain ⟨ry₀, hry₀_pos, hry₀_sub⟩ := Metric.isOpen_iff.1 hWs_open y₀ hy₀
    obtain ⟨re₀, hre₀_pos, hre₀_sub⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball e₀ he₀
    obtain ⟨y_map, hy_cd, hy_cball, hy_id⟩ :=
      exists_ball_retraction y₀ (by positivity : 0 < ry₀ / 3)
    obtain ⟨e_map, he_cd, he_cball, he_id⟩ :=
      exists_ball_retraction e₀ (by positivity : 0 < re₀ / 3)
    have hy_mem : ∀ y : Es, y_map y ∈ W_outer := fun y ↦ hcl_Ws_Wo (subset_closure
      (hry₀_sub (mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 (hy_cball y)) (by linarith)))))
    have he_mem : ∀ s : ℝ, e_map s ∈ Icc (-e_max) e_max := fun s ↦ by
      have hs_ball : e_map s ∈ ball (0 : ℝ) ε_1 :=
        hre₀_sub (mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 (he_cball s)) (by linarith)))
      obtain ⟨hs_l, hs_u⟩ := abs_lt.1 (by simpa [mem_ball, dist_zero_right] using hs_ball)
      exact ⟨by linarith, by linarith⟩
    let z_base (p : Es × ℝ) := z_star (y_map p.1) (hy_mem p.1) (e_map p.2) (he_mem p.2)
    have hz0_cd := contDiff_modifiedSlowFast_evalZero (m := r + 1) (by omega) subset_closure
      hL_cd hL_supp hF_cd hF_supp hMFd hFd_bd hG_cd hG_supp hMGd hGd_bd hα₀ hMK hη_min he_max
      hscale_top hgreen hR_zderiv hκ_var_slow hy_cd he_cd he_mem
      (fun p ↦ (hzu_sol (y_map p.1) (hy_mem p.1) (e_map p.2) (he_mem p.2)).1)
      (fun p ↦ (hzu_sol (y_map p.1) (hy_mem p.1) (e_map p.2) (he_mem p.2)).2.1)
      (fun p ↦ (hzu_sol (y_map p.1) (hy_mem p.1) (e_map p.2) (he_mem p.2)).2.2.1)
      (fun p ↦ (hzu_sol (y_map p.1) (hy_mem p.1) (e_map p.2) (he_mem p.2)).2.2.2.1)
      (fun p ↦ (hzu_sol (y_map p.1) (hy_mem p.1) (e_map p.2) (he_mem p.2)).2.2.2.2.1)
      (fun p ↦ (hzu_sol (y_map p.1) (hy_mem p.1) (e_map p.2) (he_mem p.2)).2.2.2.2.2.1)
      (fun p ↦ (hzu_sol (y_map p.1) (hy_mem p.1) (e_map p.2) (he_mem p.2)).2.2.2.2.2.2.1)
      ⟨L_lip, hL_lip_nn, fun _ _ ↦ hzu_lip _ _ _ _ _ _ _ _⟩
    have hloc_cd : ContDiff ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
        (fun p : Es × ℝ ↦ h_ref p.1 + z_base p 0) :=
      ((hhref_cd.of_le (WithTop.coe_le_coe.2 le_top)).comp contDiff_fst).add hz0_cd
    refine (hloc_cd.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds
      ⟨mem_ball_self (by positivity : 0 < ry₀ / 3),
        mem_ball_self (by positivity : 0 < re₀ / 3)⟩] with p hp
    have hp_Ws : p.1 ∈ Ws := hry₀_sub (ball_subset_ball (by linarith) hp.1)
    have hp_b : p.2 ∈ ball (0 : ℝ) ε_1 := hre₀_sub (ball_subset_ball (by linarith) hp.2)
    have hy_eq : y_map p.1 = p.1 := hy_id p.1 hp.1
    have he_eq : e_map p.2 = p.2 := he_id p.2 hp.2
    have hz_eq : ∀ (h₁ : y_map p.1 ∈ W_outer) (h₂ : e_map p.2 ∈ Icc (-e_max) e_max)
        (h₁' : p.1 ∈ W_outer) (h₂' : p.2 ∈ Icc (-e_max) e_max),
        z_star (y_map p.1) h₁ (e_map p.2) h₂ 0 = z_star p.1 h₁' p.2 h₂' 0 := by
      rw [hy_eq, he_eq]
      exact fun _ _ _ _ ↦ rfl
    have he_p2 : p.2 ∈ Icc (-e_max) e_max := he_eq ▸ he_mem p.2
    dsimp only [z_base]
    rw [hz_eq (hy_mem p.1) (he_mem p.2) (hWs_Wo hp_Ws) he_p2]
    exact hh_on p.1 hp_Ws p.2 hp_b _ _
  have hh_pin : ∀ y ∈ Ws, h y 0 = h0 y := by
    intro y hy_Ws
    have hy_Wo : y ∈ W_outer := hWs_Wo hy_Ws
    have hy_cl : y ∈ closure W_outer := subset_closure hy_Wo
    have hy_Wt : y ∈ closure W_top := subset_closure (hcl_Wo_Wt hy_cl)
    have h0_Icc : (0 : ℝ) ∈ Icc (-e_max) e_max := ⟨by linarith, he_max.le⟩
    let z_c : ExpWeightedMap η_min Ef := zeroConstCLM hη_min.le (h0 y - h_ref y)
    let u_c : ExpWeightedMap η_min Es := zeroConstCLM hη_min.le y
    have hzc_bd : ∀ τ : ℝ, ‖z_c τ‖ ≤ r_cut / 2 := fun τ ↦ by
      rw [zeroConstCLM_apply, norm_sub_rev]
      exact (hhref_dist y hy_Wt).trans (hδ₀_le4.trans (by linarith))
    have hF0_c : F_raw (0, h0 y - h_ref y, y) = 0 := by
      have hz_cut : ‖h0 y - h_ref y‖ ≤ r_cut := by
        rw [norm_sub_rev]
        exact (hhref_dist y hy_Wt).trans (hδ₀_le4.trans (by linarith))
      rw [(hFG_on 0 (by simp [hε_I_pos.le]) y hy_cl _ hz_cut).1, zero_smul, sub_zero,
        add_sub_cancel]
      exact hnh.1.2.2.2 y (hcl_Wt_Us hy_Wt)
    have huc_d : ∀ τ : ℝ, HasDerivAt u_c ((0 : ℝ) • G_raw (0, z_c τ, u_c τ)) τ := fun τ ↦ by
      rw [show (u_c : ℝ → Es) = fun _ ↦ y from funext fun s ↦ zeroConstCLM_apply hη_min.le y s]
      exact (hasDerivAt_const τ y).congr_deriv (zero_smul ℝ _).symm
    have hzc_d : ∀ τ : ℝ, HasDerivAt z_c (F_raw (0, z_c τ, u_c τ)) τ := fun τ ↦ by
      rw [show (z_c : ℝ → Ef) = fun _ ↦ h0 y - h_ref y from
        funext fun s ↦ zeroConstCLM_apply hη_min.le _ s, zeroConstCLM_apply]
      exact (hasDerivAt_const τ (h0 y - h_ref y)).congr_deriv hF0_c.symm
    have huniq := (hzu_sol y hy_Wo 0 h0_Icc).2.2.2.2.2.2.2 z_c u_c hzc_bd (by simp [u_c])
      huc_d hzc_d
    rw [hh_on y hy_Ws 0 (mem_ball_self hε_1_pos) hy_Wo h0_Icc, ← huniq.1,
      zeroConstCLM_apply, add_sub_cancel]
  have hpde_1 : ∀ y ∈ Vs, ∀ ε ∈ ball (0 : ℝ) ε_1, invarianceResidualPDE f g h y ε = 0 := by
    intro y hy_Vs ε hε
    have hy_Ws : y ∈ Ws := hVs_Ws hy_Vs
    have hy_Wo : y ∈ W_outer := hWs_Wo hy_Ws
    have hε_abs : |ε| < ε_1 := by simpa [mem_ball, dist_zero_right] using hε
    obtain ⟨hε_l, hε_u⟩ := abs_lt.1 hε_abs
    have hε_Icc : ε ∈ Icc (-e_max) e_max := ⟨by linarith, by linarith⟩
    let z₀ := z_star y hy_Wo ε hε_Icc
    let u₀ := u_star y hy_Wo ε hε_Icc
    obtain ⟨hz₀_bd, hz₀_ode, hu₀_0, hu₀_ode, _, _, _, huniq_zu⟩ := hzu_sol y hy_Wo ε hε_Icc
    have hh_y : h y ε = h_ref y + z₀ 0 := hh_on y hy_Ws ε hε hy_Wo hε_Icc
    have h0_in : u₀ 0 ∈ Ws := hu₀_0.symm ▸ hy_Ws
    have hevent : (fun σ : ℝ ↦ h (u₀ σ) ε) =ᶠ[𝓝 (0 : ℝ)] (fun σ : ℝ ↦ h_ref (u₀ σ) + z₀ σ) := by
      filter_upwards [(hWs_open.preimage (map_continuous u₀)).mem_nhds h0_in] with σ huσ_Ws
      have huσ_Wo : u₀ σ ∈ W_outer := hWs_Wo huσ_Ws
      let z_σ := ExpWeightedMap.timeShift hη_min.le σ z₀
      let u_σ := ExpWeightedMap.timeShift hη_min.le σ u₀
      have hshift_eq := (hzu_sol (u₀ σ) huσ_Wo ε hε_Icc).2.2.2.2.2.2.2 z_σ u_σ
        (fun τ ↦ hz₀_bd (τ + σ)) (by simp [u_σ])
        (fun τ ↦ ((hu₀_ode (τ + σ)).scomp τ ((hasDerivAt_id τ).add_const σ)).congr_deriv
          (one_smul ℝ _))
        (fun τ ↦ ((hz₀_ode (τ + σ)).scomp τ ((hasDerivAt_id τ).add_const σ)).congr_deriv
          (one_smul ℝ _))
      rw [hh_on (u₀ σ) huσ_Ws ε hε huσ_Wo hε_Icc, ← hshift_eq.1]
      simp [z_σ]
    obtain ⟨hF_0, hG_0⟩ := hFG_on ε (hε_abs.le.trans (hε_1_le_e.trans he_le_I))
      y (subset_closure hy_Wo) (z₀ 0) ((hz₀_bd 0).trans (by linarith))
    have hu₀_d0 : HasDerivAt u₀ (ε • g (h y ε) y ε) 0 := by
      refine (hu₀_ode 0).congr_deriv ?_
      dsimp only [G_raw]
      rw [hu₀_0, hχs_one_Ws y (subset_closure hy_Ws), one_smul, hG_0, ← hh_y]
    have hh_c1 : ContDiffOn ℝ 1 (fun p : Es × ℝ ↦ h p.1 p.2) (Ws ×ˢ ball (0 : ℝ) ε_1) :=
      hh_cd_1.of_le (by exact_mod_cast (show 1 ≤ r + 2 by omega))
    have hh_y_diff : DifferentiableAt ℝ (fun y' : Es ↦ h y' ε) y :=
      show DifferentiableAt ℝ ((fun p : Es × ℝ ↦ h p.1 p.2) ∘ fun y' : Es ↦ (y', ε)) y from
        ((hh_c1.contDiffAt ((hWs_open.prod isOpen_ball).mem_nhds
          (show (y, ε) ∈ Ws ×ˢ ball 0 ε_1 from ⟨hy_Ws, hε⟩))).differentiableAt one_ne_zero).comp y
        ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const ε))
    have hd_lhs : HasDerivAt (fun σ : ℝ ↦ h (u₀ σ) ε)
        (ε • fderiv ℝ (fun y' ↦ h y' ε) y (g (h y ε) y ε)) 0 := by
      have h1 := (show HasFDerivAt (fun y' ↦ h y' ε) (fderiv ℝ (fun y' ↦ h y' ε) y) (u₀ 0) by
        rw [hu₀_0]
        exact hh_y_diff.hasFDerivAt).comp_hasDerivAt 0 hu₀_d0
      simpa only [Function.comp_def, map_smul] using h1
    have hd_href : HasDerivAt (fun σ : ℝ ↦ h_ref (u₀ σ))
        (ε • fderiv ℝ h_ref y (g (h y ε) y ε)) 0 := by
      have hhref_c1 : ContDiff ℝ 1 h_ref := hhref_cd.of_le (WithTop.coe_le_coe.2 le_top)
      have h1 := (show HasFDerivAt h_ref (fderiv ℝ h_ref y) (u₀ 0) by
        rw [hu₀_0]
        exact (hhref_c1.differentiable one_ne_zero y).hasFDerivAt).comp_hasDerivAt 0 hu₀_d0
      simpa only [Function.comp_def, map_smul] using h1
    have hd_z0 : HasDerivAt z₀ (f (h y ε) y ε - ε • fderiv ℝ h_ref y (g (h y ε) y ε)) 0 := by
      refine (hz₀_ode 0).congr_deriv ?_
      rw [hu₀_0, hF_0, ← hh_y]
    have hd_rhs : HasDerivAt (fun σ : ℝ ↦ h_ref (u₀ σ) + z₀ σ) (f (h y ε) y ε) 0 :=
      (hd_href.add hd_z0).congr_deriv (add_sub_cancel _ _)
    exact invarianceResidualPDE_eq_zero_iff.2 (hd_lhs.unique (hd_rhs.congr_of_eventuallyEq hevent))
  have hb_sub_1 : ball (0 : ℝ) ε₀ ⊆ ball (0 : ℝ) ε_1 :=
    ball_subset_ball (half_lt_self hε_1_pos).le
  have hh_cd_0 : ContDiffOn ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (fun p : Es × ℝ ↦ h p.1 p.2) (Ws ×ˢ ball (0 : ℝ) ε₀) :=
    hh_cd_1.mono (prod_mono Subset.rfl hb_sub_1)
  refine ⟨Vs, Ws, ε₀, L_lip, h, hVs_cpt, hcl_Vs_Ws, hWs_open,
    hWs_Wo.trans (subset_closure.trans hcl_Wo_Us), ?_, hh_cd_0⟩
  have hε₀_le_2I : ε₀ ≤ 2 * ε_I := by
    dsimp only [ε₀, ε_1]
    linarith
  refine ⟨hVs_open, hKs_Vs, hVs_Ws.trans (hWs_Wo.trans (subset_closure.trans hcl_Wo_Us)),
    hε₀_pos, fun e he ↦ hε_I_sub (mem_closedBall.2 (lt_of_lt_of_le (mem_ball.1 he) hε₀_le_2I).le),
    hL_lip_nn, (hh_cd_0.mono (prod_mono hVs_Ws Subset.rfl)).of_le
      (WithTop.coe_le_coe.2 (Nat.cast_le.2 (by omega))),
    fun y hy ↦ hh_pin y (hVs_Ws hy),
    fun y hy ε hε ↦ ?_, fun y hy ε hε ↦ hpde_1 y hy ε (hb_sub_1 hε), fun y hy ε hε ↦ ?_⟩
  · have hy_Ws : y ∈ Ws := hVs_Ws hy
    have hy_Wo : y ∈ W_outer := hWs_Wo hy_Ws
    have hy_Wt : y ∈ closure W_top := subset_closure (hcl_Wo_Wt (subset_closure hy_Wo))
    have hε_1 : ε ∈ ball (0 : ℝ) ε_1 := hb_sub_1 hε
    obtain ⟨hl, hu⟩ := abs_lt.1 (by simpa [mem_ball, dist_zero_right] using hε_1)
    have hε_Icc : ε ∈ Icc (-e_max) e_max := ⟨by linarith, by linarith⟩
    rw [hh_on y hy_Ws ε hε_1 hy_Wo hε_Icc]
    refine htube_Uf y hy_Wt (mem_closedBall.2 ?_)
    rw [dist_eq_norm,
      show h_ref y + z_star y hy_Wo ε hε_Icc 0 - h0 y =
        (h_ref y - h0 y) + z_star y hy_Wo ε hε_Icc 0 by abel]
    exact (norm_add_le _ _).trans
      (by linarith [(hhref_dist y hy_Wt).trans hδ₀_le4, (hzu_sol y hy_Wo ε hε_Icc).1 0])
  · have hy_Ws : y ∈ Ws := hVs_Ws hy
    have hy_Wo : y ∈ W_outer := hWs_Wo hy_Ws
    have hε_1 : ε ∈ ball (0 : ℝ) ε_1 := hb_sub_1 hε
    obtain ⟨hl, hu⟩ := abs_lt.1 (by simpa [mem_ball, dist_zero_right] using hε_1)
    have hε_Icc : ε ∈ Icc (-e_max) e_max := ⟨by linarith, by linarith⟩
    have h0_Icc : (0 : ℝ) ∈ Icc (-e_max) e_max := ⟨by linarith, he_max.le⟩
    rw [← hh_pin y hy_Ws, hh_on y hy_Ws ε hε_1 hy_Wo hε_Icc,
      hh_on y hy_Ws 0 (mem_ball_self hε_1_pos) hy_Wo h0_Icc,
      show (h_ref y + z_star y hy_Wo ε hε_Icc 0) - (h_ref y + z_star y hy_Wo 0 h0_Icc 0) =
        (z_star y hy_Wo ε hε_Icc - z_star y hy_Wo 0 h0_Icc) 0 by
          simp only [ExpWeightedMap.sub_apply]
          abel]
    have hlip := (hzu_lip y hy_Wo ε hε_Icc y hy_Wo 0 h0_Icc).1
    simp only [sub_self, norm_zero, sub_zero, zero_add] at hlip
    exact (ExpWeightedMap.norm_apply_zero_le _).trans hlip

end PersistingSlowManifoldTheorem

section SlowManifoldWitnesses

/-- **Positive `[Nontrivial]` nonlinear Fenichel slow-manifold persistence witness**:
nontrivial `C^3` persisting slow manifold `h` around `Ks = {0}` with `h 0 (ε₀ / 2) ≠ h0 0`. -/
theorem exists_nontrivial_persistingSlowManifold_witness (Ef Es : Type*)
    [NormedAddCommGroup Ef] [NormedSpace ℝ Ef] [FiniteDimensional ℝ Ef] [Nontrivial Ef]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es] [FiniteDimensional ℝ Es] [Nontrivial Es] :
    ∃ (f : Ef → Es → ℝ → Ef) (g : Ef → Es → ℝ → Es) (h0 : Es → Ef)
      (Vs Ws : Set Es) (ε₀ C₀ : ℝ) (h : Es → ℝ → Ef), h0 0 = 0 ∧ (∃ y₁ : Es, h0 y₁ ≠ 0) ∧
      IsCompact (closure Vs) ∧ closure Vs ⊆ Ws ∧ IsOpen Ws ∧
      IsPersistingSlowManifold f g univ univ {0} univ h0 1 Vs ε₀ C₀ h ∧
      ContDiffOn ℝ ((3 : ℕ) : WithTop ℕ∞) (fun p : Es × ℝ ↦ h p.1 p.2) (Ws ×ˢ Metric.ball 0 ε₀) ∧
      h 0 (ε₀ / 2) ≠ h0 0 := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : Ef)
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : Es)
  let b := Module.Basis.ofVectorSpace ℝ Es
  have hrepr : b.repr y₀ ≠ 0 := fun h0 ↦ hy₀ (b.repr.injective (by simpa using h0))
  obtain ⟨i₀, _⟩ := Finsupp.support_nonempty_iff.mpr hrepr
  let φ_s : Es →L[ℝ] ℝ := (b.coord i₀).toContinuousLinearMap
  let y₁ : Es := (Real.pi / 2) • b i₀
  let h0 : Es → Ef := fun y ↦ Real.sin (φ_s y) • v₀
  let f : Ef → Es → ℝ → Ef := fun x y ε ↦ -x + Real.sin (φ_s y) • v₀ + ε • v₀
  let g : Ef → Es → ℝ → Es := fun _ _ _ ↦ 0
  have hh0_0 : h0 0 = 0 := by simp [h0]
  have hh0_y₁ : h0 y₁ ≠ 0 := by simp [h0, φ_s, y₁, hv₀]
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q : Ef × Es × ℝ ↦ f q.1 q.2.1 q.2.2) :=
    (contDiff_fst.neg.add
      ((Real.contDiff_sin.comp (φ_s.contDiff.comp (contDiff_fst.comp contDiff_snd))).smul
        contDiff_const)).add ((contDiff_snd.comp contDiff_snd).smul contDiff_const)
  have hh0_cd : ContDiff ℝ (⊤ : ℕ∞) h0 := (Real.contDiff_sin.comp φ_s.contDiff).smul contDiff_const
  have hnh : IsNormallyHyperbolicFast f univ univ h0 := by
    refine ⟨⟨isOpen_univ, isOpen_univ, fun _ _ ↦ mem_univ _, fun y _ ↦ by simp [f, h0]⟩,
      fun y _ ↦ ?_⟩
    have hd : HasFDerivAt (fun x : Ef ↦ f x y 0) (-ContinuousLinearMap.id ℝ Ef) (h0 y) := by
      dsimp only [f]
      exact ((hasFDerivAt_id (h0 y)).neg.add_const _).add_const _
    refine ⟨hd.differentiableAt, fun z hz ↦ ?_⟩
    have hL : (fderiv ℝ (fun x ↦ f x y 0) (h0 y)).toLinearMap =
        (-1 : ℝ) • (LinearMap.id : Ef →ₗ[ℝ] Ef) := by
      rw [hd.fderiv]
      ext x
      simp
    rw [hL] at hz
    rw [eq_coe_of_mem_complexifiedSpectrum_smul_id hz, Complex.ofReal_re]
    norm_num
  obtain ⟨Vs, Ws, ε₀, C₀, h, hVs_cpt, hcl_Vs_Ws, hWs_open, _, hpers, hh_c3⟩ :=
    exists_isPersistingSlowManifold_and_contDiff_succ (g := g) (r := 1) le_rfl isOpen_univ
      isOpen_univ isOpen_univ (mem_univ 0) isCompact_singleton (subset_univ {0})
      (hf_cd.contDiffOn.of_le (WithTop.coe_le_coe.2 le_top)) (contDiffOn_const (c := (0 : Es)))
      (hh0_cd.contDiffOn.of_le (WithTop.coe_le_coe.2 le_top)) hnh
  refine ⟨f, g, h0, Vs, Ws, ε₀, C₀, h, hh0_0, ⟨y₁, hh0_y₁⟩, hVs_cpt, hcl_Vs_Ws, hWs_open,
    hpers, hh_c3, ?_⟩
  have h0_Vs : (0 : Es) ∈ Vs := hpers.2.1 rfl
  have hε₀ : 0 < ε₀ := hpers.2.2.2.1
  have hε_half : ε₀ / 2 ∈ ball (0 : ℝ) ε₀ := by
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε₀)]
    linarith
  have hpde := invarianceResidualPDE_eq_zero_iff.1
    (hpers.2.2.2.2.2.2.2.2.2.1 0 h0_Vs (ε₀ / 2) hε_half)
  dsimp only [g, f] at hpde
  simp only [map_zero, smul_zero, Real.sin_zero, zero_smul, add_zero] at hpde
  have hh_val : h 0 (ε₀ / 2) = (ε₀ / 2) • v₀ :=
    (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using hpde.symm)).symm
  rw [hh_val, hh0_0]
  exact smul_ne_zero (half_pos hε₀).ne' hv₀

/-- **Hypothesis-sharpness `[Nontrivial]` witness (failure of persistence when
`0 ∈ complexifiedSpectrum`)**: on any nontrivial real normed space `Ef`, there exist $C^\infty$
slow-fast vector fields `(f, g)` and critical manifold `h0 = 0` with `0 ∈ complexifiedSpectrum`
admitting no persisting slow manifold around `Ks = {0}`. -/
theorem not_exists_persistingSlowManifold_when_zero_spectrum_of_nontrivial (Ef Es : Type*)
    [NormedAddCommGroup Ef] [NormedSpace ℝ Ef] [Nontrivial Ef]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es] (r : ℕ) :
    ∃ (f : Ef → Es → ℝ → Ef) (g : Ef → Es → ℝ → Es) (h0 : Es → Ef),
      ContDiff ℝ (⊤ : ℕ∞) (fun q : Ef × Es × ℝ ↦ f q.1 q.2.1 q.2.2) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun q : Ef × Es × ℝ ↦ g q.1 q.2.1 q.2.2) ∧ ContDiff ℝ (⊤ : ℕ∞) h0 ∧
      IsSlowFastCriticalManifold f univ univ h0 ∧
      (∀ y : Es, (0 : ℂ) ∈ complexifiedSpectrum (fderiv ℝ (fun x ↦ f x y 0) (h0 y)).toLinearMap) ∧
      ¬ ∃ (Vs : Set Es) (ε₀ C₀ : ℝ) (h : Es → ℝ → Ef),
        IsPersistingSlowManifold f g univ univ {0} univ h0 r Vs ε₀ C₀ h := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : Ef)
  let f : Ef → Es → ℝ → Ef := fun _ _ ε ↦ ε • v₀
  let g : Ef → Es → ℝ → Es := fun _ _ _ ↦ 0
  let h0 : Es → Ef := fun _ ↦ 0
  refine ⟨f, g, h0, (contDiff_snd.comp contDiff_snd).smul contDiff_const, contDiff_const,
    contDiff_const, ⟨isOpen_univ, isOpen_univ, fun _ _ ↦ mem_univ _, fun _ _ ↦ by simp [f]⟩,
    fun y ↦ ?_, ?_⟩
  · simpa using mem_complexifiedSpectrum_of_smul
      (L := (fderiv ℝ (fun x : Ef ↦ f x y 0) (h0 y)).toLinearMap)
      (c := 0) hv₀ (by simp [f, fderiv_const_apply])
  · rintro ⟨Vs, ε₀, C₀, h, hpers⟩
    have h0_Vs : (0 : Es) ∈ Vs := hpers.2.1 rfl
    have hε₀ : 0 < ε₀ := hpers.2.2.2.1
    have hε_half : ε₀ / 2 ∈ ball (0 : ℝ) ε₀ := by
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε₀)]
      linarith
    have hpde := invarianceResidualPDE_eq_zero_iff.1
      (hpers.2.2.2.2.2.2.2.2.2.1 0 h0_Vs (ε₀ / 2) hε_half)
    dsimp only [g, f] at hpde
    simp only [map_zero, smul_zero] at hpde
    exact smul_ne_zero (half_pos hε₀).ne' hv₀ hpde.symm

end SlowManifoldWitnesses

end Dynamics
