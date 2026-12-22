/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.SteadyNavierStokes.SaddlePoint

import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# General-Data Weak Steady Navier--Stokes Existence on Closed Subspaces

Continuous bilinear and trilinear variational forms, dual gradient-norm supremum characterizations,
middle-slot $L^3$ and $L^2$--$H^1_0$ compactness bounds for Temam's skew-symmetric convective
trilinear form, and general-data existence of weak steady incompressible Navier--Stokes solutions
via Schaefer's fixed-point theorem and Rellich--Kondrachov compactness on bounded open domains
$\Omega \subseteq \mathbb{R}^d$ ($1 \le d \le 3$).

## Main declarations

- **Subspace continuous forms & dual norms**:
  `SteadyNavierStokes.subspaceGradBilinL`, `SteadyNavierStokes.subspaceGradBilinL_apply`,
  `SteadyNavierStokes.norm_subspaceGradBilinL_le_one`,
  `SteadyNavierStokes.exists_coercive_subspaceGradBilinL`,
  `SteadyNavierStokes.subspaceTemamTrilinL`, `SteadyNavierStokes.subspaceTemamTrilinL_apply`,
  `SteadyNavierStokes.subspaceTemamTrilinL_self_eq_zero`,
  `SteadyNavierStokes.dualFormNorm_strongDual_bdd`,
  `SteadyNavierStokes.abs_strongDual_apply_le_dualFormNorm`,
  `SteadyNavierStokes.dualFormNorm_eq_sSup_div_nonzero`.
- **Middle-slot Temam compactness estimates**:
  `SteadyNavierStokes.exists_abs_temamTrilinearForm_mid_L3`,
  `SteadyNavierStokes.exists_abs_temamTrilinearForm_mid_interp`.
- **Weak steady Navier--Stokes existence & energy stability**:
  `SteadyNavierStokes.exists_isWeakSteadyNSSolution_subspace`,
  `SteadyNavierStokes.exists_isWeakSteadyNSSolution_solenoidal`,
  `SteadyNavierStokes.formNorm_le_of_isWeakSteadyNSSolution_strongDual`,
  `SteadyNavierStokes.eq_zero_of_isWeakSteadyNSSolution_zero`.

## References

* Sara Pollock, Leo Rebholz, Xuemin Tu, Mengying Xiao, *Analysis of the Picard-Newton iteration
  for the Navier-Stokes equations: global stability and quadratic convergence*, arXiv:2402.12304
  (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
namespace SteadyNavierStokes

open Bornology Filter MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace NNReal Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- Local `NormedAddCommGroup` shortcut on `SobolevH10Vec Ω`. -/
local instance instWeakExistenceSobolevNormed {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : NormedAddCommGroup (SobolevH10Vec Ω) := inferInstance

/-- Local `InnerProductSpace` shortcut on `SobolevH10Vec Ω`. -/
local instance instWeakExistenceSobolevInner {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    InnerProductSpace ℝ (SobolevH10Vec Ω) := inferInstance

/-- Local `NormedSpace` shortcut on `SobolevH10Vec Ω`. -/
local instance instWeakExistenceSobolevNormedSpace {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : NormedSpace ℝ (SobolevH10Vec Ω) := inferInstance

/-- Local `AddCommGroup` shortcut on `SobolevH10Vec Ω`. -/
local instance instWeakExistenceSobolevAddCommGroup {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : AddCommGroup (SobolevH10Vec Ω) := inferInstance

/-- Local `Module` shortcut on `SobolevH10Vec Ω`. -/
local instance instWeakExistenceSobolevModule {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : Module ℝ (SobolevH10Vec Ω) := inferInstance

section PrivateHelpers

private def mkBilinL {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (C : ℝ)
    (hB : ∀ x y, |B x y| ≤ C * ‖x‖ * ‖y‖) : E →L[ℝ] F →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ B C fun x y ↦ by rw [Real.norm_eq_abs]; exact hB x y

private def mkTrilinL {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (h : ∃ M > 0, ∀ x y z, |T x y z| ≤ M * ‖x‖ * ‖y‖ * ‖z‖) :
    E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ := LinearMap.mkContinuous
  { toFun := fun x ↦ mkBilinL (T x) (h.choose * ‖x‖) fun y z ↦ by
      simpa only [mul_assoc] using h.choose_spec.2 x y z
    map_add' := fun x₁ x₂ ↦ by ext y z; change T (x₁ + x₂) y z = T x₁ y z + T x₂ y z; simp
    map_smul' := fun c x ↦ by ext y z; change T (c • x) y z = c * T x y z; simp } h.choose
  fun x ↦ ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg h.choose_spec.1.le (norm_nonneg x))
    fun y ↦ ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg h.choose_spec.1.le
      (norm_nonneg x)) (norm_nonneg y)) fun z ↦ by
        change ‖T x y z‖ ≤ _; rw [Real.norm_eq_abs]
        simpa only [mul_assoc] using h.choose_spec.2 x y z

private theorem holderTriple_6_3_2 : ENNReal.HolderTriple (6 : ℝ≥0∞) 3 2 := ⟨by
  rw [show (6 : ℝ≥0∞) = 2 * 3 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num))
    (Or.inl (by norm_num)), show (2 : ℝ≥0∞)⁻¹ * (3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹ =
      ((2 : ℝ≥0∞)⁻¹ + 1) * (3 : ℝ≥0∞)⁻¹ by rw [add_mul, one_mul],
    show (2 : ℝ≥0∞)⁻¹ + 1 = 3 * (2 : ℝ≥0∞)⁻¹ by
      rw [← ENNReal.mul_inv_cancel (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)]; ring,
    mul_comm (3 : ℝ≥0∞), mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]⟩

private theorem holderTriple_3_6_2 : ENNReal.HolderTriple (3 : ℝ≥0∞) 6 2 :=
  ⟨by rw [add_comm]; exact holderTriple_6_3_2.inv_add_inv_eq_inv⟩

private theorem holderTriple_2_2_1 : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 :=
  ⟨by rw [inv_one, ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩

private theorem integrable_and_abs_integral_mul_mul_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p q r s : ℝ≥0∞} [ENNReal.HolderTriple p q s] [ENNReal.HolderTriple s r 1]
    {f g h : α → ℝ} (hf : MemLp f p μ) (hg : MemLp g q μ) (hh : MemLp h r μ) :
    Integrable (fun x ↦ f x * g x * h x) μ ∧ |∫ x, f x * g x * h x ∂μ| ≤
      (eLpNorm f p μ).toReal * (eLpNorm g q μ).toReal * (eLpNorm h r μ).toReal := by
  have hfg : MemLp (f * g) s μ := hf.mul hg
  have hfgh : MemLp ((f * g) * h) 1 μ := hfg.mul hh
  have hint : Integrable (fun x ↦ f x * g x * h x) μ := memLp_one_iff_integrable.mp hfgh
  have h1 : |∫ x, f x * g x * h x ∂μ| ≤ (eLpNorm ((f * g) * h) 1 μ).toReal :=
    ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans_eq <| by
      rw [eLpNorm_one_eq_lintegral_eNorm hfgh.aestronglyMeasurable]
      change ∫ x, ‖f x * g x * h x‖ ∂μ = (∫⁻ x, ‖f x * g x * h x‖ₑ ∂μ).toReal
      rw [← ofReal_integral_norm_eq_lintegral_eNorm hint,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  have h2 := (eLpNorm_smul_le_mul_eLpNorm (p := s) (q := r) (r := 1)
    hfg.aestronglyMeasurable hh.aestronglyMeasurable).trans (mul_le_mul_left
      (eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := s)
        hf.aestronglyMeasurable hg.aestronglyMeasurable) _)
  exact ⟨hint, h1.trans ((ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    hf.eLpNorm_ne_top hg.eLpNorm_ne_top) hh.eLpNorm_ne_top) h2).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_mul]))⟩

private theorem integrable_and_abs_integral_mul_mul_le_mid {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p q r s : ℝ≥0∞} [ENNReal.HolderTriple p r s] [ENNReal.HolderTriple s q 1]
    {f g h : α → ℝ} (hf : MemLp f p μ) (hg : MemLp g q μ) (hh : MemLp h r μ) :
    Integrable (fun x ↦ f x * g x * h x) μ ∧ |∫ x, f x * g x * h x ∂μ| ≤
      (eLpNorm f p μ).toReal * (eLpNorm g q μ).toReal * (eLpNorm h r μ).toReal := by
  have hres := integrable_and_abs_integral_mul_mul_le (s := s) hf hh hg
  exact ⟨hres.1.congr (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring), by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring :
      (fun x ↦ f x * g x * h x) =ᵐ[μ] fun x ↦ f x * h x * g x)]
    exact hres.2.trans_eq (by ring)⟩

private theorem abs_sum_sum_le {ι : Type*} [Fintype ι] (f : ι → ι → ℝ) (B : ℝ)
    (hf : ∀ i j, |f i j| ≤ B) : |∑ i : ι, ∑ j : ι, f i j| ≤ (Fintype.card ι : ℝ) ^ 2 * B :=
  (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun _ _ ↦
    Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum fun j _ ↦ hf i j).trans_eq <| by simp [Finset.card_univ, sq]; ring

private theorem abs_integral_mul_sum_mul_le_mid {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {d : ℕ} {D : α → ℝ} {W Z : Fin d → α → ℝ} {GD LW LZ : ℝ} (hLW : 0 ≤ LW) (hLZ : 0 ≤ LZ)
    (hD_mem : MemLp D 2 μ) (hD_le : (eLpNorm D 2 μ).toReal ≤ GD)
    (hW_mem : ∀ j : Fin d, MemLp (W j) 3 μ) (hW_le : ∀ j : Fin d, (eLpNorm (W j) 3 μ).toReal ≤ LW)
    (hZ_mem : ∀ j : Fin d, MemLp (Z j) 6 μ) (hZ_le : ∀ j : Fin d, (eLpNorm (Z j) 6 μ).toReal ≤ LZ) :
    |∫ x, D x * ∑ j : Fin d, W j x * Z j x ∂μ| ≤ (d : ℝ) * GD * LW * LZ := by
  have := holderTriple_3_6_2; have := holderTriple_2_2_1
  have hterm (j : Fin d) := integrable_and_abs_integral_mul_mul_le (s := 2) (hW_mem j) (hZ_mem j)
    hD_mem
  have hrew : (∫ x, D x * ∑ j : Fin d, W j x * Z j x ∂μ) =
      ∑ j : Fin d, ∫ x, W j x * Z j x * D x ∂μ := by
    rw [show (∫ x, D x * ∑ j : Fin d, W j x * Z j x ∂μ) =
        ∫ x, ∑ j : Fin d, D x * (W j x * Z j x) ∂μ from integral_congr_ae
      (Filter.Eventually.of_forall fun _ ↦ by simp only [Finset.mul_sum]),
      integral_finsetSum Finset.univ fun j _ ↦
        (hterm j).1.congr (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)]
    exact Finset.sum_congr rfl fun j _ ↦
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
  rw [hrew]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (g := fun _ ↦
      LW * LZ * GD) fun j _ ↦ (hterm j).2.trans (mul_le_mul (mul_le_mul (hW_le j) (hZ_le j)
      ENNReal.toReal_nonneg hLW) hD_le ENNReal.toReal_nonneg (mul_nonneg hLW hLZ)))).trans_eq
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)

private theorem isCompact_closure_image_of_sqrt_bound {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : E → E} {J : E →L[ℝ] F} (hJ : IsCompactOperator J) {R C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ u₁ ∈ closedBall (0 : E) (R + 1), ∀ u₂ ∈ closedBall (0 : E) (R + 1),
      ‖T u₁ - T u₂‖ ≤ C * Real.sqrt ‖J u₁ - J u₂‖) :
    IsCompact (closure (T '' closedBall (0 : E) (R + 1))) := by
  rw [isCompact_iff_isSeqCompact]; intro y hy
  have h_approx : ∀ n : ℕ, ∃ u ∈ closedBall (0 : E) (R + 1), dist (y n) (T u) < 1 / ((n : ℝ) + 1) :=
    fun n ↦ by
      obtain ⟨_, ⟨u, hu, rfl⟩, hz⟩ :=
        Metric.mem_closure_iff.mp (hy n) (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨u, hu, hz⟩
  choose u hu_ball hu_dist using h_approx
  obtain ⟨_, -, φ, hφ_mono, hJ_tend⟩ := (hJ.isCompact_closure_image_closedBall (R + 1)).isSeqCompact
    fun n ↦ subset_closure ⟨u n, hu_ball n, rfl⟩
  have hT_cauchy : CauchySeq (fun n ↦ T (u (φ n))) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hJ_tend.cauchySeq ((ε / (C + 1)) ^ 2)
      (sq_pos_of_pos (div_pos hε (by linarith)))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hNm := hN m hm n hn; rw [Function.comp_apply, Function.comp_apply, dist_eq_norm] at hNm
    have hsqrt := (Real.sqrt_lt' (div_pos hε (by linarith))).mpr hNm; rw [dist_eq_norm]
    calc ‖T (u (φ m)) - T (u (φ n))‖ ≤ C * Real.sqrt ‖J (u (φ m)) - J (u (φ n))‖ :=
          hbd _ (hu_ball _) _ (hu_ball _)
      _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hsqrt.le hC
      _ < (C + 1) * (ε / (C + 1)) := by nlinarith [div_pos hε (by linarith : 0 < C + 1)]
      _ = ε := mul_div_cancel₀ _ (by linarith)
  obtain ⟨yLim, hyLim_tend⟩ := cauchySeq_tendsto_of_complete hT_cauchy
  refine ⟨yLim, isClosed_closure.mem_of_tendsto hyLim_tend (Eventually.of_forall fun n ↦
    subset_closure ⟨u (φ n), hu_ball (φ n), rfl⟩), φ, hφ_mono, ?_⟩
  rw [Metric.tendsto_atTop] at hyLim_tend ⊢; intro ε hε
  obtain ⟨N₁, hN₁⟩ := hyLim_tend (ε / 2) (half_pos hε); obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 : dist (y (φ n)) (T (u (φ n))) < ε / 2 := (hu_dist (φ n)).trans <| by
    have hφn : (N₂ : ℝ) ≤ (φ n : ℝ) := by
      exact_mod_cast ((le_max_right N₁ N₂).trans hn).trans (hφ_mono.id_le n)
    rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < (φ n : ℝ) + 1) zero_lt_two]
    have h2' : 2 < ε * (N₂ : ℝ) := ((div_lt_iff₀ hε).mp hN₂).trans_eq (mul_comm _ _); nlinarith
  exact ((dist_triangle _ _ _).trans_lt (add_lt_add h1
    (hN₁ n ((le_max_left N₁ N₂).trans hn)))).trans_eq (add_halves ε)

private theorem isCoercive_smul_bilin {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : H →L[ℝ] H →L[ℝ] ℝ} (hA : IsCoercive A) {ν : ℝ} (hν : 0 < ν) : IsCoercive (ν • A) := by
  obtain ⟨α, hα, hco⟩ := hA
  exact ⟨ν * α, mul_pos hν hα, fun v ↦ by
    rw [smul_apply, smul_apply, smul_eq_mul]
    calc ν * α * ‖v‖ * ‖v‖ = ν * (α * ‖v‖ * ‖v‖) := by ring
      _ ≤ ν * A v v := mul_le_mul_of_nonneg_left (hco v) hν.le⟩

private theorem oseen_step_of_solutionOfFunctional_lin {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →L[ℝ] H →L[ℝ] ℝ}
    {bStar : H →L[ℝ] H →L[ℝ] H →L[ℝ] ℝ} {Aₗ : H →ₗ[ℝ] H →ₗ[ℝ] ℝ}
    {bStarₗ : H →ₗ[ℝ] H →ₗ[ℝ] H →ₗ[ℝ] ℝ} (hAeq : ∀ u v : H, A u v = Aₗ u v)
    (hbEq : ∀ w u v : H, bStar w u v = bStarₗ w u v) {ν : ℝ} (hcoerc : IsCoercive (ν • A))
    (f : StrongDual ℝ H) (u v : H) :
    ν * Aₗ (hcoerc.solutionOfFunctional (f - bStar u u)) v = f v - bStarₗ u u v := by
  have h := hcoerc.apply_solutionOfFunctional_eq (f - bStar u u) v
  rw [smul_apply, smul_apply, smul_eq_mul, sub_apply, hAeq, hbEq] at h; exact h

private theorem clm_comp_sub_trilin_norm_le {H F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : StrongDual ℝ H →L[ℝ] H)
    (bStar : H →L[ℝ] H →L[ℝ] H →L[ℝ] ℝ) (B : H →ₗ[ℝ] H →ₗ[ℝ] H →ₗ[ℝ] ℝ)
    (hbEq : ∀ x y z : H, bStar x y z = B x y z) (J : H →L[ℝ] F) (f : StrongDual ℝ H) {C_K : ℝ}
    (hC : 0 ≤ C_K) (u₁ u₂ : H)
    (hpt : ∀ v : H, |B (u₁ - u₂) u₁ v + B u₂ (u₁ - u₂) v| ≤ C_K * Real.sqrt ‖J (u₁ - u₂)‖ * ‖v‖) :
    ‖S (f - bStar u₁ u₁) - S (f - bStar u₂ u₂)‖ ≤ (‖S‖ * C_K) * Real.sqrt ‖J u₁ - J u₂‖ := by
  have hN : ‖(f - bStar u₁ u₁) - (f - bStar u₂ u₂)‖ ≤ C_K * Real.sqrt ‖J u₁ - J u₂‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have heq : ((f - bStar u₁ u₁) - (f - bStar u₂ u₂)) v =
        -(B (u₁ - u₂) u₁ v + B u₂ (u₁ - u₂) v) := by
      simp only [sub_apply, hbEq, map_sub, LinearMap.sub_apply]; ring
    rw [Real.norm_eq_abs, heq, abs_neg, ← J.map_sub u₁ u₂]; exact hpt v
  exact ((congrArg norm (S.map_sub (f - bStar u₁ u₁) (f - bStar u₂ u₂)).symm).trans_le
    (S.le_opNorm _)).trans ((mul_le_mul_of_nonneg_left hN (norm_nonneg S)).trans_eq (by ring))

private theorem exists_steady_fixed_point_abstract {H F : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : H →L[ℝ] H →L[ℝ] ℝ) (hA : IsCoercive A) (bStar : H →L[ℝ] H →L[ℝ] H →L[ℝ] ℝ)
    (Aₗ : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (Bₗ : H →ₗ[ℝ] H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (hAeq : ∀ u v : H, A u v = Aₗ u v)
    (hbEq : ∀ w u v : H, bStar w u v = Bₗ w u v) (J : H →L[ℝ] F) (hJ : IsCompactOperator J)
    {ν R C_N : ℝ} (hν : 0 < ν) (hR : 0 ≤ R) (hC : 0 ≤ C_N) (f : StrongDual ℝ H) (hSchaefer :
      ∀ T : H → H, (∀ u v : H, ν * Aₗ (T u) v = f v - Bₗ u u v) →
        ∀ u : H, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → u = θ • T u → ‖u‖ ≤ R)
    (hpt : ∀ u₁ u₂ v : H, u₁ ∈ closedBall (0 : H) (R + 1) → u₂ ∈ closedBall (0 : H) (R + 1) →
      |Bₗ (u₁ - u₂) u₁ v + Bₗ u₂ (u₁ - u₂) v| ≤ C_N * Real.sqrt ‖J (u₁ - u₂)‖ * ‖v‖) :
    ∃ u : H, ∀ v : H, ν * Aₗ u v + Bₗ u u v = f v := by
  have hcoerc := isCoercive_smul_bilin hA hν; let S := hcoerc.solutionOfFunctional
  let T : H → H := fun u ↦ S (f - bStar u u)
  have hT_eq (u v : H) : ν * Aₗ (T u) v = f v - Bₗ u u v :=
    oseen_step_of_solutionOfFunctional_lin hAeq hbEq hcoerc f u v
  have hT_cont : Continuous T := S.continuous.comp (continuous_const.sub
    (bStar.isBoundedBilinearMap.continuous.comp (continuous_id.prodMk continuous_id)))
  have hK := isCompact_closure_image_of_sqrt_bound hJ (mul_nonneg (norm_nonneg S) hC) fun u₁ hu₁ u₂
    hu₂ ↦ clm_comp_sub_trilin_norm_le S bStar Bₗ hbEq J f hC u₁ u₂ fun v ↦ hpt u₁ u₂ v hu₁ hu₂
  obtain ⟨u, -, hfp⟩ := leraySchauderFixedPoint_closedBall (by linarith : 0 < R + 1)
    hT_cont.continuousOn hK fun u hu θ hθ hθu ↦ by
      have hle := hSchaefer T hT_eq u θ hθ.1.le hθ.2.le hθu
      linarith
  exact ⟨u, fun v ↦ by have hsp := hT_eq u v; rw [hfp.eq] at hsp; linarith⟩

private theorem real_le_inv_mul_of_sq_le {ν F x : ℝ} (hν : 0 < ν) (hF : 0 ≤ F) (hx : 0 ≤ x)
    (h : ν * x ^ 2 ≤ F * x) : x ≤ ν⁻¹ * F := by
  by_cases h0 : x = 0
  · rw [h0]; exact mul_nonneg (inv_nonneg.mpr hν.le) hF
  · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm h0)
    exact (le_inv_mul_iff₀ hν).mpr (by nlinarith [sq x])

end PrivateHelpers

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-! ### Continuous Subspace Forms and Dual Gradient-Norm Characterizations -/

section SubspaceForms

private theorem abs_galerkinGradForm_le (Vh : Submodule ℝ (SobolevH10Vec Ω)) (u v : Vh) :
    |galerkinGradForm Vh u v| ≤ 1 * ‖u‖ * ‖v‖ := by
  rw [one_mul, galerkinGradForm_apply, velocityGradForm_apply, ← Submodule.norm_coe u,
    ← Submodule.norm_coe v]
  exact (abs_real_inner_le_norm (sobolevH10VecGradL u.val) (sobolevH10VecGradL v.val)).trans
    (mul_le_mul (norm_sobolevH10VecGradL_le u.val) (norm_sobolevH10VecGradL_le v.val)
      (norm_nonneg _) (norm_nonneg u.val))

/-- Continuous gradient bilinear form `(u, v) ↦ ⟪∇u, ∇v⟫_{L²(Ω)}` on a velocity subspace `Vh`. -/
def subspaceGradBilinL (Vh : Submodule ℝ (SobolevH10Vec Ω)) : Vh →L[ℝ] Vh →L[ℝ] ℝ :=
  mkBilinL (galerkinGradForm Vh) 1 (abs_galerkinGradForm_le Vh)

@[simp, grind =]
theorem subspaceGradBilinL_apply (Vh : Submodule ℝ (SobolevH10Vec Ω)) (u v : Vh) :
    subspaceGradBilinL Vh u v = galerkinGradForm Vh u v := by rfl

/-- Linear-map projection of `subspaceGradBilinL Vh` on the first argument. -/
theorem toLinearMap_subspaceGradBilinL_apply (Vh : Submodule ℝ (SobolevH10Vec Ω)) (u : Vh) :
    (subspaceGradBilinL Vh u).toLinearMap = galerkinGradForm Vh u := by
  ext v; exact subspaceGradBilinL_apply Vh u v

/-- Operator-norm bound `‖subspaceGradBilinL Vh‖ ≤ 1` with respect to the ambient `H¹₀` norm. -/
theorem norm_subspaceGradBilinL_le_one (Vh : Submodule ℝ (SobolevH10Vec Ω)) :
    ‖subspaceGradBilinL Vh‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_one (norm_nonneg u)) fun v ↦ by
      rw [Real.norm_eq_abs, subspaceGradBilinL_apply]; exact abs_galerkinGradForm_le Vh u v

/-- Coercivity of `subspaceGradBilinL Vh` on any bounded open domain `Ω ⊆ ℝ^d`. -/
theorem exists_coercive_subspaceGradBilinL
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (Vh : Submodule ℝ (SobolevH10Vec Ω)) :
    ∃ α > 0, ∀ v : Vh, α * ‖v‖ * ‖v‖ ≤ subspaceGradBilinL Vh v v := by
  obtain ⟨c, hc, hcbd⟩ := exists_mul_norm_le_formNorm_velocityGradForm (Ω := Ω) hb
  refine ⟨c ^ 2, sq_pos_of_pos hc, fun v ↦ ?_⟩
  have hle : c * ‖v‖ ≤ formNorm (galerkinGradForm Vh) v := by
    rw [formNorm_galerkinGradForm_eq, ← Submodule.norm_coe]; exact hcbd v.val
  have hsq := pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg v)) hle 2
  rw [subspaceGradBilinL_apply, ← formNorm_sq (isInnerProductForm_galerkinGradForm hb Vh)]
  linarith [show (c * ‖v‖) ^ 2 = c ^ 2 * ‖v‖ * ‖v‖ by ring,
    show formNorm (galerkinGradForm Vh) v ^ 2 =
      formNorm (galerkinGradForm Vh) v * formNorm (galerkinGradForm Vh) v by ring]

private theorem exists_abs_galerkinTemam_norm_le
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) :
    ∃ M > 0, ∀ u v w : Vh, |galerkinTemamForm hb hd1 hd3 Vh u v w| ≤ M * ‖u‖ * ‖v‖ * ‖w‖ := by
  obtain ⟨Cp, hCp_pos, hCp⟩ := exists_poincare_velocityH10 (Ω := Ω) hb
  obtain ⟨M, hM_pos, -, hM_bd⟩ := exists_temamCoupledConst hb hd1 hd3 hCp_pos hCp
  refine ⟨M, hM_pos, fun u v w ↦ ?_⟩
  have hfn (x : Vh) : formNorm (velocityGradForm Ω) x.val ≤ ‖x‖ :=
    (formNorm_velocityGradForm_le_norm x.val).trans_eq (Submodule.norm_coe x)
  rw [galerkinTemamForm_apply]
  exact (hM_bd u.val v.val w.val).trans
    (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hfn u) hM_pos.le) (hfn v)
      (formNorm_nonneg _ _) (mul_nonneg hM_pos.le (norm_nonneg u))) (hfn w)
      (formNorm_nonneg _ _)
      (mul_nonneg (mul_nonneg hM_pos.le (norm_nonneg u)) (norm_nonneg v)))

/-- Continuous skew-symmetric Temam trilinear form on a velocity subspace `Vh ≤ H¹₀(Ω; ℝ^d)` for
bounded open `Ω ⊆ ℝ^d` (`1 ≤ d ≤ 3`). -/
def subspaceTemamTrilinL (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (Vh : Submodule ℝ (SobolevH10Vec Ω)) :
    Vh →L[ℝ] Vh →L[ℝ] Vh →L[ℝ] ℝ :=
  mkTrilinL (galerkinTemamForm hb hd1 hd3 Vh) (exists_abs_galerkinTemam_norm_le hb hd1 hd3 Vh)

@[simp, grind =]
theorem subspaceTemamTrilinL_apply (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (Vh : Submodule ℝ (SobolevH10Vec Ω)) (u v w : Vh) :
    subspaceTemamTrilinL hb hd1 hd3 Vh u v w = galerkinTemamForm hb hd1 hd3 Vh u v w := by rfl

/-- Linear-map projection of `subspaceTemamTrilinL` on the first two arguments. -/
theorem toLinearMap_subspaceTemamTrilinL_apply
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) (u v : Vh) :
    (subspaceTemamTrilinL hb hd1 hd3 Vh u v).toLinearMap = galerkinTemamForm hb hd1 hd3 Vh u v := by
  ext w; exact subspaceTemamTrilinL_apply hb hd1 hd3 Vh u v w

/-- Skew-symmetry annihilation `b*(w, v, v) = 0` for `subspaceTemamTrilinL`. -/
@[grind =]
theorem subspaceTemamTrilinL_self_eq_zero (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (Vh : Submodule ℝ (SobolevH10Vec Ω)) (w v : Vh) :
    subspaceTemamTrilinL hb hd1 hd3 Vh w v v = 0 :=
  (subspaceTemamTrilinL_apply hb hd1 hd3 Vh w v v).trans
    (galerkinTemamForm_self_eq_zero hb hd1 hd3 Vh w v)

/-- Boundedness of any continuous linear functional `f : StrongDual ℝ Vh` with respect to the
Dirichlet gradient norm `formNorm (galerkinGradForm Vh)` on bounded open `Ω ⊆ ℝ^d`. -/
theorem dualFormNorm_strongDual_bdd (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) (f : StrongDual ℝ Vh) :
    ∃ C : ℝ, ∀ v : Vh, |f.toLinearMap v| ≤ C * formNorm (galerkinGradForm Vh) v := by
  obtain ⟨c, hc, hcbd⟩ := exists_mul_norm_le_formNorm_velocityGradForm (Ω := Ω) hb
  refine ⟨‖f‖ * c⁻¹, fun v ↦ ((Real.norm_eq_abs _).symm.trans_le (f.le_opNorm v)).trans ?_⟩
  have hv : ‖v‖ ≤ c⁻¹ * formNorm (galerkinGradForm Vh) v := by
    rw [formNorm_galerkinGradForm_eq, ← Submodule.norm_coe, le_inv_mul_iff₀ hc]; exact hcbd v.val
  exact (mul_le_mul_of_nonneg_left hv (norm_nonneg f)).trans_eq (mul_assoc _ _ _).symm

/-- Dual gradient-norm pairing inequality `|f(v)| ≤ ‖f‖_{V_h'} ‖∇v‖` for `f : StrongDual ℝ Vh`. -/
theorem abs_strongDual_apply_le_dualFormNorm (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Vh : Submodule ℝ (SobolevH10Vec Ω)} (f : StrongDual ℝ Vh) (v : Vh) :
    |f v| ≤ dualFormNorm (galerkinGradForm Vh) f.toLinearMap * formNorm (galerkinGradForm Vh) v :=
  abs_apply_le_dualFormNorm_mul (isInnerProductForm_galerkinGradForm hb Vh)
    (dualFormNorm_strongDual_bdd hb Vh f) v

/-- Ratio-supremum representation of the dual gradient norm on bounded open `Ω ⊆ ℝ^d`:
`‖ℓ‖_{V_h'} = sup_{0 ≠ v ∈ Vh} ℓ(v) / ‖∇v‖` (taking value `0` when `Vh` is trivial). -/
theorem dualFormNorm_eq_sSup_div_nonzero
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (Vh : Submodule ℝ (SobolevH10Vec Ω))
    (ℓ : StrongDual ℝ Vh) : dualFormNorm (galerkinGradForm Vh) ℓ.toLinearMap =
      sSup {r : ℝ | ∃ v : Vh, v ≠ 0 ∧ r = ℓ v / formNorm (galerkinGradForm Vh) v} := by
  have hA := isInnerProductForm_galerkinGradForm hb Vh
  by_cases hnt : Nontrivial Vh
  · obtain ⟨v₀, hv₀⟩ := exists_ne (0 : Vh)
    have hg₀ := (formNorm_pos_iff hA).mpr hv₀
    let S₁ := {r : ℝ | ∃ v : Vh, formNorm (galerkinGradForm Vh) v ≤ 1 ∧ r = |ℓ.toLinearMap v|}
    let S₂ := {r : ℝ | ∃ v : Vh, v ≠ 0 ∧ r = ℓ v / formNorm (galerkinGradForm Vh) v}
    change dualFormNorm (galerkinGradForm Vh) ℓ.toLinearMap = sSup S₂; rw [dualFormNorm_def]
    have hbdd₁ : BddAbove S₁ := by
      obtain ⟨C, hC⟩ := dualFormNorm_strongDual_bdd hb Vh ℓ
      refine ⟨max C 0, ?_⟩; rintro _ ⟨v, hv, rfl⟩
      exact (hC v).trans <| (mul_le_mul_of_nonneg_right (le_max_left C 0)
        (formNorm_nonneg _ v)).trans
        ((mul_le_mul_of_nonneg_left hv (le_max_right C 0)).trans_eq (mul_one _))
    have hbdd₂ : BddAbove S₂ := by
      refine ⟨dualFormNorm (galerkinGradForm Vh) ℓ.toLinearMap, ?_⟩; rintro _ ⟨v, hv, rfl⟩
      exact (div_le_iff₀ ((formNorm_pos_iff hA).mpr hv)).mpr
        ((le_abs_self _).trans (abs_strongDual_apply_le_dualFormNorm hb ℓ v))
    have hle₁ : sSup S₂ ≤ sSup S₁ := by
      refine csSup_le ⟨_, ⟨v₀, hv₀, rfl⟩⟩ ?_; rintro _ ⟨v, hv, rfl⟩
      have hgv := (formNorm_pos_iff hA).mpr hv
      let u : Vh := (formNorm (galerkinGradForm Vh) v)⁻¹ • v
      have hu_norm : formNorm (galerkinGradForm Vh) u ≤ 1 := by
        rw [formNorm_smul, abs_of_pos (inv_pos.mpr hgv), inv_mul_cancel₀ hgv.ne']
      have hval : ℓ v / formNorm (galerkinGradForm Vh) v ≤ |ℓ.toLinearMap u| := by
        rw [div_eq_inv_mul]; refine (le_abs_self _).trans_eq ?_
        change |(formNorm (galerkinGradForm Vh) v)⁻¹ * ℓ.toLinearMap v| =
          |ℓ.toLinearMap ((formNorm (galerkinGradForm Vh) v)⁻¹ • v)|
        rw [ℓ.toLinearMap.map_smul, smul_eq_mul]
      exact hval.trans (le_csSup hbdd₁ ⟨u, hu_norm, rfl⟩)
    have hle₂ : sSup S₁ ≤ sSup S₂ := by
      refine csSup_le ⟨0, 0, by rw [formNorm_zero]; exact zero_le_one,
        by rw [ℓ.toLinearMap.map_zero, abs_zero]⟩ ?_
      rintro _ ⟨v, hv_le, rfl⟩
      by_cases hv : v = 0
      · subst hv; rw [ℓ.toLinearMap.map_zero, abs_zero]
        by_cases h0 : 0 ≤ ℓ v₀
        · exact (div_nonneg h0 hg₀.le).trans (le_csSup hbdd₂ ⟨v₀, hv₀, rfl⟩)
        · have hneg : 0 ≤ ℓ (-v₀) / formNorm (galerkinGradForm Vh) (-v₀) := by
            rw [show ℓ (-v₀) = -ℓ v₀ from ℓ.toLinearMap.map_neg v₀, formNorm_neg]
            exact div_nonneg (neg_nonneg.mpr (not_le.mp h0).le) hg₀.le
          exact hneg.trans (le_csSup hbdd₂ ⟨-v₀, neg_ne_zero.mpr hv₀, rfl⟩)
      · have hgv := (formNorm_pos_iff hA).mpr hv; let s : Vh := if 0 ≤ ℓ v then v else -v
        have hs_ne : s ≠ 0 := by dsimp only [s]; split_ifs <;> [exact hv; exact neg_ne_zero.mpr hv]
        have hgs : formNorm (galerkinGradForm Vh) s = formNorm (galerkinGradForm Vh) v := by
          dsimp only [s]; split_ifs <;> [rfl; exact formNorm_neg _ _]
        have hls : ℓ s = |ℓ.toLinearMap v| := by
          dsimp only [s]; split_ifs with h0
          · exact (abs_of_nonneg h0).symm
          · rw [show ℓ (-v) = -ℓ v from ℓ.toLinearMap.map_neg v]
            exact (abs_of_neg (not_le.mp h0)).symm
        exact ((le_div_self (abs_nonneg _) hgv hv_le).trans_eq (by rw [hls, hgs])).trans
          (le_csSup hbdd₂ ⟨s, hs_ne, rfl⟩)
    exact le_antisymm hle₂ hle₁
  · have hsub : ∀ v : Vh, v = 0 := fun v ↦ (not_nontrivial_iff_subsingleton.mp hnt).elim v 0
    have hempty : {r : ℝ | ∃ v : Vh, v ≠ 0 ∧ r = ℓ v / formNorm (galerkinGradForm Vh) v} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro v hv; exact (hv (hsub v)).elim
    rw [hempty, Real.sSup_empty, dualFormNorm_def]
    have h0 : {r : ℝ | ∃ v : Vh, formNorm (galerkinGradForm Vh) v ≤ 1 ∧ r = |ℓ.toLinearMap v|} =
        {0} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨v, _, hr⟩ ↦ by rw [hr, hsub v, ℓ.toLinearMap.map_zero, abs_zero],
        fun hr ↦ ⟨0, by rw [formNorm_zero]; exact zero_le_one,
          by rw [hr, ℓ.toLinearMap.map_zero, abs_zero]⟩⟩
    rw [h0, csSup_singleton]

end SubspaceForms

/-! ### Middle-Slot Compactness Bounds and Weak Steady Navier--Stokes Existence -/

section WeakExistence

private theorem eLpNorm_w1pPartialDerivL_le_grad (w : SobolevH10Vec Ω) (i j : Fin d) :
    (eLpNorm (w1pPartialDerivL i (w j : W1p volume Ω 2)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
      formNorm (velocityGradForm Ω) w := by
  rw [← Lp.norm_def, formNorm_velocityGradForm_eq]
  refine (norm_w1pPartialDerivL_le i (w j : W1p volume Ω 2)).trans
    (le_of_sq_le_sq ?_ (norm_nonneg _))
  rw [norm_sobolevH10VecGradL_sq_eq]
  exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖W1p.gradient (w k : W1p volume Ω 2)‖)
    (Finset.mem_univ j)

section BoundedDimWeak

variable (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)

private theorem abs_convective_mid_L3_le {C6 : ℝ} (hC6 : 0 < C6)
    (hL6 : ∀ u : SobolevH10Vec Ω, velocityL6Norm u ≤ C6 * formNorm (velocityGradForm Ω) u)
    (v w z : SobolevH10Vec Ω) : |sobolevConvectiveForm hb hd1 hd3 v z w| ≤ (d : ℝ) ^ 2 * C6 *
      formNorm (velocityGradForm Ω) v * velocityL3Norm w * formNorm (velocityGradForm Ω) z := by
  have := holderTriple_6_3_2; have := holderTriple_2_2_1; rw [sobolevConvectiveForm_apply]
  refine (abs_sum_sum_le (fun i j ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value (v i : W1p volume Ω 2) x * w1pPartialDerivL i (z j : W1p volume Ω 2) x *
        W1p.value (w j : W1p volume Ω 2) x)
      (C6 * formNorm (velocityGradForm Ω) v * velocityL3Norm w * formNorm (velocityGradForm Ω) z)
      fun i j ↦ ?_).trans_eq (by simp only [Fintype.card_fin]; ring)
  have hhold := (integrable_and_abs_integral_mul_mul_le_mid (s := 2)
    (component_memLp_six hd1 hd3 hb v i) (Lp.memLp (w1pPartialDerivL i (z j : W1p volume Ω 2)))
    (component_memLp_three hd1 hd3 hb w j)).2
  have hv6 := (eLpNorm_component_six_le_velocityL6Norm
    (memLp_six_velocityValFun hd1 hd3 hb v) i).trans (hL6 v)
  have hw3 := eLpNorm_component_three_le_velocityL3Norm (memLp_three_velocityValFun hd1 hd3 hb w) j
  exact (hhold.trans (mul_le_mul (mul_le_mul hv6 (eLpNorm_w1pPartialDerivL_le_grad z i j)
    ENNReal.toReal_nonneg (mul_nonneg hC6.le (formNorm_nonneg _ v))) hw3 ENNReal.toReal_nonneg
    (mul_nonneg (mul_nonneg hC6.le (formNorm_nonneg _ v)) (formNorm_nonneg _ z)))).trans_eq
    (by ring)

/-- Middle-slot `L³` bound for Temam's skew-symmetric convective trilinear form on bounded open
`Ω ⊆ ℝ^d` (`1 ≤ d ≤ 3`): there exists `C > 0` such that
`|b*(v, w, z)| ≤ C ‖∇v‖ ‖w‖_{L³(Ω)} ‖∇z‖` for all `v, w, z ∈ H¹₀(Ω; ℝ^d)`. -/
theorem exists_abs_temamTrilinearForm_mid_L3 :
    ∃ C > 0, ∀ v w z : SobolevH10Vec Ω, |temamTrilinearForm hb hd1 hd3 v w z| ≤
      C * formNorm (velocityGradForm Ω) v * velocityL3Norm w * formNorm (velocityGradForm Ω) z := by
  obtain ⟨C6, hC6, hL6⟩ := exists_velocityL6Norm_le_grad (Ω := Ω) hd1 hd3 hb
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨((d : ℝ) ^ 2 + (1 / 2 : ℝ) * (d : ℝ) * Real.sqrt (d : ℝ)) * C6, by positivity,
    fun v w z ↦ ?_⟩
  have h1 := temamTrilinearForm_eq_convective_add_half_div hb hd1 hd3 v w z
  have h2 := integral_div_mul_inner_add_convective_eq_zero hb hd1 hd3 v w z
  let I := ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), sobolevDivH10L v x *
    ∑ j : Fin d, W1p.value (w j : W1p volume Ω 2) x * W1p.value (z j : W1p volume Ω 2) x
  have hrew : temamTrilinearForm hb hd1 hd3 v w z =
      -sobolevConvectiveForm hb hd1 hd3 v z w - (1 / 2 : ℝ) * I := by linarith
  have hc_bd := abs_convective_mid_L3_le hb hd1 hd3 hC6 hL6 v w z
  have hdiv_bd : |I| ≤ (d : ℝ) * Real.sqrt (d : ℝ) * C6 * formNorm (velocityGradForm Ω) v *
      velocityL3Norm w * formNorm (velocityGradForm Ω) z := by
    have hdiv2 : (eLpNorm (sobolevDivH10L v : EuclideanSpace ℝ (Fin d) → ℝ) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
        Real.sqrt (d : ℝ) * formNorm (velocityGradForm Ω) v := by
      rw [← Lp.norm_def]; exact norm_sobolevDivH10L_le_sqrt_dim_mul_grad v
    exact (abs_integral_mul_sum_mul_le_mid (velocityL3Norm_nonneg w)
      (mul_nonneg hC6.le (formNorm_nonneg _ z)) (Lp.memLp (sobolevDivH10L v)) hdiv2
      (fun j ↦ component_memLp_three hd1 hd3 hb w j)
      (fun j ↦
        eLpNorm_component_three_le_velocityL3Norm (memLp_three_velocityValFun hd1 hd3 hb w) j)
      (fun j ↦ component_memLp_six hd1 hd3 hb z j)
      (fun j ↦ (eLpNorm_component_six_le_velocityL6Norm (memLp_six_velocityValFun hd1 hd3 hb z)
        j).trans (hL6 z))).trans_eq (by ring)
  have htri : |temamTrilinearForm hb hd1 hd3 v w z| ≤
      |sobolevConvectiveForm hb hd1 hd3 v z w| + (1 / 2 : ℝ) * |I| := by
    rw [hrew]; exact (abs_sub _ _).trans_eq
      (by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)])
  linarith

/-- Middle-slot `L²`--`H¹₀` interpolation bound for Temam's trilinear form on bounded open
`Ω ⊆ ℝ^d` (`1 ≤ d ≤ 3`): `|b*(v, w, z)| ≤ C ‖∇v‖ ‖w‖_{L²}^{1/2} ‖∇w‖^{1/2} ‖∇z‖`. -/
theorem exists_abs_temamTrilinearForm_mid_interp :
    ∃ C > 0, ∀ v w z : SobolevH10Vec Ω, |temamTrilinearForm hb hd1 hd3 v w z| ≤
      C * formNorm (velocityGradForm Ω) v * Real.sqrt (formNorm (velocityL2Form Ω) w) *
        Real.sqrt (formNorm (velocityGradForm Ω) w) * formNorm (velocityGradForm Ω) z := by
  obtain ⟨C, hC, hL3⟩ := exists_abs_temamTrilinearForm_mid_L3 hb hd1 hd3
  obtain ⟨C3, hC3, hinterp⟩ := exists_velocityL3Norm_le_interp (Ω := Ω) hd1 hd3 hb
  refine ⟨C * C3, mul_pos hC hC3, fun v w z ↦ ?_⟩
  exact ((hL3 v w z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hinterp w) (mul_nonneg hC.le (formNorm_nonneg _ v))) (formNorm_nonneg _ z))).trans_eq (by ring)

private theorem schaefer_grad_bound_of_eq (Vh : Submodule ℝ (SobolevH10Vec Ω)) {ν c : ℝ}
    (hν : 0 < ν) (hc : 0 < c)
    (hcbd : ∀ u : SobolevH10Vec Ω, c * ‖u‖ ≤ formNorm (velocityGradForm Ω) u)
    (f : StrongDual ℝ Vh) (T : Vh → Vh)
    (hT : ∀ u v : Vh, ν * galerkinGradForm Vh (T u) v =
      f v - galerkinTemamForm hb hd1 hd3 Vh u u v) :
    ∀ u : Vh, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → u = θ • T u →
      ‖u‖ ≤ c⁻¹ * (ν⁻¹ * dualFormNorm (galerkinGradForm Vh) f.toLinearMap) := by
  intro u θ hθ0 hθ1 hu
  have heq : ν * formNorm (galerkinGradForm Vh) u ^ 2 = θ * f u := by
    have hu1 : galerkinGradForm Vh u u = θ * galerkinGradForm Vh (T u) u := by
      conv_lhs => arg 1; rw [hu]
      rw [(galerkinGradForm Vh).map_smul θ (T u)]; rfl
    calc ν * formNorm (galerkinGradForm Vh) u ^ 2 = ν * galerkinGradForm Vh u u := by
          rw [formNorm_sq (isInnerProductForm_galerkinGradForm hb Vh)]
      _ = θ * (ν * galerkinGradForm Vh (T u) u) := by rw [hu1]; ring
      _ = θ * f u := by rw [hT u u, galerkinTemamForm_self_eq_zero, sub_zero]
  have hle := heq.le.trans <| (mul_le_mul_of_nonneg_left (le_abs_self _) hθ0).trans <|
    (mul_le_of_le_one_left (abs_nonneg _) hθ1).trans (abs_strongDual_apply_le_dualFormNorm hb f u)
  have hnorm : c * ‖u‖ ≤ formNorm (galerkinGradForm Vh) u := by
    rw [formNorm_galerkinGradForm_eq, ← Submodule.norm_coe]; exact hcbd u.val
  exact ((le_inv_mul_iff₀ hc).mpr hnorm).trans (mul_le_mul_of_nonneg_left
    (real_le_inv_mul_of_sq_le hν (dualFormNorm_nonneg _ _) (formNorm_nonneg _ _) hle)
    (inv_nonneg.mpr hc.le))

private theorem temam_diff_pointwise_bound (Vh : Submodule ℝ (SobolevH10Vec Ω)) {M₀ Cmid R : ℝ}
    (hM₀ : 0 ≤ M₀) (hCmid : 0 ≤ Cmid) (hR1 : 0 ≤ R + 1)
    (hcpl : ∀ x y z : SobolevH10Vec Ω, |temamTrilinearForm hb hd1 hd3 x y z| ≤
      M₀ * Real.sqrt (formNorm (velocityL2Form Ω) x) * Real.sqrt (formNorm (velocityGradForm Ω) x) *
        formNorm (velocityGradForm Ω) y * formNorm (velocityGradForm Ω) z)
    (hmid : ∀ x y z : SobolevH10Vec Ω, |temamTrilinearForm hb hd1 hd3 x y z| ≤
      Cmid * formNorm (velocityGradForm Ω) x * Real.sqrt (formNorm (velocityL2Form Ω) y) *
        Real.sqrt (formNorm (velocityGradForm Ω) y) * formNorm (velocityGradForm Ω) z)
    {u₁ u₂ : Vh} (hn₁ : ‖u₁‖ ≤ R + 1) (hn₂ : ‖u₂‖ ≤ R + 1) (v : Vh) :
    |galerkinTemamForm hb hd1 hd3 Vh (u₁ - u₂) u₁ v +
        galerkinTemamForm hb hd1 hd3 Vh u₂ (u₁ - u₂) v| ≤
      ((M₀ + Cmid) * (R + 1) * Real.sqrt (2 * (R + 1))) *
        Real.sqrt ‖(sobolevH10VecValueL.comp Vh.subtypeL) (u₁ - u₂)‖ * ‖v‖ := by
  have hg₁ : formNorm (velocityGradForm Ω) u₁.val ≤ R + 1 :=
    (formNorm_velocityGradForm_le_norm u₁.val).trans (by rw [Submodule.norm_coe]; exact hn₁)
  have hg₂ : formNorm (velocityGradForm Ω) u₂.val ≤ R + 1 :=
    (formNorm_velocityGradForm_le_norm u₂.val).trans (by rw [Submodule.norm_coe]; exact hn₂)
  have hg_diff : formNorm (velocityGradForm Ω) ((u₁ - u₂ : Vh).val) ≤ 2 * (R + 1) :=
    (formNorm_velocityGradForm_le_norm _).trans (by
      rw [Submodule.norm_coe]; exact (norm_sub_le u₁ u₂).trans (by linarith))
  have hgv := (formNorm_velocityGradForm_le_norm v.val).trans_eq (Submodule.norm_coe v)
  have hL2 : formNorm (velocityL2Form Ω) ((u₁ - u₂ : Vh).val) =
      ‖(sobolevH10VecValueL.comp Vh.subtypeL) (u₁ - u₂)‖ := formNorm_velocityL2Form_eq _
  have h1 : |galerkinTemamForm hb hd1 hd3 Vh (u₁ - u₂) u₁ v| ≤
      M₀ * Real.sqrt ‖(sobolevH10VecValueL.comp Vh.subtypeL) (u₁ - u₂)‖ *
        Real.sqrt (2 * (R + 1)) * (R + 1) * ‖v‖ := by
    rw [galerkinTemamForm_apply, ← hL2]
    exact (hcpl ((u₁ - u₂ : Vh).val) u₁.val v.val).trans (mul_le_mul (mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg_diff) (mul_nonneg hM₀ (Real.sqrt_nonneg _)))
      hg₁ (formNorm_nonneg _ _) (by positivity [formNorm_nonneg (velocityGradForm Ω) u₁.val]))
      hgv (formNorm_nonneg _ _) (by positivity))
  have h2 : |galerkinTemamForm hb hd1 hd3 Vh u₂ (u₁ - u₂) v| ≤
      Cmid * (R + 1) * Real.sqrt ‖(sobolevH10VecValueL.comp Vh.subtypeL) (u₁ - u₂)‖ *
        Real.sqrt (2 * (R + 1)) * ‖v‖ := by
    rw [galerkinTemamForm_apply, ← hL2]
    exact (hmid u₂.val ((u₁ - u₂ : Vh).val) v.val).trans (mul_le_mul (mul_le_mul (mul_le_mul
      (mul_le_mul_of_nonneg_left hg₂ hCmid) le_rfl (Real.sqrt_nonneg _) (by positivity))
      (Real.sqrt_le_sqrt hg_diff) (Real.sqrt_nonneg _) (by positivity))
      hgv (formNorm_nonneg _ _) (by positivity))
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- **General-data weak steady Navier--Stokes existence** on any complete velocity subspace
`Vh ≤ H¹₀(Ω; ℝ^d)` (`1 ≤ d ≤ 3`, `Ω` bounded open), for any viscosity `ν > 0` and forcing
`f : StrongDual ℝ Vh`. -/
theorem exists_isWeakSteadyNSSolution_subspace (Vh : Submodule ℝ (SobolevH10Vec Ω))
    [CompleteSpace Vh] {ν : ℝ} (hν : 0 < ν) (f : StrongDual ℝ Vh) :
    ∃ u : Vh, IsWeakSteadyNSSolution (galerkinGradForm Vh)
      (galerkinTemamForm hb hd1 hd3 Vh) ν f.toLinearMap u := by
  obtain ⟨α, hα, hcoerc_grad⟩ := exists_coercive_subspaceGradBilinL hb Vh
  obtain ⟨c, hc, hcbd⟩ := exists_mul_norm_le_formNorm_velocityGradForm (Ω := Ω) hb
  obtain ⟨Cp, hCp_pos, hCp⟩ := exists_poincare_velocityH10 (Ω := Ω) hb
  obtain ⟨M, hM_pos, hcpl, -⟩ := exists_temamCoupledConst hb hd1 hd3 hCp_pos hCp
  obtain ⟨Cmid, hCmid, hmid_bd⟩ := exists_abs_temamTrilinearForm_mid_interp hb hd1 hd3
  let R := c⁻¹ * (ν⁻¹ * dualFormNorm (galerkinGradForm Vh) f.toLinearMap)
  have hR : 0 ≤ R := mul_nonneg (inv_nonneg.mpr hc.le)
    (mul_nonneg (inv_nonneg.mpr hν.le) (dualFormNorm_nonneg _ _))
  let M₀ := M * (Real.sqrt Cp)⁻¹
  have hM₀ : 0 ≤ M₀ := by positivity
  exact exists_steady_fixed_point_abstract (subspaceGradBilinL Vh) ⟨α, hα, hcoerc_grad⟩
    (subspaceTemamTrilinL hb hd1 hd3 Vh) (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh)
    (subspaceGradBilinL_apply Vh) (subspaceTemamTrilinL_apply hb hd1 hd3 Vh)
    (sobolevH10VecValueL.comp Vh.subtypeL)
    ((isCompactOperator_sobolevH10VecValueL hb).comp_clm Vh.subtypeL) hν hR
    (by positivity : 0 ≤ (M₀ + Cmid) * (R + 1) * Real.sqrt (2 * (R + 1))) f
    (fun T hT ↦ schaefer_grad_bound_of_eq hb hd1 hd3 Vh hν hc hcbd f T hT)
    fun u₁ u₂ v hu₁ hu₂ ↦ temam_diff_pointwise_bound hb hd1 hd3 Vh hM₀ hCmid.le (by linarith)
      hcpl hmid_bd (mem_closedBall_zero_iff.mp hu₁) (mem_closedBall_zero_iff.mp hu₂) v

/-- **General-data weak steady Navier--Stokes existence** on the divergence-free subspace
`solenoidalH10Submodule Ω ≤ H¹₀(Ω; ℝ^d)` (`1 ≤ d ≤ 3`, `Ω` bounded open) for any `ν > 0` and
`f : StrongDual ℝ (solenoidalH10Submodule Ω)`. -/
theorem exists_isWeakSteadyNSSolution_solenoidal {ν : ℝ} (hν : 0 < ν)
    (f : StrongDual ℝ (solenoidalH10Submodule Ω)) : ∃ u : solenoidalH10Submodule Ω,
      IsWeakSteadyNSSolution (galerkinGradForm (solenoidalH10Submodule Ω))
        (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap u :=
  have := completeSpace_solenoidalH10Submodule (Ω := Ω)
  exists_isWeakSteadyNSSolution_subspace hb hd1 hd3 (solenoidalH10Submodule Ω) hν f

/-- Energy stability `‖∇u‖ ≤ ν⁻¹ ‖f‖_{V_h'}` for weak steady Navier--Stokes solutions forced by
`f : StrongDual ℝ Vh`. -/
theorem formNorm_le_of_isWeakSteadyNSSolution_strongDual {Vh : Submodule ℝ (SobolevH10Vec Ω)}
    {ν : ℝ} (hν : 0 < ν) {f : StrongDual ℝ Vh} {u : Vh} (hsol : IsWeakSteadyNSSolution
      (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν f.toLinearMap u) :
    formNorm (galerkinGradForm Vh) u ≤ ν⁻¹ * dualFormNorm (galerkinGradForm Vh) f.toLinearMap :=
  formNorm_le_dualFormNorm_of_isWeakSteadyNSSolution (isInnerProductForm_galerkinGradForm hb Vh)
    hν (dualFormNorm_strongDual_bdd hb Vh f) (galerkinTemamForm_self_eq_zero hb hd1 hd3 Vh u u) hsol

/-- Unforced uniqueness: when `f = 0` and `ν > 0`, `u = 0` is the unique weak steady Navier--Stokes
solution on any velocity subspace `Vh ≤ H¹₀(Ω; ℝ^d)` (`Ω` bounded open, `1 ≤ d ≤ 3`). -/
theorem eq_zero_of_isWeakSteadyNSSolution_zero {Vh : Submodule ℝ (SobolevH10Vec Ω)}
    {ν : ℝ} (hν : 0 < ν) {u : Vh} (hsol : IsWeakSteadyNSSolution
      (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν 0 u) : u = 0 := by
  have hle := formNorm_le_of_isWeakSteadyNSSolution_strongDual hb hd1 hd3 hν (f := 0) hsol
  rw [ContinuousLinearMap.toLinearMap_zero, dualFormNorm_zero, mul_zero] at hle
  exact (formNorm_eq_zero_iff (isInnerProductForm_galerkinGradForm hb Vh)).mp
    (le_antisymm hle (formNorm_nonneg _ u))

end BoundedDimWeak

end WeakExistence

end SteadyNavierStokes
