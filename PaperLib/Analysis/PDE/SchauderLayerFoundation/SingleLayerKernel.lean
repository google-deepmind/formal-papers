/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.HarmonicLayerPotential.Defs
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ChartGeometry
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ChartSurfaceIntegration
import PaperLib.Analysis.PDE.SchauderLayerFoundation.GreenRepresentation
import PaperLib.Analysis.PDE.SchauderLayerFoundation.MaueIntegration
import PaperLib.Analysis.PDE.SchauderLayerFoundation.WeaklySingularKernels
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Single-Layer Potential Regularity, Kelvin Analyticity at Infinity, and Maue Decomposition

Regularity, harmonicity off `∂Ω` and at infinity, constant double-layer identities, and Maue
gradient decomposition for `v_Ω[μ]` on bounded `C^{1,α}` domains `Ω ⊆ ℝⁿ` (`n ≥ 3`) under
standard Lean axioms.

## Main results

* `PaperLib.Analysis.PDE.SchauderLayerFoundation.integrable_singleLayerKernel_mul`,

  `PaperLib.Analysis.PDE.SchauderLayerFoundation`
  `exists_singleLayerPotential_holderOnWith_closedBall`,
  `PaperLib.Analysis.PDE.SchauderLayerFoundation.singleLayerPotential_continuous`:
  surface integrability,
  closed-ball Hölder bounds, and global continuity.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.hasFDerivAt_singleLayerPotential`,
  `PaperLib.Analysis.PDE.SchauderLayerFoundation.harmonicOnNhd_singleLayerPotential`,
  `PaperLib.Analysis.PDE.SchauderLayerFoundation.isHarmonicAtInfinity_singleLayerPotential`:
  differentiability
  and harmonicity off `∂Ω` and at infinity.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.doubleLayerPotential_const_one_eq_one`,
  `PaperLib.Analysis.PDE.SchauderLayerFoundation.doubleLayerPotential_const_one_eq_half`,
  `PaperLib.Analysis.PDE.SchauderLayerFoundation.doubleLayerPotential_const_one_eq_zero`,
  `PaperLib.Analysis.PDE.SchauderLayerFoundation.singleLayerPotential_fderiv_maue_eq`,
  `PaperLib.Analysis.PDE.SchauderLayerFoundation.fderiv_singleLayerPotential_ball3_coord_zero`:
  constant
  double-layer evaluations, Maue gradient decomposition, and unit-ball coordinate evaluation.

## References

* G. B. Folland, *Introduction to Partial Differential Equations*, 2nd ed., 1995, Ch. 3.
* D. Colton and R. Kress, *Integral Equation Methods in Scattering Theory*, SIAM, 2013, Ch. 2.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.SchauderLayerFoundation

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open HolderPotential TauCeti.PDE
open TauCeti (HolderSpace)
open scoped BigOperators ContDiff ENNReal NNReal RealInnerProductSpace

private abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

section KernelAndHolderBounds
private def kernelConst (n : ℕ) : ℝ := ((n : ℝ) * volume.real (ball (0 : Rn n) 1))⁻¹

private lemma kernelConst_pos {n : ℕ} (hn : 1 ≤ n) : 0 < kernelConst n :=
  inv_pos.mpr (mul_pos (by exact_mod_cast hn) (TauCeti.volume_real_unitBall_pos n))

private def unitSphereConst (n : ℕ) : ℝ := (((n : ℝ) - 2) * unitSphereArea n)⁻¹

private lemma unitSphereConst_pos {n : ℕ} (hn : 3 ≤ n) : 0 < unitSphereConst n :=
  inv_pos.mpr (mul_pos (by have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith)
    (unitSphereArea_pos (by omega : 1 ≤ n)))

private lemma laplace_eq_neg_const {n : ℕ} (z : Rn n) :
    laplaceFundamentalSolution n z = -unitSphereConst n * ‖z‖ ^ (2 - (n : ℝ)) := by
  rw [laplaceFundamentalSolution_eq_rpow_div, div_eq_mul_inv, mul_comm, show ((2 - (n : ℝ)) *
    unitSphereArea n)⁻¹ = -unitSphereConst n by rw [show (2 - (n : ℝ)) * unitSphereArea n =
      -(((n : ℝ) - 2) * unitSphereArea n) by ring, inv_neg]; rfl]

private lemma abs_laplace_eq {n : ℕ} (hn : 3 ≤ n) (z : Rn n) :
    |laplaceFundamentalSolution n z| = unitSphereConst n * ‖z‖ ^ (-((n : ℝ) - 2)) := by
  rw [laplace_eq_neg_const, abs_mul, abs_neg, abs_of_pos (unitSphereConst_pos hn),
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), show (2 : ℝ) - n = -((n : ℝ) - 2) by ring]

private lemma measurable_laplace_sub (n : ℕ) (x : Rn n) :
    Measurable (fun y ↦ laplaceFundamentalSolution n (x - y)) := by
  simp_rw [laplace_eq_neg_const]
  exact ((continuous_const.sub continuous_id).norm.measurable.pow_const _).const_mul _

private lemma nonneg_of_ae_abs_le {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)}
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {μ : Rn n → ℝ} {M : ℝ}
    (hM : ∀ᵐ y ∂(euclideanSurfaceMeasure Ω), |μ y| ≤ M) : 0 ≤ M := by
  have hpos := TauCeti.PDE.euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain
    hΩ.isBoundedLipschitzDomain hΩ.nonempty
  have : NeBot (ae (euclideanSurfaceMeasure Ω)) := ae_neBot.mpr fun h0 ↦ by simp [h0] at hpos
  obtain ⟨y, hy⟩ := hM.exists; exact (abs_nonneg (μ y)).trans hy

private lemma ae_extFrontier_bd {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)}
    (μ : HolderSpace α (frontier Ω) ℝ) :
    AEStronglyMeasurable (extFrontierFun Ω fun w ↦ μ w) (euclideanSurfaceMeasure Ω) ∧
      ∀ᵐ y ∂(euclideanSurfaceMeasure Ω), |extFrontierFun Ω (fun w ↦ μ w) y| ≤ ‖μ‖ :=
  ⟨aestronglyMeasurable_extFrontierFun_of_continuous μ.continuous, ae_surface_of_frontier
    fun y hy ↦ by
      rw [extFrontierFun_of_mem _ hy]
      simpa [Real.norm_eq_abs] using TauCeti.HolderSpace.norm_apply_le μ ⟨y, hy⟩⟩

private lemma hasFDerivAt_laplace_sub {n : ℕ} {x y : Rn n} (hne : x - y ≠ 0) :
    HasFDerivAt (fun w ↦ laplaceFundamentalSolution n (w - y))
      (fderiv ℝ (laplaceFundamentalSolution n) (x - y)) x := by
  have h := ((analyticOnNhd_laplaceFundamentalSolution n (x - y)
    (mem_compl_singleton_iff.mpr hne)).differentiableAt.hasFDerivAt).comp x
    ((hasFDerivAt_id x).sub_const y)
  rwa [ContinuousLinearMap.comp_id] at h

private lemma abs_laplace_sub_le_of_two_mul_le {n : ℕ} (hn : 3 ≤ n)
    {x₁ x₂ y : Rn n} {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (h : 2 * ‖x₁ - x₂‖ ≤ ‖x₂ - y‖) :
    |laplaceFundamentalSolution n (x₁ - y) - laplaceFundamentalSolution n (x₂ - y)| ≤
      kernelConst n * (2 : ℝ) ^ (n - 1) * ‖x₁ - x₂‖ ^ γ * ‖x₂ - y‖ ^ (-((n : ℝ) - 2 + γ)) := by
  have h3n : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; have hc_pos := kernelConst_pos (by omega : 1 ≤ n)
  by_cases hx12 : x₁ = x₂
  · subst hx12; simp [Real.zero_rpow hγ₀.ne']
  let d := ‖x₁ - x₂‖; let r := ‖x₂ - y‖
  have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hx12)
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) h
  have hlow : ∀ z ∈ closedBall x₂ d, r / 2 ≤ ‖z - y‖ := fun z hz ↦ by
    rw [mem_closedBall, dist_eq_norm] at hz; have ht := norm_add_le (x₂ - z) (z - y)
    rw [sub_add_sub_cancel, norm_sub_rev x₂ z] at ht; dsimp only [r, d] at h ⊢; linarith
  have hmvt : |laplaceFundamentalSolution n (x₁ - y) - laplaceFundamentalSolution n (x₂ - y)| ≤
      kernelConst n * (2 : ℝ) ^ (n - 1) * r ^ (1 - (n : ℝ)) * d := by
    rw [← Real.norm_eq_abs]
    refine (convex_closedBall x₂ d).norm_image_sub_le_of_norm_fderiv_le (fun z hz ↦
      (hasFDerivAt_laplace_sub (norm_pos_iff.mp (lt_of_lt_of_le (half_pos hr_pos)
        (hlow z hz)))).differentiableAt) (fun z hz ↦ by
      have hne : z - y ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hr_pos) (hlow z hz))
      rw [(hasFDerivAt_laplace_sub hne).fderiv,
        norm_fderiv_laplaceFundamentalSolution (by omega : n ≠ 2) hne]
      have hrpow := (Real.rpow_le_rpow_of_nonpos (half_pos hr_pos) (hlow z hz)
        (by linarith : 1 - (n : ℝ) ≤ 0)).trans_eq (by rw [Real.div_rpow hr_pos.le zero_le_two,
        div_eq_mul_inv, ← Real.rpow_neg zero_le_two, neg_sub, show (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ)
          by simpa using (Nat.cast_sub (by omega : 1 ≤ n)).symm, Real.rpow_natCast, mul_comm])
      exact (mul_le_mul_of_nonneg_left hrpow hc_pos.le).trans_eq (by ring))
      (mem_closedBall_self (norm_nonneg _)) (by rw [mem_closedBall, dist_eq_norm])
  have hd_le : d ^ (1 - γ) ≤ r ^ (1 - γ) :=
    Real.rpow_le_rpow hd_pos.le (by dsimp only [d, r]; linarith) (sub_nonneg.mpr hγ₁.le)
  calc |laplaceFundamentalSolution n (x₁ - y) - laplaceFundamentalSolution n (x₂ - y)|
      ≤ kernelConst n * (2 : ℝ) ^ (n - 1) * r ^ (1 - (n : ℝ)) * (d ^ (1 - γ) * d ^ γ) := by
        simpa only [← Real.rpow_add hd_pos, sub_add_cancel, Real.rpow_one] using hmvt
    _ ≤ kernelConst n * (2 : ℝ) ^ (n - 1) * r ^ (1 - (n : ℝ)) * (r ^ (1 - γ) * d ^ γ) := by gcongr
    _ = kernelConst n * (2 : ℝ) ^ (n - 1) * d ^ γ * ‖x₂ - y‖ ^ (-((n : ℝ) - 2 + γ)) := by
        rw [show kernelConst n * (2 : ℝ) ^ (n - 1) * r ^ (1 - (n : ℝ)) * (r ^ (1 - γ) * d ^ γ) =
          kernelConst n * (2 : ℝ) ^ (n - 1) * d ^ γ * (r ^ (1 - (n : ℝ)) * r ^ (1 - γ)) by ring,
          ← Real.rpow_add hr_pos]; congr 2; ring

/-- Surface integrability of `y ↦ S_n(x - y) * μ(y)` on any bounded `C^{1,α}` domain (`n ≥ 3`)
for bounded measurable boundary densities `μ`. -/
theorem integrable_singleLayerKernel_mul {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {μ : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hμ_m : AEStronglyMeasurable μ (euclideanSurfaceMeasure Ω))
    (hM : ∀ᵐ y ∂(euclideanSurfaceMeasure Ω), |μ y| ≤ M) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦ laplaceFundamentalSolution n (x - y) * μ y)
      (euclideanSurfaceMeasure Ω) := by
  have h3n : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
  obtain ⟨_, _, hglob⟩ := integrable_norm_sub_rpow_neg_surfaceMeasure (by omega : 2 ≤ n)
    hΩ.isBoundedLipschitzDomain (by linarith : 0 ≤ (n : ℝ) - 2) (by linarith)
  refine Integrable.mono' ((hglob x).1.const_mul (unitSphereConst n * M))
    ((measurable_laplace_sub n x).aestronglyMeasurable.mul hμ_m) (hM.mono fun y hy ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_laplace_eq hn]
  exact (mul_le_mul_of_nonneg_left hy (mul_nonneg (unitSphereConst_pos hn).le
    (Real.rpow_nonneg (norm_nonneg _) _))).trans_eq (by ring)

private lemma exists_singleLayerPotential_holder_of_lipschitz {n : ℕ} {Ω : Set (Rn n)}
    (hn : 3 ≤ n) (hΩ : IsBoundedLipschitzDomain Ω) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Rn n → ℝ) {M : ℝ}, 0 ≤ M →
      AEStronglyMeasurable μ (euclideanSurfaceMeasure Ω) →
      (∀ᵐ y ∂(euclideanSurfaceMeasure Ω), |μ y| ≤ M) →
      (∀ x ∈ closedBall (0 : Rn n) R, |singleLayerPotential Ω μ x| ≤ C * M) ∧
      (∀ x₁ ∈ closedBall (0 : Rn n) R, ∀ x₂ ∈ closedBall (0 : Rn n) R,
        |singleLayerPotential Ω μ x₁ - singleLayerPotential Ω μ x₂| ≤ C * M * ‖x₁ - x₂‖ ^ γ) := by
  have h3n : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; have hn2 : 2 ≤ n := by omega
  have hS_pos := unitSphereConst_pos hn; have hc_pos := kernelConst_pos (by omega : 1 ≤ n)
  obtain ⟨C_loc, _, hball⟩ := exists_integral_norm_sub_rpow_neg_ball_le hn2 hΩ
    (by linarith : 0 ≤ (n : ℝ) - 2) (by linarith)
  obtain ⟨C_glob0, _, hglob0⟩ := integrable_norm_sub_rpow_neg_surfaceMeasure hn2 hΩ
    (by linarith : 0 ≤ (n : ℝ) - 2) (by linarith)
  obtain ⟨C_glob1, _, hglob1⟩ := integrable_norm_sub_rpow_neg_surfaceMeasure hn2 hΩ
    (by linarith : 0 ≤ (n : ℝ) - 2 + γ) (by linarith)
  let C_sup := unitSphereConst n * C_glob0; let C_hol := 5 * unitSphereConst n * C_loc *
    (2 * R) ^ (1 - γ) + kernelConst n * (2 : ℝ) ^ (n - 1) * C_glob1
  let C := C_sup + C_hol + 1; refine ⟨C, by positivity, fun μ M hM_nn hμ_m hM ↦ ?_⟩
  let σ := euclideanSurfaceMeasure Ω; let S := laplaceFundamentalSolution n
  have hker (x : Rn n) : ∀ᵐ y ∂σ, |S (x - y) * μ y| ≤
      (unitSphereConst n * M) * ‖x - y‖ ^ (-((n : ℝ) - 2)) := hM.mono fun y hy ↦ by
    rw [abs_mul, abs_laplace_eq hn]; exact (mul_le_mul_of_nonneg_left hy
      (by positivity)).trans_eq (by ring)
  have hint (x : Rn n) : Integrable (fun y ↦ S (x - y) * μ y) σ := Integrable.mono'
    ((hglob0 x).1.const_mul (unitSphereConst n * M)) ((measurable_laplace_sub n
    x).aestronglyMeasurable.mul hμ_m) ((hker x).mono fun y hy ↦ by rwa [Real.norm_eq_abs])
  refine ⟨fun x _ ↦ ?_, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  · rw [singleLayerPotential_def, ← setIntegral_univ]
    have hle : C_sup ≤ C := by dsimp only [C]; linarith [show 0 ≤ C_hol by positivity]
    exact (abs_setIntegral_mono_rpow (M_T := C_glob0) (mul_nonneg hS_pos.le hM_nn) Subset.rfl
      (hglob0 x).1.integrableOn (by rw [setIntegral_univ]; exact (hglob0 x).2)
      (hint x).integrableOn (ae_restrict_of_ae (hker x))).trans
      (by dsimp only [C_sup] at hle; nlinarith)
  · by_cases hx12 : x₁ = x₂
    · subst hx12; simp [Real.zero_rpow hγ₀.ne']
    let d := ‖x₁ - x₂‖; have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hx12)
    let F₁ := fun y ↦ S (x₁ - y) * μ y; let F₂ := fun y ↦ S (x₂ - y) * μ y
    rw [singleLayerPotential_def, singleLayerPotential_def, ← integral_sub (hint x₁) (hint x₂),
      show (fun y ↦ F₁ y - F₂ y) = F₁ - F₂ from rfl,
      ← integral_add_compl (s := ball x₂ (2 * d)) measurableSet_ball ((hint x₁).sub (hint x₂))]
    have hsub : ball x₂ (2 * d) ⊆ ball x₁ (3 * d) := fun y hy ↦ by
      rw [mem_ball, dist_eq_norm, norm_sub_rev] at hy ⊢
      exact (norm_sub_le_norm_sub_add_norm_sub x₁ x₂ y).trans_lt (by dsimp [d] at hy ⊢; linarith)
    have h1 := abs_setIntegral_mono_rpow (mul_nonneg hS_pos.le hM_nn) hsub
      (hball x₁ (by positivity : 0 < 3 * d)).1 (hball x₁ (by positivity : 0 < 3 * d)).2
      (hint x₁).integrableOn (ae_restrict_of_ae (hker x₁))
    have h2 := abs_setIntegral_mono_rpow (mul_nonneg hS_pos.le hM_nn) Subset.rfl
      (hball x₂ (by positivity : 0 < 2 * d)).1 (hball x₂ (by positivity : 0 < 2 * d)).2
      (hint x₂).integrableOn (ae_restrict_of_ae (hker x₂))
    rw [show (n : ℝ) - 1 - ((n : ℝ) - 2) = 1 by ring, Real.rpow_one] at h1 h2
    have hd_rpow : d ≤ (2 * R) ^ (1 - γ) * d ^ γ := by
      rw [mem_closedBall_zero_iff] at hx₁ hx₂
      simpa only [← Real.rpow_add hd, sub_add_cancel, Real.rpow_one] using
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd.le (le_trans (norm_sub_le x₁ x₂)
        (by linarith) : d ≤ 2 * R) (sub_nonneg.mpr hγ₁.le)) (Real.rpow_nonneg hd.le γ)
    have htri : |∫ y in ball x₂ (2 * d), F₁ y ∂σ - ∫ y in ball x₂ (2 * d), F₂ y ∂σ| ≤
        5 * unitSphereConst n * C_loc * M * d :=
      (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    have hball_bd : |∫ y in ball x₂ (2 * d), (F₁ - F₂) y ∂σ| ≤
        5 * unitSphereConst n * C_loc * (2 * R) ^ (1 - γ) * M * d ^ γ := by
      change |∫ y in ball x₂ (2 * d), (F₁ y - F₂ y) ∂σ| ≤ _
      rw [integral_sub (hint x₁).integrableOn (hint x₂).integrableOn]
      exact htri.trans ((mul_le_mul_of_nonneg_left hd_rpow (by positivity)).trans_eq (by ring))
    let B_ext := kernelConst n * (2 : ℝ) ^ (n - 1) * M * d ^ γ
    have hcompl_bd : |∫ y in (ball x₂ (2 * d))ᶜ, (F₁ - F₂) y ∂σ| ≤
        kernelConst n * (2 : ℝ) ^ (n - 1) * C_glob1 * M * d ^ γ :=
      (abs_setIntegral_mono_rpow (M_T := C_glob1) (by positivity : 0 ≤ B_ext) (subset_univ _)
        (hglob1 x₂).1.integrableOn (by rw [setIntegral_univ]; exact (hglob1 x₂).2)
        ((hint x₁).sub (hint x₂)).integrableOn <| by
          rw [ae_restrict_iff' measurableSet_ball.compl]; filter_upwards [hM] with y hμy hy_c
          rw [mem_compl_iff, mem_ball, not_lt, dist_eq_norm, norm_sub_rev y x₂] at hy_c
          rw [Pi.sub_apply, show F₁ y - F₂ y = (S (x₁ - y) - S (x₂ - y)) * μ y by
            dsimp only [F₁, F₂]; ring, abs_mul]
          exact (mul_le_mul (abs_laplace_sub_le_of_two_mul_le hn hγ₀ hγ₁ hy_c) hμy (abs_nonneg _)
            (by positivity)).trans_eq (by dsimp only [B_ext]; ring)).trans_eq
        (by dsimp only [B_ext]; ring)
    have hC_hol : C_hol ≤ C := by dsimp only [C]; linarith [show 0 ≤ C_sup by positivity]
    exact (abs_add_le _ _).trans ((add_le_add hball_bd hcompl_bd).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC_hol hM_nn) (Real.rpow_nonneg hd.le _)).trans_eq'
      (by dsimp only [C_hol]; ring)))

/-- Uniform `C^{0,α}` estimate for the single-layer potential on any closed ball
`closedBall 0 R` (`R > 0`) on a bounded `C^{1,α}` domain (`n ≥ 3`, `0 < α < 1`). -/
theorem exists_singleLayerPotential_holderOnWith_closedBall {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : EuclideanSpace ℝ (Fin n) → ℝ) {M : ℝ},
      AEStronglyMeasurable μ (euclideanSurfaceMeasure Ω) →
      (∀ᵐ y ∂(euclideanSurfaceMeasure Ω), |μ y| ≤ M) →
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        |singleLayerPotential Ω μ x| ≤ C * M) ∧
      (∀ x₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        ∀ x₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        |singleLayerPotential Ω μ x₁ - singleLayerPotential Ω μ x₂| ≤
          C * M * ‖x₁ - x₂‖ ^ (α : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := exists_singleLayerPotential_holder_of_lipschitz hn
    hΩ.isBoundedLipschitzDomain hα₀ hα₁ hR
  exact ⟨C, hC, fun μ M hμ_m hM ↦ hbd μ (nonneg_of_ae_abs_le hΩ hM) hμ_m hM⟩

/-- Global continuity of the single-layer potential `v_Ω[μ]` on `ℝⁿ` for `μ ∈ C^{0,α}(∂Ω)`
(`n ≥ 3`). -/
theorem singleLayerPotential_continuous {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n)
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (μ : HolderSpace α (frontier Ω) ℝ) :
    Continuous (singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w)) := by
  rw [Metric.continuous_iff]; intro x ε hε
  obtain ⟨C, hC, hbd⟩ := exists_singleLayerPotential_holder_of_lipschitz hn
    hΩ.isBoundedLipschitzDomain (γ := 1 / 2) (by norm_num) (by norm_num)
    (by positivity : 0 < ‖x‖ + 1)
  obtain ⟨hμ_m, hμ_bd⟩ := ae_extFrontier_bd μ; let M₁ := C * (‖μ‖ + 1)
  have hM₁ : 0 < M₁ := by positivity
  refine ⟨min 1 ((ε / (2 * M₁)) ^ (2 : ℕ)), lt_min one_pos (by positivity), fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢; rw [Real.norm_eq_abs]
  have hy_m : y ∈ closedBall (0 : Rn n) (‖x‖ + 1) := by
    rw [mem_closedBall_zero_iff]; linarith [norm_sub_norm_le y x, hy.trans_le (min_le_left _ _)]
  have hsq : ‖y - x‖ ^ (1 / 2 : ℝ) ≤ ε / (2 * M₁) := by
    have hp := Real.rpow_le_rpow (norm_nonneg _) (hy.le.trans (min_le_right _ _))
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
  exact (((hbd _ (norm_nonneg μ) hμ_m hμ_bd).2 y hy_m x
    (mem_closedBall_zero_iff.mpr (by linarith))).trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (by linarith [norm_nonneg μ] : ‖μ‖ ≤ ‖μ‖ + 1) hC.le) hsq (by positivity) (by positivity))
    ).trans_lt (by rw [show M₁ * (ε / (2 * M₁)) = ε / 2 by field_simp [hM₁.ne']]; linarith)
end KernelAndHolderBounds

section DifferentiationAndHarmonicity
private lemma dist_ge_half_of_mem_ball {n : ℕ} {Ω : Set (Rn n)} {x : Rn n} {r : ℝ}
    (hball : ball x r ⊆ (frontier Ω)ᶜ) {z y : Rn n} (hz : z ∈ ball x (r / 2))
    (hy : y ∈ frontier Ω) : r / 2 ≤ ‖z - y‖ := by
  have hy_out : y ∉ ball x r := fun hmem ↦ hball hmem hy
  rw [mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hy_out; rw [mem_ball, dist_eq_norm] at hz
  have ht := norm_add_le (x - z) (z - y); rw [sub_add_sub_cancel, norm_sub_rev x z] at ht; linarith

private lemma norm_fderiv_fderiv_laplace_le (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : Rn n}, w ≠ 0 →
      ‖fderiv ℝ (fderiv ℝ (laplaceFundamentalSolution n)) w‖ ≤ C * ‖w‖ ^ (-(n : ℝ)) := by
  let cS := -unitSphereConst n; let g : Rn n → ℝ := fun y ↦ ‖y‖ ^ (2 - (n : ℝ))
  refine ⟨|cS| * |2 - (n : ℝ)| * (|-(n : ℝ)| + 1), by positivity, fun {w} hw ↦ ?_⟩
  have hg_cd : ContDiffAt ℝ 2 g w :=
    (contDiffAt_norm ℝ hw).rpow_const_of_ne (norm_ne_zero_iff.mpr hw)
  have hfd_eq : fderiv ℝ (laplaceFundamentalSolution n) =ᶠ[𝓝 w] fun y ↦ cS • fderiv ℝ g y := by
    rw [show laplaceFundamentalSolution n = fun y ↦ cS * g y from
      funext fun y ↦ laplace_eq_neg_const y]
    filter_upwards [(hg_cd.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt
      (by norm_num)] with y hy; simpa [smul_eq_mul] using (hy.hasFDerivAt.const_mul cS).fderiv
  have hfd2_eq : fderiv ℝ (fderiv ℝ (laplaceFundamentalSolution n)) w =
      cS • fderiv ℝ (fderiv ℝ g) w := by
    have hpi : (fun y : Rn n ↦ cS • fderiv ℝ g y) = cS • fderiv ℝ g := rfl
    rw [hfd_eq.fderiv_eq, hpi, fderiv_const_smul
      ((hg_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
  have hit := TauCeti.norm_iteratedFDeriv_two_norm_rpow_le (2 - (n : ℝ)) hw
  rw [show (2 - (n : ℝ)) - 2 = -(n : ℝ) by ring] at hit
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  rw [hfd2_eq, smul_apply, smul_apply, smul_eq_mul,
    Real.norm_eq_abs, abs_mul]
  have h2 := iteratedFDeriv_two_apply (𝕜 := ℝ) g w ![v, u]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  rw [← h2]
  calc |cS| * ‖iteratedFDeriv ℝ 2 g w ![v, u]‖
      ≤ |cS| * (‖iteratedFDeriv ℝ 2 g w‖ * ∏ i : Fin 2, ‖![v, u] i‖) :=
        mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.le_opNorm _ _) (abs_nonneg _)
    _ ≤ |cS| * ((|2 - (n : ℝ)| * (|-(n : ℝ)| + 1) * ‖w‖ ^ (-(n : ℝ))) * (‖v‖ * ‖u‖)) := by
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hit (mul_nonneg (norm_nonneg v) (norm_nonneg u)))
          (abs_nonneg _)
    _ = |cS| * |2 - (n : ℝ)| * (|-(n : ℝ)| + 1) * ‖w‖ ^ (-(n : ℝ)) * ‖v‖ * ‖u‖ := by ring

private lemma aestronglyMeasurable_fderiv_laplace_sub {n : ℕ} (hn : 3 ≤ n) (x : Rn n)
    (σ : Measure (Rn n)) :
    AEStronglyMeasurable (fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x - y)) σ := by
  simp_rw [fderiv_laplaceFundamentalSolution (by omega : n ≠ 2)]
  exact ((measurable_const.mul ((continuous_const.sub continuous_id).norm.measurable.pow_const
    _)).smul (((innerSL ℝ (E := Rn n)).continuous.comp
    (continuous_const.sub continuous_id)).measurable)).aestronglyMeasurable

/-- Surface integrability of `y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x - y)` away from
`frontier Ω`. -/
theorem integrable_fderiv_laplaceFundamentalSolution_of_notMem_frontier {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ frontier Ω) :
    Integrable (fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x - y))
      (euclideanSurfaceMeasure Ω) := by
  have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain hΩ
  have h3n : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
  obtain ⟨r, hr, hball⟩ := isOpen_iff.mp isClosed_frontier.isOpen_compl x hx
  refine Integrable.of_bound (aestronglyMeasurable_fderiv_laplace_sub hn x _)
    (kernelConst n * (r / 2) ^ (1 - (n : ℝ))) (ae_surface_of_frontier fun y hy ↦ ?_)
  have hdist := dist_ge_half_of_mem_ball hball (mem_ball_self (half_pos hr)) hy
  rw [norm_fderiv_laplaceFundamentalSolution (by omega)
    (norm_pos_iff.mp (lt_of_lt_of_le (half_pos hr) hdist))]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (half_pos hr) hdist (by linarith))
    (kernelConst_pos (by omega : 1 ≤ n)).le

/-- Surface integrability of `y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x - y) w₀ * μ y` away
from `frontier Ω` for bounded measurable densities `μ`. -/
theorem integrable_fderiv_laplaceFundamentalSolution_mul_of_notMem_frontier {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ frontier Ω) (w₀ : EuclideanSpace ℝ (Fin n))
    {μ : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hμ_m : AEStronglyMeasurable μ (euclideanSurfaceMeasure Ω))
    (hM : ∀ᵐ y ∂(euclideanSurfaceMeasure Ω), |μ y| ≤ M) :
    Integrable (fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x - y) w₀ * μ y)
      (euclideanSurfaceMeasure Ω) := by
  have := nonneg_of_ae_abs_le hΩ hM
  have hint := (integrable_fderiv_laplaceFundamentalSolution_of_notMem_frontier
    hn hΩ hx).apply_continuousLinearMap w₀
  refine Integrable.mono' (hint.norm.const_mul M) (hint.aestronglyMeasurable.mul hμ_m)
    (hM.mono fun y hy ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M]
  exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)

/-- Fréchet differentiability of the single-layer potential `v_Ω[μ]` off `frontier Ω` for bounded
measurable boundary densities `μ`. -/
theorem hasFDerivAt_singleLayerPotential {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ frontier Ω) {μ : EuclideanSpace ℝ (Fin n) → ℝ}
    {M : ℝ} (hμ_m : AEStronglyMeasurable μ (euclideanSurfaceMeasure Ω))
    (hM : ∀ᵐ y ∂(euclideanSurfaceMeasure Ω), |μ y| ≤ M) :
    HasFDerivAt (singleLayerPotential Ω μ)
      (∫ y, μ y • fderiv ℝ (laplaceFundamentalSolution n) (x - y) ∂(euclideanSurfaceMeasure Ω))
      x := by
  have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain hΩ
  have h3n : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; have hM_nn := nonneg_of_ae_abs_le hΩ hM
  obtain ⟨r, hr, hball⟩ := isOpen_iff.mp isClosed_frontier.isOpen_compl x hx
  let δ := r / 2; have hδ : 0 < δ := half_pos hr
  rw [show singleLayerPotential Ω μ = fun w ↦ ∫ y, laplaceFundamentalSolution n (w - y) * μ y
    ∂(euclideanSurfaceMeasure Ω) from funext fun w ↦ singleLayerPotential_def Ω μ w]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun z y ↦ μ y •
      fderiv ℝ (laplaceFundamentalSolution n) (z - y)) (ball_mem_nhds x hδ)
    (Eventually.of_forall fun z ↦ (measurable_laplace_sub n z).aestronglyMeasurable.mul hμ_m)
    (integrable_singleLayerKernel_mul hn hΩ hμ_m hM x)
    (hμ_m.smul (aestronglyMeasurable_fderiv_laplace_sub hn x _)) ?_
    (integrable_const (M * (kernelConst n * δ ^ (1 - (n : ℝ))))) ?_
  · filter_upwards [hM, ae_surface_of_frontier fun y hy ↦ hy] with y hy_M hy z hz
    have hdist := dist_ge_half_of_mem_ball hball hz hy
    rw [norm_smul, Real.norm_eq_abs, norm_fderiv_laplaceFundamentalSolution (by omega)
      (norm_pos_iff.mp (lt_of_lt_of_le hδ hdist))]
    exact mul_le_mul hy_M (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hδ hdist
      (by linarith)) (kernelConst_pos (by omega : 1 ≤ n)).le) (by positivity) hM_nn
  · filter_upwards [ae_surface_of_frontier fun y hy ↦ hy] with y hy z hz
    exact ((hasFDerivAt_laplace_sub (norm_pos_iff.mp (lt_of_lt_of_le hδ (dist_ge_half_of_mem_ball
      hball hz hy)))).const_mul (μ y)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦
        mul_comm _ _)

/-- Directional evaluation of `fderiv ℝ (singleLayerPotential Ω μ) x w₀` away from `frontier Ω`. -/
theorem fderiv_singleLayerPotential_apply {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ frontier Ω) (w₀ : EuclideanSpace ℝ (Fin n))
    {μ : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hμ_m : AEStronglyMeasurable μ (euclideanSurfaceMeasure Ω))
    (hM : ∀ᵐ y ∂(euclideanSurfaceMeasure Ω), |μ y| ≤ M) :
    fderiv ℝ (singleLayerPotential Ω μ) x w₀ =
      ∫ y, fderiv ℝ (laplaceFundamentalSolution n) (x - y) w₀ * μ y
        ∂(euclideanSurfaceMeasure Ω) := by
  have := nonneg_of_ae_abs_le hΩ hM
  have hint_f := integrable_fderiv_laplaceFundamentalSolution_of_notMem_frontier hn hΩ hx
  have hint : Integrable (fun y ↦ μ y • fderiv ℝ (laplaceFundamentalSolution n) (x - y))
      (euclideanSurfaceMeasure Ω) := Integrable.mono' (hint_f.norm.const_mul M)
    (hμ_m.smul hint_f.aestronglyMeasurable) (hM.mono fun y hy ↦ by
      rw [norm_smul, Real.norm_eq_abs, mul_comm M]
      exact (mul_le_mul_of_nonneg_right hy (norm_nonneg _)).trans_eq (mul_comm _ _))
  rw [(hasFDerivAt_singleLayerPotential hn hΩ hx hμ_m hM).fderiv,
    ContinuousLinearMap.integral_apply hint w₀]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp [smul_eq_mul, mul_comm])

private lemma harmonicOnNhd_integral_laplace_sub {n : ℕ} {σ : Measure (Rn n)} [IsFiniteMeasure σ]
    {U S : Set (Rn n)} (hU : IsOpen U) (hS_meas : MeasurableSet S) (hS_ae : ∀ᵐ y ∂σ, y ∈ S)
    {c : Rn n → ℝ} (hc_m : AEStronglyMeasurable c σ) {p : Rn n → Rn n} (hp_c : ContinuousOn p S)
    {F : Rn n → Rn n → ℝ} (hF_m : ∀ x ∈ U, AEStronglyMeasurable (F x) σ)
    (hF_eq : ∀ᵐ y ∂σ, ∀ w ∈ U, F w y = c y * laplaceFundamentalSolution n (w - p y))
    (hne : ∀ x ∈ U, ∀ y ∈ S, x - p y ≠ 0) {B₀ B₁ B₂ : ℝ}
    (hbd : ∀ᵐ y ∂σ, ∀ x ∈ U, ‖F x y‖ ≤ B₀ ∧
      ‖c y • fderiv ℝ (laplaceFundamentalSolution n) (x - p y)‖ ≤ B₁ ∧
      ‖c y • fderiv ℝ (fderiv ℝ (laplaceFundamentalSolution n)) (x - p y)‖ ≤ B₂) :
    HarmonicOnNhd (fun x ↦ ∫ y, F x y ∂σ) U := by
  let : NormedAddCommGroup (Rn n →L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (Rn n →L[ℝ] ℝ) := inferInstance
  let : NormedAddCommGroup (Rn n →L[ℝ] Rn n →L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (Rn n →L[ℝ] Rn n →L[ℝ] ℝ) := inferInstance
  let : ContinuousENorm (Rn n →L[ℝ] Rn n →L[ℝ] ℝ) := inferInstance
  let S₁ := fderiv ℝ (laplaceFundamentalSolution n)
  let S₂ := fderiv ℝ (fderiv ℝ (laplaceFundamentalSolution n))
  let F' : Rn n → Rn n → (Rn n →L[ℝ] ℝ) := fun x y ↦ c y • S₁ (x - p y)
  let F'' : Rn n → Rn n → (Rn n →L[ℝ] Rn n →L[ℝ] ℝ) := fun x y ↦ c y • S₂ (x - p y)
  have hS1_c : ContinuousOn S₁ ({0}ᶜ) :=
    (analyticOnNhd_fderiv_laplaceFundamentalSolution n).continuousOn
  have hS2_c : ContinuousOn S₂ ({0}ᶜ) := fun z hz ↦
    (analyticOnNhd_fderiv_laplaceFundamentalSolution n z hz).fderiv.continuousAt.continuousWithinAt
  have hσ_eq : σ.restrict S = σ := Measure.restrict_eq_self_of_ae_mem hS_ae
  have hF'_m : ∀ x ∈ U, AEStronglyMeasurable (F' x) σ := fun x hx ↦ hc_m.smul <| by
    rw [← hσ_eq]; exact (hS1_c.comp (continuousOn_const.sub hp_c) fun y hy ↦
      mem_compl_singleton_iff.mpr (hne x hx y hy)).aestronglyMeasurable hS_meas
  have hF''_m : ∀ x ∈ U, AEStronglyMeasurable (F'' x) σ := fun x hx ↦ hc_m.smul <| by
    rw [← hσ_eq]; exact (hS2_c.comp (continuousOn_const.sub hp_c) fun y hy ↦
      mem_compl_singleton_iff.mpr (hne x hx y hy)).aestronglyMeasurable hS_meas
  let u := fun x ↦ ∫ y, F x y ∂σ; let u' := fun x ↦ ∫ y, F' x y ∂σ
  let u'' := fun x ↦ ∫ y, F'' x y ∂σ
  have hu_fd : ∀ x ∈ U, HasFDerivAt u (u' x) x := fun x hx ↦
    hasFDerivAt_integral_of_dominated_of_fderiv_le (hU.mem_nhds hx)
      (eventually_of_mem (hU.mem_nhds hx) hF_m) (Integrable.of_bound (hF_m x hx) B₀
        (hbd.mono fun y hy ↦ (hy x hx).1)) (hF'_m x hx) (hbd.mono fun y hy z hz ↦ (hy z hz).2.1)
      (integrable_const B₁) ((hS_ae.and hF_eq).mono fun y ⟨hy, heq⟩ z hz ↦
        ((hasFDerivAt_laplace_sub (hne z hz y hy)).const_mul (c y)).congr_of_eventuallyEq
          (eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ heq w hw))
  have hu'_fd : ∀ x ∈ U, HasFDerivAt u' (u'' x) x := fun x hx ↦
    hasFDerivAt_integral_of_dominated_of_fderiv_le (hU.mem_nhds hx)
      (eventually_of_mem (hU.mem_nhds hx) hF'_m) (Integrable.of_bound (hF'_m x hx) B₁
        (hbd.mono fun y hy ↦ (hy x hx).2.1)) (hF''_m x hx)
      (hbd.mono fun y hy z hz ↦ (hy z hz).2.2) (integrable_const B₂) (hS_ae.mono fun y hy z hz ↦ by
        have h := ((analyticOnNhd_fderiv_laplaceFundamentalSolution n (z - p y)
          (mem_compl_singleton_iff.mpr (hne z hz y hy))).differentiableAt.hasFDerivAt).comp z
          ((hasFDerivAt_id z).sub_const (p y))
        rw [ContinuousLinearMap.comp_id] at h; exact h.const_smul (c y))
  have hu''_c : ContinuousOn u'' U := continuousOn_of_dominated hF''_m
    (fun z hz ↦ hbd.mono fun y hy ↦ (hy z hz).2.2) (integrable_const B₂) (hS_ae.mono fun y hy ↦
      (continuousOn_const (c := c y)).smul (hS2_c.comp (continuous_id.sub
        continuous_const).continuousOn fun z hz ↦ mem_compl_singleton_iff.mpr (hne z hz y hy)))
  intro x hx; refine ⟨contDiffAt_succ_iff_hasFDerivAt.mpr ⟨u', ⟨U, hU.mem_nhds hx, hu_fd⟩,
    contDiffAt_succ_iff_hasFDerivAt.mpr ⟨u'', ⟨U, hU.mem_nhds hx, hu'_fd⟩,
      contDiffAt_zero.mpr ⟨U, hU.mem_nhds hx, hu''_c⟩⟩⟩, ?_⟩
  filter_upwards [hU.mem_nhds hx] with z hz
  have hev : fderiv ℝ u =ᶠ[𝓝 z] u' :=
    Eventually.mono (hU.mem_nhds hz) fun w hw ↦ (hu_fd w hw).fderiv
  have hint_z : Integrable (fun y ↦ F'' z y) σ :=
    Integrable.of_bound (hF''_m z hz) B₂ (hbd.mono fun y hy ↦ (hy z hz).2.2)
  rw [TauCeti.laplacian_eq_traceL, hev.fderiv_eq, (hu'_fd z hz).fderiv, Pi.zero_apply,
    ContinuousLinearMap.traceL_apply]
  have hint_i1 : ∀ i, Integrable (fun y ↦ (F'' z y) (stdOrthonormalBasis ℝ (Rn n) i)) σ := fun i ↦
    (ContinuousLinearMap.apply ℝ (Rn n →L[ℝ] ℝ) (stdOrthonormalBasis ℝ (Rn n) i)).integrable_comp
      hint_z
  have heval : ∀ i, (u'' z (stdOrthonormalBasis ℝ (Rn n) i)) (stdOrthonormalBasis ℝ (Rn n) i) =
      ∫ y, (F'' z y (stdOrthonormalBasis ℝ (Rn n) i)) (stdOrthonormalBasis ℝ (Rn n) i) ∂σ :=
    fun i ↦ by
      change ((∫ y, F'' z y ∂σ) (stdOrthonormalBasis ℝ (Rn n) i))
        (stdOrthonormalBasis ℝ (Rn n) i) = _
      rw [ContinuousLinearMap.integral_apply hint_z (stdOrthonormalBasis ℝ (Rn n) i),
        ContinuousLinearMap.integral_apply (hint_i1 i) (stdOrthonormalBasis ℝ (Rn n) i)]
  have hint_i : ∀ i,
      Integrable (fun y ↦ (F'' z y (stdOrthonormalBasis ℝ (Rn n) i))
        (stdOrthonormalBasis ℝ (Rn n) i)) σ :=
    fun i ↦ (ContinuousLinearMap.apply ℝ ℝ (stdOrthonormalBasis ℝ (Rn n) i)).integrable_comp
      (hint_i1 i)
  simp_rw [heval]
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  refine integral_eq_zero_of_ae (hS_ae.mono fun y hy ↦ ?_)
  dsimp only
  simp_rw [← ContinuousLinearMap.traceL_apply]
  have hfd : (fun w ↦ fderiv ℝ (laplaceFundamentalSolution n) (w - p y)) =
      fderiv ℝ (fun w ↦ laplaceFundamentalSolution n (w - p y)) :=
    funext fun w ↦ (fderiv_comp_sub _).symm
  dsimp only [F'', S₂]
  rw [map_smul, smul_eq_mul, ← fderiv_comp_sub (p y), hfd, ← TauCeti.laplacian_eq_traceL,
    (harmonicAt_laplaceFundamentalSolution_sub n
      (sub_ne_zero.mp (hne z hz y hy))).2.eq_of_nhds, Pi.zero_apply, mul_zero, Pi.zero_apply]

/-- Harmonicity of the single-layer potential `v_Ω[μ]` off `∂Ω` (`n ≥ 3`). -/
theorem harmonicOnNhd_singleLayerPotential {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (μ : HolderSpace α (frontier Ω) ℝ) :
    HarmonicOnNhd (singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w)) (frontier Ω)ᶜ := by
  let σ := euclideanSurfaceMeasure Ω; let μe := extFrontierFun Ω fun w ↦ μ w
  have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain hΩ
  have h3n : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
  obtain ⟨hμ_m, hμ_bd⟩ := ae_extFrontier_bd μ
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := norm_fderiv_fderiv_laplace_le n
  have hp_id : ContinuousOn (fun y : Rn n ↦ y) (frontier Ω) := continuousOn_id
  intro x₀ hx₀; obtain ⟨r, hr, hball⟩ := isOpen_iff.mp isClosed_frontier.isOpen_compl x₀ hx₀
  let δ := r / 2; have hδ : 0 < δ := half_pos hr
  have hdist : ∀ x ∈ ball x₀ δ, ∀ y ∈ frontier Ω, δ ≤ ‖x - y‖ :=
    fun x hx y hy ↦ dist_ge_half_of_mem_ball hball hx hy
  have hne : ∀ x ∈ ball x₀ δ, ∀ y ∈ frontier Ω, x - y ≠ 0 :=
    fun x hx y hy ↦ norm_pos_iff.mp (lt_of_lt_of_le hδ (hdist x hx y hy))
  have hharm_U : HarmonicOnNhd (fun x ↦ ∫ y, laplaceFundamentalSolution n (x - y) * μe y ∂σ)
      (ball x₀ δ) := by
    refine harmonicOnNhd_integral_laplace_sub isOpen_ball isClosed_frontier.measurableSet
      (ae_surface_of_frontier fun _ h ↦ h) hμ_m hp_id
      (fun x _ ↦ (measurable_laplace_sub n x).aestronglyMeasurable.mul hμ_m)
      (Eventually.of_forall fun y w _ ↦ mul_comm _ _) hne
      (B₀ := unitSphereConst n * δ ^ (2 - (n : ℝ)) * ‖μ‖)
      (B₁ := ‖μ‖ * (kernelConst n * δ ^ (1 - (n : ℝ)))) (B₂ := ‖μ‖ * (C₂ * δ ^ (-(n : ℝ)))) ?_
    filter_upwards [hμ_bd, ae_surface_of_frontier fun y hy ↦ hy] with y hμy hy x hx
    refine ⟨?_, ?_, ?_⟩
    · rw [Real.norm_eq_abs, abs_mul, abs_laplace_eq hn, show -((n : ℝ) - 2) = 2 - (n : ℝ) by ring]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hδ
        (hdist x hx y hy) (by linarith)) (unitSphereConst_pos hn).le) hμy (abs_nonneg _)
        (mul_nonneg (unitSphereConst_pos hn).le (Real.rpow_nonneg hδ.le _))
    · rw [norm_smul, Real.norm_eq_abs,
        norm_fderiv_laplaceFundamentalSolution (by omega : n ≠ 2) (hne x hx y hy)]
      exact mul_le_mul hμy (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hδ
        (hdist x hx y hy) (by linarith)) (kernelConst_pos (by omega : 1 ≤ n)).le) (by positivity)
        (norm_nonneg _)
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
      rw [smul_apply, smul_apply, smul_eq_mul,
        Real.norm_eq_abs, abs_mul]
      have hle :=
        ((fderiv ℝ (fderiv ℝ (laplaceFundamentalSolution n)) (x - y) v).le_opNorm u).trans
          (mul_le_mul_of_nonneg_right
            ((fderiv ℝ (fderiv ℝ (laplaceFundamentalSolution n)) (x - y)).le_opNorm v)
            (norm_nonneg u))
      have hbd2 := (hC₂ (hne x hx y hy)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hδ (hdist x hx y hy) (by linarith)) hC₂_nn)
      calc |μe y| * ‖(fderiv ℝ (fderiv ℝ (laplaceFundamentalSolution n)) (x - y) v) u‖
          ≤ ‖μ‖ * (C₂ * δ ^ (-(n : ℝ)) * ‖v‖ * ‖u‖) :=
            mul_le_mul hμy (hle.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hbd2 (norm_nonneg v)) (norm_nonneg u)))
              (norm_nonneg _) (norm_nonneg _)
        _ = ‖μ‖ * (C₂ * δ ^ (-(n : ℝ))) * ‖v‖ * ‖u‖ := by ring
  rw [show singleLayerPotential Ω μe = fun x ↦ ∫ y, laplaceFundamentalSolution n (x - y) * μe y ∂σ
    from funext fun x ↦ singleLayerPotential_def Ω _ x]
  exact hharm_U x₀ (mem_ball_self hδ)
end DifferentiationAndHarmonicity

section HarmonicAtInfinity
private lemma rpow_mul_laplace_inv_sq_smul_sub {n : ℕ} {a b : Rn n} (ha : a ≠ 0) :
    ‖a‖ ^ (2 - (n : ℝ)) * laplaceFundamentalSolution n ((‖a‖ ^ 2)⁻¹ • a - b) =
      -unitSphereConst n * (1 - 2 * ⟪a, b⟫_ℝ + ‖a‖ ^ 2 * ‖b‖ ^ 2) ^ ((2 - (n : ℝ)) / 2) := by
  have hnorm_sq : ‖a‖ ^ 2 * ‖(‖a‖ ^ 2)⁻¹ • a - b‖ ^ 2 = 1 - 2 * ⟪a, b⟫_ℝ + ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by positivity), real_inner_smul_left]
    field_simp [norm_ne_zero_iff.mpr ha]
  rw [laplace_eq_neg_const, ← mul_assoc, mul_comm (‖a‖ ^ (2 - (n : ℝ))),
    mul_assoc (-unitSphereConst n), ← Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
    ← Real.sqrt_sq (mul_nonneg (norm_nonneg a) (norm_nonneg _)), Real.sqrt_eq_rpow,
    mul_pow, hnorm_sq, ← Real.rpow_mul (by rw [← hnorm_sq]; positivity)]
  congr 2; ring

private lemma rpow_mul_abs_mul_le {n : ℕ} {y z : Rn n} {R₀ q K μz M c : ℝ}
    (hz : z ≠ 0) (hzR : ‖z‖ ≤ R₀) (hq : q ≤ 0)
    (hk : 1 ≤ 2 - (n : ℝ) - q) (hK : 0 ≤ K) (hM : 0 ≤ M) (hμz : |μz| ≤ M)
    (hdist : (3 / 4 : ℝ) * ‖z‖⁻¹ ≤ ‖y - (‖z‖ ^ 2)⁻¹ • z‖) (hc_nn : 0 ≤ c)
    (hc : c ≤ K * ‖y - (‖z‖ ^ 2)⁻¹ • z‖ ^ q) :
    |‖z‖ ^ (2 - (n : ℝ)) * μz| * c ≤ M * K * (3 / 4 : ℝ) ^ q * R₀ ^ (2 - (n : ℝ) - q) := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hle := Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) (inv_pos.mpr hz_pos)) hdist hq
  rw [Real.mul_rpow (by norm_num) (inv_nonneg.mpr hz_pos.le), ← Real.rpow_neg_one ‖z‖,
    ← Real.rpow_mul hz_pos.le] at hle
  have hp : ‖z‖ ^ (2 - (n : ℝ)) * ‖y - (‖z‖ ^ 2)⁻¹ • z‖ ^ q ≤
      (3 / 4 : ℝ) ^ q * R₀ ^ (2 - (n : ℝ) - q) :=
    ((mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hz_pos.le _)).trans_eq
      (by rw [mul_left_comm, ← Real.rpow_add hz_pos]; congr 2; ring)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz_pos.le hzR (by linarith)) (by positivity))
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hz_pos.le _)]
  exact ((mul_le_mul (mul_le_mul_of_nonneg_left hμz (Real.rpow_nonneg hz_pos.le _)) hc
    hc_nn (by positivity)).trans_eq (by ring)).trans
    ((mul_le_mul_of_nonneg_left hp (mul_nonneg hM hK)).trans_eq (by ring))

/-- Harmonicity at infinity of the single-layer potential `v_Ω[μ]` for `μ ∈ C^{0,α}(∂Ω)`
(`n ≥ 3`). -/
theorem isHarmonicAtInfinity_singleLayerPotential {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (μ : HolderSpace α (frontier Ω) ℝ) :
    IsHarmonicAtInfinity (singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w)) := by
  let σ := euclideanSurfaceMeasure Ω; let μe := extFrontierFun Ω fun w ↦ μ w
  have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain hΩ
  have h3n : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hS_pos := unitSphereConst_pos hn; have hc_pos := kernelConst_pos (by omega : 1 ≤ n)
  obtain ⟨hμ_m, hμ_bd⟩ := ae_extFrontier_bd μ
  obtain ⟨R₀, _, hball_cl⟩ := exists_ball_containing_closure hΩ.isBounded
  have hfr_cb : frontier Ω ⊆ closedBall 0 R₀ :=
    frontier_subset_closure.trans (hball_cl.trans ball_subset_closedBall)
  let r := (4 * R₀ + 2)⁻¹; have hr : 0 < r := by positivity
  let Q : Rn n → Rn n → ℝ := fun y z ↦ 1 - 2 * ⟪y, z⟫_ℝ + ‖y‖ ^ 2 * ‖z‖ ^ 2
  let K : Rn n → Rn n → ℝ := fun y z ↦ -unitSphereConst n * Q y z ^ ((2 - (n : ℝ)) / 2)
  let p : Rn n → Rn n := fun z ↦ (‖z‖ ^ 2)⁻¹ • z; let v : Rn n → ℝ := fun y ↦ ∫ z, K y z * μe z ∂σ
  have hQ_ge : ∀ {y z}, y ∈ ball 0 r → z ∈ frontier Ω → 1 / 4 ≤ Q y z := fun {y z} hy hz ↦ by
    have h1 := mul_le_mul (mem_ball_zero_iff.mp hy).le (mem_closedBall_zero_iff.mp (hfr_cb hz))
      (norm_nonneg _) hr.le
    have h2 : r * R₀ < 1 / 4 := by dsimp only [r]; rw [inv_mul_lt_iff₀ (by positivity)]; linarith
    have h3 : ‖⟪y, z⟫_ℝ‖ ≤ ‖y‖ * ‖z‖ := norm_inner_le_norm y z
    rw [Real.norm_eq_abs] at h3; dsimp only [Q]
    nlinarith [sq_nonneg (‖y‖ * ‖z‖), (abs_le.mp h3).2]
  have hK_eq : ∀ {y z : Rn n}, z ≠ 0 →
      K y z = ‖z‖ ^ (2 - (n : ℝ)) * laplaceFundamentalSolution n (y - p z) := fun {y z} hz ↦ by
    rw [laplaceFundamentalSolution_sub_comm, rpow_mul_laplace_inv_sq_smul_sub hz]
    dsimp only [K, Q, p]; rw [real_inner_comm y z, mul_comm (‖y‖ ^ 2) (‖z‖ ^ 2)]
  have hdist_p : ∀ {y z}, y ∈ ball 0 r → z ∈ frontier Ω → z ≠ 0 →
      (3 / 4 : ℝ) * ‖z‖⁻¹ ≤ ‖y - p z‖ := fun {y z} hy hz hz0 ↦ by
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0; have hp_norm : ‖p z‖ = ‖z‖⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp [hz_pos.ne']
    have htri := norm_sub_le_norm_sub_add_norm_sub (p z) y 0
    simp only [sub_zero, norm_sub_rev _ y] at htri; rw [hp_norm] at htri
    have hr_le : r ≤ (4 * ‖z‖)⁻¹ :=
      inv_anti₀ (by positivity) (by linarith [mem_closedBall_zero_iff.mp (hfr_cb hz)])
    linarith [(mem_ball_zero_iff.mp hy).le.trans hr_le,
      show (4 * ‖z‖)⁻¹ = (1 / 4 : ℝ) * ‖z‖⁻¹ by ring]
  have hS_ae : ∀ᵐ z ∂σ, z ∈ frontier Ω \ ({0} : Set (Rn n)) :=
    (ae_surface_of_frontier fun _ h ↦ h).and <| by
      rw [ae_iff]; convert surfaceMeasure_singleton_eq_zero (by omega : 2 ≤ n)
        hΩ.isBoundedLipschitzDomain 0; simp
  have hS_meas : MeasurableSet (frontier Ω \ ({0} : Set (Rn n))) :=
    isClosed_frontier.measurableSet.diff (measurableSet_singleton 0)
  have hσ_eq : σ.restrict (frontier Ω \ ({0} : Set (Rn n))) = σ :=
    Measure.restrict_eq_self_of_ae_mem hS_ae
  have hp_cont : ContinuousOn p (frontier Ω \ {0}) :=
    ((continuousOn_id.norm.pow 2).inv₀ fun (_ : Rn n) (hz : _ ∈ frontier Ω \ ({0} : Set (Rn n))) ↦
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (mem_singleton_iff.not.mp hz.2))).smul continuousOn_id
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := norm_fderiv_fderiv_laplace_le n
  have hne_p : ∀ {y z}, y ∈ ball 0 r → z ∈ frontier Ω → z ≠ 0 → y - p z ≠ 0 :=
    fun hy hz hz0 ↦ norm_pos_iff.mp (lt_of_lt_of_le
      (mul_pos (by norm_num) (inv_pos.mpr (norm_pos_iff.mpr hz0))) (hdist_p hy hz hz0))
  have hpow_m : AEStronglyMeasurable (fun z : Rn n ↦ ‖z‖ ^ (2 - (n : ℝ)) * μe z) σ := by
    rw [← hσ_eq]
    exact ((continuousOn_id.norm.rpow_const fun (_ : Rn n) (hz : _ ∈ frontier Ω \ ({0} : Set _)) ↦
      Or.inl (norm_ne_zero_iff.mpr (mem_singleton_iff.not.mp hz.2))).aestronglyMeasurable
      hS_meas).mul (hμ_m.mono_measure Measure.restrict_le_self)
  have hv_harm : HarmonicOnNhd v (ball 0 r) := by
    refine harmonicOnNhd_integral_laplace_sub isOpen_ball hS_meas hS_ae hpow_m hp_cont
      (fun y hy ↦ by
        have hK_c : ContinuousOn (fun z ↦ K y z) (frontier Ω \ {0}) := continuousOn_const.mul
          ((by dsimp only [Q]; fun_prop : Continuous (Q y)).continuousOn.rpow_const fun z hz ↦
            Or.inl (by linarith [hQ_ge hy hz.1]))
        rw [← hσ_eq]; exact (hK_c.aestronglyMeasurable hS_meas).mul
          (hμ_m.mono_measure Measure.restrict_le_self))
      (hS_ae.mono fun z hz _ _ ↦ by rw [hK_eq hz.2]; ring) (fun _ hy _ hz ↦ hne_p hy hz.1 hz.2)
      (B₀ := unitSphereConst n * (1 / 4 : ℝ) ^ ((2 - (n : ℝ)) / 2) * ‖μ‖)
      (B₁ := ‖μ‖ * kernelConst n * (3 / 4 : ℝ) ^ (1 - (n : ℝ)) * R₀ ^ (2 - (n : ℝ) - (1 - n)))
      (B₂ := ‖μ‖ * C₂ * (3 / 4 : ℝ) ^ (-(n : ℝ)) * R₀ ^ (2 - (n : ℝ) - (-n))) ?_
    filter_upwards [hμ_bd, hS_ae] with z hμz hz y hy
    have hdist := hdist_p hy hz.1 hz.2; have hne := hne_p hy hz.1 hz.2
    have hz_le : ‖z‖ ≤ R₀ := mem_closedBall_zero_iff.mp (hfr_cb hz.1)
    refine ⟨?_, ?_, ?_⟩
    · rw [Real.norm_eq_abs, abs_mul]; dsimp only [K]; rw [abs_mul, abs_neg, abs_of_pos hS_pos,
        abs_of_nonneg (Real.rpow_nonneg (by linarith [hQ_ge hy hz.1]) _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by norm_num)
        (hQ_ge hy hz.1) (by linarith)) hS_pos.le) hμz (abs_nonneg _) (by positivity)
    · rw [norm_smul, Real.norm_eq_abs]
      exact rpow_mul_abs_mul_le hz.2 hz_le (by linarith) (by linarith) hc_pos.le
        (norm_nonneg μ) hμz hdist (norm_nonneg _)
        (by rw [norm_fderiv_laplaceFundamentalSolution (by omega) hne]; rfl)
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
      rw [smul_apply, smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
      have hle :=
        ((fderiv ℝ (fderiv ℝ (laplaceFundamentalSolution n)) (y - p z) w).le_opNorm u).trans
          (mul_le_mul_of_nonneg_right
            ((fderiv ℝ (fderiv ℝ (laplaceFundamentalSolution n)) (y - p z)).le_opNorm w)
            (norm_nonneg u))
      have hbd := rpow_mul_abs_mul_le (q := -(n : ℝ)) hz.2 hz_le (by linarith) (by linarith) hC₂_nn
        (norm_nonneg μ) hμz hdist (by positivity) (hC₂ hne)
      calc |‖z‖ ^ (2 - (n : ℝ)) * μe z| *
              ‖(fderiv ℝ (fderiv ℝ (laplaceFundamentalSolution n)) (y - p z) w) u‖
          ≤ |‖z‖ ^ (2 - (n : ℝ)) * μe z| *
              (‖fderiv ℝ (fderiv ℝ (laplaceFundamentalSolution n)) (y - p z)‖ * ‖w‖ * ‖u‖) :=
            mul_le_mul_of_nonneg_left hle (abs_nonneg _)
        _ = (|‖z‖ ^ (2 - (n : ℝ)) * μe z| *
              ‖fderiv ℝ (fderiv ℝ (laplaceFundamentalSolution n)) (y - p z)‖) * ‖w‖ * ‖u‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbd (norm_nonneg w))
              (norm_nonneg u)
  refine isHarmonicAtInfinity_iff.mpr ⟨v, hv_harm 0 (mem_ball_self hr), ?_⟩
  rw [eventually_nhdsWithin_iff]; filter_upwards [ball_mem_nhds 0 hr] with y _ hy0
  rw [kelvinTransform_eq_smul_inv_norm_sq _ hy0, smul_eq_mul,
    show (Module.finrank ℝ (Rn n) : ℝ) = n by simp, singleLayerPotential_def, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by
    dsimp only [v]; rw [← mul_assoc, rpow_mul_laplace_inv_sq_smul_sub hy0])
end HarmonicAtInfinity

section DoubleLayerConstAndMaue
private lemma green_const_one {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)} (hn : 3 ≤ n)
    (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (x : Rn n) :
    let w := doubleLayerPotential (by omega : 0 < n) Ω (extFrontierFun Ω fun _ ↦ 1) x
    (x ∈ Ω → w = 1) ∧ (x ∈ frontier Ω → w = (2 : ℝ)⁻¹) ∧ (x ∈ (closure Ω)ᶜ → w = 0) := by
  let u := HarmonicClosureC1Holder.constCLM (α := α) (U := Ω) 1
  have hn' : extFrontierFun Ω (fun z ↦ HarmonicClosureC1Holder.normalDerivCLM hΩ u z) = 0 :=
    funext fun y ↦ by
      by_cases hy : y ∈ frontier Ω
      · rw [extFrontierFun_of_mem _ hy, HarmonicClosureC1Holder.normalDerivCLM_apply,
          HarmonicClosureC1Holder.gradHolder_eq, show u.toClosureC1Holder =
            ClosureC1Holder.constCLM 1 from ClosureC1Holder.ext fun _ ↦ by simp [u],
          ClosureC1Holder.gradHolder_constCLM, TauCeti.HolderSpace.zero_apply, zero_apply,
          Pi.zero_apply]
      · rw [extFrontierFun_of_notMem _ hy, Pi.zero_apply]
  have hr := green_representation_ckHolder hn hα₀ hα₁ hΩ u x
  rw [show (fun z ↦ HarmonicClosureC1Holder.boundaryTraceCLM hΩ u z) = fun _ ↦ (1 : ℝ) from
      funext fun _ ↦ by simp [u], hn', singleLayerPotential_zero, sub_zero] at hr
  exact ⟨fun hx ↦ by simpa [u] using hr.1 hx, fun hx ↦ by simpa [u] using hr.2.1 hx, hr.2.2⟩

/-- Interior constant evaluation of the double-layer potential: `w_Ω[1](x) = 1` for `x ∈ Ω`. -/
theorem doubleLayerPotential_const_one_eq_one {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    doubleLayerPotential (by omega : 0 < n) Ω (extFrontierFun Ω fun _ ↦ 1) x = 1 :=
  (green_const_one hn hα₀ hα₁ hΩ x).1 hx

/-- Boundary constant evaluation of the double-layer potential: `w_Ω[1](x) = 1/2` for `x ∈ ∂Ω`.
-/
theorem doubleLayerPotential_const_one_eq_half {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) :
    doubleLayerPotential (by omega : 0 < n) Ω (extFrontierFun Ω fun _ ↦ 1) x = (2 : ℝ)⁻¹ :=
  (green_const_one hn hα₀ hα₁ hΩ x).2.1 hx

/-- Exterior constant evaluation of the double-layer potential: `w_Ω[1](x) = 0` for
`x ∈ (closure Ω)ᶜ`. -/
theorem doubleLayerPotential_const_one_eq_zero {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (closure Ω)ᶜ) :
    doubleLayerPotential (by omega : 0 < n) Ω (extFrontierFun Ω fun _ ↦ 1) x = 0 :=
  (green_const_one hn hα₀ hα₁ hΩ x).2.2 hx

private lemma coe_le_one_of_ckDomain {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)}
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) : (α : ℝ) ≤ 1 :=
  let ⟨_, _, _, _, _, hck⟩ := TauCeti.PDE.isBoundedCkHolderDomain_iff.mp hΩ
  (MeasureTheory.hasCkHolderBoundary_iff.mp hck).2.2.2.1

private def holderSpaceOfContDiffOne {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0}
    (hα : (α : ℝ) ≤ 1) {K : Set E} (hK : IsCompact K) {f : E → F} (hf : ContDiff ℝ 1 f) :
    HolderSpace α K F := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  refine TauCeti.HolderSpace.ofBoundedContinuousFunction (BoundedContinuousFunction.mkOfCompact
    ⟨fun z : K ↦ f z.val, hf.continuous.comp continuous_subtypeVal⟩) ?_
  by_cases hne : K.Nonempty
  · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E); have hR0 : 0 ≤ R :=
      let ⟨x, hx⟩ := hne; (norm_nonneg x).trans (mem_closedBall_zero_iff.mp (hR hx))
    obtain ⟨x₁, _, hx₁⟩ := (isCompact_closedBall (0 : E) R).exists_isMaxOn
      (let ⟨x, hx⟩ := hne; ⟨x, hR hx⟩) (hf.continuous_fderiv one_ne_zero).norm.continuousOn
    let L : ℝ≥0 := ⟨‖fderiv ℝ f x₁‖, norm_nonneg _⟩; let D : ℝ≥0 := ⟨2 * R, by positivity⟩
    have hlip : LipschitzWith L (fun z : K ↦ f z.val) :=
      LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
        rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
        exact (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
          (fun z _ ↦ hf.differentiable one_ne_zero z) (fun _ hz ↦ hx₁ hz)
          (hR z₂.property) (hR z₁.property)
    have hdiam : ∀ z₁ z₂ : K, edist z₁ z₂ ≤ D := fun z₁ z₂ ↦ by
      rw [Subtype.edist_eq, edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_; change ‖z₁.val - z₂.val‖ ≤ 2 * R
      exact (norm_sub_le z₁.val z₂.val).trans (by
        linarith [mem_closedBall_zero_iff.mp (hR z₁.property),
          mem_closedBall_zero_iff.mp (hR z₂.property)])
    exact (hlip.holderWith.of_le hdiam (NNReal.coe_le_coe.mp hα)).memHolder
  · have : IsEmpty K := ⟨fun z ↦ hne ⟨z.val, z.property⟩⟩
    exact (HolderWith.of_isEmpty (C := 0) (r := α)).memHolder

private lemma holderSpaceOfContDiffOne_apply {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0}
    (hα : (α : ℝ) ≤ 1) {K : Set E} (hK : IsCompact K) {f : E → F} (hf : ContDiff ℝ 1 f)
    (z : K) : holderSpaceOfContDiffOne hα hK hf z = f z.val := by
  rw [holderSpaceOfContDiffOne, TauCeti.HolderSpace.ofBoundedContinuousFunction_apply]; rfl

private def boundaryC1HolderOfContDiffTwo {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)}
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {g : Rn n → ℝ} (hg : ContDiff ℝ 2 g) :
    BoundaryC1Holder α Ω :=
  let hα := coe_le_one_of_ckDomain hΩ; let hfr :=
    hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hgrad_cd : ContDiff ℝ 1 (gradient g) := by
    rw [show gradient g = fun x ↦ toDualSymmL (fderiv ℝ g x) from
      funext fun _ ↦ by simp [gradient, toDualSymmL_apply]]
    exact toDualSymmL.contDiff.comp (hg.fderiv_right (m := 1) (by norm_num))
  let gradAmb := holderSpaceOfContDiffOne hα hfr hgrad_cd; let νH := c1OutwardNormalHolder hα hΩ
  let dotH := (innerSL ℝ : Rn n →L[ℝ] Rn n →L[ℝ] ℝ).compHolder₂ gradAmb νH
  let gradH := gradAmb - (ContinuousLinearMap.lsmul ℝ ℝ).compHolder₂ dotH νH
  BoundaryC1Holder.mkOfDomain hΩ (holderSpaceOfContDiffOne hα hfr (hg.of_le (by norm_num))) gradH
    (fun x ↦ by
      simp only [gradH, dotH, νH, gradAmb, TauCeti.HolderSpace.sub_apply,
        ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.lsmul_apply,
        c1OutwardNormalHolder_apply hα hΩ x, innerSL_apply_apply ℝ, holderSpaceOfContDiffOne_apply,
        inner_sub_left, real_inner_smul_left]
      rw [real_inner_self_eq_norm_sq, norm_c1OutwardNormal
        (isC1Domain_of_isBoundedCkHolderDomain hΩ) x.property]; ring)
    (fun x ↦ holderSpaceOfContDiffOne_apply hα hfr (hg.of_le (by norm_num)) x) (fun x ↦ by
      have hfd := (hg.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0) x.val).hasFDerivAt
      have heq : innerSL ℝ (gradient g x.val) = fderiv ℝ g x.val := by
        ext v; rw [innerSL_apply_apply ℝ, inner_gradient_left]
      have hsub := (heq ▸ hfd.congr_fderiv hfd.fderiv.symm).hasFDerivWithinAt.sub
        ((hasFDerivWithinAt_const_inner_c1OutwardNormal hΩ x.property).const_smul (dotH x))
      have hL_eq : innerSL ℝ (gradient g x.val) - dotH x • innerSL ℝ (c1OutwardNormal
            (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω x.val) = innerSL ℝ (gradH x) := by
        ext v; simp [gradH, dotH, νH, gradAmb, c1OutwardNormalHolder_apply hα hΩ x,
          innerSL_apply_apply ℝ, holderSpaceOfContDiffOne_apply]
      rw [hL_eq] at hsub
      exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp) (by simp))

private lemma contDiff_radialCutoff_mul_laplace_four {n : ℕ} (x : Rn n) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ 2 (fun y : Rn n ↦
      Real.smoothTransition (4 / r * ‖y - x‖ - 1) * laplaceFundamentalSolution n (x - y)) := by
  rw [contDiff_iff_contDiffAt]; intro y; by_cases hy : ‖y - x‖ < r / 4
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (by rwa [mem_ball, dist_eq_norm])] with z hz
    rw [mem_ball, dist_eq_norm] at hz
    simp [Real.smoothTransition.zero_of_nonpos (show 4 / r * ‖z - x‖ - 1 ≤ 0 by
      rw [sub_nonpos, div_mul_eq_mul_div, div_le_one hr]; linarith)]
  · push Not at hy; have hyx : y ≠ x := fun h ↦ by
      rw [h, sub_self, norm_zero] at hy; linarith [show 0 < r / 4 by positivity]
    exact (((Real.smoothTransition.contDiff (n := 2)).contDiffAt).comp y
      ((contDiffAt_const.mul ((contDiffAt_norm ℝ (sub_ne_zero.mpr hyx)).comp y
        (contDiff_id.sub contDiff_const).contDiffAt)).sub contDiffAt_const)).mul
      (((analyticOnNhd_laplaceFundamentalSolution n (x - y)
        (mem_compl_singleton_iff.mpr (sub_ne_zero.mpr hyx.symm))).contDiffAt).comp y
        (contDiff_const.sub contDiff_id).contDiffAt)

private lemma integrable_inner_mul_fderiv_laplace {n : ℕ} {α : ℝ≥0} {Ω : Set (Rn n)}
    (hn : 3 ≤ n) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {x : Rn n} (hx : x ∉ frontier Ω)
    {g : Rn n → Rn n} (hg_m : AEStronglyMeasurable g (euclideanSurfaceMeasure Ω)) {M : ℝ}
    (hg_bd : ∀ᵐ y ∂(euclideanSurfaceMeasure Ω), ‖g y‖ ≤ M) (v w : Rn n) :
    Integrable (fun y ↦ ⟪g y, v⟫_ℝ * fderiv ℝ (laplaceFundamentalSolution n) (x - y) w)
      (euclideanSurfaceMeasure Ω) := by
  simpa only [mul_comm] using integrable_fderiv_laplaceFundamentalSolution_mul_of_notMem_frontier
    hn hΩ hx w (M := M * ‖v‖) (continuous_inner.comp_aestronglyMeasurable
      (hg_m.prodMk aestronglyMeasurable_const)) (hg_bd.mono fun y hy ↦
        (abs_real_inner_le_norm (g y) v).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg v)))

/-- **Maue Gradient Decomposition** of `Dv_Ω[μ](x) w₀` off `∂Ω` around a boundary basepoint
`z₀ ∈ ∂Ω` on a bounded `C^{1,α}` domain (`n ≥ 3`). -/
theorem singleLayerPotential_fderiv_maue_eq {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (μ : HolderSpace α (frontier Ω) ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ frontier Ω)
    {z₀ : EuclideanSpace ℝ (Fin n)} (hz₀ : z₀ ∈ frontier Ω) (w₀ : EuclideanSpace ℝ (Fin n)) :
    let ν := c1OutwardNormal (by omega : 0 < n) Ω; let σ := euclideanSurfaceMeasure Ω
    let μ_ext := extFrontierFun Ω fun w ↦ μ w; let c := ⟪w₀, ν z₀⟫_ℝ; let wT := w₀ - c • ν z₀
    fderiv ℝ (singleLayerPotential Ω μ_ext) x w₀ = -(μ ⟨z₀, hz₀⟩ * c) *
      doubleLayerPotential (by omega : 0 < n) Ω (extFrontierFun Ω fun _ ↦ 1) x +
      ∫ y, fderiv ℝ (laplaceFundamentalSolution n) (x - y) w₀ * (μ_ext y - μ ⟨z₀, hz₀⟩) ∂σ +
      μ ⟨z₀, hz₀⟩ * c * ∫ y, fderiv ℝ (laplaceFundamentalSolution n) (x - y) (ν z₀ - ν y) ∂σ +
      μ ⟨z₀, hz₀⟩ * ∫ y, (1 - ⟪ν y, ν z₀⟫_ℝ) *
        fderiv ℝ (laplaceFundamentalSolution n) (x - y) wT ∂σ +
      μ ⟨z₀, hz₀⟩ * ∫ y, ⟪ν y - ν z₀, wT⟫_ℝ *
        fderiv ℝ (laplaceFundamentalSolution n) (x - y) (ν z₀) ∂σ := by
  intro ν σ μ_ext c wT
  have hC1 := isC1Domain_of_isBoundedCkHolderDomain hΩ
  have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain hΩ
  obtain ⟨hμ_m, hμ_bd⟩ := ae_extFrontier_bd μ; have hν_m := aestronglyMeasurable_c1OutwardNormal hΩ
  let dS : Rn n → (Rn n →L[ℝ] ℝ) := fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x - y)
  have hfd_eq := fderiv_singleLayerPotential_apply hn hΩ hx w₀ hμ_m hμ_bd; let μ₀ := μ ⟨z₀, hz₀⟩
  have hint_f := integrable_fderiv_laplaceFundamentalSolution_of_notMem_frontier hn hΩ hx
  have h_all (v : Rn n) : Integrable (fun y ↦ dS y v) σ := hint_f.apply_continuousLinearMap v
  have h_split1 : ∫ y, dS y w₀ * μ_ext y ∂σ =
      (∫ y, dS y w₀ * (μ_ext y - μ₀) ∂σ) + μ₀ * ∫ y, dS y w₀ ∂σ := by
    rw [show (fun y ↦ dS y w₀ * (μ_ext y - μ₀)) = fun y ↦ dS y w₀ * μ_ext y - μ₀ * dS y w₀ from
      funext fun _ ↦ by ring, integral_sub
      (integrable_fderiv_laplaceFundamentalSolution_mul_of_notMem_frontier hn hΩ hx w₀ hμ_m hμ_bd)
      ((h_all w₀).const_mul μ₀), integral_const_mul]; ring
  have h_w₀ : ∫ y, dS y w₀ ∂σ = (∫ y, dS y wT ∂σ) + c * ∫ y, dS y (ν z₀) ∂σ := by
    rw [show (fun y ↦ dS y w₀) = fun y ↦ dS y wT + c * dS y (ν z₀) from funext fun y ↦ by
        rw [show w₀ = wT + c • ν z₀ by dsimp only [wT]; abel, map_add, map_smul, smul_eq_mul],
      integral_add (h_all wT) ((h_all (ν z₀)).const_mul c), integral_const_mul]
  obtain ⟨r, hr, hball⟩ := isOpen_iff.mp isClosed_frontier.isOpen_compl x hx
  have hν_int : Integrable (fun y ↦ dS y (ν y)) σ :=
    Integrable.mono' hint_f.norm ((continuous_fst.clm_apply
        continuous_snd).comp_aestronglyMeasurable (hint_f.aestronglyMeasurable.prodMk hν_m))
      (ae_surface_of_frontier fun y hy ↦ by
        rw [Real.norm_eq_abs, ← Real.norm_eq_abs]
        exact (ContinuousLinearMap.le_opNorm _ _).trans_eq
          (by rw [norm_c1OutwardNormal hC1 hy, mul_one]))
  have h_νz₀ : ∫ y, dS y (ν z₀) ∂σ =
      -doubleLayerPotential (by omega : 0 < n) Ω (extFrontierFun Ω fun _ ↦ 1) x +
        ∫ y, dS y (ν z₀ - ν y) ∂σ := by
    have hdl : doubleLayerPotential (by omega : 0 < n) Ω (extFrontierFun Ω fun _ ↦ 1) x =
        -∫ y, dS y (ν y) ∂σ := by
      rw [doubleLayerPotential_def]; congr 1; exact integral_congr_ae
        (ae_surface_of_frontier fun y hy ↦ by dsimp only; rw [extFrontierFun_of_mem _ hy, mul_one])
    simp_rw [map_sub]; rw [integral_sub (h_all (ν z₀)) hν_int, hdl]; ring
  let u : Rn n → ℝ := fun y ↦
    Real.smoothTransition (4 / r * ‖y - x‖ - 1) * laplaceFundamentalSolution n (x - y)
  have hu_cd : ContDiff ℝ 2 u := contDiff_radialCutoff_mul_laplace_four x hr
  let U := boundaryC1HolderOfContDiffTwo hΩ hu_cd
  have hM_ae : extFrontierFun Ω (tangentialCurlDerivCLM hΩ (ν z₀) wT U) =ᵐ[σ]
      fun y ↦ -(⟪ν y, ν z₀⟫_ℝ * dS y wT - ⟪ν y, wT⟫_ℝ * dS y (ν z₀)) := by
    refine ae_surface_of_frontier fun y hy ↦ ?_
    have hy_not : r ≤ ‖y - x‖ :=
      not_lt.mp fun h ↦ hball (by rwa [mem_ball, dist_eq_norm]) hy
    have hev_u : u =ᶠ[𝓝 y] fun z ↦ laplaceFundamentalSolution n (x - z) := by
      filter_upwards [(isOpen_lt continuous_const (continuous_id.sub
        continuous_const).norm).mem_nhds (by change r / 2 < ‖y - x‖; linarith)] with z hz
      dsimp only [u]; rw [Real.smoothTransition.one_of_one_le (by
        rw [le_sub_iff_add_le]; norm_num; rw [div_mul_eq_mul_div, le_div_iff₀ hr]
        linarith [show r / 2 < ‖z - x‖ from hz]), one_mul]
    have hxy_ne : x - y ≠ 0 := sub_ne_zero.mpr (by intro h; subst h; simp at hy_not; linarith)
    have hfd_u : fderiv ℝ u y = -dS y := by
      have hd := ((analyticOnNhd_laplaceFundamentalSolution n (x - y)
        (mem_compl_singleton_iff.mpr hxy_ne)).differentiableAt.hasFDerivAt).comp y
        ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
      rw [(hd.congr_of_eventuallyEq hev_u).fderiv]; ext v; simp [dS]
    rw [extFrontierFun_of_mem _ hy, tangentialCurlDerivCLM_apply]
    dsimp only [U, boundaryC1HolderOfContDiffTwo]; rw [BoundaryC1Holder.tangGradHolder_mkOfDomain]
    simp only [TauCeti.HolderSpace.sub_apply, ContinuousLinearMap.compHolder₂_apply,
      ContinuousLinearMap.lsmul_apply, c1OutwardNormalHolder_apply (coe_le_one_of_ckDomain hΩ)
      hΩ ⟨y, hy⟩, innerSL_apply_apply ℝ, holderSpaceOfContDiffOne_apply, inner_sub_left,
      real_inner_smul_left, inner_gradient_left, hfd_u, neg_apply]; dsimp only [ν]; ring
  have hmaue := (integral_congr_ae hM_ae).symm.trans (integral_tangentialCurlDeriv_eq_zero hΩ
    (ν z₀) wT U)
  have hint_cross : Integrable (fun y ↦ ⟪ν y, ν z₀⟫_ℝ * dS y wT) σ :=
    integrable_inner_mul_fderiv_laplace hn hΩ hx hν_m (M := 1)
      (ae_surface_of_frontier fun y hy ↦ (norm_c1OutwardNormal hC1 hy).le) (ν z₀) wT
  have hint_tang2 : Integrable (fun y ↦ ⟪ν y - ν z₀, wT⟫_ℝ * dS y (ν z₀)) σ :=
    integrable_inner_mul_fderiv_laplace hn hΩ hx
      (hν_m.sub aestronglyMeasurable_const : AEStronglyMeasurable (fun y ↦ ν y - ν z₀) σ)
      (M := 2) (ae_surface_of_frontier fun y hy ↦ (norm_sub_le _ _).trans
        (by rw [norm_c1OutwardNormal hC1 hy, norm_c1OutwardNormal hC1 hz₀]; norm_num)) wT (ν z₀)
  have hwT_orth : ⟪ν z₀, wT⟫_ℝ = 0 := by dsimp only [wT, c]; rw [inner_sub_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, norm_c1OutwardNormal hC1 hz₀, one_pow,
    mul_one, real_inner_comm, sub_self]
  simp_rw [show ∀ y, ⟪ν y, wT⟫_ℝ * dS y (ν z₀) = ⟪ν y - ν z₀, wT⟫_ℝ * dS y (ν z₀) from
    fun y ↦ by rw [inner_sub_left, hwT_orth, sub_zero]] at hmaue
  rw [integral_neg, neg_eq_zero, integral_sub hint_cross hint_tang2, sub_eq_zero] at hmaue
  have h_wT_split : ∫ y, dS y wT ∂σ =
      (∫ y, (1 - ⟪ν y, ν z₀⟫_ℝ) * dS y wT ∂σ) + ∫ y, ⟪ν y - ν z₀, wT⟫_ℝ * dS y (ν z₀) ∂σ := by
    have hint_tang1 : Integrable (fun y ↦ (1 - ⟪ν y, ν z₀⟫_ℝ) * dS y wT) σ := ((h_all wT).sub
      hint_cross).congr (Eventually.of_forall fun y ↦ by simp only [Pi.sub_apply]; ring)
    rw [show (fun y ↦ dS y wT) = fun y ↦ (1 - ⟪ν y, ν z₀⟫_ℝ) * dS y wT +
        ⟪ν y, ν z₀⟫_ℝ * dS y wT from funext fun _ ↦ by ring, integral_add hint_tang1 hint_cross,
      hmaue]
  dsimp only [dS] at hfd_eq h_split1 h_w₀ h_νz₀ h_wT_split
  rw [hfd_eq, h_split1, h_w₀, h_νz₀, h_wT_split]; ring
end DoubleLayerConstAndMaue

section Ball3Example
private lemma measurePreserving_lie_ball3 (e : Rn 3 ≃ₗᵢ[ℝ] Rn 3) :
    MeasurePreserving e.toHomeomorph.toMeasurableEquiv (euclideanSurfaceMeasure (ball (0 : Rn 3) 1))
      (euclideanSurfaceMeasure (ball (0 : Rn 3) 1)) := by
  have he : MeasurePreserving e.toHomeomorph.toMeasurableEquiv
      (Measure.euclideanHausdorffMeasure 2) (Measure.euclideanHausdorffMeasure 2) :=
    ⟨e.continuous.measurable, by ext s hs; change Measure.map e _ s = _; rw [Measure.map_apply
      e.continuous.measurable hs, e.isometry.euclideanHausdorffMeasure_preimage,
      Set.range_eq_univ.mpr e.surjective, Set.inter_univ]⟩
  rw [euclideanSurfaceMeasure_def, show (3 - 1 : ℕ) = 2 by rfl]
  simpa only [show (e.toHomeomorph.toMeasurableEquiv ⁻¹' frontier (ball (0 : Rn 3) 1)) =
      frontier (ball (0 : Rn 3) 1) by ext x; simp [frontier_ball (0 : Rn 3) one_ne_zero]]
    using he.restrict_preimage (s := frontier (ball (0 : Rn 3) 1)) isClosed_frontier.measurableSet

/-- Directional derivative evaluation `Dv_B[μ](0) e₀ = -1/3` on the unit ball `B = ball 0 1 ⊆ ℝ³`
for the boundary coordinate density `μ(z) = z 0`. -/
theorem fderiv_singleLayerPotential_ball3_coord_zero {α : ℝ≥0} (hα₁ : (α : ℝ) ≤ 1)
    (μ : TauCeti.HolderSpace α (frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) ℝ)
    (hμ : ∀ z : frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1), μ z = z.val 0) :
    fderiv ℝ (HolderPotential.singleLayerPotential
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (HolderPotential.extFrontierFun _ fun w ↦ μ w)) 0 (EuclideanSpace.single 0 (1 : ℝ)) =
      -(1 / 3 : ℝ) := by
  let B : Set (Rn 3) := ball 0 1
  let e₀ : Rn 3 := EuclideanSpace.single 0 (1 : ℝ)
  have hfr_iff : ∀ w : Rn 3, w ∈ frontier B ↔ ‖w‖ = 1 :=
    fun w ↦ by simp [B, frontier_ball (0 : Rn 3) one_ne_zero]
  have h0_not_fr : (0 : Rn 3) ∉ frontier B := by rw [hfr_iff, norm_zero]; norm_num
  have hB : IsBoundedCkHolderDomain 1 (α : ℝ) B :=
    TauCeti.PDE.isBoundedCkHolderDomain_ball (by omega) le_rfl α.coe_nonneg hα₁ one_pos 0
  let μ_ext := extFrontierFun B fun w ↦ μ w
  obtain ⟨hμ_m, hμ_bd⟩ := ae_extFrontier_bd μ
  let σ := euclideanSurfaceMeasure B
  have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain hB
  rw [fderiv_singleLayerPotential_apply (by norm_num : 3 ≤ 3) hB h0_not_fr e₀ hμ_m hμ_bd]
  have hae : (fun y : Rn 3 ↦ fderiv ℝ (laplaceFundamentalSolution 3) (0 - y) e₀ * μ_ext y)
      =ᵐ[σ] fun y ↦ -(kernelConst 3) * (y 0) ^ 2 := ae_surface_of_frontier fun y hy ↦ by
    dsimp only [μ_ext]; rw [zero_sub, fderiv_laplaceFundamentalSolution_neg (by norm_num),
      neg_apply, fderiv_laplaceFundamentalSolution_apply (by norm_num),
      extFrontierFun_of_mem _ hy, hμ ⟨y, hy⟩, (hfr_iff y).mp hy, Real.one_rpow, mul_one,
      show ⟪y, e₀⟫_ℝ = y 0 by simp [e₀, EuclideanSpace.inner_single_right]]
    dsimp only [kernelConst]; ring
  have hint_coord : ∀ i : Fin 3, ∫ y : Rn 3, (y i) ^ 2 ∂σ = ∫ y : Rn 3, (y 0) ^ 2 ∂σ := fun i ↦ by
    let τ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) i)
    have hcomp : ∫ y : Rn 3, (τ y 0) ^ 2 ∂σ = ∫ y : Rn 3, (y 0) ^ 2 ∂σ := by
      simpa [τ, σ, B] using
        (measurePreserving_lie_ball3 τ).integral_comp' fun y : Rn 3 ↦ (y 0) ^ 2
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y ↦ ?_)) hcomp
    simp [τ, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
  have hsum_eq : (3 : ℝ) * ∫ y : Rn 3, (y 0) ^ 2 ∂σ = σ.real univ := by
    have hint_sq : ∀ i : Fin 3, Integrable (fun y : Rn 3 ↦ (y i) ^ 2) σ := fun i ↦
      Integrable.of_bound ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).pow
        2).aestronglyMeasurable 1 (ae_surface_of_frontier fun y hy ↦ by
          have hle : |y i| ≤ 1 := by simpa [(hfr_iff y).mp hy] using PiLp.norm_apply_le y i
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; nlinarith [abs_nonneg (y i)])
    calc (3 : ℝ) * ∫ y : Rn 3, (y 0) ^ 2 ∂σ
        = (∫ y, (y 0) ^ 2 ∂σ + ∫ y, (y 1) ^ 2 ∂σ) + ∫ y, (y 2) ^ 2 ∂σ := by
            rw [hint_coord 1, hint_coord 2]; ring
      _ = ∫ y : Rn 3, ((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2) ∂σ := by
            rw [← integral_add (hint_sq 0) (hint_sq 1)]
            exact (integral_add ((hint_sq 0).add (hint_sq 1)) (hint_sq 2)).symm
      _ = ∫ _ : Rn 3, (1 : ℝ) ∂σ := integral_congr_ae (ae_surface_of_frontier fun y hy ↦ by
            have hsq : (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 = ‖y‖ ^ 2 := by
              rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
              simp only [Real.norm_eq_abs, sq_abs]
            dsimp only; rw [hsq, (hfr_iff y).mp hy, one_pow])
      _ = σ.real univ := by simp [Measure.real_def]
  have hσ_univ : σ.real univ = (3 : ℝ) * volume.real (ball (0 : Rn 3) 1) := by
    dsimp only [σ]; rw [Measure.real_def, euclideanSurfaceMeasure_def,
      Measure.restrict_apply_univ, frontier_ball _ one_ne_zero]
    exact (unitSphereArea_def 3).symm.trans (unitSphereArea_eq_mul_volume_real (n := 3))
  rw [integral_congr_ae hae, integral_const_mul, show ∫ y : Rn 3, (y 0) ^ 2 ∂σ =
    volume.real (ball (0 : Rn 3) 1) by linarith [hsum_eq, hσ_univ]]
  dsimp only [kernelConst]; field_simp [(TauCeti.volume_real_unitBall_pos 3).ne']; ring

/- Non-degenerate example on `B = ball 0 1 ⊆ ℝ³` (`α = 1/2`, `μ(z) = z 0`): verifies global
continuity, harmonicity off `∂B`, harmonicity at infinity, nontrivial evaluation
`Dv_B[μ](0) e₀ = -1/3`, and the Maue gradient decomposition at `0 ∈ B` around `z₀ = e₀`. -/
example :
    let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    let α : ℝ≥0 := ⟨(1 : ℝ) / 2, by norm_num⟩
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
    0 < (α : ℝ) ∧ (α : ℝ) < 1 ∧ IsBoundedCkHolderDomain 1 (α : ℝ) B ∧
    (0 : EuclideanSpace ℝ (Fin 3)) ∉ frontier B ∧
    ∃ (μ : HolderSpace α (frontier B) ℝ) (he₀ : e₀ ∈ frontier B),
      let μ_ext := extFrontierFun B fun w ↦ μ w; let ν := c1OutwardNormal (by omega : 0 < 3) B
      let σ := euclideanSurfaceMeasure B; let c := ⟪e₀, ν e₀⟫_ℝ; let wT := e₀ - c • ν e₀
      (∀ z : frontier B, μ z = z.val 0) ∧ μ_ext ≠ 0 ∧ Continuous (singleLayerPotential B μ_ext) ∧
      HarmonicOnNhd (singleLayerPotential B μ_ext) (frontier B)ᶜ ∧
      IsHarmonicAtInfinity (singleLayerPotential B μ_ext) ∧
      fderiv ℝ (singleLayerPotential B μ_ext) 0 e₀ = -(1 / 3 : ℝ) ∧
      fderiv ℝ (singleLayerPotential B μ_ext) 0 e₀ = -(μ ⟨e₀, he₀⟩ * c) *
        doubleLayerPotential (by omega : 0 < 3) B (extFrontierFun B fun _ ↦ 1) 0 +
        ∫ y, fderiv ℝ (laplaceFundamentalSolution 3) (0 - y) e₀ * (μ_ext y - μ ⟨e₀, he₀⟩) ∂σ +
        μ ⟨e₀, he₀⟩ * c *
          ∫ y, fderiv ℝ (laplaceFundamentalSolution 3) (0 - y) (ν e₀ - ν y) ∂σ +
        μ ⟨e₀, he₀⟩ * ∫ y, (1 - ⟪ν y, ν e₀⟫_ℝ) *
          fderiv ℝ (laplaceFundamentalSolution 3) (0 - y) wT ∂σ +
        μ ⟨e₀, he₀⟩ * ∫ y, ⟪ν y - ν e₀, wT⟫_ℝ *
          fderiv ℝ (laplaceFundamentalSolution 3) (0 - y) (ν e₀) ∂σ := by
  let B : Set (Rn 3) := ball 0 1; let α : ℝ≥0 := ⟨(1 : ℝ) / 2, by norm_num⟩
  let e₀ : Rn 3 := EuclideanSpace.single 0 (1 : ℝ)
  have hα₀ : 0 < (α : ℝ) := by change (0 : ℝ) < 1 / 2; norm_num
  have hα₁ : (α : ℝ) < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  have hfr_iff : ∀ w : Rn 3, w ∈ frontier B ↔ ‖w‖ = 1 :=
    fun w ↦ by simp [B, frontier_ball (0 : Rn 3) one_ne_zero]
  have h0_not_fr : (0 : Rn 3) ∉ frontier B := by rw [hfr_iff, norm_zero]; norm_num
  have he₀_fr : e₀ ∈ frontier B := (hfr_iff e₀).mpr (by simp [e₀, PiLp.norm_single])
  have hB : IsBoundedCkHolderDomain 1 (α : ℝ) B :=
    TauCeti.PDE.isBoundedCkHolderDomain_ball (by omega) le_rfl α.coe_nonneg hα₁.le one_pos 0
  have hfr_cpt : IsCompact (frontier B) :=
    hB.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hcd : ContDiff ℝ 1 (fun x : Rn 3 ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).contDiff
  let μ := holderSpaceOfContDiffOne hα₁.le hfr_cpt hcd
  have hμ_apply : ∀ z : frontier B, μ z = z.val 0 :=
    fun z ↦ holderSpaceOfContDiffOne_apply hα₁.le hfr_cpt hcd z
  let μ_ext := extFrontierFun B fun w ↦ μ w
  have hμ_ne : μ_ext ≠ 0 := fun h0 ↦ by
    have hv := congrArg (fun f : Rn 3 → ℝ ↦ f e₀) h0
    simp [μ_ext, extFrontierFun_of_mem _ he₀_fr, hμ_apply, e₀] at hv
  have heval : fderiv ℝ (singleLayerPotential B μ_ext) 0 e₀ = -(1 / 3 : ℝ) :=
    fderiv_singleLayerPotential_ball3_coord_zero hα₁.le μ hμ_apply
  refine ⟨hα₀, hα₁, hB, h0_not_fr, μ, he₀_fr, hμ_apply, hμ_ne,
    singleLayerPotential_continuous (by norm_num) hB μ, harmonicOnNhd_singleLayerPotential
    (by norm_num) hB μ, isHarmonicAtInfinity_singleLayerPotential (by norm_num) hB μ, heval,
    singleLayerPotential_fderiv_maue_eq (by norm_num) hB μ h0_not_fr he₀_fr e₀⟩
end Ball3Example

end PaperLib.Analysis.PDE.SchauderLayerFoundation

end
