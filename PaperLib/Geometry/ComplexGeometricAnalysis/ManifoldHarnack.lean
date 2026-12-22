/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.ManifoldPoisson
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import Mathlib.MeasureTheory.Integral.CompactlySupported
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.PDE.Ellipticity.PosDef
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.Regularity.Harnack
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary.Chart
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Weak
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Global Moser Weak Harnack `L¹` Estimate on Closed Riemannian Manifolds

This module proves the global Moser weak Harnack `L¹` bound
`exists_integral_neg_le_of_laplaceBeltrami_ge` on a compact connected smooth Riemannian manifold
`(M, g)` without boundary of dimension `≥ 1`: there exists `C > 0` depending only on `(M, g)` such
that every `C²` nonpositive function `u` vanishing at some point and satisfying `-K ≤ Δ_g u`
(`K > 0`) obeys `∫ (-u) dV ≤ C * K`.
-/

public section

noncomputable section

open Bundle FiberBundle MeasureTheory Metric Riemannian.Tensor Set TopologicalSpace
open scoped ContDiff Distributions Gradient Manifold Matrix RealInnerProductSpace Topology

namespace TauCeti.Manifold

/-- Pure Euclidean specialization of Moser's weak Harnack inequality (`s = 1`) on
`ball y₀ (R / 2)` without any manifold typeclass instances in scope. -/
private lemma euclidean_weak_harnack_one {d : ℕ} (hd : 1 ≤ d)
    {y₀ : EuclideanSpace ℝ (Fin d)} {R r lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hell : TauCeti.PDE.UniformlyEllipticOn (ball y₀ (R / 2)) a lam Lam)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (ball y₀ (R / 2)))) :
    ∃ C_H : ℝ, 0 < C_H ∧
      ∀ {u : TauCeti.W1p volume ⟨ball y₀ (R / 2), isOpen_ball⟩ 2},
        (∀ w : TauCeti.W1p0 volume ⟨ball y₀ (R / 2), isOpen_ball⟩ 2,
          (∀ᵐ y ∂volume.restrict (ball y₀ (R / 2)),
            0 ≤ TauCeti.W1p.value
              (w : TauCeti.W1p volume ⟨ball y₀ (R / 2), isOpen_ball⟩ 2) y) →
          0 ≤ TauCeti.PDE.energyFormH1 a 0 0 u
            (w : TauCeti.W1p volume ⟨ball y₀ (R / 2), isOpen_ball⟩ 2)) →
        (∀ᵐ y ∂volume.restrict (ball y₀ (R / 2)), 0 ≤ TauCeti.W1p.value u y) →
        ball y₀ (2 * r) ⊆ ball y₀ (R / 2) →
        IntegrableOn (fun y ↦ TauCeti.W1p.value u y ^ (1 : ℝ)) (ball y₀ r) volume ∧
          ∀ᵐ y ∂volume.restrict (ball y₀ r),
            (⨍ z in ball y₀ r, TauCeti.W1p.value u z ^ (1 : ℝ)) ^ (1 : ℝ)⁻¹ ≤
              C_H * TauCeti.W1p.value u y := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨C_H, hC_H_pos, hH⟩ :=
    TauCeti.PDE.exists_ae_setAverage_rpow_rpow_inv_le_mul_value
      (ι := Fin d) (mu := volume) (lam := lam) (Lam := Lam) (s := 1) one_pos
      (by simp only [Fintype.card_fin, mul_one]; linarith)
  exact ⟨C_H, hC_H_pos, fun hsup hnn hball ↦ hH hell ha_meas hsup hnn hball⟩

section MoserLocal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma natCast_le_infty (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.2 le_top

/-- Explicit gradient of the quadratic barrier `q(y) = A * (R ^ 2 - ‖y - y₀‖ ^ 2)`. -/
private lemma gradient_quadBarrier {ι : Type*} [Fintype ι]
    (y₀ : EuclideanSpace ℝ ι) (A R : ℝ) (y : EuclideanSpace ℝ ι) :
    ∇ (fun z : EuclideanSpace ℝ ι ↦ A * (R ^ 2 - ‖z - y₀‖ ^ 2)) y =
      (-2 * A) • (y - y₀) := by
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ z - y₀)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) y :=
    (hasFDerivAt_id y).sub_const y₀
  have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ ‖z - y₀‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (y - y₀)) y := by
    have hinner := h1.inner ℝ h1
    have heq : (fun z : EuclideanSpace ℝ ι ↦ inner ℝ (z - y₀) (z - y₀)) =
        fun z ↦ ‖z - y₀‖ ^ 2 := funext fun z ↦ real_inner_self_eq_norm_sq (z - y₀)
    rw [heq] at hinner
    convert hinner using 1
    ext v
    simp [innerSL_apply_apply, inner_sub_left, inner_sub_right, real_inner_comm, two_mul]
  have h3 : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ A * (R ^ 2 - ‖z - y₀‖ ^ 2))
      ((-2 * A) • innerSL ℝ (y - y₀)) y := by
    have hmul := ((hasFDerivAt_const (R ^ 2) y).sub h2).const_mul A
    convert hmul using 1
    ext v
    simp [innerSL_apply_apply]
    ring
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, h3.fderiv]
  simp [innerSL_apply_apply, inner_smul_left, inner_sub_left]

omit [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The pointwise divergence `-div(SobolevH1.chartMatrix p · ∇q)` for the quadratic barrier
`q(y) = A * (R ^ 2 - ‖y - y₀‖ ^ 2)`. -/
private def quadBarrierDiv (p : M)
    (y₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (A : ℝ)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) : ℝ :=
  2 * A * (∑ i : Fin (Module.finrank ℝ E), SobolevH1.chartMatrix (I := I) p y i i +
    ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
      fderiv ℝ (fun z ↦ SobolevH1.chartMatrix (I := I) p z i j) y
        (EuclideanSpace.single i (1 : ℝ)) * (y - y₀) j)

omit [I.Boundaryless] [T2Space M] in
/-- Continuity and pointwise lower bound for `quadBarrierDiv` on `ball y₀ (R / 2)`. -/
private lemma quadBarrierDiv_properties (hdim : 1 ≤ Module.finrank ℝ E) (p : M)
    {y₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} {R₀ R lam Lam M_da M_ρ : ℝ}
    (hR₀_pos : 0 < R₀) (hR_pos : 0 < R) (hR_le_half : R ≤ R₀ / 2)
    (hR_le_err : R ≤ lam / (2 * ((Module.finrank ℝ E : ℝ) * M_da + 1)))
    (hM_da_nn : 0 ≤ M_da) (hM_ρ_pos : 0 < M_ρ)
    (hclR₀ : MapsTo (Module.finBasis ℝ E).euclideanEquivL.symm
      (closedBall y₀ R₀) (extChartAt I p).target)
    (hell_R₀ : TauCeti.PDE.UniformlyEllipticOn (closedBall y₀ R₀)
      (SobolevH1.chartMatrix (I := I) p) lam Lam)
    (hM_da : ∀ (i j : Fin (Module.finrank ℝ E)), ∀ y ∈ closedBall y₀ (R₀ / 2),
      ‖fderiv ℝ (fun z ↦ SobolevH1.chartMatrix (I := I) p z i j) y‖ ≤ M_da)
    (hM_ρ_le : ∀ y ∈ closedBall y₀ (R₀ / 2),
      chartVolumeDensity (I := I) p (chartInvMap (I := I) p y) ≤ M_ρ) :
    let A := M_ρ / ((Module.finrank ℝ E : ℝ) * lam)
    ContinuousOn (quadBarrierDiv (I := I) p y₀ A) (closedBall y₀ (R / 2)) ∧
      ∀ y ∈ ball y₀ (R / 2),
        chartVolumeDensity (I := I) p (chartInvMap (I := I) p y) ≤
          quadBarrierDiv (I := I) p y₀ A y := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (natCast_le_infty 1)
  let d := Module.finrank ℝ E
  have hd_pos : 0 < d := hdim
  let A : ℝ := M_ρ / ((d : ℝ) * lam)
  have hA_pos : 0 < A := div_pos hM_ρ_pos (mul_pos (Nat.cast_pos.2 hd_pos) hell_R₀.pos)
  have ha_smooth : ∀ i j : Fin d,
      ContDiffOn ℝ ∞ (fun z ↦ SobolevH1.chartMatrix (I := I) p z i j) (ball y₀ R₀) :=
    fun i j ↦ SobolevH1.contDiffOn_chartMatrix (I := I) p
      (fun z hz ↦ hclR₀ (ball_subset_closedBall hz)) i j
  have hcl_sub_half : closedBall y₀ (R / 2) ⊆ closedBall y₀ (R₀ / 2) :=
    closedBall_subset_closedBall (by linarith)
  have hcl_sub_ball : closedBall y₀ (R / 2) ⊆ ball y₀ R₀ :=
    closedBall_subset_ball (by linarith)
  have hgq_cont : ContinuousOn (quadBarrierDiv (I := I) p y₀ A) (closedBall y₀ (R / 2)) := by
    have ha_c : ∀ i j : Fin d,
        ContinuousOn (fun y ↦ SobolevH1.chartMatrix (I := I) p y i j) (closedBall y₀ (R / 2)) :=
      fun i j ↦ ((ha_smooth i j).continuousOn).mono hcl_sub_ball
    have hda_c : ∀ i j : Fin d,
        ContinuousOn (fun y ↦ fderiv ℝ (fun z ↦ SobolevH1.chartMatrix (I := I) p z i j) y
          (EuclideanSpace.single i (1 : ℝ))) (closedBall y₀ (R / 2)) := fun i j ↦
      ((((ha_smooth i j).of_le (natCast_le_infty 1)).continuousOn_fderiv_of_isOpen
        isOpen_ball le_rfl |>.mono hcl_sub_ball).clm_apply continuousOn_const)
    refine continuousOn_const.mul ((continuousOn_finsetSum _ fun i _ ↦ ha_c i i).add
      (continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
        (hda_c i j).mul
          (((EuclideanSpace.proj j).continuous.comp
            (continuous_id.sub continuous_const)).continuousOn)))
  refine ⟨hgq_cont, fun y hy ↦ ?_⟩
  have hy_half : y ∈ closedBall y₀ (R₀ / 2) := hcl_sub_half (ball_subset_closedBall hy)
  have hy_R₀ : y ∈ closedBall y₀ R₀ :=
    closedBall_subset_closedBall (half_le_self hR₀_pos.le) hy_half
  have hρy : chartVolumeDensity (I := I) p (chartInvMap (I := I) p y) ≤ M_ρ := hM_ρ_le y hy_half
  have htrace : (d : ℝ) * lam ≤ ∑ i : Fin d, SobolevH1.chartMatrix (I := I) p y i i := by
    have hterm : ∀ i : Fin d, lam ≤ SobolevH1.chartMatrix (I := I) p y i i := fun i ↦ by
      have h := hell_R₀.lower_bound hy_R₀ (EuclideanSpace.single i (1 : ℝ))
      simpa [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, PiLp.single_apply,
        Pi.single_apply] using h
    calc (d : ℝ) * lam = ∑ _i : Fin d, lam := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin d, SobolevH1.chartMatrix (I := I) p y i i :=
        Finset.sum_le_sum fun i _ ↦ hterm i
  have herr : |∑ i : Fin d, ∑ j : Fin d,
      fderiv ℝ (fun z ↦ SobolevH1.chartMatrix (I := I) p z i j) y
        (EuclideanSpace.single i (1 : ℝ)) * (y - y₀) j| ≤ (d : ℝ) * lam / 2 := by
    have hyR : ‖y - y₀‖ ≤ R :=
      (mem_ball.1 (ball_subset_ball (half_lt_self hR_pos).le hy)).le
    have hterm : ∀ i j : Fin d,
        |fderiv ℝ (fun z ↦ SobolevH1.chartMatrix (I := I) p z i j) y
            (EuclideanSpace.single i (1 : ℝ)) *
          (y - y₀) j| ≤ M_da * R := fun i j ↦ by
      rw [abs_mul]
      have h1 : |fderiv ℝ (fun z ↦ SobolevH1.chartMatrix (I := I) p z i j) y
          (EuclideanSpace.single i (1 : ℝ))| ≤ M_da := by
        calc |fderiv ℝ (fun z ↦ SobolevH1.chartMatrix (I := I) p z i j) y
                (EuclideanSpace.single i (1 : ℝ))|
            = ‖fderiv ℝ (fun z ↦ SobolevH1.chartMatrix (I := I) p z i j) y
                (EuclideanSpace.single i (1 : ℝ))‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ (fun z ↦ SobolevH1.chartMatrix (I := I) p z i j) y‖ *
                ‖EuclideanSpace.single i (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ M_da * 1 := by
              have hsn : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
              rw [hsn]
              exact mul_le_mul_of_nonneg_right (hM_da i j y hy_half) zero_le_one
          _ = M_da := mul_one _
      have h2 : |(y - y₀) j| ≤ R :=
        ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (y - y₀) j)).trans hyR
      exact mul_le_mul h1 h2 (abs_nonneg _) hM_da_nn
    have hmul : (d : ℝ) * M_da * R ≤ lam / 2 := by
      have hden_pos : 0 < (d : ℝ) * M_da + 1 := by positivity
      calc (d : ℝ) * M_da * R
          ≤ (d : ℝ) * M_da * (lam / (2 * ((d : ℝ) * M_da + 1))) :=
            mul_le_mul_of_nonneg_left hR_le_err (by positivity)
        _ = (lam / 2) * (((d : ℝ) * M_da) / ((d : ℝ) * M_da + 1)) := by
            field_simp [hden_pos.ne']
        _ ≤ (lam / 2) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one hden_pos).2 (by linarith))
              (half_pos hell_R₀.pos).le
        _ = lam / 2 := mul_one _
    calc |∑ i : Fin d, ∑ j : Fin d,
            fderiv ℝ (fun z ↦ SobolevH1.chartMatrix (I := I) p z i j) y
              (EuclideanSpace.single i (1 : ℝ)) * (y - y₀) j|
        ≤ ∑ i : Fin d, ∑ j : Fin d,
            |fderiv ℝ (fun z ↦ SobolevH1.chartMatrix (I := I) p z i j) y
              (EuclideanSpace.single i (1 : ℝ)) * (y - y₀) j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, (M_da * R) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
      _ = (d : ℝ) * ((d : ℝ) * M_da * R) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ (d : ℝ) * (lam / 2) := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg d)
      _ = (d : ℝ) * lam / 2 := by ring
  have hlow : (d : ℝ) * lam / 2 ≤
      ∑ i : Fin d, SobolevH1.chartMatrix (I := I) p y i i +
        ∑ i : Fin d, ∑ j : Fin d,
          fderiv ℝ (fun z ↦ SobolevH1.chartMatrix (I := I) p z i j) y
            (EuclideanSpace.single i (1 : ℝ)) * (y - y₀) j := by
    have := neg_abs_le (∑ i : Fin d, ∑ j : Fin d,
      fderiv ℝ (fun z ↦ SobolevH1.chartMatrix (I := I) p z i j) y
        (EuclideanSpace.single i (1 : ℝ)) * (y - y₀) j)
    linarith
  have h2A : 2 * A * ((d : ℝ) * lam / 2) = M_ρ := by
    have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.2 hd_pos).ne'
    have hlam_ne : lam ≠ 0 := hell_R₀.pos.ne'
    simp only [A]
    field_simp [hd_ne, hlam_ne]
  exact hρy.trans (by
    calc M_ρ = 2 * A * ((d : ℝ) * lam / 2) := h2A.symm
      _ ≤ quadBarrierDiv (I := I) p y₀ A y := mul_le_mul_of_nonneg_left hlow (by positivity))

omit [I.Boundaryless] [T2Space M] in
/-- Integration by parts for the quadratic barrier `q(y) = A * (R ^ 2 - ‖y - y₀‖ ^ 2)` on
`Ω = ball y₀ (R / 2)` against every smooth compactly supported test function `φ`. -/
private lemma exists_quadBarrier_W1p_ibp (p : M)
    {y₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} {R₀ R A : ℝ}
    (hR_pos : 0 < R) (hR_le_half : R ≤ R₀ / 2)
    (hclR₀ : MapsTo (Module.finBasis ℝ E).euclideanEquivL.symm
      (closedBall y₀ R₀) (extChartAt I p).target) :
    let Ω : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
      ⟨ball y₀ (R / 2), isOpen_ball⟩
    let q : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
      fun y ↦ A * (R ^ 2 - ‖y - y₀‖ ^ 2)
    ∃ Q_W1p : TauCeti.W1p volume Ω 2,
      TauCeti.W1p.value Q_W1p =ᵐ[volume.restrict (Ω : Set _)] q ∧
      ∀ φ : 𝓓(Ω, ℝ),
        TauCeti.PDE.energyFormH1 (SobolevH1.chartMatrix (I := I) p) 0 0 Q_W1p
          (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ y in Ω, quadBarrierDiv (I := I) p y₀ A y * φ y := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (natCast_le_infty 1)
  let d := Module.finrank ℝ E
  let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball y₀ (R / 2), isOpen_ball⟩
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ A * (R ^ 2 - ‖y - y₀‖ ^ 2)
  have hq_smooth : ContDiff ℝ ∞ q :=
    contDiff_const.mul (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ))
  have ha_smooth : ∀ i j : Fin d,
      ContDiffOn ℝ ∞ (fun z ↦ SobolevH1.chartMatrix (I := I) p z i j) (ball y₀ R₀) :=
    fun i j ↦ SobolevH1.contDiffOn_chartMatrix (I := I) p
      (fun z hz ↦ hclR₀ (ball_subset_closedBall hz)) i j
  have hΩ_sub_R₀ : (Ω : Set _) ⊆ ball y₀ R₀ := ball_subset_ball (by linarith)
  have hcl_sub_R₀ : closedBall y₀ (R / 2) ⊆ ball y₀ R₀ :=
    closedBall_subset_ball (by linarith)
  obtain ⟨Q_W1p, hQv, hQg⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := Ω) (p := 2) isOpen_ball
    (hq_smooth.contDiffOn.of_le (natCast_le_infty 1))
    (isCompact_closedBall y₀ (R / 2)) ball_subset_closedBall
    (closedBall_subset_ball (half_lt_self hR_pos))
  refine ⟨Q_W1p, hQv, fun φ ↦ ?_⟩
  obtain ⟨Lφ, hLφ⟩ :=
    (φ.contDiff.of_le (natCast_le_infty 1)).lipschitzWith_of_hasCompactSupport
      φ.hasCompactSupport one_ne_zero
  rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
  have h1 : ∫ y in Ω, TauCeti.PDE.matrixBilinearForm (SobolevH1.chartMatrix (I := I) p y)
        (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) y)
        (TauCeti.W1p.gradient Q_W1p y) =
      ∫ y in Ω, ∑ i : Fin d,
        lineDeriv ℝ (φ : _ → ℝ) y (EuclideanSpace.single i (1 : ℝ)) *
          (∑ j : Fin d, SobolevH1.chartMatrix (I := I) p y i j * (-2 * A * (y - y₀) j)) := by
    refine integral_congr_ae ?_
    filter_upwards [hQg, TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ]
      with y hQgy hφy
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ, hQgy, hφy, gradient_quadBarrier,
      TauCeti.PDE.matrixBilinearForm_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hφi : (∇ (φ : _ → ℝ) y) i =
        lineDeriv ℝ (φ : _ → ℝ) y (EuclideanSpace.single i (1 : ℝ)) := by
      rw [(φ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv,
        ← inner_gradient_left, EuclideanSpace.inner_single_right]
      simp
    rw [hφi]
    congr 1
  rw [h1]
  have hterm_int : ∀ i : Fin d, Integrable (fun y ↦
      lineDeriv ℝ (φ : _ → ℝ) y (EuclideanSpace.single i (1 : ℝ)) *
        (∑ j : Fin d, SobolevH1.chartMatrix (I := I) p y i j * (-2 * A * (y - y₀) j)))
      (volume.restrict (Ω : Set _)) := fun i ↦ by
    have hld : Continuous (fun y ↦
        lineDeriv ℝ (φ : _ → ℝ) y (EuclideanSpace.single i (1 : ℝ))) := by
      have heq : (fun y ↦ lineDeriv ℝ (φ : _ → ℝ) y (EuclideanSpace.single i (1 : ℝ))) =
          fun y ↦ fderiv ℝ (φ : _ → ℝ) y (EuclideanSpace.single i (1 : ℝ)) :=
        funext fun y ↦ (φ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv
      rw [heq]
      exact (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
    have hcont_i : ContinuousOn (fun y ↦
        lineDeriv ℝ (φ : _ → ℝ) y (EuclideanSpace.single i (1 : ℝ)) *
          (∑ j : Fin d, SobolevH1.chartMatrix (I := I) p y i j * (-2 * A * (y - y₀) j)))
        (closedBall y₀ (R / 2)) :=
      hld.continuousOn.mul (continuousOn_finsetSum _ fun j _ ↦
        ((ha_smooth i j).continuousOn.mono hcl_sub_R₀).mul
          (continuousOn_const.mul
            (((EuclideanSpace.proj j).continuous.comp
              (continuous_id.sub continuous_const)).continuousOn)))
    exact (hcont_i.integrableOn_compact (isCompact_closedBall y₀ (R / 2))).mono_set
      ball_subset_closedBall
  rw [integral_finsetSum _ fun i _ ↦ hterm_int i]
  have hstep : ∀ i : Fin d,
      ∫ y in Ω,
          lineDeriv ℝ (φ : _ → ℝ) y (EuclideanSpace.single i (1 : ℝ)) *
            (∑ j : Fin d, SobolevH1.chartMatrix (I := I) p y i j * (-2 * A * (y - y₀) j)) =
        ∫ y in Ω,
          (2 * A * (SobolevH1.chartMatrix (I := I) p y i i +
            ∑ j : Fin d,
              fderiv ℝ (fun z ↦ SobolevH1.chartMatrix (I := I) p z i j) y
                (EuclideanSpace.single i (1 : ℝ)) * (y - y₀) j)) * φ y := fun i ↦ by
    let Fi : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun z ↦ ∑ j : Fin d, SobolevH1.chartMatrix (I := I) p z i j * (-2 * A * (z - y₀) j)
    have hFi_c1 : ContDiffOn ℝ 1 Fi Ω := by
      refine ContDiffOn.sum fun j _ ↦
        (((ha_smooth i j).mono hΩ_sub_R₀).of_le (natCast_le_infty 1)).mul
          (contDiffOn_const.mul ?_)
      let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
      have hproj : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin d) ↦ pj (z - y₀)) :=
        (pj.contDiff.of_le (natCast_le_infty 1)).comp (contDiff_id.sub contDiff_const)
      exact hproj.contDiffOn
    have hibp := TauCeti.integral_lineDeriv_mul_eq_neg_of_contDiffOn (μ := volume)
      Ω.isOpen hFi_c1 hLφ φ.hasCompactSupport φ.tsupport_subset
      (EuclideanSpace.single i (1 : ℝ))
    have hsuppL : ∀ y ∉ (Ω : Set _),
        lineDeriv ℝ (φ : _ → ℝ) y (EuclideanSpace.single i (1 : ℝ)) * Fi y = 0 := by
      intro y hy
      rw [TauCeti.lineDeriv_of_notMem_tsupport (fun h ↦ hy (φ.tsupport_subset h)), zero_mul]
    have hsuppR : ∀ y ∉ (Ω : Set _),
        φ y * fderiv ℝ Fi y (EuclideanSpace.single i (1 : ℝ)) = 0 := fun y hy ↦ by
      rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hy (φ.tsupport_subset h)), zero_mul]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hsuppL, hibp,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hsuppR, ← integral_neg]
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun y hy ↦ ?_
    let pj : Fin d → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := fun j ↦ EuclideanSpace.proj j
    have hdiff_term : ∀ j : Fin d, HasFDerivAt
        (fun z ↦ SobolevH1.chartMatrix (I := I) p z i j * (-2 * A * (z - y₀) j))
        (SobolevH1.chartMatrix (I := I) p y i j • ((-2 * A) • pj j) +
          (-2 * A * (y - y₀) j) •
            fderiv ℝ (fun z ↦ SobolevH1.chartMatrix (I := I) p z i j) y) y :=
      fun j ↦ by
      have hda : HasFDerivAt (fun z ↦ SobolevH1.chartMatrix (I := I) p z i j)
          (fderiv ℝ (fun z ↦ SobolevH1.chartMatrix (I := I) p z i j) y) y :=
        (((ha_smooth i j).of_le (natCast_le_infty 1)).contDiffAt
          (isOpen_ball.mem_nhds (hΩ_sub_R₀ hy))).differentiableAt one_ne_zero |>.hasFDerivAt
      have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ -2 * A * (z - y₀) j)
          ((-2 * A) • pj j) y := by
        have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (z - y₀) j) (pj j) y := by
          have hc := ((pj j).hasFDerivAt (x := y - y₀)).comp y ((hasFDerivAt_id y).sub_const y₀)
          rw [ContinuousLinearMap.comp_id] at hc
          exact hc
        exact h1.const_mul (-2 * A)
      exact hda.fun_mul hlin
    have hFi_fderiv : fderiv ℝ Fi y =
        ∑ j : Fin d,
          (SobolevH1.chartMatrix (I := I) p y i j • ((-2 * A) • pj j) +
            (-2 * A * (y - y₀) j) •
              fderiv ℝ (fun z ↦ SobolevH1.chartMatrix (I := I) p z i j) y) :=
      (HasFDerivAt.fun_sum fun j _ ↦ hdiff_term j).fderiv
    rw [hFi_fderiv, sum_apply]
    have hsum_val :
        ∑ j : Fin d,
          ((SobolevH1.chartMatrix (I := I) p y i j • ((-2 * A) • pj j) +
              (-2 * A * (y - y₀) j) •
                fderiv ℝ (fun z ↦ SobolevH1.chartMatrix (I := I) p z i j) y)
            (EuclideanSpace.single i (1 : ℝ))) =
        -2 * A * (SobolevH1.chartMatrix (I := I) p y i i +
          ∑ j : Fin d,
            fderiv ℝ (fun z ↦ SobolevH1.chartMatrix (I := I) p z i j) y
              (EuclideanSpace.single i (1 : ℝ)) * (y - y₀) j) := by
      have hpj : ∀ j : Fin d, pj j (EuclideanSpace.single i (1 : ℝ)) = if j = i then 1 else 0 :=
        fun j ↦ by simp [pj, PiLp.single_apply]
      simp only [add_apply, smul_apply, hpj, smul_eq_mul,
        Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
      rw [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_val]
    ring
  simp_rw [hstep]
  rw [← integral_finsetSum]
  · refine setIntegral_congr_fun Ω.isOpen.measurableSet fun y _ ↦ ?_
    simp only [quadBarrierDiv, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
    rfl
  · intro i _
    have h1 : ContinuousOn (fun y ↦ SobolevH1.chartMatrix (I := I) p y i i)
        (closedBall y₀ (R / 2)) :=
      (ha_smooth i i).continuousOn.mono hcl_sub_R₀
    have h2 : ContinuousOn (fun y ↦ ∑ j : Fin d,
        fderiv ℝ (fun z ↦ SobolevH1.chartMatrix (I := I) p z i j) y
          (EuclideanSpace.single i (1 : ℝ)) * (y - y₀) j) (closedBall y₀ (R / 2)) :=
      continuousOn_finsetSum _ fun j _ ↦
        (((((ha_smooth i j).of_le (natCast_le_infty 1)).continuousOn_fderiv_of_isOpen
          isOpen_ball le_rfl).mono hcl_sub_R₀).clm_apply continuousOn_const).mul
          (((EuclideanSpace.proj j).continuous.comp
            (continuous_id.sub continuous_const)).continuousOn)
    exact (((continuousOn_const.mul (h1.add h2)).mul
      φ.continuous.continuousOn).integrableOn_compact
      (isCompact_closedBall y₀ (R / 2))).mono_set ball_subset_closedBall

end MoserLocal

section MoserL1Bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Given the quadratic barrier `Q_W1p` on `Ω = ball y₀ (R / 2)` and the weak Harnack constant
`C_H`, any `C²` function `v ≥ 0` with `Δ_g v ≤ 1` satisfies the local `L¹` bound on the
coordinate ball `U` of radius `r`. -/
private lemma local_moser_L1_of_barrier (p : M)
    {y₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} {R₀ R r M_ρ A C_H : ℝ}
    (hR₀_pos : 0 < R₀) (hR_pos : 0 < R) (hR_le_half : R ≤ R₀ / 2)
    (hr_pos : 0 < r) (hr_le : r ≤ R / 2)
    (hM_ρ_pos : 0 < M_ρ) (hA_pos : 0 < A) (hC_H_pos : 0 < C_H)
    (hclR₀ : MapsTo (Module.finBasis ℝ E).euclideanEquivL.symm
      (closedBall y₀ R₀) (extChartAt I p).target)
    (hρ_cont : ContinuousOn (fun y ↦ chartVolumeDensity (I := I) p (chartInvMap (I := I) p y))
      (closedBall y₀ (R₀ / 2)))
    (hM_ρ_le : ∀ y ∈ closedBall y₀ (R₀ / 2),
      chartVolumeDensity (I := I) p (chartInvMap (I := I) p y) ≤ M_ρ)
    (h2r_sub : ball y₀ (2 * r) ⊆ ball y₀ (R / 2))
    (hr_sub_Ω : ball y₀ r ⊆ ball y₀ (R / 2))
    (hcoeffΩ : MemLp
      (fun y ↦ TauCeti.PDE.energyIntegrand (SobolevH1.chartMatrix (I := I) p y) 0 0)
      ⊤ (volume.restrict (ball y₀ (R / 2))))
    (Q_W1p : TauCeti.W1p volume ⟨ball y₀ (R / 2), isOpen_ball⟩ 2)
    (hQv : TauCeti.W1p.value Q_W1p =ᵐ[volume.restrict (ball y₀ (R / 2))]
      fun y ↦ A * (R ^ 2 - ‖y - y₀‖ ^ 2))
    (hQ_ibp : ∀ φ : 𝓓(⟨ball y₀ (R / 2), isOpen_ball⟩, ℝ),
      TauCeti.PDE.energyFormH1 (SobolevH1.chartMatrix (I := I) p) 0 0 Q_W1p
        (TauCeti.W1p.ofTestFunctionₗ volume ⟨ball y₀ (R / 2), isOpen_ball⟩ 2 φ) =
      ∫ y in ball y₀ (R / 2), quadBarrierDiv (I := I) p y₀ A y * φ y)
    (hgq_cont : ContinuousOn (quadBarrierDiv (I := I) p y₀ A) (closedBall y₀ (R / 2)))
    (hgq_ge : ∀ y ∈ ball y₀ (R / 2),
      chartVolumeDensity (I := I) p (chartInvMap (I := I) p y) ≤
        quadBarrierDiv (I := I) p y₀ A y)
    (hHarnack : ∀ {u : TauCeti.W1p volume ⟨ball y₀ (R / 2), isOpen_ball⟩ 2},
      (∀ w : TauCeti.W1p0 volume ⟨ball y₀ (R / 2), isOpen_ball⟩ 2,
        (∀ᵐ y ∂volume.restrict (ball y₀ (R / 2)),
          0 ≤ TauCeti.W1p.value
            (w : TauCeti.W1p volume ⟨ball y₀ (R / 2), isOpen_ball⟩ 2) y) →
        0 ≤ TauCeti.PDE.energyFormH1 (SobolevH1.chartMatrix (I := I) p) 0 0 u
          (w : TauCeti.W1p volume ⟨ball y₀ (R / 2), isOpen_ball⟩ 2)) →
      (∀ᵐ y ∂volume.restrict (ball y₀ (R / 2)), 0 ≤ TauCeti.W1p.value u y) →
      ball y₀ (2 * r) ⊆ ball y₀ (R / 2) →
      IntegrableOn (fun y ↦ TauCeti.W1p.value u y ^ (1 : ℝ)) (ball y₀ r) volume ∧
        ∀ᵐ y ∂volume.restrict (ball y₀ r),
          (⨍ z in ball y₀ r, TauCeti.W1p.value u z ^ (1 : ℝ)) ^ (1 : ℝ)⁻¹ ≤
            C_H * TauCeti.W1p.value u y)
    {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) 2 v) (hv_nn : ∀ x, 0 ≤ v x)
    (hv_lap : ∀ x, laplaceBeltrami I v x ≤ 1)
    {x : M} (hxU : x ∈ chartSet (I := I) p ⟨ball y₀ r, isOpen_ball⟩) :
    ∫ z in chartSet (I := I) p ⟨ball y₀ r, isOpen_ball⟩, v z ∂riemannianVolume I M ≤
      (M_ρ * (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).real
          (ball y₀ r) * C_H) * v x +
      M_ρ * (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).real
          (ball y₀ r) * C_H * (A * R ^ 2) := by
  let d := Module.finrank ℝ E
  let L := (Module.finBasis ℝ E).euclideanEquivL
  let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball y₀ (R / 2), isOpen_ball⟩
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ A * (R ^ 2 - ‖y - y₀‖ ^ 2)
  have hq_smooth : ContDiff ℝ ∞ q :=
    contDiff_const.mul (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ))
  have hclΩ_sub_half : closedBall y₀ (R / 2) ⊆ closedBall y₀ (R₀ / 2) :=
    closedBall_subset_closedBall (by linarith)
  have hclΩ_sub_R₀ : closedBall y₀ (R / 2) ⊆ closedBall y₀ R₀ :=
    closedBall_subset_closedBall (by linarith)
  have hΩ_t : MapsTo L.symm Ω (extChartAt I p).target := fun y hy ↦
    hclR₀ (hclΩ_sub_R₀ (ball_subset_closedBall hy))
  have hB_R_t : MapsTo L.symm (ball y₀ R) (extChartAt I p).target := fun y hy ↦
    hclR₀ (closedBall_subset_closedBall (half_le_self hR₀_pos.le)
      (closedBall_subset_closedBall hR_le_half (ball_subset_closedBall hy)))
  have hq_nonneg : ∀ y ∈ (Ω : Set _), 0 ≤ q y := fun y hy ↦ by
    have hlt : ‖y - y₀‖ < R := by
      simpa [dist_eq_norm] using ball_subset_ball (half_lt_self hR_pos).le hy
    exact mul_nonneg hA_pos.le (sub_nonneg.2 (by nlinarith [norm_nonneg (y - y₀)]))
  have hq_le : ∀ y ∈ (Ω : Set _), q y ≤ A * R ^ 2 := fun y _ ↦ by
    nlinarith [sq_nonneg ‖y - y₀‖, hA_pos]
  have hv_cd : ContDiffOn ℝ 1 (v ∘ chartInvMap (I := I) p) (ball y₀ R) :=
    ((hv.of_le one_le_two).comp_contMDiffOn
      ((contMDiffOn_chartInvMap (I := I) p hB_R_t).of_le (natCast_le_infty 1))).contDiffOn
  obtain ⟨V_W1p, hVv, hVg⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := Ω) (p := 2) isOpen_ball hv_cd
    (isCompact_closedBall y₀ (R / 2)) ball_subset_closedBall
    (closedBall_subset_ball (half_lt_self hR_pos))
  let W_W1p : TauCeti.W1p volume Ω 2 := V_W1p + Q_W1p
  have hWv : TauCeti.W1p.value W_W1p =ᵐ[volume.restrict (Ω : Set _)]
      fun y ↦ v (chartInvMap (I := I) p y) + q y := by
    filter_upwards [TauCeti.W1p.value_add_ae V_W1p Q_W1p, hVv, hQv] with y h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Function.comp_apply]
  let rhs : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    -(chartVolumeDensity (I := I) p (chartInvMap (I := I) p y) *
      laplaceBeltrami I v (chartInvMap (I := I) p y)) + quadBarrierDiv (I := I) p y₀ A y
  have hinv_cl : ContinuousOn (chartInvMap (I := I) p) (closedBall y₀ (R / 2)) :=
    continuousOn_chartInvMap (I := I) p (fun y hy ↦ hclR₀ (hclΩ_sub_R₀ hy))
  have hW_test : ∀ φ : 𝓓(Ω, ℝ),
      TauCeti.PDE.energyFormH1 (SobolevH1.chartMatrix (I := I) p) 0 0 W_W1p
        (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) = ∫ y in Ω, rhs y * φ y := fun φ ↦ by
    dsimp only [W_W1p]
    rw [TauCeti.PDE.energyFormH1_add_left (b := 0) (c := 0) hcoeffΩ V_W1p
      (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) Q_W1p]
    obtain ⟨ψ, hψ_tsupp, hψ_eq, hψ_grad⟩ :=
      exists_smooth_lift_testFunction (I := I) p hΩ_t φ
    have hV_term : TauCeti.PDE.energyFormH1 (SobolevH1.chartMatrix (I := I) p) 0 0 V_W1p
        (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ y in Ω, -(chartVolumeDensity (I := I) p (chartInvMap (I := I) p y) *
          laplaceBeltrami I v (chartInvMap (I := I) p y)) * φ y := by
      rw [← integral_inner_mgradient_eq_energyFormH1 (I := I) p hΩ_t
        V_W1p hVg φ ψ hψ_tsupp hψ_grad]
      have hgreen := integral_mul_laplaceBeltrami
        (ψ.contMDiff.of_le (natCast_le_infty 1))
        (HasCompactSupport.of_compactSpace _) hv
      have hs : ∫ z, inner ℝ (mgradient I v z) (mgradient I ψ z) ∂riemannianVolume I M =
          ∫ z, inner ℝ (mgradient I ψ z) (mgradient I v z) ∂riemannianVolume I M :=
        integral_congr_ae (.of_forall fun z ↦ real_inner_comm _ _)
      have hgreen' : ∫ z, inner ℝ (mgradient I ψ z) (mgradient I v z) ∂riemannianVolume I M =
          -∫ z, ψ z * laplaceBeltrami I v z ∂riemannianVolume I M := by linarith [hgreen]
      rw [hs, hgreen', ← integral_neg]
      have hsupp : ∀ z, z ∉ chartSet (I := I) p Ω → -(ψ z * laplaceBeltrami I v z) = 0 := by
        intro z hz
        have hnt : z ∉ tsupport (ψ : M → ℝ) := fun h ↦ hz (hψ_tsupp h)
        rw [image_eq_zero_of_notMem_tsupport hnt, zero_mul, neg_zero]
      rw [integral_riemannianVolume_eq_setIntegral_chartWeighted (I := I) p hΩ_t hsupp]
      refine setIntegral_congr_fun Ω.isOpen.measurableSet fun y hy ↦ ?_
      rw [chartWeighted_apply, hψ_eq y hy]
      ring
    rw [hV_term, hQ_ibp φ]
    have hcont1 : ContinuousOn (fun y ↦
        -(chartVolumeDensity (I := I) p (chartInvMap (I := I) p y) *
          laplaceBeltrami I v (chartInvMap (I := I) p y)) * φ y) (closedBall y₀ (R / 2)) :=
      (((hρ_cont.mono hclΩ_sub_half).mul
        ((continuous_laplaceBeltrami hv).comp_continuousOn hinv_cl)).neg).mul
        φ.continuous.continuousOn
    have hint1 : IntegrableOn (fun y ↦
        -(chartVolumeDensity (I := I) p (chartInvMap (I := I) p y) *
          laplaceBeltrami I v (chartInvMap (I := I) p y)) * φ y) (ball y₀ (R / 2)) volume :=
      (hcont1.integrableOn_compact (isCompact_closedBall y₀ (R / 2))).mono_set
        ball_subset_closedBall
    have hint2 : IntegrableOn (fun y ↦ quadBarrierDiv (I := I) p y₀ A y * φ y)
        (ball y₀ (R / 2)) volume :=
      ((hgq_cont.mul φ.continuous.continuousOn).integrableOn_compact
        (isCompact_closedBall y₀ (R / 2))).mono_set ball_subset_closedBall
    change (∫ y in ball y₀ (R / 2), _) + (∫ y in ball y₀ (R / 2), _) =
      ∫ y in ball y₀ (R / 2), _
    rw [← integral_add hint1 hint2]
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun y _ ↦ ?_
    simp only [rhs, add_mul]
  have hrhs_mem : MemLp rhs 2 (volume.restrict (Ω : Set _)) := by
    have hrhs_c : ContinuousOn rhs (closedBall y₀ (R / 2)) :=
      (((hρ_cont.mono hclΩ_sub_half).mul
        ((continuous_laplaceBeltrami hv).comp_continuousOn hinv_cl)).neg).add hgq_cont
    exact hrhs_c.memLp_restrict_of_subset_isCompact (isCompact_closedBall y₀ (R / 2))
      Ω.isOpen.measurableSet ball_subset_closedBall 2
  let W_sub : TauCeti.W1p volume Ω 2 := TauCeti.W1p.restrictL (le_refl Ω) W_W1p
  have hWsub_v : TauCeti.W1p.value W_sub =ᵐ[volume.restrict (Ω : Set _)]
      fun y ↦ v (chartInvMap (I := I) p y) + q y :=
    (TauCeti.W1p.value_restrictL_ae (le_refl Ω) W_W1p).trans hWv
  have hWsub_super : ∀ u : TauCeti.W1p0 volume Ω 2,
      (∀ᵐ y ∂volume.restrict (Ω : Set _),
        0 ≤ TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) y) →
        0 ≤ TauCeti.PDE.energyFormH1 (SobolevH1.chartMatrix (I := I) p) 0 0 W_sub
          (u : TauCeti.W1p volume Ω 2) := fun u hu0 ↦ by
    rw [TauCeti.PDE.forall_energyFormH1_restrictL_eq_setIntegral (le_refl Ω) hcoeffΩ hW_test
      hrhs_mem u]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hu0, ae_restrict_mem Ω.isOpen.measurableSet] with y huy hyΩ
    have h1 : chartVolumeDensity (I := I) p (chartInvMap (I := I) p y) *
        laplaceBeltrami I v (chartInvMap (I := I) p y) ≤
        chartVolumeDensity (I := I) p (chartInvMap (I := I) p y) := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (hv_lap _) (chartVolumeDensity_nonneg _ _)
    have hrhs_nn : 0 ≤ rhs y := by
      have h2 := hgq_ge y hyΩ
      dsimp only [rhs]
      linarith
    exact mul_nonneg hrhs_nn huy
  have hWsub_nn : ∀ᵐ y ∂volume.restrict (Ω : Set _), 0 ≤ TauCeti.W1p.value W_sub y := by
    filter_upwards [hWsub_v, ae_restrict_mem Ω.isOpen.measurableSet] with y hy hyΩ
    rw [hy]
    exact add_nonneg (hv_nn _) (hq_nonneg y hyΩ)
  obtain ⟨_, hae_H⟩ := hHarnack hWsub_super hWsub_nn h2r_sub
  have hWsub_v_r : TauCeti.W1p.value W_sub =ᵐ[volume.restrict (ball y₀ r)]
      fun y ↦ v (chartInvMap (I := I) p y) + q y :=
    ae_restrict_of_ae_restrict_of_subset hr_sub_Ω hWsub_v
  have havg_eq : ⨍ y in ball y₀ r, TauCeti.W1p.value W_sub y ^ (1 : ℝ) =
      ⨍ y in ball y₀ r, (v (chartInvMap (I := I) p y) + q y) := by
    refine average_congr ?_
    filter_upwards [hWsub_v_r] with y hy
    rw [hy, Real.rpow_one]
  have hae_cont : ∀ᵐ y ∂volume.restrict (ball y₀ r),
      ⨍ z in ball y₀ r, (v (chartInvMap (I := I) p z) + q z) ≤
        C_H * (v (chartInvMap (I := I) p y) + q y) := by
    filter_upwards [hae_H, hWsub_v_r] with y hy1 hy2
    rw [havg_eq, inv_one, Real.rpow_one, hy2] at hy1
    exact hy1
  have hpt_r : ∀ y ∈ ball y₀ r,
      ⨍ z in ball y₀ r, (v (chartInvMap (I := I) p z) + q z) ≤
        C_H * (v (chartInvMap (I := I) p y) + q y) := by
    intro y hy
    by_contra hlt
    push Not at hlt
    let avgV : ℝ := ⨍ z in ball y₀ r, (v (chartInvMap (I := I) p z) + q z)
    have hcont_f :
        ContinuousOn (fun w ↦ C_H * (v (chartInvMap (I := I) p w) + q w)) (ball y₀ r) :=
      continuousOn_const.mul
        ((hv.continuous.comp_continuousOn
          (hinv_cl.mono (hr_sub_Ω.trans ball_subset_closedBall))).add
          hq_smooth.continuous.continuousOn)
    have hopen_bad :
        IsOpen {w ∈ ball y₀ r | C_H * (v (chartInvMap (I := I) p w) + q w) < avgV} :=
      hcont_f.isOpen_inter_preimage isOpen_ball isOpen_Iio
    have hpos : (0 : ENNReal) <
        volume {w ∈ ball y₀ r | C_H * (v (chartInvMap (I := I) p w) + q w) < avgV} :=
      hopen_bad.measure_pos volume ⟨y, hy, hlt⟩
    have hzero :
        volume {w ∈ ball y₀ r | C_H * (v (chartInvMap (I := I) p w) + q w) < avgV} = 0 := by
      have h1 : (volume.restrict (ball y₀ r))
          {w | ¬ avgV ≤ C_H * (v (chartInvMap (I := I) p w) + q w)} = 0 :=
        MeasureTheory.ae_iff.1 hae_cont
      rw [Measure.restrict_apply' isOpen_ball.measurableSet] at h1
      have hset : {w ∈ ball y₀ r | C_H * (v (chartInvMap (I := I) p w) + q w) < avgV} =
          {w | ¬ avgV ≤ C_H * (v (chartInvMap (I := I) p w) + q w)} ∩ ball y₀ r := by
        ext w
        exact ⟨fun ⟨hw, hlt'⟩ ↦ ⟨not_le.2 hlt', hw⟩,
          fun ⟨hn, hw⟩ ↦ ⟨hw, not_le.1 hn⟩⟩
      rwa [hset]
    exact hpos.ne' hzero
  obtain ⟨hx_src, hyx_r⟩ := mem_chartSet_iff.1 hxU
  let yx := L (extChartAt I p x)
  have hchart_yx : chartInvMap (I := I) p yx = x :=
    chartInvMap_euclideanEquivL_extChartAt hx_src
  have hv_int_r : IntegrableOn (fun z ↦ v (chartInvMap (I := I) p z)) (ball y₀ r) volume :=
    ((hv.continuous.comp_continuousOn
      (hinv_cl.mono (closedBall_subset_closedBall hr_le))).integrableOn_compact
      (isCompact_closedBall y₀ r)).mono_set ball_subset_closedBall
  have hq_int_r : IntegrableOn q (ball y₀ r) volume :=
    (hq_smooth.continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall y₀ r)).mono_set ball_subset_closedBall
  have hle_avg : ⨍ z in ball y₀ r, v (chartInvMap (I := I) p z) ≤
      ⨍ z in ball y₀ r, (v (chartInvMap (I := I) p z) + q z) := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 measureReal_nonneg)
    exact setIntegral_mono_on hv_int_r (hv_int_r.add hq_int_r) isOpen_ball.measurableSet
      fun z hz ↦ le_add_of_nonneg_right (hq_nonneg z (hr_sub_Ω hz))
  let volBr : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin d))).real (ball y₀ r)
  have hvolBr_pos : 0 < volBr :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos _ ⟨y₀, mem_ball_self hr_pos⟩).ne'
      measure_ball_lt_top.ne
  have hint_v_r : ∫ z in ball y₀ r, v (chartInvMap (I := I) p z) ≤
      volBr * (C_H * (v x + A * R ^ 2)) := by
    have h1 : ⨍ z in ball y₀ r, v (chartInvMap (I := I) p z) ≤ C_H * (v x + A * R ^ 2) := by
      calc ⨍ z in ball y₀ r, v (chartInvMap (I := I) p z)
          ≤ ⨍ z in ball y₀ r, (v (chartInvMap (I := I) p z) + q z) := hle_avg
        _ ≤ C_H * (v (chartInvMap (I := I) p yx) + q yx) := hpt_r yx hyx_r
        _ ≤ C_H * (v x + A * R ^ 2) := by
            rw [hchart_yx]
            gcongr
            exact hq_le yx (hr_sub_Ω hyx_r)
    rw [setAverage_eq, smul_eq_mul] at h1
    have := mul_le_mul_of_nonneg_left h1 hvolBr_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hvolBr_pos.ne', one_mul] at this
  have hρv_int : IntegrableOn
      (fun z ↦ chartVolumeDensity (I := I) p (chartInvMap (I := I) p z) *
        v (chartInvMap (I := I) p z))
      (ball y₀ r) volume :=
    (((hρ_cont.mono hclΩ_sub_half).mul
      (hv.continuous.comp_continuousOn hinv_cl)).integrableOn_compact
      (isCompact_closedBall y₀ (R / 2))).mono_set (hr_sub_Ω.trans ball_subset_closedBall)
  have hρ_bound : ∫ z in ball y₀ r,
      chartVolumeDensity (I := I) p (chartInvMap (I := I) p z) *
        v (chartInvMap (I := I) p z) ≤
      M_ρ * ∫ z in ball y₀ r, v (chartInvMap (I := I) p z) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hρv_int (hv_int_r.const_mul M_ρ) isOpen_ball.measurableSet
      fun z hz ↦ mul_le_mul_of_nonneg_right
        (hM_ρ_le z (hclΩ_sub_half (ball_subset_closedBall (hr_sub_Ω hz)))) (hv_nn _)
  let Ur : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := ⟨ball y₀ r, isOpen_ball⟩
  have hfinal : ∫ z in chartSet (I := I) p Ur, v z ∂riemannianVolume I M ≤
      M_ρ * (volBr * (C_H * (v x + A * R ^ 2))) := by
    calc ∫ z in chartSet (I := I) p Ur, v z ∂riemannianVolume I M
        = ∫ z in (Ur : Set _), chartWeighted (I := I) p v z :=
          setIntegral_chartSet_riemannianVolume_eq_setIntegral_chartWeighted (I := I) p
            (Ω := Ur) (fun z hz ↦ hΩ_t (hr_sub_Ω hz)) v
      _ = ∫ z in ball y₀ r,
            chartVolumeDensity (I := I) p (chartInvMap (I := I) p z) *
              v (chartInvMap (I := I) p z) := by
          simp only [Ur, Opens.coe_mk, chartWeighted_apply]
      _ ≤ M_ρ * ∫ z in ball y₀ r, v (chartInvMap (I := I) p z) := hρ_bound
      _ ≤ M_ρ * (volBr * (C_H * (v x + A * R ^ 2))) :=
          mul_le_mul_of_nonneg_left hint_v_r hM_ρ_pos.le
  linarith

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Uniform bound on `fderiv` of entries of `SobolevH1.chartMatrix p` on
`closedBall y₀ (R₀ / 2)`. -/
private lemma exists_bound_fderiv_chartMatrix (hdim : 1 ≤ Module.finrank ℝ E) (p : M)
    {y₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} {R₀ : ℝ} (hR₀_pos : 0 < R₀)
    (hclR₀ : MapsTo (Module.finBasis ℝ E).euclideanEquivL.symm
      (closedBall y₀ R₀) (extChartAt I p).target) :
    ∃ M_da : ℝ, 0 ≤ M_da ∧
      ∀ (i j : Fin (Module.finrank ℝ E)), ∀ y ∈ closedBall y₀ (R₀ / 2),
        ‖fderiv ℝ (fun z ↦ SobolevH1.chartMatrix (I := I) p z i j) y‖ ≤ M_da := by
  have : Nonempty (Fin (Module.finrank ℝ E)) := ⟨⟨0, hdim⟩⟩
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (natCast_le_infty 1)
  have ha_smooth_R₀ : ∀ i j : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ ∞ (fun z ↦ SobolevH1.chartMatrix (I := I) p z i j) (ball y₀ R₀) :=
    fun i j ↦ SobolevH1.contDiffOn_chartMatrix (I := I) p
      (fun z hz ↦ hclR₀ (ball_subset_closedBall hz)) i j
  have hex : ∀ p' : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E), ∃ M : ℝ,
      ∀ y ∈ closedBall y₀ (R₀ / 2),
        ‖fderiv ℝ (fun z ↦ SobolevH1.chartMatrix (I := I) p z p'.1 p'.2) y‖ ≤ M := by
    rintro ⟨i, j⟩
    have hcont : ContinuousOn
        (fun y ↦ ‖fderiv ℝ (fun z ↦ SobolevH1.chartMatrix (I := I) p z i j) y‖)
        (closedBall y₀ (R₀ / 2)) :=
      (((ha_smooth_R₀ i j).of_le (natCast_le_infty 1)).continuousOn_fderiv_of_isOpen
        isOpen_ball le_rfl |>.mono (closedBall_subset_ball (half_lt_self hR₀_pos))).norm
    obtain ⟨M, hM⟩ :=
      ((isCompact_closedBall y₀ (R₀ / 2)).image_of_continuousOn hcont).bddAbove
    exact ⟨M, fun y hy ↦ hM ⟨y, hy, rfl⟩⟩
  choose Mf hMf using hex
  refine ⟨max 0 (Finset.univ.sup' Finset.univ_nonempty Mf), le_max_left _ _, ?_⟩
  intro i j y hy
  exact (hMf (i, j) y hy).trans
    ((Finset.le_sup' Mf (Finset.mem_univ (i, j))).trans (le_max_right _ _))

/-- Local weak Harnack estimate on a coordinate neighborhood of `p`: there exist an open
neighborhood `U` of `p` and constants `α > 0`, `β ≥ 0` (independent of `v`) such that every
`C²` function `v ≥ 0` with `Δ_g v ≤ 1` satisfies `∫_U v dV ≤ α * v(x) + β` on `U`. -/
private lemma exists_local_moser_L1_bound (hdim : 1 ≤ Module.finrank ℝ E) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ α β : ℝ, 0 < α ∧ 0 ≤ β ∧
      ∀ v : M → ℝ, ContMDiff I 𝓘(ℝ) 2 v → (∀ x, 0 ≤ v x) →
        (∀ x, laplaceBeltrami I v x ≤ 1) →
        ∀ x ∈ U, ∫ z in U, v z ∂riemannianVolume I M ≤ α * v x + β := by
  have hd_pos : 0 < Module.finrank ℝ E := hdim
  have : Nonempty (Fin (Module.finrank ℝ E)) := ⟨⟨0, hd_pos⟩⟩
  let L := (Module.finBasis ℝ E).euclideanEquivL
  obtain ⟨y₀, hy₀_eq⟩ : ∃ y₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
      y₀ = L (extChartAt I p p) := ⟨_, rfl⟩
  have hpre_open : IsOpen (L.symm ⁻¹' (extChartAt I p).target) :=
    (isOpen_extChartAt_target p).preimage L.symm.continuous
  have hy₀_mem : y₀ ∈ L.symm ⁻¹' (extChartAt I p).target := by
    simp only [mem_preimage, hy₀_eq, ContinuousLinearEquiv.symm_apply_apply]
    exact mem_extChartAt_target (I := I) p
  obtain ⟨R₀, hR₀_pos, hclR₀⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.1 (hpre_open.mem_nhds hy₀_mem)
  obtain ⟨lam, Lam, hell_R₀⟩ := TauCeti.PDE.exists_uniformlyEllipticOn_of_isCompact_of_posDef
    (isCompact_closedBall y₀ R₀) (SobolevH1.continuousOn_chartMatrix (I := I) p hclR₀)
    fun y hy ↦ SobolevH1.posDef_chartMatrix (I := I) p (hclR₀ hy)
  obtain ⟨M_da, hM_da_nn, hM_da⟩ :=
    exists_bound_fderiv_chartMatrix (I := I) hdim p hR₀_pos hclR₀
  have hρ_cont : ContinuousOn (fun y ↦ chartVolumeDensity (I := I) p (chartInvMap (I := I) p y))
      (closedBall y₀ (R₀ / 2)) :=
    continuousOn_chartVolumeDensity_chartInvMap (I := I) p
      (fun y hy ↦ hclR₀ (closedBall_subset_closedBall (half_le_self hR₀_pos.le) hy))
  obtain ⟨M_ρ, hM_ρ_pos, hM_ρ_le⟩ : ∃ M_ρ : ℝ, 0 < M_ρ ∧
      ∀ y ∈ closedBall y₀ (R₀ / 2),
        chartVolumeDensity (I := I) p (chartInvMap (I := I) p y) ≤ M_ρ := by
    obtain ⟨M_ρ₀, hM_ρ₀⟩ :=
      ((isCompact_closedBall y₀ (R₀ / 2)).image_of_continuousOn hρ_cont).bddAbove
    exact ⟨max 1 M_ρ₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
      fun y hy ↦ (hM_ρ₀ ⟨y, hy, rfl⟩).trans (le_max_right _ _)⟩
  obtain ⟨R, hR_pos, hR_le_half, hR_le_err⟩ : ∃ R : ℝ, 0 < R ∧ R ≤ R₀ / 2 ∧
      R ≤ lam / (2 * ((Module.finrank ℝ E : ℝ) * M_da + 1)) :=
    ⟨min (R₀ / 2) (lam / (2 * ((Module.finrank ℝ E : ℝ) * M_da + 1))),
      lt_min (half_pos hR₀_pos) (div_pos hell_R₀.pos (by positivity)),
      min_le_left _ _, min_le_right _ _⟩
  obtain ⟨A, hA_eq, hA_pos⟩ :
      ∃ A : ℝ, A = M_ρ / ((Module.finrank ℝ E : ℝ) * lam) ∧ 0 < A :=
    ⟨M_ρ / ((Module.finrank ℝ E : ℝ) * lam), rfl,
      div_pos hM_ρ_pos (mul_pos (Nat.cast_pos.2 hd_pos) hell_R₀.pos)⟩
  obtain ⟨hgq_cont, hgq_ge⟩ :
      ContinuousOn (quadBarrierDiv (I := I) p y₀ A) (closedBall y₀ (R / 2)) ∧
      ∀ y ∈ ball y₀ (R / 2),
        chartVolumeDensity (I := I) p (chartInvMap (I := I) p y) ≤
          quadBarrierDiv (I := I) p y₀ A y := by
    rw [hA_eq]
    exact quadBarrierDiv_properties (I := I) hdim p hR₀_pos hR_pos hR_le_half
      hR_le_err hM_da_nn hM_ρ_pos hclR₀ hell_R₀ hM_da hM_ρ_le
  obtain ⟨Q_W1p, hQv, hQ_ibp⟩ :=
    exists_quadBarrier_W1p_ibp (I := I) p (A := A) hR_pos hR_le_half hclR₀
  have hclΩ_sub_R₀ : closedBall y₀ (R / 2) ⊆ closedBall y₀ R₀ :=
    closedBall_subset_closedBall (by linarith)
  have hcl_comp : IsCompact (closure (ball y₀ (R / 2))) :=
    (isCompact_closedBall y₀ (R / 2)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  have ha_cont_cl : ContinuousOn (SobolevH1.chartMatrix (I := I) p) (closure (ball y₀ (R / 2))) :=
    (SobolevH1.continuousOn_chartMatrix (I := I) p hclR₀).mono
      (closure_ball_subset_closedBall.trans hclΩ_sub_R₀)
  let Ω : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    ⟨ball y₀ (R / 2), isOpen_ball⟩
  have hcoeffΩ : MemLp
      (fun y ↦ TauCeti.PDE.energyIntegrand (SobolevH1.chartMatrix (I := I) p y) 0 0)
      ⊤ (volume.restrict (ball y₀ (R / 2))) :=
    TauCeti.PDE.memLp_energyIntegrand_of_continuousOn (Omega := Ω) hcl_comp ha_cont_cl
      continuousOn_const continuousOn_const
  have hellΩ : TauCeti.PDE.UniformlyEllipticOn (ball y₀ (R / 2))
      (SobolevH1.chartMatrix (I := I) p) lam Lam :=
    hell_R₀.mono_set (ball_subset_closedBall.trans hclΩ_sub_R₀)
  have ha_meas : AEStronglyMeasurable (SobolevH1.chartMatrix (I := I) p)
      (volume.restrict (ball y₀ (R / 2))) :=
    ContinuousOn.aestronglyMeasurable
      (β := Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ)
      (ha_cont_cl.mono subset_closure) isOpen_ball.measurableSet
  let r : ℝ := R / 4
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ R / 2 := by simp only [r]; linarith
  have h2r_sub : ball y₀ (2 * r) ⊆ ball y₀ (R / 2) := ball_subset_ball (by simp only [r]; linarith)
  have hr_sub_Ω : ball y₀ r ⊆ ball y₀ (R / 2) := ball_subset_ball hr_le
  obtain ⟨C_H, hC_H_pos, hHarnack⟩ := euclidean_weak_harnack_one hdim (r := r) hellΩ ha_meas
  let Ur : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := ⟨ball y₀ r, isOpen_ball⟩
  let U : Set M := chartSet (I := I) p Ur
  have hU_open : IsOpen U := isOpen_chartSet (I := I) p Ur
  have hpU : p ∈ U := mem_chartSet_self (I := I) p (by
    change L (extChartAt I p p) ∈ ball y₀ r
    rw [← hy₀_eq]
    exact mem_ball_self hr_pos)
  obtain ⟨volBr, hvolBr_eq, hvolBr_pos⟩ : ∃ volBr : ℝ,
      volBr = (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).real
        (ball y₀ r) ∧
      0 < volBr :=
    ⟨_, rfl, ENNReal.toReal_pos (isOpen_ball.measure_pos _ ⟨y₀, mem_ball_self hr_pos⟩).ne'
      measure_ball_lt_top.ne⟩
  have hα_pos : 0 < M_ρ * volBr * C_H := mul_pos (mul_pos hM_ρ_pos hvolBr_pos) hC_H_pos
  have hβ_nn : 0 ≤ M_ρ * volBr * C_H * (A * R ^ 2) :=
    mul_nonneg hα_pos.le (mul_nonneg hA_pos.le (sq_nonneg R))
  refine ⟨U, hU_open, hpU, M_ρ * volBr * C_H, M_ρ * volBr * C_H * (A * R ^ 2),
    hα_pos, hβ_nn, fun v hv hv_nn hv_lap x hxU ↦ ?_⟩
  rw [hvolBr_eq]
  exact local_moser_L1_of_barrier (I := I) p hR₀_pos hR_pos hR_le_half hr_pos hr_le
    hM_ρ_pos hA_pos hC_H_pos hclR₀ hρ_cont hM_ρ_le h2r_sub hr_sub_Ω hcoeffΩ Q_W1p hQv
    hQ_ibp hgq_cont hgq_ge hHarnack hv hv_nn hv_lap hxU

/-- **Global Moser `L¹` bound on a compact connected Riemannian manifold.** When
`1 ≤ Module.finrank ℝ E`, there exists `C > 0` depending only on `(M, g)` such that every `C²`
nonpositive function `u` attaining `0` with `-K ≤ Δ_g u` (`K > 0`) satisfies
`∫ (-u) dV ≤ C * K`. -/
theorem exists_integral_neg_le_of_laplaceBeltrami_ge [PreconnectedSpace M]
    (hdim : 1 ≤ Module.finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℝ), 0 < K → ∀ (u : M → ℝ),
      ContMDiff I 𝓘(ℝ) 2 u → (∀ x, u x ≤ 0) → (∃ x₀, u x₀ = 0) →
      (∀ x, -K ≤ laplaceBeltrami I u x) →
      ∫ x, (-u x) ∂riemannianVolume I M ≤ C * K := by
  classical
  choose U hU_open hpU α β hα_pos hβ_nn hloc using
    exists_local_moser_L1_bound (I := I) (M := M) hdim
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open
    (fun x _ ↦ mem_iUnion.2 ⟨x, hpU x⟩)
  by_cases hs_empty : s = ∅
  · refine ⟨1, zero_lt_one, fun K hK u _ _ ⟨x₀, _⟩ _ ↦ ?_⟩
    have hx₀ := hs (mem_univ x₀)
    simp [hs_empty] at hx₀
  have hs_ne : s.Nonempty := Finset.ne_empty_iff_nonempty.1 hs_empty
  set α_max : ℝ := s.sup' hs_ne α
  set β_max : ℝ := s.sup' hs_ne β
  have hα_max_pos : 0 < α_max := by
    obtain ⟨p₀, hp₀⟩ := hs_ne
    exact (hα_pos p₀).trans_le (Finset.le_sup' α hp₀)
  have hβ_max_nn : 0 ≤ β_max := by
    obtain ⟨p₀, hp₀⟩ := hs_ne
    exact (hβ_nn p₀).trans (Finset.le_sup' β hp₀)
  set pairs : Finset (M × M) := (s ×ˢ s).filter fun pq ↦ (U pq.1 ∩ U pq.2).Nonempty
  have hpairs_ne : pairs.Nonempty := by
    obtain ⟨p₀, hp₀⟩ := hs_ne
    refine ⟨(p₀, p₀), Finset.mem_filter.2
      ⟨Finset.mem_product.2 ⟨hp₀, hp₀⟩, p₀, hpU p₀, hpU p₀⟩⟩
  set δ : ℝ := pairs.inf' hpairs_ne fun pq ↦ (riemannianVolume I M).real (U pq.1 ∩ U pq.2)
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro pq hpq
    have hne : (U pq.1 ∩ U pq.2).Nonempty := (Finset.mem_filter.1 hpq).2
    have hopen : IsOpen (U pq.1 ∩ U pq.2) := (hU_open pq.1).inter (hU_open pq.2)
    exact ENNReal.toReal_pos (hopen.measure_pos _ hne).ne' (measure_ne_top _ _)
  set A_ch : ℝ := max (α_max / δ) 1
  have hA_ch_ge1 : 1 ≤ A_ch := le_max_right _ _
  have hA_ch_pos : 0 < A_ch := lt_of_lt_of_le zero_lt_one hA_ch_ge1
  let boundSeq : ℕ → ℝ := Nat.rec β_max (fun _ prev ↦ A_ch * prev + β_max)
  have hboundSeq_nn : ∀ k, 0 ≤ boundSeq k := fun k ↦ by
    induction k with
    | zero => exact hβ_max_nn
    | succ k ih => exact add_nonneg (mul_nonneg hA_ch_pos.le ih) hβ_max_nn
  have hboundSeq_mono : ∀ k, boundSeq k ≤ boundSeq (k + 1) := fun k ↦ by
    change boundSeq k ≤ A_ch * boundSeq k + β_max
    nlinarith [hboundSeq_nn k]
  refine ⟨max 1 ((s.card : ℝ) * boundSeq s.card),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro K hK u hu hu_np ⟨x₀, hx₀⟩ hu_lap
  let v : M → ℝ := fun x ↦ K⁻¹ * (-u x)
  have hv_c2 : ContMDiff I 𝓘(ℝ) 2 v := contMDiff_const.mul hu.neg
  have hv_nn : ∀ x, 0 ≤ v x := fun x ↦
    mul_nonneg (inv_nonneg.2 hK.le) (neg_nonneg.2 (hu_np x))
  have hv_x₀ : v x₀ = 0 := by simp [v, hx₀]
  have hv_lap : ∀ x, laplaceBeltrami I v x ≤ 1 := fun x ↦ by
    have h1 : laplaceBeltrami I v x = K⁻¹ * (-laplaceBeltrami I u x) := by
      have hv_eq : v = K⁻¹ • (fun z ↦ -u z) := rfl
      rw [hv_eq, laplaceBeltrami_smul I K⁻¹ hu.neg x]
      exact congrArg (K⁻¹ * ·) (laplaceBeltrami_neg I hu x)
    rw [h1]
    have hle : -laplaceBeltrami I u x ≤ K := by linarith [hu_lap x]
    calc K⁻¹ * (-laplaceBeltrami I u x) ≤ K⁻¹ * K :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hK.le)
      _ = 1 := inv_mul_cancel₀ hK.ne'
  have hchain : ∀ p ∈ s, ∀ q ∈ s, (U p ∩ U q).Nonempty →
      ∫ z in U q, v z ∂riemannianVolume I M ≤
        A_ch * (∫ z in U p, v z ∂riemannianVolume I M) + β_max := by
    intro p hp q hq hne
    have hopen : IsOpen (U p ∩ U q) := (hU_open p).inter (hU_open q)
    have hvol_ge : δ ≤ (riemannianVolume I M).real (U p ∩ U q) := by
      have hpq : (p, q) ∈ pairs :=
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, hq⟩, hne⟩
      exact Finset.inf'_le
        (f := fun pq : M × M ↦ (riemannianVolume I M).real (U pq.1 ∩ U pq.2)) hpq
    have hvol_pos : 0 < (riemannianVolume I M).real (U p ∩ U q) := hδ_pos.trans_le hvol_ge
    have hpt : ∀ x ∈ U p ∩ U q,
        ∫ z in U q, v z ∂riemannianVolume I M ≤ α_max * v x + β_max := fun x hx ↦ by
      have h := hloc q v hv_c2 hv_nn hv_lap x hx.2
      calc ∫ z in U q, v z ∂riemannianVolume I M ≤ α q * v x + β q := h
        _ ≤ α_max * v x + β_max :=
            add_le_add (mul_le_mul_of_nonneg_right (Finset.le_sup' α hq) (hv_nn x))
              (Finset.le_sup' β hq)
    have hv_int_all : Integrable v (riemannianVolume I M) :=
      hv_c2.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hv_int_inter : IntegrableOn v (U p ∩ U q) (riemannianVolume I M) :=
      hv_int_all.integrableOn
    have hint_le :
        ∫ _x in U p ∩ U q,
          (∫ z in U q, v z ∂riemannianVolume I M) ∂riemannianVolume I M ≤
        ∫ x in U p ∩ U q, (α_max * v x + β_max) ∂riemannianVolume I M :=
      setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
        ((hv_int_inter.const_mul α_max).add (integrableOn_const (measure_ne_top _ _)))
        hopen.measurableSet hpt
    have hv_const : ∫ x in U p ∩ U q, α_max * v x ∂riemannianVolume I M =
        α_max * ∫ x in U p ∩ U q, v x ∂riemannianVolume I M :=
      integral_const_mul α_max v
    rw [setIntegral_const, smul_eq_mul,
      integral_add (hv_int_inter.const_mul α_max) (integrableOn_const (measure_ne_top _ _)),
      hv_const, setIntegral_const, smul_eq_mul] at hint_le
    have hsub : ∫ z in U p ∩ U q, v z ∂riemannianVolume I M ≤
        ∫ z in U p, v z ∂riemannianVolume I M :=
      setIntegral_mono_set hv_int_all.integrableOn (.of_forall hv_nn)
        inter_subset_left.eventuallySubset
    have hmul : (riemannianVolume I M).real (U p ∩ U q) *
        (∫ z in U q, v z ∂riemannianVolume I M) ≤
        α_max * (∫ z in U p, v z ∂riemannianVolume I M) +
          (riemannianVolume I M).real (U p ∩ U q) * β_max :=
      hint_le.trans (add_le_add (mul_le_mul_of_nonneg_left hsub hα_max_pos.le) le_rfl)
    have hdiv : ∫ z in U q, v z ∂riemannianVolume I M ≤
        (α_max / (riemannianVolume I M).real (U p ∩ U q)) *
          (∫ z in U p, v z ∂riemannianVolume I M) + β_max := by
      rw [← mul_le_mul_iff_right₀ hvol_pos]
      calc (riemannianVolume I M).real (U p ∩ U q) * ∫ z in U q, v z ∂riemannianVolume I M
          ≤ α_max * ∫ z in U p, v z ∂riemannianVolume I M +
              (riemannianVolume I M).real (U p ∩ U q) * β_max := hmul
        _ = (riemannianVolume I M).real (U p ∩ U q) *
              ((α_max / (riemannianVolume I M).real (U p ∩ U q)) *
                ∫ z in U p, v z ∂riemannianVolume I M + β_max) := by
            field_simp [hvol_pos.ne']
    have hcoeff : α_max / (riemannianVolume I M).real (U p ∩ U q) ≤ A_ch :=
      (div_le_div_of_nonneg_left hα_max_pos.le hδ_pos hvol_ge).trans (le_max_left _ _)
    have hint_nn : 0 ≤ ∫ z in U p, v z ∂riemannianVolume I M :=
      setIntegral_nonneg (hU_open p).measurableSet fun z _ ↦ hv_nn z
    calc ∫ z in U q, v z ∂riemannianVolume I M
        ≤ (α_max / (riemannianVolume I M).real (U p ∩ U q)) *
            ∫ z in U p, v z ∂riemannianVolume I M + β_max := hdiv
      _ ≤ A_ch * ∫ z in U p, v z ∂riemannianVolume I M + β_max :=
          add_le_add (mul_le_mul_of_nonneg_right hcoeff hint_nn) le_rfl
  let S : ℕ → Finset M := fun k ↦
    @Finset.filter M (fun p ↦ ∫ z in U p, v z ∂riemannianVolume I M ≤ boundSeq k)
      (fun _ ↦ Classical.propDecidable _) s
  have mem_S : ∀ k p, p ∈ S k ↔
      p ∈ s ∧ ∫ z in U p, v z ∂riemannianVolume I M ≤ boundSeq k := fun k p ↦
    @Finset.mem_filter M (fun q ↦ ∫ z in U q, v z ∂riemannianVolume I M ≤ boundSeq k)
      (fun _ ↦ Classical.propDecidable _) s p
  have hS_sub_s : ∀ k, S k ⊆ s := fun k p hp ↦ (mem_S k p).1 hp |>.1
  have hS0 : (S 0).Nonempty := by
    obtain ⟨p₀, hp₀, hx₀U⟩ := mem_iUnion₂.1 (hs (mem_univ x₀))
    refine ⟨p₀, (mem_S 0 p₀).2 ⟨hp₀, ?_⟩⟩
    have h0 := hloc p₀ v hv_c2 hv_nn hv_lap x₀ hx₀U
    rw [hv_x₀, mul_zero, zero_add] at h0
    exact h0.trans (Finset.le_sup' β hp₀)
  have hS_step : ∀ k, S k ⊆ S (k + 1) ∧
      (S k ≠ s → (S k).card + 1 ≤ (S (k + 1)).card) := by
    intro k
    have hsub : S k ⊆ S (k + 1) := fun p hp ↦ by
      have hp' := (mem_S k p).1 hp
      exact (mem_S (k + 1) p).2 ⟨hp'.1, hp'.2.trans (hboundSeq_mono k)⟩
    refine ⟨hsub, fun hne ↦ ?_⟩
    have hSk_ne : (S k).Nonempty := hS0.mono (by
      clear hsub hne
      induction k with
      | zero => exact Subset.rfl
      | succ m ih =>
        exact ih.trans fun p hp ↦ by
          have hp' := (mem_S m p).1 hp
          exact (mem_S (m + 1) p).2 ⟨hp'.1, hp'.2.trans (hboundSeq_mono m)⟩)
    have hcompl_ne : (s \ S k).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      exact hne (Finset.Subset.antisymm (hS_sub_s k) hempty)
    let O₁ : Set M := ⋃ p ∈ S k, U p
    let O₂ : Set M := ⋃ q ∈ s \ S k, U q
    have hO₁_open : IsOpen O₁ := isOpen_biUnion fun p _ ↦ hU_open p
    have hO₂_open : IsOpen O₂ := isOpen_biUnion fun q _ ↦ hU_open q
    have hO₁_ne : O₁.Nonempty := by
      obtain ⟨p, hp⟩ := hSk_ne
      exact ⟨p, mem_iUnion₂.2 ⟨p, hp, hpU p⟩⟩
    have hO₂_ne : O₂.Nonempty := by
      obtain ⟨q, hq⟩ := hcompl_ne
      exact ⟨q, mem_iUnion₂.2 ⟨q, hq, hpU q⟩⟩
    have hcover : (univ : Set M) ⊆ O₁ ∪ O₂ := fun x _ ↦ by
      obtain ⟨p, hp, hxU⟩ := mem_iUnion₂.1 (hs (mem_univ x))
      by_cases hpS : p ∈ S k
      · exact Or.inl (mem_iUnion₂.2 ⟨p, hpS, hxU⟩)
      · exact Or.inr (mem_iUnion₂.2 ⟨p, Finset.mem_sdiff.2 ⟨hp, hpS⟩, hxU⟩)
    have hinter : (O₁ ∩ O₂).Nonempty := by
      have hconn := isPreconnected_univ (α := M) O₁ O₂ hO₁_open hO₂_open hcover
        (by simpa using hO₁_ne) (by simpa using hO₂_ne)
      simpa using hconn
    obtain ⟨x, hx₁, hx₂⟩ := hinter
    obtain ⟨p, hpS, hxp⟩ := mem_iUnion₂.1 hx₁
    obtain ⟨q, hqC, hxq⟩ := mem_iUnion₂.1 hx₂
    have hps : p ∈ s := ((mem_S k p).1 hpS).1
    have hqs : q ∈ s := (Finset.mem_sdiff.1 hqC).1
    have hqnot : q ∉ S k := (Finset.mem_sdiff.1 hqC).2
    have hq_in : q ∈ S (k + 1) := by
      refine (mem_S (k + 1) q).2 ⟨hqs, ?_⟩
      calc ∫ z in U q, v z ∂riemannianVolume I M
          ≤ A_ch * (∫ z in U p, v z ∂riemannianVolume I M) + β_max :=
            hchain p hps q hqs ⟨x, hxp, hxq⟩
        _ ≤ A_ch * boundSeq k + β_max :=
            add_le_add (mul_le_mul_of_nonneg_left ((mem_S k p).1 hpS).2 hA_ch_pos.le) le_rfl
    have hss : insert q (S k) ⊆ S (k + 1) := Finset.insert_subset hq_in hsub
    have hcard := Finset.card_le_card hss
    rwa [Finset.card_insert_of_notMem hqnot] at hcard
  have hS_full : S s.card = s := by
    have hcard_ge : ∀ k, S k = s ∨ k + 1 ≤ (S k).card := fun k ↦ by
      induction k with
      | zero => exact Or.inr hS0.card_pos
      | succ m ih =>
        rcases ih with hm | hm
        · left
          exact Finset.Subset.antisymm (hS_sub_s (m + 1)) (hm ▸ (hS_step m).1)
        · by_cases hms : S m = s
          · left
            exact Finset.Subset.antisymm (hS_sub_s (m + 1)) (hms ▸ (hS_step m).1)
          · right
            have := (hS_step m).2 hms
            omega
    rcases hcard_ge s.card with h | h
    · exact h
    · have hle : (S s.card).card ≤ s.card := Finset.card_le_card (hS_sub_s s.card)
      omega
  have hv_total : ∫ x, v x ∂riemannianVolume I M ≤ (s.card : ℝ) * boundSeq s.card := by
    have hv_int_all : Integrable v (riemannianVolume I M) :=
      hv_c2.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hle_sum : ∫ x, v x ∂riemannianVolume I M ≤
        ∑ p ∈ s, ∫ x in U p, v x ∂riemannianVolume I M := by
      have hbi : ∫ x, v x ∂riemannianVolume I M =
          ∫ x in ⋃ p ∈ s, U p, v x ∂riemannianVolume I M := by
        have huniv : (⋃ p ∈ s, U p) = univ := univ_subset_iff.1 hs
        rw [huniv, setIntegral_univ]
      rw [hbi]
      have hfin : ∀ t : Finset M,
          ∫ x in ⋃ p ∈ t, U p, v x ∂riemannianVolume I M ≤
            ∑ p ∈ t, ∫ x in U p, v x ∂riemannianVolume I M := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          rw [Finset.sum_insert ha]
          have hset : (⋃ p ∈ insert a t, U p) = U a ∪ ((⋃ p ∈ t, U p) \ U a) := by
            rw [Finset.set_biUnion_insert, union_sdiff_self]
          rw [hset, setIntegral_union (s := U a) (t := (⋃ p ∈ t, U p) \ U a)
            disjoint_sdiff_self_right
            ((isOpen_biUnion fun p _ ↦ hU_open p).measurableSet.diff (hU_open a).measurableSet)
            hv_int_all.integrableOn hv_int_all.integrableOn]
          have hdiff : ∫ x in (⋃ p ∈ t, U p) \ U a, v x ∂riemannianVolume I M ≤
              ∫ x in ⋃ p ∈ t, U p, v x ∂riemannianVolume I M :=
            setIntegral_mono_set hv_int_all.integrableOn (.of_forall hv_nn)
              sdiff_subset.eventuallySubset
          linarith
      exact hfin s
    calc ∫ x, v x ∂riemannianVolume I M
        ≤ ∑ p ∈ s, ∫ x in U p, v x ∂riemannianVolume I M := hle_sum
      _ ≤ ∑ _p ∈ s, boundSeq s.card := Finset.sum_le_sum fun p hp ↦ by
          have hpS : p ∈ S s.card := hS_full.symm ▸ hp
          exact ((mem_S s.card p).1 hpS).2
      _ = (s.card : ℝ) * boundSeq s.card := by simp
  have hu_eq : ∫ x, (-u x) ∂riemannianVolume I M = K * ∫ x, v x ∂riemannianVolume I M := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [v, mul_inv_cancel_left₀ hK.ne']
  rw [hu_eq, mul_comm]
  exact mul_le_mul_of_nonneg_right (hv_total.trans (le_max_right _ _)) hK.le

end MoserL1Bound

end TauCeti.Manifold
