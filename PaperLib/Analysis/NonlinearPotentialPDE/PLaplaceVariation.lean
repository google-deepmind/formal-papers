/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplaceDifference
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplaceLinearized
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev

import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Sobolev.DifferenceQuotient
import TauCeti.Analysis.Sobolev.W1p.Zero
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Linearized Variational Equation for Metric `p`-Laplace Solutions

Passing to the limit `h → 0` in the difference-quotient testing identity of
`PLaplaceDifference`, we show that on any strictly smaller ball `ball x₀ r₁ ⊂ ball x₀ R` where a
`C¹` weak metric `p`-Laplace solution `v` has nondegenerate gradient `0 < c₀ ≤ ‖∇ v‖ ≤ M_v` and
differentiable coefficients along a unit direction `e`, the directional derivative `W_e ∈ H¹`
satisfies the linearized divergence-form variational equation

`∫ ⟨ρ D(A_G)(∇v) ∇W_e, ∇φ⟩ = ∫ ⟨-(dρ • A_G(∇v) + ρ • D_G(A_G)(dG, ∇v) + f • e), ∇φ⟩`

for every test function `φ ∈ C_c^∞(ball x₀ r₁)`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti.PDE

variable {n : ℕ}

section WeakConvergence

private lemma exists_testFunction_L2_close
    {Ω₁ : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (ψ : Lp ℝ 2 (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : 𝓓(Ω₁, ℝ), ‖ψ - W1p.value (W1p.ofTestFunctionₗ volume Ω₁ 2 φ)‖ < ε := by
  obtain ⟨w, hw⟩ := Metric.denseRange_iff.mp
    (W1p0.denseRange_valueL_two (mu := volume) (Omega := Ω₁)) ψ (ε / 2) (half_pos hε)
  have hw_cl : (w : W1p volume Ω₁ 2) ∈
      closure (Set.range (W1p.ofTestFunctionₗ volume Ω₁ 2)) := by
    rw [← coe_w1p0Submodule]; exact w.property
  obtain ⟨φ, hφ⟩ := Metric.mem_closure_range_iff.mp hw_cl (ε / 2) (half_pos hε)
  refine ⟨φ, ?_⟩
  rw [dist_eq_norm, W1p0.valueL_apply] at hw
  rw [dist_eq_norm] at hφ
  have hval : ‖W1p.value (w : W1p volume Ω₁ 2) - W1p.value (W1p.ofTestFunctionₗ volume Ω₁ 2 φ)‖ <
      ε / 2 := by
    have hsub : W1p.value (w : W1p volume Ω₁ 2) - W1p.value (W1p.ofTestFunctionₗ volume Ω₁ 2 φ) =
        W1p.value ((w : W1p volume Ω₁ 2) - W1p.ofTestFunctionₗ volume Ω₁ 2 φ) := by
      simp only [map_sub]
    rw [hsub]
    exact (W1p.norm_value_le _).trans_lt hφ
  calc ‖ψ - W1p.value (W1p.ofTestFunctionₗ volume Ω₁ 2 φ)‖
      = ‖(ψ - W1p.value (w : W1p volume Ω₁ 2)) +
          (W1p.value (w : W1p volume Ω₁ 2) -
            W1p.value (W1p.ofTestFunctionₗ volume Ω₁ 2 φ))‖ := by abel_nf
    _ ≤ ‖ψ - W1p.value (w : W1p volume Ω₁ 2)‖ +
          ‖W1p.value (w : W1p volume Ω₁ 2) -
            W1p.value (W1p.ofTestFunctionₗ volume Ω₁ 2 φ)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hw hval
    _ = ε := add_halves ε

private lemma memLp_diffQuot_of_integral_sq_le
    {x₀ e : EuclideanSpace ℝ (Fin (n + 1))} (he : ‖e‖ = 1)
    {R r₁ h C : ℝ} (h1R : r₁ < R) (hhR : |h| < R - r₁) (hC : 0 ≤ C)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hu : ContinuousOn u (ball x₀ R))
    (hbound : ∫ x in ball x₀ r₁, (h⁻¹ * (u (x + h • e) - u x)) ^ 2 ≤ C) :
    ∃ hmem : MemLp (fun x ↦ h⁻¹ * (u (x + h • e) - u x)) 2 (volume.restrict (ball x₀ r₁)),
      ‖hmem.toLp _‖ ≤ √C := by
  let D : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ h⁻¹ * (u (x + h • e) - u x)
  have hshift : ∀ x ∈ ball x₀ r₁, x + h • e ∈ ball x₀ R := fun x hx ↦ by
    rw [mem_ball, dist_eq_norm] at hx ⊢
    calc ‖x + h • e - x₀‖ = ‖(x - x₀) + h • e‖ := by abel_nf
      _ ≤ ‖x - x₀‖ + ‖h • e‖ := norm_add_le _ _
      _ = ‖x - x₀‖ + |h| := by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
      _ < r₁ + (R - r₁) := add_lt_add hx hhR
      _ = R := by ring
  have hD_cont : ContinuousOn D (ball x₀ r₁) :=
    continuousOn_const.mul ((hu.comp (continuousOn_id.add continuousOn_const) hshift).sub
      (hu.mono (ball_subset_ball h1R.le)))
  have hD_meas : AEStronglyMeasurable D (volume.restrict (ball x₀ r₁)) :=
    hD_cont.aestronglyMeasurable measurableSet_ball
  have hD_sq_int : IntegrableOn (fun x ↦ (D x) ^ 2) (ball x₀ r₁) volume := by
    have hr' : r₁ + |h| < R := by linarith
    have hshift_cl : ∀ x ∈ closedBall x₀ r₁, x + h • e ∈ closedBall x₀ (r₁ + |h|) := fun x hx ↦ by
      rw [mem_closedBall, dist_eq_norm] at hx ⊢
      calc ‖x + h • e - x₀‖ = ‖(x - x₀) + h • e‖ := by abel_nf
        _ ≤ ‖x - x₀‖ + ‖h • e‖ := norm_add_le _ _
        _ = ‖x - x₀‖ + |h| := by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
        _ ≤ r₁ + |h| := add_le_add_left hx _
    have hcont_cl : ContinuousOn (fun x ↦ (D x) ^ 2) (closedBall x₀ r₁) :=
      (continuousOn_const.mul
        ((hu.comp (continuousOn_id.add continuousOn_const) fun x hx ↦
          closedBall_subset_ball hr' (hshift_cl x hx)).sub
          (hu.mono (closedBall_subset_ball h1R)))).pow 2
    exact (hcont_cl.integrableOn_compact (isCompact_closedBall x₀ r₁)).mono_set
      ball_subset_closedBall
  have hmem : MemLp D 2 (volume.restrict (ball x₀ r₁)) := by
    refine (memLp_two_iff_integrable_sq hD_meas).mpr hD_sq_int
  refine ⟨hmem, Real.le_sqrt_of_sq_le ?_⟩
  have hnorm_sq : ‖hmem.toLp D‖ ^ 2 = ∫ x in ball x₀ r₁, (D x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [hnorm_sq]
  have _ := hC
  exact hbound

/-- Weak `L²` convergence of uniformly `L²`-bounded directional difference quotients against any
`ψ ∈ L²(ball x₀ r₁)`. -/
private lemma tendsto_integral_diffQuot_mul
    {x₀ e : EuclideanSpace ℝ (Fin (n + 1))} (he : ‖e‖ = 1)
    {R r₁ h₀ C : ℝ} (h1R : r₁ < R) (hh₀ : 0 < h₀) (hC : 0 ≤ C)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hu : ContinuousOn u (ball x₀ R))
    {g : Lp ℝ 2 (volume.restrict (ball x₀ r₁))}
    (hg : HasWeakLineDerivOn volume ⟨ball x₀ r₁, isOpen_ball⟩ u g e)
    (hbound : ∀ h : ℝ, h ≠ 0 → |h| < h₀ →
      ∫ x in ball x₀ r₁, (h⁻¹ * (u (x + h • e) - u x)) ^ 2 ≤ C)
    {ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hψ : MemLp ψ 2 (volume.restrict (ball x₀ r₁))) :
    Tendsto (fun h : ℝ ↦ ∫ x in ball x₀ r₁, (h⁻¹ * (u (x + h • e) - u x)) * ψ x) (𝓝[≠] 0)
      (𝓝 (∫ x in ball x₀ r₁, g x * ψ x)) := by
  let Ω₁ : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ r₁, isOpen_ball⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := √C + ‖g‖ + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  obtain ⟨φ, hφ⟩ := exists_testFunction_L2_close (Ω₁ := Ω₁) (hψ.toLp ψ) (ε := ε / (2 * M))
    (by positivity)
  have hu_loc : LocallyIntegrableOn u Ω₁ volume :=
    (hu.mono (ball_subset_ball h1R.le)).locallyIntegrableOn measurableSet_ball
  have hlim_φ : Tendsto (fun h : ℝ ↦ ∫ x, h⁻¹ * (u (x + h • e) - u x) * (φ : _ → ℝ) x)
      (𝓝[≠] 0) (𝓝 (∫ x in ball x₀ r₁, g x * (φ : _ → ℝ) x)) := by
    have h1 := integral_inv_mul_sub_mul_tendsto_neg_integral_lineDeriv_mul (μ := volume) hu_loc φ e
    have heq : -∫ x, lineDeriv ℝ (φ : _ → ℝ) x e * u x =
        ∫ x in ball x₀ r₁, g x * (φ : _ → ℝ) x := by
      have hweak := hg.integral_lineDeriv_smul_eq_neg_integral_smul φ
      simp only [smul_eq_mul] at hweak
      rw [hweak, neg_neg]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (φ.tsupport_subset hm)), zero_mul]]
      exact setIntegral_congr_fun measurableSet_ball fun x _ ↦ mul_comm _ _
    rwa [heq] at h1
  have hφ_ev : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      |(∫ x in ball x₀ r₁, (h⁻¹ * (u (x + h • e) - u x)) * (φ : _ → ℝ) x) -
        ∫ x in ball x₀ r₁, g x * (φ : _ → ℝ) x| < ε / 2 := by
    have h2 := Metric.tendsto_nhds.mp hlim_φ (ε / 2) (half_pos hε)
    filter_upwards [h2] with h hh
    rw [Real.dist_eq] at hh
    have hset : ∫ x in ball x₀ r₁, (h⁻¹ * (u (x + h • e) - u x)) * (φ : _ → ℝ) x =
        ∫ x, h⁻¹ * (u (x + h • e) - u x) * (φ : _ → ℝ) x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (φ.tsupport_subset hm)), mul_zero]
    rwa [hset]
  have hsmall : ∀ᶠ h in 𝓝[≠] (0 : ℝ), h ≠ 0 ∧ |h| < min h₀ (R - r₁) := by
    have hpos : 0 < min h₀ (R - r₁) := lt_min hh₀ (sub_pos.mpr h1R)
    have hball : Metric.ball (0 : ℝ) (min h₀ (R - r₁)) ∈ 𝓝 (0 : ℝ) := ball_mem_nhds 0 hpos
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hball] with h hne hmem
    rw [mem_ball, Real.dist_eq, sub_zero] at hmem
    exact ⟨hne, hmem⟩
  filter_upwards [hφ_ev, hsmall] with h hφ_h ⟨hh_ne, hh_lt⟩
  obtain ⟨hD_mem, hD_norm⟩ := memLp_diffQuot_of_integral_sq_le he h1R
    (hh_lt.trans_le (min_le_right _ _)) hC hu (hbound h hh_ne (hh_lt.trans_le (min_le_left _ _)))
  let D_lp : Lp ℝ 2 (volume.restrict (ball x₀ r₁)) := hD_mem.toLp _
  let φ_lp : Lp ℝ 2 (volume.restrict (ball x₀ r₁)) := W1p.value (W1p.ofTestFunctionₗ volume Ω₁ 2 φ)
  have hφ_ae : (φ_lp : _ → ℝ) =ᵐ[volume.restrict (ball x₀ r₁)] (φ : _ → ℝ) :=
    W1p.value_ofTestFunctionₗ_ae φ
  have hdiff_eq : (∫ x in ball x₀ r₁, (h⁻¹ * (u (x + h • e) - u x)) * ψ x) -
      (∫ x in ball x₀ r₁, g x * ψ x) =
      ⟪D_lp - g, hψ.toLp ψ - φ_lp⟫_ℝ +
        ((∫ x in ball x₀ r₁, (h⁻¹ * (u (x + h • e) - u x)) * (φ : _ → ℝ) x) -
          (∫ x in ball x₀ r₁, g x * (φ : _ → ℝ) x)) := by
    have hinner : ⟪D_lp - g, hψ.toLp ψ - φ_lp⟫_ℝ =
        ∫ x in ball x₀ r₁, ((h⁻¹ * (u (x + h • e) - u x)) - g x) * (ψ x - (φ : _ → ℝ) x) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub D_lp g, Lp.coeFn_sub (hψ.toLp ψ) φ_lp,
        hD_mem.coeFn_toLp, hψ.coeFn_toLp, hφ_ae] with x h1 h2 h3 h4 h5
      rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4, h5, RCLike.inner_apply, conj_trivial,
        mul_comm]
    have hint1 : IntegrableOn (fun x ↦ (h⁻¹ * (u (x + h • e) - u x)) * ψ x) (ball x₀ r₁) volume :=
      hD_mem.integrable_mul hψ
    have hint2 : IntegrableOn (fun x ↦ g x * ψ x) (ball x₀ r₁) volume :=
      (Lp.memLp g).integrable_mul hψ
    have hφ_lp_mem : MemLp (φ : _ → ℝ) 2 (volume.restrict (ball x₀ r₁)) :=
      (φ.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport).restrict _
    have hint3 : IntegrableOn (fun x ↦ (h⁻¹ * (u (x + h • e) - u x)) * (φ : _ → ℝ) x)
        (ball x₀ r₁) volume := hD_mem.integrable_mul hφ_lp_mem
    have hint4 : IntegrableOn (fun x ↦ g x * (φ : _ → ℝ) x) (ball x₀ r₁) volume :=
      (Lp.memLp g).integrable_mul hφ_lp_mem
    have hint34 : IntegrableOn (fun x ↦ (h⁻¹ * (u (x + h • e) - u x)) * (φ : _ → ℝ) x -
        g x * (φ : _ → ℝ) x) (ball x₀ r₁) volume := Integrable.sub hint3 hint4
    have hint12 : IntegrableOn (fun x ↦ (h⁻¹ * (u (x + h • e) - u x)) * ψ x -
        g x * ψ x) (ball x₀ r₁) volume := Integrable.sub hint1 hint2
    have hint_diff : IntegrableOn (fun x ↦ ((h⁻¹ * (u (x + h • e) - u x)) - g x) *
        (ψ x - (φ : _ → ℝ) x)) (ball x₀ r₁) volume :=
      (Integrable.sub hint12 hint34).congr (Eventually.of_forall fun x ↦ by
        dsimp only [Pi.sub_apply]; ring)
    rw [hinner, ← integral_sub hint1 hint2, ← integral_sub hint3 hint4,
      ← integral_add hint_diff hint34]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  rw [Real.dist_eq, hdiff_eq]
  have hcs : |⟪D_lp - g, hψ.toLp ψ - φ_lp⟫_ℝ| < ε / 2 := by
    calc |⟪D_lp - g, hψ.toLp ψ - φ_lp⟫_ℝ|
        ≤ ‖D_lp - g‖ * ‖hψ.toLp ψ - φ_lp‖ := abs_real_inner_le_norm _ _
      _ ≤ M * ‖hψ.toLp ψ - φ_lp‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have htri : ‖D_lp - g‖ ≤ ‖D_lp‖ + ‖g‖ := norm_sub_le _ _
          dsimp only [M]; linarith
      _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hφ hM
      _ = ε / 2 := by field_simp [hM.ne']
  calc |⟪D_lp - g, hψ.toLp ψ - φ_lp⟫_ℝ +
          ((∫ x in ball x₀ r₁, (h⁻¹ * (u (x + h • e) - u x)) * (φ : _ → ℝ) x) -
            (∫ x in ball x₀ r₁, g x * (φ : _ → ℝ) x))|
      ≤ |⟪D_lp - g, hψ.toLp ψ - φ_lp⟫_ℝ| +
          |(∫ x in ball x₀ r₁, (h⁻¹ * (u (x + h • e) - u x)) * (φ : _ → ℝ) x) -
            (∫ x in ball x₀ r₁, g x * (φ : _ → ℝ) x)| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hcs hφ_h
    _ = ε := add_halves ε

end WeakConvergence

/-! ### 2. Passage to the Limit for the Four Variational Terms -/

section LimitTerms

private lemma aestronglyMeasurable_metricPLaplaceDeriv {p : ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {G : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))}
    {v w : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hG : AEStronglyMeasurable G ν) (hv : AEStronglyMeasurable v ν)
    (hw : AEStronglyMeasurable w ν) :
    AEStronglyMeasurable (fun x ↦ metricPLaplaceDeriv p (G x) (v x) (w x)) ν := by
  have hGv : AEStronglyMeasurable (fun x ↦ G x (v x)) ν :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hG.prodMk hv)
  have hGw : AEStronglyMeasurable (fun x ↦ G x (w x)) ν :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hG.prodMk hw)
  have hq : AEStronglyMeasurable (fun x ↦ ⟪G x (v x), v x⟫_ℝ) ν := hGv.inner hv
  have hq2 : AEStronglyMeasurable (fun x ↦ ⟪G x (v x), v x⟫_ℝ ^ ((p - 2) / 2)) ν :=
    (hq.aemeasurable.pow_const ((p - 2) / 2)).aestronglyMeasurable
  have hq4 : AEStronglyMeasurable (fun x ↦ ⟪G x (v x), v x⟫_ℝ ^ ((p - 4) / 2)) ν :=
    (hq.aemeasurable.pow_const ((p - 4) / 2)).aestronglyMeasurable
  have h1 : AEStronglyMeasurable
      (fun x ↦ ⟪G x (v x), v x⟫_ℝ ^ ((p - 2) / 2) • G x (w x) +
        ((p - 2) * ⟪G x (v x), v x⟫_ℝ ^ ((p - 4) / 2) * ⟪G x (v x), w x⟫_ℝ) • G x (v x)) ν :=
    (hq2.smul hGw).add (((hq4.const_mul (p - 2)).mul (hGv.inner hw)).smul hGv)
  exact h1.congr (Eventually.of_forall fun x ↦ (metricPLaplaceDeriv_apply _ _ _ _).symm)

private lemma testFunction_gradient_props {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (φ : 𝓓(Ω, ℝ)) :
    Continuous (∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)) ∧
      ∃ M_φ : ℝ, 0 ≤ M_φ ∧ ∀ x, ‖∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x‖ ≤ M_φ := by
  have hcont : Continuous (∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (φ.contDiff.continuous_fderiv (by simp))
  have hcpt : HasCompactSupport (∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)) :=
    HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun x hx ↦
      by_contra fun hn ↦ Function.mem_support.mp hx (gradient_of_notMem_tsupport hn)
  obtain ⟨M_φ, hM_φ⟩ := hcont.bounded_above_of_compact_support hcpt
  exact ⟨hcont, M_φ, (norm_nonneg _).trans (hM_φ 0), hM_φ⟩

private lemma add_smul_mem_ball_of_mem_closedBall
    {x₀ e x : EuclideanSpace ℝ (Fin (n + 1))} {r₁ R h : ℝ}
    (he : ‖e‖ = 1) (hx : x ∈ closedBall x₀ r₁) (hh : |h| < R - r₁) :
    x + h • e ∈ ball x₀ R := by
  rw [mem_closedBall, dist_eq_norm] at hx
  rw [mem_ball, dist_eq_norm]
  calc ‖x + h • e - x₀‖ = ‖(x - x₀) + h • e‖ := by abel_nf
    _ ≤ ‖x - x₀‖ + ‖h • e‖ := norm_add_le _ _
    _ = ‖x - x₀‖ + |h| := by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
    _ < r₁ + (R - r₁) := add_lt_add_of_le_of_lt hx hh
    _ = R := by ring

private lemma tendsto_diffQuot_flux_frozen
    {p : ℝ} {x₀ e : EuclideanSpace ℝ (Fin (n + 1))} (he : ‖e‖ = 1)
    {R r₁ h₀ C m_ρ M_ρ m_G M_G c₀ M_v : ℝ}
    (h1R : r₁ < R) (hh₀ : 0 < h₀) (hC : 0 ≤ C)
    (hmρ : 0 < m_ρ) (hMρ : m_ρ ≤ M_ρ) (hmG : 0 < m_G) (hMG : m_G ≤ M_G)
    (hc₀ : 0 < c₀) (hcM : c₀ ≤ M_v)
    {ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))}
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hρm : AEStronglyMeasurable ρ (volume.restrict (ball x₀ R)))
    (hGm : AEStronglyMeasurable G (volume.restrict (ball x₀ R)))
    (hρb : ∀ x ∈ ball x₀ R, m_ρ ≤ ρ x ∧ ρ x ≤ M_ρ)
    (hGs : ∀ x ∈ ball x₀ R, (G x).toLinearMap.IsSymmetric)
    (hGe : ∀ x ∈ ball x₀ R, ∀ ξ, m_G * ‖ξ‖ ^ 2 ≤ ⟪G x ξ, ξ⟫_ℝ ∧ ⟪G x ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2)
    (hv_cd : ContDiffOn ℝ 1 v (ball x₀ R))
    (hgv_b : ∀ x ∈ ball x₀ R, c₀ ≤ ‖∇ v x‖ ∧ ‖∇ v x‖ ≤ M_v)
    (hdiff : ∀ h : ℝ, h ≠ 0 → |h| < h₀ →
      ∫ x in ball x₀ r₁, ‖h⁻¹ • (∇ v (x + h • e) - ∇ v x)‖ ^ 2 ≤ C)
    {W_e : W1p volume ⟨ball x₀ r₁, isOpen_ball⟩ 2}
    (hW_d : ∀ j : Fin (n + 1),
      HasWeakLineDerivOn volume ⟨ball x₀ r₁, isOpen_ball⟩
        (fun x ↦ ⟪∇ v x, EuclideanSpace.single j 1⟫_ℝ)
        (fun x ↦ ⟪W1p.gradient W_e x, EuclideanSpace.single j 1⟫_ℝ) e)
    (φ : 𝓓(⟨ball x₀ r₁, isOpen_ball⟩, ℝ)) :
    let Ω₁ : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ r₁, isOpen_ball⟩
    Tendsto (fun h : ℝ ↦ ∫ x in ball x₀ r₁,
        ⟪ρ x • metricPLaplaceDeriv p (G x) (∇ v x) (h⁻¹ • (∇ v (x + h • e) - ∇ v x)),
          ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ)
      (𝓝[≠] 0)
      (𝓝 (energyFormH1 (fun x ↦ metricPLaplaceMatrix p (ρ x) (G x) (∇ v x)) 0 0 W_e
        (W1p.ofTestFunctionₗ volume Ω₁ 2 φ))) := by
  intro Ω₁
  have hgv_cont : ContinuousOn (∇ v) (ball x₀ R) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
      (hv_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  let _ : IsFiniteMeasure (volume.restrict (ball x₀ r₁)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  obtain ⟨hφ_grad_cont, M_φ, -, hM_φ⟩ := testFunction_gradient_props φ
  let a := m_G * c₀ ^ 2
  let b := M_G * M_v ^ 2
  have ha : 0 < a := mul_pos hmG (sq_pos_of_pos hc₀)
  have hab : a ≤ b :=
    mul_le_mul hMG (pow_le_pow_left₀ hc₀.le hcM 2) (sq_nonneg _) (hmG.le.trans hMG)
  let Lam₀ := M_ρ * ((1 + |p - 2|) * max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_G)
  have hsub : ball x₀ r₁ ⊆ ball x₀ R := ball_subset_ball h1R.le
  let ψ : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun j x ↦
    ρ x * ⟪metricPLaplaceDeriv p (G x) (∇ v x) (EuclideanSpace.single j 1),
      ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ
  have hψ_lp : ∀ j : Fin (n + 1), MemLp (ψ j) 2 (volume.restrict (ball x₀ r₁)) := fun j ↦ by
    have hmeas_G : AEStronglyMeasurable G (volume.restrict (ball x₀ r₁)) :=
      hGm.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hmeas_ρ : AEStronglyMeasurable ρ (volume.restrict (ball x₀ r₁)) :=
      hρm.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hmeas_gv : AEStronglyMeasurable (∇ v) (volume.restrict (ball x₀ r₁)) :=
      (hgv_cont.mono hsub).aestronglyMeasurable measurableSet_ball
    have hmeas_D : AEStronglyMeasurable
        (fun x ↦ metricPLaplaceDeriv p (G x) (∇ v x) (EuclideanSpace.single j 1))
        (volume.restrict (ball x₀ r₁)) :=
      aestronglyMeasurable_metricPLaplaceDeriv hmeas_G hmeas_gv aestronglyMeasurable_const
    refine MemLp.of_bound (hmeas_ρ.mul (hmeas_D.inner hφ_grad_cont.aestronglyMeasurable))
      (Lam₀ * M_φ) ((ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun x hx ↦ ?_))
    have hxR : x ∈ ball x₀ R := hsub hx
    have hgv_ne : ∇ v x ≠ 0 := fun h0 ↦ by
      have := (hgv_b x hxR).1; rw [h0, norm_zero] at this; linarith
    have hq_lo : a ≤ ⟪G x (∇ v x), ∇ v x⟫_ℝ :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₀.le (hgv_b x hxR).1 2) hmG.le).trans
        (hGe x hxR _).1
    have hq_hi : ⟪G x (∇ v x), ∇ v x⟫_ℝ ≤ b :=
      (hGe x hxR _).2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hgv_b x hxR).2 2) (hmG.le.trans hMG))
    have hr2 := (rpow_bounds_on_Icc ha hab ((p - 2) / 2) hq_lo hq_hi).2
    have h1 := abs_inner_metricPLaplaceDeriv_le (p := p) hmG (hGs x hxR)
      (fun ξ ↦ (hGe x hxR ξ).1) (fun ξ ↦ (hGe x hxR ξ).2) hgv_ne
      (EuclideanSpace.single j 1) (∇ (φ : _ → ℝ) x)
    have hej : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
    rw [hej, mul_one] at h1
    have hφ_le : ‖∇ (φ : _ → ℝ) x‖ ≤ M_φ := hM_φ x
    have hMφ0 : 0 ≤ M_φ := (norm_nonneg _).trans hφ_le
    rw [Real.norm_eq_abs]
    dsimp only [ψ]
    rw [abs_mul, abs_of_pos (hmρ.trans_le (hρb x hxR).1)]
    have hMG0 : 0 ≤ M_G := hmG.le.trans hMG
    have hMρ0 : 0 ≤ M_ρ := hmρ.le.trans hMρ
    have hR2 : 0 ≤ max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) :=
      le_trans (Real.rpow_pos_of_pos ha _).le (le_max_left _ _)
    calc ρ x * |⟪metricPLaplaceDeriv p (G x) (∇ v x) (EuclideanSpace.single j 1),
            ∇ (φ : _ → ℝ) x⟫_ℝ|
        ≤ M_ρ * ((1 + |p - 2|) * ⟪G x (∇ v x), ∇ v x⟫_ℝ ^ ((p - 2) / 2) * M_G *
            ‖∇ (φ : _ → ℝ) x‖) := mul_le_mul (hρb x hxR).2 h1 (abs_nonneg _) hMρ0
      _ ≤ M_ρ * ((1 + |p - 2|) * max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_G * M_φ) := by
          gcongr
      _ = Lam₀ * M_φ := by dsimp only [Lam₀]; ring
  have hcomp_lim : ∀ j : Fin (n + 1),
      Tendsto (fun h : ℝ ↦ ∫ x in ball x₀ r₁,
          (h⁻¹ * (⟪∇ v (x + h • e), EuclideanSpace.single j 1⟫_ℝ -
            ⟪∇ v x, EuclideanSpace.single j 1⟫_ℝ)) * ψ j x)
        (𝓝[≠] 0)
        (𝓝 (∫ x in ball x₀ r₁, ⟪W1p.gradient W_e x, EuclideanSpace.single j 1⟫_ℝ * ψ j x)) := by
    intro j
    have gj_mem : MemLp (fun x ↦ ⟪W1p.gradient W_e x, EuclideanSpace.single j 1⟫_ℝ) 2
        (volume.restrict (ball x₀ r₁)) := by
      have h1 : MemLp (fun x ↦ innerSL ℝ (EuclideanSpace.single j (1 : ℝ)) (W1p.gradient W_e x)) 2
          (volume.restrict (ball x₀ r₁)) :=
        (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).comp_memLp' (Lp.memLp (W1p.gradient W_e))
      exact h1.ae_eq (Eventually.of_forall fun x ↦ by
        rw [innerSL_apply_apply, real_inner_comm])
    let gj : Lp ℝ 2 (volume.restrict (ball x₀ r₁)) := gj_mem.toLp _
    have hgj_weak : HasWeakLineDerivOn volume Ω₁
        (fun x ↦ ⟪∇ v x, EuclideanSpace.single j 1⟫_ℝ) gj e :=
      (hW_d j).congr_ae_deriv gj_mem.coeFn_toLp.symm
    let h₁ := min h₀ (R - r₁)
    have hh₁ : 0 < h₁ := lt_min hh₀ (sub_pos.mpr h1R)
    have hbound_j : ∀ h : ℝ, h ≠ 0 → |h| < h₁ →
        ∫ x in ball x₀ r₁, (h⁻¹ * (⟪∇ v (x + h • e), EuclideanSpace.single j 1⟫_ℝ -
          ⟪∇ v x, EuclideanSpace.single j 1⟫_ℝ)) ^ 2 ≤ C := fun h hh hh1 ↦ by
      have hh0 : |h| < h₀ := hh1.trans_le (min_le_left _ _)
      have hhR : |h| < R - r₁ := hh1.trans_le (min_le_right _ _)
      have hshift : ∀ x ∈ closedBall x₀ r₁, x + h • e ∈ ball x₀ R := fun x hx ↦
        add_smul_mem_ball_of_mem_closedBall he hx hhR
      have hpt : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
          (h⁻¹ * (⟪∇ v (x + h • e), EuclideanSpace.single j 1⟫_ℝ -
            ⟪∇ v x, EuclideanSpace.single j 1⟫_ℝ)) ^ 2 ≤
            ‖h⁻¹ • (∇ v (x + h • e) - ∇ v x)‖ ^ 2 := fun x ↦ by
        have heq : h⁻¹ * (⟪∇ v (x + h • e), EuclideanSpace.single j 1⟫_ℝ -
            ⟪∇ v x, EuclideanSpace.single j 1⟫_ℝ) =
            ⟪h⁻¹ • (∇ v (x + h • e) - ∇ v x), EuclideanSpace.single j 1⟫_ℝ := by
          rw [inner_smul_left, conj_trivial, inner_sub_left]
        rw [heq, ← sq_abs]
        have hcs : |⟪h⁻¹ • (∇ v (x + h • e) - ∇ v x), EuclideanSpace.single j 1⟫_ℝ| ≤
            ‖h⁻¹ • (∇ v (x + h • e) - ∇ v x)‖ := by
          simpa using abs_real_inner_le_norm (h⁻¹ • (∇ v (x + h • e) - ∇ v x))
            (EuclideanSpace.single j 1)
        exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
      have h_int_rhs : IntegrableOn (fun x ↦ ‖h⁻¹ • (∇ v (x + h • e) - ∇ v x)‖ ^ 2)
          (ball x₀ r₁) volume := by
        have hcont : ContinuousOn (fun x ↦ ‖h⁻¹ • (∇ v (x + h • e) - ∇ v x)‖ ^ 2)
            (closedBall x₀ r₁) :=
          ((((hgv_cont.comp (continuousOn_id.add continuousOn_const)
            hshift).sub (hgv_cont.mono (closedBall_subset_ball h1R))).const_smul h⁻¹).norm).pow 2
        exact (hcont.integrableOn_compact (isCompact_closedBall x₀ r₁)).mono_set
          ball_subset_closedBall
      have h_int_lhs : IntegrableOn (fun x ↦ (h⁻¹ * (⟪∇ v (x + h • e),
          EuclideanSpace.single j 1⟫_ℝ - ⟪∇ v x, EuclideanSpace.single j 1⟫_ℝ)) ^ 2)
          (ball x₀ r₁) volume := by
        have hcont : ContinuousOn (fun x ↦ (h⁻¹ * (⟪∇ v (x + h • e),
            EuclideanSpace.single j 1⟫_ℝ - ⟪∇ v x, EuclideanSpace.single j 1⟫_ℝ)) ^ 2)
            (closedBall x₀ r₁) :=
          ((((hgv_cont.comp (continuousOn_id.add continuousOn_const)
            hshift).inner continuousOn_const).sub
            ((hgv_cont.mono (closedBall_subset_ball h1R)).inner continuousOn_const)).const_mul
              h⁻¹).pow 2
        exact (hcont.integrableOn_compact (isCompact_closedBall x₀ r₁)).mono_set
          ball_subset_closedBall
      exact (integral_mono h_int_lhs h_int_rhs hpt).trans (hdiff h hh hh0)
    have hlim := tendsto_integral_diffQuot_mul he h1R hh₁ hC
      (hgv_cont.inner continuousOn_const) hgj_weak hbound_j (hψ_lp j)
    have heq_lim : ∫ x in ball x₀ r₁, gj x * ψ j x =
        ∫ x in ball x₀ r₁, ⟪W1p.gradient W_e x, EuclideanSpace.single j 1⟫_ℝ * ψ j x := by
      refine integral_congr_ae ?_
      filter_upwards [gj_mem.coeFn_toLp] with x hx
      rw [hx]
    rwa [heq_lim] at hlim
  have hsum_lim : Tendsto (fun h : ℝ ↦ ∑ j : Fin (n + 1),
      ∫ x in ball x₀ r₁, (h⁻¹ * (⟪∇ v (x + h • e), EuclideanSpace.single j 1⟫_ℝ -
        ⟪∇ v x, EuclideanSpace.single j 1⟫_ℝ)) * ψ j x) (𝓝[≠] 0)
      (𝓝 (∑ j : Fin (n + 1),
        ∫ x in ball x₀ r₁, ⟪W1p.gradient W_e x, EuclideanSpace.single j 1⟫_ℝ * ψ j x)) := by
    have hfin : ∀ s : Finset (Fin (n + 1)), Tendsto (fun h : ℝ ↦ ∑ j ∈ s,
        ∫ x in ball x₀ r₁, (h⁻¹ * (⟪∇ v (x + h • e), EuclideanSpace.single j 1⟫_ℝ -
          ⟪∇ v x, EuclideanSpace.single j 1⟫_ℝ)) * ψ j x) (𝓝[≠] 0)
        (𝓝 (∑ j ∈ s,
          ∫ x in ball x₀ r₁, ⟪W1p.gradient W_e x, EuclideanSpace.single j 1⟫_ℝ * ψ j x)) := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · simp
      · intro a s ha ih
        simp only [Finset.sum_insert ha]
        exact (hcomp_lim a).add ih
    exact hfin Finset.univ
  have hlim_eq : ∑ j : Fin (n + 1),
      ∫ x in ball x₀ r₁, ⟪W1p.gradient W_e x, EuclideanSpace.single j 1⟫_ℝ * ψ j x =
      energyFormH1 (fun x ↦ metricPLaplaceMatrix p (ρ x) (G x) (∇ v x)) 0 0 W_e
        (W1p.ofTestFunctionₗ volume Ω₁ 2 φ) := by
    rw [energyFormH1_zero_zero_eq_setIntegral, ← integral_finsetSum _ fun j _ ↦ ?_]
    · refine integral_congr_ae ?_
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω₁) 2 φ] with x hx
      rw [W1p.gradient_ofTestFunctionₗ, hx, matrixBilinearForm_metricPLaplaceMatrix]
      have hrepr : W1p.gradient W_e x =
          ∑ j : Fin (n + 1), ⟪W1p.gradient W_e x, EuclideanSpace.single j 1⟫_ℝ •
            EuclideanSpace.single j (1 : ℝ) := by
        simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right] using
          ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).sum_repr (W1p.gradient W_e x)).symm
      conv_rhs => rw [hrepr]
      simp only [map_sum, map_smul, Finset.smul_sum, sum_inner, inner_smul_left, conj_trivial, ψ]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    · have hgj : MemLp (fun x ↦ ⟪W1p.gradient W_e x, EuclideanSpace.single j 1⟫_ℝ) 2
          (volume.restrict (ball x₀ r₁)) :=
        ((innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).comp_memLp'
          (Lp.memLp (W1p.gradient W_e))).ae_eq (Eventually.of_forall fun x ↦ by
            dsimp only [Function.comp_apply]
            rw [innerSL_apply_apply, real_inner_comm])
      exact hgj.integrable_mul (hψ_lp j)
  rw [hlim_eq] at hsum_lim
  refine hsum_lim.congr' ?_
  have hpos : 0 < min h₀ (R - r₁) := lt_min hh₀ (sub_pos.mpr h1R)
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (ball_mem_nhds (0 : ℝ) hpos)] with h _ hmem
  rw [mem_ball, Real.dist_eq, sub_zero] at hmem
  have hhR : |h| < R - r₁ := hmem.trans_le (min_le_right _ _)
  have hshift : ∀ x ∈ closedBall x₀ r₁, x + h • e ∈ ball x₀ R := fun x hx ↦
    add_smul_mem_ball_of_mem_closedBall he hx hhR
  rw [← integral_finsetSum _ fun j _ ↦ ?_]
  · refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
    have hbase : ∀ w : EuclideanSpace ℝ (Fin (n + 1)),
        w = ∑ j : Fin (n + 1), ⟪w, EuclideanSpace.single j 1⟫_ℝ •
          EuclideanSpace.single j (1 : ℝ) := fun w ↦ by
      simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right] using
        ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).sum_repr w).symm
    have hrepr : h⁻¹ • (∇ v (x + h • e) - ∇ v x) =
        ∑ j : Fin (n + 1),
          (h⁻¹ * (⟪∇ v (x + h • e), EuclideanSpace.single j 1⟫_ℝ -
            ⟪∇ v x, EuclideanSpace.single j 1⟫_ℝ)) • EuclideanSpace.single j (1 : ℝ) := by
      conv_lhs => rw [hbase (h⁻¹ • (∇ v (x + h • e) - ∇ v x))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_left, inner_sub_left, conj_trivial]
    conv_rhs => rw [hrepr]
    simp only [map_sum, map_smul, Finset.smul_sum, sum_inner, inner_smul_left, conj_trivial, ψ]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  · have hd_lp : MemLp (fun x ↦ h⁻¹ * (⟪∇ v (x + h • e), EuclideanSpace.single j 1⟫_ℝ -
        ⟪∇ v x, EuclideanSpace.single j 1⟫_ℝ)) 2 (volume.restrict (ball x₀ r₁)) := by
      have hcont : ContinuousOn (fun x ↦ h⁻¹ * (⟪∇ v (x + h • e), EuclideanSpace.single j 1⟫_ℝ -
          ⟪∇ v x, EuclideanSpace.single j 1⟫_ℝ)) (closedBall x₀ r₁) :=
        continuousOn_const.mul (((hgv_cont.comp (continuousOn_id.add continuousOn_const)
          hshift).inner continuousOn_const).sub
          ((hgv_cont.mono (closedBall_subset_ball h1R)).inner continuousOn_const))
      obtain ⟨K, hK⟩ := (isCompact_closedBall x₀ r₁).exists_bound_of_continuousOn hcont
      exact MemLp.of_bound ((hcont.mono ball_subset_closedBall).aestronglyMeasurable
        measurableSet_ball) K ((ae_restrict_iff' measurableSet_ball).mpr
        (Eventually.of_forall fun x hx ↦ hK x (ball_subset_closedBall hx)))
    exact hd_lp.integrable_mul (hψ_lp j)

private lemma pointwise_principal_sub_bound {p m_ρ M_ρ L_ρ m_G M_G L_G c₀ M_v C_L h : ℝ}
    (hmG : 0 < m_G) (hc₀ : 0 < c₀) (hC_L : 0 ≤ C_L)
    (hLip : ∀ {ρ₁ ρ₂ : ℝ} {T₁ T₂ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1))} {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin (n + 1))},
      m_ρ ≤ ρ₁ → ρ₁ ≤ M_ρ → m_ρ ≤ ρ₂ → ρ₂ ≤ M_ρ →
      T₁.toLinearMap.IsSymmetric → T₂.toLinearMap.IsSymmetric →
      (∀ w, m_G * ‖w‖ ^ 2 ≤ ⟪T₁ w, w⟫_ℝ ∧ ⟪T₁ w, w⟫_ℝ ≤ M_G * ‖w‖ ^ 2) →
      (∀ w, m_G * ‖w‖ ^ 2 ≤ ⟪T₂ w, w⟫_ℝ ∧ ⟪T₂ w, w⟫_ℝ ≤ M_G * ‖w‖ ^ 2) →
      c₀ / 2 ≤ ‖ξ₁‖ → ‖ξ₁‖ ≤ M_v → c₀ / 2 ≤ ‖ξ₂‖ → ‖ξ₂‖ ≤ M_v →
      ‖ρ₁ • metricPLaplaceDeriv p T₁ ξ₁ - ρ₂ • metricPLaplaceDeriv p T₂ ξ₂‖ ≤
        C_L * (|ρ₁ - ρ₂| + ‖T₁ - T₂‖ + ‖ξ₁ - ξ₂‖))
    {ρ₁ ρ₂ : ℝ} {T₁ T₂ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin (n + 1))}
    (hρ₁ : m_ρ ≤ ρ₁ ∧ ρ₁ ≤ M_ρ) (hρ₂ : m_ρ ≤ ρ₂ ∧ ρ₂ ≤ M_ρ)
    (hρd : |ρ₂ - ρ₁| ≤ L_ρ * |h|)
    (hS₁ : T₁.toLinearMap.IsSymmetric) (hS₂ : T₂.toLinearMap.IsSymmetric)
    (hT₁ : ∀ w, m_G * ‖w‖ ^ 2 ≤ ⟪T₁ w, w⟫_ℝ ∧ ⟪T₁ w, w⟫_ℝ ≤ M_G * ‖w‖ ^ 2)
    (hT₂ : ∀ w, m_G * ‖w‖ ^ 2 ≤ ⟪T₂ w, w⟫_ℝ ∧ ⟪T₂ w, w⟫_ℝ ≤ M_G * ‖w‖ ^ 2)
    (hTd : ‖T₂ - T₁‖ ≤ L_G * |h|)
    (hξ₁ : c₀ ≤ ‖ξ₁‖ ∧ ‖ξ₁‖ ≤ M_v) (hξ₂ : c₀ ≤ ‖ξ₂‖ ∧ ‖ξ₂‖ ≤ M_v)
    (hξd : ‖ξ₂ - ξ₁‖ < c₀ / 2) :
    ‖ρ₂ • h⁻¹ • (metricPLaplaceVec p T₂ ξ₂ - metricPLaplaceVec p T₂ ξ₁) -
        ρ₁ • metricPLaplaceDeriv p T₁ ξ₁ (h⁻¹ • (ξ₂ - ξ₁))‖ ≤
      C_L * (L_ρ * |h| + L_G * |h| + ‖ξ₂ - ξ₁‖) * ‖h⁻¹ • (ξ₂ - ξ₁)‖ := by
  let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun t ↦ (1 - t) • ξ₁ + t • ξ₂
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, c₀ / 2 ≤ ‖γ t‖ ∧ ‖γ t‖ ≤ M_v := fun t ht ↦ by
    have hdiff_t : γ t - ξ₁ = t • (ξ₂ - ξ₁) := by
      dsimp only [γ]; rw [sub_smul, one_smul, smul_sub]; abel
    constructor
    · have h1 : ‖ξ₁‖ ≤ ‖γ t‖ + ‖γ t - ξ₁‖ := by
        simpa [sub_add_cancel, norm_sub_rev] using norm_add_le (γ t) (ξ₁ - γ t)
      have h2 : ‖γ t - ξ₁‖ ≤ ‖ξ₂ - ξ₁‖ := by
        rw [hdiff_t, norm_smul, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      linarith [hξ₁.1]
    · calc ‖γ t‖ ≤ ‖(1 - t) • ξ₁‖ + ‖t • ξ₂‖ := norm_add_le _ _
        _ = (1 - t) * ‖ξ₁‖ + t * ‖ξ₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
              Real.norm_of_nonneg ht.1]
        _ ≤ (1 - t) * M_v + t * M_v :=
            add_le_add (mul_le_mul_of_nonneg_left hξ₁.2 (sub_nonneg.mpr ht.2))
              (mul_le_mul_of_nonneg_left hξ₂.2 ht.1)
        _ = M_v := by ring
  have hseg_ne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0 := fun t ht h0 ↦ by
    have := (hseg t ht).1; rw [h0, norm_zero] at this; linarith
  have hftc := metricPLaplaceVec_sub_eq_integral (p := p) hmG hS₂ (fun w ↦ (hT₂ w).1) hseg_ne
  let D : EuclideanSpace ℝ (Fin (n + 1)) := h⁻¹ • (ξ₂ - ξ₁)
  have hcont_γ : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hcont_q : Continuous (fun t ↦ ⟪T₂ (γ t), γ t⟫_ℝ) :=
    (T₂.continuous.comp hcont_γ).inner hcont_γ
  have hq_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < ⟪T₂ (γ t), γ t⟫_ℝ := fun t ht ↦
    lt_of_lt_of_le (mul_pos hmG (sq_pos_of_pos (half_pos hc₀ |>.trans_le (hseg t ht).1)))
      ((hT₂ (γ t)).1)
  have hcont_d : ContinuousOn (fun t ↦ ρ₂ • metricPLaplaceDeriv p T₂ (γ t) D) (Icc 0 1) := by
    have h1 : ContinuousOn (fun t ↦ ⟪T₂ (γ t), γ t⟫_ℝ ^ ((p - 2) / 2)) (Icc 0 1) := fun t ht ↦
      (ContinuousAt.rpow_const hcont_q.continuousAt
        (Or.inl (hq_pos t ht).ne')).continuousWithinAt
    have h2 : ContinuousOn (fun t ↦ ⟪T₂ (γ t), γ t⟫_ℝ ^ ((p - 4) / 2)) (Icc 0 1) := fun t ht ↦
      (ContinuousAt.rpow_const hcont_q.continuousAt
        (Or.inl (hq_pos t ht).ne')).continuousWithinAt
    have hsum : ContinuousOn
        (fun t ↦ ρ₂ • (⟪T₂ (γ t), γ t⟫_ℝ ^ ((p - 2) / 2) • T₂ D +
          ((p - 2) * ⟪T₂ (γ t), γ t⟫_ℝ ^ ((p - 4) / 2) * ⟪T₂ (γ t), D⟫_ℝ) • T₂ (γ t)))
        (Icc 0 1) :=
      ((h1.smul (continuousOn_const (c := T₂ D))).add
        (((continuousOn_const (c := p - 2)).mul h2 |>.mul
          ((T₂.continuous.comp hcont_γ).inner continuous_const).continuousOn).smul
            (T₂.continuous.comp hcont_γ).continuousOn)).const_smul ρ₂
    exact hsum.congr fun t _ ↦ by rw [metricPLaplaceDeriv_apply]
  have hS1_eq : ρ₂ • h⁻¹ • (metricPLaplaceVec p T₂ ξ₂ - metricPLaplaceVec p T₂ ξ₁) =
      ∫ t in (0 : ℝ)..1, ρ₂ • metricPLaplaceDeriv p T₂ (γ t) D := by
    rw [hftc, ← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [D]; rw [map_smul]
  have hS0_eq : ρ₁ • metricPLaplaceDeriv p T₁ ξ₁ D =
      ∫ _t in (0 : ℝ)..1, ρ₁ • metricPLaplaceDeriv p T₁ ξ₁ D := by
    rw [intervalIntegral.integral_const]; simp
  rw [hS1_eq, hS0_eq, ← intervalIntegral.integral_sub
    (hcont_d.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const]
  calc ‖∫ t in (0 : ℝ)..1, (ρ₂ • metricPLaplaceDeriv p T₂ (γ t) D -
          ρ₁ • metricPLaplaceDeriv p T₁ ξ₁ D)‖
      ≤ ∫ t in (0 : ℝ)..1, ‖ρ₂ • metricPLaplaceDeriv p T₂ (γ t) D -
          ρ₁ • metricPLaplaceDeriv p T₁ ξ₁ D‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _t in (0 : ℝ)..1, C_L * (L_ρ * |h| + L_G * |h| + ‖ξ₂ - ξ₁‖) * ‖D‖ := by
        refine intervalIntegral.integral_mono_on zero_le_one
          ((hcont_d.sub continuousOn_const).norm.intervalIntegrable_of_Icc zero_le_one)
          intervalIntegrable_const fun t ht ↦ ?_
        have hdiff_op : ρ₂ • metricPLaplaceDeriv p T₂ (γ t) D -
            ρ₁ • metricPLaplaceDeriv p T₁ ξ₁ D =
            (ρ₂ • metricPLaplaceDeriv p T₂ (γ t) - ρ₁ • metricPLaplaceDeriv p T₁ ξ₁) D := by
          simp
        rw [hdiff_op]
        have hγ_sub : ‖γ t - ξ₁‖ ≤ ‖ξ₂ - ξ₁‖ := by
          have hdt : γ t - ξ₁ = t • (ξ₂ - ξ₁) := by
            dsimp only [γ]; rw [sub_smul, one_smul, smul_sub]; abel
          rw [hdt, norm_smul, Real.norm_of_nonneg ht.1]
          exact mul_le_of_le_one_left (norm_nonneg _) ht.2
        have hL := hLip hρ₂.1 hρ₂.2 hρ₁.1 hρ₁.2 hS₂ hS₁ hT₂ hT₁
          (hseg t ht).1 (hseg t ht).2 (by linarith [hξ₁.1]) hξ₁.2
        calc ‖(ρ₂ • metricPLaplaceDeriv p T₂ (γ t) - ρ₁ • metricPLaplaceDeriv p T₁ ξ₁) D‖
            ≤ ‖ρ₂ • metricPLaplaceDeriv p T₂ (γ t) - ρ₁ • metricPLaplaceDeriv p T₁ ξ₁‖ * ‖D‖ :=
              ContinuousLinearMap.le_opNorm _ D
          _ ≤ (C_L * (|ρ₂ - ρ₁| + ‖T₂ - T₁‖ + ‖γ t - ξ₁‖)) * ‖D‖ :=
              mul_le_mul_of_nonneg_right hL (norm_nonneg _)
          _ ≤ C_L * (L_ρ * |h| + L_G * |h| + ‖ξ₂ - ξ₁‖) * ‖D‖ := by
              gcongr
    _ = C_L * (L_ρ * |h| + L_G * |h| + ‖ξ₂ - ξ₁‖) * ‖D‖ := by
        rw [intervalIntegral.integral_const]; simp

private lemma tendsto_diffQuot_flux_principal
    {p : ℝ} {x₀ e : EuclideanSpace ℝ (Fin (n + 1))} (he : ‖e‖ = 1)
    {R r₁ h₀ C m_ρ M_ρ L_ρ m_G M_G L_G c₀ M_v : ℝ}
    (h1R : r₁ < R) (hh₀ : 0 < h₀) (hC : 0 ≤ C)
    (hmρ : 0 < m_ρ) (hMρ : m_ρ ≤ M_ρ) (hLρ : 0 ≤ L_ρ)
    (hmG : 0 < m_G) (hMG : m_G ≤ M_G) (hLG : 0 ≤ L_G)
    (hc₀ : 0 < c₀) (hcM : c₀ ≤ M_v)
    {ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))}
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hρb : ∀ x ∈ ball x₀ R, m_ρ ≤ ρ x ∧ ρ x ≤ M_ρ)
    (hGs : ∀ x ∈ ball x₀ R, (G x).toLinearMap.IsSymmetric)
    (hGe : ∀ x ∈ ball x₀ R, ∀ ξ, m_G * ‖ξ‖ ^ 2 ≤ ⟪G x ξ, ξ⟫_ℝ ∧ ⟪G x ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2)
    (hρl : ∀ x ∈ ball x₀ R, ∀ h : ℝ, x + h • e ∈ ball x₀ R → |ρ (x + h • e) - ρ x| ≤ L_ρ * |h|)
    (hGl : ∀ x ∈ ball x₀ R, ∀ h : ℝ, x + h • e ∈ ball x₀ R → ‖G (x + h • e) - G x‖ ≤ L_G * |h|)
    (hv_cd : ContDiffOn ℝ 1 v (ball x₀ R))
    (hgv_b : ∀ x ∈ ball x₀ R, c₀ ≤ ‖∇ v x‖ ∧ ‖∇ v x‖ ≤ M_v)
    (hdiff : ∀ h : ℝ, h ≠ 0 → |h| < h₀ →
      ∫ x in ball x₀ r₁, ‖h⁻¹ • (∇ v (x + h • e) - ∇ v x)‖ ^ 2 ≤ C)
    (φ : 𝓓(⟨ball x₀ r₁, isOpen_ball⟩, ℝ)) :
    Tendsto (fun h : ℝ ↦ ∫ x in ball x₀ r₁,
        ⟪ρ (x + h • e) • h⁻¹ • (metricPLaplaceVec p (G (x + h • e)) (∇ v (x + h • e)) -
            metricPLaplaceVec p (G (x + h • e)) (∇ v x)) -
          ρ x • metricPLaplaceDeriv p (G x) (∇ v x) (h⁻¹ • (∇ v (x + h • e) - ∇ v x)),
          ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ)
      (𝓝[≠] 0) (𝓝 0) := by
  let r₂ := (r₁ + R) / 2
  have h12 : r₁ < r₂ := by dsimp only [r₂]; linarith
  have h2R : r₂ < R := by dsimp only [r₂]; linarith
  have hgv_cont : ContinuousOn (∇ v) (ball x₀ R) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
      (hv_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  have huc : UniformContinuousOn (∇ v) (closedBall x₀ r₂) :=
    (isCompact_closedBall x₀ r₂).uniformContinuousOn_of_continuous
      (hgv_cont.mono (closedBall_subset_ball h2R))
  obtain ⟨δ₀, hδ₀pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp huc (c₀ / 2) (half_pos hc₀)
  obtain ⟨C_L, hCL, hLip⟩ := exists_lipschitz_smul_metricPLaplaceDeriv (E := EuclideanSpace ℝ
    (Fin (n + 1))) (p := p) (c₀ := c₀ / 2) (M_v := M_v) hmρ hMρ hmG hMG (half_pos hc₀) (by linarith)
  obtain ⟨hφ_grad_cont, M_φ, hMφ0, hM_φ⟩ := testFunction_gradient_props φ
  let _ : IsFiniteMeasure (volume.restrict (ball x₀ r₁)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K : ℝ := (C_L + 1) * (M_φ + 1) * (volume.real (ball x₀ r₁) + C + 1)
  have hK : 0 < K := by dsimp only [K]; positivity
  let η : ℝ := ε / (2 * K)
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp huc (η / 2) (half_pos hη)
  let h_rad : ℝ := min h₀ (min δ₀ (min δ₁ (min (r₂ - r₁) (η / (2 * (L_ρ + L_G + 1))))))
  have hh_rad : 0 < h_rad := lt_min hh₀ (lt_min hδ₀pos (lt_min hδ₁pos
    (lt_min (sub_pos.mpr h12) (by positivity))))
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (ball_mem_nhds (0 : ℝ) hh_rad)] with h hh_ne hmem
  rw [mem_ball, Real.dist_eq, sub_zero] at hmem
  have hh0 : |h| < h₀ := hmem.trans_le (min_le_left _ _)
  have hhδ₀ : |h| < δ₀ := hmem.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hhδ₁ : |h| < δ₁ := hmem.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hh12 : |h| < r₂ - r₁ := hmem.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _))))
  have hhη : |h| < η / (2 * (L_ρ + L_G + 1)) := hmem.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _))))
  have hshift : ∀ x ∈ closedBall x₀ r₁, x + h • e ∈ ball x₀ r₂ := fun x hx ↦
    add_smul_mem_ball_of_mem_closedBall he hx hh12
  have hD_int : IntegrableOn (fun x ↦ ‖h⁻¹ • (∇ v (x + h • e) - ∇ v x)‖ ^ 2)
      (ball x₀ r₁) volume := by
    have hcont : ContinuousOn (fun x ↦ ‖h⁻¹ • (∇ v (x + h • e) - ∇ v x)‖ ^ 2)
        (closedBall x₀ r₁) :=
      ((((hgv_cont.comp (continuousOn_id.add continuousOn_const)
        fun x hx ↦ ball_subset_ball h2R.le (hshift x hx)).sub
        (hgv_cont.mono (closedBall_subset_ball h1R))).const_smul h⁻¹).norm).pow 2
    exact (hcont.integrableOn_compact (isCompact_closedBall x₀ r₁)).mono_set ball_subset_closedBall
  have hpt_bound : ∀ x ∈ ball x₀ r₁,
      ‖⟪ρ (x + h • e) • h⁻¹ • (metricPLaplaceVec p (G (x + h • e)) (∇ v (x + h • e)) -
            metricPLaplaceVec p (G (x + h • e)) (∇ v x)) -
          ρ x • metricPLaplaceDeriv p (G x) (∇ v x) (h⁻¹ • (∇ v (x + h • e) - ∇ v x)),
          ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ‖ ≤
        (C_L * η * M_φ) * (1 + ‖h⁻¹ • (∇ v (x + h • e) - ∇ v x)‖ ^ 2) := fun x hx ↦ by
    have hxR : x ∈ ball x₀ R := ball_subset_ball h1R.le hx
    have hx2 : x + h • e ∈ ball x₀ r₂ := hshift x (ball_subset_closedBall hx)
    have hxR' : x + h • e ∈ ball x₀ R := ball_subset_ball h2R.le hx2
    have hdist_x : dist (x + h • e) x = |h| := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs]
    have hdv₀ : ‖∇ v (x + h • e) - ∇ v x‖ < c₀ / 2 := by
      simpa [dist_eq_norm] using hδ₀ (x + h • e) (ball_subset_closedBall hx2)
        x (ball_subset_closedBall (ball_subset_ball h12.le hx)) (hdist_x.symm ▸ hhδ₀)
    have hdv₁ : ‖∇ v (x + h • e) - ∇ v x‖ < η / 2 := by
      simpa [dist_eq_norm] using hδ₁ (x + h • e) (ball_subset_closedBall hx2)
        x (ball_subset_closedBall (ball_subset_ball h12.le hx)) (hdist_x.symm ▸ hhδ₁)
    have hpw := pointwise_principal_sub_bound hmG hc₀ hCL hLip
      (hρb x hxR) (hρb _ hxR') (hρl x hxR h hxR')
      (hGs x hxR) (hGs _ hxR') (hGe x hxR) (hGe _ hxR') (hGl x hxR h hxR')
      (hgv_b x hxR) (hgv_b _ hxR') hdv₀
    have hsum_le : L_ρ * |h| + L_G * |h| + ‖∇ v (x + h • e) - ∇ v x‖ ≤ η := by
      have hpos_L : 0 < L_ρ + L_G + 1 := by positivity
      have h1 : (L_ρ + L_G + 1) * |h| < η / 2 := by
        have := mul_lt_mul_of_pos_left hhη hpos_L
        have heq : (L_ρ + L_G + 1) * (η / (2 * (L_ρ + L_G + 1))) = η / 2 := by
          field_simp [hpos_L.ne']
        linarith
      nlinarith [abs_nonneg h]
    have hD_le : ‖h⁻¹ • (∇ v (x + h • e) - ∇ v x)‖ ≤
        1 + ‖h⁻¹ • (∇ v (x + h • e) - ∇ v x)‖ ^ 2 := by
      nlinarith [sq_nonneg (‖h⁻¹ • (∇ v (x + h • e) - ∇ v x)‖ - 1)]
    rw [Real.norm_eq_abs]
    calc |⟪_, ∇ (φ : _ → ℝ) x⟫_ℝ|
        ≤ ‖ρ (x + h • e) • h⁻¹ • (metricPLaplaceVec p (G (x + h • e)) (∇ v (x + h • e)) -
            metricPLaplaceVec p (G (x + h • e)) (∇ v x)) -
          ρ x • metricPLaplaceDeriv p (G x) (∇ v x) (h⁻¹ • (∇ v (x + h • e) - ∇ v x))‖ *
            ‖∇ (φ : _ → ℝ) x‖ := abs_real_inner_le_norm _ _
      _ ≤ (C_L * (L_ρ * |h| + L_G * |h| + ‖∇ v (x + h • e) - ∇ v x‖) *
            ‖h⁻¹ • (∇ v (x + h • e) - ∇ v x)‖) * M_φ :=
          mul_le_mul hpw (hM_φ x) (norm_nonneg _) (by positivity)
      _ ≤ (C_L * η * (1 + ‖h⁻¹ • (∇ v (x + h • e) - ∇ v x)‖ ^ 2)) * M_φ := by
          gcongr
      _ = (C_L * η * M_φ) * (1 + ‖h⁻¹ • (∇ v (x + h • e) - ∇ v x)‖ ^ 2) := by ring
  rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
  have hint_one : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦ (1 : ℝ))
      (ball x₀ r₁) volume :=
    integrableOn_const (C := (1 : ℝ)) (hs := measure_ball_lt_top.ne)
  have hint_rhs : IntegrableOn (fun x ↦ (C_L * η * M_φ) *
      (1 + ‖h⁻¹ • (∇ v (x + h • e) - ∇ v x)‖ ^ 2)) (ball x₀ r₁) volume :=
    (Integrable.add hint_one hD_int).const_mul _
  calc ‖∫ x in ball x₀ r₁, _‖
      ≤ ∫ x in ball x₀ r₁, ‖⟪ρ (x + h • e) • h⁻¹ •
          (metricPLaplaceVec p (G (x + h • e)) (∇ v (x + h • e)) -
            metricPLaplaceVec p (G (x + h • e)) (∇ v x)) -
          ρ x • metricPLaplaceDeriv p (G x) (∇ v x) (h⁻¹ • (∇ v (x + h • e) - ∇ v x)),
          ∇ (φ : _ → ℝ) x⟫_ℝ‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in ball x₀ r₁, (C_L * η * M_φ) * (1 + ‖h⁻¹ • (∇ v (x + h • e) - ∇ v x)‖ ^ 2) := by
        by_cases hint : IntegrableOn (fun x ↦ ‖⟪ρ (x + h • e) • h⁻¹ •
            (metricPLaplaceVec p (G (x + h • e)) (∇ v (x + h • e)) -
              metricPLaplaceVec p (G (x + h • e)) (∇ v x)) -
            ρ x • metricPLaplaceDeriv p (G x) (∇ v x) (h⁻¹ • (∇ v (x + h • e) - ∇ v x)),
            ∇ (φ : _ → ℝ) x⟫_ℝ‖) (ball x₀ r₁) volume
        · exact integral_mono_ae hint hint_rhs
            ((ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall hpt_bound))
        · rw [integral_undef hint]
          exact integral_nonneg fun _ ↦ by positivity
    _ = (C_L * η * M_φ) * (volume.real (ball x₀ r₁) +
          ∫ x in ball x₀ r₁, ‖h⁻¹ • (∇ v (x + h • e) - ∇ v x)‖ ^ 2) := by
        rw [integral_const_mul, integral_add hint_one hD_int,
          setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ (C_L * η * M_φ) * (volume.real (ball x₀ r₁) + C) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (hdiff h hh_ne hh0)) (by positivity)
    _ ≤ (K * η) := by
        have h1 : C_L * M_φ ≤ (C_L + 1) * (M_φ + 1) := by nlinarith
        have h2 : volume.real (ball x₀ r₁) + C ≤ volume.real (ball x₀ r₁) + C + 1 := by linarith
        dsimp only [K]
        nlinarith [mul_le_mul h1 h2 (by positivity) (by positivity)]
    _ = ε / 2 := by dsimp only [η]; field_simp [hK.ne']
    _ < ε := half_lt_self hε

private lemma aestronglyMeasurable_comp_add_right_ball
    {F : Type*} [TopologicalSpace F]
    {g : EuclideanSpace ℝ (Fin (n + 1)) → F}
    {x₀ w : EuclideanSpace ℝ (Fin (n + 1))} {r₁ R : ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (ball x₀ R)))
    (hshift : ∀ x ∈ ball x₀ r₁, x + w ∈ ball x₀ R) :
    AEStronglyMeasurable (fun x ↦ g (x + w)) (volume.restrict (ball x₀ r₁)) := by
  have hpre : (fun x ↦ x + w) ⁻¹' ((fun x ↦ x + w) '' ball x₀ r₁) = ball x₀ r₁ :=
    Set.preimage_image_eq _ (add_left_injective w)
  have hopen : IsOpen ((fun x ↦ x + w) '' ball x₀ r₁) :=
    (Homeomorph.addRight w).isOpenMap _ isOpen_ball
  have hmp : MeasurePreserving (fun x ↦ x + w) (volume.restrict (ball x₀ r₁))
      (volume.restrict ((fun x ↦ x + w) '' ball x₀ r₁)) := by
    simpa only [hpre] using
      (measurePreserving_add_right volume w).restrict_preimage hopen.measurableSet
  have hsub : (fun x ↦ x + w) '' ball x₀ r₁ ⊆ ball x₀ R := Set.image_subset_iff.mpr hshift
  exact (hg.mono_measure (Measure.restrict_mono hsub le_rfl)).comp_measurePreserving hmp

private lemma tendsto_diffQuot_flux_coeff
    {p : ℝ} {x₀ e : EuclideanSpace ℝ (Fin (n + 1))} (he : ‖e‖ = 1)
    {R r₁ m_ρ M_ρ L_ρ m_G M_G L_G c₀ M_v : ℝ}
    (h1R : r₁ < R)
    (hmρ : 0 < m_ρ) (hMρ : m_ρ ≤ M_ρ) (hLρ : 0 ≤ L_ρ)
    (hmG : 0 < m_G) (hMG : m_G ≤ M_G) (hLG : 0 ≤ L_G)
    (hc₀ : 0 < c₀) (hcM : c₀ ≤ M_v)
    {ρ dρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {G dG : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))}
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hρm : AEStronglyMeasurable ρ (volume.restrict (ball x₀ R)))
    (hGm : AEStronglyMeasurable G (volume.restrict (ball x₀ R)))
    (hρb : ∀ x ∈ ball x₀ R, m_ρ ≤ ρ x ∧ ρ x ≤ M_ρ)
    (hGs : ∀ x ∈ ball x₀ R, (G x).toLinearMap.IsSymmetric)
    (hGe : ∀ x ∈ ball x₀ R, ∀ ξ, m_G * ‖ξ‖ ^ 2 ≤ ⟪G x ξ, ξ⟫_ℝ ∧ ⟪G x ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2)
    (hρl : ∀ x ∈ ball x₀ R, ∀ h : ℝ, x + h • e ∈ ball x₀ R → |ρ (x + h • e) - ρ x| ≤ L_ρ * |h|)
    (hGl : ∀ x ∈ ball x₀ R, ∀ h : ℝ, x + h • e ∈ ball x₀ R → ‖G (x + h • e) - G x‖ ≤ L_G * |h|)
    (hdρ : ∀ᵐ x ∂volume.restrict (ball x₀ r₁),
      HasDerivAt (fun t : ℝ ↦ ρ (x + t • e)) (dρ x) (0 : ℝ))
    (hdG : ∀ᵐ x ∂volume.restrict (ball x₀ r₁),
      HasDerivAt (fun t : ℝ ↦ G (x + t • e)) (dG x) (0 : ℝ))
    (hv_cd : ContDiffOn ℝ 1 v (ball x₀ R))
    (hgv_b : ∀ x ∈ ball x₀ R, c₀ ≤ ‖∇ v x‖ ∧ ‖∇ v x‖ ≤ M_v)
    (φ : 𝓓(⟨ball x₀ r₁, isOpen_ball⟩, ℝ)) :
    Tendsto (fun h : ℝ ↦ ∫ x in ball x₀ r₁,
        ⟪h⁻¹ • (ρ (x + h • e) • metricPLaplaceVec p (G (x + h • e)) (∇ v x) -
            ρ x • metricPLaplaceVec p (G x) (∇ v x)),
          ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ)
      (𝓝[≠] 0)
      (𝓝 (∫ x in ball x₀ r₁,
        ⟪dρ x • metricPLaplaceVec p (G x) (∇ v x) +
            ρ x • metricPLaplaceMetricDeriv p (G x) (dG x) (∇ v x),
          ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ)) ∧
    IntegrableOn (fun x ↦
        ⟪dρ x • metricPLaplaceVec p (G x) (∇ v x) +
            ρ x • metricPLaplaceMetricDeriv p (G x) (dG x) (∇ v x),
          ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ)
      (ball x₀ r₁) volume := by
  have hgv_cont : ContinuousOn (∇ v) (ball x₀ R) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
      (hv_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  obtain ⟨hφ_grad_cont, M_φ, hMφ0, hM_φ⟩ := testFunction_gradient_props φ
  let a := m_G * c₀ ^ 2
  let b := M_G * M_v ^ 2
  have ha : 0 < a := mul_pos hmG (sq_pos_of_pos hc₀)
  have hab : a ≤ b :=
    mul_le_mul hMG (pow_le_pow_left₀ hc₀.le hcM 2) (sq_nonneg _) (hmG.le.trans hMG)
  have hMG0 : 0 ≤ M_G := hmG.le.trans hMG
  have hMρ0 : 0 ≤ M_ρ := hmρ.le.trans hMρ
  have hMv0 : 0 ≤ M_v := hc₀.le.trans hcM
  let C_B := L_ρ * (max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_G * M_v) +
    M_ρ * (|p - 2| / 2 * max (a ^ ((p - 4) / 2)) (b ^ ((p - 4) / 2)) * M_G * M_v ^ 3 +
      max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_v) * L_G
  have hsmall : ∀ᶠ h in 𝓝[≠] (0 : ℝ), h ≠ 0 ∧ |h| < R - r₁ := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (ball_mem_nhds (0 : ℝ) (sub_pos.mpr h1R))] with h hne hmem
    rw [mem_ball, Real.dist_eq, sub_zero] at hmem
    exact ⟨hne, hmem⟩
  have hsub : ball x₀ r₁ ⊆ ball x₀ R := ball_subset_ball h1R.le
  have hmeas_ev : ∀ᶠ h in 𝓝[≠] (0 : ℝ), AEStronglyMeasurable (fun x ↦
      ⟪h⁻¹ • (ρ (x + h • e) • metricPLaplaceVec p (G (x + h • e)) (∇ v x) -
          ρ x • metricPLaplaceVec p (G x) (∇ v x)),
        ∇ (φ : _ → ℝ) x⟫_ℝ) (volume.restrict (ball x₀ r₁)) := by
    filter_upwards [hsmall] with h ⟨_, hhR⟩
    have hshift : ∀ x ∈ ball x₀ r₁, x + h • e ∈ ball x₀ R := fun x hx ↦ by
      rw [mem_ball, dist_eq_norm] at hx ⊢
      calc ‖x + h • e - x₀‖ = ‖(x - x₀) + h • e‖ := by abel_nf
        _ ≤ ‖x - x₀‖ + ‖h • e‖ := norm_add_le _ _
        _ = ‖x - x₀‖ + |h| := by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
        _ < r₁ + (R - r₁) := add_lt_add hx hhR
        _ = R := by ring
    have hρ_sh := aestronglyMeasurable_comp_add_right_ball hρm hshift
    have hG_sh := aestronglyMeasurable_comp_add_right_ball hGm hshift
    have hvec_sh := aestronglyMeasurable_metricPLaplaceVec (p := p) hG_sh
      ((hgv_cont.mono hsub).aestronglyMeasurable measurableSet_ball)
    have hvec_0 := aestronglyMeasurable_metricPLaplaceVec (p := p)
      (hGm.mono_measure (Measure.restrict_mono hsub le_rfl))
      ((hgv_cont.mono hsub).aestronglyMeasurable measurableSet_ball)
    have hdiff_m := ((hρ_sh.smul hvec_sh).sub
      ((hρm.mono_measure (Measure.restrict_mono hsub le_rfl)).smul hvec_0)).const_smul h⁻¹
    exact hdiff_m.inner hφ_grad_cont.aestronglyMeasurable
  have hbound_ev : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ∀ᵐ x ∂volume.restrict (ball x₀ r₁),
      ‖⟪h⁻¹ • (ρ (x + h • e) • metricPLaplaceVec p (G (x + h • e)) (∇ v x) -
          ρ x • metricPLaplaceVec p (G x) (∇ v x)),
        ∇ (φ : _ → ℝ) x⟫_ℝ‖ ≤ C_B * M_φ := by
    filter_upwards [hsmall] with h ⟨hh_ne, hhR⟩
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hxR : x ∈ ball x₀ R := hsub hx
    have hxR' : x + h • e ∈ ball x₀ R := by
      rw [mem_ball, dist_eq_norm] at hx ⊢
      calc ‖x + h • e - x₀‖ = ‖(x - x₀) + h • e‖ := by abel_nf
        _ ≤ ‖x - x₀‖ + ‖h • e‖ := norm_add_le _ _
        _ = ‖x - x₀‖ + |h| := by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
        _ < r₁ + (R - r₁) := add_lt_add hx hhR
        _ = R := by ring
    have hsplit : ρ (x + h • e) • metricPLaplaceVec p (G (x + h • e)) (∇ v x) -
        ρ x • metricPLaplaceVec p (G x) (∇ v x) =
        (ρ (x + h • e) - ρ x) • metricPLaplaceVec p (G (x + h • e)) (∇ v x) +
        ρ x • (metricPLaplaceVec p (G (x + h • e)) (∇ v x) -
          metricPLaplaceVec p (G x) (∇ v x)) := by
      rw [sub_smul, smul_sub]; abel
    have hq_lo : a ≤ ⟪G (x + h • e) (∇ v x), ∇ v x⟫_ℝ :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₀.le (hgv_b x hxR).1 2) hmG.le).trans
        (hGe _ hxR' _).1
    have hq_hi : ⟪G (x + h • e) (∇ v x), ∇ v x⟫_ℝ ≤ b :=
      (hGe _ hxR' _).2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hgv_b x hxR).2 2) hMG0)
    have hr2 := (rpow_bounds_on_Icc ha hab ((p - 2) / 2) hq_lo hq_hi).2
    have hGop : ‖G (x + h • e)‖ ≤ M_G :=
      opNorm_le_of_isSymmetric_quadratic_le hmG hMG (hGs _ hxR')
        (fun ξ ↦ (hGe _ hxR' ξ).1) (fun ξ ↦ (hGe _ hxR' ξ).2)
    have hAvec_norm : ‖metricPLaplaceVec p (G (x + h • e)) (∇ v x)‖ ≤
        max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_G * M_v := by
      rw [metricPLaplaceVec_def, norm_smul,
        Real.norm_of_nonneg (Real.rpow_pos_of_pos (ha.trans_le hq_lo) _).le]
      have hGξ : ‖G (x + h • e) (∇ v x)‖ ≤ M_G * M_v :=
        ((G (x + h • e)).le_opNorm _).trans (mul_le_mul hGop (hgv_b x hxR).2 (norm_nonneg _) hMG0)
      have hR2 : 0 ≤ max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) :=
        le_trans (Real.rpow_pos_of_pos ha _).le (le_max_left _ _)
      calc ⟪G (x + h • e) (∇ v x), ∇ v x⟫_ℝ ^ ((p - 2) / 2) * ‖G (x + h • e) (∇ v x)‖
          ≤ max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * (M_G * M_v) :=
            mul_le_mul hr2 hGξ (norm_nonneg _) hR2
        _ = max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_G * M_v := by ring
    have hGdiff := norm_metricPLaplaceVec_sub_metric_le (p := p) hmG hMG hc₀ hcM
      (hGs x hxR) (hGs _ hxR') (fun ξ ↦ (hGe x hxR ξ).1) (fun ξ ↦ (hGe x hxR ξ).2)
      (fun ξ ↦ (hGe _ hxR' ξ).1) (fun ξ ↦ (hGe _ hxR' ξ).2) (hgv_b x hxR).1 (hgv_b x hxR).2
    have hS2_norm : ‖h⁻¹ • (ρ (x + h • e) • metricPLaplaceVec p (G (x + h • e)) (∇ v x) -
        ρ x • metricPLaplaceVec p (G x) (∇ v x))‖ ≤ C_B := by
      rw [hsplit, norm_smul, Real.norm_eq_abs, abs_inv]
      have habs_pos : 0 < |h| := abs_pos.mpr hh_ne
      have hnum : ‖(ρ (x + h • e) - ρ x) • metricPLaplaceVec p (G (x + h • e)) (∇ v x) +
          ρ x • (metricPLaplaceVec p (G (x + h • e)) (∇ v x) -
            metricPLaplaceVec p (G x) (∇ v x))‖ ≤ C_B * |h| := by
        have hR2 : 0 ≤ max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) :=
          le_trans (Real.rpow_pos_of_pos ha _).le (le_max_left _ _)
        have hR4 : 0 ≤ max (a ^ ((p - 4) / 2)) (b ^ ((p - 4) / 2)) :=
          le_trans (Real.rpow_pos_of_pos ha _).le (le_max_left _ _)
        calc _ ≤ ‖(ρ (x + h • e) - ρ x) • metricPLaplaceVec p (G (x + h • e)) (∇ v x)‖ +
              ‖ρ x • (metricPLaplaceVec p (G (x + h • e)) (∇ v x) -
                metricPLaplaceVec p (G x) (∇ v x))‖ := norm_add_le _ _
          _ = |ρ (x + h • e) - ρ x| * ‖metricPLaplaceVec p (G (x + h • e)) (∇ v x)‖ +
              ρ x * ‖metricPLaplaceVec p (G (x + h • e)) (∇ v x) -
                metricPLaplaceVec p (G x) (∇ v x)‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs,
                Real.norm_of_nonneg (hmρ.le.trans (hρb x hxR).1)]
          _ ≤ (L_ρ * |h|) * (max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_G * M_v) +
              M_ρ * ((|p - 2| / 2 * max (a ^ ((p - 4) / 2)) (b ^ ((p - 4) / 2)) * M_G * M_v ^ 3 +
                max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_v) * (L_G * |h|)) := by
              gcongr
              · exact hρl x hxR h hxR'
              · exact (hρb x hxR).2
              · exact hGdiff.trans (mul_le_mul_of_nonneg_left (hGl x hxR h hxR') (by positivity))
          _ = C_B * |h| := by dsimp only [C_B]; ring
      calc |h|⁻¹ * _ ≤ |h|⁻¹ * (C_B * |h|) := mul_le_mul_of_nonneg_left hnum (by positivity)
        _ = C_B := by field_simp [habs_pos.ne']
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hS2_norm (hM_φ x) (norm_nonneg _) (by positivity))
  have hlim_ae : ∀ᵐ x ∂volume.restrict (ball x₀ r₁),
      Tendsto (fun h : ℝ ↦
        ⟪h⁻¹ • (ρ (x + h • e) • metricPLaplaceVec p (G (x + h • e)) (∇ v x) -
            ρ x • metricPLaplaceVec p (G x) (∇ v x)),
          ∇ (φ : _ → ℝ) x⟫_ℝ)
        (𝓝[≠] 0)
        (𝓝 ⟪dρ x • metricPLaplaceVec p (G x) (∇ v x) +
            ρ x • metricPLaplaceMetricDeriv p (G x) (dG x) (∇ v x),
          ∇ (φ : _ → ℝ) x⟫_ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_ball, hdρ, hdG] with x hx hdρx hdGx
    have hxR : x ∈ ball x₀ R := hsub hx
    have hq_pos : 0 < ⟪G (x + (0 : ℝ) • e) (∇ v x), ∇ v x⟫_ℝ := by
      simp only [zero_smul, add_zero]
      exact lt_of_lt_of_le (mul_pos hmG (sq_pos_of_pos (hc₀.trans_le (hgv_b x hxR).1)))
        ((hGe x hxR _).1)
    have hderiv := hasDerivAt_metricPLaplaceVec_metric (p := p) hdρx hdGx hq_pos
    have hslope := hderiv.tendsto_slope_zero
    simp only [zero_add, zero_smul, add_zero] at hslope
    exact hslope.inner tendsto_const_nhds
  refine ⟨tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C_B * M_φ) hmeas_ev hbound_ev
    (integrableOn_const (C := C_B * M_φ) (hs := measure_ball_lt_top.ne)) hlim_ae, ?_⟩
  have hseq_tendsto : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun k ↦ ne_of_gt (by positivity))
  have hmeas_seq : ∀ᶠ k : ℕ in atTop, AEStronglyMeasurable (fun x ↦
      ⟪((1 : ℝ) / ((k : ℝ) + 1))⁻¹ • (ρ (x + ((1 : ℝ) / ((k : ℝ) + 1)) • e) •
          metricPLaplaceVec p (G (x + ((1 : ℝ) / ((k : ℝ) + 1)) • e)) (∇ v x) -
          ρ x • metricPLaplaceVec p (G x) (∇ v x)),
        ∇ (φ : _ → ℝ) x⟫_ℝ) (volume.restrict (ball x₀ r₁)) :=
    hseq_tendsto.eventually hmeas_ev
  have hbound_seq : ∀ᶠ k : ℕ in atTop, ∀ᵐ x ∂volume.restrict (ball x₀ r₁),
      ‖⟪((1 : ℝ) / ((k : ℝ) + 1))⁻¹ • (ρ (x + ((1 : ℝ) / ((k : ℝ) + 1)) • e) •
          metricPLaplaceVec p (G (x + ((1 : ℝ) / ((k : ℝ) + 1)) • e)) (∇ v x) -
          ρ x • metricPLaplaceVec p (G x) (∇ v x)),
        ∇ (φ : _ → ℝ) x⟫_ℝ‖ ≤ C_B * M_φ :=
    hseq_tendsto.eventually hbound_ev
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hmeas_seq.and hbound_seq)
  have hlim_meas : AEStronglyMeasurable (fun x ↦
      ⟪dρ x • metricPLaplaceVec p (G x) (∇ v x) +
          ρ x • metricPLaplaceMetricDeriv p (G x) (dG x) (∇ v x),
        ∇ (φ : _ → ℝ) x⟫_ℝ) (volume.restrict (ball x₀ r₁)) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hN (k + N) (Nat.le_add_left N k)).1)
      (hlim_ae.mono fun x hx ↦ (hx.comp hseq_tendsto).comp (tendsto_add_atTop_nat N))
  have hlim_bound : ∀ᵐ x ∂volume.restrict (ball x₀ r₁),
      ‖⟪dρ x • metricPLaplaceVec p (G x) (∇ v x) +
          ρ x • metricPLaplaceMetricDeriv p (G x) (dG x) (∇ v x),
        ∇ (φ : _ → ℝ) x⟫_ℝ‖ ≤ C_B * M_φ := by
    have hae_all : ∀ᵐ x ∂volume.restrict (ball x₀ r₁), ∀ k : ℕ,
        ‖⟪((1 : ℝ) / (((k + N : ℕ) : ℝ) + 1))⁻¹ •
            (ρ (x + ((1 : ℝ) / (((k + N : ℕ) : ℝ) + 1)) • e) •
              metricPLaplaceVec p (G (x + ((1 : ℝ) / (((k + N : ℕ) : ℝ) + 1)) • e)) (∇ v x) -
            ρ x • metricPLaplaceVec p (G x) (∇ v x)),
          ∇ (φ : _ → ℝ) x⟫_ℝ‖ ≤ C_B * M_φ :=
      ae_all_iff.mpr fun k ↦ (hN (k + N) (Nat.le_add_left N k)).2
    filter_upwards [hlim_ae, hae_all] with x hx hbx
    exact le_of_tendsto ((hx.comp hseq_tendsto).comp (tendsto_add_atTop_nat N)).norm
      (Eventually.of_forall hbx)
  exact Integrable.mono' (integrableOn_const (C := C_B * M_φ) (hs := measure_ball_lt_top.ne))
    hlim_meas hlim_bound

private lemma tendsto_diffQuot_rhs
    {x₀ e : EuclideanSpace ℝ (Fin (n + 1))} (he : ‖e‖ = 1)
    {R r₁ M_f : ℝ} (h1R : r₁ < R) (hMf : 0 ≤ M_f)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hfm : AEStronglyMeasurable f (volume.restrict (ball x₀ R)))
    (hfb : ∀ᵐ x ∂volume.restrict (ball x₀ R), |f x| ≤ M_f)
    (φ : 𝓓(⟨ball x₀ r₁, isOpen_ball⟩, ℝ)) :
    Tendsto (fun h : ℝ ↦ ∫ y in ball x₀ R,
        f y * (h⁻¹ * ((φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (y - h • e) - φ y)))
      (𝓝[≠] 0)
      (𝓝 (∫ x in ball x₀ r₁, ⟪-(f x • e), ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ)) ∧
    IntegrableOn (fun x ↦ ⟪-(f x • e), ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ)
      (ball x₀ r₁) volume := by
  obtain ⟨hφ_grad_cont, M_φ, hMφ0, hM_φ⟩ := testFunction_gradient_props φ
  have hlim_R : Tendsto (fun h : ℝ ↦ ∫ y in ball x₀ R,
      f y * (h⁻¹ * ((φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (y - h • e) - φ y)))
      (𝓝[≠] 0)
      (𝓝 (∫ y in ball x₀ R, f y * (-⟪∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y, e⟫_ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M_f * M_φ) ?_ ?_
      (integrableOn_const measure_ball_lt_top.ne) ?_
    · filter_upwards with h
      have hcont : Continuous (fun y ↦ h⁻¹ * ((φ : _ → ℝ) (y - h • e) - φ y)) :=
        continuous_const.mul ((φ.continuous.comp (continuous_id.sub continuous_const)).sub
          φ.continuous)
      exact hfm.mul hcont.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with h hh_ne
      filter_upwards [hfb] with y hy
      have hneg_e : ‖-e‖ = 1 := by rw [norm_neg, he]
      have hdiff_le : |h⁻¹ * ((φ : _ → ℝ) (y - h • e) - φ y)| ≤ M_φ := by
        have hsub_eq : y - h • e = y + h • (-e) := by rw [smul_neg, sub_eq_add_neg]
        rw [hsub_eq]
        exact abs_diffQuot_le_of_contDiffOn (R := |h| + 1) (x₀ := y) hneg_e hh_ne
          (φ.contDiff.contDiffOn.of_le (by simp)) (fun z _ ↦ hM_φ z) (fun t ht ↦ by
            rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hneg_e, mul_one,
              Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1]
            nlinarith [ht.2, abs_nonneg h])
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hy hdiff_le (abs_nonneg _) hMf
    · filter_upwards with y
      have hd_φ := (φ.contDiff.differentiable (by simp) y).hasFDerivAt
      have hfderiv : fderiv ℝ (φ : _ → ℝ) y = (InnerProductSpace.toDual ℝ _) (∇ (φ : _ → ℝ) y) :=
        (hasGradientAt_iff_hasFDerivAt.mp
          (φ.contDiff.differentiable (by simp) y).hasGradientAt).fderiv
      have harg : HasDerivAt (fun t : ℝ ↦ y - t • e) (-e) (0 : ℝ) := by
        have h1 : HasDerivAt (fun t : ℝ ↦ y + (-t) • e) (-e) (0 : ℝ) := by
          simpa using ((hasDerivAt_id (0 : ℝ)).neg.smul_const e).const_add y
        exact h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
          dsimp only; rw [neg_smul, sub_eq_add_neg])
      have hcomp : HasDerivAt (fun t : ℝ ↦ (φ : _ → ℝ) (y - t • e))
          (-⟪∇ (φ : _ → ℝ) y, e⟫_ℝ) (0 : ℝ) := by
        have hd0 : HasFDerivAt (φ : _ → ℝ) (fderiv ℝ (φ : _ → ℝ) y) (y - (0 : ℝ) • e) := by
          simpa using hd_φ
        have h1 := hd0.comp_hasDerivAt (0 : ℝ) harg
        simpa only [Function.comp_def, hfderiv, InnerProductSpace.toDual_apply_apply,
          inner_neg_right] using h1
      have hslope := hcomp.tendsto_slope_zero
      simp only [zero_add, zero_smul, sub_zero, smul_eq_mul] at hslope
      exact tendsto_const_nhds.mul hslope
  have heq : ∫ y in ball x₀ R, f y * (-⟪∇ (φ : _ → ℝ) y, e⟫_ℝ) =
      ∫ x in ball x₀ r₁, ⟪-(f x • e), ∇ (φ : _ → ℝ) x⟫_ℝ := by
    have h1 : ∫ y in ball x₀ R, f y * (-⟪∇ (φ : _ → ℝ) y, e⟫_ℝ) =
        ∫ y, f y * (-⟪∇ (φ : _ → ℝ) y, e⟫_ℝ) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        rw [gradient_of_notMem_tsupport (fun hm ↦ hy ((ball_subset_ball h1R.le)
          (φ.tsupport_subset hm))), inner_zero_left, neg_zero, mul_zero]
    have h2 : ∫ x in ball x₀ r₁, ⟪-(f x • e), ∇ (φ : _ → ℝ) x⟫_ℝ =
        ∫ x, ⟪-(f x • e), ∇ (φ : _ → ℝ) x⟫_ℝ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [gradient_of_notMem_tsupport (fun hm ↦ hx (φ.tsupport_subset hm)), inner_zero_right]
    rw [h1, h2]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [inner_neg_left, inner_smul_left, conj_trivial, real_inner_comm]; ring
  rw [heq] at hlim_R
  refine ⟨hlim_R, ?_⟩
  have hsub : ball x₀ r₁ ⊆ ball x₀ R := ball_subset_ball h1R.le
  refine Integrable.mono'
    (integrableOn_const (C := M_f * M_φ) (hs := measure_ball_lt_top.ne))
    ((((hfm.mono_measure (Measure.restrict_mono hsub le_rfl)).smul
      aestronglyMeasurable_const).neg).inner hφ_grad_cont.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hfb] with x hx
  rw [Real.norm_eq_abs, inner_neg_left, abs_neg, inner_smul_left, conj_trivial, abs_mul]
  calc |f x| * |⟪e, ∇ (φ : _ → ℝ) x⟫_ℝ|
      ≤ M_f * (‖e‖ * ‖∇ (φ : _ → ℝ) x‖) :=
        mul_le_mul hx (abs_real_inner_le_norm _ _) (abs_nonneg _) hMf
    _ ≤ M_f * M_φ := by rw [he, one_mul]; exact mul_le_mul_of_nonneg_left (hM_φ x) hMf

end LimitTerms

/-! ### 3. Main Linearized Variational Theorem -/

section MainTheorem

/-- On a strictly smaller ball `ball x₀ r₁ ⊂ ball x₀ R` where a `C¹` weak metric `p`-Laplace
solution `v` has nondegenerate gradient and coefficients differentiable along a unit direction `e`,
the directional derivative `⟪∇ v ·, e⟫_ℝ` belongs to `H¹(ball x₀ r₁)` and solves the linearized
divergence-form variational equation. -/
theorem exists_w1p_lineDeriv_and_linearized_eq
    {p : ℝ} (hp : 1 < p) {x₀ e : EuclideanSpace ℝ (Fin (n + 1))} (he : ‖e‖ = 1)
    {R r₁ : ℝ} (hr₁ : 0 < r₁) (h1R : r₁ < R)
    {m_ρ M_ρ L_ρ m_G M_G L_G c₀ M_v M_f : ℝ}
    (hmρ : 0 < m_ρ) (hMρ : m_ρ ≤ M_ρ) (hLρ : 0 ≤ L_ρ)
    (hmG : 0 < m_G) (hMG : m_G ≤ M_G) (hLG : 0 ≤ L_G)
    (hc₀ : 0 < c₀) (hcM : c₀ ≤ M_v) (hMf : 0 ≤ M_f)
    {ρ dρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {G dG : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))}
    {f v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hρm : AEStronglyMeasurable ρ (volume.restrict (ball x₀ R)))
    (hGm : AEStronglyMeasurable G (volume.restrict (ball x₀ R)))
    (hfm : AEStronglyMeasurable f (volume.restrict (ball x₀ R)))
    (hρb : ∀ x ∈ ball x₀ R, m_ρ ≤ ρ x ∧ ρ x ≤ M_ρ)
    (hGs : ∀ x ∈ ball x₀ R, (G x).toLinearMap.IsSymmetric)
    (hGe : ∀ x ∈ ball x₀ R, ∀ ξ, m_G * ‖ξ‖ ^ 2 ≤ ⟪G x ξ, ξ⟫_ℝ ∧ ⟪G x ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2)
    (hρl : ∀ x ∈ ball x₀ R, ∀ h : ℝ, x + h • e ∈ ball x₀ R → |ρ (x + h • e) - ρ x| ≤ L_ρ * |h|)
    (hGl : ∀ x ∈ ball x₀ R, ∀ h : ℝ, x + h • e ∈ ball x₀ R → ‖G (x + h • e) - G x‖ ≤ L_G * |h|)
    (hdρ : ∀ᵐ x ∂volume.restrict (ball x₀ r₁),
      HasDerivAt (fun t : ℝ ↦ ρ (x + t • e)) (dρ x) (0 : ℝ))
    (hdG : ∀ᵐ x ∂volume.restrict (ball x₀ r₁),
      HasDerivAt (fun t : ℝ ↦ G (x + t • e)) (dG x) (0 : ℝ))
    (hfb : ∀ᵐ x ∂volume.restrict (ball x₀ R), |f x| ≤ M_f)
    (hv_cd : ContDiffOn ℝ 1 v (ball x₀ R))
    (hgv_b : ∀ x ∈ ball x₀ R, c₀ ≤ ‖∇ v x‖ ∧ ‖∇ v x‖ ≤ M_v)
    (hv_sol : ∀ φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
      ∫ x in ball x₀ R, ⟪ρ x • metricPLaplaceVec p (G x) (∇ v x),
        ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ = ∫ x in ball x₀ R, f x * φ x) :
    let Ω₁ : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ r₁, isOpen_ball⟩
    ∃ W_e : W1p volume Ω₁ 2,
      (W1p.value W_e : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume.restrict (ball x₀ r₁)]
        (fun x ↦ ⟪∇ v x, e⟫_ℝ) ∧
      (∀ j : Fin (n + 1),
        HasWeakLineDerivOn volume Ω₁ (fun x ↦ ⟪∇ v x, EuclideanSpace.single j 1⟫_ℝ)
          (fun x ↦ ⟪W1p.gradient W_e x, EuclideanSpace.single j 1⟫_ℝ) e) ∧
      (∀ φ : 𝓓(Ω₁, ℝ),
        energyFormH1 (fun x ↦ metricPLaplaceMatrix p (ρ x) (G x) (∇ v x)) 0 0 W_e
            (W1p.ofTestFunctionₗ volume Ω₁ 2 φ) =
          ∫ x in ball x₀ r₁,
            ⟪-(dρ x • metricPLaplaceVec p (G x) (∇ v x) +
                ρ x • metricPLaplaceMetricDeriv p (G x) (dG x) (∇ v x) + f x • e),
              ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) := by
  intro Ω₁
  let r₂ := (r₁ + R) / 2
  have h12 : r₁ < r₂ := by dsimp only [r₂]; linarith
  have h2R : r₂ < R := by dsimp only [r₂]; linarith
  obtain ⟨h₀, hh₀, C, hC, hdiff⟩ := exists_uniform_L2_diffQuot_gradient_bound
    hp he hr₁ h12 h2R hmρ hMρ hLρ hmG hMG hLG hc₀ hcM hMf
    hρm hGm hfm hρb hGs hGe hρl hGl hfb hv_cd hgv_b hv_sol
  obtain ⟨W_e, hW_val, hW_d⟩ := exists_w1p_lineDeriv_of_diffQuot_bound
    he h1R hh₀ hC hv_cd (fun x hx ↦ (hgv_b x hx).2) hdiff
  refine ⟨W_e, hW_val, hW_d, fun φ ↦ ?_⟩
  have hgv_cont : ContinuousOn (∇ v) (ball x₀ R) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
      (hv_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  obtain ⟨hφ_grad_cont, M_φ, hMφ0, hM_φ⟩ := testFunction_gradient_props φ
  let F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun x ↦ ρ x • metricPLaplaceVec p (G x) (∇ v x)
  let a := m_G * c₀ ^ 2
  let b := M_G * M_v ^ 2
  have ha : 0 < a := mul_pos hmG (sq_pos_of_pos hc₀)
  have hMG0 : 0 ≤ M_G := hmG.le.trans hMG
  have hMρ0 : 0 ≤ M_ρ := hmρ.le.trans hMρ
  have hMv0 : 0 ≤ M_v := hc₀.le.trans hcM
  have hab : a ≤ b := mul_le_mul hMG (pow_le_pow_left₀ hc₀.le hcM 2) (sq_nonneg _) hMG0
  have hR2 : 0 ≤ max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) :=
    le_trans (Real.rpow_pos_of_pos ha _).le (le_max_left _ _)
  let _ : IsFiniteMeasure (volume.restrict (ball x₀ R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hF_lp : MemLp F 2 (volume.restrict (ball x₀ R)) := by
    refine MemLp.of_bound (hρm.smul (aestronglyMeasurable_metricPLaplaceVec hGm
        (hgv_cont.aestronglyMeasurable measurableSet_ball)))
      (M_ρ * max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_G * M_v)
      ((ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun x hx ↦ ?_))
    have hq_lo : a ≤ ⟪G x (∇ v x), ∇ v x⟫_ℝ :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₀.le (hgv_b x hx).1 2) hmG.le).trans
        (hGe x hx _).1
    have hq_hi : ⟪G x (∇ v x), ∇ v x⟫_ℝ ≤ b :=
      (hGe x hx _).2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hgv_b x hx).2 2) hMG0)
    have hr := (rpow_bounds_on_Icc ha hab ((p - 2) / 2) hq_lo hq_hi).2
    have hGop : ‖G x‖ ≤ M_G :=
      opNorm_le_of_isSymmetric_quadratic_le hmG hMG (hGs x hx)
        (fun ξ ↦ (hGe x hx ξ).1) (fun ξ ↦ (hGe x hx ξ).2)
    have hGξ : ‖G x (∇ v x)‖ ≤ M_G * M_v :=
      ((G x).le_opNorm _).trans (mul_le_mul hGop (hgv_b x hx).2 (norm_nonneg _) hMG0)
    dsimp only [F]; rw [metricPLaplaceVec_def, norm_smul, norm_smul,
      Real.norm_of_nonneg (hmρ.le.trans (hρb x hx).1),
      Real.norm_of_nonneg (Real.rpow_pos_of_pos (ha.trans_le hq_lo) _).le]
    calc ρ x * (⟪G x (∇ v x), ∇ v x⟫_ℝ ^ ((p - 2) / 2) * ‖G x (∇ v x)‖)
        ≤ M_ρ * (max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * (M_G * M_v)) :=
          mul_le_mul (hρb x hx).2 (mul_le_mul hr hGξ (norm_nonneg _) hR2)
            (mul_nonneg (Real.rpow_nonneg (ha.trans_le hq_lo).le _) (norm_nonneg _)) hMρ0
      _ = M_ρ * max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_G * M_v := by ring
  have hf_lp : MemLp f 2 (volume.restrict (ball x₀ R)) :=
    MemLp.of_bound hfm M_f (hfb.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx)
  have hlim0 := tendsto_diffQuot_flux_frozen (p := p) he h1R hh₀ hC hmρ hMρ hmG hMG hc₀ hcM
    hρm hGm hρb hGs hGe hv_cd hgv_b hdiff hW_d φ
  have hlim1 := tendsto_diffQuot_flux_principal (p := p) he h1R hh₀ hC hmρ hMρ hLρ hmG hMG hLG
    hc₀ hcM hρb hGs hGe hρl hGl hv_cd hgv_b hdiff φ
  obtain ⟨hlim2, hint_lim2⟩ := tendsto_diffQuot_flux_coeff (p := p) he h1R hmρ hMρ hLρ hmG hMG hLG
    hc₀ hcM hρm hGm hρb hGs hGe hρl hGl hdρ hdG hv_cd hgv_b φ
  obtain ⟨hlimR, hint_limR⟩ := tendsto_diffQuot_rhs he h1R hMf hfm hfb φ
  have hlimL := (hlim0.add hlim1).add hlim2
  have hsub : ball x₀ r₁ ⊆ ball x₀ R := ball_subset_ball h1R.le
  have hEq_ev : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      ((∫ x in ball x₀ r₁,
          ⟪ρ x • metricPLaplaceDeriv p (G x) (∇ v x) (h⁻¹ • (∇ v (x + h • e) - ∇ v x)),
            ∇ (φ : _ → ℝ) x⟫_ℝ) +
        (∫ x in ball x₀ r₁,
          ⟪ρ (x + h • e) • h⁻¹ • (metricPLaplaceVec p (G (x + h • e)) (∇ v (x + h • e)) -
              metricPLaplaceVec p (G (x + h • e)) (∇ v x)) -
            ρ x • metricPLaplaceDeriv p (G x) (∇ v x) (h⁻¹ • (∇ v (x + h • e) - ∇ v x)),
            ∇ (φ : _ → ℝ) x⟫_ℝ)) +
        (∫ x in ball x₀ r₁,
          ⟪h⁻¹ • (ρ (x + h • e) • metricPLaplaceVec p (G (x + h • e)) (∇ v x) -
              ρ x • metricPLaplaceVec p (G x) (∇ v x)),
            ∇ (φ : _ → ℝ) x⟫_ℝ) =
      ∫ y in ball x₀ R, f y * (h⁻¹ * ((φ : _ → ℝ) (y - h • e) - φ y)) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (ball_mem_nhds (0 : ℝ) (sub_pos.mpr h1R))] with h hh_ne hmem
    rw [mem_ball, Real.dist_eq, sub_zero] at hmem
    obtain ⟨hint_lhs, _, hweak_h⟩ := diffQuot_weak_identity he h1R hh_ne hmem hF_lp hf_lp hv_sol
      (φ.contDiff.of_le (by simp)) φ.hasCompactSupport φ.tsupport_subset
    have hshift : ∀ x ∈ closedBall x₀ r₁, x + h • e ∈ ball x₀ R := fun x hx ↦
      add_smul_mem_ball_of_mem_closedBall he hx hmem
    have hmeas_G1 : AEStronglyMeasurable G (volume.restrict (ball x₀ r₁)) :=
      hGm.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hmeas_ρ1 : AEStronglyMeasurable ρ (volume.restrict (ball x₀ r₁)) :=
      hρm.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hmeas_gv1 : AEStronglyMeasurable (∇ v) (volume.restrict (ball x₀ r₁)) :=
      (hgv_cont.mono hsub).aestronglyMeasurable measurableSet_ball
    have hmeas_D : AEStronglyMeasurable (fun x ↦ h⁻¹ • (∇ v (x + h • e) - ∇ v x))
        (volume.restrict (ball x₀ r₁)) :=
      (((hgv_cont.comp (continuousOn_id.add continuousOn_const)
        fun x hx ↦ hshift x (ball_subset_closedBall hx)).sub
        (hgv_cont.mono hsub)).const_smul h⁻¹).aestronglyMeasurable measurableSet_ball
    have hint_S0 : IntegrableOn (fun x ↦
        ⟪ρ x • metricPLaplaceDeriv p (G x) (∇ v x) (h⁻¹ • (∇ v (x + h • e) - ∇ v x)),
          ∇ (φ : _ → ℝ) x⟫_ℝ) (ball x₀ r₁) volume := by
      have hmeas_S0 : AEStronglyMeasurable (fun x ↦
          ρ x • metricPLaplaceDeriv p (G x) (∇ v x) (h⁻¹ • (∇ v (x + h • e) - ∇ v x)))
          (volume.restrict (ball x₀ r₁)) :=
        hmeas_ρ1.smul (aestronglyMeasurable_metricPLaplaceDeriv hmeas_G1 hmeas_gv1 hmeas_D)
      have hD_bd : ∃ K_D : ℝ, ∀ x ∈ ball x₀ r₁, ‖h⁻¹ • (∇ v (x + h • e) - ∇ v x)‖ ≤ K_D := by
        have hcont : ContinuousOn (fun x ↦ h⁻¹ • (∇ v (x + h • e) - ∇ v x)) (closedBall x₀ r₁) :=
          ((hgv_cont.comp (continuousOn_id.add continuousOn_const)
            hshift).sub (hgv_cont.mono (closedBall_subset_ball h1R))).const_smul h⁻¹
        obtain ⟨K_D, hKD⟩ := (isCompact_closedBall x₀ r₁).exists_bound_of_continuousOn hcont
        exact ⟨K_D, fun x hx ↦ hKD x (ball_subset_closedBall hx)⟩
      obtain ⟨K_D, hKD⟩ := hD_bd
      refine Integrable.mono' (integrableOn_const
          (C := M_ρ * ((1 + |p - 2|) * max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_G) *
            max K_D 0 * M_φ) (hs := measure_ball_lt_top.ne))
        (hmeas_S0.inner hφ_grad_cont.aestronglyMeasurable)
        ((ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun x hx ↦ ?_))
      have hxR : x ∈ ball x₀ R := hsub hx
      have hgv_ne : ∇ v x ≠ 0 := fun h0 ↦ by
        have := (hgv_b x hxR).1; rw [h0, norm_zero] at this; linarith
      have hq_lo : a ≤ ⟪G x (∇ v x), ∇ v x⟫_ℝ :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₀.le (hgv_b x hxR).1 2) hmG.le).trans
          (hGe x hxR _).1
      have hq_hi : ⟪G x (∇ v x), ∇ v x⟫_ℝ ≤ b :=
        (hGe x hxR _).2.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hgv_b x hxR).2 2) hMG0)
      have hr2 := (rpow_bounds_on_Icc ha hab ((p - 2) / 2) hq_lo hq_hi).2
      have h1 := abs_inner_metricPLaplaceDeriv_le (p := p) hmG (hGs x hxR)
        (fun ξ ↦ (hGe x hxR ξ).1) (fun ξ ↦ (hGe x hxR ξ).2) hgv_ne
        (h⁻¹ • (∇ v (x + h • e) - ∇ v x)) (∇ (φ : _ → ℝ) x)
      rw [Real.norm_eq_abs, inner_smul_left, conj_trivial, abs_mul,
        abs_of_pos (hmρ.trans_le (hρb x hxR).1)]
      calc ρ x * |⟪metricPLaplaceDeriv p (G x) (∇ v x) (h⁻¹ • (∇ v (x + h • e) - ∇ v x)),
              ∇ (φ : _ → ℝ) x⟫_ℝ|
          ≤ M_ρ * ((1 + |p - 2|) * ⟪G x (∇ v x), ∇ v x⟫_ℝ ^ ((p - 2) / 2) * M_G *
              ‖h⁻¹ • (∇ v (x + h • e) - ∇ v x)‖ * ‖∇ (φ : _ → ℝ) x‖) :=
            mul_le_mul (hρb x hxR).2 h1 (abs_nonneg _) hMρ0
        _ ≤ M_ρ * ((1 + |p - 2|) * max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_G *
              max K_D 0 * M_φ) := by
            have hK1 : ‖h⁻¹ • (∇ v (x + h • e) - ∇ v x)‖ ≤ max K_D 0 :=
              (hKD x hx).trans (le_max_left _ _)
            have hφ1 : ‖∇ (φ : _ → ℝ) x‖ ≤ M_φ := hM_φ x
            gcongr
        _ = M_ρ * ((1 + |p - 2|) * max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_G) *
              max K_D 0 * M_φ := by ring
    have hint_S2 : IntegrableOn (fun x ↦
        ⟪h⁻¹ • (ρ (x + h • e) • metricPLaplaceVec p (G (x + h • e)) (∇ v x) -
            ρ x • metricPLaplaceVec p (G x) (∇ v x)),
          ∇ (φ : _ → ℝ) x⟫_ℝ) (ball x₀ r₁) volume := by
      have hshift_b : ∀ x ∈ ball x₀ r₁, x + h • e ∈ ball x₀ R := fun x hx ↦
        hshift x (ball_subset_closedBall hx)
      have hρ_sh := aestronglyMeasurable_comp_add_right_ball hρm hshift_b
      have hG_sh := aestronglyMeasurable_comp_add_right_ball hGm hshift_b
      have hmeas_S2 : AEStronglyMeasurable (fun x ↦
          ⟪h⁻¹ • (ρ (x + h • e) • metricPLaplaceVec p (G (x + h • e)) (∇ v x) -
              ρ x • metricPLaplaceVec p (G x) (∇ v x)),
            ∇ (φ : _ → ℝ) x⟫_ℝ) (volume.restrict (ball x₀ r₁)) :=
        (((hρ_sh.smul (aestronglyMeasurable_metricPLaplaceVec (p := p) hG_sh hmeas_gv1)).sub
          (hmeas_ρ1.smul
            (aestronglyMeasurable_metricPLaplaceVec (p := p) hmeas_G1 hmeas_gv1))).const_smul
            h⁻¹).inner hφ_grad_cont.aestronglyMeasurable
      refine Integrable.mono' (integrableOn_const
          (C := |h|⁻¹ * (2 * (M_ρ * max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_G * M_v)) *
            M_φ) (hs := measure_ball_lt_top.ne)) hmeas_S2
        ((ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun x hx ↦ ?_))
      have hbd_pt : ∀ y ∈ ball x₀ R,
          ‖ρ y • metricPLaplaceVec p (G y) (∇ v x)‖ ≤
            M_ρ * max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_G * M_v := fun y hy ↦ by
        have hxR : x ∈ ball x₀ R := hsub hx
        have hq_lo : a ≤ ⟪G y (∇ v x), ∇ v x⟫_ℝ :=
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₀.le (hgv_b x hxR).1 2) hmG.le).trans
            (hGe y hy _).1
        have hq_hi : ⟪G y (∇ v x), ∇ v x⟫_ℝ ≤ b :=
          (hGe y hy _).2.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hgv_b x hxR).2 2) hMG0)
        have hr := (rpow_bounds_on_Icc ha hab ((p - 2) / 2) hq_lo hq_hi).2
        have hGop : ‖G y‖ ≤ M_G :=
          opNorm_le_of_isSymmetric_quadratic_le hmG hMG (hGs y hy)
            (fun ξ ↦ (hGe y hy ξ).1) (fun ξ ↦ (hGe y hy ξ).2)
        have hGξ : ‖G y (∇ v x)‖ ≤ M_G * M_v :=
          ((G y).le_opNorm _).trans (mul_le_mul hGop (hgv_b x hxR).2 (norm_nonneg _) hMG0)
        rw [metricPLaplaceVec_def, norm_smul, norm_smul,
          Real.norm_of_nonneg (hmρ.le.trans (hρb y hy).1),
          Real.norm_of_nonneg (Real.rpow_pos_of_pos (ha.trans_le hq_lo) _).le]
        calc ρ y * (⟪G y (∇ v x), ∇ v x⟫_ℝ ^ ((p - 2) / 2) * ‖G y (∇ v x)‖)
            ≤ M_ρ * (max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * (M_G * M_v)) :=
              mul_le_mul (hρb y hy).2 (mul_le_mul hr hGξ (norm_nonneg _) hR2)
                (mul_nonneg (Real.rpow_nonneg (ha.trans_le hq_lo).le _) (norm_nonneg _)) hMρ0
          _ = M_ρ * max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_G * M_v := by ring
      rw [Real.norm_eq_abs]
      calc |⟪h⁻¹ • (ρ (x + h • e) • metricPLaplaceVec p (G (x + h • e)) (∇ v x) -
              ρ x • metricPLaplaceVec p (G x) (∇ v x)), ∇ (φ : _ → ℝ) x⟫_ℝ|
          ≤ ‖h⁻¹ • (ρ (x + h • e) • metricPLaplaceVec p (G (x + h • e)) (∇ v x) -
              ρ x • metricPLaplaceVec p (G x) (∇ v x))‖ * ‖∇ (φ : _ → ℝ) x‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (|h|⁻¹ * (2 * (M_ρ * max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2)) * M_G * M_v))) *
              M_φ := by
            refine mul_le_mul ?_ (hM_φ x) (norm_nonneg _) (by positivity)
            rw [norm_smul, Real.norm_eq_abs, abs_inv]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc ‖ρ (x + h • e) • metricPLaplaceVec p (G (x + h • e)) (∇ v x) -
                    ρ x • metricPLaplaceVec p (G x) (∇ v x)‖
                ≤ ‖ρ (x + h • e) • metricPLaplaceVec p (G (x + h • e)) (∇ v x)‖ +
                    ‖ρ x • metricPLaplaceVec p (G x) (∇ v x)‖ := norm_sub_le _ _
              _ ≤ _ := by linarith [hbd_pt (x + h • e) (hshift_b x hx), hbd_pt x (hsub hx)]
    have hsplit_pt : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
        ⟪h⁻¹ • (F (x + h • e) - F x), ∇ (φ : _ → ℝ) x⟫_ℝ =
        (⟪ρ x • metricPLaplaceDeriv p (G x) (∇ v x) (h⁻¹ • (∇ v (x + h • e) - ∇ v x)),
            ∇ (φ : _ → ℝ) x⟫_ℝ +
          ⟪ρ (x + h • e) • h⁻¹ • (metricPLaplaceVec p (G (x + h • e)) (∇ v (x + h • e)) -
              metricPLaplaceVec p (G (x + h • e)) (∇ v x)) -
            ρ x • metricPLaplaceDeriv p (G x) (∇ v x) (h⁻¹ • (∇ v (x + h • e) - ∇ v x)),
            ∇ (φ : _ → ℝ) x⟫_ℝ) +
          ⟪h⁻¹ • (ρ (x + h • e) • metricPLaplaceVec p (G (x + h • e)) (∇ v x) -
              ρ x • metricPLaplaceVec p (G x) (∇ v x)),
            ∇ (φ : _ → ℝ) x⟫_ℝ := fun x ↦ by
      rw [← inner_add_left, ← inner_add_left]
      congr 1
      dsimp only [F]
      simp only [smul_sub, smul_comm (ρ (x + h • e)) h⁻¹]
      abel
    have hint_S10 : IntegrableOn (fun x ↦
        ⟪ρ (x + h • e) • h⁻¹ • (metricPLaplaceVec p (G (x + h • e)) (∇ v (x + h • e)) -
            metricPLaplaceVec p (G (x + h • e)) (∇ v x)) -
          ρ x • metricPLaplaceDeriv p (G x) (∇ v x) (h⁻¹ • (∇ v (x + h • e) - ∇ v x)),
          ∇ (φ : _ → ℝ) x⟫_ℝ) (ball x₀ r₁) volume :=
      ((hint_lhs.sub hint_S0).sub hint_S2).congr (Eventually.of_forall fun x ↦ by
        dsimp only [Pi.sub_apply]; linarith [hsplit_pt x])
    have hint_S01 : IntegrableOn (fun x ↦
        ⟪ρ x • metricPLaplaceDeriv p (G x) (∇ v x) (h⁻¹ • (∇ v (x + h • e) - ∇ v x)),
            ∇ (φ : _ → ℝ) x⟫_ℝ +
          ⟪ρ (x + h • e) • h⁻¹ • (metricPLaplaceVec p (G (x + h • e)) (∇ v (x + h • e)) -
              metricPLaplaceVec p (G (x + h • e)) (∇ v x)) -
            ρ x • metricPLaplaceDeriv p (G x) (∇ v x) (h⁻¹ • (∇ v (x + h • e) - ∇ v x)),
            ∇ (φ : _ → ℝ) x⟫_ℝ) (ball x₀ r₁) volume := Integrable.add hint_S0 hint_S10
    rw [← integral_add hint_S0 hint_S10, ← integral_add hint_S01 hint_S2]
    rw [← hweak_h]
    exact setIntegral_congr_fun measurableSet_ball fun x _ ↦ (hsplit_pt x).symm
  have heq_lim := tendsto_nhds_unique (hlimL.congr' hEq_ev) hlimR
  simp only [add_zero] at heq_lim
  have hsub_eq : energyFormH1 (fun x ↦ metricPLaplaceMatrix p (ρ x) (G x) (∇ v x)) 0 0 W_e
      (W1p.ofTestFunctionₗ volume Ω₁ 2 φ) =
      (∫ x in ball x₀ r₁, ⟪-(f x • e), ∇ (φ : _ → ℝ) x⟫_ℝ) -
        ∫ x in ball x₀ r₁,
          ⟪dρ x • metricPLaplaceVec p (G x) (∇ v x) +
              ρ x • metricPLaplaceMetricDeriv p (G x) (dG x) (∇ v x),
            ∇ (φ : _ → ℝ) x⟫_ℝ := by linarith
  rw [hsub_eq, ← integral_sub hint_limR hint_lim2]
  refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
  rw [← inner_sub_left]
  congr 1
  abel

end MainTheorem

end TauCeti.PDE

