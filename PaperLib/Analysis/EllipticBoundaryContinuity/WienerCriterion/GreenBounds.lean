/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundaryContinuity.WienerCriterion.CapacitaryPotential
public import TauCeti.Analysis.PDE.GreenFunction.Ball

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Converse
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Potential
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.Mollification
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Energy-Capacity Identity, Equilibrium Functional, and Green Bounds

This module proves the Dirichlet energy-capacity identity for finite unions of closed balls in the
unit ball of $\mathbb{R}^{m+3}$, establishes monotonicity and capacity bounds for the equilibrium
functional $L_F$, and derives the Green-Sobolev pairing identity along with pointwise off-$F$ and
ball-average capacity bounds for the capacitary potential $u_F$.

All declarations are proved under standard Lean axioms without axioms beyond `{propext,
Classical.choice,
Quot.sound}`.
-/

public section

noncomputable section

open Filter Metric Module Set TopologicalSpace MeasureTheory InnerProductSpace Laplacian
open scoped Convolution ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace
  Topology

namespace TauCeti.Wiener

section GreenBounds

private abbrev ESp (m : ℕ) := EuclideanSpace ℝ (Fin (m + 3))

variable {m : ℕ}

local instance instIsAddHaarMeasureVolumeRestrictTop :
    ((volume : Measure (EuclideanSpace ℝ (Fin (m + 3)))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin (m + 3)))) : Set _)).IsAddHaarMeasure := by
  rw [Opens.coe_top, Measure.restrict_univ]; infer_instance

/-! ### Section 1: Energy-Capacity Identity and Equilibrium Functional -/

private lemma quadratic_variation_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {u v : H} {t : ℝ} (ht : 0 < t)
    (hle : ⟪u, u⟫_ℝ ≤ ⟪u + t • v, u + t • v⟫_ℝ) : 0 ≤ 2 * ⟪u, v⟫_ℝ + t * ⟪v, v⟫_ℝ := by
  rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, real_inner_comm u v] at hle
  simp only [conj_trivial] at hle; exact nonneg_of_mul_nonneg_right (by linarith) ht

private lemma inner_self_le_of_orth {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u w : H} (horth : ⟪u, w - u⟫_ℝ = 0) : ⟪u, u⟫_ℝ ≤ ⟪w, w⟫_ℝ := by
  rw [inner_sub_right, sub_eq_zero, real_inner_comm, real_inner_self_eq_norm_sq] at horth
  have hnn := sq_nonneg ‖w - u‖
  rw [norm_sub_sq_real] at hnn
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; nlinarith

private lemma w1p_sub_value_ae {u v : W1p (volume : Measure (ESp m)) (unitBallOpen m) 2}
    {f g : ESp m → ℝ} (hu : W1p.value u =ᵐ[volume.restrict (ball 0 1)] f)
    (hv : W1p.value v =ᵐ[volume.restrict (ball 0 1)] g) :
    W1p.value (u - v) =ᵐ[volume.restrict (ball 0 1)] fun x => f x - g x := by
  have hsub : ⇑(W1p.value (u - v)) =ᵐ[volume.restrict (unitBallOpen m : Set _)]
      ⇑(W1p.value u) - ⇑(W1p.value v) := by
    simpa only [map_sub] using Lp.coeFn_sub (W1p.value u) (W1p.value v)
  filter_upwards [hsub, hu, hv] with x h1 h2 h3; rw [h1, Pi.sub_apply, h2, h3]

section Clamping

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]

private lemma norm_gradient_clamp_le {U : Opens E} (w : W1p mu U 2)
    {ε c : ℝ} (hε : 0 ≤ ε) (hc : 0 < c) :
    let hp : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
    let w₁ := W1p.posPartAbove hp hε w
    let w₂ := c⁻¹ • (w₁ - W1p.posPartAbove hp hc.le w₁)
    ‖W1p.gradient w₂‖ ≤ c⁻¹ * ‖W1p.gradient w‖ := by
  intro hp w₁ w₂
  have hsm : ⇑(W1p.gradient w₂) =ᵐ[mu.restrict (U : Set E)]
      c⁻¹ • ⇑(W1p.gradient (w₁ - W1p.posPartAbove hp hc.le w₁)) := by
    simpa only [w₂, map_smul] using
      Lp.coeFn_smul c⁻¹ (W1p.gradient (w₁ - W1p.posPartAbove hp hc.le w₁))
  have hsub : ⇑(W1p.gradient (w₁ - W1p.posPartAbove hp hc.le w₁)) =ᵐ[mu.restrict (U : Set E)]
      ⇑(W1p.gradient w₁) - ⇑(W1p.gradient (W1p.posPartAbove hp hc.le w₁)) := by
    simpa only [map_sub] using
      Lp.coeFn_sub (W1p.gradient w₁) (W1p.gradient (W1p.posPartAbove hp hc.le w₁))
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hsm, hsub, W1p.gradient_posPartAbove_ae hp hε w,
    W1p.gradient_posPartAbove_ae hp hc.le w₁] with x hxsm hxsub hgw1 hgw2
  rw [hxsm, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le),
    hxsub, Pi.sub_apply, hgw2]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hc.le)
  by_cases h1 : c < W1p.value w₁ x
  · rw [indicator_of_mem h1, sub_self, norm_zero]; exact norm_nonneg _
  · rw [indicator_of_notMem h1, sub_zero, hgw1]
    by_cases h2 : ε < W1p.value w x
    · rw [indicator_of_mem h2]
    · rw [indicator_of_notMem h2, norm_zero]; exact norm_nonneg _

private lemma norm_gradient_min_one_le {U : Opens E} (u : W1p mu U 2) {s : ℝ} (hs : 0 ≤ s) :
    let hp : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
    let u_s := s • u
    ‖W1p.gradient (u_s - W1p.posPartAbove hp zero_le_one u_s)‖ ≤ s * ‖W1p.gradient u‖ := by
  intro hp u_s
  have hsub : ⇑(W1p.gradient (u_s - W1p.posPartAbove hp zero_le_one u_s))
      =ᵐ[mu.restrict (U : Set E)]
      ⇑(W1p.gradient u_s) - ⇑(W1p.gradient (W1p.posPartAbove hp zero_le_one u_s)) := by
    simpa only [map_sub] using
      Lp.coeFn_sub (W1p.gradient u_s) (W1p.gradient (W1p.posPartAbove hp zero_le_one u_s))
  have hsm : ⇑(W1p.gradient u_s) =ᵐ[mu.restrict (U : Set E)] s • ⇑(W1p.gradient u) := by
    simpa only [u_s, map_smul] using Lp.coeFn_smul s (W1p.gradient u)
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hsub, hsm, W1p.gradient_posPartAbove_ae hp zero_le_one u_s] with x h1 h2 h3
  rw [h1, Pi.sub_apply, h3]
  by_cases hgt : 1 < W1p.value u_s x
  · rw [indicator_of_mem hgt, sub_self, norm_zero]; exact mul_nonneg hs (norm_nonneg _)
  · rw [indicator_of_notMem hgt, sub_zero, h2, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hs]

private lemma norm_gradient_ofTestFunctionₗ_sq_eq_integral {U : Opens E} (φ : 𝓓(U, ℝ)) :
    ‖W1p.gradient (W1p.ofTestFunctionₗ mu U 2 φ)‖ ^ 2 = ∫ x, ‖fderiv ℝ (φ : E → ℝ) x‖ ^ 2 ∂mu := by
  rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  refine (integral_congr_ae ?_).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_)
  · filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) (Omega := U) 2 φ] with x hx
    rw [W1p.gradient_ofTestFunctionₗ, hx, norm_gradient_eq_norm_fderiv]
  · rw [fderiv_of_notMem_tsupport ℝ fun hm => hx (φ.tsupport_subset hm), norm_zero,
      zero_pow two_ne_zero]

private lemma value_clamp_ae {U : Opens E} {w : W1p mu U 2}
    {g : E → ℝ} (hw : W1p.value w =ᵐ[mu.restrict (U : Set E)] g)
    {ε c : ℝ} (hε : 0 ≤ ε) (hc : 0 < c) :
    let hp : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
    let w₁ := W1p.posPartAbove hp hε w
    let w₂ := c⁻¹ • (w₁ - W1p.posPartAbove hp hc.le w₁)
    W1p.value w₂ =ᵐ[mu.restrict (U : Set E)]
      fun x => c⁻¹ * (max (g x - ε) 0 - max (max (g x - ε) 0 - c) 0) := by
  intro hp w₁ w₂
  have hsm : ⇑(W1p.value w₂) =ᵐ[mu.restrict (U : Set E)]
      c⁻¹ • ⇑(W1p.value (w₁ - W1p.posPartAbove hp hc.le w₁)) := by
    simpa only [w₂, map_smul] using
      Lp.coeFn_smul c⁻¹ (W1p.value (w₁ - W1p.posPartAbove hp hc.le w₁))
  have hsub : ⇑(W1p.value (w₁ - W1p.posPartAbove hp hc.le w₁)) =ᵐ[mu.restrict (U : Set E)]
      ⇑(W1p.value w₁) - ⇑(W1p.value (W1p.posPartAbove hp hc.le w₁)) := by
    simpa only [map_sub] using
      Lp.coeFn_sub (W1p.value w₁) (W1p.value (W1p.posPartAbove hp hc.le w₁))
  filter_upwards [hsm, hsub, W1p.value_posPartAbove_ae hp hε w,
    W1p.value_posPartAbove_ae hp hc.le w₁, hw] with x h1 h2 h3 h4 h5
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.sub_apply, h4]; dsimp only [w₁]; rw [h3, h5]

private lemma mollify_w1p0_norm_fderiv_le {U : Opens E} (w : W1p0 mu U 2) (gExt : E → ℝ)
    (hgExt_mem : MemLp gExt 2 (mu.restrict ((⊤ : Opens E) : Set E)))
    (hwTop_ae : W1p.value (W1p0.extendByZeroL le_top w : W1p mu ⊤ 2)
      =ᵐ[mu.restrict ((⊤ : Opens E) : Set E)] gExt)
    (phi : ContDiffBump (0 : E)) (ψTop : 𝓓((⊤ : Opens E), ℝ))
    (hψTop : (ψTop : E → ℝ) = phi.normed (mu.restrict ((⊤ : Opens E) : Set E))
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, mu.restrict ((⊤ : Opens E) : Set E)] gExt) :
    ∫ x, ‖fderiv ℝ (ψTop : E → ℝ) x‖ ^ 2 ∂mu ≤ ‖W1p.gradient (w : W1p mu U 2)‖ ^ 2 := by
  have hp2 : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  let wTop : W1p mu (⊤ : Opens E) 2 := (W1p0.extendByZeroL le_top w : W1p mu ⊤ 2)
  let wMoll : W1p mu (⊤ : Opens E) 2 := W1p.normedBumpL hp2 phi wTop
  have hwMoll_eq : wMoll = W1p.ofTestFunctionₗ mu ⊤ 2 ψTop := by
    refine W1p.ext_value (Lp.ext ?_)
    rw [W1p.value_normedBumpL, W1p.value_ofTestFunctionₗ,
      show W1p.value wTop = hgExt_mem.toLp gExt from
        Lp.ext (hwTop_ae.trans hgExt_mem.coeFn_toLp.symm)]
    filter_upwards [TauCeti.normedBumpLp_ae_eq_convolution hp2 phi hgExt_mem,
      testFunctionLp_apply_ae (mu := mu) (Omega := (⊤ : Opens E)) 2 ψTop] with x h1 h2
    rw [h1, h2, hψTop]
  rw [← norm_gradient_ofTestFunctionₗ_sq_eq_integral ψTop, ← hwMoll_eq, W1p.gradient_normedBumpL]
  have hcontr : ‖TauCeti.normedBumpLp hp2 phi (mu.restrict ((⊤ : Opens E) : Set E))
      (W1p.gradient wTop)‖ ≤ ‖W1p.gradient (w : W1p mu U 2)‖ := by
    rw [← W1p0.norm_gradient_extendByZeroL le_top w]
    simpa only [one_mul] using
      ContinuousLinearMap.le_of_opNorm_le _ (TauCeti.norm_normedBumpLp_le_one hp2 phi) _
  exact pow_le_pow_left₀ (norm_nonneg _) hcontr 2

/-- Epsilon-regularized capacity upper bound for `w ∈ W^{1,2}_0(B₁)` represented by `g`. -/
private lemma dirichletCapacity_le_energy_eps
    {F : Set E} (hF : IsCompact F) (hF_sub : F ⊆ ball (0 : E) 1)
    {w : W1p0 mu ⟨ball (0 : E) 1, isOpen_ball⟩ 2}
    {g : E → ℝ} (hg : ContinuousOn g (closedBall 0 1))
    (hg0 : ∀ x ∈ sphere (0 : E) 1, g x = 0) (hg1 : ∀ x ∈ F, 1 ≤ g x)
    (hw : W1p.value (w : W1p mu ⟨ball (0 : E) 1, isOpen_ball⟩ 2) =ᵐ[mu.restrict (ball 0 1)] g)
    {ε : ℝ} (hε : 0 < ε) (hε4 : ε < 1 / 4) :
    MeasureTheory.dirichletCapacity mu F ⟨ball (0 : E) 1, isOpen_ball⟩ ≤
      ENNReal.ofReal ((1 - 2 * ε)⁻¹ ^ 2 *
        ‖W1p.gradient (w : W1p mu ⟨ball (0 : E) 1, isOpen_ball⟩ 2)‖ ^ 2) := by
  classical
  let B : Opens E := ⟨ball (0 : E) 1, isOpen_ball⟩
  set c : ℝ := 1 - 2 * ε
  have hc : 0 < c := by linarith only [hε4]
  have hp2 : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  let w₁ : W1p mu B 2 := W1p.posPartAbove hp2 hε.le (w : W1p mu B 2)
  have hw₁_mem : w₁ ∈ w1p0Submodule mu B 2 :=
      W1p.posPartAbove_mem_w1p0Submodule hp2 hε.le w.property
  let w₂_raw : W1p mu B 2 := w₁ - W1p.posPartAbove hp2 hc.le w₁
  let w₂ : W1p0 mu B 2 :=
    ⟨c⁻¹ • w₂_raw, (w1p0Submodule mu B 2).smul_mem c⁻¹
      ((w1p0Submodule mu B 2).sub_mem hw₁_mem
        (W1p.posPartAbove_mem_w1p0Submodule hp2 hc.le hw₁_mem))⟩
  have hgrad_w₂_le : ‖W1p.gradient (w₂ : W1p mu B 2)‖ ≤
      c⁻¹ * ‖W1p.gradient (w : W1p mu B 2)‖ := norm_gradient_clamp_le (w : W1p mu B 2) hε.le hc
  let g₂ : E → ℝ := fun x => c⁻¹ * (max (g x - ε) 0 - max (max (g x - ε) 0 - c) 0)
  have hw₂_ae : W1p.value (w₂ : W1p mu B 2) =ᵐ[mu.restrict (ball 0 1)] g₂ :=
    value_clamp_ae (w := (w : W1p mu B 2)) hw hε.le hc
  obtain ⟨Kε, hKε_cpt, hKε_sup, hKε_sub⟩ :=
    TauCeti.exists_isCompact_inter_preimage_Ici_subset_subset (U := ball (0 : E) 1)
      isBounded_ball (by simpa [closure_ball (0 : E) one_ne_zero] using hg)
      (fun x hx => hg0 x (by rwa [frontier_ball (0 : E) one_ne_zero] at hx)) hε
  let Vε : Set E := ball 0 1 ∩ g ⁻¹' Ioi (1 - ε)
  have hVε_open : IsOpen Vε :=
    (hg.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball isOpen_Ioi
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := hKε_cpt.exists_thickening_subset_open isOpen_ball hKε_sub
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := hF.exists_thickening_subset_open hVε_open
    fun x hx => ⟨hF_sub hx, by change 1 - ε < g x; linarith only [hε, hg1 x hx]⟩
  set r : ℝ := min r₁ r₂ / 2
  have hr : 0 < r := half_pos (lt_min hr₁ hr₂)
  let phi : ContDiffBump (0 : E) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let gExt : E → ℝ := Kε.indicator g₂
  have hgExt_mem : MemLp gExt 2 (mu.restrict ((⊤ : Opens E) : Set E)) := by
    have hg1_cont : ContinuousOn (fun x => max (g x - ε) 0) (closedBall 0 1) :=
      (hg.sub continuousOn_const).sup continuousOn_const
    have hg₂_cont : ContinuousOn g₂ (closedBall 0 1) :=
      continuousOn_const.mul
        (hg1_cont.sub ((hg1_cont.sub continuousOn_const).sup continuousOn_const))
    rw [Opens.coe_top, Measure.restrict_univ]
    exact (memLp_indicator_iff_restrict hKε_cpt.isClosed.measurableSet.nullMeasurableSet).mpr
      ((hg₂_cont.mono (hKε_sub.trans ball_subset_closedBall)).memLp_restrict_of_subset_isCompact
        hKε_cpt hKε_cpt.isClosed.measurableSet subset_rfl 2)
  have hwTop_val_ae : W1p.value (W1p0.extendByZeroL le_top w₂ : W1p mu ⊤ 2)
      =ᵐ[mu.restrict ((⊤ : Opens E) : Set E)] gExt := by
    rw [W1p0.value_extendByZeroL]
    have h1 := coeFn_extendByZeroLpₗᵢ ℝ (μ := mu) isOpen_ball.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (le_top : B ≤ ⊤)) (W1p.value (w₂ : W1p mu B 2))
    have h2 : ∀ᵐ x ∂mu.restrict ((⊤ : Opens E) : Set E),
        x ∈ ball (0 : E) 1 → W1p.value (w₂ : W1p mu B 2) x = g₂ x := by
      rw [Opens.coe_top, Measure.restrict_univ]
      exact (ae_restrict_iff' isOpen_ball.measurableSet).mp hw₂_ae
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1]; dsimp only [gExt]
    by_cases hxB : x ∈ ball (0 : E) 1
    · rw [Set.indicator_of_mem hxB, hx2 hxB]
      by_cases hxK : x ∈ Kε
      · rw [Set.indicator_of_mem hxK]
      · rw [Set.indicator_of_notMem hxK]
        have hlt : g x < ε := not_le.mp fun h => hxK (hKε_sup ⟨hxB, h⟩)
        simp only [g₂, max_eq_right (by linarith only [hlt] : g x - ε ≤ 0),
          max_eq_right (by linarith only [hc] : (0 : ℝ) - c ≤ 0), sub_self, mul_zero]
    · rw [Set.indicator_of_notMem hxB, Set.indicator_of_notMem fun hxK => hxB (hKε_sub hxK)]
  let ψ_fun : E → ℝ := phi.normed mu ⋆[ContinuousLinearMap.lsmul ℝ ℝ, mu] gExt
  have hψ_smooth : ContDiff ℝ ∞ ψ_fun :=
    phi.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      phi.contDiff_normed (by
        rw [Opens.coe_top, Measure.restrict_univ] at hgExt_mem
        exact hgExt_mem.locallyIntegrable (by norm_num))
  have hψ_cpt : HasCompactSupport ψ_fun :=
    phi.hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ)
      (HasCompactSupport.intro hKε_cpt fun x hx => Set.indicator_of_notMem hx _)
  have hψ_supp : tsupport ψ_fun ⊆ ball 0 1 := by
    have hsupp : Function.support ψ_fun ⊆ thickening r Kε :=
      (support_convolution_subset _).trans fun x hx => by
        obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_add.mp hx
        rw [phi.support_normed_eq, mem_ball_zero_iff] at hy
        refine mem_thickening_iff.mpr ⟨z, by_contra fun h => hz (Set.indicator_of_notMem h _), ?_⟩
        simpa [dist_eq_norm] using hy
    exact ((closure_mono hsupp).trans (closure_thickening_subset_cthickening r Kε)).trans
      ((cthickening_subset_thickening' hr₁
        (by dsimp only [r]; linarith only [min_le_left r₁ r₂, hr₁]) Kε).trans hr₁_sub)
  let ψ : 𝓓(B, ℝ) := ⟨ψ_fun, hψ_smooth, hψ_cpt, hψ_supp⟩
  have hψ_ge : ∀ x ∈ F, 1 ≤ ψ x := fun x hxF => by
    change 1 ≤ (phi.normed mu ⋆[ContinuousLinearMap.lsmul ℝ ℝ, mu] gExt) x
    rw [convolution_def]
    have heq1 : ∫ t, phi.normed mu t * gExt (x - t) ∂mu = ∫ t, phi.normed mu t ∂mu := by
      refine integral_congr_ae (.of_forall fun t => ?_)
      by_cases ht : ‖t‖ < r
      · have hxt_V := hr₂_sub (mem_thickening_iff.mpr ⟨x, hxF, by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
          exact ht.trans_le (by dsimp only [r]; linarith only [min_le_right r₁ r₂, hr₂])⟩)
        have hgt : 1 - ε < g (x - t) := hxt_V.2
        have hxt_K : x - t ∈ Kε :=
          hKε_sup ⟨hxt_V.1, by change ε ≤ g (x - t); linarith only [hε4, hgt]⟩
        have hge : c ≤ g (x - t) - ε := by dsimp only [c]; linarith only [hgt]
        have hg2_one : g₂ (x - t) = 1 := by
          simp only [g₂, max_eq_left (hc.le.trans hge), max_eq_left (sub_nonneg.mpr hge)]
          field_simp [hc.ne']; ring
        simp [gExt, Set.indicator_of_mem hxt_K, hg2_one]
      · have h0 : phi.normed mu t = 0 := by_contra fun hne => by
          have hmem : t ∈ Function.support (phi.normed mu) := hne
          rw [phi.support_normed_eq, mem_ball_zero_iff] at hmem; exact ht hmem
        simp [h0]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]; rw [heq1, phi.integral_normed]
  let ψTop : 𝓓((⊤ : Opens E), ℝ) := ⟨ψ_fun, hψ_smooth, hψ_cpt, subset_univ _⟩
  refine (MeasureTheory.dirichletCapacity_le_of_testFunction ψ hψ_ge).trans ?_
  rw [setLIntegral_enorm_fderiv_sq_eq_ofReal_integral mu ψ]
  apply ENNReal.ofReal_le_ofReal
  have hmoll : ∫ x, ‖fderiv ℝ (ψTop : E → ℝ) x‖ ^ 2 ∂mu ≤ ‖W1p.gradient (w₂ : W1p mu B 2)‖ ^ 2 :=
    mollify_w1p0_norm_fderiv_le w₂ gExt hgExt_mem hwTop_val_ae phi ψTop
      (by simp only [Opens.coe_top, Measure.restrict_univ]; rfl)
  refine hmoll.trans ?_
  calc ‖W1p.gradient (w₂ : W1p mu B 2)‖ ^ 2
      ≤ (c⁻¹ * ‖W1p.gradient (w : W1p mu B 2)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hgrad_w₂_le 2
    _ = c⁻¹ ^ 2 * ‖W1p.gradient (w : W1p mu B 2)‖ ^ 2 := mul_pow _ _ 2

end Clamping

private lemma testFun_eq_zero_on_sphere (φ : 𝓓(unitBallOpen m, ℝ)) {x : ESp m}
    (hx : x ∈ sphere (0 : ESp m) 1) : φ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun hm => by
    have := mem_ball_zero_iff.mp (φ.tsupport_subset hm)
    rw [mem_sphere_zero_iff_norm] at hx; linarith

private lemma dirichletCapacity_le_energy_of_w1p0_continuousOn
    {F : Set (ESp m)} (hF : IsCompact F) (hF_sub : F ⊆ ball 0 1)
    {w : W1p0 (volume : Measure (ESp m)) (unitBallOpen m) 2}
    {g : ESp m → ℝ} (hg : ContinuousOn g (closedBall 0 1))
    (hg0 : ∀ x ∈ sphere (0 : ESp m) 1, g x = 0) (hg1 : ∀ x ∈ F, 1 ≤ g x)
    (hw : W1p.value (w : W1p volume (unitBallOpen m) 2) =ᵐ[volume.restrict (ball 0 1)] g) :
    MeasureTheory.dirichletCapacity (volume : Measure (ESp m)) F (unitBallOpen m) ≤
      ENNReal.ofReal (TauCeti.PDE.energyFormH1 (fun _ => 1) 0 0
        (w : W1p volume (unitBallOpen m) 2) (w : W1p volume (unitBallOpen m) 2)) := by
  rw [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq]
  let E_w : ℝ := ‖W1p.gradient (w : W1p volume (unitBallOpen m) 2)‖ ^ 2
  have htend : Tendsto (fun ε : ℝ => ENNReal.ofReal ((1 - 2 * ε)⁻¹ ^ 2 * E_w))
      (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal ((1 - 2 * 0)⁻¹ ^ 2 * E_w))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      (((((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).inv₀
        (by norm_num)).pow 2).mul continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds)
  simp only [mul_zero, sub_zero, inv_one, one_pow, one_mul] at htend
  exact ge_of_tendsto htend
    (eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4))
      fun ε hε => dirichletCapacity_le_energy_eps hF hF_sub hg hg0 hg1 hw hε.1 hε.2)

/-- Orthogonality of `D.uSob` to any `v ∈ W^{1,2}(B₁)` with continuous representative `g` vanishing
on `closedBallUnion s` and `sphere 0 1`. -/
private lemma CapacitaryPotential.energyFormH1_eq_zero_of_continuousOn
    {s : Finset (ESp m × ℝ)} (D : CapacitaryPotential m s)
    {v : W1p (volume : Measure (ESp m)) (unitBallOpen m) 2} {g : ESp m → ℝ}
    (hg : ContinuousOn g (closedBall 0 1))
    (hgF : ∀ x ∈ closedBallUnion s, g x = 0) (hgS : ∀ x ∈ sphere (0 : ESp m) 1, g x = 0)
    (hv : W1p.value v =ᵐ[volume.restrict (ball 0 1)] g) :
    TauCeti.PDE.energyFormH1 (fun _ => 1) 0 0
      (D.uSob : W1p volume (unitBallOpen m) 2) v = 0 := by
  let U : Opens (ESp m) := ⟨ball 0 1 \ closedBallUnion s,
    isOpen_ball.sdiff (isCompact_closedBallUnion s).isClosed⟩
  have hUsub : (U : Set (ESp m)) ⊆ (unitBallOpen m : Set (ESp m)) := sdiff_subset
  have hUB : U ≤ unitBallOpen m := hUsub
  have hcl : closure (U : Set (ESp m)) ⊆ closedBall 0 1 :=
    closure_minimal (hUsub.trans ball_subset_closedBall) isClosed_closedBall
  have hres : W1p.restrictL hUB v ∈ w1p0Submodule volume U 2 := by
    refine W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num)
      (isBounded_ball.subset hUsub) (hg.mono hcl) (fun x hx => ?_) ?_
    · by_cases hxF : x ∈ closedBallUnion s
      · exact hgF x hxF
      · refine hgS x (mem_sphere_zero_iff_norm.mpr ?_)
        rcases (mem_closedBall_zero_iff.mp (hcl hx.1)).eq_or_lt with h1 | hlt
        · exact h1
        · exact absurd ⟨mem_ball_zero_iff.mpr hlt, hxF⟩
            fun h => hx.2 (U.isOpen.interior_eq.symm ▸ h)
    · exact (W1p.value_restrictL_ae (mu := volume) (p := 2) hUB v).trans
        (hv.filter_mono (ae_mono (Measure.restrict_mono hUsub le_rfl)))
  have hU_zero := D.weak_harmonic_compl hUB ⟨_, hres⟩
  rw [TauCeti.PDE.energyFormH1_one_zero_zero_apply] at hU_zero ⊢
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    (unitBallOpen m).isOpen.measurableSet.nullMeasurableSet hUsub (by
      filter_upwards [(ae_restrict_iff' isOpen_ball.measurableSet).mp D.gradient_ae_zero_on]
        with x hgx hx
      rw [hgx hx.1 (by_contra fun h => hx.2 ⟨hx.1, h⟩)]; simp)]
  refine (integral_congr_ae ?_).trans hU_zero
  filter_upwards [W1p.gradient_restrictL_ae (mu := volume) (p := 2) hUB v,
    W1p.gradient_restrictL_ae (mu := volume) (p := 2) hUB
      (D.uSob : W1p volume (unitBallOpen m) 2)] with x h1 h2
  rw [h1, h2]

private lemma CapacitaryPotential.energy_eq_dirichletCapacity
    {s : Finset (ESp m × ℝ)} (hs : isFiniteClosedBallUnionIn s (ball 0 1))
    (D : CapacitaryPotential m s) :
    ENNReal.ofReal (TauCeti.PDE.energyFormH1 (fun _ => 1) 0 0
      (D.uSob : W1p volume (unitBallOpen m) 2) (D.uSob : W1p volume (unitBallOpen m) 2)) =
      MeasureTheory.dirichletCapacity (volume : Measure (ESp m))
        (closedBallUnion s) (unitBallOpen m) := by
  refine le_antisymm ?_
    (dirichletCapacity_le_energy_of_w1p0_continuousOn (isCompact_closedBallUnion s)
      (closedBallUnion_subset hs) D.continuousOn_closedBall D.eq_zero_on_sphere
      (fun x hx => (D.eq_one_on x hx).ge) D.value_ae)
  rw [MeasureTheory.dirichletCapacity_def]
  refine le_sInf ?_
  rintro c ⟨φ, hφ, rfl⟩
  rw [setLIntegral_enorm_fderiv_sq_eq_ofReal_integral volume φ]
  apply ENNReal.ofReal_le_ofReal
  have htend : Tendsto (fun δ : ℝ => (1 + δ) ^ 2 * ∫ x, ‖fderiv ℝ (φ : ESp m → ℝ) x‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 + 0) ^ 2 * ∫ x, ‖fderiv ℝ (φ : ESp m → ℝ) x‖ ^ 2)) :=
    (((continuous_const.add continuous_id).pow 2).mul
      continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simp only [add_zero, one_pow, one_mul] at htend
  refine ge_of_tendsto htend (eventually_of_mem self_mem_nhdsWithin fun δ hδ => ?_)
  rw [mem_Ioi] at hδ
  have hp2 : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  let φSob : W1p volume (unitBallOpen m) 2 := W1p.ofTestFunctionₗ volume (unitBallOpen m) 2 φ
  let φ_δ : W1p volume (unitBallOpen m) 2 := (1 + δ) • φSob
  let w : W1p volume (unitBallOpen m) 2 := φ_δ - W1p.posPartAbove hp2 zero_le_one φ_δ
  have hw_ae : W1p.value w =ᵐ[volume.restrict (ball 0 1)] fun x => min ((1 + δ) * φ x) 1 := by
    have hsub : ⇑(W1p.value w) =ᵐ[volume.restrict (unitBallOpen m : Set _)]
        ⇑(W1p.value φ_δ) - ⇑(W1p.value (W1p.posPartAbove hp2 zero_le_one φ_δ)) := by
      simpa only [w, map_sub] using
        Lp.coeFn_sub (W1p.value φ_δ) (W1p.value (W1p.posPartAbove hp2 zero_le_one φ_δ))
    have hsm : ⇑(W1p.value φ_δ) =ᵐ[volume.restrict (unitBallOpen m : Set _)]
        (1 + δ) • ⇑(W1p.value φSob) := by
      simpa only [φ_δ, map_smul] using Lp.coeFn_smul (1 + δ) (W1p.value φSob)
    filter_upwards [hsub, hsm, W1p.value_posPartAbove_ae hp2 zero_le_one φ_δ,
      W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := unitBallOpen m) (p := 2) φ]
      with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h3, h2, Pi.smul_apply, smul_eq_mul, h4]
    by_cases hle : (1 + δ) * φ x ≤ 1
    · rw [max_eq_right (sub_nonpos.mpr hle), sub_zero, min_eq_left hle]
    · push Not at hle; rw [max_eq_left (sub_nonneg.mpr hle.le), min_eq_right hle.le]; ring
  have horth : TauCeti.PDE.energyFormH1 (fun _ => 1) 0 0
      (D.uSob : W1p volume (unitBallOpen m) 2)
      (w - (D.uSob : W1p volume (unitBallOpen m) 2)) = 0 :=
    D.energyFormH1_eq_zero_of_continuousOn (g := fun x => min ((1 + δ) * φ x) 1 - D.u x)
      ((((continuous_const.mul φ.contDiff.continuous).min continuous_const).continuousOn).sub
        D.continuousOn_closedBall)
      (fun x hx => by rw [min_eq_right (by nlinarith [hφ x hx]), D.eq_one_on x hx, sub_self])
      (fun x hx => by
        rw [testFun_eq_zero_on_sphere φ hx, mul_zero, min_eq_left zero_le_one,
          D.eq_zero_on_sphere x hx, sub_self])
      (w1p_sub_value_ae hw_ae D.value_ae)
  have hEu_le_Ew : TauCeti.PDE.energyFormH1 (fun _ => 1) 0 0
      (D.uSob : W1p volume (unitBallOpen m) 2) (D.uSob : W1p volume (unitBallOpen m) 2) ≤
      TauCeti.PDE.energyFormH1 (fun _ => 1) 0 0 w w := by
    simp only [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner] at horth ⊢
    have hdiff : W1p.gradient (w - (D.uSob : W1p volume (unitBallOpen m) 2)) =
        W1p.gradient w - W1p.gradient (D.uSob : W1p volume (unitBallOpen m) 2) := by
      simp only [map_sub]
    rw [hdiff] at horth; exact inner_self_le_of_orth horth
  refine hEu_le_Ew.trans ?_
  rw [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq,
    ← norm_gradient_ofTestFunctionₗ_sq_eq_integral φ]
  have hgrad_le : ‖W1p.gradient w‖ ≤ (1 + δ) * ‖W1p.gradient φSob‖ :=
    norm_gradient_min_one_le φSob (by linarith)
  nlinarith [norm_nonneg (W1p.gradient w),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + δ) (norm_nonneg (W1p.gradient φSob)),
    mul_pow (1 + δ) ‖W1p.gradient φSob‖ 2]

/-- The equilibrium functional `L_F(ψ) := ∫_{B₁} ⟪∇u_F, ∇ψ⟫` on test functions `ψ ∈ 𝓓(B₁, ℝ)`. -/
@[expose] def CapacitaryPotential.equilFun {s : Finset (EuclideanSpace ℝ (Fin (m + 3)) × ℝ)}
    (D : CapacitaryPotential m s) (ψ : 𝓓(unitBallOpen m, ℝ)) : ℝ :=
  TauCeti.PDE.energyFormH1 (fun _ => 1) 0 0
    (D.uSob : W1p volume (unitBallOpen m) 2)
    (W1p.ofTestFunctionₗ volume (unitBallOpen m) 2 ψ)

@[simp] theorem CapacitaryPotential.equilFun_add {s : Finset (EuclideanSpace ℝ (Fin (m + 3)) × ℝ)}
    (D : CapacitaryPotential m s) (ψ₁ ψ₂ : 𝓓(unitBallOpen m, ℝ)) :
    D.equilFun (ψ₁ + ψ₂) = D.equilFun ψ₁ + D.equilFun ψ₂ := by
  simp only [equilFun, TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner, map_add, inner_add_right]

@[simp] theorem CapacitaryPotential.equilFun_smul {s : Finset (EuclideanSpace ℝ (Fin (m + 3)) × ℝ)}
    (D : CapacitaryPotential m s) (c : ℝ) (ψ : 𝓓(unitBallOpen m, ℝ)) :
    D.equilFun (c • ψ) = c * D.equilFun ψ := by
  simp only [equilFun, TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner, map_smul, inner_smul_right]

@[simp] theorem CapacitaryPotential.equilFun_sub {s : Finset (EuclideanSpace ℝ (Fin (m + 3)) × ℝ)}
    (D : CapacitaryPotential m s) (ψ₁ ψ₂ : 𝓓(unitBallOpen m, ℝ)) :
    D.equilFun (ψ₁ - ψ₂) = D.equilFun ψ₁ - D.equilFun ψ₂ := by
  simp only [equilFun, TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner, map_sub, inner_sub_right]

private lemma CapacitaryPotential.equilFun_nonneg {s : Finset (ESp m × ℝ)}
    (hs : isFiniteClosedBallUnionIn s (ball 0 1)) (D : CapacitaryPotential m s)
    {ψ : 𝓓(unitBallOpen m, ℝ)} (hψ : ∀ x, 0 ≤ ψ x) : 0 ≤ D.equilFun ψ := by
  have hE_eq := D.energy_eq_dirichletCapacity hs
  let ψSob : W1p volume (unitBallOpen m) 2 := W1p.ofTestFunctionₗ volume (unitBallOpen m) 2 ψ
  let eψ : ℝ := ⟪W1p.gradient ψSob, W1p.gradient ψSob⟫_ℝ
  suffices ht : ∀ t : ℝ, 0 < t → 0 ≤ 2 * D.equilFun ψ + t * eψ by
    have htend : Tendsto (fun t : ℝ => 2 * D.equilFun ψ + t * eψ)
        (𝓝[>] (0 : ℝ)) (𝓝 (2 * D.equilFun ψ + 0 * eψ)) :=
      (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    simp only [zero_mul, add_zero] at htend
    linarith [ge_of_tendsto htend (eventually_of_mem self_mem_nhdsWithin ht)]
  intro t ht
  let w : W1p0 volume (unitBallOpen m) 2 :=
    D.uSob + t • ⟨ψSob, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩
  have hw_ae : W1p.value (w : W1p volume (unitBallOpen m) 2) =ᵐ[volume.restrict (ball 0 1)]
      fun x => D.u x + t * ψ x := by
    have hadd : ⇑(W1p.value (w : W1p volume (unitBallOpen m) 2)) =ᵐ[
        volume.restrict (unitBallOpen m : Set _)]
        ⇑(W1p.value (D.uSob : W1p volume (unitBallOpen m) 2)) + ⇑(W1p.value (t • ψSob)) := by
      simpa only [w, Submodule.coe_add, Submodule.coe_smul, map_add] using
        Lp.coeFn_add (W1p.value (D.uSob : W1p volume (unitBallOpen m) 2)) (W1p.value (t • ψSob))
    have hsm : ⇑(W1p.value (t • ψSob)) =ᵐ[volume.restrict (unitBallOpen m : Set _)]
        t • ⇑(W1p.value ψSob) := by
      simpa only [map_smul] using Lp.coeFn_smul t (W1p.value ψSob)
    filter_upwards [hadd, hsm, D.value_ae,
      W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := unitBallOpen m) (p := 2) ψ]
      with x h1 h2 h3 h4
    rw [h1, Pi.add_apply, h3, h2, Pi.smul_apply, smul_eq_mul, h4]
  have hle_enn := dirichletCapacity_le_energy_of_w1p0_continuousOn (isCompact_closedBallUnion s)
    (closedBallUnion_subset hs) (w := w) (g := fun x => D.u x + t * ψ x)
    (D.continuousOn_closedBall.add (continuousOn_const.mul ψ.contDiff.continuous.continuousOn))
    (fun x hx => by
      rw [D.eq_zero_on_sphere x hx, testFun_eq_zero_on_sphere ψ hx, mul_zero, add_zero])
    (fun x hx => by rw [D.eq_one_on x hx]; linarith [mul_nonneg ht.le (hψ x)]) hw_ae
  rw [← hE_eq] at hle_enn
  have hle := (ENNReal.ofReal_le_ofReal_iff (by
    rw [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq]
    exact sq_nonneg _)).mp hle_enn
  simp only [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner] at hle
  have hgrad_w : W1p.gradient (w : W1p volume (unitBallOpen m) 2) =
      W1p.gradient (D.uSob : W1p volume (unitBallOpen m) 2) + t • W1p.gradient ψSob := by
    change W1p.gradient ((D.uSob : W1p volume (unitBallOpen m) 2) + t • ψSob) = _
    simp only [map_add, map_smul]
  rw [hgrad_w] at hle
  have hL : D.equilFun ψ =
      ⟪W1p.gradient (D.uSob : W1p volume (unitBallOpen m) 2), W1p.gradient ψSob⟫_ℝ :=
    TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner _ _
  rw [hL]; exact quadratic_variation_nonneg ht hle

private lemma CapacitaryPotential.equilFun_eq_zero_of_eq_zero_on {s : Finset (ESp m × ℝ)}
    (D : CapacitaryPotential m s) {ψ : 𝓓(unitBallOpen m, ℝ)}
    (hψ : ∀ x ∈ closedBallUnion s, ψ x = 0) : D.equilFun ψ = 0 :=
  D.energyFormH1_eq_zero_of_continuousOn ψ.contDiff.continuous.continuousOn hψ
    (fun _ hx => testFun_eq_zero_on_sphere ψ hx)
    (W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := unitBallOpen m) (p := 2) ψ)

/-- `L_F(η) = cap_2(F, B₁).toReal` whenever `η ∈ 𝓓(B₁, ℝ)` equals `1` on `F`. -/
theorem CapacitaryPotential.equilFun_eq_cap_of_eq_one_on
    {s : Finset (EuclideanSpace ℝ (Fin (m + 3)) × ℝ)}
    (hs : isFiniteClosedBallUnionIn s (ball 0 1)) (D : CapacitaryPotential m s)
    {η : 𝓓(unitBallOpen m, ℝ)} (hη : ∀ x ∈ closedBallUnion s, η x = 1) :
    D.equilFun η =
      (MeasureTheory.dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin (m + 3))))
        (closedBallUnion s) (unitBallOpen m)).toReal := by
  let ηSob : W1p volume (unitBallOpen m) 2 := W1p.ofTestFunctionₗ volume (unitBallOpen m) 2 η
  have hdiff_zero : TauCeti.PDE.energyFormH1 (fun _ => 1) 0 0
      (D.uSob : W1p volume (unitBallOpen m) 2)
      (ηSob - (D.uSob : W1p volume (unitBallOpen m) 2)) = 0 :=
    D.energyFormH1_eq_zero_of_continuousOn (g := fun x => η x - D.u x)
      (η.contDiff.continuous.continuousOn.sub D.continuousOn_closedBall)
      (fun x hx => by rw [hη x hx, D.eq_one_on x hx, sub_self])
      (fun x hx => by rw [testFun_eq_zero_on_sphere η hx, D.eq_zero_on_sphere x hx, sub_self])
      (w1p_sub_value_ae
        (W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := unitBallOpen m) (p := 2) η)
        D.value_ae)
  rw [← D.energy_eq_dirichletCapacity hs, ENNReal.toReal_ofReal (by
    rw [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq]
    exact sq_nonneg _)]
  simp only [equilFun, TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner] at hdiff_zero ⊢
  have hgrad : W1p.gradient (ηSob - (D.uSob : W1p volume (unitBallOpen m) 2)) =
      W1p.gradient ηSob - W1p.gradient (D.uSob : W1p volume (unitBallOpen m) 2) := by
    simp only [map_sub]
  rw [hgrad, inner_sub_right, sub_eq_zero] at hdiff_zero
  exact hdiff_zero

/-- Monotonicity of `L_F` determined solely by values on `F`. -/
theorem CapacitaryPotential.equilFun_mono_on {s : Finset (EuclideanSpace ℝ (Fin (m + 3)) × ℝ)}
    (hs : isFiniteClosedBallUnionIn s (ball 0 1)) (D : CapacitaryPotential m s)
    {ψ₁ ψ₂ : 𝓓(unitBallOpen m, ℝ)} (h : ∀ x ∈ closedBallUnion s, ψ₁ x ≤ ψ₂ x) :
    D.equilFun ψ₁ ≤ D.equilFun ψ₂ := by
  have hF_cpt := isCompact_closedBallUnion s
  have hF_sub := closedBallUnion_subset hs
  obtain ⟨χ, hχ1, _⟩ := TestFunction.exists_eventually_eq_one (n := (⊤ : ℕ∞))
    (Ω := unitBallOpen m) hF_cpt hF_sub
  have hχ_on : ∀ x ∈ closedBallUnion s, χ x = 1 :=
    fun x hx => mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hχ1 x hx)
  suffices hε : ∀ ε : ℝ, 0 < ε → D.equilFun ψ₁ ≤ D.equilFun ψ₂ + ε * D.equilFun χ by
    have htend : Tendsto (fun ε : ℝ => D.equilFun ψ₂ + ε * D.equilFun χ)
        (𝓝[>] (0 : ℝ)) (𝓝 (D.equilFun ψ₂ + 0 * D.equilFun χ)) :=
      (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    simp only [zero_mul, add_zero] at htend
    exact ge_of_tendsto htend (eventually_of_mem self_mem_nhdsWithin hε)
  intro ε hε
  let δ_fun : 𝓓(unitBallOpen m, ℝ) := ψ₂ + ε • χ - ψ₁
  let W : Set (ESp m) := ball 0 1 ∩ {x | 0 < δ_fun x}
  have hW_mem : W ∈ 𝓝ˢ (closedBallUnion s) :=
    (isOpen_ball.inter (isOpen_lt continuous_const δ_fun.contDiff.continuous)).mem_nhdsSet.mpr
      fun x hx => ⟨hF_sub hx, by
        change 0 < ψ₂ x + ε * χ x - ψ₁ x; rw [hχ_on x hx, mul_one]; linarith [h x hx]⟩
  obtain ⟨η, hη01, hη1, hηsupp⟩ := TestFunction.exists_cutoff_tsupport_subset (n := (⊤ : ℕ∞))
    (Ω := unitBallOpen m) hF_cpt hW_mem hF_sub
  let prod_fun : 𝓓(unitBallOpen m, ℝ) :=
    ⟨fun x => η x * δ_fun x, η.contDiff.mul δ_fun.contDiff,
      η.hasCompactSupport.mul_right, tsupport_mul_subset_left.trans η.tsupport_subset⟩
  have hdiff_zero : D.equilFun (δ_fun - prod_fun) = 0 :=
    D.equilFun_eq_zero_of_eq_zero_on fun x hx => by
      change δ_fun x - η x * δ_fun x = 0
      rw [mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hη1 x hx), one_mul, sub_self]
  have hnn : 0 ≤ D.equilFun prod_fun := D.equilFun_nonneg hs fun x => by
    change 0 ≤ η x * δ_fun x
    by_cases hx : x ∈ tsupport (η : ESp m → ℝ)
    · exact mul_nonneg (hη01 x).1 (hηsupp hx).2.le
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  rw [D.equilFun_sub] at hdiff_zero
  have hδ_eq : D.equilFun δ_fun = D.equilFun ψ₂ + ε * D.equilFun χ - D.equilFun ψ₁ := by
    simp only [δ_fun, D.equilFun_sub, D.equilFun_add, D.equilFun_smul]
  linarith

/-- Two-sided capacity sandwich for `L_F(ψ)` from pointwise bounds on `F`. -/
theorem CapacitaryPotential.equilFun_bounds_of_on
    {s : Finset (EuclideanSpace ℝ (Fin (m + 3)) × ℝ)}
    (hs : isFiniteClosedBallUnionIn s (ball 0 1)) (D : CapacitaryPotential m s)
    {ψ : 𝓓(unitBallOpen m, ℝ)} {a b : ℝ}
    (h : ∀ x ∈ closedBallUnion s, a ≤ ψ x ∧ ψ x ≤ b) :
    a * (MeasureTheory.dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin (m + 3))))
        (closedBallUnion s) (unitBallOpen m)).toReal ≤ D.equilFun ψ ∧
    D.equilFun ψ ≤
      b * (MeasureTheory.dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin (m + 3))))
        (closedBallUnion s) (unitBallOpen m)).toReal := by
  obtain ⟨η, hη1, _⟩ := TestFunction.exists_eventually_eq_one (n := (⊤ : ℕ∞))
    (Ω := unitBallOpen m) (isCompact_closedBallUnion s) (closedBallUnion_subset hs)
  have hη_on : ∀ x ∈ closedBallUnion s, η x = 1 :=
    fun x hx => mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hη1 x hx)
  have hcap := D.equilFun_eq_cap_of_eq_one_on hs hη_on
  refine ⟨?_, ?_⟩
  · have h1 := D.equilFun_mono_on hs (ψ₁ := a • η) (ψ₂ := ψ) fun x hx => by
      simpa [hη_on x hx] using (h x hx).1
    rwa [D.equilFun_smul, hcap] at h1
  · have h2 := D.equilFun_mono_on hs (ψ₁ := ψ) (ψ₂ := b • η) fun x hx => by
      simpa [hη_on x hx] using (h x hx).2
    rwa [D.equilFun_smul, hcap] at h2

/-! ### Section 2: Newtonian Normalization, Radial Bump Mean-Value, and Green Smoothing -/

/-- Dimensional normalization constant of the Newtonian kernel in `ℝ^n`. -/
@[expose] def newtonConst (n : ℕ) : ℝ :=
  ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹

theorem newtonConst_pos (m : ℕ) : 0 < newtonConst (m + 3) := by
  have hV₁ : 0 < volume.real (ball (0 : ESp m) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hm1 : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := by positivity
  have hm2 : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) - 2 := by push_cast; linarith
  exact inv_pos.mpr (mul_pos (mul_pos hm1 hm2) hV₁)

theorem newtonianKernel_eq_newtonConst_mul (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    newtonianKernel n x = newtonConst n * ‖x‖ ^ (2 - (n : ℝ)) := by
  rw [newtonianKernel_def, newtonConst]

theorem ballGreenCorrector_eq_newtonConst_mul (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    ballGreenCorrector n x y =
      newtonConst n * (‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1) ^ ((2 - (n : ℝ)) / 2) := by
  rw [ballGreenCorrector_def, newtonConst]

theorem newtonianKernel_nonneg (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 3))) :
    0 ≤ newtonianKernel (m + 3) x := by
  rw [newtonianKernel_eq_newtonConst_mul]
  exact mul_nonneg (newtonConst_pos m).le (Real.rpow_nonneg (norm_nonneg x) _)

theorem ballGreenCorrector_nonneg (m : ℕ) (x y : EuclideanSpace ℝ (Fin (m + 3))) :
    0 ≤ ballGreenCorrector (m + 3) x y :=
  TauCeti.ballGreenCorrector_nonneg (by omega) x y

private def radialSmoothBump (x : ESp m) (ρ : ℝ) (z : ESp m) : ℝ :=
  Real.smoothTransition ((ρ ^ 2 - ‖z - x‖ ^ 2) / (ρ ^ 2 - (ρ / 2) ^ 2))

private theorem contDiff_radialSmoothBump (x : ESp m) (ρ : ℝ) :
    ContDiff ℝ ∞ (radialSmoothBump x ρ) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)).div_const _)

private theorem tsupport_radialSmoothBump_subset {x : ESp m} {ρ : ℝ} (hρ : 0 < ρ) :
    tsupport (radialSmoothBump x ρ) ⊆ closedBall x ρ := by
  have hD : 0 < ρ ^ 2 - (ρ / 2) ^ 2 := by nlinarith
  refine closure_minimal (fun z hz => ?_) isClosed_closedBall
  rw [mem_closedBall, dist_eq_norm]
  by_contra h
  exact hz (Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (z - x)]) hD.le))

private theorem integral_radialSmoothBump_pos {x : ESp m} {ρ : ℝ} (hρ : 0 < ρ) :
    0 < ∫ z, radialSmoothBump x ρ z := by
  have hD : 0 < ρ ^ 2 - (ρ / 2) ^ 2 := by nlinarith
  have hint : Integrable (radialSmoothBump x ρ) volume :=
    (contDiff_radialSmoothBump x ρ).continuous.integrable_of_hasCompactSupport
      ((isCompact_closedBall x ρ).of_isClosed_subset (isClosed_tsupport _)
        (tsupport_radialSmoothBump_subset hρ))
  calc 0 < volume.real (ball x (ρ / 2)) :=
        ENNReal.toReal_pos (measure_ball_pos volume x (half_pos hρ)).ne' measure_ball_lt_top.ne
    _ = ∫ _ in ball x (ρ / 2), (1 : ℝ) := by simp
    _ = ∫ z in ball x (ρ / 2), radialSmoothBump x ρ z :=
        setIntegral_congr_fun measurableSet_ball fun z hz => (Real.smoothTransition.one_of_one_le
          ((le_div_iff₀ hD).mpr (by
            have hnz : ‖z - x‖ ≤ ρ / 2 := (mem_ball_iff_norm.mp hz).le
            nlinarith [norm_nonneg (z - x)]))).symm
    _ ≤ ∫ z, radialSmoothBump x ρ z :=
        setIntegral_le_integral hint (.of_forall fun _ => Real.smoothTransition.nonneg _)

private def radialBumpNormed (x : ESp m) (ρ : ℝ) (z : ESp m) : ℝ :=
  radialSmoothBump x ρ z / ∫ w, radialSmoothBump x ρ w

private theorem tsupport_radialBumpNormed_subset {x : ESp m} {ρ : ℝ} (hρ : 0 < ρ) :
    tsupport (radialBumpNormed x ρ) ⊆ closedBall x ρ :=
  closure_minimal (fun _ hz => tsupport_radialSmoothBump_subset hρ
    (subset_tsupport _ fun h0 => hz (by simp [radialBumpNormed, h0]))) isClosed_closedBall

private theorem integral_harmonicOnNhd_mul_radialBumpNormed
    {h : ESp m → ℝ} {x : ESp m} {ρ : ℝ} (hρ : 0 < ρ) (hh : HarmonicOnNhd h (closedBall x ρ)) :
    ∫ z, h z * radialBumpNormed x ρ z = h x := by
  have hD : 0 < ρ ^ 2 - (ρ / 2) ^ 2 := by nlinarith
  have hint0_pos : 0 < ∫ w, radialSmoothBump (0 : ESp m) ρ w := integral_radialSmoothBump_pos hρ
  have hba : ∀ w, radialSmoothBump x ρ (x + w) = radialSmoothBump (0 : ESp m) ρ w := fun w => by
    simp [radialSmoothBump]
  have hint_eq : ∫ w, radialSmoothBump x ρ w = ∫ w, radialSmoothBump (0 : ESp m) ρ w := by
    rw [← integral_add_left_eq_self (radialSmoothBump x ρ) x]
    exact integral_congr_ae (.of_forall hba)
  let φ : ℝ → ℝ := fun r =>
    Real.smoothTransition ((ρ ^ 2 - r ^ 2) / (ρ ^ 2 - (ρ / 2) ^ 2)) /
      ∫ w, radialSmoothBump (0 : ESp m) ρ w
  have hradial : ∀ (r : ℝ) (θ : sphere (0 : ESp m) 1),
      radialBumpNormed 0 ρ (r • (θ : ESp m)) = φ r := fun r θ => by
    simp only [radialBumpNormed, radialSmoothBump, φ, sub_zero, norm_smul, Real.norm_eq_abs,
      norm_eq_of_mem_sphere, mul_one, sq_abs]
  have hshift_int : ∫ z, h z * radialBumpNormed x ρ z =
      ∫ z, h (x + z) * radialBumpNormed 0 ρ z := by
    rw [← integral_add_left_eq_self (fun z => h z * radialBumpNormed x ρ z) x]
    exact integral_congr_ae (.of_forall fun z => by simp only [radialBumpNormed, hba, hint_eq])
  rw [hshift_int]
  have hint_prod : Integrable (fun z => h (x + z) * radialBumpNormed 0 ρ z) volume :=
    (integrableOn_iff_integrable_of_support_subset fun z hz =>
      tsupport_radialBumpNormed_subset hρ (subset_tsupport _ (right_ne_zero_of_mul hz))).mp
      (((hh.contDiffOn.continuousOn.comp (continuous_const.add continuous_id).continuousOn
          fun z hz => by simpa [mem_closedBall, dist_eq_norm] using hz).mul
        ((contDiff_radialSmoothBump (0 : ESp m) ρ).div_const
          _).continuous.continuousOn).integrableOn_compact
        (isCompact_closedBall 0 ρ))
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint_prod]
  have hrad_int :
      ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ (ESp m) - 1) •
        ∫ θ : sphere (0 : ESp m) 1, h (x + r • (θ : ESp m)) * radialBumpNormed 0 ρ (r • (θ : ESp m))
          ∂volume.toSphere =
      ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ (ESp m) - 1) •
        (φ r * ((volume : Measure (ESp m)).toSphere.real univ * h x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    congr 1
    rw [show (fun θ : sphere (0 : ESp m) 1 =>
          h (x + r • (θ : ESp m)) * radialBumpNormed 0 ρ (r • (θ : ESp m))) =
        fun (θ : sphere (0 : ESp m) 1) => φ r * h (x + r • (θ : ESp m)) from
          funext fun θ => by rw [hradial r θ, mul_comm],
      integral_const_mul]
    by_cases hrb : r ≤ ρ
    · rw [(hh.mono (closedBall_subset_closedBall hrb)).integral_toSphere_eq (μ := volume) hr.le]
      simp [smul_eq_mul]
    · push Not at hrb
      have h0 : φ r = 0 := by
        dsimp only [φ]
        rw [Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by nlinarith [hr]) hD.le), zero_div]
      simp [h0]
  rw [hrad_int]
  have hpull :
      ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ (ESp m) - 1) •
          (φ r * ((volume : Measure (ESp m)).toSphere.real univ * h x)) =
        (∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ (ESp m) - 1) •
          ∫ θ : sphere (0 : ESp m) 1, radialBumpNormed 0 ρ (r • (θ : ESp m))
            ∂volume.toSphere) * h x := by
    rw [← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    rw [show (fun θ : sphere (0 : ESp m) 1 => radialBumpNormed 0 ρ (r • (θ : ESp m))) =
        fun _ => φ r from funext (hradial r), integral_const]
    simp [smul_eq_mul]; ring
  have hint_norm : Integrable (radialBumpNormed (0 : ESp m) ρ) volume :=
    ((contDiff_radialSmoothBump (0 : ESp m) ρ).div_const
      _).continuous.integrable_of_hasCompactSupport
      ((isCompact_closedBall 0 ρ).of_isClosed_subset (isClosed_tsupport _)
        (tsupport_radialBumpNormed_subset hρ))
  have hint_one : ∫ z, radialBumpNormed (0 : ESp m) ρ z = 1 := by
    simp only [radialBumpNormed, integral_div]; exact div_self hint0_pos.ne'
  rw [hpull, ← TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint_norm, hint_one, one_mul]

/-- The Green smoothing `g_ζ(y) := ∫ z, ballGreenKernel (m + 3) z y * ζ z` of `ζ ∈ 𝓓(B₁, ℝ)`. -/
@[expose] def greenSmooth (m : ℕ) (ζ : 𝓓(unitBallOpen m, ℝ))
    (y : EuclideanSpace ℝ (Fin (m + 3))) : ℝ :=
  ∫ z, ballGreenKernel (m + 3) z y * ζ z

private lemma integrable_newtonianKernel_sub_mul (ζ : 𝓓(unitBallOpen m, ℝ)) (y : ESp m) :
    Integrable (fun z => newtonianKernel (m + 3) (y - z) * ζ z) volume := by
  have h1 := (locallyIntegrable_newtonianKernel (m + 3)).integrable_smul_right_of_hasCompactSupport
    (ζ.contDiff.continuous.comp (continuous_const.sub continuous_id))
    (ζ.hasCompactSupport.comp_homeomorph (Homeomorph.subLeft y))
  simpa [sub_sub_cancel, smul_eq_mul] using h1.comp_sub_left y

private theorem continuousOn_ballGreenCorrector_mul {r R : ℝ}
    (hr0 : 0 < r) (hRr : r * R < 1) (ζ : 𝓓(unitBallOpen m, ℝ)) :
    ContinuousOn (fun p : ESp m × ESp m => ballGreenCorrector (m + 3) p.1 p.2 * ζ p.1)
      (closedBall 0 r ×ˢ ball 0 R) := by
  intro p hp
  have hzy : ‖p.1‖ * ‖p.2‖ < 1 :=
    (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hp.1) (norm_nonneg p.2)).trans_lt
      ((mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hp.2).le hr0.le).trans_lt hRr)
  have hpos := norm_sq_mul_norm_sq_sub_two_mul_inner_add_one_pos hzy.ne
  rw [show (fun q : ESp m × ESp m => ballGreenCorrector (m + 3) q.1 q.2 * ζ q.1) = fun q =>
      (newtonConst (m + 3) * (‖q.1‖ ^ 2 * ‖q.2‖ ^ 2 - 2 * ⟪q.1, q.2⟫_ℝ + 1) ^
        ((2 - ((m + 3 : ℕ) : ℝ)) / 2)) * ζ q.1 from
      funext fun q => by rw [ballGreenCorrector_eq_newtonConst_mul]]
  have hpoly : Continuous (fun q : ESp m × ESp m =>
      ‖q.1‖ ^ 2 * ‖q.2‖ ^ 2 - 2 * ⟪q.1, q.2⟫_ℝ + 1) :=
    (((continuous_fst.norm.pow 2).mul (continuous_snd.norm.pow 2)).sub
      (continuous_const.mul (continuous_inner (𝕜 := ℝ) (E := ESp m)))).add continuous_const
  exact ((continuousAt_const.mul (hpoly.continuousAt.rpow_const (Or.inl hpos.ne'))).mul
    (ζ.contDiff.continuous.comp continuous_fst).continuousAt).continuousWithinAt

private theorem harmonicOnNhd_ballGreenCorrector_integral {r R : ℝ}
    (hr0 : 0 < r) (hRr : r * R < 1) (ζ : 𝓓(unitBallOpen m, ℝ))
    (hζr : tsupport (ζ : ESp m → ℝ) ⊆ closedBall 0 r) :
    HarmonicOnNhd (fun y => ∫ z, ballGreenCorrector (m + 3) z y * ζ z) (ball 0 R) := by
  let cζ : ESp m → ℝ := fun y => ∫ z, ballGreenCorrector (m + 3) z y * ζ z
  have hc_joint := continuousOn_ballGreenCorrector_mul hr0 hRr ζ
  have hcζ_cont : ContinuousOn cζ (ball 0 R) := fun y hy => by
    obtain ⟨ρ, hρ, hρR⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hy)
    obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ESp m) r).prod
      (isCompact_closedBall y ρ)).exists_bound_of_continuousOn
      (hc_joint.mono (prod_mono Subset.rfl hρR))
    refine (continuousAt_of_dominated
      (bound := (closedBall (0 : ESp m) r).indicator fun _ => M)
      (eventually_of_mem (ball_mem_nhds y hρ) fun w hw =>
        ((integrableOn_iff_integrable_of_support_subset fun z hz =>
          hζr (subset_tsupport _ (right_ne_zero_of_mul hz))).mp
          ((hc_joint.comp (continuous_id.prodMk continuous_const).continuousOn
            fun z hz => ⟨hz, hρR (ball_subset_closedBall hw)⟩).integrableOn_compact
            (isCompact_closedBall 0 r))).aestronglyMeasurable)
      (eventually_of_mem (ball_mem_nhds y hρ) fun w hw => .of_forall fun z => by
        by_cases hz : z ∈ closedBall (0 : ESp m) r
        · rw [Set.indicator_of_mem hz]; exact hM (z, w) ⟨hz, ball_subset_closedBall hw⟩
        · simp [Set.indicator_of_notMem hz,
            image_eq_zero_of_notMem_tsupport fun hm => hz (hζr hm)])
      ((integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const (hs := measure_closedBall_lt_top.ne)))
      (.of_forall fun z => by
        by_cases hz : z ∈ closedBall (0 : ESp m) r
        · exact (hc_joint.comp (continuous_const.prodMk continuous_id).continuousOn
            fun w hw => ⟨hz, hw⟩).continuousAt (isOpen_ball.mem_nhds hy)
        · simp only [image_eq_zero_of_notMem_tsupport fun hm => hz (hζr hm), mul_zero]
          exact continuousAt_const)).continuousWithinAt
  refine TauCeti.harmonicOnNhd_of_setAverage_ball_eq (μ := volume) isOpen_ball hcζ_cont
    fun y hy => ?_
  obtain ⟨ρ₀, hρ₀, hρ₀R⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hy)
  refine (eventually_of_mem (Ioo_mem_nhdsGT hρ₀) fun ρ hρ => ?_).frequently
  have hρsub : closedBall y ρ ⊆ ball 0 R := (closedBall_subset_closedBall hρ.2.le).trans hρ₀R
  have hprod_int : Integrable (fun p : ESp m × ESp m => ballGreenCorrector (m + 3) p.2 p.1 * ζ p.2)
      ((volume.restrict (ball y ρ)).prod (volume.restrict (closedBall 0 r))) := by
    have hint_cp : IntegrableOn
        (fun p : ESp m × ESp m => ballGreenCorrector (m + 3) p.2 p.1 * ζ p.2)
        (closedBall y ρ ×ˢ closedBall 0 r) (volume.prod volume) :=
      (hc_joint.comp (continuous_swap.continuousOn (s := closedBall y ρ ×ˢ closedBall 0 r))
        fun p hp => ⟨hp.2, hρsub hp.1⟩).integrableOn_compact
        ((isCompact_closedBall y ρ).prod (isCompact_closedBall 0 r))
    rw [IntegrableOn, ← Measure.prod_restrict] at hint_cp
    exact hint_cp.mono_measure
      (Measure.prod_mono (Measure.restrict_mono ball_subset_closedBall le_rfl) le_rfl)
  have hc_eq_set : ∀ w, cζ w = ∫ z in closedBall 0 r, ballGreenCorrector (m + 3) z w * ζ z :=
    fun w => (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport (fun hm => hz (hζr hm)), mul_zero]).symm
  change ⨍ w in ball y ρ, cζ w = cζ y
  rw [setAverage_eq]; simp_rw [hc_eq_set]
  rw [integral_integral_swap hprod_int, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_closedBall fun z hz => ?_
  have hz_harm : HarmonicOnNhd (ballGreenCorrector (m + 3) z) (closedBall y ρ) := fun w hw => by
    have hzw : ‖z‖ * ‖w‖ < 1 :=
      (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hz) (norm_nonneg w)).trans_lt
        ((mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp (hρsub hw)).le hr0.le).trans_lt hRr)
    exact harmonicAt_ballGreenCorrector (norm_sq_mul_norm_sq_sub_two_mul_inner_add_one_pos hzw.ne)
  have havg := hz_harm.setAverage_ball_eq (μ := volume) hρ.1
  rw [setAverage_eq, smul_eq_mul] at havg
  rw [integral_mul_const, smul_eq_mul, ← mul_assoc, havg]

private lemma greenSmooth_smooth_sphere_lap (ζ : 𝓓(unitBallOpen m, ℝ)) :
    ∃ R : ℝ, 1 < R ∧ ContDiffOn ℝ ∞ (greenSmooth m ζ) (ball 0 R) ∧
      (∀ y ∈ sphere (0 : ESp m) 1, greenSmooth m ζ y = 0) ∧
      (∀ y ∈ ball (0 : ESp m) 1, Δ (greenSmooth m ζ) y = -ζ y) := by
  obtain ⟨r, hr0, hr1, hζr⟩ :
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧ tsupport (ζ : ESp m → ℝ) ⊆ closedBall 0 r := by
    rcases (tsupport (ζ : ESp m → ℝ)).eq_empty_or_nonempty with hemp | hne
    · exact ⟨1 / 2, by norm_num, by norm_num, by simp [hemp]⟩
    · obtain ⟨z, hz, hzmax⟩ := ζ.hasCompactSupport.exists_isMaxOn hne continuous_norm.continuousOn
      exact ⟨max (1 / 2) ‖z‖, by positivity, max_lt (by norm_num)
        (mem_ball_zero_iff.mp (ζ.tsupport_subset hz)),
        fun w hw => mem_closedBall_zero_iff.mpr ((hzmax hw).trans (le_max_right _ _))⟩
  set R : ℝ := (1 + r⁻¹) / 2
  have hR1 : 1 < R := by have : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1; dsimp [R]; linarith
  have hRr : r * R < 1 := by
    have : R < r⁻¹ := by have : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1; dsimp [R]; linarith
    exact (mul_lt_mul_of_pos_left this hr0).trans_eq (mul_inv_cancel₀ hr0.ne')
  let pζ : ESp m → ℝ := newtonianKernel (m + 3) ⋆ (ζ : ESp m → ℝ)
  let cζ : ESp m → ℝ := fun y => ∫ z, ballGreenCorrector (m + 3) z y * ζ z
  have hsplit : ∀ y ∈ ball (0 : ESp m) R, greenSmooth m ζ y = pζ y - cζ y := fun y hy => by
    have hci : Integrable (fun z => ballGreenCorrector (m + 3) z y * ζ z) volume :=
      (integrableOn_iff_integrable_of_support_subset fun z hz =>
        hζr (subset_tsupport _ (right_ne_zero_of_mul hz))).mp
        (((continuousOn_ballGreenCorrector_mul hr0 hRr ζ).comp
          (continuous_id.prodMk continuous_const).continuousOn
          fun z hz => ⟨hz, hy⟩).integrableOn_compact (isCompact_closedBall 0 r))
    have hp_eq : pζ y = ∫ z, newtonianKernel (m + 3) (y - z) * ζ z := by
      dsimp only [pζ]; rw [convolution_def]
      simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, sub_sub_cancel] using
        (integral_sub_left_eq_self (fun t => newtonianKernel (m + 3) t * ζ (y - t)) volume y).symm
    simp only [greenSmooth, ballGreenKernel_def, sub_mul]
    rw [integral_sub (integrable_newtonianKernel_sub_mul ζ y) hci, hp_eq]
  have hcζ_harm := harmonicOnNhd_ballGreenCorrector_integral hr0 hRr ζ hζr
  have hpζ_smooth := contDiff_newtonianKernel_convolution ζ.contDiff ζ.hasCompactSupport
  have hpζ_lap : Δ pζ = -(ζ : ESp m → ℝ) :=
    laplacian_newtonianKernel_convolution (by omega) (by omega)
      (ζ.contDiff.of_le (by simp)) ζ.hasCompactSupport
  refine ⟨R, hR1, (hpζ_smooth.contDiffOn.sub
      (hcζ_harm.analyticOnNhd.contDiffOn isOpen_ball.uniqueDiffOn)).congr hsplit,
    fun y hy => integral_eq_zero_of_ae (.of_forall fun z => by
      change ballGreenKernel (m + 3) z y * ζ z = 0
      rw [ballGreenKernel_eq_zero_of_norm_eq_one_right z (mem_sphere_zero_iff_norm.mp hy),
        zero_mul]),
    fun y hy => ?_⟩
  have hyR : y ∈ ball (0 : ESp m) R := ball_subset_ball hR1.le hy
  have hsub : Δ (fun w => pζ w - cζ w) y = Δ pζ y - Δ cζ y :=
    (hpζ_smooth.contDiffAt.of_le (by simp)).laplacian_sub (hcζ_harm y hyR).1
  rw [(laplacian_congr_nhds (eventually_of_mem (isOpen_ball.mem_nhds hyR) hsplit)).eq_of_nhds,
    hsub, (hcζ_harm y hyR).2.eq_of_nhds, Pi.zero_apply, sub_zero]
  exact congrFun hpζ_lap y

/-- **Fundamental Green-Sobolev identity** for any `ζ ∈ 𝓓(B₁, ℝ)` and cutoff `χ ∈ 𝓓(B₁, ℝ)` equal
to `1` on `F = closedBallUnion s`: `∫_{B₁} u_F * ζ = L_F(χ * g_ζ)`. -/
theorem CapacitaryPotential.integral_mul_eq_equilFun_greenSmooth
    {s : Finset (EuclideanSpace ℝ (Fin (m + 3)) × ℝ)}
    (_hs : isFiniteClosedBallUnionIn s (ball 0 1)) (D : CapacitaryPotential m s)
    (ζ : 𝓓(unitBallOpen m, ℝ)) (χ : 𝓓(unitBallOpen m, ℝ))
    (hχ : ∀ x ∈ closedBallUnion s, χ x = 1) :
    ∃ ψ : 𝓓(unitBallOpen m, ℝ),
      (∀ y, ψ y = χ y * greenSmooth m ζ y) ∧
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 3))) 1, D.u x * ζ x = D.equilFun ψ := by
  obtain ⟨R, hR1, hg_smooth, hg_sphere, hg_lap⟩ := greenSmooth_smooth_sphere_lap ζ
  have hcl_sub_R : closedBall (0 : ESp m) 1 ⊆ ball 0 R := closedBall_subset_ball hR1
  obtain ⟨Gζ_raw, hGζ_val, _⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := (volume : Measure (ESp m))) (Omega := unitBallOpen m) (p := 2)
    isOpen_ball (hg_smooth.of_le (by simp)) (isCompact_closedBall 0 1)
    ball_subset_closedBall hcl_sub_R
  have hGζ_mem0 : Gζ_raw ∈ w1p0Submodule volume (unitBallOpen m) 2 :=
    W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num) isBounded_ball
      (g := greenSmooth m ζ)
      (by change ContinuousOn _ (closure (ball 0 1))
          rw [closure_ball (0 : ESp m) one_ne_zero]; exact hg_smooth.continuousOn.mono hcl_sub_R)
      (fun y hy => hg_sphere y (by
        change y ∈ frontier (ball (0 : ESp m) 1) at hy
        rwa [frontier_ball (0 : ESp m) one_ne_zero] at hy))
      hGζ_val
  let Gζ : W1p0 (volume : Measure (ESp m)) (unitBallOpen m) 2 := ⟨Gζ_raw, hGζ_mem0⟩
  have hψ_smooth : ContDiff ℝ ∞ (fun y => χ y * greenSmooth m ζ y) :=
    contDiff_iff_contDiffAt.mpr fun y => by
      by_cases hy : y ∈ ball (0 : ESp m) R
      · exact χ.contDiff.contDiffAt.mul (hg_smooth.contDiffAt (isOpen_ball.mem_nhds hy))
      · have hnot : y ∉ tsupport (χ : ESp m → ℝ) := fun hm =>
          hy (ball_subset_ball hR1.le (χ.tsupport_subset hm))
        exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          ((notMem_tsupport_iff_eventuallyEq.mp hnot).mono fun w hw => by simp [hw])
  let ψ : 𝓓(unitBallOpen m, ℝ) := ⟨fun y => χ y * greenSmooth m ζ y, hψ_smooth,
    χ.hasCompactSupport.mul_right, tsupport_mul_subset_left.trans χ.tsupport_subset⟩
  refine ⟨ψ, fun _ => rfl, ?_⟩
  have hdiff_zero : TauCeti.PDE.energyFormH1 (fun _ => 1) 0 0
      (D.uSob : W1p volume (unitBallOpen m) 2)
      ((Gζ : W1p volume (unitBallOpen m) 2) -
        W1p.ofTestFunctionₗ volume (unitBallOpen m) 2 ψ) = 0 :=
    D.energyFormH1_eq_zero_of_continuousOn (g := fun y => greenSmooth m ζ y - ψ y)
      ((hg_smooth.continuousOn.mono hcl_sub_R).sub ψ.contDiff.continuous.continuousOn)
      (fun y hy => by
        change greenSmooth m ζ y - χ y * greenSmooth m ζ y = 0; rw [hχ y hy, one_mul, sub_self])
      (fun y hy => by rw [hg_sphere y hy, testFun_eq_zero_on_sphere ψ hy, sub_self])
      (w1p_sub_value_ae hGζ_val
        (W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := unitBallOpen m) (p := 2) ψ))
  have heq_form : TauCeti.PDE.energyFormH1 (fun _ => 1) 0 0
      (Gζ : W1p volume (unitBallOpen m) 2) (D.uSob : W1p volume (unitBallOpen m) 2) =
      D.equilFun ψ := by
    rw [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner, real_inner_comm]
    rw [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner] at hdiff_zero
    rw [CapacitaryPotential.equilFun, TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner]
    have hgrad : W1p.gradient ((Gζ : W1p volume (unitBallOpen m) 2) -
        W1p.ofTestFunctionₗ volume (unitBallOpen m) 2 ψ) =
        W1p.gradient (Gζ : W1p volume (unitBallOpen m) 2) -
          W1p.gradient (W1p.ofTestFunctionₗ volume (unitBallOpen m) 2 ψ) := by
      simp only [map_sub]
    rw [hgrad, inner_sub_right, sub_eq_zero] at hdiff_zero; exact hdiff_zero
  have hΔ_mem : MemLp (Δ (greenSmooth m ζ)) 2 (volume.restrict (unitBallOpen m : Set (ESp m))) :=
    ((Lp.memLp (W1p.value (W1p.ofTestFunctionₗ volume (unitBallOpen m) 2 ζ))).ae_eq
      (W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := unitBallOpen m) (p := 2) ζ)).neg.ae_eq
      (by filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
          exact (hg_lap x hx).symm)
  rw [← heq_form, TauCeti.PDE.energyFormH1_one_zero_zero_eq_setIntegral_neg_laplacian_mul
    ((hg_smooth.of_le (by simp)).mono (ball_subset_ball hR1.le)) hGζ_val hΔ_mem D.uSob]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, D.value_ae] with x hx hux
  rw [hg_lap x hx, neg_neg, hux, mul_comm]

/-- **Case A (Pointwise Green-capacity bounds off `F`)**: For any `x ∈ ball 0 1 \ F`,
if `a ≤ ballGreenKernel (m + 3) x y ≤ b` for all `y ∈ F`, then
`a * cap_2(F, B₁).toReal ≤ D.u x ≤ b * cap_2(F, B₁).toReal`. -/
theorem CapacitaryPotential.bounds_of_ballGreenKernel_on
    {s : Finset (EuclideanSpace ℝ (Fin (m + 3)) × ℝ)}
    (hs : isFiniteClosedBallUnionIn s (ball 0 1)) (D : CapacitaryPotential m s)
    {x : EuclideanSpace ℝ (Fin (m + 3))} (hx : x ∈ ball 0 1 \ closedBallUnion s)
    {a b : ℝ} (hab : ∀ y ∈ closedBallUnion s,
      a ≤ ballGreenKernel (m + 3) x y ∧ ballGreenKernel (m + 3) x y ≤ b) :
    a * (MeasureTheory.dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin (m + 3))))
        (closedBallUnion s) (unitBallOpen m)).toReal ≤ D.u x ∧
    D.u x ≤
      b * (MeasureTheory.dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin (m + 3))))
        (closedBallUnion s) (unitBallOpen m)).toReal := by
  obtain ⟨ρ, hρ, hρU⟩ := nhds_basis_closedBall.mem_iff.mp
    ((isOpen_ball.sdiff (isCompact_closedBallUnion s).isClosed).mem_nhds hx)
  let ζ : 𝓓(unitBallOpen m, ℝ) := ⟨radialBumpNormed x ρ,
    (contDiff_radialSmoothBump x ρ).div_const _,
    (isCompact_closedBall x ρ).of_isClosed_subset (isClosed_tsupport _)
      (tsupport_radialBumpNormed_subset hρ),
    (tsupport_radialBumpNormed_subset hρ).trans (hρU.trans sdiff_subset)⟩
  obtain ⟨χ, hχ1, _⟩ := TestFunction.exists_eventually_eq_one (n := (⊤ : ℕ∞))
    (Ω := unitBallOpen m) (isCompact_closedBallUnion s) (closedBallUnion_subset hs)
  have hχ_on : ∀ y ∈ closedBallUnion s, χ y = 1 :=
    fun y hy => mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hχ1 y hy)
  obtain ⟨ψ, hψ_eq, hident⟩ := D.integral_mul_eq_equilFun_greenSmooth hs ζ χ hχ_on
  have hlhs : ∫ z in ball (0 : ESp m) 1, D.u z * ζ z = D.u x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport fun hm => hz (ζ.tsupport_subset hm), mul_zero]]
    exact integral_harmonicOnNhd_mul_radialBumpNormed hρ (D.harmonicOnNhd.mono hρU)
  rw [hlhs] at hident; rw [hident]
  refine D.equilFun_bounds_of_on hs fun y hyF => ?_
  have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.mp (closedBallUnion_subset hs hyF)
  have hharm_y : HarmonicOnNhd (ballGreenKernel (m + 3) y) (closedBall x ρ) :=
    (harmonicOnNhd_ballGreenKernel (n := m + 3) hy1.le).mono fun z hz =>
      ⟨(hρU hz).1, fun hzy => (hρU hz).2 (hzy ▸ hyF)⟩
  have hg_y : greenSmooth m ζ y = ballGreenKernel (m + 3) x y := by
    rw [show greenSmooth m ζ y = ∫ z, ballGreenKernel (m + 3) y z * radialBumpNormed x ρ z from by
        simp only [greenSmooth, ζ, ballGreenKernel_comm]; rfl,
      integral_harmonicOnNhd_mul_radialBumpNormed hρ hharm_y, ballGreenKernel_comm]
  rw [hψ_eq y, hχ_on y hyF, one_mul, hg_y]; exact hab y hyF

/-- **Case B (Ball-average Green-capacity bound at the origin)**: There is a dimensional constant
`C > 0` such that for all `r > 0` with `2 * r < 1` and every finite closed-ball union `F ⊆ B₁`,
`⨍ z in ball 0 r, D.u z ≤ C * r ^ (2 - (m + 3)) * cap_2(F, B₁).toReal`. -/
theorem exists_ballAverage_le_rpow_mul_cap (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {s : Finset (EuclideanSpace ℝ (Fin (m + 3)) × ℝ)}
        (_hs : isFiniteClosedBallUnionIn s (ball 0 1)) (D : CapacitaryPotential m s)
        {r : ℝ} (_hr0 : 0 < r) (_hr1 : 2 * r < 1),
        ⨍ z in ball (0 : EuclideanSpace ℝ (Fin (m + 3))) r, D.u z ≤
          C * r ^ (2 - ((m + 3 : ℕ) : ℝ)) *
            (MeasureTheory.dirichletCapacity (volume : Measure (EuclideanSpace ℝ (Fin (m + 3))))
              (closedBallUnion s) (unitBallOpen m)).toReal := by
  let V₁ : ℝ := volume.real (ball (0 : ESp m) 1)
  have hV₁_pos : 0 < V₁ :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  let C_N : ℝ := newtonConst (m + 3)
  have hCN_pos : 0 < C_N := newtonConst_pos m
  let I₁ : ℝ := ∫ u in ball (0 : ESp m) 1, newtonianKernel (m + 3) u
  have hI₁_nn : 0 ≤ I₁ :=
    setIntegral_nonneg measurableSet_ball fun u _ => newtonianKernel_nonneg m u
  let C : ℝ := (2 : ℝ) ^ (m + 3) * (I₁ / V₁ + C_N)
  refine ⟨C, mul_pos (by positivity) (by linarith [div_nonneg hI₁_nn hV₁_pos.le]), ?_⟩
  intro s hs D r hr0 hr1
  let b : ContDiffBump (0 : ESp m) := ⟨r, 2 * r, hr0, by linarith⟩
  let ζ : 𝓓(unitBallOpen m, ℝ) := ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed,
    by rw [b.tsupport_normed_eq]; exact closedBall_subset_ball hr1⟩
  have hζ_nn : ∀ z, 0 ≤ ζ z := fun z => b.nonneg_normed z
  have hvol_scale : ∀ t : ℝ, 0 < t → volume.real (ball (0 : ESp m) t) = t ^ (m + 3) * V₁ :=
    fun t ht => by
      rw [measureReal_def, Measure.addHaar_ball_of_pos volume 0 ht, finrank_euclideanSpace_fin,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht.le _)]; rfl
  have hVr_pos : 0 < volume.real (ball (0 : ESp m) r) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 hr0).ne' measure_ball_lt_top.ne
  have hb_int : Integrable (fun z => b z) volume :=
    b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hint_b_ge : volume.real (ball (0 : ESp m) r) ≤ ∫ z, b z := by
    calc volume.real (ball (0 : ESp m) r)
        = ∫ _ in ball (0 : ESp m) r, (1 : ℝ) := by simp
      _ = ∫ z in ball (0 : ESp m) r, b z := setIntegral_congr_fun measurableSet_ball fun z hz =>
          (b.one_of_mem_closedBall (ball_subset_closedBall hz)).symm
      _ ≤ ∫ z, b z := setIntegral_le_integral hb_int (.of_forall fun _ => b.nonneg)
  have hint_b_le : ∫ z, b z ≤ (2 : ℝ) ^ (m + 3) * volume.real (ball (0 : ESp m) r) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := ball (0 : ESp m) (2 * r)) fun z hz =>
      by_contra fun hne => hz (by rw [← b.support_eq]; exact hne)]
    calc ∫ z in ball (0 : ESp m) (2 * r), b z
        ≤ ∫ _ in ball (0 : ESp m) (2 * r), (1 : ℝ) :=
          setIntegral_mono_on hb_int.integrableOn
            (integrableOn_const (hs := measure_ball_lt_top.ne))
            measurableSet_ball fun _ _ => b.le_one
      _ = (2 * r) ^ (m + 3) * V₁ := by simpa using hvol_scale (2 * r) (by linarith)
      _ = (2 : ℝ) ^ (m + 3) * volume.real (ball (0 : ESp m) r) := by
          rw [hvol_scale r hr0, mul_pow]; ring
  have hstep1 : ⨍ z in ball (0 : ESp m) r, D.u z ≤
      (2 : ℝ) ^ (m + 3) * ∫ z in ball (0 : ESp m) 1, D.u z * ζ z := by
    have hbr_sub : ball (0 : ESp m) r ⊆ ball 0 1 := ball_subset_ball (by linarith)
    have h1 : ∫ z in ball (0 : ESp m) r, D.u z =
        (∫ w, b w) * ∫ z in ball (0 : ESp m) r, D.u z * ζ z := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
      change D.u z = (∫ w, b w) * (D.u z * b.normed volume z)
      rw [ContDiffBump.normed_def, b.one_of_mem_closedBall (ball_subset_closedBall hz)]
      field_simp [b.integral_pos.ne']
    have h2 : ∫ z in ball (0 : ESp m) r, D.u z * ζ z ≤
        ∫ z in ball (0 : ESp m) 1, D.u z * ζ z :=
      setIntegral_mono_set
        (((D.continuousOn_closedBall.mul ζ.contDiff.continuous.continuousOn).integrableOn_compact
          (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall)
        (by filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
            exact mul_nonneg (D.nonneg z (ball_subset_closedBall hz)) (hζ_nn z))
        hbr_sub.eventuallySubset
    rw [setAverage_eq, smul_eq_mul, h1, ← mul_assoc]
    have hcoeff_le : (volume.real (ball (0 : ESp m) r))⁻¹ * (∫ w, b w) ≤ (2 : ℝ) ^ (m + 3) := by
      rw [inv_mul_le_iff₀ hVr_pos, mul_comm]; exact hint_b_le
    have hint_nn : 0 ≤ ∫ z in ball (0 : ESp m) r, D.u z * ζ z :=
      setIntegral_nonneg measurableSet_ball fun z hz =>
        mul_nonneg (D.nonneg z (ball_subset_closedBall (hbr_sub hz))) (hζ_nn z)
    exact (mul_le_mul_of_nonneg_right hcoeff_le hint_nn).trans
      (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hg_bound : ∀ y ∈ ball (0 : ESp m) 1,
      greenSmooth m ζ y ≤ (I₁ / V₁ + C_N) * r ^ (2 - ((m + 3 : ℕ) : ℝ)) := fun y hy => by
    have hζ_le : ∀ z, ζ z ≤ (volume.real (ball (0 : ESp m) r))⁻¹ := fun z => by
      change b.normed volume z ≤ _
      rw [ContDiffBump.normed_def, div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_right b.le_one (inv_nonneg.2 b.integral_pos.le)).trans
        (by rw [one_mul]; exact inv_anti₀ hVr_pos hint_b_ge)
    have hpi := integrable_newtonianKernel_sub_mul ζ y
    have hci : Integrable (fun z => ballGreenCorrector (m + 3) z y * ζ z) volume :=
      (integrableOn_iff_integrable_of_support_subset fun z hz => by
        have hm : z ∈ Function.support (b.normed volume) := right_ne_zero_of_mul hz
        rw [b.support_normed_eq] at hm; exact ball_subset_closedBall hm).mp
        (((continuousOn_ballGreenCorrector_mul (by linarith) (by linarith) ζ).comp
          (continuous_id.prodMk continuous_const).continuousOn
          fun z hz => ⟨hz, hy⟩).integrableOn_compact (isCompact_closedBall 0 (2 * r)))
    have hle_newt : greenSmooth m ζ y ≤ ∫ z, newtonianKernel (m + 3) (y - z) * ζ z :=
      integral_mono ((hpi.sub hci).congr (.of_forall fun z => by
        simp only [Pi.sub_apply, ballGreenKernel_def, sub_mul])) hpi fun z => by
          rw [ballGreenKernel_def, sub_mul]
          nlinarith [TauCeti.ballGreenCorrector_nonneg (n := m + 3) (by omega) z y, hζ_nn z]
    have hind_ball : ∀ z, (ball (0 : ESp m) r).indicator (newtonianKernel (m + 3)) (y - z) =
        (ball y r).indicator (fun z => newtonianKernel (m + 3) (y - z)) z := fun z => by
      by_cases hz : z ∈ ball y r
      · have hyz : y - z ∈ ball (0 : ESp m) r := by
          rw [mem_ball_zero_iff, norm_sub_rev]; exact mem_ball_iff_norm.mp hz
        rw [Set.indicator_of_mem hyz, Set.indicator_of_mem hz]
      · have hyz : y - z ∉ ball (0 : ESp m) r := fun hm =>
          hz (by rw [mem_ball_iff_norm, norm_sub_rev]; exact mem_ball_zero_iff.mp hm)
        rw [Set.indicator_of_notMem hyz, Set.indicator_of_notMem hz]
    have hpiece1 : ∫ z in ball y r, newtonianKernel (m + 3) (y - z) * ζ z ≤
        (I₁ / V₁) * r ^ (2 - ((m + 3 : ℕ) : ℝ)) := by
      have hloc_ball :
          IntegrableOn (fun z => newtonianKernel (m + 3) (y - z)) (ball y r) volume := by
        have h1 : Integrable ((ball (0 : ESp m) r).indicator (newtonianKernel (m + 3))) volume :=
          (integrable_indicator_iff measurableSet_ball).mpr
            (((locallyIntegrable_newtonianKernel (m + 3)).integrableOn_isCompact
              (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall)
        exact (integrable_indicator_iff measurableSet_ball).mp
          ((h1.comp_sub_left y).congr (.of_forall hind_ball))
      have hstep_a : ∫ z in ball y r, newtonianKernel (m + 3) (y - z) * ζ z ≤
          (volume.real (ball (0 : ESp m) r))⁻¹ *
            ∫ z in ball y r, newtonianKernel (m + 3) (y - z) := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on hpi.integrableOn (hloc_ball.const_mul _) measurableSet_ball
          fun z _ => ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hζ_le z) (newtonianKernel_nonneg m (y - z))
      have htrans : ∫ z in ball y r, newtonianKernel (m + 3) (y - z) =
          ∫ w in ball (0 : ESp m) r, newtonianKernel (m + 3) w := by
        rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
        exact (integral_congr_ae (.of_forall fun z => (hind_ball z).symm)).trans
          (integral_sub_left_eq_self _ volume y)
      have hscale : ∫ w in ball (0 : ESp m) r, newtonianKernel (m + 3) w =
          r ^ (m + 3) * r ^ (2 - ((m + 3 : ℕ) : ℝ)) * I₁ := by
        dsimp only [I₁]
        rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
        have h1 := Measure.integral_comp_smul volume
          ((ball (0 : ESp m) r).indicator (newtonianKernel (m + 3))) r
        have hind : ∀ u, (ball (0 : ESp m) r).indicator (newtonianKernel (m + 3)) (r • u) =
            r ^ (2 - ((m + 3 : ℕ) : ℝ)) *
              (ball (0 : ESp m) 1).indicator (newtonianKernel (m + 3)) u := fun u => by
          by_cases hu : u ∈ ball (0 : ESp m) 1
          · have hru : r • u ∈ ball (0 : ESp m) r := by
              rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le]
              rw [mem_ball_zero_iff] at hu; nlinarith
            rw [Set.indicator_of_mem hru, Set.indicator_of_mem hu,
              newtonianKernel_smul (m + 3) r u, Real.norm_of_nonneg hr0.le]
          · have hru : r • u ∉ ball (0 : ESp m) r := fun hm => hu (by
              rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le] at hm
              rw [mem_ball_zero_iff]; nlinarith)
            rw [Set.indicator_of_notMem hru, Set.indicator_of_notMem hu, mul_zero]
        simp_rw [hind] at h1
        rw [integral_const_mul, finrank_euclideanSpace_fin, smul_eq_mul, abs_inv,
          abs_of_pos (pow_pos hr0 (m + 3))] at h1
        have h2 := congrArg (r ^ (m + 3) * ·) h1
        rw [mul_inv_cancel_left₀ (pow_pos hr0 (m + 3)).ne'] at h2
        rw [← h2]; ring
      refine hstep_a.trans_eq ?_
      rw [htrans, hscale, hvol_scale r hr0]
      have hr_pow_ne : r ^ (m + 3) ≠ 0 := (pow_pos hr0 (m + 3)).ne'
      field_simp [hr_pow_ne, hV₁_pos.ne']
    have hpiece2 : ∫ z in (ball y r)ᶜ, newtonianKernel (m + 3) (y - z) * ζ z ≤
        C_N * r ^ (2 - ((m + 3 : ℕ) : ℝ)) := by
      have hζ_int : Integrable (fun z => (ζ : ESp m → ℝ) z) volume :=
        ζ.contDiff.continuous.integrable_of_hasCompactSupport ζ.hasCompactSupport
      have hmono : ∫ z in (ball y r)ᶜ, newtonianKernel (m + 3) (y - z) * ζ z ≤
          ∫ z in (ball y r)ᶜ, (C_N * r ^ (2 - ((m + 3 : ℕ) : ℝ))) * ζ z :=
        setIntegral_mono_on hpi.integrableOn (hζ_int.const_mul _).integrableOn
          measurableSet_ball.compl fun z hz => by
            rw [mem_compl_iff, mem_ball_iff_norm, not_lt, norm_sub_rev] at hz
            refine mul_le_mul_of_nonneg_right ?_ (hζ_nn z)
            rw [newtonianKernel_eq_newtonConst_mul]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hr0 hz (by push_cast; linarith)) hCN_pos.le
      refine hmono.trans ?_
      rw [integral_const_mul]
      have hle_tot : ∫ z in (ball y r)ᶜ, (ζ : ESp m → ℝ) z ≤ 1 :=
        (setIntegral_le_integral hζ_int (.of_forall hζ_nn)).trans_eq b.integral_normed
      nlinarith [mul_nonneg hCN_pos.le (Real.rpow_nonneg hr0.le (2 - ((m + 3 : ℕ) : ℝ)))]
    have hsplit_int : ∫ z, newtonianKernel (m + 3) (y - z) * ζ z =
        (∫ z in ball y r, newtonianKernel (m + 3) (y - z) * ζ z) +
          ∫ z in (ball y r)ᶜ, newtonianKernel (m + 3) (y - z) * ζ z :=
      (integral_add_compl measurableSet_ball hpi).symm
    linarith [hle_newt, hsplit_int, hpiece1, hpiece2]
  obtain ⟨χ, hχ1, _⟩ := TestFunction.exists_eventually_eq_one (n := (⊤ : ℕ∞))
    (Ω := unitBallOpen m) (isCompact_closedBallUnion s) (closedBallUnion_subset hs)
  have hχ_on : ∀ y ∈ closedBallUnion s, χ y = 1 :=
    fun y hy => mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hχ1 y hy)
  obtain ⟨ψ, hψ_eq, hident⟩ := D.integral_mul_eq_equilFun_greenSmooth hs ζ χ hχ_on
  have hψ_ub : D.equilFun ψ ≤ (I₁ / V₁ + C_N) * r ^ (2 - ((m + 3 : ℕ) : ℝ)) *
      (MeasureTheory.dirichletCapacity (volume : Measure (ESp m))
        (closedBallUnion s) (unitBallOpen m)).toReal :=
    (D.equilFun_bounds_of_on hs (ψ := ψ) (a := 0)
      (b := (I₁ / V₁ + C_N) * r ^ (2 - ((m + 3 : ℕ) : ℝ))) fun y hyF => by
        rw [hψ_eq y, hχ_on y hyF, one_mul]
        have hyB : y ∈ ball (0 : ESp m) 1 := closedBallUnion_subset hs hyF
        refine ⟨?_, hg_bound y hyB⟩
        refine integral_nonneg_of_ae ((by rw [ae_iff]; simp :
          ∀ᵐ z ∂(volume : Measure (ESp m)), z ≠ y).mono fun z hzy => ?_)
        change 0 ≤ ballGreenKernel (m + 3) z y * ζ z
        by_cases hzB : ‖z‖ < 1
        · exact mul_nonneg (ballGreenKernel_pos (n := m + 3) (by omega) hzB
            (mem_ball_zero_iff.mp hyB) hzy.symm).le (hζ_nn z)
        · rw [image_eq_zero_of_notMem_tsupport fun hm =>
            hzB (mem_ball_zero_iff.mp (ζ.tsupport_subset hm)), mul_zero]).2
  rw [hident] at hstep1
  calc ⨍ z in ball (0 : ESp m) r, D.u z
      ≤ (2 : ℝ) ^ (m + 3) * D.equilFun ψ := hstep1
    _ ≤ (2 : ℝ) ^ (m + 3) * ((I₁ / V₁ + C_N) * r ^ (2 - ((m + 3 : ℕ) : ℝ)) *
          (MeasureTheory.dirichletCapacity (volume : Measure (ESp m))
            (closedBallUnion s) (unitBallOpen m)).toReal) :=
        mul_le_mul_of_nonneg_left hψ_ub (by positivity)
    _ = C * r ^ (2 - ((m + 3 : ℕ) : ℝ)) *
          (MeasureTheory.dirichletCapacity (volume : Measure (ESp m))
            (closedBallUnion s) (unitBallOpen m)).toReal := by dsimp [C]; ring

end GreenBounds

end TauCeti.Wiener

end
