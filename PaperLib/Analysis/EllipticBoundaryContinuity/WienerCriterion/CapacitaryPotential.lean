/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundaryContinuity.WienerCriterion.CapacityScaling
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.Sobolev.W1p.ChainRule
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Potential
import TauCeti.Analysis.PDE.Regularity.HarmonicReplacement
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.LevelSet
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Classical and Sobolev Capacitary Potentials in the Unit Ball

This module constructs the classical continuous and Sobolev $W^{1,2}_0(B_1)$ capacitary potential
of any finite union of positive-radius closed balls inside the unit ball of $\mathbb{R}^{m+3}$,
using the Hilbert-space Dirichlet solver, Weyl's lemma, and exterior-sphere Newtonian barriers.

All declarations are proved under standard Lean axioms without axioms beyond `{propext,
Classical.choice,
Quot.sound}`.
-/

public section

noncomputable section

open Filter Metric Module Set TopologicalSpace MeasureTheory InnerProductSpace Laplacian
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace TauCeti.Wiener

/-! ### Section 3: Classical and Sobolev Capacitary Potential in the Unit Ball -/

section CapacitaryPotential

variable {m : ℕ}

/-- The open unit ball in `EuclideanSpace ℝ (Fin (m + 3))`. -/
abbrev unitBallOpen (m : ℕ) : Opens (EuclideanSpace ℝ (Fin (m + 3))) :=
  ⟨ball 0 1, isOpen_ball⟩

theorem unitBallOpen_eq_ball_two_mul_half (m : ℕ) :
    unitBallOpen m = ⟨ball 0 (2 * (1 / 2)), isOpen_ball⟩ := by
  ext z
  simp [unitBallOpen]

/-- Exterior-sphere Newtonian barrier at every boundary point `ξ` of
`ball 0 1 \ closedBallUnion s`. -/
private lemma exists_exterior_newtonian_barrier {s : Finset (EuclideanSpace ℝ (Fin (m + 3)) × ℝ)}
    (hs : isFiniteClosedBallUnionIn s (ball 0 1))
    {ξ : EuclideanSpace ℝ (Fin (m + 3))}
    (hξ : ξ ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin (m + 3))) 1 \ closedBallUnion s)) :
    ∃ y : EuclideanSpace ℝ (Fin (m + 3)),
      y ∉ closure (ball (0 : EuclideanSpace ℝ (Fin (m + 3))) 1 \ closedBallUnion s) ∧
      (∀ x ∈ closure (ball (0 : EuclideanSpace ℝ (Fin (m + 3))) 1 \ closedBallUnion s),
        x ≠ ξ → ‖ξ - y‖ < ‖x - y‖) := by
  set U : Set (EuclideanSpace ℝ (Fin (m + 3))) := ball 0 1 \ closedBallUnion s
  have hU_open : IsOpen U := isOpen_ball.sdiff (isCompact_closedBallUnion s).isClosed
  have hcl_sub : closure U ⊆ closedBall 0 1 :=
    closure_minimal (sdiff_subset.trans ball_subset_closedBall) isClosed_closedBall
  have hξ_cl : ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 3))) 1 := hcl_sub hξ.1
  have hξ_norm : ‖ξ‖ ≤ 1 := mem_closedBall_zero_iff.mp hξ_cl
  rcases hξ_norm.eq_or_lt with hξ1 | hξlt
  · -- Case 1: `‖ξ‖ = 1`, outer boundary of the unit ball. Take `y = 2 • ξ`.
    refine ⟨(2 : ℝ) • ξ, ?_, ?_⟩
    · intro hy
      have hy1 : ‖(2 : ℝ) • ξ‖ ≤ 1 := mem_closedBall_zero_iff.mp (hcl_sub hy)
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hξ1] at hy1
      linarith
    · intro x hx hxξ
      have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp (hcl_sub hx)
      have hξy : ‖ξ - (2 : ℝ) • ξ‖ = 1 := by
        have : ξ - (2 : ℝ) • ξ = -ξ := by module
        rw [this, norm_neg, hξ1]
      rw [hξy]
      have hsq : 1 < ‖x - (2 : ℝ) • ξ‖ ^ 2 := by
        have hdiff : 0 < ‖x - ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxξ))
        rw [norm_sub_sq_real] at hdiff ⊢
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), hξ1, inner_smul_right]
        have hcs : ⟪x, ξ⟫_ℝ ≤ 1 := by
          calc ⟪x, ξ⟫_ℝ ≤ ‖x‖ * ‖ξ‖ := real_inner_le_norm x ξ
            _ = ‖x‖ := by rw [hξ1, mul_one]
            _ ≤ 1 := hx1
        have hinner_lt : ‖x‖ ^ 2 - 2 * ⟪x, ξ⟫_ℝ + 1 > 0 := by
          simpa [hξ1] using hdiff
        nlinarith [sq_nonneg (1 - ‖x‖), hcs, hinner_lt]
      nlinarith [norm_nonneg (x - (2 : ℝ) • ξ)]
  · -- Case 2: `‖ξ‖ < 1`, so `ξ ∈ closedBallUnion s`, lying on the sphere of one of the balls.
    have hξ_notU : ξ ∉ U := by
      intro hmem
      exact hξ.2 (hU_open.interior_eq.symm ▸ hmem)
    have hξF : ξ ∈ closedBallUnion s := by
      by_contra hnot
      exact hξ_notU ⟨mem_ball_zero_iff.mpr hξlt, hnot⟩
    rw [mem_closedBallUnion] at hξF
    obtain ⟨p, hp, hξp⟩ := hξF
    have hr : 0 < p.2 := (hs p hp).1
    have hdisj : ∀ z ∈ closure U, p.2 ≤ ‖z - p.1‖ := by
      intro z hz
      by_contra hlt
      push Not at hlt
      have hsub : ball p.1 p.2 ⊆ Uᶜ := fun w hw hwU =>
        hwU.2 (mem_iUnion₂.mpr ⟨p, hp, ball_subset_closedBall hw⟩)
      have hz_compl : z ∈ closure U ∩ ball p.1 p.2 := ⟨hz, mem_ball_iff_norm.mpr hlt⟩
      obtain ⟨w, hwB, hwU⟩ := mem_closure_iff.mp hz (ball p.1 p.2) isOpen_ball hz_compl.2
      exact hsub hwB hwU
    have hξ_eq : ‖ξ - p.1‖ = p.2 :=
      le_antisymm (mem_closedBall_iff_norm.mp hξp) (hdisj ξ hξ.1)
    let y : EuclideanSpace ℝ (Fin (m + 3)) := (1 / 2 : ℝ) • (p.1 + ξ)
    have hyp : ‖y - p.1‖ = p.2 / 2 := by
      have : y - p.1 = (1 / 2 : ℝ) • (ξ - p.1) := by dsimp [y]; module
      rw [this, norm_smul, Real.norm_of_nonneg (by norm_num), hξ_eq]
      ring
    have hξy : ‖ξ - y‖ = p.2 / 2 := by
      have : ξ - y = (1 / 2 : ℝ) • (ξ - p.1) := by dsimp [y]; module
      rw [this, norm_smul, Real.norm_of_nonneg (by norm_num), hξ_eq]
      ring
    refine ⟨y, ?_, ?_⟩
    · intro hy
      linarith [hdisj y hy, hyp]
    · intro x hx hxξ
      have hxp : p.2 ≤ ‖x - p.1‖ := hdisj x hx
      have hpar : ‖(x - y) + (y - p.1)‖ ^ 2 + ‖(x - y) - (y - p.1)‖ ^ 2 =
          2 * ‖x - y‖ ^ 2 + 2 * ‖y - p.1‖ ^ 2 := by
        have h1 := norm_add_sq_real (x - y) (y - p.1)
        have h2 := norm_sub_sq_real (x - y) (y - p.1)
        linarith
      have hsum : (x - y) + (y - p.1) = x - p.1 := by abel
      have hdif : (x - y) - (y - p.1) = x - ξ := by dsimp [y]; module
      rw [hsum, hdif, hyp] at hpar
      have hpos : 0 < ‖x - ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxξ))
      rw [hξy]
      nlinarith [norm_nonneg (x - y), norm_nonneg (x - p.1), hxp, hpar, hpos]

/-- Constant functions are weakly harmonic for the Dirichlet energy form on any finite-measure
open set. -/
private lemma energyFormH1_const_zero {U : Opens (EuclideanSpace ℝ (Fin (m + 3)))}
    [IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (m + 3)))))]
    (c : ℝ) (v : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin (m + 3)))) U 2) :
    TauCeti.PDE.energyFormH1 (fun _ => 1) 0 0 (W1p.const c) (v : W1p volume U 2) = 0 := by
  rw [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner, W1p.gradient_const, inner_zero_left]

/-- A smooth function harmonic on an open neighborhood `{y}ᶜ` of `closure U` gives a weakly
harmonic element of `W^{1,2}(U)`. -/
private lemma exists_w1p_weak_harmonic_of_harmonicOnNhd_compl_singleton
    {U : Opens (EuclideanSpace ℝ (Fin (m + 3)))}
    (hU_ball : (U : Set (EuclideanSpace ℝ (Fin (m + 3)))) ⊆ ball 0 1)
    {y : EuclideanSpace ℝ (Fin (m + 3))} (hy_not : y ∉ closure (U : Set _))
    {b : EuclideanSpace ℝ (Fin (m + 3)) → ℝ} (hb_harm : HarmonicOnNhd b ({y}ᶜ)) :
    ∃ bSob : W1p (volume : Measure (EuclideanSpace ℝ (Fin (m + 3)))) U 2,
      W1p.value bSob =ᵐ[volume.restrict U] b ∧
      ∀ v : W1p0 volume U 2,
        TauCeti.PDE.energyFormH1 (fun _ => 1) 0 0 bSob (v : W1p volume U 2) = 0 := by
  have hcl_cpt : IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin (m + 3))))) :=
    (isBounded_ball.subset hU_ball).isCompact_closure
  have hcl_sub_compl : closure (U : Set (EuclideanSpace ℝ (Fin (m + 3)))) ⊆ ({y}ᶜ : Set _) :=
    fun z hz hzy => hy_not (hzy ▸ hz)
  obtain ⟨bSob, hbSob_val, hbSob_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := U)
      (p := 2) isOpen_compl_singleton (hb_harm.contDiffOn.of_le (by simp))
      hcl_cpt subset_closure hcl_sub_compl
  refine ⟨bSob, hbSob_val, ?_⟩
  have htest : ∀ φ : 𝓓(U, ℝ),
      ⟪W1p.gradient bSob, W1p.gradient (W1p.ofTestFunctionₗ volume U 2 φ)⟫_ℝ = 0 := by
    intro φ
    have hb_c2 : ∀ x ∈ tsupport (φ : _ → ℝ), ContDiffAt ℝ 2 b x := fun x hx =>
      (hb_harm x (hcl_sub_compl (subset_closure (φ.tsupport_subset hx)))).1.of_le (by simp)
    have hlap_zero : ∀ x ∈ tsupport (φ : _ → ℝ), Δ b x = 0 := fun x hx =>
      (hb_harm x (hcl_sub_compl (subset_closure (φ.tsupport_subset hx)))).2.self_of_nhds
    rw [L2.inner_def]
    have hint_eq :
        ∫ x in (U : Set _), ⟪W1p.gradient bSob x,
            W1p.gradient (W1p.ofTestFunctionₗ volume U 2 φ) x⟫_ℝ =
          ∫ x, ⟪∇ b x, ∇ (φ : _ → ℝ) x⟫_ℝ := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (U : Set _))
        (f := fun x => ⟪∇ b x, ∇ (φ : _ → ℝ) x⟫_ℝ) fun x hx => by
          have hnot : x ∉ tsupport (φ : _ → ℝ) := fun hm => hx (φ.tsupport_subset hm)
          have hfd0 : fderiv ℝ (φ : _ → ℝ) x = 0 := fderiv_of_notMem_tsupport ℝ hnot
          have hg0 : ∇ (φ : _ → ℝ) x = 0 := by simp [gradient, hfd0]
          simp [hg0]]
      refine integral_congr_ae ?_
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := U) 2 φ,
        hbSob_grad] with x hφg hbg
      rw [W1p.gradient_ofTestFunctionₗ, hφg, hbg]
    rw [hint_eq,
      TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian hb_c2
        (φ.contDiff.of_le (by simp)) φ.hasCompactSupport, neg_eq_zero]
    refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
    change φ x * Δ b x = 0
    by_cases hx : x ∈ tsupport (φ : _ → ℝ)
    · rw [hlap_zero x hx, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hclosed : IsClosed {w : W1p volume U 2 | ⟪W1p.gradient bSob, W1p.gradient w⟫_ℝ = 0} :=
    isClosed_eq
      (continuous_const.inner (W1p.gradient (mu := volume) (Omega := U) (p := 2)).continuous)
      continuous_const
  have hsub := w1p0Submodule_subset_of_isClosed hclosed fun φ => by
    change ⟪W1p.gradient bSob, W1p.gradient (W1p.ofTestFunctionₗ volume U 2 φ)⟫_ℝ = 0
    exact htest φ
  intro v
  rw [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner]
  exact hsub v.property

private lemma w1p_smul_add_const_harm {U : Opens (EuclideanSpace ℝ (Fin (m + 3)))}
    [IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (m + 3)))))]
    {bSob : W1p volume U 2}
    (hbSob_harm : ∀ v : W1p0 volume U 2,
      TauCeti.PDE.energyFormH1 (fun _ => 1) 0 0 bSob (v : W1p volume U 2) = 0)
    (c k : ℝ) :
    ∀ v : W1p0 volume U 2,
      TauCeti.PDE.energyFormH1 (fun _ => 1) 0 0 (k • bSob + W1p.const c)
        (v : W1p volume U 2) = 0 := fun v => by
  rw [TauCeti.PDE.energyFormH1_add_const_left, TauCeti.PDE.energyFormH1_smul_left,
    hbSob_harm v, mul_zero]

private lemma w1p_smul_add_const_value_ae {U : Opens (EuclideanSpace ℝ (Fin (m + 3)))}
    [IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (m + 3)))))]
    {bSob : W1p volume U 2} {b : EuclideanSpace ℝ (Fin (m + 3)) → ℝ}
    (hbSob_val : W1p.value bSob =ᵐ[volume.restrict U] b) (c k : ℝ) :
    W1p.value (k • bSob + W1p.const c) =ᵐ[volume.restrict U] fun x => c + k * b x := by
  have hadd : ⇑(W1p.value (k • bSob + W1p.const (mu := volume) (Omega := U) (p := 2) c)) =ᵐ[
      volume.restrict U]
      ⇑(W1p.value (k • bSob)) +
        ⇑(W1p.value (W1p.const (mu := volume) (Omega := U) (p := 2) c)) :=
    W1p.value_add_ae (k • bSob) (W1p.const (mu := volume) (Omega := U) (p := 2) c)
  have hsm : ⇑(W1p.value (k • bSob)) =ᵐ[volume.restrict U] k • ⇑(W1p.value bSob) :=
    W1p.value_smul_ae k bSob
  have hc : ⇑(W1p.value (W1p.const (mu := volume) (Omega := U) (p := 2) c)) =ᵐ[
      volume.restrict U] Function.const _ c := by
    rw [W1p.value_const]
    exact Lp.coeFn_const 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (m + 3))))) c
  filter_upwards [hadd, hsm, hc, hbSob_val] with x h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h4, h3, Function.const_apply, add_comm]

/-- Boundary limit `h → φ₀ ξ` at any boundary point `ξ ∈ frontier U` admitting an exterior
Newtonian barrier pole `y ∉ closure U`. -/
private lemma tendsto_harmonic_at_frontier_of_barrier
    {U : Opens (EuclideanSpace ℝ (Fin (m + 3)))}
    (hU_ball : (U : Set (EuclideanSpace ℝ (Fin (m + 3)))) ⊆ ball 0 1)
    [IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (m + 3)))))]
    {φ₀ : 𝓓(unitBallOpen m, ℝ)} (hφ₀_01 : ∀ x, φ₀ x ∈ Icc 0 1)
    {uU : W1p (volume : Measure (EuclideanSpace ℝ (Fin (m + 3)))) U 2}
    {h : EuclideanSpace ℝ (Fin (m + 3)) → ℝ}
    (hh_harm : HarmonicOnNhd h U) (hh_ae : W1p.value uU =ᵐ[volume.restrict U] h)
    (hcomp_upper : ∀ w : W1p volume U 2,
      (∀ v : W1p0 volume U 2,
        TauCeti.PDE.energyFormH1 (fun _ => 1) 0 0 w (v : W1p volume U 2) = 0) →
      (∀ᵐ x ∂volume.restrict U, φ₀ x ≤ W1p.value w x) →
      ∀ᵐ x ∂volume.restrict U, W1p.value uU x ≤ W1p.value w x)
    (hcomp_lower : ∀ w : W1p volume U 2,
      (∀ v : W1p0 volume U 2,
        TauCeti.PDE.energyFormH1 (fun _ => 1) 0 0 w (v : W1p volume U 2) = 0) →
      (∀ᵐ x ∂volume.restrict U, W1p.value w x ≤ φ₀ x) →
      ∀ᵐ x ∂volume.restrict U, W1p.value w x ≤ W1p.value uU x)
    {ξ y : EuclideanSpace ℝ (Fin (m + 3))} (hξ : ξ ∈ frontier (U : Set _))
    (hy_not : y ∉ closure (U : Set _))
    (hy_dist : ∀ x ∈ closure (U : Set _), x ≠ ξ → ‖ξ - y‖ < ‖x - y‖) :
    Tendsto h (𝓝[U] ξ) (𝓝 (φ₀ ξ)) := by
  let b : EuclideanSpace ℝ (Fin (m + 3)) → ℝ :=
    fun x => newtonianKernel (m + 3) (ξ - y) - newtonianKernel (m + 3) (x - y)
  have hb_harm : HarmonicOnNhd b ({y}ᶜ) := by
    refine (harmonicOnNhd_const _).sub ?_
    intro z hz
    exact harmonicAt_newtonianKernel_sub (m + 3) (by simpa using hz)
  have hcl_cpt : IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin (m + 3))))) :=
    (isBounded_ball.subset hU_ball).isCompact_closure
  have hcl_sub_compl : closure (U : Set (EuclideanSpace ℝ (Fin (m + 3)))) ⊆ ({y}ᶜ : Set _) :=
    fun z hz hzy => hy_not (hzy ▸ hz)
  have hb_cont : ContinuousOn b (closure (U : Set _)) :=
    hb_harm.contDiffOn.continuousOn.mono hcl_sub_compl
  have hb_zero : b ξ = 0 := sub_self _
  have hb_pos : ∀ x ∈ closure (U : Set _), x ≠ ξ → 0 < b x := by
    intro x hx hxξ
    have hlt := hy_dist x hx hxξ
    have hξy_pos : 0 < ‖ξ - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hy_not (h ▸ hξ.1))
    have hC_pos' : 0 < (((m + 3 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) - 2) *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin (m + 3))) 1))⁻¹ := by
      have hvol := volume_real_unitBall_pos (m + 3)
      have hm2 : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) - 2 := by push_cast; linarith
      positivity
    dsimp only [b]
    rw [newtonianKernel_def, newtonianKernel_def]
    have hpow : ‖x - y‖ ^ (2 - ((m + 3 : ℕ) : ℝ)) < ‖ξ - y‖ ^ (2 - ((m + 3 : ℕ) : ℝ)) := by
      have hexp : 2 - ((m + 3 : ℕ) : ℝ) < 0 := by push_cast; linarith
      exact Real.rpow_lt_rpow_of_neg hξy_pos hlt hexp
    nlinarith
  obtain ⟨bSob, hbSob_val, hbSob_harm⟩ :=
    exists_w1p_weak_harmonic_of_harmonicOnNhd_compl_singleton hU_ball hy_not hb_harm
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδφ⟩ := Metric.continuousAt_iff.mp (φ₀.contDiff.continuous.continuousAt (x := ξ))
    (ε / 2) (half_pos hε)
  let K_out := closure (U : Set _) \ ball ξ δ
  have hK_cpt : IsCompact K_out := hcl_cpt.diff isOpen_ball
  have hk_exists : ∃ k : ℝ, 0 ≤ k ∧
      ∀ x ∈ closure (U : Set _), |φ₀ x - φ₀ ξ| ≤ ε / 2 + k * b x := by
    rcases K_out.eq_empty_or_nonempty with hemp | hne
    · refine ⟨0, le_rfl, fun x hx => ?_⟩
      have hxB : x ∈ ball ξ δ := by
        by_contra hnot
        have : x ∈ K_out := ⟨hx, hnot⟩
        rw [hemp] at this
        exact this
      have hlt := hδφ hxB
      rw [Real.dist_eq] at hlt
      linarith
    · obtain ⟨x_min, hx_min, hmin⟩ := hK_cpt.exists_isMinOn hne (hb_cont.mono sdiff_subset)
      have hmin_pos : 0 < b x_min := hb_pos x_min hx_min.1 fun h =>
        hx_min.2 (h ▸ mem_ball_self hδ)
      refine ⟨2 / b x_min, by positivity, fun x hx => ?_⟩
      by_cases hxB : x ∈ ball ξ δ
      · have hlt := hδφ hxB
        rw [Real.dist_eq] at hlt
        have hbx : 0 ≤ b x := by
          rcases eq_or_ne x ξ with rfl | hne'
          · exact hb_zero.ge
          · exact (hb_pos x hx hne').le
        nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hmin_pos.le]
      · have hbx : b x_min ≤ b x := hmin ⟨hx, hxB⟩
        have hbound : |φ₀ x - φ₀ ξ| ≤ 2 := by
          rw [abs_le]
          constructor <;> linarith [(hφ₀_01 x).1, (hφ₀_01 x).2, (hφ₀_01 ξ).1, (hφ₀_01 ξ).2]
        have hkb : 2 ≤ (2 / b x_min) * b x := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hmin_pos]
          nlinarith
        linarith
  obtain ⟨k, -, hk_bound⟩ := hk_exists
  let wUp : W1p volume U 2 := k • bSob + W1p.const (φ₀ ξ + ε / 2)
  let wLo : W1p volume U 2 := (-k) • bSob + W1p.const (φ₀ ξ - ε / 2)
  have hwUp_harm := w1p_smul_add_const_harm hbSob_harm (φ₀ ξ + ε / 2) k
  have hwLo_harm := w1p_smul_add_const_harm hbSob_harm (φ₀ ξ - ε / 2) (-k)
  have hwUp_val := w1p_smul_add_const_value_ae hbSob_val (φ₀ ξ + ε / 2) k
  have hwLo_val := w1p_smul_add_const_value_ae hbSob_val (φ₀ ξ - ε / 2) (-k)
  have hle_up_ae : ∀ᵐ x ∂volume.restrict U, h x ≤ φ₀ ξ + ε / 2 + k * b x := by
    have h1 := hcomp_upper wUp hwUp_harm (by
      filter_upwards [hwUp_val, ae_restrict_mem U.isOpen.measurableSet] with x hwx hxU
      rw [hwx]
      linarith [(abs_le.mp (hk_bound x (subset_closure hxU))).2])
    filter_upwards [hh_ae, h1, hwUp_val] with x h1' h2 h3
    linarith
  have hge_lo_ae : ∀ᵐ x ∂volume.restrict U, φ₀ ξ - ε / 2 - k * b x ≤ h x := by
    have h1 := hcomp_lower wLo hwLo_harm (by
      filter_upwards [hwLo_val, ae_restrict_mem U.isOpen.measurableSet] with x hwx hxU
      rw [hwx]
      linarith [(abs_le.mp (hk_bound x (subset_closure hxU))).1])
    filter_upwards [hh_ae, h1, hwLo_val] with x h1' h2 h3
    linarith
  have hle_up : ∀ x ∈ (U : Set _), h x ≤ φ₀ ξ + ε / 2 + k * b x := by
    have heq := Measure.eqOn_open_of_ae_eq
      (hle_up_ae.mono fun x hx => max_eq_right hx) U.isOpen
      (ContinuousOn.sup hh_harm.contDiffOn.continuousOn
        (continuousOn_const.add (continuousOn_const.mul (hb_cont.mono subset_closure))))
      (continuousOn_const.add (continuousOn_const.mul (hb_cont.mono subset_closure)))
    intro x hx
    have := heq hx
    simp only [max_eq_right_iff] at this
    exact this
  have hge_lo : ∀ x ∈ (U : Set _), φ₀ ξ - ε / 2 - k * b x ≤ h x := by
    have heq := Measure.eqOn_open_of_ae_eq
      (hge_lo_ae.mono fun x hx => min_eq_left hx) U.isOpen
      (ContinuousOn.inf
        (continuousOn_const.sub (continuousOn_const.mul (hb_cont.mono subset_closure)))
        hh_harm.contDiffOn.continuousOn)
      (continuousOn_const.sub (continuousOn_const.mul (hb_cont.mono subset_closure)))
    intro x hx
    have := heq hx
    simp only [min_eq_left_iff] at this
    exact this
  have hb_tend : Tendsto (fun x => k * b x) (𝓝[U] ξ) (𝓝 0) := by
    have hc : ContinuousAt (fun x => k * b x) ξ :=
      continuousAt_const.mul ((hb_harm ξ (hcl_sub_compl hξ.1)).1.continuousAt)
    simpa [hb_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [hb_tend.eventually (gt_mem_nhds (half_pos hε)), self_mem_nhdsWithin]
    with x hkx hxU
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hle_up x hxU, hge_lo x hxU]

/-- Continuity on `closedBall 0 1` of the piecewise capacitary extension. -/
private lemma continuousOn_closedBall_capacitary_extension
    {F : Set (EuclideanSpace ℝ (Fin (m + 3)))} (hF_cpt : IsCompact F)
    (hF_sub : F ⊆ ball 0 1) {φ₀ : 𝓓(unitBallOpen m, ℝ)}
    (hφ₀_on_F : ∀ x ∈ F, φ₀ x = 1)
    {h u : EuclideanSpace ℝ (Fin (m + 3)) → ℝ}
    (hu_U : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 3))) 1 \ F, u x = h x)
    (hu_F : ∀ x ∈ F, u x = 1)
    (hu_out : ∀ x ∉ ball (0 : EuclideanSpace ℝ (Fin (m + 3))) 1, u x = 0)
    (hh_harm : HarmonicOnNhd h (ball 0 1 \ F))
    (hh_tendsto : ∀ ξ ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin (m + 3))) 1 \ F),
      Tendsto h (𝓝[ball 0 1 \ F] ξ) (𝓝 (φ₀ ξ))) :
    ContinuousOn u (closedBall 0 1) := by
  set U : Set (EuclideanSpace ℝ (Fin (m + 3))) := ball 0 1 \ F
  have hU_open : IsOpen U := isOpen_ball.sdiff hF_cpt.isClosed
  have hφ₀_on_S : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin (m + 3))) 1, φ₀ x = 0 := by
    intro x hx
    refine image_eq_zero_of_notMem_tsupport fun hm => ?_
    have hxB : x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 3))) 1 := φ₀.tsupport_subset hm
    rw [mem_ball_zero_iff] at hxB
    rw [mem_sphere_zero_iff_norm] at hx
    linarith
  have hu_eq_φ₀ : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 3))) 1, y ∉ U →
      u y = φ₀ y := by
    intro y hyB hyU
    by_cases hyF : y ∈ F
    · rw [hu_F y hyF, hφ₀_on_F y hyF]
    · have hy_notB : y ∉ ball (0 : EuclideanSpace ℝ (Fin (m + 3))) 1 := fun hm => hyU ⟨hm, hyF⟩
      have hy1 : ‖y‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hyB)
        (not_lt.mp (by simpa [mem_ball_zero_iff] using hy_notB))
      rw [hu_out y hy_notB, hφ₀_on_S y (mem_sphere_zero_iff_norm.mpr hy1)]
  intro x hx
  by_cases hxU : x ∈ U
  · have hev : u =ᶠ[𝓝 x] h := eventually_of_mem (hU_open.mem_nhds hxU) fun y hy => hu_U y hy
    exact ((hh_harm x hxU).1.continuousAt.congr hev.symm).continuousWithinAt
  · by_cases hxclU : x ∈ closure U
    · have hξ : x ∈ frontier U := ⟨hxclU, fun hi => hxU (interior_subset hi)⟩
      rw [ContinuousWithinAt, hu_eq_φ₀ x hx hxU, Metric.tendsto_nhds]
      intro ε hε
      have hU_ev := Metric.tendsto_nhds.mp (hh_tendsto x hξ) ε hε
      rw [eventually_nhdsWithin_iff] at hU_ev
      have hφ_ev := Metric.tendsto_nhds.mp (φ₀.contDiff.continuous.continuousAt (x := x)) ε hε
      rw [eventually_nhdsWithin_iff]
      filter_upwards [hU_ev, hφ_ev] with y hyU hyφ hyB
      by_cases hmem : y ∈ U
      · rw [hu_U y hmem]; exact hyU hmem
      · rw [hu_eq_φ₀ y hyB hmem]; exact hyφ
    · have hxF : x ∈ F := by
        by_contra hnot
        rcases (mem_closedBall_zero_iff.mp hx).eq_or_lt with h1 | hlt
        · obtain ⟨r, hr0, hr1, hFr⟩ : ∃ r, 0 ≤ r ∧ r < 1 ∧ F ⊆ closedBall 0 r := by
            rcases F.eq_empty_or_nonempty with hemp | hne
            · exact ⟨0, le_rfl, zero_lt_one, by simp [hemp]⟩
            · obtain ⟨z, hzF, hzmax⟩ := hF_cpt.exists_isMaxOn hne continuous_norm.continuousOn
              exact ⟨‖z‖, norm_nonneg z, mem_ball_zero_iff.mp (hF_sub hzF), fun w hw =>
                mem_closedBall_zero_iff.mpr (hzmax hw)⟩
          have : x ∈ closure U := by
            rw [Metric.mem_closure_iff]
            intro ε hε
            let t : ℝ := max ((r + 1) / 2) (1 - ε / 2)
            have ht0 : 0 < t := lt_of_lt_of_le (by linarith) (le_max_left _ _)
            have ht1 : t < 1 := max_lt (by linarith) (by linarith)
            refine ⟨t • x, ⟨?_, ?_⟩, ?_⟩
            · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht0.le, h1, mul_one]
              exact ht1
            · intro hm
              have hle := mem_closedBall_zero_iff.mp (hFr hm)
              rw [norm_smul, Real.norm_of_nonneg ht0.le, h1, mul_one] at hle
              have : (r + 1) / 2 ≤ t := le_max_left _ _
              linarith
            · rw [dist_eq_norm, show x - t • x = (1 - t) • x by module, norm_smul,
                Real.norm_of_nonneg (by linarith), h1, mul_one]
              have : 1 - ε / 2 ≤ t := le_max_right _ _
              linarith
          exact hxclU this
        · exact hxclU (subset_closure ⟨mem_ball_zero_iff.mpr hlt, hnot⟩)
      have hopen_nbhd : (closure U)ᶜ ∩ ball 0 1 ∈ 𝓝 x :=
        (isClosed_closure.isOpen_compl.inter isOpen_ball).mem_nhds ⟨hxclU, hF_sub hxF⟩
      have hev : u =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
        eventually_of_mem hopen_nbhd fun y ⟨hy1, hy2⟩ => by
          have hyU : y ∉ U := fun h => hy1 (subset_closure h)
          have hyF : y ∈ F := by
            by_contra hnot
            exact hyU ⟨hy2, hnot⟩
          exact hu_F y hyF
      exact (continuousAt_const.congr hev.symm).continuousWithinAt

/-- Packaged classical + Sobolev capacitary potential of a finite union `F = closedBallUnion s`
of closed balls inside `ball 0 1`. -/
structure CapacitaryPotential (m : ℕ) (s : Finset (EuclideanSpace ℝ (Fin (m + 3)) × ℝ)) where
  /-- Pointwise continuous potential on `ℝ^{m+3}` (supported in `closedBall 0 1`). -/
  u : EuclideanSpace ℝ (Fin (m + 3)) → ℝ
  /-- Zero-boundary Sobolev representative on `ball 0 1`. -/
  uSob : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin (m + 3)))) (unitBallOpen m) 2
  continuousOn_closedBall : ContinuousOn u (closedBall 0 1)
  nonneg : ∀ x ∈ closedBall 0 1, 0 ≤ u x
  le_one : ∀ x ∈ closedBall 0 1, u x ≤ 1
  eq_one_on : ∀ x ∈ closedBallUnion s, u x = 1
  eq_zero_on_sphere : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin (m + 3))) 1, u x = 0
  harmonicOnNhd : HarmonicOnNhd u (ball 0 1 \ closedBallUnion s)
  subharmonicOn_neg : TauCeti.SubharmonicOn (-u) (ball 0 1)
  value_ae : W1p.value (uSob : W1p volume (unitBallOpen m) 2) =ᵐ[volume.restrict (ball 0 1)] u
  gradient_ae_zero_on :
    ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 3))) 1),
      x ∈ closedBallUnion s → W1p.gradient (uSob : W1p volume (unitBallOpen m) 2) x = 0
  weak_harmonic_compl :
    ∀ (hU : (⟨ball 0 1 \ closedBallUnion s,
        isOpen_ball.sdiff (isCompact_closedBallUnion s).isClosed⟩ :
          Opens (EuclideanSpace ℝ (Fin (m + 3)))) ≤ unitBallOpen m)
      (v : W1p0 volume ⟨ball 0 1 \ closedBallUnion s,
        isOpen_ball.sdiff (isCompact_closedBallUnion s).isClosed⟩ 2),
      TauCeti.PDE.energyFormH1 (fun _ => 1) 0 0
        (W1p.restrictL hU (uSob : W1p volume (unitBallOpen m) 2))
        (v : W1p volume _ 2) = 0

/-- Every capacitary potential satisfies the super-mean-value inequality eventually for all small
balls around every point of `ball 0 1`. -/
theorem CapacitaryPotential.eventually_setAverage_le
    {s : Finset (EuclideanSpace ℝ (Fin (m + 3)) × ℝ)}
    (D : CapacitaryPotential m s) {x : EuclideanSpace ℝ (Fin (m + 3))} (hx : x ∈ ball 0 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ⨍ y in ball x r, D.u y ≤ D.u x := by
  set F : Set (EuclideanSpace ℝ (Fin (m + 3))) := closedBallUnion s
  set U : Set (EuclideanSpace ℝ (Fin (m + 3))) := ball 0 1 \ F
  have hU_open : IsOpen U := isOpen_ball.sdiff (isCompact_closedBallUnion s).isClosed
  by_cases hxU : x ∈ U
  · obtain ⟨r₀, hr₀, hr₀U⟩ := nhds_basis_closedBall.mem_iff.mp (hU_open.mem_nhds hxU)
    refine eventually_of_mem (Ioo_mem_nhdsGT hr₀) fun r hr => ?_
    have hsub : closedBall x r ⊆ U := (closedBall_subset_closedBall hr.2.le).trans hr₀U
    exact ((D.harmonicOnNhd.mono hsub).setAverage_ball_eq (μ := volume) hr.1).le
  · have hxF : x ∈ F := by
      by_contra hnot
      exact hxU ⟨hx, hnot⟩
    obtain ⟨r₀, hr₀, hr₀B⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hx)
    refine eventually_of_mem (Ioo_mem_nhdsGT hr₀) fun r hr => ?_
    rw [D.eq_one_on x hxF]
    have hsub : closedBall x r ⊆ closedBall (0 : EuclideanSpace ℝ (Fin (m + 3))) 1 :=
      (closedBall_subset_closedBall hr.2.le).trans (hr₀B.trans ball_subset_closedBall)
    have hint : IntegrableOn D.u (ball x r) volume :=
      ((D.continuousOn_closedBall.mono hsub).integrableOn_compact
        (isCompact_closedBall x r)).mono_set ball_subset_closedBall
    have hpos_vol : 0 < volume.real (ball x r) :=
      ENNReal.toReal_pos (measure_ball_pos volume x hr.1).ne' measure_ball_lt_top.ne
    rw [setAverage_eq, smul_eq_mul, ← div_eq_inv_mul, div_le_iff₀ hpos_vol]
    calc ∫ y in ball x r, D.u y
        ≤ ∫ _ in ball x r, (1 : ℝ) :=
          setIntegral_mono_on hint (integrableOn_const (hs := measure_ball_lt_top.ne))
            measurableSet_ball fun y hy => D.le_one y (hsub (ball_subset_closedBall hy))
      _ = 1 * volume.real (ball x r) := by simp

/-- Weak harmonic replacement on `U ⊆ B₁` with smooth boundary data `φ₀`, together with its
classical harmonic representative. -/
private lemma exists_weak_dirichlet_solution
    {U : Opens (EuclideanSpace ℝ (Fin (m + 3)))}
    (hUB : U ≤ unitBallOpen m) (φ₀ : 𝓓(unitBallOpen m, ℝ)) :
    ∃ (uU : W1p (volume : Measure (EuclideanSpace ℝ (Fin (m + 3)))) U 2)
      (h : EuclideanSpace ℝ (Fin (m + 3)) → ℝ),
      uU - W1p.restrictL hUB (W1p.ofTestFunctionₗ volume (unitBallOpen m) 2 φ₀) ∈
        w1p0Submodule volume U 2 ∧
      (∀ v : W1p0 volume U 2,
        TauCeti.PDE.energyFormH1 (fun _ => 1) 0 0 uU (v : W1p volume U 2) = 0) ∧
      HarmonicOnNhd h U ∧
      W1p.value uU =ᵐ[volume.restrict U] h := by
  let gU : W1p volume U 2 := W1p.restrictL hUB (W1p.ofTestFunctionₗ volume (unitBallOpen m) 2 φ₀)
  have hU_ball : (U : Set (EuclideanSpace ℝ (Fin (m + 3)))) ⊆ ball 0 1 := hUB
  obtain ⟨uU, hgu, huU_harm, ⟨h, hh_harm, hh_ae⟩, -⟩ :=
    TauCeti.PDE.exists_sub_mem_w1p0Submodule_harmonicOnNhd_ae_eq_of_subset_ball (n := m + 2)
      hU_ball gU
  have huU_sub : uU - gU ∈ w1p0Submodule volume U 2 := by
    have h1 := (ClosedSubmodule.mem_toSubmodule_iff (gU - uU) (w1p0Submodule volume U 2)).2 hgu
    exact (ClosedSubmodule.mem_toSubmodule_iff (uU - gU) _).1 (sub_mem_comm_iff.1 h1)
  exact ⟨uU, h, huU_sub, huU_harm, hh_harm, hh_ae⟩

/-- Direct weak comparison for weakly harmonic functions on `U ⊆ ball 0 1` via `(u - v)⁺ ∈ H¹₀(U)`
and the `W^{1,2}_0` Poincaré inequality. -/
private lemma value_le_of_weak_harmonic_posPart_mem
    {U : Opens (EuclideanSpace ℝ (Fin (m + 3)))}
    (hU_ball : (U : Set (EuclideanSpace ℝ (Fin (m + 3)))) ⊆ ball 0 1)
    {u v : W1p (volume : Measure (EuclideanSpace ℝ (Fin (m + 3)))) U 2}
    (hu : ∀ z : W1p0 volume U 2,
      TauCeti.PDE.energyFormH1 (fun _ => 1) 0 0 u (z : W1p volume U 2) = 0)
    (hv : ∀ z : W1p0 volume U 2,
      TauCeti.PDE.energyFormH1 (fun _ => 1) 0 0 v (z : W1p volume U 2) = 0)
    (hbd : W1p.posPart (by norm_num) (u - v) ∈ w1p0Submodule volume U 2) :
    ∀ᵐ x ∂volume.restrict U, W1p.value u x ≤ W1p.value v x := by
  let p : W1p volume U 2 := W1p.posPart (by norm_num) (u - v)
  have hinner0 : ⟪W1p.gradient (u - v), W1p.gradient p⟫_ℝ = 0 := by
    have h1 := hu ⟨p, hbd⟩
    have h2 := hv ⟨p, hbd⟩
    rw [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner] at h1 h2
    rw [map_sub, inner_sub_left, h1, h2, sub_self]
  have hnorm0 : ‖W1p.gradient p‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, ← hinner0, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [W1p.gradient_posPart_ae (by norm_num) (u - v)] with x hx
    change ⟪W1p.gradient (W1p.posPart (by norm_num) (u - v)) x,
        W1p.gradient (W1p.posPart (by norm_num) (u - v)) x⟫_ℝ =
      ⟪W1p.gradient (u - v) x, W1p.gradient (W1p.posPart (by norm_num) (u - v)) x⟫_ℝ
    by_cases hpos : 0 < W1p.value (u - v) x
    · rw [hx, Set.indicator_of_mem hpos]
    · rw [hx, Set.indicator_of_notMem hpos, inner_zero_right, inner_zero_right]
  have hgrad0 : ‖W1p.gradient p‖ = 0 := by nlinarith [norm_nonneg (W1p.gradient p)]
  have hval0 : ‖W1p.value p‖ = 0 :=
    le_antisymm
      ((W1p.norm_value_le_mul_norm_gradient_of_subset_ball (n := m + 2) hU_ball hbd).trans
        (by rw [hgrad0, mul_zero]))
      (norm_nonneg _)
  have hp0 : Lp.posPart (W1p.value (u - v)) = 0 := by
    rw [← W1p.value_posPart (by norm_num) (u - v)]
    exact norm_eq_zero.mp hval0
  have hsubv : W1p.value (u - v) = W1p.value u - W1p.value v := map_sub W1p.value u v
  filter_upwards [Lp.coeFn_posPart (W1p.value (u - v)),
    Lp.coeFn_zero ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (m + 3))))),
    Lp.coeFn_sub (W1p.value u) (W1p.value v)] with x h1 h2 h3
  rw [hp0] at h1
  rw [h2, Pi.zero_apply] at h1
  rw [hsubv, h3, Pi.sub_apply] at h1
  linarith [le_max_left (W1p.value u x - W1p.value v x) 0]

/-- Weak upper and lower comparison principles for the Dirichlet solution `uU`. -/
private lemma weak_comparison_of_dirichlet_solution
    {U : Opens (EuclideanSpace ℝ (Fin (m + 3)))}
    (hUB : U ≤ unitBallOpen m) (φ₀ : 𝓓(unitBallOpen m, ℝ))
    {uU : W1p (volume : Measure (EuclideanSpace ℝ (Fin (m + 3)))) U 2}
    (huU_sub : uU - W1p.restrictL hUB (W1p.ofTestFunctionₗ volume (unitBallOpen m) 2 φ₀) ∈
      w1p0Submodule volume U 2)
    (huU_harm : ∀ v : W1p0 volume U 2,
      TauCeti.PDE.energyFormH1 (fun _ => 1) 0 0 uU (v : W1p volume U 2) = 0) :
    (∀ w : W1p volume U 2,
      (∀ v : W1p0 volume U 2,
        TauCeti.PDE.energyFormH1 (fun _ => 1) 0 0 w (v : W1p volume U 2) = 0) →
      (∀ᵐ x ∂volume.restrict U, φ₀ x ≤ W1p.value w x) →
      ∀ᵐ x ∂volume.restrict U, W1p.value uU x ≤ W1p.value w x) ∧
    (∀ w : W1p volume U 2,
      (∀ v : W1p0 volume U 2,
        TauCeti.PDE.energyFormH1 (fun _ => 1) 0 0 w (v : W1p volume U 2) = 0) →
      (∀ᵐ x ∂volume.restrict U, W1p.value w x ≤ φ₀ x) →
      ∀ᵐ x ∂volume.restrict U, W1p.value w x ≤ W1p.value uU x) := by
  let gU : W1p volume U 2 := W1p.restrictL hUB (W1p.ofTestFunctionₗ volume (unitBallOpen m) 2 φ₀)
  have hU_ball : (U : Set (EuclideanSpace ℝ (Fin (m + 3)))) ⊆ ball 0 1 := hUB
  have hgUv : ⇑(W1p.value gU) =ᵐ[volume.restrict U] (φ₀ : _ → ℝ) := by
    have hφ_U : ⇑(W1p.value (W1p.ofTestFunctionₗ volume (unitBallOpen m) 2 φ₀)) =ᵐ[
        volume.restrict (U : Set (EuclideanSpace ℝ (Fin (m + 3))))] (φ₀ : _ → ℝ) :=
      ae_restrict_of_ae_restrict_of_subset hU_ball
        (W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := unitBallOpen m) (p := 2) φ₀)
    filter_upwards [W1p.value_restrictL_ae (mu := volume) (p := 2) hUB
        (W1p.ofTestFunctionₗ volume (unitBallOpen m) 2 φ₀), hφ_U] with x h1 h2
    exact h1.trans h2
  refine ⟨?_, ?_⟩
  · intro w hw hφw
    have hbd : W1p.posPart (by norm_num) (uU - w) ∈ w1p0Submodule volume U 2 := by
      rw [show uU - w = (uU - gU) - (w - gU) by abel]
      refine W1p.posPart_sub_mem_w1p0Submodule (by norm_num) huU_sub ?_
      filter_upwards [W1p.value_sub_ae w gU, hgUv, hφw] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2]
      linarith
    exact value_le_of_weak_harmonic_posPart_mem hU_ball huU_harm hw hbd
  · intro w hw hwφ
    have hbd : W1p.posPart (by norm_num) (w - uU) ∈ w1p0Submodule volume U 2 := by
      rw [show w - uU = (-(uU - gU)) - (gU - w) by abel]
      refine W1p.posPart_sub_mem_w1p0Submodule (by norm_num)
        ((w1p0Submodule volume U 2).neg_mem huU_sub) ?_
      filter_upwards [W1p.value_sub_ae gU w, hgUv, hwφ] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2]
      linarith
    exact value_le_of_weak_harmonic_posPart_mem hU_ball hw huU_harm hbd

/-- Pointwise `[0, 1]` bounds on `h` from weak comparison against the constants `0` and `1`. -/
private lemma harmonic_bounds_zero_one_of_comparison
    {U : Opens (EuclideanSpace ℝ (Fin (m + 3)))}
    [IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (m + 3)))))]
    {φ₀ : 𝓓(unitBallOpen m, ℝ)} (hφ₀_01 : ∀ x, φ₀ x ∈ Icc 0 1)
    {uU : W1p (volume : Measure (EuclideanSpace ℝ (Fin (m + 3)))) U 2}
    {h : EuclideanSpace ℝ (Fin (m + 3)) → ℝ}
    (hh_harm : HarmonicOnNhd h U) (hh_ae : W1p.value uU =ᵐ[volume.restrict U] h)
    (hcomp_upper : ∀ w : W1p volume U 2,
      (∀ v : W1p0 volume U 2,
        TauCeti.PDE.energyFormH1 (fun _ => 1) 0 0 w (v : W1p volume U 2) = 0) →
      (∀ᵐ x ∂volume.restrict U, φ₀ x ≤ W1p.value w x) →
      ∀ᵐ x ∂volume.restrict U, W1p.value uU x ≤ W1p.value w x)
    (hcomp_lower : ∀ w : W1p volume U 2,
      (∀ v : W1p0 volume U 2,
        TauCeti.PDE.energyFormH1 (fun _ => 1) 0 0 w (v : W1p volume U 2) = 0) →
      (∀ᵐ x ∂volume.restrict U, W1p.value w x ≤ φ₀ x) →
      ∀ᵐ x ∂volume.restrict U, W1p.value w x ≤ W1p.value uU x) :
    ∀ x ∈ (U : Set _), 0 ≤ h x ∧ h x ≤ 1 := by
  have hc0 : ⇑(W1p.value (W1p.const (mu := volume) (Omega := U) (p := 2) 0)) =ᵐ[
      volume.restrict U] Function.const _ (0 : ℝ) := by
    rw [W1p.value_const]
    exact Lp.coeFn_const 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (m + 3))))) 0
  have hc1 : ⇑(W1p.value (W1p.const (mu := volume) (Omega := U) (p := 2) 1)) =ᵐ[
      volume.restrict U] Function.const _ (1 : ℝ) := by
    rw [W1p.value_const]
    exact Lp.coeFn_const 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (m + 3))))) 1
  have hge0_ae : ∀ᵐ x ∂volume.restrict U, (0 : ℝ) ≤ h x := by
    have h0 := hcomp_lower (W1p.const 0) (energyFormH1_const_zero 0) (by
      filter_upwards [hc0] with x hx
      rw [hx, Function.const_apply]
      exact (hφ₀_01 x).1)
    filter_upwards [h0, hc0, hh_ae] with x h1 h2 h3
    rw [h2, Function.const_apply] at h1
    linarith
  have hle1_ae : ∀ᵐ x ∂volume.restrict U, h x ≤ 1 := by
    have h1 := hcomp_upper (W1p.const 1) (energyFormH1_const_zero 1) (by
      filter_upwards [hc1] with x hx
      rw [hx, Function.const_apply]
      exact (hφ₀_01 x).2)
    filter_upwards [h1, hc1, hh_ae] with x h1' h2 h3
    rw [h2, Function.const_apply] at h1'
    linarith
  have hmin_eq : EqOn (fun x => min (h x) 0) (fun _ => (0 : ℝ)) U :=
    Measure.eqOn_open_of_ae_eq (hge0_ae.mono fun x hx => min_eq_right hx) U.isOpen
      (ContinuousOn.inf hh_harm.contDiffOn.continuousOn continuousOn_const) continuousOn_const
  have hmax_eq : EqOn (fun x => max (h x) 1) (fun _ => (1 : ℝ)) U :=
    Measure.eqOn_open_of_ae_eq (hle1_ae.mono fun x hx => max_eq_right hx) U.isOpen
      (ContinuousOn.sup hh_harm.contDiffOn.continuousOn continuousOn_const) continuousOn_const
  intro x hx
  refine ⟨?_, ?_⟩
  · have := hmin_eq hx; simp only [min_eq_right_iff] at this; exact this
  · have := hmax_eq hx; simp only [max_eq_right_iff] at this; exact this

/-- Existence of the classical and Sobolev capacitary potential for any finite union of closed
balls inside the unit ball of `ℝ^{m+3}`. -/
theorem exists_capacitaryPotential {s : Finset (EuclideanSpace ℝ (Fin (m + 3)) × ℝ)}
    (hs : isFiniteClosedBallUnionIn s (ball 0 1)) :
    Nonempty (CapacitaryPotential m s) := by
  classical
  set B₁ : Opens (EuclideanSpace ℝ (Fin (m + 3))) := unitBallOpen m
  set F : Set (EuclideanSpace ℝ (Fin (m + 3))) := closedBallUnion s
  have hF_cpt : IsCompact F := isCompact_closedBallUnion s
  have hF_sub : F ⊆ (B₁ : Set _) := closedBallUnion_subset hs
  set U : Opens (EuclideanSpace ℝ (Fin (m + 3))) :=
    ⟨ball 0 1 \ F, isOpen_ball.sdiff hF_cpt.isClosed⟩
  have hUB : U ≤ B₁ := sdiff_subset
  have hU_ball : (U : Set (EuclideanSpace ℝ (Fin (m + 3)))) ⊆ ball 0 1 := sdiff_subset
  have hfinU : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (m + 3))))) :=
    isFiniteMeasure_restrict.2 ((isBounded_ball.subset hU_ball).measure_lt_top (μ := volume)).ne
  obtain ⟨φ₀, hφ₀_one, hφ₀_01⟩ :=
    TestFunction.exists_eventually_eq_one (n := (⊤ : ℕ∞)) hF_cpt hF_sub
  obtain ⟨uU, h, huU_sub, huU_harm, hh_harm, hh_ae⟩ :=
    exists_weak_dirichlet_solution hUB φ₀
  obtain ⟨hcomp_upper, hcomp_lower⟩ :=
    weak_comparison_of_dirichlet_solution hUB φ₀ huU_sub huU_harm
  have hh_01 : ∀ x ∈ (U : Set _), 0 ≤ h x ∧ h x ≤ 1 :=
    harmonic_bounds_zero_one_of_comparison hφ₀_01 hh_harm hh_ae hcomp_upper hcomp_lower
  let gU : W1p volume U 2 := W1p.restrictL hUB (W1p.ofTestFunctionₗ volume B₁ 2 φ₀)
  have hh_tendsto : ∀ ξ ∈ frontier (U : Set _), Tendsto h (𝓝[U] ξ) (𝓝 (φ₀ ξ)) := fun ξ hξ => by
    obtain ⟨y, hy_not, hy_dist⟩ := exists_exterior_newtonian_barrier hs hξ
    exact tendsto_harmonic_at_frontier_of_barrier hU_ball hφ₀_01 hh_harm hh_ae hcomp_upper
      hcomp_lower hξ hy_not hy_dist
  let u : EuclideanSpace ℝ (Fin (m + 3)) → ℝ :=
    fun x => if x ∈ (U : Set _) then h x else if x ∈ F then 1 else 0
  let vExt : W1p0 volume B₁ 2 := W1p0.extendByZeroL hUB ⟨uU - gU, huU_sub⟩
  let uSob : W1p0 volume B₁ 2 :=
    ⟨W1p.ofTestFunctionₗ volume B₁ 2 φ₀, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ₀⟩ + vExt
  have hφ₀_on_F : ∀ x ∈ F, φ₀ x = 1 := fun x hx =>
    mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hφ₀_one x hx)
  have hu_U : ∀ x ∈ (U : Set _), u x = h x := fun x hx => by
    simp only [u, hx, ↓reduceIte]
  have hu_F : ∀ x ∈ F, u x = 1 := fun x hxF => by
    have hxU : x ∉ (U : Set _) := fun hm => hm.2 hxF
    simp only [u, hxU, hxF, ↓reduceIte]
  have hu_out : ∀ x ∉ ball (0 : EuclideanSpace ℝ (Fin (m + 3))) 1, u x = 0 := fun x hxB => by
    have hxU : x ∉ (U : Set _) := fun hm => hxB hm.1
    have hxF : x ∉ F := fun hm => hxB (hF_sub hm)
    simp only [u, hxU, hxF, ↓reduceIte]
  have hu_cont : ContinuousOn u (closedBall 0 1) :=
    continuousOn_closedBall_capacitary_extension hF_cpt hF_sub hφ₀_on_F hu_U hu_F hu_out
      hh_harm hh_tendsto
  have hu_ae : W1p.value (uSob : W1p volume B₁ 2) =ᵐ[volume.restrict (ball 0 1)] u := by
    have hadd : ⇑(W1p.value (uSob : W1p volume B₁ 2)) =ᵐ[volume.restrict B₁]
        ⇑(W1p.value (W1p.ofTestFunctionₗ volume B₁ 2 φ₀)) +
          ⇑(W1p.value (vExt : W1p volume B₁ 2)) :=
      W1p.value_add_ae (W1p.ofTestFunctionₗ volume B₁ 2 φ₀) (vExt : W1p volume B₁ 2)
    have hvext : ⇑(W1p.value (vExt : W1p volume B₁ 2)) =ᵐ[volume.restrict B₁]
        (U : Set _).indicator (⇑(W1p.value (uU - gU))) := by
      rw [W1p0.value_extendByZeroL]
      exact coeFn_extendByZeroLpₗᵢ ℝ U.isOpen.measurableSet.nullMeasurableSet hUB
        (W1p.value (uU - gU))
    have hgUv : ⇑(W1p.value gU) =ᵐ[volume.restrict U] (φ₀ : _ → ℝ) := by
      have hφ_U : ⇑(W1p.value (W1p.ofTestFunctionₗ volume B₁ 2 φ₀)) =ᵐ[
          volume.restrict (U : Set (EuclideanSpace ℝ (Fin (m + 3))))] (φ₀ : _ → ℝ) :=
        ae_restrict_of_ae_restrict_of_subset hU_ball
          (W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := B₁) (p := 2) φ₀)
      filter_upwards [W1p.value_restrictL_ae (mu := volume) (p := 2) hUB
          (W1p.ofTestFunctionₗ volume B₁ 2 φ₀), hφ_U] with x h1 h2
      exact h1.trans h2
    have hsub_ae : ∀ᵐ x ∂volume.restrict B₁, x ∈ (U : Set _) →
        W1p.value (uU - gU) x = h x - φ₀ x := by
      have h1 : ⇑(W1p.value (uU - gU)) =ᵐ[volume.restrict U]
          ⇑(W1p.value uU) - ⇑(W1p.value gU) :=
        W1p.value_sub_ae uU gU
      have hU_ae : ∀ᵐ x ∂volume.restrict U, W1p.value (uU - gU) x = h x - φ₀ x := by
        filter_upwards [h1, hh_ae, hgUv] with x hx1 hx2 hx3
        rw [hx1, Pi.sub_apply, hx2, hx3]
      rw [ae_restrict_iff' U.isOpen.measurableSet] at hU_ae
      exact ae_restrict_of_ae hU_ae
    filter_upwards [hadd, hvext, hsub_ae,
      W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := B₁) (p := 2) φ₀,
      ae_restrict_mem isOpen_ball.measurableSet] with x h1 h2 h3 h4 hxB
    rw [h1, Pi.add_apply, h4, h2]
    by_cases hxU : x ∈ (U : Set _)
    · rw [Set.indicator_of_mem hxU, h3 hxU, hu_U x hxU]; ring
    · have hxF : x ∈ F := by by_contra hnot; exact hxU ⟨hxB, hnot⟩
      rw [Set.indicator_of_notMem hxU, add_zero, hφ₀_on_F x hxF, hu_F x hxF]
  have hgrad_F : ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 3))) 1),
      x ∈ F → W1p.gradient (uSob : W1p volume B₁ 2) x = 0 := by
    filter_upwards [W1p.gradient_ae_eq_zero_on_level_set (by norm_num)
      (uSob : W1p volume B₁ 2) 1, hu_ae] with x hlev hval hxF
    exact hlev (hval.trans (hu_F x hxF))
  have hres_uSob : W1p.restrictL hUB (uSob : W1p volume B₁ 2) = uU := by
    have h1 : W1p.restrictL hUB (uSob : W1p volume B₁ 2) =
        W1p.restrictL hUB (W1p.ofTestFunctionₗ volume B₁ 2 φ₀) +
          W1p.restrictL hUB (vExt : W1p volume B₁ 2) := map_add _ _ _
    rw [h1, W1p0.restrictL_extendByZeroL hUB ⟨uU - gU, huU_sub⟩]
    dsimp only [gU]
    abel
  have hu_nn : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 3))) 1, 0 ≤ u x := fun x _ => by
    by_cases hxU : x ∈ (U : Set _)
    · rw [hu_U x hxU]; exact (hh_01 x hxU).1
    · by_cases hxF : x ∈ F
      · rw [hu_F x hxF]; norm_num
      · simp only [u, hxU, hxF, ↓reduceIte, le_refl]
  have hu_le1 : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 3))) 1, u x ≤ 1 := fun x _ => by
    by_cases hxU : x ∈ (U : Set _)
    · rw [hu_U x hxU]; exact (hh_01 x hxU).2
    · by_cases hxF : x ∈ F
      · rw [hu_F x hxF]
      · simp only [u, hxU, hxF, ↓reduceIte, zero_le_one]
  have hu_zero : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin (m + 3))) 1, u x = 0 := fun x hxS =>
    hu_out x (by
      rw [mem_ball_zero_iff, not_lt]
      exact (mem_sphere_zero_iff_norm.mp hxS).ge)
  have hu_harm : HarmonicOnNhd u (ball 0 1 \ F) := fun x hxU => by
    have hev : u =ᶠ[𝓝 x] h := eventually_of_mem (U.isOpen.mem_nhds hxU) fun y hy => hu_U y hy
    exact (harmonicAt_congr_nhds hev).2 (hh_harm x hxU)
  have hu_subneg : TauCeti.SubharmonicOn (-u) (ball 0 1) := by
    refine ⟨hu_cont.neg.mono ball_subset_closedBall, fun x hx => ?_⟩
    by_cases hxU : x ∈ (U : Set _)
    · obtain ⟨r₀, hr₀, hr₀U⟩ := nhds_basis_closedBall.mem_iff.mp (U.isOpen.mem_nhds hxU)
      refine (eventually_of_mem (Ioo_mem_nhdsGT hr₀) fun r hr => ?_).frequently
      have hsub : closedBall x r ⊆ (U : Set _) :=
        (closedBall_subset_closedBall hr.2.le).trans hr₀U
      exact ((hu_harm.mono hsub).neg.setAverage_ball_eq (μ := volume) hr.1).ge
    · have hxF : x ∈ F := by by_contra hnot; exact hxU ⟨hx, hnot⟩
      obtain ⟨r₀, hr₀, hr₀B⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hx)
      refine (eventually_of_mem (Ioo_mem_nhdsGT hr₀) fun r hr => ?_).frequently
      have hsub : closedBall x r ⊆ closedBall (0 : EuclideanSpace ℝ (Fin (m + 3))) 1 :=
        (closedBall_subset_closedBall hr.2.le).trans (hr₀B.trans ball_subset_closedBall)
      have hint : IntegrableOn (-u) (ball x r) volume :=
        ((hu_cont.neg.mono hsub).integrableOn_compact
          (isCompact_closedBall x r)).mono_set ball_subset_closedBall
      have hpos_vol : 0 < volume.real (ball x r) :=
        ENNReal.toReal_pos (measure_ball_pos volume x hr.1).ne' measure_ball_lt_top.ne
      rw [Pi.neg_apply, hu_F x hxF, setAverage_eq, smul_eq_mul, ← div_eq_inv_mul,
        le_div_iff₀ hpos_vol]
      calc (-1 : ℝ) * volume.real (ball x r)
          = ∫ _ in ball x r, (-1 : ℝ) := by simp [mul_comm]
        _ ≤ ∫ y in ball x r, (-u) y :=
            setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne)) hint
              measurableSet_ball fun y hy => by
                simpa using neg_le_neg (hu_le1 y (hsub (ball_subset_closedBall hy)))
  refine ⟨⟨u, uSob, hu_cont, hu_nn, hu_le1, hu_F, hu_zero, hu_harm, hu_subneg, hu_ae,
    hgrad_F, fun _ v => ?_⟩⟩
  rw [hres_uSob]
  exact huU_harm v

end CapacitaryPotential

end TauCeti.Wiener

end
