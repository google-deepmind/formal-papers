/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Brezzi

import PaperLib.Analysis.EllipticBoundarySystems.BogovskiiGluing
import PaperLib.Analysis.EllipticBoundarySystems.StokesMixedReg
import PaperLib.Analysis.PDE.ZarembaBreakdown
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Bogovskii Divergence Right Inverse, Babuška--Brezzi Inf--Sup, and Stationary Stokes Regularity
Foundations (under standard Lean axioms), witnesses, sharpness counterexamples, and the two
canonical
proved megatheorems for the divergence equation and stationary mixed-boundary Stokes systems in
$\mathbb{R}^d$.

## Main declarations
* Divergence & FSI compensation: `TauCeti.PDE.integral_sobolevDivH10L_eq_zero`,
  `TauCeti.PDE.sobolevDivH10ZeroMeanL`, `TauCeti.PDE.coe_sobolevDivH10ZeroMeanL_apply`,
  `TauCeti.PDE.oneDimIooOpens`, `TauCeti.PDE.volume_oneDimIooOpens_lt_top`,
  `TauCeti.PDE.bogovskii_oneDim_Ioo_base`, `TauCeti.PDE.not_exists_bogovskii_without_zeroMean`,
  `TauCeti.PDE.not_exists_bogovskii_disconnected`, `TauCeti.PDE.fluidToSolidCompensationL`,
  `TauCeti.PDE.fluidToSolidCompensationL_restrict_fluid_ae`,
  `TauCeti.PDE.norm_fluidToSolidCompensationL_le`, `TauCeti.PDE.fluidDivL`,
  `TauCeti.PDE.dirichletStokesPressureBilin`, `TauCeti.PDE.coupledFluidPressureBilin`.
* Weak Stokes & sharpness: `TauCeti.PDE.IsWeakDirichletStokesSolution`,
  `TauCeti.PDE.IsWeakMixedStokesSolution`, `TauCeti.PDE.dirichletStokes_zero_ball_witness`,
  `TauCeti.PDE.mixedStokes_constPressure_ball_witness`,
  `TauCeti.PDE.not_isWeakDirichletStokesSolution_nonzero_rhs`,
  `TauCeti.PDE.not_stokes_regularity_zero_viscosity`.
* Megatheorems: `TauCeti.PDE.bogovskii_divergence_right_inverse`,
  `TauCeti.PDE.stokes_mixed_boundary_regularity`.
* Corollaries: `TauCeti.PDE.satisfiesInfSupWith_dirichletStokes`,
  `TauCeti.PDE.necas_negative_norm_gradient_inequality`,
  `TauCeti.PDE.existsUnique_weakDirichletStokes`,
  `TauCeti.PDE.satisfiesInfSupWith_coupledFluidStructure`,
  `TauCeti.PDE.existsUnique_fluidPressure_of_ker_fluidDiv`,
  `TauCeti.PDE.existsUnique_dirichletStokes_higherRegularity`,
  `TauCeti.PDE.stokes_fsi_fluid_regularity`. -/

public section
noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Private `L²` and Abstract Saddle-Point Helpers -/

section Helpers

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private abbrev L2D {d : ℕ} (Ω : Opens (Euc d)) := Lp ℝ 2 (volume.restrict (Ω : Set (Euc d)))

private lemma inner_lpConstOne_eq_integral {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {S : Set E} [IsFiniteMeasure (μ.restrict S)] (f : Lp ℝ 2 (μ.restrict S)) :
    ⟪Lp.const 2 (μ.restrict S) (1 : ℝ), f⟫_ℝ = ∫ x in S, (f : E → ℝ) x ∂μ := by
  rw [L2.inner_def]
  exact integral_congr_ae <| (Lp.coeFn_const 2 (μ.restrict S) (1 : ℝ)).mono fun _ hx ↦ by
    dsimp only; rw [hx]; simp [RCLike.inner_apply]

private lemma l2_norm_sq_eq_integral {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖(f : E → ℝ) x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_self_eq_norm_sq _)

private lemma norm_sq_lpConstOne {E : Type*} [MeasurableSpace E] {μ : Measure E} {S : Set E}
    [IsFiniteMeasure (μ.restrict S)] : ‖Lp.const 2 (μ.restrict S) (1 : ℝ)‖ ^ 2 = (μ S).toReal := by
  rw [← real_inner_self_eq_norm_sq, inner_lpConstOne_eq_integral,
    integral_congr_ae (Lp.coeFn_const 2 (μ.restrict S) (1 : ℝ))]
  simp [Measure.real_def]

private lemma lp_coeFn_finset_sum {E ι : Type*} [MeasurableSpace E] {μ : Measure E}
    (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    ((∑ i ∈ s, f i : Lp ℝ 2 μ) : E → ℝ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : E → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Lp.coeFn_zero ℝ 2 μ).mono fun _ hx ↦ by simpa using hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

private lemma inner_zero_left_of_eq {Y : Type*} [SeminormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] {x y : Y} (hx : x = 0) : ⟪x, y⟫_ℝ = 0 := by rw [hx, inner_zero_left]

private lemma stokes_zero_eq_of_zero {G Q F : Type*} [SeminormedAddCommGroup G]
    [InnerProductSpace ℝ G] [SeminormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [SeminormedAddCommGroup F] [InnerProductSpace ℝ F] (ν : ℝ) {gu gv : G} {p dv : Q} {f vv : F}
    (hg : gu = 0) (hp : p = 0) (hf : f = 0) : ν * ⟪gu, gv⟫_ℝ - ⟪p, dv⟫_ℝ = ⟪f, vv⟫_ℝ := by
  rw [hg, hp, hf, inner_zero_left, inner_zero_left, inner_zero_left]; ring

private lemma stokes_mixed_zero_eq_of_zero {G Q F : Type*} [SeminormedAddCommGroup G]
    [InnerProductSpace ℝ G] [SeminormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [SeminormedAddCommGroup F] [InnerProductSpace ℝ F] (ν : ℝ) {gu gv : G} {p dv : Q} {f vv : F}
    {g : ℝ} (hg : gu = 0) (hp : ⟪p, dv⟫_ℝ = 0) (hf : f = 0) (hgn : g = 0) :
    ν * ⟪gu, gv⟫_ℝ - ⟪p, dv⟫_ℝ = ⟪f, vv⟫_ℝ + g := by
  rw [hg, inner_zero_left, hp, hf, inner_zero_left, hgn]; ring

private lemma eq_zero_of_stokes_zero_eq {V G Q F : Type*} [NormedAddCommGroup V]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ν C : ℝ} (hν : 0 < ν)
    (hC : 0 < C) {u : V} {gu : G} {p du : Q} {vu : F} (hpoinc : C * ‖u‖ ^ 2 ≤ ‖gu‖ ^ 2)
    (heq : ν * ⟪gu, gu⟫_ℝ - ⟪p, du⟫_ℝ = ⟪(0 : F), vu⟫_ℝ) (hdu : du = 0) : u = 0 := by
  rw [hdu, inner_zero_right, sub_zero, inner_zero_left, real_inner_self_eq_norm_sq] at heq
  have hgu : ‖gu‖ ^ 2 = 0 := (mul_eq_zero.mp heq).resolve_left hν.ne'
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right (hgu ▸ hpoinc) hC) (sq_nonneg _)))

private lemma add_bound_of_zero_terms {X Y U P : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] [SeminormedAddCommGroup U] [SeminormedAddCommGroup P]
    {C_r C_w sf sg su sp : ℝ} {u : U} {p : P} (hCr : 0 < C_r)
    (hbound : sf + sg ≤ C_r * (su + sp + ‖(0 : X)‖ + ‖(0 : Y)‖ + ‖u‖ + ‖p‖))
    (hwp : ‖u‖ + ‖p‖ ≤ C_w * (su + sp)) : sf + sg ≤ C_r * (1 + C_w) * (su + sp) := by
  rw [norm_zero, norm_zero, add_zero, add_zero] at hbound
  nlinarith

private lemma sub_inner_zero_left_eq_zero {G Q : Type*} [SeminormedAddCommGroup G]
    [InnerProductSpace ℝ G] [SeminormedAddCommGroup Q] [InnerProductSpace ℝ Q] (ν : ℝ)
    {x y : G} {z : Q} (h : ⟪x, y⟫_ℝ = 0) : ν * ⟪x, y⟫_ℝ - ⟪(0 : Q), z⟫_ℝ = 0 := by
  rw [h, mul_zero, inner_zero_left, sub_zero]

private lemma integral_eq_zero_of_lp_eq_ae {E : Type*} [MeasurableSpace E] {μ₁ μ₂ : Measure E}
    {f₁ g₁ : Lp ℝ 2 μ₁} {f₂ g₂ : Lp ℝ 2 μ₂} (h₁ : f₁ = g₁) (h₂ : f₂ = g₂)
    (hae : (g₁ : E → ℝ) =ᵐ[μ₁] (g₂ : E → ℝ)) (h0 : ∫ x, (f₁ : E → ℝ) x ∂μ₁ = 0) :
    ∫ x, (f₂ : E → ℝ) x ∂μ₁ = 0 := by rw [h₂, ← integral_congr_ae hae, ← h₁]; exact h0

private lemma satisfiesInfSupWith_of_rightInverse {V Q : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup Q] [NormedSpace ℝ Q] {b : V →L[ℝ] Q →L[ℝ] ℝ} {β : ℝ}
    (hβ : 0 < β) (h : ∀ q : Q, ∃ v : V, b v q = ‖q‖ ^ 2 ∧ ‖v‖ ≤ β⁻¹ * ‖q‖) :
    b.flip.SatisfiesInfSupWith β := by
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]; refine ⟨hβ, fun q ↦ ?_⟩
  by_cases hq : q = 0
  · subst hq; simp
  obtain ⟨v, hv_eq, hv_le⟩ := h q
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have h1 : ‖q‖ ^ 2 ≤ ‖b.flip q‖ * ‖v‖ := by
    rw [← hv_eq, ← b.flip_apply]; exact (le_abs_self _).trans ((b.flip q).le_opNorm v)
  have h3 : ‖q‖ ^ 2 ≤ ‖b.flip q‖ * (β⁻¹ * ‖q‖) :=
    h1.trans (mul_le_mul_of_nonneg_left hv_le (norm_nonneg _))
  have h2 : β * ‖q‖ ^ 2 ≤ ‖b.flip q‖ * ‖q‖ := by
    simpa [mul_left_comm, mul_assoc, hβ.ne'] using mul_le_mul_of_nonneg_left h3 hβ.le
  nlinarith

private lemma existsUnique_multiplier_of_ker {V Q : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [CompleteSpace Q] (div : V →L[ℝ] Q) {β : ℝ}
    (hb : (-(innerSL ℝ).bilinearComp div (ContinuousLinearMap.id ℝ Q)).flip.SatisfiesInfSupWith β)
    (L : StrongDual ℝ V) (hL : ∀ v : V, div v = 0 → L v = 0) :
    ∃! p : Q, ∀ v : V, -⟪div v, p⟫_ℝ = L v := by
  let a : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
  let b : V →L[ℝ] Q →L[ℝ] ℝ := -(innerSL ℝ).bilinearComp div (ContinuousLinearMap.id ℝ Q)
  have hb_app : ∀ v q, b v q = -⟪div v, q⟫_ℝ := fun v q ↦ by
    simp [b, neg_apply, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]
  have ha : ∀ v ∈ b.toLinearMap.ker, (1 : ℝ) * ‖v‖ ^ 2 ≤ a v v := fun v _ ↦ by
    rw [one_mul, innerSL_apply_apply, real_inner_self_eq_norm_sq]
  obtain ⟨⟨u, p⟩, ⟨h1, h2⟩, huniq⟩ :=
    ContinuousLinearMap.existsUnique_saddlePoint zero_lt_one ha hb L 0
  have hdu : div u = 0 := by
    have h0 := h2 (div u); rw [hb_app, zero_apply, neg_eq_zero] at h0
    exact (@inner_self_eq_zero ℝ Q _ _ _).mp h0
  have hu0 : u = 0 := by
    have ht := h1 u
    rw [hb_app, hdu, inner_zero_left, neg_zero, add_zero, hL u hdu, innerSL_apply_apply] at ht
    exact (@inner_self_eq_zero ℝ V _ _ _).mp ht
  refine ⟨p, fun v ↦ by simpa [hu0, a, hb_app, innerSL_apply_apply] using h1 v, fun p' hp' ↦
    congrArg Prod.snd (huniq (0, p') ⟨fun v ↦ by
      simpa [a, hb_app, innerSL_apply_apply] using hp' v, fun _ ↦ by simp [zero_apply]⟩)⟩

private lemma existsUnique_stokes_saddlePoint_abstract {V Q G F : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [CompleteSpace Q] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {ν cP β : ℝ} (hν : 0 < ν) (hcP : 0 < cP) (grad : V →L[ℝ] G)
    (div : V →L[ℝ] Q) (val : V →L[ℝ] F) (hpoinc : ∀ v : V, cP * ‖v‖ ^ 2 ≤ ‖grad v‖ ^ 2)
    (hval : ∀ v : V, ‖val v‖ ≤ ‖v‖)
    (hb : (-(innerSL ℝ).bilinearComp div (ContinuousLinearMap.id ℝ Q)).flip.SatisfiesInfSupWith β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : F) (g : Q),
      (∃! up : V × Q,
        (∀ v : V, ν * ⟪grad up.1, grad v⟫_ℝ - ⟪up.2, div v⟫_ℝ = ⟪f, val v⟫_ℝ) ∧ div up.1 = g) ∧
      ∀ u p, (∀ v : V, ν * ⟪grad u, grad v⟫_ℝ - ⟪p, div v⟫_ℝ = ⟪f, val v⟫_ℝ) ∧ div u = g →
        ‖u‖ + ‖p‖ ≤ C * (‖f‖ + ‖g‖) := by
  let a : V →L[ℝ] V →L[ℝ] ℝ := ν • (innerSL ℝ).bilinearComp grad grad
  let b : V →L[ℝ] Q →L[ℝ] ℝ := -(innerSL ℝ).bilinearComp div (ContinuousLinearMap.id ℝ Q)
  have hα : 0 < ν * cP := mul_pos hν hcP
  have hβ_pos : 0 < β := hb.pos
  have ha : ∀ v ∈ b.toLinearMap.ker, (ν * cP) * ‖v‖ ^ 2 ≤ a v v := fun v _ ↦ by
    simp only [a, smul_apply, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply,
      smul_eq_mul, real_inner_self_eq_norm_sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hpoinc v) hν.le
  let C₁ : ℝ := 1 / (ν * cP) + (1 / β) * (1 + ‖a‖ / (ν * cP))
  let C₂ : ℝ := (1 / β) * (1 + ‖a‖ / (ν * cP)) + (‖a‖ / β ^ 2) * (1 + ‖a‖ / (ν * cP))
  refine ⟨max C₁ C₂ + 1, by positivity, fun f g ↦ ?_⟩
  let Flin : StrongDual ℝ V := (innerSL ℝ f).comp val
  let Glin : StrongDual ℝ Q := -(innerSL ℝ g)
  have hF_norm : ‖Flin‖ ≤ ‖f‖ := Flin.opNorm_le_bound (norm_nonneg f) fun v ↦
    (abs_real_inner_le_norm f (val v)).trans (mul_le_mul_of_nonneg_left (hval v) (norm_nonneg f))
  have hG_norm : ‖Glin‖ ≤ ‖g‖ := by
    rw [show ‖Glin‖ = ‖innerSL ℝ g‖ from norm_neg _, innerSL_apply_norm]
  have hequiv : ∀ up : V × Q, ((∀ v, a up.1 v + b v up.2 = Flin v) ∧ (∀ q, b up.1 q = Glin q)) ↔
      ((∀ v : V, ν * ⟪grad up.1, grad v⟫_ℝ - ⟪up.2, div v⟫_ℝ = ⟪f, val v⟫_ℝ) ∧ div up.1 = g) :=
    fun up ↦ and_congr (forall_congr' fun v ↦ by
      simp only [a, b, Flin, smul_apply, ContinuousLinearMap.bilinearComp_apply,
        ContinuousLinearMap.comp_apply, innerSL_apply_apply, neg_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, ← sub_eq_add_neg, real_inner_comm (div v)])
      ⟨fun hq ↦ by
        have hd0 := hq (div up.1 - g)
        simp only [b, Glin, neg_apply, ContinuousLinearMap.bilinearComp_apply,
          ContinuousLinearMap.id_apply, innerSL_apply_apply] at hd0
        exact sub_eq_zero.mp ((@inner_self_eq_zero ℝ Q _ _ _).mp
          (by rw [inner_sub_left, neg_inj.mp hd0, sub_self])),
      fun hdiv q ↦ by
        simp only [b, Glin, neg_apply, ContinuousLinearMap.bilinearComp_apply,
          ContinuousLinearMap.id_apply, innerSL_apply_apply, hdiv]⟩
  refine ⟨by simpa only [hequiv] using
      ContinuousLinearMap.existsUnique_saddlePoint hα ha hb Flin Glin, fun u p hsol ↦ ?_⟩
  have hsol' := (hequiv (u, p)).mpr hsol
  have heq := ContinuousLinearMap.eq_brezziSolution hα ha hb hsol'.1 hsol'.2
  have hu_le : ‖u‖ ≤ 1 / (ν * cP) * ‖Flin‖ + 1 / β * (1 + ‖a‖ / (ν * cP)) * ‖Glin‖ := by
    have hu_eq : u = (a.brezziSolution b hα ha hb Flin Glin).1 := congrArg Prod.fst heq
    rw [hu_eq, ContinuousLinearMap.brezziSolution_fst]
    exact ContinuousLinearMap.norm_brezziPrimal_le a b hα ha hb Flin Glin
  have hp_le : ‖p‖ ≤ 1 / β * (1 + ‖a‖ / (ν * cP)) * ‖Flin‖ +
      ‖a‖ / β ^ 2 * (1 + ‖a‖ / (ν * cP)) * ‖Glin‖ := by
    have hp_eq : p = (a.brezziSolution b hα ha hb Flin Glin).2 := congrArg Prod.snd heq
    rw [hp_eq, ContinuousLinearMap.brezziSolution_snd]
    exact ContinuousLinearMap.norm_brezziMultiplier_le a b hα ha hb Flin Glin
  have hsum : ‖u‖ + ‖p‖ ≤ C₁ * ‖f‖ + C₂ * ‖g‖ :=
    (show ‖u‖ + ‖p‖ ≤ C₁ * ‖Flin‖ + C₂ * ‖Glin‖ by dsimp only [C₁, C₂]; linarith).trans
      (add_le_add (mul_le_mul_of_nonneg_left hF_norm (by positivity))
        (mul_le_mul_of_nonneg_left hG_norm (by positivity)))
  nlinarith [le_max_left C₁ C₂, le_max_right C₁ C₂, norm_nonneg f, norm_nonneg g]

private lemma le_mul_of_norm_eq_and_opNorm {V Q X Y : Type*} [SeminormedAddCommGroup V]
    [SeminormedAddCommGroup Q] [NormedSpace ℝ Q] [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (B : Y →L[ℝ] X) (E : Q →L[ℝ] Y)
    {v : V} {q : Q} (hv : ‖v‖ = ‖B (E q)‖) : ‖-v‖ ≤ ((‖B‖ * ‖E‖ + 1)⁻¹)⁻¹ * ‖q‖ := by
  rw [norm_neg, inv_inv, hv]
  exact ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (E.le_opNorm q) (norm_nonneg B))).trans
    (by nlinarith [norm_nonneg q])

end Helpers

/-! ### Section 1: standard Lean axioms Divergence Zero-Mean, 1D Bogovskii Base Case, and
Sharpness -/

section DivergenceZeroMean

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
/-- **Zero-mean property of `H¹₀` weak divergence**: on any finite-measure open set `Ω ⊆ ℝ^d`,
every `u ∈ H¹₀(Ω; ℝ^d)` satisfies `∫_Ω div u = 0`. -/
theorem integral_sobolevDivH10L_eq_zero
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) (u : SobolevH10Vec Ω) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (sobolevDivH10L u : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Euc d))) := ⟨by simpa using hfin⟩
  have hpart : ∀ (i : Fin d) (w : W1p0 volume Ω 2),
      ∫ x in (Ω : Set (Euc d)), (w1pPartialDerivL i (w : W1p volume Ω 2) : Euc d → ℝ) x = 0 := by
    intro i w
    let L : W1p volume Ω 2 →L[ℝ] ℝ :=
      (innerSL ℝ (Lp.const 2 (volume.restrict (Ω : Set (Euc d))) (1 : ℝ))).comp
        (w1pPartialDerivL (Ω := Ω) i)
    have hL : ∀ v, L v = ∫ x in (Ω : Set (Euc d)), (w1pPartialDerivL i v : Euc d → ℝ) x :=
      fun v ↦ inner_lpConstOne_eq_integral (w1pPartialDerivL i v)
    rw [← hL (w : W1p volume Ω 2)]
    refine w1p0Submodule_subset_of_isClosed (isClosed_eq L.continuous continuous_const)
      (fun φ ↦ ?_) w.property
    change L (W1p.ofTestFunctionₗ volume Ω 2 φ) = 0; rw [hL]
    let e_i : Euc d := EuclideanSpace.single i (1 : ℝ)
    let Φ := TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ e_i) φ
    have hdiv : ∀ x, TestFunction.divergenceCLM Φ x = ⟪∇ (φ : Euc d → ℝ) x, e_i⟫_ℝ := fun x ↦ by
      rw [TestFunction.divergenceCLM_postcompCLM_toSpanSingleton,
        TestFunction.lineDerivOp_eq_lineDerivCLM ℝ, TestFunction.lineDerivCLM_apply_of_le le_top,
        (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
        ← inner_gradient_left, real_inner_comm]
    have hae : (w1pPartialDerivL i (W1p.ofTestFunctionₗ volume Ω 2 φ) : Euc d → ℝ) =ᵐ[
        volume.restrict (Ω : Set _)] fun x ↦ ⟪∇ (φ : Euc d → ℝ) x, e_i⟫_ℝ := by
      filter_upwards [w1pPartialDerivL_apply_ae i (W1p.ofTestFunctionₗ volume Ω 2 φ),
        gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x h1 h2
      rw [h1, W1p.gradient_ofTestFunctionₗ, h2]
    rw [integral_congr_ae hae, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have h0 : ∇ (φ : Euc d → ℝ) x = 0 := by
        by_contra hne; exact hx (support_gradient_testFunction_subset φ hne)
      rw [h0, inner_zero_left]]
    simpa only [hdiv] using TestFunction.integral_divergenceCLM_eq_zero Φ
  rw [sobolevDivH10L_apply, sobolevDivL_apply,
    integral_congr_ae (lp_coeFn_finset_sum Finset.univ
      (fun i : Fin d ↦ w1pPartialDerivL i (sobolevH10VecInclL u i))),
    integral_finsetSum Finset.univ fun i _ ↦ (Lp.memLp _).integrable one_le_two]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [sobolevH10VecInclL_apply]; exact hpart i (u i)

/-- The zero-mean weak divergence operator `H¹₀(Ω; ℝ^d) →L[ℝ] L²₀(Ω)`. -/
def sobolevDivH10ZeroMeanL (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    SobolevH10Vec Ω →L[ℝ] l2ZeroMeanSubmodule Ω :=
  sobolevDivH10L.codRestrict (l2ZeroMeanSubmodule Ω) fun u ↦
    (mem_l2ZeroMeanSubmodule_iff_of_measure_lt_top hfin _).mpr
      (integral_sobolevDivH10L_eq_zero hfin u)

/-- Definitional unfolding of `sobolevDivH10ZeroMeanL`. -/
theorem sobolevDivH10ZeroMeanL_def (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    sobolevDivH10ZeroMeanL hfin = sobolevDivH10L.codRestrict (l2ZeroMeanSubmodule Ω) fun u ↦
      (mem_l2ZeroMeanSubmodule_iff_of_measure_lt_top hfin _).mpr
        (integral_sobolevDivH10L_eq_zero hfin u) := by rfl

@[simp, grind =]
theorem coe_sobolevDivH10ZeroMeanL_apply (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (u : SobolevH10Vec Ω) :
    (sobolevDivH10ZeroMeanL hfin u :
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) = sobolevDivH10L u := by rfl

/-- The open interval `(a, b)` embedded in `EuclideanSpace ℝ (Fin 1)`. -/
def oneDimIooOpens (a b : ℝ) : Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨{x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b},
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (0 : Fin 1))).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ (0 : Fin 1)) continuous_const)⟩

@[simp, grind =]
theorem mem_oneDimIooOpens {a b : ℝ} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ oneDimIooOpens a b ↔ a < x 0 ∧ x 0 < b := by rfl

private def euclidFin1Equiv : Euc 1 ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  left_inv x := PiLp.ext fun i ↦ by rw [Fin.eq_zero i]
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    have hsq : ‖x 0‖ ^ 2 = ‖x‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
    exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg x))
      (le_of_sq_le_sq hsq.ge (norm_nonneg (x 0)))

/-- The embedded open interval `oneDimIooOpens a b` has finite Lebesgue measure. -/
theorem volume_oneDimIooOpens_lt_top (a b : ℝ) :
    volume (oneDimIooOpens a b : Set (EuclideanSpace ℝ (Fin 1))) < ⊤ := by
  rw [show (oneDimIooOpens a b : Set _) = euclidFin1Equiv ⁻¹' Ioo a b from rfl,
    euclidFin1Equiv.measurePreserving.measure_preimage measurableSet_Ioo.nullMeasurableSet]
  exact measure_Ioo_lt_top

private lemma hasWeakFDerivOn_real_of_lineDeriv {a b : ℝ} {u u' : ℝ → ℝ}
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u u' 1) :
    HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u (fun t ↦ innerSL ℝ (u' t)) := by
  rw [hasWeakFDerivOn_iff]; intro v; rw [hasWeakLineDerivOn_iff_testFunction]
  have h1 := hasWeakLineDerivOn_iff_testFunction.mp h
  refine ⟨inferInstance, h1.2.1, ?_, fun φ ↦ ?_⟩
  · exact (show (fun t ↦ (innerSL ℝ (u' t)) v) = fun t ↦ v • u' t from
      funext fun _ ↦ by simp [innerSL_apply_apply]) ▸ h1.2.2.1.smul v
  · have hline : ∀ t, lineDeriv ℝ (φ : ℝ → ℝ) t v = v * lineDeriv ℝ (φ : ℝ → ℝ) t 1 := fun t ↦ by
      have hd := φ.contDiff.differentiable (by simp) t
      rw [hd.lineDeriv_eq_fderiv, hd.lineDeriv_eq_fderiv, ← smul_eq_mul,
        ← map_smul (fderiv ℝ (φ : ℝ → ℝ) t) v (1 : ℝ), smul_eq_mul, mul_one]
    have hL : ∫ t, lineDeriv ℝ (φ : ℝ → ℝ) t v • u t =
        v * ∫ t, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • u t := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ by
        simp only [smul_eq_mul, hline t, mul_assoc])
    have hR : ∫ t, φ t • (innerSL ℝ (u' t)) v = v * ∫ t, φ t • u' t := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ by
        simp only [smul_eq_mul, innerSL_apply_apply, RCLike.inner_apply, conj_trivial]; ring)
    rw [hL, hR, h1.2.2.2 φ, mul_neg]

private lemma oneDim_primitive_memLp_and_norm {a b : ℝ} (hab : a < b)
    (f : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    let F : ℝ → ℝ := fun t ↦ ∫ s in a..t, (f : ℝ → ℝ) s
    MemLp F 2 (volume.restrict (Ioo a b)) ∧ ∫ t in Ioo a b, ‖F t‖ ^ 2 ≤ (b - a) ^ 2 * ‖f‖ ^ 2 := by
  intro F
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
  have hf_int : IntegrableOn (f : ℝ → ℝ) (Ioo a b) := (Lp.memLp f).integrable one_le_two
  have hF_cont : ContinuousOn F (Icc a b) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hf_int
      (left_mem_Icc.2 hab.le)
  have hF_mem : MemLp F 2 (volume.restrict (Ioo a b)) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hF_cont
    exact MemLp.of_bound ((hF_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
      M ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ hM t (Ioo_subset_Icc_self ht))
  have hcs : ∫ s in Ioo a b, ‖(f : ℝ → ℝ) s‖ ≤ Real.sqrt (b - a) * ‖f‖ := by
    let absLp := (Lp.memLp f).norm.toLp (fun s ↦ ‖(f : ℝ → ℝ) s‖)
    have habs_norm : ‖absLp‖ = ‖f‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
        (Lp.aestronglyMeasurable _)
        ((Lp.memLp f).norm.coeFn_toLp.mono fun _ hx ↦ by rw [hx, norm_norm]))
    have h1_norm : ‖Lp.const 2 (volume.restrict (Ioo a b)) (1 : ℝ)‖ = Real.sqrt (b - a) := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_lpConstOne (μ := volume) (S := Ioo a b),
        Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
    rw [show ∫ s in Ioo a b, ‖(f : ℝ → ℝ) s‖ =
        ⟪Lp.const 2 (volume.restrict (Ioo a b)) (1 : ℝ), absLp⟫_ℝ from
      (integral_congr_ae (Lp.memLp f).norm.coeFn_toLp.symm).trans
        (inner_lpConstOne_eq_integral absLp).symm, ← h1_norm, ← habs_norm]
    exact real_inner_le_norm _ _
  refine ⟨hF_mem, (setIntegral_mono_on
    ((memLp_two_iff_integrable_sq_norm hF_mem.aestronglyMeasurable).mp hF_mem)
    (integrableOn_const (C := (b - a) * ‖f‖ ^ 2) measure_Ioo_lt_top.ne) measurableSet_Ioo
    fun t ht ↦ ?_).trans_eq (by simp [Measure.real, hab.le]; ring)⟩
  have hFt : ‖F t‖ ≤ ∫ s in Ioo a b, ‖(f : ℝ → ℝ) s‖ := by
    rw [show F t = ∫ s in Ioc a t, (f : ℝ → ℝ) s from intervalIntegral.integral_of_le ht.1.le]
    exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_set hf_int.norm
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩))
  simpa [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hab.le)] using
    pow_le_pow_left₀ (norm_nonneg _) (hFt.trans hcs) 2

/-- **Base Case (under standard Lean axioms) 1 (exact 1D Bogovskii right inverse)**: for `a < b`,
integration from `a`
defines an explicit continuous linear right inverse `B : L²₀(a, b) →L[ℝ] H¹₀(a, b; ℝ¹)` to
`sobolevDivH10ZeroMeanL` with `‖B‖ ≤ √((b - a)² + 1)`. -/
theorem bogovskii_oneDim_Ioo_base {a b : ℝ} (hab : a < b) :
    ∃ B : l2ZeroMeanSubmodule (oneDimIooOpens a b) →L[ℝ] SobolevH10Vec (oneDimIooOpens a b),
      (∀ g : l2ZeroMeanSubmodule (oneDimIooOpens a b),
        sobolevDivH10ZeroMeanL (volume_oneDimIooOpens_lt_top a b) (B g) = g) ∧
      ‖B‖ ≤ Real.sqrt ((b - a) ^ 2 + 1) := by
  let I : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have hpre : (oneDimIooOpens a b : Set (Euc 1)) =
      euclidFin1Equiv.toAffineIsometryEquiv ⁻¹' (I : Set ℝ) := rfl
  have hmp : MeasurePreserving euclidFin1Equiv.symm (volume.restrict (Ioo a b))
      (volume.restrict (oneDimIooOpens a b : Set (Euc 1))) := by
    have h1 := euclidFin1Equiv.symm.measurePreserving.restrict_preimage
      (oneDimIooOpens a b).isOpen.measurableSet
    rwa [show euclidFin1Equiv.symm ⁻¹' (oneDimIooOpens a b : Set _) = Ioo a b from rfl] at h1
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
  let toI := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ euclidFin1Equiv.symm hmp
  let pullL := W1p.compAffineIsometryEquivL (p := 2) euclidFin1Equiv.toAffineIsometryEquiv hpre
  let primW1p : Lp ℝ 2 (volume.restrict (Ioo a b)) → W1p volume I 2 := fun f ↦
    let hmem := (oneDim_primitive_memLp_and_norm hab f).1
    W1p.mk (hmem.toLp (fun t ↦ ∫ s in a..t, (f : ℝ → ℝ) s)) f <|
      (hasWeakFDerivOn_real_of_lineDeriv (hasWeakLineDerivOn_intervalIntegral_left
        ((Lp.memLp f).integrable one_le_two))).congr_ae hmem.coeFn_toLp.symm
  have hpg : ∀ f, W1p.gradient (primW1p f) = f := fun _ ↦ W1p.gradient_mk _ _ _
  have hpv : ∀ f, W1p.value (primW1p f) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ ∫ s in a..t, (f : ℝ → ℝ) s := fun f ↦ by
    rw [W1p.value_mk]; exact (oneDim_primitive_memLp_and_norm hab f).1.coeFn_toLp
  have hInt : ∀ (f : Lp ℝ 2 (volume.restrict (Ioo a b))) {t}, t ∈ Ioo a b →
      IntervalIntegrable (f : ℝ → ℝ) volume a t := fun f _ ht ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mpr
      (IntegrableOn.mono_set ((Lp.memLp f).integrable one_le_two) (Ioo_subset_Ioo_right ht.2.le))
  let primL : Lp ℝ 2 (volume.restrict (Ioo a b)) →L[ℝ] W1p volume I 2 := LinearMap.mkContinuous
    { toFun := primW1p
      map_add' := fun f₁ f₂ ↦ W1p.ext_value (Lp.ext <| by
        rw [show W1p.value (primW1p f₁ + primW1p f₂) =
            W1p.value (primW1p f₁) + W1p.value (primW1p f₂) by
          rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]]
        filter_upwards [hpv (f₁ + f₂), Lp.coeFn_add (W1p.value (primW1p f₁)) _,
          hpv f₁, hpv f₂, ae_restrict_mem measurableSet_Ioo] with t ht0 hta ht1 ht2 htI
        rw [ht0, hta, Pi.add_apply, ht1, ht2,
          ← intervalIntegral.integral_add (hInt f₁ htI) (hInt f₂ htI),
          intervalIntegral.integral_of_le htI.1.le, intervalIntegral.integral_of_le htI.1.le,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
          (Ioo_subset_Ioo_right htI.2.le) (Lp.coeFn_add f₁ f₂)))
      map_smul' := fun c f ↦ W1p.ext_value (Lp.ext <| by
        dsimp only [RingHom.id_apply]
        rw [show W1p.value (c • primW1p f) = c • W1p.value (primW1p f) by
          rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]]
        filter_upwards [hpv (c • f), Lp.coeFn_smul c (W1p.value (primW1p f)), hpv f,
          ae_restrict_mem measurableSet_Ioo] with t ht0 hts ht1 htI
        rw [ht0, hts, Pi.smul_apply, smul_eq_mul, ht1, ← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le htI.1.le, intervalIntegral.integral_of_le htI.1.le,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
          (Ioo_subset_Ioo_right htI.2.le)
          ((Lp.coeFn_smul c f).mono fun _ hs ↦ by simpa [smul_eq_mul] using hs))) }
    (Real.sqrt ((b - a) ^ 2 + 1)) fun f ↦ by
      refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f))
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, hpg, mul_pow,
        Real.sq_sqrt (by positivity), l2_norm_sq_eq_integral]
      change (∫ t in Ioo a b, ‖(W1p.value (primW1p f) : ℝ → ℝ) t‖ ^ 2) + ‖f‖ ^ 2 ≤ _
      rw [integral_congr_ae ((hpv f).mono fun _ ht ↦ by rw [ht])]
      linarith [(oneDim_primitive_memLp_and_norm hab f).2]
  let rawL := pullL.comp (primL.comp (toI.toContinuousLinearMap.comp
    (l2ZeroMeanSubmodule (oneDimIooOpens a b)).subtypeL))
  have hraw_zero : ∀ g : l2ZeroMeanSubmodule (oneDimIooOpens a b),
      rawL g ∈ w1p0Submodule volume (oneDimIooOpens a b) 2 := fun g ↦
    W1p.compAffineIsometryEquivL_mem_w1p0Submodule euclidFin1Equiv.toAffineIsometryEquiv hpre <| by
      change primW1p (toI g.1) ∈ w1p0Submodule volume I 2
      rw [W1p.mem_w1p0Submodule_Ioo_iff (by simp) hab]
      refine ⟨by simpa only [hpg] using hpv (toI g.1), ?_⟩
      rw [hpg, intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
      change ∫ t in Ioo a b, (Lp.compMeasurePreserving euclidFin1Equiv.symm hmp g.1 : ℝ → ℝ) t = 0
      rw [integral_congr_ae (Lp.coeFn_compMeasurePreserving g.1 hmp)]
      simp only [Function.comp_apply]
      rw [hmp.integral_comp euclidFin1Equiv.symm.toHomeomorph.isOpenEmbedding.measurableEmbedding
        (g.1 : Euc 1 → ℝ)]
      exact ((mem_l2ZeroMeanSubmodule_iff _).mp g.property).2
  let B : l2ZeroMeanSubmodule (oneDimIooOpens a b) →L[ℝ] SobolevH10Vec (oneDimIooOpens a b) :=
    (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 1 ↦ W1p0 volume (oneDimIooOpens a b) 2)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦
        rawL.codRestrict (w1p0Submodule volume (oneDimIooOpens a b) 2) hraw_zero)
  have hB_bound : ∀ g, ‖B g‖ ≤ Real.sqrt ((b - a) ^ 2 + 1) * ‖g‖ := fun g ↦ by
    have hsq : ‖B g‖ ^ 2 = ‖rawL g‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]; rfl
    rw [le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _)) (le_of_sq_le_sq hsq.ge (norm_nonneg _))]
    exact (W1p.norm_compAffineIsometryEquivL_le euclidFin1Equiv.toAffineIsometryEquiv hpre _).trans
      (((primL.le_opNorm (toI g.1)).trans (mul_le_mul_of_nonneg_right
        (LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _) (norm_nonneg _))).trans_eq
        (by rw [toI.norm_map]; rfl))
  refine ⟨B, fun g ↦ Subtype.ext ?_, B.opNorm_le_bound (Real.sqrt_nonneg _) hB_bound⟩
  rw [coe_sobolevDivH10ZeroMeanL_apply, sobolevDivH10L_apply, sobolevDivL_apply, Fin.sum_univ_one]
  have hmp_fwd : MeasurePreserving euclidFin1Equiv
      (volume.restrict (oneDimIooOpens a b : Set (Euc 1))) (volume.restrict (Ioo a b)) := by
    have h1 := euclidFin1Equiv.measurePreserving.restrict_preimage (s := Ioo a b) measurableSet_Ioo
    rwa [← show (oneDimIooOpens a b : Set _) = euclidFin1Equiv ⁻¹' Ioo a b from rfl] at h1
  refine Lp.ext ?_
  filter_upwards [w1pPartialDerivL_apply_ae (0 : Fin 1) (rawL g),
    W1p.gradient_compAffineIsometryEquivL_ae euclidFin1Equiv.toAffineIsometryEquiv hpre
      (primW1p (toI g.1)),
    hmp_fwd.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving g.1 hmp)] with x h1 h2 h3
  rw [sobolevH10VecInclL_apply]
  change (w1pPartialDerivL (0 : Fin 1) (rawL g)) x = g.1 x; rw [h1]
  change ⟪W1p.gradient (pullL (primW1p (toI g.1))) x, EuclideanSpace.single 0 1⟫_ℝ = g.1 x
  rw [h2, hpg]
  change ⟪euclidFin1Equiv.symm (toI g.1 (euclidFin1Equiv x)),
    EuclideanSpace.single (0 : Fin 1) (1 : ℝ)⟫_ℝ = g.1 x
  rw [EuclideanSpace.inner_single_right, one_mul]
  change (Lp.compMeasurePreserving euclidFin1Equiv.symm hmp g.1 : ℝ → ℝ) (euclidFin1Equiv x) = g.1 x
  rw [h3, Function.comp_apply, euclidFin1Equiv.symm_apply_apply]

/-- **Sharpness counterexample 1 (necessity of `L²₀(Ω)`)**: on any bounded nonempty open
`Ω ⊆ ℝ^d`, the constant function `1 ∈ L²(Ω)` is nonzero, orthogonal to `ran(div)`, and outside
`ran(div)`. -/
theorem not_exists_bogovskii_without_zeroMean
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    let oneLp := W1p.value (constW1p hbdd.measure_lt_top 1)
    oneLp ≠ 0 ∧ (∀ u : SobolevH10Vec Ω, ⟪sobolevDivH10L u, oneLp⟫_ℝ = 0) ∧
      (∀ u : SobolevH10Vec Ω, sobolevDivH10L u ≠ oneLp) := by
  have hfin : volume (Ω : Set (Euc d)) < ⊤ := hbdd.measure_lt_top
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Euc d))) := ⟨by simpa using hfin⟩
  intro oneLp
  have hone : oneLp = Lp.const 2 (volume.restrict (Ω : Set (Euc d))) 1 :=
    Lp.ext ((value_constW1p_ae hfin 1).trans (Lp.coeFn_const 2 _ (1 : ℝ)).symm)
  have hne0 : oneLp ≠ 0 := fun h0 ↦ by
    have hsq := norm_sq_lpConstOne (μ := volume) (S := (Ω : Set (Euc d)))
    rw [← hone, h0, norm_zero, zero_pow two_ne_zero] at hsq
    exact (ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hfin.ne).ne' hsq.symm
  have horth : ∀ u : SobolevH10Vec Ω, ⟪sobolevDivH10L u, oneLp⟫_ℝ = 0 := fun u ↦ by
    rw [hone, real_inner_comm, inner_lpConstOne_eq_integral (sobolevDivH10L u)]
    exact integral_sobolevDivH10L_eq_zero hfin u
  exact ⟨hne0, horth, fun u hu ↦ hne0 (inner_self_eq_zero.mp (hu ▸ horth u))⟩

private lemma sobolevDivL_restrict_ae {U Ω : Opens (Euc d)} (hU : U ≤ Ω) (u : SobolevH1Vec Ω)
    (uU : SobolevH1Vec U) (hres : ∀ i : Fin d, uU i = W1p.restrictL hU (u i)) :
    (sobolevDivL uU : Euc d → ℝ) =ᵐ[volume.restrict (U : Set _)] (sobolevDivL u : Euc d → ℝ) := by
  have hsub := Measure.restrict_mono (μ := volume) (SetLike.coe_subset_coe.mpr hU) le_rfl
  have hcoord : ∀ i : Fin d, (w1pPartialDerivL i (uU i) : Euc d → ℝ) =ᵐ[volume.restrict (U : Set _)]
      (w1pPartialDerivL i (u i) : Euc d → ℝ) := fun i ↦ by
    filter_upwards [w1pPartialDerivL_apply_ae i (uU i), W1p.gradient_restrictL_ae hU (u i),
      ae_mono hsub (w1pPartialDerivL_apply_ae i (u i))] with x h1 hg h2
    rw [h1, h2, hres i]; exact congrArg (fun z ↦ ⟪z, EuclideanSpace.single i 1⟫_ℝ) hg
  rw [sobolevDivL_apply, sobolevDivL_apply]
  filter_upwards [lp_coeFn_finset_sum Finset.univ (fun i : Fin d ↦ w1pPartialDerivL i (uU i)),
    ae_mono hsub (lp_coeFn_finset_sum Finset.univ (fun i : Fin d ↦ w1pPartialDerivL i (u i))),
    ae_all_iff.mpr hcoord] with x h1 h2 hc
  rw [h1, h2]; exact Finset.sum_congr rfl fun i _ ↦ hc i

private lemma restrict_w1p0_mem_of_disjoint_closure {U₁ U₂ : Opens (Euc d)}
    (hbdd₁ : IsBounded (U₁ : Set (Euc d)))
    (hdisj : Disjoint (closure (U₁ : Set (Euc d))) (closure (U₂ : Set (Euc d))))
    (w : W1p0 volume (U₁ ⊔ U₂) 2) :
    W1p.restrictL (le_sup_left : U₁ ≤ U₁ ⊔ U₂) (w : W1p volume (U₁ ⊔ U₂) 2) ∈
      w1p0Submodule volume U₁ 2 :=
  w1p0Submodule_subset_of_isClosed ((w1p0Submodule volume U₁ 2).isClosed.preimage
      (W1p.restrictL (le_sup_left : U₁ ≤ U₁ ⊔ U₂)).continuous)
    (fun φ ↦ W1p.mem_w1p0Submodule_of_continuousOn_closure (p := 2) (by norm_num) hbdd₁
      φ.contDiff.continuous.continuousOn (fun x hxfr ↦ image_eq_zero_of_notMem_tsupport
        fun hts ↦ (φ.tsupport_subset hts).elim
          (fun hx1 ↦ hxfr.2 (U₁.isOpen.interior_eq.symm ▸ hx1))
          (fun hx2 ↦ hdisj.le_bot ⟨frontier_subset_closure hxfr, subset_closure hx2⟩))
      (W1p.value_restrictL_ofTestFunctionₗ_ae (le_sup_left : U₁ ≤ U₁ ⊔ U₂) φ)) w.property

private lemma integral_sobolevDivH10L_component_eq_zero {U₁ U₂ : Opens (Euc d)}
    (hbdd₁ : IsBounded (U₁ : Set (Euc d)))
    (hdisj : Disjoint (closure (U₁ : Set (Euc d))) (closure (U₂ : Set (Euc d))))
    (u : SobolevH10Vec (U₁ ⊔ U₂)) :
    ∫ x in (U₁ : Set (Euc d)), (sobolevDivH10L u : Euc d → ℝ) x = 0 := by
  let u₁ : SobolevH10Vec U₁ := WithLp.toLp 2 fun i ↦
    ⟨W1p.restrictL (le_sup_left : U₁ ≤ U₁ ⊔ U₂) (u i).1,
      restrict_w1p0_mem_of_disjoint_closure hbdd₁ hdisj (u i)⟩
  have hres : ∀ i : Fin d, (sobolevH10VecInclL u₁) i =
      W1p.restrictL (le_sup_left : U₁ ≤ U₁ ⊔ U₂) ((sobolevH10VecInclL u) i) := fun i ↦ by
    rw [sobolevH10VecInclL_apply, sobolevH10VecInclL_apply]
  exact integral_eq_zero_of_lp_eq_ae (sobolevDivH10L_apply u₁) (sobolevDivH10L_apply u)
    (sobolevDivL_restrict_ae (le_sup_left : U₁ ≤ U₁ ⊔ U₂)
      (sobolevH10VecInclL u) (sobolevH10VecInclL u₁) hres)
    (integral_sobolevDivH10L_eq_zero hbdd₁.measure_lt_top u₁)

/-- **Sharpness counterexample 2 (necessity of connectedness)**: for `0 < d`, on the disconnected
open union `B(-2 e₀, 1) ∪ B(2 e₀, 1)`, `1_{B₁} - 1_{B₂} ∈ L²₀(Ω)` is nonzero yet lies outside the
range of `sobolevDivH10ZeroMeanL`. -/
theorem not_exists_bogovskii_disconnected (hd : 0 < d) :
    let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    let B₁ : Set (EuclideanSpace ℝ (Fin d)) := ball ((-2 : ℝ) • e0) 1
    let B₂ : Set (EuclideanSpace ℝ (Fin d)) := ball ((2 : ℝ) • e0) 1
    let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨B₁ ∪ B₂, isOpen_ball.union isOpen_ball⟩
    ∃ g : l2ZeroMeanSubmodule Ω, g ≠ 0 ∧ ∀ u : SobolevH10Vec Ω,
      sobolevDivH10ZeroMeanL (isBounded_ball.union isBounded_ball).measure_lt_top u ≠ g := by
  intro e0 B₁ B₂ Ω
  have hfin : volume (Ω : Set (Euc d)) < ⊤ := (isBounded_ball.union isBounded_ball).measure_lt_top
  have hdisj_clos : Disjoint (closure B₁) (closure B₂) := by
    rw [closure_ball _ one_ne_zero, closure_ball _ one_ne_zero, disjoint_iff_inter_eq_empty]
    ext x; simp only [mem_inter_iff, mem_closedBall, mem_empty_iff_false, iff_false, not_and]
    intro hx1 hx2
    have hd4 : dist ((-2 : ℝ) • e0) ((2 : ℝ) • e0) = 4 := by
      rw [dist_eq_norm, ← sub_smul]; norm_num [norm_smul, e0]
    have htri := dist_triangle ((-2 : ℝ) • e0) x ((2 : ℝ) • e0)
    rw [dist_comm ((-2 : ℝ) • e0) x] at htri; linarith
  have hdisj : Disjoint B₁ B₂ := hdisj_clos.mono subset_closure subset_closure
  have hB₁_lt : (volume.restrict (Ω : Set (Euc d))) B₁ < ⊤ :=
    (Measure.restrict_apply_le _ _).trans_lt measure_ball_lt_top
  have hB₂_lt : (volume.restrict (Ω : Set (Euc d))) B₂ < ⊤ :=
    (Measure.restrict_apply_le _ _).trans_lt measure_ball_lt_top
  let ind₁ : L2D Ω := indicatorConstLp 2 isOpen_ball.measurableSet hB₁_lt.ne (1 : ℝ)
  let ind₂ : L2D Ω := indicatorConstLp 2 isOpen_ball.measurableSet hB₂_lt.ne (1 : ℝ)
  let gLp : L2D Ω := ind₁ - ind₂
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Euc d))) := ⟨by simpa using hfin⟩
  have hg_int : ∫ x in (Ω : Set _), (gLp : Euc d → ℝ) x = 0 := by
    rw [integral_congr_ae (Lp.coeFn_sub ind₁ ind₂), Pi.sub_def,
      integral_sub ((Lp.memLp ind₁).integrable one_le_two) ((Lp.memLp ind₂).integrable one_le_two),
      integral_congr_ae indicatorConstLp_coeFn, integral_congr_ae indicatorConstLp_coeFn,
      setIntegral_indicator isOpen_ball.measurableSet,
      setIntegral_indicator isOpen_ball.measurableSet,
      inter_eq_self_of_subset_right (show B₁ ⊆ (Ω : Set _) from subset_union_left),
      inter_eq_self_of_subset_right (show B₂ ⊆ (Ω : Set _) from subset_union_right),
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      Measure.real_def, Measure.real_def, Measure.addHaar_ball_center volume ((-2 : ℝ) • e0) 1,
      Measure.addHaar_ball_center volume ((2 : ℝ) • e0) 1, sub_self]
  let g : l2ZeroMeanSubmodule Ω :=
    ⟨gLp, (mem_l2ZeroMeanSubmodule_iff_of_measure_lt_top hfin gLp).mpr hg_int⟩
  have hsub : volume.restrict B₁ ≤ volume.restrict (Ω : Set (Euc d)) :=
    Measure.restrict_mono subset_union_left le_rfl
  have hg_B₁ : (gLp : Euc d → ℝ) =ᵐ[volume.restrict B₁] fun _ ↦ (1 : ℝ) := by
    filter_upwards [ae_mono hsub (Lp.coeFn_sub ind₁ ind₂),
      ae_mono hsub (indicatorConstLp_coeFn (p := 2) (μ := volume.restrict (Ω : Set _)) (s := B₁)
        (hs := isOpen_ball.measurableSet) (hμs := hB₁_lt.ne) (c := (1 : ℝ))),
      ae_mono hsub (indicatorConstLp_coeFn (p := 2) (μ := volume.restrict (Ω : Set _)) (s := B₂)
        (hs := isOpen_ball.measurableSet) (hμs := hB₂_lt.ne) (c := (1 : ℝ))),
      ae_restrict_mem isOpen_ball.measurableSet] with x hsub' h1 h2 hxB₁
    rw [hsub', Pi.sub_apply, h1, h2, indicator_of_mem hxB₁,
      indicator_of_notMem (hdisj.notMem_of_mem_left hxB₁), sub_zero]
  have hB₁_pos : 0 < volume.real B₁ :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  refine ⟨g, fun h0 ↦ ?_, fun u hu ↦ ?_⟩
  · have hg0 : (gLp : Euc d → ℝ) =ᵐ[volume.restrict (Ω : Set _)] 0 := by
      have hg_val : gLp = 0 := congrArg Subtype.val h0
      rw [hg_val]; exact Lp.coeFn_zero ℝ 2 _
    have hint := integral_congr_ae (hg_B₁.symm.trans (ae_mono hsub hg0))
    simp only [setIntegral_const, smul_eq_mul, mul_one, Pi.zero_apply, integral_zero] at hint
    exact hB₁_pos.ne' hint
  · have hdiv0 : ∫ x in B₁, (sobolevDivH10L u : Euc d → ℝ) x = 0 :=
      integral_sobolevDivH10L_component_eq_zero (U₁ := ⟨B₁, isOpen_ball⟩) (U₂ := ⟨B₂, isOpen_ball⟩)
        isBounded_ball hdisj_clos u
    have hu' : sobolevDivH10L u = gLp :=
      (coe_sobolevDivH10ZeroMeanL_apply hfin u).symm.trans (congrArg Subtype.val hu)
    have hu_ae : (sobolevDivH10L u : Euc d → ℝ) =ᵐ[volume.restrict B₁] fun _ ↦ (1 : ℝ) := by
      rw [hu']; exact hg_B₁
    rw [integral_congr_ae hu_ae, setIntegral_const, smul_eq_mul, mul_one] at hdiv0
    exact hB₁_pos.ne' hdiv0

end DivergenceZeroMean

/-! ### Section 2: standard Lean axioms Fluid--Structure Zero-Mean Compensation and Pressure
Forms -/

section FSICompensation

variable {d : ℕ} {F S Ω : Opens (EuclideanSpace ℝ (Fin d))}

private def fsiExtF (hF : F ≤ Ω) : L2D F →ₗᵢ[ℝ] L2D Ω :=
  extendByZeroLpₗᵢ ℝ volume F.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hF)

private lemma fsiS_lt (hS : S ≤ Ω) (hfin : volume (Ω : Set (Euc d)) < ⊤) :
    (volume.restrict (Ω : Set (Euc d))) (S : Set (Euc d)) < ⊤ :=
  (Measure.restrict_apply_le _ _).trans_lt
    ((measure_mono (SetLike.coe_subset_coe.mpr hS)).trans_lt hfin)

private def fsiIndS (hS : S ≤ Ω) (hfin : volume (Ω : Set (Euc d)) < ⊤) : L2D Ω :=
  indicatorConstLp 2 S.isOpen.measurableSet (fsiS_lt hS hfin).ne (1 : ℝ)

private lemma fsiIndS_int_and_norm_sq (hS : S ≤ Ω) (hfin : volume (Ω : Set (Euc d)) < ⊤) :
    (∫ x in (Ω : Set _), (fsiIndS hS hfin : Euc d → ℝ) x = (volume (S : Set (Euc d))).toReal) ∧
      ‖fsiIndS hS hfin‖ ^ 2 = (volume (S : Set (Euc d))).toReal := by
  have h1 : ∫ x in (Ω : Set _), (fsiIndS hS hfin : Euc d → ℝ) x =
      (volume (S : Set (Euc d))).toReal := by
    dsimp only [fsiIndS]
    rw [integral_congr_ae indicatorConstLp_coeFn,
      setIntegral_indicator S.isOpen.measurableSet,
      inter_eq_self_of_subset_right (SetLike.coe_subset_coe.mpr hS), setIntegral_const,
      smul_eq_mul, mul_one, Measure.real_def]
  have hae : (fun x ↦ ‖(fsiIndS hS hfin : Euc d → ℝ) x‖ ^ 2) =ᵐ[volume.restrict (Ω : Set (Euc d))]
      (S : Set (Euc d)).indicator (fun _ ↦ (1 : ℝ)) :=
    (indicatorConstLp_coeFn : (fsiIndS hS hfin : Euc d → ℝ) =ᵐ[_] _).mono fun x hx ↦ by
      dsimp only [fsiIndS] at hx ⊢
      rw [hx]; by_cases h : x ∈ (S : Set (Euc d)) <;> simp [h]
  refine ⟨h1, ?_⟩
  rw [l2_norm_sq_eq_integral, integral_congr_ae hae, setIntegral_indicator S.isOpen.measurableSet,
    inter_eq_self_of_subset_right (SetLike.coe_subset_coe.mpr hS), setIntegral_const,
    smul_eq_mul, mul_one, Measure.real_def]

private def fsiCoeff (hF : F ≤ Ω) (S : Opens (Euc d)) (hfin : volume (Ω : Set (Euc d)) < ⊤) :
    L2D F →L[ℝ] ℝ :=
  have : IsFiniteMeasure (volume.restrict (F : Set (Euc d))) :=
    ⟨by simpa using (measure_mono (SetLike.coe_subset_coe.mpr hF)).trans_lt hfin⟩
  ((volume (S : Set (Euc d))).toReal)⁻¹ •
    innerSL ℝ (Lp.const 2 (volume.restrict (F : Set (Euc d))) (1 : ℝ))

private def fsiCompRaw (hF : F ≤ Ω) (hS : S ≤ Ω) (hfin : volume (Ω : Set (Euc d)) < ⊤) :
    L2D F →L[ℝ] L2D Ω :=
  (fsiExtF hF).toContinuousLinearMap - (fsiCoeff hF S hfin).smulRight (fsiIndS hS hfin)

/-- **Fluid-to-solid zero-mean compensation operator**: given open subdomains `F, S ≤ Ω` with
`volume Ω < ⊤` and `0 < volume S`, extends `q ∈ L²(F)` by `-(∫_F q / volume S)` on `S` and `0`
elsewhere into `L²₀(Ω)`. -/
def fluidToSolidCompensationL (hF : F ≤ Ω) (hS : S ≤ Ω)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hS_pos : 0 < volume (S : Set (EuclideanSpace ℝ (Fin d)))) :
    Lp ℝ 2 (volume.restrict (F : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] l2ZeroMeanSubmodule Ω :=
  (fsiCompRaw hF hS hfin).codRestrict (l2ZeroMeanSubmodule Ω) fun q ↦ by
    have hS_fin := (measure_mono (SetLike.coe_subset_coe.mpr hS)).trans_lt hfin
    have : IsFiniteMeasure (volume.restrict (F : Set (Euc d))) :=
      ⟨by simpa using (measure_mono (SetLike.coe_subset_coe.mpr hF)).trans_lt hfin⟩
    have : IsFiniteMeasure (volume.restrict (Ω : Set (Euc d))) := ⟨by simpa using hfin⟩
    rw [mem_l2ZeroMeanSubmodule_iff_of_measure_lt_top hfin]
    change ∫ x in (Ω : Set _),
      ((fsiExtF hF q - fsiCoeff hF S hfin q • fsiIndS hS hfin : L2D Ω) : Euc d → ℝ) x = 0
    rw [integral_congr_ae (Lp.coeFn_sub _ _), Pi.sub_def,
      integral_sub ((Lp.memLp _).integrable one_le_two) ((Lp.memLp _).integrable one_le_two),
      integral_congr_ae (Lp.coeFn_smul _ _), Pi.smul_def]
    simp only [smul_eq_mul, integral_const_mul]
    rw [(fsiIndS_int_and_norm_sq hS hfin).1]; dsimp only [fsiExtF]
    rw [integral_congr_ae (coeFn_extendByZeroLpₗᵢ (F := ℝ) ℝ F.isOpen.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hF) q), setIntegral_indicator F.isOpen.measurableSet,
      inter_eq_self_of_subset_right (SetLike.coe_subset_coe.mpr hF),
      ← inner_lpConstOne_eq_integral q]
    have hSne : (volume (S : Set (Euc d))).toReal ≠ 0 :=
      (ENNReal.toReal_pos hS_pos.ne' hS_fin.ne).ne'
    change ⟪Lp.const 2 (volume.restrict (F : Set (Euc d))) (1 : ℝ), q⟫_ℝ -
      ((volume (S : Set (Euc d))).toReal)⁻¹ *
        ⟪Lp.const 2 (volume.restrict (F : Set (Euc d))) (1 : ℝ), q⟫_ℝ *
        (volume (S : Set (Euc d))).toReal = 0
    field_simp [hSne]; ring

/-- Almost everywhere on `F`, `fluidToSolidCompensationL` agrees with `q` when `Disjoint F S`. -/
theorem fluidToSolidCompensationL_restrict_fluid_ae (hF : F ≤ Ω) (hS : S ≤ Ω)
    (hdisj : Disjoint (F : Set (EuclideanSpace ℝ (Fin d))) (S : Set (EuclideanSpace ℝ (Fin d))))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hS_pos : 0 < volume (S : Set (EuclideanSpace ℝ (Fin d))))
    (q : Lp ℝ 2 (volume.restrict (F : Set (EuclideanSpace ℝ (Fin d))))) :
    ((fluidToSolidCompensationL hF hS hfin hS_pos q :
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (F : Set (EuclideanSpace ℝ (Fin d)))] q := by
  have hsub := Measure.restrict_mono (μ := volume) (SetLike.coe_subset_coe.mpr hF) le_rfl
  change ((fsiExtF hF q - fsiCoeff hF S hfin q • fsiIndS hS hfin : L2D Ω) : Euc d → ℝ) =ᵐ[_] q
  filter_upwards [ae_mono hsub (Lp.coeFn_sub (fsiExtF hF q) _),
    ae_mono hsub (coeFn_extendByZeroLpₗᵢ (F := ℝ) ℝ F.isOpen.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr hF) q),
    ae_mono hsub (Lp.coeFn_smul (fsiCoeff hF S hfin q) (fsiIndS hS hfin)),
    ae_mono hsub (indicatorConstLp_coeFn : (fsiIndS hS hfin : Euc d → ℝ) =ᵐ[_] _),
    ae_restrict_mem F.isOpen.measurableSet] with x h1 h2 h3 h4 hxF
  rw [h1, Pi.sub_apply, h3, Pi.smul_apply]
  dsimp only [fsiExtF, fsiIndS] at h2 h4 ⊢
  rw [h2, h4, indicator_of_mem hxF,
    indicator_of_notMem (hdisj.notMem_of_mem_left hxF), smul_zero, sub_zero]

/-- Sharp Pythagorean norm bound: `‖E_comp q‖ ≤ √(1 + vol(F) / vol(S)) * ‖q‖`. -/
theorem norm_fluidToSolidCompensationL_le (hF : F ≤ Ω) (hS : S ≤ Ω)
    (hdisj : Disjoint (F : Set (EuclideanSpace ℝ (Fin d))) (S : Set (EuclideanSpace ℝ (Fin d))))
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hS_pos : 0 < volume (S : Set (EuclideanSpace ℝ (Fin d))))
    (q : Lp ℝ 2 (volume.restrict (F : Set (EuclideanSpace ℝ (Fin d))))) :
    ‖fluidToSolidCompensationL hF hS hfin hS_pos q‖ ≤
      Real.sqrt (1 + (volume (F : Set (EuclideanSpace ℝ (Fin d)))).toReal /
        (volume (S : Set (EuclideanSpace ℝ (Fin d)))).toReal) * ‖q‖ := by
  have hS_fin := (measure_mono (SetLike.coe_subset_coe.mpr hS)).trans_lt hfin
  have : IsFiniteMeasure (volume.restrict (F : Set (Euc d))) :=
    ⟨by simpa using (measure_mono (SetLike.coe_subset_coe.mpr hF)).trans_lt hfin⟩
  have horth : ⟪fsiExtF hF q, fsiIndS hS hfin⟫_ℝ = 0 := by
    have hae : (fun x ↦ ⟪(fsiExtF hF q : Euc d → ℝ) x, (fsiIndS hS hfin : Euc d → ℝ) x⟫_ℝ) =ᵐ[
        volume.restrict (Ω : Set (Euc d))] fun _ ↦ 0 := by
      filter_upwards [coeFn_extendByZeroLpₗᵢ (F := ℝ) ℝ F.isOpen.nullMeasurableSet
          (SetLike.coe_subset_coe.mpr hF) q,
        (indicatorConstLp_coeFn : (fsiIndS hS hfin : Euc d → ℝ) =ᵐ[_] _)] with x hxF hxS
      dsimp only [fsiExtF, fsiIndS] at hxF hxS ⊢
      rw [hxF, hxS]
      by_cases hmem : x ∈ (F : Set (Euc d))
      · rw [indicator_of_notMem (hdisj.notMem_of_mem_left hmem), inner_zero_right]
      · rw [indicator_of_notMem hmem, inner_zero_left]
    rw [L2.inner_def, integral_congr_ae hae, integral_zero]
  have hS_real_pos : 0 < (volume (S : Set (Euc d))).toReal :=
    ENNReal.toReal_pos hS_pos.ne' hS_fin.ne
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg q))
  rw [mul_pow, Real.sq_sqrt (by positivity),
    show ‖fluidToSolidCompensationL hF hS hfin hS_pos q‖ =
      ‖fsiExtF hF q - fsiCoeff hF S hfin q • fsiIndS hS hfin‖ from rfl,
    norm_sub_sq_real, inner_smul_right, horth, mul_zero, mul_zero, sub_zero, (fsiExtF hF).norm_map,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, (fsiIndS_int_and_norm_sq hS hfin).2]
  let I_q := ⟪Lp.const 2 (volume.restrict (F : Set (Euc d))) (1 : ℝ), q⟫_ℝ
  have hcs : I_q ^ 2 ≤ (volume (F : Set (Euc d))).toReal * ‖q‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _)
      (abs_real_inner_le_norm (Lp.const 2 (volume.restrict (F : Set (Euc d))) (1 : ℝ)) q) 2
    rwa [sq_abs, mul_pow, norm_sq_lpConstOne (μ := volume) (S := (F : Set (Euc d)))] at h1
  have hc_sq : fsiCoeff hF S hfin q ^ 2 * (volume (S : Set (Euc d))).toReal =
      I_q ^ 2 / (volume (S : Set (Euc d))).toReal := by
    change (((volume (S : Set (Euc d))).toReal)⁻¹ * I_q) ^ 2 * (volume (S : Set (Euc d))).toReal = _
    field_simp [hS_real_pos.ne']
  rw [hc_sq]
  have hdiv : I_q ^ 2 / (volume (S : Set (Euc d))).toReal ≤
      (volume (F : Set (Euc d))).toReal / (volume (S : Set (Euc d))).toReal * ‖q‖ ^ 2 := by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hcs hS_real_pos.le
  linarith

/-- The fluid-subdomain divergence operator `div|_F : H¹(Ω; ℝ^d) →L[ℝ] L²(F)`. -/
def fluidDivL (hF : F ≤ Ω) :
    SobolevH1Vec Ω →L[ℝ] Lp ℝ 2 (volume.restrict (F : Set (EuclideanSpace ℝ (Fin d)))) :=
  (Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top
    (by simpa [one_smul] using
      Measure.restrict_mono (μ := volume) (SetLike.coe_subset_coe.mpr hF) le_rfl)).comp sobolevDivL

/-- Almost everywhere on `F`, `fluidDivL hF v` equals `sobolevDivL v`. -/
theorem fluidDivL_apply_ae (hF : F ≤ Ω) (v : SobolevH1Vec Ω) :
    (fluidDivL hF v : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (F : Set (EuclideanSpace ℝ (Fin d)))]
      (sobolevDivL v : EuclideanSpace ℝ (Fin d) → ℝ) :=
  Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top _ (sobolevDivL v)

/-- The homogeneous Dirichlet Stokes pressure-divergence coupling `b(v, q) = -⟪div v, q⟫` on
`H¹₀(Ω; ℝ^d) × L²₀(Ω)`. -/
def dirichletStokesPressureBilin (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    SobolevH10Vec Ω →L[ℝ] l2ZeroMeanSubmodule Ω →L[ℝ] ℝ :=
  -(innerSL ℝ).bilinearComp (sobolevDivH10ZeroMeanL hfin)
    (ContinuousLinearMap.id ℝ (l2ZeroMeanSubmodule Ω))

/-- Definitional unfolding of `dirichletStokesPressureBilin`. -/
theorem dirichletStokesPressureBilin_def (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :
    dirichletStokesPressureBilin hfin = -(innerSL ℝ).bilinearComp (sobolevDivH10ZeroMeanL hfin)
      (ContinuousLinearMap.id ℝ (l2ZeroMeanSubmodule Ω)) := by rfl

@[simp, grind =]
theorem dirichletStokesPressureBilin_apply (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (v : SobolevH10Vec Ω) (q : l2ZeroMeanSubmodule Ω) :
    dirichletStokesPressureBilin hfin v q =
      -⟪sobolevDivH10L v, (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))⟫_ℝ :=
  by simp [dirichletStokesPressureBilin, neg_apply, ContinuousLinearMap.bilinearComp_apply,
    innerSL_apply_apply]

/-- The coupled fluid--structure pressure-divergence bilinear form `b_F(v, q) = -⟪div|_F v, q⟫`
on `H¹_{Γ_D}(Ω; ℝ^d) × L²(F)` (with unconstrained fluid pressure `q ∈ L²(F)`). -/
def coupledFluidPressureBilin (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (hF : F ≤ Ω) :
    MixedDirichletH1Vec hd hΩ ΓD →L[ℝ]
      Lp ℝ 2 (volume.restrict (F : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] ℝ :=
  -(innerSL ℝ).bilinearComp ((fluidDivL hF).comp (mixedDirichletSubmodule hd hΩ ΓD).subtypeL)
    (ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume.restrict (F : Set (EuclideanSpace ℝ (Fin d))))))

/-- Definitional unfolding of `coupledFluidPressureBilin`. -/
theorem coupledFluidPressureBilin_def (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (hF : F ≤ Ω) :
    coupledFluidPressureBilin hd hΩ ΓD hF =
      -(innerSL ℝ).bilinearComp ((fluidDivL hF).comp (mixedDirichletSubmodule hd hΩ ΓD).subtypeL)
        (ContinuousLinearMap.id ℝ
          (Lp ℝ 2 (volume.restrict (F : Set (EuclideanSpace ℝ (Fin d)))))) := by rfl

@[simp, grind =]
theorem coupledFluidPressureBilin_apply (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (hF : F ≤ Ω) (v : MixedDirichletH1Vec hd hΩ ΓD)
    (q : Lp ℝ 2 (volume.restrict (F : Set (EuclideanSpace ℝ (Fin d))))) :
    coupledFluidPressureBilin hd hΩ ΓD hF v q = -⟪fluidDivL hF (v : SobolevH1Vec Ω), q⟫_ℝ := by
  simp [coupledFluidPressureBilin, neg_apply, ContinuousLinearMap.bilinearComp_apply,
    innerSL_apply_apply]

end FSICompensation

/-! ### Section 3: standard Lean axioms Weak Stokes Solution Predicates, Ball Witnesses, and
Sharpness -/

section WeakStokes

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Weak variational solution predicate for homogeneous Dirichlet stationary Stokes:
`-ν Δu + ∇p = f`, `div u = g` in `Ω`, `u = 0` on `∂Ω`. -/
def IsWeakDirichletStokesSolution (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) (ν : ℝ)
    (f : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (g : l2ZeroMeanSubmodule Ω) (u : SobolevH10Vec Ω) (p : l2ZeroMeanSubmodule Ω) : Prop :=
  (∀ v : SobolevH10Vec Ω,
    ν * ⟪sobolevGradL (sobolevH10VecInclL u), sobolevGradL (sobolevH10VecInclL v)⟫_ℝ -
      ⟪(p : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))), sobolevDivH10L v⟫_ℝ =
      ⟪f, sobolevH1VecValueL (sobolevH10VecInclL v)⟫_ℝ) ∧ sobolevDivH10ZeroMeanL hfin u = g

/-- Definitional unfolding of `IsWeakDirichletStokesSolution`. -/
theorem isWeakDirichletStokesSolution_def
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) (ν : ℝ)
    (f : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (g : l2ZeroMeanSubmodule Ω) (u : SobolevH10Vec Ω) (p : l2ZeroMeanSubmodule Ω) :
    IsWeakDirichletStokesSolution hfin ν f g u p = ((∀ v : SobolevH10Vec Ω,
      ν * ⟪sobolevGradL (sobolevH10VecInclL u), sobolevGradL (sobolevH10VecInclL v)⟫_ℝ -
        ⟪(p : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))), sobolevDivH10L v⟫_ℝ =
        ⟪f, sobolevH1VecValueL (sobolevH10VecInclL v)⟫_ℝ) ∧
      sobolevDivH10ZeroMeanL hfin u = g) := by rfl

@[simp, grind =]
theorem isWeakDirichletStokesSolution_iff
    {hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤} {ν : ℝ}
    {f : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    {g : l2ZeroMeanSubmodule Ω} {u : SobolevH10Vec Ω} {p : l2ZeroMeanSubmodule Ω} :
    IsWeakDirichletStokesSolution hfin ν f g u p ↔ (∀ v : SobolevH10Vec Ω,
      ν * ⟪sobolevGradL (sobolevH10VecInclL u), sobolevGradL (sobolevH10VecInclL v)⟫_ℝ -
        ⟪(p : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))), sobolevDivH10L v⟫_ℝ =
        ⟪f, sobolevH1VecValueL (sobolevH10VecInclL v)⟫_ℝ) ∧
      sobolevDivH10ZeroMeanL hfin u = g := by rfl

/-- Weak variational solution predicate for mixed Dirichlet--Neumann stationary Stokes:
`-ν Δu + ∇p = f`, `div u = g` in `Ω`, `u = U_D` on `Γ_D`, Neumann traction `G_N`. -/
def IsWeakMixedStokesSolution (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (ν : ℝ)
    (f : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (U_D : SobolevH1Vec Ω)
    (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD)) (u : SobolevH1Vec Ω)
    (p : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : Prop :=
  u - U_D ∈ mixedDirichletSubmodule hd hΩ ΓD ∧ (∀ v : MixedDirichletH1Vec hd hΩ ΓD,
    ν * ⟪sobolevGradL u, sobolevGradL (v : SobolevH1Vec Ω)⟫_ℝ -
      ⟪p, sobolevDivL (v : SobolevH1Vec Ω)⟫_ℝ =
      ⟪f, sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ + G_N v) ∧ sobolevDivL u = g

/-- Definitional unfolding of `IsWeakMixedStokesSolution`. -/
theorem isWeakMixedStokesSolution_def (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (ν : ℝ)
    (f : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (U_D : SobolevH1Vec Ω)
    (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD)) (u : SobolevH1Vec Ω)
    (p : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    IsWeakMixedStokesSolution hd hΩ ΓD ν f g U_D G_N u p =
      (u - U_D ∈ mixedDirichletSubmodule hd hΩ ΓD ∧ (∀ v : MixedDirichletH1Vec hd hΩ ΓD,
        ν * ⟪sobolevGradL u, sobolevGradL (v : SobolevH1Vec Ω)⟫_ℝ -
          ⟪p, sobolevDivL (v : SobolevH1Vec Ω)⟫_ℝ =
          ⟪f, sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ + G_N v) ∧ sobolevDivL u = g) := by rfl

@[simp, grind =]
theorem isWeakMixedStokesSolution_iff {hd : 0 < d}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {ΓD : Set (EuclideanSpace ℝ (Fin d))} {ν : ℝ}
    {f : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    {g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} {U_D : SobolevH1Vec Ω}
    {G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD)} {u : SobolevH1Vec Ω}
    {p : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} :
    IsWeakMixedStokesSolution hd hΩ ΓD ν f g U_D G_N u p ↔
      u - U_D ∈ mixedDirichletSubmodule hd hΩ ΓD ∧ (∀ v : MixedDirichletH1Vec hd hΩ ΓD,
        ν * ⟪sobolevGradL u, sobolevGradL (v : SobolevH1Vec Ω)⟫_ℝ -
          ⟪p, sobolevDivL (v : SobolevH1Vec Ω)⟫_ℝ =
          ⟪f, sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ + G_N v) ∧ sobolevDivL u = g := by rfl

private lemma isWeakDirichletStokesSolution_zero_aux (hfin : volume (Ω : Set (Euc d)) < ⊤)
    (ν : ℝ) : IsWeakDirichletStokesSolution hfin ν 0 0 0 0 :=
  ⟨fun _ ↦ stokes_zero_eq_of_zero ν (map_zero (sobolevGradL.comp sobolevH10VecInclL))
    Submodule.coe_zero rfl, map_zero (sobolevDivH10ZeroMeanL hfin)⟩

private lemma eq_zero_of_isWeakDirichletStokesSolution_zero_aux
    (hb : IsBounded (Ω : Set (Euc d))) {ν : ℝ} (hν : 0 < ν) (u : SobolevH10Vec Ω)
    (p : l2ZeroMeanSubmodule Ω) (hsol : IsWeakDirichletStokesSolution hb.measure_lt_top ν 0 0 u p) :
    u = 0 := by
  obtain ⟨C, hC, hpoinc⟩ := poincare_sobolevH10Vec (Ω := Ω) hb
  exact eq_zero_of_stokes_zero_eq hν hC (hpoinc u) (hsol.1 u)
    ((coe_sobolevDivH10ZeroMeanL_apply hb.measure_lt_top u).symm.trans
      (congrArg Subtype.val hsol.2))

/-- **Base Case (under standard Lean axioms) 2a (Dirichlet Stokes witness and velocity uniqueness on
balls)**: on
`B(0, R) ⊆ ℝ^d` (`0 < ν`), `(0, 0)` solves homogeneous Dirichlet Stokes for zero data, and every
weak solution for zero data has `u = 0`. -/
theorem dirichletStokes_zero_ball_witness {R ν : ℝ} (hν : 0 < ν) :
    let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball 0 R, isOpen_ball⟩
    IsWeakDirichletStokesSolution (Ω := Ω) measure_ball_lt_top ν 0 0 0 0 ∧
      ∀ (u : SobolevH10Vec Ω) (p : l2ZeroMeanSubmodule Ω),
        IsWeakDirichletStokesSolution (Ω := Ω) measure_ball_lt_top ν 0 0 u p → u = 0 :=
  ⟨isWeakDirichletStokesSolution_zero_aux measure_ball_lt_top ν,
    eq_zero_of_isWeakDirichletStokesSolution_zero_aux isBounded_ball hν⟩

private lemma inner_constW1p_sobolevDivH10L_eq_zero (hfin : volume (Ω : Set (Euc d)) < ⊤) (c : ℝ)
    (w : SobolevH10Vec Ω) : ⟪W1p.value (constW1p hfin c), sobolevDivH10L w⟫_ℝ = 0 := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Euc d))) := ⟨by simpa using hfin⟩
  let oneLp := Lp.const 2 (volume.restrict (Ω : Set (Euc d))) (1 : ℝ)
  have hc_eq : W1p.value (constW1p hfin c) = c • oneLp := Lp.ext <| by
    filter_upwards [value_constW1p_ae hfin c, Lp.coeFn_smul c oneLp,
      Lp.coeFn_const 2 (volume.restrict (Ω : Set (Euc d))) (1 : ℝ)] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3, Function.const_apply, smul_eq_mul, mul_one]
  rw [hc_eq, real_inner_smul_left, inner_lpConstOne_eq_integral (sobolevDivH10L w),
    integral_sobolevDivH10L_eq_zero hfin w, mul_zero]

private lemma mixedStokes_constPressure_pureDirichlet_aux (hd : 0 < d)
    (hLip : IsBoundedLipschitzDomain (Ω : Set (Euc d))) (hfin : volume (Ω : Set (Euc d)) < ⊤)
    (ν : ℝ) (v₀ : Euc d) (c : ℝ) :
    IsWeakMixedStokesSolution hd hLip (frontier (Ω : Set (Euc d))) ν 0 0
      (constW1pVec hfin v₀) 0 (constW1pVec hfin v₀) (W1p.value (constW1p hfin c)) := by
  refine ⟨by rw [sub_self]; exact Submodule.zero_mem _, fun v ↦ ?_,
    sobolevDivL_constW1pVec hfin v₀⟩
  obtain ⟨w, hw⟩ : (v : SobolevH1Vec Ω) ∈
      LinearMap.range (sobolevH10VecInclL (Ω := Ω)).toLinearMap := by
    rw [← mixedDirichletSubmodule_pureDirichlet_eq hd hLip]; exact v.property
  change sobolevH10VecInclL w = (v : SobolevH1Vec Ω) at hw
  have hp0 : ⟪W1p.value (constW1p hfin c), sobolevDivL (v : SobolevH1Vec Ω)⟫_ℝ = 0 := by
    rw [← hw, ← sobolevDivH10L_apply w]; exact inner_constW1p_sobolevDivH10L_eq_zero hfin c w
  exact stokes_mixed_zero_eq_of_zero ν (sobolevGradL_constW1pVec hfin v₀) hp0 rfl (zero_apply v)

/-- **Base Case (under standard Lean axioms) 2b (constant-velocity/constant-pressure mixed Stokes
witness on balls)**:
on `B(0, R) ⊆ ℝ^d` (`2 ≤ d`, `0 < R`) with `Γ_D = ∂B(0, R)`, any rigid translation `u = v₀` and
constant pressure `p = c` solve `IsWeakMixedStokesSolution` with `f = 0, g = 0, U_D = u, G_N = 0`.
-/
theorem mixedStokes_constPressure_ball_witness {R : ℝ} (hd : 2 ≤ d) (hR : 0 < R) (ν : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball 0 R, isOpen_ball⟩
    let hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      (isBoundedCkHolderDomain_ball hd le_rfl le_rfl zero_le_one hR 0).isBoundedLipschitzDomain
    IsWeakMixedStokesSolution (Nat.lt_of_lt_of_le Nat.zero_lt_two hd) hLip
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) ν 0 0
      (constW1pVec measure_ball_lt_top v₀) 0 (constW1pVec measure_ball_lt_top v₀)
      (W1p.value (constW1p (Ω := Ω) measure_ball_lt_top c)) :=
  mixedStokes_constPressure_pureDirichlet_aux (Nat.lt_of_lt_of_le Nat.zero_lt_two hd) _
    measure_ball_lt_top ν v₀ c

/-- **Non-tautology negative witness for `IsWeakDirichletStokesSolution`**: on any nonempty bounded
open `Ω ⊆ ℝ^d` (`0 < d`), there exists `f ≠ 0` such that `(0, 0)` is not a weak solution. -/
theorem not_isWeakDirichletStokesSolution_nonzero_rhs (hd : 0 < d) (ν : ℝ)
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ∃ f : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
      f ≠ 0 ∧ ¬ IsWeakDirichletStokesSolution hbdd.measure_lt_top ν f 0 0 0 := by
  obtain ⟨w, hw⟩ := W1p0.exists_value_ne_zero (mu := volume) (Omega := Ω) (p := 2) hne
  let v : SobolevH10Vec Ω := WithLp.toLp 2 fun i ↦ if i = ⟨0, hd⟩ then w else 0
  let f := sobolevH1VecValueL (sobolevH10VecInclL v)
  have hf_ne : f ≠ 0 := fun h0 ↦ hw <| by
    simpa [f, v, sobolevH1VecValueL_apply, sobolevH10VecInclL_apply] using
      congrArg (fun z : PiLp 2 _ ↦ z ⟨0, hd⟩) h0
  refine ⟨f, hf_ne, fun hsol ↦ hf_ne ?_⟩
  have h0 := (isWeakDirichletStokesSolution_zero_aux hbdd.measure_lt_top ν).1 v
  rw [inner_zero_left] at h0
  exact inner_self_eq_zero.mp ((hsol.1 v).symm.trans h0)

private lemma inner_grad_mixedCollision_w1p0_zero
    (w : W1p0 volume PaperLib.Analysis.PDE.upperHalfUnitDisk 2) :
    ⟪W1p.gradient PaperLib.Analysis.PDE.mixedCollisionHarmonicW1p,
      W1p.gradient (w : W1p volume PaperLib.Analysis.PDE.upperHalfUnitDisk 2)⟫_ℝ = 0 := by
  let L : W1p volume PaperLib.Analysis.PDE.upperHalfUnitDisk 2 →L[ℝ] ℝ :=
    (innerSL ℝ (W1p.gradient PaperLib.Analysis.PDE.mixedCollisionHarmonicW1p)).comp W1p.gradientL
  have hL : L (w : W1p volume PaperLib.Analysis.PDE.upperHalfUnitDisk 2) = 0 :=
    w1p0Submodule_subset_of_isClosed (isClosed_eq L.continuous continuous_const) (fun φ ↦ by
      change L (W1p.ofTestFunctionₗ volume PaperLib.Analysis.PDE.upperHalfUnitDisk 2 φ) = 0
      rw [ContinuousLinearMap.comp_apply, W1p.gradientL_apply, innerSL_apply_apply,
        L2.inner_def, W1p.gradient_ofTestFunctionₗ]
      have hae : (fun x ↦ ⟪W1p.gradient PaperLib.Analysis.PDE.mixedCollisionHarmonicW1p x,
          gradientTestFunctionLp (mu := volume) 2 φ x⟫_ℝ) =ᵐ[
          volume.restrict (PaperLib.Analysis.PDE.upperHalfUnitDisk : Set _)]
          fun x ↦ ⟪W1p.gradient PaperLib.Analysis.PDE.mixedCollisionHarmonicW1p x,
            ∇ (φ : Euc 2 → ℝ) x⟫_ℝ :=
        (gradientTestFunctionLp_apply_ae (mu := volume) 2 φ).mono fun _ hx ↦ by
          dsimp only; rw [hx]
      rw [integral_congr_ae hae, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have h0 : ∇ (φ : Euc 2 → ℝ) x = 0 := by
          by_contra hne; exact hx (support_gradient_testFunction_subset φ hne)
        rw [h0, inner_zero_right]]
      exact PaperLib.Analysis.PDE.mixedCollisionHarmonicW1p_weakHarmonic φ) w.property
  simpa only [L, ContinuousLinearMap.comp_apply, W1p.gradientL_apply, innerSL_apply_apply] using hL

private lemma inner_sobolevGradL_row_eq {d : ℕ} {Ω : Opens (Euc d)} (u v : SobolevH1Vec Ω)
    (i : Fin d) :
    ⟪sobolevGradL u i, sobolevGradL v i⟫_ℝ = ⟪W1p.gradient (u i), W1p.gradient (v i)⟫_ℝ := by
  have hnorm (w : SobolevH1Vec Ω) : ‖sobolevGradL w i‖ ^ 2 = ‖W1p.gradient (w i)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp_rw [sobolevGradL_apply]
    exact sum_norm_sq_w1pPartialDerivL_eq (w i)
  have hadd : ‖sobolevGradL u i + sobolevGradL v i‖ ^ 2 =
      ‖W1p.gradient (u i) + W1p.gradient (v i)‖ ^ 2 := by
    have h1 : sobolevGradL u i + sobolevGradL v i = sobolevGradL (u + v) i := by
      rw [map_add]; rfl
    have h2 : W1p.gradient (u i) + W1p.gradient (v i) = W1p.gradient ((u + v) i) := by
      rw [← W1p.gradientL_apply, ← W1p.gradientL_apply, ← map_add, W1p.gradientL_apply]; rfl
    rw [h1, h2, hnorm]
  have hsub : ‖sobolevGradL u i - sobolevGradL v i‖ ^ 2 =
      ‖W1p.gradient (u i) - W1p.gradient (v i)‖ ^ 2 := by
    have h1 : sobolevGradL u i - sobolevGradL v i = sobolevGradL (u - v) i := by
      rw [map_sub]; rfl
    have h2 : W1p.gradient (u i) - W1p.gradient (v i) = W1p.gradient ((u - v) i) := by
      rw [← W1p.gradientL_apply, ← W1p.gradientL_apply, ← map_sub, W1p.gradientL_apply]; rfl
    rw [h1, h2, hnorm]
  have hp1 := norm_add_sq_real (sobolevGradL u i) (sobolevGradL v i)
  have hm1 := norm_sub_sq_real (sobolevGradL u i) (sobolevGradL v i)
  have hp2 := norm_add_sq_real (W1p.gradient (u i)) (W1p.gradient (v i))
  have hm2 := norm_sub_sq_real (W1p.gradient (u i)) (W1p.gradient (v i))
  linarith

private lemma inner_sobolevGradL_eq_sum {d : ℕ} {Ω : Opens (Euc d)} (u v : SobolevH1Vec Ω) :
    ⟪sobolevGradL u, sobolevGradL v⟫_ℝ =
      ∑ i : Fin d, ⟪W1p.gradient (u i), W1p.gradient (v i)⟫_ℝ := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ inner_sobolevGradL_row_eq u v i

private lemma inner_sobolevGradL_mixedCollision_zero
    (v : SobolevH10Vec PaperLib.Analysis.PDE.upperHalfUnitDisk) :
    ⟪sobolevGradL (WithLp.toLp 2 ![PaperLib.Analysis.PDE.mixedCollisionHarmonicW1p, 0] :
        SobolevH1Vec PaperLib.Analysis.PDE.upperHalfUnitDisk),
      sobolevGradL (sobolevH10VecInclL v)⟫_ℝ = 0 := by
  rw [inner_sobolevGradL_eq_sum, Fin.sum_univ_two, sobolevH10VecInclL_apply]
  have h0 : ⟪W1p.gradient PaperLib.Analysis.PDE.mixedCollisionHarmonicW1p,
      W1p.gradient (v 0 : W1p volume PaperLib.Analysis.PDE.upperHalfUnitDisk 2)⟫_ℝ = 0 :=
    inner_grad_mixedCollision_w1p0_zero (v 0)
  have h1 : ⟪W1p.gradient (0 : W1p volume PaperLib.Analysis.PDE.upperHalfUnitDisk 2),
      W1p.gradient (sobolevH10VecInclL v 1)⟫_ℝ = 0 :=
    inner_zero_left_of_eq
      ((W1p.gradientL_apply (0 : W1p volume PaperLib.Analysis.PDE.upperHalfUnitDisk 2)).symm.trans
        (map_zero W1p.gradientL))
  exact (congrArg₂ (· + ·) h0 h1).trans (add_zero 0)

/-- **standard Lean axioms Stokes sharpness counterexample (corner / zero-viscosity
`H²`-breakdown)**: on the
bounded connected upper half unit disk `Ω_+ ⊆ ℝ²`, `u = (mixedCollisionHarmonicW1p, 0) ∈ H¹` is
nonzero and solves `ν ⟪∇u, ∇v⟫ - ⟪0, div v⟫ = 0` for all `ν ∈ ℝ` (including `ν = 0` and `ν > 0`)
and all `v ∈ H¹₀(Ω_+; ℝ²)`, yet admits no lift to `H²(Ω_+; ℝ²)`. -/
theorem not_stokes_regularity_zero_viscosity :
    ∃ (Ω : Opens (EuclideanSpace ℝ (Fin 2))),
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ∃ u : SobolevH1Vec Ω, u ≠ 0 ∧
        (∀ (ν : ℝ) (v : SobolevH10Vec Ω),
          ν * ⟪sobolevGradL u, sobolevGradL (sobolevH10VecInclL v)⟫_ℝ -
            ⟪(0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))),
              sobolevDivH10L v⟫_ℝ = 0) ∧
        ¬ ∃ U : SobolevHkVec Ω 2, sobolevHkVecCastLEL (Nat.le_succ 1) U = u := by
  let u : SobolevH1Vec PaperLib.Analysis.PDE.upperHalfUnitDisk :=
    WithLp.toLp 2 ![PaperLib.Analysis.PDE.mixedCollisionHarmonicW1p, 0]
  refine ⟨PaperLib.Analysis.PDE.upperHalfUnitDisk,
    PaperLib.Analysis.PDE.isBounded_upperHalfUnitDisk,
    PaperLib.Analysis.PDE.isConnected_upperHalfUnitDisk, u,
    fun hu0 ↦ PaperLib.Analysis.PDE.mixedCollisionHarmonicW1p_ne_zero
      (congrArg (fun w : SobolevH1Vec PaperLib.Analysis.PDE.upperHalfUnitDisk ↦ w 0) hu0),
    fun ν v ↦ sub_inner_zero_left_eq_zero ν (inner_sobolevGradL_mixedCollision_zero v),
    fun ⟨U, hU⟩ ↦ PaperLib.Analysis.PDE.not_exists_w2p_lift_mixedCollisionHarmonicW1p ⟨U 0, ?_⟩⟩
  have h0 := congrArg (fun w : SobolevH1Vec PaperLib.Analysis.PDE.upperHalfUnitDisk ↦ w 0) hU
  rw [sobolevHkVecCastLEL_apply, wkpCastLEL_succ (le_refl 1), ContinuousLinearMap.comp_apply,
    wkpCastLEL_refl, ContinuousLinearMap.id_apply, Wkp.lowerOrderL_apply] at h0
  exact h0

end WeakStokes

/-! ### Section 4: Canonical Bogovskii and Stokes Regularity Megatheorems -/

section Megatheorems

/-- **Bogovskii Divergence Right-Inverse Megatheorem** (Bogovskii 1979; Galdi 2011, Theorem
III.3.3; Acosta--Durán--Muschietti 2006): on every connected bounded Lipschitz domain `Ω ⊆ ℝ^d`
(`0 < d`), there exists a continuous linear right inverse `B : L²₀(Ω) →L[ℝ] H¹₀(Ω; ℝ^d)` to
`sobolevDivH10ZeroMeanL` mapping `W^{k,2}_0(Ω) ∩ L²₀(Ω)` boundedly into `H^{k+1}_0(Ω; ℝ^d)` for
every `k : ℕ`. -/
theorem bogovskii_divergence_right_inverse {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ B : l2ZeroMeanSubmodule Ω →L[ℝ] SobolevH10Vec Ω,
      (∀ g : l2ZeroMeanSubmodule Ω,
        sobolevDivH10ZeroMeanL (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top (B g) = g) ∧
      ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ (g : Wkp0 volume Ω 2 k)
          (hg : Wkp.value k (g : Wkp volume Ω 2 k) ∈ l2ZeroMeanSubmodule Ω),
          ∃ u : SobolevH0kVec Ω (k + 1),
            (∀ i : Fin d,
              (wkp0CastLEL (show 1 ≤ k + 1 by omega) (u i) : Wkp volume Ω 2 1) =
                (B ⟨Wkp.value k (g : Wkp volume Ω 2 k), hg⟩ i : W1p volume Ω 2)) ∧
            ‖u‖ ≤ C * ‖g‖ := by
  obtain ⟨B, hdiv, hreg⟩ := exists_bogovskii_boundedLipschitz hd hΩ hconn
  exact ⟨B, fun g ↦ Subtype.ext ((coe_sobolevDivH10ZeroMeanL_apply _ (B g)).trans (hdiv g)), hreg⟩

/-- **Cattabriga--Solonnikov--Maz'ya--Rossmann Mixed-Boundary Stokes Regularity Megatheorem**
(Cattabriga 1961; Solonnikov 1964; Maz'ya--Rossmann 2010): on every connected bounded `C^{k+2,γ}`
domain `Ω ⊆ ℝ^d` (`d ≥ 2`, `0 < γ ≤ 1`, `0 < ν`) with a separated boundary partition `(Γ_D, Γ_N)`,
every weak mixed Stokes solution `(u, p) ∈ H¹ × L²` with smooth data lifts to `H^{k+2} × H^{k+1}`
with a uniform Agmon--Douglis--Nirenberg shift estimate. -/
theorem stokes_mixed_boundary_regularity {d k : ℕ} {γ ν : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsSeparatedBoundaryPartition (k + 2) γ (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD ΓN)
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : SobolevHkVec Ω k) (g : Wkp volume Ω 2 (k + 1)) (U_D : SobolevHkVec Ω (k + 2))
        (G_N_lift : SobolevHkVec Ω (k + 1))
        (G_N : StrongDual ℝ (MixedDirichletH1Vec
          (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
          hP.isBoundedLipschitzDomain ΓD))
        (u : SobolevH1Vec Ω)
        (p : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
        (∀ v : MixedDirichletH1Vec
            (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
            hP.isBoundedLipschitzDomain ΓD,
          G_N v = ⟪vecPartialBoundaryTraceL
              (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
              hP.isBoundedLipschitzDomain ΓN
              (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_N_lift),
            vecPartialBoundaryTraceL
              (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
              hP.isBoundedLipschitzDomain ΓN (v : SobolevH1Vec Ω)⟫_ℝ) →
        IsWeakMixedStokesSolution
          (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
          hP.isBoundedLipschitzDomain ΓD ν
          (sobolevHkVecCastLEL (Nat.zero_le k) f)
          (wkpCastLEL (Nat.zero_le (k + 1)) g)
          (sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U_D)
          G_N u p →
        ∃ (U : SobolevHkVec Ω (k + 2)) (P : Wkp volume Ω 2 (k + 1)),
          sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U = u ∧
          wkpCastLEL (Nat.zero_le (k + 1)) P = p ∧
          ‖U‖ + ‖P‖ ≤ C * (‖f‖ + ‖g‖ + ‖U_D‖ + ‖G_N_lift‖ + ‖u‖ + ‖p‖) := by
  obtain ⟨C, hC, hreg⟩ := stokes_mixed_boundary_regularity_proof hP hν
  exact (fun _ _ _ => ⟨C, hC, fun f g U_D G_N_lift G_N u p hGN hsol =>
    hreg f g U_D G_N_lift G_N u p hGN hsol.1 hsol.2.1 hsol.2.2⟩) hconn hγ₀ hγ₁

end Megatheorems

/-! ### Section 5: Standard Consequences -/

section Corollaries

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- **Dirichlet Stokes Babuška--Brezzi inf--sup stability**: `dirichletStokesPressureBilin`
satisfies `SatisfiesInfSupWith β` on `H¹₀(Ω; ℝ^d) × L²₀(Ω)`. -/
theorem satisfiesInfSupWith_dirichletStokes (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ β : ℝ, (dirichletStokesPressureBilin
      (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top).flip.SatisfiesInfSupWith β := by
  have hfin : volume (Ω : Set (Euc d)) < ⊤ := (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
  obtain ⟨B, hB_div, _⟩ := bogovskii_divergence_right_inverse hd hΩ hconn
  refine ⟨(‖B‖ + 1)⁻¹, satisfiesInfSupWith_of_rightInverse (by positivity) fun q ↦ ⟨-B q, ?_, ?_⟩⟩
  · rw [dirichletStokesPressureBilin_apply, map_neg, inner_neg_left, neg_neg,
      ← coe_sobolevDivH10ZeroMeanL_apply hfin (B q), hB_div q, real_inner_self_eq_norm_sq,
      Submodule.norm_coe]
  · rw [norm_neg, inv_inv]
    exact (B.le_opNorm q).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg q))

/-- **Nečas negative-norm gradient inequality**: `C * ‖p‖_{L²} ≤ ‖∇p‖_{H⁻¹}` for all
`p ∈ L²₀(Ω)`, stated via the `H⁻¹` dual norm of `p ↦ (v ↦ -⟪div v, p⟫)`. -/
theorem necas_negative_norm_gradient_inequality (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : l2ZeroMeanSubmodule Ω, C * ‖p‖ ≤
      ‖(dirichletStokesPressureBilin
        (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top).flip p‖ := by
  obtain ⟨β, hβ⟩ := satisfiesInfSupWith_dirichletStokes hd hΩ hconn
  exact ⟨β, hβ.pos, fun p ↦ hβ.mul_norm_le p⟩

/-- **Global weak Dirichlet Stokes well-posedness and `H¹ × L²` stability**: on every connected
bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`, `0 < ν`), every `(f, g) ∈ L² × L²₀` admits a unique
weak Dirichlet Stokes solution `(u, p) ∈ H¹₀ × L²₀` obeying `‖u‖ + ‖p‖ ≤ C * (‖f‖ + ‖g‖)`. -/
theorem existsUnique_weakDirichletStokes (hd : 0 < d) {ν : ℝ} (hν : 0 < ν)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : PiLp 2 (fun _ : Fin d ↦
          Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
        (g : l2ZeroMeanSubmodule Ω),
        (∃! up : SobolevH10Vec Ω × l2ZeroMeanSubmodule Ω,
          IsWeakDirichletStokesSolution (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
            ν f g up.1 up.2) ∧
        ∀ u p, IsWeakDirichletStokesSolution (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
          ν f g u p → ‖u‖ + ‖p‖ ≤ C * (‖f‖ + ‖g‖) := by
  have hfin : volume (Ω : Set (Euc d)) < ⊤ := (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
  have : CompleteSpace (l2ZeroMeanSubmodule Ω) := completeSpace_l2ZeroMeanSubmodule hfin
  obtain ⟨cP, hcP, hpoinc⟩ := poincare_sobolevH10Vec (Ω := Ω) (isBoundedLipschitzDomain_iff.mp hΩ).1
  obtain ⟨β, hb⟩ := satisfiesInfSupWith_dirichletStokes hd hΩ hconn
  exact existsUnique_stokes_saddlePoint_abstract (V := SobolevH10Vec Ω)
    (Q := l2ZeroMeanSubmodule Ω) hν hcP
    ((sobolevGradL (Ω := Ω)).comp (sobolevH10VecInclL (Ω := Ω))) (sobolevDivH10ZeroMeanL hfin)
    ((sobolevH1VecValueL (Ω := Ω)).comp (sobolevH10VecInclL (Ω := Ω))) hpoinc
    (fun v ↦ (norm_sobolevH1VecValueL_le _).trans_eq (norm_sobolevH10VecInclL v)) hb

/-- **Coupled fluid--structure Babuška--Brezzi inf--sup stability without zero-mean pressure
constraint**: combining `fluidToSolidCompensationL` with `bogovskii_divergence_right_inverse`
yields inf--sup stability of `coupledFluidPressureBilin` on `H¹_{Γ_D}(Ω; ℝ^d) × L²(F)`. -/
theorem satisfiesInfSupWith_coupledFluidStructure (hd : 0 < d)
    {F S : Opens (EuclideanSpace ℝ (Fin d))} (hF : F ≤ Ω) (hS : S ≤ Ω)
    (hdisj : Disjoint (F : Set (EuclideanSpace ℝ (Fin d))) (S : Set (EuclideanSpace ℝ (Fin d))))
    (hS_pos : 0 < volume (S : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) :
    ∃ β : ℝ, (coupledFluidPressureBilin hd hΩ ΓD hF).flip.SatisfiesInfSupWith β := by
  have hfin : volume (Ω : Set (Euc d)) < ⊤ := (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
  obtain ⟨B, hB_div, _⟩ := bogovskii_divergence_right_inverse hd hΩ hconn
  let E := fluidToSolidCompensationL hF hS hfin hS_pos
  refine ⟨(‖B‖ * ‖E‖ + 1)⁻¹, satisfiesInfSupWith_of_rightInverse (by positivity) fun q ↦ ?_⟩
  let w : SobolevH10Vec Ω := B (E q)
  let v : MixedDirichletH1Vec hd hΩ ΓD :=
    ⟨sobolevH10VecInclL w, sobolevH10VecInclL_mem_mixedDirichletSubmodule hd hΩ ΓD w⟩
  refine ⟨-v, ?_, le_mul_of_norm_eq_and_opNorm B E
    ((Submodule.norm_coe v).symm.trans (norm_sobolevH10VecInclL w))⟩
  have hdiv_w : sobolevDivH10L w = (E q : L2D Ω) :=
    (coe_sobolevDivH10ZeroMeanL_apply hfin w).symm.trans (congrArg Subtype.val (hB_div (E q)))
  have hdiv_q : fluidDivL hF (v : SobolevH1Vec Ω) = q := Lp.ext <|
    (fluidDivL_apply_ae hF v.1).trans <|
      (show (sobolevDivL v.1 : Euc d → ℝ) =ᵐ[volume.restrict (F : Set _)]
        ((E q : L2D Ω) : Euc d → ℝ) by dsimp only [v]; rw [← sobolevDivH10L_apply w, hdiv_w]).trans
        (fluidToSolidCompensationL_restrict_fluid_ae hF hS hdisj hfin hS_pos q)
  rw [coupledFluidPressureBilin_apply, Submodule.coe_neg, map_neg, inner_neg_left, neg_neg,
    hdiv_q, real_inner_self_eq_norm_sq]

/-- **Unique fluid-pressure representation**: every `L ∈ (H¹_{Γ_D}(Ω; ℝ^d))'` vanishing on
fluid-divergence-free fields admits a unique `p ∈ L²(F)` with `-⟪div|_F v, p⟫ = L v`. -/
theorem existsUnique_fluidPressure_of_ker_fluidDiv (hd : 0 < d)
    {F S : Opens (EuclideanSpace ℝ (Fin d))} (hF : F ≤ Ω) (hS : S ≤ Ω)
    (hdisj : Disjoint (F : Set (EuclideanSpace ℝ (Fin d))) (S : Set (EuclideanSpace ℝ (Fin d))))
    (hS_pos : 0 < volume (S : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (L : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD))
    (hL : ∀ v : MixedDirichletH1Vec hd hΩ ΓD, fluidDivL hF (v : SobolevH1Vec Ω) = 0 → L v = 0) :
    ∃! p : Lp ℝ 2 (volume.restrict (F : Set (EuclideanSpace ℝ (Fin d)))),
      ∀ v : MixedDirichletH1Vec hd hΩ ΓD, -⟪fluidDivL hF (v : SobolevH1Vec Ω), p⟫_ℝ = L v := by
  obtain ⟨β, hb⟩ := satisfiesInfSupWith_coupledFluidStructure hd hF hS hdisj hS_pos hΩ hconn ΓD
  exact existsUnique_multiplier_of_ker
    ((fluidDivL hF).comp (mixedDirichletSubmodule hd hΩ ΓD).subtypeL) hb L hL

private theorem stokes_dirichlet_higherReg_abstract
    {H0 H1 L2 F0 Fk G1 U2 G1v : Type*} [NormedAddCommGroup H0] [NormedAddCommGroup H1]
    [NormedAddCommGroup L2] [NormedSpace ℝ L2] [NormedAddCommGroup F0]
    [SeminormedAddCommGroup Fk] [SeminormedAddCommGroup G1] [SeminormedAddCommGroup U2]
    [SeminormedAddCommGroup G1v] {Q0 : Submodule ℝ L2}
    (incl : H0 → H1) (hincl : ∀ u, ‖incl u‖ = ‖u‖)
    (castF : Fk → F0) (hcastF : ∀ f, ‖castF f‖ ≤ ‖f‖)
    (castG : G1 → L2) (hcastG : ∀ g, ‖castG g‖ ≤ ‖g‖) (castU : U2 → H1)
    {C_w C_r : ℝ} (hCw : 0 < C_w) (hCr : 0 < C_r) (DirSol : F0 → Q0 → H0 → Q0 → Prop)
    (hweak : ∀ (f : F0) (g : Q0), (∃! up : H0 × Q0, DirSol f g up.1 up.2) ∧
      ∀ u p, DirSol f g u p → ‖u‖ + ‖p‖ ≤ C_w * (‖f‖ + ‖g‖))
    (hreg : ∀ (f : Fk) (g : G1) (hg : castG g ∈ Q0) (u : H0) (p : Q0),
      DirSol (castF f) ⟨castG g, hg⟩ u p → ∃ (U : U2) (P : G1), castU U = incl u ∧
        castG P = (p : L2) ∧
        ‖U‖ + ‖P‖ ≤ C_r * (‖f‖ + ‖g‖ + ‖(0 : U2)‖ + ‖(0 : G1v)‖ + ‖incl u‖ + ‖(p : L2)‖)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Fk) (g : G1) (hg : castG g ∈ Q0),
      ∃! up : H0 × Q0, DirSol (castF f) ⟨castG g, hg⟩ up.1 up.2 ∧
        ∃ (U : U2) (P : G1), castU U = incl up.1 ∧ castG P = (up.2 : L2) ∧
          ‖U‖ + ‖P‖ ≤ C * (‖f‖ + ‖g‖) := by
  refine ⟨C_r * (1 + C_w), by positivity, fun f g hg ↦ ?_⟩
  obtain ⟨⟨⟨u, p⟩, hsol, huniq⟩, hstab⟩ := hweak (castF f) ⟨castG g, hg⟩
  obtain ⟨U, P, hU, hP, hbound⟩ := hreg f g hg u p hsol
  have hup_le : ‖incl u‖ + ‖(p : L2)‖ ≤ C_w * (‖f‖ + ‖g‖) := by
    rw [hincl u, Submodule.norm_coe]
    exact (hstab u p hsol).trans (mul_le_mul_of_nonneg_left
      (add_le_add (hcastF f) ((Submodule.norm_coe _).symm.trans_le (hcastG g))) hCw.le)
  exact ⟨(u, p), ⟨hsol, ⟨U, P, hU, hP, add_bound_of_zero_terms hCr hbound hup_le⟩⟩,
    fun up' hup' ↦ huniq up' hup'.1⟩

private lemma stokes_weak_eq_transfer {H1 G L2 F : Type*} [Inner ℝ G] [Inner ℝ L2] [Inner ℝ F]
    {grad : H1 → G} {div : H1 → L2} {val : H1 → F} {ν z : ℝ} {u v w : H1} {p dw : L2} {f : F}
    (hw : w = v) (hdw : div w = dw) (hz : z = 0)
    (h : ν * ⟪grad u, grad w⟫_ℝ - ⟪p, dw⟫_ℝ = ⟪f, val w⟫_ℝ) :
    ν * ⟪grad u, grad v⟫_ℝ - ⟪p, div v⟫_ℝ = ⟪f, val v⟫_ℝ + z := by
  subst hw; rw [hdw, h, hz, add_zero]

private lemma isWeakMixedStokesSolution_of_dirichlet_aux (hd : 0 < d)
    (hLip : IsBoundedLipschitzDomain (Ω : Set (Euc d))) (hfin : volume (Ω : Set (Euc d)) < ⊤)
    {ν : ℝ} {f0 : PiLp 2 fun _ : Fin d ↦ L2D Ω} {g0 : l2ZeroMeanSubmodule Ω} {U_D : SobolevH1Vec Ω}
    (hUD : U_D = 0) {u : SobolevH10Vec Ω} {p : l2ZeroMeanSubmodule Ω}
    (hsol : IsWeakDirichletStokesSolution hfin ν f0 g0 u p) :
    IsWeakMixedStokesSolution hd hLip (frontier (Ω : Set (Euc d))) ν f0 (g0 : L2D Ω) U_D 0
      (sobolevH10VecInclL u) (p : L2D Ω) := by
  refine ⟨by rw [hUD, sub_zero]; exact sobolevH10VecInclL_mem_mixedDirichletSubmodule hd hLip _ u,
    fun v ↦ ?_,
    ((sobolevDivH10L_apply u).symm.trans (coe_sobolevDivH10ZeroMeanL_apply hfin u).symm).trans
      (congrArg Subtype.val hsol.2)⟩
  obtain ⟨w, hw⟩ : (v : SobolevH1Vec Ω) ∈
      LinearMap.range (sobolevH10VecInclL (Ω := Ω)).toLinearMap := by
    rw [← mixedDirichletSubmodule_pureDirichlet_eq hd hLip]; exact v.property
  exact stokes_weak_eq_transfer (grad := sobolevGradL) (div := sobolevDivL)
    (val := sobolevH1VecValueL) hw (sobolevDivH10L_apply w).symm (zero_apply v) (hsol.1 w)

/-- **Global Dirichlet Stokes `H^{k+2} × H^{k+1}` well-posedness with pure-data shift estimate**:
combining `existsUnique_weakDirichletStokes` and `stokes_mixed_boundary_regularity` yields unique
higher-regularity solutions with `‖U‖ + ‖P‖ ≤ C * (‖f‖ + ‖g‖)`. -/
theorem existsUnique_dirichletStokes_higherRegularity {k : ℕ} {γ ν : ℝ}
    (hΩ : IsBoundedCkHolderDomain (k + 2) γ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : SobolevHkVec Ω k) (g : Wkp volume Ω 2 (k + 1))
        (hg : wkpCastLEL (Nat.zero_le (k + 1)) g ∈ l2ZeroMeanSubmodule Ω),
        ∃! up : SobolevH10Vec Ω × l2ZeroMeanSubmodule Ω,
          IsWeakDirichletStokesSolution hΩ.volume_lt_top ν
            (sobolevHkVecCastLEL (Nat.zero_le k) f)
            ⟨wkpCastLEL (Nat.zero_le (k + 1)) g, hg⟩ up.1 up.2 ∧
          ∃ (U : SobolevHkVec Ω (k + 2)) (P : Wkp volume Ω 2 (k + 1)),
            sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U = sobolevH10VecInclL up.1 ∧
            wkpCastLEL (Nat.zero_le (k + 1)) P = (up.2 : Lp ℝ 2 _) ∧
            ‖U‖ + ‖P‖ ≤ C * (‖f‖ + ‖g‖) := by
  have hd : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim
  let hLip : IsBoundedLipschitzDomain (Ω : Set (Euc d)) := hΩ.isBoundedLipschitzDomain
  obtain ⟨C_w, hCw, hweak⟩ := existsUnique_weakDirichletStokes hd hν hLip hconn
  obtain ⟨C_r, hCr, hreg⟩ :=
    stokes_mixed_boundary_regularity (isSeparatedBoundaryPartition_pureDirichlet hΩ) hconn hγ₀ hγ₁
      hν
  refine stokes_dirichlet_higherReg_abstract (G1v := SobolevHkVec Ω (k + 1))
    (sobolevH10VecInclL (Ω := Ω)) norm_sobolevH10VecInclL
    (fun f ↦ sobolevHkVecCastLEL (Nat.zero_le k) f) (norm_sobolevHkVecCastLEL_le _)
    (fun g ↦ wkpCastLEL (Nat.zero_le (k + 1)) g) (norm_wkpCastLEL_le _)
    (fun U ↦ sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U)
    hCw hCr (IsWeakDirichletStokesSolution hΩ.volume_lt_top ν) hweak fun f g hg u p hsol ↦ ?_
  have hcast0 : (sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) (0 : SobolevHkVec Ω (k + 2)) :
      SobolevH1Vec Ω) = 0 := map_zero (sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega))
  refine hreg f g 0 0 0 (sobolevH10VecInclL u) (p : L2D Ω) (fun v ↦ ?_)
    (isWeakMixedStokesSolution_of_dirichlet_aux hd hLip hΩ.volume_lt_top hcast0 hsol)
  have h0 : vecPartialBoundaryTraceL hd hLip ∅
      (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) (0 : SobolevHkVec Ω (k + 1))) = 0 :=
    map_zero ((vecPartialBoundaryTraceL hd hLip ∅).comp
      (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega)))
  rw [zero_apply, h0, inner_zero_left]

/-- **Separated fluid--structure fluid Stokes `H^{k+2} × H^{k+1}` regularity**: specializing
`stokes_mixed_boundary_regularity` to `F` yields uniform `H^{k+2}(F; ℝ^d) × H^{k+1}(F)` shift
regularity with Dirichlet/interface boundary `Γ_D ∪ (∂F ∩ ∂S)` and Neumann boundary `Γ_out`. -/
theorem stokes_fsi_fluid_regularity {k : ℕ} {γ ν : ℝ} {F : Opens (EuclideanSpace ℝ (Fin d))}
    {Ω S Γout Γ2 ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hFSI : IsSeparatedFluidStructureDomain (k + 2) γ Ω (F : Set (EuclideanSpace ℝ (Fin d))) S
      Γout Γ2 ΓD)
    (hconnF : IsConnected (F : Set (EuclideanSpace ℝ (Fin d))))
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (hν : 0 < ν) :
    let Γ_fD := ΓD ∪ (frontier (F : Set (EuclideanSpace ℝ (Fin d))) ∩ frontier S)
    let hd := Nat.lt_of_lt_of_le Nat.zero_lt_two hFSI.isBoundedCkHolderDomain_fluid.two_le_dim
    let hLip := hFSI.isBoundedCkHolderDomain_fluid.isBoundedLipschitzDomain
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : SobolevHkVec F k) (g : Wkp volume F 2 (k + 1)) (U_D : SobolevHkVec F (k + 2))
        (G_N_lift : SobolevHkVec F (k + 1)) (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hLip Γ_fD))
        (u : SobolevH1Vec F) (p : Lp ℝ 2 (volume.restrict (F : Set (EuclideanSpace ℝ (Fin d))))),
        (∀ v : MixedDirichletH1Vec hd hLip Γ_fD,
          G_N v = ⟪vecPartialBoundaryTraceL hd hLip Γout
              (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_N_lift),
            vecPartialBoundaryTraceL hd hLip Γout (v : SobolevH1Vec F)⟫_ℝ) →
        IsWeakMixedStokesSolution hd hLip Γ_fD ν (sobolevHkVecCastLEL (Nat.zero_le k) f)
          (wkpCastLEL (Nat.zero_le (k + 1)) g)
          (sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U_D) G_N u p →
        ∃ (U : SobolevHkVec F (k + 2)) (P : Wkp volume F 2 (k + 1)),
          sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U = u ∧
          wkpCastLEL (Nat.zero_le (k + 1)) P = p ∧
          ‖U‖ + ‖P‖ ≤ C * (‖f‖ + ‖g‖ + ‖U_D‖ + ‖G_N_lift‖ + ‖u‖ + ‖p‖) :=
  stokes_mixed_boundary_regularity hFSI.isSeparatedBoundaryPartition_fluid hconnF hγ₀ hγ₁ hν

end Corollaries
end TauCeti.PDE
end
