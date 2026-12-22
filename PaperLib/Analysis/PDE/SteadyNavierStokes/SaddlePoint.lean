/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.SteadyNavierStokes.StokesAgmon
public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Brezzi

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Solenoidal and Galerkin Oseen--Picard Operators and Babuška--Brezzi Pressure Recovery

Under standard Lean axioms, saddle-point and Oseen--Picard well-posedness theory for steady
incompressible
Navier--Stokes equations on `TauCeti.PDE.SobolevH10Vec Ω` and `TauCeti.PDE.l2ZeroMeanSubmodule Ω`
for bounded open `Ω ⊆ ℝ^d` (`1 ≤ d ≤ 3`), covering both conforming finite-dimensional Galerkin
subspaces and closed Hilbert subspaces.

## Main declarations

- **Dual-norm restriction monotonicity**: `dualFormNorm_galerkinGradForm_le`.
- **Galerkin Oseen--Picard operators**: `galerkinOseenPicardMap`,
  `galerkinOseenPicardMap_spec`, `formNorm_galerkinOseenPicardMap_le`,
  `formNorm_galerkinOseenPicardMap_sub_le`, `existsUnique_galerkinSteadyNS_of_kappa_lt_one`.
- **Continuous solenoidal Oseen--Picard operators**: `solenoidalGradBilinL`,
  `exists_coercive_solenoidalGradBilinL`, `solenoidalTemamTrilinL`, `solenoidalOseenPicardMap`,
  `solenoidalOseenPicardMap_spec`, `eq_solenoidalOseenPicardMap_of_isOseenPicardStep`,
  `solenoidalOseenPicardMap_fixed_iff_isWeakSteadyNSSolution`,
  `formNorm_solenoidalOseenPicardMap_le`, `formNorm_solenoidalOseenPicardMap_sub_le`,
  `existsUnique_solenoidalSteadyNS_of_kappa_lt_one`.
- **Divergence--pressure coupling & LBB pressure recovery**: `divPressureBilin`,
  `discretelyDivFreeSubmodule`, `IsGradBabuskaBrezziWith`,
  `exists_nontrivial_isGradBabuskaBrezziWith`,
  `exists_nontrivial_not_isGradBabuskaBrezziWith`,
  `existsUnique_pressure_of_isGradBabuskaBrezziWith`,
  `existsUnique_pressure_of_isGradBabuskaBrezziWith_complete`,
  `existsUnique_pressure_of_oseenPicard_complete`,
  `existsUnique_pressure_of_steadyNS_complete`.
-/

public section
noncomputable section
namespace TauCeti.PDE

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

section Helpers

private def mkBilinL {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (C : ℝ)
    (hB : ∀ x y, |B x y| ≤ C * ‖x‖ * ‖y‖) : E →L[ℝ] F →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ B C fun x y ↦ by rw [Real.norm_eq_abs]; exact hB x y

private theorem mkBilinL_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (C : ℝ)
    (hB : ∀ x y, |B x y| ≤ C * ‖x‖ * ‖y‖) (x : E) (y : F) :
    mkBilinL B C hB x y = B x y := rfl

private def mkTrilinL {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (h : ∃ M > 0, ∀ x y z, |T x y z| ≤ M * ‖x‖ * ‖y‖ * ‖z‖) :
    E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ mkBilinL (T x) (h.choose * ‖x‖) fun y z ↦ by
        simpa only [mul_assoc] using h.choose_spec.2 x y z
      map_add' := fun x₁ x₂ ↦ by
        ext y z; change T (x₁ + x₂) y z = T x₁ y z + T x₂ y z; simp
      map_smul' := fun c x ↦ by ext y z; change T (c • x) y z = c * T x y z; simp }
    h.choose fun x ↦ ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg h.choose_spec.1.le (norm_nonneg x)) fun y ↦
        ContinuousLinearMap.opNorm_le_bound _
          (mul_nonneg (mul_nonneg h.choose_spec.1.le (norm_nonneg x)) (norm_nonneg y)) fun z ↦ by
            change ‖T x y z‖ ≤ _; rw [Real.norm_eq_abs]
            simpa only [mul_assoc] using h.choose_spec.2 x y z

private theorem mkTrilinL_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (h : ∃ M > 0, ∀ x y z, |T x y z| ≤ M * ‖x‖ * ‖y‖ * ‖z‖) (x y z : E) :
    mkTrilinL T h x y z = T x y z := rfl

private theorem coercivity_of_norm_le_formNorm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {L : E →L[ℝ] E →L[ℝ] ℝ} (hL : ∀ v, L v v = A v v)
    (hex : ∃ c > 0, ∀ v : E, c * ‖v‖ ≤ formNorm A v) :
    ∃ α > 0, ∀ v : E, α * ‖v‖ * ‖v‖ ≤ L v v :=
  hex.elim fun c ⟨hc, hcbd⟩ ↦ ⟨c ^ 2, sq_pos_of_pos hc, fun v ↦ by
    have hsq := pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg v)) (hcbd v) 2
    rw [hL v, ← formNorm_sq hA]
    linarith [show (c * ‖v‖) ^ 2 = c ^ 2 * ‖v‖ * ‖v‖ by ring,
      show formNorm A v ^ 2 = formNorm A v * formNorm A v by ring]⟩

private theorem sSup_le_zero_of_eq_zero {α : Type*} (P : α → Prop) (f : α → ℝ)
    (h0 : ∀ v : α, f v = 0) : sSup {r : ℝ | ∃ v : α, P v ∧ r = |f v|} ≤ 0 :=
  Real.sSup_nonpos fun _ ⟨v, _, hr⟩ ↦ by rw [hr, h0 v, abs_zero]

private theorem existsUnique_repr_of_clm_infSup {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F →L[ℝ] ℝ)
    {X : Submodule ℝ E} {Q : Submodule ℝ F} [FiniteDimensional ℝ Q]
    (A : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) {P : X → Prop}
    (hP : ∀ v : X, P v ↔ formNorm A v ≤ 1) {β : ℝ} (hβ : 0 < β)
    (hinf : ∀ q : Q, β * ‖q‖ ≤ sSup {r : ℝ | ∃ v : X, P v ∧ r = |L v.val q.val|})
    (Z : Submodule ℝ X) (hZ : ∀ v : X, v ∈ Z ↔ ∀ q : Q, L v.val q.val = 0)
    (ℓ : X →ₗ[ℝ] ℝ) (hℓ : ∀ v ∈ Z, ℓ v = 0) :
    ∃! p : Q, (∀ v : X, L v.val p.val = ℓ v) ∧ β * ‖p‖ ≤ dualFormNorm A ℓ := by
  let B : Q →ₗ[ℝ] Module.Dual ℝ X :=
    (L.toLinearMap₁₂.compl₁₂ X.subtype Q.subtype).flip
  have hB_dual (q : Q) : β * ‖q‖ ≤ dualFormNorm A (B q) := by
    have hset : {r : ℝ | ∃ v : X, P v ∧ r = |L v.val q.val|} =
        {r : ℝ | ∃ v : X, formNorm A v ≤ 1 ∧ r = |B q v|} := by
      ext r; simp only [Set.mem_ofPred_eq, hP]; rfl
    rw [dualFormNorm_def, ← hset]; exact hinf q
  have hcoann : (LinearMap.range B).dualCoannihilator = Z := by
    ext v; rw [Submodule.mem_dualCoannihilator, hZ]
    exact ⟨fun h q ↦ h (B q) ⟨q, rfl⟩, fun h _ ⟨q, hq⟩ ↦ hq ▸ h q⟩
  obtain ⟨p, hp⟩ : ℓ ∈ LinearMap.range B := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range B), hcoann,
      Submodule.mem_dualAnnihilator]
    exact hℓ
  refine ⟨p, ⟨fun v ↦ DFunLike.congr_fun hp v, hp ▸ hB_dual p⟩,
    fun p' ⟨hp', _⟩ ↦ ?_⟩
  have hdiff : B (p' - p) = 0 := LinearMap.ext fun v ↦ by
    rw [map_sub, LinearMap.sub_apply, LinearMap.zero_apply]
    exact sub_eq_zero.mpr ((hp' v).trans (DFunLike.congr_fun hp v).symm)
  have hle := hB_dual (p' - p); rw [hdiff, dualFormNorm_zero] at hle
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hle hβ) (norm_nonneg _)))

private theorem existsUnique_repr_of_complete_infSup {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {a : E →L[ℝ] E →L[ℝ] ℝ} {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    (ha_eq : ∀ u v : E, a u v = A u v) {c : ℝ} (hc : 0 < c)
    (hlo : ∀ v : E, c * ‖v‖ ≤ formNorm A v) (hhi : ∀ v : E, formNorm A v ≤ ‖v‖)
    {b : E →L[ℝ] F →L[ℝ] ℝ} {β : ℝ} (hβ : 0 < β)
    (hinf : ∀ q : F, β * ‖q‖ ≤ dualFormNorm A (b.toLinearMap₁₂.flip q))
    {ℓ : E →ₗ[ℝ] ℝ} (hℓ_bdd : ∃ C : ℝ, ∀ v : E, |ℓ v| ≤ C * formNorm A v)
    (hℓ_ker : ∀ v : E, (∀ q : F, b v q = 0) → ℓ v = 0) :
    ∃! p : F, (∀ v : E, b v p = ℓ v) ∧ β * ‖p‖ ≤ dualFormNorm A ℓ := by
  have ha_coerc : ∀ v ∈ b.ker, c ^ 2 * ‖v‖ ^ 2 ≤ a v v := fun v _ ↦ by
    have hsq := pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg v)) (hlo v) 2
    rw [ha_eq v v, ← formNorm_sq hA]; linarith [show (c * ‖v‖) ^ 2 = c ^ 2 * ‖v‖ ^ 2 by ring]
  have hb_infsup : b.flip.SatisfiesInfSupWith (β * c) := by
    refine ContinuousLinearMap.satisfiesInfSupWith_iff.mpr
      ⟨mul_pos hβ hc, fun q ↦ ?_⟩
    have hq_le : c * dualFormNorm A (b.toLinearMap₁₂.flip q) ≤ ‖b.flip q‖ := by
      refine le_of_mul_le_mul_left ?_ (inv_pos.mpr hc)
      rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      refine dualFormNorm_le_of_forall_le (mul_nonneg (inv_nonneg.mpr hc.le) (norm_nonneg _))
        fun v ↦ ?_
      change |b v q| ≤ _
      calc |b v q| = ‖b.flip q v‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖b.flip q‖ * ‖v‖ := (b.flip q).le_opNorm v
        _ ≤ ‖b.flip q‖ * (c⁻¹ * formNorm A v) := mul_le_mul_of_nonneg_left
            ((le_inv_mul_iff₀ hc).mpr (hlo v)) (norm_nonneg _)
        _ = c⁻¹ * ‖b.flip q‖ * formNorm A v := by ring
    calc β * c * ‖q‖ = c * (β * ‖q‖) := by ring
      _ ≤ c * dualFormNorm A (b.toLinearMap₁₂.flip q) :=
          mul_le_mul_of_nonneg_left (hinf q) hc.le
      _ ≤ ‖b.flip q‖ := hq_le
  obtain ⟨C, hC⟩ := hℓ_bdd
  let ℓc : StrongDual ℝ E := LinearMap.mkContinuous ℓ (max C 0) fun v ↦ by
    rw [Real.norm_eq_abs]
    exact (hC v).trans ((mul_le_mul_of_nonneg_right (le_max_left C 0) (formNorm_nonneg A v)).trans
      (mul_le_mul_of_nonneg_left (hhi v) (le_max_right C 0)))
  have hℓc_apply (v : E) : ℓc v = ℓ v := rfl
  obtain ⟨⟨u, p⟩, ⟨hup1, hup2⟩, huniq⟩ :=
    ContinuousLinearMap.existsUnique_saddlePoint (a := a) (b := b) (sq_pos_of_pos hc) ha_coerc
      hb_infsup ℓc 0
  have hu_ker : u ∈ b.ker := by
    rw [LinearMap.mem_ker]; ext q; simpa using hup2 q
  have hau : a u u = 0 := by
    have h1 := hup1 u
    have hbu : b u p = 0 := by simpa using hup2 p
    have hℓu : ℓc u = 0 := (hℓc_apply u).trans (hℓ_ker u (fun q ↦ by simpa using hup2 q))
    linarith
  have hu0 : u = 0 := by
    have hle := ha_coerc u hu_ker; rw [hau] at hle
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hle (sq_pos_of_pos hc)) (sq_nonneg _)))
  have hp_eq : ∀ v : E, b v p = ℓ v := fun v ↦ by
    have hv := hup1 v; rw [hu0, map_zero, zero_apply, zero_add, hℓc_apply] at hv
    exact hv
  have hB_eq : b.toLinearMap₁₂.flip p = ℓ := LinearMap.ext hp_eq
  refine ⟨p, ⟨hp_eq, hB_eq ▸ hinf p⟩, fun p' ⟨hp', _⟩ ↦ ?_⟩
  have hpair : (∀ v : E, a 0 v + b v p' = ℓc v) ∧ (∀ q : F, b 0 q = (0 : StrongDual ℝ F) q) :=
    ⟨fun v ↦ by rw [map_zero, zero_apply, zero_add, hℓc_apply]; exact hp' v,
     fun _ ↦ by rw [map_zero]⟩
  have heq := huniq (0, p') hpair
  exact congrArg Prod.snd heq

private theorem existsUnique_steadyNS_of_hilbert_picard {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →ₗ[ℝ] H →ₗ[ℝ] ℝ}
    {bStar : H →ₗ[ℝ] H →ₗ[ℝ] H →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {c ν M : ℝ} (hc : 0 < c) (hν : 0 < ν) (hM : 0 ≤ M)
    (hlo : ∀ v : H, c * ‖v‖ ≤ formNorm A v) (hhi : ∀ v : H, formNorm A v ≤ ‖v‖)
    (hskew : ∀ w v : H, bStar w v v = 0)
    (hbBound : ∀ x y z : H, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (f : StrongDual ℝ H) (g : H → H)
    (hg_spec : ∀ uPrev : H, IsOseenPicardStep A bStar ν f.toLinearMap uPrev (g uPrev))
    (hκ : oseenKappa M ν (dualFormNorm A f.toLinearMap) < 1) :
    ∃! u : H, IsWeakSteadyNSSolution A bStar ν f.toLinearMap u := by
  have hfbdd : ∃ C : ℝ, ∀ v : H, |f.toLinearMap v| ≤ C * formNorm A v :=
    ⟨‖f‖ * c⁻¹, fun v ↦ ((Real.norm_eq_abs _).symm.trans_le (f.le_opNorm v)).trans
      ((mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ hc).mpr (hlo v)) (norm_nonneg f)).trans_eq
        (by ring))⟩
  let κ := oseenKappa M ν (dualFormNorm A f.toLinearMap)
  have hκ0 : 0 ≤ κ := oseenKappa_nonneg hM (dualFormNorm_nonneg A f.toLinearMap)
  have hstep (x y : H) : formNorm A (g x - g y) ≤ κ * formNorm A (x - y) :=
    formNorm_sub_le_of_isOseenPicardStep hA hν hM (hskew x) hbBound
      (formNorm_le_dualFormNorm_of_isOseenPicardStep hA hν hfbdd (hskew _ _) (hg_spec y))
      (hg_spec x) (hg_spec y)
  have hiter (n : ℕ) : formNorm A (g^[n + 1] 0 - g^[n] 0) ≤ κ ^ n * formNorm A (g 0) := by
    induction n with
    | zero => rw [Function.iterate_one, Function.iterate_zero_apply, sub_zero, pow_zero, one_mul]
    | succ n ih =>
      rw [Function.iterate_succ_apply' g (n + 1), Function.iterate_succ_apply' g n,
        pow_succ', mul_assoc]
      exact (hstep _ _).trans (mul_le_mul_of_nonneg_left
        (by simpa only [Function.iterate_succ_apply' g n] using ih) hκ0)
  have hcauchy : CauchySeq (fun n ↦ g^[n] (0 : H)) :=
    cauchySeq_of_le_geometric κ (c⁻¹ * formNorm A (g 0)) hκ fun n ↦ by
      rw [dist_eq_norm, norm_sub_rev]
      exact ((le_inv_mul_iff₀ hc).mpr (hlo _)).trans <|
        (mul_le_mul_of_nonneg_left (hiter n) (inv_nonneg.mpr hc.le)).trans_eq (by ring)
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hg_cont : Continuous g := LipschitzWith.continuous (K := (c⁻¹ * κ).toNNReal) <|
    lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
      rw [Real.coe_toNNReal _ (mul_nonneg (inv_nonneg.mpr hc.le) hκ0), dist_eq_norm, dist_eq_norm]
      exact ((le_inv_mul_iff₀ hc).mpr (hlo _)).trans <|
        (mul_le_mul_of_nonneg_left ((hstep x y).trans (mul_le_mul_of_nonneg_left (hhi _) hκ0))
          (inv_nonneg.mpr hc.le)).trans_eq (by ring)
  have hgu : g u = u := tendsto_nhds_unique ((hg_cont.tendsto u).comp hu)
    (by simpa only [Function.comp_def, ← Function.iterate_succ_apply'] using
      hu.comp (tendsto_add_atTop_nat 1))
  have hsol : IsWeakSteadyNSSolution A bStar ν f.toLinearMap u := by
    rw [isWeakSteadyNSSolution_iff_isOseenPicardStep_self]; have hsp := hg_spec u; rwa [hgu] at hsp
  exact ⟨u, hsol, fun v hv ↦ eq_of_isWeakSteadyNSSolution hA hν hM hκ (hskew v) hbBound
    (formNorm_le_dualFormNorm_of_isWeakSteadyNSSolution hA hν hfbdd (hskew u u) hsol) hv hsol⟩

private theorem existsUnique_oseenPicardStep_of_hilbert_lin {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →L[ℝ] H →L[ℝ] ℝ}
    {bStar : H →L[ℝ] H →L[ℝ] H →L[ℝ] ℝ} {Aₗ : H →ₗ[ℝ] H →ₗ[ℝ] ℝ}
    {bStarₗ : H →ₗ[ℝ] H →ₗ[ℝ] H →ₗ[ℝ] ℝ} (hAeq : ∀ u v : H, A u v = Aₗ u v)
    (hbEq : ∀ u v w : H, bStar u v w = bStarₗ u v w) {ν cA : ℝ} (hν : 0 < ν) (hcA : 0 < cA)
    (hcoerc : ∀ v : H, cA * ‖v‖ * ‖v‖ ≤ A v v) (hskew : ∀ w v : H, bStar w v v = 0)
    (f : StrongDual ℝ H) (uPrev : H) :
    ∃! uNext : H, IsOseenPicardStep Aₗ bStarₗ ν f.toLinearMap uPrev uNext := by
  obtain ⟨uNext, huNext, huniq⟩ :=
    existsUnique_isOseenPicardStep_of_hilbert hν hcA hcoerc hskew f uPrev
  refine ⟨uNext, fun v ↦ ?_, fun y hy ↦ huniq y fun v ↦ ?_⟩
  · have hv := huNext v
    rwa [hAeq, hbEq] at hv
  · rw [hAeq, hbEq]
    exact hy v

end Helpers

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
/-- Local `NormedAddCommGroup` shortcut on `SobolevH10Vec Ω`. -/
local instance instSaddlePointNormedAddCommGroup :
    NormedAddCommGroup (SobolevH10Vec Ω) := inferInstance

/-- Local `InnerProductSpace` shortcut on `SobolevH10Vec Ω`. -/
local instance instSaddlePointInnerProductSpace :
    InnerProductSpace ℝ (SobolevH10Vec Ω) := inferInstance

/-- Local `NormedSpace` shortcut on `SobolevH10Vec Ω`. -/
local instance instSaddlePointNormedSpace :
    NormedSpace ℝ (SobolevH10Vec Ω) := inferInstance

/-- Local `AddCommGroup` shortcut on `SobolevH10Vec Ω`. -/
local instance instSaddlePointAddCommGroup :
    AddCommGroup (SobolevH10Vec Ω) := inferInstance

/-- Local `Module` shortcut on `SobolevH10Vec Ω`. -/
local instance instSaddlePointModule :
    Module ℝ (SobolevH10Vec Ω) := inferInstance

/-- Restriction monotonicity of `dualFormNorm`: restricting an `H¹₀(Ω)`-bounded functional `f` to
any velocity submodule `V ≤ SobolevH10Vec Ω` does not increase its dual norm. -/
theorem dualFormNorm_galerkinGradForm_le (V : Submodule ℝ (SobolevH10Vec Ω))
    {f : SobolevH10Vec Ω →ₗ[ℝ] ℝ}
    (hbdd : ∃ C : ℝ, ∀ v : SobolevH10Vec Ω, |f v| ≤ C * formNorm (velocityGradForm Ω) v) :
    dualFormNorm (galerkinGradForm V) (f.comp V.subtype) ≤
      dualFormNorm (velocityGradForm Ω) f := by
  obtain ⟨C, hC⟩ := hbdd; rw [dualFormNorm_def, dualFormNorm_def]
  refine csSup_le_csSup ⟨max C 0, ?_⟩ ⟨0, 0, by simp, by simp⟩ ?_
  · rintro r ⟨u, hu, rfl⟩
    calc |f u| ≤ C * formNorm (velocityGradForm Ω) u := hC u
      _ ≤ max C 0 * formNorm (velocityGradForm Ω) u :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) (formNorm_nonneg _ u)
      _ ≤ max C 0 * 1 := mul_le_mul_of_nonneg_left hu (le_max_right C 0)
      _ = max C 0 := mul_one _
  · rintro r ⟨v, hv, rfl⟩; exact ⟨v.val, by rwa [formNorm_galerkinGradForm_eq] at hv, rfl⟩

private theorem abs_galerkinGradForm_le (Vh : Submodule ℝ (SobolevH10Vec Ω)) (u v : Vh) :
    |galerkinGradForm Vh u v| ≤ 1 * ‖u‖ * ‖v‖ := by
  rw [one_mul, galerkinGradForm_apply, velocityGradForm_apply, ← Submodule.norm_coe u,
    ← Submodule.norm_coe v]
  exact (abs_real_inner_le_norm (sobolevH10VecGradL u.val) (sobolevH10VecGradL v.val)).trans
    (mul_le_mul (norm_sobolevH10VecGradL_le u.val) (norm_sobolevH10VecGradL_le v.val)
      (norm_nonneg _) (norm_nonneg u.val))

private theorem abs_divPressure_le (v : SobolevH10Vec Ω) (q : l2ZeroMeanSubmodule Ω) :
    |(-((innerₗ _).compl₁₂ (sobolevDivH10L (Ω := Ω)).toLinearMap
      (l2ZeroMeanSubmodule Ω).subtype)) v q| ≤
      ‖sobolevDivH10L (Ω := Ω)‖ * ‖v‖ * ‖q‖ := by
  have hval : (-((innerₗ _).compl₁₂ (sobolevDivH10L (Ω := Ω)).toLinearMap
      (l2ZeroMeanSubmodule Ω).subtype)) v q = -⟪sobolevDivH10L v, q.val⟫_ℝ := rfl
  rw [hval, abs_neg, ← Submodule.norm_coe q]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (sobolevDivH10L.le_opNorm v) (norm_nonneg q.val))

private theorem abs_solenoidalTemam_le (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) {M : ℝ} (hMpos : 0 < M)
    (hM : ∀ u v w : SobolevH10Vec Ω, |temamTrilinearForm hb hd1 hd3 u v w| ≤
      M * formNorm (velocityGradForm Ω) u * formNorm (velocityGradForm Ω) v *
        formNorm (velocityGradForm Ω) w) (u v w : solenoidalH10Submodule Ω) :
    |galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω) u v w| ≤
      M * ‖u‖ * ‖v‖ * ‖w‖ :=
  let heq := congrArg abs (galerkinTemamForm_apply hb hd1 hd3 (solenoidalH10Submodule Ω) u v w)
  let hrhs : M * ‖u.val‖ * ‖v.val‖ * ‖w.val‖ = M * ‖u‖ * ‖v‖ * ‖w‖ :=
    congrArg₂ (· * ·)
      (congrArg₂ (· * ·) (congrArg (M * ·) (Submodule.norm_coe u)) (Submodule.norm_coe v))
      (Submodule.norm_coe w)
  heq.le.trans (((hM u.val v.val w.val).trans (mul_le_mul (mul_le_mul
    (mul_le_mul_of_nonneg_left (formNorm_velocityGradForm_le_norm u.val) hMpos.le)
    (formNorm_velocityGradForm_le_norm v.val) (formNorm_nonneg _ _)
    (mul_nonneg hMpos.le (norm_nonneg u.val))) (formNorm_velocityGradForm_le_norm w.val)
    (formNorm_nonneg _ _)
    (mul_nonneg (mul_nonneg hMpos.le (norm_nonneg u.val)) (norm_nonneg v.val)))).trans_eq hrhs)

section GalerkinOseen
variable (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
  (Vh : Submodule ℝ (SobolevH10Vec Ω)) [FiniteDimensional ℝ Vh]
/-- Finite-dimensional Galerkin Oseen--Picard solution operator on `Vh ≤ H¹₀(Ω; ℝ^d)`. -/
def galerkinOseenPicardMap {ν : ℝ} (hν : 0 < ν) (f : Vh →ₗ[ℝ] ℝ) (uPrev : Vh) : Vh :=
  oseenPicardMap (isInnerProductForm_galerkinGradForm hb Vh) hν
    (galerkinTemamForm_self_eq_zero hb hd1 hd3 Vh) f uPrev

theorem galerkinOseenPicardMap_def {ν : ℝ} (hν : 0 < ν) (f : Vh →ₗ[ℝ] ℝ) (uPrev : Vh) :
    galerkinOseenPicardMap hb hd1 hd3 Vh hν f uPrev =
      oseenPicardMap (isInnerProductForm_galerkinGradForm hb Vh) hν
        (galerkinTemamForm_self_eq_zero hb hd1 hd3 Vh) f uPrev := by rfl

/-- `galerkinOseenPicardMap` satisfies the Galerkin Oseen--Picard step equation on `Vh`. -/
theorem galerkinOseenPicardMap_spec {ν : ℝ} (hν : 0 < ν) (f : Vh →ₗ[ℝ] ℝ)
    (uPrev : Vh) :
    IsOseenPicardStep (galerkinGradForm Vh) (galerkinTemamForm hb hd1 hd3 Vh) ν f uPrev
      (galerkinOseenPicardMap hb hd1 hd3 Vh hν f uPrev) := by
  rw [galerkinOseenPicardMap_def]
  exact oseenPicardMap_spec (isInnerProductForm_galerkinGradForm hb Vh) hν
    (galerkinTemamForm_self_eq_zero hb hd1 hd3 Vh) f uPrev

/-- Uniform energy stability `‖∇ g_h(u)‖ ≤ ν⁻¹ ‖f‖_{V_h'}` for `galerkinOseenPicardMap`. -/
theorem formNorm_galerkinOseenPicardMap_le {ν : ℝ} (hν : 0 < ν) (f : Vh →ₗ[ℝ] ℝ)
    (uPrev : Vh) :
    formNorm (galerkinGradForm Vh) (galerkinOseenPicardMap hb hd1 hd3 Vh hν f uPrev) ≤
      ν⁻¹ * dualFormNorm (galerkinGradForm Vh) f := by
  rw [galerkinOseenPicardMap_def]
  exact formNorm_oseenPicardMap_le (isInnerProductForm_galerkinGradForm hb Vh) hν
    (galerkinTemamForm_self_eq_zero hb hd1 hd3 Vh) f uPrev

/-- Global Lipschitz contraction of `galerkinOseenPicardMap` with `κ = M ν⁻² ‖f‖_{V_h'}`. -/
theorem formNorm_galerkinOseenPicardMap_sub_le {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Vh, |galerkinTemamForm hb hd1 hd3 Vh x y z| ≤
      M * formNorm (galerkinGradForm Vh) x * formNorm (galerkinGradForm Vh) y *
        formNorm (galerkinGradForm Vh) z) (f : Vh →ₗ[ℝ] ℝ) (u₁ u₂ : Vh) :
    formNorm (galerkinGradForm Vh) (galerkinOseenPicardMap hb hd1 hd3 Vh hν f u₁ -
        galerkinOseenPicardMap hb hd1 hd3 Vh hν f u₂) ≤
      oseenKappa M ν (dualFormNorm (galerkinGradForm Vh) f) *
        formNorm (galerkinGradForm Vh) (u₁ - u₂) := by
  rw [galerkinOseenPicardMap_def, galerkinOseenPicardMap_def]
  exact formNorm_oseenPicardMap_sub_le (isInnerProductForm_galerkinGradForm hb Vh) hν hM
    (galerkinTemamForm_self_eq_zero hb hd1 hd3 Vh) hbBound f u₁ u₂

/-- Small-data existence and uniqueness of a Galerkin steady Navier--Stokes solution. -/
theorem existsUnique_galerkinSteadyNS_of_kappa_lt_one {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Vh, |galerkinTemamForm hb hd1 hd3 Vh x y z| ≤
      M * formNorm (galerkinGradForm Vh) x * formNorm (galerkinGradForm Vh) y *
        formNorm (galerkinGradForm Vh) z) (f : Vh →ₗ[ℝ] ℝ)
    (hκ : oseenKappa M ν (dualFormNorm (galerkinGradForm Vh) f) < 1) :
    ∃! u : Vh, IsWeakSteadyNSSolution (galerkinGradForm Vh)
      (galerkinTemamForm hb hd1 hd3 Vh) ν f u :=
  existsUnique_isWeakSteadyNSSolution_of_oseenKappa_lt_one
    (isInnerProductForm_galerkinGradForm hb Vh) hν hM
    (galerkinTemamForm_self_eq_zero hb hd1 hd3 Vh) hbBound f hκ
end GalerkinOseen

/-- Continuous gradient bilinear form on `solenoidalH10Submodule Ω`. -/
def solenoidalGradBilinL (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    solenoidalH10Submodule Ω →L[ℝ] solenoidalH10Submodule Ω →L[ℝ] ℝ :=
  mkBilinL (galerkinGradForm (solenoidalH10Submodule Ω)) 1
    (abs_galerkinGradForm_le (solenoidalH10Submodule Ω))

@[simp, grind =]
theorem solenoidalGradBilinL_apply (u v : solenoidalH10Submodule Ω) :
    solenoidalGradBilinL Ω u v = galerkinGradForm (solenoidalH10Submodule Ω) u v := by
  exact mkBilinL_apply _ _ _ u v

/-- Coercivity of `solenoidalGradBilinL Ω` on bounded open domains via Dirichlet Poincaré. -/
theorem exists_coercive_solenoidalGradBilinL
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ α > 0, ∀ v : solenoidalH10Submodule Ω,
      α * ‖v‖ * ‖v‖ ≤ solenoidalGradBilinL Ω v v :=
  coercivity_of_norm_le_formNorm
    (isInnerProductForm_galerkinGradForm hb (solenoidalH10Submodule Ω))
    (fun v ↦ solenoidalGradBilinL_apply v v)
    ((exists_mul_norm_le_formNorm_velocityGradForm (Ω := Ω) hb).elim fun c ⟨hc, hcbd⟩ ↦
      ⟨c, hc, fun v ↦ by rw [formNorm_galerkinGradForm_eq, ← Submodule.norm_coe]; exact hcbd v.val⟩)

section SolenoidalOseen
variable (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
private theorem exists_abs_solenoidalTemam_le :
    ∃ M > 0, ∀ u v w : solenoidalH10Submodule Ω,
      |galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω) u v w| ≤
        M * ‖u‖ * ‖v‖ * ‖w‖ :=
  (exists_poincare_velocityH10 (Ω := Ω) hb).elim fun _ hCp_and ↦
    (exists_temamCoupledConst hb hd1 hd3 hCp_and.1 hCp_and.2).elim fun M hM_and ↦
      ⟨M, hM_and.1, abs_solenoidalTemam_le hb hd1 hd3 hM_and.1 hM_and.2.2⟩

/-- Continuous Temam trilinear form on `solenoidalH10Submodule Ω`. -/
def solenoidalTemamTrilinL :
    solenoidalH10Submodule Ω →L[ℝ] solenoidalH10Submodule Ω →L[ℝ]
      solenoidalH10Submodule Ω →L[ℝ] ℝ :=
  mkTrilinL (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω))
    (exists_abs_solenoidalTemam_le hb hd1 hd3)

@[simp, grind =]
theorem solenoidalTemamTrilinL_apply (u v w : solenoidalH10Submodule Ω) :
    solenoidalTemamTrilinL hb hd1 hd3 u v w =
      galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω) u v w := by
  exact mkTrilinL_apply _ _ u v w

@[grind =]
theorem solenoidalTemamTrilinL_self_eq_zero (w v : solenoidalH10Submodule Ω) :
    solenoidalTemamTrilinL hb hd1 hd3 w v v = 0 :=
  (solenoidalTemamTrilinL_apply hb hd1 hd3 w v v).trans
    (galerkinTemamForm_self_eq_zero hb hd1 hd3 _ w v)

private theorem existsUnique_solenoidalOseenPicardStep {ν : ℝ} (hν : 0 < ν)
    (f : StrongDual ℝ (solenoidalH10Submodule Ω)) (uPrev : solenoidalH10Submodule Ω) :
    ∃! uNext : solenoidalH10Submodule Ω,
      IsOseenPicardStep (galerkinGradForm (solenoidalH10Submodule Ω))
        (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap uPrev uNext :=
  (exists_coercive_solenoidalGradBilinL hb).elim fun _ hc_and ↦
    have := completeSpace_solenoidalH10Submodule (Ω := Ω)
    existsUnique_oseenPicardStep_of_hilbert_lin
      (A := solenoidalGradBilinL Ω) (bStar := solenoidalTemamTrilinL hb hd1 hd3)
      solenoidalGradBilinL_apply (solenoidalTemamTrilinL_apply hb hd1 hd3) hν hc_and.1 hc_and.2
      (solenoidalTemamTrilinL_self_eq_zero hb hd1 hd3) f uPrev

/-- Continuous Hilbert-space Oseen--Picard solution operator on `solenoidalH10Submodule Ω`. -/
def solenoidalOseenPicardMap {ν : ℝ} (hν : 0 < ν)
    (f : StrongDual ℝ (solenoidalH10Submodule Ω)) (uPrev : solenoidalH10Submodule Ω) :
    solenoidalH10Submodule Ω :=
  (existsUnique_solenoidalOseenPicardStep hb hd1 hd3 hν f uPrev).choose

/-- `solenoidalOseenPicardMap` satisfies the continuous solenoidal Oseen--Picard equation. -/
theorem solenoidalOseenPicardMap_spec {ν : ℝ} (hν : 0 < ν)
    (f : StrongDual ℝ (solenoidalH10Submodule Ω)) (uPrev : solenoidalH10Submodule Ω) :
    IsOseenPicardStep (galerkinGradForm (solenoidalH10Submodule Ω))
      (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap uPrev
      (solenoidalOseenPicardMap hb hd1 hd3 hν f uPrev) :=
  (existsUnique_solenoidalOseenPicardStep hb hd1 hd3 hν f uPrev).choose_spec.1

/-- Uniqueness characterization of `solenoidalOseenPicardMap`: any solution of the solenoidal
Oseen--Picard step equation from `uPrev` equals `solenoidalOseenPicardMap ... uPrev`. -/
theorem eq_solenoidalOseenPicardMap_of_isOseenPicardStep {ν : ℝ} (hν : 0 < ν)
    (f : StrongDual ℝ (solenoidalH10Submodule Ω)) {uPrev uNext : solenoidalH10Submodule Ω}
    (hstep : IsOseenPicardStep (galerkinGradForm (solenoidalH10Submodule Ω))
      (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap uPrev uNext) :
    uNext = solenoidalOseenPicardMap hb hd1 hd3 hν f uPrev :=
  eq_of_isOseenPicardStep_same_prev
    (isInnerProductForm_galerkinGradForm hb (solenoidalH10Submodule Ω)) hν
    (galerkinTemamForm_self_eq_zero hb hd1 hd3 _ uPrev) hstep
    (solenoidalOseenPicardMap_spec hb hd1 hd3 hν f uPrev)

/-- Fixed points of `solenoidalOseenPicardMap` coincide with weak steady Navier--Stokes solutions
on `solenoidalH10Submodule Ω`. -/
theorem solenoidalOseenPicardMap_fixed_iff_isWeakSteadyNSSolution {ν : ℝ} (hν : 0 < ν)
    (f : StrongDual ℝ (solenoidalH10Submodule Ω)) (u : solenoidalH10Submodule Ω) :
    solenoidalOseenPicardMap hb hd1 hd3 hν f u = u ↔
      IsWeakSteadyNSSolution (galerkinGradForm (solenoidalH10Submodule Ω))
        (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap u :=
  ⟨fun hfix ↦ by
    rw [isWeakSteadyNSSolution_iff_isOseenPicardStep_self]
    have hsp := solenoidalOseenPicardMap_spec hb hd1 hd3 hν f u
    rwa [hfix] at hsp,
   fun hsol ↦ (eq_solenoidalOseenPicardMap_of_isOseenPicardStep hb hd1 hd3 hν f
    (isWeakSteadyNSSolution_iff_isOseenPicardStep_self.mp hsol)).symm⟩

/-- Uniform energy stability `‖∇ g(u)‖ ≤ ν⁻¹ ‖f‖_{V'}` for `solenoidalOseenPicardMap`. -/
theorem formNorm_solenoidalOseenPicardMap_le {ν : ℝ} (hν : 0 < ν)
    (f : StrongDual ℝ (solenoidalH10Submodule Ω)) (uPrev : solenoidalH10Submodule Ω) :
    formNorm (galerkinGradForm (solenoidalH10Submodule Ω))
        (solenoidalOseenPicardMap hb hd1 hd3 hν f uPrev) ≤
      ν⁻¹ * dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap :=
  (exists_mul_norm_le_formNorm_velocityGradForm (Ω := Ω) hb).elim fun c hc_and ↦
    formNorm_le_dualFormNorm_of_isOseenPicardStep
      (isInnerProductForm_galerkinGradForm hb _) hν
      ⟨‖f‖ * c⁻¹, fun v ↦ ((Real.norm_eq_abs _).symm.trans_le (f.le_opNorm v)).trans
        ((mul_le_mul_of_nonneg_left
          (by rw [formNorm_galerkinGradForm_eq, le_inv_mul_iff₀ hc_and.1]; exact hc_and.2 v.val)
          (norm_nonneg f)).trans_eq (mul_assoc _ _ _).symm)⟩
      (galerkinTemamForm_self_eq_zero hb hd1 hd3 _ _ _)
      (solenoidalOseenPicardMap_spec hb hd1 hd3 hν f uPrev)

/-- Global Lipschitz contraction of `solenoidalOseenPicardMap` with constant
`κ = M ν⁻² ‖f‖_{V'}`. -/
theorem formNorm_solenoidalOseenPicardMap_sub_le {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : solenoidalH10Submodule Ω,
      |galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω) x y z| ≤
        M * formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) x *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) y *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) z)
    (f : StrongDual ℝ (solenoidalH10Submodule Ω)) (u₁ u₂ : solenoidalH10Submodule Ω) :
    formNorm (galerkinGradForm (solenoidalH10Submodule Ω))
        (solenoidalOseenPicardMap hb hd1 hd3 hν f u₁ -
          solenoidalOseenPicardMap hb hd1 hd3 hν f u₂) ≤
      oseenKappa M ν (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω)) f.toLinearMap) *
        formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) (u₁ - u₂) :=
  formNorm_sub_le_of_isOseenPicardStep (isInnerProductForm_galerkinGradForm hb _) hν hM
    (galerkinTemamForm_self_eq_zero hb hd1 hd3 _ u₁) hbBound
    (formNorm_solenoidalOseenPicardMap_le hb hd1 hd3 hν f u₂)
    (solenoidalOseenPicardMap_spec hb hd1 hd3 hν f u₁)
    (solenoidalOseenPicardMap_spec hb hd1 hd3 hν f u₂)

/-- **Small-data existence and uniqueness of a weak steady Navier--Stokes solution** on the
complete Hilbert space `solenoidalH10Submodule Ω`. -/
theorem existsUnique_solenoidalSteadyNS_of_kappa_lt_one {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : solenoidalH10Submodule Ω,
      |galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω) x y z| ≤
        M * formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) x *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) y *
          formNorm (galerkinGradForm (solenoidalH10Submodule Ω)) z)
    (f : StrongDual ℝ (solenoidalH10Submodule Ω))
    (hκ : oseenKappa M ν (dualFormNorm (galerkinGradForm (solenoidalH10Submodule Ω))
      f.toLinearMap) < 1) :
    ∃! u : solenoidalH10Submodule Ω, IsWeakSteadyNSSolution
      (galerkinGradForm (solenoidalH10Submodule Ω))
      (galerkinTemamForm hb hd1 hd3 (solenoidalH10Submodule Ω)) ν f.toLinearMap u :=
  (exists_mul_norm_le_formNorm_velocityGradForm (Ω := Ω) hb).elim fun _ hc_and ↦
    have := completeSpace_solenoidalH10Submodule (Ω := Ω)
    existsUnique_steadyNS_of_hilbert_picard
      (isInnerProductForm_galerkinGradForm hb (solenoidalH10Submodule Ω)) hc_and.1 hν hM
      (fun v ↦ by rw [formNorm_galerkinGradForm_eq, ← Submodule.norm_coe]; exact hc_and.2 v.val)
      (fun v ↦ by
        rw [formNorm_galerkinGradForm_eq, ← Submodule.norm_coe]
        exact formNorm_velocityGradForm_le_norm v.val)
      (galerkinTemamForm_self_eq_zero hb hd1 hd3 _) hbBound f
      (solenoidalOseenPicardMap hb hd1 hd3 hν f)
      (solenoidalOseenPicardMap_spec hb hd1 hd3 hν f) hκ
end SolenoidalOseen

/-- Canonical continuous divergence--pressure coupling `b(v, q) = -⟪div v, q⟫_{L²(Ω)}`. -/
def divPressureBilin (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    SobolevH10Vec Ω →L[ℝ] l2ZeroMeanSubmodule Ω →L[ℝ] ℝ :=
  mkBilinL (-((innerₗ _).compl₁₂ (sobolevDivH10L (Ω := Ω)).toLinearMap
    (l2ZeroMeanSubmodule Ω).subtype)) ‖sobolevDivH10L (Ω := Ω)‖ abs_divPressure_le

theorem divPressureBilin_def (v : SobolevH10Vec Ω) (q : l2ZeroMeanSubmodule Ω) :
    divPressureBilin Ω v q = -⟪sobolevDivH10L v, q.val⟫_ℝ := by exact mkBilinL_apply _ _ _ v q

@[simp, grind =]
theorem divPressureBilin_apply (v : SobolevH10Vec Ω) (q : l2ZeroMeanSubmodule Ω) :
    divPressureBilin Ω v q = -⟪sobolevDivH10L v, q.val⟫_ℝ := by exact mkBilinL_apply _ _ _ v q

section SaddlePoint
variable (Xh : Submodule ℝ (SobolevH10Vec Ω)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω))
/-- Discretely divergence-free subspace `{v ∈ Xh | ∀ q ∈ Qh, ⟪div v, q⟫_{L²} = 0}`. -/
def discretelyDivFreeSubmodule : Submodule ℝ Xh :=
  (divPressureBilin Ω).discreteConstraintKer Xh Qh

theorem discretelyDivFreeSubmodule_def :
    discretelyDivFreeSubmodule Xh Qh = (divPressureBilin Ω).discreteConstraintKer Xh Qh := by rfl

@[simp, grind =]
theorem mem_discretelyDivFreeSubmodule_iff (v : Xh) :
    v ∈ discretelyDivFreeSubmodule Xh Qh ↔
      ∀ q ∈ Qh, ⟪sobolevDivH10L v.val, q.val⟫_ℝ = 0 := by
  rw [discretelyDivFreeSubmodule_def,
    ContinuousLinearMap.mem_discreteConstraintKer_iff (b := divPressureBilin Ω)]
  simp only [divPressureBilin_apply, neg_eq_zero]

/-- Gradient-norm discrete Babuška--Brezzi (LBB) inf--sup condition on `(Xh, Qh)`. -/
def IsGradBabuskaBrezziWith (β : ℝ) : Prop :=
  0 < β ∧ ∀ q : Qh, β * ‖q‖ ≤
    sSup {r : ℝ | ∃ v : Xh, formNorm (velocityGradForm Ω) v.val ≤ 1 ∧
      r = |⟪sobolevDivH10L v.val, q.val.val⟫_ℝ|}

theorem isGradBabuskaBrezziWith_iff (β : ℝ) :
    IsGradBabuskaBrezziWith Xh Qh β ↔ 0 < β ∧ ∀ q : Qh, β * ‖q‖ ≤
      sSup {r : ℝ | ∃ v : Xh, formNorm (velocityGradForm Ω) v.val ≤ 1 ∧
        r = |⟪sobolevDivH10L v.val, q.val.val⟫_ℝ|} := by rfl
end SaddlePoint

private theorem exists_ne_zero_div_l2ZeroMean
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d)
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ∃ (u₀ : SobolevH10Vec Ω) (q₀ : l2ZeroMeanSubmodule Ω),
      u₀ ≠ 0 ∧ q₀ ≠ 0 ∧ q₀.val = sobolevDivH10L u₀ := by
  obtain ⟨u₀, hu₀⟩ := exists_not_mem_solenoidalH10Submodule hd1 hΩ
  rw [mem_solenoidalH10Submodule_iff] at hu₀
  refine ⟨u₀, ⟨sobolevDivH10L u₀, sobolevDivH10L_mem_l2ZeroMeanSubmodule hb u₀⟩,
    fun h ↦ hu₀ (by rw [h, map_zero]), Subtype.coe_ne_coe.mp hu₀, rfl⟩

section AbstractBabuskaBrezziHelpers

private theorem exists_span_singleton_babuskaBrezzi {V Q H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D : V →L[ℝ] H} {iota : Q →L[ℝ] H} (hiota : ∀ q : Q, ‖iota q‖ = ‖q‖)
    {gNorm : V → ℝ} (hg_pos : ∀ {v : V}, v ≠ 0 → 0 < gNorm v)
    (hg_smul : ∀ (r : ℝ) (v : V), gNorm (r • v) = |r| * gNorm v)
    {Cd : ℝ} (hCd : 0 ≤ Cd) (hD_le : ∀ v : V, ‖D v‖ ≤ Cd * gNorm v)
    {u₀ : V} {q₀ : Q} (hu₀ : u₀ ≠ 0) (hq₀ : q₀ ≠ 0) (hq_eq : iota q₀ = D u₀) :
    let Xh : Submodule ℝ V := ℝ ∙ u₀
    let Qh : Submodule ℝ Q := ℝ ∙ q₀
    ∃ β > 0, ∀ q : Qh, β * ‖q‖ ≤
      sSup {r : ℝ | ∃ v : Xh, gNorm v.val ≤ 1 ∧ r = |⟪D v.val, iota q.val⟫_ℝ|} := by
  intro Xh Qh
  have hG : 0 < gNorm u₀ := hg_pos hu₀
  have hqn : 0 < ‖q₀‖ := norm_pos_iff.mpr hq₀
  let v₁ : Xh := (gNorm u₀)⁻¹ • ⟨u₀, Submodule.mem_span_singleton_self u₀⟩
  have hv₁ : gNorm v₁.val ≤ 1 := by
    change gNorm ((gNorm u₀)⁻¹ • u₀) ≤ 1
    rw [hg_smul, abs_of_pos (inv_pos.mpr hG), inv_mul_cancel₀ hG.ne']
  set β := ‖q₀‖ / gNorm u₀
  refine ⟨β, div_pos hqn hG, fun q ↦ ?_⟩
  have hbdd : BddAbove {r : ℝ | ∃ v : Xh, gNorm v.val ≤ 1 ∧ r = |⟪D v.val, iota q.val⟫_ℝ|} := by
    refine ⟨Cd * ‖q‖, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    calc |⟪D v.val, iota q.val⟫_ℝ|
        ≤ ‖D v.val‖ * ‖iota q.val‖ := abs_real_inner_le_norm _ _
      _ ≤ (Cd * gNorm v.val) * ‖q‖ := by
          rw [hiota q.val, Submodule.norm_coe]
          exact mul_le_mul_of_nonneg_right (hD_le v.val) (norm_nonneg q)
      _ ≤ (Cd * 1) * ‖q‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hv hCd) (norm_nonneg q)
      _ = Cd * ‖q‖ := by rw [mul_one]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp q.property
  have hval : |⟪D v₁.val, iota q.val⟫_ℝ| = β * ‖q‖ := by
    have hq_iota : iota q.val = c • D u₀ := by
      have h1 : q.val = c • q₀ := hc.symm
      rw [h1, map_smul, hq_eq]
    have hnorm_q : ‖q‖ = |c| * ‖q₀‖ := by
      rw [← Submodule.norm_coe, ← hc, norm_smul, Real.norm_eq_abs]
    have hDu_norm : ‖D u₀‖ = ‖q₀‖ := by rw [← hq_eq, hiota]
    change |⟪D ((gNorm u₀)⁻¹ • u₀), iota q.val⟫_ℝ| = _
    rw [map_smul, hq_iota, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hDu_norm, hnorm_q, abs_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hG), abs_of_nonneg (sq_nonneg ‖q₀‖)]
    dsimp only [β]; ring
  exact le_csSup_of_le hbdd ⟨v₁, hv₁, rfl⟩ hval.symm.le

private theorem not_span_singleton_babuskaBrezzi {V Q H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D : V →L[ℝ] H} {iota : Q →L[ℝ] H} {gNorm : V → ℝ}
    {u_sol : V} {q₀ : Q} (hu_sol : D u_sol = 0) (hq₀ : q₀ ≠ 0)
    {β : ℝ} (hβ : 0 < β)
    (hinf : ∀ q : (ℝ ∙ q₀ : Submodule ℝ Q), β * ‖q‖ ≤
      sSup {r : ℝ | ∃ v : (ℝ ∙ u_sol : Submodule ℝ V),
        gNorm v.val ≤ 1 ∧ r = |⟪D v.val, iota q.val⟫_ℝ|}) : False := by
  let q : (ℝ ∙ q₀ : Submodule ℝ Q) := ⟨q₀, Submodule.mem_span_singleton_self q₀⟩
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr (Subtype.coe_ne_coe.mp hq₀)
  refine not_lt.mpr ((hinf q).trans <| sSup_le_zero_of_eq_zero _ _ fun v ↦ ?_) (mul_pos hβ hq_pos)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp v.property
  have hv1 : v.val = c • u_sol := hc.symm
  rw [hv1, map_smul, hu_sol, smul_zero, inner_zero_left]

private theorem existsUnique_pressure_of_oseen_abstract {X Q : Type*}
    [AddCommGroup X] [NormedAddCommGroup Q] [Module ℝ X]
    {A : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {B : X →ₗ[ℝ] X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {pair : X → Q → ℝ} {Z : Submodule ℝ X}
    {β ν M : ℝ} (hβ : 0 < β) (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : X, |B x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (hinf : ∀ q : Q, β * ‖q‖ ≤ sSup {r : ℝ | ∃ v : X, formNorm A v ≤ 1 ∧ r = |pair v q|})
    (hrec : ∀ (ℓ : X →ₗ[ℝ] ℝ), (∃ C : ℝ, ∀ v : X, |ℓ v| ≤ C * formNorm A v) →
      (∀ v ∈ Z, ℓ v = 0) →
      ∃! p : Q, (∀ v : X, -pair v p = ℓ v) ∧ β * ‖p‖ ≤ dualFormNorm A ℓ)
    (F : X →ₗ[ℝ] ℝ) (hF_bdd : ∃ C : ℝ, ∀ v : X, |F v| ≤ C * formNorm A v)
    {uPrev u : X} (hstep : ∀ v ∈ Z, ν * A u v + B uPrev u v = F v) :
    ∃! p : Q,
      (∀ v : X, ν * A u v + B uPrev u v - pair v p = F v) ∧
      ‖p‖ ≤ β⁻¹ * (dualFormNorm A F + ν * formNorm A u + M * formNorm A uPrev * formNorm A u) := by
  let ℓ : X →ₗ[ℝ] ℝ := F - ν • A u - B uPrev u
  have hℓ_eval (v : X) : ℓ v = F v - ν * A u v - B uPrev u v := by simp [ℓ]
  have hℓ_bound_val (v : X) : |ℓ v| ≤ (dualFormNorm A F + ν * formNorm A u +
      M * formNorm A uPrev * formNorm A u) * formNorm A v := by
    rw [hℓ_eval v]
    have hF := abs_apply_le_dualFormNorm_mul hA hF_bdd v
    have hAu := mul_le_mul_of_nonneg_left (abs_apply_le_formNorm_mul hA u v) hν.le
    have hbu := hbBound uPrev u v
    have h1 := abs_sub (F v - ν * A u v) (B uPrev u v)
    have h2 := abs_sub (F v) (ν * A u v)
    rw [abs_mul, abs_of_pos hν] at h2
    linarith
  have hnn : 0 ≤ dualFormNorm A F + ν * formNorm A u + M * formNorm A uPrev * formNorm A u :=
    add_nonneg (add_nonneg (dualFormNorm_nonneg A F) (mul_nonneg hν.le (formNorm_nonneg A u)))
      (mul_nonneg (mul_nonneg hM (formNorm_nonneg A uPrev)) (formNorm_nonneg A u))
  have hdual : dualFormNorm A ℓ ≤
      dualFormNorm A F + ν * formNorm A u + M * formNorm A uPrev * formNorm A u :=
    dualFormNorm_le_of_forall_le hnn hℓ_bound_val
  have hker : ∀ v ∈ Z, ℓ v = 0 := fun v hv ↦ by rw [hℓ_eval v, ← hstep v hv]; ring
  obtain ⟨p, ⟨hp_eq, hp_bd⟩, hp_uniq⟩ := hrec ℓ ⟨_, hℓ_bound_val⟩ hker
  refine ⟨p, ⟨fun v ↦ by linarith [hp_eq v, hℓ_eval v],
    (le_inv_mul_iff₀ hβ).mpr (hp_bd.trans hdual)⟩, fun p' ⟨hp'_eq, _⟩ ↦ ?_⟩
  have hp'_repr : ∀ v : X, -pair v p' = ℓ v := fun v ↦ by linarith [hp'_eq v, hℓ_eval v]
  have hp'_bd : β * ‖p'‖ ≤ dualFormNorm A ℓ := by
    have hset : {r : ℝ | ∃ v : X, formNorm A v ≤ 1 ∧ r = |pair v p'|} =
        {r : ℝ | ∃ v : X, formNorm A v ≤ 1 ∧ r = |ℓ v|} := by
      ext r; simp only [Set.mem_ofPred_eq]
      exact exists_congr fun v ↦ and_congr_right fun _ ↦ by rw [← hp'_repr v, abs_neg]
    rw [dualFormNorm_def, ← hset]; exact hinf p'
  exact hp_uniq p' ⟨hp'_repr, hp'_bd⟩

end AbstractBabuskaBrezziHelpers

/-- Nontrivial positive witness: on any nonempty bounded open set `Ω ⊆ ℝ^d` (`1 ≤ d`), there exist
nontrivial finite-dimensional subspaces `Xh ≤ H¹₀(Ω; ℝ^d)` and `Qh ≤ L²₀(Ω)` and `β > 0` satisfying
`IsGradBabuskaBrezziWith Xh Qh β`. -/
theorem exists_nontrivial_isGradBabuskaBrezziWith
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d)
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ∃ (Xh : Submodule ℝ (SobolevH10Vec Ω)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)),
      FiniteDimensional ℝ Xh ∧ FiniteDimensional ℝ Qh ∧ Nontrivial Xh ∧ Nontrivial Qh ∧
        ∃ β > 0, IsGradBabuskaBrezziWith Xh Qh β := by
  obtain ⟨u₀, q₀, hu₀, hq₀, hq_eq⟩ := exists_ne_zero_div_l2ZeroMean hb hd1 hΩ
  obtain ⟨β, hβ, hinf⟩ := exists_span_singleton_babuskaBrezzi
    (D := sobolevDivH10L (Ω := Ω)) (iota := (l2ZeroMeanSubmodule Ω).subtypeL)
    (fun q ↦ Submodule.norm_coe q)
    (fun {v} hv ↦ (formNorm_pos_iff (isInnerProductForm_velocityGradForm hb)).mpr hv)
    (fun r v ↦ formNorm_smul (velocityGradForm Ω) r v)
    (Real.sqrt_nonneg (d : ℝ)) norm_sobolevDivH10L_le_sqrt_dim_mul_grad hu₀ hq₀ hq_eq
  exact ⟨ℝ ∙ u₀, ℝ ∙ q₀, inferInstance, inferInstance,
    Submodule.nontrivial_span_singleton hu₀, Submodule.nontrivial_span_singleton hq₀,
    β, hβ, hβ, hinf⟩

/-- Substantive negative witness: on any nonempty bounded open set `Ω ⊆ ℝ^d` (`2 ≤ d`), there exist
nontrivial finite-dimensional subspaces `Xh ≤ H¹₀(Ω; ℝ^d)` and `Qh ≤ L²₀(Ω)` such that
`IsGradBabuskaBrezziWith Xh Qh β` fails for every `β > 0`. -/
theorem exists_nontrivial_not_isGradBabuskaBrezziWith
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd2 : 2 ≤ d)
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ∃ (Xh : Submodule ℝ (SobolevH10Vec Ω)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)),
      FiniteDimensional ℝ Xh ∧ FiniteDimensional ℝ Qh ∧ Nontrivial Xh ∧ Nontrivial Qh ∧
        ∀ {β : ℝ}, 0 < β → ¬ IsGradBabuskaBrezziWith Xh Qh β := by
  obtain ⟨u_sol, hu_ne, hu_sol⟩ := exists_ne_zero_mem_solenoidalH10Submodule hd2 hΩ
  obtain ⟨_, q₀, _, hq₀, _⟩ := exists_ne_zero_div_l2ZeroMean hb (by omega) hΩ
  refine ⟨ℝ ∙ u_sol, ℝ ∙ q₀, inferInstance, inferInstance,
    Submodule.nontrivial_span_singleton hu_ne, Submodule.nontrivial_span_singleton hq₀,
    fun {β} hβ ⟨_, hinf⟩ ↦ not_span_singleton_babuskaBrezzi
      (D := sobolevDivH10L (Ω := Ω)) (iota := (l2ZeroMeanSubmodule Ω).subtypeL)
      (gNorm := formNorm (velocityGradForm Ω))
      ((mem_solenoidalH10Submodule_iff u_sol).mp hu_sol) hq₀ hβ hinf⟩

/-- **Discrete Pressure Recovery under Gradient Babuška--Brezzi Inf--Sup**. -/
theorem existsUnique_pressure_of_isGradBabuskaBrezziWith
    {Xh : Submodule ℝ (SobolevH10Vec Ω)}
    {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)} [FiniteDimensional ℝ Qh]
    {β : ℝ} (hBB : IsGradBabuskaBrezziWith Xh Qh β) (ℓ : Xh →ₗ[ℝ] ℝ)
    (hℓ : ∀ v ∈ discretelyDivFreeSubmodule Xh Qh, ℓ v = 0) :
    ∃! p : Qh, (∀ v : Xh, -⟪sobolevDivH10L v.val, p.val.val⟫_ℝ = ℓ v) ∧
      β * ‖p‖ ≤ dualFormNorm (galerkinGradForm Xh) ℓ := by
  have h := existsUnique_repr_of_clm_infSup (divPressureBilin Ω)
    (galerkinGradForm Xh) (P := fun v : Xh ↦ formNorm (velocityGradForm Ω) v.val ≤ 1)
    (fun v ↦ (iff_of_eq (congrArg (· ≤ 1) (formNorm_galerkinGradForm_eq Xh v))).symm) hBB.1
    (fun q ↦ by
      have hset : {r : ℝ | ∃ v : Xh, formNorm (velocityGradForm Ω) v.val ≤ 1 ∧
          r = |divPressureBilin Ω v.val q.val|} =
        {r : ℝ | ∃ v : Xh, formNorm (velocityGradForm Ω) v.val ≤ 1 ∧
          r = |⟪sobolevDivH10L v.val, q.val.val⟫_ℝ|} := by
        ext r; simp only [Set.mem_ofPred_eq, divPressureBilin_apply, abs_neg]
      rw [hset]; exact hBB.2 q)
    (discretelyDivFreeSubmodule Xh Qh)
    (fun v ↦ (mem_discretelyDivFreeSubmodule_iff Xh Qh v).trans
      ⟨fun h q ↦ by rw [divPressureBilin_apply, neg_eq_zero]; exact h q.val q.property,
       fun h q hq ↦ by
         have h0 := h ⟨q, hq⟩; rwa [divPressureBilin_apply, neg_eq_zero] at h0⟩)
    ℓ hℓ
  obtain ⟨p, ⟨hp1, hp2⟩, huniq⟩ := h
  exact ⟨p, ⟨fun v ↦ by rw [← divPressureBilin_apply]; exact hp1 v, hp2⟩,
    fun p' ⟨hp'1, hp'2⟩ ↦ huniq p' ⟨fun v ↦ by rw [divPressureBilin_apply]; exact hp'1 v, hp'2⟩⟩

private theorem existsUnique_repr_of_subspace_complete_infSup {E' F' : Type*}
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
    {Xh : Submodule ℝ E'} {Qh : Submodule ℝ F'} [CompleteSpace Xh] [CompleteSpace Qh]
    (A : Xh →ₗ[ℝ] Xh →ₗ[ℝ] ℝ) (hA : IsInnerProductForm A)
    (hA_le : ∀ u v : Xh, |A u v| ≤ 1 * ‖u‖ * ‖v‖)
    {c : ℝ} (hc : 0 < c)
    (hlo : ∀ v : Xh, c * ‖v‖ ≤ formNorm A v) (hhi : ∀ v : Xh, formNorm A v ≤ ‖v‖)
    (b0 : E' →L[ℝ] F' →L[ℝ] ℝ) {D : E' →ₗ[ℝ] F' →ₗ[ℝ] ℝ}
    (hb0 : ∀ v q, b0 v q = -D v q)
    {β : ℝ} (hβ : 0 < β)
    (hinf0 : ∀ q : Qh, β * ‖q‖ ≤ sSup {r : ℝ | ∃ v : Xh, formNorm A v ≤ 1 ∧ r = |D v.val q.val|})
    (ℓ : Xh →ₗ[ℝ] ℝ) (hℓ_bdd : ∃ C : ℝ, ∀ v : Xh, |ℓ v| ≤ C * formNorm A v)
    (hℓ_ker : ∀ v : Xh, (∀ q : Qh, D v.val q.val = 0) → ℓ v = 0) :
    ∃! p : Qh, (∀ v : Xh, -D v.val p.val = ℓ v) ∧ β * ‖p‖ ≤ dualFormNorm A ℓ := by
  let aX : Xh →L[ℝ] Xh →L[ℝ] ℝ := mkBilinL A 1 hA_le
  let bXQ : Xh →L[ℝ] Qh →L[ℝ] ℝ := b0.bilinearComp Xh.subtypeL Qh.subtypeL
  have hbXQ_apply (v : Xh) (q : Qh) : bXQ v q = -D v.val q.val := hb0 v.val q.val
  have hfl_abs (q : Qh) (v : Xh) : |bXQ.toLinearMap₁₂.flip q v| = |D v.val q.val| := by
    change |bXQ v q| = |D v.val q.val|
    rw [hbXQ_apply, abs_neg]
  have hinf (q : Qh) : β * ‖q‖ ≤ dualFormNorm A (bXQ.toLinearMap₁₂.flip q) := by
    rw [dualFormNorm_def]
    have hset : {r : ℝ | ∃ v : Xh, formNorm A v ≤ 1 ∧ r = |D v.val q.val|} =
        {r : ℝ | ∃ v : Xh, formNorm A v ≤ 1 ∧ r = |bXQ.toLinearMap₁₂.flip q v|} := by
      ext r; simp only [Set.mem_ofPred_eq, hfl_abs]
    rw [← hset]; exact hinf0 q
  have hker (v : Xh) (hv : ∀ q : Qh, bXQ v q = 0) : ℓ v = 0 :=
    hℓ_ker v fun q ↦ by
      have h0 := hv q; rw [hbXQ_apply, neg_eq_zero] at h0; exact h0
  obtain ⟨p, ⟨hp1, hp2⟩, huniq⟩ :=
    existsUnique_repr_of_complete_infSup (a := aX) (b := bXQ) hA
      (fun u v ↦ mkBilinL_apply A 1 hA_le u v) hc hlo hhi hβ hinf hℓ_bdd hker
  exact ⟨p, ⟨fun v ↦ (hbXQ_apply v p).symm.trans (hp1 v), hp2⟩,
    fun p' ⟨hp'1, hp'2⟩ ↦ huniq p' ⟨fun v ↦ (hbXQ_apply v p').trans (hp'1 v), hp'2⟩⟩

private theorem mul_self_to_sq_rhs {β F ν M u : ℝ} :
    β⁻¹ * (F + ν * u + M * u * u) = β⁻¹ * (F + ν * u + M * u ^ 2) := by
  rw [sq, mul_assoc]

/-- **Closed Hilbert-Subspace Pressure Recovery under Gradient Babuška--Brezzi Inf--Sup**: on a
bounded open set `Ω ⊆ ℝ^d`, if `Xh ≤ H¹₀(Ω; ℝ^d)` and `Qh ≤ L²₀(Ω)` are closed Hilbert subspaces
satisfying `IsGradBabuskaBrezziWith Xh Qh β`, then every `galerkinGradForm Xh`-bounded functional
`ℓ : Xh →ₗ[ℝ] ℝ` vanishing on `discretelyDivFreeSubmodule Xh Qh` is uniquely represented by a
pressure `p : Qh` obeying `β * ‖p‖ ≤ dualFormNorm (galerkinGradForm Xh) ℓ`. -/
theorem existsUnique_pressure_of_isGradBabuskaBrezziWith_complete
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    [CompleteSpace Xh] [CompleteSpace Qh]
    {β : ℝ} (hBB : IsGradBabuskaBrezziWith Xh Qh β) (ℓ : Xh →ₗ[ℝ] ℝ)
    (hℓ_bdd : ∃ C : ℝ, ∀ v : Xh, |ℓ v| ≤ C * formNorm (galerkinGradForm Xh) v)
    (hℓ : ∀ v ∈ discretelyDivFreeSubmodule Xh Qh, ℓ v = 0) :
    ∃! p : Qh, (∀ v : Xh, -⟪sobolevDivH10L v.val, p.val.val⟫_ℝ = ℓ v) ∧
      β * ‖p‖ ≤ dualFormNorm (galerkinGradForm Xh) ℓ := by
  obtain ⟨c, hc, hcbd⟩ := exists_mul_norm_le_formNorm_velocityGradForm (Ω := Ω) hb
  let D : SobolevH10Vec Ω →ₗ[ℝ] l2ZeroMeanSubmodule Ω →ₗ[ℝ] ℝ :=
    (innerₗ _).compl₁₂ (sobolevDivH10L (Ω := Ω)).toLinearMap (l2ZeroMeanSubmodule Ω).subtype
  exact existsUnique_repr_of_subspace_complete_infSup (galerkinGradForm Xh)
    (isInnerProductForm_galerkinGradForm hb Xh) (abs_galerkinGradForm_le Xh) hc
    (fun v ↦ by rw [formNorm_galerkinGradForm_eq, ← Submodule.norm_coe]; exact hcbd v.val)
    (fun v ↦ by
      rw [formNorm_galerkinGradForm_eq, ← Submodule.norm_coe]
      exact formNorm_velocityGradForm_le_norm v.val)
    (divPressureBilin Ω) (D := D) (fun v q ↦ divPressureBilin_apply v q) hBB.1
    (fun q ↦ by
      have hset : {r : ℝ | ∃ v : Xh, formNorm (velocityGradForm Ω) v.val ≤ 1 ∧
          r = |⟪sobolevDivH10L v.val, q.val.val⟫_ℝ|} =
        {r : ℝ | ∃ v : Xh, formNorm (galerkinGradForm Xh) v ≤ 1 ∧ r = |D v.val q.val|} := by
        ext r
        exact exists_congr fun v ↦ and_congr_left fun _ ↦
          iff_of_eq (congrArg (· ≤ 1) (formNorm_galerkinGradForm_eq Xh v)).symm
      rw [← hset]; exact hBB.2 q)
    ℓ hℓ_bdd (fun v hv ↦ hℓ v ((mem_discretelyDivFreeSubmodule_iff Xh Qh v).mpr
      fun q hq ↦ hv ⟨q, hq⟩))

/-- **Mixed velocity--pressure Oseen--Picard recovery on closed Hilbert subspaces**: given `u ∈ Xh`
and `uPrev ∈ Xh` solving the solenoidal Oseen--Picard step against
`discretelyDivFreeSubmodule Xh Qh` for a gradient-bounded functional `F : Xh →ₗ[ℝ] ℝ`, there exists
a unique pressure `p ∈ Qh` solving the full mixed variational system with the explicit stability
bound `‖p‖ ≤ β⁻¹ * (‖F‖_{X'} + ν ‖∇u‖ + M ‖∇uPrev‖ ‖∇u‖)`. -/
theorem existsUnique_pressure_of_oseenPicard_complete
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    [CompleteSpace Xh] [CompleteSpace Qh]
    {β ν M : ℝ} (hBB : IsGradBabuskaBrezziWith Xh Qh β) (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Xh, |galerkinTemamForm hb hd1 hd3 Xh x y z| ≤
      M * formNorm (galerkinGradForm Xh) x * formNorm (galerkinGradForm Xh) y *
        formNorm (galerkinGradForm Xh) z)
    (F : Xh →ₗ[ℝ] ℝ)
    (hF_bdd : ∃ C : ℝ, ∀ v : Xh, |F v| ≤ C * formNorm (galerkinGradForm Xh) v)
    {uPrev u : Xh}
    (hstep : ∀ v ∈ discretelyDivFreeSubmodule Xh Qh,
      ν * galerkinGradForm Xh u v + galerkinTemamForm hb hd1 hd3 Xh uPrev u v = F v) :
    ∃! p : Qh,
      (∀ v : Xh, ν * galerkinGradForm Xh u v + galerkinTemamForm hb hd1 hd3 Xh uPrev u v -
          ⟪sobolevDivH10L v.val, p.val.val⟫_ℝ = F v) ∧
      ‖p‖ ≤ β⁻¹ * (dualFormNorm (galerkinGradForm Xh) F +
        ν * formNorm (galerkinGradForm Xh) u +
        M * formNorm (galerkinGradForm Xh) uPrev * formNorm (galerkinGradForm Xh) u) :=
  existsUnique_pressure_of_oseen_abstract
    (isInnerProductForm_galerkinGradForm hb Xh) hBB.1 hν hM hbBound
    (fun q ↦ by
      have hset : {r : ℝ | ∃ v : Xh, formNorm (velocityGradForm Ω) v.val ≤ 1 ∧
          r = |⟪sobolevDivH10L v.val, q.val.val⟫_ℝ|} =
        {r : ℝ | ∃ v : Xh, formNorm (galerkinGradForm Xh) v ≤ 1 ∧
          r = |⟪sobolevDivH10L v.val, q.val.val⟫_ℝ|} := by
        ext r
        exact exists_congr fun v ↦ and_congr_left fun _ ↦
          iff_of_eq (congrArg (· ≤ 1) (formNorm_galerkinGradForm_eq Xh v)).symm
      rw [← hset]; exact hBB.2 q)
    (fun ℓ hℓ_bdd hℓ ↦ existsUnique_pressure_of_isGradBabuskaBrezziWith_complete hb hBB ℓ
      hℓ_bdd hℓ)
    F hF_bdd hstep

private theorem existsUnique_add_conj_of_eq {α : Type*} {P : α → Prop} {Q : Prop}
    {a b : ℝ} {f : α → ℝ} (hab : a = b) (hQ : Q)
    (h : ∃! x : α, P x ∧ f x ≤ a) :
    ∃! x : α, P x ∧ Q ∧ f x ≤ b :=
  h.elim fun x ⟨hPx, hfx⟩ huniq ↦
    ⟨x, ⟨hPx, hQ, hfx.trans_eq hab⟩,
      fun y ⟨hPy, _, hfy⟩ ↦ huniq y ⟨hPy, hfy.trans_eq hab.symm⟩⟩

/-- **Mixed velocity--pressure steady Navier--Stokes recovery on closed Hilbert subspaces**:
specializing `existsUnique_pressure_of_oseenPicard_complete` to `uPrev = u`. -/
theorem existsUnique_pressure_of_steadyNS_complete
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    [CompleteSpace Xh] [CompleteSpace Qh]
    {β ν M : ℝ} (hBB : IsGradBabuskaBrezziWith Xh Qh β) (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Xh, |galerkinTemamForm hb hd1 hd3 Xh x y z| ≤
      M * formNorm (galerkinGradForm Xh) x * formNorm (galerkinGradForm Xh) y *
        formNorm (galerkinGradForm Xh) z)
    (F : Xh →ₗ[ℝ] ℝ)
    (hF_bdd : ∃ C : ℝ, ∀ v : Xh, |F v| ≤ C * formNorm (galerkinGradForm Xh) v)
    {u : Xh} (hu_div : u ∈ discretelyDivFreeSubmodule Xh Qh)
    (hsol : ∀ v ∈ discretelyDivFreeSubmodule Xh Qh,
      ν * galerkinGradForm Xh u v + galerkinTemamForm hb hd1 hd3 Xh u u v = F v) :
    ∃! p : Qh,
      (∀ v : Xh, ν * galerkinGradForm Xh u v + galerkinTemamForm hb hd1 hd3 Xh u u v -
          ⟪sobolevDivH10L v.val, p.val.val⟫_ℝ = F v) ∧
      (∀ q ∈ Qh, ⟪sobolevDivH10L u.val, q.val⟫_ℝ = 0) ∧
      ‖p‖ ≤ β⁻¹ * (dualFormNorm (galerkinGradForm Xh) F +
        ν * formNorm (galerkinGradForm Xh) u +
        M * formNorm (galerkinGradForm Xh) u ^ 2) :=
  existsUnique_add_conj_of_eq mul_self_to_sq_rhs
    ((mem_discretelyDivFreeSubmodule_iff Xh Qh u).mp hu_div)
    (existsUnique_pressure_of_oseenPicard_complete hb hd1 hd3 hBB hν hM hbBound F hF_bdd hsol)

end TauCeti.PDE
