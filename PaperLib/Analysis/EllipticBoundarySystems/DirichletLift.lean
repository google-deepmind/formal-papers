/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.ShearChart

import PaperLib.Analysis.PDE.SteadyNavierStokes.SobolevVelocity
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Assembly
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Contraction
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Examples
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Iterated
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Seminorm
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Interior Ball and Dirichlet Boundary Higher Elliptic Regularity Lifts

Proves local `H^{k+2}` Sobolev lifts for weak mixed Navier--Lamé solutions on interior balls
(`TauCeti.PDE.interior_ball_lame_lift`) and Dirichlet boundary charts
(`TauCeti.PDE.dirichlet_chart_lame_lift`) by reducing to `TauCeti.PDE.lame_model_higher_regularity`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal
open PaperLib.Analysis.PDE (lameShearCoeff contDiff_lameShearCoeff)

namespace TauCeti.PDE

/-! ### Section 3: Interior Ball and Dirichlet Chart Higher Regularity Lifts -/

section LocalLifts

variable {d k : ℕ}

private lemma sum4_mul_congr (A : Fin d → Fin d → Fin d → Fin d → ℝ)
    (P Q B : Fin d → Fin d → ℝ) (hPQ : ∀ a α, P a α = Q a α) :
    (∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d, A a α b β * P a α * B b β) =
    (∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d, A a α b β * Q a α * B b β) :=
  Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun α _ ↦
    Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun β _ ↦ by rw [hPQ a α]

private lemma interior_ball_test_fn {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hd0 : 0 < d) (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (G_N_lift : SobolevHkVec Ω (k + 1))
    (G_N : StrongDual ℝ (MixedDirichletH1Vec hd0 hLip ΓD))
    (hGN : ∀ v : MixedDirichletH1Vec hd0 hLip ΓD,
      G_N v = ⟪vecPartialBoundaryTraceL hd0 hLip ΓN
          (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_N_lift),
        vecPartialBoundaryTraceL hd0 hLip ΓN (v : SobolevH1Vec Ω)⟫_ℝ)
    {W : Opens (EuclideanSpace ℝ (Fin d))} (hWΩ : W ≤ Ω)
    (hHWΩ : modelDomain d false ⊓ W ≤ Ω)
    (φ : Fin d → 𝓓(W, ℝ)) :
    ∃ v : MixedDirichletH1Vec hd0 hLip ΓD,
      G_N v = 0 ∧
      (∀ a : Fin d, ∀ᵐ x ∂volume.restrict (Ω : Set _),
        x ∉ ((modelDomain d false ⊓ W : Opens _) : Set _) →
          W1p.gradient ((v : SobolevH1Vec Ω) a) x = 0) ∧
      (∀ a : Fin d, ∀ᵐ x ∂volume.restrict (Ω : Set _),
        x ∉ ((modelDomain d false ⊓ W : Opens _) : Set _) →
          W1p.value ((v : SobolevH1Vec Ω) a) x = 0) ∧
      (∀ a : Fin d,
        W1p.value (restrictVecH1 hHWΩ (v : SobolevH1Vec Ω) a)
          =ᵐ[volume.restrict ((modelDomain d false ⊓ W : Opens _) : Set _)]
            fun x ↦ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x) ∧
      (∀ a α : Fin d,
        (w1pPartialDerivL α (restrictVecH1 hHWΩ (v : SobolevH1Vec Ω) a) :
            EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict ((modelDomain d false ⊓ W : Opens _) : Set _)]
            fun x ↦ fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x
              (EuclideanSpace.single α 1)) := by
  let v0 : SobolevH10Vec Ω := WithLp.toLp 2 fun a : Fin d ↦
    W1p0.extendByZeroL hWΩ
      ⟨W1p.ofTestFunctionₗ volume W 2 (φ a), W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ a)⟩
  let v_val : SobolevH1Vec Ω := sobolevH10VecInclL v0
  let v : MixedDirichletH1Vec hd0 hLip ΓD :=
    ⟨v_val, sobolevH10VecInclL_mem_mixedDirichletSubmodule hd0 hLip ΓD v0⟩
  have hv_a : ∀ a : Fin d, v_val a =
      (W1p0.extendByZeroL hWΩ
        ⟨W1p.ofTestFunctionₗ volume W 2 (φ a),
          W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ a)⟩ : W1p volume Ω 2) :=
    fun a ↦ by simp [v_val, v0]
  have h1 : ∀ a : Fin d, W1p.restrictL hWΩ (v_val a) = W1p.ofTestFunctionₗ volume W 2 (φ a) :=
    fun a ↦ by
      rw [hv_a a]
      exact W1p0.restrictL_extendByZeroL hWΩ
        ⟨W1p.ofTestFunctionₗ volume W 2 (φ a), W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ a)⟩
  refine ⟨v, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hGN v, vecPartialBoundaryTraceL_sobolevH10VecInclL_eq_zero hd0 hLip ΓN v0, inner_zero_right]
  · intro a
    rw [modelDomain_false, hv_a a, W1p0.gradient_extendByZeroL]
    filter_upwards [coeFn_extendByZeroLpₗᵢ ℝ W.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr hWΩ)
      (W1p.gradient (W1p.ofTestFunctionₗ volume W 2 (φ a)))] with x hx hnot
    have hnotW : x ∉ (W : Set _) := fun hxW ↦ hnot ⟨trivial, hxW⟩
    rw [hx, indicator_of_notMem hnotW]
  · intro a
    rw [modelDomain_false, hv_a a, W1p0.value_extendByZeroL]
    filter_upwards [coeFn_extendByZeroLpₗᵢ ℝ W.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr hWΩ)
      (W1p.value (W1p.ofTestFunctionₗ volume W 2 (φ a)))] with x hx hnot
    have hnotW : x ∉ (W : Set _) := fun hxW ↦ hnot ⟨trivial, hxW⟩
    rw [hx, indicator_of_notMem hnotW]
  · intro a
    filter_upwards [W1p.value_restrictL_ae hHWΩ (v_val a),
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (inf_le_right : _ ≤ W))
        (W1p.value_restrictL_ae hWΩ (v_val a)),
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (inf_le_right : _ ≤ W))
        (W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) (φ a))] with x h2 h3 h4
    rw [restrictVecH1_apply, h2, ← h3, h1 a, h4]
  · intro a α
    filter_upwards [w1pPartialDerivL_apply_ae α (restrictVecH1 hHWΩ v_val a),
      W1p.gradient_restrictL_ae hHWΩ (v_val a),
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (inf_le_right : _ ≤ W))
        (W1p.gradient_restrictL_ae hWΩ (v_val a)),
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (inf_le_right : _ ≤ W))
        (w1pPartialDerivL_apply_ae α (W1p.ofTestFunctionₗ volume W 2 (φ a))),
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (inf_le_right : _ ≤ W))
        (w1pPartialDerivL_ofTestFunctionₗ_ae α (φ a))] with x h2 h3 h4 h5 h6
    rw [h2, restrictVecH1_apply, h3, ← h4, h1 a, ← h5, h6]

private lemma interior_ball_weak_sol {μ lam : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hd0 : 0 < d) (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (f : SobolevHkVec Ω k) (G_N_lift : SobolevHkVec Ω (k + 1))
    (G_N : StrongDual ℝ (MixedDirichletH1Vec hd0 hLip ΓD))
    (u : SobolevH1Vec Ω)
    (hGN : ∀ v : MixedDirichletH1Vec hd0 hLip ΓD,
      G_N v = ⟪vecPartialBoundaryTraceL hd0 hLip ΓN
          (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_N_lift),
        vecPartialBoundaryTraceL hd0 hLip ΓN (v : SobolevH1Vec Ω)⟫_ℝ)
    (hpde : ∀ v : MixedDirichletH1Vec hd0 hLip ΓD,
      isotropicElasticBilin μ lam u (v : SobolevH1Vec Ω) =
        ⟪sobolevHkVecCastLEL (Nat.zero_le k) f,
          sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ + G_N v)
    {W : Opens (EuclideanSpace ℝ (Fin d))} (hWΩ : W ≤ Ω)
    (hHWΩ : modelDomain d false ⊓ W ≤ Ω) :
    IsModelLameWeakSol hd0 false false μ lam (fun _ ↦ 0) W
      (fun a ↦ Wkp.restrictL hHWΩ k (f a)) (fun _ _ ↦ 0) (restrictVecH1 hHWΩ u) := by
  let fW : Fin d → Wkp volume (modelDomain d false ⊓ W) 2 k :=
    fun a ↦ Wkp.restrictL hHWΩ k (f a)
  let uW : SobolevH1Vec (modelDomain d false ⊓ W) := restrictVecH1 hHWΩ u
  refine (isModelLameWeakSol_iff ..).2 ⟨fun h ↦ Bool.noConfusion h, ?_⟩
  rw [modelTestDomain_false]
  intro φ
  obtain ⟨v, hGN0, hv_grad0, hv_val0, hv_res, hdv_res⟩ :=
    interior_ball_test_fn hd0 hLip G_N_lift G_N hGN hWΩ hHWΩ φ
  have heq := hpde v
  rw [hGN0, add_zero] at heq
  have hLHS : isotropicElasticBilin μ lam u (v : SobolevH1Vec Ω) =
      ∫ x in ((modelDomain d false ⊓ W : Opens _) : Set _),
        ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
          lameShearCoeff hd0 μ lam (fun _ ↦ 0) x a α b β *
            fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single α 1) *
            w1pPartialDerivL β (uW b) x := by
    rw [isotropicElasticBilin_eq_restrict hHWΩ μ lam u (v : SobolevH1Vec Ω) hv_grad0,
      isotropicElasticBilin_eq_lameShearCoeff_zero hd0 μ lam]
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun α ↦ hdv_res a α] with x hdv
    exact sum4_mul_congr (lameShearCoeff hd0 μ lam (fun _ ↦ 0) x) _ _
      (fun b β ↦ w1pPartialDerivL β (uW b) x) hdv
  have hRHS : ⟪sobolevHkVecCastLEL (Nat.zero_le k) f,
      sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ =
      ∫ x in ((modelDomain d false ⊓ W : Opens _) : Set _),
        (∑ a : Fin d, Wkp.value k (fW a) x * (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x +
          ∑ a : Fin d, ∑ α : Fin d,
            Wkp.value (k + 1) (0 : Wkp volume (modelDomain d false ⊓ W) 2 (k + 1)) x *
              fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x
                (EuclideanSpace.single α 1)) := by
    rw [inner_sobolevH1VecValueL_eq_restrict hHWΩ _ (v : SobolevH1Vec Ω) hv_val0]
    refine integral_congr_ae ?_
    have hf_eq : ∀ a : Fin d,
        (Wkp.value 0 (sobolevHkVecCastLEL (Nat.zero_le k) f a) :
            EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict ((modelDomain d false ⊓ W : Opens _) : Set _)]
            Wkp.value k (fW a) := fun a ↦ by
      rw [sobolevHkVecCastLEL_apply, value_wkpCastLEL (Nat.zero_le k) (f a)]
      exact (Wkp.value_restrictL_ae hHWΩ k (f a)).symm
    have hzero_ae :
        (Wkp.value (k + 1) (0 : Wkp volume (modelDomain d false ⊓ W) 2 (k + 1)) :
            EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict ((modelDomain d false ⊓ W : Opens _) : Set _)] 0 := by
      have hz : Wkp.value (k + 1) (0 : Wkp volume (modelDomain d false ⊓ W) 2 (k + 1)) = 0 := by
        rw [← Wkp.valueL_apply, map_zero]
      rw [hz]; exact Lp.coeFn_zero ..
    filter_upwards [ae_all_iff.mpr hf_eq, ae_all_iff.mpr hv_res, hzero_ae] with x hf' hv' hz'
    have hsum0 : (∑ a : Fin d, ∑ α : Fin d,
        Wkp.value (k + 1) (0 : Wkp volume (modelDomain d false ⊓ W) 2 (k + 1)) x *
          fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single α 1)) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun α _ ↦ by
        rw [hz', Pi.zero_apply, zero_mul]
    rw [hsum0, add_zero]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [hf' a, hv' a]
  exact hLHS.symm.trans (heq.trans hRHS)

/-- Interior local `H^{k+2}` lift around any interior point `x₀ ∈ Ω`. -/
theorem interior_ball_lame_lift {γ μ lam : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsSeparatedBoundaryPartition (k + 2) γ (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD ΓN)
    (hμ : 0 < μ) (hbulk : 0 < 2 * μ + (d : ℝ) * lam)
    (f : SobolevHkVec Ω k) (G_N_lift : SobolevHkVec Ω (k + 1))
    (G_N : StrongDual ℝ (MixedDirichletH1Vec
      (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
      hP.isBoundedLipschitzDomain ΓD))
    (u : SobolevH1Vec Ω)
    (hGN : ∀ v : MixedDirichletH1Vec
        (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
        hP.isBoundedLipschitzDomain ΓD,
      G_N v = ⟪vecPartialBoundaryTraceL
          (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
          hP.isBoundedLipschitzDomain ΓN
          (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_N_lift),
        vecPartialBoundaryTraceL
          (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
          hP.isBoundedLipschitzDomain ΓN (v : SobolevH1Vec Ω)⟫_ℝ)
    (hpde : ∀ v : MixedDirichletH1Vec
        (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
        hP.isBoundedLipschitzDomain ΓD,
      isotropicElasticBilin μ lam u (v : SobolevH1Vec Ω) =
        ⟪sobolevHkVecCastLEL (Nat.zero_le k) f,
          sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ + G_N v)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ V : Opens (EuclideanSpace ℝ (Fin d)), x₀ ∈ (V : Set (EuclideanSpace ℝ (Fin d))) ∧
      ∃ U : SobolevHkVec (Ω ⊓ V) (k + 2),
        sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U =
          restrictVecH1 (inf_le_left : Ω ⊓ V ≤ Ω) u := by
  have hd : 2 ≤ d := hP.isBoundedCkHolderDomain.two_le_dim
  have hd0 : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hd
  have hLip := hP.isBoundedLipschitzDomain
  obtain ⟨r, hr0, hrΩ⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
  let R : ℝ := r / 2
  have hR0 : 0 < R := half_pos hr0
  have hR : R < r := half_lt_self hr0
  have hWΩ : ballOpens x₀ R ≤ Ω := fun x hx ↦ hrΩ (by
    change x ∈ ball x₀ R at hx; rw [mem_ball] at hx ⊢; linarith)
  let W := ballOpens x₀ R
  let V := ballOpens x₀ (R / 2)
  have hVW : closure (V : Set (EuclideanSpace ℝ (Fin d))) ⊆ (W : Set _) :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))
  have hV_comp : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin d)))) :=
    (isCompact_closedBall x₀ (R / 2)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  have hHWΩ : modelDomain d false ⊓ W ≤ Ω := inf_le_right.trans hWΩ
  let fW : Fin d → Wkp volume (modelDomain d false ⊓ W) 2 k :=
    fun a ↦ Wkp.restrictL hHWΩ k (f a)
  let uW : SobolevH1Vec (modelDomain d false ⊓ W) := restrictVecH1 hHWΩ u
  have hsol : IsModelLameWeakSol hd0 false false μ lam (fun _ ↦ 0) W fW (fun _ _ ↦ 0) uW :=
    interior_ball_weak_sol hd0 hLip f G_N_lift G_N u hGN hpde hWΩ hHWΩ
  obtain ⟨U_V, hU_V⟩ := lame_model_higher_regularity hd k false false hμ hbulk
    (contDiff_const : ContDiff ℝ (k + 2 : ℕ) (fun _ : EuclideanSpace ℝ (Fin (d - 1)) ↦ (0 : ℝ)))
    hV_comp hVW fW (fun _ _ ↦ 0) uW hsol
  have hleV : Ω ⊓ V ≤ modelDomain d false ⊓ V := by
    rw [modelDomain_false]; exact inf_le_inf le_top le_rfl
  refine ⟨V, mem_ball_self (half_pos hR0), restrictVecHk (k + 2) hleV U_V, ?_⟩
  rw [sobolevHkVecCastLEL_restrictVecHk (show 1 ≤ k + 2 by omega), hU_V]
  refine PiLp.ext fun a ↦ W1p.ext_value (Lp.ext ?_)
  filter_upwards [W1p.value_restrictL_ae hleV
      (W1p.restrictL (inf_le_inf_left _ (subset_closure.trans hVW)) (uW a)),
    ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hleV)
      (W1p.value_restrictL_ae (inf_le_inf_left _ (subset_closure.trans hVW)) (uW a)),
    ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.mpr (hleV.trans
        (inf_le_inf_left _ (subset_closure.trans hVW))))
      (W1p.value_restrictL_ae hHWΩ (u a)),
    W1p.value_restrictL_ae (inf_le_left : Ω ⊓ V ≤ Ω) (u a)] with x h1 h2 h3 h4
  simp only [uW, restrictVecH1_apply] at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4]

private lemma dirichlet_pullback_cutoff_mem_w1p0 {γ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hd0 : 0 < d) (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hP : IsSeparatedBoundaryPartition (k + 2) γ (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD ΓN)
    (C : BoundaryGraphChart d) {r_b r_sep M : ℝ} (hM0 : 0 ≤ M) (hrb_sep : r_b ≤ r_sep)
    (hr_sep : ∀ x ∈ ball C.center r_sep, x ∉ ΓN)
    (hcd1 : ContDiff ℝ (1 : ℕ) C.profile)
    (hM1 : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)), ‖iteratedFDeriv ℝ 1 C.profile y'‖ ≤ M)
    (W_flat : Opens (EuclideanSpace ℝ (Fin d)))
    (hpre_Ny :
      ((chartDomainMid C Ω ⊓ chartMidOpen hd0 C hcd1.continuous W_flat : Opens _) : Set _) =
        chartAffineIsometry C ⁻¹'
          ((Ω ⊓ chartPreOpen hd0 C hcd1.continuous W_flat : Opens _) : Set _))
    (hpre_H : ((modelDomain d true ⊓ W_flat : Opens _) : Set _) =
      shearFwd C.profile ⁻¹'
        ((chartDomainMid C Ω ⊓ chartMidOpen hd0 C hcd1.continuous W_flat : Opens _) : Set _))
    (hcl_Nx : closure (chartPreOpen hd0 C hcd1.continuous W_flat : Set _) ⊆ ball C.center r_b)
    (w : SobolevH1Vec Ω) (hwD : w ∈ mixedDirichletSubmodule hd0 hLip ΓD)
    (w_flat : SobolevH1Vec (modelDomain d true ⊓ W_flat))
    (hw_flat : w_flat = pullVecShearW1p hd0 hM0 hcd1 hM1
      (hpre_H ▸ mapsTo_preimage (shearFwd C.profile) _)
      (pullVecAffineL (chartAffineIsometry C) hpre_Ny (restrictVecH1 inf_le_left w)))
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχW : tsupport χ ⊆ (W_flat : Set (EuclideanSpace ℝ (Fin d)))) (a : Fin d) :
    ∃ w_ext : W1p volume (modelDomain d true) 2,
      w_ext ∈ w1p0Submodule volume (modelDomain d true) 2 ∧
      (W1p.value w_ext : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (modelDomain d true : Set _)]
          ((modelDomain d true ⊓ W_flat : Opens _) : Set _).indicator
            (fun z ↦ χ z * W1p.value (w_flat a) z) := by
  let g := chartAffineIsometry C
  let hψ := hcd1.continuous
  let H := modelDomain d true
  let N_y := chartDomainMid C Ω ⊓ chartMidOpen hd0 C hψ W_flat
  let N_x := Ω ⊓ chartPreOpen hd0 C hψ W_flat
  let w_mid : SobolevH1Vec N_y := pullVecAffineL g hpre_Ny (restrictVecH1 inf_le_left w)
  let K_x : Set (EuclideanSpace ℝ (Fin d)) := g '' (shearFwd C.profile '' tsupport χ)
  have hKx_comp : IsCompact K_x := by
    have heq : shearFwd C.profile = ⇑(shearFwdHomeomorph hd0 hψ) :=
      funext fun z ↦ (shearFwdHomeomorph_apply hd0 hψ z).symm
    change IsCompact (g '' (shearFwd C.profile '' tsupport χ))
    rw [heq]
    exact (hχc.isCompact.image (shearFwdHomeomorph hd0 hψ).continuous).image g.continuous
  have hKx_sub : K_x ⊆ (chartPreOpen hd0 C hψ W_flat : Set _) := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [coe_chartPreOpen, mem_preimage, coe_chartMidOpen, mem_preimage, g.symm_apply_apply,
      shearInv_shearFwd hd0]
    exact hχW hz
  obtain ⟨θ, Mθ, hθ, _, hθ1, hθc, hθs, hMθ, hθM, hθgM⟩ :=
    hKx_comp.exists_contDiff_cutoff_with_bounds (chartPreOpen hd0 C hψ W_flat).isOpen hKx_sub
  have hθw_mem : ∀ b : Fin d,
      W1p.contDiffSMul θ hθ hMθ (fun x _ ↦ hθM x) (fun x _ ↦ hθgM x) (w b) ∈
        w1p0Submodule volume Ω 2 := fun b ↦ by
    rw [mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero hd0 hLip]
    refine Lp.eq_zero_iff_ae_eq_zero.mpr ?_
    have htr_D : ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))),
        x ∈ ΓD → frontierTraceEuclidL hd0 hLip (w b) x = 0 := by
      have hwD_b : partialBoundaryTraceL hd0 hLip ΓD (w b) = 0 := by
        simpa [vecPartialBoundaryTraceL_apply] using
          congrArg (fun q ↦ q b) ((mem_mixedDirichletSubmodule_iff hd0 hLip ΓD w).mp hwD)
      have hae := (partialBoundaryTraceL_ae_eq hd0 hLip ΓD (w b)).symm.trans
        (Lp.eq_zero_iff_ae_eq_zero.mp hwD_b)
      exact (ae_restrict_iff' hP.isClosed_dirichlet.measurableSet).mp hae
    have hfr_mem : ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))),
        x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [euclideanSurfaceMeasure_def]
      exact ae_restrict_mem isClosed_frontier.measurableSet
    filter_upwards [frontierTraceEuclidL_contDiffSMul_ae hd0 hLip hθ hMθ
        (fun x _ ↦ hθM x) (fun x _ ↦ hθgM x) (w b), htr_D, hfr_mem] with x h1 h2 hfr
    rw [h1, Pi.zero_apply]
    rw [← hP.union_eq_frontier] at hfr
    rcases hfr with hxD | hxN
    · rw [h2 hxD, mul_zero]
    · have hxnot : x ∉ tsupport θ := fun hxt ↦ by
        have hxb : x ∈ ball C.center r_sep :=
          (Metric.ball_subset_ball hrb_sep) (hcl_Nx (subset_closure (hθs hxt)))
        exact hr_sep x hxb hxN
      rw [image_eq_zero_of_notMem_tsupport hxnot, zero_mul]
  have hθw_Nx : ∀ b : Fin d,
      W1p.restrictL (inf_le_left : N_x ≤ Ω)
        (W1p.contDiffSMul θ hθ hMθ (fun x _ ↦ hθM x) (fun x _ ↦ hθgM x) (w b)) ∈
        w1p0Submodule volume N_x 2 := fun b ↦ by
    refine W1p.restrictL_mem_w1p0Submodule_of_isCompact hθc.isCompact hθs (hθw_mem b) ?_
    filter_upwards [W1p.value_contDiffSMul_ae hθ hMθ
      (fun x _ ↦ hθM x) (fun x _ ↦ hθgM x) (w b)] with x hx hnot
    rw [hx, image_eq_zero_of_notMem_tsupport hnot, zero_smul]
  let wθ_Nx : SobolevH1Vec N_x := WithLp.toLp 2 fun b : Fin d ↦
    W1p.restrictL (inf_le_left : N_x ≤ Ω)
      (W1p.contDiffSMul θ hθ hMθ (fun x _ ↦ hθM x) (fun x _ ↦ hθgM x) (w b))
  let wθ_mid : SobolevH1Vec N_y := pullVecAffineL g hpre_Ny wθ_Nx
  have hwθ_mid0 : wθ_mid a ∈ w1p0Submodule volume N_y 2 :=
    pullVecAffineL_mem_w1p0 g hpre_Ny hθw_Nx a
  let hcov1 := isChangeOfVariables_shearFwd hd0 le_rfl hM0 hcd1
    (fun i hi hin y' ↦ by obtain rfl : i = 1 := (by omega); exact hM1 y')
    (hpre_H ▸ mapsTo_preimage (shearFwd C.profile) _)
  let z_a : W1p volume (H ⊓ W_flat) 2 :=
    W1p.compL (shearFwd C.profile) (by simp) hcov1.differentiableOn hcov1.injOn hcov1.mapsTo
      (fun z hz ↦ hcov1.norm_fderiv_le z hz) hcov1.pos hcov1.le_abs_det (wθ_mid a)
  have hz_a0 : z_a ∈ w1p0Submodule volume (H ⊓ W_flat) 2 :=
    W1p.compL_mem_w1p0Submodule (shearFwd C.profile) (by simp) hcov1.differentiableOn
      hcov1.injOn hcov1.mapsTo (fun z hz ↦ hcov1.norm_fderiv_le z hz) hcov1.pos
      hcov1.le_abs_det (isProperMap_shearFwd hd0 hψ) hpre_H hwθ_mid0
  obtain ⟨Mχ, hMχ, hχM, hχgM⟩ := (hχ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hχc
  let z_χ : W1p volume (H ⊓ W_flat) 2 :=
    W1p.contDiffSMul χ hχ hMχ (fun z _ ↦ hχM z) (fun z _ ↦ hχgM z) z_a
  have hz_χ0 : z_χ ∈ w1p0Submodule volume (H ⊓ W_flat) 2 :=
    W1p.contDiffSMul_mem_w1p0Submodule hχ hMχ (fun z _ ↦ hχM z) (fun z _ ↦ hχgM z) hz_a0
  let w_out := W1p0.extendByZeroL (inf_le_left : H ⊓ W_flat ≤ H) ⟨z_χ, hz_χ0⟩
  refine ⟨(w_out : W1p volume H 2), w_out.property, ?_⟩
  have hmp_g : MeasurePreserving g (volume.restrict (N_y : Set _))
      (volume.restrict (N_x : Set _)) := by
    have h1 := g.measurePreserving.restrict_preimage N_x.isOpen.measurableSet
    rwa [← hpre_Ny] at h1
  have hmp_s : MeasurePreserving (shearFwd C.profile)
      (volume.restrict ((H ⊓ W_flat : Opens _) : Set _))
      (volume.restrict (N_y : Set _)) := by
    have h1 := (measurePreserving_shearFwd hd0 hψ).restrict_preimage N_y.isOpen.measurableSet
    rwa [← hpre_H] at h1
  have hza_ae : (W1p.value z_a : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict ((H ⊓ W_flat : Opens _) : Set _)]
        fun z ↦ θ (g (shearFwd C.profile z)) * W1p.value (w_flat a) z := by
    have hmid_ae : (W1p.value (wθ_mid a) : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (N_y : Set _)]
          fun y ↦ θ (g y) * W1p.value (w_mid a) y := by
      filter_upwards [pullVecAffineL_value_ae g hpre_Ny wθ_Nx a,
        pullVecAffineL_value_ae g hpre_Ny (restrictVecH1 inf_le_left w) a,
        ae_all_iff.mpr fun b ↦ hmp_g.quasiMeasurePreserving.ae
          (W1p.value_restrictL_ae (inf_le_left : N_x ≤ Ω)
            (W1p.contDiffSMul θ hθ hMθ (fun x _ ↦ hθM x) (fun x _ ↦ hθgM x) (w b))),
        ae_all_iff.mpr fun b ↦ hmp_g.quasiMeasurePreserving.ae
          (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr inf_le_left)
            (W1p.value_contDiffSMul_ae hθ hMθ (fun x _ ↦ hθM x) (fun x _ ↦ hθgM x) (w b))),
        ae_all_iff.mpr fun b ↦ hmp_g.quasiMeasurePreserving.ae
          (W1p.value_restrictL_ae (inf_le_left : N_x ≤ Ω) (w b))]
        with y h1 h2 h3 h4 h5
      rw [h1, h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [wθ_Nx, restrictVecH1_apply] at h3 h5 ⊢
      rw [h3 b, h4 b, smul_eq_mul, h5 b]; ring
    filter_upwards [W1p.value_compL_ae (shearFwd C.profile) (by simp) _ _ _ _ _ _ (wθ_mid a),
      W1p.value_compL_ae (shearFwd C.profile) (by simp) _ _ _ _ _ _ (w_mid a),
      hmp_s.quasiMeasurePreserving.ae hmid_ae] with z h1 h2 h3
    rw [h1, h3, hw_flat, pullVecShearW1p_apply, h2]
  have hzχ_ae : (W1p.value z_χ : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict ((H ⊓ W_flat : Opens _) : Set _)]
        fun z ↦ χ z * W1p.value (w_flat a) z := by
    filter_upwards [W1p.value_contDiffSMul_ae hχ hMχ (fun z _ ↦ hχM z) (fun z _ ↦ hχgM z) z_a,
      hza_ae] with z h1 h2
    rw [h1, smul_eq_mul, h2]
    by_cases hzχ : z ∈ tsupport χ
    · have hmem : g (shearFwd C.profile z) ∈ K_x := ⟨shearFwd C.profile z, ⟨z, hzχ, rfl⟩, rfl⟩
      have hθeq : θ (g (shearFwd C.profile z)) = 1 := interior_subset (hθ1 hmem)
      rw [hθeq, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hzχ, zero_mul, zero_mul]
  have h_ind := (ae_restrict_iff' (H ⊓ W_flat).isOpen.measurableSet).mp hzχ_ae
  have hw_ext := W1p0.value_extendByZeroL (inf_le_left : H ⊓ W_flat ≤ H) ⟨z_χ, hz_χ0⟩
  filter_upwards [hw_ext ▸
      coeFn_extendByZeroLpₗᵢ ℝ (H ⊓ W_flat).isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr (inf_le_left : H ⊓ W_flat ≤ H)) (W1p.value z_χ),
    ae_restrict_of_ae h_ind] with z h1 h2
  change W1p.value (W1p0.extendByZeroL (inf_le_left : H ⊓ W_flat ≤ H) ⟨z_χ, hz_χ0⟩ :
    W1p volume H 2) z = _
  rw [h1]
  by_cases hzU : z ∈ ((H ⊓ W_flat : Opens _) : Set _)
  · rw [indicator_of_mem hzU, indicator_of_mem hzU, h2 hzU]
  · rw [indicator_of_notMem hzU, indicator_of_notMem hzU]

private lemma dirichlet_chart_exists_F_D {μ lam : ℝ} (hd0 : 0 < d)
    (C : BoundaryGraphChart d) (hcd : ContDiff ℝ ((k + 2 : ℕ) : WithTop ℕ∞) C.profile)
    (W_flat : Opens (EuclideanSpace ℝ (Fin d)))
    (hHW_comp : IsCompact (closure ((modelDomain d true ⊓ W_flat :
      Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))))
    (U_D_flat_wkp : SobolevHkVec (modelDomain d true ⊓ W_flat) (k + 2)) :
    ∀ a α : Fin d, ∃ F_aα : Wkp volume (modelDomain d true ⊓ W_flat) 2 (k + 1),
      (Wkp.value (k + 1) F_aα : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict ((modelDomain d true ⊓ W_flat : Opens _) : Set _)]
          fun z ↦ -(∑ b : Fin d, ∑ β : Fin d,
            lameShearCoeff hd0 μ lam C.profile z a α b β *
              w1pPartialDerivL β
                (sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U_D_flat_wkp b) z) := by
  let H := modelDomain d true
  have hdU : ∀ b β : Fin d, ∃ D : Wkp volume (H ⊓ W_flat) 2 (k + 1),
      (Wkp.value (k + 1) D : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict ((H ⊓ W_flat : Opens _) : Set _)]
          w1pPartialDerivL β (sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U_D_flat_wkp b) := by
    intro b β
    obtain ⟨D, hD⟩ := Wkp.exists_hasWeakLineDerivOn_value (k + 1) (U_D_flat_wkp b)
      (EuclideanSpace.single β (1 : ℝ))
    refine ⟨D, ?_⟩
    have hbase := (W1p.hasWeakFDerivOn
      (sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U_D_flat_wkp b)).hasWeakLineDerivOn
        (EuclideanSpace.single β (1 : ℝ))
    have hv : W1p.value (sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U_D_flat_wkp b) =
        Wkp.value (k + 2) (U_D_flat_wkp b) := by
      rw [sobolevHkVecCastLEL_apply]
      have h1 := value_wkpCastLEL (show 1 ≤ k + 2 by omega) (U_D_flat_wkp b)
      rwa [Wkp.value_one] at h1
    rw [hv] at hbase
    filter_upwards [hD.ae_eq hbase,
      w1pPartialDerivL_apply_ae β
        (sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U_D_flat_wkp b)] with z h1 h2
    rw [h1, h2, innerSL_apply_apply]
  intro a α
  have hterm : ∀ b β : Fin d, ∃ T : Wkp volume (H ⊓ W_flat) 2 (k + 1),
      (Wkp.value (k + 1) T : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict ((H ⊓ W_flat : Opens _) : Set _)]
          fun z ↦ lameShearCoeff hd0 μ lam C.profile z a α b β *
            w1pPartialDerivL β
              (sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U_D_flat_wkp b) z := by
    intro b β
    obtain ⟨D, hD⟩ := hdU b β
    have hA_cd : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞)
        (fun z ↦ lameShearCoeff hd0 μ lam C.profile z a α b β) :=
      contDiff_lameShearCoeff hd0 μ lam (n := k + 1) hcd a α b β
    obtain ⟨T, hT⟩ := exists_wkp_value_ae_eq_mul_of_contDiff_nat hHW_comp (k + 1) hA_cd D
    refine ⟨T, ?_⟩
    filter_upwards [hT, hD] with z h1 h2
    rw [h1, h2]
  choose T hT using hterm
  refine ⟨-(∑ b : Fin d, ∑ β : Fin d, T b β), ?_⟩
  have hneg : Wkp.value (k + 1) (-(∑ b : Fin d, ∑ β : Fin d, T b β)) =
      -(Wkp.value (k + 1) (∑ b : Fin d, ∑ β : Fin d, T b β)) := by
    rw [← Wkp.valueL_apply, map_neg, Wkp.valueL_apply]
  rw [hneg]
  filter_upwards [Lp.coeFn_neg (Wkp.value (k + 1) (∑ b : Fin d, ∑ β : Fin d, T b β)),
    wkp_value_sum_ae (fun b : Fin d ↦ ∑ β : Fin d, T b β),
    ae_all_iff.mpr fun b ↦ wkp_value_sum_ae (fun β : Fin d ↦ T b β),
    ae_all_iff.mpr fun b ↦ ae_all_iff.mpr fun β ↦ hT b β] with z h1 h2 h3 h4
  rw [h1, Pi.neg_apply, h2]
  congr 1
  exact Finset.sum_congr rfl fun b _ ↦ by
    rw [h3 b]
    exact Finset.sum_congr rfl fun β _ ↦ h4 b β

private lemma dirichlet_chart_build_test
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hd0 : 0 < d) (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (C : BoundaryGraphChart d) {M : ℝ} (hM0 : 0 ≤ M)
    (hcd : ContDiff ℝ ((k + 2 : ℕ) : WithTop ℕ∞) C.profile)
    (hbd : ∀ j, j ≤ k + 2 → ∀ y' : EuclideanSpace ℝ (Fin (d - 1)),
      ‖iteratedFDeriv ℝ j C.profile y'‖ ≤ M)
    (W_flat : Opens (EuclideanSpace ℝ (Fin d)))
    (hpre_Ny :
      ((chartDomainMid C Ω ⊓ chartMidOpen hd0 C hcd.continuous W_flat : Opens _) : Set _) =
        chartAffineIsometry C ⁻¹'
          ((Ω ⊓ chartPreOpen hd0 C hcd.continuous W_flat : Opens _) : Set _))
    (hpre_Nx :
      ((Ω ⊓ chartPreOpen hd0 C hcd.continuous W_flat : Opens _) : Set _) =
        (chartAffineIsometry C).symm ⁻¹'
          ((chartDomainMid C Ω ⊓ chartMidOpen hd0 C hcd.continuous W_flat : Opens _) : Set _))
    (hpre_H : ((modelDomain d true ⊓ W_flat : Opens _) : Set _) =
      shearFwd C.profile ⁻¹'
        ((chartDomainMid C Ω ⊓ chartMidOpen hd0 C hcd.continuous W_flat : Opens _) : Set _))
    (hpre_Ny_inv :
      ((chartDomainMid C Ω ⊓ chartMidOpen hd0 C hcd.continuous W_flat : Opens _) : Set _) =
        shearInv C.profile ⁻¹' ((modelDomain d true ⊓ W_flat : Opens _) : Set _))
    (G_N_lift : SobolevHkVec Ω (k + 1))
    (G_N : StrongDual ℝ (MixedDirichletH1Vec hd0 hLip ΓD))
    (hGN : ∀ v : MixedDirichletH1Vec hd0 hLip ΓD,
      G_N v = ⟪vecPartialBoundaryTraceL hd0 hLip ΓN
          (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_N_lift),
        vecPartialBoundaryTraceL hd0 hLip ΓN (v : SobolevH1Vec Ω)⟫_ℝ)
    (φ : Fin d → 𝓓(modelDomain d true ⊓ W_flat, ℝ)) :
    ∃ v : MixedDirichletH1Vec hd0 hLip ΓD,
      G_N v = 0 ∧
      (∀ a : Fin d, ∀ᵐ x ∂volume.restrict (Ω : Set _),
        x ∉ ((Ω ⊓ chartPreOpen hd0 C hcd.continuous W_flat : Opens _) : Set _) →
          W1p.gradient ((v : SobolevH1Vec Ω) a) x = 0) ∧
      (∀ a : Fin d, ∀ᵐ x ∂volume.restrict (Ω : Set _),
        x ∉ ((Ω ⊓ chartPreOpen hd0 C hcd.continuous W_flat : Opens _) : Set _) →
          W1p.value ((v : SobolevH1Vec Ω) a) x = 0) ∧
      pullVecShearW1p hd0 hM0
        (hcd.of_le (by exact_mod_cast (show 1 ≤ k + 2 by omega))) (hbd 1 (by omega))
        (hpre_H ▸ mapsTo_preimage (shearFwd C.profile) _)
        (pullVecAffineL (chartAffineIsometry C) hpre_Ny
          (restrictVecH1 (inf_le_left : Ω ⊓ chartPreOpen hd0 C hcd.continuous W_flat ≤ Ω)
            (v : SobolevH1Vec Ω))) =
        WithLp.toLp 2 (fun a : Fin d ↦
          W1p.ofTestFunctionₗ volume (modelDomain d true ⊓ W_flat) 2 (φ a)) := by
  let g := chartAffineIsometry C
  let H := modelDomain d true
  let hψ := hcd.continuous
  let N_y := chartDomainMid C Ω ⊓ chartMidOpen hd0 C hψ W_flat
  let N_x := Ω ⊓ chartPreOpen hd0 C hψ W_flat
  let hcov_inv := isChangeOfVariables_shearInv hd0 (show 1 ≤ k + 2 by omega) hM0 hcd
    (fun i _ hi y' ↦ hbd i hi y') (hpre_Ny_inv ▸ mapsTo_preimage (shearInv C.profile) _)
  let φ_w1p : SobolevH1Vec (H ⊓ W_flat) := WithLp.toLp 2 fun a : Fin d ↦
    W1p.ofTestFunctionₗ volume (H ⊓ W_flat) 2 (φ a)
  let v_mid : SobolevH1Vec N_y := WithLp.toLp 2 fun a : Fin d ↦
    W1p.compL (shearInv C.profile) (by simp) hcov_inv.differentiableOn hcov_inv.injOn
      hcov_inv.mapsTo (fun y hy ↦ by
        simpa only [norm_iteratedFDeriv_one] using hcov_inv.norm_fderiv_le y hy)
      hcov_inv.pos hcov_inv.le_abs_det (φ_w1p a)
  have hv_mid0 : ∀ a : Fin d, v_mid a ∈ w1p0Submodule volume N_y 2 := fun a ↦
    W1p.compL_mem_w1p0Submodule (shearInv C.profile) (by simp) _ _ _ _ _ _
      (isProperMap_shearInv hd0 hψ) hpre_Ny_inv (W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ a))
  let v_loc : SobolevH1Vec N_x := pullVecAffineL g.symm hpre_Nx v_mid
  have hv_loc0 : ∀ a : Fin d, v_loc a ∈ w1p0Submodule volume N_x 2 :=
    pullVecAffineL_mem_w1p0 g.symm hpre_Nx hv_mid0
  let v0 : SobolevH10Vec Ω := WithLp.toLp 2 fun a : Fin d ↦
    W1p0.extendByZeroL (inf_le_left : N_x ≤ Ω) ⟨v_loc a, hv_loc0 a⟩
  let v_val : SobolevH1Vec Ω := sobolevH10VecInclL v0
  let v : MixedDirichletH1Vec hd0 hLip ΓD :=
    ⟨v_val, sobolevH10VecInclL_mem_mixedDirichletSubmodule hd0 hLip ΓD v0⟩
  have hv_a : ∀ a : Fin d, v_val a =
      (W1p0.extendByZeroL (inf_le_left : N_x ≤ Ω) ⟨v_loc a, hv_loc0 a⟩ :
        W1p volume Ω 2) :=
    fun a ↦ by simp [v_val, v0]
  have hv_res_eq : restrictVecH1 (inf_le_left : N_x ≤ Ω) v_val = v_loc :=
    PiLp.ext fun a ↦ by
      rw [restrictVecH1_apply, hv_a a]
      exact W1p0.restrictL_extendByZeroL (inf_le_left : N_x ≤ Ω) ⟨v_loc a, hv_loc0 a⟩
  have hv_pull_g : pullVecAffineL g hpre_Ny (restrictVecH1 (inf_le_left : N_x ≤ Ω) v_val) =
      v_mid := by
    rw [hv_res_eq]; exact pullVecAffineL_symm_comp g hpre_Ny hpre_Nx v_mid
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · rw [hGN v, vecPartialBoundaryTraceL_sobolevH10VecInclL_eq_zero hd0 hLip ΓN v0, inner_zero_right]
  · intro a
    rw [hv_a a, W1p0.gradient_extendByZeroL]
    filter_upwards [coeFn_extendByZeroLpₗᵢ ℝ N_x.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (inf_le_left : N_x ≤ Ω)) (W1p.gradient (v_loc a))]
      with x hx hnot
    rw [hx, indicator_of_notMem hnot]
  · intro a
    rw [hv_a a, W1p0.value_extendByZeroL]
    filter_upwards [coeFn_extendByZeroLpₗᵢ ℝ N_x.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (inf_le_left : N_x ≤ Ω)) (W1p.value (v_loc a))]
      with x hx hnot
    rw [hx, indicator_of_notMem hnot]
  · rw [hv_pull_g]
    refine PiLp.ext fun a ↦ ?_
    rw [pullVecShearW1p_apply]
    exact W1p.compL_compL_of_leftInvOn (shearFwd C.profile) (by simp) _ _ _ _ _ _
      hcov_inv.differentiableOn hcov_inv.injOn hcov_inv.mapsTo
      (fun y hy ↦ by
        simpa only [norm_iteratedFDeriv_one] using hcov_inv.norm_fderiv_le y hy)
      hcov_inv.pos hcov_inv.le_abs_det (fun z _ ↦ shearInv_shearFwd hd0 C.profile z) (φ_w1p a)

private lemma isotropicElasticBilin_sub_left {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (μ lam : ℝ) (u w v : SobolevH1Vec Ω) :
    isotropicElasticBilin μ lam (u - w) v =
      isotropicElasticBilin μ lam u v - isotropicElasticBilin μ lam w v := by
  rw [(isotropicElasticBilin μ lam).map_sub, sub_apply]

private lemma dirichlet_chart_f_integral
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (hd0 : 0 < d)
    (C : BoundaryGraphChart d) {M L c : ℝ} (hM0 : 0 ≤ M)
    (hcd1 : ContDiff ℝ (1 : ℕ) C.profile)
    (hM1 : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)), ‖iteratedFDeriv ℝ 1 C.profile y'‖ ≤ M)
    (W_flat : Opens (EuclideanSpace ℝ (Fin d)))
    (hpre_Ny :
      ((chartDomainMid C Ω ⊓ chartMidOpen hd0 C hcd1.continuous W_flat : Opens _) : Set _) =
        chartAffineIsometry C ⁻¹'
          ((Ω ⊓ chartPreOpen hd0 C hcd1.continuous W_flat : Opens _) : Set _))
    (hpre_H : ((modelDomain d true ⊓ W_flat : Opens _) : Set _) =
      shearFwd C.profile ⁻¹'
        ((chartDomainMid C Ω ⊓ chartMidOpen hd0 C hcd1.continuous W_flat : Opens _) : Set _))
    (hcov_f : Wkp.IsChangeOfVariables k (modelDomain d true ⊓ W_flat)
      (chartDomainMid C Ω ⊓ chartMidOpen hd0 C hcd1.continuous W_flat) (shearFwd C.profile) L c)
    (f : SobolevHkVec Ω k)
    (f_flat_wkp : SobolevHkVec (modelDomain d true ⊓ W_flat) k)
    (hf_flat : f_flat_wkp = pullVecWkp k hcov_f
      (pullVecAffineWkp k (chartAffineIsometry C)
        (hpre_Ny ▸ mapsTo_preimage (chartAffineIsometry C) _) (restrictVecHk k inf_le_left f)))
    (v_val : SobolevH1Vec Ω)
    (φ : Fin d → 𝓓(modelDomain d true ⊓ W_flat, ℝ))
    (hv_val0 : ∀ a : Fin d, ∀ᵐ x ∂volume.restrict (Ω : Set _),
      x ∉ ((Ω ⊓ chartPreOpen hd0 C hcd1.continuous W_flat : Opens _) : Set _) →
        W1p.value (v_val a) x = 0)
    (hv_pull : pullVecShearW1p hd0 hM0 hcd1 hM1
        (hpre_H ▸ mapsTo_preimage (shearFwd C.profile) _)
        (pullVecAffineL (chartAffineIsometry C) hpre_Ny
          (restrictVecH1 (inf_le_left : Ω ⊓ chartPreOpen hd0 C hcd1.continuous W_flat ≤ Ω) v_val)) =
      WithLp.toLp 2 (fun a : Fin d ↦
        W1p.ofTestFunctionₗ volume (modelDomain d true ⊓ W_flat) 2 (φ a))) :
    ⟪sobolevHkVecCastLEL (Nat.zero_le k) f, sobolevH1VecValueL v_val⟫_ℝ =
      ∫ z in ((modelDomain d true ⊓ W_flat : Opens _) : Set _),
        ∑ a : Fin d, Wkp.value k (f_flat_wkp a) z *
          (φ a : EuclideanSpace ℝ (Fin d) → ℝ) z := by
  let g := chartAffineIsometry C
  let H := modelDomain d true
  let hψ := hcd1.continuous
  let N_y := chartDomainMid C Ω ⊓ chartMidOpen hd0 C hψ W_flat
  let N_x := Ω ⊓ chartPreOpen hd0 C hψ W_flat
  let f_mid_wkp : SobolevHkVec N_y k :=
    pullVecAffineWkp k g (hpre_Ny ▸ mapsTo_preimage g _) (restrictVecHk k inf_le_left f)
  let v_mid : SobolevH1Vec N_y := pullVecAffineL g hpre_Ny
    (restrictVecH1 (inf_le_left : N_x ≤ Ω) v_val)
  have hmp_s : MeasurePreserving (shearFwd C.profile)
      (volume.restrict ((H ⊓ W_flat : Opens _) : Set _))
      (volume.restrict (N_y : Set _)) := by
    have h1 := (measurePreserving_shearFwd hd0 hψ).restrict_preimage N_y.isOpen.measurableSet
    rwa [← hpre_H] at h1
  rw [inner_sobolevH1VecValueL_eq_restrict (inf_le_left : N_x ≤ Ω) _ v_val hv_val0,
    integral_dot_pullVecAffine g hpre_Ny _ (restrictVecH1 inf_le_left v_val)]
  have hmp_emb : MeasurableEmbedding (shearFwd C.profile) := by
    have heq : shearFwd C.profile = ⇑(shearFwdHomeomorph hd0 hψ) :=
      funext fun z ↦ (shearFwdHomeomorph_apply hd0 hψ z).symm
    rw [heq]; exact (shearFwdHomeomorph hd0 hψ).measurableEmbedding
  have hcov_f' := (measurePreserving_shearFwd hd0 hψ).setIntegral_preimage_emb hmp_emb
    (fun y ↦ ∑ a : Fin d,
      (∑ b : Fin d, g.linearIsometryEquiv (EuclideanSpace.single a (1 : ℝ)) b *
        Wkp.value 0 (sobolevHkVecCastLEL (Nat.zero_le k) f b) (g y)) *
        W1p.value (v_mid a) y) (N_y : Set (EuclideanSpace ℝ (Fin d)))
  rw [← hpre_H] at hcov_f'
  rw [← hcov_f']
  refine integral_congr_ae ?_
  have hmp_g : MeasurePreserving g (volume.restrict (N_y : Set _))
      (volume.restrict (N_x : Set _)) := by
    have h1 := g.measurePreserving.restrict_preimage N_x.isOpen.measurableSet
    rwa [← hpre_Ny] at h1
  have hf_mid_ae : ∀ a : Fin d,
      (Wkp.value k (f_mid_wkp a) : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (N_y : Set _)]
          fun y ↦ ∑ b : Fin d, g.linearIsometryEquiv (EuclideanSpace.single a 1) b *
            Wkp.value 0 (sobolevHkVecCastLEL (Nat.zero_le k) f b) (g y) := fun a ↦ by
    filter_upwards [pullVecAffineWkp_value_ae k g (hpre_Ny ▸ mapsTo_preimage g _)
        (restrictVecHk k inf_le_left f) a,
      ae_all_iff.mpr fun b ↦ hmp_g.quasiMeasurePreserving.ae
        (Wkp.value_restrictL_ae (inf_le_left : N_x ≤ Ω) k (f b))] with y h1 h2
    rw [h1]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [restrictVecHk_apply, h2 b, sobolevHkVecCastLEL_apply,
      value_wkpCastLEL (Nat.zero_le k) (f b)]
  have hv_flat_ae : ∀ a : Fin d,
      (fun z ↦ W1p.value (v_mid a) (shearFwd C.profile z))
        =ᵐ[volume.restrict ((H ⊓ W_flat : Opens _) : Set _)]
          fun z ↦ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) z := fun a ↦ by
    have hcomp := congrArg (fun q : SobolevH1Vec (H ⊓ W_flat) ↦ W1p.value (q a)) hv_pull
    filter_upwards [W1p.value_compL_ae (shearFwd C.profile) (by simp) _ _ _ _ _ _ (v_mid a),
      W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) (φ a)] with z h1 h2
    rw [← h1, ← pullVecShearW1p_apply, hcomp]
    exact h2
  filter_upwards [ae_all_iff.mpr fun a ↦ Wkp.value_compL_ae hcov_f (f_mid_wkp a),
    ae_all_iff.mpr fun a ↦ hmp_s.quasiMeasurePreserving.ae (hf_mid_ae a),
    ae_all_iff.mpr hv_flat_ae] with z h1 h2 h3
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hf_flat, pullVecWkp_apply, h1 a, h2 a, h3 a]

private lemma dirichlet_chart_bilin_flat {μ lam : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (hd0 : 0 < d)
    (C : BoundaryGraphChart d) {M : ℝ} (hM0 : 0 ≤ M)
    (hcd1 : ContDiff ℝ (1 : ℕ) C.profile)
    (hM1 : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)), ‖iteratedFDeriv ℝ 1 C.profile y'‖ ≤ M)
    (W_flat : Opens (EuclideanSpace ℝ (Fin d)))
    (hpre_Ny :
      ((chartDomainMid C Ω ⊓ chartMidOpen hd0 C hcd1.continuous W_flat : Opens _) : Set _) =
        chartAffineIsometry C ⁻¹'
          ((Ω ⊓ chartPreOpen hd0 C hcd1.continuous W_flat : Opens _) : Set _))
    (hpre_H : ((modelDomain d true ⊓ W_flat : Opens _) : Set _) =
      shearFwd C.profile ⁻¹'
        ((chartDomainMid C Ω ⊓ chartMidOpen hd0 C hcd1.continuous W_flat : Opens _) : Set _))
    (q v_val : SobolevH1Vec Ω)
    (q_flat : SobolevH1Vec (modelDomain d true ⊓ W_flat))
    (hq_flat : q_flat = pullVecShearW1p hd0 hM0 hcd1 hM1
      (hpre_H ▸ mapsTo_preimage (shearFwd C.profile) _)
      (pullVecAffineL (chartAffineIsometry C) hpre_Ny (restrictVecH1 inf_le_left q)))
    (φ : Fin d → 𝓓(modelDomain d true ⊓ W_flat, ℝ))
    (hv_grad0 : ∀ a : Fin d, ∀ᵐ x ∂volume.restrict (Ω : Set _),
      x ∉ ((Ω ⊓ chartPreOpen hd0 C hcd1.continuous W_flat : Opens _) : Set _) →
        W1p.gradient (v_val a) x = 0)
    (hv_pull : pullVecShearW1p hd0 hM0 hcd1 hM1
        (hpre_H ▸ mapsTo_preimage (shearFwd C.profile) _)
        (pullVecAffineL (chartAffineIsometry C) hpre_Ny
          (restrictVecH1 (inf_le_left : Ω ⊓ chartPreOpen hd0 C hcd1.continuous W_flat ≤ Ω) v_val)) =
      WithLp.toLp 2 (fun a : Fin d ↦
        W1p.ofTestFunctionₗ volume (modelDomain d true ⊓ W_flat) 2 (φ a))) :
    isotropicElasticBilin μ lam q v_val =
      ∫ z in ((modelDomain d true ⊓ W_flat : Opens _) : Set _),
        ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
          lameShearCoeff hd0 μ lam C.profile z a α b β *
            fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) z (EuclideanSpace.single α 1) *
            w1pPartialDerivL β (q_flat b) z := by
  let g := chartAffineIsometry C
  let N_x := Ω ⊓ chartPreOpen hd0 C hcd1.continuous W_flat
  have h1 := isotropicElasticBilin_eq_restrict (inf_le_left : N_x ≤ Ω) μ lam q v_val hv_grad0
  have h2 := (isotropicElasticBilin_pullVecAffineL g hpre_Ny μ lam
    (restrictVecH1 (inf_le_left : N_x ≤ Ω) q)
    (restrictVecH1 (inf_le_left : N_x ≤ Ω) v_val)).symm
  have h3 := isotropicElasticBilin_eq_lameShearCoeff hd0 μ lam hM0 hcd1 hM1 hpre_H
    (pullVecAffineL g hpre_Ny (restrictVecH1 (inf_le_left : N_x ≤ Ω) q))
    (pullVecAffineL g hpre_Ny (restrictVecH1 (inf_le_left : N_x ≤ Ω) v_val))
  dsimp only at h3
  rw [hv_pull] at h3
  rw [h1, h2, h3, hq_flat]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun α ↦
    w1pPartialDerivL_ofTestFunctionₗ_ae α (φ a)] with z hφd
  exact sum4_mul_congr (lameShearCoeff hd0 μ lam C.profile z) _ _ _ fun a α ↦ by
    simpa only [WithLp.ofLp_toLp] using hφd a α

private lemma sobolevHkVecCastLEL_pullVec_eq_pullVecShear
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hd0 : 0 < d) (C : BoundaryGraphChart d) {M : ℝ} (hM0 : 0 ≤ M)
    (hcd : ContDiff ℝ ((k + 2 : ℕ) : WithTop ℕ∞) C.profile)
    (hbd : ∀ j, j ≤ k + 2 → ∀ y' : EuclideanSpace ℝ (Fin (d - 1)),
      ‖iteratedFDeriv ℝ j C.profile y'‖ ≤ M)
    (W_flat : Opens (EuclideanSpace ℝ (Fin d)))
    (hpre_Ny :
      ((chartDomainMid C Ω ⊓ chartMidOpen hd0 C hcd.continuous W_flat : Opens _) : Set _) =
        chartAffineIsometry C ⁻¹'
          ((Ω ⊓ chartPreOpen hd0 C hcd.continuous W_flat : Opens _) : Set _))
    (hpre_H : ((modelDomain d true ⊓ W_flat : Opens _) : Set _) =
      shearFwd C.profile ⁻¹'
        ((chartDomainMid C Ω ⊓ chartMidOpen hd0 C hcd.continuous W_flat : Opens _) : Set _))
    (U_D : SobolevHkVec Ω (k + 2)) :
    let g := chartAffineIsometry C
    let hcov_fwd := isChangeOfVariables_shearFwd hd0 (show 1 ≤ k + 2 by omega) hM0 hcd
      (fun i _ hi y' ↦ hbd i hi y') (hpre_H ▸ mapsTo_preimage (shearFwd C.profile) _)
    let U_D_mid_wkp := pullVecAffineWkp (k + 2) g (hpre_Ny ▸ mapsTo_preimage g _)
      (restrictVecHk (k + 2) inf_le_left U_D)
    sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega)
        (pullVecWkp (k + 2) hcov_fwd U_D_mid_wkp) =
      pullVecShearW1p hd0 hM0
        (hcd.of_le (by exact_mod_cast (show 1 ≤ k + 2 by omega))) (hbd 1 (by omega))
        (hpre_H ▸ mapsTo_preimage (shearFwd C.profile) _)
        (pullVecAffineL g hpre_Ny
          (restrictVecH1 inf_le_left (sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U_D))) := by
  intro g hcov_fwd U_D_mid_wkp
  rw [sobolevHkVecCastLEL_pullVecWkp (show 1 ≤ k + 2 by omega) hcov_fwd U_D_mid_wkp,
    sobolevHkVecCastLEL_pullVecAffineWkp (show 1 ≤ k + 2 by omega) g hpre_Ny,
    sobolevHkVecCastLEL_restrictVecHk (show 1 ≤ k + 2 by omega)]
  refine PiLp.ext fun a ↦ W1p.ext_value (Lp.ext ?_)
  rw [pullVecShearW1p_apply]

private lemma dirichlet_chart_combine_rhs {μ lam : ℝ}
    (hd0 : 0 < d) (C : BoundaryGraphChart d) (W_flat : Opens (EuclideanSpace ℝ (Fin d)))
    (f_flat_wkp : SobolevHkVec (modelDomain d true ⊓ W_flat) k)
    (U_D_flat_1 : SobolevH1Vec (modelDomain d true ⊓ W_flat))
    (F_D : Fin d → Fin d → Wkp volume (modelDomain d true ⊓ W_flat) 2 (k + 1))
    (hFD : ∀ a α : Fin d,
      (Wkp.value (k + 1) (F_D a α) : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict ((modelDomain d true ⊓ W_flat : Opens _) : Set _)]
          fun z ↦ -(∑ b : Fin d, ∑ β : Fin d,
            lameShearCoeff hd0 μ lam C.profile z a α b β *
              w1pPartialDerivL β (U_D_flat_1 b) z))
    (φ : Fin d → 𝓓(modelDomain d true ⊓ W_flat, ℝ)) :
    (∫ z in ((modelDomain d true ⊓ W_flat : Opens _) : Set _),
        ∑ a : Fin d, Wkp.value k (f_flat_wkp a) z * (φ a : EuclideanSpace ℝ (Fin d) → ℝ) z) -
      (∫ z in ((modelDomain d true ⊓ W_flat : Opens _) : Set _),
        ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
          lameShearCoeff hd0 μ lam C.profile z a α b β *
            fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) z (EuclideanSpace.single α 1) *
            w1pPartialDerivL β (U_D_flat_1 b) z) =
      ∫ z in ((modelDomain d true ⊓ W_flat : Opens _) : Set _),
        (∑ a : Fin d, Wkp.value k (f_flat_wkp a) z * (φ a : EuclideanSpace ℝ (Fin d) → ℝ) z +
          ∑ a : Fin d, ∑ α : Fin d, Wkp.value (k + 1) (F_D a α) z *
            fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) z (EuclideanSpace.single α 1)) := by
  let H := modelDomain d true
  have hInt_f : Integrable (fun z ↦ ∑ a : Fin d, Wkp.value k (f_flat_wkp a) z *
      (φ a : EuclideanSpace ℝ (Fin d) → ℝ) z)
      (volume.restrict ((H ⊓ W_flat : Opens _) : Set _)) :=
    integrable_finsetSum Finset.univ fun a _ ↦
      (Lp.memLp (Wkp.value k (f_flat_wkp a))).integrable_mul
        (((φ a).continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume)
          (φ a).hasCompactSupport).restrict _)
  have hInt_F : Integrable (fun z ↦ ∑ a : Fin d, ∑ α : Fin d,
      Wkp.value (k + 1) (F_D a α) z *
        fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) z (EuclideanSpace.single α 1))
      (volume.restrict ((H ⊓ W_flat : Opens _) : Set _)) :=
    integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun α _ ↦ by
        have hc : Continuous fun z ↦
            fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) z (EuclideanSpace.single α 1) :=
          ((φ a).contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
        have hsupp : HasCompactSupport fun z ↦
            fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) z (EuclideanSpace.single α 1) :=
          ((φ a).hasCompactSupport.fderiv ℝ).comp_left
            (g := fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single α 1))
            (by simp)
        exact (Lp.memLp (Wkp.value (k + 1) (F_D a α))).integrable_mul
          ((hc.memLp_of_hasCompactSupport (p := 2) (μ := volume) hsupp).restrict _)
  have hneg_UD : -(∫ z in ((H ⊓ W_flat : Opens _) : Set _),
        ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
          lameShearCoeff hd0 μ lam C.profile z a α b β *
            fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) z (EuclideanSpace.single α 1) *
            w1pPartialDerivL β (U_D_flat_1 b) z) =
      ∫ z in ((H ⊓ W_flat : Opens _) : Set _),
        ∑ a : Fin d, ∑ α : Fin d,
          Wkp.value (k + 1) (F_D a α) z *
            fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) z (EuclideanSpace.single α 1) := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun α ↦ hFD a α] with z hF
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [hF a α, neg_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun β _ ↦ by ring
  rw [sub_eq_add_neg, hneg_UD, ← integral_add hInt_f hInt_F]

private lemma dirichlet_chart_weak_pde {μ lam : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hd0 : 0 < d) (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (C : BoundaryGraphChart d) {M L c : ℝ} (hM0 : 0 ≤ M)
    (hcd : ContDiff ℝ ((k + 2 : ℕ) : WithTop ℕ∞) C.profile)
    (hbd : ∀ j, j ≤ k + 2 → ∀ y' : EuclideanSpace ℝ (Fin (d - 1)),
      ‖iteratedFDeriv ℝ j C.profile y'‖ ≤ M)
    (W_flat : Opens (EuclideanSpace ℝ (Fin d)))
    (hpre_Ny :
      ((chartDomainMid C Ω ⊓ chartMidOpen hd0 C hcd.continuous W_flat : Opens _) : Set _) =
        chartAffineIsometry C ⁻¹'
          ((Ω ⊓ chartPreOpen hd0 C hcd.continuous W_flat : Opens _) : Set _))
    (hpre_Nx :
      ((Ω ⊓ chartPreOpen hd0 C hcd.continuous W_flat : Opens _) : Set _) =
        (chartAffineIsometry C).symm ⁻¹'
          ((chartDomainMid C Ω ⊓ chartMidOpen hd0 C hcd.continuous W_flat : Opens _) : Set _))
    (hpre_H : ((modelDomain d true ⊓ W_flat : Opens _) : Set _) =
      shearFwd C.profile ⁻¹'
        ((chartDomainMid C Ω ⊓ chartMidOpen hd0 C hcd.continuous W_flat : Opens _) : Set _))
    (hpre_Ny_inv :
      ((chartDomainMid C Ω ⊓ chartMidOpen hd0 C hcd.continuous W_flat : Opens _) : Set _) =
        shearInv C.profile ⁻¹' ((modelDomain d true ⊓ W_flat : Opens _) : Set _))
    (hcov_f : Wkp.IsChangeOfVariables k (modelDomain d true ⊓ W_flat)
      (chartDomainMid C Ω ⊓ chartMidOpen hd0 C hcd.continuous W_flat) (shearFwd C.profile) L c)
    (f : SobolevHkVec Ω k)
    (G_N_lift : SobolevHkVec Ω (k + 1))
    (G_N : StrongDual ℝ (MixedDirichletH1Vec hd0 hLip ΓD))
    (u U_D_1 w : SobolevH1Vec Ω)
    (hw_eq : w = u - U_D_1)
    (hGN : ∀ v : MixedDirichletH1Vec hd0 hLip ΓD,
      G_N v = ⟪vecPartialBoundaryTraceL hd0 hLip ΓN
          (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_N_lift),
        vecPartialBoundaryTraceL hd0 hLip ΓN (v : SobolevH1Vec Ω)⟫_ℝ)
    (hpde : ∀ v : MixedDirichletH1Vec hd0 hLip ΓD,
      isotropicElasticBilin μ lam u (v : SobolevH1Vec Ω) =
        ⟪sobolevHkVecCastLEL (Nat.zero_le k) f,
          sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ + G_N v)
    (w_flat : SobolevH1Vec (modelDomain d true ⊓ W_flat))
    (hw_flat : w_flat = pullVecShearW1p hd0 hM0
      (hcd.of_le (by exact_mod_cast (show 1 ≤ k + 2 by omega))) (hbd 1 (by omega))
      (hpre_H ▸ mapsTo_preimage (shearFwd C.profile) _)
      (pullVecAffineL (chartAffineIsometry C) hpre_Ny (restrictVecH1 inf_le_left w)))
    (U_D_flat_1 : SobolevH1Vec (modelDomain d true ⊓ W_flat))
    (hUD_flat : U_D_flat_1 = pullVecShearW1p hd0 hM0
      (hcd.of_le (by exact_mod_cast (show 1 ≤ k + 2 by omega))) (hbd 1 (by omega))
      (hpre_H ▸ mapsTo_preimage (shearFwd C.profile) _)
      (pullVecAffineL (chartAffineIsometry C) hpre_Ny (restrictVecH1 inf_le_left U_D_1)))
    (f_flat_wkp : SobolevHkVec (modelDomain d true ⊓ W_flat) k)
    (hf_flat : f_flat_wkp = pullVecWkp k hcov_f
      (pullVecAffineWkp k (chartAffineIsometry C)
        (hpre_Ny ▸ mapsTo_preimage (chartAffineIsometry C) _) (restrictVecHk k inf_le_left f)))
    (F_D : Fin d → Fin d → Wkp volume (modelDomain d true ⊓ W_flat) 2 (k + 1))
    (hFD : ∀ a α : Fin d,
      (Wkp.value (k + 1) (F_D a α) : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict ((modelDomain d true ⊓ W_flat : Opens _) : Set _)]
          fun z ↦ -(∑ b : Fin d, ∑ β : Fin d,
            lameShearCoeff hd0 μ lam C.profile z a α b β *
              w1pPartialDerivL β (U_D_flat_1 b) z))
    (φ : Fin d → 𝓓(modelDomain d true ⊓ W_flat, ℝ)) :
    ∫ z in ((modelDomain d true ⊓ W_flat : Opens _) : Set _),
        ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
          lameShearCoeff hd0 μ lam C.profile z a α b β *
            fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) z (EuclideanSpace.single α 1) *
            w1pPartialDerivL β (w_flat b) z =
      ∫ z in ((modelDomain d true ⊓ W_flat : Opens _) : Set _),
        (∑ a : Fin d, Wkp.value k (f_flat_wkp a) z * (φ a : EuclideanSpace ℝ (Fin d) → ℝ) z +
          ∑ a : Fin d, ∑ α : Fin d, Wkp.value (k + 1) (F_D a α) z *
            fderiv ℝ (φ a : EuclideanSpace ℝ (Fin d) → ℝ) z (EuclideanSpace.single α 1)) := by
  obtain ⟨v, hGN0, hv_grad0, hv_val0, hv_pull⟩ :=
    dirichlet_chart_build_test hd0 hLip C hM0 hcd hbd W_flat hpre_Ny hpre_Nx hpre_H hpre_Ny_inv
      G_N_lift G_N hGN φ
  have hwpde : isotropicElasticBilin μ lam w (v : SobolevH1Vec Ω) =
      ⟪sobolevHkVecCastLEL (Nat.zero_le k) f, sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ -
        isotropicElasticBilin μ lam U_D_1 (v : SobolevH1Vec Ω) := by
    have h1 := hpde v
    rw [hGN0, add_zero] at h1
    calc isotropicElasticBilin μ lam w (v : SobolevH1Vec Ω)
        = isotropicElasticBilin μ lam (u - U_D_1) (v : SobolevH1Vec Ω) := by rw [hw_eq]
      _ = isotropicElasticBilin μ lam u (v : SobolevH1Vec Ω) -
            isotropicElasticBilin μ lam U_D_1 (v : SobolevH1Vec Ω) :=
          isotropicElasticBilin_sub_left μ lam u U_D_1 (v : SobolevH1Vec Ω)
      _ = ⟪sobolevHkVecCastLEL (Nat.zero_le k) f, sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ -
            isotropicElasticBilin μ lam U_D_1 (v : SobolevH1Vec Ω) :=
          congrArg (· - isotropicElasticBilin μ lam U_D_1 (v : SobolevH1Vec Ω)) h1
  have hcd1 : ContDiff ℝ (1 : ℕ) C.profile :=
    hcd.of_le (by exact_mod_cast (show 1 ≤ k + 2 by omega))
  have hf_int := dirichlet_chart_f_integral hd0 C hM0 hcd1 (hbd 1 (by omega)) W_flat hpre_Ny
    hpre_H hcov_f f f_flat_wkp hf_flat (v : SobolevH1Vec Ω) φ hv_val0 hv_pull
  have hLHS := dirichlet_chart_bilin_flat (μ := μ) (lam := lam) hd0 C hM0 hcd1 (hbd 1 (by omega))
    W_flat hpre_Ny hpre_H w (v : SobolevH1Vec Ω) w_flat hw_flat φ hv_grad0 hv_pull
  have hUD_int := dirichlet_chart_bilin_flat (μ := μ) (lam := lam) hd0 C hM0 hcd1
    (hbd 1 (by omega)) W_flat hpre_Ny hpre_H U_D_1 (v : SobolevH1Vec Ω) U_D_flat_1 hUD_flat φ
    hv_grad0 hv_pull
  have hcomb := dirichlet_chart_combine_rhs (μ := μ) (lam := lam) hd0 C W_flat f_flat_wkp
    U_D_flat_1 F_D hFD φ
  exact hLHS.symm.trans (hwpde.trans ((congrArg₂ (· - ·) hf_int hUD_int).trans hcomb))

/-- Dirichlet-boundary local `H^{k+2}` lift around any point `x₀ ∈ ΓD`. -/
theorem dirichlet_chart_lame_lift {γ μ lam : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsSeparatedBoundaryPartition (k + 2) γ (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD ΓN)
    (hμ : 0 < μ) (hbulk : 0 < 2 * μ + (d : ℝ) * lam)
    (f : SobolevHkVec Ω k) (U_D : SobolevHkVec Ω (k + 2))
    (G_N_lift : SobolevHkVec Ω (k + 1))
    (G_N : StrongDual ℝ (MixedDirichletH1Vec
      (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
      hP.isBoundedLipschitzDomain ΓD))
    (u : SobolevH1Vec Ω)
    (hGN : ∀ v : MixedDirichletH1Vec
        (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
        hP.isBoundedLipschitzDomain ΓD,
      G_N v = ⟪vecPartialBoundaryTraceL
          (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
          hP.isBoundedLipschitzDomain ΓN
          (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_N_lift),
        vecPartialBoundaryTraceL
          (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
          hP.isBoundedLipschitzDomain ΓN (v : SobolevH1Vec Ω)⟫_ℝ)
    (hdir : Sub.sub (α := SobolevH1Vec Ω) u
        (sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U_D) ∈
      mixedDirichletSubmodule
        (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
        hP.isBoundedLipschitzDomain ΓD)
    (hpde : ∀ v : MixedDirichletH1Vec
        (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
        hP.isBoundedLipschitzDomain ΓD,
      isotropicElasticBilin μ lam u (v : SobolevH1Vec Ω) =
        ⟪sobolevHkVecCastLEL (Nat.zero_le k) f,
          sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ + G_N v)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ ΓD) :
    ∃ V : Opens (EuclideanSpace ℝ (Fin d)), x₀ ∈ (V : Set (EuclideanSpace ℝ (Fin d))) ∧
      ∃ U : SobolevHkVec (Ω ⊓ V) (k + 2),
        sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U =
          restrictVecH1 (inf_le_left : Ω ⊓ V ≤ Ω) u := by
  have hd : 2 ≤ d := hP.isBoundedCkHolderDomain.two_le_dim
  have hd0 : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hd
  have hLip := hP.isBoundedLipschitzDomain
  rcases isBoundedCkHolderDomain_iff.mp hP.isBoundedCkHolderDomain with ⟨_, _, _, r₀, M, hck⟩
  rcases hasCkHolderBoundary_iff.mp hck with ⟨_, _, _, _, hr₀, hMpos, _, hcharts⟩
  obtain ⟨C, hcent, h0, hcd, hbd, _, hmatch⟩ := hcharts x₀ (hP.dirichlet_subset_frontier hx₀)
  have hx₀N : x₀ ∉ ΓN := Set.disjoint_left.mp hP.disjoint hx₀
  obtain ⟨r_sep, hr_sep0, hr_sep⟩ := Metric.isOpen_iff.mp hP.isClosed_neumann.isOpen_compl x₀ hx₀N
  let r_b : ℝ := min r₀ r_sep
  have hrb0 : 0 < r_b := lt_min hr₀ hr_sep0
  have hrb_r₀ : r_b ≤ r₀ := min_le_left _ _
  have hrb_sep : r_b ≤ r_sep := min_le_right _ _
  let r_flat : ℝ := r_b / (2 * (1 + M))
  have hr_flat0 : 0 < r_flat := div_pos hrb0 (by positivity)
  have hlip : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)), |C.profile y'| ≤ M * ‖y'‖ := fun y' ↦ by
    have hdiff : Differentiable ℝ C.profile :=
      (hcd.of_le (by exact_mod_cast (show 1 ≤ k + 2 by omega))).differentiable one_ne_zero
    have hfd : ∀ x, ‖fderiv ℝ C.profile x‖ ≤ M := fun x ↦ by
      rw [← norm_iteratedFDeriv_one]; exact hbd 1 (by omega) x
    have h1 := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ hdiff x)
      (fun x _ ↦ hfd x) (mem_univ 0) (mem_univ y')
    simpa [h0, Real.norm_eq_abs] using h1
  let g := chartAffineIsometry C
  let hψ := hcd.continuous
  let H := modelDomain d true
  let W_flat := ballOpens (0 : EuclideanSpace ℝ (Fin d)) r_flat
  let V_flat := ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_flat / 2)
  let N_y := chartDomainMid C Ω ⊓ chartMidOpen hd0 C hψ W_flat
  let N_x := Ω ⊓ chartPreOpen hd0 C hψ W_flat
  let V_x := chartPreOpen hd0 C hψ V_flat
  have hpre_Ny : (N_y : Set _) = g ⁻¹' (N_x : Set _) := by ext y; simp [N_y, N_x, g]
  have hpre_Nx : (N_x : Set _) = g.symm ⁻¹' (N_y : Set _) := by ext x; simp [N_y, N_x, g]
  have hpre_H : ((H ⊓ W_flat : Opens _) : Set _) = shearFwd C.profile ⁻¹' (N_y : Set _) :=
    chart_domain_preimage_eq hd0 C hψ hr₀ hrb0 hrb_r₀ hMpos.le h0 hlip hmatch Subset.rfl
  have hpre_Ny_inv : (N_y : Set _) = shearInv C.profile ⁻¹' ((H ⊓ W_flat : Opens _) : Set _) := by
    ext y
    have h1 := Set.ext_iff.mp hpre_H (shearInv C.profile y)
    simp only [mem_preimage, shearFwd_shearInv hd0] at h1
    exact h1.symm
  have hcl_Nx : closure (chartPreOpen hd0 C hψ W_flat : Set _) ⊆ ball C.center r_b :=
    closure_chartPreOpen_subset_ball hd0 C hψ hrb0 hMpos.le h0 hlip Subset.rfl
  have hcov_fwd := isChangeOfVariables_shearFwd hd0 (show 1 ≤ k + 2 by omega) hMpos.le hcd
    (fun i _ hi y' ↦ hbd i hi y') (hpre_H ▸ mapsTo_preimage (shearFwd C.profile) _)
  let U_D_1 : SobolevH1Vec Ω := sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U_D
  let w : SobolevH1Vec Ω := u - U_D_1
  let w_mid : SobolevH1Vec N_y := pullVecAffineL g hpre_Ny (restrictVecH1 inf_le_left w)
  let w_flat : SobolevH1Vec (H ⊓ W_flat) :=
    pullVecShearW1p hd0 hMpos.le (hcd.of_le (by exact_mod_cast (show 1 ≤ k + 2 by omega)))
      (hbd 1 (by omega)) (hpre_H ▸ mapsTo_preimage (shearFwd C.profile) _) w_mid
  let U_D_mid_wkp : SobolevHkVec N_y (k + 2) :=
    pullVecAffineWkp (k + 2) g (hpre_Ny ▸ mapsTo_preimage g _)
      (restrictVecHk (k + 2) inf_le_left U_D)
  let U_D_flat_wkp : SobolevHkVec (H ⊓ W_flat) (k + 2) := pullVecWkp (k + 2) hcov_fwd U_D_mid_wkp
  let f_mid_wkp : SobolevHkVec N_y k :=
    pullVecAffineWkp k g (hpre_Ny ▸ mapsTo_preimage g _) (restrictVecHk k inf_le_left f)
  let f_flat_wkp : SobolevHkVec (H ⊓ W_flat) k :=
    pullVecWkp k (hcov_fwd.mono (by omega)) f_mid_wkp
  have hHW_comp : IsCompact (closure ((H ⊓ W_flat : Opens _) : Set _)) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r_flat).of_isClosed_subset isClosed_closure
      ((closure_mono inter_subset_right).trans closure_ball_subset_closedBall)
  choose F_D hFD using dirichlet_chart_exists_F_D (μ := μ) (lam := lam) hd0 C hcd W_flat hHW_comp
    U_D_flat_wkp
  have hUD_flat : sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U_D_flat_wkp =
      pullVecShearW1p hd0 hMpos.le
        (hcd.of_le (by exact_mod_cast (show 1 ≤ k + 2 by omega))) (hbd 1 (by omega))
        (hpre_H ▸ mapsTo_preimage (shearFwd C.profile) _)
        (pullVecAffineL g hpre_Ny (restrictVecH1 (inf_le_left : N_x ≤ Ω) U_D_1)) :=
    sobolevHkVecCastLEL_pullVec_eq_pullVecShear hd0 C hMpos.le hcd hbd W_flat hpre_Ny hpre_H U_D
  have hsol : IsModelLameWeakSol hd0 true true μ lam C.profile W_flat
      (fun a ↦ f_flat_wkp a) F_D w_flat := by
    refine (isModelLameWeakSol_iff ..).2 ⟨?_, ?_⟩
    · intro _ χ hχ hχc hχW a
      exact dirichlet_pullback_cutoff_mem_w1p0 hd0 hLip hP C hMpos.le hrb_sep
        (fun x hx ↦ hr_sep (hcent ▸ hx))
        (hcd.of_le (by exact_mod_cast (show 1 ≤ k + 2 by omega))) (hbd 1 (by omega))
        W_flat hpre_Ny hpre_H hcl_Nx w hdir w_flat rfl χ hχ hχc hχW a
    · rw [modelTestDomain_true]
      intro φ
      exact dirichlet_chart_weak_pde hd0 hLip C hMpos.le hcd hbd W_flat hpre_Ny hpre_Nx hpre_H
        hpre_Ny_inv (hcov_fwd.mono (by omega)) f G_N_lift G_N u U_D_1 w rfl hGN hpde w_flat rfl
        (sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U_D_flat_wkp) hUD_flat f_flat_wkp rfl
        F_D hFD φ
  have hVW : closure (V_flat : Set (EuclideanSpace ℝ (Fin d))) ⊆ (W_flat : Set _) :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))
  have hV_comp : IsCompact (closure (V_flat : Set (EuclideanSpace ℝ (Fin d)))) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (r_flat / 2)).of_isClosed_subset
      isClosed_closure closure_ball_subset_closedBall
  obtain ⟨W_lift, hW_lift⟩ := lame_model_higher_regularity hd k true true hμ hbulk hcd
    hV_comp hVW (fun a ↦ f_flat_wkp a) F_D w_flat hsol
  have hpre_V : ((H ⊓ V_flat : Opens _) : Set _) =
      shearFwd C.profile ⁻¹'
        ((chartDomainMid C Ω ⊓ chartMidOpen hd0 C hψ V_flat : Opens _) : Set _) :=
    chart_domain_preimage_eq hd0 C hψ hr₀ hrb0 hrb_r₀ hMpos.le h0 hlip hmatch
      (subset_closure.trans hVW)
  have hpre_gV : ((chartDomainMid C Ω ⊓ chartMidOpen hd0 C hψ V_flat : Opens _) : Set _) =
      g ⁻¹' ((Ω ⊓ V_x : Opens _) : Set _) := by ext y; simp [V_x, g]
  have hW_lift_eq : sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) W_lift =
      pullVecShearW1p hd0 hMpos.le (hcd.of_le (by exact_mod_cast (show 1 ≤ k + 2 by omega)))
        (hbd 1 (by omega)) (hpre_V ▸ mapsTo_preimage (shearFwd C.profile) _)
        (pullVecAffineL g hpre_gV (restrictVecH1 (inf_le_left : Ω ⊓ V_x ≤ Ω) w)) := by
    rw [hW_lift]
    refine PiLp.ext fun a ↦ W1p.ext_value (Lp.ext ?_)
    have hle_VW : H ⊓ V_flat ≤ H ⊓ W_flat := inf_le_inf_left _ (subset_closure.trans hVW)
    have hle_VN : Ω ⊓ V_x ≤ N_x := inf_le_inf_left _ fun x hx ↦ by
      change x ∈ (V_x : Set _) at hx
      change x ∈ (chartPreOpen hd0 C hψ W_flat : Set _)
      simp only [V_x, coe_chartPreOpen, coe_chartMidOpen, mem_preimage] at hx ⊢
      exact (subset_closure.trans hVW) hx
    have hle_VyNy : chartDomainMid C Ω ⊓ chartMidOpen hd0 C hψ V_flat ≤ N_y :=
      inf_le_inf_left _ fun y hy ↦ by
        change y ∈ (chartMidOpen hd0 C hψ V_flat : Set _) at hy
        change y ∈ (chartMidOpen hd0 C hψ W_flat : Set _)
        simp only [coe_chartMidOpen, mem_preimage] at hy ⊢
        exact (subset_closure.trans hVW) hy
    have hmp_sV : MeasurePreserving (shearFwd C.profile)
        (volume.restrict ((H ⊓ V_flat : Opens _) : Set _))
        (volume.restrict ((chartDomainMid C Ω ⊓ chartMidOpen hd0 C hψ V_flat : Opens _) :
          Set _)) := by
      have h1 := (measurePreserving_shearFwd hd0 hψ).restrict_preimage
        (chartDomainMid C Ω ⊓ chartMidOpen hd0 C hψ V_flat).isOpen.measurableSet
      rwa [← hpre_V] at h1
    have hmp_gV : MeasurePreserving g
        (volume.restrict ((chartDomainMid C Ω ⊓ chartMidOpen hd0 C hψ V_flat : Opens _) : Set _))
        (volume.restrict ((Ω ⊓ V_x : Opens _) : Set _)) := by
      have h1 := g.measurePreserving.restrict_preimage (Ω ⊓ V_x).isOpen.measurableSet
      rwa [← hpre_gV] at h1
    rw [pullVecShearW1p_apply]
    filter_upwards [W1p.value_restrictL_ae hle_VW (w_flat a),
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hle_VW)
        (W1p.value_compL_ae (shearFwd C.profile) (by simp) _ _ _ _ _ _ (w_mid a)),
      W1p.value_compL_ae (shearFwd C.profile) (by simp) _ _ _ _ _ _
        (pullVecAffineL g hpre_gV (restrictVecH1 (inf_le_left : Ω ⊓ V_x ≤ Ω) w) a),
      hmp_sV.quasiMeasurePreserving.ae (pullVecAffineL_value_ae g hpre_gV
        (restrictVecH1 (inf_le_left : Ω ⊓ V_x ≤ Ω) w) a),
      hmp_sV.quasiMeasurePreserving.ae (ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.mpr hle_VyNy)
        (pullVecAffineL_value_ae g hpre_Ny (restrictVecH1 inf_le_left w) a)),
      ae_all_iff.mpr fun b ↦ hmp_sV.quasiMeasurePreserving.ae (hmp_gV.quasiMeasurePreserving.ae
        (W1p.value_restrictL_ae (inf_le_left : Ω ⊓ V_x ≤ Ω) (w b))),
      ae_all_iff.mpr fun b ↦ hmp_sV.quasiMeasurePreserving.ae (hmp_gV.quasiMeasurePreserving.ae
        (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hle_VN)
          (W1p.value_restrictL_ae (inf_le_left : N_x ≤ Ω) (w b))))]
      with z h1 h2 h3 h4 h5 h6 h7
    rw [h1, pullVecShearW1p_apply, h2, h3, h4, h5]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [restrictVecH1_apply] at h6 h7 ⊢
    rw [h6 b, h7 b]
  obtain ⟨W_x, hW_x⟩ := chart_lame_back_lift hd0 (show 1 ≤ k + 2 by omega) C hMpos.le hcd
    (fun j _ hj y' ↦ hbd j hj y') hpre_V w W_lift hW_lift_eq
  refine ⟨V_x, hcent ▸ center_mem_chartPreOpen hd0 C hψ h0 (mem_ball_self (half_pos hr_flat0)),
    W_x + restrictVecHk (k + 2) (inf_le_left : Ω ⊓ V_x ≤ Ω) U_D, ?_⟩
  rw [map_add, hW_x, sobolevHkVecCastLEL_restrictVecHk (show 1 ≤ k + 2 by omega)]
  refine PiLp.ext fun a ↦ ?_
  change (restrictVecH1 _ w) a + (restrictVecH1 _ U_D_1) a = (restrictVecH1 _ u) a
  rw [restrictVecH1_apply, restrictVecH1_apply, restrictVecH1_apply, ← map_add]
  congr 1
  exact sub_add_cancel (u a) (U_D_1 a)

end LocalLifts

end TauCeti.PDE

