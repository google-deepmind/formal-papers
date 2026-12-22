/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.EllipticPDE.DomainInterpolation
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.BoundaryHarnack
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.ClosureTaylor
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.EvansKrylovInterior
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.FlattenedChart

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Chart Calculus, Derivative-Norm, and Closure-Lipschitz Helpers

Pure calculus and metric/Lipschitz helpers shared across boundary-chart Monge–Ampère estimates:

* `norm_fderiv_eq_iteratedFDeriv_one`, `abs_fderiv3_le_iteratedFDeriv_three`, and
  `abs_third_partial_comp_le`.
* `opNorm_bilin_le_of_entry_le`, `abs_sub_bilin_apply_le`, and `abs_sub_clm_apply_le`.
* `exists_closedBall_subset_of_isCompact_subset_isOpen` and `exists_lipschitz_fderiv_Ψ_comp_Φ`.
* `lipschitz_on_closure_of_fderiv_le`, `norm_le_on_closure_of_continuousOn`, and
  `isSymm_bilin_on_closure`.
-/

public section

noncomputable section

open PaperLib.PDE (dense_open_in_closure)
open Filter InnerProductSpace Matrix MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace TauCeti.PDE
section ChartCalculusHelpers

/-- For `f : E → ℝ`, `‖fderiv ℝ f x‖ = ‖iteratedFDeriv ℝ 1 f x‖`. -/
theorem norm_fderiv_eq_iteratedFDeriv_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x : E) : ‖fderiv ℝ f x‖ = ‖iteratedFDeriv ℝ 1 f x‖ := by
  rw [← (continuousMultilinearCurryFin1 ℝ E ℝ).norm_map]
  congr 1; ext v; simp

/-- Third Fréchet derivative evaluation matches `fderiv (iteratedFDeriv 2 f)` on open `W`. -/
theorem abs_fderiv3_le_iteratedFDeriv_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} (hW : IsOpen W) {f : E → ℝ} (hf : ContDiffOn ℝ 3 f W)
    {x : E} (hx : x ∈ W) (u v w : E) :
    |fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w| ≤
      ‖iteratedFDeriv ℝ 3 f x‖ * ‖u‖ * ‖v‖ * ‖w‖ := by
  have hf2 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ f)) W :=
    (hf.fderiv_of_isOpen (m := 2) hW (by norm_num)).fderiv_of_isOpen (m := 1) hW (by norm_num)
  have hd_ff : HasFDerivAt (fderiv ℝ (fderiv ℝ f))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x) x :=
    ((hf2.contDiffAt (hW.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hf_it2 : ContDiffAt ℝ 1 (iteratedFDeriv ℝ 2 f) x := by
    have h3 : ContDiffAt ℝ ((1 : ℕ) + 2 : ℕ) f x := by
      simpa using hf.contDiffAt (hW.mem_nhds hx)
    exact h3.iteratedFDeriv_right (m := 1) le_rfl
  have hd_it2 : HasFDerivAt (iteratedFDeriv ℝ 2 f) (fderiv ℝ (iteratedFDeriv ℝ 2 f) x) x :=
    (hf_it2.differentiableAt one_ne_zero).hasFDerivAt
  let ev1 : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ _ v)
  let ev2 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![v, w]
  have heq : (fun y ↦ ev1 (fderiv ℝ (fderiv ℝ f) y)) =
      fun y ↦ ev2 (iteratedFDeriv ℝ 2 f y) := by
    funext y
    simp only [ev1, ev2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousMultilinearMap.apply_apply, iteratedFDeriv_two_apply]
    rfl
  have h1 : HasFDerivAt (fun y ↦ ev1 (fderiv ℝ (fderiv ℝ f) y))
      (ev1.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x)) x := ev1.hasFDerivAt.comp x hd_ff
  have h2 : HasFDerivAt (fun y ↦ ev2 (iteratedFDeriv ℝ 2 f y))
      (ev2.comp (fderiv ℝ (iteratedFDeriv ℝ 2 f) x)) x := ev2.hasFDerivAt.comp x hd_it2
  rw [← heq] at h2
  have hval := congrArg (fun L ↦ L u) (h1.unique h2)
  simp only [ev1, ev2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousMultilinearMap.apply_apply] at hval
  rw [hval]
  calc |(fderiv ℝ (iteratedFDeriv ℝ 2 f) x u) ![v, w]|
      ≤ ‖fderiv ℝ (iteratedFDeriv ℝ 2 f) x u‖ * ∏ i : Fin 2, ‖![v, w] i‖ :=
        by simpa only [Real.norm_eq_abs] using
          ContinuousMultilinearMap.le_opNorm (fderiv ℝ (iteratedFDeriv ℝ 2 f) x u) ![v, w]
    _ = ‖fderiv ℝ (iteratedFDeriv ℝ 2 f) x u‖ * ‖v‖ * ‖w‖ := by
        simp [Fin.prod_univ_two, mul_assoc]
    _ ≤ (‖fderiv ℝ (iteratedFDeriv ℝ 2 f) x‖ * ‖u‖) * ‖v‖ * ‖w‖ := by
        gcongr; exact (fderiv ℝ (iteratedFDeriv ℝ 2 f) x).le_opNorm u
    _ = ‖iteratedFDeriv ℝ 3 f x‖ * ‖u‖ * ‖v‖ * ‖w‖ := by
        rw [norm_fderiv_iteratedFDeriv]

private lemma hasDerivAt_comp_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F} {y v : E}
    (hf : HasFDerivAt f f' y) :
    HasDerivAt (fun t : ℝ ↦ f (y + t • v)) (f' v) 0 := by
  have hcurve : HasDerivAt (fun t : ℝ ↦ y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have h0 : y + (0 : ℝ) • v = y := by simp
  have hf' : HasFDerivAt f f' (y + (0 : ℝ) • v) := h0.symm ▸ hf
  exact hf'.comp_hasDerivAt 0 hcurve

/-- Uniform 3rd-order derivative bound for `φ ∘ c.Φ` on `halfBall 0 0 r` (`r < c.R`). -/
theorem abs_third_partial_comp_le {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {Mφ C2Φ C3Φ r : ℝ}
    (hMφ : 0 ≤ Mφ) (hC2Φ : 0 ≤ C2Φ) (hr_lt : r < c.R)
    (hφ : ContDiffOn ℝ 3 φ Ω)
    (hφ_bdd : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ)
    (hΦ2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ)
    (hΦ3 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y‖ ≤ C3Φ)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 r)
    (p q s : Fin (m + 1)) :
    |fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (φ ∘ c.Φ) z (EuclideanSpace.single p 1))) y
        (EuclideanSpace.single q 1) (EuclideanSpace.single s 1)| ≤
      Mφ * (c.L ^ 3 + 3 * c.L * C2Φ + C3Φ) := by
  let ep : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single p 1
  let eq_ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single q 1
  let es : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single s 1
  have hep : ‖ep‖ = 1 := by simp [ep, PiLp.norm_single]
  have heq_n : ‖eq_‖ = 1 := by simp [eq_, PiLp.norm_single]
  have hes : ‖es‖ = 1 := by simp [es, PiLp.norm_single]
  have hopen : IsOpen (halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R) :=
    isOpen_halfBall 0 0 c.R
  have hy_R : y ∈ halfBall 0 0 c.R :=
    mem_halfBall.2 ⟨ball_subset_ball hr_lt.le (mem_halfBall.1 hy).1, (mem_halfBall.1 hy).2⟩
  have hy_ball : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R := (mem_halfBall.1 hy_R).1
  have hy_cb : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r :=
    ball_subset_closedBall (mem_halfBall.1 hy).1
  have hmaps : MapsTo c.Φ (halfBall 0 0 c.R) Ω := fun w hw ↦
    (c.mem_Ω_iff w (mem_halfBall.1 hw).1).2 (mem_halfBall.1 hw).2
  have hyΩ : c.Φ y ∈ Ω := hmaps hy_R
  have hΦ3_cd : ContDiffOn ℝ 3 c.Φ (halfBall 0 0 c.R) :=
    (c.contDiffOn_Φ.of_le (by norm_num)).mono fun w hw ↦ (mem_halfBall.1 hw).1
  have hφΦ : ContDiffOn ℝ 3 (φ ∘ c.Φ) (halfBall 0 0 c.R) := hφ.comp hΦ3_cd hmaps
  have hL_d := hasDerivAt_snd_partial_eq_snd_partial_deriv hopen hφΦ hy_R p q s
  have hnhds : ∀ᶠ t : ℝ in 𝓝 0, y + t • ep ∈ halfBall 0 0 c.R := by
    have hcont : Continuous (fun t : ℝ ↦ y + t • ep) := continuous_const.add (continuous_id.smul
      continuous_const)
    have hmem : halfBall 0 0 c.R ∈ 𝓝 (y + (0 : ℝ) • ep) := by
      rw [zero_smul, add_zero]; exact hopen.mem_nhds hy_R
    exact hcont.continuousAt.eventually hmem
  have hγ : HasDerivAt (fun t : ℝ ↦ y + t • ep) ep 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ep).const_add y
  have hΦd : HasFDerivAt c.Φ (fderiv ℝ c.Φ y) y :=
    ((hΦ3_cd.contDiffAt (hopen.mem_nhds hy_R)).differentiableAt (by norm_num)).hasFDerivAt
  have hΦ_line : HasDerivAt (fun t : ℝ ↦ c.Φ (y + t • ep)) (fderiv ℝ c.Φ y ep) 0 := by
    have hΦd' : HasFDerivAt c.Φ (fderiv ℝ c.Φ y) (y + (0 : ℝ) • ep) := by
      rwa [zero_smul, add_zero]
    exact hΦd'.comp_hasDerivAt 0 hγ
  have hΦ1_cd : ContDiffOn ℝ 2 (fderiv ℝ c.Φ) (halfBall 0 0 c.R) :=
    hΦ3_cd.fderiv_of_isOpen (m := 2) hopen (by norm_num)
  have hΦ2_cd : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ c.Φ)) (halfBall 0 0 c.R) :=
    hΦ1_cd.fderiv_of_isOpen (m := 1) hopen (by norm_num)
  have hDΦd : HasFDerivAt (fderiv ℝ c.Φ) (fderiv ℝ (fderiv ℝ c.Φ) y) y :=
    ((hΦ1_cd.contDiffAt (hopen.mem_nhds hy_R)).differentiableAt two_ne_zero).hasFDerivAt
  have hD2Φd : HasFDerivAt (fderiv ℝ (fderiv ℝ c.Φ))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y) y :=
    ((hΦ2_cd.contDiffAt (hopen.mem_nhds hy_R)).differentiableAt one_ne_zero).hasFDerivAt
  have hφ1_cd : ContDiffOn ℝ 2 (fderiv ℝ φ) Ω :=
    hφ.fderiv_of_isOpen (m := 2) hΩ_open (by norm_num)
  have hφ2_cd : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ φ)) Ω :=
    hφ1_cd.fderiv_of_isOpen (m := 1) hΩ_open (by norm_num)
  have hDφd : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) (c.Φ y)) (c.Φ y) :=
    ((hφ1_cd.contDiffAt (hΩ_open.mem_nhds hyΩ)).differentiableAt two_ne_zero).hasFDerivAt
  have hD2φd : HasFDerivAt (fderiv ℝ (fderiv ℝ φ))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) (c.Φ y)) (c.Φ y) :=
    ((hφ2_cd.contDiffAt (hΩ_open.mem_nhds hyΩ)).differentiableAt one_ne_zero).hasFDerivAt
  have hB : HasDerivAt (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ φ) (c.Φ (y + t • ep)))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) (c.Φ y) (fderiv ℝ c.Φ y ep)) 0 := by
    have hD2φd' : HasFDerivAt (fderiv ℝ (fderiv ℝ φ))
        (fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) (c.Φ y)) (c.Φ (y + (0 : ℝ) • ep)) := by
      rwa [zero_smul, add_zero]
    exact hD2φd'.comp_hasDerivAt 0 hΦ_line
  have hA : HasDerivAt (fun t : ℝ ↦ fderiv ℝ φ (c.Φ (y + t • ep)))
      (fderiv ℝ (fderiv ℝ φ) (c.Φ y) (fderiv ℝ c.Φ y ep)) 0 := by
    have hDφd' : HasFDerivAt (fderiv ℝ φ)
        (fderiv ℝ (fderiv ℝ φ) (c.Φ y)) (c.Φ (y + (0 : ℝ) • ep)) := by
      rwa [zero_smul, add_zero]
    exact hDφd'.comp_hasDerivAt 0 hΦ_line
  have hvq : HasDerivAt (fun t : ℝ ↦ fderiv ℝ c.Φ (y + t • ep) eq_)
      (fderiv ℝ (fderiv ℝ c.Φ) y ep eq_) 0 := by
    have hev := (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (m + 1))) eq_).hasFDerivAt.comp
      y hDΦd
    exact hasDerivAt_comp_line (v := ep) hev
  have hvs : HasDerivAt (fun t : ℝ ↦ fderiv ℝ c.Φ (y + t • ep) es)
      (fderiv ℝ (fderiv ℝ c.Φ) y ep es) 0 := by
    have hev := (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (m + 1))) es).hasFDerivAt.comp
      y hDΦd
    exact hasDerivAt_comp_line (v := ep) hev
  have hvqs : HasDerivAt (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ c.Φ) (y + t • ep) eq_ es)
      (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y ep eq_ es) 0 := by
    let E := EuclideanSpace ℝ (Fin (m + 1))
    let ev : (E →L[ℝ] E →L[ℝ] E) →L[ℝ] E :=
      (ContinuousLinearMap.apply ℝ E es).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) eq_)
    exact hasDerivAt_comp_line (v := ep) (ev.hasFDerivAt.comp y hD2Φd)
  have hterm1 := (hB.clm_apply hvq).clm_apply hvs
  have hterm2 := hA.clm_apply hvqs
  have hsum := hterm1.add hterm2
  have hev_eq : (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ (φ ∘ c.Φ)) (y + t • ep) eq_ es) =ᶠ[𝓝 0]
      fun t : ℝ ↦
        fderiv ℝ (fderiv ℝ φ) (c.Φ (y + t • ep))
          (fderiv ℝ c.Φ (y + t • ep) eq_) (fderiv ℝ c.Φ (y + t • ep) es) +
        fderiv ℝ φ (c.Φ (y + t • ep))
          (fderiv ℝ (fderiv ℝ c.Φ) (y + t • ep) eq_ es) := by
    filter_upwards [hnhds] with t ht
    have hpb := fderiv_fderiv_comp_eq_pullbackHess hopen hΩ_open (hφ.of_le (by norm_num))
      (hΦ3_cd.of_le (by norm_num)) hmaps ht
    have hval := congrArg (fun B ↦ B eq_ es) hpb
    simpa [pullbackHess_apply, add_comm] using hval
  have heq_val := hL_d.unique (hsum.congr_of_eventuallyEq hev_eq)
  simp only [zero_smul, add_zero] at heq_val
  rw [heq_val]
  have hL_nn : 0 ≤ c.L := by linarith [c.one_le_L_and_L'.1]
  have hDΦ_u : ∀ v : EuclideanSpace ℝ (Fin (m + 1)), ‖v‖ = 1 → ‖fderiv ℝ c.Φ y v‖ ≤ c.L :=
    fun v hv ↦ by
      calc ‖fderiv ℝ c.Φ y v‖ ≤ ‖fderiv ℝ c.Φ y‖ * ‖v‖ := (fderiv ℝ c.Φ y).le_opNorm v
        _ = ‖fderiv ℝ c.Φ y‖ := by rw [hv, mul_one]
        _ ≤ c.L := c.norm_fderiv_Φ_le y hy_ball
  have hD2Φ_u : ∀ u v : EuclideanSpace ℝ (Fin (m + 1)), ‖u‖ = 1 → ‖v‖ = 1 →
      ‖fderiv ℝ (fderiv ℝ c.Φ) y u v‖ ≤ C2Φ := fun u v hu hv ↦ by
    calc ‖fderiv ℝ (fderiv ℝ c.Φ) y u v‖
        ≤ ‖fderiv ℝ (fderiv ℝ c.Φ) y u‖ * ‖v‖ := (fderiv ℝ (fderiv ℝ c.Φ) y u).le_opNorm v
      _ = ‖fderiv ℝ (fderiv ℝ c.Φ) y u‖ := by rw [hv, mul_one]
      _ ≤ ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ * ‖u‖ := (fderiv ℝ (fderiv ℝ c.Φ) y).le_opNorm u
      _ = ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ := by rw [hu, mul_one]
      _ ≤ C2Φ := hΦ2 y hy_cb
  have hD3Φ_u : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y ep eq_ es‖ ≤ C3Φ := by
    calc ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y ep eq_ es‖
        ≤ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y ep eq_‖ * ‖es‖ :=
          (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y ep eq_).le_opNorm es
      _ = ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y ep eq_‖ := by rw [hes, mul_one]
      _ ≤ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y ep‖ * ‖eq_‖ :=
          (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y ep).le_opNorm eq_
      _ = ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y ep‖ := by rw [heq_n, mul_one]
      _ ≤ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y‖ * ‖ep‖ :=
          (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y).le_opNorm ep
      _ = ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y‖ := by rw [hep, mul_one]
      _ ≤ C3Φ := hΦ3 y hy_cb
  have hφ1_le : ‖fderiv ℝ φ (c.Φ y)‖ ≤ Mφ := by
    rw [norm_fderiv_eq_iteratedFDeriv_one]; exact hφ_bdd 1 (by norm_num) _ hyΩ
  have hφ2_le : ‖fderiv ℝ (fderiv ℝ φ) (c.Φ y)‖ ≤ Mφ := by
    rw [norm_fderiv_fderiv_eq_iteratedFDeriv_two]; exact hφ_bdd 2 (by norm_num) _ hyΩ
  have hφ2_ev : ∀ a b : EuclideanSpace ℝ (Fin (m + 1)),
      |fderiv ℝ (fderiv ℝ φ) (c.Φ y) a b| ≤ Mφ * ‖a‖ * ‖b‖ := fun a b ↦ by
    calc |fderiv ℝ (fderiv ℝ φ) (c.Φ y) a b|
        ≤ ‖fderiv ℝ (fderiv ℝ φ) (c.Φ y) a‖ * ‖b‖ :=
          by simpa only [Real.norm_eq_abs] using (fderiv ℝ (fderiv ℝ φ) (c.Φ y) a).le_opNorm b
      _ ≤ (‖fderiv ℝ (fderiv ℝ φ) (c.Φ y)‖ * ‖a‖) * ‖b‖ :=
          mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ φ) (c.Φ y)).le_opNorm a) (norm_nonneg _)
      _ ≤ (Mφ * ‖a‖) * ‖b‖ := by gcongr
  have ht1 : |fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) (c.Φ y) (fderiv ℝ c.Φ y ep)
      (fderiv ℝ c.Φ y eq_) (fderiv ℝ c.Φ y es)| ≤ Mφ * c.L ^ 3 := by
    have h := abs_fderiv3_le_iteratedFDeriv_three hΩ_open hφ hyΩ
      (fderiv ℝ c.Φ y ep) (fderiv ℝ c.Φ y eq_) (fderiv ℝ c.Φ y es)
    have h3 : ‖iteratedFDeriv ℝ 3 φ (c.Φ y)‖ ≤ Mφ := hφ_bdd 3 le_rfl _ hyΩ
    calc _ ≤ ‖iteratedFDeriv ℝ 3 φ (c.Φ y)‖ * ‖fderiv ℝ c.Φ y ep‖ *
            ‖fderiv ℝ c.Φ y eq_‖ * ‖fderiv ℝ c.Φ y es‖ := h
      _ ≤ Mφ * c.L * c.L * c.L := by
          have hp' := hDΦ_u ep hep; have hq' := hDΦ_u eq_ heq_n; have hs' := hDΦ_u es hes
          gcongr
      _ = Mφ * c.L ^ 3 := by ring
  have ht2 : |fderiv ℝ (fderiv ℝ φ) (c.Φ y) (fderiv ℝ (fderiv ℝ c.Φ) y ep eq_)
      (fderiv ℝ c.Φ y es)| ≤ Mφ * C2Φ * c.L := by
    calc _ ≤ Mφ * ‖fderiv ℝ (fderiv ℝ c.Φ) y ep eq_‖ * ‖fderiv ℝ c.Φ y es‖ := hφ2_ev _ _
      _ ≤ Mφ * C2Φ * c.L := by
          have h1 := hD2Φ_u ep eq_ hep heq_n; have h2 := hDΦ_u es hes; gcongr
  have ht3 : |fderiv ℝ (fderiv ℝ φ) (c.Φ y) (fderiv ℝ c.Φ y eq_)
      (fderiv ℝ (fderiv ℝ c.Φ) y ep es)| ≤ Mφ * c.L * C2Φ := by
    calc _ ≤ Mφ * ‖fderiv ℝ c.Φ y eq_‖ * ‖fderiv ℝ (fderiv ℝ c.Φ) y ep es‖ := hφ2_ev _ _
      _ ≤ Mφ * c.L * C2Φ := by
          have h1 := hDΦ_u eq_ heq_n; have h2 := hD2Φ_u ep es hep hes; gcongr
  have ht4 : |fderiv ℝ (fderiv ℝ φ) (c.Φ y) (fderiv ℝ c.Φ y ep)
      (fderiv ℝ (fderiv ℝ c.Φ) y eq_ es)| ≤ Mφ * c.L * C2Φ := by
    calc _ ≤ Mφ * ‖fderiv ℝ c.Φ y ep‖ * ‖fderiv ℝ (fderiv ℝ c.Φ) y eq_ es‖ := hφ2_ev _ _
      _ ≤ Mφ * c.L * C2Φ := by
          have h1 := hDΦ_u ep hep; have h2 := hD2Φ_u eq_ es heq_n hes; gcongr
  have ht5 : |fderiv ℝ φ (c.Φ y) (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y ep eq_ es)| ≤
      Mφ * C3Φ := by
    calc _ ≤ ‖fderiv ℝ φ (c.Φ y)‖ * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y ep eq_ es‖ :=
          by simpa only [Real.norm_eq_abs] using (fderiv ℝ φ (c.Φ y)).le_opNorm _
      _ ≤ Mφ * C3Φ := mul_le_mul hφ1_le hD3Φ_u (norm_nonneg _) hMφ
  simp only [add_apply]
  have ha1 := abs_add_le
    ((fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) (c.Φ y) (fderiv ℝ c.Φ y ep) (fderiv ℝ c.Φ y eq_) +
      fderiv ℝ (fderiv ℝ φ) (c.Φ y) (fderiv ℝ (fderiv ℝ c.Φ) y ep eq_)) (fderiv ℝ c.Φ y es) +
      fderiv ℝ (fderiv ℝ φ) (c.Φ y) (fderiv ℝ c.Φ y eq_) (fderiv ℝ (fderiv ℝ c.Φ) y ep es))
    (fderiv ℝ (fderiv ℝ φ) (c.Φ y) (fderiv ℝ c.Φ y ep) (fderiv ℝ (fderiv ℝ c.Φ) y eq_ es) +
      fderiv ℝ φ (c.Φ y) (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y ep eq_ es))
  simp only [add_apply] at ha1
  have ha2 := abs_add_le
    (fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) (c.Φ y) (fderiv ℝ c.Φ y ep) (fderiv ℝ c.Φ y eq_)
      (fderiv ℝ c.Φ y es) +
      fderiv ℝ (fderiv ℝ φ) (c.Φ y) (fderiv ℝ (fderiv ℝ c.Φ) y ep eq_) (fderiv ℝ c.Φ y es))
    (fderiv ℝ (fderiv ℝ φ) (c.Φ y) (fderiv ℝ c.Φ y eq_) (fderiv ℝ (fderiv ℝ c.Φ) y ep es))
  have ha3 := abs_add_le
    (fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) (c.Φ y) (fderiv ℝ c.Φ y ep) (fderiv ℝ c.Φ y eq_)
      (fderiv ℝ c.Φ y es))
    (fderiv ℝ (fderiv ℝ φ) (c.Φ y) (fderiv ℝ (fderiv ℝ c.Φ) y ep eq_) (fderiv ℝ c.Φ y es))
  have ha4 := abs_add_le
    (fderiv ℝ (fderiv ℝ φ) (c.Φ y) (fderiv ℝ c.Φ y ep) (fderiv ℝ (fderiv ℝ c.Φ) y eq_ es))
    (fderiv ℝ φ (c.Φ y) (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y ep eq_ es))
  have hlhs : Mφ * c.L ^ 3 + Mφ * C2Φ * c.L + Mφ * c.L * C2Φ + Mφ * c.L * C2Φ + Mφ * C3Φ =
      Mφ * (c.L ^ 3 + 3 * c.L * C2Φ + C3Φ) := by ring
  linarith only [ha1, ha2, ha3, ha4, ht1, ht2, ht3, ht4, ht5, hlhs]

/-- Operator-norm bound for a continuous bilinear form on `ℝⁿ` from entrywise bounds. -/
theorem opNorm_bilin_le_of_entry_le {n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ i j : Fin n, |B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ C) :
    ‖B‖ ≤ (n : ℝ) * C := by
  have hnC : 0 ≤ (n : ℝ) * C := mul_nonneg (Nat.cast_nonneg n) hC
  refine ContinuousLinearMap.opNorm_le_bound _ hnC fun a ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hnC (norm_nonneg a)) fun b ↦ ?_
  have ha : a = ∑ i : Fin n, a i • EuclideanSpace.single i 1 := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hb : b = ∑ k : Fin n, b k • EuclideanSpace.single k 1 := by
    ext m; simp [Finset.sum_apply, Pi.single_apply]
  have hexp : B a b = ∑ i : Fin n, ∑ k : Fin n,
      a i * b k * B (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) := by
    conv_lhs => rw [ha, hb]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [Real.norm_eq_abs, hexp]
  have hcs : ∀ v : EuclideanSpace ℝ (Fin n), ∑ i : Fin n, |v i| ≤ √(n : ℝ) * ‖v‖ := fun v ↦ by
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin n ↦ (1 : ℝ)) (fun i ↦ |v i|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at h
    have hnv : ∑ i : Fin n, v i ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by simp
    rw [hnv, Real.sqrt_sq (norm_nonneg v)] at h
    exact h
  calc |∑ i : Fin n, ∑ k : Fin n,
          a i * b k * B (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)|
      ≤ ∑ i : Fin n, ∑ k : Fin n,
          |a i * b k * B (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : Fin n, ∑ k : Fin n, |a i| * |b k| * C := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hB i k) (by positivity)
    _ = (∑ i : Fin n, |a i|) * (∑ k : Fin n, |b k|) * C := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rw [← Finset.sum_mul]
    _ ≤ (√(n : ℝ) * ‖a‖) * (√(n : ℝ) * ‖b‖) * C := by
        have h1 : 0 ≤ ∑ i : Fin n, |a i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have h2 : 0 ≤ ∑ k : Fin n, |b k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hcs a) (hcs b) h2 (by positivity)) hC
    _ = (n : ℝ) * C * ‖a‖ * ‖b‖ := by
        have : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
        calc (√(n : ℝ) * ‖a‖) * (√(n : ℝ) * ‖b‖) * C
            = (√(n : ℝ) * √(n : ℝ)) * C * ‖a‖ * ‖b‖ := by ring
          _ = (n : ℝ) * C * ‖a‖ * ‖b‖ := by rw [this]

/-- Three-factor perturbation inequality for continuous bilinear forms. -/
theorem abs_sub_bilin_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B₁ B₂ : E →L[ℝ] E →L[ℝ] ℝ) (v₁ v₂ w₁ w₂ : E) :
    |B₁ v₁ w₁ - B₂ v₂ w₂| ≤
      ‖B₁ - B₂‖ * ‖v₁‖ * ‖w₁‖ + ‖B₂‖ * ‖v₁ - v₂‖ * ‖w₁‖ + ‖B₂‖ * ‖v₂‖ * ‖w₁ - w₂‖ := by
  have hsplit : B₁ v₁ w₁ - B₂ v₂ w₂ =
      (B₁ - B₂) v₁ w₁ + B₂ (v₁ - v₂) w₁ + B₂ v₂ (w₁ - w₂) := by
    simp only [sub_apply, map_sub]
    ring
  rw [hsplit]
  have h1 : |(B₁ - B₂) v₁ w₁| ≤ ‖B₁ - B₂‖ * ‖v₁‖ * ‖w₁‖ := by
    calc |(B₁ - B₂) v₁ w₁| ≤ ‖(B₁ - B₂) v₁‖ * ‖w₁‖ :=
          by simpa only [Real.norm_eq_abs] using ((B₁ - B₂) v₁).le_opNorm w₁
      _ ≤ (‖B₁ - B₂‖ * ‖v₁‖) * ‖w₁‖ :=
          mul_le_mul_of_nonneg_right ((B₁ - B₂).le_opNorm v₁) (norm_nonneg _)
  have h2 : |B₂ (v₁ - v₂) w₁| ≤ ‖B₂‖ * ‖v₁ - v₂‖ * ‖w₁‖ := by
    calc |B₂ (v₁ - v₂) w₁| ≤ ‖B₂ (v₁ - v₂)‖ * ‖w₁‖ :=
          by simpa only [Real.norm_eq_abs] using (B₂ (v₁ - v₂)).le_opNorm w₁
      _ ≤ (‖B₂‖ * ‖v₁ - v₂‖) * ‖w₁‖ :=
          mul_le_mul_of_nonneg_right (B₂.le_opNorm (v₁ - v₂)) (norm_nonneg _)
  have h3 : |B₂ v₂ (w₁ - w₂)| ≤ ‖B₂‖ * ‖v₂‖ * ‖w₁ - w₂‖ := by
    calc |B₂ v₂ (w₁ - w₂)| ≤ ‖B₂ v₂‖ * ‖w₁ - w₂‖ :=
          by simpa only [Real.norm_eq_abs] using (B₂ v₂).le_opNorm (w₁ - w₂)
      _ ≤ (‖B₂‖ * ‖v₂‖) * ‖w₁ - w₂‖ :=
          mul_le_mul_of_nonneg_right (B₂.le_opNorm v₂) (norm_nonneg _)
  have ha1 := abs_add_le ((B₁ - B₂) v₁ w₁ + B₂ (v₁ - v₂) w₁) (B₂ v₂ (w₁ - w₂))
  have ha2 := abs_add_le ((B₁ - B₂) v₁ w₁) (B₂ (v₁ - v₂) w₁)
  linarith only [ha1, ha2, h1, h2, h3]

/-- Two-factor perturbation inequality for continuous linear functionals. -/
theorem abs_sub_clm_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L₁ L₂ : E →L[ℝ] ℝ) (v₁ v₂ : E) :
    |L₁ v₁ - L₂ v₂| ≤ ‖L₁ - L₂‖ * ‖v₁‖ + ‖L₂‖ * ‖v₁ - v₂‖ := by
  have hsplit : L₁ v₁ - L₂ v₂ = (L₁ - L₂) v₁ + L₂ (v₁ - v₂) := by
    simp only [sub_apply, map_sub]
    ring
  rw [hsplit]
  have h1 : |(L₁ - L₂) v₁| ≤ ‖L₁ - L₂‖ * ‖v₁‖ := by
    simpa only [Real.norm_eq_abs] using (L₁ - L₂).le_opNorm v₁
  have h2 : |L₂ (v₁ - v₂)| ≤ ‖L₂‖ * ‖v₁ - v₂‖ := by
    simpa only [Real.norm_eq_abs] using L₂.le_opNorm (v₁ - v₂)
  linarith only [abs_add_le ((L₁ - L₂) v₁) (L₂ (v₁ - v₂)), h1, h2]

/-- Compact subset `K` of an open set `V` in a metric space admits a uniform thickening radius
`δ > 0` such that `closedBall x δ ⊆ V` for all `x ∈ K`. -/
theorem exists_closedBall_subset_of_isCompact_subset_isOpen {E : Type*} [MetricSpace E]
    {K V : Set E} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, closedBall x δ ⊆ V := by
  classical
  have hrad : ∀ x : E, x ∈ K → ∃ ε : ℝ, 0 < ε ∧ ball x ε ⊆ V := fun x hx ↦
    Metric.isOpen_iff.1 hV x (hKV hx)
  let rfun : E → ℝ := fun x ↦ if hx : x ∈ K then (hrad x hx).choose else 1
  have hrfun_pos : ∀ x ∈ K, 0 < rfun x := fun x hx ↦ by
    simp only [rfun, hx, ↓reduceDIte]; exact (hrad x hx).choose_spec.1
  have hrfun_sub : ∀ x ∈ K, ball x (rfun x) ⊆ V := fun x hx ↦ by
    simp only [rfun, hx, ↓reduceDIte]; exact (hrad x hx).choose_spec.2
  have hcov : K ⊆ ⋃ x ∈ K, ball x (rfun x / 2) := fun x hx ↦
    mem_iUnion₂.2 ⟨x, hx, mem_ball_self (half_pos (hrfun_pos x hx))⟩
  obtain ⟨s, hsK, hs_fin, hs_cov⟩ := hK.elim_finite_subcover_image (fun x _ ↦ isOpen_ball) hcov
  let fs : Finset E := hs_fin.toFinset
  by_cases hne : fs.Nonempty
  · let δ : ℝ := (fs.inf' hne fun x ↦ rfun x / 2) / 2
    have hδ_pos : 0 < δ := by
      apply half_pos
      rw [Finset.lt_inf'_iff]
      intro x hx
      exact half_pos (hrfun_pos x (hsK (hs_fin.mem_toFinset.1 hx)))
    refine ⟨δ, hδ_pos, fun x hx w hw ↦ ?_⟩
    obtain ⟨y, hys, hxy⟩ := mem_iUnion₂.1 (hs_cov hx)
    have hyfs : y ∈ fs := hs_fin.mem_toFinset.2 hys
    have hδ_le : δ < rfun y / 2 := by
      have h1 : fs.inf' hne (fun z ↦ rfun z / 2) ≤ rfun y / 2 := Finset.inf'_le _ hyfs
      have h2 : 0 < rfun y / 2 := half_pos (hrfun_pos y (hsK hys))
      dsimp only [δ]; linarith
    refine hrfun_sub y (hsK hys) (mem_ball.2 ?_)
    calc dist w y ≤ dist w x + dist x y := dist_triangle w x y
      _ ≤ δ + dist x y := add_le_add (mem_closedBall.1 hw) le_rfl
      _ < rfun y / 2 + rfun y / 2 := add_lt_add hδ_le (mem_ball.1 hxy)
      _ = rfun y := by ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
    obtain ⟨y, hys, _⟩ := mem_iUnion₂.1 (hs_cov hx)
    have : y ∈ fs := hs_fin.mem_toFinset.2 hys
    simp [hne] at this

/-- Uniform Lipschitz constant for `y ↦ fderiv ℝ c.Ψ (c.Φ y)` on `closedBall 0 r` (`r < c.R`). -/
theorem exists_lipschitz_fderiv_Ψ_comp_Φ {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (c : GraphBoundaryChart m 5 Ω x₀) {r : ℝ} (hr_lt : r < c.R) :
    ∃ L_Ψ : ℝ, 0 ≤ L_Ψ ∧
      ∀ y₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ∀ y₂ ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
        ‖fderiv ℝ c.Ψ (c.Φ y₁) - fderiv ℝ c.Ψ (c.Φ y₂)‖ ≤ L_Ψ * dist y₁ y₂ := by
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r ⊆ ball 0 c.R :=
    closedBall_subset_ball hr_lt
  let g : EuclideanSpace ℝ (Fin (m + 1)) →
      (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) :=
    fun y ↦ fderiv ℝ c.Ψ (c.Φ y)
  have hg_cd : ContDiffOn ℝ 4 g (ball 0 c.R) :=
    (c.contDiffOn_Ψ.fderiv_of_isOpen (m := 4) c.isOpen_V (by norm_num)).comp
      (c.contDiffOn_Φ.of_le (by norm_num)) c.mapsTo_Φ
  have hdg_cont : ContinuousOn (fderiv ℝ g) (closedBall 0 r) :=
    (hg_cd.fderiv_of_isOpen (m := 3) isOpen_ball (by norm_num)).continuousOn.mono hsub
  obtain ⟨M, hM⟩ := (isCompact_closedBall
    (0 : EuclideanSpace ℝ (Fin (m + 1))) r).exists_bound_of_continuousOn hdg_cont
  refine ⟨max M 0, le_max_right _ _, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  have hlip : LipschitzOnWith (max M 0).toNNReal g (closedBall 0 r) :=
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun y hy ↦ (hg_cd.contDiffAt (isOpen_ball.mem_nhds (hsub hy))).differentiableAt
        (by norm_num))
      (fun y hy ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact ((hM y hy).trans (le_max_left _ _)).trans (Real.le_coe_toNNReal _))
      (convex_closedBall 0 r)
  have h := hlip.dist_le_mul y₁ hy₁ y₂ hy₂
  rw [Real.coe_toNNReal _ (le_max_right _ _)] at h
  simpa only [dist_eq_norm] using h

/-- Uniform Lipschitzness on `closure Ω` from continuous extension of a `C¹` map with bounded
derivative on open convex `Ω`. -/
theorem lipschitz_on_closure_of_fderiv_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_conv : Convex ℝ Ω) {G f : E → F} {L : ℝ} (hL : 0 ≤ L)
    (hG_cont : ContinuousOn G (closure Ω)) (hf_cd : ContDiffOn ℝ 1 f Ω)
    (hG_eq : ∀ x ∈ Ω, G x = f x) (hDf : ∀ x ∈ Ω, ‖fderiv ℝ f x‖ ≤ L)
    {x y : E} (hx : x ∈ closure Ω) (hy : y ∈ closure Ω) :
    ‖G x - G y‖ ≤ L * dist x y := by
  have hlipΩ : LipschitzOnWith L.toNNReal f Ω :=
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun z hz ↦ (hf_cd.contDiffAt (hΩ_open.mem_nhds hz)).differentiableAt one_ne_zero)
      (fun z hz ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (hDf z hz).trans (Real.le_coe_toNNReal L))
      hΩ_conv
  have hcl : IsClosed {p : closure Ω × closure Ω | ‖G p.1 - G p.2‖ ≤ L * dist p.1.val p.2.val} := by
    have hc1 : Continuous (fun z : closure Ω ↦ G z.val) :=
      continuousOn_iff_continuous_domRestrict.1 hG_cont
    refine isClosed_le ((hc1.comp continuous_fst).sub (hc1.comp continuous_snd)).norm ?_
    exact continuous_const.mul
      (continuous_dist.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_subtypeVal.comp continuous_snd)))
  have hdense : Dense ({z : closure Ω | (z : E) ∈ Ω} ×ˢ {z : closure Ω | (z : E) ∈ Ω}) :=
    (dense_open_in_closure Ω).prod (dense_open_in_closure Ω)
  have hsub : ({z : closure Ω | (z : E) ∈ Ω} ×ˢ {z : closure Ω | (z : E) ∈ Ω}) ⊆
      {p : closure Ω × closure Ω | ‖G p.1 - G p.2‖ ≤ L * dist p.1.val p.2.val} := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    change ‖G a.val - G b.val‖ ≤ L * dist a.val b.val
    rw [hG_eq a.val ha, hG_eq b.val hb]
    have h := hlipΩ.dist_le_mul a.val ha b.val hb
    rw [Real.coe_toNNReal L hL, dist_eq_norm] at h
    simpa [dist_eq_norm] using h
  have hmem := closure_minimal hsub hcl (by
    rw [hdense.closure_eq]; exact mem_univ (⟨x, hx⟩, ⟨y, hy⟩))
  exact hmem

/-- Norm bound extended from `Ω` to `closure Ω` by continuity. -/
theorem norm_le_on_closure_of_continuousOn {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {Ω : Set E} {G : E → F} {M : ℝ}
    (hG_cont : ContinuousOn G (closure Ω)) (hΩ : ∀ x ∈ Ω, ‖G x‖ ≤ M)
    {x : E} (hx : x ∈ closure Ω) : ‖G x‖ ≤ M := by
  have hc : Continuous (fun z : closure Ω ↦ G z.val) :=
    continuousOn_iff_continuous_domRestrict.1 hG_cont
  have hcl : IsClosed {z : closure Ω | ‖G z.val‖ ≤ M} :=
    isClosed_le hc.norm continuous_const
  exact closure_minimal (fun z hz ↦ hΩ z.val hz) hcl (by
    rw [(dense_open_in_closure Ω).closure_eq]; exact mem_univ ⟨x, hx⟩)

/-- Symmetry of a continuous bilinear-form field extends from `Ω` to `closure Ω`. -/
theorem isSymm_bilin_on_closure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {B : E → (E →L[ℝ] E →L[ℝ] ℝ)}
    (hB_cont : ContinuousOn B (closure Ω))
    (hB_symm : ∀ x ∈ Ω, ∀ v w : E, B x v w = B x w v)
    {x : E} (hx : x ∈ closure Ω) (v w : E) : B x v w = B x w v := by
  have hc : Continuous (fun z : closure Ω ↦ B z.val) :=
    continuousOn_iff_continuous_domRestrict.1 hB_cont
  let ev1 : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ _ v)
  let ev2 : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ _ w)
  have hcl : IsClosed {z : closure Ω | ev1 (B z.val) = ev2 (B z.val)} :=
    isClosed_eq (ev1.continuous.comp hc) (ev2.continuous.comp hc)
  exact closure_minimal (fun z hz ↦ hB_symm z.val hz v w) hcl (by
    rw [(dense_open_in_closure Ω).closure_eq]; exact mem_univ ⟨x, hx⟩)

end ChartCalculusHelpers

end TauCeti.PDE

end
