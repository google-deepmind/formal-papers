module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Analysis.ODE.GlobalSolution
public import TauCeti.Analysis.ODE.Nonautonomous
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Global ODE Transport Flows and Wasserstein Pushforward Stability

Develops global flow estimates for autonomous (`ODE.globalSolution`) and nonautonomous
(`ODE.nonautonomousSolution`) Lipschitz ODEs on Banach spaces, measure pushforward preservation of
bounded support and absolute continuity, and equal-mass Wasserstein pushforward stability estimates:

1. **Autonomous global flow estimates (`ODE.globalSolution`)**: displacement bounds for uniformly
   bounded vector fields, Grönwall vector-field perturbation bounds (`gronwallBound` and explicit
   `L > 0` / `L = 0` forms), spatial Lipschitz estimates, the bi-Lipschitz homeomorphism
   `ODE.globalSolutionHomeomorph`, and preservation of bounded support (`closedBall` null
   complements and topological `Measure.support`) and `≪ volume` under measure pushforward.
2. **Nonautonomous global flow estimates (`ODE.nonautonomousSolution`)**: agreement with
   `ODE.globalSolution`, Grönwall vector-field perturbation estimates, spatial `LipschitzWith`
   packaging, displacement bounds, the bi-Lipschitz homeomorphism
   `ODE.nonautonomousSolutionHomeomorph`, and preservation of bounded support and `≪ volume` under
   measure pushforward.
3. **Equal-mass Wasserstein pushforward stability**: spatial Lipschitz contraction, displacement,
   and vector-field perturbation bounds for `TauCeti.wassersteinEDist` under autonomous and
   nonautonomous flows, together with a sharpness witness on `ℝ`.

## Main declarations

- **Autonomous flows**: `ODE.dist_globalSolution_self_le`, `ODE.globalSolution_const_one`,
  `ODE.dist_globalSolution_perturbation_le`, `ODE.dist_globalSolution_perturbation_le_of_pos`,
  `ODE.dist_globalSolution_perturbation_le_of_eq_zero`, `ODE.lipschitzWith_globalSolution`,
  `ODE.globalSolutionHomeomorph`, `ODE.measure_map_globalSolution_compl_closedBall_eq_zero`,
  `ODE.support_map_globalSolution_subset_closedBall`, `ODE.absolutelyContinuous_map_globalSolution`.
- **Nonautonomous flows**: `ODE.exists_norm_zero_le_of_point`,
  `ODE.nonautonomousSolution_eq_globalSolution`, `ODE.dist_nonautonomousSolution_perturbation_le`,
  `ODE.dist_nonautonomousSolution_perturbation_le_of_pos`,
  `ODE.dist_nonautonomousSolution_perturbation_le_of_eq_zero`,
  `ODE.lipschitzWith_nonautonomousSolution`, `ODE.dist_nonautonomousSolution_self_le`,
  `ODE.nonautonomousSolutionHomeomorph`,
  `ODE.measure_map_nonautonomousSolution_compl_closedBall_eq_zero`,
  `ODE.support_map_nonautonomousSolution_subset_closedBall`,
  `ODE.absolutelyContinuous_map_nonautonomousSolution`.
- **Wasserstein stability**: `TauCeti.wassersteinEDist_map_globalSolution_le`,
  `TauCeti.wassersteinEDist_self_map_globalSolution_le`,
  `TauCeti.wassersteinEDist_self_map_globalSolution_top_le`,
  `TauCeti.wassersteinEDist_dirac_zero_map_globalSolution_const_one`,
  `TauCeti.wassersteinEDist_map_globalSolution_perturbation_le`,
  `TauCeti.wassersteinEDist_map_globalSolution_perturbation_le_exp_mul`,
  `TauCeti.wassersteinEDist_map_nonautonomousSolution_le`,
  `TauCeti.wassersteinEDist_self_map_nonautonomousSolution_le`,
  `TauCeti.wassersteinEDist_self_map_nonautonomousSolution_top_le`,
  `TauCeti.wassersteinEDist_map_nonautonomousSolution_perturbation_le`,
  `TauCeti.wassersteinEDist_map_nonautonomousSolution_perturbation_le_exp_mul`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace ODE

section Autonomous

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Displacement bound for `ODE.globalSolution` under a uniform norm bound on the vector field. -/
theorem dist_globalSolution_self_le (v : E → E) {L : ℝ≥0} (hv : LipschitzWith L v)
    {M : ℝ} (hM : ∀ x, ‖v x‖ ≤ M) (x : E) (t : ℝ) :
    dist (globalSolution v hv x t) x ≤ |t| * M := by
  rw [dist_eq_norm, globalSolution_eq_integral v hv x t, add_sub_cancel_left]
  calc ‖∫ s in (0 : ℝ)..t, v (globalSolution v hv x s)‖
      ≤ M * |t - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun _ _ ↦ hM _
    _ = |t| * M := by rw [sub_zero, mul_comm]

/-- Exact trajectory of the unit constant vector field on `ℝ`, witnessing sharpness of
`ODE.dist_globalSolution_self_le` with `M = 1`. -/
theorem globalSolution_const_one (x t : ℝ) :
    globalSolution (fun _ : ℝ ↦ (1 : ℝ)) (LipschitzWith.const 1) x t = x + t := by
  have h := eq_globalSolution (fun _ : ℝ ↦ (1 : ℝ)) (LipschitzWith.const 1)
    (γ := fun u ↦ x + u) (fun u ↦ by simpa using (hasDerivAt_id u).const_add x)
  simpa using (congrFun h t).symm

private theorem gronwallBound_split (δ K ε x : ℝ) :
    gronwallBound δ K ε x = Real.exp (K * x) * δ + gronwallBound 0 K ε x := by
  by_cases hK : K = 0
  · subst hK
    rw [congrFun (gronwallBound_K0 δ ε) x, congrFun (gronwallBound_K0 0 ε) x]
    simp
  · rw [congrFun (gronwallBound_of_K_ne_0 hK) x, congrFun (gronwallBound_of_K_ne_0 hK) x]
    ring

private theorem dist_globalSolution_perturbation_le_of_nonneg (v w : E → E) {L L' : ℝ≥0}
    (hv : LipschitzWith L v) (hw : LipschitzWith L' w) {D : ℝ} (hD : ∀ x, ‖v x - w x‖ ≤ D)
    (x y : E) {t : ℝ} (ht : 0 ≤ t) :
    dist (globalSolution v hv x t) (globalSolution w hw y t) ≤
      Real.exp (L * t) * dist x y + gronwallBound 0 L D t := by
  have happrox := dist_le_of_approx_trajectories_ODE (v := fun _ z ↦ v z) (K := L)
    (a := 0) (b := t) (f := globalSolution v hv x) (g := globalSolution w hw y)
    (f' := fun s ↦ v (globalSolution v hv x s)) (g' := fun s ↦ w (globalSolution w hw y s))
    (εf := 0) (εg := D) (δ := dist x y) (fun _ ↦ hv)
    (continuous_globalSolution_apply v hv x).continuousOn
    (fun s _ ↦ (hasDerivAt_globalSolution v hv x s).hasDerivWithinAt) (fun s _ ↦ by simp)
    (continuous_globalSolution_apply w hw y).continuousOn
    (fun s _ ↦ (hasDerivAt_globalSolution w hw y s).hasDerivWithinAt)
    (fun s _ ↦ by simpa [dist_eq_norm, norm_sub_rev] using hD (globalSolution w hw y s))
    (by simp) t ⟨ht, le_rfl⟩
  rwa [zero_add, sub_zero, gronwallBound_split] at happrox

/-- **Vector-field perturbation Grönwall bound** for autonomous global solutions: comparing the
flows of two Lipschitz vector fields `v` and `w` with `‖v x - w x‖ ≤ D` bounds the distance of
their trajectories by `exp (L * |t|) * dist x y + gronwallBound 0 L D |t|`. -/
theorem dist_globalSolution_perturbation_le (v w : E → E) {L L' : ℝ≥0}
    (hv : LipschitzWith L v) (hw : LipschitzWith L' w) {D : ℝ} (hD : ∀ x, ‖v x - w x‖ ≤ D)
    (x y : E) (t : ℝ) :
    dist (globalSolution v hv x t) (globalSolution w hw y t) ≤
      Real.exp (L * |t|) * dist x y + gronwallBound 0 L D |t| := by
  rcases le_total 0 t with ht | ht
  · simpa only [abs_of_nonneg ht] using
      dist_globalSolution_perturbation_le_of_nonneg v w hv hw hD x y ht
  · have hD' : ∀ z, ‖(-v z) - (-w z)‖ ≤ D := fun z ↦ by
      simpa only [neg_sub_neg, norm_sub_rev] using hD z
    have h := dist_globalSolution_perturbation_le_of_nonneg (fun z ↦ -v z) (fun z ↦ -w z)
      hv.neg hw.neg hD' x y (t := -t) (neg_nonneg.2 ht)
    rw [← globalSolution_neg v hv x (-t), ← globalSolution_neg w hw y (-t), neg_neg] at h
    simpa only [abs_of_nonpos ht] using h

/-- Explicit `L > 0` form of `ODE.dist_globalSolution_perturbation_le`, with inhomogeneous term
`(exp (L * |t|) - 1) / L * D`. -/
theorem dist_globalSolution_perturbation_le_of_pos (v w : E → E) {L L' : ℝ≥0}
    (hv : LipschitzWith L v) (hw : LipschitzWith L' w) (hL : 0 < L)
    {D : ℝ} (hD : ∀ x, ‖v x - w x‖ ≤ D) (x y : E) (t : ℝ) :
    dist (globalSolution v hv x t) (globalSolution w hw y t) ≤
      Real.exp (L * |t|) * dist x y + (Real.exp (L * |t|) - 1) / L * D := by
  refine (dist_globalSolution_perturbation_le v w hv hw hD x y t).trans_eq ?_
  rw [congrFun (gronwallBound_of_K_ne_0 (NNReal.coe_ne_zero.2 hL.ne')) |t|]
  ring

/-- Explicit `L = 0` form of `ODE.dist_globalSolution_perturbation_le`, giving
`dist x y + |t| * D`. -/
theorem dist_globalSolution_perturbation_le_of_eq_zero (v w : E → E) {L L' : ℝ≥0}
    (hv : LipschitzWith L v) (hw : LipschitzWith L' w) (hL : L = 0)
    {D : ℝ} (hD : ∀ x, ‖v x - w x‖ ≤ D) (x y : E) (t : ℝ) :
    dist (globalSolution v hv x t) (globalSolution w hw y t) ≤ dist x y + |t| * D := by
  subst hL
  refine (dist_globalSolution_perturbation_le v w hv hw hD x y t).trans_eq ?_
  simp only [NNReal.coe_zero, zero_mul, Real.exp_zero, one_mul,
    congrFun (gronwallBound_K0 0 D) |t|]
  ring

/-- Spatial Lipschitz bound for the time-`t` map of `ODE.globalSolution`. -/
theorem lipschitzWith_globalSolution (v : E → E) {L : ℝ≥0} (hv : LipschitzWith L v) (t : ℝ) :
    LipschitzWith ⟨Real.exp (L * |t|), (Real.exp_pos _).le⟩ fun x ↦ globalSolution v hv x t :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    change dist (globalSolution v hv x t) (globalSolution v hv y t) ≤ Real.exp (L * |t|) * dist x y
    rw [mul_comm]
    exact dist_globalSolution_le v hv x y t

/-- The time-`t` map of `ODE.globalSolution` packaged as a bi-Lipschitz homeomorphism of `E`,
with inverse given by the backward time-`(-t)` map. -/
@[expose]
def globalSolutionHomeomorph (v : E → E) {L : ℝ≥0} (hv : LipschitzWith L v) (t : ℝ) :
    E ≃ₜ E where
  toFun x := globalSolution v hv x t
  invFun x := globalSolution v hv x (-t)
  left_inv x := by dsimp only; rw [← globalSolution_add, add_neg_cancel, globalSolution_zero]
  right_inv x := by dsimp only; rw [← globalSolution_add, neg_add_cancel, globalSolution_zero]
  continuous_toFun := (lipschitzWith_globalSolution v hv t).continuous
  continuous_invFun := (lipschitzWith_globalSolution v hv (-t)).continuous

/-- Definitional unfolding of `ODE.globalSolutionHomeomorph`. -/
theorem globalSolutionHomeomorph_def (v : E → E) {L : ℝ≥0} (hv : LipschitzWith L v) (t : ℝ) :
    globalSolutionHomeomorph v hv t =
      { toFun := fun x ↦ globalSolution v hv x t
        invFun := fun x ↦ globalSolution v hv x (-t)
        left_inv := fun x ↦ by
          dsimp only; rw [← globalSolution_add, add_neg_cancel, globalSolution_zero]
        right_inv := fun x ↦ by
          dsimp only; rw [← globalSolution_add, neg_add_cancel, globalSolution_zero]
        continuous_toFun := (lipschitzWith_globalSolution v hv t).continuous
        continuous_invFun := (lipschitzWith_globalSolution v hv (-t)).continuous } :=
  rfl

@[simp, grind =]
theorem globalSolutionHomeomorph_apply (v : E → E) {L : ℝ≥0} (hv : LipschitzWith L v)
    (t : ℝ) (x : E) :
    globalSolutionHomeomorph v hv t x = globalSolution v hv x t :=
  rfl

@[simp, grind =]
theorem globalSolutionHomeomorph_symm (v : E → E) {L : ℝ≥0} (hv : LipschitzWith L v) (t : ℝ) :
    (globalSolutionHomeomorph v hv t).symm = globalSolutionHomeomorph v hv (-t) := by
  ext x; rfl

@[simp]
theorem globalSolutionHomeomorph_zero (v : E → E) {L : ℝ≥0} (hv : LipschitzWith L v) :
    globalSolutionHomeomorph v hv 0 = Homeomorph.refl E := by
  ext x; exact globalSolution_zero v hv x

/-- Group-composition law for `ODE.globalSolutionHomeomorph`. -/
theorem globalSolutionHomeomorph_add (v : E → E) {L : ℝ≥0} (hv : LipschitzWith L v) (t s : ℝ) :
    globalSolutionHomeomorph v hv (t + s) =
      (globalSolutionHomeomorph v hv t).trans (globalSolutionHomeomorph v hv s) := by
  ext x; exact globalSolution_add v hv x t s

end Autonomous

section AutonomousMeasure

/-- **Bounded-support preservation** under `ODE.globalSolution`: if `μ` is supported in
`closedBall 0 R` and `‖v x‖ ≤ M` everywhere, then the pushforward at time `t` is supported in
`closedBall 0 (R + |t| * M)`. -/
theorem measure_map_globalSolution_compl_closedBall_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (v : E → E) {L : ℝ≥0} (hv : LipschitzWith L v) {M : ℝ} (hM : ∀ x, ‖v x‖ ≤ M)
    {μ : Measure E} {R : ℝ} (hR : μ (closedBall (0 : E) R)ᶜ = 0) (t : ℝ) :
    (μ.map fun x ↦ globalSolution v hv x t) (closedBall (0 : E) (R + |t| * M))ᶜ = 0 := by
  rw [Measure.map_apply (lipschitzWith_globalSolution v hv t).continuous.measurable
    isClosed_closedBall.measurableSet.compl]
  refine measure_mono_null (fun x hx ↦ ?_) hR
  simp only [mem_preimage, mem_compl_iff, mem_closedBall_zero_iff] at hx ⊢
  intro hxR
  apply hx
  have hd := dist_globalSolution_self_le v hv hM x t
  rw [dist_eq_norm] at hd
  linarith [norm_le_norm_add_norm_sub' (globalSolution v hv x t) x]

/-- Topological `Measure.support` form of bounded-support preservation under
`ODE.globalSolution`. -/
theorem support_map_globalSolution_subset_closedBall {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (v : E → E) {L : ℝ≥0} (hv : LipschitzWith L v) {M : ℝ} (hM : ∀ x, ‖v x‖ ≤ M)
    {μ : Measure E} {R : ℝ} (hR : μ.support ⊆ closedBall (0 : E) R) (t : ℝ) :
    (μ.map fun x ↦ globalSolution v hv x t).support ⊆ closedBall (0 : E) (R + |t| * M) := by
  change (μ.map (globalSolutionHomeomorph v hv t)).support ⊆ closedBall (0 : E) (R + |t| * M)
  rw [Measure.support_map_homeomorph]
  rintro _ ⟨x, hx, rfl⟩
  rw [globalSolutionHomeomorph_apply, mem_closedBall_zero_iff]
  have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 (hR hx)
  have hd := dist_globalSolution_self_le v hv hM x t
  rw [dist_eq_norm] at hd
  linarith [norm_le_norm_add_norm_sub' (globalSolution v hv x t) x]

/-- **Absolute continuity preservation** under `ODE.globalSolution`: pushing forward an absolutely
continuous Borel measure on a finite-dimensional real normed space along a Lipschitz flow preserves
`≪ volume`. -/
theorem absolutelyContinuous_map_globalSolution {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
    [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    (v : E → E) {L : ℝ≥0} (hv : LipschitzWith L v) {μ : Measure E} (hμ : μ ≪ volume) (t : ℝ) :
    (μ.map fun x ↦ globalSolution v hv x t) ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_
  rw [Measure.map_apply (lipschitzWith_globalSolution v hv t).continuous.measurable hs]
  apply hμ
  have himg : (fun x ↦ globalSolution v hv x t) ⁻¹' s ⊆
      (fun y ↦ globalSolution v hv y (-t)) '' s := fun x hx ↦
    ⟨globalSolution v hv x t, hx, by
      dsimp only; rw [← globalSolution_add, add_neg_cancel, globalSolution_zero]⟩
  exact measure_mono_null himg
    ((lipschitzWith_globalSolution v hv (-t)).lipschitzOnWith.addHaar_image_eq_zero
      volume volume le_rfl hvol)

end AutonomousMeasure

/-- For a spatially `L`-Lipschitz time-dependent vector field, uniform boundedness along any
single point `x₀` implies uniform boundedness along `0`. -/
theorem exists_norm_zero_le_of_point {E : Type*} [SeminormedAddCommGroup E] {v : ℝ → E → E}
    {L : ℝ≥0} (hv_lip : ∀ t, LipschitzWith L (v t)) (h : ∃ x₀ M₀, ∀ t, ‖v t x₀‖ ≤ M₀) :
    ∃ M, ∀ t, ‖v t 0‖ ≤ M := by
  obtain ⟨x₀, M₀, hM₀⟩ := h
  refine ⟨M₀ + L * ‖x₀‖, fun t ↦ ?_⟩
  have hlip : ‖v t 0 - v t x₀‖ ≤ L * ‖x₀‖ := by
    simpa [dist_eq_norm] using (hv_lip t).dist_le_mul 0 x₀
  linarith [norm_sub_norm_le (v t 0) (v t x₀), hM₀ t]

section NonautonomousFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Agreement of `ODE.nonautonomousSolution` with `ODE.globalSolution` when `v` is autonomous. -/
theorem nonautonomousSolution_eq_globalSolution (v : E → E) {L : ℝ≥0} (hv : LipschitzWith L v)
    (s : ℝ) (x : E) (t : ℝ) :
    nonautonomousSolution (fun _ ↦ v) (fun _ ↦ continuous_const) (fun _ ↦ hv) s x t =
      globalSolution v hv x (t - s) := by
  have h := congrFun (eq_nonautonomousSolution (fun _ ↦ v) (fun _ ↦ continuous_const)
    (fun _ ↦ hv) (γ := fun u ↦ globalSolution v hv x (u - s))
    (fun u ↦ (hasDerivAt_globalSolution v hv x (u - s)).comp_sub_const u s) s) t
  simpa only [sub_self, globalSolution_zero] using h.symm

private theorem dist_nonautonomousSolution_perturbation_le_of_le (v w : ℝ → E → E) {L L' : ℝ≥0}
    (hv_cont : ∀ x, Continuous fun t ↦ v t x) (hv_lip : ∀ t, LipschitzWith L (v t))
    (hw_cont : ∀ x, Continuous fun t ↦ w t x) (hw_lip : ∀ t, LipschitzWith L' (w t))
    {D : ℝ} (hD : ∀ u z, ‖v u z - w u z‖ ≤ D)
    {s t : ℝ} (hst : s ≤ t) (x y : E) :
    dist (nonautonomousSolution v hv_cont hv_lip s x t)
      (nonautonomousSolution w hw_cont hw_lip s y t) ≤
      Real.exp (L * (t - s)) * dist x y + gronwallBound 0 L D (t - s) := by
  have happrox := dist_le_of_approx_trajectories_ODE (v := v) (K := L) (a := s) (b := t)
    (f := nonautonomousSolution v hv_cont hv_lip s x)
    (g := nonautonomousSolution w hw_cont hw_lip s y)
    (f' := fun u ↦ v u (nonautonomousSolution v hv_cont hv_lip s x u))
    (g' := fun u ↦ w u (nonautonomousSolution w hw_cont hw_lip s y u))
    (εf := 0) (εg := D) (δ := dist x y) hv_lip
    (continuous_nonautonomousSolution_apply v hv_cont hv_lip s x).continuousOn
    (fun u _ ↦ (hasDerivAt_nonautonomousSolution v hv_cont hv_lip s x u).hasDerivWithinAt)
    (fun u _ ↦ by simp)
    (continuous_nonautonomousSolution_apply w hw_cont hw_lip s y).continuousOn
    (fun u _ ↦ (hasDerivAt_nonautonomousSolution w hw_cont hw_lip s y u).hasDerivWithinAt)
    (fun u _ ↦ by
      simpa [dist_eq_norm, norm_sub_rev] using
        hD u (nonautonomousSolution w hw_cont hw_lip s y u))
    (by simp) t ⟨hst, le_rfl⟩
  rwa [zero_add, gronwallBound_split] at happrox

/-- **Grönwall perturbation bound** between two nonautonomous global solutions `v` and `w` on any
time pair `(s, t)`. -/
theorem dist_nonautonomousSolution_perturbation_le (v w : ℝ → E → E) {L L' : ℝ≥0}
    (hv_cont : ∀ x, Continuous fun t ↦ v t x) (hv_lip : ∀ t, LipschitzWith L (v t))
    (hw_cont : ∀ x, Continuous fun t ↦ w t x) (hw_lip : ∀ t, LipschitzWith L' (w t))
    {D : ℝ} (hD : ∀ u z, ‖v u z - w u z‖ ≤ D)
    (s t : ℝ) (x y : E) :
    dist (nonautonomousSolution v hv_cont hv_lip s x t)
      (nonautonomousSolution w hw_cont hw_lip s y t) ≤
      Real.exp (L * |t - s|) * dist x y + gronwallBound 0 L D |t - s| := by
  rcases le_total s t with hst | hts
  · simpa only [abs_of_nonneg (sub_nonneg.2 hst)] using
      dist_nonautonomousSolution_perturbation_le_of_le v w hv_cont hv_lip hw_cont hw_lip hD hst x y
  · have h := dist_nonautonomousSolution_perturbation_le_of_le
      (fun u z ↦ -v (-u) z) (fun u z ↦ -w (-u) z)
      (fun z ↦ ((hv_cont z).comp continuous_neg).neg) (fun u ↦ (hv_lip (-u)).neg)
      (fun z ↦ ((hw_cont z).comp continuous_neg).neg) (fun u ↦ (hw_lip (-u)).neg)
      (fun u z ↦ by simpa only [neg_sub_neg, norm_sub_rev] using hD (-u) z) (neg_le_neg hts) x y
    rw [← nonautonomousSolution_neg v hv_cont hv_lip s x (-t),
      ← nonautonomousSolution_neg w hw_cont hw_lip s y (-t), neg_neg] at h
    rwa [show -t - -s = |t - s| by rw [abs_of_nonpos (sub_nonpos.2 hts)]; ring] at h

/-- Explicit `L > 0` form of `ODE.dist_nonautonomousSolution_perturbation_le`. -/
theorem dist_nonautonomousSolution_perturbation_le_of_pos (v w : ℝ → E → E) {L L' : ℝ≥0}
    (hv_cont : ∀ x, Continuous fun t ↦ v t x) (hv_lip : ∀ t, LipschitzWith L (v t))
    (hw_cont : ∀ x, Continuous fun t ↦ w t x) (hw_lip : ∀ t, LipschitzWith L' (w t))
    (hL : 0 < L) {D : ℝ} (hD : ∀ u z, ‖v u z - w u z‖ ≤ D)
    (s t : ℝ) (x y : E) :
    dist (nonautonomousSolution v hv_cont hv_lip s x t)
      (nonautonomousSolution w hw_cont hw_lip s y t) ≤
      Real.exp (L * |t - s|) * dist x y + (Real.exp (L * |t - s|) - 1) / L * D := by
  refine (dist_nonautonomousSolution_perturbation_le v w hv_cont hv_lip
    hw_cont hw_lip hD s t x y).trans_eq ?_
  rw [congrFun (gronwallBound_of_K_ne_0 (NNReal.coe_ne_zero.2 hL.ne')) |t - s|]
  ring

/-- Explicit `L = 0` form of `ODE.dist_nonautonomousSolution_perturbation_le`. -/
theorem dist_nonautonomousSolution_perturbation_le_of_eq_zero (v w : ℝ → E → E) {L L' : ℝ≥0}
    (hv_cont : ∀ x, Continuous fun t ↦ v t x) (hv_lip : ∀ t, LipschitzWith L (v t))
    (hw_cont : ∀ x, Continuous fun t ↦ w t x) (hw_lip : ∀ t, LipschitzWith L' (w t))
    (hL : L = 0) {D : ℝ} (hD : ∀ u z, ‖v u z - w u z‖ ≤ D)
    (s t : ℝ) (x y : E) :
    dist (nonautonomousSolution v hv_cont hv_lip s x t)
      (nonautonomousSolution w hw_cont hw_lip s y t) ≤ dist x y + |t - s| * D := by
  subst hL
  refine (dist_nonautonomousSolution_perturbation_le v w hv_cont hv_lip
    hw_cont hw_lip hD s t x y).trans_eq ?_
  simp only [NNReal.coe_zero, zero_mul, Real.exp_zero, one_mul,
    congrFun (gronwallBound_K0 0 D) |t - s|]
  ring

section NonautonomousEstimates

variable (v : ℝ → E → E) {L : ℝ≥0} (hv_cont : ∀ x, Continuous fun t ↦ v t x)
  (hv_lip : ∀ t, LipschitzWith L (v t))

/-- Bundled `LipschitzWith` statement for `ODE.nonautonomousSolution` in the initial point `x`. -/
theorem lipschitzWith_nonautonomousSolution (s t : ℝ) :
    LipschitzWith ⟨Real.exp (L * |t - s|), (Real.exp_pos _).le⟩
      (fun x ↦ nonautonomousSolution v hv_cont hv_lip s x t) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    change dist (nonautonomousSolution v hv_cont hv_lip s x t)
      (nonautonomousSolution v hv_cont hv_lip s y t) ≤ Real.exp (L * |t - s|) * dist x y
    rw [mul_comm]
    exact dist_nonautonomousSolution_le v hv_cont hv_lip s x y t

/-- **Displacement bound** for `ODE.nonautonomousSolution` under a uniform norm bound `M` on
`v`. -/
theorem dist_nonautonomousSolution_self_le {M : ℝ} (hM : ∀ t x, ‖v t x‖ ≤ M) (s t : ℝ) (x : E) :
    dist (nonautonomousSolution v hv_cont hv_lip s x t) x ≤ |t - s| * M := by
  rw [dist_eq_norm, nonautonomousSolution_eq_integral v hv_cont hv_lip s x t,
    add_sub_cancel_left, mul_comm]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun _ _ ↦ hM _ _

/-- The two-time evolution map of `ODE.nonautonomousSolution` packaged as a homeomorphism
`E ≃ₜ E`, with inverse given by backward evolution from `t` to `s`. -/
@[expose]
def nonautonomousSolutionHomeomorph (s t : ℝ) : E ≃ₜ E where
  toFun x := nonautonomousSolution v hv_cont hv_lip s x t
  invFun x := nonautonomousSolution v hv_cont hv_lip t x s
  left_inv x := by dsimp only; rw [nonautonomousSolution_trans, nonautonomousSolution_self]
  right_inv x := by dsimp only; rw [nonautonomousSolution_trans, nonautonomousSolution_self]
  continuous_toFun := (lipschitzWith_nonautonomousSolution v hv_cont hv_lip s t).continuous
  continuous_invFun := (lipschitzWith_nonautonomousSolution v hv_cont hv_lip t s).continuous

/-- Definitional unfolding of `ODE.nonautonomousSolutionHomeomorph`. -/
theorem nonautonomousSolutionHomeomorph_def (s t : ℝ) :
    nonautonomousSolutionHomeomorph v hv_cont hv_lip s t =
      { toFun := fun x ↦ nonautonomousSolution v hv_cont hv_lip s x t
        invFun := fun x ↦ nonautonomousSolution v hv_cont hv_lip t x s
        left_inv := fun x ↦ by
          dsimp only; rw [nonautonomousSolution_trans, nonautonomousSolution_self]
        right_inv := fun x ↦ by
          dsimp only; rw [nonautonomousSolution_trans, nonautonomousSolution_self]
        continuous_toFun :=
          (lipschitzWith_nonautonomousSolution v hv_cont hv_lip s t).continuous
        continuous_invFun :=
          (lipschitzWith_nonautonomousSolution v hv_cont hv_lip t s).continuous } :=
  rfl

@[simp, grind =]
theorem nonautonomousSolutionHomeomorph_apply (s t : ℝ) (x : E) :
    nonautonomousSolutionHomeomorph v hv_cont hv_lip s t x =
      nonautonomousSolution v hv_cont hv_lip s x t :=
  rfl

@[simp, grind =]
theorem nonautonomousSolutionHomeomorph_symm (s t : ℝ) :
    (nonautonomousSolutionHomeomorph v hv_cont hv_lip s t).symm =
      nonautonomousSolutionHomeomorph v hv_cont hv_lip t s := by
  ext x; rfl

@[simp]
theorem nonautonomousSolutionHomeomorph_self (s : ℝ) :
    nonautonomousSolutionHomeomorph v hv_cont hv_lip s s = Homeomorph.refl E := by
  ext x; exact nonautonomousSolution_self v hv_cont hv_lip s x

/-- Two-time composition law for `ODE.nonautonomousSolutionHomeomorph`. -/
theorem nonautonomousSolutionHomeomorph_trans (r s t : ℝ) :
    (nonautonomousSolutionHomeomorph v hv_cont hv_lip r s).trans
      (nonautonomousSolutionHomeomorph v hv_cont hv_lip s t) =
      nonautonomousSolutionHomeomorph v hv_cont hv_lip r t := by
  ext x; exact nonautonomousSolution_trans v hv_cont hv_lip r s t x

end NonautonomousEstimates

end NonautonomousFlow

section NonautonomousMeasure

section SupportAndBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] (v : ℝ → E → E) {L : ℝ≥0}
  (hv_cont : ∀ x, Continuous fun t ↦ v t x) (hv_lip : ∀ t, LipschitzWith L (v t))
  {M R : ℝ} {μ : Measure E}

/-- **Bounded-support preservation** under `ODE.nonautonomousSolution`. -/
theorem measure_map_nonautonomousSolution_compl_closedBall_eq_zero
    (hM : ∀ t x, ‖v t x‖ ≤ M) (hR : μ (closedBall (0 : E) R)ᶜ = 0) (s t : ℝ) :
    (μ.map fun x ↦ nonautonomousSolution v hv_cont hv_lip s x t)
      (closedBall (0 : E) (R + |t - s| * M))ᶜ = 0 := by
  rw [Measure.map_apply
    (lipschitzWith_nonautonomousSolution v hv_cont hv_lip s t).continuous.measurable
    isClosed_closedBall.measurableSet.compl]
  refine measure_mono_null (fun x hx ↦ ?_) hR
  simp only [mem_preimage, mem_compl_iff, mem_closedBall_zero_iff] at hx ⊢
  intro hxR
  apply hx
  have hd := dist_nonautonomousSolution_self_le v hv_cont hv_lip hM s t x
  rw [dist_eq_norm] at hd
  linarith [norm_le_norm_add_norm_sub' (nonautonomousSolution v hv_cont hv_lip s x t) x]

/-- Topological `Measure.support` form of bounded-support preservation under
`ODE.nonautonomousSolution`. -/
theorem support_map_nonautonomousSolution_subset_closedBall
    (hM : ∀ t x, ‖v t x‖ ≤ M) (hR : μ.support ⊆ closedBall (0 : E) R) (s t : ℝ) :
    (μ.map fun x ↦ nonautonomousSolution v hv_cont hv_lip s x t).support ⊆
      closedBall (0 : E) (R + |t - s| * M) := by
  change (μ.map (nonautonomousSolutionHomeomorph v hv_cont hv_lip s t)).support ⊆ _
  rw [Measure.support_map_homeomorph]
  rintro _ ⟨x, hx, rfl⟩
  rw [nonautonomousSolutionHomeomorph_apply, mem_closedBall_zero_iff]
  have hd := dist_nonautonomousSolution_self_le v hv_cont hv_lip hM s t x
  rw [dist_eq_norm] at hd
  linarith [mem_closedBall_zero_iff.1 (hR hx),
    norm_le_norm_add_norm_sub' (nonautonomousSolution v hv_cont hv_lip s x t) x]

end SupportAndBall

/-- **Absolute continuity preservation** under `ODE.nonautonomousSolution`. -/
theorem absolutelyContinuous_map_nonautonomousSolution {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
    [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    (v : ℝ → E → E) {L : ℝ≥0} (hv_cont : ∀ x, Continuous fun t ↦ v t x)
    (hv_lip : ∀ t, LipschitzWith L (v t))
    {μ : Measure E} (hμ : μ ≪ volume) (s t : ℝ) :
    (μ.map fun x ↦ nonautonomousSolution v hv_cont hv_lip s x t) ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hvol ↦ ?_
  rw [Measure.map_apply
    (lipschitzWith_nonautonomousSolution v hv_cont hv_lip s t).continuous.measurable hA]
  apply hμ
  have himg : (fun x ↦ nonautonomousSolution v hv_cont hv_lip s x t) ⁻¹' A ⊆
      (fun x ↦ nonautonomousSolution v hv_cont hv_lip t x s) '' A := fun x hx ↦
    ⟨nonautonomousSolution v hv_cont hv_lip s x t, hx, by
      dsimp only; rw [nonautonomousSolution_trans, nonautonomousSolution_self]⟩
  exact measure_mono_null himg
    ((lipschitzWith_nonautonomousSolution v hv_cont hv_lip t s).lipschitzOnWith
      |>.addHaar_image_eq_zero volume volume le_rfl hvol)

end NonautonomousMeasure

end ODE

namespace TauCeti

section WassersteinFlowStability

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

private theorem wassersteinEDist_self_map_le_aux {f : E → E} {B : ℝ}
    (hf : Measurable f) (hfB : ∀ x, dist (f x) x ≤ B) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (μ : Measure E) :
    wassersteinEDist p μ (μ.map f) ≤ ENNReal.ofReal B * (μ univ) ^ p.toReal⁻¹ := by
  have hmeas : Measurable fun x ↦ edist x (f x) :=
    measurable_edist.comp (measurable_id.prodMk hf)
  refine (wassersteinEDist_map_le measurable_edist hf.aemeasurable p (μ := μ)).trans ?_
  have hpt (x : E) : edist x (f x) ≤ ENNReal.ofReal B := by
    rw [edist_comm, edist_dist]; exact ENNReal.ofReal_le_ofReal (hfB x)
  refine (eLpNorm_mono_eNorm (g := fun _ : E ↦ ENNReal.ofReal B)
    hmeas.aestronglyMeasurable fun x ↦ by simpa only [eNorm_eq_self] using hpt x).trans_eq ?_
  rw [eLpNorm_const' (ENNReal.ofReal B) hp0 hp_top, eNorm_eq_self, one_div]

private theorem wassersteinEDist_self_map_top_le_aux {f : E → E} {B : ℝ}
    (hf : Measurable f) (hfB : ∀ x, dist (f x) x ≤ B) (μ : Measure E) :
    wassersteinEDist ∞ μ (μ.map f) ≤ ENNReal.ofReal B := by
  have hmeas : Measurable fun x ↦ edist x (f x) :=
    measurable_edist.comp (measurable_id.prodMk hf)
  refine (wassersteinEDist_map_le measurable_edist hf.aemeasurable ∞ (μ := μ)).trans ?_
  have hpt (x : E) : edist x (f x) ≤ ENNReal.ofReal B := by
    rw [edist_comm, edist_dist]; exact ENNReal.ofReal_le_ofReal (hfB x)
  refine (eLpNorm_mono_eNorm (g := fun _ : E ↦ ENNReal.ofReal B)
    hmeas.aestronglyMeasurable fun x ↦ by simpa only [eNorm_eq_self] using hpt x).trans ?_
  by_cases hμ : μ = 0
  · simp [hμ]
  · rw [eLpNorm_const (ENNReal.ofReal B) ENNReal.top_ne_zero hμ]; simp

private theorem wassersteinEDist_map_perturbation_aux {f g : E → E} {K : ℝ≥0} {B : ℝ}
    (hf : Measurable f) (hg : Measurable g) (hB : 0 ≤ B)
    (hfg : ∀ x y, dist (f x) (g y) ≤ K * dist x y + B)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) {μ ν : Measure E} [IsFiniteMeasure μ]
    (hmass : μ univ = ν univ) :
    wassersteinEDist p (μ.map f) (ν.map g) ≤
      (K : ℝ≥0∞) * wassersteinEDist p μ ν + ENNReal.ofReal B * (μ univ) ^ p.toReal⁻¹ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  obtain ⟨π₀, hπ₀⟩ := exists_isCoupling_iff.2 hmass
  set C : ℝ≥0∞ := ENNReal.ofReal B * (μ univ) ^ p.toReal⁻¹
  have hC_ne_top : C ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (measure_ne_top μ univ))
  have hkey (π : Measure (E × E)) (hπ : IsCoupling π μ ν) :
      wassersteinEDist p (μ.map f) (ν.map g) ≤
        (K : ℝ≥0∞) * eLpNorm (fun z : E × E ↦ edist z.1 z.2) p π + C := by
    refine (wassersteinEDist_map_le_eLpNorm (p := p) hπ
      hf.aestronglyMeasurable hg.aestronglyMeasurable).trans ?_
    have hpt (z : E × E) : edist (f z.1) (g z.2) ≤
        (K : ℝ≥0∞) * edist z.1 z.2 + ENNReal.ofReal B := by
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul K.coe_nonneg,
        ← ENNReal.ofReal_add (mul_nonneg K.coe_nonneg dist_nonneg) hB]
      exact ENNReal.ofReal_le_ofReal (hfg z.1 z.2)
    have hmono : eLpNorm (fun z : E × E ↦ edist (f z.1) (g z.2)) p π ≤
        eLpNorm ((fun z : E × E ↦ (K : ℝ≥0∞) * edist z.1 z.2) +
          fun _ : E × E ↦ ENNReal.ofReal B) p π :=
      eLpNorm_mono_eNorm (measurable_edist.comp (hf.prodMap hg)).aestronglyMeasurable
        fun z ↦ by simpa only [Pi.add_apply, eNorm_eq_self] using hpt z
    refine hmono.trans ((eLpNorm_add_le hp1).trans ?_)
    have hπu : π univ = μ univ := by rw [← Measure.fst_univ, hπ.fst_eq]
    rw [eLpNorm_const_mul_ennreal measurable_edist.aestronglyMeasurable,
      eLpNorm_const' (ENNReal.ofReal B) hp0 hp_top, eNorm_eq_self, one_div, hπu]
  by_cases hK : K = 0
  · simpa [hK] using hkey π₀ hπ₀
  · by_contra hlt
    replace hlt := lt_of_not_ge hlt
    have hCle : C ≤ wassersteinEDist p (μ.map f) (ν.map g) := le_add_self.trans hlt.le
    have hsub : (K : ℝ≥0∞) * wassersteinEDist p μ ν <
        wassersteinEDist p (μ.map f) (ν.map g) - C := by
      by_contra hge
      refine hlt.not_ge ?_
      calc wassersteinEDist p (μ.map f) (ν.map g)
          = wassersteinEDist p (μ.map f) (ν.map g) - C + C := (tsub_add_cancel_of_le hCle).symm
        _ ≤ (K : ℝ≥0∞) * wassersteinEDist p μ ν + C := by gcongr; exact le_of_not_gt hge
    have hdiv : wassersteinEDist p μ ν <
        (wassersteinEDist p (μ.map f) (ν.map g) - C) / (K : ℝ≥0∞) := by
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.coe_ne_zero.2 hK))
        (Or.inl ENNReal.coe_ne_top)]
      simpa only [mul_comm] using hsub
    obtain ⟨π, hπ, hπlt⟩ := wassersteinEDist_lt_iff.1 hdiv
    have hmul : (K : ℝ≥0∞) * eLpNorm (fun z : E × E ↦ edist z.1 z.2) p π <
        wassersteinEDist p (μ.map f) (ν.map g) - C := by
      simpa only [mul_comm] using ENNReal.mul_lt_of_lt_div hπlt
    exact ((ENNReal.add_lt_add_right hC_ne_top hmul).trans_eq
      (tsub_add_cancel_of_le hCle)).not_ge (hkey π hπ)

private theorem exp_gronwall_relax_aux {L : ℝ≥0} {D τ : ℝ} (hD : 0 ≤ D) (hτ : 0 ≤ τ)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) (W m : ℝ≥0∞) :
    ENNReal.ofReal (Real.exp (L * τ)) * W + ENNReal.ofReal (gronwallBound 0 L D τ) * m ≤
      ENNReal.ofReal (Real.exp (((p.toReal + 1) / p.toReal) * L * τ)) * W +
        m * ENNReal.ofReal (Real.exp (L * τ / p.toReal) * gronwallBound 0 L D τ) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp_top
  have hG0 : 0 ≤ gronwallBound 0 L D τ := by
    simpa only [gronwallBound_x0] using gronwallBound_mono le_rfl hD L.coe_nonneg hτ
  refine add_le_add ?_ ?_
  · gcongr
    have h1 : 1 ≤ (p.toReal + 1) / p.toReal := by rw [le_div_iff₀ hp_pos]; linarith
    nlinarith [L.coe_nonneg]
  · rw [mul_comm]
    gcongr
    nlinarith [Real.one_le_exp (div_nonneg (mul_nonneg L.coe_nonneg hτ) hp_pos.le)]

end Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- **Spatial Lipschitz contraction of `W_p` under `ODE.globalSolution`.** -/
theorem wassersteinEDist_map_globalSolution_le (v : E → E) {L : ℝ≥0} (hv : LipschitzWith L v)
    (p : ℝ≥0∞) (μ ν : Measure E) (t : ℝ) :
    wassersteinEDist p (μ.map fun x ↦ ODE.globalSolution v hv x t)
      (ν.map fun x ↦ ODE.globalSolution v hv x t) ≤
      ENNReal.ofReal (Real.exp (L * |t|)) * wassersteinEDist p μ ν := by
  have h := wassersteinEDist_map_le_mul_of_ne_zero (p := p) measurable_edist
    (ODE.lipschitzWith_globalSolution v hv t).continuous.measurable
    (ODE.lipschitzWith_globalSolution v hv t) (NNReal.coe_ne_zero.1 (Real.exp_pos _).ne') μ ν
  rwa [ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le]

/-- **Displacement bound for `W_p` (`0 < p < ∞`) under `ODE.globalSolution`.** -/
theorem wassersteinEDist_self_map_globalSolution_le (v : E → E) {L : ℝ≥0}
    (hv : LipschitzWith L v) {M : ℝ} (hM : ∀ x, ‖v x‖ ≤ M) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (μ : Measure E) (t : ℝ) :
    wassersteinEDist p μ (μ.map fun x ↦ ODE.globalSolution v hv x t) ≤
      ENNReal.ofReal (|t| * M) * (μ univ) ^ p.toReal⁻¹ :=
  wassersteinEDist_self_map_le_aux (ODE.lipschitzWith_globalSolution v hv t).continuous.measurable
    (fun x ↦ ODE.dist_globalSolution_self_le v hv hM x t) hp0 hp_top μ

/-- **Displacement bound for `W_∞` under `ODE.globalSolution`.** -/
theorem wassersteinEDist_self_map_globalSolution_top_le (v : E → E) {L : ℝ≥0}
    (hv : LipschitzWith L v) {M : ℝ} (hM : ∀ x, ‖v x‖ ≤ M) (μ : Measure E) (t : ℝ) :
    wassersteinEDist ∞ μ (μ.map fun x ↦ ODE.globalSolution v hv x t) ≤
      ENNReal.ofReal (|t| * M) :=
  wassersteinEDist_self_map_top_le_aux
    (ODE.lipschitzWith_globalSolution v hv t).continuous.measurable
    (fun x ↦ ODE.dist_globalSolution_self_le v hv hM x t) μ

/-- **Sharpness witness on `ℝ`** for `TauCeti.wassersteinEDist_self_map_globalSolution_le` and
`TauCeti.wassersteinEDist_self_map_globalSolution_top_le`: translating `Measure.dirac 0` along the
unit constant vector field (`M = 1`, `μ univ = 1`) achieves exact equality
`W_p(δ_0, Φ_t # δ_0) = ENNReal.ofReal |t|` for every `p ≠ 0` (both `0 < p < ∞` and `p = ∞`). -/
theorem wassersteinEDist_dirac_zero_map_globalSolution_const_one {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (t : ℝ) :
    wassersteinEDist p (Measure.dirac (0 : ℝ))
      ((Measure.dirac (0 : ℝ)).map fun x ↦
        ODE.globalSolution (fun _ : ℝ ↦ (1 : ℝ)) (LipschitzWith.const 1) x t) =
      ENNReal.ofReal |t| := by
  have hmeas : Measurable fun x : ℝ ↦
      ODE.globalSolution (fun _ : ℝ ↦ (1 : ℝ)) (LipschitzWith.const 1) x t :=
    (ODE.lipschitzWith_globalSolution _ (LipschitzWith.const 1) t).continuous.measurable
  rw [Measure.map_dirac' hmeas, ODE.globalSolution_const_one, zero_add,
    wassersteinEDist_dirac_dirac hp0, edist_dist, Real.dist_eq, zero_sub, abs_neg]

/-- **Sharp Grönwall perturbation bound for `W_p` (`1 ≤ p < ∞`) under `ODE.globalSolution`.**
For finite equal-mass measures `μ, ν` and Lipschitz fields `v, w` with `‖v x - w x‖ ≤ D`:
`W_p(Φ_t^v # μ, Φ_t^w # ν) ≤ exp(L * |t|) W_p(μ, ν) + gronwallBound 0 L D |t| * μ(E)^{1/p}`. -/
theorem wassersteinEDist_map_globalSolution_perturbation_le (v w : E → E) {L L' : ℝ≥0}
    (hv : LipschitzWith L v) (hw : LipschitzWith L' w) {D : ℝ} (hD : ∀ x, ‖v x - w x‖ ≤ D)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) {μ ν : Measure E} [IsFiniteMeasure μ]
    (hmass : μ univ = ν univ) (t : ℝ) :
    wassersteinEDist p (μ.map fun x ↦ ODE.globalSolution v hv x t)
      (ν.map fun x ↦ ODE.globalSolution w hw x t) ≤
      ENNReal.ofReal (Real.exp (L * |t|)) * wassersteinEDist p μ ν +
        ENNReal.ofReal (gronwallBound 0 L D |t|) * (μ univ) ^ p.toReal⁻¹ := by
  have hG0 : 0 ≤ gronwallBound 0 L D |t| := by
    simpa only [gronwallBound_x0] using
      gronwallBound_mono le_rfl ((norm_nonneg _).trans (hD 0)) L.coe_nonneg (abs_nonneg t)
  have h := wassersteinEDist_map_perturbation_aux
    (K := ⟨Real.exp (L * |t|), (Real.exp_pos _).le⟩)
    (ODE.lipschitzWith_globalSolution v hv t).continuous.measurable
    (ODE.lipschitzWith_globalSolution w hw t).continuous.measurable
    hG0 (fun x y ↦ ODE.dist_globalSolution_perturbation_le v w hv hw hD x y t) hp1 hp_top hmass
  rwa [ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le]

/-- Relaxed exponential-prefactor form of
`TauCeti.wassersteinEDist_map_globalSolution_perturbation_le` for `0 ≤ t`, matching the prefactors
`exp (((p + 1) / p) L t)` and `exp (L t / p) * gronwallBound 0 L D t` in measure-PDE stability. -/
theorem wassersteinEDist_map_globalSolution_perturbation_le_exp_mul (v w : E → E) {L L' : ℝ≥0}
    (hv : LipschitzWith L v) (hw : LipschitzWith L' w) {D : ℝ} (hD : ∀ x, ‖v x - w x‖ ≤ D)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) {μ ν : Measure E} [IsFiniteMeasure μ]
    (hmass : μ univ = ν univ) {t : ℝ} (ht : 0 ≤ t) :
    wassersteinEDist p (μ.map fun x ↦ ODE.globalSolution v hv x t)
      (ν.map fun x ↦ ODE.globalSolution w hw x t) ≤
      ENNReal.ofReal (Real.exp (((p.toReal + 1) / p.toReal) * L * t)) * wassersteinEDist p μ ν +
        (μ univ) ^ p.toReal⁻¹ *
          ENNReal.ofReal (Real.exp (L * t / p.toReal) * gronwallBound 0 L D t) := by
  have hsharp := wassersteinEDist_map_globalSolution_perturbation_le v w hv hw hD hp1 hp_top
    hmass t
  rw [abs_of_nonneg ht] at hsharp
  exact hsharp.trans (exp_gronwall_relax_aux ((norm_nonneg _).trans (hD 0)) ht hp1 hp_top _ _)

section NonautonomousWasserstein

variable (v : ℝ → E → E) {L : ℝ≥0} (hv_cont : ∀ x, Continuous fun t ↦ v t x)
  (hv_lip : ∀ t, LipschitzWith L (v t))

/-- **Spatial Lipschitz contraction of `W_p` under `ODE.nonautonomousSolution`.** -/
theorem wassersteinEDist_map_nonautonomousSolution_le (p : ℝ≥0∞) (μ ν : Measure E) (s t : ℝ) :
    wassersteinEDist p (μ.map fun x ↦ ODE.nonautonomousSolution v hv_cont hv_lip s x t)
      (ν.map fun x ↦ ODE.nonautonomousSolution v hv_cont hv_lip s x t) ≤
      ENNReal.ofReal (Real.exp (L * |t - s|)) * wassersteinEDist p μ ν := by
  have h := wassersteinEDist_map_le_mul_of_ne_zero (p := p) measurable_edist
    (ODE.lipschitzWith_nonautonomousSolution v hv_cont hv_lip s t).continuous.measurable
    (ODE.lipschitzWith_nonautonomousSolution v hv_cont hv_lip s t)
    (NNReal.coe_ne_zero.1 (Real.exp_pos _).ne') μ ν
  rwa [ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le]

/-- **Displacement bound for `W_p` (`0 < p < ∞`) under `ODE.nonautonomousSolution`.** -/
theorem wassersteinEDist_self_map_nonautonomousSolution_le {M : ℝ} (hM : ∀ t x, ‖v t x‖ ≤ M)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (μ : Measure E) (s t : ℝ) :
    wassersteinEDist p μ (μ.map fun x ↦ ODE.nonautonomousSolution v hv_cont hv_lip s x t) ≤
      ENNReal.ofReal (|t - s| * M) * (μ univ) ^ p.toReal⁻¹ :=
  wassersteinEDist_self_map_le_aux
    (ODE.lipschitzWith_nonautonomousSolution v hv_cont hv_lip s t).continuous.measurable
    (fun x ↦ ODE.dist_nonautonomousSolution_self_le v hv_cont hv_lip hM s t x) hp0 hp_top μ

/-- **Displacement bound for `W_∞` under `ODE.nonautonomousSolution`.** -/
theorem wassersteinEDist_self_map_nonautonomousSolution_top_le {M : ℝ} (hM : ∀ t x, ‖v t x‖ ≤ M)
    (μ : Measure E) (s t : ℝ) :
    wassersteinEDist ∞ μ (μ.map fun x ↦ ODE.nonautonomousSolution v hv_cont hv_lip s x t) ≤
      ENNReal.ofReal (|t - s| * M) :=
  wassersteinEDist_self_map_top_le_aux
    (ODE.lipschitzWith_nonautonomousSolution v hv_cont hv_lip s t).continuous.measurable
    (fun x ↦ ODE.dist_nonautonomousSolution_self_le v hv_cont hv_lip hM s t x) μ

end NonautonomousWasserstein

/-- **Sharp Grönwall perturbation bound for `W_p` (`1 ≤ p < ∞`) under
`ODE.nonautonomousSolution`.** -/
theorem wassersteinEDist_map_nonautonomousSolution_perturbation_le (v w : ℝ → E → E) {L L' : ℝ≥0}
    (hv_cont : ∀ x, Continuous fun t ↦ v t x) (hv_lip : ∀ t, LipschitzWith L (v t))
    (hw_cont : ∀ x, Continuous fun t ↦ w t x) (hw_lip : ∀ t, LipschitzWith L' (w t))
    {D : ℝ} (hD : ∀ u z, ‖v u z - w u z‖ ≤ D)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) {μ ν : Measure E} [IsFiniteMeasure μ]
    (hmass : μ univ = ν univ) (s t : ℝ) :
    wassersteinEDist p (μ.map fun x ↦ ODE.nonautonomousSolution v hv_cont hv_lip s x t)
      (ν.map fun x ↦ ODE.nonautonomousSolution w hw_cont hw_lip s x t) ≤
      ENNReal.ofReal (Real.exp (L * |t - s|)) * wassersteinEDist p μ ν +
        ENNReal.ofReal (gronwallBound 0 L D |t - s|) * (μ univ) ^ p.toReal⁻¹ := by
  have hG0 : 0 ≤ gronwallBound 0 L D |t - s| := by
    simpa only [gronwallBound_x0] using
      gronwallBound_mono le_rfl ((norm_nonneg _).trans (hD s 0)) L.coe_nonneg (abs_nonneg _)
  have h := wassersteinEDist_map_perturbation_aux
    (K := ⟨Real.exp (L * |t - s|), (Real.exp_pos _).le⟩)
    (ODE.lipschitzWith_nonautonomousSolution v hv_cont hv_lip s t).continuous.measurable
    (ODE.lipschitzWith_nonautonomousSolution w hw_cont hw_lip s t).continuous.measurable
    hG0
    (ODE.dist_nonautonomousSolution_perturbation_le v w hv_cont hv_lip hw_cont hw_lip hD s t)
    hp1 hp_top hmass
  rwa [ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le]

/-- Relaxed exponential-prefactor form of
`TauCeti.wassersteinEDist_map_nonautonomousSolution_perturbation_le` for `s ≤ t`. -/
theorem wassersteinEDist_map_nonautonomousSolution_perturbation_le_exp_mul
    (v w : ℝ → E → E) {L L' : ℝ≥0}
    (hv_cont : ∀ x, Continuous fun t ↦ v t x) (hv_lip : ∀ t, LipschitzWith L (v t))
    (hw_cont : ∀ x, Continuous fun t ↦ w t x) (hw_lip : ∀ t, LipschitzWith L' (w t))
    {D : ℝ} (hD : ∀ u z, ‖v u z - w u z‖ ≤ D)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) {μ ν : Measure E} [IsFiniteMeasure μ]
    (hmass : μ univ = ν univ) {s t : ℝ} (hst : s ≤ t) :
    wassersteinEDist p (μ.map fun x ↦ ODE.nonautonomousSolution v hv_cont hv_lip s x t)
      (ν.map fun x ↦ ODE.nonautonomousSolution w hw_cont hw_lip s x t) ≤
      ENNReal.ofReal (Real.exp (((p.toReal + 1) / p.toReal) * L * (t - s))) *
        wassersteinEDist p μ ν +
        (μ univ) ^ p.toReal⁻¹ *
          ENNReal.ofReal (Real.exp (L * (t - s) / p.toReal) * gronwallBound 0 L D (t - s)) := by
  have hsub : 0 ≤ t - s := sub_nonneg.2 hst
  have hsharp := wassersteinEDist_map_nonautonomousSolution_perturbation_le v w
    hv_cont hv_lip hw_cont hw_lip hD hp1 hp_top hmass s t
  rw [abs_of_nonneg hsub] at hsharp
  exact hsharp.trans (exp_gronwall_relax_aux ((norm_nonneg _).trans (hD s 0)) hsub hp1 hp_top _ _)

end WassersteinFlowStability

end TauCeti

end
