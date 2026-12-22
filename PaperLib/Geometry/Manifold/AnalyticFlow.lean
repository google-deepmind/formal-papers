module

public import TauCeti.Geometry.Manifold.ContMDiff.Analytic
public import TauCeti.Geometry.Manifold.Flow.HittingTime
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow

import PaperLib.Analysis.SeveralComplexVariablesDbar.NoellFlow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.Analytic.Complexification.Neighborhood
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.Flow.NormedSpace

/-!
# Real-Analytic Flows, Transverse Hitting Times, and Section Transitions

Real-analytic (`ω : ℕ∞ω`) flow, diffeomorphism, transverse hitting-time, and section-transition
theory on Hausdorff boundaryless finite-dimensional `C^ω` manifolds, supplying the `ω` counterparts
to `TauCeti`'s finite/smooth (`n : ℕ∞`) ODE and Poincaré-section infrastructure:

1. **Real-analytic local flows on finite-dimensional real normed spaces**: transporting `v : E → E`
   across `E ≃L[ℝ] (Fin d → ℝ)`, complexifying via `AnalyticOnNhd.exists_complexification_pi`, and
   integrating via `Complex.exists_holomorphic_flow` produces a local flow jointly real-analytic at
   `(x₀, 0)` (`TauCeti.exists_analyticAt_localFlow`).
2. **Real-analytic dependence of maximal integral curves, `flowOf`, and `globalFlow`**: chart
   uniqueness and open-closed propagation along `maximalIntegralCurveInterval` yield `C^ω`
   regularity of `maximalIntegralCurve`, `flowOf`, and `globalFlow`, upgrading each time-`t` map of
   a complete `C^ω` vector field to `M ≃ₘ^ω⟮I, I⟯ M` (`TauCeti.globalFlowAnalyticDiffeomorph`).
3. **Real-analytic transverse hitting times and transitions**: combining
   `analyticAt_chartLevel_omega` with `analyticAt_implicitFunctionOfProdDomain` and germ
   uniqueness (`eventuallyEq_flowHittingTime`) proves `ContMDiffAt` of order `ω` for
   `TauCeti.flowHittingTime` and `TauCeti.flowTransition`, accompanied by active and sharpness
   witnesses on `ℝ × ℝ`.

## Main declarations

* `TauCeti.exists_analyticAt_localFlow`, `TauCeti.exists_analyticAt_localFlow_of_analyticOnNhd`,
  `TauCeti.exists_contDiffAt_omega_localFlow`.
* `TauCeti.contMDiffAt_omega_maximalIntegralCurve`,
  `TauCeti.contMDiffOn_omega_maximalIntegralCurve`, `TauCeti.contMDiffOn_omega_flowOf`,
  `TauCeti.contMDiffAt_omega_flowOf`, `TauCeti.contMDiffAt_omega_flowOf_comp`.
* `TauCeti.contMDiff_omega_globalFlow_uncurry`, `TauCeti.contMDiff_omega_globalFlow_apply`,
  `TauCeti.globalFlowAnalyticDiffeomorph`, `TauCeti.globalFlowAnalyticDiffeomorphHom`.
* `TauCeti.analyticAt_chartLevel_omega`, `TauCeti.contMDiffAt_omega_flowHittingTime`,
  `TauCeti.contMDiffAt_omega_flowTransition`.
* `TauCeti.contMDiffAt_omega_planarRotation_hittingTime_and_transition`,
  `TauCeti.not_contMDiffAt_omega_flowOf_and_flowHittingTime_of_smooth`,
  `TauCeti.not_exists_mdifferentiableAt_hittingTime_of_mvfderiv_eq_zero`.

## References

* Andreas Knauf, *Regularisation by Hamiltonian extension*, arXiv:2408.00877 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Function Manifold Metric Set
open scoped ContDiff Manifold Topology

namespace TauCeti

/-! ### 1. Real-Analytic Local Flows on Finite-Dimensional Real Normed Spaces -/

section LocalFlowNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Restricting a `ℂ`-differentiable curve to the real axis and taking coordinatewise real parts
preserves its derivative. -/
private lemma hasDerivAt_comp_ofRealPi {d : ℕ} {f : ℂ → (Fin d → ℂ)} {f' : Fin d → ℂ} {t : ℝ}
    (h : HasDerivAt f f' (t : ℂ)) :
    HasDerivAt (fun s : ℝ ↦ fun i : Fin d ↦ (f (s : ℂ) i).re) (fun i ↦ (f' i).re) t := by
  have hc : HasDerivAt (fun s : ℝ ↦ f (s : ℂ)) f' t := by
    simpa [Function.comp_def] using
      (h.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  let rePiCLM : (Fin d → ℂ) →L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearMap.piMap fun _ : Fin d ↦ Complex.reCLM
  exact rePiCLM.hasFDerivAt.comp_hasDerivAt t hc

/-- **The local flow of a real-analytic vector field on a finite-dimensional real normed space.**
Given `v : E → E` real-analytic at `x₀`, there exists a map `Φ : E → ℝ → E` that is jointly
real-analytic at `(x₀, 0)` (hence `C^ω` at `(x₀, 0)`), satisfies `Φ y 0 = y` for every `y : E`,
and solves `HasDerivAt (Φ p.1) (v (Φ p.1 p.2)) p.2` for all `p` in a neighborhood of `(x₀, 0)`. -/
theorem exists_analyticAt_localFlow {v : E → E} {x₀ : E} (hv : AnalyticAt ℝ v x₀) :
    ∃ Φ : E → ℝ → E, AnalyticAt ℝ (fun p : E × ℝ ↦ Φ p.1 p.2) (x₀, 0) ∧
      (∀ y, Φ y 0 = y) ∧
      ∀ᶠ p in 𝓝 ((x₀, 0) : E × ℝ), HasDerivAt (Φ p.1) (v (Φ p.1 p.2)) p.2 := by
  let d : ℕ := Module.finrank ℝ E
  let e : E ≃L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  let a₀ : Fin d → ℝ := e x₀
  let v₀ : (Fin d → ℝ) → (Fin d → ℝ) := fun y ↦ e (v (e.symm y))
  have hv₀_at : AnalyticAt ℝ v₀ a₀ :=
    (e.analyticAt _).comp (hv.comp_of_eq (e.symm.analyticAt _) (e.symm_apply_apply x₀))
  obtain ⟨r₀, hr₀, hv₀_nhd⟩ := hv₀_at.exists_ball_analyticOnNhd
  obtain ⟨W, hW_open, hW_real, _, Y, hY_an, hY_real, _⟩ :=
    hv₀_nhd.exists_complexification_pi isOpen_ball
  have hofRealPi_eq : ∀ y : Fin d → ℝ, ofRealPi y = fun i ↦ (y i : ℂ) :=
    fun y ↦ funext (ofRealPi_apply y)
  have ha₀W : ofRealPi a₀ ∈ W := by
    rw [hofRealPi_eq]; exact (hW_real a₀).mpr (mem_ball_self hr₀)
  obtain ⟨R₁, hR₁, hballW⟩ := Metric.isOpen_iff.mp hW_open (ofRealPi a₀) ha₀W
  let R : ℝ := min R₁ r₀
  have hR : 0 < R := lt_min hR₁ hr₀
  have hY_ball : AnalyticOnNhd ℂ Y (ball (ofRealPi a₀) R) :=
    hY_an.mono ((ball_subset_ball (min_le_left _ _)).trans hballW)
  obtain ⟨τ, r, Φℂ, hτ, hr, _, hΦℂ_an, hΦℂ_zero, hΦℂ_ode, hΦℂ_real⟩ :=
    Complex.exists_holomorphic_flow hR hY_ball
  have hY_im : ∀ y ∈ ball a₀ R, ∀ i : Fin d, (Y (ofRealPi y) i).im = 0 := fun y hy i ↦ by
    rw [hofRealPi_eq, hY_real y (ball_subset_ball (min_le_right _ _) hy)]
    exact Complex.ofReal_im _
  let rePiCLM : (Fin d → ℂ) →L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearMap.piMap fun _ : Fin d ↦ Complex.reCLM
  let ofRealPiCLM : (Fin d → ℝ) →L[ℝ] (Fin d → ℂ) :=
    ContinuousLinearMap.piMap fun _ : Fin d ↦ Complex.ofRealCLM
  let embedCLM : E × ℝ →L[ℝ] ℂ × (Fin d → ℂ) :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ E ℝ)).prod
      (ofRealPiCLM.comp (e.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ E ℝ)))
  let Φ_raw : E → ℝ → E := fun y t ↦ e.symm (rePiCLM (Φℂ (t : ℂ) (ofRealPi (e y))))
  let Φ : E → ℝ → E := fun y t ↦ Φ_raw y t - Φ_raw y 0 + y
  have hcenter_mem : embedCLM (x₀, 0) ∈ ball (0 : ℂ) τ ×ˢ ball (ofRealPi a₀) r := by
    refine ⟨?_, ?_⟩
    · have hfst : (embedCLM (x₀, 0)).1 = (0 : ℂ) := by simp [embedCLM]
      rw [hfst]; exact mem_ball_self hτ
    · have hsnd : (embedCLM (x₀, 0)).2 = ofRealPi a₀ := by
        ext i; simp [embedCLM, ofRealPiCLM, a₀]
      rw [hsnd]; exact mem_ball_self hr
  have hΦ_raw_an : AnalyticAt ℝ (fun p : E × ℝ ↦ Φ_raw p.1 p.2) (x₀, 0) := by
    have h1 : AnalyticAt ℝ (Function.uncurry Φℂ) (embedCLM (x₀, 0)) :=
      (hΦℂ_an _ hcenter_mem).restrictScalars
    have h2 : AnalyticAt ℝ (fun p : E × ℝ ↦ Φℂ (p.2 : ℂ) (ofRealPi (e p.1))) (x₀, 0) := by
      have hemb : (fun p : E × ℝ ↦ embedCLM p) =
          fun p : E × ℝ ↦ ((p.2 : ℂ), ofRealPi (e p.1)) := by
        ext p <;> simp [embedCLM, ofRealPiCLM]
      simpa [Function.comp_def, hemb] using h1.comp (embedCLM.analyticAt (x₀, 0))
    exact (e.symm.analyticAt _).comp ((rePiCLM.analyticAt _).comp h2)
  have hΦ_an : AnalyticAt ℝ (fun p : E × ℝ ↦ Φ p.1 p.2) (x₀, 0) :=
    (hΦ_raw_an.sub (hΦ_raw_an.comp_of_eq (analyticAt_fst.prod analyticAt_const) rfl)).add
      analyticAt_fst
  refine ⟨Φ, hΦ_an, fun y ↦ by simp [Φ], ?_⟩
  let U_E : Set E := e ⁻¹' ball a₀ r
  have hΦ_eq_raw : ∀ y ∈ U_E, ∀ t : ℝ, Φ y t = Φ_raw y t := by
    intro y hy t
    have h0 : Φ_raw y 0 = y := by
      have hy_ball : ofRealPi (e y) ∈ ball (ofRealPi a₀) r := by
        simpa [mem_ball, dist_ofRealPi] using mem_ball.mp hy
      have hz := hΦℂ_zero (ofRealPi (e y)) hy_ball
      have hre : rePiCLM (ofRealPi (e y)) = e y := by ext i; simp [rePiCLM]
      simp [Φ_raw, hz, hre]
    simp [Φ, h0]
  have hbox : U_E ×ˢ Ioo (-τ) τ ∈ 𝓝 ((x₀, 0) : E × ℝ) :=
    prod_mem_nhds ((isOpen_ball.preimage e.continuous).mem_nhds (mem_ball_self hr))
      (Ioo_mem_nhds (neg_lt_zero.mpr hτ) hτ)
  filter_upwards [hbox] with p ⟨hy, ht⟩
  have ht_abs : |p.2| < τ := abs_lt.mpr ht
  have ht_ball : (p.2 : ℂ) ∈ ball (0 : ℂ) τ := by simpa [mem_ball, dist_zero_right] using ht_abs
  have hy_ballℂ : ofRealPi (e p.1) ∈ ball (ofRealPi a₀) r := by
    simpa [mem_ball, dist_ofRealPi] using mem_ball.mp hy
  obtain ⟨hmem_R2, hderivℂ⟩ := hΦℂ_ode (p.2 : ℂ) ht_ball (ofRealPi (e p.1)) hy_ballℂ
  have him_zero : ∀ i : Fin d, (Φℂ (p.2 : ℂ) (ofRealPi (e p.1)) i).im = 0 :=
    hΦℂ_real a₀ rfl hY_im p.2 ht_abs (e p.1) hy
  let u_pt : Fin d → ℝ := rePiCLM (Φℂ (p.2 : ℂ) (ofRealPi (e p.1)))
  have hΦ_ofReal : Φℂ (p.2 : ℂ) (ofRealPi (e p.1)) = ofRealPi u_pt :=
    funext fun i ↦ Complex.ext (by simp [u_pt, rePiCLM]) (by simp [him_zero i])
  have hu_ball : u_pt ∈ ball a₀ r₀ := by
    have hdist : dist (ofRealPi u_pt) (ofRealPi a₀) < R / 2 := by
      rwa [← hΦ_ofReal, ← mem_ball]
    rw [dist_ofRealPi] at hdist
    exact mem_ball.mpr (lt_of_lt_of_le (by linarith) (min_le_right _ _))
  have hd_re := hasDerivAt_comp_ofRealPi hderivℂ
  have hre_Y : (fun i : Fin d ↦ (Y (Φℂ (p.2 : ℂ) (ofRealPi (e p.1))) i).re) = v₀ u_pt := by
    ext i; rw [hΦ_ofReal, hofRealPi_eq, hY_real u_pt hu_ball]; exact Complex.ofReal_re _
  rw [hre_Y] at hd_re
  have hd_raw : HasDerivAt (Φ_raw p.1) (v (Φ_raw p.1 p.2)) p.2 := by
    have hd_symm := e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt p.2 hd_re
    have hfun : (fun s : ℝ ↦ e.symm fun i ↦ (Φℂ (s : ℂ) (ofRealPi (e p.1)) i).re) =
        Φ_raw p.1 := funext fun s ↦ congrArg e.symm (by ext i; simp [rePiCLM])
    have hval : e.symm (v₀ u_pt) = v (Φ_raw p.1 p.2) := by simp [v₀, Φ_raw, u_pt]
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, hfun, hval] using hd_symm
  rwa [funext (hΦ_eq_raw p.1 hy)]

/-- Neighborhood variant of `exists_analyticAt_localFlow`: if `v : E → E` is real-analytic on a
neighborhood `u ∈ 𝓝 x₀`, then `v` admits a local flow jointly real-analytic at `(x₀, 0)`. -/
theorem exists_analyticAt_localFlow_of_analyticOnNhd {v : E → E} {x₀ : E} {u : Set E}
    (hu : u ∈ 𝓝 x₀) (hv : AnalyticOnNhd ℝ v u) :
    ∃ Φ : E → ℝ → E, AnalyticAt ℝ (fun p : E × ℝ ↦ Φ p.1 p.2) (x₀, 0) ∧
      (∀ y, Φ y 0 = y) ∧
      ∀ᶠ p in 𝓝 ((x₀, 0) : E × ℝ), HasDerivAt (Φ p.1) (v (Φ p.1 p.2)) p.2 :=
  exists_analyticAt_localFlow (hv x₀ (mem_of_mem_nhds hu))

/-- `C^ω` variant of `exists_analyticAt_localFlow`: if `v : E → E` is `ContDiffAt ℝ ω` at `x₀`,
then `v` admits a local flow jointly `ContDiffAt ℝ ω` at `(x₀, 0)`. -/
theorem exists_contDiffAt_omega_localFlow {v : E → E} {x₀ : E} (hv : ContDiffAt ℝ ω v x₀) :
    ∃ Φ : E → ℝ → E, ContDiffAt ℝ ω (fun p : E × ℝ ↦ Φ p.1 p.2) (x₀, 0) ∧
      (∀ y, Φ y 0 = y) ∧
      ∀ᶠ p in 𝓝 ((x₀, 0) : E × ℝ), HasDerivAt (Φ p.1) (v (Φ p.1 p.2)) p.2 := by
  obtain ⟨Φ, hΦ, hΦ0, hΦderiv⟩ := exists_analyticAt_localFlow hv.analyticAt
  exact ⟨Φ, hΦ.contDiffAt, hΦ0, hΦderiv⟩

end LocalFlowNormedSpace

/-! ### 2. Real-Analytic Dependence of Maximal Integral Curves, Partial Flows, and Global Flows -/

section MaximalFlow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ω M]

/-- Auxiliary predicate: a point `p : M × ℝ` has `maximalIntegralCurveFlowDomain` as a
neighborhood and `maximalIntegralCurve` is jointly `C^ω` at `p`. -/
private def IsAnalyticMaximalFlowPoint (v : (x : M) → TangentSpace I x) (p : M × ℝ) : Prop :=
  maximalIntegralCurveFlowDomain v ∈ 𝓝 p ∧
    ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) I ω (fun q : M × ℝ ↦ maximalIntegralCurve v q.1 q.2) p

private theorem isOpen_isAnalyticMaximalFlowPoint (v : (x : M) → TangentSpace I x) :
    IsOpen {p | IsAnalyticMaximalFlowPoint (I := I) v p} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨u, hup, hu, hud⟩ := mem_nhds_iff.mp hp.1
  have hsmooth :
      {q | ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) I ω
        (fun r : M × ℝ ↦ maximalIntegralCurve v r.1 r.2) q} ∈ 𝓝 p :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hp.2
  refine Filter.mem_of_superset (Filter.inter_mem (hu.mem_nhds hud) hsmooth) ?_
  rintro q ⟨hqu, hq⟩
  exact ⟨Filter.mem_of_superset (hu.mem_nhds hqu) hup, hq⟩

private theorem IsAnalyticMaximalFlowPoint.add [BoundarylessManifold I M] [T2Space M]
    {v : (x : M) → TangentSpace I x}
    (hv : CMDiff ω (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {x : M} {s u : ℝ}
    (hs : IsAnalyticMaximalFlowPoint (I := I) v (x, s))
    (hu : IsAnalyticMaximalFlowPoint (I := I) v (maximalIntegralCurve v x s, u)) :
    IsAnalyticMaximalFlowPoint (I := I) v (x, s + u) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ω) (by simp)
  have hvone : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) := hv.of_le (by simp)
  let F : M × ℝ → M := fun p ↦ maximalIntegralCurve v p.1 p.2
  let G : M × ℝ → M × ℝ := fun p ↦ (maximalIntegralCurve v p.1 s, -s + p.2)
  have hslice : ContMDiffAt I I ω (fun y ↦ maximalIntegralCurve v y s) x :=
    hs.2.comp x (contMDiffAt_id.prodMk contMDiffAt_const)
  have hsub : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ω (fun p : M × ℝ ↦ -s + p.2) (x, s + u) :=
    ContMDiffAt.add contMDiffAt_const contMDiffAt_snd
  have hG : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ω G (x, s + u) :=
    (hslice.comp (x, s + u) contMDiffAt_fst).prodMk hsub
  have hGvalue : G (x, s + u) = (maximalIntegralCurve v x s, u) := by simp [G]
  have hfixed : ∀ᶠ p in 𝓝 ((x, s + u) : M × ℝ), s ∈ maximalIntegralCurveInterval v p.1 := by
    have hbase : ∀ᶠ y in 𝓝 x, s ∈ maximalIntegralCurveInterval v y := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hs.1] with y hy
      exact mem_maximalIntegralCurveFlowDomain.mp hy
    exact (continuousAt_fst : ContinuousAt (fun p : M × ℝ ↦ p.1) (x, s + u)).eventually hbase
  have hinner : ∀ᶠ p in 𝓝 ((x, s + u) : M × ℝ),
      -s + p.2 ∈ maximalIntegralCurveInterval v (maximalIntegralCurve v p.1 s) := by
    filter_upwards [hG.continuousAt.eventually (hGvalue ▸ hu.1)] with p hp
    exact mem_maximalIntegralCurveFlowDomain.mp hp
  have hdomain : ∀ᶠ p in 𝓝 ((x, s + u) : M × ℝ), p ∈ maximalIntegralCurveFlowDomain v := by
    filter_upwards [hfixed, hinner] with p hps hpinner
    rw [mem_maximalIntegralCurveFlowDomain]
    have hm := (mem_maximalIntegralCurveInterval_maximalIntegralCurve_iff
      (v := v) (x := p.1) (t := s) (s := -s + p.2) hvone hps).mp hpinner
    ring_nf at hm
    exact hm
  refine ⟨hdomain, ?_⟩
  refine (hu.2.comp_of_eq hG hGvalue).congr_of_eventuallyEq ?_
  filter_upwards [hfixed, hdomain] with p hps hp
  have hp' : s + (-s + p.2) ∈ maximalIntegralCurveInterval v p.1 := by
    convert mem_maximalIntegralCurveFlowDomain.mp hp using 1
    ring
  have hadd := maximalIntegralCurve_add (v := v) (x := p.1) (t := s) (s := -s + p.2) hvone hps hp'
  ring_nf at hadd
  simpa only [F, G, Function.comp_apply] using hadd

section FiniteDimensional

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M]

/-- In an extended chart at `x₀`, a real-analytic coordinate vector field produces a jointly
real-analytic coordinate flow `Φ` agreeing via `(extChartAt I x₀).symm` with
`maximalIntegralCurve v` near `(x₀, 0)`. -/
private theorem exists_analyticAt_maximalIntegralCurve_eq_extChartAt_symm
    {v : (x : M) → TangentSpace I x} {x₀ : M}
    (hvc : AnalyticAt ℝ (fun z ↦ tangentCoordChange I ((extChartAt I x₀).symm z) x₀
      ((extChartAt I x₀).symm z) (v ((extChartAt I x₀).symm z))) (extChartAt I x₀ x₀)) :
    ∃ Φ : E → ℝ → E, AnalyticAt ℝ (fun p : E × ℝ ↦ Φ p.1 p.2) (extChartAt I x₀ x₀, 0) ∧
      (∀ z, Φ z 0 = z) ∧ ∀ᶠ p in 𝓝 ((x₀, 0) : M × ℝ),
        maximalIntegralCurve v p.1 p.2 = (extChartAt I x₀).symm (Φ (extChartAt I x₀ p.1) p.2) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ω) (by simp)
  set φ := extChartAt I x₀
  obtain ⟨r, hr, hvr⟩ := hvc.exists_ball_analyticOnNhd
  have hvu : ContDiffOn ℝ 1 (fun z ↦ tangentCoordChange I (φ.symm z) x₀
      (φ.symm z) (v (φ.symm z))) (ball (φ x₀) r) :=
    (hvr.contDiffOn isOpen_ball.uniqueDiffOn).of_le le_top
  obtain ⟨Φ, hΦ, hΦ0, hΦderiv⟩ := exists_analyticAt_localFlow hvc
  refine ⟨Φ, hΦ, hΦ0, ?_⟩
  have htarget : interior φ.target ∈ 𝓝 (φ x₀) :=
    isOpen_interior.mem_nhds (I.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint)
  have hmem : ∀ᶠ p in 𝓝 ((φ x₀, 0) : E × ℝ), Φ p.1 p.2 ∈ interior φ.target :=
    hΦ.continuousAt.eventually_mem (by simpa [hΦ0] using htarget)
  have hmemu : ∀ᶠ p in 𝓝 ((φ x₀, 0) : E × ℝ), Φ p.1 p.2 ∈ ball (φ x₀) r :=
    hΦ.continuousAt.eventually_mem (by simpa [hΦ0] using isOpen_ball.mem_nhds (mem_ball_self hr))
  have hbox := hΦderiv.and (hmem.and hmemu)
  rw [nhds_prod_eq] at hbox
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := Filter.eventually_prod_iff.mp hbox
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hpb
  have hIoo : ∀ t ∈ Ioo (-ε) ε, pb t := fun t ht ↦ hball t <| by
    rw [Real.ball_eq_Ioo, zero_sub, zero_add]
    exact ht
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  have hcurve : ∀ x ∈ φ.source, pa (φ x) →
      IsMIntegralCurveOn (φ.symm ∘ Φ (φ x)) v (Ioo (-ε) ε) ∧ (φ.symm ∘ Φ (φ x)) 0 = x :=
    fun x hx hpax ↦
      ⟨IsMIntegralCurveOn.of_extChartAt_symm_of_hasDerivWithinAt
        (fun t ht ↦ (hab hpax (hIoo t ht)).1.hasDerivWithinAt)
        fun t ht ↦ interior_subset (hab hpax (hIoo t ht)).2.1, by simp [hΦ0, φ.left_inv hx]⟩
  have hx : ∀ᶠ x in 𝓝 x₀, x ∈ φ.source ∧ pa (φ x) :=
    Filter.Eventually.and (extChartAt_source_mem_nhds (I := I) x₀)
      ((continuousAt_extChartAt x₀).eventually hpa)
  filter_upwards [hx.prod_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε)] with p hp
  obtain ⟨hγ, hγ0⟩ := hcurve p.1 hp.1.1 hp.1.2
  have hpt : p.2 ∈ maximalIntegralCurveInterval v p.1 :=
    hγ.subset_maximalIntegralCurveInterval h0 hγ0 hp.2
  obtain ⟨δ, c, d, hδ, hδ0, hc0, hpcd, hmax⟩ :=
    exists_isMIntegralCurveOn_maximalIntegralCurve_eq hpt
  let a := max (-ε) c
  let b := min ε d
  have hsubγ : Ioo a b ⊆ Ioo (-ε) ε := Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
  have hsubδ : Ioo a b ⊆ Ioo c d := Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _)
  have h0' : (0 : ℝ) ∈ Ioo a b := ⟨max_lt h0.1 hc0.1, lt_min h0.2 hc0.2⟩
  have hp' : p.2 ∈ Ioo a b := ⟨max_lt hp.2.1 hpcd.1, lt_min hp.2.2 hpcd.2⟩
  have hΦt (t : ℝ) (ht : t ∈ Ioo a b) :
      Φ (φ p.1) t ∈ interior φ.target ∧ Φ (φ p.1) t ∈ ball (φ x₀) r :=
    (hab hp.1.2 (hIoo t (hsubγ ht))).2
  have hγsrc : ∀ t ∈ Ioo a b, (φ.symm ∘ Φ (φ p.1)) t ∈ φ.source := fun t ht ↦
    φ.map_target (interior_subset (hΦt t ht).1)
  have hγu : ∀ t ∈ Ioo a b, φ ((φ.symm ∘ Φ (φ p.1)) t) ∈ ball (φ x₀) r := fun t ht ↦ by
    rw [Function.comp_apply, φ.right_inv (interior_subset (hΦt t ht).1)]
    exact (hΦt t ht).2
  have heq := (hγ.mono hsubγ).eqOn_of_contDiffOn_extChartAt isOpen_ball hvu (hδ.mono hsubδ)
    hγsrc hγu h0' (hγ0.trans hδ0.symm)
  exact hmax.trans (heq hp').symm

/-- **Real-analytic dependence of the maximal integral curve near time zero.**
Suppose `v` is `C^ω` at `x₀` on a Hausdorff boundaryless finite-dimensional `C^ω` manifold `M`.
Then `(x, t) ↦ maximalIntegralCurve v x t` is jointly `C^ω` at `(x₀, 0)`. -/
theorem contMDiffAt_omega_maximalIntegralCurve {v : (x : M) → TangentSpace I x} {x₀ : M}
    (hvx : CMDiffAt ω (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) x₀) :
    ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) I ω (fun p : M × ℝ ↦ maximalIntegralCurve v p.1 p.2) (x₀, 0) := by
  have hvc : AnalyticAt ℝ (fun z ↦ tangentCoordChange I ((extChartAt I x₀).symm z) x₀
      ((extChartAt I x₀).symm z) (v ((extChartAt I x₀).symm z))) (extChartAt I x₀ x₀) :=
    (((contMDiffAt_iff.mp hvx).2.contDiffAt
      (range_mem_nhds_isInteriorPoint BoundarylessManifold.isInteriorPoint)).snd).analyticAt
  obtain ⟨Φ, hΦ, hΦ0, h⟩ := exists_analyticAt_maximalIntegralCurve_eq_extChartAt_symm hvc
  have hchart : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E × ℝ) ω
      (fun p : M × ℝ ↦ (extChartAt I x₀ p.1, p.2)) (x₀, 0) :=
    ((contMDiffAt_extChartAt (I := I) (n := ω) (x := x₀)).comp (x₀, (0 : ℝ))
      (contMDiffAt_fst (I := I) (J := 𝓘(ℝ, ℝ)))).prodMk_space
      (contMDiffAt_snd (I := I) (J := 𝓘(ℝ, ℝ)))
  have hsymm : ContMDiffAt 𝓘(ℝ, E) I ω (extChartAt I x₀).symm (extChartAt I x₀ x₀) :=
    (contMDiffWithinAt_extChartAt_symm_range_self x₀).contMDiffAt
      (range_mem_nhds_isInteriorPoint BoundarylessManifold.isInteriorPoint)
  have hΦ' : ContMDiffAt 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E) ω (fun p : E × ℝ ↦ Φ p.1 p.2)
      (extChartAt I x₀ x₀, 0) :=
    hΦ.contDiffAt.contMDiffAt
  have hflow := hsymm.comp_of_eq (hΦ'.comp (x₀, (0 : ℝ)) hchart) (by simp [hΦ0])
  exact hflow.congr_of_eventuallyEq (h.mono fun p hp ↦ hp)

private theorem isAnalyticMaximalFlowPoint_zero {v : (x : M) → TangentSpace I x}
    (hv : CMDiff ω (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (x : M) :
    IsAnalyticMaximalFlowPoint (I := I) v (x, 0) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ω) (by simp)
  have hvone : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) := hv.of_le (by simp)
  refine ⟨?_, contMDiffAt_omega_maximalIntegralCurve hv.contMDiffAt⟩
  filter_upwards [eventually_mem_maximalIntegralCurveInterval (x := x) hvone.contMDiffAt] with p hp
  exact mem_maximalIntegralCurveFlowDomain.mpr hp

private theorem isClosed_setOf_isAnalyticMaximalFlowPoint_inter
    {v : (x : M) → TangentSpace I x}
    (hv : CMDiff ω (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (x : M) {K : Set ℝ}
    (hK : IsClosed K) (hcurve : ContinuousOn (maximalIntegralCurve v x) K) :
    IsClosed ({s : ℝ | IsAnalyticMaximalFlowPoint (I := I) v (x, s)} ∩ K) := by
  have hPopen : IsOpen {p | IsAnalyticMaximalFlowPoint (I := I) v p} :=
    isOpen_isAnalyticMaximalFlowPoint (I := I) v
  rw [← closure_subset_iff_isClosed]
  intro r hr
  have hrK : r ∈ K := hK.closure_subset_iff.mpr inter_subset_right hr
  have hgr : ContinuousWithinAt (fun s : ℝ ↦ (maximalIntegralCurve v x s, r - s)) K r :=
    (hcurve r hrK).prodMk (continuousAt_const.sub continuousAt_id).continuousWithinAt
  have hzero : (maximalIntegralCurve v x r, (0 : ℝ)) ∈
      {p | IsAnalyticMaximalFlowPoint (I := I) v p} :=
    isAnalyticMaximalFlowPoint_zero (I := I) hv _
  have hpre : {s : ℝ | IsAnalyticMaximalFlowPoint (I := I) v
      (maximalIntegralCurve v x s, r - s)} ∈ 𝓝[K] r := by
    have hzero' : (maximalIntegralCurve v x r, r - r) ∈
        {p | IsAnalyticMaximalFlowPoint (I := I) v p} := by
      simpa only [sub_self] using hzero
    exact hgr.eventually (hPopen.mem_nhds hzero')
  obtain ⟨w, hwr, hw⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpre
  obtain ⟨s, hsw, hsS, hsK⟩ := mem_closure_iff_nhds.mp hr w hwr
  have hsr : IsAnalyticMaximalFlowPoint (I := I) v (maximalIntegralCurve v x s, r - s) :=
    hw ⟨hsw, hsK⟩
  have hadd := hsS.add hv hsr
  ring_nf at hadd
  exact ⟨hadd, hrK⟩

private theorem isAnalyticMaximalFlowPoint_of_mem {v : (x : M) → TangentSpace I x}
    (hv : CMDiff ω (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    {x : M} {t : ℝ} (ht : t ∈ maximalIntegralCurveInterval v x) :
    IsAnalyticMaximalFlowPoint (I := I) v (x, t) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ω) (by simp)
  have hvone : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) := hv.of_le (by simp)
  let P : Set (M × ℝ) := {p | IsAnalyticMaximalFlowPoint (I := I) v p}
  let S : Set ℝ := {s | (x, s) ∈ P}
  let K : Set ℝ := Icc (min 0 t) (max 0 t)
  have h0 : (0 : ℝ) ∈ maximalIntegralCurveInterval v x :=
    zero_mem_maximalIntegralCurveInterval hvone.contMDiffAt
  have hKsub : K ⊆ maximalIntegralCurveInterval v x := by
    intro r hr
    dsimp only [K] at hr
    rcases le_total 0 t with h | h
    · rw [min_eq_left h, max_eq_right h] at hr
      exact ordConnected_maximalIntegralCurveInterval.out h0 ht hr
    · rw [min_eq_right h, max_eq_left h] at hr
      exact ordConnected_maximalIntegralCurveInterval.out ht h0 hr
  have hSopen : IsOpen S :=
    (isOpen_isAnalyticMaximalFlowPoint (I := I) v).preimage (continuous_const.prodMk continuous_id)
  have hcurve : ContinuousOn (maximalIntegralCurve v x) K :=
    (isMIntegralCurveOn_maximalIntegralCurve hvone).continuousOn.mono hKsub
  have hSKclosed : IsClosed (S ∩ K) :=
    isClosed_setOf_isAnalyticMaximalFlowPoint_inter hv x isClosed_Icc hcurve
  have h0K : (0 : ℝ) ∈ K := ⟨min_le_left _ _, le_max_left _ _⟩
  have htK : t ∈ K := ⟨min_le_right _ _, le_max_right _ _⟩
  let T : Set K := {r | (r : ℝ) ∈ S}
  have hTopen : IsOpen T := hSopen.preimage continuous_subtypeVal
  have hTclosed : IsClosed T := by
    have h : IsClosed ((fun r : K ↦ (r : ℝ)) ⁻¹' (S ∩ K)) :=
      hSKclosed.preimage continuous_subtypeVal
    have heq : (fun r : K ↦ (r : ℝ)) ⁻¹' (S ∩ K) = T := by
      ext r
      exact ⟨fun hr ↦ hr.1, fun hr ↦ ⟨hr, r.property⟩⟩
    rwa [heq] at h
  let _ : PreconnectedSpace K := Subtype.preconnectedSpace isPreconnected_Icc
  have h0S : (0 : ℝ) ∈ S := isAnalyticMaximalFlowPoint_zero (I := I) hv x
  have hKT : (Set.univ : Set K) ⊆ T :=
    isPreconnected_univ.subset_isClopen ⟨hTclosed, hTopen⟩
      ⟨⟨0, h0K⟩, mem_inter (mem_univ _) h0S⟩
  exact hKT (mem_univ (⟨t, htK⟩ : K))

/-- **Real-analyticity of the maximal integral curve on its natural domain.**
For a `C^ω` vector field `v` on a Hausdorff boundaryless finite-dimensional `C^ω` manifold `M`,
the map `(x, t) ↦ maximalIntegralCurve v x t` is jointly `C^ω` on
`maximalIntegralCurveFlowDomain v`. -/
theorem contMDiffOn_omega_maximalIntegralCurve {v : (x : M) → TangentSpace I x}
    (hv : CMDiff ω (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ω (fun p : M × ℝ ↦ maximalIntegralCurve v p.1 p.2)
      (maximalIntegralCurveFlowDomain v) :=
  fun _ hp ↦
    (isAnalyticMaximalFlowPoint_of_mem hv
      (mem_maximalIntegralCurveFlowDomain.mp hp)).2.contMDiffWithinAt

/-- **Real-analyticity of the maximal flow on `flowDomain v`.**
For a `C^ω` vector field `v` on a Hausdorff boundaryless finite-dimensional `C^ω` manifold `M`,
the partial flow `(t, x) ↦ flowOf v t x` is jointly `C^ω` on `flowDomain v`. -/
theorem contMDiffOn_omega_flowOf {v : (x : M) → TangentSpace I x}
    (hv : CMDiff ω (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ω (fun p : ℝ × M ↦ flowOf v p.1 p.2) (flowDomain v) := by
  have h := (contMDiffOn_omega_maximalIntegralCurve hv).comp
    (contMDiff_snd.prodMk contMDiff_fst).contMDiffOn
    (s := flowDomain v) fun p hp ↦ mem_maximalIntegralCurveFlowDomain.mpr (mem_flowDomain.mp hp)
  have hfun : ((fun p : M × ℝ ↦ maximalIntegralCurve v p.1 p.2) ∘
      fun p : ℝ × M ↦ (p.2, p.1)) = fun p : ℝ × M ↦ flowOf v p.1 p.2 :=
    funext fun p ↦ (flowOf_apply v p.1 p.2).symm
  rwa [hfun] at h

/-- **Pointwise real-analyticity of the maximal flow.**
For a `C^ω` vector field `v`, `(t, x) ↦ flowOf v t x` is `ContMDiffAt` of order `ω` at every
point `q ∈ flowDomain v`. -/
theorem contMDiffAt_omega_flowOf {v : (x : M) → TangentSpace I x}
    (hv : CMDiff ω (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    {q : ℝ × M} (hq : q ∈ flowDomain v) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ω (fun p : ℝ × M ↦ flowOf v p.1 p.2) q := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ω) (by simp)
  have hv₁ : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) := hv.of_le (by simp)
  exact (contMDiffOn_omega_flowOf hv).contMDiffAt ((isOpen_flowDomain hv₁).mem_nhds hq)

/-- **Composition of a `C^ω` partial flow with `C^ω` families of times and points.**
Flowing a `C^ω` family of initial points `f` for a `C^ω` family of times `τ` along a `C^ω`
vector field `v` is `C^ω` wherever `(τ z, f z) ∈ flowDomain v`. -/
theorem contMDiffAt_omega_flowOf_comp {v : (x : M) → TangentSpace I x}
    (hv : CMDiff ω (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    {τ : N → ℝ} {f : N → M} {z : N} (hτ : ContMDiffAt J 𝓘(ℝ) ω τ z)
    (hf : ContMDiffAt J I ω f z) (hz : (τ z, f z) ∈ flowDomain v) :
    ContMDiffAt J I ω (fun y ↦ flowOf v (τ y) (f y)) z :=
  (contMDiffAt_omega_flowOf hv hz).comp z (hτ.prodMk hf)

section GlobalFlow

variable [IsManifold I 1 M] {v : (x : M) → TangentSpace I x}
  (hv₁ : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
  (hcomplete : IsCompleteVectorField v)
  (hvω : ContMDiff I I.tangent ω (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
include hvω

/-- **Real-analyticity of the global flow of a complete `C^ω` vector field.**
If `v` is a complete `C^ω` vector field on a Hausdorff boundaryless finite-dimensional `C^ω`
manifold `M`, then `(t, x) ↦ globalFlow v hv₁ hcomplete t x` is jointly `C^ω` on `ℝ × M`. -/
theorem contMDiff_omega_globalFlow_uncurry :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ω
      (fun p : ℝ × M ↦ globalFlow v hv₁ hcomplete p.1 p.2) := by
  have h := contMDiffOn_omega_maximalIntegralCurve hvω
  rw [maximalIntegralCurveFlowDomain_eq_univ
    hcomplete.maximalIntegralCurveInterval_eq_univ, contMDiffOn_univ] at h
  simp only [globalFlow_apply]
  exact h.comp (contMDiff_snd.prodMk contMDiff_fst)

/-- For a complete `C^ω` vector field `v`, each time-`t` map `globalFlow v hv₁ hcomplete t` is
`C^ω`. -/
theorem contMDiff_omega_globalFlow_apply (t : ℝ) :
    ContMDiff I I ω (globalFlow v hv₁ hcomplete t) :=
  (contMDiff_omega_globalFlow_uncurry hv₁ hcomplete hvω).comp
    (contMDiff_const.prodMk contMDiff_id)

/-- **The time-`t` map of a complete `C^ω` vector field as a `C^ω` diffeomorphism.**
Upgrades `x ↦ globalFlow v hv₁ hcomplete t x` to `M ≃ₘ^ω⟮I, I⟯ M`, with inverse given by the
time-`(-t)` map. -/
noncomputable def globalFlowAnalyticDiffeomorph (t : ℝ) : M ≃ₘ^ω⟮I, I⟯ M where
  toEquiv := ((globalFlow v hv₁ hcomplete).toHomeomorph t).toEquiv
  contMDiff_toFun := contMDiff_omega_globalFlow_apply hv₁ hcomplete hvω t
  contMDiff_invFun := contMDiff_omega_globalFlow_apply hv₁ hcomplete hvω (-t)

/-- Evaluating `globalFlowAnalyticDiffeomorph` at `(t, x)` recovers
`globalFlow v hv₁ hcomplete t x`. -/
@[simp, grind =]
theorem globalFlowAnalyticDiffeomorph_apply (t : ℝ) (x : M) :
    globalFlowAnalyticDiffeomorph hv₁ hcomplete hvω t x =
      globalFlow v hv₁ hcomplete t x := by
  rw [← Diffeomorph.coe_toEquiv, globalFlowAnalyticDiffeomorph, Homeomorph.coe_toEquiv,
    Flow.toHomeomorph_apply]

/-- Function-level coercion identity for `globalFlowAnalyticDiffeomorph`. -/
theorem globalFlowAnalyticDiffeomorph_def (t : ℝ) :
    ⇑(globalFlowAnalyticDiffeomorph hv₁ hcomplete hvω t) =
      globalFlow v hv₁ hcomplete t :=
  funext (globalFlowAnalyticDiffeomorph_apply hv₁ hcomplete hvω t)

/-- The inverse of `globalFlowAnalyticDiffeomorph` at time `t` acts as the time-`(-t)` flow. -/
@[simp, grind =]
theorem globalFlowAnalyticDiffeomorph_symm_apply (t : ℝ) (x : M) :
    (globalFlowAnalyticDiffeomorph hv₁ hcomplete hvω t).symm x =
      globalFlow v hv₁ hcomplete (-t) x := by
  rw [← Diffeomorph.coe_toEquiv, Diffeomorph.symm_toEquiv, globalFlowAnalyticDiffeomorph,
    Homeomorph.coe_symm_toEquiv, Flow.toHomeomorph_symm_apply]

/-- At time `0`, `globalFlowAnalyticDiffeomorph` is the identity `C^ω` diffeomorphism. -/
@[simp]
theorem globalFlowAnalyticDiffeomorph_zero :
    globalFlowAnalyticDiffeomorph hv₁ hcomplete hvω 0 = 1 := by
  ext x
  simp [Diffeomorph.one_apply]

/-- One-parameter group law for `globalFlowAnalyticDiffeomorph`: time `s + t` acts as composition of
the time-`s` and time-`t` `C^ω` diffeomorphisms. -/
theorem globalFlowAnalyticDiffeomorph_add (s t : ℝ) :
    globalFlowAnalyticDiffeomorph hv₁ hcomplete hvω (s + t) =
      globalFlowAnalyticDiffeomorph hv₁ hcomplete hvω s *
        globalFlowAnalyticDiffeomorph hv₁ hcomplete hvω t := by
  ext x
  simp only [Diffeomorph.mul_apply, globalFlowAnalyticDiffeomorph_apply]
  exact Flow.map_add (globalFlow v hv₁ hcomplete) s t x

/-- **The global flow of a complete `C^ω` vector field as an additive homomorphism into the group
of `C^ω` self-diffeomorphisms.** -/
noncomputable def globalFlowAnalyticDiffeomorphHom :
    ℝ →+ Additive (M ≃ₘ^ω⟮I, I⟯ M) where
  toFun t := Additive.ofMul (globalFlowAnalyticDiffeomorph hv₁ hcomplete hvω t)
  map_zero' := by simp
  map_add' s t := by simp [globalFlowAnalyticDiffeomorph_add]

/-- Unwrapping `Additive.toMul` on `globalFlowAnalyticDiffeomorphHom` recovers
`globalFlowAnalyticDiffeomorph`. -/
@[simp, grind =]
theorem toMul_globalFlowAnalyticDiffeomorphHom (t : ℝ) :
    (globalFlowAnalyticDiffeomorphHom hv₁ hcomplete hvω t).toMul =
      globalFlowAnalyticDiffeomorph hv₁ hcomplete hvω t := by
  rfl

end GlobalFlow

end FiniteDimensional

end MaximalFlow

/-! ### 3. Real-Analytic Transverse Hitting Times and Section Transitions -/

section HittingTime

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ω M]
  [BoundarylessManifold I M]
  {v : (x : M) → TangentSpace I x} {g : M → ℝ} {T : ℝ} {p : M}

/-- In preferred coordinates at `p`, `(u, t) ↦ g (flowOf v t ((extChartAt I p).symm u))`
is real-analytic at `(extChartAt I p p, T)`. -/
theorem analyticAt_chartLevel_omega
    (hv : CMDiff ω (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hT : (T, p) ∈ flowDomain v)
    (hg : ContMDiffAt I 𝓘(ℝ) ω g (flowOf v T p)) :
    AnalyticAt ℝ (fun u : E × ℝ ↦ g (flowOf v u.2 ((extChartAt I p).symm u.1)))
      (extChartAt I p p, T) := by
  rw [← contMDiffAt_modelSpace_omega_iff_analyticAt]
  have htarget : (extChartAt I p).target ∈ 𝓝 (extChartAt I p p) :=
    mem_interior_iff_mem_nhds.mp (I.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint)
  have hsymm : ContMDiffAt 𝓘(ℝ, E) I ω (extChartAt I p).symm (extChartAt I p p) :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt htarget
  have hflow := contMDiffAt_omega_flowOf_comp (z := (extChartAt I p p, T)) (τ := Prod.snd)
    (f := fun u : E × ℝ ↦ (extChartAt I p).symm u.1) hv contDiffAt_snd.contMDiffAt
    (hsymm.comp_of_eq contDiffAt_fst.contMDiffAt rfl) (by simpa only [extChartAt_to_inv] using hT)
  exact hg.comp_of_eq hflow (by simp)

/-- **Real-analyticity of the hitting time of a transverse section.**
Let `v` be a `C^ω` vector field on a Hausdorff boundaryless finite-dimensional `C^ω` manifold `M`
with `(T, p) ∈ flowDomain v`, and let `g : M → ℝ` be `C^ω` at `flowOf v T p` with
`mvfderiv I g (flowOf v T p) (v (flowOf v T p)) ≠ 0`. Then `flowHittingTime v g T p` is `C^ω`
at `p`. -/
theorem contMDiffAt_omega_flowHittingTime [IsManifold I 1 M]
    (hv : CMDiff ω (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hT : (T, p) ∈ flowDomain v)
    (hg : ContMDiffAt I 𝓘(ℝ) ω g (flowOf v T p))
    (hgv : mvfderiv I g (flowOf v T p) (v (flowOf v T p)) ≠ 0) :
    ContMDiffAt I 𝓘(ℝ) ω (flowHittingTime v g T p) p := by
  have hv₁ : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) := hv.of_le (by simp)
  have hg₁ : ContMDiffAt I 𝓘(ℝ) 1 g (flowOf v T p) := hg.of_le (by simp)
  let F : E × ℝ → ℝ := fun u ↦ g (flowOf v u.2 ((extChartAt I p).symm u.1))
  have hFan : AnalyticAt ℝ F (extChartAt I p p, T) := analyticAt_chartLevel_omega hv hT hg
  have hdfu : HasStrictFDerivAt F (fderiv ℝ F (extChartAt I p p, T)) (extChartAt I p p, T) :=
    hFan.hasStrictFDerivAt
  have hpart : fderiv ℝ F (extChartAt I p p, T) ∘L .inr ℝ E ℝ =
      (1 : ℝ →L[ℝ] ℝ).smulRight (mvfderiv I g (flowOf v T p) (v (flowOf v T p))) := by
    have h₁ := hdfu.hasFDerivAt.comp T (hasFDerivAt_prodMk_right (extChartAt I p p) T)
    have h₂ : HasDerivAt (fun t ↦ F (extChartAt I p p, t))
        (mvfderiv I g (flowOf v T p) (v (flowOf v T p))) T := by
      simpa [F] using hasDerivAt_comp_flowOf hv₁ hT (hg₁.mdifferentiableAt one_ne_zero)
    exact h₁.unique (hasDerivAt_iff_hasFDerivAt.mp h₂)
  have hinv : (fderiv ℝ F (extChartAt I p p, T) ∘L .inr ℝ E ℝ).IsInvertible := by
    rw [hpart]
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hgv), ?_⟩
    ext
    simp
  let ψ : E → ℝ := hdfu.implicitFunctionOfProdDomain hinv
  have hψ_an : AnalyticAt ℝ ψ (extChartAt I p p) :=
    hdfu.analyticAt_implicitFunctionOfProdDomain hinv hFan
  let τ : M → ℝ := fun z ↦ ψ (extChartAt I p z)
  have hτ : ContMDiffAt I 𝓘(ℝ) ω τ p :=
    (contMDiffAt_modelSpace_omega_iff_analyticAt.mpr hψ_an).comp p contMDiffAt_extChartAt
  have hψ_self : ψ (extChartAt I p p) = T :=
    eq_of_tendsto_nhds (hdfu.tendsto_implicitFunctionOfProdDomain hinv)
  refine hτ.congr_of_eventuallyEq (eventuallyEq_flowHittingTime hv₁ hT hg₁ hgv
    hτ.continuousAt hψ_self ?_).symm
  filter_upwards [(continuousAt_extChartAt p).preimage_mem_nhds
      (hdfu.eventually_apply_implicitFunctionOfProdDomain hinv),
    extChartAt_source_mem_nhds (I := I) p] with z hzlevel hsrc
  have hFz : F (extChartAt I p z, τ z) = F (extChartAt I p p, T) := hzlevel
  simpa only [F, (extChartAt I p).left_inv hsrc,
    (extChartAt I p).left_inv (mem_extChartAt_source p)] using hFz

/-- **Real-analyticity of the transition to a transverse section.**
Under the hypotheses of `contMDiffAt_omega_flowHittingTime`, the transition map
`flowTransition v g T p` sending `z ↦ flowOf v (flowHittingTime v g T p z) z` is `C^ω` at `p`. -/
theorem contMDiffAt_omega_flowTransition [IsManifold I 1 M]
    (hv : CMDiff ω (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hT : (T, p) ∈ flowDomain v)
    (hg : ContMDiffAt I 𝓘(ℝ) ω g (flowOf v T p))
    (hgv : mvfderiv I g (flowOf v T p) (v (flowOf v T p)) ≠ 0) :
    ContMDiffAt I I ω (flowTransition v g T p) p := by
  rw [flowTransition_def]
  exact contMDiffAt_omega_flowOf_comp hv (contMDiffAt_omega_flowHittingTime hv hT hg hgv)
    contMDiffAt_id (by simpa using hT)

end HittingTime

/-! ### 4. Active and Sharpness Witnesses on `ℝ × ℝ` -/

section Witnesses

/-- **Active `ℝ × ℝ` witness**: for the planar rotation field `v (x, y) = (-y, x)` and the
transverse coordinate function `g (x, y) = x` along the orbit from `(1, 0)` to `(0, 1)` at time
`π / 2`, both `flowHittingTime v g (π / 2) (1, 0)` and `flowTransition v g (π / 2) (1, 0)` are
`C^ω` at `(1, 0)`, and `flowHittingTime` equals `π / 2 - Real.arctan (y / x)` near `(1, 0)`. -/
theorem contMDiffAt_omega_planarRotation_hittingTime_and_transition :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ω
      (flowHittingTime (I := 𝓘(ℝ, ℝ × ℝ)) (fun q : ℝ × ℝ ↦ (-q.2, q.1)) Prod.fst (Real.pi / 2)
        (1, 0)) (1, 0) ∧
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ω
      (flowTransition (I := 𝓘(ℝ, ℝ × ℝ)) (fun q : ℝ × ℝ ↦ (-q.2, q.1)) Prod.fst (Real.pi / 2)
        (1, 0)) (1, 0) ∧
    (∀ᶠ q : ℝ × ℝ in 𝓝 (1, 0),
      flowHittingTime (I := 𝓘(ℝ, ℝ × ℝ)) (fun r : ℝ × ℝ ↦ (-r.2, r.1)) Prod.fst (Real.pi / 2)
        (1, 0) q = Real.pi / 2 - Real.arctan (q.2 / q.1)) := by
  let v : (q : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) q := fun q ↦ (-q.2, q.1)
  have hvω : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ)).tangent ω
      (fun q : ℝ × ℝ ↦ (⟨q, v q⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) := by
    simpa [v] using contMDiff_planarRotation 1 ω
  have hT : (Real.pi / 2, ((1, 0) : ℝ × ℝ)) ∈ flowDomain (I := 𝓘(ℝ, ℝ × ℝ)) v := by
    simpa [v] using (isCompleteVectorField_planarRotation 1).mem_flowDomain (Real.pi / 2) (1, 0)
  have hq : flowOf (I := 𝓘(ℝ, ℝ × ℝ)) v (Real.pi / 2) (1, 0) = (0, 1) :=
    flowOf_planarRotation_pi_div_two
  have hgω : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ω (Prod.fst : ℝ × ℝ → ℝ)
      (flowOf (I := 𝓘(ℝ, ℝ × ℝ)) v (Real.pi / 2) (1, 0)) := contDiffAt_fst.contMDiffAt
  have hgv : mvfderiv 𝓘(ℝ, ℝ × ℝ) (Prod.fst : ℝ × ℝ → ℝ)
      (flowOf (I := 𝓘(ℝ, ℝ × ℝ)) v (Real.pi / 2) (1, 0))
      (v (flowOf (I := 𝓘(ℝ, ℝ × ℝ)) v (Real.pi / 2) (1, 0))) ≠ 0 := by
    have hd1 := hasDerivAt_comp_flowOf (hvω.of_le (by simp)) hT
      ((hgω.of_le (by simp)).mdifferentiableAt one_ne_zero)
    have hfun : (fun t : ℝ ↦ (flowOf (I := 𝓘(ℝ, ℝ × ℝ)) v t (1, 0)).1) = Real.cos := by
      ext t; simpa [v] using congrArg Prod.fst (flowOf_planarRotation 1 t (1, 0))
    rw [hfun] at hd1
    have hd2 : HasDerivAt Real.cos (-1) (Real.pi / 2) := by
      simpa using Real.hasDerivAt_cos (Real.pi / 2)
    rw [hd1.unique hd2]
    exact neg_ne_zero.mpr one_ne_zero
  refine ⟨contMDiffAt_omega_flowHittingTime hvω hT hgω hgv,
    contMDiffAt_omega_flowTransition hvω hT hgω hgv, ?_⟩
  let τ : ℝ × ℝ → ℝ := fun q ↦ Real.pi / 2 - Real.arctan (q.2 / q.1)
  have hτ_cont : ContinuousAt τ (1, 0) :=
    continuousAt_const.sub <| Real.continuous_arctan.continuousAt.comp <|
      continuousAt_snd.div continuousAt_fst one_ne_zero
  refine (eventuallyEq_flowHittingTime (hvω.of_le (by simp)) hT (hgω.of_le (by simp)) hgv
    hτ_cont (by simp [τ]) ?_).symm
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds zero_lt_one)] with q hqx
  have hflow_q : flowOf (I := 𝓘(ℝ, ℝ × ℝ)) v (τ q) q =
      (Real.cos (τ q) * q.1 - Real.sin (τ q) * q.2,
        Real.sin (τ q) * q.1 + Real.cos (τ q) * q.2) := by
    simpa [v] using flowOf_planarRotation 1 (τ q) q
  rw [hq, hflow_q]; dsimp only [τ]
  rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.sin_arctan, Real.cos_arctan]
  have hden : √(1 + (q.2 / q.1) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hqx_ne : q.1 ≠ 0 := hqx.ne'
  field_simp [hden, hqx_ne]; ring

/-- **Analyticity-sharpness witnesses on `ℝ × ℝ`**:
(1) the complete `C^∞` shear field `v (x, y) = (expNegInvGlue y, 0)` has a `C^∞` time-`1` global
flow that fails to be `C^ω` at `(0, 0)`;
(2) for the constant `C^ω` field `v₀ (x, y) = (0, 1)`, the `C^∞` function
`g (x, y) = y - expNegInvGlue x` is transverse at `(0, 0)` (`mvfderiv g (0, 0) (0, 1) ≠ 0`), yet
`flowHittingTime v₀ g 0 (0, 0)` fails to be `C^ω` at `(0, 0)`. -/
theorem not_contMDiffAt_omega_flowOf_and_flowHittingTime_of_smooth :
    (∃ (v : (q : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) q)
        (hv_inf : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ)).tangent (⊤ : ℕ∞)
          (fun q : ℝ × ℝ ↦ (⟨q, v q⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))))
        (hc : IsCompleteVectorField (I := 𝓘(ℝ, ℝ × ℝ)) v),
      ¬ ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ω
        (globalFlow (I := 𝓘(ℝ, ℝ × ℝ)) v (hv_inf.of_le (by exact_mod_cast le_top)) hc 1) (0, 0)) ∧
    (∃ (g : ℝ × ℝ → ℝ),
      ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (⊤ : ℕ∞) g ∧
      mvfderiv 𝓘(ℝ, ℝ × ℝ) g (0, 0) ((0, 1) : TangentSpace 𝓘(ℝ, ℝ × ℝ) ((0, 0) : ℝ × ℝ)) ≠ 0 ∧
      ¬ ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ω
        (flowHittingTime (I := 𝓘(ℝ, ℝ × ℝ)) (fun _ : ℝ × ℝ ↦ (0, 1)) g 0 (0, 0)) (0, 0)) := by
  refine ⟨?_, ?_⟩
  · let v : (q : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) q := fun q ↦ (expNegInvGlue q.2, 0)
    have hv_inf : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ)).tangent (⊤ : ℕ∞)
        (fun q : ℝ × ℝ ↦ (⟨q, v q⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) :=
      contMDiff_vectorSpace_iff_contDiff.mpr <|
        (expNegInvGlue.contDiff.comp contDiff_snd).prodMk contDiff_const
    have hv₁ := hv_inf.of_le (m := (1 : ℕ∞ω)) (by exact_mod_cast le_top)
    have hcurve : ∀ p : ℝ × ℝ,
        IsMIntegralCurve (I := 𝓘(ℝ, ℝ × ℝ))
          (fun t : ℝ ↦ (p.1 + t * expNegInvGlue p.2, p.2)) v := fun p t ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ p.1 + s * expNegInvGlue p.2) (expNegInvGlue p.2) t := by
        simpa using ((hasDerivAt_id t).mul_const (expNegInvGlue p.2)).const_add p.1
      exact (hd1.prodMk (hasDerivAt_const t p.2)).hasFDerivAt.hasMFDerivAt
    have hc : IsCompleteVectorField (I := 𝓘(ℝ, ℝ × ℝ)) v :=
      (isCompleteVectorField_iff_exists_isMIntegralCurve hv₁).mpr fun p ↦
        ⟨fun t ↦ (p.1 + t * expNegInvGlue p.2, p.2), by simp, hcurve p⟩
    refine ⟨v, hv_inf, hc, fun hω ↦ expNegInvGlue.not_analyticAt_zero ?_⟩
    have hval : ∀ y : ℝ,
        (globalFlow (I := 𝓘(ℝ, ℝ × ℝ)) v hv₁ hc 1 (0, y)).1 = expNegInvGlue y := fun y ↦ by
      simpa using congrArg Prod.fst (globalFlow_eq_of_isMIntegralCurve hv₁ hc (hcurve (0, y)) 1)
    have hemb : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ω (fun y : ℝ ↦ ((0 : ℝ), y)) 0 :=
      (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt
    have hslice : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ω
        (fun y : ℝ ↦ (globalFlow (I := 𝓘(ℝ, ℝ × ℝ)) v hv₁ hc 1 (0, y)).1) 0 :=
      contDiffAt_fst.contMDiffAt.comp 0 (hω.comp 0 hemb)
    exact (contMDiffAt_modelSpace_omega_iff_analyticAt.mp hslice).congr (Eventually.of_forall hval)
  · let v₀ : (q : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) q := fun _ ↦ (0, 1)
    let g : ℝ × ℝ → ℝ := fun q ↦ q.2 - expNegInvGlue q.1
    have hg_inf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (⊤ : ℕ∞) g :=
      (contDiff_snd.sub (expNegInvGlue.contDiff.comp contDiff_fst)).contMDiff
    have hv₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ)).tangent 1
        (fun q : ℝ × ℝ ↦ (⟨q, v₀ q⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) :=
      contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
    have hT : ((0 : ℝ), ((0, 0) : ℝ × ℝ)) ∈ flowDomain (I := 𝓘(ℝ, ℝ × ℝ)) v₀ :=
      (isCompleteVectorField_const (0, 1)).mem_flowDomain 0 (0, 0)
    have hq0 : flowOf (I := 𝓘(ℝ, ℝ × ℝ)) v₀ 0 (0, 0) = (0, 0) := flowOf_zero v₀ (0, 0)
    have hgv : mvfderiv 𝓘(ℝ, ℝ × ℝ) g (0, 0)
        ((0, 1) : TangentSpace 𝓘(ℝ, ℝ × ℝ) ((0, 0) : ℝ × ℝ)) ≠ 0 := by
      have hg₁_q : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) 1 g (flowOf (I := 𝓘(ℝ, ℝ × ℝ)) v₀ 0 (0, 0)) :=
        hg_inf.contMDiffAt.of_le (by exact_mod_cast le_top)
      have hd1 := hasDerivAt_comp_flowOf hv₁ hT (hg₁_q.mdifferentiableAt one_ne_zero)
      rw [hq0] at hd1
      have hfun : (fun t : ℝ ↦ g (flowOf (I := 𝓘(ℝ, ℝ × ℝ)) v₀ t (0, 0))) = id := by
        ext t; simp [v₀, g]
      rw [hfun] at hd1
      rw [hd1.unique (hasDerivAt_id 0)]
      exact one_ne_zero
    refine ⟨g, hg_inf, hgv, fun hω ↦ expNegInvGlue.not_analyticAt_zero ?_⟩
    let τ : ℝ × ℝ → ℝ := fun q ↦ expNegInvGlue q.1 - q.2
    have hτ_cont : ContinuousAt τ (0, 0) :=
      ((expNegInvGlue.contDiff (n := 0)).continuous.comp continuous_fst).continuousAt.sub
        continuousAt_snd
    have hτ_eq : τ =ᶠ[𝓝 (0, 0)] flowHittingTime (I := 𝓘(ℝ, ℝ × ℝ)) v₀ g 0 (0, 0) :=
      eventuallyEq_flowHittingTime hv₁ hT
        (hg_inf.contMDiffAt.of_le (by exact_mod_cast le_top))
        (hq0.symm ▸ hgv) hτ_cont (by simp [τ]) (Eventually.of_forall fun q ↦ by simp [v₀, g, τ])
    have hemb : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ω (fun x : ℝ ↦ (x, (0 : ℝ))) 0 :=
      (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt
    have hslice : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ω (fun x : ℝ ↦ τ (x, 0)) 0 :=
      (hω.congr_of_eventuallyEq hτ_eq).comp_of_eq hemb rfl
    exact (contMDiffAt_modelSpace_omega_iff_analyticAt.mp hslice).congr
      (Eventually.of_forall fun x ↦ by simp [τ])

/-- **Transversality-sharpness witness on `ℝ × ℝ`**: for the complete constant `C^ω` vector field
`v (x, y) = (0, 1)` and the `C^ω` polynomial `g (x, y) = y ^ 3 - x`, transversality fails at
`(0, 0)` (`mvfderiv g (0, 0) (v (0, 0)) = 0`), and no function `τ : ℝ × ℝ → ℝ` differentiable at
`(0, 0)` (let alone `C^ω`) with `τ (0, 0) = 0` can solve `g (flowOf v (τ q) q) = g (flowOf v 0 0)`
near `(0, 0)`. -/
theorem not_exists_mdifferentiableAt_hittingTime_of_mvfderiv_eq_zero :
    let v : (q : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) q := fun _ ↦ (0, 1)
    let g : ℝ × ℝ → ℝ := fun q ↦ q.2 ^ 3 - q.1
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ)).tangent ω
      (fun q : ℝ × ℝ ↦ (⟨q, v q⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) ∧
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ω g ∧
    mvfderiv 𝓘(ℝ, ℝ × ℝ) g (0, 0) (v (0, 0)) = 0 ∧
    ¬ ∃ τ : ℝ × ℝ → ℝ, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) τ (0, 0) ∧ τ (0, 0) = 0 ∧
      ∀ᶠ q in 𝓝 (0, 0),
        g (flowOf (I := 𝓘(ℝ, ℝ × ℝ)) v (τ q) q) =
          g (flowOf (I := 𝓘(ℝ, ℝ × ℝ)) v 0 (0, 0)) := by
  intro v g
  have hvω : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ)).tangent ω
      (fun q : ℝ × ℝ ↦ (⟨q, v q⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have hgω : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ω g :=
    ((contDiff_snd.pow 3).sub contDiff_fst).contMDiff
  have hgv0 : mvfderiv 𝓘(ℝ, ℝ × ℝ) g (0, 0) (v (0, 0)) = 0 := by
    have hT : ((0 : ℝ), ((0, 0) : ℝ × ℝ)) ∈ flowDomain (I := 𝓘(ℝ, ℝ × ℝ)) v :=
      (isCompleteVectorField_const (0, 1)).mem_flowDomain 0 (0, 0)
    have hg₁_q : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) 1 g (flowOf (I := 𝓘(ℝ, ℝ × ℝ)) v 0 (0, 0)) :=
      hgω.contMDiffAt.of_le (by simp)
    have hd1 := hasDerivAt_comp_flowOf (hvω.of_le (by simp)) hT
      (hg₁_q.mdifferentiableAt one_ne_zero)
    rw [flowOf_zero v (0, 0)] at hd1
    have hfun : (fun t : ℝ ↦ g (flowOf (I := 𝓘(ℝ, ℝ × ℝ)) v t (0, 0))) = fun t ↦ t ^ 3 := by
      ext t; simp [v, g]
    rw [hfun] at hd1
    exact hd1.unique (by simpa using (hasDerivAt_id (0 : ℝ)).fun_pow 3)
  refine ⟨hvω, hgω, hgv0, ?_⟩
  rintro ⟨τ, hτ_diff, hτ0, hτ_eq⟩
  have hslice_diff : DifferentiableAt ℝ (fun x : ℝ ↦ τ (x, 0)) 0 :=
    DifferentiableAt.comp 0 (mdifferentiableAt_iff_differentiableAt.mp hτ_diff)
      (differentiableAt_id.prodMk (differentiableAt_const (0 : ℝ)))
  have hcube : (fun x : ℝ ↦ (τ (x, 0)) ^ 3) =ᶠ[𝓝 0] (fun x : ℝ ↦ x) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hτ_eq] with x hx
    simp only [v, g, flowOf_const, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one,
      add_zero, zero_add, sub_zero, pow_three, mul_zero] at hx
    simpa [pow_three] using sub_eq_zero.mp hx
  have hd_lhs : HasDerivAt (fun x : ℝ ↦ (τ (x, 0)) ^ 3) 0 0 := by
    simpa [hτ0] using hslice_diff.hasDerivAt.fun_pow 3
  have hd_rhs : HasDerivAt (fun x : ℝ ↦ (τ (x, 0)) ^ 3) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq hcube
  exact zero_ne_one (hd_lhs.unique hd_rhs)

end Witnesses

end TauCeti
