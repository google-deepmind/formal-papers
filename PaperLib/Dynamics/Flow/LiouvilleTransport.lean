/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Flow.RiemannianJacobian
public import TauCeti.Geometry.Manifold.Flow.Basic
public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Liouville and Reynolds Transport on Riemannian Manifolds

This module proves Liouville's differential equation for the intrinsic Riemannian differential
Jacobian of a $C^1$ flow and the Liouville / Reynolds transport theorem for integrals over subsets
transported by the maximal flow of a $C^1$ vector field on a boundaryless Riemannian manifold,
all proved unconditionally under standard Lean axioms.

## Main definitions

* `Dynamics.flowPartialDiffeomorph`: restriction of the time-$s$ flow map $\varphi_s$ to a $C^1$
  partial diffeomorphism on an open subset of its domain of existence.

## Main results

* `Dynamics.hasDerivAt_riemannianDiffJacobian_flowOf_zero`,
  `Dynamics.hasDerivAt_riemannianDiffJacobian_flowOf`,
  `Dynamics.continuousOn_riemannianDiffJacobian_flowOf`: Liouville's differential equation
  $\partial_s J_{\varphi_s}(x) = (\mathrm{div}\,v)(\varphi_s(x))\,J_{\varphi_s}(x)$ and joint
  continuity for the Riemannian Jacobian along a $C^1$ flow.
* `Dynamics.hasDerivAt_setIntegral_flowOf_of_mem_flowDomain`,
  `Dynamics.hasDerivAt_setIntegral_flowOf_of_nonneg`,
  `Dynamics.hasDerivAt_setIntegral_flowOf_of_pos`,
  `Dynamics.hasDerivWithinAt_setIntegral_flowOf`,
  `Dynamics.hasDerivAt_setIntegral_flowOf`,
  `Dynamics.setIntegral_flowOf_eq_of_lieDerivScalar_add_mul_divergence_eq_zero`: the Liouville /
  Reynolds transport theorem differentiating $\int_{\varphi_s(D)} h\,\mathrm{d}\mathrm{vol}$ with
  respect to time $s$, along with conservation corollaries for continuity-equation solutions.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics **218**,
  Springer, New York, 2013, Chapters 9 and 16.
* R. Abraham, J. E. Marsden, and T. Ratiu, *Manifolds, Tensor Analysis, and Applications*, 2nd ed.,
  Applied Mathematical Sciences **75**, Springer, New York, 1988, Chapter 7.
* Igor B. Furtat, *Convex Density Design for Regional Phase-Volume Contraction of Nonlinear
  Systems*, arXiv:2610.06066 (2026) (source licensed under CC BY 4.0).

## Tags

Liouville equation, Reynolds transport, Riemannian volume, manifold flow, divergence
-/

public section

open Bundle Filter MeasureTheory Set Topology
open scoped Bundle ContDiff ENNReal InnerProductSpace Manifold

namespace Dynamics

section LiouvilleTransport

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Restriction of the time-`s` flow map `TauCeti.flowOf v s` to a $C^1$ partial diffeomorphism on
an open set `U` where time `s` belongs to `TauCeti.flowDomain v`. -/
@[expose]
noncomputable def flowPartialDiffeomorph [I.Boundaryless] [IsManifold I 1 M] [T2Space M]
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (s : ℝ) (U : Set M) (hU : IsOpen U)
    (hdom : ∀ x ∈ U, (s, x) ∈ TauCeti.flowDomain v) :
    PartialDiffeomorph I I M M 1 where
  toPartialEquiv :=
    { toFun := TauCeti.flowOf v s
      invFun := TauCeti.flowOf v (-s)
      source := U
      target := {y : M | (-s, y) ∈ TauCeti.flowDomain v ∧ TauCeti.flowOf v (-s) y ∈ U}
      map_source' := fun x hx ↦
        ⟨TauCeti.neg_mem_flowDomain_flowOf hv (hdom x hx),
          by simpa only [TauCeti.flowOf_neg_flowOf hv (hdom x hx)] using hx⟩
      map_target' := fun _ hy ↦ hy.2
      left_inv' := fun x hx ↦ TauCeti.flowOf_neg_flowOf hv (hdom x hx)
      right_inv' := fun y hy ↦ by
        have h := TauCeti.flowOf_neg_flowOf hv hy.1
        rwa [neg_neg] at h }
  open_source := hU
  open_target := by
    have hΩ : IsOpen {y : M | (-s, y) ∈ TauCeti.flowDomain v} :=
      (TauCeti.isOpen_flowDomain hv).preimage (continuous_const.prodMk continuous_id)
    have hcont : ContinuousOn (TauCeti.flowOf v (-s)) {y : M | (-s, y) ∈ TauCeti.flowDomain v} :=
      ((TauCeti.contMDiffOn_flowOf le_rfl hv).comp
        (contMDiff_const.prodMk contMDiff_id).contMDiffOn (fun _ hy ↦ hy)).continuousOn
    exact hcont.isOpen_inter_preimage hΩ hU
  contMDiffOn_toFun :=
    (TauCeti.contMDiffOn_flowOf le_rfl hv).comp
      (contMDiff_const.prodMk contMDiff_id).contMDiffOn (fun x hx ↦ hdom x hx)
  contMDiffOn_invFun :=
    (TauCeti.contMDiffOn_flowOf le_rfl hv).comp
      (contMDiff_const.prodMk contMDiff_id).contMDiffOn (fun _ hy ↦ hy.1)

@[simp]
theorem flowPartialDiffeomorph_source [I.Boundaryless] [IsManifold I 1 M] [T2Space M]
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (s : ℝ) (U : Set M) (hU : IsOpen U)
    (hdom : ∀ x ∈ U, (s, x) ∈ TauCeti.flowDomain v) :
    (flowPartialDiffeomorph hv s U hU hdom).source = U :=
  rfl

@[simp]
theorem coe_flowPartialDiffeomorph [I.Boundaryless] [IsManifold I 1 M] [T2Space M]
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (s : ℝ) (U : Set M) (hU : IsOpen U)
    (hdom : ∀ x ∈ U, (s, x) ∈ TauCeti.flowDomain v) :
    ⇑(flowPartialDiffeomorph hv s U hU hdom) = TauCeti.flowOf v s :=
  rfl

@[simp]
theorem flowPartialDiffeomorph_symm_apply [I.Boundaryless] [IsManifold I 1 M] [T2Space M]
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (s : ℝ) (U : Set M) (hU : IsOpen U)
    (hdom : ∀ x ∈ U, (s, x) ∈ TauCeti.flowDomain v) (y : M) :
    (flowPartialDiffeomorph hv s U hU hdom).symm y = TauCeti.flowOf v (-s) y :=
  rfl

theorem flowPartialDiffeomorph_target [I.Boundaryless] [IsManifold I 1 M] [T2Space M]
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (s : ℝ) (U : Set M) (hU : IsOpen U)
    (hdom : ∀ x ∈ U, (s, x) ∈ TauCeti.flowDomain v) :
    (flowPartialDiffeomorph hv s U hU hdom).target = TauCeti.flowOf v s '' U :=
  (flowPartialDiffeomorph hv s U hU hdom).toPartialEquiv.image_source_eq_target.symm

omit [FiniteDimensional ℝ E] in
private lemma extChartPartialDiffeomorph_source_subset_chartAt [IsManifold I 1 M] (y : M) :
    (TauCeti.extChartPartialDiffeomorph I 1 y).source ⊆ (chartAt H y).source := by
  rw [TauCeti.extChartPartialDiffeomorph_source, extChartAt_source]
  exact inter_subset_left

omit [FiniteDimensional ℝ E] in
private lemma extChartPartialDiffeomorph_eventuallyEq [IsManifold I 1 M] (y z : M)
    (hz : z ∈ (TauCeti.extChartPartialDiffeomorph I 1 y).source) :
    ((TauCeti.extChartPartialDiffeomorph I 1 y : M → E)) =ᶠ[𝓝 z] extChartAt I y := by
  filter_upwards [(TauCeti.extChartPartialDiffeomorph I 1 y).open_source.mem_nhds hz] with _ _
  exact TauCeti.coe_extChartPartialDiffeomorph I 1 y ▸ rfl

omit [FiniteDimensional ℝ E] in
private theorem contDiffOn_coordVectorField [IsManifold I 2 M]
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) (y : M) :
    let Φ := TauCeti.extChartPartialDiffeomorph I 1 y
    ContDiffOn ℝ 1 (fun u : E ↦ mvfderiv I Φ (Φ.symm u) (v (Φ.symm u))) Φ.target := by
  intro Φ
  let e := trivializationAt E (TangentSpace I) y
  have heq : EqOn (fun u : E ↦ mvfderiv I Φ (Φ.symm u) (v (Φ.symm u)))
      (fun u ↦ (e ⟨Φ.symm u, v (Φ.symm u)⟩).2) Φ.target := by
    intro u hu
    dsimp only
    have hzS : Φ.symm u ∈ Φ.source := Φ.map_target hu
    have hze : Φ.symm u ∈ e.baseSet := by
      simpa only [e, TangentBundle.trivializationAt_baseSet] using
        extChartPartialDiffeomorph_source_subset_chartAt (I := I) y hzS
    rw [(extChartPartialDiffeomorph_eventuallyEq (I := I) y (Φ.symm u) hzS).mvfderiv_eq]
    change mfderiv I 𝓘(ℝ, E) (extChartAt I y) (Φ.symm u) (v (Φ.symm u)) = _
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt
        (by simpa only [e, TangentBundle.trivializationAt_baseSet] using hze)]
    change e.continuousLinearMapAt ℝ (Φ.symm u) (v (Φ.symm u)) =
      (e ⟨Φ.symm u, v (Φ.symm u)⟩).2
    exact e.continuousLinearMapAt_apply_of_mem (R := ℝ) hze (v (Φ.symm u))
  refine (contMDiffOn_iff_contDiffOn.mp ?_).congr heq
  have hsec : ContMDiffOn 𝓘(ℝ, E) I.tangent 1
      (fun u ↦ (⟨Φ.symm u, v (Φ.symm u)⟩ : TangentBundle I M)) Φ.target :=
    (hv.contMDiffOn (s := univ)).comp Φ.contMDiffOn_invFun (mapsTo_univ _ _)
  have hmap : MapsTo (fun u ↦ (⟨Φ.symm u, v (Φ.symm u)⟩ : TangentBundle I M))
      Φ.target (TotalSpace.proj ⁻¹' e.baseSet) := by
    intro u hu
    have hzS : Φ.symm u ∈ Φ.source := Φ.map_target hu
    simpa only [e, mem_preimage, TangentBundle.trivializationAt_baseSet] using
      extChartPartialDiffeomorph_source_subset_chartAt (I := I) y hzS
  exact (contMDiffOn_snd (s := univ)).comp
    ((e.contMDiffOn (n := 1)).comp hsec hmap) (mapsTo_univ _ _)

/-- **Variational equation at time zero in a chart**: if `Φ` is the restricted extended chart at
`y`, `w₀ = Φ y`, and `vE(u) = dΦ_{Φ⁻¹ u}(v(Φ⁻¹ u))` is the coordinate vector field, then the
spatial Fréchet derivative `τ ↦ D_w(Φ ∘ flowOf v τ ∘ Φ⁻¹)(w₀)` has time derivative `DvE(w₀)` at
`τ = 0`. -/
private theorem hasDerivAt_fderiv_flowOf_chart_zero [I.Boundaryless] [IsManifold I 2 M] [T2Space M]
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) (y : M) :
    let Φ := TauCeti.extChartPartialDiffeomorph I 1 y
    HasDerivAt
      (fun τ : ℝ ↦ fderiv ℝ (fun w : E ↦ Φ (TauCeti.flowOf v τ (Φ.symm w))) (Φ y))
      (fderiv ℝ (fun u : E ↦ mvfderiv I Φ (Φ.symm u) (v (Φ.symm u))) (Φ y)) 0 := by
  intro Φ
  have : IsManifold I (↑(1 : ℕ∞)) M := inferInstanceAs (IsManifold I 1 M)
  let w₀ : E := Φ y
  have hyΦ : y ∈ Φ.source :=
    (TauCeti.mem_extChartPartialDiffeomorph_source I 1 y).mpr
      (BoundarylessManifold.isInteriorPoint (I := I) (x := y))
  have hw₀T : w₀ ∈ Φ.target := Φ.map_source hyΦ
  have hw₀_inv : Φ.symm w₀ = y := Φ.left_inv hyΦ
  obtain ⟨φE, hφE_def⟩ :
      ∃ φE : ℝ → E → E, φE = fun τ w ↦ Φ (TauCeti.flowOf v τ (Φ.symm w)) := ⟨_, rfl⟩
  obtain ⟨vE, hvE_def⟩ :
      ∃ vE : E → E, vE = fun u ↦ mvfderiv I Φ (Φ.symm u) (v (Φ.symm u)) := ⟨_, rfl⟩
  have hvE_contDiff : ContDiffOn ℝ 1 vE Φ.target := by
    rw [hvE_def]
    exact contDiffOn_coordVectorField hv y
  let U_box : Set (ℝ × E) :=
    {p : ℝ × E | p.2 ∈ Φ.target ∧ (p.1, Φ.symm p.2) ∈ TauCeti.flowDomain v ∧
      TauCeti.flowOf v p.1 (Φ.symm p.2) ∈ Φ.source}
  have hU_open : IsOpen U_box := by
    have h1 : IsOpen {p : ℝ × E | p.2 ∈ Φ.target} := Φ.open_target.preimage continuous_snd
    have hcont_symm : ContinuousOn (fun p : ℝ × E ↦ (p.1, Φ.symm p.2))
        {p : ℝ × E | p.2 ∈ Φ.target} :=
      continuousOn_fst.prodMk (Φ.contMDiffOn_invFun.continuousOn.comp continuousOn_snd
        (fun (_ : ℝ × E) (hp : _ ∈ {p : ℝ × E | p.2 ∈ Φ.target}) ↦ hp))
    let D_dom : Set (ℝ × E) :=
      {p : ℝ × E | p.2 ∈ Φ.target ∧ (p.1, Φ.symm p.2) ∈ TauCeti.flowDomain v}
    have h2 : IsOpen D_dom :=
      hcont_symm.isOpen_inter_preimage h1 (TauCeti.isOpen_flowDomain hv)
    have hcont_symm' : ContinuousOn (fun p : ℝ × E ↦ (p.1, Φ.symm p.2)) D_dom :=
      hcont_symm.mono fun _ hp ↦ hp.1
    have hcont_flow : ContinuousOn (fun p : ℝ × E ↦ TauCeti.flowOf v p.1 (Φ.symm p.2)) D_dom :=
      ((TauCeti.contMDiffOn_flowOf le_rfl hv).continuousOn).comp hcont_symm'
        (fun _ hp ↦ hp.2)
    have h3 := hcont_flow.isOpen_inter_preimage h2 Φ.open_source
    convert h3 using 1
    ext p
    simp [U_box, D_dom, TauCeti.mem_flowDomain, and_assoc]
  have h0_mem : ((0 : ℝ), w₀) ∈ U_box := by
    refine ⟨hw₀T, ?_, ?_⟩
    · rw [hw₀_inv]
      exact TauCeti.mem_flowDomain_zero (hv y)
    · rw [hw₀_inv, TauCeti.flowOf_zero]
      exact hyΦ
  rw [Metric.isOpen_iff] at hU_open
  obtain ⟨R, hR_pos, hR_ball⟩ := hU_open (0, w₀) h0_mem
  let r : ℝ := R / 2
  have hr_pos : 0 < r := half_pos hR_pos
  have h0r : (0 : ℝ) ∈ Metric.ball (0 : ℝ) r := Metric.mem_ball_self hr_pos
  have hw₀r : w₀ ∈ Metric.ball w₀ r := Metric.mem_ball_self hr_pos
  have hbox_sub : Metric.ball (0 : ℝ) r ×ˢ Metric.ball w₀ r ⊆ U_box := by
    rintro ⟨τ, w⟩ ⟨hτ, hw⟩
    apply hR_ball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨lt_trans hτ (half_lt_self hR_pos), lt_trans hw (half_lt_self hR_pos)⟩
  have hφE_contDiff : ContDiffOn ℝ 1 (Function.uncurry φE)
      (Metric.ball (0 : ℝ) r ×ˢ Metric.ball w₀ r) := by
    rw [hφE_def, ← contMDiffOn_iff_contDiffOn]
    have h_inner_prod : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) I 1
        (fun p : ℝ × E ↦ TauCeti.flowOf v p.1 (Φ.symm p.2))
        (Metric.ball (0 : ℝ) r ×ˢ Metric.ball w₀ r) :=
      (TauCeti.contMDiffOn_flowOf le_rfl hv).comp
        (contMDiffOn_fst.prodMk (Φ.contMDiffOn_invFun.comp contMDiffOn_snd
          (fun p hp ↦ (hbox_sub hp).1)))
        (fun p hp ↦ (hbox_sub hp).2.1)
    have h_inner : ContMDiffOn 𝓘(ℝ, ℝ × E) I 1
        (fun p : ℝ × E ↦ TauCeti.flowOf v p.1 (Φ.symm p.2))
        (Metric.ball (0 : ℝ) r ×ˢ Metric.ball w₀ r) :=
      h_inner_prod.comp
        (((ContinuousLinearMap.fst ℝ ℝ E).contMDiff.prodMk
          (ContinuousLinearMap.snd ℝ ℝ E).contMDiff).contMDiffOn)
        (mapsTo_id _)
    exact Φ.contMDiffOn_toFun.comp h_inner (fun p hp ↦ (hbox_sub hp).2.2)
  have hφE_diff_w : ∀ u ∈ Metric.ball (0 : ℝ) r, ∀ w ∈ Metric.ball w₀ r,
      DifferentiableAt ℝ (φE u) w := by
    intro u hu w hw
    have hmem : (u, w) ∈ Metric.ball (0 : ℝ) r ×ˢ Metric.ball w₀ r := ⟨hu, hw⟩
    have hd := ((hφE_contDiff.contDiffAt
      ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hmem)).differentiableAt
      one_ne_zero)
    exact hd.comp w ((differentiableAt_const u).prodMk differentiableAt_id)
  have hvE_diff_at : ∀ u ∈ Metric.ball (0 : ℝ) r, ∀ w ∈ Metric.ball w₀ r,
      DifferentiableAt ℝ vE (φE u w) := by
    intro u hu w hw
    have hp : (u, w) ∈ U_box := hbox_sub ⟨hu, hw⟩
    have hmemT : φE u w ∈ Φ.target := by
      rw [hφE_def]
      exact Φ.map_source hp.2.2
    exact (hvE_contDiff.contDiffAt (Φ.open_target.mem_nhds hmemT)).differentiableAt one_ne_zero
  have hφE_zero : ∀ w ∈ Metric.ball w₀ r, φE 0 w = w := by
    intro w hw
    have hmem : ((0 : ℝ), w) ∈ Metric.ball (0 : ℝ) r ×ˢ Metric.ball w₀ r := ⟨h0r, hw⟩
    have hwT : w ∈ Φ.target := (hbox_sub hmem).1
    rw [hφE_def]
    simp only [TauCeti.flowOf_zero]
    change Φ (Φ.toPartialEquiv.symm w) = w
    exact Φ.right_inv hwT
  have hφE_deriv : ∀ τ ∈ Metric.ball (0 : ℝ) r, ∀ w ∈ Metric.ball w₀ r,
      HasDerivAt (fun u ↦ φE u w) (vE (φE τ w)) τ := by
    intro τ hτ w hw
    have hp : (τ, w) ∈ U_box := hbox_sub ⟨hτ, hw⟩
    have hΦmd : MDifferentiableAt I 𝓘(ℝ, E) Φ (TauCeti.flowOf v τ (Φ.symm w)) :=
      (Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hp.2.2)).mdifferentiableAt
        one_ne_zero
    have hd := TauCeti.hasDerivAt_comp_flowOf hv hp.2.1 hΦmd
    have hinv : Φ.symm (Φ (TauCeti.flowOf v τ (Φ.symm w))) = TauCeti.flowOf v τ (Φ.symm w) := by
      change Φ.toPartialEquiv.symm (Φ (TauCeti.flowOf v τ (Φ.symm w))) = _
      exact Φ.left_inv hp.2.2
    rw [hφE_def, hvE_def]
    dsimp only
    rw [hinv]
    exact hd
  let G : ℝ → E → (E →L[ℝ] E) := fun u w ↦ (fderiv ℝ vE (φE u w)).comp (fderiv ℝ (φE u) w)
  have hG_cont : ContinuousOn (Function.uncurry G) (Metric.ball (0 : ℝ) r ×ˢ Metric.ball w₀ r) := by
    have hvE_fderiv_cont : ContinuousOn (fderiv ℝ vE) Φ.target :=
      hvE_contDiff.continuousOn_fderiv_of_isOpen Φ.open_target le_rfl
    have h1 : ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ vE (φE p.1 p.2))
        (Metric.ball (0 : ℝ) r ×ˢ Metric.ball w₀ r) :=
      hvE_fderiv_cont.comp hφE_contDiff.continuousOn (fun p hp ↦ by
        rw [hφE_def]
        exact Φ.map_source (hbox_sub hp).2.2)
    have h2 : ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (φE p.1) p.2)
        (Metric.ball (0 : ℝ) r ×ˢ Metric.ball w₀ r) := by
      have htot := hφE_contDiff.continuousOn_fderiv_of_isOpen
        (Metric.isOpen_ball.prod Metric.isOpen_ball) le_rfl
      have h_eq : EqOn (fun p : ℝ × E ↦ fderiv ℝ (φE p.1) p.2)
          (fun p : ℝ × E ↦ (fderiv ℝ (Function.uncurry φE) p).comp
            (ContinuousLinearMap.inr ℝ ℝ E))
          (Metric.ball (0 : ℝ) r ×ˢ Metric.ball w₀ r) := by
        intro p hp
        have hd := ((hφE_contDiff.contDiffAt
          ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hp)).differentiableAt
          one_ne_zero).hasFDerivAt
        have hcomp := hd.comp (x := p.2)
          ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id p.2))
        exact hcomp.fderiv
      exact (((ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip
        (ContinuousLinearMap.inr ℝ ℝ E)).continuous.comp_continuousOn htot).congr
        fun p hp ↦ h_eq hp
    exact h1.clm_comp h2
  have hvφ_cont : ContinuousOn (fun p : ℝ × E ↦ vE (φE p.1 p.2))
      (Metric.ball (0 : ℝ) r ×ˢ Metric.ball w₀ r) :=
    hvE_contDiff.continuousOn.comp hφE_contDiff.continuousOn
      (fun p hp ↦ by
        rw [hφE_def]
        exact Φ.map_source (hbox_sub hp).2.2)
  have hfderiv_int : ∀ τ ∈ Metric.ball (0 : ℝ) r,
      fderiv ℝ (φE τ) w₀ = ContinuousLinearMap.id ℝ E + ∫ u in (0 : ℝ)..τ, G u w₀ := by
    intro τ hτ
    have hu_sub : Set.uIcc (0 : ℝ) τ ⊆ Metric.ball (0 : ℝ) r :=
      (convex_ball (0 : ℝ) r).ordConnected.uIcc_subset h0r hτ
    have hftc : ∀ w ∈ Metric.ball w₀ r,
        φE τ w = w + ∫ u in (0 : ℝ)..τ, vE (φE u w) := by
      intro w hw
      have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu ↦ hφE_deriv u (hu_sub hu) w hw)
        (hvφ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun u hu ↦ ⟨hu_sub hu, hw⟩)).intervalIntegrable
      rw [hφE_zero w hw] at hint_eq
      exact add_comm _ w ▸ eq_add_of_sub_eq hint_eq.symm
    have hparam : HasFDerivAt (fun w ↦ ∫ u in (0 : ℝ)..τ, vE (φE u w))
        (∫ u in (0 : ℝ)..τ, G u w₀) w₀ := by
      let F₀ : E → ℝ → E := fun w u ↦ vE (φE u w)
      let F' : E → ℝ → (E →L[ℝ] E) := fun w u ↦ fderiv ℝ (fun w' ↦ vE (φE u w')) w
      have h_set (s : Set ℝ) (hs_meas : MeasurableSet s) (hs_sub : s ⊆ Set.uIcc (0 : ℝ) τ) :
          HasFDerivAt (fun w ↦ ∫ u in s, vE (φE u w)) (∫ u in s, G u w₀) w₀ := by
        have hs_fin : volume s ≠ ⊤ :=
          ((measure_mono hs_sub).trans_lt isCompact_uIcc.measure_lt_top).ne
        have hF₁ : ContinuousOn (Function.uncurry F₀)
            (Metric.ball w₀ r ×ˢ Set.uIcc (0 : ℝ) τ) :=
          hvφ_cont.comp continuous_swap.continuousOn (fun p hp ↦ ⟨hu_sub hp.2, hp.1⟩)
        have hF₂ : ∀ u ∈ Set.uIcc (0 : ℝ) τ,
            DifferentiableOn ℝ (fun w ↦ vE (φE u w)) (Metric.ball w₀ r) :=
          fun u hu w hw ↦ ((hvE_diff_at u (hu_sub hu) w hw).comp w
            (hφE_diff_w u (hu_sub hu) w hw)).differentiableWithinAt
        have hF₃ : ContinuousOn (Function.uncurry F')
            (Metric.ball w₀ r ×ˢ Set.uIcc (0 : ℝ) τ) := by
          have heqG : EqOn (Function.uncurry F') (Function.uncurry G ∘ Prod.swap)
              (Metric.ball w₀ r ×ˢ Set.uIcc (0 : ℝ) τ) :=
            fun p hp ↦ ((hvE_diff_at p.2 (hu_sub hp.2) p.1 hp.1).hasFDerivAt.comp p.1
              (hφE_diff_w p.2 (hu_sub hp.2) p.1 hp.1).hasFDerivAt).fderiv
          have hG_swap : ContinuousOn (Function.uncurry G ∘ Prod.swap)
              (Metric.ball w₀ r ×ˢ Set.uIcc (0 : ℝ) τ) :=
            hG_cont.comp continuous_swap.continuousOn (fun p hp ↦ ⟨hu_sub hp.2, hp.1⟩)
          exact hG_swap.congr fun p hp ↦ heqG hp
        have hraw := hasFDerivAt_integral_of_continuousOn_fderiv
          (Metric.isOpen_ball.mem_nhds hw₀r)
          isCompact_uIcc hs_meas hs_fin hs_sub hF₁ hF₂ hF₃
        refine hraw.congr_fderiv ?_
        refine setIntegral_congr_fun hs_meas fun u hu ↦ ?_
        exact ((hvE_diff_at u (hu_sub (hs_sub hu)) w₀ hw₀r).hasFDerivAt.comp
          w₀ (hφE_diff_w u (hu_sub (hs_sub hu)) w₀ hw₀r).hasFDerivAt).fderiv
      have h1 := h_set (Set.Ioc 0 τ) measurableSet_Ioc
        (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_uIcc)
      have h2 := h_set (Set.Ioc τ 0) measurableSet_Ioc
        (Set.Ioc_subset_Icc_self.trans (Set.uIcc_comm τ 0 ▸ Set.Icc_subset_uIcc))
      exact h1.sub h2
    have hsum : HasFDerivAt (fun w ↦ w + ∫ u in (0 : ℝ)..τ, vE (φE u w))
        (ContinuousLinearMap.id ℝ E + ∫ u in (0 : ℝ)..τ, G u w₀) w₀ :=
      (hasFDerivAt_id w₀).add hparam
    have hev : φE τ =ᶠ[𝓝 w₀] fun w ↦ w + ∫ u in (0 : ℝ)..τ, vE (φE u w) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw₀r] with w hw
      exact hftc w hw
    exact (hsum.congr_of_eventuallyEq hev).fderiv
  have hG0_cont : ContinuousOn (fun u : ℝ ↦ G u w₀) (Metric.ball (0 : ℝ) r) :=
    hG_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun u hu ↦ ⟨hu, hw₀r⟩)
  have hint_deriv : HasDerivAt (fun τ : ℝ ↦ ∫ u in (0 : ℝ)..τ, G u w₀) (G 0 w₀) 0 := by
    have hG0_at : ContinuousAt (fun u : ℝ ↦ G u w₀) 0 :=
      hG0_cont.continuousAt (Metric.isOpen_ball.mem_nhds h0r)
    refine intervalIntegral.integral_hasDerivAt_right ?_
      (hG0_cont.stronglyMeasurableAtFilter Metric.isOpen_ball 0 h0r) hG0_at
    exact (hG0_cont.mono (by simp [hr_pos])).intervalIntegrable
  have hG0_val : G 0 w₀ = fderiv ℝ vE w₀ := by
    have h0_fderiv : fderiv ℝ (φE 0) w₀ = ContinuousLinearMap.id ℝ E := by
      have hev : φE 0 =ᶠ[𝓝 w₀] id := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hw₀r] with w hw
        exact hφE_zero w hw
      rw [hev.fderiv_eq, fderiv_id]
    simp only [G, hφE_zero w₀ hw₀r, h0_fderiv, ContinuousLinearMap.comp_id]
  rw [hG0_val] at hint_deriv
  have hev_L : (fun τ : ℝ ↦ fderiv ℝ (φE τ) w₀) =ᶠ[𝓝 (0 : ℝ)]
      fun τ : ℝ ↦ ContinuousLinearMap.id ℝ E + ∫ u in (0 : ℝ)..τ, G u w₀ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds h0r] with τ hτ
    exact hfderiv_int τ hτ
  have hres := ((hint_deriv.const_add (ContinuousLinearMap.id ℝ E)).congr_of_eventuallyEq hev_L)
  rw [hφE_def, hvE_def] at hres
  exact hres

open scoped Matrix.Norms.Operator in
/-- **Liouville's Jacobian derivative at time zero**: for a $C^1$ vector field `v` on a
boundaryless $C^2$ Riemannian manifold with $C^1$ metric, the time derivative at `τ = 0` of the
Riemannian Jacobian `riemannianDiffJacobian I (TauCeti.flowOf v τ) y` equals the Riemannian
divergence `TauCeti.Manifold.divergence I v y`. -/
theorem hasDerivAt_riemannianDiffJacobian_flowOf_zero
    [I.Boundaryless] [IsManifold I 2 M] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) (y : M) :
    HasDerivAt (fun τ : ℝ ↦ riemannianDiffJacobian I (TauCeti.flowOf v τ) y)
      (TauCeti.Manifold.divergence I v y) 0 := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  let Φ : PartialDiffeomorph I 𝓘(ℝ, E) M E 1 := TauCeti.extChartPartialDiffeomorph I 1 y
  let w₀ : E := Φ y
  let b := Module.finBasis ℝ E
  have hyΦ : y ∈ Φ.source :=
    (TauCeti.mem_extChartPartialDiffeomorph_source I 1 y).mpr
      (BoundarylessManifold.isInteriorPoint (I := I) (x := y))
  have hw₀T : w₀ ∈ Φ.target := Φ.map_source hyΦ
  have hw₀_inv : Φ.symm w₀ = y := Φ.left_inv hyΦ
  let L : ℝ → (E →L[ℝ] E) := fun τ ↦ fderiv ℝ (fun w : E ↦ Φ (TauCeti.flowOf v τ (Φ.symm w))) w₀
  let vE : E → E := fun u ↦ mvfderiv I Φ (Φ.symm u) (v (Φ.symm u))
  have hL_deriv : HasDerivAt L (fderiv ℝ vE w₀) 0 :=
    hasDerivAt_fderiv_flowOf_chart_zero hv y
  have hL0 : L 0 = ContinuousLinearMap.id ℝ E := by
    have hev : (fun w : E ↦ Φ (TauCeti.flowOf v 0 (Φ.symm w))) =ᶠ[𝓝 w₀] id := by
      filter_upwards [Φ.open_target.mem_nhds hw₀T] with w hw
      simp only [TauCeti.flowOf_zero, id_eq]
      change Φ (Φ.toPartialEquiv.symm w) = w
      exact Φ.right_inv hw
    simp only [L, hev.fderiv_eq, fderiv_id]
  obtain ⟨toMat, htoMat_def⟩ :
      ∃ toMat : (E →L[ℝ] E) →L[ℝ] Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ,
        toMat =
          { (LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ) with
            cont := ((LinearMap.toMatrix b b).toLinearMap.comp
              (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional } := ⟨_, rfl⟩
  -- Step 1: Differentiate the coordinate flow Jacobian determinant at `τ = 0` via Jacobi's formula.
  have hdet_deriv : HasDerivAt (fun τ : ℝ ↦ LinearMap.det (L τ : E →ₗ[ℝ] E))
      (LinearMap.trace ℝ E (fderiv ℝ vE w₀).toLinearMap) 0 := by
    have hmat_deriv : HasDerivAt (toMat ∘ L) (toMat (fderiv ℝ vE w₀)) 0 :=
      toMat.hasFDerivAt.comp_hasDerivAt 0 hL_deriv
    have hcomp := (Matrix.hasFDerivAt_det_one
      (n := Fin (Module.finrank ℝ E)) (𝕜 := ℝ)).comp_hasDerivAt_of_eq (0 : ℝ)
      hmat_deriv (by
        simp only [Function.comp_apply, hL0, htoMat_def, ContinuousLinearMap.coe_mk',
          LinearMap.coe_comp, ContinuousLinearMap.coeLM_apply, ContinuousLinearMap.coe_id]
        exact (LinearMap.toMatrix_id b).symm)
    have hfun : (Matrix.det ∘ (toMat ∘ L)) =
        fun τ : ℝ ↦ LinearMap.det (L τ : E →ₗ[ℝ] E) := by
      funext τ
      simp only [Function.comp_apply, htoMat_def]
      exact (congrArg Matrix.det rfl).trans (LinearMap.det_toMatrix b (L τ).toLinearMap)
    rw [hfun] at hcomp
    refine hcomp.congr_deriv ?_
    change Matrix.traceLinearMap (Fin (Module.finrank ℝ E)) ℝ ℝ (toMat (fderiv ℝ vE w₀)) = _
    rw [Matrix.traceLinearMap_apply, htoMat_def]
    exact (LinearMap.trace_eq_matrix_trace ℝ b _).symm
  have hdet0 : LinearMap.det (L 0 : E →ₗ[ℝ] E) = 1 := by
    rw [hL0, ContinuousLinearMap.coe_id, LinearMap.det_id]
  have hdet_pos : ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < LinearMap.det (L τ : E →ₗ[ℝ] E) :=
    (hdet_deriv.continuousAt.eventually (lt_mem_nhds (by linarith [hdet0])))
  -- Step 2: Differentiate the chart volume density along the orbit and equate `J_{φ_τ}(y) * ρ(y)`
  -- to `det L(τ) * ρ(φ_τ(y))` near τ = 0.
  let ρ : M → ℝ := TauCeti.chartVolumeDensity (I := I) y
  have hy_base : y ∈ (trivializationAt E (TangentSpace I) y).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) y
  have hy_chart_src : y ∈ (chartAt H y).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy_base
  have hρ_pos : 0 < ρ y := TauCeti.chartVolumeDensity_pos (I := I) y hy_base
  have hρ_mdiff : MDifferentiableAt I 𝓘(ℝ) ρ y :=
    ((TauCeti.contMDiffOn_chartVolumeDensity (I := I) (n := 1) y).contMDiffAt
      ((trivializationAt E (TangentSpace I) y).open_baseSet.mem_nhds hy_base)).mdifferentiableAt
      one_ne_zero
  have hρ_mdiff0 : MDifferentiableAt I 𝓘(ℝ) ρ (TauCeti.flowOf v 0 y) := by
    simpa only [TauCeti.flowOf_zero] using hρ_mdiff
  have hρ_deriv : HasDerivAt (fun τ : ℝ ↦ ρ (TauCeti.flowOf v τ y))
      (mvfderiv I ρ y (v y)) 0 := by
    have hd := TauCeti.hasDerivAt_comp_flowOf hv (TauCeti.mem_flowDomain_zero (hv y)) hρ_mdiff0
    have h0 : TauCeti.flowOf v 0 y = y := TauCeti.flowOf_zero v y
    revert hd
    generalize TauCeti.flowOf v 0 y = y₀ at h0 ⊢
    subst h0
    intro hd
    exact hd
  have hflow_near : ∀ᶠ τ in 𝓝 (0 : ℝ),
      (τ, y) ∈ TauCeti.flowDomain v ∧ TauCeti.flowOf v τ y ∈ Φ.source := by
    have h1 : ∀ᶠ τ in 𝓝 (0 : ℝ), (τ, y) ∈ TauCeti.flowDomain v :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        ((TauCeti.isOpen_flowDomain hv).mem_nhds (TauCeti.mem_flowDomain_zero (hv y)))
    have h2 : ∀ᶠ τ in 𝓝 (0 : ℝ), TauCeti.flowOf v τ y ∈ Φ.source :=
      ((TauCeti.mdifferentiableAt_flowOf hv
        (TauCeti.mem_flowDomain_zero (hv y))).continuousAt).preimage_mem_nhds
        (by simpa only [TauCeti.flowOf_zero] using Φ.open_source.mem_nhds hyΦ)
    exact h1.and h2
  have hJ_eq : (fun τ : ℝ ↦ riemannianDiffJacobian I (TauCeti.flowOf v τ) y * ρ y) =ᶠ[𝓝 (0 : ℝ)]
      fun τ : ℝ ↦ LinearMap.det (L τ : E →ₗ[ℝ] E) * ρ (TauCeti.flowOf v τ y) := by
    filter_upwards [hdet_pos, hflow_near] with τ hdetτ ⟨hdomτ, hsrcτ⟩
    have : IsManifold I (↑(1 : ℕ∞)) M := inferInstanceAs (IsManifold I 1 M)
    have hΦsymm_md : MDifferentiableAt 𝓘(ℝ, E) I Φ.symm w₀ :=
      (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hw₀T)).mdifferentiableAt one_ne_zero
    have hflow_md : MDifferentiableAt I I (TauCeti.flowOf v τ) y :=
      (TauCeti.contMDiffAt_flowOf_comp le_rfl hv contMDiffAt_const contMDiffAt_id
        hdomτ).mdifferentiableAt one_ne_zero
    have h_chart_src : TauCeti.flowOf v τ y ∈ (chartAt H y).source :=
      extChartPartialDiffeomorph_source_subset_chartAt (I := I) y hsrcτ
    have h1 := riemannianJacobian_comp_partialDiffeomorph_symm b Φ hw₀T
      (by rwa [hw₀_inv])
    have h2 := TauCeti.riemannianJacobian_finBasis_eq_abs_det_mul_chartVolumeDensity (I := I)
      (f := TauCeti.flowOf v τ ∘ Φ.symm) (x := w₀) (α := y)
      (by simpa only [Function.comp_apply, hw₀_inv] using h_chart_src)
    have h3 := TauCeti.riemannianJacobian_finBasis_eq_abs_det_mul_chartVolumeDensity (I := I)
      (f := Φ.symm) (x := w₀) (α := y) (by simpa only [hw₀_inv] using hy_chart_src)
    have hL_eq : (mfderiv I 𝓘(ℝ, E) (extChartAt I y) ((TauCeti.flowOf v τ ∘ Φ.symm) w₀) ∘L
        mfderiv 𝓘(ℝ, E) I (TauCeti.flowOf v τ ∘ Φ.symm) w₀ : E →L[ℝ] E) = L τ := by
      have hflow_md_w₀ : MDifferentiableAt I I (TauCeti.flowOf v τ) (Φ.symm w₀) := by
        rwa [hw₀_inv]
      have hg_md : MDifferentiableAt 𝓘(ℝ, E) I (TauCeti.flowOf v τ ∘ Φ.symm) w₀ :=
        hflow_md_w₀.comp w₀ hΦsymm_md
      have hext_md : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I y)
          ((TauCeti.flowOf v τ ∘ Φ.symm) w₀) := by
        change MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I y) (TauCeti.flowOf v τ (Φ.symm w₀))
        rw [hw₀_inv]
        exact mdifferentiableAt_extChartAt h_chart_src
      have hcomp_ext := mfderiv_comp w₀ hext_md hg_md
      have hev_comp : ((extChartAt I y : M → E) ∘ (TauCeti.flowOf v τ ∘ Φ.symm)) =ᶠ[𝓝 w₀]
          fun w ↦ Φ (TauCeti.flowOf v τ (Φ.symm w)) := by
        have hcont_g : ContinuousAt (TauCeti.flowOf v τ ∘ Φ.symm) w₀ := hg_md.continuousAt
        have hpre : ∀ᶠ w in 𝓝 w₀, (TauCeti.flowOf v τ ∘ Φ.symm) w ∈ Φ.source :=
          hcont_g.preimage_mem_nhds
            (by simpa only [Function.comp_apply, hw₀_inv] using Φ.open_source.mem_nhds hsrcτ)
        filter_upwards [hpre] with w _
        exact TauCeti.coe_extChartPartialDiffeomorph I 1 y ▸ rfl
      refine hcomp_ext.symm.trans ?_
      rw [mfderiv_eq_fderiv, hev_comp.fderiv_eq]
      rfl
    have hL0_eq : (mfderiv I 𝓘(ℝ, E) (extChartAt I y) (Φ.symm w₀) ∘L
        mfderiv 𝓘(ℝ, E) I Φ.symm w₀ : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
      have hext_md : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I y) (Φ.symm w₀) := by
        rw [hw₀_inv]
        exact mdifferentiableAt_extChartAt hy_chart_src
      have hcomp_ext := mfderiv_comp w₀ hext_md hΦsymm_md
      have hev_comp : ((extChartAt I y : M → E) ∘ Φ.symm) =ᶠ[𝓝 w₀] id := by
        filter_upwards [Φ.open_target.mem_nhds hw₀T] with w hw
        have h1 : (extChartAt I y : M → E) (Φ.symm w) = Φ (Φ.symm w) :=
          TauCeti.coe_extChartPartialDiffeomorph I 1 y ▸ rfl
        have h2 : Φ (Φ.symm w) = w := Φ.right_inv hw
        exact h1.trans h2
      refine hcomp_ext.symm.trans ?_
      rw [mfderiv_eq_fderiv, hev_comp.fderiv_eq, fderiv_id]
      rfl
    rw [hL_eq, abs_of_pos hdetτ] at h2
    rw [hL0_eq] at h3
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id,
      abs_one, one_mul] at h3
    rw [h2, h3] at h1
    simp only [Function.comp_apply, hw₀_inv] at h1
    exact h1.symm
  -- Step 3: Differentiate the product and match `tr(DvE(w₀)) * ρ(y) + dρ_y(v(y))` with
  -- `divergence I v y * ρ(y)`.
  have hprod_deriv : HasDerivAt
      (fun τ : ℝ ↦ LinearMap.det (L τ : E →ₗ[ℝ] E) * ρ (TauCeti.flowOf v τ y))
      (LinearMap.trace ℝ E (fderiv ℝ vE w₀).toLinearMap * ρ y + 1 * mvfderiv I ρ y (v y)) 0 := by
    have hm := hdet_deriv.mul hρ_deriv
    refine hm.congr_deriv ?_
    simp [hdet0]
  have hdiv_id :
      LinearMap.trace ℝ E (fderiv ℝ vE w₀).toLinearMap * ρ y + 1 * mvfderiv I ρ y (v y) =
        TauCeti.Manifold.divergence I v y * ρ y := by
    let e := trivializationAt E (TangentSpace I) y
    have hv_md : MDifferentiableAt I I.tangent (fun z ↦ (⟨z, v z⟩ : TangentBundle I M)) y :=
      hv.contMDiffAt.mdifferentiableAt one_ne_zero
    have hchart_div := TauCeti.chartVolumeDensity_mul_divergence (I := I) y hy_base hv_md
    have htr : LinearMap.trace ℝ E (fderiv ℝ vE w₀).toLinearMap =
        ∑ k, mvfderiv I (fun z ↦ e.localFrameCoeff I b k z (v z)) y
          (Riemannian.Tensor.chartLocalFrame (I := I) y k y) := by
      rw [LinearMap.trace_eq_matrix_trace ℝ b]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hframe_eq : Riemannian.Tensor.chartLocalFrame (I := I) y k y = b k := by
        dsimp only [b]
        rw [Riemannian.Tensor.chartLocalFrame_def]
        exact TauCeti.Manifold.localFrame_trivializationAt_self (Module.finBasis ℝ E) y k
      have hcoeff_eq : (fun z ↦ e.localFrameCoeff I b k z (v z)) =ᶠ[𝓝 y]
          fun z ↦ (b.coord k) (vE (Φ z)) := by
        filter_upwards [Φ.open_source.mem_nhds hyΦ] with z hz
        have hze : z ∈ e.baseSet := by
          simpa only [e, TangentBundle.trivializationAt_baseSet] using
            extChartPartialDiffeomorph_source_subset_chartAt (I := I) y hz
        have hz_inv : Φ.symm (Φ z) = z := Φ.left_inv hz
        have hev_ext : (Φ : M → E) =ᶠ[𝓝 z] extChartAt I y :=
          extChartPartialDiffeomorph_eventuallyEq (I := I) y z hz
        have hΦ_eq_ext : mfderiv I 𝓘(ℝ, E) Φ z (v z) =
            e.continuousLinearMapAt ℝ z (v z) := by
          have hext_at : HasMFDerivAt I 𝓘(ℝ, E) (extChartAt I y) z
              (mfderiv I 𝓘(ℝ, E) (extChartAt I y) z) :=
            (mdifferentiableAt_extChartAt
              (by simpa only [e, TangentBundle.trivializationAt_baseSet] using hze)).hasMFDerivAt
          have hΦ_at : HasMFDerivAt I 𝓘(ℝ, E) Φ z
              (mfderiv I 𝓘(ℝ, E) (extChartAt I y) z) :=
            hext_at.congr_of_eventuallyEq hev_ext
          have h1 : (Φ : M → E) z = (extChartAt I y : M → E) z :=
            TauCeti.coe_extChartPartialDiffeomorph I 1 y ▸ rfl
          have h2 : mfderiv I 𝓘(ℝ, E) Φ z = mfderiv I 𝓘(ℝ, E) (extChartAt I y) z :=
            hΦ_at.mfderiv
          have h3 : NormedSpace.fromTangentSpace (Φ z) (mfderiv I 𝓘(ℝ, E) Φ z (v z)) =
              NormedSpace.fromTangentSpace ((extChartAt I y : M → E) z)
                (mfderiv I 𝓘(ℝ, E) (extChartAt I y) z (v z)) := by
            revert h2
            generalize Φ z = p₁ at h1 ⊢
            subst h1
            intro h2
            rw [h2]
          exact h3.trans (by
            simp only [NormedSpace.fromTangentSpace_apply]
            rw [← TangentBundle.continuousLinearMapAt_trivializationAt
              (by simpa only [e, TangentBundle.trivializationAt_baseSet] using hze)]
            rfl)
        rw [e.localFrameCoeff_apply_of_mem_baseSet b hze v k,
          Bundle.Trivialization.basisAt, Module.Basis.map_repr, LinearEquiv.symm_symm,
          LinearEquiv.trans_apply, Bundle.Trivialization.linearEquivAt_apply,
          ← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hze]
        change (b.coord k) (e.continuousLinearMapAt ℝ z (v z)) =
          (b.coord k) (mvfderiv I Φ (Φ.symm (Φ z)) (v (Φ.symm (Φ z))))
        generalize Φ.symm (Φ z) = z' at hz_inv ⊢
        subst hz_inv
        rw [mvfderiv]
        simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
        exact congrArg (b.coord k) hΦ_eq_ext.symm
      rw [hcoeff_eq.mvfderiv_eq, hframe_eq]
      have hΦ_at : HasMFDerivAt I 𝓘(ℝ, E) Φ y (ContinuousLinearMap.id ℝ E) :=
        (TauCeti.hasMFDerivAt_extChartAt_self y).congr_of_eventuallyEq
          (extChartPartialDiffeomorph_eventuallyEq (I := I) y y hyΦ)
      have hvE_at : DifferentiableAt ℝ vE w₀ :=
        ((contDiffOn_coordVectorField hv y).contDiffAt
          (Φ.open_target.mem_nhds hw₀T)).differentiableAt one_ne_zero
      have hcomp_deriv :=
        (((b.coord k).toContinuousLinearMap.hasFDerivAt.comp w₀
          hvE_at.hasFDerivAt).hasMFDerivAt.comp y hΦ_at)
      have hmf_eval : mvfderiv I (fun z ↦ (b.coord k) (vE (Φ z))) y (b k) =
          (b.coord k) (fderiv ℝ vE w₀ (b k)) := by
        have h1 : mvfderiv I (((b.coord k).toContinuousLinearMap ∘ vE) ∘ Φ) y =
            ((b.coord k).toContinuousLinearMap.comp (fderiv ℝ vE w₀)).comp
              (ContinuousLinearMap.id ℝ E) := hcomp_deriv.mfderiv
        exact congrArg (fun L : TangentSpace I y →L[ℝ] ℝ ↦ L (b k)) h1
      rw [hmf_eval, Matrix.diag_apply, LinearMap.toMatrix_apply]
      rfl
    have hρ_expand : mvfderiv I ρ y (v y) =
        ∑ k, e.localFrameCoeff I b k y (v y) *
          mvfderiv I ρ y (Riemannian.Tensor.chartLocalFrame (I := I) y k y) := by
      have hv_sum := Module.Basis.eq_sum_repr_continuousLinearMapAt_smul_localFrame b
        hy_base (v y)
      conv_lhs => rw [hv_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, smul_eq_mul, e.localFrameCoeff_apply_of_mem_baseSet b hy_base v k,
        Bundle.Trivialization.basisAt, Module.Basis.map_repr, LinearEquiv.symm_symm,
        LinearEquiv.trans_apply, Bundle.Trivialization.linearEquivAt_apply,
        ← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hy_base]
      dsimp only [e, b]
      rw [Riemannian.Tensor.chartLocalFrame_def]
    have hprod_sum :
        ∑ k, mvfderiv I (fun z ↦ ρ z * e.localFrameCoeff I b k z (v z)) y
          (Riemannian.Tensor.chartLocalFrame (I := I) y k y) =
        ρ y * ∑ k, mvfderiv I (fun z ↦ e.localFrameCoeff I b k z (v z)) y
          (Riemannian.Tensor.chartLocalFrame (I := I) y k y) +
        ∑ k, e.localFrameCoeff I b k y (v y) *
          mvfderiv I ρ y (Riemannian.Tensor.chartLocalFrame (I := I) y k y) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcoeff_md : MDifferentiableAt I 𝓘(ℝ) (fun z ↦ e.localFrameCoeff I b k z (v z)) y :=
        mdifferentiableAt_localFrameCoeff b hy_base hv_md k
      rw [mvfderiv_fun_mul hρ_mdiff hcoeff_md,
        add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    rw [htr, hρ_expand, one_mul, mul_comm _ (ρ y), ← hprod_sum, ← hchart_div, mul_comm]
  rw [hdiv_id] at hprod_deriv
  have h_final := (hprod_deriv.congr_of_eventuallyEq hJ_eq).div_const (ρ y)
  simpa only [mul_div_cancel_right₀ _ hρ_pos.ne'] using h_final

/-- **Liouville's differential equation for the flow Jacobian**: at any `(t, x)` in the flow
domain of a $C^1$ vector field `v`, the time derivative of
`s ↦ riemannianDiffJacobian I (flowOf v s) x` at `t` equals
`divergence I v (flowOf v t x) * riemannianDiffJacobian I (flowOf v t) x`. -/
theorem hasDerivAt_riemannianDiffJacobian_flowOf [I.Boundaryless] [IsManifold I 2 M] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    {t : ℝ} {x : M} (htx : (t, x) ∈ TauCeti.flowDomain v) :
    HasDerivAt (fun s : ℝ ↦ riemannianDiffJacobian I (TauCeti.flowOf v s) x)
      (TauCeti.Manifold.divergence I v (TauCeti.flowOf v t x) *
        riemannianDiffJacobian I (TauCeti.flowOf v t) x) t := by
  have : IsManifold I (↑(1 : ℕ∞)) M := inferInstanceAs (IsManifold I 1 M)
  let y := TauCeti.flowOf v t x
  have h0 := hasDerivAt_riemannianDiffJacobian_flowOf_zero hv y
  have hmul := h0.mul_const (riemannianDiffJacobian I (TauCeti.flowOf v t) x)
  have hshift := HasDerivAt.comp t (by rwa [← sub_self t] at hmul) ((hasDerivAt_id' t).sub_const t)
  simp only [Function.comp_def, mul_one] at hshift
  have hft_cont : ContinuousAt (TauCeti.flowOf v t) x :=
    ((TauCeti.contMDiffAt_flowOf_comp le_rfl hv contMDiffAt_const contMDiffAt_id
      htx).mdifferentiableAt one_ne_zero).continuousAt
  have hev : (fun s : ℝ ↦ riemannianDiffJacobian I (TauCeti.flowOf v (s - t)) y *
      riemannianDiffJacobian I (TauCeti.flowOf v t) x) =ᶠ[𝓝 t]
      fun s : ℝ ↦ riemannianDiffJacobian I (TauCeti.flowOf v s) x := by
    have hopen := TauCeti.isOpen_flowDomain hv
    have h1 : ∀ᶠ s in 𝓝 t, (s - t, y) ∈ TauCeti.flowDomain v :=
      (((continuous_id (X := ℝ)).sub continuous_const).prodMk
        continuous_const).continuousAt.preimage_mem_nhds
        (hopen.mem_nhds
          (by simp only [Pi.sub_apply, id_eq, sub_self]; exact TauCeti.mem_flowDomain_zero (hv y)))
    filter_upwards [h1] with s hs
    have h_comp_eq : TauCeti.flowOf v s =ᶠ[𝓝 x] TauCeti.flowOf v (s - t) ∘ TauCeti.flowOf v t := by
      have hx1 : ∀ᶠ z in 𝓝 x, (t, z) ∈ TauCeti.flowDomain v :=
        (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hopen.mem_nhds htx)
      have hx2 : ∀ᶠ z in 𝓝 x, (s - t, TauCeti.flowOf v t z) ∈ TauCeti.flowDomain v :=
        (continuousAt_const.prodMk hft_cont).preimage_mem_nhds (hopen.mem_nhds hs)
      filter_upwards [hx1, hx2] with z htz hstz
      have hadd := (TauCeti.flowOf_add hv htz hstz).2
      simpa only [add_sub_cancel, Function.comp_apply] using hadd.symm
    have hft : MDifferentiableAt I I (TauCeti.flowOf v t) x :=
      (TauCeti.contMDiffAt_flowOf_comp le_rfl hv contMDiffAt_const contMDiffAt_id
        htx).mdifferentiableAt one_ne_zero
    have hfst : MDifferentiableAt I I (TauCeti.flowOf v (s - t)) y :=
      (TauCeti.contMDiffAt_flowOf_comp le_rfl hv contMDiffAt_const contMDiffAt_id
        hs).mdifferentiableAt one_ne_zero
    have heq_pt : (TauCeti.flowOf v (s - t) ∘ TauCeti.flowOf v t) x = TauCeti.flowOf v s x :=
      h_comp_eq.eq_of_nhds.symm
    rw [← riemannianDiffJacobian_comp hfst hft]
    simp only [riemannianDiffJacobian_def, h_comp_eq.mfderiv_eq]
    generalize (TauCeti.flowOf v (s - t) ∘ TauCeti.flowOf v t) x = y₁ at heq_pt ⊢
    subst heq_pt
    rfl
  exact hshift.congr_of_eventuallyEq hev.symm

/-- Joint continuity of `(s, x) ↦ riemannianDiffJacobian I (TauCeti.flowOf v s) x` on
`TauCeti.flowDomain v`. -/
theorem continuousOn_riemannianDiffJacobian_flowOf [I.Boundaryless] [IsManifold I 1 M] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) :
    ContinuousOn (fun p : ℝ × M ↦ riemannianDiffJacobian I (TauCeti.flowOf v p.1) p.2)
      (TauCeti.flowDomain v) := by
  rintro ⟨t₀, x₀⟩ htx₀
  -- Step 1: Restrict to a chart box around `(t₀, x₀)` in `flowDomain v` and build smooth
  -- coordinate flow `F(s, w) = flowOf v s (Φ⁻¹ w)`.
  let Φ : PartialDiffeomorph I 𝓘(ℝ, E) M E 1 := TauCeti.extChartPartialDiffeomorph I 1 x₀
  have hx₀Φ : x₀ ∈ Φ.source :=
    (TauCeti.mem_extChartPartialDiffeomorph_source I 1 x₀).mpr
      (BoundarylessManifold.isInteriorPoint (I := I) (x := x₀))
  let V_box : Set (ℝ × M) := TauCeti.flowDomain v ∩ (univ ×ˢ Φ.source)
  have hV_open : IsOpen V_box :=
    (TauCeti.isOpen_flowDomain hv).inter (isOpen_univ.prod Φ.open_source)
  have hV_nhds : V_box ∈ 𝓝[TauCeti.flowDomain v] (t₀, x₀) :=
    nhdsWithin_le_nhds (hV_open.mem_nhds ⟨htx₀, mem_univ _, hx₀Φ⟩)
  let W_box : Set (ℝ × E) := {q : ℝ × E | q.2 ∈ Φ.target ∧ (q.1, Φ.symm q.2) ∈ TauCeti.flowDomain v}
  have hW_open : IsOpen W_box := by
    have h1 : IsOpen {q : ℝ × E | q.2 ∈ Φ.target} := Φ.open_target.preimage continuous_snd
    have hcont : ContinuousOn (fun q : ℝ × E ↦ (q.1, Φ.symm q.2)) {q | q.2 ∈ Φ.target} :=
      continuousOn_fst.prodMk (Φ.contMDiffOn_invFun.continuousOn.comp continuousOn_snd
        (fun _ hq ↦ hq))
    exact hcont.isOpen_inter_preimage h1 (TauCeti.isOpen_flowDomain hv)
  let b := Module.finBasis ℝ E
  let F : ℝ × E → M := fun q ↦ TauCeti.flowOf v q.1 (Φ.symm q.2)
  have hF_mdiff_prod : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) I 1 F W_box :=
    (TauCeti.contMDiffOn_flowOf le_rfl hv).comp
      (contMDiffOn_fst.prodMk (Φ.contMDiffOn_invFun.comp contMDiffOn_snd
        (fun (_ : ℝ × E) (hq : _ ∈ W_box) ↦ hq.1)))
      (fun (_ : ℝ × E) (hq : _ ∈ W_box) ↦ hq.2)
  have hF_mdiff : ContMDiffOn 𝓘(ℝ, ℝ × E) I 1 F W_box :=
    hF_mdiff_prod.comp
      (((ContinuousLinearMap.fst ℝ ℝ E).contMDiff.prodMk
        (ContinuousLinearMap.snd ℝ ℝ E).contMDiff).contMDiffOn)
      (mapsTo_id _)
  -- Step 2: Establish joint continuity of the numerator `J_b(flowOf v q.1 ∘ Φ⁻¹)(q.2)` on `W_box`.
  have hnum_cont : ContinuousOn (fun q : ℝ × E ↦ TauCeti.riemannianJacobian (I := I) b
      (TauCeti.flowOf v q.1 ∘ Φ.symm) q.2) W_box := by
    have hgram : ContinuousOn (fun q : ℝ × E ↦
        Matrix.gram ℝ (fun i ↦ mfderiv 𝓘(ℝ, E) I (TauCeti.flowOf v q.1 ∘ Φ.symm) q.2 (b i)))
        W_box := by
      have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
        Bundle.IsContinuousRiemannianBundle.toIsContMDiffZero
      refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
      have hinner := (hF_mdiff.contDiffOn_inner_mfderiv (m := (0 : ℕ∞)) (by norm_cast) hW_open
        ((0 : ℝ), b i) ((0 : ℝ), b j)).continuousOn
      refine hinner.congr fun q hq ↦ ?_
      have hFq : MDifferentiableAt 𝓘(ℝ, ℝ × E) I F (q.1, q.2) :=
        (hF_mdiff.contMDiffAt (hW_open.mem_nhds hq)).mdifferentiableAt one_ne_zero
      have hslice_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) (Prod.mk q.1) q.2 :=
        DifferentiableAt.mdifferentiableAt
          ((hasFDerivAt_const (𝕜 := ℝ) q.1 q.2).prodMk (hasFDerivAt_id q.2)).differentiableAt
      have h_slice (k : Fin (Module.finrank ℝ E)) :
          mfderiv 𝓘(ℝ, ℝ × E) I F q ((0 : ℝ), b k) =
            mfderiv 𝓘(ℝ, E) I (TauCeti.flowOf v q.1 ∘ Φ.symm) q.2 (b k) := by
        have hcomp : mfderiv 𝓘(ℝ, E) I (TauCeti.flowOf v q.1 ∘ Φ.symm) q.2 (b k) =
            mfderiv 𝓘(ℝ, ℝ × E) I F q
              (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) (Prod.mk q.1) q.2 (b k)) :=
          congrArg (fun L : TangentSpace 𝓘(ℝ, E) q.2 →L[ℝ] TangentSpace I (F q) ↦
            L (b k)) (mfderiv_comp (g := F) (f := Prod.mk q.1) q.2 hFq hslice_md)
        have hmk : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) (Prod.mk q.1) q.2 (b k) = ((0 : ℝ), b k) := by
          have hmk_fderiv : fderiv ℝ (Prod.mk q.1) q.2 =
              (0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E) :=
            ((hasFDerivAt_const (𝕜 := ℝ) q.1 q.2).prodMk (hasFDerivAt_id q.2)).fderiv
          rw [mfderiv_eq_fderiv, hmk_fderiv]
          exact Prod.ext rfl rfl
        rw [hcomp, hmk]
      simp only [Matrix.gram_apply, h_slice i, h_slice j]
    simp_rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram]
    exact Real.continuous_sqrt.comp_continuousOn (continuous_id.matrix_det.comp_continuousOn hgram)
  -- Step 3: Divide by the nonzero continuous chart denominator `J_b(Φ⁻¹)(Φ x)` on `V_box`.
  have hden_cont : ContinuousOn (TauCeti.riemannianJacobian (I := I) b Φ.symm) Φ.target :=
    TauCeti.continuousOn_riemannianJacobian b Φ.contMDiffOn_invFun Φ.open_target
  have hden_ne : ∀ w ∈ Φ.target, TauCeti.riemannianJacobian (I := I) b Φ.symm w ≠ 0 :=
    fun w hw ↦ riemannianJacobian_partialDiffeomorph_symm_ne_zero b Φ hw
  have hmap : MapsTo (fun p : ℝ × M ↦ (p.1, Φ p.2)) V_box W_box := by
    rintro ⟨s, x⟩ ⟨hsx, _, hxΦ⟩
    refine ⟨Φ.map_source hxΦ, ?_⟩
    change (s, Φ.toPartialEquiv.symm (Φ x)) ∈ TauCeti.flowDomain v
    rwa [Φ.left_inv hxΦ]
  have hproj_cont : ContinuousOn (fun p : ℝ × M ↦ (p.1, Φ p.2)) V_box :=
    continuousOn_fst.prodMk (Φ.contMDiffOn_toFun.continuousOn.comp continuousOn_snd
      (fun _ hp ↦ hp.2.2))
  have hquot_cont : ContinuousOn (fun p : ℝ × M ↦
      TauCeti.riemannianJacobian (I := I) b (TauCeti.flowOf v p.1 ∘ Φ.symm) (Φ p.2) /
        TauCeti.riemannianJacobian (I := I) b Φ.symm (Φ p.2)) V_box :=
    (hnum_cont.comp hproj_cont hmap).div
      (hden_cont.comp (Φ.contMDiffOn_toFun.continuousOn.comp continuousOn_snd
        (fun _ hp ↦ hp.2.2)) (fun _ hp ↦ Φ.map_source hp.2.2))
      (fun p hp ↦ hden_ne (Φ p.2) (Φ.map_source hp.2.2))
  have heq_on : EqOn (fun p : ℝ × M ↦ riemannianDiffJacobian I (TauCeti.flowOf v p.1) p.2)
      (fun p : ℝ × M ↦
        TauCeti.riemannianJacobian (I := I) b (TauCeti.flowOf v p.1 ∘ Φ.symm) (Φ p.2) /
          TauCeti.riemannianJacobian (I := I) b Φ.symm (Φ p.2)) V_box := by
    rintro ⟨s, x⟩ ⟨hsx, _, hxΦ⟩
    dsimp only
    have hxT : Φ x ∈ Φ.target := Φ.map_source hxΦ
    have hx_inv : Φ.symm (Φ x) = x := Φ.left_inv hxΦ
    have hfs : MDifferentiableAt I I (TauCeti.flowOf v s) (Φ.symm (Φ x)) := by
      rw [hx_inv]
      exact (TauCeti.contMDiffAt_flowOf_comp le_rfl hv contMDiffAt_const contMDiffAt_id
        hsx).mdifferentiableAt one_ne_zero
    have hrel := riemannianJacobian_comp_partialDiffeomorph_symm b Φ hxT hfs
    rw [hx_inv] at hrel
    rw [hrel, mul_div_cancel_right₀ _ (hden_ne (Φ x) hxT)]
  exact ((hquot_cont.congr heq_on).continuousWithinAt
    ⟨htx₀, mem_univ _, hx₀Φ⟩).mono_of_mem_nhdsWithin hV_nhds

/-- **Liouville / Reynolds Transport Theorem (local-in-time version)**: if `v` is a $C^1$ vector
field on a boundaryless $C^2$ Riemannian manifold with $C^1$ metric, `D ⊆ M` is measurable with
compact closure `closure D`, `h : M → ℝ` is $C^1$, and `{t} ×ˢ closure D ⊆ TauCeti.flowDomain v`,
then `s ↦ ∫ y in TauCeti.flowOf v s '' D, h y ∂vol` is differentiable at `t` with derivative
`∫ y in TauCeti.flowOf v t '' D, (lieDerivScalar I v h y + h y * divergence I v y) ∂vol`. -/
theorem hasDerivAt_setIntegral_flowOf_of_mem_flowDomain [I.Boundaryless] [IsManifold I 2 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    {D : Set M} (hD : MeasurableSet D) (hK : IsCompact (closure D))
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) 1 h)
    {t : ℝ} (ht : ∀ x ∈ closure D, (t, x) ∈ TauCeti.flowDomain v) :
    HasDerivAt
      (fun s ↦ ∫ y in TauCeti.flowOf v s '' D, h y ∂TauCeti.riemannianVolume I M)
      (∫ y in TauCeti.flowOf v t '' D,
        (lieDerivScalar I v h y + h y * TauCeti.Manifold.divergence I v y)
        ∂TauCeti.riemannianVolume I M) t := by
  have : IsManifold I (↑(1 : ℕ∞)) M := inferInstanceAs (IsManifold I 1 M)
  -- Step 1: Apply the tube lemma to obtain a product neighborhood `ball t ε ×ˢ U ⊆ flowDomain v`.
  obtain ⟨W_t, U, hWt_open, hU_open, ht_mem, hKU, hWU⟩ :=
    generalized_tube_lemma (s := {t}) isCompact_singleton hK (TauCeti.isOpen_flowDomain hv)
      (by
        rintro ⟨s, x⟩ ⟨hs, hx⟩
        rw [mem_singleton_iff] at hs
        subst hs
        exact ht x hx)
  rw [singleton_subset_iff] at ht_mem
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp hWt_open t ht_mem
  have hbox_dom : ∀ s ∈ Metric.ball t ε, ∀ x ∈ U, (s, x) ∈ TauCeti.flowDomain v :=
    fun s hs x hx ↦ hWU ⟨hε_ball hs, hx⟩
  -- Step 2: Pull the moving-domain integral back to the fixed domain `D` via change of variables.
  let F : ℝ → M → ℝ := fun s x ↦
    riemannianDiffJacobian I (TauCeti.flowOf v s) x * h (TauCeti.flowOf v s x)
  let F' : ℝ → M → ℝ := fun s x ↦
    riemannianDiffJacobian I (TauCeti.flowOf v s) x *
      (lieDerivScalar I v h (TauCeti.flowOf v s x) +
        h (TauCeti.flowOf v s x) * TauCeti.Manifold.divergence I v (TauCeti.flowOf v s x))
  have h_cov (s : ℝ) (hs : s ∈ Metric.ball t ε) :
      (∫ y in TauCeti.flowOf v s '' D, h y ∂TauCeti.riemannianVolume I M) =
        ∫ x in D, F s x ∂TauCeti.riemannianVolume I M := by
    let P_s := flowPartialDiffeomorph hv s U hU_open (hbox_dom s hs)
    exact setIntegral_riemannianVolume_image_of_partialDiffeomorph P_s hD
      (subset_closure.trans hKU) hh.continuous.measurable
  -- Step 3: Verify joint continuity and parametric differentiability on `ball t ε ×ˢ closure D`.
  have hD_fin : (TauCeti.riemannianVolume I M) D ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt hK.measure_lt_top).ne
  have hsub_dom : Metric.ball t ε ×ˢ closure D ⊆ TauCeti.flowDomain v :=
    fun p hp ↦ hbox_dom p.1 hp.1 p.2 (hKU hp.2)
  have hJ : ContinuousOn (fun p : ℝ × M ↦ riemannianDiffJacobian I (TauCeti.flowOf v p.1) p.2)
      (Metric.ball t ε ×ˢ closure D) :=
    (continuousOn_riemannianDiffJacobian_flowOf hv).mono hsub_dom
  have hflow : ContinuousOn (fun p : ℝ × M ↦ TauCeti.flowOf v p.1 p.2)
      (Metric.ball t ε ×ˢ closure D) :=
    ((TauCeti.contMDiffOn_flowOf le_rfl hv).continuousOn).mono hsub_dom
  have hF_cont : ContinuousOn F.uncurry (Metric.ball t ε ×ˢ closure D) :=
    hJ.mul (hh.continuous.comp_continuousOn hflow)
  have hF_deriv : ∀ s ∈ Metric.ball t ε, ∀ x ∈ closure D,
      HasDerivAt (fun r ↦ F r x) (F' s x) s := by
    intro s hs x hx
    have hsx : (s, x) ∈ TauCeti.flowDomain v := hbox_dom s hs x (hKU hx)
    have hJ_d := hasDerivAt_riemannianDiffJacobian_flowOf hv hsx
    have hh_d := TauCeti.hasDerivAt_comp_flowOf hv hsx
      (hh.contMDiffAt.mdifferentiableAt one_ne_zero)
    have hprod := hJ_d.mul hh_d
    refine hprod.congr_deriv ?_
    simp only [F', lieDerivScalar_def]
    ring
  have hlie_cont : Continuous (fun y : M ↦ lieDerivScalar I v h y) := by
    have : IsManifold I (0 + 1) M := inferInstanceAs (IsManifold I 1 M)
    have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
      Bundle.IsContinuousRiemannianBundle.toIsContMDiffZero
    have hgrad : ContMDiff I I.tangent 0
        (fun y : M ↦ (⟨y, TauCeti.Manifold.mgradient I h y⟩ : TangentBundle I M)) :=
      TauCeti.Manifold.contMDiff_mgradient (n := 0) hh
    have heq : (fun y : M ↦ lieDerivScalar I v h y) =
        fun y : M ↦ inner ℝ (TauCeti.Manifold.mgradient I h y) (v y) :=
      funext fun y ↦ lieDerivScalar_eq_inner_mgradient h y
    rw [heq]
    exact hgrad.continuous.inner_bundle hv.continuous
  have hdiv_cont : Continuous (TauCeti.Manifold.divergence I v) :=
    (TauCeti.Manifold.contMDiff_divergence (n := 0) (m := 2) (k := 1)
      (by simp) (by simp) hv).continuous
  have hF'_cont : ContinuousOn (Function.uncurry F') (Metric.ball t ε ×ˢ closure D) :=
    hJ.mul ((hlie_cont.comp_continuousOn hflow).add
      ((hh.continuous.comp_continuousOn hflow).mul (hdiv_cont.comp_continuousOn hflow)))
  -- Step 4: Differentiate under the integral sign at `t` and push the derivative integral forward
  -- to `flowOf v t '' D` via change of variables.
  have hparam_fderiv := hasFDerivAt_integral_of_continuousOn_fderiv
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε_pos))
    hK hD hD_fin subset_closure hF_cont
    (fun x hx s hs ↦ (hF_deriv s hs x hx).differentiableAt.differentiableWithinAt)
    (by
      have heq : EqOn (fun p : ℝ × M ↦ fderiv ℝ (fun r ↦ F r p.2) p.1)
          (fun p : ℝ × M ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (F' p.1 p.2))
          (Metric.ball t ε ×ˢ closure D) :=
        fun p hp ↦ (hF_deriv p.1 hp.1 p.2 hp.2).hasFDerivAt.fderiv
      exact (((ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ
        (1 : ℝ →L[ℝ] ℝ)).continuous).comp_continuousOn hF'_cont).congr heq)
  have hparam_deriv : HasDerivAt (fun s ↦ ∫ x in D, F s x ∂TauCeti.riemannianVolume I M)
      (∫ x in D, F' t x ∂TauCeti.riemannianVolume I M) t := by
    refine hparam_fderiv.hasDerivAt.congr_deriv ?_
    have hF'_int : IntegrableOn (F' t) D (TauCeti.riemannianVolume I M) :=
      (hF'_cont.uncurry_left t (Metric.mem_ball_self hε_pos)).integrableOn_of_subset_isCompact
        hK hD subset_closure hD_fin
    have hfd_int : Integrable (fun x ↦ fderiv ℝ (fun r ↦ F r x) t)
        ((TauCeti.riemannianVolume I M).restrict D) := by
      refine ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).integrable_comp
        hF'_int).congr ?_
      refine ae_restrict_of_forall_mem hD fun x hx ↦ ?_
      exact ((hF_deriv t (Metric.mem_ball_self hε_pos) x
        (subset_closure hx)).hasFDerivAt.fderiv).symm
    rw [ContinuousLinearMap.integral_apply hfd_int]
    refine integral_congr_ae (ae_restrict_of_forall_mem hD fun x hx ↦ ?_)
    dsimp only
    rw [(hF_deriv t (Metric.mem_ball_self hε_pos) x (subset_closure hx)).hasFDerivAt.fderiv,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  have hev : (fun s ↦ ∫ y in TauCeti.flowOf v s '' D, h y ∂TauCeti.riemannianVolume I M) =ᶠ[𝓝 t]
      fun s ↦ ∫ x in D, F s x ∂TauCeti.riemannianVolume I M := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε_pos)] with s hs
    exact h_cov s hs
  have h_final_rhs :
      (∫ x in D, F' t x ∂TauCeti.riemannianVolume I M) =
        ∫ y in TauCeti.flowOf v t '' D,
          (lieDerivScalar I v h y + h y * TauCeti.Manifold.divergence I v y)
          ∂TauCeti.riemannianVolume I M := by
    let P_t := flowPartialDiffeomorph hv t U hU_open (hbox_dom t (Metric.mem_ball_self hε_pos))
    exact (setIntegral_riemannianVolume_image_of_partialDiffeomorph P_t hD
      (subset_closure.trans hKU) (hlie_cont.add (hh.continuous.mul hdiv_cont)).measurable).symm
  rw [← h_final_rhs]
  exact hparam_deriv.congr_of_eventuallyEq hev

/-- **Liouville / Reynolds Transport Theorem (two-sided derivative at `t ≥ 0` for forward-complete
vector fields)**. -/
theorem hasDerivAt_setIntegral_flowOf_of_nonneg [I.Boundaryless] [IsManifold I 2 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hforw : ∀ (t : ℝ) (x : M), 0 ≤ t → (t, x) ∈ TauCeti.flowDomain v)
    {D : Set M} (hD : MeasurableSet D) (hK : IsCompact (closure D))
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) 1 h)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt
      (fun s ↦ ∫ y in TauCeti.flowOf v s '' D, h y ∂TauCeti.riemannianVolume I M)
      (∫ y in TauCeti.flowOf v t '' D,
        (lieDerivScalar I v h y + h y * TauCeti.Manifold.divergence I v y)
        ∂TauCeti.riemannianVolume I M) t :=
  hasDerivAt_setIntegral_flowOf_of_mem_flowDomain hv hD hK hh (fun x _ ↦ hforw t x ht)

/-- **Liouville / Reynolds Transport Theorem (two-sided derivative at `t > 0` for forward-complete
vector fields)**. -/
theorem hasDerivAt_setIntegral_flowOf_of_pos [I.Boundaryless] [IsManifold I 2 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hforw : ∀ (t : ℝ) (x : M), 0 ≤ t → (t, x) ∈ TauCeti.flowDomain v)
    {D : Set M} (hD : MeasurableSet D) (hK : IsCompact (closure D))
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) 1 h)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s ↦ ∫ y in TauCeti.flowOf v s '' D, h y ∂TauCeti.riemannianVolume I M)
      (∫ y in TauCeti.flowOf v t '' D,
        (lieDerivScalar I v h y + h y * TauCeti.Manifold.divergence I v y)
        ∂TauCeti.riemannianVolume I M) t :=
  hasDerivAt_setIntegral_flowOf_of_nonneg hv hforw hD hK hh ht.le

/-- **Liouville / Reynolds Transport Theorem (within `[0, ∞)` for forward-complete vector
fields)**: for every `t ≥ 0`, the transported integral `s ↦ ∫ y in flowOf v s '' D, h y ∂vol`
has derivative within `Set.Ici 0` at `t` equal to
`∫ y in flowOf v t '' D, (lieDerivScalar I v h y + h y * divergence I v y) ∂vol`. -/
theorem hasDerivWithinAt_setIntegral_flowOf [I.Boundaryless] [IsManifold I 2 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hforw : ∀ (t : ℝ) (x : M), 0 ≤ t → (t, x) ∈ TauCeti.flowDomain v)
    {D : Set M} (hD : MeasurableSet D) (hK : IsCompact (closure D))
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) 1 h)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s ↦ ∫ y in TauCeti.flowOf v s '' D, h y ∂TauCeti.riemannianVolume I M)
      (∫ y in TauCeti.flowOf v t '' D,
        (lieDerivScalar I v h y + h y * TauCeti.Manifold.divergence I v y)
        ∂TauCeti.riemannianVolume I M) (Set.Ici 0) t :=
  (hasDerivAt_setIntegral_flowOf_of_nonneg hv hforw hD hK hh ht).hasDerivWithinAt

/-- **Liouville / Reynolds Transport Theorem (global two-sided derivative for complete vector
fields)**: when `TauCeti.IsCompleteVectorField v`, the transport derivative formula holds at
every `t : ℝ`. -/
theorem hasDerivAt_setIntegral_flowOf [I.Boundaryless] [IsManifold I 2 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hcomplete : TauCeti.IsCompleteVectorField v)
    {D : Set M} (hD : MeasurableSet D) (hK : IsCompact (closure D))
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) 1 h) (t : ℝ) :
    HasDerivAt
      (fun s ↦ ∫ y in TauCeti.flowOf v s '' D, h y ∂TauCeti.riemannianVolume I M)
      (∫ y in TauCeti.flowOf v t '' D,
        (lieDerivScalar I v h y + h y * TauCeti.Manifold.divergence I v y)
        ∂TauCeti.riemannianVolume I M) t :=
  hasDerivAt_setIntegral_flowOf_of_mem_flowDomain hv hD hK hh
    (fun x _ ↦ hcomplete.mem_flowDomain t x)

/-- **Conservation under the continuity equation**: if `ℒ_v h + h div v = 0` everywhere on `M`,
then `∫ y in TauCeti.flowOf v t '' D, h y ∂vol = ∫ y in D, h y ∂vol` for all `t ≥ 0`. -/
theorem setIntegral_flowOf_eq_of_lieDerivScalar_add_mul_divergence_eq_zero
    [I.Boundaryless] [IsManifold I 2 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hforw : ∀ (t : ℝ) (x : M), 0 ≤ t → (t, x) ∈ TauCeti.flowDomain v)
    {D : Set M} (hD : MeasurableSet D) (hK : IsCompact (closure D))
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) 1 h)
    (hcont_eq : ∀ y : M, lieDerivScalar I v h y + h y * TauCeti.Manifold.divergence I v y = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ y in TauCeti.flowOf v t '' D, h y ∂TauCeti.riemannianVolume I M) =
      ∫ y in D, h y ∂TauCeti.riemannianVolume I M := by
  let g : ℝ → ℝ := fun s ↦ ∫ y in TauCeti.flowOf v s '' D, h y ∂TauCeti.riemannianVolume I M
  have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivWithinAt g 0 (Set.Icc 0 t) s := by
    intro s hs
    have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Ici 0 := Set.Icc_subset_Ici_self
    have hd := (hasDerivWithinAt_setIntegral_flowOf hv hforw hD hK hh hs.1).mono hsub
    simpa only [hcont_eq, integral_zero] using hd
  have hnorm := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun s hs ↦ (hg_deriv s hs).hasFDerivWithinAt)
    (fun _ _ ↦ (by simp : ‖ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ)‖ ≤ (0 : ℝ)))
    (Set.right_mem_Icc.mpr ht) (Set.left_mem_Icc.mpr ht)
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  simpa only [g, TauCeti.flowOf_zero, image_id'] using hnorm.symm

end LiouvilleTransport

end Dynamics
