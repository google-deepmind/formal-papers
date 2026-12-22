/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Control Lyapunov Functions, Sublevel Geometry, and Pointwise Min-Norm Control

This module develops foundational continuous-time Control Lyapunov Function (CLF) theory on real
Hilbert spaces and finite-dimensional measure spaces:

- Positive definiteness (`PaperLib.Dynamics.IsPositiveDefinite`) and radial unboundedness
  (`PaperLib.Dynamics.IsRadiallyUnbounded`) of Lyapunov candidates and energy dissipation rates.
- Compact sublevel sets `PaperLib.Dynamics.sublevelSet`, boundary density of the interior
  (`PaperLib.Dynamics.closure_interior_sublevelSet_eq`) whenever `fderiv ℝ V x ≠ 0` on
  `W^c \ {0}`, positivity and finiteness of Lebesgue volume, the uniform probability measure
  `PaperLib.Dynamics.uniformSublevelMeasure`, and $L^2$-faithfulness for continuous functions on
  `W^c` (`PaperLib.Dynamics.eq_zeroOn_of_integral_norm_sq_eq_zero`).
- Control-affine CLF admissibility (`PaperLib.Dynamics.IsControlLyapunovFun`), pointwise
  dissipation residual `PaperLib.Dynamics.clfResidual`, feasible input set
  `PaperLib.Dynamics.clfFeasibleInputs`, and the explicit Hilbert-space pointwise minimum-norm
  control law `PaperLib.Dynamics.minNormControl` with feasibility, optimality, uniqueness,
  variational inequality, slackness, norm bound, and measurability APIs.

## Main definitions

- `PaperLib.Dynamics.IsPositiveDefinite`, `PaperLib.Dynamics.IsRadiallyUnbounded`,
  `PaperLib.Dynamics.sublevelSet`, `PaperLib.Dynamics.uniformSublevelMeasure`.
- `PaperLib.Dynamics.IsControlLyapunovFun`, `PaperLib.Dynamics.clfResidual`,
  `PaperLib.Dynamics.clfFeasibleInputs`, `PaperLib.Dynamics.halfSpaceMinNorm`,
  `PaperLib.Dynamics.clfInputSensitivity`, `PaperLib.Dynamics.minNormControl`.

## Main results

- `PaperLib.Dynamics.isClosed_sublevelSet`, `PaperLib.Dynamics.isCompact_sublevelSet`,
  `PaperLib.Dynamics.closure_interior_sublevelSet_eq`,
  `PaperLib.Dynamics.isProbabilityMeasure_uniformSublevelMeasure`,
  `PaperLib.Dynamics.eq_zeroOn_of_integral_norm_sq_eq_zero`.
- `PaperLib.Dynamics.minNormControl_mem_clfFeasibleInputs`,
  `PaperLib.Dynamics.norm_sq_minNormControl_le`,
  `PaperLib.Dynamics.eq_minNormControl_of_norm_sq_le`,
  `PaperLib.Dynamics.inner_minNormControl_sub_nonneg`,
  `PaperLib.Dynamics.minNormControl_eq_zero_of_residual_neg`,
  `PaperLib.Dynamics.norm_minNormControl_le`,
  `PaperLib.Dynamics.aestronglyMeasurable_minNormControl`.

## References

- Z. Artstein, *Stabilization with relaxed controls*, Nonlinear Analysis: Theory, Methods &
  Applications 7 (1983), 1163–1173, DOI: 10.1016/0362-546x(83)90049-4.
- E. D. Sontag, *A 'universal' construction of Artstein's theorem on nonlinear stabilization*,
  Systems & Control Letters 13 (1989), 117–123, DOI: 10.1016/0167-6911(89)90028-5.
- R. A. Freeman and P. V. Kokotović, *Inverse Optimality in Robust Stabilization*,
  SIAM J. Control Optim. 34 (1996), 1365–1391, DOI: 10.1137/s0363012993258732.
- W. M. Haddad and V. Chellaboina, *Nonlinear Dynamical Systems and Control*,
  Princeton University Press, 2008, ISBN: 9781400841042, DOI: 10.1515/9781400841042.
- J.-M. Coron, *Control and Nonlinearity*, AMS, 2009, ISBN: 9780821849187,
  DOI: 10.1090/surv/136.
* Tyler Westenbroek, Fernando Castaneda, Ayush Agrawal, S. Shankar Sastry, Koushil Sreenath,
  *Learning Min-norm Stabilizing Control Laws for Systems with Unknown Dynamics*,
  arXiv:2004.10331 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Dynamics

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

section PositiveDefiniteAndSublevel

/-- A real-valued function `V : E → ℝ` is positive definite if `V 0 = 0` and `0 < V x` for every
nonzero `x`. -/
def IsPositiveDefinite {E : Type*} [Zero E] (V : E → ℝ) : Prop :=
  V 0 = 0 ∧ ∀ x : E, x ≠ 0 → 0 < V x

theorem isPositiveDefinite_iff {E : Type*} [Zero E] (V : E → ℝ) :
    IsPositiveDefinite V ↔ V 0 = 0 ∧ ∀ x : E, x ≠ 0 → 0 < V x :=
  Iff.rfl

theorem IsPositiveDefinite.map_zero {E : Type*} [Zero E] {V : E → ℝ}
    (hV : IsPositiveDefinite V) : V 0 = 0 :=
  hV.1

theorem IsPositiveDefinite.pos_of_ne_zero {E : Type*} [Zero E] {V : E → ℝ}
    (hV : IsPositiveDefinite V) {x : E} (hx : x ≠ 0) : 0 < V x :=
  hV.2 x hx

theorem IsPositiveDefinite.nonneg {E : Type*} [Zero E] {V : E → ℝ}
    (hV : IsPositiveDefinite V) (x : E) : 0 ≤ V x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact hV.1.ge
  · exact (hV.2 x hx).le

/-- A real-valued function `V : E → ℝ` is radially unbounded if `V x → +∞` as `x` tends to the
cobounded filter (`‖x‖ → ∞`). -/
def IsRadiallyUnbounded {E : Type*} [Bornology E] (V : E → ℝ) : Prop :=
  Tendsto V (Bornology.cobounded E) atTop

theorem isRadiallyUnbounded_def {E : Type*} [Bornology E] (V : E → ℝ) :
    IsRadiallyUnbounded V ↔ Tendsto V (Bornology.cobounded E) atTop :=
  Iff.rfl

theorem isRadiallyUnbounded_iff_forall_norm_le {E : Type*} [SeminormedAddCommGroup E]
    (V : E → ℝ) :
    IsRadiallyUnbounded V ↔ ∀ M : ℝ, ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ → M ≤ V x := by
  rw [IsRadiallyUnbounded, Filter.tendsto_atTop]
  have hbound : ∀ M : ℝ,
      (∀ᶠ x in Bornology.cobounded E, M ≤ V x) ↔ Bornology.IsBounded {x : E | V x < M} := by
    intro M
    change Bornology.IsCobounded {x : E | M ≤ V x} ↔ Bornology.IsBounded {x : E | V x < M}
    rw [← Bornology.isBounded_compl_iff]
    simp only [compl_ofPred, not_le]
  simp_rw [hbound]
  constructor
  · intro h M
    obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall (0 : E)).1 (h M)
    refine ⟨R + 1, fun x hx ↦ ?_⟩
    by_contra! hlt
    have hcb : x ∈ closedBall (0 : E) R := hR hlt
    rw [mem_closedBall_zero_iff] at hcb
    linarith
  · intro h M
    obtain ⟨R, hR⟩ := h M
    rw [isBounded_iff_subset_closedBall (0 : E)]
    refine ⟨max R 0, fun x (hx : V x < M) ↦ ?_⟩
    rw [mem_closedBall_zero_iff]
    by_contra! hgt
    exact (hR x ((le_max_left R 0).trans hgt.le)).not_gt hx

/-- The closed sublevel set `W^c = {x | V x ≤ c}`. -/
def sublevelSet {E : Type*} (V : E → ℝ) (c : ℝ) : Set E :=
  {x | V x ≤ c}

@[simp]
theorem mem_sublevelSet_iff {E : Type*} (V : E → ℝ) (c : ℝ) (x : E) :
    x ∈ sublevelSet V c ↔ V x ≤ c :=
  Iff.rfl

theorem zero_mem_sublevelSet {E : Type*} [Zero E] {V : E → ℝ} {c : ℝ}
    (hV : V 0 = 0) (hc : 0 ≤ c) : (0 : E) ∈ sublevelSet V c := by
  simpa [sublevelSet, hV] using hc

theorem isClosed_sublevelSet {E : Type*} [TopologicalSpace E] {V : E → ℝ} (c : ℝ)
    (hV : Continuous V) : IsClosed (sublevelSet V c) :=
  isClosed_le hV continuous_const

theorem isBounded_sublevelSet {E : Type*} [SeminormedAddCommGroup E] {V : E → ℝ} (c : ℝ)
    (hru : IsRadiallyUnbounded V) : Bornology.IsBounded (sublevelSet V c) := by
  obtain ⟨R, hR⟩ := (isRadiallyUnbounded_iff_forall_norm_le V).1 hru (c + 1)
  rw [isBounded_iff_forall_norm_le]
  refine ⟨max R 0, fun x hx ↦ ?_⟩
  by_contra! hlt
  have hxR : R ≤ ‖x‖ := (le_max_left R 0).trans hlt.le
  have hVx : c + 1 ≤ V x := hR x hxR
  exact absurd (hVx.trans hx) (by linarith)

theorem isCompact_sublevelSet {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {V : E → ℝ} (c : ℝ) (hV : Continuous V) (hru : IsRadiallyUnbounded V) :
    IsCompact (sublevelSet V c) :=
  isCompact_iff_isClosed_bounded.2 ⟨isClosed_sublevelSet c hV, isBounded_sublevelSet c hru⟩

theorem zero_mem_interior_sublevelSet {E : Type*} [TopologicalSpace E] [Zero E]
    {V : E → ℝ} {c : ℝ} (hV : Continuous V) (hV0 : V 0 = 0) (hc : 0 < c) :
    (0 : E) ∈ interior (sublevelSet V c) := by
  have hopen : IsOpen {x : E | V x < c} := isOpen_lt hV continuous_const
  have hsub : {x : E | V x < c} ⊆ sublevelSet V c :=
    fun _ hx ↦ (mem_sublevelSet_iff V c _).2 (le_of_lt hx)
  exact interior_mono hsub (by rw [hopen.interior_eq]; simpa [hV0] using hc)

/-- If `V : E → ℝ` is continuous on `E`, `V 0 = 0`, `c > 0`, and `fderiv ℝ V x ≠ 0` at every
nonzero `x ∈ sublevelSet V c`, then `sublevelSet V c` equals the closure of its interior. -/
theorem closure_interior_sublevelSet_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → ℝ} {c : ℝ} (hV : Continuous V) (hV0 : V 0 = 0) (hc : 0 < c)
    (hfderiv : ∀ x ∈ sublevelSet V c, x ≠ 0 → DifferentiableAt ℝ V x ∧ fderiv ℝ V x ≠ 0) :
    closure (interior (sublevelSet V c)) = sublevelSet V c := by
  apply Subset.antisymm
  · exact (isClosed_sublevelSet c hV).closure_subset_iff.2 interior_subset
  · intro x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · exact subset_closure (zero_mem_interior_sublevelSet hV hV0 hc)
    · obtain ⟨hdiff, hne⟩ := hfderiv x hx hx0
      obtain ⟨v0, hv0⟩ := ContinuousLinearMap.exists_ne_zero hne
      set v : E := if 0 < fderiv ℝ V x v0 then -v0 else v0
      have hv_neg : fderiv ℝ V x v < 0 := by
        dsimp only [v]
        split_ifs with hpos
        · simp [hpos]
        · exact lt_of_le_of_ne (not_lt.1 hpos) hv0
      have hcurve : HasDerivAt (fun t : ℝ ↦ V (x + t • v)) (fderiv ℝ V x v) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
        have h2 : HasFDerivAt V (fderiv ℝ V x) (x + (0 : ℝ) • v) := by
          simpa using hdiff.hasFDerivAt
        simpa [Function.comp_def] using (h2.comp 0 h1.hasFDerivAt).hasDerivAt
      have ht_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, V (x + t • v) < V x := by
        have hlim := hcurve.tendsto_slope_zero_right
        have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (V (x + t • v) - V x) < 0 := by
          simpa [slope, smul_eq_mul] using hlim.eventually_lt_const hv_neg
        filter_upwards [hlt, self_mem_nhdsWithin] with t ht htpos
        rw [inv_mul_eq_div, div_lt_iff₀ htpos, zero_mul, sub_lt_zero] at ht
        exact ht
      rw [mem_closure_iff_nhds]
      intro W hW
      have hcont : ContinuousAt (fun t : ℝ ↦ x + t • v) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      have ht_W : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ W :=
        nhdsWithin_le_nhds (hcont.preimage_mem_nhds (by simpa using hW))
      obtain ⟨t, htW, htV⟩ := (ht_W.and ht_ev).exists
      refine ⟨x + t • v, htW, ?_⟩
      have hopen : IsOpen {y : E | V y < c} := isOpen_lt hV continuous_const
      exact interior_mono (fun _ hy ↦ (mem_sublevelSet_iff V c _).2 (le_of_lt hy))
        (by rw [hopen.interior_eq]; exact htV.trans_le hx)

end PositiveDefiniteAndSublevel

/-- The uniform probability measure on the compact sublevel set `W^c = {x | V x ≤ c}`. -/
noncomputable def uniformSublevelMeasure {E : Type*} [MeasureSpace E] (V : E → ℝ) (c : ℝ) :
    Measure E :=
  (volume (sublevelSet V c))⁻¹ • volume.restrict (sublevelSet V c)

theorem uniformSublevelMeasure_def {E : Type*} [MeasureSpace E] (V : E → ℝ) (c : ℝ) :
    uniformSublevelMeasure V c =
      (volume (sublevelSet V c))⁻¹ • volume.restrict (sublevelSet V c) := by
  rfl

section SublevelMeasure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem volume_sublevelSet_pos {V : E → ℝ} {c : ℝ}
    (hV : Continuous V) (hV0 : V 0 = 0) (hc : 0 < c) :
    0 < volume (sublevelSet V c) := by
  have hinter : (interior (sublevelSet V c)).Nonempty :=
    ⟨0, zero_mem_interior_sublevelSet hV hV0 hc⟩
  exact (isOpen_interior.measure_pos volume hinter).trans_le
    (measure_mono interior_subset)

omit [BorelSpace E] in
theorem volume_sublevelSet_ne_top {V : E → ℝ} (c : ℝ)
    (hV : Continuous V) (hru : IsRadiallyUnbounded V) :
    volume (sublevelSet V c) ≠ ⊤ :=
  (isCompact_sublevelSet c hV hru).measure_lt_top.ne

omit [BorelSpace E] in
theorem isProbabilityMeasure_uniformSublevelMeasure {V : E → ℝ} {c : ℝ}
    (hV : Continuous V) (hV0 : V 0 = 0) (hru : IsRadiallyUnbounded V) (hc : 0 < c) :
    IsProbabilityMeasure (uniformSublevelMeasure V c) := by
  have hpos : volume (sublevelSet V c) ≠ 0 := (volume_sublevelSet_pos hV hV0 hc).ne'
  have htop : volume (sublevelSet V c) ≠ ⊤ := volume_sublevelSet_ne_top c hV hru
  refine ⟨?_⟩
  rw [uniformSublevelMeasure, smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel hpos htop]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- If `S` is compact and equals the closure of its interior, and `u : E → U` is continuous on
`S`, then `∫ x in S, ‖u x‖ ^ 2 ∂volume = 0` implies `u x = 0` for all `x ∈ S`. -/
theorem eq_zeroOn_of_integral_norm_sq_eq_zero {U : Type*} [NormedAddCommGroup U]
    {S : Set E} (hS_compact : IsCompact S) (hS_reg : closure (interior S) = S)
    {u : E → U} (hu : ContinuousOn u S)
    (hint : ∫ x in S, ‖u x‖ ^ 2 ∂volume = 0) :
    ∀ x ∈ S, u x = 0 := by
  have hnonneg : ∀ x, 0 ≤ ‖u x‖ ^ 2 := fun x ↦ sq_nonneg (‖u x‖)
  have hint_on : IntegrableOn (fun x ↦ ‖u x‖ ^ 2) S volume :=
    (hu.norm.pow 2).integrableOn_compact hS_compact
  have hae : (fun x ↦ ‖u x‖ ^ 2) =ᵐ[volume.restrict S] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hnonneg) hint_on).1 hint
  have hu_inter : ∀ x ∈ interior S, u x = 0 := by
    intro x hx
    by_contra hx0
    have hpos : 0 < ‖u x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hx0)
    have hcont : ContinuousAt (fun y ↦ ‖u y‖ ^ 2) x :=
      ((hu.mono interior_subset) x hx).norm.pow 2 |>.continuousAt (isOpen_interior.mem_nhds hx)
    obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.1
      (Filter.inter_mem (hcont (Ioi_mem_nhds hpos)) (isOpen_interior.mem_nhds hx))
    have hball_pos : 0 < volume (ball x r) :=
      isOpen_ball.measure_pos volume ⟨x, mem_ball_self hr⟩
    have hsub : ball x r ⊆ {y | ‖u y‖ ^ 2 ≠ 0} ∩ S :=
      fun y hy ↦ ⟨(hr_ball hy).1.ne', interior_subset (hr_ball hy).2⟩
    have hmeas_zero : volume ({y | ‖u y‖ ^ 2 ≠ 0} ∩ S) = 0 := by
      rw [← Measure.restrict_apply' hS_compact.measurableSet]
      exact ae_iff.1 hae
    exact absurd (hball_pos.trans_le (measure_mono hsub)) (by rw [hmeas_zero]; simp)
  have hzero_on : EqOn u 0 (interior S) := hu_inter
  have hu_cl : ContinuousOn u (closure (interior S)) := hS_reg.symm ▸ hu
  have hzero_cl : EqOn u 0 (closure (interior S)) :=
    hzero_on.of_subset_closure hu_cl continuous_zero.continuousOn subset_closure Subset.rfl
  exact fun x hx ↦ hzero_cl (hS_reg.symm ▸ hx)

end SublevelMeasure

section CLFDefs

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [Module ℝ U]

/-- A continuously differentiable, positive definite, radially unbounded function `V : E → ℝ` is a
Control Lyapunov Function (CLF) for the control-affine plant `ẋ = f x + g x u` with positive
definite dissipation rate `σ : E → ℝ` if for every `x ≠ 0`,
`⨅ u : U, ⟪gradient V x, f x + g x u⟫_ℝ ≤ -σ x` (evaluated in `EReal` so unbounded-below
affine infima evaluate to `⊥`). -/
def IsControlLyapunovFun (f : E → E) (g : E → U →L[ℝ] E) (V σ : E → ℝ) : Prop :=
  ContDiff ℝ 1 V ∧ IsPositiveDefinite V ∧ IsRadiallyUnbounded V ∧ IsPositiveDefinite σ ∧
    ∀ x : E, x ≠ 0 →
      (⨅ u : U, ((⟪gradient V x, f x + g x u⟫_ℝ : ℝ) : EReal)) ≤ (-σ x : EReal)

theorem isControlLyapunovFun_def (f : E → E) (g : E → U →L[ℝ] E) (V σ : E → ℝ) :
    IsControlLyapunovFun f g V σ ↔
      ContDiff ℝ 1 V ∧ IsPositiveDefinite V ∧ IsRadiallyUnbounded V ∧ IsPositiveDefinite σ ∧
        ∀ x : E, x ≠ 0 →
          (⨅ u : U, ((⟪gradient V x, f x + g x u⟫_ℝ : ℝ) : EReal)) ≤ (-σ x : EReal) :=
  Iff.rfl

/-- Pointwise CLF dissipation residual `Δ(x, u) = ⟪gradient V x, f x + g x u⟫_ℝ + σ x`. -/
noncomputable def clfResidual (f : E → E) (g : E → U →L[ℝ] E) (V σ : E → ℝ) (x : E) (u : U) :
    ℝ :=
  ⟪gradient V x, f x + g x u⟫_ℝ + σ x

theorem clfResidual_def (f : E → E) (g : E → U →L[ℝ] E) (V σ : E → ℝ) (x : E) (u : U) :
    clfResidual f g V σ x u = ⟪gradient V x, f x + g x u⟫_ℝ + σ x := by
  rfl

/-- Set of control inputs `u : U` satisfying the CLF dissipation constraint at state `x`. -/
def clfFeasibleInputs (f : E → E) (g : E → U →L[ℝ] E) (V σ : E → ℝ) (x : E) : Set U :=
  {u | clfResidual f g V σ x u ≤ 0}

@[simp]
theorem mem_clfFeasibleInputs_iff (f : E → E) (g : E → U →L[ℝ] E) (V σ : E → ℝ)
    (x : E) (u : U) :
    u ∈ clfFeasibleInputs f g V σ x ↔ clfResidual f g V σ x u ≤ 0 :=
  Iff.rfl

end CLFDefs

/-- Pointwise minimum-norm element of the closed affine half-space `{u | a + ⟪b, u⟫_ℝ ≤ 0}` in a
real inner product space (returning `0` when `a ≤ 0` and `-(a / ‖b‖ ^ 2) • b` when `0 < a`). -/
noncomputable def halfSpaceMinNorm {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (a : ℝ) (b : U) : U :=
  if a ≤ 0 then 0 else -(a / ‖b‖ ^ 2) • b

theorem halfSpaceMinNorm_def {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (a : ℝ) (b : U) :
    halfSpaceMinNorm a b = if a ≤ 0 then 0 else -(a / ‖b‖ ^ 2) • b := by
  rfl

theorem halfSpaceMinNorm_of_nonpos {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {a : ℝ} (ha : a ≤ 0) (b : U) :
    halfSpaceMinNorm a b = 0 :=
  ite_eq_left ha

theorem halfSpaceMinNorm_of_pos {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {a : ℝ} (ha : 0 < a) (b : U) :
    halfSpaceMinNorm a b = -(a / ‖b‖ ^ 2) • b :=
  ite_eq_right ha.not_ge

section MinNormControl

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Riesz representation of the linear control-input sensitivity `u ↦ ⟪gradient V x, g x u⟫_ℝ`. -/
noncomputable def clfInputSensitivity (g : E → U →L[ℝ] E) (V : E → ℝ) (x : E) : U :=
  (InnerProductSpace.toDual ℝ U).symm ((fderiv ℝ V x).comp (g x))

theorem inner_clfInputSensitivity (g : E → U →L[ℝ] E) (V : E → ℝ) (x : E) (u : U) :
    ⟪clfInputSensitivity g V x, u⟫_ℝ = ⟪gradient V x, g x u⟫_ℝ := by
  rw [clfInputSensitivity, InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
    gradient, InnerProductSpace.toDual_symm_apply]

theorem clfResidual_eq_add_inner (f : E → E) (g : E → U →L[ℝ] E) (V σ : E → ℝ)
    (x : E) (u : U) :
    clfResidual f g V σ x u =
      clfResidual f g V σ x 0 + ⟪clfInputSensitivity g V x, u⟫_ℝ := by
  simp only [clfResidual, map_zero, add_zero, inner_clfInputSensitivity, inner_add_right]
  ring

/-- Explicit pointwise minimum-norm CLF controller `u*(x)` on a real Hilbert input space `U`:
projects `0` orthogonally onto the closed affine half-space `{u | clfResidual f g V σ x u ≤ 0}`. -/
noncomputable def minNormControl (f : E → E) (g : E → U →L[ℝ] E) (V σ : E → ℝ) (x : E) : U :=
  halfSpaceMinNorm (clfResidual f g V σ x 0) (clfInputSensitivity g V x)

theorem minNormControl_def (f : E → E) (g : E → U →L[ℝ] E) (V σ : E → ℝ) (x : E) :
    minNormControl f g V σ x =
      if clfResidual f g V σ x 0 ≤ 0 then 0
      else -(clfResidual f g V σ x 0 / ‖clfInputSensitivity g V x‖ ^ 2) •
        clfInputSensitivity g V x := by
  rfl

theorem minNormControl_eq_halfSpaceMinNorm (f : E → E) (g : E → U →L[ℝ] E) (V σ : E → ℝ)
    (x : E) :
    minNormControl f g V σ x =
      halfSpaceMinNorm (clfResidual f g V σ x 0) (clfInputSensitivity g V x) := by
  rfl

omit [CompleteSpace E] in
theorem fderiv_zero_of_isPositiveDefinite {V : E → ℝ} (hV : IsPositiveDefinite V) :
    fderiv ℝ V 0 = 0 := by
  by_cases hdiff : DifferentiableAt ℝ V 0
  · have hnonneg : ∀ v : E, 0 ≤ fderiv ℝ V 0 v := by
      intro v
      have hcurve : HasDerivAt (fun t : ℝ ↦ V (0 + t • v)) (fderiv ℝ V 0 v) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (0 : E) + t • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (0 : E)
        have h2 : HasFDerivAt V (fderiv ℝ V 0) ((0 : E) + (0 : ℝ) • v) := by
          simpa using hdiff.hasFDerivAt
        simpa [Function.comp_def] using (h2.comp 0 h1.hasFDerivAt).hasDerivAt
      have ht_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ t⁻¹ * (V ((0 : E) + t • v) - V 0) := by
        filter_upwards [self_mem_nhdsWithin] with t htpos
        have hsub : 0 ≤ V ((0 : E) + t • v) - V 0 := by
          rw [hV.map_zero, sub_zero]
          exact hV.nonneg _
        exact mul_nonneg (inv_nonneg.2 htpos.le) hsub
      have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * (V ((0 : E) + t • v) - V 0))
          (𝓝[>] 0) (𝓝 (fderiv ℝ V 0 v)) := by
        simpa [slope, smul_eq_mul] using hcurve.tendsto_slope_zero_right
      exact ge_of_tendsto hlim ht_ev
    ext v
    have h1 := hnonneg v
    have h2 := hnonneg (-v)
    rw [map_neg] at h2
    simp only [zero_apply]
    linarith
  · exact fderiv_zero_of_not_differentiableAt hdiff

theorem gradient_zero_of_isPositiveDefinite {V : E → ℝ} (hV : IsPositiveDefinite V) :
    gradient V 0 = 0 := by
  rw [gradient, fderiv_zero_of_isPositiveDefinite hV, map_zero]

theorem clfFeasibleInputs_nonempty_of_isControlLyapunovFun
    {f : E → E} {g : E → U →L[ℝ] E} {V σ : E → ℝ}
    (hclf : IsControlLyapunovFun f g V σ) (x : E) :
    (clfFeasibleInputs f g V σ x).Nonempty := by
  rcases eq_or_ne x 0 with rfl | hx
  · refine ⟨0, ?_⟩
    rw [mem_clfFeasibleInputs_iff, clfResidual_def,
      gradient_zero_of_isPositiveDefinite hclf.2.1, inner_zero_left, zero_add,
      hclf.2.2.2.1.map_zero]
  · set a := clfResidual f g V σ x 0
    set b := clfInputSensitivity g V x
    by_cases hb : b = 0
    · refine ⟨0, ?_⟩
      have hconst : ∀ u : U, ⟪gradient V x, f x + g x u⟫_ℝ = ⟪gradient V x, f x⟫_ℝ := by
        intro u
        rw [inner_add_right, ← inner_clfInputSensitivity,
          show clfInputSensitivity g V x = 0 from hb, inner_zero_left, add_zero]
      have hinf : ((⟪gradient V x, f x⟫_ℝ : ℝ) : EReal) ≤ (-σ x : EReal) := by
        simpa [hconst] using hclf.2.2.2.2 x hx
      rw [← EReal.coe_neg, EReal.coe_le_coe_iff] at hinf
      rw [mem_clfFeasibleInputs_iff, clfResidual_def, map_zero, add_zero]
      linarith
    · refine ⟨-(max a 0 / ‖b‖ ^ 2) • b, ?_⟩
      have hb_sq : ‖b‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.2 hb)).ne'
      rw [mem_clfFeasibleInputs_iff, clfResidual_eq_add_inner]
      change a + ⟪b, -(max a 0 / ‖b‖ ^ 2) • b⟫_ℝ ≤ 0
      rw [neg_smul, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ hb_sq]
      linarith [le_max_left a 0]

private lemma norm_sensitivity_pos_of_feasible {f : E → E} {g : E → U →L[ℝ] E} {V σ : E → ℝ}
    {x : E} {u : U} (ha : 0 < clfResidual f g V σ x 0)
    (hu : u ∈ clfFeasibleInputs f g V σ x) :
    0 < ‖clfInputSensitivity g V x‖ := by
  rw [mem_clfFeasibleInputs_iff, clfResidual_eq_add_inner] at hu
  have hneg : clfResidual f g V σ x 0 ≤ -⟪clfInputSensitivity g V x, u⟫_ℝ := by linarith
  have hcs : -⟪clfInputSensitivity g V x, u⟫_ℝ ≤ ‖clfInputSensitivity g V x‖ * ‖u‖ := by
    simpa [inner_neg_right] using real_inner_le_norm (clfInputSensitivity g V x) (-u)
  have hprod : 0 < ‖clfInputSensitivity g V x‖ * ‖u‖ := ha.trans_le (hneg.trans hcs)
  rcases mul_pos_iff.1 hprod with h | h
  · exact h.1
  · exact absurd h.1 (not_lt_of_ge (norm_nonneg _))

theorem minNormControl_mem_clfFeasibleInputs (f : E → E) (g : E → U →L[ℝ] E)
    (V σ : E → ℝ) (x : E) (hne : (clfFeasibleInputs f g V σ x).Nonempty) :
    minNormControl f g V σ x ∈ clfFeasibleInputs f g V σ x := by
  obtain ⟨u₀, hu₀⟩ := hne
  rw [mem_clfFeasibleInputs_iff, clfResidual_eq_add_inner]
  dsimp only [minNormControl, halfSpaceMinNorm]
  set a := clfResidual f g V σ x 0
  set b := clfInputSensitivity g V x
  split_ifs with ha
  · simpa using ha
  · have ha_pos : 0 < a := lt_of_not_ge ha
    have hb_pos : 0 < ‖b‖ := norm_sensitivity_pos_of_feasible ha_pos hu₀
    have hb_sq : ‖b‖ ^ 2 ≠ 0 := (sq_pos_of_pos hb_pos).ne'
    rw [neg_smul, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hb_sq, add_neg_cancel]

theorem inner_minNormControl_sub_nonneg (f : E → E) (g : E → U →L[ℝ] E)
    (V σ : E → ℝ) (x : E) {u : U} (hu : u ∈ clfFeasibleInputs f g V σ x) :
    0 ≤ ⟪minNormControl f g V σ x, u - minNormControl f g V σ x⟫_ℝ := by
  dsimp only [minNormControl, halfSpaceMinNorm]
  set a := clfResidual f g V σ x 0
  set b := clfInputSensitivity g V x
  split_ifs with ha
  · simp
  · have ha_pos : 0 < a := lt_of_not_ge ha
    have hb_pos : 0 < ‖b‖ := norm_sensitivity_pos_of_feasible ha_pos hu
    have hb_sq : ‖b‖ ^ 2 ≠ 0 := (sq_pos_of_pos hb_pos).ne'
    rw [mem_clfFeasibleInputs_iff, clfResidual_eq_add_inner] at hu
    have hcoeff : 0 ≤ a / ‖b‖ ^ 2 := div_nonneg ha_pos.le (sq_nonneg _)
    rw [neg_smul, inner_neg_left, inner_smul_left, starRingEnd_apply, star_trivial,
      inner_sub_right, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hb_sq, sub_neg_eq_add, neg_mul_eq_mul_neg]
    exact mul_nonneg hcoeff (by linarith)

theorem norm_sq_minNormControl_le (f : E → E) (g : E → U →L[ℝ] E)
    (V σ : E → ℝ) (x : E) {u : U} (hu : u ∈ clfFeasibleInputs f g V σ x) :
    ‖minNormControl f g V σ x‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  set uStar := minNormControl f g V σ x
  have hinner : 0 ≤ ⟪uStar, u - uStar⟫_ℝ := inner_minNormControl_sub_nonneg f g V σ x hu
  have hexpand : ‖u‖ ^ 2 = ‖uStar‖ ^ 2 + 2 * ⟪uStar, u - uStar⟫_ℝ + ‖u - uStar‖ ^ 2 := by
    have h1 : u = uStar + (u - uStar) := (add_sub_cancel uStar u).symm
    conv_lhs => rw [h1, norm_add_sq_real]
  linarith [sq_nonneg ‖u - uStar‖]

theorem eq_minNormControl_of_norm_sq_le (f : E → E) (g : E → U →L[ℝ] E)
    (V σ : E → ℝ) (x : E) {u : U} (hu : u ∈ clfFeasibleInputs f g V σ x)
    (hle : ‖u‖ ^ 2 ≤ ‖minNormControl f g V σ x‖ ^ 2) :
    u = minNormControl f g V σ x := by
  set uStar := minNormControl f g V σ x
  have hinner : 0 ≤ ⟪uStar, u - uStar⟫_ℝ := inner_minNormControl_sub_nonneg f g V σ x hu
  have hexpand : ‖u‖ ^ 2 = ‖uStar‖ ^ 2 + 2 * ⟪uStar, u - uStar⟫_ℝ + ‖u - uStar‖ ^ 2 := by
    have h1 : u = uStar + (u - uStar) := (add_sub_cancel uStar u).symm
    conv_lhs => rw [h1, norm_add_sq_real]
  have hsq_nonpos : ‖u - uStar‖ ^ 2 ≤ 0 := by linarith
  have hnorm_zero : ‖u - uStar‖ = 0 := by nlinarith [norm_nonneg (u - uStar)]
  exact sub_eq_zero.1 (norm_eq_zero.1 hnorm_zero)

theorem minNormControl_eq_zero_of_residual_neg (f : E → E) (g : E → U →L[ℝ] E)
    (V σ : E → ℝ) (x : E) (hne : (clfFeasibleInputs f g V σ x).Nonempty)
    (hneg : clfResidual f g V σ x (minNormControl f g V σ x) < 0) :
    minNormControl f g V σ x = 0 := by
  dsimp only [minNormControl, halfSpaceMinNorm]
  split_ifs with ha
  · rfl
  · exfalso
    obtain ⟨u₀, hu₀⟩ := hne
    have ha_pos : 0 < clfResidual f g V σ x 0 := lt_of_not_ge ha
    have hb_pos : 0 < ‖clfInputSensitivity g V x‖ :=
      norm_sensitivity_pos_of_feasible ha_pos hu₀
    have hb_sq : ‖clfInputSensitivity g V x‖ ^ 2 ≠ 0 := (sq_pos_of_pos hb_pos).ne'
    have hzero : clfResidual f g V σ x (minNormControl f g V σ x) = 0 := by
      rw [clfResidual_eq_add_inner]
      dsimp only [minNormControl, halfSpaceMinNorm]
      rw [ite_eq_right_iff.2 (fun h ↦ absurd h ha), neg_smul, inner_neg_right, inner_smul_right,
        real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hb_sq, add_neg_cancel]
    linarith

theorem norm_minNormControl_le (f : E → E) (g : E → U →L[ℝ] E)
    (V σ : E → ℝ) (x : E) {u : U} (hu : u ∈ clfFeasibleInputs f g V σ x) :
    ‖minNormControl f g V σ x‖ ≤ ‖u‖ :=
  (abs_le_of_sq_le_sq' (norm_sq_minNormControl_le f g V σ x hu) (norm_nonneg u)).2

theorem aestronglyMeasurable_minNormControl [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]
    {f : E → E} {g : E → U →L[ℝ] E} {V σ : E → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hV : ContDiff ℝ 1 V) (hσ : Continuous σ)
    (μ : Measure E) :
    AEStronglyMeasurable (minNormControl f g V σ) μ := by
  have hfderiv : Continuous (fderiv ℝ V) := hV.continuous_fderiv one_ne_zero
  have hgrad : Continuous (gradient V) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp hfderiv
  have ha : Continuous (fun x ↦ clfResidual f g V σ x 0) := by
    simp only [clfResidual, map_zero, add_zero]
    exact (hgrad.inner hf).add hσ
  have hb : Continuous (clfInputSensitivity g V) :=
    (InnerProductSpace.toDual ℝ U).symm.continuous.comp (hfderiv.clm_comp hg)
  have hmeas_a : Measurable (fun x ↦ clfResidual f g V σ x 0) := ha.measurable
  have hmeas_b : Measurable (clfInputSensitivity g V) := hb.measurable
  refine Measurable.aestronglyMeasurable ?_
  refine Measurable.ite (measurableSet_le hmeas_a measurable_const) measurable_const ?_
  exact (hmeas_a.div (hmeas_b.norm.pow_const 2)).neg.smul hmeas_b

end MinNormControl

end PaperLib.Dynamics
