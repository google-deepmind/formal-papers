module

public import PaperLib.Analysis.PDE.NavierSlip.Uniqueness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# L² Energy Growth and Time-Derivative Estimates for Periodic Navier-Slip Flows

Period-cell $H^2$-norm congruence on `closedChannelStrip`, global $L^2$-norm continuity in time
and initial-data norm preservation, spatial regularity, periodicity, impermeability, and
incompressibility of $\partial_t u$, pressure-gradient orthogonality against $\partial_t u$, a
quadratic $H^2$ control on $\|\partial_t u\|_{L^2}$, and the linear Grönwall-type $L^2$-energy
growth inequality for global periodic Navier-slip solutions (standard Lean axioms).

## Main declarations

* `PaperLib.NavierSlip.cellH2Norm_eq_of_eqOn`: `IsInChannelH2` equivalence and `cellH2Norm`
  invariance under equality on `closedChannelStrip`.
* `PaperLib.NavierSlip.continuous_cellL2Norm_of_sol`: continuity of
  $t \mapsto \mathrm{cellL2Norm}\, L\, (u(t, \cdot))$ on $[0, \infty)$ and initial-datum
  $L^2$/$H^2$ norm preservation.
* `PaperLib.NavierSlip.contDiffOn_timeDeriv_of_sol`,
  `PaperLib.NavierSlip.isHorizPeriodic_timeDeriv_of_sol`,
  `PaperLib.NavierSlip.impermeable_timeDeriv_of_sol`,
  `PaperLib.NavierSlip.isClassicalDivergenceFreeOn_timeDeriv_of_sol`: spatial $C^1$ regularity,
  horizontal $2\pi L$-periodicity, impermeability, and classical divergence-freeness of
  $\partial_t u(t, \cdot)$ for $t > 0$.
* `PaperLib.NavierSlip.periodicCell_inner_gradient_timeDeriv_eq_zero`: period-cell orthogonality of
  $\nabla q$ and $\partial_t u$ for $t > 0$.
* `PaperLib.NavierSlip.cellL2Norm_timeDeriv_le_of_sol`: uniform $L^2$ bound on
  $\partial_t u(t, \cdot)$ in terms of $\|u(t, \cdot)\|_{H^2} + \|u(t, \cdot)\|_{H^2}^2$.
* `PaperLib.NavierSlip.cellL2Norm_le_add_integral_of_sol`: integral $L^2$ energy growth inequality
  $\|u(t)\|_{L^2} \le \|u_0\|_{L^2} + C_E \int_0^t \|u(s)\|_{L^2}\,ds$ for all $t \ge 0$.

## References

* S. Ding, Q. Li, and Z. Xin, *Stability analysis for the incompressible Navier–Stokes equations
  with Navier boundary conditions*, J. Math. Fluid Mech. **20** (2018), no. 2, 603–629.
* Tien-Tai Nguyen, *A nonlinear instability result to the Navier-Stokes equations with Navier
  slip boundary conditions*, arXiv:2512.23946 (2025) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open NavierSlip

namespace PaperLib.NavierSlip

open Filter InnerProductSpace Laplacian MeasureTheory Set TopologicalSpace
open TauCeti TauCeti.PDE TauCeti.PDE.ChannelStokes
open scoped ContDiff ENNReal InnerProductSpace Gradient Topology

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev e₀ : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private abbrev e₁ : E2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-! ### Channel-strip congruence and time-continuity of L² norms -/

private theorem cellL2Norm_eq_of_eqOn {L : ℝ} {v w : E2 → E2}
    (hvw : EqOn v w closedChannelStrip) : cellL2Norm L v = cellL2Norm L w := by
  have hsq : cellL2NormSq L v = cellL2NormSq L w := by
    simp only [cellL2NormSq_apply]
    refine intervalIntegral.integral_congr fun x₁ _ ↦
      intervalIntegral.integral_congr fun x₂ hx₂ ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx₂
    rw [hvw (mem_closedChannelStrip_iff.2 (by simpa [pt2_apply_one] using hx₂))]
  rw [cellL2Norm_apply, cellL2Norm_apply, hsq]

/-- Equality of two vector fields on `closedChannelStrip` preserves local $H^2$ membership
`IsInChannelH2` and the period-cell $H^2$ norm `cellH2Norm L`. -/
theorem cellH2Norm_eq_of_eqOn {L : ℝ}
    {v w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hvw : EqOn v w closedChannelStrip) :
    (IsInChannelH2 v ↔ IsInChannelH2 w) ∧ cellH2Norm L v = cellH2Norm L w := by
  have hae (i : Fin 2) :
      (fun x ↦ v x i) =ᵐ[volume.restrict (channelStrip : Set E2)] (fun x ↦ w x i) :=
    (ae_restrict_iff' measurableSet_channelStrip).2
      (Filter.Eventually.of_forall fun x hx ↦
        congrArg (· i) (hvw (channelStrip_subset_closedChannelStrip hx)))
  have hiff : IsInChannelH2 v ↔ IsInChannelH2 w :=
    ⟨fun hv ↦ isInChannelH2_iff.2 fun i ↦ (isInChannelH2_iff.1 hv i).congr_ae (hae i),
      fun hw ↦ isInChannelH2_iff.2 fun i ↦ (isInChannelH2_iff.1 hw i).congr_ae (hae i).symm⟩
  refine ⟨hiff, ?_⟩
  by_cases hv : IsInChannelH2 v
  · have hw : IsInChannelH2 w := hiff.1 hv
    have hvec : cellH2Vec L hv = cellH2Vec L hw := by
      ext i; simp only [cellH2Vec_apply]
      exact sliceWkp_congr_ae _ _ (hae i) 0 (2 * Real.pi * L)
    rw [cellH2Norm_of_isInChannelH2 L hv, cellH2Norm_of_isInChannelH2 L hw, hvec]
  · have hnw : ¬ IsInChannelH2 w := fun hw ↦ hv (hiff.2 hw)
    rw [cellH2Norm_of_not_isInChannelH2 L hv, cellH2Norm_of_not_isInChannelH2 L hnw]

private theorem integrable_norm_sq_of_memLp {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {f : α → F} (hf : MemLp f 2 μ) :
    Integrable (fun x ↦ ‖f x‖ ^ 2) μ := by
  simpa using hf.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top

private theorem cellL2NormSq_eq_sum_norm_value_sq {L : ℝ} (hL : 0 ≤ L) {v : E2 → E2}
    (hv : IsInChannelH2 v) :
    cellL2NormSq L v = ∑ i : Fin 2, ‖Wkp.value 2 (cellH2Vec L hv i)‖ ^ 2 := by
  let μL := volume.restrict (periodicCell L : Set E2)
  have hi_ae (i : Fin 2) :
      (fun x ↦ (Wkp.value 2 (cellH2Vec L hv i) x) ^ 2) =ᵐ[μL] fun x ↦ (v x i) ^ 2 := by
    filter_upwards [value_sliceWkp_ae (isInChannelH2_iff.1 hv i) 0 (2 * Real.pi * L)] with x hx
    rw [cellH2Vec_apply, hx]
  have hi_int (i : Fin 2) : Integrable (fun x ↦ (v x i) ^ 2) μL :=
    (integrable_norm_sq_of_memLp (Lp.memLp (Wkp.value 2 (cellH2Vec L hv i)))).congr
      (by filter_upwards [hi_ae i] with x hx; simpa [Real.norm_eq_abs, sq_abs] using hx)
  have hnorm_eq : (fun x ↦ ‖v x‖ ^ 2) = fun x ↦ (v x 0) ^ 2 + (v x 1) ^ 2 := by
    ext x; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have htot_int : IntegrableOn (fun x ↦ ‖v x‖ ^ 2) (periodicCell L : Set _) volume := by
    rw [IntegrableOn, hnorm_eq]; exact (hi_int 0).add (hi_int 1)
  rw [cellL2NormSq_apply, ← (setIntegral_channelSlice_eq_iterated (c := 0) (d := 2 * Real.pi * L)
    (by positivity) htot_int).1]
  change (∫ x, ‖v x‖ ^ 2 ∂μL) = _
  rw [hnorm_eq, integral_add (hi_int 0) (hi_int 1), Fin.sum_univ_two]
  have hterm (i : Fin 2) : ∫ x, (v x i) ^ 2 ∂μL = ‖Wkp.value 2 (cellH2Vec L hv i)‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (Wkp.value 2 (cellH2Vec L hv i))]
    exact integral_congr_ae
      (by filter_upwards [hi_ae i] with x hx; simpa [Real.norm_eq_abs, sq_abs] using hx.symm)
  rw [hterm 0, hterm 1]

/-- For every global periodic Navier-slip solution `(u, q)` with `0 < L`, the period-cell $L^2$
norm $t \mapsto \mathrm{cellL2Norm}\, L\, (u(t, \cdot))$ is continuous on `[0, ∞)` and agrees
at `t = 0` with both the $L^2$ and $H^2$ norms of `u₀`. -/
theorem continuous_cellL2Norm_of_sol {L μ : ℝ} (hL : 0 < L) {Ξ : ℝ × ℝ}
    {u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {q : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsGlobalPeriodicNavierSlipSolution L μ Ξ u₀ u q) :
    Continuous (fun t : Set.Ici (0 : ℝ) ↦ cellL2Norm L (fun x ↦ u (t.val, x))) ∧
      cellL2Norm L (fun x ↦ u (0, x)) = cellL2Norm L u₀ ∧
      cellH2Norm L (fun x ↦ u (0, x)) = cellH2Norm L u₀ := by
  obtain ⟨hu0, _, _, _, _, ⟨hH2, hcont⟩⟩ := isGlobalPeriodicNavierSlipSolution_iff.1 hsol
  refine ⟨?_, cellL2Norm_eq_of_eqOn hu0, (cellH2Norm_eq_of_eqOn hu0).2⟩
  have heq : (fun t : Set.Ici (0 : ℝ) ↦ cellL2Norm L (fun x ↦ u (t.val, x))) =
      fun t ↦ Real.sqrt (‖Wkp.valueL 2 (cellH2Vec L (hH2 t) 0)‖ ^ 2 +
        ‖Wkp.valueL 2 (cellH2Vec L (hH2 t) 1)‖ ^ 2) :=
    funext fun t ↦ by
      rw [cellL2Norm_apply, cellL2NormSq_eq_sum_norm_value_sq hL.le (hH2 t), Fin.sum_univ_two,
        Wkp.valueL_apply 2, Wkp.valueL_apply 2]
  rw [heq]
  exact (((((Wkp.valueL 2).continuous.comp ((continuous_apply 0).comp hcont)).norm.pow 2).add
    (((Wkp.valueL 2).continuous.comp ((continuous_apply 1).comp hcont)).norm.pow 2))).sqrt

/-! ### Spatial properties of the time derivative for `t > 0` -/

private theorem timeDeriv_eq_fderiv {U : Set E2} (hU : IsOpen U) {u : ℝ × E2 → E2}
    (hu : ContDiffOn ℝ 2 u (Set.Ioi (0 : ℝ) ×ˢ U)) {t : ℝ} (ht : 0 < t) {x : E2}
    (hx : x ∈ U) :
    deriv (fun s ↦ u (s, x)) t = fderiv ℝ u (t, x) (1, 0) := by
  have hdf : DifferentiableAt ℝ u (t, x) :=
    ((hu.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
      ((isOpen_Ioi.prod hU).mem_nhds ⟨ht, hx⟩)
  exact (hdf.hasFDerivAt.comp t (hasFDerivAt_prodMk_left t x)).hasDerivAt.deriv.trans (by simp)

/-- Spatial $C^1$ regularity of the time derivative $\partial_t u(t, \cdot)$ on `U` for any
`t > 0`. -/
theorem contDiffOn_timeDeriv_of_sol {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffOn ℝ 2 u (Set.Ioi (0 : ℝ) ×ˢ U)) {t : ℝ} (ht : 0 < t) :
    ContDiffOn ℝ 1 (fun x ↦ deriv (fun s ↦ u (s, x)) t) U := by
  have hf : ContDiffOn ℝ 1 (fderiv ℝ u) (Set.Ioi (0 : ℝ) ×ˢ U) :=
    hu.fderiv_of_isOpen (isOpen_Ioi.prod hU) (le_refl _ : ((1 : ℕ∞ω) + 1) ≤ 2)
  have hmap : ContDiffOn ℝ 1 (fun x : E2 ↦ fderiv ℝ u (t, x) (1, 0)) U :=
    (hf.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx ↦ ⟨ht, hx⟩).clm_apply
      contDiffOn_const
  exact hmap.congr fun x hx ↦ timeDeriv_eq_fderiv hU hu ht hx

/-- Horizontal $2\pi L$-periodicity of the time derivative $\partial_t u(t, \cdot)$ for `t > 0`. -/
theorem isHorizPeriodic_timeDeriv_of_sol {L μ : ℝ} {Ξ : ℝ × ℝ}
    {u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {q : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsGlobalPeriodicNavierSlipSolution L μ Ξ u₀ u q) {t : ℝ} (ht : 0 < t) :
    IsHorizPeriodic L (fun x ↦ deriv (fun s ↦ u (s, x)) t) := by
  have hbc := (isGlobalPeriodicNavierSlipSolution_iff.1 hsol).2.2.1
  rw [isHorizPeriodic_iff]; intro x₁ x₂
  have hev : (fun s ↦ u (s, pt2 (x₁ + 2 * Real.pi * L) x₂)) =ᶠ[𝓝 t]
      fun s ↦ u (s, pt2 x₁ x₂) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact (isHorizPeriodic_iff.1 (isNavierSlipVelocity_iff.1 (hbc s hs.le)).1) x₁ x₂
  exact hev.deriv_eq

/-- Impermeability of the time derivative $\partial_t u(t, \cdot)$ along $x_2 = \pm 1$ for
`t > 0`. -/
theorem impermeable_timeDeriv_of_sol {L μ : ℝ} {Ξ : ℝ × ℝ}
    {u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {q : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsGlobalPeriodicNavierSlipSolution L μ Ξ u₀ u q) {t : ℝ} (ht : 0 < t) :
    ∀ x₁ : ℝ,
      deriv (fun s ↦ u (s, pt2 x₁ 1)) t 1 = 0 ∧
        deriv (fun s ↦ u (s, pt2 x₁ (-1))) t 1 = 0 := by
  obtain ⟨_, _, hbc, _, ⟨U, hU, hstrip, hu, _⟩, _⟩ := isGlobalPeriodicNavierSlipSolution_iff.1 hsol
  have hside (x₁ y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1)
      (hy0 : ∀ s ∈ Set.Ioi (0 : ℝ), u (s, pt2 x₁ y) 1 = 0) :
      deriv (fun s ↦ u (s, pt2 x₁ y)) t 1 = 0 := by
    have hmem : (t, pt2 x₁ y) ∈ Set.Ioi (0 : ℝ) ×ˢ U :=
      ⟨ht, hstrip (mem_closedChannelStrip_iff.2 (by simpa using hy))⟩
    have hda : DifferentiableAt ℝ (fun s ↦ u (s, pt2 x₁ y)) t :=
      (((hu.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
        ((isOpen_Ioi.prod hU).mem_nhds hmem)).comp t
        (hasFDerivAt_prodMk_left t (pt2 x₁ y)).differentiableAt
    have hd1 : HasDerivAt (fun s ↦ u (s, pt2 x₁ y) 1) (deriv (fun s ↦ u (s, pt2 x₁ y)) t 1) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt t hda.hasDerivAt
    have hev : (fun s ↦ u (s, pt2 x₁ y) 1) =ᶠ[𝓝 t] 0 := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs; exact hy0 s hs
    rw [← hd1.deriv, hev.deriv_eq]; simp
  intro x₁
  exact ⟨hside x₁ 1 ⟨by norm_num, le_rfl⟩ fun s hs ↦ ((isNavierSlipVelocity_iff.1
      (hbc s hs.le)).2 x₁).1,
    hside x₁ (-1) ⟨le_rfl, by norm_num⟩ fun s hs ↦ ((isNavierSlipVelocity_iff.1
      (hbc s hs.le)).2 x₁).2.1⟩

/-- Classical divergence-freeness of the time derivative $\partial_t u(t, \cdot)$ on
`channelStrip` for `t > 0`. -/
theorem isClassicalDivergenceFreeOn_timeDeriv_of_sol {L μ : ℝ} {Ξ : ℝ × ℝ}
    {u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {q : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsGlobalPeriodicNavierSlipSolution L μ Ξ u₀ u q) {t : ℝ} (ht : 0 < t) :
    IsClassicalDivergenceFreeOn channelStrip (fun x ↦ deriv (fun s ↦ u (s, x)) t) := by
  obtain ⟨_, hns, _, _, ⟨U, hU, hstrip, hu, _⟩, _⟩ := isGlobalPeriodicNavierSlipSolution_iff.1 hsol
  refine isClassicalDivergenceFreeOn_iff.2
    ⟨((contDiffOn_timeDeriv_of_sol hU hu ht).differentiableOn one_ne_zero).mono
        (channelStrip_subset_closedChannelStrip.trans hstrip), fun x hx ↦ ?_⟩
  have hxU : x ∈ U := hstrip (channelStrip_subset_closedChannelStrip hx)
  have htx : (t, x) ∈ Set.Ioi (0 : ℝ) ×ˢ U := ⟨ht, hxU⟩
  have hcd_tx : ContDiffAt ℝ 2 u (t, x) := hu.contDiffAt ((isOpen_Ioi.prod hU).mem_nhds htx)
  have hcomm (v : E2) :
      fderiv ℝ (fun y ↦ deriv (fun s ↦ u (s, y)) t) x v =
        deriv (fun s ↦ fderiv ℝ (fun y ↦ u (s, y)) x v) t := by
    have heq_x : (fun y ↦ deriv (fun s ↦ u (s, y)) t) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ u (t, y) (1, 0) := by
      filter_upwards [hU.mem_nhds hxU] with y hy; exact timeDeriv_eq_fderiv hU hu ht hy
    rw [heq_x.fderiv_eq]
    have hF_diff : DifferentiableAt ℝ (fun q : ℝ × E2 ↦ fderiv ℝ u q (1, 0)) (t, x) :=
      ((hcd_tx.fderiv_right (by norm_num : ((1 : ℕ∞ω) + 1) ≤ 2)).clm_apply
        contDiffAt_const).differentiableAt one_ne_zero
    have hG_diff : DifferentiableAt ℝ (fun q : ℝ × E2 ↦ fderiv ℝ u q (0, v)) (t, x) :=
      ((hcd_tx.fderiv_right (by norm_num : ((1 : ℕ∞ω) + 1) ≤ 2)).clm_apply
        contDiffAt_const).differentiableAt one_ne_zero
    have h1 : fderiv ℝ (fun y ↦ fderiv ℝ u (t, y) (1, 0)) x v =
        fderiv ℝ (fun q : ℝ × E2 ↦ fderiv ℝ u q (1, 0)) (t, x) (0, v) := by
      have hc := (hF_diff.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv
      exact (DFunLike.congr_fun hc v).trans (by simp)
    have h2 : fderiv ℝ (fun q : ℝ × E2 ↦ fderiv ℝ u q (0, v)) (t, x) (1, 0) =
        deriv (fun s ↦ fderiv ℝ u (s, x) (0, v)) t := by
      have hc := (hG_diff.hasFDerivAt.comp t (hasFDerivAt_prodMk_left t x)).hasDerivAt
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply] using hc.deriv.symm
    have h3 : (fun s ↦ fderiv ℝ u (s, x) (0, v)) =ᶠ[𝓝 t]
        fun s ↦ fderiv ℝ (fun y ↦ u (s, y)) x v := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      have hmem : (s, x) ∈ Set.Ioi (0 : ℝ) ×ˢ U := ⟨hs, hxU⟩
      have hdu := ((hu.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
        ((isOpen_Ioi.prod hU).mem_nhds hmem)
      have hc := DFunLike.congr_fun
        (hdu.hasFDerivAt.comp x (hasFDerivAt_prodMk_right s x)).fderiv v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at hc
      exact hc.symm
    rw [h1, fderiv_fderiv_apply_comm hcd_tx (by simp [minSmoothness_of_isRCLikeNormedField]),
      h2, h3.deriv_eq]
  have hG_diff_pt (j : Fin 2) :
      DifferentiableAt ℝ (fun q : ℝ × E2 ↦ fderiv ℝ u q (0, EuclideanSpace.single j 1)) (t, x) :=
    ((hcd_tx.fderiv_right (by norm_num : ((1 : ℕ∞ω) + 1) ≤ 2)).clm_apply
      contDiffAt_const).differentiableAt one_ne_zero
  have hd_pair : DifferentiableAt ℝ (fun s : ℝ ↦ (s, x)) t :=
    (hasFDerivAt_prodMk_left t x).differentiableAt
  have hG_s (j : Fin 2) :
      DifferentiableAt ℝ (fun s ↦ fderiv ℝ u (s, x) (0, EuclideanSpace.single j 1)) t := by
    change DifferentiableAt ℝ
      ((fun q : ℝ × E2 ↦ fderiv ℝ u q (0, EuclideanSpace.single j 1)) ∘ fun s ↦ (s, x)) t
    exact (hG_diff_pt j).comp t hd_pair
  have hev_j (j : Fin 2) : (fun s ↦ fderiv ℝ u (s, x) (0, EuclideanSpace.single j 1)) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℝ (fun y ↦ u (s, y)) x (EuclideanSpace.single j 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    have hmem : (s, x) ∈ Set.Ioi (0 : ℝ) ×ˢ U := ⟨hs, hxU⟩
    have hdu := ((hu.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
      ((isOpen_Ioi.prod hU).mem_nhds hmem)
    have hc := DFunLike.congr_fun
      (hdu.hasFDerivAt.comp x (hasFDerivAt_prodMk_right s x)).fderiv
      (EuclideanSpace.single j (1 : ℝ))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at hc
    exact hc.symm
  have hcomp_diff (j : Fin 2) :
      DifferentiableAt ℝ (fun s ↦ (fderiv ℝ (fun y ↦ u (s, y)) x (EuclideanSpace.single j 1)) j)
        t :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp t
      ((hG_s j).congr_of_eventuallyEq (hev_j j).symm)
  have hcomp_deriv (j : Fin 2) :
      (deriv (fun s ↦ fderiv ℝ (fun y ↦ u (s, y)) x (EuclideanSpace.single j 1)) t) j =
        deriv (fun s ↦ (fderiv ℝ (fun y ↦ u (s, y)) x (EuclideanSpace.single j 1)) j) t :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t
      ((hG_s j).congr_of_eventuallyEq (hev_j j).symm).hasDerivAt).deriv.symm
  have hsum0 : (fun s ↦ (fderiv ℝ (fun y ↦ u (s, y)) x e₀) 0 +
      (fderiv ℝ (fun y ↦ u (s, y)) x e₁) 1) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    have hds := ((isClassicalNavierStokesOn_iff.1 hns) s hs).2.1.pointwiseDiv_eq_zero hx
    rwa [pointwiseDiv_eq_coord_sum] at hds
  rw [pointwiseDiv_eq_coord_sum, hcomm e₀, hcomm e₁, hcomp_deriv 0, hcomp_deriv 1]
  have hadd := deriv_add (hcomp_diff 0) (hcomp_diff 1)
  rw [← hadd, show (fun s ↦ (fderiv ℝ (fun y ↦ u (s, y)) x e₀) 0) +
    (fun s ↦ (fderiv ℝ (fun y ↦ u (s, y)) x e₁) 1) =
    fun s ↦ (fderiv ℝ (fun y ↦ u (s, y)) x e₀) 0 +
      (fderiv ℝ (fun y ↦ u (s, y)) x e₁) 1 from rfl, hsum0.deriv_eq, deriv_const]

/-! ### Pressure-gradient orthogonality and L² bound on the time derivative -/

/-- Period-cell orthogonality between the pressure gradient $\nabla q(t, \cdot)$ and the time
derivative $\partial_t u(t, \cdot)$ for every `t > 0`. -/
theorem periodicCell_inner_gradient_timeDeriv_eq_zero {L μ : ℝ} (hL : 0 < L) {Ξ : ℝ × ℝ}
    {u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {q : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsGlobalPeriodicNavierSlipSolution L μ Ξ u₀ u q) {t : ℝ} (ht : 0 < t) :
    ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
      ⟪∇ (fun x ↦ q (t, x)) (pt2 x₁ x₂),
        deriv (fun s ↦ u (s, pt2 x₁ x₂)) t⟫_ℝ = 0 := by
  obtain ⟨_, _, _, hperq, ⟨U, hU, hstrip, hu_cd, hq_cd⟩, _⟩ :=
    isGlobalPeriodicNavierSlipSolution_iff.1 hsol
  let ut (x : E2) : E2 := deriv (fun s ↦ u (s, x)) t
  let qt (x : E2) : ℝ := q (t, x)
  have hut_cd : ContDiffOn ℝ 1 ut U := contDiffOn_timeDeriv_of_sol hU hu_cd ht
  have hut_per : IsHorizPeriodic L ut := isHorizPeriodic_timeDeriv_of_sol hsol ht
  have hut_imp := impermeable_timeDeriv_of_sol hsol ht
  have hut_div := isClassicalDivergenceFreeOn_timeDeriv_of_sol hsol ht
  have hqt_cd : ContDiffOn ℝ 1 qt U :=
    hq_cd.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx ↦ ⟨ht, hx⟩)
  have hqt_per : IsHorizPeriodic L qt := hperq t ht
  let F (x : E2) : E2 := qt x • ut x
  have hF_cd : ContDiffOn ℝ 1 F U := hqt_cd.smul hut_cd
  have hF_per : IsHorizPeriodic L F := isHorizPeriodic_iff.2 fun x₁ x₂ ↦ by
    simp only [F, isHorizPeriodic_iff.1 hqt_per x₁ x₂, isHorizPeriodic_iff.1 hut_per x₁ x₂]
  have hdiv := periodicCell_integral_div_eq hL.le hU hstrip hF_cd hF_per
  have hbd0 : (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), (F (pt2 x₁ 1) 1 - F (pt2 x₁ (-1)) 1)) = 0 := by
    refine (intervalIntegral.integral_congr fun x₁ _ ↦ ?_).trans intervalIntegral.integral_zero
    dsimp [F, ut]; rw [(hut_imp x₁).1, (hut_imp x₁).2]; simp
  rw [hbd0] at hdiv
  have hpt : ∀ x ∈ (periodicCell L : Set E2),
      (fderiv ℝ F x e₀) 0 + (fderiv ℝ F x e₁) 1 = ⟪∇ qt x, ut x⟫_ℝ := by
    intro x hx
    have hx_cs : x ∈ (channelStrip : Set E2) :=
      channelSlice_subset_channelStrip 0 (2 * Real.pi * L) hx
    have hxU := hstrip (channelStrip_subset_closedChannelStrip hx_cs)
    have hdq := (hqt_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hxU)
    have hdu := (hut_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hxU)
    have hfd : fderiv ℝ F x = qt x • fderiv ℝ ut x + (fderiv ℝ qt x).smulRight (ut x) :=
      (hdq.hasFDerivAt.smul hdu.hasFDerivAt).fderiv
    have hdiv0 : (fderiv ℝ ut x e₀) 0 + (fderiv ℝ ut x e₁) 1 = 0 := by
      simpa only [pointwiseDiv_eq_coord_sum] using hut_div.pointwiseDiv_eq_zero hx_cs
    have hgrad : ⟪∇ qt x, ut x⟫_ℝ = fderiv ℝ qt x e₀ * ut x 0 + fderiv ℝ qt x e₁ * ut x 1 := by
      rw [inner_gradient_left, show ut x = ut x 0 • e₀ + ut x 1 • e₁ by ext k; fin_cases k <;> simp]
      simp [smul_eq_mul, mul_comm]
    rw [hfd, hgrad]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination qt x * hdiv0
  have hcF : ContinuousOn (fun x ↦ (fderiv ℝ F x e₀) 0 + (fderiv ℝ F x e₁) 1)
      closedChannelStrip :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
      ((hF_cd.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn
      ((hF_cd.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const))).mono hstrip
  have hcG : ContinuousOn (fun x ↦ ⟪∇ qt x, ut x⟫_ℝ) closedChannelStrip :=
    (((InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
      (hqt_cd.continuousOn_fderiv_of_isOpen hU le_rfl)).inner hut_cd.continuousOn).mono hstrip
  have hiF := integrableOn_periodicCell_of_continuousOn L hcF
  have hiG := integrableOn_periodicCell_of_continuousOn L hcG
  rw [← (setIntegral_channelSlice_eq_iterated (c := 0) (d := 2 * Real.pi * L)
    (by positivity) hiF).1] at hdiv
  rw [← (setIntegral_channelSlice_eq_iterated (c := 0) (d := 2 * Real.pi * L)
    (by positivity) hiG).1, ← setIntegral_congr_fun (measurableSet_channelSlice _ _) hpt]
  exact hdiv

private theorem cellL2Norm_laplacian_le_of_contDiffOn {L : ℝ} (hL : 0 ≤ L) {U : Set E2}
    (hU : IsOpen U) (hstrip : closedChannelStrip ⊆ U) {v : E2 → E2}
    (hv_cd : ContDiffOn ℝ 2 v U) :
    cellL2Norm L (Δ v) ≤ 2 * Real.sqrt 2 * cellH2Norm L v := by
  have hv_h2 := isInChannelH2_of_contDiffOn hU hstrip hv_cd
  let μL := volume.restrict (periodicCell L : Set E2)
  have hv_cell (i : Fin 2) : ContDiffOn ℝ 2 (fun z ↦ v z i) (periodicCell L : Set _) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hv_cd).mono
      ((periodicCell_subset_closedChannelStrip L).trans hstrip)
  have hv_ae (i : Fin 2) :
      (Wkp.value 2 (cellH2Vec L hv_h2 i) : E2 → ℝ) =ᵐ[μL] fun z ↦ v z i :=
    cellH2Vec_apply L hv_h2 i ▸
      value_sliceWkp_ae (isInChannelH2_iff.1 hv_h2 i) 0 (2 * Real.pi * L)
  have hv_memLp (i : Fin 2) := Wkp.memLp_iteratedFDeriv_of_contDiffOn 2
    (cellH2Vec L hv_h2 i) (hv_cell i) (hv_ae i) 2 le_rfl
  have hv_fd := hv_cd.fderiv_of_isOpen hU (le_refl _ : ((1 : ℕ∞ω) + 1) ≤ 2)
  have hΔ_int : Integrable (fun x ↦ ‖Δ v x‖ ^ 2) μL :=
    integrableOn_periodicCell_of_continuousOn L
      (((continuousOn_laplacian_of_contDiffOn hU hv_fd).norm.pow 2).mono hstrip)
  have hpt : ∀ x ∈ (periodicCell L : Set E2), ‖Δ v x‖ ^ 2 ≤
      4 * (‖iteratedFDeriv ℝ 2 (fun z ↦ v z 0) x‖ ^ 2 +
        ‖iteratedFDeriv ℝ 2 (fun z ↦ v z 1) x‖ ^ 2) := fun x hx ↦ by
    have hxU := hstrip (periodicCell_subset_closedChannelStrip L hx)
    have hlap := laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ)
      ((hv_fd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hxU))
    have hcomp (i : Fin 2) :
        |(Δ v x) i| ≤ ∑ _k : Fin 2, ‖iteratedFDeriv ℝ 2 (fun z ↦ v z i) x‖ := by
      rw [hlap, Fin.sum_univ_two, PiLp.add_apply]
      simp only [EuclideanSpace.basisFun_apply]
      have hterm (k : Fin 2) :
          |(fderiv ℝ (fun y ↦ fderiv ℝ v y (EuclideanSpace.single k 1)) x
            (EuclideanSpace.single k 1)) i| ≤ ‖iteratedFDeriv ℝ 2 (fun z ↦ v z i) x‖ := by
        let vi : E2 → ℝ := fun z ↦ v z i
        have hev : (fun y ↦ fderiv ℝ vi y (EuclideanSpace.single k 1)) =ᶠ[𝓝 x]
            fun y ↦ (fderiv ℝ v y (EuclideanSpace.single k 1)) i := by
          filter_upwards [hU.mem_nhds hxU] with y hy
          have hdv := ((hv_cd.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
            (hU.mem_nhds hy)
          exact DFunLike.congr_fun
            ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp y hdv.hasFDerivAt).fderiv _
        have hvi_fd : DifferentiableAt ℝ (fderiv ℝ vi) x :=
          (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hv_cd).fderiv_of_isOpen hU
            (le_refl _ : ((1 : ℕ∞ω) + 1) ≤ 2)).differentiableOn one_ne_zero |>.differentiableAt
            (hU.mem_nhds hxU)
        have hproj : (fderiv ℝ (fun y ↦ fderiv ℝ v y (EuclideanSpace.single k 1)) x
            (EuclideanSpace.single k 1)) i =
            fderiv ℝ (fun y ↦ fderiv ℝ vi y (EuclideanSpace.single k 1)) x
              (EuclideanSpace.single k 1) := by
          have hfd_y : DifferentiableAt ℝ
              (fun y ↦ fderiv ℝ v y (EuclideanSpace.single k 1)) x :=
            (hv_fd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hxU) |>.clm_apply
              (differentiableAt_const _)
          have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
            hfd_y.hasFDerivAt).fderiv
          have h1' := DFunLike.congr_fun h1 (EuclideanSpace.single k 1)
          change fderiv ℝ (fun y ↦ (fderiv ℝ v y (EuclideanSpace.single k 1)) i) x
              (EuclideanSpace.single k 1) =
            (fderiv ℝ (fun y ↦ fderiv ℝ v y (EuclideanSpace.single k 1)) x
              (EuclideanSpace.single k 1)) i at h1'
          rw [← h1']
          have hfe : fderiv ℝ (fun y ↦ (fderiv ℝ v y (EuclideanSpace.single k 1)) i) x =
              fderiv ℝ (fun y ↦ fderiv ℝ vi y (EuclideanSpace.single k 1)) x :=
            hev.symm.fderiv_eq
          exact DFunLike.congr_fun hfe (EuclideanSpace.single k (1 : ℝ))
        rw [hproj, fderiv_clm_apply hvi_fd (differentiableAt_const _), fderiv_const_apply]
        simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
        have hit := iteratedFDeriv_two_apply (𝕜 := ℝ) (f := vi) x
          ![EuclideanSpace.single k (1 : ℝ), EuclideanSpace.single k (1 : ℝ)]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hit
        rw [← hit]
        have hle := (iteratedFDeriv ℝ 2 vi x).le_opNorm ![EuclideanSpace.single k (1 : ℝ),
          EuclideanSpace.single k (1 : ℝ)]
        have hprod : (∏ m : Fin 2, ‖![EuclideanSpace.single k (1 : ℝ),
            EuclideanSpace.single k (1 : ℝ)] m‖) = 1 := by
          rw [Fin.prod_univ_two]; simp [PiLp.norm_single]
        rwa [hprod, mul_one, Real.norm_eq_abs] at hle
      simpa only [Fin.sum_univ_two] using
        (abs_add_le _ _).trans (add_le_add (hterm 0) (hterm 1))
    have h0 := hcomp 0; have h1 := hcomp 1
    simp only [Fin.sum_univ_two, ← two_mul] at h0 h1
    have hs0 : ((Δ v x) 0) ^ 2 ≤ 4 * ‖iteratedFDeriv ℝ 2 (fun z ↦ v z 0) x‖ ^ 2 := by
      rw [← sq_abs ((Δ v x) 0)]
      have hsq := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 h0
      linarith [hsq, show (2 * ‖iteratedFDeriv ℝ 2 (fun z ↦ v z 0) x‖) ^ 2 =
        4 * ‖iteratedFDeriv ℝ 2 (fun z ↦ v z 0) x‖ ^ 2 by ring]
    have hs1 : ((Δ v x) 1) ^ 2 ≤ 4 * ‖iteratedFDeriv ℝ 2 (fun z ↦ v z 1) x‖ ^ 2 := by
      rw [← sq_abs ((Δ v x) 1)]
      have hsq := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 h1
      linarith [hsq, show (2 * ‖iteratedFDeriv ℝ 2 (fun z ↦ v z 1) x‖) ^ 2 =
        4 * ‖iteratedFDeriv ℝ 2 (fun z ↦ v z 1) x‖ ^ 2 by ring]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    linarith [hs0, hs1]
  have htoLp_le (i : Fin 2) : ‖(hv_memLp i).toLp _‖ ^ 2 ≤ (cellH2Norm L v) ^ 2 := by
    rw [Lp.norm_eq_lpNorm_of_ae_eq (MemLp.coeFn_toLp (hv_memLp i))]
    exact (sq_le_sq₀ lpNorm_nonneg (cellH2Norm_nonneg L v)).2
      ((Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn 2 (cellH2Vec L hv_h2 i) (hv_cell i) (hv_ae i) 2
        le_rfl).trans ((norm_le_pi_norm (cellH2Vec L hv_h2) i).trans
          (cellH2Norm_of_isInChannelH2 L hv_h2).symm.le))
  have hi_v (i : Fin 2) := integrable_norm_sq_of_memLp (hv_memLp i)
  have hsq_le : cellL2NormSq L (Δ v) ≤ 8 * (cellH2Norm L v) ^ 2 := by
    rw [cellL2NormSq_apply, ← (setIntegral_channelSlice_eq_iterated (c := 0) (d := 2 * Real.pi * L)
      (by positivity) hΔ_int).1]
    refine (integral_mono_ae hΔ_int (((hi_v 0).add (hi_v 1)).const_mul 4)
      ((ae_restrict_iff' (periodicCell L).isOpen.measurableSet).2
        (Filter.Eventually.of_forall hpt))).trans ?_
    rw [integral_const_mul]; simp only [Pi.add_apply]
    rw [integral_add (hi_v 0) (hi_v 1), ← MemLp.norm_toLp_sq (hv_memLp 0),
      ← MemLp.norm_toLp_sq (hv_memLp 1)]
    nlinarith [htoLp_le 0, htoLp_le 1]
  rw [cellL2Norm_apply]
  refine (Real.sqrt_le_sqrt (by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; linarith :
    cellL2NormSq L (Δ v) ≤ (2 * Real.sqrt 2 * cellH2Norm L v) ^ 2)).trans_eq
    (Real.sqrt_sq (mul_nonneg (by positivity) (cellH2Norm_nonneg L v)))

private theorem cellL2Norm_le_of_sq_eq_inner {L : ℝ} (hL : 0 ≤ L) {f g : E2 → E2}
    (hf : ContinuousOn f closedChannelStrip) (hg : ContinuousOn g closedChannelStrip)
    (heq : cellL2NormSq L f =
      ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪g (pt2 x₁ x₂), f (pt2 x₁ x₂)⟫_ℝ) :
    cellL2Norm L f ≤ cellL2Norm L g := by
  set r := cellL2Norm L f; set s := cellL2Norm L g
  have hr_nn : 0 ≤ r := cellL2Norm_nonneg L f
  have hs_nn : 0 ≤ s := cellL2Norm_nonneg L g
  by_cases hr0 : r = 0
  · rw [hr0]; exact hs_nn
  have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
  have hsq_r : r ^ 2 = cellL2NormSq L f := by
    rw [show r = Real.sqrt (cellL2NormSq L f) from cellL2Norm_apply L f]
    exact Real.sq_sqrt (cellL2NormSq_nonneg hL f)
  have hsq_s : s ^ 2 = cellL2NormSq L g := by
    rw [show s = Real.sqrt (cellL2NormSq L g) from cellL2Norm_apply L g]
    exact Real.sq_sqrt (cellL2NormSq_nonneg hL g)
  have hα (α : ℝ) (hα : 0 < α) : 2 * r ^ 2 ≤ α * s ^ 2 + α⁻¹ * r ^ 2 := by
    have hi_fg := intervalIntegrable_iterated_of_continuousOn hL ((hg.inner hf).const_mul 2)
    have hi_sum := intervalIntegrable_iterated_of_continuousOn hL
      (show ContinuousOn (fun z ↦ α * ‖g z‖ ^ 2 + α⁻¹ * ‖f z‖ ^ 2) closedChannelStrip from
        (continuousOn_const.mul (hg.norm.pow 2)).add (continuousOn_const.mul (hf.norm.pow 2)))
    have hpt (z : E2) : 2 * ⟪g z, f z⟫_ℝ ≤ α * ‖g z‖ ^ 2 + α⁻¹ * ‖f z‖ ^ 2 := by
      have h1 : ⟪g z, f z⟫_ℝ ≤ ‖g z‖ * ‖f z‖ := (abs_real_inner_le_norm _ _).trans' (le_abs_self _)
      have h2 : 0 ≤ (α * ‖g z‖ - ‖f z‖) ^ 2 := sq_nonneg _
      have h3 : 2 * (‖g z‖ * ‖f z‖) ≤ α * ‖g z‖ ^ 2 + α⁻¹ * ‖f z‖ ^ 2 :=
        le_of_mul_le_mul_left (by
          rw [mul_add, mul_inv_cancel_left₀ hα.ne']; linarith [show (α * ‖g z‖ - ‖f z‖) ^ 2 =
            α * (α * ‖g z‖ ^ 2) + ‖f z‖ ^ 2 - α * (2 * (‖g z‖ * ‖f z‖)) by ring]) hα
      linarith
    have hmono : (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
          2 * ⟪g (pt2 x₁ x₂), f (pt2 x₁ x₂)⟫_ℝ) ≤
        ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
          (α * ‖g (pt2 x₁ x₂)‖ ^ 2 + α⁻¹ * ‖f (pt2 x₁ x₂)‖ ^ 2) :=
      intervalIntegral.integral_mono_on (by positivity) hi_fg.2 hi_sum.2 fun x₁ hx₁ ↦
        intervalIntegral.integral_mono_on (by norm_num) (hi_fg.1 x₁ (Set.Icc_subset_uIcc hx₁))
          (hi_sum.1 x₁ (Set.Icc_subset_uIcc hx₁)) fun x₂ _ ↦ hpt _
    have hLHS : (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        2 * ⟪g (pt2 x₁ x₂), f (pt2 x₁ x₂)⟫_ℝ) = 2 * r ^ 2 := by
      simp_rw [intervalIntegral.integral_const_mul, ← heq, hsq_r]
    have hRHS : (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        (α * ‖g (pt2 x₁ x₂)‖ ^ 2 + α⁻¹ * ‖f (pt2 x₁ x₂)‖ ^ 2)) = α * s ^ 2 + α⁻¹ * r ^ 2 := by
      have hi_g0 := intervalIntegrable_iterated_of_continuousOn hL
        (show ContinuousOn (fun z ↦ ‖g z‖ ^ 2) closedChannelStrip from hg.norm.pow 2)
      have hi_f0 := intervalIntegrable_iterated_of_continuousOn hL
        (show ContinuousOn (fun z ↦ ‖f z‖ ^ 2) closedChannelStrip from hf.norm.pow 2)
      have h1 : ∀ x₁ ∈ Set.uIcc 0 (2 * Real.pi * L),
          (∫ x₂ in (-1 : ℝ)..1, (α * ‖g (pt2 x₁ x₂)‖ ^ 2 + α⁻¹ * ‖f (pt2 x₁ x₂)‖ ^ 2)) =
          α * (∫ x₂ in (-1 : ℝ)..1, ‖g (pt2 x₁ x₂)‖ ^ 2) +
            α⁻¹ * (∫ x₂ in (-1 : ℝ)..1, ‖f (pt2 x₁ x₂)‖ ^ 2) := fun x₁ hx₁ ↦ by
        rw [intervalIntegral.integral_add ((hi_g0.1 x₁ hx₁).const_mul α)
          ((hi_f0.1 x₁ hx₁).const_mul α⁻¹),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_congr h1,
        intervalIntegral.integral_add (hi_g0.2.const_mul α) (hi_f0.2.const_mul α⁻¹),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        ← cellL2NormSq_apply, ← cellL2NormSq_apply, hsq_s, hsq_r]
    linarith
  by_cases hs0 : s = 0
  · have h1 := hα 1 one_pos
    rw [hs0] at h1; norm_num at h1; nlinarith [sq_pos_of_pos hr_pos]
  · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
    have h1 := hα (r / s) (div_pos hr_pos hs_pos)
    have hprod : (r / s) * s ^ 2 + (r / s)⁻¹ * r ^ 2 = 2 * r * s := by
      field_simp [hr_pos.ne', hs_pos.ne']; ring
    rw [hprod] at h1
    nlinarith [hr_pos]

private theorem cellL2Norm_smul_le {L c : ℝ} (hc : 0 ≤ c) (v : E2 → E2) :
    cellL2Norm L (fun x ↦ c • v x) = c * cellL2Norm L v := by
  rw [cellL2Norm_apply, cellL2Norm_apply, cellL2NormSq_apply, cellL2NormSq_apply]
  have hsq : ∀ x₁ x₂ : ℝ, ‖c • v (pt2 x₁ x₂)‖ ^ 2 = c ^ 2 * ‖v (pt2 x₁ x₂)‖ ^ 2 := by
    intro x₁ x₂; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hsq, intervalIntegral.integral_const_mul]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- **Quadratic $H^2$ Control of the Time Derivative.** For every `L > 0` and `μ > 0`, there
exists `C_dt > 0` depending only on `(L, μ)` such that for every `Ξ : ℝ × ℝ`, every global periodic
Navier-slip solution satisfies
`cellL2Norm L (∂_t u(t)) ≤ C_dt * (cellH2Norm L (u(t)) + cellH2Norm L (u(t)) ^ 2)` for all
`t > 0`. -/
theorem cellL2Norm_timeDeriv_le_of_sol {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) :
    ∃ C_dt : ℝ, 0 < C_dt ∧
      ∀ {Ξ : ℝ × ℝ} {u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {q : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ},
        IsGlobalPeriodicNavierSlipSolution L μ Ξ u₀ u q →
        0 < t →
        cellL2Norm L (fun x ↦ deriv (fun s ↦ u (s, x)) t) ≤
          C_dt * (cellH2Norm L (fun x ↦ u (t, x)) + cellH2Norm L (fun x ↦ u (t, x)) ^ 2) := by
  obtain ⟨C_conv, hC_conv, hconv_bd⟩ := cellL2Norm_directionalConvection_le hL
  refine ⟨max (2 * Real.sqrt 2 * μ) C_conv, lt_of_lt_of_le hC_conv (le_max_right _ _),
    fun {Ξ u₀ u q t} hsol ht ↦ ?_⟩
  obtain ⟨_, hns, hbc, _, ⟨U, hU, hstrip, hu_cd, hq_cd⟩, _⟩ :=
    isGlobalPeriodicNavierSlipSolution_iff.1 hsol
  let ut (x : E2) : E2 := deriv (fun s ↦ u (s, x)) t
  let us (x : E2) : E2 := u (t, x)
  let rhs (x : E2) : E2 := μ • Δ us x - directionalConvection us us x
  have hut_cd : ContDiffOn ℝ 1 ut U := contDiffOn_timeDeriv_of_sol hU hu_cd ht
  have hus_cd : ContDiffOn ℝ 2 us U :=
    hu_cd.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx ↦ ⟨ht, hx⟩)
  have hus_fd : ContDiffOn ℝ 1 (fderiv ℝ us) U :=
    hus_cd.fderiv_of_isOpen hU (le_refl _ : ((1 : ℕ∞ω) + 1) ≤ 2)
  have hus_per : IsHorizPeriodic L us := (isNavierSlipVelocity_iff.1 (hbc t ht.le)).1
  have hrhs_cont : ContinuousOn rhs closedChannelStrip :=
    (((continuousOn_const (c := μ)).smul (continuousOn_laplacian_of_contDiffOn hU hus_fd)).sub
      ((funext fun z ↦ directionalConvection_apply us us z :
        directionalConvection us us = fun z ↦ fderiv ℝ us z (us z)) ▸
        ((hus_cd.continuousOn_fderiv_of_isOpen hU one_le_two).clm_apply
          hus_cd.continuousOn))).mono hstrip
  have heq_sq : cellL2NormSq L ut =
      ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪rhs (pt2 x₁ x₂), ut (pt2 x₁ x₂)⟫_ℝ := by
    have hmom_pt : ∀ x ∈ (periodicCell L : Set E2),
        ‖ut x‖ ^ 2 = ⟪rhs x, ut x⟫_ℝ - ⟪∇ (fun y ↦ q (t, y)) x, ut x⟫_ℝ := fun x hx ↦ by
      have hx_cs : x ∈ (channelStrip : Set E2) :=
        channelSlice_subset_channelStrip 0 (2 * Real.pi * L) hx
      have hmom := ((isClassicalNavierStokesOn_iff.1 hns) t ht).2.2.2 x hx_cs |>.2
      have hut_eq : ut x = rhs x - ∇ (fun y ↦ q (t, y)) x := by
        dsimp [ut, rhs, us] at *; rw [← sub_eq_zero]; rw [← hmom]; abel
      rw [← real_inner_self_eq_norm_sq, hut_eq, inner_sub_left]
    have hc_ut : ContinuousOn (fun x ↦ ‖ut x‖ ^ 2) closedChannelStrip :=
      (hut_cd.continuousOn.norm.pow 2).mono hstrip
    have hc_rhs : ContinuousOn (fun x ↦ ⟪rhs x, ut x⟫_ℝ) closedChannelStrip :=
      hrhs_cont.inner (hut_cd.continuousOn.mono hstrip)
    have hqt : ContDiffOn ℝ 1 (fun y ↦ q (t, y)) U :=
      hq_cd.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx ↦ ⟨ht, hx⟩)
    have hc_q : ContinuousOn (fun x ↦ ⟪∇ (fun y ↦ q (t, y)) x, ut x⟫_ℝ) closedChannelStrip :=
      (((InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
        (hqt.continuousOn_fderiv_of_isOpen hU le_rfl)).inner hut_cd.continuousOn).mono hstrip
    have hi_ut := integrableOn_periodicCell_of_continuousOn L hc_ut
    have hi_rhs := integrableOn_periodicCell_of_continuousOn L hc_rhs
    have hi_q := integrableOn_periodicCell_of_continuousOn L hc_q
    have hq0 := periodicCell_inner_gradient_timeDeriv_eq_zero hL hsol ht
    rw [← (setIntegral_channelSlice_eq_iterated (c := 0) (d := 2 * Real.pi * L)
      (by positivity) hi_q).1] at hq0
    rw [cellL2NormSq_apply, ← (setIntegral_channelSlice_eq_iterated (c := 0) (d := 2 * Real.pi * L)
        (by positivity) hi_ut).1,
      ← (setIntegral_channelSlice_eq_iterated (c := 0) (d := 2 * Real.pi * L)
        (by positivity) hi_rhs).1,
      setIntegral_congr_fun (measurableSet_channelSlice _ _) hmom_pt,
      integral_sub hi_rhs hi_q, hq0, sub_zero]
  have hnorm_le := cellL2Norm_le_of_sq_eq_inner hL.le (hut_cd.continuousOn.mono hstrip)
    hrhs_cont heq_sq
  have hsub_le : cellL2Norm L rhs ≤
      cellL2Norm L (fun x ↦ μ • Δ us x) + cellL2Norm L (directionalConvection us us) :=
    cellL2Norm_sub_le hL.le (((continuousOn_const (c := μ)).smul
      (continuousOn_laplacian_of_contDiffOn hU hus_fd)).mono hstrip)
      (((funext fun z ↦ directionalConvection_apply us us z :
        directionalConvection us us = fun z ↦ fderiv ℝ us z (us z)) ▸
        ((hus_cd.continuousOn_fderiv_of_isOpen hU one_le_two).clm_apply
          hus_cd.continuousOn)).mono hstrip)
  have hlap_bd := cellL2Norm_laplacian_le_of_contDiffOn hL.le hU hstrip hus_cd
  have hconv := hconv_bd hU hstrip hus_cd hus_cd hus_per hus_per
  rw [cellL2Norm_smul_le hμ.le] at hsub_le
  have h1 : μ * cellL2Norm L (Δ us) ≤ (2 * Real.sqrt 2 * μ) * cellH2Norm L us := by
    nlinarith [hlap_bd, hμ.le]
  have h2 : cellL2Norm L (directionalConvection us us) ≤ C_conv * cellH2Norm L us ^ 2 := by
    nlinarith [hconv]
  have hH2_nn := cellH2Norm_nonneg L us
  have hC1 : 2 * Real.sqrt 2 * μ ≤ max (2 * Real.sqrt 2 * μ) C_conv := le_max_left _ _
  have hC2 : C_conv ≤ max (2 * Real.sqrt 2 * μ) C_conv := le_max_right _ _
  exact hnorm_le.trans (hsub_le.trans (by
    nlinarith [mul_le_mul_of_nonneg_right hC1 hH2_nn,
      mul_le_mul_of_nonneg_right hC2 (sq_nonneg (cellH2Norm L us))]))

/-! ### Linear L² energy growth inequality -/

private theorem deriv_cellL2NormSq_sol_le {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (Ξ : ℝ × ℝ)
    {u₀ : E2 → E2} {u : ℝ × E2 → E2} {q : ℝ × E2 → ℝ}
    (hsol : IsGlobalPeriodicNavierSlipSolution L μ Ξ u₀ u q) {s : ℝ} (hs : 0 < s) :
    ∃ Ep : ℝ, HasDerivAt (fun τ ↦ cellL2NormSq L (fun x ↦ u (τ, x))) Ep s ∧
      Ep ≤ 2 * ((|Ξ.1| + |Ξ.2| + 1) * (1 + 4 / (μ / (2 * (|Ξ.1| + |Ξ.2| + 1))))) *
        cellL2NormSq L (fun x ↦ u (s, x)) := by
  obtain ⟨_, hns, hbc, hperq, ⟨U, hU, hstrip, hu_cd, hq_cd⟩, _⟩ :=
    isGlobalPeriodicNavierSlipSolution_iff.1 hsol
  have hEd := hasDerivAt_cellL2NormSq hL hU hstrip hu_cd hs
  refine ⟨_, hEd, ?_⟩
  let us (x : E2) : E2 := u (s, x)
  let qs (x : E2) : ℝ := q (s, x)
  have hus_cd : ContDiffOn ℝ 2 us U :=
    hu_cd.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx ↦ ⟨hs, hx⟩)
  have hqs_cd : ContDiffOn ℝ 1 qs U :=
    hq_cd.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx ↦ ⟨hs, hx⟩)
  have hus_bc : IsNavierSlipVelocity L μ Ξ us := hbc s hs.le
  have hus_per : IsHorizPeriodic L us := (isNavierSlipVelocity_iff.1 hus_bc).1
  have hqs_per : IsHorizPeriodic L qs := hperq s hs
  obtain ⟨_, hdiv_u, _, hmom⟩ := (isClassicalNavierStokesOn_iff.1 hns) s hs
  have hskew : (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
      ⟪directionalConvection us us (pt2 x₁ x₂), us (pt2 x₁ x₂)⟫_ℝ) = 0 := by
    have hsk := convective_ibp_skew hL hU hstrip (hus_cd.of_le one_le_two) (hus_cd.of_le one_le_two)
      hdiv_u hus_per hus_per (fun x₁ ↦ ((isNavierSlipVelocity_iff.1 hus_bc).2 x₁).1)
      (fun x₁ ↦ ((isNavierSlipVelocity_iff.1 hus_bc).2 x₁).2.1)
    linarith
  have hibp := periodicCell_stokes_ibp hL hU hstrip hus_cd hqs_cd hdiv_u hus_bc hqs_per
  let εb : ℝ := μ / (2 * (|Ξ.1| + |Ξ.2| + 1))
  have hεb : 0 < εb := by dsimp [εb]; positivity
  have htrace := periodicCell_boundary_trace_le hL hU hstrip (hus_cd.of_le one_le_two) εb hεb
  have hmom_pt : ∀ x ∈ (periodicCell L : Set E2),
      ⟪deriv (fun τ ↦ u (τ, x)) s, us x⟫_ℝ =
        -(⟪∇ qs x - μ • Δ us x, us x⟫_ℝ) - ⟪directionalConvection us us x, us x⟫_ℝ := by
    intro x hx
    have hx_cs : x ∈ (channelStrip : Set E2) :=
      channelSlice_subset_channelStrip 0 (2 * Real.pi * L) hx
    have hm := (hmom x hx_cs).2
    have hdt : deriv (fun τ ↦ u (τ, x)) s =
        -(∇ qs x - μ • Δ us x) - directionalConvection us us x := by
      dsimp [us, qs] at *; rw [← sub_eq_zero]; rw [← hm]; abel
    rw [hdt, inner_sub_left, inner_neg_left]
  have hus_fd := hus_cd.fderiv_of_isOpen hU (le_refl _ : ((1 : ℕ∞ω) + 1) ≤ 2)
  have hc1 : ContinuousOn (fun z ↦ ⟪∇ qs z - μ • Δ us z, us z⟫_ℝ) closedChannelStrip :=
    (((InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
      (hqs_cd.continuousOn_fderiv_of_isOpen hU le_rfl)).sub ((continuousOn_const (c := μ)).smul
      (continuousOn_laplacian_of_contDiffOn hU hus_fd))).inner hus_cd.continuousOn |>.mono hstrip
  have hc2 : ContinuousOn (fun z ↦ ⟪directionalConvection us us z, us z⟫_ℝ) closedChannelStrip :=
    ((funext fun z ↦ directionalConvection_apply us us z :
      directionalConvection us us = fun z ↦ fderiv ℝ us z (us z)) ▸
      ((hus_cd.continuousOn_fderiv_of_isOpen hU one_le_two).clm_apply
        hus_cd.continuousOn)).inner hus_cd.continuousOn |>.mono hstrip
  have hi1 := integrableOn_periodicCell_of_continuousOn L hc1
  have hi2 := integrableOn_periodicCell_of_continuousOn L hc2
  have hi_dt : IntegrableOn (fun z ↦ ⟪deriv (fun τ ↦ u (τ, z)) s, us z⟫_ℝ)
      (periodicCell L : Set E2) volume :=
    (hi1.neg.sub hi2).congr_fun (fun z hz ↦ (hmom_pt z hz).symm) (measurableSet_channelSlice _ _)
  have hsplit_dt : (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
      ⟪deriv (fun τ ↦ u (τ, pt2 x₁ x₂)) s, us (pt2 x₁ x₂)⟫_ℝ) =
      -(∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪∇ qs (pt2 x₁ x₂) - μ • Δ us (pt2 x₁ x₂), us (pt2 x₁ x₂)⟫_ℝ) := by
    rw [← (setIntegral_channelSlice_eq_iterated (c := 0) (d := 2 * Real.pi * L)
        (by positivity) hi_dt).1,
      ← (setIntegral_channelSlice_eq_iterated (c := 0) (d := 2 * Real.pi * L)
        (by positivity) hi1).1]
    rw [← (setIntegral_channelSlice_eq_iterated (c := 0) (d := 2 * Real.pi * L)
      (by positivity) hi2).1] at hskew
    rw [setIntegral_congr_fun (measurableSet_channelSlice _ _) hmom_pt]
    change (∫ z in (periodicCell L : Set E2),
      ((-fun z ↦ ⟪∇ qs z - μ • Δ us z, us z⟫_ℝ) z -
        ⟪directionalConvection us us z, us z⟫_ℝ)) = _
    rw [integral_sub hi1.neg hi2]; simp_rw [Pi.neg_apply]
    rw [integral_neg, hskew, sub_zero]
  set Dtot := ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
      ∑ i : Fin 2, ∑ j : Fin 2, ((fderiv ℝ us (pt2 x₁ x₂) (EuclideanSpace.single j 1)) i) ^ 2
  set D01 := ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
      ((fderiv ℝ us (pt2 x₁ x₂) e₁) 0) ^ 2
  have hD01_le_Dtot : D01 ≤ Dtot := by
    have hcD01 : ContinuousOn (fun z ↦ ((fderiv ℝ us z e₁) 0) ^ 2) closedChannelStrip :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        ((hus_cd.continuousOn_fderiv_of_isOpen hU one_le_two).clm_apply
          continuousOn_const)).pow 2).mono hstrip
    have hiD01 := integrableOn_periodicCell_of_continuousOn L hcD01
    have hiDtot := integrableOn_periodicCell_of_continuousOn L
      (continuousOn_sum_fderiv_sq hstrip hus_fd 1)
    have hDtot_eq : ∫ z in (periodicCell L : Set E2), 1 * ∑ i : Fin 2, ∑ j : Fin 2,
          ((fderiv ℝ us z (EuclideanSpace.single j 1)) i) ^ 2 = Dtot := by
      rw [(setIntegral_channelSlice_eq_iterated (c := 0) (d := 2 * Real.pi * L)
        (by positivity) hiDtot).1]; simp [Dtot]
    dsimp [D01]
    rw [← (setIntegral_channelSlice_eq_iterated (c := 0) (d := 2 * Real.pi * L)
      (by positivity) hiD01).1, ← hDtot_eq]
    refine setIntegral_mono_ae_restrict hiD01 hiDtot
      ((ae_restrict_iff' (periodicCell L).isOpen.measurableSet).2
        (Filter.Eventually.of_forall fun z _ ↦ ?_))
    simp only [one_mul, Fin.sum_univ_two]
    linarith [sq_nonneg ((fderiv ℝ us z e₀) 0), sq_nonneg ((fderiv ℝ us z e₀) 1),
      sq_nonneg ((fderiv ℝ us z e₁) 1)]
  set Btop := ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), (us (pt2 x₁ 1) 0) ^ 2
  set Bbot := ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), (us (pt2 x₁ (-1)) 0) ^ 2
  have hBtop_nn : 0 ≤ Btop :=
    intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ sq_nonneg _
  have hBbot_nn : 0 ≤ Bbot :=
    intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ sq_nonneg _
  let B : ℝ := |Ξ.1| + |Ξ.2| + 1
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hbd_slip : Ξ.2 * Btop + Ξ.1 * Bbot ≤ B * (Btop + Bbot) := by
    have h1 : Ξ.2 ≤ B := (le_abs_self Ξ.2).trans (by dsimp [B]; linarith [abs_nonneg Ξ.1])
    have h2 : Ξ.1 ≤ B := (le_abs_self Ξ.1).trans (by dsimp [B]; linarith [abs_nonneg Ξ.2])
    nlinarith [hBtop_nn, hBbot_nn]
  have hBε : B * εb = μ / 2 := by dsimp [εb, B]; field_simp
  have hD01_nn : 0 ≤ D01 :=
    intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  have hB_bd : B * (Btop + Bbot) ≤ (μ / 2) * Dtot + B * (1 + 4 / εb) * cellL2NormSq L us := by
    have hmul := mul_le_mul_of_nonneg_left htrace hB_pos.le
    rw [mul_add, mul_add, ← mul_assoc B εb D01, hBε] at hmul
    nlinarith [hD01_le_Dtot, hμ.le, hD01_nn]
  rw [hsplit_dt]
  dsimp only [us] at hibp
  dsimp only [us, B, εb] at hB_bd ⊢
  have hDtot_nn : 0 ≤ Dtot :=
    intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith [hibp, hbd_slip, hB_bd, mul_nonneg hμ.le hDtot_nn]

/-- **Linear $L^2$ Energy Growth Inequality.** For every `L > 0`, `μ > 0`, and `Ξ : ℝ × ℝ`,
there exists a positive constant `C_E > 0` depending only on `(L, μ, Ξ)` such that every global
periodic Navier-slip solution satisfies
`cellL2Norm L (u(t)) ≤ cellL2Norm L u₀ + C_E * ∫ s in 0..t, cellL2Norm L (u(s))` for all
`t ≥ 0`. -/
theorem cellL2Norm_le_add_integral_of_sol {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (Ξ : ℝ × ℝ) :
    ∃ C_E : ℝ, 0 < C_E ∧
      ∀ {u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {q : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ} {t : ℝ},
        IsGlobalPeriodicNavierSlipSolution L μ Ξ u₀ u q →
        0 ≤ t →
        cellL2Norm L (fun x ↦ u (t, x)) ≤
          cellL2Norm L u₀ + C_E * ∫ s in (0 : ℝ)..t, cellL2Norm L (fun x ↦ u (s, x)) := by
  let εb : ℝ := μ / (2 * (|Ξ.1| + |Ξ.2| + 1))
  let C_E : ℝ := (|Ξ.1| + |Ξ.2| + 1) * (1 + 4 / εb)
  have hεb : 0 < εb := by dsimp [εb]; positivity
  have hCE : 0 < C_E := by dsimp [C_E]; positivity
  refine ⟨C_E, hCE, fun {u₀ u q t} hsol ht ↦ ?_⟩
  have hcont_info := continuous_cellL2Norm_of_sol hL hsol
  by_cases ht0 : t = 0
  · subst ht0
    rw [intervalIntegral.integral_same, mul_zero, add_zero, hcont_info.2.1]
  have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  let N (s : ℝ) : ℝ := cellL2Norm L (fun x ↦ u (max s 0, x))
  have hN_cont : Continuous N :=
    hcont_info.1.comp ((continuous_id.max continuous_const).subtype_mk fun s ↦ le_max_right s 0)
  have hN_nonneg (s : ℝ) : 0 ≤ N s := cellL2Norm_nonneg L _
  have hN_eq {s : ℝ} (hs : 0 ≤ s) : N s = cellL2Norm L (fun x ↦ u (s, x)) := by
    simp only [N, max_eq_left hs]
  have hη_bound : ∀ ε ∈ Set.Ioo (0 : ℝ) t, ∀ η : ℝ, 0 < η →
      N t ≤ N ε + C_E * (∫ r in ε..t, N r) + (1 + C_E * (t - ε)) * η := by
    intro ε hε η hη
    let f (s : ℝ) : ℝ := Real.sqrt (N s ^ 2 + η ^ 2)
    have hf_cont : Continuous f := ((hN_cont.pow 2).add continuous_const).sqrt
    have hf_pos (s : ℝ) : 0 < f s := Real.sqrt_pos.2 (by positivity)
    let h (s : ℝ) : ℝ := f s - C_E * ∫ r in ε..s, f r
    have hI_deriv (s : ℝ) : HasDerivAt (fun r ↦ ∫ τ in ε..r, f τ) (f s) s :=
      intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable ε s)
        hf_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hf_cont.continuousAt
    have hh_cont : Continuous h := hf_cont.sub (continuous_const.mul
      (continuous_iff_continuousAt.mpr fun s ↦ (hI_deriv s).continuousAt))
    have hh_deriv_bound : ∀ s ∈ interior (Set.Icc ε t),
        ∃ hp : ℝ, HasDerivAt h hp s ∧ hp ≤ 0 := by
      intro s hs
      rw [interior_Icc] at hs
      have hs_pos : 0 < s := hε.1.trans hs.1
      obtain ⟨Ep, hEp, hEp_le⟩ := deriv_cellL2NormSq_sol_le hL hμ Ξ hsol hs_pos
      have hev : (fun r ↦ N r ^ 2 + η ^ 2) =ᶠ[𝓝 s]
          fun r ↦ cellL2NormSq L (fun x ↦ u (r, x)) + η ^ 2 := by
        filter_upwards [isOpen_Ioi.mem_nhds hs_pos] with r hr
        rw [hN_eq hr.le, cellL2Norm_apply, Real.sq_sqrt (cellL2NormSq_nonneg hL.le _)]
      have hsq_deriv : HasDerivAt (fun r ↦ N r ^ 2 + η ^ 2) Ep s :=
        (hEp.add_const (η ^ 2)).congr_of_eventuallyEq hev
      have hf_deriv : HasDerivAt f (1 / (2 * f s) * Ep) s :=
        (Real.hasDerivAt_sqrt (by positivity)).comp s hsq_deriv
      refine ⟨1 / (2 * f s) * Ep - C_E * f s, hf_deriv.sub ((hI_deriv s).const_mul C_E), ?_⟩
      have hfsq : f s ^ 2 = N s ^ 2 + η ^ 2 := Real.sq_sqrt (by positivity)
      have hEp_le' : Ep ≤ 2 * C_E * N s ^ 2 := by
        dsimp only [C_E, εb]
        rw [← Real.sq_sqrt (cellL2NormSq_nonneg hL.le _), ← cellL2Norm_apply, ← hN_eq hs_pos.le]
          at hEp_le
        exact hEp_le
      rw [sub_nonpos, one_div, inv_mul_eq_div, div_le_iff₀ (mul_pos (by norm_num) (hf_pos s))]
      nlinarith [hfsq, sq_nonneg η, hCE]
    have hh_anti : AntitoneOn h (Set.Icc ε t) :=
      antitoneOn_of_deriv_nonpos (convex_Icc ε t) hh_cont.continuousOn
        (fun s hs ↦ (hh_deriv_bound s hs).choose_spec.1.differentiableAt.differentiableWithinAt)
        fun s hs ↦ by
          obtain ⟨hp, hhp, hhp0⟩ := hh_deriv_bound s hs
          rwa [hhp.deriv]
    have hft := hh_anti ⟨le_rfl, hε.2.le⟩ ⟨hε.2.le, le_rfl⟩ hε.2.le
    dsimp [h] at hft
    rw [intervalIntegral.integral_same, mul_zero, sub_zero] at hft
    have hNt_le : N t ≤ f t := by
      have h1 : N t ^ 2 ≤ N t ^ 2 + η ^ 2 := le_add_of_nonneg_right (sq_nonneg η)
      simpa only [Real.sqrt_sq (hN_nonneg t)] using Real.sqrt_le_sqrt h1
    have hf_le (r : ℝ) : f r ≤ N r + η := by
      have hsq : N r ^ 2 + η ^ 2 ≤ (N r + η) ^ 2 := by
        nlinarith [hN_nonneg r, hη.le]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by linarith [hN_nonneg r, hη.le]))
    have hint_le : ∫ r in ε..t, f r ≤ (∫ r in ε..t, N r) + (t - ε) * η := by
      have hη_int : IntervalIntegrable (fun _ : ℝ ↦ η) volume ε t :=
        continuous_const.intervalIntegrable ε t
      have h1 := intervalIntegral.integral_mono_on hε.2.le (hf_cont.intervalIntegrable ε t)
        ((hN_cont.intervalIntegrable ε t).add hη_int) fun r _ ↦ hf_le r
      rw [intervalIntegral.integral_add (hN_cont.intervalIntegrable ε t) hη_int,
        intervalIntegral.integral_const, smul_eq_mul] at h1
      linarith
    nlinarith [hft, hNt_le, hf_le ε, hint_le, hCE]
  have hε_bound : ∀ ε ∈ Set.Ioo (0 : ℝ) t,
      N t ≤ N ε + C_E * ∫ r in (0 : ℝ)..t, N r := by
    intro ε hε
    have hnoη : N t ≤ N ε + C_E * ∫ r in ε..t, N r := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hpos : 0 < 1 + C_E * (t - ε) := by nlinarith [hε.2, hCE]
      have h1 := hη_bound ε hε (δ / (1 + C_E * (t - ε))) (div_pos hδ hpos)
      rwa [mul_div_cancel₀ _ hpos.ne'] at h1
    have hint_mono : ∫ r in ε..t, N r ≤ ∫ r in (0 : ℝ)..t, N r := by
      have h0ε : 0 ≤ ∫ r in (0 : ℝ)..ε, N r :=
        intervalIntegral.integral_nonneg hε.1.le fun r _ ↦ hN_nonneg r
      have h0ε_int : IntervalIntegrable N volume 0 ε := hN_cont.intervalIntegrable 0 ε
      have hεt_int : IntervalIntegrable N volume ε t := hN_cont.intervalIntegrable ε t
      have hadj := intervalIntegral.integral_add_adjacent_intervals h0ε_int hεt_int
      linarith
    nlinarith [hint_mono, hCE]
  have hlim : Tendsto (fun ε : ℝ ↦ N ε + C_E * ∫ r in (0 : ℝ)..t, N r)
      (𝓝[>] 0) (𝓝 (N 0 + C_E * ∫ r in (0 : ℝ)..t, N r)) :=
    (hN_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add_const _
  have h0_le : N t ≤ N 0 + C_E * ∫ r in (0 : ℝ)..t, N r :=
    ge_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsGT ht_pos) hε_bound)
  have hint_eq : ∫ r in (0 : ℝ)..t, N r =
      ∫ s in (0 : ℝ)..t, cellL2Norm L (fun x ↦ u (s, x)) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le ht] at hr
    exact hN_eq hr.1
  rwa [hN_eq ht, hN_eq le_rfl, hcont_info.2.1, hint_eq] at h0_le

end PaperLib.NavierSlip
