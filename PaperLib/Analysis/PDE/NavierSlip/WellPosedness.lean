module

public import PaperLib.Analysis.PDE.NavierSlip.EnergyEstimates
public import PaperLib.Analysis.PDE.NavierSlip.H2AprioriEstimate
public import PaperLib.Meta.Megatheorem

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Well-Posedness and A Priori Estimates for Periodic Navier-Slip Flows

Canonical global strong well-posedness and $H^2$ a priori estimates for the 2D incompressible
Navier–Stokes equations on the horizontally $2\pi L$-periodic channel slab
$\mathbb{R} \times [-1, 1]$ under Navier-slip boundary conditions, together with an unconditional
proof of `PaperLib.NavierSlip.dingLiXin_navierSlip_h2_apriori_estimate`,
`@[megatheorem_corollary]` consequences, and unconditional base-case and viscosity-sharpness
theorems proved under standard Lean axioms.

## Main declarations

* `PaperLib.NavierSlip.clopeauMikelicRobert_periodic_navierSlip_globalWellPosedness`
  (`megatheorem`): T. Clopeau, A. Mikelić, and R. Robert, *On the vanishing viscosity limit for the
  2D incompressible Navier–Stokes equations with the friction type boundary conditions*,
  Nonlinearity **11** (1998), no. 6, 1625–1636, Theorem 2.1; J. P. Kelliher, *Navier–Stokes
  equations with Navier boundary conditions for a bounded domain in the plane*, SIAM J. Math. Anal.
  **38** (2006), no. 1, 210–232, Theorem 3.1.
* `PaperLib.NavierSlip.dingLiXin_navierSlip_h2_apriori_estimate`:
  S. Ding, Q. Li, and Z. Xin, *Stability analysis for the incompressible Navier–Stokes equations
  with Navier boundary conditions*, J. Math. Fluid Mech. **20** (2018), no. 2, 603–629,
  Proposition 4.1 (proved unconditionally under standard Lean axioms via
  `PaperLib.NavierSlip.navierSlip_h2_apriori_estimate`).
* `PaperLib.NavierSlip.exists_globalPeriodicNavierSlipSolution_of_contDiff`,
  `PaperLib.NavierSlip.exists_globalPeriodicNavierSlipSolution_and_h2_apriori`
  (`@[megatheorem_corollary]`): global $C^2$ existence specialization and combined uniform
  threshold plus global well-posedness corollary.
* `PaperLib.NavierSlip.exists_isGlobalPeriodicNavierSlipSolution_cosShear`,
  `PaperLib.NavierSlip.cosShear_h2_apriori_estimate`,
  `PaperLib.NavierSlip.not_dingLiXin_h2_apriori_of_neg_viscosity`: unconditional base-case cosine
  shear existence and $H^2$ a priori bound, and sharpness of the positivity hypothesis $\mu > 0$
  via high-frequency cosine shear blow-up for $\mu < 0$ (standard Lean axioms).

## References

* T. Clopeau, A. Mikelić, and R. Robert, *On the vanishing viscosity limit for the 2D
  incompressible Navier–Stokes equations with the friction type boundary conditions*, Nonlinearity
  **11** (1998), no. 6, 1625–1636, Theorem 2.1.
* J. P. Kelliher, *Navier–Stokes equations with Navier boundary conditions for a bounded domain in
  the plane*, SIAM J. Math. Anal. **38** (2006), no. 1, 210–232, Theorem 3.1.
* S. Ding, Q. Li, and Z. Xin, *Stability analysis for the incompressible Navier–Stokes equations
  with Navier boundary conditions*, J. Math. Fluid Mech. **20** (2018), no. 2, 603–629,
  Proposition 4.1.
* Tien-Tai Nguyen, *A nonlinear instability result to the Navier-Stokes equations with Navier
  slip boundary conditions*, arXiv:2512.23946 (2025) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace PaperLib.NavierSlip

open _root_.NavierSlip Filter InnerProductSpace MeasureTheory PaperLib Set TopologicalSpace
open TauCeti TauCeti.PDE TauCeti.PDE.ChannelStokes
open scoped ContDiff

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-! ### Global well-posedness megatheorem, unconditional $H^2$ estimate, and corollaries -/

/-- **Clopeau–Mikelić–Robert / Kelliher global strong well-posedness for 2D periodic Navier-slip
flows** (Clopeau–Mikelić–Robert 1998, *Nonlinearity* 11, 1625–1636; Kelliher 2006, *SIAM J. Math.
Anal.* 38, 210–232): for every $L > 0$, $\mu > 0$, slip parameter pair $\Xi \in \mathbb{R}^2$,
and $2\pi L$-periodic divergence-free $C^2$ initial velocity $u_0$ on an open neighborhood
$U_0 \supseteq \mathbb{R} \times [-1, 1]$ satisfying the Navier-slip boundary conditions, there
exists a global periodic Navier-slip solution $(u, q)$ with initial datum $u_0$. -/
megatheorem clopeauMikelicRobert_periodic_navierSlip_globalWellPosedness
    {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (Ξ : ℝ × ℝ)
    {U₀ : Set (EuclideanSpace ℝ (Fin 2))}
    {u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hU₀ : IsOpen U₀) (hstrip : closedChannelStrip ⊆ U₀)
    (hu₀ : ContDiffOn ℝ 2 u₀ U₀)
    (hdiv : IsClassicalDivergenceFreeOn channelStrip u₀)
    (hbc : IsNavierSlipVelocity L μ Ξ u₀) :
    ∃ (u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (q : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ),
      IsGlobalPeriodicNavierSlipSolution L μ Ξ u₀ u q

/-- **Ding–Li–Xin small-data $H^2$ a priori estimate for 2D periodic Navier-slip flows**
(Ding–Li–Xin 2018, *J. Math. Fluid Mech.* 20, 603–629, Proposition 4.1): for every $L > 0$,
$\mu > 0$, and $\Xi \in \mathbb{R}^2$, there exist uniform thresholds $\delta_0 > 0$ and $C > 0$
such that any global periodic Navier-slip solution $(u, q)$ remaining below $\delta_0$ in
period-cell $H^2$ norm on $[0, T]$ obeys
`‖u(t)‖_{H^2} ≤ C ‖u_0‖_{H^2} + C ∫_0^t ‖u(s)‖_{L^2} ds` for all $t \in [0, T]$
(proved unconditionally under standard Lean axioms). -/
theorem dingLiXin_navierSlip_h2_apriori_estimate
    {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (Ξ : ℝ × ℝ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {q : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ} {T : ℝ},
        0 ≤ T →
        IsGlobalPeriodicNavierSlipSolution L μ Ξ u₀ u q →
        (∀ t ∈ Set.Icc (0 : ℝ) T, cellH2Norm L (fun x ↦ u (t, x)) ≤ δ₀) →
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          cellH2Norm L (fun x ↦ u (t, x)) ≤
            C * cellH2Norm L u₀ +
              C * ∫ s in (0 : ℝ)..t, cellL2Norm L (fun x ↦ u (s, x)) :=
  PaperLib.NavierSlip.navierSlip_h2_apriori_estimate hL hμ Ξ

/-- Global $C^2$ initial-data specialization of
`clopeauMikelicRobert_periodic_navierSlip_globalWellPosedness`. -/
@[megatheorem_corollary]
theorem exists_globalPeriodicNavierSlipSolution_of_contDiff
    {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (Ξ : ℝ × ℝ)
    {u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu₀ : ContDiff ℝ 2 u₀)
    (hdiv : IsClassicalDivergenceFreeOn channelStrip u₀)
    (hbc : IsNavierSlipVelocity L μ Ξ u₀) :
    ∃ (u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (q : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ),
      IsGlobalPeriodicNavierSlipSolution L μ Ξ u₀ u q :=
  clopeauMikelicRobert_periodic_navierSlip_globalWellPosedness
    hL hμ Ξ isOpen_univ (subset_univ _) hu₀.contDiffOn hdiv hbc

/-- Combined uniform $H^2$ a priori threshold and global strong well-posedness corollary for
$0 < L$, $0 < \mu$, and any slip parameters $\Xi \in \mathbb{R}^2$. -/
@[megatheorem_corollary]
theorem exists_globalPeriodicNavierSlipSolution_and_h2_apriori
    {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (Ξ : ℝ × ℝ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {U₀ : Set (EuclideanSpace ℝ (Fin 2))}
        {u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)},
        IsOpen U₀ → closedChannelStrip ⊆ U₀ → ContDiffOn ℝ 2 u₀ U₀ →
        IsClassicalDivergenceFreeOn channelStrip u₀ →
        IsNavierSlipVelocity L μ Ξ u₀ →
        ∃ (u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          (q : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ),
          IsGlobalPeriodicNavierSlipSolution L μ Ξ u₀ u q ∧
          ∀ {T : ℝ}, 0 ≤ T →
            (∀ t ∈ Set.Icc (0 : ℝ) T, cellH2Norm L (fun x ↦ u (t, x)) ≤ δ₀) →
            ∀ t ∈ Set.Icc (0 : ℝ) T,
              cellH2Norm L (fun x ↦ u (t, x)) ≤
                C * cellH2Norm L u₀ +
                  C * ∫ s in (0 : ℝ)..t, cellL2Norm L (fun x ↦ u (s, x)) := by
  obtain ⟨δ₀, hδ₀, C, hC, hest⟩ := dingLiXin_navierSlip_h2_apriori_estimate hL hμ Ξ
  refine ⟨δ₀, hδ₀, C, hC, fun hU₀ hstrip hu₀ hdiv hbc ↦ ?_⟩
  obtain ⟨u, q, hsol⟩ :=
    clopeauMikelicRobert_periodic_navierSlip_globalWellPosedness
      hL hμ Ξ hU₀ hstrip hu₀ hdiv hbc
  exact ⟨u, q, hsol, fun hT hsmall ↦ hest hT hsol hsmall⟩

/-! ### Unconditional cosine shear base cases and negative-viscosity sharpness -/

private theorem cellL2Norm_smul (L a : ℝ) (v : E2 → E2) :
    cellL2Norm L (fun x ↦ a • v x) = |a| * cellL2Norm L v := by
  rw [cellL2Norm_apply, cellL2Norm_apply, cellL2NormSq_apply, cellL2NormSq_apply]
  have hsq : ∀ x₁ x₂ : ℝ, ‖a • v (pt2 x₁ x₂)‖ ^ 2 = a ^ 2 * ‖v (pt2 x₁ x₂)‖ ^ 2 := by
    intro x₁ x₂; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hsq, intervalIntegral.integral_const_mul]
  rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

private theorem cellH2Norm_smul (L a : ℝ) {v : E2 → E2} (hv : IsInChannelH2 v) :
    cellH2Norm L (fun x ↦ a • v x) = |a| * cellH2Norm L v := by
  have hav : IsInChannelH2 (fun x ↦ a • v x) :=
    isInChannelH2_iff.2 fun i ↦ (isInChannelH2_iff.1 hv i).smul a
  have hvec : cellH2Vec L hav = a • cellH2Vec L hv := by
    ext i; rw [Pi.smul_apply, cellH2Vec_apply, cellH2Vec_apply]
    exact sliceWkp_smul _ (isInChannelH2_iff.1 hv i) _ _
  rw [cellH2Norm_of_isInChannelH2 L hav, cellH2Norm_of_isInChannelH2 L hv, hvec,
    norm_smul, Real.norm_eq_abs]

private theorem pos_cellL2Norm_cos {L : ℝ} (hL : 0 < L) (r : ℝ) :
    0 < cellL2Norm L (planarShearVelocity (fun y ↦ Real.cos (r * y))) := by
  rw [cellL2Norm_apply, Real.sqrt_pos, cellL2NormSq_apply]
  have hnorm (x₁ x₂ : ℝ) :
      ‖planarShearVelocity (fun y ↦ Real.cos (r * y)) (pt2 x₁ x₂)‖ ^ 2 =
        Real.cos (r * x₂) ^ 2 := by
    rw [planarShearVelocity_def, pt2_apply_one, norm_smul, PiLp.norm_single,
      Real.norm_eq_abs, norm_one, mul_one, sq_abs]
  simp_rw [hnorm, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  refine mul_pos (by positivity) (intervalIntegral.integral_pos (by norm_num) ?_ ?_ ?_)
  · exact ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).continuousOn
  · intro x _; exact sq_nonneg _
  · exact ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩

/-- Unconditional global well-posedness base case for the cosine shear initial velocity
`u_0(x) = (c cos(π x_2), 0)` at zero slip `Ξ = (0, 0)` (proved under standard Lean axioms). -/
theorem exists_isGlobalPeriodicNavierSlipSolution_cosShear (L μ c : ℝ) :
    ∃ (u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (q : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ),
      IsGlobalPeriodicNavierSlipSolution L μ (0, 0)
        (planarShearVelocity (fun y ↦ c * Real.cos (Real.pi * y))) u q :=
  ⟨_, _, isGlobalPeriodicNavierSlipSolution_cosShear L μ c⟩

/-- Unconditional verification of the $H^2$ a priori estimate (with $C = 1$ and arbitrary
threshold) on the exact decaying cosine shear mode `u(t, x) = exp(-μ π^2 t) • u_0(x)` for
`0 ≤ L`, `0 ≤ μ`, and `0 ≤ t` (proved under standard Lean axioms). -/
theorem cosShear_h2_apriori_estimate {L μ : ℝ} (hL : 0 ≤ L) (hμ : 0 ≤ μ) (c : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    cellH2Norm L (fun x ↦ Real.exp (-μ * Real.pi ^ 2 * t) •
        planarShearVelocity (fun y ↦ c * Real.cos (Real.pi * y)) x) ≤
      1 * cellH2Norm L (planarShearVelocity (fun y ↦ c * Real.cos (Real.pi * y))) +
        1 * ∫ s in (0 : ℝ)..t, cellL2Norm L (fun x ↦ Real.exp (-μ * Real.pi ^ 2 * s) •
          planarShearVelocity (fun y ↦ c * Real.cos (Real.pi * y)) x) := by
  let ψ : ℝ → ℝ := fun y ↦ c * Real.cos (Real.pi * y)
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hu₀ : IsInChannelH2 (planarShearVelocity ψ) :=
    isInChannelH2_of_contDiff ((contDiff_planarShearVelocity hψ_cd).of_le (by simp))
  have hexp_le : Real.exp (-μ * Real.pi ^ 2 * t) ≤ 1 := Real.exp_le_one_iff.2
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ)
      (sq_nonneg Real.pi)) ht)
  have hnorm_le : cellH2Norm L (fun x ↦ Real.exp (-μ * Real.pi ^ 2 * t) •
      planarShearVelocity ψ x) ≤ cellH2Norm L (planarShearVelocity ψ) := by
    rw [cellH2Norm_smul L _ hu₀, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (cellH2Norm_nonneg L _) hexp_le
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, cellL2Norm L (fun x ↦ Real.exp (-μ * Real.pi ^ 2 * s) •
      planarShearVelocity ψ x) :=
    intervalIntegral.integral_nonneg ht fun s _ ↦ by
      rw [cellL2Norm_apply, ← Real.sqrt_zero]
      exact Real.sqrt_le_sqrt (cellL2NormSq_nonneg hL _)
  dsimp only [ψ] at hnorm_le hint_nn
  linarith

/-- Sharpness of the positivity hypothesis `0 < μ` in `dingLiXin_navierSlip_h2_apriori_estimate`:
whenever `0 < L` and `μ < 0`, no pair of positive constants `(δ₀, C)` can satisfy the $H^2$
a priori bound even for zero-slip (`Ξ = (0, 0)`) global periodic Navier-slip solutions (proved
under standard Lean axioms via growing high-frequency cosine shear modes). -/
theorem not_dingLiXin_h2_apriori_of_neg_viscosity {L μ : ℝ} (hL : 0 < L) (hμ : μ < 0) :
    ¬ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {q : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ} {T : ℝ},
        0 ≤ T →
        IsGlobalPeriodicNavierSlipSolution L μ (0, 0) u₀ u q →
        (∀ t ∈ Set.Icc (0 : ℝ) T, cellH2Norm L (fun x ↦ u (t, x)) ≤ δ₀) →
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          cellH2Norm L (fun x ↦ u (t, x)) ≤
            C * cellH2Norm L u₀ +
              C * ∫ s in (0 : ℝ)..t, cellL2Norm L (fun x ↦ u (s, x)) := by
  intro ⟨δ₀, hδ₀, C, hC, hest⟩
  have hnegμ : 0 < (-μ) * Real.pi ^ 2 := mul_pos (neg_pos.mpr hμ) (sq_pos_of_pos Real.pi_pos)
  obtain ⟨k, hk⟩ := exists_nat_gt ((C + C * Real.sqrt 2) / ((-μ) * Real.pi ^ 2))
  let r : ℝ := ((k : ℝ) + 1) * Real.pi
  let lam : ℝ := (-μ) * r ^ 2
  have hr_pos : 0 < r := by positivity
  have hlam_pos : 0 < lam := mul_pos (neg_pos.mpr hμ) (sq_pos_of_pos hr_pos)
  let v : E2 → E2 := planarShearVelocity (fun y ↦ Real.cos (r * y))
  have hv_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ Real.cos (r * y)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hv_h2 : IsInChannelH2 v :=
    isInChannelH2_of_contDiff ((contDiff_planarShearVelocity hv_cd).of_le (by simp))
  have hv_l2_pos : 0 < cellL2Norm L v := pos_cellL2Norm_cos hL r
  have hv_h2_pos : 0 < cellH2Norm L v := by
    have hle := cellL2Norm_le_sqrt_two_mul_cellH2Norm hL.le hv_h2
    nlinarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)]
  let c : ℝ := δ₀ / (Real.exp lam * (cellH2Norm L v + 1))
  have hc_pos : 0 < c := div_pos hδ₀ (mul_pos (Real.exp_pos lam) (by linarith))
  let ψ : ℝ → ℝ := fun y ↦ c * Real.cos (r * y)
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := contDiff_const.mul hv_cd
  have hd1 : deriv ψ = fun y ↦ -c * r * Real.sin (r * y) := funext fun y ↦
    ((((hasDerivAt_id y).const_mul r).cos).const_mul c).deriv.trans (by simp; ring)
  have hd2 : deriv (deriv ψ) = fun y ↦ -c * r ^ 2 * Real.cos (r * y) := funext fun y ↦ by
    rw [hd1]
    exact ((((hasDerivAt_id y).const_mul r).sin).const_mul (-c * r)).deriv.trans (by simp; ring)
  have hsin : Real.sin r = 0 := by simpa [r] using Real.sin_nat_mul_pi (k + 1)
  have hsol : IsGlobalPeriodicNavierSlipSolution L μ (0, 0) (planarShearVelocity ψ)
      (fun p ↦ Real.exp (lam * p.1) • planarShearVelocity ψ p.2) 0 := by
    refine isGlobalPeriodicNavierSlipSolution_planarShear L μ lam (0, 0) hψ_cd
      (fun y _ ↦ ?_) ?_ ?_
    · rw [hd2]; dsimp [ψ, lam]; ring
    · rw [hd1]; simp [ψ, hsin]
    · rw [hd1]; simp [ψ, hsin]
  have hpv : planarShearVelocity ψ = fun x ↦ c • v x := by
    ext x i; fin_cases i <;> simp [ψ, v]
  have hus (s : ℝ) : (fun x ↦ Real.exp (lam * s) • planarShearVelocity ψ x) =
      fun x ↦ (Real.exp (lam * s) * c) • v x := funext fun x ↦ by
    rw [hpv, smul_smul]
  have hh2 (s : ℝ) : cellH2Norm L (fun x ↦ Real.exp (lam * s) • planarShearVelocity ψ x) =
      Real.exp (lam * s) * c * cellH2Norm L v := by
    rw [hus s, cellH2Norm_smul L _ hv_h2, abs_of_pos (mul_pos (Real.exp_pos _) hc_pos), mul_assoc]
  have hl2 (s : ℝ) : cellL2Norm L (fun x ↦ Real.exp (lam * s) • planarShearVelocity ψ x) =
      c * cellL2Norm L v * Real.exp (lam * s) := by
    rw [hus s, cellL2Norm_smul, abs_of_pos (mul_pos (Real.exp_pos _) hc_pos)]; ring
  have hsmall : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      cellH2Norm L (fun x ↦ Real.exp (lam * t) • planarShearVelocity ψ x) ≤ δ₀ := by
    intro t ht; rw [hh2 t]
    have hexp_le : Real.exp (lam * t) ≤ Real.exp lam := Real.exp_le_exp.2 (by nlinarith [ht.2])
    have hc_le : Real.exp lam * c * cellH2Norm L v ≤ δ₀ := by
      have hdiv : cellH2Norm L v / (cellH2Norm L v + 1) ≤ 1 :=
        (div_le_one (by linarith)).2 (by linarith)
      calc Real.exp lam * c * cellH2Norm L v
          = δ₀ * (cellH2Norm L v / (cellH2Norm L v + 1)) := by
            dsimp [c]; field_simp [Real.exp_ne_zero lam, (by linarith : cellH2Norm L v + 1 ≠ 0)]
        _ ≤ δ₀ := mul_le_of_le_one_right hδ₀.le hdiv
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp_le hc_pos.le)
      hv_h2_pos.le).trans hc_le
  have hineq := hest zero_le_one hsol hsmall 1 ⟨zero_le_one, le_rfl⟩
  have hinit : cellH2Norm L (planarShearVelocity ψ) = c * cellH2Norm L v := by
    rw [hpv, cellH2Norm_smul L c hv_h2, abs_of_pos hc_pos]
  rw [hh2 1, mul_one, hinit] at hineq
  have hint_exp : ∫ s in (0 : ℝ)..1, Real.exp (lam * s) = (Real.exp lam - 1) / lam := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (f := fun s ↦ Real.exp (lam * s) / lam) (f' := fun s ↦ Real.exp (lam * s))
      (fun s _ ↦ by
        simpa [hlam_pos.ne'] using ((((hasDerivAt_id s).const_mul lam).exp).div_const lam))
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
    simpa [mul_one, mul_zero, Real.exp_zero, sub_div] using hftc
  have hint_val : ∫ s in (0 : ℝ)..1,
      cellL2Norm L (fun x ↦ Real.exp (lam * s) • planarShearVelocity ψ x) =
      c * cellL2Norm L v * ((Real.exp lam - 1) / lam) := by
    simp_rw [hl2, intervalIntegral.integral_const_mul, hint_exp]
  change Real.exp lam * c * cellH2Norm L v ≤ C * (c * cellH2Norm L v) +
      C * ∫ s in (0 : ℝ)..1, cellL2Norm L (fun x ↦ Real.exp (lam * s) •
        planarShearVelocity ψ x) at hineq
  rw [hint_val] at hineq
  have hexp_ub : (Real.exp lam - 1) / lam ≤ Real.exp lam / lam :=
    div_le_div_of_nonneg_right (by linarith) hlam_pos.le
  have hl2_ub := cellL2Norm_le_sqrt_two_mul_cellH2Norm hL.le hv_h2
  have h1 : Real.exp lam * (c * cellH2Norm L v) ≤
      C * (c * cellH2Norm L v) +
        C * (c * (Real.sqrt 2 * cellH2Norm L v) * (Real.exp lam / lam)) := by
    nlinarith [mul_le_mul_of_nonneg_left hexp_ub (mul_nonneg hc_pos.le hv_l2_pos.le),
      mul_nonneg (mul_nonneg hC.le hc_pos.le) (div_nonneg (Real.exp_pos lam).le hlam_pos.le)]
  have h2 : Real.exp lam ≤ C + C * Real.sqrt 2 * (Real.exp lam / lam) := by
    refine le_of_mul_le_mul_right ?_ (mul_pos hc_pos hv_h2_pos)
    linarith
  have h3 : lam * Real.exp lam ≤ (C + C * Real.sqrt 2) * Real.exp lam := by
    have hmul := mul_le_mul_of_nonneg_left h2 hlam_pos.le
    have hdiv : lam * (C * Real.sqrt 2 * (Real.exp lam / lam)) =
        C * Real.sqrt 2 * Real.exp lam := by field_simp [hlam_pos.ne']
    have hexp_gt : lam ≤ Real.exp lam := by linarith [Real.add_one_le_exp lam]
    nlinarith [mul_le_mul_of_nonneg_left hexp_gt hC.le]
  have h4 : lam ≤ C + C * Real.sqrt 2 := le_of_mul_le_mul_right h3 (Real.exp_pos lam)
  have hk_lt : C + C * Real.sqrt 2 < (k : ℝ) * ((-μ) * Real.pi ^ 2) :=
    (div_lt_iff₀ hnegμ).1 hk
  have hge1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hsq_ge : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
  have hlam_eq : lam = (-μ) * Real.pi ^ 2 * ((k : ℝ) + 1) ^ 2 := by dsimp [lam, r]; ring
  nlinarith [mul_le_mul_of_nonneg_left hsq_ge hnegμ.le]

end PaperLib.NavierSlip
