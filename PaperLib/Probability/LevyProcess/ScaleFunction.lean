module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Exp.Negative

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness

/-!
# Analytic Theory of Scale Functions for Spectrally One-Sided Lévy Processes

This module develops the general analytic theory of $r$-scale functions $W^{(r)}$ ($r \ge 0$)
associated with a Laplace exponent $\psi : \mathbb{R} \to \mathbb{R}$:

1. **Right inverse $\Phi(r)$** (`ProbabilityTheory.laplaceRightInverse`): for convex continuous
   $\psi$ on $[0, \infty)$ with $\psi(0) = 0$ and $\lim_{w \to \infty} \psi(w) = \infty$, we
   establish nonnegativity, the identity $\psi(\Phi(r)) = r$, strict positivity of $\psi(w) - r$
   above $\Phi(r)$, strict monotonicity of $\psi$ on $[\Phi(0), \infty)$, strict monotonicity,
   positivity, continuity, and divergence of $\Phi$ on $[0, \infty)$.
2. **Scale functions and Lerch uniqueness** (`ProbabilityTheory.IsScaleFunction`): a nonnegative
   function vanishing on $(-\infty, 0)$ and continuous on $[0, \infty)$ whose Laplace transform on
   $(\Phi(r), \infty)$ equals $(\psi(w) - r)^{-1}$. Using Laplace-transform determinacy of finite
   measures on $\mathbb{R}_{\ge 0}$, any two $r$-scale functions for the same $(\psi, r)$ agree
   everywhere (`ProbabilityTheory.IsScaleFunction.eq_of_isScaleFunction`).
3. **Integrated scale functions** (`ProbabilityTheory.scaleFunctionBar` and
   `ProbabilityTheory.scaleFunctionK`): $\bar{W}(x) = \int_0^x W(y)\,\mathrm{d}y$ and
   $K^{(r)}(x) = 1 + r \int_0^x W^{(r)}(y)\,\mathrm{d}y$, with nonnegativity, negative-half-line
   constancy when $W$ vanishes on $(-\infty, 0)$, global continuity, one-sided and two-sided
   fundamental-theorem derivatives, monotonicity, convexity on $[0, \infty)$ and $\mathbb{R}$, and
   the Laplace transform $\int_0^\infty e^{-wx} K^{(r)}(x)\,\mathrm{d}x = \psi(w)/(w(\psi(w)-r))$.
4. **Right derivatives and log-concavity** (`ProbabilityTheory.rightDeriv`): right-sided
   differentiability on $(0, \infty)$ for strictly positive log-concave functions.
5. **Expected exit times via $r \downarrow 0$ differentiation**: monotone-convergence equivalence
   between $\lim_{r \downarrow 0} (1 - \mathbb{E}[e^{-r\tau}]) / r = c$ and integrability /
   expectation $\mathbb{E}[\tau] = c$ for measurable $\tau : \Omega \to [0, \infty]$, together with
   the two $r \downarrow 0$ limit formulas for Pistorius's reflected exit-time Laplace transforms.
6. **Concrete positive and negative witnesses**: exponential drift $\psi(w) = w$ ($r \ge 0$),
   Brownian motion $\psi(w) = w^2 / 2$ ($r = 0$ and $r > 0$), and the zero-function negative
   witness.

## Main declarations

- `ProbabilityTheory.laplaceRightInverse`, `ProbabilityTheory.laplaceRightInverse_def`,
  `ProbabilityTheory.laplaceRightInverse_nonneg`, `ProbabilityTheory.psi_laplaceRightInverse_eq`,
  `ProbabilityTheory.psi_gt_of_gt_laplaceRightInverse`,
  `ProbabilityTheory.strictMonoOn_psi_Ici_laplaceRightInverse_zero`,
  `ProbabilityTheory.laplaceRightInverse_strictMono`,
  `ProbabilityTheory.laplaceRightInverse_pos_of_pos`,
  `ProbabilityTheory.continuousOn_laplaceRightInverse`,
  `ProbabilityTheory.tendsto_laplaceRightInverse_atTop`: right inverse $\Phi(r)$ of a convex
  Laplace exponent $\psi$.
- `ProbabilityTheory.IsScaleFunction`, `ProbabilityTheory.isScaleFunction_iff`,
  `ProbabilityTheory.IsScaleFunction.eq_of_isScaleFunction`: canonical $r$-scale function predicate
  and Lerch Laplace-transform uniqueness.
- `ProbabilityTheory.scaleFunctionBar`, `ProbabilityTheory.scaleFunctionBar_def`,
  `ProbabilityTheory.scaleFunctionK`, `ProbabilityTheory.scaleFunctionK_def`,
  `ProbabilityTheory.continuous_scaleFunctionK`, `ProbabilityTheory.monotone_scaleFunctionK`,
  `ProbabilityTheory.convexOn_scaleFunctionK`, `ProbabilityTheory.integral_exp_mul_scaleFunctionK`:
  integrated scale functions $\bar{W}$ and $K^{(r)}$ with regularity, convexity, and Laplace
  transform APIs.
- `ProbabilityTheory.rightDeriv`, `ProbabilityTheory.rightDeriv_def`,
  `ProbabilityTheory.hasDerivWithinAt_rightDeriv_of_logConcave`: right derivative and
  right-differentiability of positive log-concave functions.
- `ProbabilityTheory.ae_ne_top_and_integral_eq_of_tendsto_one_sub_expNeg_div`,
  `ProbabilityTheory.tendsto_one_sub_integral_exp_neg_div_nhdsGT`,
  `ProbabilityTheory.tendsto_one_sub_scaleFunctionK_div_nhdsGT`,
  `ProbabilityTheory.tendsto_one_sub_pistoriusStorage_div_nhdsGT`: $r \downarrow 0$ differentiation
  for expected exit times and scale-function quotients.
- `ProbabilityTheory.isScaleFunction_drift`, `ProbabilityTheory.isScaleFunction_brownian_zero`,
  `ProbabilityTheory.isScaleFunction_brownian_pos`,
  `ProbabilityTheory.not_isScaleFunction_drift_zero`: explicit positive and negative witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: Right inverse of a convex Laplace exponent -/

section LaplaceRightInverse

/-- The right inverse $\Phi(r) = \sup \{w \ge 0 \mid \psi(w) \le r\}$ of a real function $\psi$,
used for the Laplace exponent of a spectrally one-sided Lévy process. -/
@[expose] def laplaceRightInverse (ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  sSup {w : ℝ | 0 ≤ w ∧ ψ w ≤ r}

/-- Unfolding identity for `ProbabilityTheory.laplaceRightInverse`. -/
theorem laplaceRightInverse_def (ψ : ℝ → ℝ) (r : ℝ) :
    laplaceRightInverse ψ r = sSup {w : ℝ | 0 ≤ w ∧ ψ w ≤ r} :=
  rfl

private theorem laplaceRightInverse_set_nonempty {ψ : ℝ → ℝ} (h0 : ψ 0 = 0) {r : ℝ} (hr : 0 ≤ r) :
    {w : ℝ | 0 ≤ w ∧ ψ w ≤ r}.Nonempty :=
  ⟨0, le_rfl, h0.le.trans hr⟩

private theorem laplaceRightInverse_set_bddAbove {ψ : ℝ → ℝ}
    (htop : Tendsto ψ atTop atTop) (r : ℝ) :
    BddAbove {w : ℝ | 0 ≤ w ∧ ψ w ≤ r} := by
  rw [tendsto_atTop_atTop] at htop
  obtain ⟨M, hM⟩ := htop (r + 1)
  refine ⟨max M 0, fun w hw ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hMw : M ≤ w := (le_max_left M 0).trans hlt.le
  linarith [hM w hMw, hw.2]

private theorem laplaceRightInverse_set_isClosed {ψ : ℝ → ℝ} (hcont : ContinuousOn ψ (Ici 0))
    (r : ℝ) : IsClosed {w : ℝ | 0 ≤ w ∧ ψ w ≤ r} := by
  have h1 : IsClosed (Ici (0 : ℝ)) := isClosed_Ici
  have h2 : {w : ℝ | 0 ≤ w ∧ ψ w ≤ r} = Ici (0 : ℝ) ∩ ψ ⁻¹' Iic r := by
    ext w; simp [Set.mem_Ici, Set.mem_Iic]
  rw [h2]
  exact hcont.preimage_isClosed_of_isClosed h1 isClosed_Iic

/-- For a continuous function $\psi$ on $[0, \infty)$ with $\psi(0) = 0$ and
$\lim_{w \to \infty} \psi(w) = \infty$, the right inverse $\Phi(r)$ is nonnegative for $r \ge 0$. -/
theorem laplaceRightInverse_nonneg {ψ : ℝ → ℝ} (h0 : ψ 0 = 0)
    (htop : Tendsto ψ atTop atTop) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ laplaceRightInverse ψ r := by
  rw [laplaceRightInverse_def]
  exact le_csSup (laplaceRightInverse_set_bddAbove htop r) ⟨le_rfl, h0.le.trans hr⟩

/-- If $w > \Phi(r)$ and $\psi$ diverges at $+\infty$ with $\psi(0) = 0$ and $r \ge 0$, then
$r < \psi(w)$. -/
theorem psi_gt_of_gt_laplaceRightInverse {ψ : ℝ → ℝ} (h0 : ψ 0 = 0)
    (htop : Tendsto ψ atTop atTop) {r w : ℝ} (hr : 0 ≤ r) (hw : laplaceRightInverse ψ r < w) :
    r < ψ w := by
  by_contra hle
  push Not at hle
  have hw0 : 0 ≤ w := (laplaceRightInverse_nonneg h0 htop hr).trans hw.le
  have hmem : w ∈ {x : ℝ | 0 ≤ x ∧ ψ x ≤ r} := ⟨hw0, hle⟩
  exact hw.not_ge (le_csSup (laplaceRightInverse_set_bddAbove htop r) hmem)

/-- For a continuous function $\psi$ on $[0, \infty)$ with $\psi(0) = 0$ and
$\lim_{w \to \infty} \psi(w) = \infty$, $\psi(\Phi(r)) = r$ for every $r \ge 0$. -/
theorem psi_laplaceRightInverse_eq {ψ : ℝ → ℝ} (hcont : ContinuousOn ψ (Ici 0))
    (h0 : ψ 0 = 0) (htop : Tendsto ψ atTop atTop) {r : ℝ} (hr : 0 ≤ r) :
    ψ (laplaceRightInverse ψ r) = r := by
  have hne := laplaceRightInverse_set_nonempty h0 hr
  have hbdd := laplaceRightInverse_set_bddAbove htop r
  have hcl := laplaceRightInverse_set_isClosed hcont r
  have hmem : laplaceRightInverse ψ r ∈ {w : ℝ | 0 ≤ w ∧ ψ w ≤ r} := by
    rw [laplaceRightInverse_def]
    exact hcl.csSup_mem hne hbdd
  refine le_antisymm hmem.2 ?_
  have hlim : Tendsto (fun n : ℕ ↦ ψ (laplaceRightInverse ψ r + (1 : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 (ψ (laplaceRightInverse ψ r))) := by
    have hcont_at : ContinuousWithinAt ψ (Ici 0) (laplaceRightInverse ψ r) := hcont _ hmem.1
    refine hcont_at.tendsto.comp ?_
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa only [add_zero] using tendsto_const_nhds.add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · exact Eventually.of_forall fun n ↦
        Set.mem_Ici.mpr (add_nonneg hmem.1 (by positivity))
  refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
  exact (psi_gt_of_gt_laplaceRightInverse h0 htop hr
    (lt_add_of_pos_right _ (by positivity))).le

/-- A convex continuous function $\psi$ on $[0, \infty)$ with $\psi(0) = 0$ and
$\lim_{w \to \infty} \psi(w) = \infty$ is strictly increasing on $[\Phi(0), \infty)$. -/
theorem strictMonoOn_psi_Ici_laplaceRightInverse_zero {ψ : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Ici 0) ψ) (hcont : ContinuousOn ψ (Ici 0))
    (h0 : ψ 0 = 0) (htop : Tendsto ψ atTop atTop) :
    StrictMonoOn ψ (Ici (laplaceRightInverse ψ 0)) := by
  set Φ0 := laplaceRightInverse ψ 0
  have hΦ0_nonneg : 0 ≤ Φ0 := laplaceRightInverse_nonneg h0 htop le_rfl
  have hψΦ0 : ψ Φ0 = 0 := psi_laplaceRightInverse_eq hcont h0 htop le_rfl
  intro u hu v hv huv
  have hu0 : 0 ≤ u := hΦ0_nonneg.trans hu
  have hv0 : 0 ≤ v := hΦ0_nonneg.trans hv
  rcases eq_or_lt_of_le hu with rfl | hΦ0_lt_u
  · rw [hψΦ0]
    exact psi_gt_of_gt_laplaceRightInverse h0 htop le_rfl huv
  · have hψu_pos : 0 < ψ u := psi_gt_of_gt_laplaceRightInverse h0 htop le_rfl hΦ0_lt_u
    have hsec : (ψ u - ψ Φ0) / (u - Φ0) ≤ (ψ v - ψ Φ0) / (v - Φ0) :=
      hconv.secant_mono hΦ0_nonneg hu0 hv0 hΦ0_lt_u.ne' (hΦ0_lt_u.trans huv).ne' huv.le
    rw [hψΦ0, sub_zero, sub_zero] at hsec
    have hu_sub : 0 < u - Φ0 := sub_pos.mpr hΦ0_lt_u
    have hv_sub : 0 < v - Φ0 := sub_pos.mpr (hΦ0_lt_u.trans huv)
    have hmul : ψ u * (v - Φ0) ≤ ψ v * (u - Φ0) := by
      rwa [div_le_div_iff₀ hu_sub hv_sub] at hsec
    have hlt : ψ u * (u - Φ0) < ψ u * (v - Φ0) :=
      mul_lt_mul_of_pos_left (sub_lt_sub_right huv Φ0) hψu_pos
    exact lt_of_mul_lt_mul_right (hlt.trans_le hmul) hu_sub.le

/-- Any point $w \ge \Phi(0)$ satisfies $\Phi(\psi(w)) = w$. -/
theorem laplaceRightInverse_psi_eq {ψ : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Ici 0) ψ) (hcont : ContinuousOn ψ (Ici 0))
    (h0 : ψ 0 = 0) (htop : Tendsto ψ atTop atTop)
    {w : ℝ} (hw : laplaceRightInverse ψ 0 ≤ w) :
    laplaceRightInverse ψ (ψ w) = w := by
  have hΦ0_nonneg : 0 ≤ laplaceRightInverse ψ 0 := laplaceRightInverse_nonneg h0 htop le_rfl
  have hstrict := strictMonoOn_psi_Ici_laplaceRightInverse_zero hconv hcont h0 htop
  have hψw_nonneg : 0 ≤ ψ w := by
    rcases eq_or_lt_of_le hw with rfl | hlt
    · rw [psi_laplaceRightInverse_eq hcont h0 htop le_rfl]
    · exact (psi_gt_of_gt_laplaceRightInverse h0 htop le_rfl hlt).le
  have hle : w ≤ laplaceRightInverse ψ (ψ w) := by
    rw [laplaceRightInverse_def]
    exact le_csSup (laplaceRightInverse_set_bddAbove htop (ψ w)) ⟨hΦ0_nonneg.trans hw, le_rfl⟩
  refine le_antisymm ?_ hle
  by_contra hlt
  push Not at hlt
  have hgt : ψ w < ψ (laplaceRightInverse ψ (ψ w)) :=
    hstrict hw (hw.trans hlt.le) hlt
  rw [psi_laplaceRightInverse_eq hcont h0 htop hψw_nonneg] at hgt
  exact lt_irrefl _ hgt

/-- The right inverse $\Phi$ of a continuous Laplace exponent $\psi$ with $\psi(0) = 0$ and
$\lim_{w \to \infty} \psi(w) = \infty$ is strictly increasing on $[0, \infty)$. -/
theorem laplaceRightInverse_strictMono {ψ : ℝ → ℝ}
    (hcont : ContinuousOn ψ (Ici 0)) (h0 : ψ 0 = 0) (htop : Tendsto ψ atTop atTop) :
    StrictMonoOn (laplaceRightInverse ψ) (Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hmono : laplaceRightInverse ψ r₁ ≤ laplaceRightInverse ψ r₂ := by
    rw [laplaceRightInverse_def, laplaceRightInverse_def]
    refine csSup_le_csSup (laplaceRightInverse_set_bddAbove htop r₂)
      (laplaceRightInverse_set_nonempty h0 hr₁) fun w hw ↦ ⟨hw.1, hw.2.trans hlt.le⟩
  refine lt_of_le_of_ne hmono fun heq ↦ ?_
  have h1 := psi_laplaceRightInverse_eq hcont h0 htop hr₁
  have h2 := psi_laplaceRightInverse_eq hcont h0 htop hr₂
  rw [heq] at h1
  linarith

/-- For $r > 0$, the right inverse $\Phi(r)$ is strictly positive. -/
theorem laplaceRightInverse_pos_of_pos {ψ : ℝ → ℝ}
    (hcont : ContinuousOn ψ (Ici 0)) (h0 : ψ 0 = 0) (htop : Tendsto ψ atTop atTop)
    {r : ℝ} (hr : 0 < r) :
    0 < laplaceRightInverse ψ r :=
  (laplaceRightInverse_nonneg h0 htop le_rfl).trans_lt
    (laplaceRightInverse_strictMono hcont h0 htop le_rfl hr.le hr)

/-- The right inverse $\Phi$ of a convex continuous Laplace exponent $\psi$ is continuous on
$[0, \infty)$. -/
theorem continuousOn_laplaceRightInverse {ψ : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Ici 0) ψ) (hcont : ContinuousOn ψ (Ici 0))
    (h0 : ψ 0 = 0) (htop : Tendsto ψ atTop atTop) :
    ContinuousOn (laplaceRightInverse ψ) (Ici 0) := by
  have hstrict := laplaceRightInverse_strictMono hcont h0 htop
  have hψstrict := strictMonoOn_psi_Ici_laplaceRightInverse_zero hconv hcont h0 htop
  have hψΦ0 : ψ (laplaceRightInverse ψ 0) = 0 := psi_laplaceRightInverse_eq hcont h0 htop le_rfl
  have himg : laplaceRightInverse ψ '' Ici 0 = Ici (laplaceRightInverse ψ 0) := by
    ext w
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact hstrict.monotoneOn le_rfl hr hr
    · intro hw
      have hψw_nonneg : 0 ≤ ψ w := by
        rw [← hψΦ0]
        exact hψstrict.monotoneOn le_rfl hw hw
      exact ⟨ψ w, hψw_nonneg, laplaceRightInverse_psi_eq hconv hcont h0 htop hw⟩
  intro r hr
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · exact hstrict.continuousWithinAt_right_of_image_mem_nhdsWithin self_mem_nhdsWithin
      (by rw [himg]; exact self_mem_nhdsWithin)
  · have hca : ContinuousAt (laplaceRightInverse ψ) r :=
      hstrict.continuousAt_of_image_mem_nhds (Ici_mem_nhds hrpos) (by
        rw [himg]
        exact Ici_mem_nhds (hstrict le_rfl hr hrpos))
    exact hca.continuousWithinAt

/-- The right inverse $\Phi(r)$ diverges to $+\infty$ as $r \to \infty$. -/
theorem tendsto_laplaceRightInverse_atTop {ψ : ℝ → ℝ} (htop : Tendsto ψ atTop atTop) :
    Tendsto (laplaceRightInverse ψ) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  set w := max M 0
  have hw0 : 0 ≤ w := le_max_right M 0
  refine ⟨max (ψ w) 0, fun r hr ↦ ?_⟩
  have hwr : ψ w ≤ r := (le_max_left _ _).trans hr
  have hle : w ≤ laplaceRightInverse ψ r := by
    rw [laplaceRightInverse_def]
    exact le_csSup (laplaceRightInverse_set_bddAbove htop r) ⟨hw0, hwr⟩
  exact (le_max_left M 0).trans hle

end LaplaceRightInverse

/-! ### Section 2: Scale functions and Lerch Laplace-transform uniqueness -/

section IsScaleFunction

/-- A function $W : \mathbb{R} \to \mathbb{R}$ is an **$r$-scale function** for a Laplace exponent
$\psi : \mathbb{R} \to \mathbb{R}$ at rate $r \ge 0$ if $W$ vanishes on $(-\infty, 0)$, is
nonnegative and continuous on $[0, \infty)$, and for every $w > \Phi(r)$ satisfies
$\int_0^\infty e^{-w y} W(y)\,\mathrm{d}y = (\psi(w) - r)^{-1}$. -/
@[expose] def IsScaleFunction (ψ : ℝ → ℝ) (r : ℝ) (W : ℝ → ℝ) : Prop :=
  0 ≤ r ∧ (∀ x < 0, W x = 0) ∧ (∀ x ≥ 0, 0 ≤ W x) ∧ ContinuousOn W (Ici 0) ∧
    ∀ w > laplaceRightInverse ψ r,
      IntegrableOn (fun y ↦ Real.exp (-w * y) * W y) (Ioi 0) volume ∧
        ∫ y in Ioi 0, Real.exp (-w * y) * W y = (ψ w - r)⁻¹

/-- Equivalence unfolding `ProbabilityTheory.IsScaleFunction`. -/
@[simp, grind =]
theorem isScaleFunction_iff {ψ : ℝ → ℝ} {r : ℝ} {W : ℝ → ℝ} :
    IsScaleFunction ψ r W ↔
      0 ≤ r ∧ (∀ x < 0, W x = 0) ∧ (∀ x ≥ 0, 0 ≤ W x) ∧ ContinuousOn W (Ici 0) ∧
        ∀ w > laplaceRightInverse ψ r,
          IntegrableOn (fun y ↦ Real.exp (-w * y) * W y) (Ioi 0) volume ∧
            ∫ y in Ioi 0, Real.exp (-w * y) * W y = (ψ w - r)⁻¹ :=
  Iff.rfl

namespace IsScaleFunction

variable {ψ : ℝ → ℝ} {r : ℝ} {W : ℝ → ℝ}

theorem rate_nonneg (hW : IsScaleFunction ψ r W) : 0 ≤ r := hW.1

theorem eq_zero_of_neg (hW : IsScaleFunction ψ r W) {x : ℝ} (hx : x < 0) : W x = 0 :=
  hW.2.1 x hx

theorem nonneg_of_nonneg (hW : IsScaleFunction ψ r W) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ W x :=
  hW.2.2.1 x hx

theorem nonneg (hW : IsScaleFunction ψ r W) (x : ℝ) : 0 ≤ W x := by
  rcases lt_or_ge x 0 with hx | hx
  · rw [hW.eq_zero_of_neg hx]
  · exact hW.nonneg_of_nonneg hx

theorem continuousOn (hW : IsScaleFunction ψ r W) : ContinuousOn W (Ici 0) :=
  hW.2.2.2.1

theorem integrableOn_exp_mul (hW : IsScaleFunction ψ r W) {w : ℝ}
    (hw : laplaceRightInverse ψ r < w) :
    IntegrableOn (fun y ↦ Real.exp (-w * y) * W y) (Ioi 0) volume :=
  (hW.2.2.2.2 w hw).1

theorem integral_exp_mul (hW : IsScaleFunction ψ r W) {w : ℝ}
    (hw : laplaceRightInverse ψ r < w) :
    ∫ y in Ioi 0, Real.exp (-w * y) * W y = (ψ w - r)⁻¹ :=
  (hW.2.2.2.2 w hw).2

/-- **Lerch uniqueness of $r$-scale functions**: two $r$-scale functions for the same $(\psi, r)$
agree everywhere on $\mathbb{R}$. -/
theorem eq_of_isScaleFunction {W₁ W₂ : ℝ → ℝ}
    (hW₁ : IsScaleFunction ψ r W₁) (hW₂ : IsScaleFunction ψ r W₂) :
    ∀ x, W₁ x = W₂ x := by
  set s₀ : ℝ := laplaceRightInverse ψ r + 1
  have hs₀ : laplaceRightInverse ψ r < s₀ := lt_add_one _
  have hconv : ∀ (W : ℝ → ℝ) (s : ℝ),
      (fun t : ℝ ↦ Real.exp (-(s * t)) * W t) = fun t ↦ Real.exp (-s * t) * W t := fun _ _ ↦ by
    ext t; simp [neg_mul]
  have hEqOn : EqOn W₁ W₂ (Ioi 0) :=
    eq_of_laplace_eq_of_continuousOn
      (hW₁.continuousOn.mono Ioi_subset_Ici_self)
      (hW₂.continuousOn.mono Ioi_subset_Ici_self)
      (by simpa only [hconv] using hW₁.integrableOn_exp_mul hs₀)
      (by simpa only [hconv] using hW₂.integrableOn_exp_mul hs₀)
      fun s hs ↦ by
        have hlt : laplaceRightInverse ψ r < s := hs₀.trans_le hs
        simpa only [hconv] using (hW₁.integral_exp_mul hlt).trans (hW₂.integral_exp_mul hlt).symm
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [hW₁.eq_zero_of_neg hx, hW₂.eq_zero_of_neg hx]
  · have ht1 : Tendsto W₁ (𝓝[>] (0 : ℝ)) (𝓝 (W₁ 0)) :=
      (hW₁.continuousOn 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have ht2 : Tendsto W₂ (𝓝[>] (0 : ℝ)) (𝓝 (W₂ 0)) :=
      (hW₂.continuousOn 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    exact tendsto_nhds_unique ht1 (ht2.congr' (eventually_nhdsWithin_of_forall fun _ hy ↦
      (hEqOn hy).symm))
  · exact hEqOn hx

end IsScaleFunction

end IsScaleFunction

/-! ### Section 3: Integrated scale functions $\bar{W}$ and $K^{(r)}$ -/

section IntegratedScaleFunctions

/-- The integrated scale function $\bar{W}(x) = \int_0^x W(y)\,\mathrm{d}y$. -/
@[expose] def scaleFunctionBar (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, W y

/-- Unfolding identity for `ProbabilityTheory.scaleFunctionBar`. -/
theorem scaleFunctionBar_def (W : ℝ → ℝ) (x : ℝ) :
    scaleFunctionBar W x = ∫ y in (0 : ℝ)..x, W y :=
  rfl

@[simp, grind =]
theorem scaleFunctionBar_zero (W : ℝ → ℝ) : scaleFunctionBar W 0 = 0 := by
  simp [scaleFunctionBar]

/-- If `W₁` and `W₂` agree on `[0, ∞)`, then their integrated scale functions agree for `x ≥ 0`. -/
theorem scaleFunctionBar_congr_Ici {W₁ W₂ : ℝ → ℝ} (h : EqOn W₁ W₂ (Ici 0)) {x : ℝ}
    (hx : 0 ≤ x) : scaleFunctionBar W₁ x = scaleFunctionBar W₂ x := by
  rw [scaleFunctionBar_def, scaleFunctionBar_def]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le hx] at hy
  exact h hy.1

/-- If `W` vanishes on `(-∞, 0)`, then `scaleFunctionBar W x = 0` for all `x < 0`. -/
theorem scaleFunctionBar_of_neg {W : ℝ → ℝ} (hW_neg : ∀ z < 0, W z = 0) {x : ℝ} (hx : x < 0) :
    scaleFunctionBar W x = 0 := by
  rw [scaleFunctionBar_def, intervalIntegral.integral_symm]
  have hne : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by rw [ae_iff]; simp
  have hsub : ∫ y in x..0, W y = ∫ _ in x..0, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hne] with y hy hmem
    rw [uIoc_of_le hx.le] at hmem
    exact hW_neg y (lt_of_le_of_ne hmem.2 hy)
  rw [hsub, intervalIntegral.integral_zero, neg_zero]

/-- Nonnegativity of $\bar{W}(x)$ for $x \ge 0$ when $W \ge 0$ on $[0, \infty)$. -/
theorem scaleFunctionBar_nonneg {W : ℝ → ℝ} (hW : ∀ y ≥ 0, 0 ≤ W y) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ scaleFunctionBar W x := by
  rw [scaleFunctionBar_def]
  exact intervalIntegral.integral_nonneg hx fun y hy ↦ hW y hy.1

/-- Monotonicity of $\bar{W}$ on $[0, \infty)$ for a continuous nonnegative function $W$ on
$[0, \infty)$. -/
theorem monotoneOn_scaleFunctionBar {W : ℝ → ℝ} (hW_cont : ContinuousOn W (Ici 0))
    (hW_nonneg : ∀ y ≥ 0, 0 ≤ W y) :
    MonotoneOn (scaleFunctionBar W) (Ici 0) := by
  intro x hx y hy hxy
  rw [scaleFunctionBar_def, scaleFunctionBar_def]
  have hint_x : IntervalIntegrable W volume 0 x :=
    (hW_cont.mono (by rw [uIcc_of_le hx]; exact fun t ht ↦ ht.1)).intervalIntegrable
  have hint_xy : IntervalIntegrable W volume x y :=
    (hW_cont.mono (by rw [uIcc_of_le hxy]; exact fun t ht ↦ hx.trans ht.1)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_x hint_xy]
  exact le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg hxy fun t ht ↦ hW_nonneg t (hx.trans ht.1))

/-- Right-sided derivative of $\bar{W}$ on $[0, \infty)$ when $W$ is continuous on $[0, \infty)$. -/
theorem hasDerivWithinAt_scaleFunctionBar {W : ℝ → ℝ} (hW_cont : ContinuousOn W (Ici 0))
    {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (scaleFunctionBar W) (W x) (Ici 0) x := by
  have hmeas : ∀ b ≥ (0 : ℝ), IntervalIntegrable W volume 0 b := fun b hb ↦
    (hW_cont.mono (by rw [uIcc_of_le hb]; exact fun t ht ↦ ht.1)).intervalIntegrable
  have hIcc_cont : ContinuousOn W (Icc 0 (x + 1)) :=
    hW_cont.mono fun t ht ↦ ht.1
  have _ : Fact (x ∈ Icc 0 (x + 1)) := ⟨⟨hx, by linarith⟩⟩
  have hderiv_Icc : HasDerivWithinAt (scaleFunctionBar W) (W x) (Icc 0 (x + 1)) x :=
    intervalIntegral.integral_hasDerivWithinAt_right
      (hmeas x hx)
      (hIcc_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x)
      (hIcc_cont x ⟨hx, by linarith⟩)
  refine hderiv_Icc.mono_of_mem_nhdsWithin ?_
  rw [mem_nhdsWithin]
  exact ⟨Iio (x + 1), isOpen_Iio, lt_add_one x, fun t ⟨ht1, ht2⟩ ↦ ⟨ht2, ht1.le⟩⟩

/-- Two-sided derivative of $\bar{W}$ at every $x > 0$ when $W$ is continuous on $[0, \infty)$. -/
theorem hasDerivAt_scaleFunctionBar {W : ℝ → ℝ} (hW_cont : ContinuousOn W (Ici 0))
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (scaleFunctionBar W) (W x) x :=
  (hasDerivWithinAt_scaleFunctionBar hW_cont hx.le).hasDerivAt (Ici_mem_nhds hx)

/-- Continuity of $\bar{W}$ on $[0, \infty)$ when $W$ is continuous on $[0, \infty)$. -/
theorem continuousOn_scaleFunctionBar {W : ℝ → ℝ} (hW_cont : ContinuousOn W (Ici 0)) :
    ContinuousOn (scaleFunctionBar W) (Ici 0) :=
  fun _ hx ↦ (hasDerivWithinAt_scaleFunctionBar hW_cont hx).continuousWithinAt

/-- The second scale function $K^{(r)}(x) = 1 + r \int_0^x W^{(r)}(y)\,\mathrm{d}y$
(also denoted $Z^{(r)}(x)$ in the fluctuation-theory literature). -/
@[expose] def scaleFunctionK (r : ℝ) (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 + r * scaleFunctionBar W x

/-- Unfolding identity for `ProbabilityTheory.scaleFunctionK`. -/
theorem scaleFunctionK_def (r : ℝ) (W : ℝ → ℝ) (x : ℝ) :
    scaleFunctionK r W x = 1 + r * scaleFunctionBar W x :=
  rfl

@[simp, grind =]
theorem scaleFunctionK_zero (r : ℝ) (W : ℝ → ℝ) : scaleFunctionK r W 0 = 1 := by
  simp [scaleFunctionK]

@[simp, grind =]
theorem scaleFunctionK_zero_rate (W : ℝ → ℝ) (x : ℝ) : scaleFunctionK 0 W x = 1 := by
  simp [scaleFunctionK]

/-- If `W₁` and `W₂` agree on `[0, ∞)`, then `scaleFunctionK r W₁ x = scaleFunctionK r W₂ x` for
`x ≥ 0`. -/
theorem scaleFunctionK_congr_Ici (r : ℝ) {W₁ W₂ : ℝ → ℝ} (h : EqOn W₁ W₂ (Ici 0)) {x : ℝ}
    (hx : 0 ≤ x) : scaleFunctionK r W₁ x = scaleFunctionK r W₂ x := by
  rw [scaleFunctionK_def, scaleFunctionK_def, scaleFunctionBar_congr_Ici h hx]

/-- If `W` vanishes on `(-∞, 0)`, then `scaleFunctionK r W x = 1` for all `x < 0`. -/
theorem scaleFunctionK_of_neg (r : ℝ) {W : ℝ → ℝ} (hW_neg : ∀ z < 0, W z = 0) {x : ℝ}
    (hx : x < 0) : scaleFunctionK r W x = 1 := by
  rw [scaleFunctionK_def, scaleFunctionBar_of_neg hW_neg hx, mul_zero, add_zero]

/-- Lower bound $1 \le K^{(r)}(x)$ for $r \ge 0$, $x \ge 0$, and $W \ge 0$ on $[0, \infty)$. -/
theorem one_le_scaleFunctionK {r : ℝ} (hr : 0 ≤ r) {W : ℝ → ℝ} (hW : ∀ y ≥ 0, 0 ≤ W y)
    {x : ℝ} (hx : 0 ≤ x) : 1 ≤ scaleFunctionK r W x := by
  rw [scaleFunctionK_def]
  exact le_add_of_nonneg_right (mul_nonneg hr (scaleFunctionBar_nonneg hW hx))

/-- Global lower bound $1 \le K^{(r)}(x)$ for all $x \in \mathbb{R}$ when $r \ge 0$, $W$ vanishes on
$(-\infty, 0)$, and $W \ge 0$ on $[0, \infty)$. -/
theorem one_le_scaleFunctionK_of_eq_zero_of_neg {r : ℝ} (hr : 0 ≤ r) {W : ℝ → ℝ}
    (hW_neg : ∀ z < 0, W z = 0) (hW : ∀ y ≥ 0, 0 ≤ W y) (x : ℝ) : 1 ≤ scaleFunctionK r W x := by
  by_cases hx : 0 ≤ x
  · exact one_le_scaleFunctionK hr hW hx
  · rw [scaleFunctionK_of_neg r hW_neg (not_le.mp hx)]

/-- Strict positivity $0 < K^{(r)}(x)$ for $r \ge 0$, $x \ge 0$, and $W \ge 0$ on $[0, \infty)$. -/
theorem scaleFunctionK_pos {r : ℝ} (hr : 0 ≤ r) {W : ℝ → ℝ} (hW : ∀ y ≥ 0, 0 ≤ W y)
    {x : ℝ} (hx : 0 ≤ x) : 0 < scaleFunctionK r W x :=
  zero_lt_one.trans_le (one_le_scaleFunctionK hr hW hx)

/-- Global strict positivity $0 < K^{(r)}(x)$ for all $x \in \mathbb{R}$ when $r \ge 0$, $W$
vanishes on $(-\infty, 0)$, and $W \ge 0$ on $[0, \infty)$. -/
theorem scaleFunctionK_pos_of_eq_zero_of_neg {r : ℝ} (hr : 0 ≤ r) {W : ℝ → ℝ}
    (hW_neg : ∀ z < 0, W z = 0) (hW : ∀ y ≥ 0, 0 ≤ W y) (x : ℝ) : 0 < scaleFunctionK r W x :=
  zero_lt_one.trans_le (one_le_scaleFunctionK_of_eq_zero_of_neg hr hW_neg hW x)

/-- Right/within derivative of $K^{(r)}$ on $[0, \infty)$: $(K^{(r)})'_+(x) = r W(x)$. -/
theorem hasDerivWithinAt_scaleFunctionK_Ici (r : ℝ) {W : ℝ → ℝ} (hW_cont : ContinuousOn W (Ici 0))
    {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (scaleFunctionK r W) (r * W x) (Ici 0) x := by
  change HasDerivWithinAt (fun y ↦ 1 + r * scaleFunctionBar W y) (r * W x) (Ici 0) x
  exact ((hasDerivWithinAt_scaleFunctionBar hW_cont hx).const_mul r).const_add (1 : ℝ)

/-- Derivative of $K^{(r)}$ at $x > 0$: $(K^{(r)})'(x) = r W(x)$. -/
theorem hasDerivAt_scaleFunctionK (r : ℝ) {W : ℝ → ℝ} (hW_cont : ContinuousOn W (Ici 0))
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (scaleFunctionK r W) (r * W x) x := by
  change HasDerivAt (fun y ↦ 1 + r * scaleFunctionBar W y) (r * W x) x
  exact ((hasDerivAt_scaleFunctionBar hW_cont hx).const_mul r).const_add (1 : ℝ)

/-- For $x < 0$ and $W$ vanishing on $(-\infty, 0)$, $K^{(r)}$ has derivative $0$ at $x$. -/
theorem hasDerivAt_scaleFunctionK_of_neg (r : ℝ) {W : ℝ → ℝ} (hW_neg : ∀ z < 0, W z = 0)
    {x : ℝ} (hx : x < 0) : HasDerivAt (scaleFunctionK r W) 0 x := by
  refine (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hx] with y hy
  exact scaleFunctionK_of_neg r hW_neg hy

/-- If $W$ is continuous on $[0, \infty)$, vanishes on $(-\infty, 0)$, and satisfies $W(0) = 0$,
then $K^{(r)}$ is differentiable at $0$ with derivative $0$. -/
theorem hasDerivAt_scaleFunctionK_zero (r : ℝ) {W : ℝ → ℝ} (hW_cont : ContinuousOn W (Ici 0))
    (hW_neg : ∀ z < 0, W z = 0) (hW0 : W 0 = 0) :
    HasDerivAt (scaleFunctionK r W) 0 0 := by
  have hright : HasDerivWithinAt (scaleFunctionK r W) 0 (Ici 0) 0 := by
    simpa [hW0] using hasDerivWithinAt_scaleFunctionK_Ici r hW_cont le_rfl
  have hleft : HasDerivWithinAt (scaleFunctionK r W) 0 (Iic 0) 0 := by
    refine (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (1 : ℝ)).congr (fun y hy ↦ ?_)
      (scaleFunctionK_zero r W)
    rcases eq_or_lt_of_le hy with rfl | hlt
    · exact scaleFunctionK_zero r W
    · exact scaleFunctionK_of_neg r hW_neg hlt
  have hunion : HasDerivWithinAt (scaleFunctionK r W) 0 (Iic 0 ∪ Ici 0) 0 :=
    hleft.union hright
  rw [Iic_union_Ici] at hunion
  exact hasDerivWithinAt_univ.mp hunion

/-- Continuity of $K^{(r)}$ on $[0, \infty)$ when $W$ is continuous on $[0, \infty)$. -/
theorem continuousOn_scaleFunctionK (r : ℝ) {W : ℝ → ℝ} (hW_cont : ContinuousOn W (Ici 0)) :
    ContinuousOn (scaleFunctionK r W) (Ici 0) :=
  continuousOn_const.add (continuousOn_const.mul (continuousOn_scaleFunctionBar hW_cont))

/-- Global continuity of $K^{(r)}$ on $\mathbb{R}$ when $W$ is continuous on $[0, \infty)$ and
vanishes on $(-\infty, 0)$. -/
theorem continuous_scaleFunctionK (r : ℝ) {W : ℝ → ℝ} (hW_cont : ContinuousOn W (Ici 0))
    (hW_neg : ∀ z < 0, W z = 0) : Continuous (scaleFunctionK r W) := by
  have h2 : ContinuousOn (scaleFunctionK r W) (Iic 0) := by
    refine (continuousOn_const (c := (1 : ℝ))).congr fun x hx ↦ ?_
    rcases eq_or_lt_of_le hx with rfl | hlt
    · exact scaleFunctionK_zero r W
    · exact scaleFunctionK_of_neg r hW_neg hlt
  have hunion : ContinuousOn (scaleFunctionK r W) (Iic 0 ∪ Ici 0) :=
    h2.union_of_isClosed (continuousOn_scaleFunctionK r hW_cont) isClosed_Iic isClosed_Ici
  rw [Iic_union_Ici] at hunion
  exact continuousOn_univ.mp hunion

/-- Monotonicity of $K^{(r)}$ on $[0, \infty)$ for $r \ge 0$ and continuous nonnegative $W$ on
$[0, \infty)$. -/
theorem monotoneOn_scaleFunctionK {r : ℝ} (hr : 0 ≤ r) {W : ℝ → ℝ}
    (hW_cont : ContinuousOn W (Ici 0)) (hW_nn : ∀ y ≥ 0, 0 ≤ W y) :
    MonotoneOn (scaleFunctionK r W) (Ici 0) := by
  intro x hx y hy hxy
  rw [scaleFunctionK_def, scaleFunctionK_def]
  have hbar := monotoneOn_scaleFunctionBar hW_cont hW_nn hx hy hxy
  nlinarith

/-- Global monotonicity of $K^{(r)}$ on $\mathbb{R}$ for $r \ge 0$ and continuous nonnegative $W$
on $[0, \infty)$ vanishing on $(-\infty, 0)$. -/
theorem monotone_scaleFunctionK {r : ℝ} (hr : 0 ≤ r) {W : ℝ → ℝ}
    (hW_cont : ContinuousOn W (Ici 0)) (hW_nn : ∀ y ≥ 0, 0 ≤ W y)
    (hW_neg : ∀ z < 0, W z = 0) : Monotone (scaleFunctionK r W) := by
  intro x y hxy
  by_cases hy : 0 ≤ y
  · by_cases hx : 0 ≤ x
    · exact monotoneOn_scaleFunctionK hr hW_cont hW_nn hx hy hxy
    · rw [scaleFunctionK_of_neg r hW_neg (not_le.mp hx)]
      exact one_le_scaleFunctionK hr hW_nn hy
  · rw [scaleFunctionK_of_neg r hW_neg (lt_of_le_of_lt hxy (not_le.mp hy)),
      scaleFunctionK_of_neg r hW_neg (not_le.mp hy)]

private lemma integral_sub_le_mul_of_monotoneOn {W : ℝ → ℝ} (hW_cont : ContinuousOn W (Ici 0))
    (hW_mono : MonotoneOn W (Ici 0)) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    (v - u) * W u ≤ ∫ t in u..v, W t ∧ ∫ t in u..v, W t ≤ (v - u) * W v := by
  have hint : IntervalIntegrable W volume u v :=
    (hW_cont.mono (by
      rw [uIcc_of_le huv]
      exact fun t ht ↦ le_trans hu ht.1)).intervalIntegrable
  constructor
  · have h1 := intervalIntegral.integral_mono_on huv intervalIntegrable_const hint fun t ht ↦
      hW_mono hu (le_trans hu ht.1) ht.1
    simpa [intervalIntegral.integral_const, smul_eq_mul] using h1
  · have h2 := intervalIntegral.integral_mono_on huv hint intervalIntegrable_const fun t ht ↦
      hW_mono (le_trans hu ht.1) (le_trans hu huv) ht.2
    simpa [intervalIntegral.integral_const, smul_eq_mul] using h2

private lemma convex_comb_scaleFunctionK_of_le {r : ℝ} (hr : 0 ≤ r) {W : ℝ → ℝ}
    (hW_cont : ContinuousOn W (Ici 0)) (hW_mono : MonotoneOn W (Ici 0))
    {x y a b : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    scaleFunctionK r W (a * x + b * y) ≤
      a * scaleFunctionK r W x + b * scaleFunctionK r W y := by
  set m := a * x + b * y
  have hxm : x ≤ m := by nlinarith
  have hmy : m ≤ y := by nlinarith
  have hm0 : 0 ≤ m := le_trans hx hxm
  rw [scaleFunctionK_def, scaleFunctionK_def, scaleFunctionK_def,
    scaleFunctionBar_def, scaleFunctionBar_def, scaleFunctionBar_def]
  have hint_xm : IntervalIntegrable W volume x m :=
    (hW_cont.mono (by rw [uIcc_of_le hxm]; exact fun t ht ↦ le_trans hx ht.1)).intervalIntegrable
  have hint_my : IntervalIntegrable W volume m y :=
    (hW_cont.mono (by rw [uIcc_of_le hmy]; exact fun t ht ↦ le_trans hm0 ht.1)).intervalIntegrable
  have hint_0x : IntervalIntegrable W volume 0 x :=
    (hW_cont.mono (by rw [uIcc_of_le hx]; exact fun t ht ↦ ht.1)).intervalIntegrable
  have hint_0m : IntervalIntegrable W volume 0 m :=
    (hW_cont.mono (by rw [uIcc_of_le hm0]; exact fun t ht ↦ ht.1)).intervalIntegrable
  have hsplit1 : (∫ t in (0 : ℝ)..m, W t) - ∫ t in (0 : ℝ)..x, W t = ∫ t in x..m, W t := by
    have := intervalIntegral.integral_add_adjacent_intervals hint_0x hint_xm
    linarith
  have hsplit2 : (∫ t in (0 : ℝ)..y, W t) - ∫ t in (0 : ℝ)..m, W t = ∫ t in m..y, W t := by
    have := intervalIntegral.integral_add_adjacent_intervals hint_0m hint_my
    linarith
  have hub := (integral_sub_le_mul_of_monotoneOn hW_cont hW_mono hx hxm).2
  have hlb := (integral_sub_le_mul_of_monotoneOn hW_cont hW_mono hm0 hmy).1
  have hmx : m - x = b * (y - x) := by dsimp only [m]; nlinarith
  have hym : y - m = a * (y - x) := by dsimp only [m]; nlinarith
  have hkey : a * (∫ t in x..m, W t) ≤ b * (∫ t in m..y, W t) := by
    calc a * (∫ t in x..m, W t)
        ≤ a * ((m - x) * W m) := mul_le_mul_of_nonneg_left hub ha
      _ = b * ((y - m) * W m) := by rw [hmx, hym]; ring
      _ ≤ b * (∫ t in m..y, W t) := mul_le_mul_of_nonneg_left hlb hb
  have hrkey : r * (a * (∫ t in x..m, W t)) ≤ r * (b * (∫ t in m..y, W t)) :=
    mul_le_mul_of_nonneg_left hkey hr
  have hdiff :
      a * (1 + r * ∫ t in (0 : ℝ)..x, W t) + b * (1 + r * ∫ t in (0 : ℝ)..y, W t) -
        (1 + r * ∫ t in (0 : ℝ)..m, W t) =
      r * (b * ∫ t in m..y, W t) - r * (a * ∫ t in x..m, W t) := by
    rw [← hsplit1, ← hsplit2]
    linear_combination (1 + r * ∫ t in (0 : ℝ)..m, W t) * hab
  linarith

/-- Convexity of $K^{(r)}$ on $[0, \infty)$ when $r \ge 0$ and $W$ is continuous and monotone on
$[0, \infty)$. -/
theorem convexOn_scaleFunctionK_Ici {r : ℝ} (hr : 0 ≤ r) {W : ℝ → ℝ}
    (hW_cont : ContinuousOn W (Ici 0)) (hW_mono : MonotoneOn W (Ici 0)) :
    ConvexOn ℝ (Ici 0) (scaleFunctionK r W) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases le_total x y with hxy | hyx
  · exact convex_comb_scaleFunctionK_of_le hr hW_cont hW_mono hx hxy ha hb hab
  · have h := convex_comb_scaleFunctionK_of_le hr hW_cont hW_mono hy hyx hb ha (by linarith)
    rw [add_comm (b * y) (a * x)] at h
    linarith

/-- Global convexity of $K^{(r)}$ on $\mathbb{R}$ when $r \ge 0$ and $W$ is continuous,
nonnegative, and monotone on $[0, \infty)$ and vanishes on $(-\infty, 0)$. -/
theorem convexOn_scaleFunctionK {r : ℝ} (hr : 0 ≤ r) {W : ℝ → ℝ}
    (hW_cont : ContinuousOn W (Ici 0)) (hW_mono : MonotoneOn W (Ici 0))
    (hW_nn : ∀ y ≥ 0, 0 ≤ W y) (hW_neg : ∀ z < 0, W z = 0) :
    ConvexOn ℝ Set.univ (scaleFunctionK r W) := by
  have hle : ∀ {x y a b : ℝ}, x ≤ y → 0 ≤ a → 0 ≤ b → a + b = 1 →
      scaleFunctionK r W (a * x + b * y) ≤
        a * scaleFunctionK r W x + b * scaleFunctionK r W y := by
    intro x y a b hxy ha hb hab
    set m := a * x + b * y
    by_cases hm : m ≤ 0
    · have hKm : scaleFunctionK r W m = 1 := by
        rcases eq_or_lt_of_le hm with h0 | hlt
        · rw [h0, scaleFunctionK_zero]
        · exact scaleFunctionK_of_neg r hW_neg hlt
      have hKx := one_le_scaleFunctionK_of_eq_zero_of_neg hr hW_neg hW_nn x
      have hKy := one_le_scaleFunctionK_of_eq_zero_of_neg hr hW_neg hW_nn y
      rw [hKm]
      nlinarith
    · push Not at hm
      by_cases hx : 0 ≤ x
      · exact convex_comb_scaleFunctionK_of_le hr hW_cont hW_mono hx hxy ha hb hab
      · push Not at hx
        have hy0 : 0 ≤ y := by nlinarith
        have hm_le : m ≤ a * 0 + b * y := by dsimp only [m]; nlinarith
        have hmono_step : scaleFunctionK r W m ≤ scaleFunctionK r W (a * 0 + b * y) :=
          monotoneOn_scaleFunctionK hr hW_cont hW_nn hm.le (hm.le.trans hm_le) hm_le
        have hconv_step :=
          convex_comb_scaleFunctionK_of_le hr hW_cont hW_mono le_rfl hy0 ha hb hab
        rw [scaleFunctionK_zero] at hconv_step
        rw [scaleFunctionK_of_neg r hW_neg hx]
        exact hmono_step.trans hconv_step
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases le_total x y with hxy | hyx
  · exact hle hxy ha hb hab
  · have h := hle hyx hb ha (by linarith)
    rw [add_comm (b * y) (a * x)] at h
    linarith

private lemma integrableOn_and_integral_exp_mul_scaleFunctionBar {ψ : ℝ → ℝ} {r w : ℝ}
    {W : ℝ → ℝ} (hW : IsScaleFunction ψ r W) (hw_pos : 0 < w)
    (hw : laplaceRightInverse ψ r < w) :
    IntegrableOn (fun x ↦ Real.exp (-w * x) * scaleFunctionBar W x) (Ioi 0) volume ∧
      ∫ x in Ioi (0 : ℝ), Real.exp (-w * x) * scaleFunctionBar W x =
        w⁻¹ * ∫ y in Ioi (0 : ℝ), Real.exp (-w * y) * W y := by
  set μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hW_aem : AEMeasurable W μ :=
    (hW.continuousOn.mono Ioi_subset_Ici_self).aemeasurable measurableSet_Ioi
  let G : ℝ × ℝ → ℝ≥0∞ :=
    {p : ℝ × ℝ | p.2 ≤ p.1}.indicator fun p ↦ ENNReal.ofReal (Real.exp (-w * p.1) * W p.2)
  have hG_aem : AEMeasurable G (μ.prod μ) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      measurableSet_le measurable_snd measurable_fst
    have hprod_aem : AEMeasurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (-w * p.1) * W p.2))
        (μ.prod μ) :=
      ENNReal.measurable_ofReal.comp_aemeasurable <|
        ((Real.continuous_exp.measurable.comp
          (measurable_const.mul measurable_fst)).aemeasurable).mul hW_aem.comp_snd
    exact hprod_aem.indicator hset
  have hG_x : ∀ x ∈ Ioi (0 : ℝ),
      ∫⁻ y, G (x, y) ∂μ = ENNReal.ofReal (Real.exp (-w * x) * scaleFunctionBar W x) := by
    intro x hx
    have hG_eq : (fun y ↦ G (x, y)) =
        (Iic x).indicator (fun y ↦ ENNReal.ofReal (Real.exp (-w * x) * W y)) := by
      ext y; simp [G, Set.indicator, Set.mem_Iic]
    rw [hG_eq, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      inter_comm, Ioi_inter_Iic]
    have hint_Ioc : IntegrableOn (fun y ↦ Real.exp (-w * x) * W y) (Ioc 0 x) volume := by
      have hcont : ContinuousOn (fun y ↦ Real.exp (-w * x) * W y) (Icc 0 x) :=
        continuousOn_const.mul (hW.continuousOn.mono fun y hy ↦ hy.1)
      exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioc
        (ae_of_all _ fun y ↦ mul_nonneg (Real.exp_nonneg _) (hW.nonneg y)),
      ← intervalIntegral.integral_of_le hx.out.le, intervalIntegral.integral_const_mul,
      scaleFunctionBar_def]
  have hG_y : ∀ y ∈ Ioi (0 : ℝ),
      ∫⁻ x, G (x, y) ∂μ = ENNReal.ofReal (w⁻¹ * (Real.exp (-w * y) * W y)) := by
    intro y hy
    have hG_eq : (fun x ↦ G (x, y)) =
        (Ici y).indicator (fun x ↦ ENNReal.ofReal (Real.exp (-w * x) * W y)) := by
      ext x; simp [G, Set.indicator, Set.mem_Ici]
    have hinter : Ici y ∩ Ioi (0 : ℝ) = Ici y :=
      Set.inter_eq_left.mpr fun x hx ↦ lt_of_lt_of_le hy.out hx
    rw [hG_eq, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      hinter, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    have hneg : -w < 0 := neg_lt_zero.mpr hw_pos
    have hint_Ioi : IntegrableOn (fun x ↦ Real.exp (-w * x) * W y) (Ioi y) volume :=
      (integrableOn_exp_mul_Ioi hneg y).mul_const (W y)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioi
        (ae_of_all _ fun x ↦ mul_nonneg (Real.exp_nonneg _) (hW.nonneg y)),
      integral_mul_const, integral_exp_mul_Ioi hneg y]
    congr 1
    field_simp [hw_pos.ne']
  have htonelli :
      ∫⁻ x, ENNReal.ofReal (Real.exp (-w * x) * scaleFunctionBar W x) ∂μ =
        ∫⁻ y, ENNReal.ofReal (w⁻¹ * (Real.exp (-w * y) * W y)) ∂μ := by
    calc ∫⁻ x, ENNReal.ofReal (Real.exp (-w * x) * scaleFunctionBar W x) ∂μ
        = ∫⁻ x, ∫⁻ y, G (x, y) ∂μ ∂μ := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ (hG_x x hx).symm
      _ = ∫⁻ p, G p ∂(μ.prod μ) := (lintegral_prod G hG_aem).symm
      _ = ∫⁻ y, ∫⁻ x, G (x, y) ∂μ ∂μ := lintegral_prod_symm G hG_aem
      _ = ∫⁻ y, ENNReal.ofReal (w⁻¹ * (Real.exp (-w * y) * W y)) ∂μ :=
          setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ hG_y y hy
  have hint_rhs : IntegrableOn (fun y ↦ w⁻¹ * (Real.exp (-w * y) * W y)) (Ioi 0) volume :=
    (hW.integrableOn_exp_mul hw).const_mul w⁻¹
  have hbar_nn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ Real.exp (-w * x) * scaleFunctionBar W x := fun x hx ↦
    mul_nonneg (Real.exp_nonneg _) (scaleFunctionBar_nonneg (fun y hy ↦ hW.nonneg_of_nonneg hy)
      hx.out.le)
  have hbar_aesm : AEStronglyMeasurable (fun x ↦ Real.exp (-w * x) * scaleFunctionBar W x) μ := by
    have hcont : ContinuousOn (fun x ↦ Real.exp (-w * x) * scaleFunctionBar W x) (Ioi 0) :=
      (by fun_prop : Continuous fun x ↦ Real.exp (-w * x)).continuousOn.mul
        ((continuousOn_scaleFunctionBar hW.continuousOn).mono Ioi_subset_Ici_self)
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hfin : HasFiniteIntegral (fun x ↦ Real.exp (-w * x) * scaleFunctionBar W x) μ := by
    rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ hbar_nn)), htonelli]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_rhs
      (ae_of_all _ fun y ↦ mul_nonneg (inv_nonneg.mpr hw_pos.le)
        (mul_nonneg (Real.exp_nonneg _) (hW.nonneg y)))]
    exact ENNReal.ofReal_lt_top
  have hint_lhs : IntegrableOn (fun x ↦ Real.exp (-w * x) * scaleFunctionBar W x) (Ioi 0) volume :=
    ⟨hbar_aesm, hfin⟩
  refine ⟨hint_lhs, ?_⟩
  have hofReal :
      ENNReal.ofReal (∫ x in Ioi (0 : ℝ), Real.exp (-w * x) * scaleFunctionBar W x) =
        ENNReal.ofReal (w⁻¹ * ∫ y in Ioi (0 : ℝ), Real.exp (-w * y) * W y) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_lhs
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hbar_nn)),
      htonelli,
      ← ofReal_integral_eq_lintegral_ofReal hint_rhs
        (ae_of_all _ fun y ↦ mul_nonneg (inv_nonneg.mpr hw_pos.le)
          (mul_nonneg (Real.exp_nonneg _) (hW.nonneg y))),
      integral_const_mul]
  have hlhs_nn : 0 ≤ ∫ x in Ioi (0 : ℝ), Real.exp (-w * x) * scaleFunctionBar W x :=
    setIntegral_nonneg measurableSet_Ioi hbar_nn
  have hrhs_nn : 0 ≤ w⁻¹ * ∫ y in Ioi (0 : ℝ), Real.exp (-w * y) * W y :=
    mul_nonneg (inv_nonneg.mpr hw_pos.le)
      (setIntegral_nonneg measurableSet_Ioi fun y _ ↦
        mul_nonneg (Real.exp_nonneg _) (hW.nonneg y))
  exact (ENNReal.ofReal_eq_ofReal_iff hlhs_nn hrhs_nn).mp hofReal

/-- Integrability of `x ↦ e^{-w x} K^{(r)}(x)` on `(0, ∞)` for `w > max(0, Φ(r))`. -/
theorem integrableOn_exp_mul_scaleFunctionK {ψ : ℝ → ℝ} {r w : ℝ} {W : ℝ → ℝ}
    (hW : IsScaleFunction ψ r W) (hw_pos : 0 < w) (hw : laplaceRightInverse ψ r < w) :
    IntegrableOn (fun x ↦ Real.exp (-w * x) * scaleFunctionK r W x) (Ioi 0) volume := by
  have h1 : IntegrableOn (fun x ↦ Real.exp (-w * x)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hw_pos) 0
  have h2 : IntegrableOn (fun x ↦ r * (Real.exp (-w * x) * scaleFunctionBar W x)) (Ioi 0) volume :=
    (integrableOn_and_integral_exp_mul_scaleFunctionBar hW hw_pos hw).1.const_mul r
  refine (h1.add h2).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  simp only [Pi.add_apply, scaleFunctionK_def]
  ring

/-- **Laplace transform of the second $r$-scale function**: for `hW : IsScaleFunction ψ r W`,
`w > 0`, `w > Φ(r)`, and `ψ w - r ≠ 0`,
$$\int_0^\infty e^{-w x} K^{(r)}(x)\,\mathrm{d}x = \frac{\psi(w)}{w (\psi(w) - r)}.$$ -/
theorem integral_exp_mul_scaleFunctionK {ψ : ℝ → ℝ} {r w : ℝ} {W : ℝ → ℝ}
    (hW : IsScaleFunction ψ r W) (hw_pos : 0 < w) (hw : laplaceRightInverse ψ r < w)
    (hψ_ne : ψ w - r ≠ 0) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-w * x) * scaleFunctionK r W x =
      ψ w / (w * (ψ w - r)) := by
  have h1 : IntegrableOn (fun x ↦ Real.exp (-w * x)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hw_pos) 0
  have hbar := integrableOn_and_integral_exp_mul_scaleFunctionBar hW hw_pos hw
  have h2 : IntegrableOn (fun x ↦ r * (Real.exp (-w * x) * scaleFunctionBar W x)) (Ioi 0) volume :=
    hbar.1.const_mul r
  have heq : EqOn (fun x ↦ Real.exp (-w * x) * scaleFunctionK r W x)
      (fun x ↦ Real.exp (-w * x) + r * (Real.exp (-w * x) * scaleFunctionBar W x)) (Ioi 0) := by
    intro x _
    dsimp only
    rw [scaleFunctionK_def]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_add h1 h2,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hw_pos) 0, integral_const_mul, hbar.2,
    hW.integral_exp_mul hw]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
  field_simp [hw_pos.ne', hψ_ne]
  ring

/-- Convenience form of `integral_exp_mul_scaleFunctionK` when `ψ 0 = 0` and
`ψ → ∞` at `+∞`: `w > Φ(r)` automatically yields `w > 0` and `ψ w > r`. -/
theorem integral_exp_mul_scaleFunctionK_of_tendsto {ψ : ℝ → ℝ} {r w : ℝ} {W : ℝ → ℝ}
    (hW : IsScaleFunction ψ r W) (h0 : ψ 0 = 0) (htop : Tendsto ψ atTop atTop)
    (hw : laplaceRightInverse ψ r < w) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-w * x) * scaleFunctionK r W x =
      ψ w / (w * (ψ w - r)) := by
  have hΦ_nn : 0 ≤ laplaceRightInverse ψ r := laplaceRightInverse_nonneg h0 htop hW.rate_nonneg
  have hw_pos : 0 < w := lt_of_le_of_lt hΦ_nn hw
  have hψ_gt : r < ψ w := psi_gt_of_gt_laplaceRightInverse h0 htop hW.rate_nonneg hw
  exact integral_exp_mul_scaleFunctionK hW hw_pos hw (sub_ne_zero.mpr hψ_gt.ne')

end IntegratedScaleFunctions

/-! ### Section 4: Right derivatives and log-concavity -/

section RightDeriv

/-- The right-hand derivative $f'_+(x) = \lim_{y \downarrow x} \frac{f(y) - f(x)}{y - x}$,
defined canonically as `derivWithin f (Ioi x) x`. -/
@[expose] def rightDeriv (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  derivWithin f (Ioi x) x

/-- Unfolding identity for `ProbabilityTheory.rightDeriv`. -/
theorem rightDeriv_def (f : ℝ → ℝ) (x : ℝ) : rightDeriv f x = derivWithin f (Ioi x) x :=
  rfl

/-- If `f` has right-sided derivative `f'` on `(x, ∞)` at `x`, then `rightDeriv f x = f'`. -/
theorem _root_.HasDerivWithinAt.rightDeriv_eq {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivWithinAt f f' (Ioi x) x) :
    rightDeriv f x = f' :=
  hf.derivWithin (uniqueDiffWithinAt_Ioi x)

/-- If `f` has right-sided derivative `f'` on `[x, ∞)` at `x`, then `rightDeriv f x = f'`. -/
theorem _root_.HasDerivWithinAt.rightDeriv_eq_of_Ici {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivWithinAt f f' (Ici x) x) :
    rightDeriv f x = f' :=
  hf.Ioi_of_Ici.rightDeriv_eq

/-- If `f` has two-sided derivative `f'` at `x`, then `rightDeriv f x = f'`. -/
theorem _root_.HasDerivAt.rightDeriv_eq {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) :
    rightDeriv f x = f' :=
  hf.hasDerivWithinAt.rightDeriv_eq

/-- **Right-differentiability of positive log-concave functions** (on `(u, ∞)`):
if $f$ is strictly positive on $(0, \infty)$ and $\log \circ f$ is concave on $(0, \infty)$,
then $f$ is right-differentiable at every $u > 0$. -/
theorem hasDerivWithinAt_rightDeriv_Ioi_of_logConcave {f : ℝ → ℝ}
    (hf_pos : ∀ x > 0, 0 < f x) (hf_lc : ConcaveOn ℝ (Ioi 0) (Real.log ∘ f))
    {u : ℝ} (hu : 0 < u) :
    HasDerivWithinAt f (rightDeriv f u) (Ioi u) u := by
  have hconv : ConvexOn ℝ (Ioi 0) (fun x ↦ -(Real.log (f x))) := hf_lc.neg
  have hu_int : u ∈ interior (Ioi (0 : ℝ)) := by
    rw [isOpen_Ioi.interior_eq]
    exact hu
  have hlog_neg := hconv.hasDerivWithinAt_rightDeriv_of_mem_interior hu_int
  have hlog : HasDerivWithinAt (fun x ↦ Real.log (f x))
      (-derivWithin (fun x ↦ -Real.log (f x)) (Ioi u) u) (Ioi u) u := by
    convert hlog_neg.neg using 1
    ext x
    simp
  have hexp_comp : HasDerivWithinAt (fun x ↦ Real.exp (Real.log (f x)))
      (Real.exp (Real.log (f u)) * (-derivWithin (fun x ↦ -Real.log (f x)) (Ioi u) u))
      (Ioi u) u :=
    hlog.exp
  have hf_deriv : HasDerivWithinAt f
      (Real.exp (Real.log (f u)) * (-derivWithin (fun x ↦ -Real.log (f x)) (Ioi u) u))
      (Ioi u) u := by
    refine hexp_comp.congr (fun y hy ↦ ?_) (Real.exp_log (hf_pos u hu)).symm
    exact (Real.exp_log (hf_pos y (hu.trans hy))).symm
  rwa [← hf_deriv.rightDeriv_eq] at hf_deriv

/-- **Right-differentiability of positive log-concave functions** (on `[u, ∞)`):
if $f$ is strictly positive on $(0, \infty)$ and $\log \circ f$ is concave on $(0, \infty)$,
then $f$ has right derivative `rightDeriv f u` within $[u, \infty)$ at every $u > 0$. -/
theorem hasDerivWithinAt_rightDeriv_of_logConcave {f : ℝ → ℝ}
    (hf_pos : ∀ x > 0, 0 < f x) (hf_lc : ConcaveOn ℝ (Ioi 0) (Real.log ∘ f))
    {u : ℝ} (hu : 0 < u) :
    HasDerivWithinAt f (rightDeriv f u) (Ici u) u :=
  (hasDerivWithinAt_rightDeriv_Ioi_of_logConcave hf_pos hf_lc hu).Ici_of_Ioi

end RightDeriv

/-! ### Section 5: Expected exit time $r \downarrow 0$ differentiation -/

section ExitTimeDifferentiation

private theorem one_sub_exp_neg_div_le (r t : ℝ) (hr : 0 < r) :
    (1 - Real.exp (-r * t)) / r ≤ t := by
  rw [div_le_iff₀ hr]
  have h := Real.add_one_le_exp (-r * t)
  linarith

private theorem one_sub_exp_neg_div_nonneg (r t : ℝ) (hr : 0 < r) (ht : 0 ≤ t) :
    0 ≤ (1 - Real.exp (-r * t)) / r := by
  refine div_nonneg (sub_nonneg.mpr ?_) hr.le
  rw [Real.exp_le_one_iff]
  nlinarith

private theorem one_sub_exp_neg_div_anti (t : ℝ) :
    AntitoneOn (fun r : ℝ ↦ (1 - Real.exp (-r * t)) / r) (Ioi 0) := by
  -- Use convexity of `r ↦ exp (-r * t)`: slopes `(f r - f 0) / r` are monotone in `r`,
  -- so `(1 - exp (-r * t)) / r = -slope (r ↦ exp (-r * t)) 0 r` is antitone on `(0, ∞)`.
  intro r₁ hr₁ r₂ hr₂ hle
  have hconv : ConvexOn ℝ univ (fun r : ℝ ↦ Real.exp (-r * t)) := by
    have haff : ConvexOn ℝ univ (fun r : ℝ ↦ Real.exp ((-t) * r)) :=
      convexOn_exp.comp_linearMap (LinearMap.mulLeft ℝ (-t))
    convert haff using 1
    ext r
    ring_nf
  have hsec := hconv.secant_mono (a := (0 : ℝ)) (x := r₁) (y := r₂)
    trivial trivial trivial hr₁.out.ne' hr₂.out.ne' hle
  simp only [neg_zero, zero_mul, Real.exp_zero, sub_zero] at hsec
  dsimp only
  have h1 : (1 - Real.exp (-r₁ * t)) / r₁ = -((Real.exp (-r₁ * t) - 1) / r₁) := by ring
  have h2 : (1 - Real.exp (-r₂ * t)) / r₂ = -((Real.exp (-r₂ * t) - 1) / r₂) := by ring
  rw [h1, h2]
  exact neg_le_neg hsec

private theorem tendsto_one_sub_exp_neg_div (t : ℝ) :
    Tendsto (fun r : ℝ ↦ (1 - Real.exp (-r * t)) / r) (𝓝[>] 0) (𝓝 t) := by
  have hd : HasDerivAt (fun r : ℝ ↦ 1 - Real.exp (-r * t)) t 0 := by
    have h1 : HasDerivAt (fun r : ℝ ↦ -r * t) (-t) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg).mul_const t
    have h2 := h1.exp
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at h2
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h2 using 1
    ring
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun r (hr : 0 < r) ↦ hr.ne'))
  refine hslope.congr' (Eventually.of_forall fun r ↦ ?_)
  simp [slope_def_field, div_eq_inv_mul]

private theorem ennreal_expNeg_toReal_eq {r : ℝ} (hr : 0 < r) (x : ℝ≥0∞) :
    ((ENNReal.expNeg (ENNReal.ofReal r * x) : ℝ≥0) : ℝ) =
      if x = ⊤ then 0 else Real.exp (-r * x.toReal) := by
  by_cases hx : x = ⊤
  · subst hx
    rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr hr).ne', ENNReal.expNeg_top]
    simp
  · rw [ite_eq_right fun h ↦ (hx h).elim]
    have hx_eq : x = (x.toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hx).symm
    have hr_eq : ENNReal.ofReal r = (Real.toNNReal r : ℝ≥0∞) := rfl
    rw [hx_eq, hr_eq, ← ENNReal.coe_mul, ENNReal.expNeg_coe]
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
    simp only [NNReal.coe_mul, Real.coe_toNNReal _ hr.le, ENNReal.coe_toReal, neg_mul]

/-- Auxiliary integrand `(1 - e^{-r x}) / r` on `ℝ≥0∞` as an `ℝ≥0∞`-valued function,
taking the value `1 / r` when `x = ⊤`. -/
private def diffQuotENNReal (r : ℝ) (x : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 - ((ENNReal.expNeg (ENNReal.ofReal r * x) : ℝ≥0) : ℝ)) / r)

private theorem diffQuotENNReal_anti_on_Ioi (x : ℝ≥0∞) :
    AntitoneOn (fun r : ℝ ↦ diffQuotENNReal r x) (Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hle
  dsimp only [diffQuotENNReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [ennreal_expNeg_toReal_eq hr₁, ennreal_expNeg_toReal_eq hr₂]
  by_cases hx : x = ⊤
  · simp only [hx, ↓reduceIte, sub_zero]
    exact one_div_le_one_div_of_le hr₁ hle
  · simp only [hx, ↓reduceIte]
    exact one_sub_exp_neg_div_anti x.toReal hr₁ hr₂ hle

private theorem iSup_diffQuotENNReal_nat (x : ℝ≥0∞) :
    (⨆ n : ℕ, diffQuotENNReal (1 / ((n : ℝ) + 1)) x) = x := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n ↦ by positivity
  have hmono : Monotone (fun n : ℕ ↦ diffQuotENNReal (1 / ((n : ℝ) + 1)) x) := by
    intro m n hmn
    refine diffQuotENNReal_anti_on_Ioi x (hpos n) (hpos m) ?_
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have htend : Tendsto (fun n : ℕ ↦ diffQuotENNReal (1 / ((n : ℝ) + 1)) x) atTop (𝓝 x) := by
    by_cases hx : x = ⊤
    · subst hx
      have heq : (fun n : ℕ ↦ diffQuotENNReal (1 / ((n : ℝ) + 1)) ⊤) =
          fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) + 1) := by
        ext n
        dsimp only [diffQuotENNReal]
        rw [ennreal_expNeg_toReal_eq (hpos n)]
        simp only [↓reduceIte, sub_zero, one_div, div_inv_eq_mul, one_mul]
      rw [heq]
      exact ENNReal.tendsto_ofReal_atTop.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    · have heq : (fun n : ℕ ↦ diffQuotENNReal (1 / ((n : ℝ) + 1)) x) =
          fun n : ℕ ↦ ENNReal.ofReal
            ((1 - Real.exp (-(1 / ((n : ℝ) + 1)) * x.toReal)) / (1 / ((n : ℝ) + 1))) := by
        ext n
        dsimp only [diffQuotENNReal]
        rw [ennreal_expNeg_toReal_eq (hpos n)]
        simp only [hx, ↓reduceIte]
      rw [heq]
      have hx_ofReal : x = ENNReal.ofReal x.toReal := (ENNReal.ofReal_toReal hx).symm
      have hseq : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          (Eventually.of_forall fun n ↦ hpos n)
      have hcomp := (ENNReal.continuous_ofReal.tendsto x.toReal).comp
        ((tendsto_one_sub_exp_neg_div x.toReal).comp hseq)
      simpa only [← hx_ofReal, Function.comp_def] using hcomp
  exact tendsto_nhds_unique (tendsto_atTop_iSup hmono) htend

/-- **Expected exit time from $r \downarrow 0$ differentiation of the Laplace transform**:
if $\tau : \Omega \to [0, \infty]$ is measurable under a probability measure $P$ and
$(1 - \mathbb{E}[e^{-r\tau}]) / r \to c$ as $r \downarrow 0$, then $\tau < \infty$ almost surely,
$\tau.\mathrm{toReal}$ is $P$-integrable, and $\mathbb{E}[\tau.\mathrm{toReal}] = c$. -/
theorem ae_ne_top_and_integral_eq_of_tendsto_one_sub_expNeg_div
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : Ω → ℝ≥0∞} (hτ : Measurable τ) {c : ℝ}
    (hlim : Tendsto
      (fun r : ℝ ↦ (1 - ∫ ω, ((ENNReal.expNeg (ENNReal.ofReal r * τ ω) : ℝ≥0) : ℝ) ∂P) / r)
      (𝓝[>] 0) (𝓝 c)) :
    (∀ᵐ ω ∂P, τ ω ≠ ⊤) ∧ Integrable (fun ω ↦ (τ ω).toReal) P ∧
      ∫ ω, (τ ω).toReal ∂P = c := by
  have hmeas_exp : ∀ r : ℝ,
      Measurable (fun ω ↦ ((ENNReal.expNeg (ENNReal.ofReal r * τ ω) : ℝ≥0) : ℝ)) := fun r ↦
    NNReal.continuous_coe.measurable.comp
      (ENNReal.measurable_expNeg.comp (measurable_const.mul hτ))
  have hint_exp : ∀ r : ℝ,
      Integrable (fun ω ↦ ((ENNReal.expNeg (ENNReal.ofReal r * τ ω) : ℝ≥0) : ℝ)) P := by
    intro r
    refine Integrable.of_bound (hmeas_exp r).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _)
  have h_lintegral_eq : ∀ {r : ℝ}, 0 < r →
      ∫⁻ ω, diffQuotENNReal r (τ ω) ∂P =
        ENNReal.ofReal
          ((1 - ∫ ω, ((ENNReal.expNeg (ENNReal.ofReal r * τ ω) : ℝ≥0) : ℝ) ∂P) / r) := by
    intro r hr
    have hnn : ∀ ω, 0 ≤ (1 - ((ENNReal.expNeg (ENNReal.ofReal r * τ ω) : ℝ≥0) : ℝ)) / r :=
      fun ω ↦ div_nonneg (sub_nonneg.mpr (NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _))) hr.le
    have hint_dq : Integrable
        (fun ω ↦ (1 - ((ENNReal.expNeg (ENNReal.ofReal r * τ ω) : ℝ≥0) : ℝ)) / r) P :=
      ((integrable_const (1 : ℝ)).sub (hint_exp r)).div_const r
    simp only [diffQuotENNReal]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_dq (Eventually.of_forall hnn)]
    congr 1
    rw [integral_div, integral_sub (integrable_const 1) (hint_exp r), integral_const,
      probReal_univ, one_smul]
  -- Apply monotone convergence along `r_n = 1 / (n + 1)`.
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n ↦ by positivity
  have hseq_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (Eventually.of_forall fun n ↦ hpos n)
  have h_c_nonneg : 0 ≤ c := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hle1 : ∫ ω, ((ENNReal.expNeg (ENNReal.ofReal r * τ ω) : ℝ≥0) : ℝ) ∂P ≤ 1 := by
      calc ∫ ω, ((ENNReal.expNeg (ENNReal.ofReal r * τ ω) : ℝ≥0) : ℝ) ∂P
          ≤ ∫ _ω, (1 : ℝ) ∂P := integral_mono (hint_exp r) (integrable_const 1) fun ω ↦
            NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _)
        _ = 1 := by simp
    exact div_nonneg (sub_nonneg.mpr hle1) hr.le
  have h_mct : ∫⁻ ω, τ ω ∂P = ENNReal.ofReal c := by
    have hf_meas : ∀ n : ℕ, Measurable (fun ω ↦ diffQuotENNReal (1 / ((n : ℝ) + 1)) (τ ω)) :=
      fun n ↦ ENNReal.measurable_ofReal.comp
        (((measurable_const.sub (hmeas_exp (1 / ((n : ℝ) + 1)))).div_const _))
    have hf_mono : Monotone (fun n : ℕ ↦ fun ω ↦ diffQuotENNReal (1 / ((n : ℝ) + 1)) (τ ω)) := by
      intro m n hmn ω
      exact diffQuotENNReal_anti_on_Ioi (τ ω) (hpos n) (hpos m)
        (one_div_le_one_div_of_le (by positivity) (by gcongr))
    have hsup : (fun ω ↦ ⨆ n : ℕ, diffQuotENNReal (1 / ((n : ℝ) + 1)) (τ ω)) = τ := by
      ext ω
      exact iSup_diffQuotENNReal_nat (τ ω)
    rw [← hsup, lintegral_iSup hf_meas hf_mono]
    have hlim_seq : Tendsto (fun n : ℕ ↦ ∫⁻ ω, diffQuotENNReal (1 / ((n : ℝ) + 1)) (τ ω) ∂P)
        atTop (𝓝 (ENNReal.ofReal c)) := by
      have heq : (fun n : ℕ ↦ ∫⁻ ω, diffQuotENNReal (1 / ((n : ℝ) + 1)) (τ ω) ∂P) =
          fun n : ℕ ↦ ENNReal.ofReal
            ((1 - ∫ ω, ((ENNReal.expNeg (ENNReal.ofReal (1 / ((n : ℝ) + 1)) * τ ω) : ℝ≥0) : ℝ)
              ∂P) / (1 / ((n : ℝ) + 1))) := by
        ext n
        exact h_lintegral_eq (hpos n)
      rw [heq]
      exact (ENNReal.continuous_ofReal.tendsto c).comp (hlim.comp hseq_tend)
    have hmono_int : Monotone (fun n : ℕ ↦ ∫⁻ ω, diffQuotENNReal (1 / ((n : ℝ) + 1)) (τ ω) ∂P) :=
      fun m n hmn ↦ lintegral_mono (hf_mono hmn)
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_int) hlim_seq
  have hlt_top : ∫⁻ ω, τ ω ∂P ≠ ⊤ := by
    rw [h_mct]
    exact ENNReal.ofReal_ne_top
  have hae : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := (ae_lt_top hτ hlt_top).mono fun _ h ↦ h.ne
  have hint : Integrable (fun ω ↦ (τ ω).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hτ.aemeasurable hlt_top
  have heq : ∫ ω, (τ ω).toReal ∂P = c := by
    rw [integral_toReal hτ.aemeasurable (hae.mono fun _ h ↦ h.lt_top), h_mct,
      ENNReal.toReal_ofReal h_c_nonneg]
  exact ⟨hae, hint, heq⟩

/-- **Forward direction of $r \downarrow 0$ differentiation**: if $\tau : \Omega \to [0, \infty]$ is
measurable, finite almost surely, and $\tau.\mathrm{toReal}$ is $P$-integrable under a probability
measure $P$, then $(1 - \mathbb{E}[e^{-r\tau}]) / r \to \mathbb{E}[\tau.\mathrm{toReal}]$ as
$r \downarrow 0$. -/
theorem tendsto_one_sub_integral_exp_neg_div_nhdsGT
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : Ω → ℝ≥0∞} (hτ : Measurable τ)
    (hae : ∀ᵐ ω ∂P, τ ω ≠ ⊤) (hint : Integrable (fun ω ↦ (τ ω).toReal) P) :
    Tendsto
      (fun r : ℝ ↦ (1 - ∫ ω, ((ENNReal.expNeg (ENNReal.ofReal r * τ ω) : ℝ≥0) : ℝ) ∂P) / r)
      (𝓝[>] 0) (𝓝 (∫ ω, (τ ω).toReal ∂P)) := by
  have hmeas_exp : ∀ r : ℝ,
      Measurable (fun ω ↦ ((ENNReal.expNeg (ENNReal.ofReal r * τ ω) : ℝ≥0) : ℝ)) := fun r ↦
    NNReal.continuous_coe.measurable.comp
      (ENNReal.measurable_expNeg.comp (measurable_const.mul hτ))
  have hint_exp : ∀ r : ℝ,
      Integrable (fun ω ↦ ((ENNReal.expNeg (ENNReal.ofReal r * τ ω) : ℝ≥0) : ℝ)) P := by
    intro r
    refine Integrable.of_bound (hmeas_exp r).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _)
  have hrewrite : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (1 - ∫ ω, ((ENNReal.expNeg (ENNReal.ofReal r * τ ω) : ℝ≥0) : ℝ) ∂P) / r =
        ∫ ω, (1 - ((ENNReal.expNeg (ENNReal.ofReal r * τ ω) : ℝ≥0) : ℝ)) / r ∂P := by
    filter_upwards [self_mem_nhdsWithin] with r (_ : 0 < r)
    rw [integral_div, integral_sub (integrable_const 1) (hint_exp r), integral_const,
      probReal_univ, one_smul]
  refine Filter.Tendsto.congr' (hrewrite.mono fun _ h ↦ h.symm) ?_
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun ω ↦ (τ ω).toReal) ?_ ?_ hint ?_
  · exact Eventually.of_forall fun r ↦
      ((measurable_const.sub (hmeas_exp r)).div_const r).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    filter_upwards [hae] with ω hω
    rw [ennreal_expNeg_toReal_eq hr, ite_eq_right fun h ↦ (hω h).elim,
      Real.norm_of_nonneg (one_sub_exp_neg_div_nonneg r _ hr ENNReal.toReal_nonneg)]
    exact one_sub_exp_neg_div_le r _ hr
  · filter_upwards [hae] with ω hω
    refine (tendsto_one_sub_exp_neg_div (τ ω).toReal).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [ennreal_expNeg_toReal_eq hr, ite_eq_right fun h ↦ (hω h).elim]

/-- Algebraic $r \downarrow 0$ limit for the inventory exit-time Laplace transform
$K^{(r)}(z) / K^{(r)}(u)$:
$\frac{1 - K^{(r)}(z) / K^{(r)}(u)}{r} \to \bar{W}^{(0)}(u) - \bar{W}^{(0)}(z)$. -/
theorem tendsto_one_sub_scaleFunctionK_div_nhdsGT
    {W : ℝ → ℝ → ℝ} {z u : ℝ}
    (hWbar_z : Tendsto (fun r ↦ scaleFunctionBar (W r) z) (𝓝[>] 0) (𝓝 (scaleFunctionBar (W 0) z)))
    (hWbar_u : Tendsto (fun r ↦ scaleFunctionBar (W r) u) (𝓝[>] 0) (𝓝 (scaleFunctionBar (W 0) u))) :
    Tendsto
      (fun r ↦ (1 - scaleFunctionK r (W r) z / scaleFunctionK r (W r) u) / r)
      (𝓝[>] 0) (𝓝 (scaleFunctionBar (W 0) u - scaleFunctionBar (W 0) z)) := by
  have hK_u : Tendsto (fun r ↦ scaleFunctionK r (W r) u) (𝓝[>] 0) (𝓝 1) := by
    have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hmul : Tendsto (fun r ↦ r * scaleFunctionBar (W r) u) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul] using hid.mul hWbar_u
    simpa only [scaleFunctionK_def, add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hmul
  have hK_ne : ∀ᶠ r in 𝓝[>] (0 : ℝ), scaleFunctionK r (W r) u ≠ 0 :=
    hK_u.eventually_ne one_ne_zero
  have hnum : Tendsto (fun r ↦ scaleFunctionBar (W r) u - scaleFunctionBar (W r) z)
      (𝓝[>] 0) (𝓝 (scaleFunctionBar (W 0) u - scaleFunctionBar (W 0) z)) :=
    hWbar_u.sub hWbar_z
  have hquot : Tendsto
      (fun r ↦ (scaleFunctionBar (W r) u - scaleFunctionBar (W r) z) / scaleFunctionK r (W r) u)
      (𝓝[>] 0) (𝓝 (scaleFunctionBar (W 0) u - scaleFunctionBar (W 0) z)) := by
    simpa only [Pi.div_def, div_one] using hnum.div hK_u one_ne_zero
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hK_ne] with r (hr : 0 < r) hKu
  simp only [scaleFunctionK_def] at hKu ⊢
  have hsub : 1 - (1 + r * scaleFunctionBar (W r) z) / (1 + r * scaleFunctionBar (W r) u) =
      r * ((scaleFunctionBar (W r) u - scaleFunctionBar (W r) z) /
        (1 + r * scaleFunctionBar (W r) u)) := by
    rw [one_sub_div hKu]
    ring
  rw [hsub, mul_div_cancel_left₀ _ hr.ne']

/-- Algebraic $r \downarrow 0$ limit for Pistorius's storage exit-time Laplace transform
$K^{(r)}(u - z) - r W^{(r)}(u - z) W^{(r)}(u) / W^{(r)\prime}_+(u)$:
$\frac{1 - (K^{(r)}(u - z) - r W^{(r)}(u - z) W^{(r)}(u) / W^{(r)\prime}_+(u))}{r}
  \to W^{(0)}(u - z) \frac{W^{(0)}(u)}{W^{(0)\prime}_+(u)} - \bar{W}^{(0)}(u - z)$. -/
theorem tendsto_one_sub_pistoriusStorage_div_nhdsGT
    {W : ℝ → ℝ → ℝ} {z u : ℝ}
    (hW_uz : Tendsto (fun r ↦ W r (u - z)) (𝓝[>] 0) (𝓝 (W 0 (u - z))))
    (hW_u : Tendsto (fun r ↦ W r u) (𝓝[>] 0) (𝓝 (W 0 u)))
    (hW'_u : Tendsto (fun r ↦ rightDeriv (W r) u) (𝓝[>] 0) (𝓝 (rightDeriv (W 0) u)))
    (hW'_ne : rightDeriv (W 0) u ≠ 0)
    (hWbar_uz : Tendsto (fun r ↦ scaleFunctionBar (W r) (u - z))
      (𝓝[>] 0) (𝓝 (scaleFunctionBar (W 0) (u - z)))) :
    Tendsto
      (fun r ↦ (1 - (scaleFunctionK r (W r) (u - z) -
        r * W r (u - z) * W r u / rightDeriv (W r) u)) / r)
      (𝓝[>] 0)
      (𝓝 (W 0 (u - z) * (W 0 u / rightDeriv (W 0) u) - scaleFunctionBar (W 0) (u - z))) := by
  have hlim : Tendsto
      (fun r ↦ W r (u - z) * (W r u / rightDeriv (W r) u) - scaleFunctionBar (W r) (u - z))
      (𝓝[>] 0)
      (𝓝 (W 0 (u - z) * (W 0 u / rightDeriv (W 0) u) - scaleFunctionBar (W 0) (u - z))) :=
    (hW_uz.mul (hW_u.div hW'_u hW'_ne)).sub hWbar_uz
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  simp only [scaleFunctionK_def]
  field_simp [hr.ne']
  ring

end ExitTimeDifferentiation

/-! ### Section 6: Concrete positive and negative scale-function witnesses -/

section Witnesses

/-- Right inverse of the pure unit-drift Laplace exponent $\psi(w) = w$ is $\Phi(r) = r$
for $r \ge 0$. -/
@[simp]
theorem laplaceRightInverse_id {r : ℝ} (hr : 0 ≤ r) :
    laplaceRightInverse (fun w : ℝ ↦ w) r = r := by
  rw [laplaceRightInverse_def]
  refine le_antisymm ?_ ?_
  · exact csSup_le ⟨0, le_rfl, hr⟩ fun w hw ↦ hw.2
  · exact le_csSup ⟨r, fun w hw ↦ hw.2⟩ ⟨hr, le_rfl⟩

/-- **Positive witness (unit linear drift)**: for $\psi(w) = w$ and any $r \ge 0$,
$W^{(r)}(y) = e^{ry} \mathbf{1}_{[0, \infty)}(y)$ is an $r$-scale function. -/
theorem isScaleFunction_drift {r : ℝ} (hr : 0 ≤ r) :
    IsScaleFunction (fun w : ℝ ↦ w) r (fun y ↦ if 0 ≤ y then Real.exp (r * y) else 0) := by
  refine ⟨hr, fun x hx ↦ ite_eq_right fun h ↦ (hx.not_ge h).elim, fun x hx ↦ ?_, ?_,
    fun w hw ↦ ?_⟩
  · simp only [hx, ↓reduceIte]
    exact (Real.exp_pos _).le
  · refine (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (r * y)).continuousOn.congr ?_
    intro x hx
    exact ite_eq_left hx
  · rw [laplaceRightInverse_id hr] at hw
    have ha : -(w - r) < 0 := by linarith
    have heq : EqOn (fun y ↦ Real.exp (-w * y) * (if 0 ≤ y then Real.exp (r * y) else 0))
        (fun y ↦ Real.exp (-(w - r) * y)) (Ioi 0) := by
      intro y hy
      simp only [hy.out.le, ↓reduceIte, ← Real.exp_add]
      congr 1
      ring
    refine ⟨(integrableOn_exp_mul_Ioi ha 0).congr_fun heq.symm measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_exp_mul_Ioi ha 0]
    simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]

/-- Right inverse of the Brownian Laplace exponent $\psi(w) = w^2 / 2$ is $\Phi(r) = \sqrt{2 r}$
for $r \ge 0$. -/
theorem laplaceRightInverse_sq_div_two {r : ℝ} (hr : 0 ≤ r) :
    laplaceRightInverse (fun w : ℝ ↦ w ^ 2 / 2) r = Real.sqrt (2 * r) := by
  rw [laplaceRightInverse_def]
  have hsq : (Real.sqrt (2 * r)) ^ 2 / 2 = r := by
    rw [Real.sq_sqrt (by linarith)]
    ring
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, le_rfl, by linarith⟩ fun w hw ↦ ?_
    have h2 : w ^ 2 ≤ 2 * r := by linarith [hw.2]
    calc w = Real.sqrt (w ^ 2) := (Real.sqrt_sq hw.1).symm
      _ ≤ Real.sqrt (2 * r) := Real.sqrt_le_sqrt h2
  · refine le_csSup ⟨Real.sqrt (2 * r), fun w hw ↦ ?_⟩ ⟨Real.sqrt_nonneg _, hsq.le⟩
    have h2 : w ^ 2 ≤ 2 * r := by linarith [hw.2]
    calc w = Real.sqrt (w ^ 2) := (Real.sqrt_sq hw.1).symm
      _ ≤ Real.sqrt (2 * r) := Real.sqrt_le_sqrt h2

/-- **Positive witness (Brownian motion at $r = 0$)**: for $\psi(w) = w^2 / 2$ and $r = 0$,
$W^{(0)}(y) = 2 y \mathbf{1}_{[0, \infty)}(y)$ is a $0$-scale function. -/
theorem isScaleFunction_brownian_zero :
    IsScaleFunction (fun w : ℝ ↦ w ^ 2 / 2) 0 (fun y ↦ if 0 ≤ y then 2 * y else 0) := by
  refine ⟨le_rfl, fun x hx ↦ ite_eq_right fun h ↦ (hx.not_ge h).elim, fun x hx ↦ ?_, ?_,
    fun w hw ↦ ?_⟩
  · simp only [hx, ↓reduceIte]
    linarith
  · refine (by fun_prop : Continuous fun y : ℝ ↦ 2 * y).continuousOn.congr ?_
    intro x hx
    exact ite_eq_left hx
  · rw [laplaceRightInverse_sq_div_two le_rfl, mul_zero, Real.sqrt_zero] at hw
    have heq : EqOn (fun y ↦ Real.exp (-w * y) * (if 0 ≤ y then 2 * y else 0))
        (fun y ↦ 2 * (y * Real.exp (-w * y))) (Ioi 0) := by
      intro y hy
      simp only [hy.out.le, ↓reduceIte]
      ring
    -- Antiderivative `g(y) = -2 (w y + 1) / w^2 * exp (-w y)` has `g'(y) = 2 y exp (-w y)`.
    let g : ℝ → ℝ := fun y ↦ -(2 * (w * y + 1) / w ^ 2) * Real.exp (-w * y)
    have hg_deriv : ∀ y ∈ Ici (0 : ℝ), HasDerivAt g (2 * (y * Real.exp (-w * y))) y := by
      intro y _
      have h1 : HasDerivAt (fun t ↦ -(2 * (w * t + 1) / w ^ 2)) (-(2 * w / w ^ 2)) y := by
        have hlin : HasDerivAt (fun t : ℝ ↦ w * t + 1) w y := by
          simpa using ((hasDerivAt_id y).const_mul w).add_const (1 : ℝ)
        exact ((hlin.const_mul 2).div_const (w ^ 2)).neg
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-w * t)) (-w * Real.exp (-w * y)) y := by
        have hlin : HasDerivAt (fun t : ℝ ↦ -w * t) (-w) y := by
          simpa using (hasDerivAt_id y).const_mul (-w)
        simpa only [mul_comm] using hlin.exp
      convert h1.mul h2 using 1
      field_simp [hw.ne']
      ring
    have hg_tend : Tendsto g atTop (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ ↦ (w * y) * Real.exp (-(w * y))) atTop (𝓝 0) := by
        have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        simp only [pow_one] at h0
        exact h0.comp (tendsto_id.const_mul_atTop hw)
      have h2 : Tendsto (fun y : ℝ ↦ Real.exp (-(w * y))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hw))
      have h3 : Tendsto (fun y : ℝ ↦ -(2 / w ^ 2) * ((w * y) * Real.exp (-(w * y)) +
          Real.exp (-(w * y)))) atTop (𝓝 0) := by
        simpa only [add_zero, mul_zero] using (h1.add h2).const_mul (-(2 / w ^ 2))
      refine h3.congr fun y ↦ ?_
      dsimp only [g]
      have hexp : Real.exp (-(w * y)) = Real.exp (-w * y) := by ring_nf
      rw [hexp]
      ring
    have hint_g : IntegrableOn (fun y ↦ 2 * (y * Real.exp (-w * y))) (Ioi 0) volume :=
      integrableOn_Ioi_deriv_of_nonneg' hg_deriv
        (fun y hy ↦ by positivity [hy.out]) hg_tend
    refine ⟨hint_g.congr_fun heq.symm measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi heq,
      integral_Ioi_of_hasDerivAt_of_tendsto' hg_deriv hint_g hg_tend]
    dsimp only [g]
    simp only [mul_zero, zero_add, mul_one, Real.exp_zero, sub_zero, zero_sub, neg_neg]
    field_simp [hw.ne']

/-- **Positive witness (Brownian motion at $r > 0$)**: for $\psi(w) = w^2 / 2$ and $r > 0$,
$W^{(r)}(y) = \frac{2}{\sqrt{2r}} \sinh(\sqrt{2r}\, y) \mathbf{1}_{[0, \infty)}(y)$ is an
$r$-scale function. -/
theorem isScaleFunction_brownian_pos {r : ℝ} (hr : 0 < r) :
    IsScaleFunction (fun w : ℝ ↦ w ^ 2 / 2) r
      (fun y ↦ if 0 ≤ y then
        (2 / Real.sqrt (2 * r)) * Real.sinh (Real.sqrt (2 * r) * y) else 0) := by
  set α : ℝ := Real.sqrt (2 * r)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by linarith)
  have hα_sq : α ^ 2 = 2 * r := Real.sq_sqrt (by linarith)
  refine ⟨hr.le, fun x hx ↦ ite_eq_right fun h ↦ (hx.not_ge h).elim, fun x hx ↦ ?_, ?_,
    fun w hw ↦ ?_⟩
  · simp only [hx, ↓reduceIte]
    have hsinh : 0 ≤ Real.sinh (α * x) := by
      rw [Real.sinh_eq]
      have hax : 0 ≤ α * x := mul_nonneg hα_pos.le hx
      linarith [Real.one_le_exp hax, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hax)]
    exact mul_nonneg (by positivity) hsinh
  · refine (by fun_prop : Continuous fun y : ℝ ↦ (2 / α) * Real.sinh (α * y)).continuousOn.congr ?_
    intro x hx
    exact ite_eq_left hx
  · rw [laplaceRightInverse_sq_div_two hr.le] at hw
    have ha1 : -(w - α) < 0 := by linarith
    have ha2 : -(w + α) < 0 := by linarith
    have heq : EqOn
        (fun y ↦ Real.exp (-w * y) *
          (if 0 ≤ y then (2 / α) * Real.sinh (α * y) else 0))
        (fun y ↦ α⁻¹ * (Real.exp (-(w - α) * y) - Real.exp (-(w + α) * y))) (Ioi 0) := by
      intro y hy
      simp only [hy.out.le, ↓reduceIte, Real.sinh_eq]
      have h1 : Real.exp (-w * y) * Real.exp (α * y) = Real.exp (-(w - α) * y) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-w * y) * Real.exp (-(α * y)) = Real.exp (-(w + α) * y) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-w * y) * (2 / α * ((Real.exp (α * y) - Real.exp (-(α * y))) / 2))
          = α⁻¹ * (Real.exp (-w * y) * Real.exp (α * y) -
              Real.exp (-w * y) * Real.exp (-(α * y))) := by ring
        _ = α⁻¹ * (Real.exp (-(w - α) * y) - Real.exp (-(w + α) * y)) := by rw [h1, h2]
    have hint1 := integrableOn_exp_mul_Ioi ha1 0
    have hint2 := integrableOn_exp_mul_Ioi ha2 0
    have hint_diff : IntegrableOn
        (fun y ↦ α⁻¹ * (Real.exp (-(w - α) * y) - Real.exp (-(w + α) * y))) (Ioi 0) volume :=
      (hint1.sub hint2).const_mul α⁻¹
    refine ⟨hint_diff.congr_fun heq.symm measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
      integral_sub hint1 hint2, integral_exp_mul_Ioi ha1 0, integral_exp_mul_Ioi ha2 0]
    simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
    have hwa1 : w - α ≠ 0 := by linarith
    have hwa2 : w + α ≠ 0 := by linarith
    have hdenom : w ^ 2 / 2 - r ≠ 0 := by
      have : w ^ 2 / 2 - r = (w - α) * (w + α) / 2 := by nlinarith [hα_sq]
      rw [this]
      exact div_ne_zero (mul_ne_zero hwa1 hwa2) two_ne_zero
    have hstep : α⁻¹ * (1 / (w - α) - 1 / (w + α)) = 2 / ((w - α) * (w + α)) := by
      field_simp [hα_pos.ne', hwa1, hwa2]
      ring
    rw [hstep]
    have hsq2 : (w - α) * (w + α) = 2 * (w ^ 2 / 2 - r) := by nlinarith [hα_sq]
    rw [hsq2]
    field_simp [hdenom]

/-- **Negative witness**: the identically zero function is not a $0$-scale function for
$\psi(w) = w$. -/
theorem not_isScaleFunction_drift_zero :
    ¬ IsScaleFunction (fun w : ℝ ↦ w) 0 (fun _ ↦ 0) := by
  intro h
  have h1 := h.integral_exp_mul (w := 1) (by simp)
  simp only [mul_zero, integral_zero, sub_zero, inv_one] at h1
  norm_num at h1

end Witnesses

end ProbabilityTheory
