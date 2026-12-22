module

public import PaperLib.Probability.Diffusion.AffineResolvent.Green

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Regularity, ODE Inversion, and Jump Formulas for the Affine Resolvent

This module establishes $C^1(0, \infty)$ and $C^2(0, \infty)$ regularity, exact ODE inversion
$(\mathcal{L}^0 - \lambda) K_\lambda[f] = -f$, and isolated-discontinuity second-derivative jump
formulas for the affine diffusion $\lambda$-resolvent integral operator `affineResolventOp` under
standard Lean axioms:

1. **$C^1(0, \infty)$ regularity and first derivative** (`hasDerivAt_affineResolventOp`,
   `deriv_affineResolventOp`, `contDiffOn_one_affineResolventOp`): for every bounded
   a.e.-strongly-measurable $f$ on $(0, \infty)$, $K_\lambda[f] \in C^1(0, \infty)$ with derivative
   $\psi_\downarrow'(u)\int_0^u \psi_\uparrow f m + \psi_\uparrow'(u)\int_u^\infty
   \psi_\downarrow f m$.
2. **$C^2(0, \infty)$ regularity and ODE inversion** (`hasDerivAt_deriv_affineResolventOp`,
   `affineDiffOp_affineResolventOp_at`, `contDiffOn_two_affineResolventOp`,
   `affineDiffOp_affineResolventOp`): pointwise second differentiability at continuity points of $f$
   with $-2 f(u) / (\sigma^2 u^2)$ forcing term, global $C^2(0, \infty)$ regularity for continuous
   bounded $f$, and $(\mathcal{L}^0 - \lambda) K_\lambda[f] = -f$.
3. **Second-derivative jump formula and witness** (`tendsto_secondDeriv_affineResolventOp_jump`,
   `affineResolvent_zero_drift_witness`): one-sided second-derivative limits at an isolated jump
   discontinuity $b > 0$ giving $K_\lambda[f]''(b^+) - K_\lambda[f]''(b^-) =
   -2(f(b^+) - f(b^-)) / (\sigma^2 b^2)$.

## Main declarations

* `ProbabilityTheory.hasDerivAt_affineResolventOp`, `ProbabilityTheory.deriv_affineResolventOp`,
  `ProbabilityTheory.contDiffOn_one_affineResolventOp`.
* `ProbabilityTheory.hasDerivAt_deriv_affineResolventOp`,
  `ProbabilityTheory.affineDiffOp_affineResolventOp_at`,
  `ProbabilityTheory.contDiffOn_two_affineResolventOp`,
  `ProbabilityTheory.affineDiffOp_affineResolventOp`.
* `ProbabilityTheory.tendsto_secondDeriv_affineResolventOp_jump`.
* `ProbabilityTheory.affineResolvent_zero_drift_witness`.

## References

* Platon Promyslov, *Smoothness of the survival probability in models with a random environment:
  the annuity and mixed cases*, arXiv:2608.06565 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Real Set
open scoped Topology

namespace ProbabilityTheory

/-! ### 1. Split-integral regularity and $C^1(0, \infty)$ differentiability -/

section RegularityAndJump

private lemma integrableOn_split_left {a c σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    {u : ℝ} (hu : 0 < u) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf_bdd : ∃ M : ℝ, ∀ᵐ v ∂(volume.restrict (Ioi 0)), |f v| ≤ M) :
    IntegrableOn
      (fun v ↦ affineEigenUp a c σ lam v * f v * affineSpeedWeight a c σ lam v) (Ioo 0 u) := by
  have hint : IntegrableOn (fun v ↦ (affineEigenDown a c σ lam u)⁻¹ *
      (affineGreenKernel a c σ lam u v * f v)) (Ioo 0 u) :=
    ((integrableOn_affineGreenKernel_mul a c σ lam hσ hlam hu hf_meas hf_bdd).mono_set
      Ioo_subset_Ioi_self).const_mul _
  refine hint.congr_fun (fun v hv ↦ ?_) measurableSet_Ioo
  dsimp only; rw [affineGreenKernel_eq_left a c σ lam hv.2.le]
  have hdn : affineEigenDown a c σ lam u ≠ 0 := (affineEigenDown_pos a c σ lam hσ hlam hu).ne'
  field_simp [hdn]

private lemma integrableOn_split_right {a c σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    {u : ℝ} (hu : 0 < u) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf_bdd : ∃ M : ℝ, ∀ᵐ v ∂(volume.restrict (Ioi 0)), |f v| ≤ M) :
    IntegrableOn
      (fun v ↦ affineEigenDown a c σ lam v * f v * affineSpeedWeight a c σ lam v) (Ioi u) := by
  have hint : IntegrableOn (fun v ↦ (affineEigenUp a c σ lam u)⁻¹ *
      (affineGreenKernel a c σ lam u v * f v)) (Ioi u) :=
    ((integrableOn_affineGreenKernel_mul a c σ lam hσ hlam hu hf_meas hf_bdd).mono_set
      (Ioi_subset_Ioi hu.le)).const_mul _
  refine hint.congr_fun (fun v hv ↦ ?_) measurableSet_Ioi
  dsimp only; rw [affineGreenKernel_eq_right a c σ lam (le_of_lt hv)]
  have hup : affineEigenUp a c σ lam u ≠ 0 := (affineEigenUp_pos a c σ lam hσ hlam hu).ne'
  field_simp [hup]

private lemma split_left_sub {a c σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    {u x : ℝ} (hu : 0 < u) (hx : 0 < x) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf_bdd : ∃ M : ℝ, ∀ᵐ v ∂(volume.restrict (Ioi 0)), |f v| ≤ M) :
    let gA : ℝ → ℝ := fun v ↦ affineEigenUp a c σ lam v * f v * affineSpeedWeight a c σ lam v
    (∫ v in Ioo (0 : ℝ) x, gA v) - (∫ v in Ioo (0 : ℝ) u, gA v) = ∫ v in u..x, gA v ∧
      IntervalIntegrable gA volume u x := by
  intro gA
  have hle : ∀ {p q : ℝ}, 0 < p → p ≤ q →
      (∫ v in Ioo (0 : ℝ) q, gA v) - (∫ v in Ioo (0 : ℝ) p, gA v) = ∫ v in p..q, gA v ∧
        IntervalIntegrable gA volume p q := by
    intro p q hp hpq
    have hint_q1 := integrableOn_split_left (a := a) (c := c) (σ := σ) (lam := lam)
      hσ hlam (add_pos (hp.trans_le hpq) zero_lt_one) hf_meas hf_bdd
    have hint_p := integrableOn_split_left (a := a) (c := c) (σ := σ) (lam := lam)
      hσ hlam hp hf_meas hf_bdd
    have hint_co : IntegrableOn gA (Ico p q) :=
      hint_q1.mono_set fun _ h ↦ ⟨hp.trans_le h.1, h.2.trans (lt_add_one q)⟩
    have hint_oc : IntegrableOn gA (Ioc p q) :=
      hint_q1.mono_set fun _ h ↦ ⟨hp.trans h.1, h.2.trans_lt (lt_add_one q)⟩
    have hunion : ∫ v in Ioo (0 : ℝ) q, gA v =
        (∫ v in Ioo (0 : ℝ) p, gA v) + ∫ v in Ico p q, gA v := by
      rw [← Ioo_union_Ico_eq_Ioo hp hpq]
      exact setIntegral_union (disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2)
        measurableSet_Ico hint_p hint_co
    refine ⟨?_, (intervalIntegrable_iff_integrableOn_Ioc_of_le hpq).mpr hint_oc⟩
    rw [hunion, add_sub_cancel_left, integral_Ico_eq_integral_Ioc,
      intervalIntegral.integral_of_le hpq]
  rcases le_or_gt u x with hux | hxu
  · exact hle hu hux
  · obtain ⟨heq, hint⟩ := hle hx hxu.le
    exact ⟨by rw [intervalIntegral.integral_symm, ← heq]; ring, hint.symm⟩

private lemma split_right_sub {a c σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    {u x : ℝ} (hu : 0 < u) (hx : 0 < x) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf_bdd : ∃ M : ℝ, ∀ᵐ v ∂(volume.restrict (Ioi 0)), |f v| ≤ M) :
    let gB : ℝ → ℝ := fun v ↦ affineEigenDown a c σ lam v * f v * affineSpeedWeight a c σ lam v
    (∫ v in Ioi x, gB v) - (∫ v in Ioi u, gB v) = -∫ v in u..x, gB v ∧
      IntervalIntegrable gB volume u x := by
  intro gB
  have hle : ∀ {p q : ℝ}, 0 < p → p ≤ q →
      (∫ v in Ioi q, gB v) - (∫ v in Ioi p, gB v) = -∫ v in p..q, gB v ∧
        IntervalIntegrable gB volume p q := by
    intro p q hp hpq
    have hint_p := integrableOn_split_right (a := a) (c := c) (σ := σ) (lam := lam)
      hσ hlam hp hf_meas hf_bdd
    have hint_oc : IntegrableOn gB (Ioc p q) := hint_p.mono_set Ioc_subset_Ioi_self
    have hunion : ∫ v in Ioi p, gB v = (∫ v in Ioc p q, gB v) + ∫ v in Ioi q, gB v := by
      rw [← Ioc_union_Ioi_eq_Ioi hpq]
      exact setIntegral_union (disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2)
        measurableSet_Ioi hint_oc (hint_p.mono_set (Ioi_subset_Ioi hpq))
    refine ⟨?_, (intervalIntegrable_iff_integrableOn_Ioc_of_le hpq).mpr hint_oc⟩
    rw [hunion, intervalIntegral.integral_of_le hpq]; ring
  rcases le_or_gt u x with hux | hxu
  · exact hle hu hux
  · obtain ⟨heq, hint⟩ := hle hx hxu.le
    exact ⟨by rw [intervalIntegral.integral_symm]; linarith, hint.symm⟩

private lemma continuousOn_split_integrals (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam)
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf_bdd : ∃ M : ℝ, ∀ᵐ v ∂(volume.restrict (Ioi 0)), |f v| ≤ M) :
    ContinuousOn (fun u ↦ ∫ v in Ioo (0 : ℝ) u,
        affineEigenUp a c σ lam v * f v * affineSpeedWeight a c σ lam v) (Ioi 0) ∧
      ContinuousOn (fun u ↦ ∫ v in Ioi u,
        affineEigenDown a c σ lam v * f v * affineSpeedWeight a c σ lam v) (Ioi 0) := by
  have ⟨M, hM⟩ := hf_bdd
  let M' : ℝ := max M 0
  have hM'_ae : ∀ᵐ v : ℝ, v ∈ Ioi (0 : ℝ) → |f v| ≤ M' :=
    (ae_restrict_iff' measurableSet_Ioi).mp (hM.mono fun _ hv ↦ hv.trans (le_max_left M 0))
  let gA : ℝ → ℝ := fun v ↦ affineEigenUp a c σ lam v * f v * affineSpeedWeight a c σ lam v
  let gB : ℝ → ℝ := fun v ↦ affineEigenDown a c σ lam v * f v * affineSpeedWeight a c σ lam v
  have hcontAt : ∀ u ∈ Ioi (0 : ℝ),
      ContinuousAt (fun x ↦ ∫ v in Ioo (0 : ℝ) x, gA v) u ∧
        ContinuousAt (fun x ↦ ∫ v in Ioi x, gB v) u := by
    intro u (hu0 : 0 < u)
    have hsub_K : Icc (u / 2) (2 * u) ⊆ Ioi 0 := fun _ hv ↦ show 0 < _ by linarith [hv.1]
    obtain ⟨CA, hCA⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (((contDiffOn_affineEigenUp a c σ lam hσ hlam).continuousOn.mul
        (continuousOn_affineSpeedWeight a c σ lam hσ hlam)).mono hsub_K)
    obtain ⟨CB, hCB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (((contDiffOn_affineEigenDown a c σ lam hσ hlam).continuousOn.mul
        (continuousOn_affineSpeedWeight a c σ lam hσ hlam)).mono hsub_K)
    have hlim_zero : ∀ C : ℝ, Tendsto (fun x : ℝ ↦ C * |x - u|) (𝓝 u) (𝓝 0) := fun C ↦ by
      simpa [sub_self, abs_zero, mul_zero] using
        ((continuous_abs.comp (continuous_id.sub (continuous_const (y := u)))).continuousAt
          (x := u)).tendsto.const_mul C
    have hbd_fn : ∀ (w : ℝ → ℝ) (Cw : ℝ),
        (∀ v ∈ Icc (u / 2) (2 * u), ‖w v * affineSpeedWeight a c σ lam v‖ ≤ Cw) →
        ∀ x ∈ Ioo (u / 2) (2 * u), ‖∫ v in u..x, w v * f v * affineSpeedWeight a c σ lam v‖ ≤
          (Cw * M') * |x - u| := fun w Cw hCw x hx ↦ by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const_ae (C := Cw * M') ?_).trans_eq
        (by ring)
      filter_upwards [hM'_ae] with v hfv hvI
      have hvK : v ∈ Icc (u / 2) (2 * u) := uIoc_subset_uIcc.trans
        (uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨hx.1.le, hx.2.le⟩) hvI
      have h1 := hCw v hvK; rw [Real.norm_eq_abs] at h1
      calc ‖w v * f v * affineSpeedWeight a c σ lam v‖
          = |w v * affineSpeedWeight a c σ lam v| * |f v| := by
              rw [Real.norm_eq_abs, ← abs_mul]; congr 1; ring
        _ ≤ Cw * M' := mul_le_mul h1 (hfv (hsub_K hvK)) (abs_nonneg _) ((abs_nonneg _).trans h1)
    have hnhd : Ioo (u / 2) (2 * u) ∈ 𝓝 u := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Filter.Eventually.mono hnhd fun x hx ↦ by
          rw [(split_left_sub hσ hlam hu0 (by linarith [hx.1]) hf_meas hf_bdd).1]
          exact hbd_fn _ CA hCA x hx) (hlim_zero (CA * M'))),
      tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Filter.Eventually.mono hnhd fun x hx ↦ by
          rw [(split_right_sub hσ hlam hu0 (by linarith [hx.1]) hf_meas hf_bdd).1, norm_neg]
          exact hbd_fn _ CB hCB x hx) (hlim_zero (CB * M')))⟩
  exact ⟨continuousOn_of_forall_continuousAt fun u hu ↦ (hcontAt u hu).1,
    continuousOn_of_forall_continuousAt fun u hu ↦ (hcontAt u hu).2⟩

/-- Pointwise differentiability of the affine resolvent $K_\lambda[f]$ at every $u > 0$ for any
bounded a.e.-strongly-measurable $f$ on $(0, \infty)$, with explicit derivative formula. -/
theorem hasDerivAt_affineResolventOp (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam)
    {u : ℝ} (hu : 0 < u) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf_bdd : ∃ M : ℝ, ∀ᵐ v ∂(volume.restrict (Ioi 0)), |f v| ≤ M) :
    HasDerivAt (affineResolventOp a c σ lam f)
      (deriv (affineEigenDown a c σ lam) u *
          (∫ v in Ioo (0 : ℝ) u,
            affineEigenUp a c σ lam v * f v * affineSpeedWeight a c σ lam v) +
        deriv (affineEigenUp a c σ lam) u *
          (∫ v in Ioi u,
            affineEigenDown a c σ lam v * f v * affineSpeedWeight a c σ lam v)) u := by
  let gA : ℝ → ℝ := fun v ↦ affineEigenUp a c σ lam v * f v * affineSpeedWeight a c σ lam v
  let gB : ℝ → ℝ := fun v ↦ affineEigenDown a c σ lam v * f v * affineSpeedWeight a c σ lam v
  let A₀ : ℝ := ∫ v in Ioo (0 : ℝ) u, gA v
  let B₀ : ℝ := ∫ v in Ioi u, gB v
  let L : ℝ → ℝ := fun x ↦ affineEigenDown a c σ lam x * A₀ + affineEigenUp a c σ lam x * B₀
  let R : ℝ → ℝ := fun x ↦ affineResolventOp a c σ lam f x - L x
  have hdn_cd := contDiffOn_affineEigenDown a c σ lam hσ hlam
  have hup_cd := contDiffOn_affineEigenUp a c σ lam hσ hlam
  have hdn_d : HasDerivAt (affineEigenDown a c σ lam) (deriv (affineEigenDown a c σ lam) u) u :=
    ((hdn_cd.differentiableOn (by norm_num) u hu).differentiableAt
      (isOpen_Ioi.mem_nhds hu)).hasDerivAt
  have hup_d : HasDerivAt (affineEigenUp a c σ lam) (deriv (affineEigenUp a c σ lam) u) u :=
    ((hup_cd.differentiableOn (by norm_num) u hu).differentiableAt
      (isOpen_Ioi.mem_nhds hu)).hasDerivAt
  have hL_d : HasDerivAt L (deriv (affineEigenDown a c σ lam) u * A₀ +
      deriv (affineEigenUp a c σ lam) u * B₀) u :=
    (hdn_d.mul_const A₀).add (hup_d.mul_const B₀)
  have hR_d : HasDerivAt R 0 u := by
    rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have ⟨M, hM⟩ := hf_bdd
    let M' : ℝ := max M 0
    have hM'_ae : ∀ᵐ v : ℝ, v ∈ Ioi (0 : ℝ) → |f v| ≤ M' :=
      (ae_restrict_iff' measurableSet_Ioi).mp (hM.mono fun _ hv ↦ hv.trans (le_max_left M 0))
    have hsub_K : Icc (u / 2) (2 * u) ⊆ Ioi 0 := fun _ hv ↦ show 0 < _ by linarith [hv.1]
    obtain ⟨K_up, hK_up⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hup_cd.continuousOn.mono hsub_K)
    obtain ⟨K_dn, hK_dn⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hdn_cd.continuousOn.mono hsub_K)
    obtain ⟨K_m, hK_m⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuousOn_affineSpeedWeight a c σ lam hσ hlam).mono hsub_K)
    have hK_up_nn : 0 ≤ K_up := (norm_nonneg _).trans (hK_up u ⟨by linarith, by linarith⟩)
    have hK_dn_nn : 0 ≤ K_dn := (norm_nonneg _).trans (hK_dn u ⟨by linarith, by linarith⟩)
    let η : ℝ := (ε / 2) / (2 * (K_up + K_dn + 1) * (M' * K_m + 1))
    have hη_pos : 0 < η := by
      have : 0 ≤ K_m := (norm_nonneg _).trans (hK_m u ⟨by linarith, by linarith⟩)
      positivity
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hup_d.continuousAt η hη_pos
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hdn_d.continuousAt η hη_pos
    let δ : ℝ := min (u / 2) (min δ₁ δ₂)
    refine ⟨δ, lt_min (half_pos hu) (lt_min hδ₁_pos hδ₂_pos), fun {x} hx_ne hx_dist ↦ ?_⟩
    rw [Real.dist_eq] at hx_dist
    have hx_Ioo : x ∈ Ioo (u / 2) (2 * u) := by
      have := lt_of_lt_of_le hx_dist (min_le_left _ _)
      rw [abs_lt] at this; exact ⟨by linarith, by linarith⟩
    have hx0 : 0 < x := by linarith [hx_Ioo.1]
    have hsub_A := split_left_sub (a := a) (c := c) (σ := σ) (lam := lam) hσ hlam hu hx0 hf_meas
      hf_bdd
    have hsub_B := split_right_sub (a := a) (c := c) (σ := σ) (lam := lam) hσ hlam hu hx0 hf_meas
      hf_bdd
    have hR_eq : R x = ∫ v in u..x,
        (affineEigenDown a c σ lam x * affineEigenUp a c σ lam v -
          affineEigenUp a c σ lam x * affineEigenDown a c σ lam v) *
          f v * affineSpeedWeight a c σ lam v := by
      dsimp [R, L]
      rw [affineResolventOp_eq_split a c σ lam hσ hlam hx0 hf_meas hf_bdd]
      have hdiff : affineEigenDown a c σ lam x * (∫ v in Ioo (0 : ℝ) x, gA v) +
            affineEigenUp a c σ lam x * (∫ v in Ioi x, gB v) -
            (affineEigenDown a c σ lam x * A₀ + affineEigenUp a c σ lam x * B₀) =
          affineEigenDown a c σ lam x * ((∫ v in Ioo (0 : ℝ) x, gA v) - A₀) +
            affineEigenUp a c σ lam x * ((∫ v in Ioi x, gB v) - B₀) := by ring
      dsimp only [gA, gB] at hdiff ⊢
      rw [hdiff, hsub_A.1, hsub_B.1, ← intervalIntegral.integral_const_mul, mul_neg,
        ← intervalIntegral.integral_const_mul, ← sub_eq_add_neg,
        ← intervalIntegral.integral_sub (hsub_A.2.const_mul _) (hsub_B.2.const_mul _)]
      exact intervalIntegral.integral_congr fun v _ ↦ by ring
    have hRu : R u = 0 := by
      dsimp [R, L]; rw [affineResolventOp_eq_split a c σ lam hσ hlam hu hf_meas hf_bdd]; ring
    have hint_bd : |R x| ≤ (ε / 2) * |x - u| := by
      rw [hR_eq, ← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
      filter_upwards [hM'_ae] with v hfv hvI
      have hvK : v ∈ Icc (u / 2) (2 * u) := uIoc_subset_uIcc.trans
        (uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨hx_Ioo.1.le, hx_Ioo.2.le⟩) hvI
      have hv_dist : |v - u| < δ := by
        have hxu := abs_lt.mp hx_dist
        have hδ_pos : 0 < δ := (abs_nonneg _).trans_lt hx_dist
        rcases mem_uIoc.mp hvI with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
      have hv_d1 : |affineEigenUp a c σ lam v - affineEigenUp a c σ lam u| < η :=
        hδ₁ (lt_of_lt_of_le hv_dist ((min_le_right _ _).trans (min_le_left _ _)))
      have hx_d1 : |affineEigenUp a c σ lam x - affineEigenUp a c σ lam u| < η :=
        hδ₁ (lt_of_lt_of_le hx_dist ((min_le_right _ _).trans (min_le_left _ _)))
      have hv_d2 : |affineEigenDown a c σ lam v - affineEigenDown a c σ lam u| < η :=
        hδ₂ (lt_of_lt_of_le hv_dist ((min_le_right _ _).trans (min_le_right _ _)))
      have hx_d2 : |affineEigenDown a c σ lam x - affineEigenDown a c σ lam u| < η :=
        hδ₂ (lt_of_lt_of_le hx_dist ((min_le_right _ _).trans (min_le_right _ _)))
      have huK : u ∈ Icc (u / 2) (2 * u) := ⟨by linarith, by linarith⟩
      have hup_v : |affineEigenUp a c σ lam v| ≤ K_up := by simpa using hK_up v hvK
      have hdn_v : |affineEigenDown a c σ lam v| ≤ K_dn := by simpa using hK_dn v hvK
      have hup_u : |affineEigenUp a c σ lam u| ≤ K_up := by simpa using hK_up u huK
      have hdn_u : |affineEigenDown a c σ lam u| ≤ K_dn := by simpa using hK_dn u huK
      have hm_v : |affineSpeedWeight a c σ lam v| ≤ K_m := by simpa using hK_m v hvK
      have hker_diff : |affineEigenDown a c σ lam x * affineEigenUp a c σ lam v -
            affineEigenUp a c σ lam x * affineEigenDown a c σ lam v| ≤ 2 * (K_up + K_dn) * η := by
        have hid : affineEigenDown a c σ lam x * affineEigenUp a c σ lam v -
              affineEigenUp a c σ lam x * affineEigenDown a c σ lam v =
            (affineEigenDown a c σ lam x - affineEigenDown a c σ lam u) *
                affineEigenUp a c σ lam v +
              affineEigenDown a c σ lam u *
                (affineEigenUp a c σ lam v - affineEigenUp a c σ lam u) -
              (affineEigenUp a c σ lam x - affineEigenUp a c σ lam u) *
                affineEigenDown a c σ lam v -
              affineEigenUp a c σ lam u *
                (affineEigenDown a c σ lam v - affineEigenDown a c σ lam u) := by ring
        rw [hid]
        set d1 := (affineEigenDown a c σ lam x - affineEigenDown a c σ lam u) *
          affineEigenUp a c σ lam v
        set d2 := affineEigenDown a c σ lam u *
          (affineEigenUp a c σ lam v - affineEigenUp a c σ lam u)
        set d3 := (affineEigenUp a c σ lam x - affineEigenUp a c σ lam u) *
          affineEigenDown a c σ lam v
        set d4 := affineEigenUp a c σ lam u *
          (affineEigenDown a c σ lam v - affineEigenDown a c σ lam u)
        have htri : |d1 + d2 - d3 - d4| ≤ |d1| + |d2| + |d3| + |d4| := by
          linarith [abs_sub (d1 + d2 - d3) d4, abs_sub (d1 + d2) d3, abs_add_le d1 d2]
        dsimp only [d1, d2, d3, d4] at htri
        simp only [abs_mul] at htri
        nlinarith [mul_le_mul hx_d2.le hup_v (abs_nonneg _) hη_pos.le,
          mul_le_mul hdn_u hv_d1.le (abs_nonneg _) hK_dn_nn,
          mul_le_mul hx_d1.le hdn_v (abs_nonneg _) hη_pos.le,
          mul_le_mul hup_u hv_d2.le (abs_nonneg _) hK_up_nn]
      have hfm : |f v * affineSpeedWeight a c σ lam v| ≤ M' * K_m := by
        rw [abs_mul]; exact mul_le_mul (hfv (hsub_K hvK)) hm_v (abs_nonneg _) (le_max_right M 0)
      have hprod : ‖(affineEigenDown a c σ lam x * affineEigenUp a c σ lam v -
            affineEigenUp a c σ lam x * affineEigenDown a c σ lam v) *
            f v * affineSpeedWeight a c σ lam v‖ ≤ (2 * (K_up + K_dn) * η) * (M' * K_m) := by
        rw [Real.norm_eq_abs, mul_assoc, abs_mul]
        exact mul_le_mul hker_diff hfm (abs_nonneg _) (by positivity)
      refine hprod.trans ?_
      have hden_pos : 0 < 2 * (K_up + K_dn + 1) * (M' * K_m + 1) := by
        have : 0 ≤ K_m := (norm_nonneg _).trans (hK_m u huK)
        positivity
      have hnum_le : 2 * (K_up + K_dn) * (M' * K_m) ≤
          2 * (K_up + K_dn + 1) * (M' * K_m + 1) := by nlinarith [le_max_right M 0]
      calc (2 * (K_up + K_dn) * η) * (M' * K_m)
          = (ε / 2) * ((2 * (K_up + K_dn) * (M' * K_m)) /
              (2 * (K_up + K_dn + 1) * (M' * K_m + 1))) := by dsimp [η]; ring
        _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one hden_pos).mpr hnum_le) (half_pos hε).le
        _ = ε / 2 := mul_one _
    rw [Real.dist_eq, sub_zero, slope_def_field, hRu, sub_zero, abs_div]
    exact lt_of_le_of_lt ((div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hx_ne))).mpr hint_bd)
      (half_lt_self hε)
  have hsum := hL_d.add hR_d
  rw [add_zero] at hsum
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by dsimp [R]; ring)

/-- Explicit first-derivative formula for the affine resolvent $K_\lambda[f]$ at every $u > 0$
for any bounded a.e.-strongly-measurable $f$ on $(0, \infty)$. -/
theorem deriv_affineResolventOp (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam)
    {u : ℝ} (hu : 0 < u) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf_bdd : ∃ M : ℝ, ∀ᵐ v ∂(volume.restrict (Ioi 0)), |f v| ≤ M) :
    deriv (affineResolventOp a c σ lam f) u =
      deriv (affineEigenDown a c σ lam) u *
          (∫ v in Ioo (0 : ℝ) u,
            affineEigenUp a c σ lam v * f v * affineSpeedWeight a c σ lam v) +
        deriv (affineEigenUp a c σ lam) u *
          (∫ v in Ioi u,
            affineEigenDown a c σ lam v * f v * affineSpeedWeight a c σ lam v) :=
  (hasDerivAt_affineResolventOp a c σ lam hσ hlam hu hf_meas hf_bdd).deriv

/-- $C^1(0, \infty)$ regularity of $K_\lambda[f]$ for any bounded a.e.-strongly-measurable $f$ on
$(0, \infty)$. -/
theorem contDiffOn_one_affineResolventOp (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam)
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf_bdd : ∃ M : ℝ, ∀ᵐ v ∂(volume.restrict (Ioi 0)), |f v| ≤ M) :
    ContDiffOn ℝ 1 (affineResolventOp a c σ lam f) (Ioi 0) := by
  rw [show (1 : WithTop ℕ∞) = ((0 : ℕ∞) : WithTop ℕ∞) + 1 from rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun u hu ↦ (hasDerivAt_affineResolventOp a c σ lam hσ hlam hu hf_meas
    hf_bdd).differentiableAt.differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
  rw [show ((0 : ℕ∞) : WithTop ℕ∞) = 0 from rfl, contDiffOn_zero]
  obtain ⟨hA_cont, hB_cont⟩ := continuousOn_split_integrals a c σ lam hσ hlam hf_meas hf_bdd
  have hd_dn : ContinuousOn (deriv (affineEigenDown a c σ lam)) (Ioi 0) :=
    (contDiffOn_affineEigenDown a c σ lam hσ hlam).continuousOn_deriv_of_isOpen
      isOpen_Ioi (by norm_num)
  have hd_up : ContinuousOn (deriv (affineEigenUp a c σ lam)) (Ioi 0) :=
    (contDiffOn_affineEigenUp a c σ lam hσ hlam).continuousOn_deriv_of_isOpen
      isOpen_Ioi (by norm_num)
  exact ((hd_dn.mul hA_cont).add (hd_up.mul hB_cont)).congr fun u hu ↦
    deriv_affineResolventOp a c σ lam hσ hlam hu hf_meas hf_bdd

end RegularityAndJump

/-! ### 2. Second differentiability, ODE inversion, jump formula, and witness -/

section SecondDerivAndInversion

/-- Pointwise second differentiability of $K_\lambda[f]$ at any $u > 0$ where $f$ is continuous,
giving $K_\lambda[f]''(u) = \psi_\downarrow''(u) A(u) + \psi_\uparrow''(u) B(u) -
\frac{2 f(u)}{\sigma^2 u^2}$. -/
theorem hasDerivAt_deriv_affineResolventOp (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam)
    {u : ℝ} (hu : 0 < u) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf_bdd : ∃ M : ℝ, ∀ᵐ v ∂(volume.restrict (Ioi 0)), |f v| ≤ M)
    (hf_cont : ContinuousAt f u) :
    HasDerivAt (deriv (affineResolventOp a c σ lam f))
      (deriv (deriv (affineEigenDown a c σ lam)) u *
          (∫ v in Ioo (0 : ℝ) u,
            affineEigenUp a c σ lam v * f v * affineSpeedWeight a c σ lam v) +
        deriv (deriv (affineEigenUp a c σ lam)) u *
          (∫ v in Ioi u,
            affineEigenDown a c σ lam v * f v * affineSpeedWeight a c σ lam v) -
        2 * f u / (σ ^ 2 * u ^ 2)) u := by
  let gA : ℝ → ℝ := fun v ↦ affineEigenUp a c σ lam v * f v * affineSpeedWeight a c σ lam v
  let gB : ℝ → ℝ := fun v ↦ affineEigenDown a c σ lam v * f v * affineSpeedWeight a c σ lam v
  have hup_cd := contDiffOn_affineEigenUp a c σ lam hσ hlam
  have hdn_cd := contDiffOn_affineEigenDown a c σ lam hσ hlam
  have hm_cont := continuousOn_affineSpeedWeight a c σ lam hσ hlam
  have hgA_meas : AEStronglyMeasurable gA (volume.restrict (Ioi 0)) :=
    ((hup_cd.continuousOn.aestronglyMeasurable measurableSet_Ioi).mul hf_meas).mul
      (hm_cont.aestronglyMeasurable measurableSet_Ioi)
  have hgB_meas : AEStronglyMeasurable gB (volume.restrict (Ioi 0)) :=
    ((hdn_cd.continuousOn.aestronglyMeasurable measurableSet_Ioi).mul hf_meas).mul
      (hm_cont.aestronglyMeasurable measurableSet_Ioi)
  have hu2 : 0 < u / 2 := half_pos hu
  have hA_deriv : HasDerivAt (fun x ↦ ∫ v in Ioo (0 : ℝ) x, gA v) (gA u) u := by
    have hd := intervalIntegral.integral_hasDerivAt_right
      (split_left_sub (a := a) (c := c) (σ := σ) (lam := lam) hσ hlam hu2 hu hf_meas hf_bdd).2
      (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hgA_meas (isOpen_Ioi.mem_nhds hu))
      (((hup_cd.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hu)).mul hf_cont).mul
        (hm_cont.continuousAt (isOpen_Ioi.mem_nhds hu)))
    refine (hd.const_add (∫ v in Ioo (0 : ℝ) (u / 2), gA v)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hu] with x (hx : 0 < x)
    have hs := (split_left_sub (a := a) (c := c) (σ := σ) (lam := lam) hσ hlam hu2 hx hf_meas
      hf_bdd).1
    dsimp only at hs ⊢; linarith
  have hB_deriv : HasDerivAt (fun x ↦ ∫ v in Ioi x, gB v) (-gB u) u := by
    have hd := intervalIntegral.integral_hasDerivAt_right
      (split_right_sub (a := a) (c := c) (σ := σ) (lam := lam) hσ hlam hu2 hu hf_meas hf_bdd).2
      (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hgB_meas (isOpen_Ioi.mem_nhds hu))
      (((hdn_cd.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hu)).mul hf_cont).mul
        (hm_cont.continuousAt (isOpen_Ioi.mem_nhds hu)))
    refine ((hd.neg).const_add (∫ v in Ioi (u / 2), gB v)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hu] with x (hx : 0 < x)
    have hs := (split_right_sub (a := a) (c := c) (σ := σ) (lam := lam) hσ hlam hu2 hx hf_meas
      hf_bdd).1
    change ∫ v in Ioi x, gB v = (∫ v in Ioi (u / 2), gB v) + -∫ v in u / 2..x, gB v
    dsimp only [gB] at hs ⊢; linarith
  have hd2_up : HasDerivAt (deriv (affineEigenUp a c σ lam))
      (deriv (deriv (affineEigenUp a c σ lam)) u) u :=
    (((hup_cd.deriv_of_isOpen isOpen_Ioi (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn
      one_ne_zero u hu).differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt
  have hd2_dn : HasDerivAt (deriv (affineEigenDown a c σ lam))
      (deriv (deriv (affineEigenDown a c σ lam)) u) u :=
    (((hdn_cd.deriv_of_isOpen isOpen_Ioi (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn
      one_ne_zero u hu).differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt
  have hWm : affineWronskian (affineEigenUp a c σ lam) (affineEigenDown a c σ lam) u *
      affineSpeedWeight a c σ lam u = -2 / (σ ^ 2 * u ^ 2) := by
    have hW_neg := affineWronskian_neg a c σ lam hσ hlam hu
    rw [affineSpeedWeight_apply, abs_of_neg hW_neg]
    have hW_ne : affineWronskian (affineEigenUp a c σ lam) (affineEigenDown a c σ lam) u ≠ 0 :=
      hW_neg.ne
    have hσ2u2 : σ ^ 2 * u ^ 2 ≠ 0 := by positivity
    field_simp [hW_ne, hσ2u2]
  have hcomb := (hd2_dn.mul hA_deriv).add (hd2_up.mul hB_deriv)
  have hderiv_eq : (deriv (deriv (affineEigenDown a c σ lam)) u * (∫ v in Ioo (0 : ℝ) u, gA v) +
        deriv (affineEigenDown a c σ lam) u * gA u) +
        (deriv (deriv (affineEigenUp a c σ lam)) u * (∫ v in Ioi u, gB v) +
          deriv (affineEigenUp a c σ lam) u * -gB u) =
      deriv (deriv (affineEigenDown a c σ lam)) u * (∫ v in Ioo (0 : ℝ) u, gA v) +
        deriv (deriv (affineEigenUp a c σ lam)) u * (∫ v in Ioi u, gB v) -
        2 * f u / (σ ^ 2 * u ^ 2) := by
    have hW_exp : deriv (affineEigenDown a c σ lam) u * gA u +
        deriv (affineEigenUp a c σ lam) u * -gB u =
        (affineWronskian (affineEigenUp a c σ lam) (affineEigenDown a c σ lam) u *
          affineSpeedWeight a c σ lam u) * f u := by
      dsimp [gA, gB]; ring
    linear_combination hW_exp + (f u) * hWm
  rw [hderiv_eq] at hcomb
  refine hcomb.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hu] with x (hx : 0 < x)
  exact deriv_affineResolventOp a c σ lam hσ hlam hx hf_meas hf_bdd

/-- Pointwise ODE $(\mathcal{L}^0 - \lambda) K_\lambda[f](u) = -f(u)$ at any $u > 0$ where
$f$ is continuous, for any bounded a.e.-strongly-measurable $f$ on $(0, \infty)$. -/
theorem affineDiffOp_affineResolventOp_at (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam)
    {u : ℝ} (hu : 0 < u) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf_bdd : ∃ M : ℝ, ∀ᵐ v ∂(volume.restrict (Ioi 0)), |f v| ≤ M)
    (hf_cont : ContinuousAt f u) :
    affineDiffOp a c σ (affineResolventOp a c σ lam f) u -
      lam * affineResolventOp a c σ lam f u = -f u := by
  let A : ℝ := ∫ v in Ioo (0 : ℝ) u,
    affineEigenUp a c σ lam v * f v * affineSpeedWeight a c σ lam v
  let B : ℝ := ∫ v in Ioi u,
    affineEigenDown a c σ lam v * f v * affineSpeedWeight a c σ lam v
  have h0 := affineResolventOp_eq_split a c σ lam hσ hlam hu hf_meas hf_bdd
  have h1 := deriv_affineResolventOp a c σ lam hσ hlam hu hf_meas hf_bdd
  have h2 := (hasDerivAt_deriv_affineResolventOp a c σ lam hσ hlam hu hf_meas hf_bdd hf_cont).deriv
  have hode_up := affineDiffOp_affineEigenUp a c σ lam hσ hlam hu
  have hode_dn := affineDiffOp_affineEigenDown a c σ lam hσ hlam hu
  rw [affineDiffOp_apply] at hode_up hode_dn ⊢
  change affineResolventOp a c σ lam f u =
    affineEigenDown a c σ lam u * A + affineEigenUp a c σ lam u * B at h0
  change deriv (affineResolventOp a c σ lam f) u =
    deriv (affineEigenDown a c σ lam) u * A + deriv (affineEigenUp a c σ lam) u * B at h1
  change deriv (deriv (affineResolventOp a c σ lam f)) u =
    deriv (deriv (affineEigenDown a c σ lam)) u * A +
      deriv (deriv (affineEigenUp a c σ lam)) u * B - 2 * f u / (σ ^ 2 * u ^ 2) at h2
  rw [h0, h1, h2]
  have hσ2u2 : σ ^ 2 * u ^ 2 ≠ 0 := by positivity
  calc (1 / 2 : ℝ) * σ ^ 2 * u ^ 2 * (deriv (deriv (affineEigenDown a c σ lam)) u * A +
          deriv (deriv (affineEigenUp a c σ lam)) u * B - 2 * f u / (σ ^ 2 * u ^ 2)) +
        (a * u + c) * (deriv (affineEigenDown a c σ lam) u * A +
          deriv (affineEigenUp a c σ lam) u * B) -
        lam * (affineEigenDown a c σ lam u * A + affineEigenUp a c σ lam u * B)
      = ((1 / 2 : ℝ) * σ ^ 2 * u ^ 2 * deriv (deriv (affineEigenDown a c σ lam)) u +
            (a * u + c) * deriv (affineEigenDown a c σ lam) u -
            lam * affineEigenDown a c σ lam u) * A +
          ((1 / 2 : ℝ) * σ ^ 2 * u ^ 2 * deriv (deriv (affineEigenUp a c σ lam)) u +
            (a * u + c) * deriv (affineEigenUp a c σ lam) u -
            lam * affineEigenUp a c σ lam u) * B -
          (1 / 2 : ℝ) * σ ^ 2 * u ^ 2 * (2 * f u / (σ ^ 2 * u ^ 2)) := by ring
    _ = -f u := by rw [hode_dn, hode_up, zero_mul, zero_mul, add_zero, zero_sub]; field_simp [hσ2u2]

/-- $C^2(0, \infty)$ regularity of $K_\lambda[f]$ for any bounded continuous function $f$ on
$(0, \infty)$. -/
theorem contDiffOn_two_affineResolventOp (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ioi 0))
    (hf_bdd : ∃ M : ℝ, ∀ v ∈ Ioi (0 : ℝ), |f v| ≤ M) :
    ContDiffOn ℝ 2 (affineResolventOp a c σ lam f) (Ioi 0) := by
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)) :=
    hf_cont.aestronglyMeasurable measurableSet_Ioi
  obtain ⟨M, hM⟩ := hf_bdd
  have hf_bdd_ae : ∃ M : ℝ, ∀ᵐ v ∂(volume.restrict (Ioi 0)), |f v| ≤ M :=
    ⟨M, (ae_restrict_mem measurableSet_Ioi).mono hM⟩
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) + 1 from rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun u hu ↦ (hasDerivAt_affineResolventOp a c σ lam hσ hlam hu hf_meas
    hf_bdd_ae).differentiableAt.differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
  rw [show ((1 : ℕ∞) : WithTop ℕ∞) = ((0 : ℕ∞) : WithTop ℕ∞) + 1 from rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun u hu ↦ (hasDerivAt_deriv_affineResolventOp a c σ lam hσ hlam hu hf_meas hf_bdd_ae
    (hf_cont.continuousAt (isOpen_Ioi.mem_nhds hu))).differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h, ?_⟩
  rw [show ((0 : ℕ∞) : WithTop ℕ∞) = 0 from rfl, contDiffOn_zero]
  obtain ⟨hA_cont, hB_cont⟩ := continuousOn_split_integrals a c σ lam hσ hlam hf_meas hf_bdd_ae
  have hd2_dn : ContinuousOn (deriv (deriv (affineEigenDown a c σ lam))) (Ioi 0) :=
    ((contDiffOn_affineEigenDown a c σ lam hσ hlam).deriv_of_isOpen isOpen_Ioi
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have hd2_up : ContinuousOn (deriv (deriv (affineEigenUp a c σ lam))) (Ioi 0) :=
    ((contDiffOn_affineEigenUp a c σ lam hσ hlam).deriv_of_isOpen isOpen_Ioi
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have hjump_cont : ContinuousOn (fun u : ℝ ↦ 2 * f u / (σ ^ 2 * u ^ 2)) (Ioi 0) :=
    (continuousOn_const.mul hf_cont).div
      (continuousOn_const.mul (continuousOn_id.pow 2)) fun _ (hu : 0 < _) ↦ by positivity
  refine (((hd2_dn.mul hA_cont).add (hd2_up.mul hB_cont)).sub hjump_cont).congr fun u hu ↦ ?_
  exact (hasDerivAt_deriv_affineResolventOp a c σ lam hσ hlam hu hf_meas hf_bdd_ae
    (hf_cont.continuousAt (isOpen_Ioi.mem_nhds hu))).deriv

/-- Global ODE $(\mathcal{L}^0 - \lambda) K_\lambda[f](u) = -f(u)$ on $(0, \infty)$ for any
bounded continuous function $f$ on $(0, \infty)$. -/
theorem affineDiffOp_affineResolventOp (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ioi 0))
    (hf_bdd : ∃ M : ℝ, ∀ v ∈ Ioi (0 : ℝ), |f v| ≤ M)
    {u : ℝ} (hu : 0 < u) :
    affineDiffOp a c σ (affineResolventOp a c σ lam f) u -
      lam * affineResolventOp a c σ lam f u = -f u := by
  obtain ⟨M, hM⟩ := hf_bdd
  exact affineDiffOp_affineResolventOp_at a c σ lam hσ hlam hu
    (hf_cont.aestronglyMeasurable measurableSet_Ioi)
    ⟨M, (ae_restrict_mem measurableSet_Ioi).mono hM⟩
    (hf_cont.continuousAt (isOpen_Ioi.mem_nhds hu))

/-- One-sided second-derivative limits and jump formula for $K_\lambda[f]''$ at an isolated
discontinuity $b > 0$: if $f$ is continuous on a punctured neighborhood of $b$ with one-sided
limits $f(b^-)$ and $f(b^+)$, then
$K_\lambda[f]''(b^+) - K_\lambda[f]''(b^-) = -\frac{2\,(f(b^+) - f(b^-))}{\sigma^2 b^2}$. -/
theorem tendsto_secondDeriv_affineResolventOp_jump (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam)
    {b f_left f_right : ℝ} (hb : 0 < b) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf_bdd : ∃ M : ℝ, ∀ᵐ v ∂(volume.restrict (Ioi 0)), |f v| ≤ M)
    (hf_cont : ∀ᶠ u in 𝓝[≠] b, ContinuousAt f u)
    (hf_left : Tendsto f (𝓝[<] b) (𝓝 f_left))
    (hf_right : Tendsto f (𝓝[>] b) (𝓝 f_right)) :
    Tendsto (deriv (deriv (affineResolventOp a c σ lam f))) (𝓝[<] b)
        (𝓝 (deriv (deriv (affineEigenDown a c σ lam)) b *
              (∫ v in Ioo (0 : ℝ) b,
                affineEigenUp a c σ lam v * f v * affineSpeedWeight a c σ lam v) +
            deriv (deriv (affineEigenUp a c σ lam)) b *
              (∫ v in Ioi b,
                affineEigenDown a c σ lam v * f v * affineSpeedWeight a c σ lam v) -
            2 * f_left / (σ ^ 2 * b ^ 2))) ∧
      Tendsto (deriv (deriv (affineResolventOp a c σ lam f))) (𝓝[>] b)
        (𝓝 (deriv (deriv (affineEigenDown a c σ lam)) b *
              (∫ v in Ioo (0 : ℝ) b,
                affineEigenUp a c σ lam v * f v * affineSpeedWeight a c σ lam v) +
            deriv (deriv (affineEigenUp a c σ lam)) b *
              (∫ v in Ioi b,
                affineEigenDown a c σ lam v * f v * affineSpeedWeight a c σ lam v) -
            2 * f_right / (σ ^ 2 * b ^ 2))) ∧
      Tendsto (fun h : ℝ ↦
          deriv (deriv (affineResolventOp a c σ lam f)) (b + h) -
            deriv (deriv (affineResolventOp a c σ lam f)) (b - h))
        (𝓝[>] 0) (𝓝 (-2 * (f_right - f_left) / (σ ^ 2 * b ^ 2))) := by
  let L_fn : ℝ → ℝ := fun u ↦
    deriv (deriv (affineEigenDown a c σ lam)) u *
        (∫ v in Ioo (0 : ℝ) u,
          affineEigenUp a c σ lam v * f v * affineSpeedWeight a c σ lam v) +
      deriv (deriv (affineEigenUp a c σ lam)) u *
        (∫ v in Ioi u,
          affineEigenDown a c σ lam v * f v * affineSpeedWeight a c σ lam v)
  obtain ⟨hA_cont, hB_cont⟩ := continuousOn_split_integrals a c σ lam hσ hlam hf_meas hf_bdd
  have hd2_dn : ContinuousOn (deriv (deriv (affineEigenDown a c σ lam))) (Ioi 0) :=
    ((contDiffOn_affineEigenDown a c σ lam hσ hlam).deriv_of_isOpen isOpen_Ioi
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have hd2_up : ContinuousOn (deriv (deriv (affineEigenUp a c σ lam))) (Ioi 0) :=
    ((contDiffOn_affineEigenUp a c σ lam hσ hlam).deriv_of_isOpen isOpen_Ioi
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have hL_cont : ContinuousAt L_fn b :=
    ((hd2_dn.mul hA_cont).add (hd2_up.mul hB_cont)).continuousAt (isOpen_Ioi.mem_nhds hb)
  have hev_eq : ∀ᶠ u in 𝓝[≠] b, deriv (deriv (affineResolventOp a c σ lam f)) u =
      L_fn u - 2 * f u / (σ ^ 2 * u ^ 2) := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hb), hf_cont] with u (hu : 0 < u) hfc
    exact (hasDerivAt_deriv_affineResolventOp a c σ lam hσ hlam hu hf_meas hf_bdd hfc).deriv
  have hden_lim : Tendsto (fun u : ℝ ↦ σ ^ 2 * u ^ 2) (𝓝 b) (𝓝 (σ ^ 2 * b ^ 2)) :=
    ((continuous_const.mul (continuous_pow 2)).continuousAt).tendsto
  have hden_ne : σ ^ 2 * b ^ 2 ≠ 0 := by positivity
  have hleft : Tendsto (deriv (deriv (affineResolventOp a c σ lam f))) (𝓝[<] b)
      (𝓝 (L_fn b - 2 * f_left / (σ ^ 2 * b ^ 2))) := by
    have ht := (hL_cont.tendsto.mono_left nhdsWithin_le_nhds).sub
      ((hf_left.const_mul 2).div (hden_lim.mono_left nhdsWithin_le_nhds) hden_ne)
    have hm : 𝓝[<] b ≤ 𝓝[≠] b := nhdsWithin_mono b fun _ (h : _ < b) ↦ ne_of_lt h
    exact ht.congr' ((hev_eq.filter_mono hm).mono fun _ h ↦ h.symm)
  have hright : Tendsto (deriv (deriv (affineResolventOp a c σ lam f))) (𝓝[>] b)
      (𝓝 (L_fn b - 2 * f_right / (σ ^ 2 * b ^ 2))) := by
    have ht := (hL_cont.tendsto.mono_left nhdsWithin_le_nhds).sub
      ((hf_right.const_mul 2).div (hden_lim.mono_left nhdsWithin_le_nhds) hden_ne)
    have hm : 𝓝[>] b ≤ 𝓝[≠] b := nhdsWithin_mono b fun _ (h : b < _) ↦ ne_of_gt h
    exact ht.congr' ((hev_eq.filter_mono hm).mono fun _ h ↦ h.symm)
  refine ⟨hleft, hright, ?_⟩
  have hplus : Tendsto (fun h : ℝ ↦ b + h) (𝓝[>] 0) (𝓝[>] b) := tendsto_inf.mpr ⟨by
    simpa using (tendsto_const_nhds (x := b)).add
      (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)),
    tendsto_principal.mpr (eventually_mem_nhdsWithin.mono fun h (hh : 0 < h) ↦ by
      change b < b + h; linarith)⟩
  have hminus : Tendsto (fun h : ℝ ↦ b - h) (𝓝[>] 0) (𝓝[<] b) := tendsto_inf.mpr ⟨by
    simpa using (tendsto_const_nhds (x := b)).sub
      (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)),
    tendsto_principal.mpr (eventually_mem_nhdsWithin.mono fun h (hh : 0 < h) ↦ by
      change b - h < b; linarith)⟩
  have hdiff := (hright.comp hplus).sub (hleft.comp hminus)
  have hlim_eq : (L_fn b - 2 * f_right / (σ ^ 2 * b ^ 2)) -
      (L_fn b - 2 * f_left / (σ ^ 2 * b ^ 2)) = -2 * (f_right - f_left) / (σ ^ 2 * b ^ 2) := by
    ring
  rw [hlim_eq] at hdiff
  exact hdiff

/-- Euler--Cauchy non-vacuity witness at $(a, c, \sigma, \lambda) = (1, 0, 1, 1)$ evaluating the
speed weight, Green kernel, constant-input resolvent, and resolvent ODE. -/
theorem affineResolvent_zero_drift_witness :
    affineSpeedWeight 1 0 1 1 2 = 2 / 3 ∧
      affineGreenKernel 1 0 1 1 1 2 = 1 / 6 ∧
      affineResolventOp 1 0 1 1 (fun _ ↦ 1) 1 = 1 ∧
      affineDiffOp 1 0 1 (affineResolventOp 1 0 1 1 (fun _ ↦ 1)) 1 -
        1 * affineResolventOp 1 0 1 1 (fun _ ↦ 1) 1 = -1 := by
  have hw := affineWronskian_zero_drift_witness
  have hu := affineEigenUp_zero_drift_witness
  have hm2 : affineSpeedWeight 1 0 1 1 2 = 2 / 3 := by
    rw [affineSpeedWeight_apply, hw.2.2.2]; norm_num
  have hG12 : affineGreenKernel 1 0 1 1 1 2 = 1 / 6 := by
    rw [affineGreenKernel_eq_right 1 0 1 1 (by norm_num), hm2, affineEigenUp_zero_drift,
      affineEigenDown_zero_drift, hu.1, hu.2.1]; norm_num
  have hK1 : affineResolventOp 1 0 1 1 (fun _ ↦ 1) 1 = 1 := by
    simpa using affineResolventOp_const_one_of_nonneg 1 0 1 1 zero_lt_one zero_lt_one le_rfl
      zero_lt_one
  have hode : affineDiffOp 1 0 1 (affineResolventOp 1 0 1 1 (fun _ ↦ 1)) 1 -
      1 * affineResolventOp 1 0 1 1 (fun _ ↦ 1) 1 = -1 :=
    affineDiffOp_affineResolventOp 1 0 1 1 zero_lt_one zero_lt_one continuousOn_const
      ⟨1, fun _ _ ↦ by norm_num⟩ zero_lt_one
  exact ⟨hm2, hG12, hK1, hode⟩

end SecondDerivAndInversion

end ProbabilityTheory
end
end
