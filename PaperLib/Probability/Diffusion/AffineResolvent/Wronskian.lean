module

public import PaperLib.Probability.Diffusion.AffineResolvent.Asymptotics

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Monotonicity, Liouville's Wronskian Formula, and Boundary Uniqueness for Affine Resolvents

This module establishes the strict monotonicity, nonvanishing Wronskian, Liouville determinant
formula, and positive-drift boundary uniqueness for the canonical fundamental solutions
`ProbabilityTheory.affineEigenUp` ($\psi_\uparrow$) and `ProbabilityTheory.affineEigenDown`
($\psi_\downarrow$) of the affine-coefficient $\lambda$-resolvent ODE
$\mathcal{L}^0\psi - \lambda\psi = 0$ on $(0, \infty)$:

1. **Strict monotonicity for all drift signs**: $\psi_\uparrow'(u) > 0$
   (`deriv_affineEigenUp_pos`, `strictMonoOn_affineEigenUp`) and $\psi_\downarrow'(u) < 0$
   (`deriv_affineEigenDown_neg`, `strictAntiOn_affineEigenDown`) on $(0, \infty)$ for every
   $c \in \mathbb{R}$.
2. **Nonvanishing Wronskian and Liouville's identity**:
   $\mathcal{W}(\psi_\uparrow, \psi_\downarrow)(v) < 0$ (`affineWronskian_neg`),
   $C_{\mathcal{W}} < 0$ (`affineWronskianConst_neg`), and
   $\mathcal{W}(\psi_\uparrow, \psi_\downarrow)(v) =
   C_{\mathcal{W}} v^{-2a/\sigma^2} e^{2c/(\sigma^2 v)}$ (`affineWronskian_eq_liouville`).
3. **Uniqueness at $0^+$ for positive drift $c > 0$ and solution space spanning**: any
   $C^2(0, \infty)$ solution of $\mathcal{L}^0\psi - \lambda\psi = 0$ is a linear combination of
   $\psi_\uparrow$ and $\psi_\downarrow$ (`exists_eq_add_smul_of_ode`); for $c > 0$, boundedness
   on $(0, 1)$ forces scalar proportionality to $\psi_\uparrow$
   (`eq_smul_affineEigenUp_of_bounded_zero`), while any non-proportional solution grows like
   $u^{\beta} e^{2c/(\sigma^2 u)}$ as $u \to 0^+$ (`tendsto_nonproportional_zero_of_pos`).

## Main declarations

* `ProbabilityTheory.deriv_affineEigenUp_pos`, `ProbabilityTheory.deriv_affineEigenDown_neg`,
  `ProbabilityTheory.strictMonoOn_affineEigenUp`,
  `ProbabilityTheory.strictAntiOn_affineEigenDown`.
* `ProbabilityTheory.affineWronskian_neg`, `ProbabilityTheory.affineWronskianConst_neg`,
  `ProbabilityTheory.affineWronskian_eq_liouville`.
* `ProbabilityTheory.eq_smul_affineEigenUp_of_bounded_zero`,
  `ProbabilityTheory.exists_eq_add_smul_of_ode`,
  `ProbabilityTheory.tendsto_nonproportional_zero_of_pos`.
* `ProbabilityTheory.affineWronskian_zero_drift_witness`.

## References

* Platon Promyslov, *Smoothness of the survival probability in models with a random environment:
  the annuity and mixed cases*, arXiv:2608.06565 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

namespace ProbabilityTheory

/-! ### 1. Strict monotonicity of fundamental solutions -/

section Monotonicity

private lemma contDiffOn_two_hasDerivAt {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioi 0)) {u : ℝ}
    (hu : 0 < u) :
    HasDerivAt f (deriv f u) u ∧ HasDerivAt (deriv f) (deriv (deriv f) u) u := by
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) + 1 from rfl] at hf
  have h1 := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp hf
  have h1d : ContDiffOn ℝ (((0 : ℕ∞) : WithTop ℕ∞) + 1) (deriv f) (Ioi 0) := h1.2.2
  have h2 := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp h1d
  exact ⟨((h1.1 u hu).differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt,
    ((h2.1 u hu).differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt⟩

private lemma setIntegral_pos_of_continuous_pos {s : Set ℝ} {f : ℝ → ℝ}
    (hs_open : IsOpen s) (hs_ne : s.Nonempty) (hf_int : IntegrableOn f s)
    (hf_cont : ContinuousOn f s) (hf_pos : ∀ x ∈ s, 0 < f x) :
    0 < ∫ x in s, f x := by
  obtain ⟨x₀, hx₀⟩ := hs_ne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hs_open x₀ hx₀
  have hlt : 0 < f x₀ / 2 := half_pos (hf_pos x₀ hx₀)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hf_cont x₀ hx₀ (f x₀ / 2) hlt
  let ε := min r δ / 2
  have hε_pos : 0 < ε := by positivity
  have hε_r : ε < r := by dsimp [ε]; linarith [min_le_left r δ]
  have hε_δ : ε < δ := by dsimp [ε]; linarith [min_le_right r δ]
  have hsub : Icc (x₀ - ε) (x₀ + ε) ⊆ s := fun y hy ↦ hr_sub (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
  have hlow : ∀ y ∈ Icc (x₀ - ε) (x₀ + ε), f x₀ / 2 ≤ f y := fun y hy ↦ by
    have h := hδ y (hsub hy) (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
    rw [Real.dist_eq, abs_lt] at h; linarith
  have hc_int : IntegrableOn (fun _ : ℝ ↦ f x₀ / 2) (Icc (x₀ - ε) (x₀ + ε)) :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hle : ∫ _ in Icc (x₀ - ε) (x₀ + ε), f x₀ / 2 ≤ ∫ y in Icc (x₀ - ε) (x₀ + ε), f y :=
    setIntegral_mono_on hc_int (hf_int.mono_set hsub) measurableSet_Icc hlow
  have hsub_le : ∫ y in Icc (x₀ - ε) (x₀ + ε), f y ≤ ∫ y in s, f y :=
    setIntegral_mono_set hf_int ((ae_restrict_mem hs_open.measurableSet).mono fun y hy ↦
      (hf_pos y hy).le) hsub.eventuallySubset
  have hmass : ∫ _ in Icc (x₀ - ε) (x₀ + ε), f x₀ / 2 = (2 * ε) * (f x₀ / 2) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), show x₀ + ε - (x₀ - ε) = 2 * ε by ring]
  linarith [hmass, mul_pos (mul_pos two_pos hε_pos) hlt]

private lemma not_isLocalMax_of_affineDiffOp_pos {a c σ lam : ℝ} (hσ : 0 < σ)
    (hlam : 0 < lam) {ψ : ℝ → ℝ} (hψ_cd : ContDiffOn ℝ 2 ψ (Ioi 0))
    (hψ_ode : ∀ u ∈ Ioi (0 : ℝ), affineDiffOp a c σ ψ u - lam * ψ u = 0)
    (hψ_pos : ∀ u ∈ Ioi (0 : ℝ), 0 < ψ u) {u₀ : ℝ} (hu₀ : 0 < u₀) :
    ¬ IsLocalMax ψ u₀ := by
  intro hmax
  obtain ⟨_, hd2⟩ := contDiffOn_two_hasDerivAt hψ_cd hu₀
  have hode := hψ_ode u₀ hu₀
  have hd0 : deriv ψ u₀ = 0 := hmax.deriv_eq_zero
  rw [affineDiffOp_apply, hd0, mul_zero, add_zero] at hode
  have hd2_pos : 0 < deriv (deriv ψ) u₀ := by
    have hcoeff : 0 < (1 / 2 : ℝ) * σ ^ 2 * u₀ ^ 2 := by positivity
    nlinarith [mul_pos hlam (hψ_pos u₀ hu₀)]
  have h2nd : deriv (deriv ψ) u₀ ≤ 0 := by
    by_contra! hlt
    have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ • (deriv ψ (u₀ + t) - deriv ψ u₀) :=
      hd2.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hlt)
    obtain ⟨δ₁, hδ₁, hslope⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev1)
    obtain ⟨δ₂, hδ₂, hloc⟩ := Metric.eventually_nhds_iff.mp hmax
    let r : ℝ := min (min δ₁ δ₂ / 2) u₀
    have hr_pos : 0 < r := by positivity
    have hmem_sub : Icc u₀ (u₀ + r) ⊆ Ioi 0 := fun t ht ↦ lt_of_lt_of_le hu₀ ht.1
    have hr₁ : r < δ₁ := (min_le_left _ _).trans_lt
      ((half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_left _ _))
    have hr₂ : r < δ₂ := (min_le_left _ _).trans_lt
      ((half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_right _ _))
    have hfx : ψ (u₀ + r) ≤ ψ u₀ := hloc (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hr_pos]; exact hr₂)
    obtain ⟨ξ, ⟨hξ1, hξ2⟩, hξmvt⟩ := exists_deriv_eq_slope ψ (by linarith : u₀ < u₀ + r)
      (hψ_cd.continuousOn.mono hmem_sub)
      ((hψ_cd.differentiableOn two_ne_zero).mono fun t ht ↦ lt_trans hu₀ ht.1)
    have hdξ_nonpos : deriv ψ ξ ≤ 0 := by
      rw [hξmvt, add_sub_cancel_left]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hfx) hr_pos.le
    have ht_pos : 0 < ξ - u₀ := sub_pos.mpr hξ1
    have hgt := hslope (by rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; linarith) ht_pos
    rw [add_sub_cancel u₀ ξ, hd0, sub_zero, smul_eq_mul] at hgt
    linarith [mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht_pos.le) hdξ_nonpos]
  linarith

private lemma deriv_pos_of_pos_of_tendsto_zero_left {a c σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    {ψ : ℝ → ℝ} (hψ_cd : ContDiffOn ℝ 2 ψ (Ioi 0))
    (hψ_ode : ∀ u ∈ Ioi (0 : ℝ), affineDiffOp a c σ ψ u - lam * ψ u = 0)
    (hψ_pos : ∀ u ∈ Ioi (0 : ℝ), 0 < ψ u)
    (hlim0 : Tendsto ψ (𝓝[>] 0) (𝓝 0)) {u : ℝ} (hu : 0 < u) :
    0 < deriv ψ u := by
  have hdiff_on : DifferentiableOn ℝ ψ (Ioi 0) := hψ_cd.differentiableOn two_ne_zero
  have hmono_pt : ∀ v w : ℝ, 0 < v → v < w → ψ v ≤ ψ w := by
    intro v w hv hvw
    by_contra! hgt
    let ψ₀ : ℝ → ℝ := fun x ↦ if x = 0 then 0 else ψ x
    have hcont : ContinuousOn ψ₀ (Icc 0 w) := by
      intro x hx
      rcases hx.1.eq_or_lt with rfl | hx_pos
      · have hval0 : ψ₀ 0 = 0 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
        rw [ContinuousWithinAt, hval0, tendsto_nhds]
        intro s hs_open hs0
        obtain ⟨δ, hδ_pos, hδ⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
          (hlim0 (hs_open.mem_nhds hs0))
        have hmem_nhds : Icc (0 : ℝ) w ∩ Iio δ ∈ 𝓝[Icc 0 w] 0 :=
          inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hδ_pos))
        refine Filter.mem_of_superset hmem_nhds fun y hy ↦ ?_
        rcases hy.1.1.eq_or_lt with rfl | hy_pos
        · simpa [ψ₀] using hs0
        · have hy_mem : y ∈ Ioc (0 : ℝ) δ := ⟨hy_pos, hy.2.le⟩
          simpa [ψ₀, ite_eq_right_iff.mpr (fun h ↦ absurd h hy_pos.ne')] using hδ hy_mem
      · have hev : ψ₀ =ᶠ[𝓝 x] ψ := Filter.mem_of_superset (isOpen_Ioi.mem_nhds hx_pos)
          fun y hy ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hy.ne'
        exact (((hψ_cd.continuousOn.continuousWithinAt hx_pos).continuousAt
          (isOpen_Ioi.mem_nhds hx_pos)).congr_of_eventuallyEq hev).continuousWithinAt
    obtain ⟨m, hm_mem, hm_max⟩ := isCompact_Icc.exists_isMaxOn (⟨0, le_rfl, hvw.le.trans' hv.le⟩)
      hcont
    have hm_pos : 0 < m := by
      rcases hm_mem.1.eq_or_lt with rfl | hm0
      · have hle : ψ₀ v ≤ ψ₀ 0 := hm_max ⟨hv.le, hvw.le⟩
        simp only [ψ₀, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hv.ne')] at hle
        linarith [hψ_pos v hv]
      · exact hm0
    have hm_lt : m < w := by
      rcases hm_mem.2.eq_or_lt with hm_eq | hm_w
      · subst hm_eq
        have hle : ψ₀ v ≤ ψ₀ m := hm_max ⟨hv.le, hvw.le⟩
        simp only [ψ₀, ite_eq_right_iff.mpr (fun h ↦ absurd h hv.ne'),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hm_pos.ne')] at hle
        linarith
      · exact hm_w
    have hm_lmax : IsLocalMax ψ m := by
      refine Filter.mem_of_superset (Ioo_mem_nhds hm_pos hm_lt) fun y hy ↦ ?_
      have hle : ψ₀ y ≤ ψ₀ m := hm_max ⟨hy.1.le, hy.2.le⟩
      simpa [ψ₀, ite_eq_right_iff.mpr (fun h ↦ absurd h hy.1.ne'),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hm_pos.ne')] using hle
    exact not_isLocalMax_of_affineDiffOp_pos hσ hlam hψ_cd hψ_ode hψ_pos hm_pos hm_lmax
  have h_deriv_nonneg : ∀ x : ℝ, 0 < x → 0 ≤ deriv ψ x := by
    intro x hx
    have hlim_slope :=
      (hdiff_on.differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt.tendsto_slope_zero_right
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ t⁻¹ • (ψ (x + t) - ψ x) :=
      eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦
        mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr (hmono_pt x (x + t) hx (by linarith)))
    exact ge_of_tendsto hlim_slope hev
  have hd_nn : 0 ≤ deriv ψ u := h_deriv_nonneg u hu
  rcases hd_nn.eq_or_lt with hd0 | hd_pos
  · exfalso
    obtain ⟨_, hd2⟩ := contDiffOn_two_hasDerivAt hψ_cd hu
    have hode := hψ_ode u hu
    rw [affineDiffOp_apply, ← hd0, mul_zero, add_zero] at hode
    have hd2_pos : 0 < deriv (deriv ψ) u := by
      have hcoeff : 0 < (1 / 2 : ℝ) * σ ^ 2 * u ^ 2 := by positivity
      nlinarith [mul_pos hlam (hψ_pos u hu)]
    have hev_slope : ∀ᶠ t in 𝓝[<] (0 : ℝ), 0 < t⁻¹ • (deriv ψ (u + t) - deriv ψ u) :=
      hd2.tendsto_slope_zero_left.eventually (Ioi_mem_nhds hd2_pos)
    have hev_add : ∀ᶠ t in 𝓝[<] (0 : ℝ), 0 < u + t := by
      have hcont : ContinuousAt (fun t : ℝ ↦ u + t) 0 := continuousAt_const.add continuousAt_id
      exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (Ioi_mem_nhds (by simpa using hu))
    obtain ⟨t, ht_neg, ht_slope, ht_pos⟩ :=
      (eventually_mem_nhdsWithin.and (hev_slope.and hev_add)).exists
    have ht_inv_neg : t⁻¹ < 0 := inv_lt_zero.mpr (ht_neg : t < 0)
    rw [← hd0, sub_zero, smul_eq_mul] at ht_slope
    have hdt_neg : deriv ψ (u + t) < 0 :=
      by_contra fun h ↦ by linarith [mul_nonpos_of_nonpos_of_nonneg ht_inv_neg.le (not_lt.mp h)]
    linarith [h_deriv_nonneg (u + t) ht_pos]
  · exact hd_pos

private lemma deriv_neg_of_pos_of_tendsto_zero_atTop {a c σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    {ψ : ℝ → ℝ} (hψ_cd : ContDiffOn ℝ 2 ψ (Ioi 0))
    (hψ_ode : ∀ u ∈ Ioi (0 : ℝ), affineDiffOp a c σ ψ u - lam * ψ u = 0)
    (hψ_pos : ∀ u ∈ Ioi (0 : ℝ), 0 < ψ u)
    (hlimTop : Tendsto ψ atTop (𝓝 0)) {u : ℝ} (hu : 0 < u) :
    deriv ψ u < 0 := by
  have hdiff_on : DifferentiableOn ℝ ψ (Ioi 0) := hψ_cd.differentiableOn two_ne_zero
  have hanti_pt : ∀ v w : ℝ, 0 < v → v < w → ψ w ≤ ψ v := by
    intro v w hv hvw
    by_contra! hgt
    obtain ⟨M, hM_gt, hM_lt⟩ : ∃ M : ℝ, w < M ∧ ψ M < ψ w := by
      have hev := (hlimTop.eventually (Iio_mem_nhds (hψ_pos w (hv.trans hvw)))).and
        (eventually_gt_atTop w)
      obtain ⟨M, h1, h2⟩ := hev.exists
      exact ⟨M, h2, h1⟩
    have hcont : ContinuousOn ψ (Icc v M) := hψ_cd.continuousOn.mono fun x hx ↦ hv.trans_le hx.1
    obtain ⟨m, hm_mem, hm_max⟩ := isCompact_Icc.exists_isMaxOn
      (⟨v, le_rfl, (hvw.trans hM_gt).le⟩) hcont
    have hv_lt : v < m := by
      rcases hm_mem.1.eq_or_lt with rfl | hv_m
      · have hle : ψ w ≤ ψ v := hm_max ⟨hvw.le, hM_gt.le⟩
        linarith
      · exact hv_m
    have hm_lt : m < M := by
      rcases hm_mem.2.eq_or_lt with hm_eq | hm_M
      · subst hm_eq
        have hle : ψ w ≤ ψ m := hm_max ⟨hvw.le, hM_gt.le⟩
        linarith
      · exact hm_M
    have hm_lmax : IsLocalMax ψ m :=
      Filter.mem_of_superset (Ioo_mem_nhds hv_lt hm_lt) fun y hy ↦ hm_max ⟨hy.1.le, hy.2.le⟩
    exact not_isLocalMax_of_affineDiffOp_pos hσ hlam hψ_cd hψ_ode hψ_pos (hv.trans hv_lt) hm_lmax
  have hd_np : deriv ψ u ≤ 0 := by
    have hlim_slope :=
      (hdiff_on.differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt.tendsto_slope_zero_right
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (ψ (u + t) - ψ u) ≤ 0 :=
      eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le)
          (sub_nonpos.mpr (hanti_pt u (u + t) hu (by linarith)))
    exact le_of_tendsto hlim_slope hev
  rcases hd_np.eq_or_lt with hd0 | hd_neg
  · exfalso
    obtain ⟨_, hd2⟩ := contDiffOn_two_hasDerivAt hψ_cd hu
    have hode := hψ_ode u hu
    rw [affineDiffOp_apply, hd0, mul_zero, add_zero] at hode
    have hd2_pos : 0 < deriv (deriv ψ) u := by
      have hcoeff : 0 < (1 / 2 : ℝ) * σ ^ 2 * u ^ 2 := by positivity
      nlinarith [mul_pos hlam (hψ_pos u hu)]
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ • (deriv ψ (u + t) - deriv ψ u) :=
      hd2.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hd2_pos)
    obtain ⟨t, ht_pos, ht⟩ := (eventually_mem_nhdsWithin.and hev).exists
    have hdt_pos : 0 < deriv ψ (u + t) := by
      rw [hd0, sub_zero, smul_eq_mul] at ht
      exact pos_of_mul_pos_right ht (inv_pos.mpr (ht_pos : 0 < t)).le
    have hut_np : deriv ψ (u + t) ≤ 0 := by
      have hut : 0 < u + t := by linarith [show 0 < t from ht_pos]
      have hlim_s :=
        (hdiff_on.differentiableAt (isOpen_Ioi.mem_nhds hut)).hasDerivAt.tendsto_slope_zero_right
      exact le_of_tendsto hlim_s (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hs.le)
          (sub_nonpos.mpr (hanti_pt (u + t) (u + t + s) hut (by linarith))))
    linarith
  · exact hd_neg

private lemma deriv_affineEigenUp_pos_of_pos {a c σ lam u : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    (hc : 0 < c) (hu : 0 < u) :
    0 < deriv (affineEigenUp a c σ lam) u := by
  let p := -affineCharRootNeg a σ lam
  let q := affineCharRootPos a σ lam
  let κ := affineDriftScale c σ
  have hp : 0 < p := neg_pos.mpr (affineCharRootNeg_lt_zero a hσ hlam)
  have hq : 0 < q := affineCharRootPos_pos a hσ hlam
  have hκ : 0 < κ := div_pos (mul_pos two_pos (abs_pos.mpr hc.ne')) (sq_pos_of_pos hσ)
  let F : ℝ → ℝ → ℝ := fun v t ↦ Real.exp (-t) * t ^ (p - 1) * (1 + v * t / κ) ^ q
  let F' : ℝ → ℝ → ℝ := fun v t ↦ (q / κ) * Real.exp (-t) * t ^ p * (1 + v * t / κ) ^ (q - 1)
  let φ : ℝ → ℝ := fun v ↦ κ ^ (-p) * ∫ t in Ioi (0 : ℝ), F v t
  have hev : affineEigenUp a c σ lam =ᶠ[𝓝 u] φ :=
    Filter.mem_of_superset (isOpen_Ioi.mem_nhds hu) fun v hv ↦ by
      dsimp only [φ, F, p, q, κ]
      rw [neg_neg]
      exact affineEigenUp_eq_posDrift_integral hσ hlam hc hv
  have hint_F : ∀ v : ℝ, 0 < v → IntegrableOn (F v) (Ioi 0) := fun v hv ↦ by
    let Mv : ℝ := max 1 (v / κ)
    have hMv1 : 1 ≤ Mv := le_max_left _ _
    have hMv_vk : v / κ ≤ Mv := le_max_right _ _
    have hdom : IntegrableOn
        (fun t : ℝ ↦ Mv ^ q * (t ^ (p - 1) * (1 + t) ^ q * Real.exp (-1 * t))) (Ioi 0) :=
      (integrableOn_Ioi_rpow_one_add_exp (α := p - 1) (β := q) (by linarith) one_pos).const_mul _
    refine hdom.mono' ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
    · have hcont : ContinuousOn (F v) (Ioi 0) :=
        ((continuous_neg.rexp.continuousOn.mul
          (continuousOn_id.rpow_const fun (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) ↦ Or.inl ht.ne')).mul
          (((continuous_const.add ((continuous_const.mul continuous_id).div_const κ)).continuousOn
            ).rpow_const fun (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) ↦ Or.inl (by
              dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]
              have ht0 : 0 < t := ht
              positivity)))
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · have ht0 : 0 < t := ht
      have h1vt : 1 + v * t / κ ≤ Mv * (1 + t) := by
        have hvt : v * t / κ = (v / κ) * t := by ring
        rw [hvt, mul_add, mul_one]
        nlinarith [mul_le_mul_of_nonneg_right hMv_vk ht0.le]
      have hpow : (1 + v * t / κ) ^ q ≤ Mv ^ q * (1 + t) ^ q := by
        rw [← mul_rpow (by positivity) (by linarith)]
        exact rpow_le_rpow (by positivity) h1vt hq.le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (exp_pos _).le
        (rpow_nonneg ht0.le _)) (rpow_nonneg (by positivity) _))]
      calc Real.exp (-t) * t ^ (p - 1) * (1 + v * t / κ) ^ q
          ≤ Real.exp (-t) * t ^ (p - 1) * (Mv ^ q * (1 + t) ^ q) := by gcongr
        _ = Mv ^ q * (t ^ (p - 1) * (1 + t) ^ q * Real.exp (-1 * t)) := by
            rw [neg_one_mul]; ring
  let M : ℝ := max 1 (2 * u / κ)
  let r : ℝ := max (q - 1) 0
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_uk : 2 * u / κ ≤ M := le_max_right _ _
  have hr0 : 0 ≤ r := le_max_right _ _
  have hr_q : q - 1 ≤ r := le_max_left _ _
  let bound : ℝ → ℝ := fun t ↦ ((q / κ) * M ^ r) * (t ^ p * (1 + t) ^ r * Real.exp (-1 * t))
  have hbound_int : IntegrableOn bound (Ioi 0) :=
    (integrableOn_Ioi_rpow_one_add_exp (α := p) (β := r) (by linarith) one_pos).const_mul _
  have hs : Ioo (u / 2) (2 * u) ∈ 𝓝 u := Ioo_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ᶠ v in 𝓝 u, AEStronglyMeasurable (F v) (volume.restrict (Ioi 0)) :=
    eventually_of_mem hs fun v hv ↦ (hint_F v (by linarith [hv.1])).aestronglyMeasurable
  have hF'_cont : ContinuousOn (F' u) (Ioi 0) :=
    (((continuousOn_const.mul continuous_neg.rexp.continuousOn).mul
      (continuousOn_id.rpow_const fun (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) ↦ Or.inl ht.ne')).mul
      (((continuous_const.add ((continuous_const.mul continuous_id).div_const κ)).continuousOn
        ).rpow_const fun (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) ↦ Or.inl (by
          dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]
          have ht0 : 0 < t := ht
          positivity)))
  have hF'_meas : AEStronglyMeasurable (F' u) (volume.restrict (Ioi 0)) :=
    hF'_cont.aestronglyMeasurable measurableSet_Ioi
  have h_bound : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      ∀ v ∈ Ioo (u / 2) (2 * u), ‖F' v t‖ ≤ bound t := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht v hv ↦ ?_
    have ht0 : 0 < t := ht
    have hv0 : 0 < v := by linarith [hv.1]
    have h1ge : 1 ≤ 1 + v * t / κ := by
      have : 0 ≤ v * t / κ := by positivity
      linarith
    have h1vt : 1 + v * t / κ ≤ M * (1 + t) := by
      have hvt : v * t / κ ≤ (2 * u / κ) * t := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv.2.le ht0.le) hκ.le
      rw [mul_add, mul_one]
      nlinarith [mul_le_mul_of_nonneg_right hM_uk ht0.le]
    have hpow : (1 + v * t / κ) ^ (q - 1) ≤ M ^ r * (1 + t) ^ r := by
      calc (1 + v * t / κ) ^ (q - 1)
          ≤ (1 + v * t / κ) ^ r := rpow_le_rpow_of_exponent_le h1ge hr_q
        _ ≤ (M * (1 + t)) ^ r := rpow_le_rpow (by positivity) h1vt hr0
        _ = M ^ r * (1 + t) ^ r := mul_rpow (by positivity) (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (div_pos hq hκ).le
      (exp_pos _).le) (rpow_nonneg ht0.le _)) (rpow_nonneg (by positivity) _))]
    calc (q / κ) * Real.exp (-t) * t ^ p * (1 + v * t / κ) ^ (q - 1)
        ≤ (q / κ) * Real.exp (-t) * t ^ p * (M ^ r * (1 + t) ^ r) := by gcongr
      _ = bound t := by dsimp [bound]; rw [neg_one_mul]; ring
  have h_diff : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      ∀ v ∈ Ioo (u / 2) (2 * u), HasDerivAt (F · t) (F' v t) v := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht v hv ↦ ?_
    have ht0 : 0 < t := ht
    have hv0 : 0 < v := by linarith [hv.1]
    have hbase : 0 < 1 + v * t / κ := by positivity
    have ha : HasDerivAt (fun x : ℝ ↦ 1 + x * t / κ) (t / κ) v := by
      have h1 : HasDerivAt (fun x : ℝ ↦ x * (t / κ)) (t / κ) v := by
        simpa using (hasDerivAt_id v).mul_const (t / κ)
      simpa only [mul_div_assoc] using h1.const_add (1 : ℝ)
    have hp' : HasDerivAt (fun y : ℝ ↦ y ^ q) (q * (1 + v * t / κ) ^ (q - 1)) (1 + v * t / κ) :=
      hasDerivAt_rpow_const (Or.inl hbase.ne')
    have hcomp := (hp'.comp v ha).const_mul (Real.exp (-t) * t ^ (p - 1))
    refine hcomp.congr_deriv ?_
    have htp : t ^ (p - 1) * t = t ^ p := by
      conv_rhs => rw [← sub_add_cancel p 1]
      rw [rpow_add ht0, rpow_one]
    dsimp [F']
    calc Real.exp (-t) * t ^ (p - 1) * (q * (1 + v * t / κ) ^ (q - 1) * (t / κ))
        = (q / κ) * Real.exp (-t) * (t ^ (p - 1) * t) * (1 + v * t / κ) ^ (q - 1) := by ring
      _ = (q / κ) * Real.exp (-t) * t ^ p * (1 + v * t / κ) ^ (q - 1) := by rw [htp]
  have hder_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas (hint_F u hu)
    hF'_meas h_bound hbound_int h_diff).2
  have hder_φ : HasDerivAt φ (κ ^ (-p) * ∫ t in Ioi (0 : ℝ), F' u t) u := hder_int.const_mul _
  rw [hev.deriv_eq, hder_φ.deriv]
  have hF'_int : IntegrableOn (F' u) (Ioi 0) :=
    hbound_int.mono' hF'_meas (h_bound.mono fun _ ht ↦ ht u ⟨by linarith, by linarith⟩)
  have hF'_int_pos : 0 < ∫ t in Ioi (0 : ℝ), F' u t :=
    setIntegral_pos_of_continuous_pos isOpen_Ioi ⟨1, zero_lt_one⟩ hF'_int hF'_cont
      fun t ht ↦ by
        have ht0 : 0 < t := ht
        exact mul_pos (mul_pos (mul_pos (div_pos hq hκ) (exp_pos _)) (rpow_pos_of_pos ht0 _))
          (rpow_pos_of_pos (by positivity) _)
  exact mul_pos (rpow_pos_of_pos hκ _) hF'_int_pos

/-- Strictly positive derivative $\psi_\uparrow'(u) > 0$ on $(0, \infty)$ for every
$c \in \mathbb{R}$. -/
theorem deriv_affineEigenUp_pos (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam) {u : ℝ}
    (hu : 0 < u) :
    0 < deriv (affineEigenUp a c σ lam) u := by
  by_cases hc_neg : c < 0
  · exact deriv_pos_of_pos_of_tendsto_zero_left hσ hlam
      (contDiffOn_affineEigenUp a c σ lam hσ hlam)
      (fun _ hv ↦ affineDiffOp_affineEigenUp a c σ lam hσ hlam hv)
      (fun _ hv ↦ affineEigenUp_pos a c σ lam hσ hlam hv)
      (isBigO_affineEigenUp_zero_of_neg a c σ lam hσ hlam hc_neg).2 hu
  · by_cases hc0 : c = 0
    · subst hc0
      have hev : affineEigenUp a 0 σ lam =ᶠ[𝓝 u] fun s : ℝ ↦ s ^ affineCharRootPos a σ lam :=
        Filter.mem_of_superset (isOpen_Ioi.mem_nhds hu) fun _ _ ↦
          affineEigenUp_zero_drift a σ lam _
      rw [hev.deriv_eq, (hasDerivAt_rpow_const (Or.inl hu.ne')).deriv]
      exact mul_pos (affineCharRootPos_pos a hσ hlam) (rpow_pos_of_pos hu _)
    · exact deriv_affineEigenUp_pos_of_pos hσ hlam
        (lt_of_le_of_ne (not_lt.mp hc_neg) (Ne.symm hc0)) hu

/-- Strictly negative derivative $\psi_\downarrow'(u) < 0$ on $(0, \infty)$ for every
$c \in \mathbb{R}$. -/
theorem deriv_affineEigenDown_neg (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam) {u : ℝ}
    (hu : 0 < u) :
    deriv (affineEigenDown a c σ lam) u < 0 :=
  deriv_neg_of_pos_of_tendsto_zero_atTop hσ hlam
    (contDiffOn_affineEigenDown a c σ lam hσ hlam)
    (fun _ hv ↦ affineDiffOp_affineEigenDown a c σ lam hσ hlam hv)
    (fun _ hv ↦ affineEigenDown_pos a c σ lam hσ hlam hv)
    (tendsto_affineEigenDown_atTop_zero a c σ lam hσ hlam) hu

/-- Strict monotonicity of $\psi_\uparrow$ on $(0, \infty)$ for every $c \in \mathbb{R}$. -/
theorem strictMonoOn_affineEigenUp (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam) :
    StrictMonoOn (affineEigenUp a c σ lam) (Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (contDiffOn_affineEigenUp a c σ lam hσ hlam).continuousOn
    fun _ hu ↦ deriv_affineEigenUp_pos a c σ lam hσ hlam (by simpa [interior_Ioi] using hu)

/-- Strict antitonicity of $\psi_\downarrow$ on $(0, \infty)$ for every $c \in \mathbb{R}$. -/
theorem strictAntiOn_affineEigenDown (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam) :
    StrictAntiOn (affineEigenDown a c σ lam) (Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (contDiffOn_affineEigenDown a c σ lam hσ hlam).continuousOn
    fun _ hu ↦ deriv_affineEigenDown_neg a c σ lam hσ hlam (by simpa [interior_Ioi] using hu)

end Monotonicity

/-! ### 2. Wronskian nonvanishing, Liouville formula, and boundary uniqueness -/

section WronskianAndUniqueness

/-- Strict negativity of the Wronskian $\mathcal{W}(\psi_\uparrow, \psi_\downarrow)(v) < 0$ on
$(0, \infty)$ for all $a, c \in \mathbb{R}$, $\sigma > 0$, $\lambda > 0$. -/
theorem affineWronskian_neg (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam) {v : ℝ} (hv : 0 < v) :
    affineWronskian (affineEigenUp a c σ lam) (affineEigenDown a c σ lam) v < 0 := by
  rw [affineWronskian_apply]
  have h1 : 0 < affineEigenUp a c σ lam v := affineEigenUp_pos a c σ lam hσ hlam hv
  have h2 : deriv (affineEigenDown a c σ lam) v < 0 :=
    deriv_affineEigenDown_neg a c σ lam hσ hlam hv
  have h3 : 0 < deriv (affineEigenUp a c σ lam) v :=
    deriv_affineEigenUp_pos a c σ lam hσ hlam hv
  have h4 : 0 < affineEigenDown a c σ lam v := affineEigenDown_pos a c σ lam hσ hlam hv
  linarith [mul_neg_of_pos_of_neg h1 h2, mul_pos h3 h4]

/-- Strict negativity of the Liouville Wronskian constant $C_{\mathcal{W}} < 0$. -/
theorem affineWronskianConst_neg (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam) :
    affineWronskianConst a c σ lam < 0 := by
  rw [affineWronskianConst_def]
  exact mul_neg_of_neg_of_pos (affineWronskian_neg a c σ lam hσ hlam zero_lt_one) (exp_pos _)

private lemma affineWronskian_eq_liouville_of_ode {a c σ lam : ℝ} (hσ : 0 < σ)
    {ψ₁ ψ₂ : ℝ → ℝ} (hψ₁_cd : ContDiffOn ℝ 2 ψ₁ (Ioi 0))
    (hψ₂_cd : ContDiffOn ℝ 2 ψ₂ (Ioi 0))
    (hψ₁_ode : ∀ v ∈ Ioi (0 : ℝ), affineDiffOp a c σ ψ₁ v - lam * ψ₁ v = 0)
    (hψ₂_ode : ∀ v ∈ Ioi (0 : ℝ), affineDiffOp a c σ ψ₂ v - lam * ψ₂ v = 0)
    {v : ℝ} (hv : 0 < v) :
    affineWronskian ψ₁ ψ₂ v =
      (affineWronskian ψ₁ ψ₂ 1 * Real.exp (-affineDriftParam c σ)) *
        v ^ (-2 * a / σ ^ 2) * Real.exp (affineDriftParam c σ / v) := by
  let p : ℝ := 2 * a / σ ^ 2
  let ϑ : ℝ := affineDriftParam c σ
  let μ : ℝ → ℝ := fun x ↦ x ^ p * Real.exp (-ϑ / x)
  let I : ℝ → ℝ := fun x ↦ affineWronskian ψ₁ ψ₂ x * μ x
  have hderiv_I : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt I 0 x := by
    intro x hx
    have hx0 : 0 < x := hx
    obtain ⟨hdψ₁, hd2ψ₁⟩ := contDiffOn_two_hasDerivAt hψ₁_cd hx0
    obtain ⟨hdψ₂, hd2ψ₂⟩ := contDiffOn_two_hasDerivAt hψ₂_cd hx0
    have hdW : HasDerivAt (affineWronskian ψ₁ ψ₂)
        (ψ₁ x * deriv (deriv ψ₂) x - deriv (deriv ψ₁) x * ψ₂ x) x := by
      have hW_eq : affineWronskian ψ₁ ψ₂ =
          fun y ↦ ψ₁ y * deriv ψ₂ y - deriv ψ₁ y * ψ₂ y := by
        ext y; exact affineWronskian_apply ψ₁ ψ₂ y
      rw [hW_eq]
      exact ((hdψ₁.mul hd2ψ₂).sub (hd2ψ₁.mul hdψ₂)).congr_deriv (by ring)
    have hμ₁ : HasDerivAt (fun y : ℝ ↦ y ^ p) (p * x ^ (p - 1)) x :=
      hasDerivAt_rpow_const (Or.inl hx0.ne')
    have hμ₂ : HasDerivAt (fun y : ℝ ↦ Real.exp (-ϑ / y))
        ((ϑ / x ^ 2) * Real.exp (-ϑ / x)) x := by
      have harg : HasDerivAt (fun y : ℝ ↦ -ϑ * y⁻¹) (ϑ / x ^ 2) x := by
        simpa [div_eq_mul_inv] using
          ((hasDerivAt_inv hx0.ne').const_mul (-ϑ)).congr_deriv (by ring)
      have heq : (fun y : ℝ ↦ Real.exp (-ϑ / y)) = fun y ↦ Real.exp (-ϑ * y⁻¹) := by
        ext y; rw [div_eq_mul_inv]
      rw [heq]
      simpa [mul_comm, div_eq_mul_inv] using harg.exp
    have hμ : HasDerivAt μ ((2 * (a * x + c) / (σ ^ 2 * x ^ 2)) * μ x) x := by
      refine (hμ₁.mul hμ₂).congr_deriv ?_
      have hxp : x ^ (p - 1) = x ^ p / x := rpow_sub_one hx0.ne' p
      have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
      have hcoef : p / x + ϑ / x ^ 2 = 2 * (a * x + c) / (σ ^ 2 * x ^ 2) := by
        dsimp [p, ϑ]
        rw [affineDriftParam_def]
        field_simp [hσ2, hx0.ne']
      rw [hxp]
      calc p * (x ^ p / x) * Real.exp (-ϑ / x) + x ^ p * (ϑ / x ^ 2 * Real.exp (-ϑ / x))
          = (p / x + ϑ / x ^ 2) * μ x := by dsimp [μ]; ring
        _ = 2 * (a * x + c) / (σ ^ 2 * x ^ 2) * μ x := by rw [hcoef]
    have hode₁ := hψ₁_ode x hx0
    have hode₂ := hψ₂_ode x hx0
    rw [affineDiffOp_apply] at hode₁ hode₂
    have hW_ode : (1 / 2 : ℝ) * σ ^ 2 * x ^ 2 *
          (ψ₁ x * deriv (deriv ψ₂) x - deriv (deriv ψ₁) x * ψ₂ x) +
        (a * x + c) * affineWronskian ψ₁ ψ₂ x = 0 := by
      rw [affineWronskian_apply]
      linear_combination ψ₁ x * hode₂ - ψ₂ x * hode₁
    have hI_at : HasDerivAt I
        ((ψ₁ x * deriv (deriv ψ₂) x - deriv (deriv ψ₁) x * ψ₂ x) * μ x +
          affineWronskian ψ₁ ψ₂ x * ((2 * (a * x + c) / (σ ^ 2 * x ^ 2)) * μ x)) x :=
      hdW.mul hμ
    refine hI_at.congr_deriv ?_
    have hcoeff : (1 / 2 : ℝ) * σ ^ 2 * x ^ 2 ≠ 0 := by positivity
    have hσ2x2 : σ ^ 2 * x ^ 2 ≠ 0 := by positivity
    have hderiv_zero : (ψ₁ x * deriv (deriv ψ₂) x - deriv (deriv ψ₁) x * ψ₂ x) +
        affineWronskian ψ₁ ψ₂ x * (2 * (a * x + c) / (σ ^ 2 * x ^ 2)) = 0 := by
      field_simp [hσ2x2]
      linear_combination 2 * hW_ode
    calc (ψ₁ x * deriv (deriv ψ₂) x - deriv (deriv ψ₁) x * ψ₂ x) * μ x +
          affineWronskian ψ₁ ψ₂ x * (2 * (a * x + c) / (σ ^ 2 * x ^ 2) * μ x)
        = ((ψ₁ x * deriv (deriv ψ₂) x - deriv (deriv ψ₁) x * ψ₂ x) +
            affineWronskian ψ₁ ψ₂ x * (2 * (a * x + c) / (σ ^ 2 * x ^ 2))) * μ x := by ring
      _ = 0 := by rw [hderiv_zero, zero_mul]
  have hconst : I v = I 1 :=
    (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun x hx ↦ (hderiv_I x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hderiv_I x hx).differentiableAt.fderivWithin (uniqueDiffOn_Ioi 0 x hx),
          (hderiv_I x hx).hasFDerivAt.fderiv]
        simp)
      hv zero_lt_one
  have hI1 : I 1 = affineWronskian ψ₁ ψ₂ 1 * Real.exp (-ϑ) := by
    dsimp [I, μ]
    rw [Real.one_rpow, one_mul, div_one]
  rw [hI1] at hconst
  have hv_pow : v ^ p * v ^ (-2 * a / σ ^ 2) = 1 := by
    dsimp [p]
    rw [← rpow_add hv, show 2 * a / σ ^ 2 + -2 * a / σ ^ 2 = 0 by ring, rpow_zero]
  have hv_exp : Real.exp (-ϑ / v) * Real.exp (ϑ / v) = 1 := by
    rw [← Real.exp_add, show -ϑ / v + ϑ / v = 0 by ring, Real.exp_zero]
  calc affineWronskian ψ₁ ψ₂ v
      = (affineWronskian ψ₁ ψ₂ v * (v ^ p * Real.exp (-ϑ / v))) *
          (v ^ (-2 * a / σ ^ 2) * Real.exp (ϑ / v)) := by
            linear_combination
              (affineWronskian ψ₁ ψ₂ v * Real.exp (-ϑ / v) * Real.exp (ϑ / v)) * hv_pow.symm +
              affineWronskian ψ₁ ψ₂ v * hv_exp.symm
    _ = I v * (v ^ (-2 * a / σ ^ 2) * Real.exp (ϑ / v)) := rfl
    _ = (affineWronskian ψ₁ ψ₂ 1 * Real.exp (-ϑ)) *
          v ^ (-2 * a / σ ^ 2) * Real.exp (ϑ / v) := by rw [hconst]; ring

/-- Liouville's Wronskian identity: for all $a, c \in \mathbb{R}$, $\sigma > 0$, $\lambda > 0$,
and $v > 0$,
$\mathcal{W}(\psi_\uparrow, \psi_\downarrow)(v) =
C_{\mathcal{W}} v^{-2a/\sigma^2} e^{2c/(\sigma^2 v)}$. -/
theorem affineWronskian_eq_liouville (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam) {v : ℝ}
    (hv : 0 < v) :
    affineWronskian (affineEigenUp a c σ lam) (affineEigenDown a c σ lam) v =
      affineWronskianConst a c σ lam * v ^ (-2 * a / σ ^ 2) *
        Real.exp (affineDriftParam c σ / v) := by
  rw [affineWronskianConst_def]
  exact affineWronskian_eq_liouville_of_ode hσ
    (contDiffOn_affineEigenUp a c σ lam hσ hlam)
    (contDiffOn_affineEigenDown a c σ lam hσ hlam)
    (fun _ hx ↦ affineDiffOp_affineEigenUp a c σ lam hσ hlam hx)
    (fun _ hx ↦ affineDiffOp_affineEigenDown a c σ lam hσ hlam hx) hv

/-- Uniqueness up to scalar multiplication for bounded-near-zero solutions when $c > 0$: any
$C^2(0, \infty)$ solution $\psi$ of $\mathcal{L}^0\psi - \lambda\psi = 0$ bounded on $(0, 1)$
satisfies $\psi(u) = \alpha \psi_\uparrow(u)$ on $(0, \infty)$ for some $\alpha \in \mathbb{R}$.
-/
theorem eq_smul_affineEigenUp_of_bounded_zero (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam)
    (hc : 0 < c) {ψ : ℝ → ℝ} (hψ_cd : ContDiffOn ℝ 2 ψ (Ioi 0))
    (hψ_ode : ∀ u ∈ Ioi (0 : ℝ), affineDiffOp a c σ ψ u - lam * ψ u = 0)
    (hψ_bdd : ∃ M, ∀ u ∈ Ioo (0 : ℝ) 1, |ψ u| ≤ M) :
    ∃ α : ℝ, ∀ u ∈ Ioi (0 : ℝ), ψ u = α * affineEigenUp a c σ lam u := by
  let φ : ℝ → ℝ := affineEigenUp a c σ lam
  let K : ℝ := affineWronskian φ ψ 1 * Real.exp (-affineDriftParam c σ)
  have hW : ∀ v ∈ Ioi (0 : ℝ),
      affineWronskian φ ψ v = K * v ^ (-2 * a / σ ^ 2) * Real.exp (affineDriftParam c σ / v) :=
    fun v hv ↦ affineWronskian_eq_liouville_of_ode hσ
      (contDiffOn_affineEigenUp a c σ lam hσ hlam) hψ_cd
      (fun _ hx ↦ affineDiffOp_affineEigenUp a c σ lam hσ hlam hx) hψ_ode hv
  let q : ℝ → ℝ := fun v ↦ ψ v / φ v
  have hq_deriv : ∀ v ∈ Ioi (0 : ℝ), HasDerivAt q (affineWronskian φ ψ v / (φ v) ^ 2) v := by
    intro v hv
    obtain ⟨hdφ, _⟩ := contDiffOn_two_hasDerivAt (contDiffOn_affineEigenUp a c σ lam hσ hlam) hv
    obtain ⟨hdψ, _⟩ := contDiffOn_two_hasDerivAt hψ_cd hv
    refine (hdψ.div hdφ (affineEigenUp_pos a c σ lam hσ hlam hv).ne').congr_deriv ?_
    rw [affineWronskian_apply]; ring
  have hK0 : K = 0 := by
    by_contra hK_ne
    obtain ⟨M, hM⟩ := hψ_bdd
    have hM_nn : 0 ≤ M := (abs_nonneg (ψ (1 / 2))).trans (hM (1 / 2) ⟨by norm_num, by norm_num⟩)
    let C₀ : ℝ := affineZeroLimitConst a c σ lam
    have hC₀_pos : 0 < C₀ := (affineConsts_pos a c σ lam hσ hlam).2.2 hc.ne'
    have hlim_φ : Tendsto φ (𝓝[>] 0) (𝓝 C₀) :=
      tendsto_affineEigenUp_zero_of_pos a c σ lam hσ hlam hc
    have hev_φ : ∀ᶠ u in 𝓝[>] 0, φ u ∈ Ioo (C₀ / 2) (2 * C₀) :=
      hlim_φ.eventually (Ioo_mem_nhds (by linarith) (by linarith))
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hev_φ
    let δ : ℝ := min δ₁ (1 / 2)
    have hδ_pos : 0 < δ := lt_min hδ₁_pos (by norm_num)
    have hδ_lt1 : δ < 1 := (min_le_right δ₁ (1 / 2)).trans_lt (by norm_num)
    have hδ_le : δ ≤ δ₁ := min_le_left δ₁ (1 / 2)
    have hq_bound : ∀ u ∈ Ioc (0 : ℝ) δ, |q u| ≤ M / (C₀ / 2) := by
      intro u hu
      have hu1 : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans_lt hδ_lt1⟩
      have hφ_bounds := hδ₁ ⟨hu.1, hu.2.trans hδ_le⟩
      have hφ_pos : 0 < φ u := (by positivity : (0 : ℝ) < C₀ / 2).trans hφ_bounds.1
      rw [abs_div, abs_of_pos hφ_pos]
      exact div_le_div₀ hM_nn (hM u hu1) (by positivity) hφ_bounds.1.le
    have hdiff_bound : ∀ u ∈ Ioc (0 : ℝ) δ, |q δ - q u| ≤ 4 * M / C₀ := by
      intro u hu
      have hqδ := hq_bound δ ⟨hδ_pos, le_rfl⟩
      have hqu := hq_bound u hu
      have htri : |q δ - q u| ≤ |q δ| + |q u| := abs_sub (q δ) (q u)
      linarith [show 2 * (M / (C₀ / 2)) = 4 * M / C₀ by ring]
    let κ : ℝ := affineDriftParam c σ
    have hκ_pos : 0 < κ := div_pos (mul_pos two_pos hc) (sq_pos_of_pos hσ)
    let N : ℕ := Nat.ceil (max 0 (2 - 2 * a / σ ^ 2))
    have hN_ge : 2 - 2 * a / σ ^ 2 ≤ (N : ℝ) :=
      (le_max_right _ _).trans (Nat.le_ceil _)
    let c₀ : ℝ := κ ^ N / ((N.factorial : ℝ) * (2 * C₀) ^ 2)
    have hc₀_pos : 0 < c₀ := by positivity
    let R : ℝ := δ⁻¹ + (4 * M / C₀ + 1) / (|K| * c₀)
    have hR_pos : 0 < R := by positivity
    have hR_gt : δ⁻¹ < R := lt_add_of_pos_right _ (by positivity)
    let u : ℝ := R⁻¹
    have hu_pos : 0 < u := inv_pos.mpr hR_pos
    have hu_lt_δ : u < δ := by
      rw [← inv_inv δ]
      exact inv_strictAnti₀ (inv_pos.mpr hδ_pos) hR_gt
    let g : ℝ → ℝ := fun x ↦ x ^ (-2 * a / σ ^ 2) * Real.exp (κ / x) / (φ x) ^ 2
    have hg_cont : ContinuousOn g (Icc u δ) := by
      have hsub : Icc u δ ⊆ Ioi 0 := fun x hx ↦ hu_pos.trans_le hx.1
      refine ContinuousOn.div ?_ ?_ fun x hx ↦
        pow_ne_zero 2 (affineEigenUp_pos a c σ lam hσ hlam (hsub hx)).ne'
      · exact (continuousOn_id.rpow_const fun x hx ↦ Or.inl (hsub hx).ne').mul
          ((continuousOn_const.div continuousOn_id fun x hx ↦ (hsub hx).ne').rexp)
      · exact ((contDiffOn_affineEigenUp a c σ lam hσ hlam).continuousOn.mono hsub).pow 2
    have hq_ftc : q δ - q u = K * ∫ x in u..δ, g x := by
      have hderiv_on : ∀ x ∈ uIcc u δ, HasDerivAt q (K * g x) x := by
        intro x hx
        rw [uIcc_of_le hu_lt_δ.le] at hx
        have hx0 : x ∈ Ioi (0 : ℝ) := hu_pos.trans_le hx.1
        refine (hq_deriv x hx0).congr_deriv ?_
        rw [hW x hx0]
        dsimp [g, κ]
        ring
      have hint_g : IntervalIntegrable (fun x ↦ K * g x) volume u δ :=
        (hg_cont.const_mul K).intervalIntegrable_of_Icc hu_lt_δ.le
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_on hint_g
      rw [intervalIntegral.integral_const_mul] at hftc
      exact hftc.symm
    have hg_low : ∀ x ∈ Icc u δ, c₀ * x ^ (-2 : ℝ) ≤ g x := by
      intro x hx
      have hx0 : 0 < x := hu_pos.trans_le hx.1
      have hx_lt1 : x < 1 := hx.2.trans_lt hδ_lt1
      have hφ_bounds := hδ₁ ⟨hx0, hx.2.trans hδ_le⟩
      have hexp_ge : -2 * a / σ ^ 2 ≤ (N : ℝ) - 2 := by
        rw [show -2 * a / σ ^ 2 = -(2 * a / σ ^ 2) by ring]
        linarith [hN_ge]
      have hpow_le : x ^ ((N : ℝ) - 2) ≤ x ^ (-2 * a / σ ^ 2) :=
        rpow_le_rpow_of_exponent_ge hx0 hx_lt1.le hexp_ge
      have hexp_le : (κ / x) ^ N / (N.factorial : ℝ) ≤ Real.exp (κ / x) :=
        Real.pow_div_factorial_le_exp (κ / x) (div_nonneg hκ_pos.le hx0.le) N
      have hφ_sq_le : (φ x) ^ 2 ≤ (2 * C₀) ^ 2 :=
        sq_le_sq' (by linarith [hφ_bounds.1]) hφ_bounds.2.le
      have hpow_x : x ^ ((N : ℝ) - 2) * (x ^ N)⁻¹ = x ^ (-2 : ℝ) := by
        rw [← rpow_natCast x N, ← rpow_neg hx0.le, ← rpow_add hx0]
        ring_nf
      calc c₀ * x ^ (-2 : ℝ)
          = (κ ^ N / (N.factorial : ℝ) * (x ^ ((N : ℝ) - 2) * (x ^ N)⁻¹)) / (2 * C₀) ^ 2 := by
              rw [hpow_x]; dsimp [c₀]; ring
        _ = (x ^ ((N : ℝ) - 2) * ((κ / x) ^ N / (N.factorial : ℝ))) / (2 * C₀) ^ 2 := by
              rw [div_pow]; ring
        _ ≤ (x ^ (-2 * a / σ ^ 2) * Real.exp (κ / x)) / (φ x) ^ 2 := by
              refine div_le_div₀ (by positivity)
                (mul_le_mul hpow_le hexp_le (by positivity) (rpow_nonneg hx0.le _))
                (sq_pos_of_pos (affineEigenUp_pos a c σ lam hσ hlam hx0)) hφ_sq_le
    have hint_x2 : IntervalIntegrable (fun x : ℝ ↦ x ^ (-2 : ℝ)) volume u δ :=
      (continuousOn_id.rpow_const fun _ (hx : _ ∈ Icc u δ) ↦
        Or.inl (hu_pos.trans_le hx.1).ne').intervalIntegrable_of_Icc hu_lt_δ.le
    have hint_inv2 : ∫ x in u..δ, c₀ * x ^ (-2 : ℝ) = c₀ * (u⁻¹ - δ⁻¹) := by
      have hderiv_on : ∀ x ∈ uIcc u δ, HasDerivAt (fun t : ℝ ↦ -t⁻¹) (x ^ (-2 : ℝ)) x := by
        intro x hx; rw [uIcc_of_le hu_lt_δ.le] at hx
        have hx0 : 0 < x := hu_pos.trans_le hx.1
        refine (hasDerivAt_inv hx0.ne').neg.congr_deriv ?_
        rw [neg_neg, rpow_neg hx0.le, rpow_two]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_on hint_x2]; ring
    have hint_mono : c₀ * (u⁻¹ - δ⁻¹) ≤ ∫ x in u..δ, g x := by
      rw [← hint_inv2]
      exact intervalIntegral.integral_mono_on hu_lt_δ.le (hint_x2.const_mul c₀)
        (hg_cont.intervalIntegrable_of_Icc hu_lt_δ.le) hg_low
    have hlow_abs : |K| * (c₀ * (u⁻¹ - δ⁻¹)) ≤ |q δ - q u| := by
      have hint_nn : 0 ≤ ∫ x in u..δ, g x :=
        (mul_nonneg hc₀_pos.le (sub_nonneg.mpr (inv_anti₀ hu_pos hu_lt_δ.le))).trans hint_mono
      rw [hq_ftc, abs_mul K, abs_of_nonneg hint_nn]
      exact mul_le_mul_of_nonneg_left hint_mono (abs_nonneg K)
    have hcalc : |K| * (c₀ * (u⁻¹ - δ⁻¹)) = 4 * M / C₀ + 1 := by
      dsimp [u, R]; rw [inv_inv, add_sub_cancel_left]
      have hK_pos : 0 < |K| := abs_pos.mpr hK_ne
      field_simp [hK_pos.ne', hc₀_pos.ne']
    linarith [hdiff_bound u ⟨hu_pos, hu_lt_δ.le⟩]
  have hq_const : ∀ u ∈ Ioi (0 : ℝ), q u = q 1 := fun u hu ↦ by
    refine (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun v hv ↦ ((hq_deriv v hv).differentiableAt).differentiableWithinAt)
      (fun v hv ↦ ?_) hu zero_lt_one
    have hv_zero : affineWronskian φ ψ v = 0 := by rw [hW v hv, hK0, zero_mul, zero_mul]
    have hd : HasDerivAt q 0 v := (hq_deriv v hv).congr_deriv (by rw [hv_zero, zero_div])
    rw [hd.differentiableAt.fderivWithin (uniqueDiffOn_Ioi 0 v hv), hd.hasFDerivAt.fderiv]; simp
  refine ⟨q 1, fun u hu ↦ ?_⟩
  have hφ_ne : φ u ≠ 0 := (affineEigenUp_pos a c σ lam hσ hlam hu).ne'
  have hqu : ψ u / φ u = q 1 := hq_const u hu
  calc ψ u = (ψ u / φ u) * φ u := (div_mul_cancel₀ (ψ u) hφ_ne).symm
    _ = q 1 * affineEigenUp a c σ lam u := by rw [hqu]

/-- Non-vacuity sanity witness for the Wronskian and Liouville formula at Euler–Cauchy parameters
$a = 1, c = 0, \sigma = 1, \lambda = 1$, where $\psi_\uparrow(u) = u$,
$\psi_\downarrow(u) = u^{-2}$, $C_{\mathcal{W}} = -3$, and
$\mathcal{W}(\psi_\uparrow, \psi_\downarrow)(2) = -3/4$. -/
theorem affineWronskian_zero_drift_witness :
    deriv (affineEigenUp 1 0 1 1) 1 = 1 ∧
      deriv (affineEigenDown 1 0 1 1) 1 = -2 ∧
      affineWronskianConst 1 0 1 1 = -3 ∧
      affineWronskian (affineEigenUp 1 0 1 1) (affineEigenDown 1 0 1 1) 2 = -3 / 4 := by
  have hpos : affineCharRootPos 1 1 1 = 1 := affineEigenUp_zero_drift_witness.1
  have hneg : affineCharRootNeg 1 1 1 = -2 := affineEigenUp_zero_drift_witness.2.1
  have hev_up : ∀ v : ℝ, 0 < v → deriv (affineEigenUp 1 0 1 1) v = 1 := fun v hv ↦ by
    have hev : affineEigenUp 1 0 1 1 =ᶠ[𝓝 v] fun s : ℝ ↦ s ^ (1 : ℝ) :=
      Filter.mem_of_superset (isOpen_Ioi.mem_nhds hv) fun s _ ↦
        show affineEigenUp 1 0 1 1 s = s ^ (1 : ℝ) by rw [affineEigenUp_zero_drift, hpos]
    rw [hev.deriv_eq, (hasDerivAt_rpow_const (Or.inl hv.ne')).deriv]; norm_num
  have hev_down : ∀ v : ℝ, 0 < v → deriv (affineEigenDown 1 0 1 1) v = -2 * v ^ (-3 : ℝ) :=
    fun v hv ↦ by
      have hev : affineEigenDown 1 0 1 1 =ᶠ[𝓝 v] fun s : ℝ ↦ s ^ (-2 : ℝ) :=
        Filter.mem_of_superset (isOpen_Ioi.mem_nhds hv) fun s _ ↦
          show affineEigenDown 1 0 1 1 s = s ^ (-2 : ℝ) by rw [affineEigenDown_zero_drift, hneg]
      rw [hev.deriv_eq, (hasDerivAt_rpow_const (Or.inl hv.ne')).deriv]; norm_num
  have hW1 : affineWronskian (affineEigenUp 1 0 1 1) (affineEigenDown 1 0 1 1) 1 = -3 := by
    rw [affineWronskian_apply, affineEigenUp_zero_drift, affineEigenDown_zero_drift,
      hpos, hneg, hev_up 1 zero_lt_one, hev_down 1 zero_lt_one]; norm_num
  have hCW : affineWronskianConst 1 0 1 1 = -3 := by
    rw [affineWronskianConst_def, hW1, affineDriftParam_def]; norm_num
  have hW2 : affineWronskian (affineEigenUp 1 0 1 1) (affineEigenDown 1 0 1 1) 2 = -3 / 4 := by
    rw [affineWronskian_eq_liouville 1 0 1 1 zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 2),
      hCW, affineDriftParam_def]; norm_num
  refine ⟨hev_up 1 zero_lt_one, ?_, hCW, hW2⟩
  rw [hev_down 1 zero_lt_one]; norm_num

/-- Every $C^2(0, \infty)$ solution of $\mathcal{L}^0\psi - \lambda\psi = 0$ on $(0, \infty)$
is a linear combination of $\psi_\uparrow$ and $\psi_\downarrow$ on $(0, \infty)$. -/
theorem exists_eq_add_smul_of_ode (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam)
    {ψ : ℝ → ℝ} (hψ_cd : ContDiffOn ℝ 2 ψ (Ioi 0))
    (hψ_ode : ∀ u ∈ Ioi (0 : ℝ), affineDiffOp a c σ ψ u - lam * ψ u = 0) :
    ∃ α β : ℝ, ∀ u ∈ Ioi (0 : ℝ),
      ψ u = α * affineEigenUp a c σ lam u + β * affineEigenDown a c σ lam u := by
  let φ : ℝ → ℝ := affineEigenUp a c σ lam
  let χ : ℝ → ℝ := affineEigenDown a c σ lam
  let W₀ : ℝ := affineWronskian φ χ 1
  have hW₀_neg : W₀ < 0 := affineWronskian_neg a c σ lam hσ hlam zero_lt_one
  have hW₀_ne : W₀ ≠ 0 := hW₀_neg.ne
  let α : ℝ := (ψ 1 * deriv χ 1 - deriv ψ 1 * χ 1) / W₀
  let β : ℝ := (φ 1 * deriv ψ 1 - deriv φ 1 * ψ 1) / W₀
  let η : ℝ → ℝ := fun u ↦ ψ u - (α * φ u + β * χ u)
  have hφ_cd := contDiffOn_affineEigenUp a c σ lam hσ hlam
  have hχ_cd := contDiffOn_affineEigenDown a c σ lam hσ hlam
  have hη_cd : ContDiffOn ℝ 2 η (Ioi 0) :=
    hψ_cd.sub ((contDiffOn_const.mul hφ_cd).add (contDiffOn_const.mul hχ_cd))
  have hd_eq : ∀ v ∈ Ioi (0 : ℝ),
      deriv η v = deriv ψ v - (α * deriv φ v + β * deriv χ v) := by
    intro v hv
    obtain ⟨hdψ, _⟩ := contDiffOn_two_hasDerivAt hψ_cd hv
    obtain ⟨hdφ, _⟩ := contDiffOn_two_hasDerivAt hφ_cd hv
    obtain ⟨hdχ, _⟩ := contDiffOn_two_hasDerivAt hχ_cd hv
    exact (hdψ.sub ((hdφ.const_mul α).add (hdχ.const_mul β))).deriv
  have hd2_eq : ∀ v ∈ Ioi (0 : ℝ),
      deriv (deriv η) v = deriv (deriv ψ) v - (α * deriv (deriv φ) v + β * deriv (deriv χ) v) := by
    intro v hv
    obtain ⟨_, hd2ψ⟩ := contDiffOn_two_hasDerivAt hψ_cd hv
    obtain ⟨_, hd2φ⟩ := contDiffOn_two_hasDerivAt hφ_cd hv
    obtain ⟨_, hd2χ⟩ := contDiffOn_two_hasDerivAt hχ_cd hv
    have hev : deriv η =ᶠ[𝓝 v] fun x ↦ deriv ψ x - (α * deriv φ x + β * deriv χ x) :=
      Filter.mem_of_superset (isOpen_Ioi.mem_nhds hv) hd_eq
    exact (hd2ψ.sub ((hd2φ.const_mul α).add (hd2χ.const_mul β))).congr_of_eventuallyEq hev |>.deriv
  have hη_ode : ∀ v ∈ Ioi (0 : ℝ), affineDiffOp a c σ η v - lam * η v = 0 := by
    intro v hv
    have hψv := hψ_ode v hv
    have hφv := affineDiffOp_affineEigenUp a c σ lam hσ hlam hv
    have hχv := affineDiffOp_affineEigenDown a c σ lam hσ hlam hv
    rw [affineDiffOp_apply] at hψv hφv hχv ⊢
    rw [hd_eq v hv, hd2_eq v hv]
    change (1 / 2 : ℝ) * σ ^ 2 * v ^ 2 *
        (deriv (deriv ψ) v - (α * deriv (deriv φ) v + β * deriv (deriv χ) v)) +
      (a * v + c) * (deriv ψ v - (α * deriv φ v + β * deriv χ v)) -
      lam * (ψ v - (α * φ v + β * χ v)) = 0
    linear_combination hψv - α * hφv - β * hχv
  have hW₀_exp : W₀ = φ 1 * deriv χ 1 - deriv φ 1 * χ 1 := affineWronskian_apply φ χ 1
  have hη1 : η 1 = 0 := by
    dsimp [η, α, β]
    calc ψ 1 - ((ψ 1 * deriv χ 1 - deriv ψ 1 * χ 1) / W₀ * φ 1 +
            (φ 1 * deriv ψ 1 - deriv φ 1 * ψ 1) / W₀ * χ 1)
        = (ψ 1 * W₀ - ((ψ 1 * deriv χ 1 - deriv ψ 1 * χ 1) * φ 1 +
            (φ 1 * deriv ψ 1 - deriv φ 1 * ψ 1) * χ 1)) / W₀ := by field_simp [hW₀_ne]
      _ = 0 := by
          rw [hW₀_exp]
          have hnum : ψ 1 * (φ 1 * deriv χ 1 - deriv φ 1 * χ 1) -
              ((ψ 1 * deriv χ 1 - deriv ψ 1 * χ 1) * φ 1 +
                (φ 1 * deriv ψ 1 - deriv φ 1 * ψ 1) * χ 1) = 0 := by ring
          rw [hnum, zero_div]
  have hdη1 : deriv η 1 = 0 := by
    rw [hd_eq 1 zero_lt_one]; dsimp [α, β]
    calc deriv ψ 1 - ((ψ 1 * deriv χ 1 - deriv ψ 1 * χ 1) / W₀ * deriv φ 1 +
            (φ 1 * deriv ψ 1 - deriv φ 1 * ψ 1) / W₀ * deriv χ 1)
        = (deriv ψ 1 * W₀ - ((ψ 1 * deriv χ 1 - deriv ψ 1 * χ 1) * deriv φ 1 +
            (φ 1 * deriv ψ 1 - deriv φ 1 * ψ 1) * deriv χ 1)) / W₀ := by field_simp [hW₀_ne]
      _ = 0 := by
          rw [hW₀_exp]
          have hnum : deriv ψ 1 * (φ 1 * deriv χ 1 - deriv φ 1 * χ 1) -
              ((ψ 1 * deriv χ 1 - deriv ψ 1 * χ 1) * deriv φ 1 +
                (φ 1 * deriv ψ 1 - deriv φ 1 * ψ 1) * deriv χ 1) = 0 := by ring
          rw [hnum, zero_div]
  have hW1 : affineWronskian φ η 1 = 0 := by
    rw [affineWronskian_apply, hη1, hdη1, mul_zero, mul_zero, sub_zero]
  have hW_zero : ∀ v ∈ Ioi (0 : ℝ), affineWronskian φ η v = 0 := fun v hv ↦ by
    rw [affineWronskian_eq_liouville_of_ode hσ hφ_cd hη_cd
      (fun _ hx ↦ affineDiffOp_affineEigenUp a c σ lam hσ hlam hx) hη_ode hv, hW1]
    simp
  let q : ℝ → ℝ := fun v ↦ η v / φ v
  have hq_const : ∀ u ∈ Ioi (0 : ℝ), q u = q 1 := fun u hu ↦ by
    exact (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero (f := q) (fun v hv ↦ by
      obtain ⟨hdφ, _⟩ := contDiffOn_two_hasDerivAt hφ_cd hv
      obtain ⟨hdη, _⟩ := contDiffOn_two_hasDerivAt hη_cd hv
      exact (hdη.div hdφ (affineEigenUp_pos a c σ lam hσ hlam hv).ne').differentiableAt
        |>.differentiableWithinAt)
      (fun v hv ↦ by
        obtain ⟨hdφ, _⟩ := contDiffOn_two_hasDerivAt hφ_cd hv
        obtain ⟨hdη, _⟩ := contDiffOn_two_hasDerivAt hη_cd hv
        have hqd : HasDerivAt q 0 v := by
          refine (hdη.div hdφ (affineEigenUp_pos a c σ lam hσ hlam hv).ne').congr_deriv ?_
          have hWv := hW_zero v hv
          have hnum : deriv η v * φ v - η v * deriv φ v = affineWronskian φ η v := by
            rw [affineWronskian_apply]; ring
          rw [hnum, hWv, zero_div]
        rw [hqd.differentiableAt.fderivWithin (uniqueDiffOn_Ioi 0 v hv), hqd.hasFDerivAt.fderiv]
        simp)
      hu zero_lt_one
  refine ⟨α, β, fun u hu ↦ ?_⟩
  have hqu : η u / φ u = η 1 / φ 1 := hq_const u hu
  rw [hη1, zero_div, div_eq_zero_iff] at hqu
  have hηu : η u = 0 := hqu.resolve_right (affineEigenUp_pos a c σ lam hσ hlam hu).ne'
  dsimp [η] at hηu
  linarith

/-- For $c > 0$, any $C^2(0, \infty)$ solution $\psi$ of $\mathcal{L}^0\psi - \lambda\psi = 0$
not proportional to $\psi_\uparrow$ grows like $u^{\beta} e^{2c/(\sigma^2 u)}$ as $u \to 0^+$. -/
theorem tendsto_nonproportional_zero_of_pos (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam)
    (hc : 0 < c) {ψ : ℝ → ℝ} (hψ_cd : ContDiffOn ℝ 2 ψ (Ioi 0))
    (hψ_ode : ∀ u ∈ Ioi (0 : ℝ), affineDiffOp a c σ ψ u - lam * ψ u = 0)
    (hnonprop : ¬ ∃ α : ℝ, ∀ u ∈ Ioi (0 : ℝ), ψ u = α * affineEigenUp a c σ lam u) :
    ∃ C : ℝ, C ≠ 0 ∧ Tendsto (fun u : ℝ ↦
      ψ u / (u ^ affineBoundaryExp a σ * Real.exp (2 * c / (σ ^ 2 * u)))) (𝓝[>] 0) (𝓝 C) := by
  obtain ⟨α, β, hlin⟩ := exists_eq_add_smul_of_ode a c σ lam hσ hlam hψ_cd hψ_ode
  have hβ : β ≠ 0 := by
    intro h0; subst h0; apply hnonprop
    refine ⟨α, fun u hu ↦ ?_⟩; simpa using hlin u hu
  let C_up : ℝ := affineUpConst a c σ lam
  have hC_up_pos : 0 < C_up := (affineConsts_pos a c σ lam hσ hlam).1 hc.ne'
  have hκ_eq : affineDriftScale c σ = 2 * c / σ ^ 2 := by
    rw [affineDriftScale_def, abs_of_pos hc]
  have hlim_dn : Tendsto (fun u : ℝ ↦
      affineEigenDown a c σ lam u /
        (u ^ affineBoundaryExp a σ * Real.exp (2 * c / (σ ^ 2 * u))))
      (𝓝[>] 0) (𝓝 C_up) := by
    have h0 := (tendsto_affineEigenDown_zero_of_pos a c σ lam hσ hlam hc).const_mul C_up
    rw [mul_one] at h0
    refine h0.congr' (eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ ?_)
    have hku : affineDriftScale c σ / u = 2 * c / (σ ^ 2 * u) := by
      rw [hκ_eq, div_div]
    have hne : u ^ affineBoundaryExp a σ * Real.exp (2 * c / (σ ^ 2 * u)) ≠ 0 :=
      mul_ne_zero (rpow_pos_of_pos hu _).ne' (exp_pos _).ne'
    dsimp only [C_up] at hC_up_pos hne ⊢
    rw [hku]
    field_simp [hC_up_pos.ne', hne]
  have hlim_up : Tendsto (fun u : ℝ ↦
      affineEigenUp a c σ lam u /
        (u ^ affineBoundaryExp a σ * Real.exp (2 * c / (σ ^ 2 * u))))
      (𝓝[>] 0) (𝓝 0) := by
    have hκ_pos : 0 < 2 * c / σ ^ 2 := by positivity
    have hinv_zero : Tendsto (fun u : ℝ ↦
        (u ^ affineBoundaryExp a σ * Real.exp (2 * c / (σ ^ 2 * u)))⁻¹) (𝓝[>] 0) (𝓝 0) := by
      have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
        (affineBoundaryExp a σ) (2 * c / σ ^ 2) hκ_pos).comp tendsto_inv_nhdsGT_zero
      refine h0.congr' (eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ ?_)
      dsimp only [Function.comp_def]
      rw [inv_rpow hu.le, mul_inv, ← Real.exp_neg]
      congr 2; ring
    have hmul := (tendsto_affineEigenUp_zero_of_pos a c σ lam hσ hlam hc).mul hinv_zero
    rw [mul_zero] at hmul
    exact hmul.congr fun u ↦ (div_eq_mul_inv _ _).symm
  refine ⟨β * C_up, mul_ne_zero hβ hC_up_pos.ne', ?_⟩
  have htot := (hlim_up.const_mul α).add (hlim_dn.const_mul β)
  rw [mul_zero, zero_add] at htot
  refine htot.congr' (eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ ?_)
  dsimp only
  rw [hlin u hu]
  ring

end WronskianAndUniqueness

end ProbabilityTheory
end
end
