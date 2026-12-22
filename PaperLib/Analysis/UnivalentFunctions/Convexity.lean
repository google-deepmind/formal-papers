module

public import PaperLib.Analysis.Complex.PositiveRealPart
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Calculus.Deriv.InjOn
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Study's Convexity Criterion and the Logarithmic Difference Quotient

Establishes Study's analytic convexity criterion for univalent holomorphic maps on
`Metric.ball (0 : ℂ) 1` and develops `Complex.negLogOneSubDivZ z = -log (1 - z) / z` (extended by
`1` at `0`), including `₂F₁(1, 1; 2; z)`, its Euler integral, sharp half-plane and closed-disc
bounds, univalence, and image convexity.

## Main declarations

- Study's criterion: `Complex.convex_image_ball_of_re_one_add_mul_deriv_div_pos`,
  `Complex.not_convex_image_ball_one_add_sq`
- Logarithmic quotients & `₂F₁`: `Complex.negLogOneSubDivZ`, `Complex.logOneSubDivZ`,
  `Complex.hasSum_negLogOneSubDivZ`,
  `Complex.ordinaryHypergeometric_one_one_two_eq_negLogOneSubDivZ`
- Integral & disc bounds: `Complex.negLogOneSubDivZ_eq_integral_of_one_sub_re_pos`,
  `Complex.sInf_re_inv_one_sub_ball`, `Complex.sInf_re_negLogOneSubDivZ_ball`,
  `Complex.isNormalizedCaratheodory_negLogOneSubDivZ`
- Univalence & convexity: `Complex.injOn_negLogOneSubDivZ_ball`,
  `Complex.convex_image_negLogOneSubDivZ_ball`

## References

* Fiana Jacobzon, *On one filtration of holomorphic functions*, arXiv:2512.21405 (2025) (source
  licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Interval

namespace Complex

/-! ### Study's analytic convexity criterion -/

private lemma deriv_deriv_invFunOn {f : ℂ → ℂ} {U : Set ℂ} (hf : DifferentiableOn ℂ f U)
    (hU : IsOpen U) (hinj : InjOn f U) {z : ℂ} (hz : z ∈ U) :
    deriv (deriv (Function.invFunOn f U)) (f z) = -deriv (deriv f) z / deriv f z ^ 3 := by
  have hΩ := TauCeti.isOpen_image_of_differentiableOn_of_injOn hU hf hinj
  have hdg := ((DifferentiableOn.invFunOn hf hU hinj).deriv hΩ).differentiableAt
    (hΩ.mem_nhds (mem_image_of_mem f hz))
  have hd0 := TauCeti.deriv_ne_zero_of_injOn hf hU hinj hz
  have h1 := hdg.hasDerivAt.comp z (hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hev : (fun w ↦ (deriv f w)⁻¹) =ᶠ[𝓝 z] fun w ↦ deriv (Function.invFunOn f U) (f w) :=
    Filter.eventually_of_mem (hU.mem_nhds hz) fun _ hw ↦
      (TauCeti.hasDerivAt_invFunOn hf hU hinj hw).deriv.symm
  have heq := (h1.congr_of_eventuallyEq hev).unique
    (((hf.deriv hU).differentiableAt (hU.mem_nhds hz)).hasDerivAt.fun_inv hd0)
  rw [← mul_div_cancel_right₀ (deriv (deriv (Function.invFunOn f U)) (f z)) hd0, heq, div_div,
    ← pow_succ]

private lemma not_isMaxOn_of_hasDerivAt_second_pos {ψ ψ' : ℝ → ℝ} {a b t₀ c : ℝ}
    (ht₀ : t₀ ∈ Ioo a b) (hmax : IsMaxOn ψ (Icc a b) t₀)
    (hψ : ∀ t ∈ Icc a b, HasDerivAt ψ (ψ' t) t) (hψ'0 : ψ' t₀ = 0)
    (hψ'' : HasDerivAt ψ' c t₀) (hc : 0 < c) : False := by
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.eventually_nhds_iff.mp <| eventually_nhdsWithin_iff.mp <|
    (hasDerivAt_iff_tendsto_slope.mp hψ'').eventually (Ioi_mem_nhds hc)
  set t₁ : ℝ := min ((t₀ + b) / 2) (t₀ + δ / 2)
  have ht₀_lt : t₀ < t₁ := lt_min (by linarith [ht₀.2]) (by linarith)
  have ht₁_lt : t₁ < b := (min_le_left _ _).trans_lt (by linarith [ht₀.2])
  have hsub : Icc t₀ t₁ ⊆ Icc a b := fun _ hs ↦ ⟨ht₀.1.le.trans hs.1, hs.2.trans ht₁_lt.le⟩
  obtain ⟨s, hs, hms⟩ := exists_hasDerivAt_eq_slope ψ ψ' ht₀_lt
    (fun s hs ↦ (hψ s (hsub hs)).continuousAt.continuousWithinAt)
    (fun s hs ↦ hψ s (hsub (Ioo_subset_Icc_self hs)))
  have hsl := hδ_spec (by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
    linarith [min_le_right ((t₀ + b) / 2) (t₀ + δ / 2), hs.2]) hs.1.ne'
  rw [slope_def_field, hψ'0, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hs.1)] at hsl
  linarith [div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hmax ⟨ht₀.1.le.trans ht₀_lt.le, ht₁_lt.le⟩)) (sub_nonneg.mpr ht₀_lt.le)]

private lemma hasDerivAt_normSq_comp_real {u u' : ℝ → ℂ} {t : ℝ} (hu : HasDerivAt u (u' t) t) :
    HasDerivAt (fun s : ℝ ↦ normSq (u s)) (2 * (starRingEnd ℂ (u t) * u' t).re) t := by
  have hre := reCLM.hasFDerivAt.comp_hasDerivAt t hu
  have him := imCLM.hasFDerivAt.comp_hasDerivAt t hu
  refine (((hre.fun_mul hre).fun_add (him.fun_mul him)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [normSq_apply, reCLM_apply, imCLM_apply])).congr_deriv ?_
  simp only [Function.comp_apply, reCLM_apply, imCLM_apply, mul_re, conj_re, conj_im, neg_mul,
    sub_neg_eq_add]; ring

private lemma hasDerivAt_two_mul_re_conj_mul {u u' u'' : ℝ → ℂ} {t : ℝ}
    (hu : HasDerivAt u (u' t) t) (hu' : HasDerivAt u' (u'' t) t) :
    HasDerivAt (fun s : ℝ ↦ 2 * (starRingEnd ℂ (u s) * u' s).re)
      (2 * (normSq (u' t) + (starRingEnd ℂ (u t) * u'' t).re)) t := by
  have hre := reCLM.hasFDerivAt.comp_hasDerivAt t hu
  have him := imCLM.hasFDerivAt.comp_hasDerivAt t hu
  have hre' := reCLM.hasFDerivAt.comp_hasDerivAt t hu'
  have him' := imCLM.hasFDerivAt.comp_hasDerivAt t hu'
  refine ((((hre.fun_mul hre').fun_add (him.fun_mul him')).const_mul 2).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by
      simp only [Function.comp_apply, reCLM_apply, imCLM_apply, mul_re, conj_re, conj_im, neg_mul,
        sub_neg_eq_add])).congr_deriv ?_
  simp only [Function.comp_apply, reCLM_apply, imCLM_apply, normSq_apply, mul_re, conj_re, conj_im,
    neg_mul, sub_neg_eq_add]; ring

private lemma normSq_invFunOn_le_max_endpoints {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hinj : InjOn f (ball 0 1))
    (hconv : ∀ z ∈ ball (0 : ℂ) 1, 0 < (1 + z * deriv (deriv f) z / deriv f z).re)
    {w₁ w₂ : ℂ} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • w₁ + t • w₂ ∈ f '' ball 0 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    normSq (Function.invFunOn f (ball 0 1) ((1 - t) • w₁ + t • w₂)) ≤
      max (normSq (Function.invFunOn f (ball 0 1) w₁))
        (normSq (Function.invFunOn f (ball 0 1) w₂)) := by
  set g : ℂ → ℂ := Function.invFunOn f (ball 0 1); set d : ℂ := w₂ - w₁
  set γ : ℝ → ℂ := fun s ↦ w₁ + (s : ℂ) * d
  have hγ_eq : ∀ s : ℝ, γ s = (1 - s) • w₁ + s • w₂ := fun s ↦ by
    simp only [γ, d, Complex.real_smul]; push_cast; ring
  have hγ_mem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ f '' ball 0 1 := fun s hs ↦ hγ_eq s ▸ hseg s hs
  by_cases hd0 : d = 0
  · rw [sub_eq_zero.mp hd0, ← add_smul, sub_add_cancel, one_smul, max_self]
  have hU := TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hf hinj
  have hg : DifferentiableOn ℂ g (f '' ball 0 1) := DifferentiableOn.invFunOn hf isOpen_ball hinj
  set u : ℝ → ℂ := fun s ↦ g (γ s); set u' : ℝ → ℂ := fun s ↦ d * deriv g (γ s)
  set u'' : ℝ → ℂ := fun s ↦ d * (d * deriv (deriv g) (γ s)); set ψ : ℝ → ℝ := fun s ↦ normSq (u s)
  have hγ_d : ∀ s : ℝ, HasDerivAt γ d s := fun s ↦ by
    simpa [γ] using ((hasDerivAt_id s).ofReal_comp.mul_const d).const_add w₁
  have hu_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt u (u' s) s := fun s hs ↦
    ((hg.differentiableAt (hU.mem_nhds (hγ_mem s hs))).hasDerivAt.scomp s (hγ_d s)).congr_deriv
      (by simp [u', smul_eq_mul])
  have hu'_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt u' (u'' s) s := fun s hs ↦
    ((((hg.deriv hU).differentiableAt (hU.mem_nhds (hγ_mem s hs))).hasDerivAt.scomp s
      (hγ_d s)).const_mul d).congr_deriv (by simp [u'', smul_eq_mul])
  have hψ_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (2 * (starRingEnd ℂ (u s) * u' s).re) s :=
    fun s hs ↦ hasDerivAt_normSq_comp_real (hu_d s hs)
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (fun s hs ↦ (hψ_d s hs).continuousAt.continuousWithinAt)
  rw [← hγ_eq t]; refine (ht₀_max ht).trans ?_
  by_cases ht₀_0 : t₀ = 0
  · subst ht₀_0; simp only [ψ, u, γ, ofReal_zero, zero_mul, add_zero]; exact le_max_left _ _
  by_cases ht₀_1 : t₀ = 1
  · subst ht₀_1; rw [(show ψ 1 = normSq (g w₂) by simp [ψ, u, γ, d])]; exact le_max_right _ _
  have ht₀_oo : t₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne ht₀_mem.1 (Ne.symm ht₀_0), lt_of_le_of_ne ht₀_mem.2 ht₀_1⟩
  by_cases huz : u t₀ = 0
  · simp only [ψ, huz, map_zero]; exact (normSq_nonneg _).trans (le_max_left _ _)
  have hψ'0 :=
    (ht₀_max.isLocalMax (Icc_mem_nhds ht₀_oo.1 ht₀_oo.2)).hasDerivAt_eq_zero (hψ_d t₀ ht₀_mem)
  set z : ℂ := u t₀; have hγ_eq_fz : f z = γ t₀ := Function.invFunOn_eq (hγ_mem t₀ ht₀_mem)
  obtain ⟨z', hz'B, hfz'⟩ := hγ_mem t₀ ht₀_mem
  have hzB : z ∈ ball (0 : ℂ) 1 :=
    (by simpa [z, u, g, hfz'] using hinj.leftInvOn_invFunOn hz'B : z = z') ▸ hz'B
  have hdfz := TauCeti.deriv_ne_zero_of_injOn hf isOpen_ball hinj hzB
  have hdg : deriv g (γ t₀) = (deriv f z)⁻¹ :=
    hγ_eq_fz ▸ (TauCeti.hasDerivAt_invFunOn hf isOpen_ball hinj hzB).deriv
  have hu''_eq : u'' t₀ = -(deriv (deriv f) z / deriv f z) * u' t₀ ^ 2 := by
    have hddg : deriv (deriv g) (γ t₀) = -deriv (deriv f) z / deriv f z ^ 3 :=
      hγ_eq_fz ▸ deriv_deriv_invFunOn hf isOpen_ball hinj hzB
    simp only [u'', u', hdg, hddg]; field_simp [hdfz]
  set c : ℝ := (starRingEnd ℂ z * u' t₀).im / normSq z
  have hu'_eq : u' t₀ = (c : ℂ) * I * z := by
    have hprod : starRingEnd ℂ z * u' t₀ = ((starRingEnd ℂ z * u' t₀).im : ℂ) * I := by
      have := re_add_im (starRingEnd ℂ z * u' t₀)
      rw [show (starRingEnd ℂ z * u' t₀).re = 0 by linarith [hψ'0], ofReal_zero, zero_add] at this
      exact this.symm
    have hnsq_ne : (normSq z : ℂ) ≠ 0 := ofReal_ne_zero.mpr (normSq_pos.mpr huz).ne'
    calc u' t₀ = z * (starRingEnd ℂ z * u' t₀) / (normSq z : ℂ) := by
            rw [← mul_assoc, mul_conj, mul_div_cancel_left₀ _ hnsq_ne]
      _ = (c : ℂ) * I * z := by rw [hprod]; simp only [c, ofReal_div]; field_simp [hnsq_ne]
  have hc_ne : c ≠ 0 := fun hc0 ↦
    (by simp only [u', hdg]; exact mul_ne_zero hd0 (inv_ne_zero hdfz) : u' t₀ ≠ 0)
      (by rw [hu'_eq, hc0]; simp)
  have h2nd_eq : 2 * (normSq (u' t₀) + (starRingEnd ℂ z * u'' t₀).re) =
      2 * c ^ 2 * normSq z * (1 + z * deriv (deriv f) z / deriv f z).re := by
    have hnsq_u' : normSq (u' t₀) = c ^ 2 * normSq z := by
      rw [hu'_eq, map_mul, map_mul, normSq_ofReal, normSq_I, mul_one]; ring
    have hterm : starRingEnd ℂ z * u'' t₀ =
        ((c ^ 2 * normSq z : ℝ) : ℂ) * (z * deriv (deriv f) z / deriv f z) := by
      rw [hu''_eq, hu'_eq, show ((c : ℂ) * I * z) ^ 2 = -((c : ℂ) ^ 2) * z ^ 2 by
        linear_combination (c : ℂ) ^ 2 * z ^ 2 * I_sq, ofReal_mul, ofReal_pow]
      have hcz : starRingEnd ℂ z * z = (normSq z : ℂ) := by rw [mul_comm, mul_conj]
      linear_combination (c : ℂ) ^ 2 * (z * deriv (deriv f) z / deriv f z) * hcz
    rw [hnsq_u', hterm, re_ofReal_mul, add_re, one_re]; ring
  exact (not_isMaxOn_of_hasDerivAt_second_pos ht₀_oo ht₀_max hψ_d hψ'0
    (hasDerivAt_two_mul_re_conj_mul (hu_d t₀ ht₀_mem) (hu'_d t₀ ht₀_mem)) (by
      rw [h2nd_eq]; have := sq_pos_of_ne_zero hc_ne; have := normSq_pos.mpr huz
      have := hconv z hzB; positivity)).elim

/-- **Study's analytic convexity criterion.** If `f : ℂ → ℂ` is holomorphic and injective on
`Metric.ball 0 1` with `0 < (1 + z * f''(z) / f'(z)).re`, then `f '' Metric.ball 0 1` is convex. -/
theorem convex_image_ball_of_re_one_add_mul_deriv_div_pos {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hinj : InjOn f (ball 0 1))
    (hconv : ∀ z ∈ ball (0 : ℂ) 1, 0 < (1 + z * deriv (deriv f) z / deriv f z).re) :
    Convex ℝ (f '' ball 0 1) := by
  have hU := TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hf hinj
  rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ a b ha hb hab
  obtain rfl : a = 1 - b := by linarith
  set r : ℝ := max ‖z₁‖ ‖z₂‖
  have hr_lt : r < 1 := max_lt (mem_ball_zero_iff.mp hz₁) (mem_ball_zero_iff.mp hz₂)
  have hsmul : ∀ s : Icc (0 : ℝ) 1, ∀ z, ‖z‖ ≤ r → (s : ℝ) • z ∈ closedBall (0 : ℂ) r :=
    fun s z hzr ↦ by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg s.property.1]
      exact (mul_le_mul_of_nonneg_right s.property.2 (norm_nonneg z)).trans (by simpa using hzr)
  set Φ : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℂ :=
    fun p ↦ (1 - (p.2 : ℝ)) • f ((p.1 : ℝ) • z₁) + (p.2 : ℝ) • f ((p.1 : ℝ) • z₂)
  have hΦ_cont : Continuous Φ :=
    ((continuous_const.sub (continuous_subtypeVal.comp continuous_snd)).smul
      ((hf.continuousOn.comp_continuous (continuous_subtypeVal.smul continuous_const) fun s ↦
        closedBall_subset_ball hr_lt (hsmul s z₁ (le_max_left _ _))).comp continuous_fst)).add
      ((continuous_subtypeVal.comp continuous_snd).smul
        ((hf.continuousOn.comp_continuous (continuous_subtypeVal.smul continuous_const) fun s ↦
          closedBall_subset_ball hr_lt (hsmul s z₂ (le_max_right _ _))).comp continuous_fst))
  set S : Set (Icc (0 : ℝ) 1) := {s | ∀ t : Icc (0 : ℝ) 1, Φ (s, t) ∈ f '' ball 0 1}
  have h0_mem : (⟨0, left_mem_Icc.mpr zero_le_one⟩ : Icc (0 : ℝ) 1) ∈ S := fun t ↦
    (show Φ (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) = f 0 by
      simp only [Φ, zero_smul, ← add_smul, sub_add_cancel, one_smul]) ▸
      mem_image_of_mem f (mem_ball_self one_pos)
  have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun s hs ↦ by
    obtain ⟨V, W, hV_open, _, hsV, hW_univ, hVsub⟩ := generalized_tube_lemma isCompact_singleton
      isCompact_univ (hU.preimage hΦ_cont) (show {s} ×ˢ (univ : Set (Icc (0 : ℝ) 1)) ⊆
        Φ ⁻¹' (f '' ball 0 1) by
          rintro ⟨s', t'⟩ ⟨hs', _⟩; simp only [mem_singleton_iff] at hs'; subst hs'; exact hs t')
    exact mem_of_superset (hV_open.mem_nhds (hsV rfl)) fun _ hs' t' ↦
      hVsub ⟨hs', hW_univ (mem_univ t')⟩
  have hS_closed : IsClosed S := isSeqClosed_iff_isClosed.mp fun seq s₀ hseq hlim t ↦ by
    set zn : ℕ → ℂ := fun n ↦ Function.invFunOn f (ball 0 1) (Φ (seq n, t))
    have hzn_mem : ∀ n, zn n ∈ closedBall (0 : ℂ) r := fun n ↦ by
      have hbound := normSq_invFunOn_le_max_endpoints hf hinj hconv
        (w₁ := f ((seq n : ℝ) • z₁)) (w₂ := f ((seq n : ℝ) • z₂))
        (fun u hu ↦ hseq n ⟨u, hu⟩) t.property
      rw [hinj.leftInvOn_invFunOn (closedBall_subset_ball hr_lt (hsmul _ z₁ (le_max_left _ _))),
        hinj.leftInvOn_invFunOn (closedBall_subset_ball hr_lt (hsmul _ z₂ (le_max_right _ _)))]
        at hbound
      have hr0 : 0 ≤ r := (norm_nonneg z₁).trans (le_max_left _ _)
      have hsq_le : ∀ w ∈ closedBall (0 : ℂ) r, normSq w ≤ r ^ 2 := fun w hw ↦ by
        rw [normSq_eq_norm_sq]; nlinarith [mem_closedBall_zero_iff.mp hw, norm_nonneg w]
      have hsq : ‖zn n‖ ^ 2 ≤ r ^ 2 := normSq_eq_norm_sq _ ▸ hbound.trans (max_le
        (hsq_le _ (hsmul _ z₁ (le_max_left _ _))) (hsq_le _ (hsmul _ z₂ (le_max_right _ _))))
      rw [mem_closedBall_zero_iff]; nlinarith [norm_nonneg (zn n)]
    obtain ⟨zstar, hzstar_mem, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : ℂ) r).tendsto_subseq hzn_mem
    have hzstar_B := closedBall_subset_ball hr_lt hzstar_mem
    have heq := tendsto_nhds_unique ((hΦ_cont.tendsto (s₀, t)).comp
        ((hlim.comp hφ_mono.tendsto_atTop).prodMk_nhds tendsto_const_nhds))
      ((((hf.differentiableAt (isOpen_ball.mem_nhds hzstar_B)).continuousAt.tendsto).comp
        hφ_lim).congr fun k ↦ Function.invFunOn_eq (hseq (φ k) t))
    exact heq ▸ mem_image_of_mem f hzstar_B
  have hconn := Subtype.connectedSpace (isConnected_Icc (a := (0 : ℝ)) (b := 1) zero_le_one)
  have hS_univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, h0_mem⟩
  simpa [Φ] using (show (⟨1, right_mem_Icc.mpr zero_le_one⟩ : Icc (0 : ℝ) 1) ∈ S from
    hS_univ ▸ mem_univ _) ⟨b, ⟨hb, by linarith⟩⟩

/-- **Sharpness counterexample to Study's criterion:** `z ↦ (1 + z) ^ 2` is holomorphic and
injective on `Metric.ball (0 : ℂ) 1`, yet its image is not convex over `ℝ`. -/
theorem not_convex_image_ball_one_add_sq :
    DifferentiableOn ℂ (fun z : ℂ ↦ (1 + z) ^ 2) (ball 0 1) ∧
      InjOn (fun z : ℂ ↦ (1 + z) ^ 2) (ball 0 1) ∧
      ¬ Convex ℝ ((fun z : ℂ ↦ (1 + z) ^ 2) '' ball 0 1) := by
  refine ⟨((differentiableOn_const 1).add differentiableOn_id).pow 2, ?_, ?_⟩
  · intro z₁ hz₁ z₂ hz₂ heq
    rcases mul_eq_zero.mp (show (z₁ - z₂) * (z₁ + z₂ + 2) = 0 by linear_combination heq) with h | h
    · exact sub_eq_zero.mp h
    · have hlt : ‖z₁ + z₂‖ < 2 := (norm_add_le z₁ z₂).trans_lt
        (by linarith [mem_ball_zero_iff.mp hz₁, mem_ball_zero_iff.mp hz₂])
      rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_ofNat] at hlt; exact absurd hlt (lt_irrefl 2)
  · intro hconv
    set z₁ : ℂ := (-3 / 5 : ℝ) + (3 / 5 : ℝ) * I; set z₂ : ℂ := (-3 / 5 : ℝ) - (3 / 5 : ℝ) * I
    have hball : ∀ w : ℂ, normSq w < 1 → w ∈ ball (0 : ℂ) 1 := fun w hw ↦ by
      rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, ← normSq_eq_norm_sq]
      simpa using hw
    obtain ⟨z, hz, hfz⟩ := hconv
      (mem_image_of_mem _ (hball z₁ (by simp [z₁, normSq_apply]; norm_num)))
      (mem_image_of_mem _ (hball z₂ (by simp [z₂, normSq_apply]; norm_num)))
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    rw [show (1 / 2 : ℝ) • (1 + z₁) ^ 2 + (1 / 2 : ℝ) • (1 + z₂) ^ 2 = ((-1 / 5 : ℝ) : ℂ) by
      apply Complex.ext <;> simp [z₁, z₂, sq, Complex.real_smul] <;> norm_num] at hfz
    have hre := congrArg re hfz; have him := congrArg im hfz
    simp only [sq, mul_re, mul_im, add_re, add_im, one_re, one_im, zero_add, ofReal_re,
      ofReal_im] at hre him
    have ha0 : 1 + z.re = 0 := (mul_eq_zero.mp (show (1 + z.re) * z.im = 0 by linarith)).elim id
      fun h2 ↦ by rw [h2] at hre; nlinarith [sq_nonneg (1 + z.re)]
    have hnorm := abs_re_le_norm z; rw [show z.re = -1 by linarith] at hnorm; norm_num at hnorm
    linarith [mem_ball_zero_iff.mp hz]

/-! ### Logarithmic difference quotients and Gauss hypergeometric bridge -/

/-- Normalized logarithmic difference quotient `-Complex.log (1 - z) / z`, extended by `1`. -/
noncomputable def negLogOneSubDivZ (z : ℂ) : ℂ := dslope (fun w ↦ -Complex.log (1 - w)) 0 z

/-- Signed logarithmic difference quotient `Complex.log (1 - z) / z`, extended by `-1`. -/
noncomputable def logOneSubDivZ (z : ℂ) : ℂ := dslope (fun w ↦ Complex.log (1 - w)) 0 z

/-- Definitional formula for `Complex.negLogOneSubDivZ`. -/
theorem negLogOneSubDivZ_def :
    negLogOneSubDivZ = dslope (fun w ↦ -Complex.log (1 - w)) 0 := by funext z; rw [negLogOneSubDivZ]

/-- Definitional formula for `Complex.logOneSubDivZ`. -/
theorem logOneSubDivZ_def :
    logOneSubDivZ = dslope (fun w ↦ Complex.log (1 - w)) 0 := by funext z; rw [logOneSubDivZ]

private lemma one_sub_re_pos_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < (1 - z).re :=
  TauCeti.re_pos_of_norm_sub_one_lt_one (by simpa using mem_ball_zero_iff.mp hz)

/-- For every `z ∈ Metric.ball (0 : ℂ) 1`, the point `1 - z` lies in `Complex.slitPlane`. -/
theorem one_sub_mem_slitPlane_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 - z ∈ slitPlane :=
  one_sub_mem_slitPlane_of_norm_lt_one (mem_ball_zero_iff.mp hz)

/-- Derivative of `w ↦ Complex.log (1 - w)` at any point with `1 - z ∈ Complex.slitPlane`. -/
theorem hasDerivAt_log_one_sub {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    HasDerivAt (fun w ↦ Complex.log (1 - w)) (-(1 - z)⁻¹) z :=
  ((Complex.hasDerivAt_log hz).comp z ((hasDerivAt_id z).const_sub (1 : ℂ))).congr_deriv (by ring)

/-- Derivative of `w ↦ -Complex.log (1 - w)` at any point with `1 - z ∈ Complex.slitPlane`. -/
theorem hasDerivAt_neg_log_one_sub {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    HasDerivAt (fun w ↦ -Complex.log (1 - w)) (1 - z)⁻¹ z :=
  ((hasDerivAt_log_one_sub hz).fun_neg).congr_deriv (neg_neg _)

/-- At `0`, `negLogOneSubDivZ` takes the value `1`. -/
@[simp, grind =]
theorem negLogOneSubDivZ_zero : negLogOneSubDivZ 0 = 1 := by
  rw [negLogOneSubDivZ_def, dslope_same]
  simpa using (hasDerivAt_neg_log_one_sub (z := 0) (by simp)).deriv

/-- At `0`, `logOneSubDivZ` takes the value `-1`. -/
@[simp, grind =]
theorem logOneSubDivZ_zero : logOneSubDivZ 0 = -1 := by
  rw [logOneSubDivZ_def, dslope_same]
  simpa using (hasDerivAt_log_one_sub (z := 0) (by simp)).deriv

/-- Pointwise formula `negLogOneSubDivZ z = -Complex.log (1 - z) / z` for `z ≠ 0`. -/
theorem negLogOneSubDivZ_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    negLogOneSubDivZ z = -Complex.log (1 - z) / z := by
  rw [negLogOneSubDivZ_def, dslope_of_ne _ hz, slope_def_field]; simp

/-- Pointwise formula `logOneSubDivZ z = Complex.log (1 - z) / z` for `z ≠ 0`. -/
theorem logOneSubDivZ_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    logOneSubDivZ z = Complex.log (1 - z) / z := by
  rw [logOneSubDivZ_def, dslope_of_ne _ hz, slope_def_field]; simp

/-- Sign relation `logOneSubDivZ z = -negLogOneSubDivZ z`. -/
theorem logOneSubDivZ_eq_neg (z : ℂ) : logOneSubDivZ z = -negLogOneSubDivZ z :=
  if hz : z = 0 then by simp [hz]
  else by rw [logOneSubDivZ_of_ne_zero hz, negLogOneSubDivZ_of_ne_zero hz, neg_div, neg_neg]

/-- Product identity `z * negLogOneSubDivZ z = -Complex.log (1 - z)` valid for all `z : ℂ`. -/
theorem mul_negLogOneSubDivZ (z : ℂ) : z * negLogOneSubDivZ z = -Complex.log (1 - z) :=
  if hz : z = 0 then by simp [hz]
  else by rw [negLogOneSubDivZ_of_ne_zero hz, mul_div_cancel₀ _ hz]

/-- Conjugate symmetry of `negLogOneSubDivZ` on `{z : ℂ | 1 - z ∈ Complex.slitPlane}`. -/
theorem negLogOneSubDivZ_conj {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    negLogOneSubDivZ (starRingEnd ℂ z) = starRingEnd ℂ (negLogOneSubDivZ z) :=
  if h0 : z = 0 then by simp [h0]
  else by
    have harg : (1 - z).arg ≠ Real.pi := fun hpi ↦
      (mem_slitPlane_iff.mp hz).elim (fun hre ↦ by linarith [(Complex.arg_eq_pi_iff.mp hpi).1])
        fun him ↦ him (Complex.arg_eq_pi_iff.mp hpi).2
    rw [negLogOneSubDivZ_of_ne_zero (by simpa using h0), negLogOneSubDivZ_of_ne_zero h0, map_div₀,
      map_neg, show 1 - starRingEnd ℂ z = starRingEnd ℂ (1 - z) by simp, Complex.log_conj _ harg]

/-- `negLogOneSubDivZ` is complex differentiable on `{z : ℂ | 1 - z ∈ Complex.slitPlane}`. -/
theorem differentiableOn_negLogOneSubDivZ :
    DifferentiableOn ℂ negLogOneSubDivZ {z : ℂ | 1 - z ∈ slitPlane} := by
  rw [negLogOneSubDivZ_def,
    differentiableOn_dslope (isOpen_setOf_one_sub_mem_slitPlane.mem_nhds (by simp))]
  exact fun _ hz ↦ (hasDerivAt_neg_log_one_sub hz).differentiableAt.differentiableWithinAt

/-- `negLogOneSubDivZ` is complex differentiable at every point with `1 - z ∈ Complex.slitPlane`. -/
theorem differentiableAt_negLogOneSubDivZ {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    DifferentiableAt ℂ negLogOneSubDivZ z :=
  differentiableOn_negLogOneSubDivZ.differentiableAt
    (isOpen_setOf_one_sub_mem_slitPlane.mem_nhds hz)

/-- `negLogOneSubDivZ` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_negLogOneSubDivZ_ball : DifferentiableOn ℂ negLogOneSubDivZ (ball 0 1) :=
  differentiableOn_negLogOneSubDivZ.mono fun _ hz ↦ one_sub_mem_slitPlane_of_mem_ball hz

/-- `negLogOneSubDivZ` is continuous at every point with `1 - z ∈ Complex.slitPlane`. -/
theorem continuousAt_negLogOneSubDivZ {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    ContinuousAt negLogOneSubDivZ z := (differentiableAt_negLogOneSubDivZ hz).continuousAt

/-- Explicit derivative of `negLogOneSubDivZ` at `-1`: it equals `Real.log 2 - 1 / 2`. -/
theorem hasDerivAt_negLogOneSubDivZ_neg_one :
    HasDerivAt negLogOneSubDivZ ((Real.log 2 : ℂ) - 1 / 2) (-1) := by
  have hdiv := (hasDerivAt_neg_log_one_sub (by rw [sub_neg_eq_add]; norm_num)).fun_div
    (hasDerivAt_id (-1 : ℂ)) (by norm_num)
  refine (hdiv.congr_of_eventuallyEq (Filter.eventually_of_mem
    (isOpen_ne.mem_nhds (by norm_num : (-1 : ℂ) ≠ 0))
    fun _ hw ↦ negLogOneSubDivZ_of_ne_zero hw)).congr_deriv ?_
  rw [sub_neg_eq_add, show (1 : ℂ) + 1 = ((2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]; simp only [id_eq]; norm_num; ring

/-- Convergent Taylor series `∑_{n ≥ 0} z ^ n / (n + 1) = negLogOneSubDivZ z` on `ball 0 1`. -/
theorem hasSum_negLogOneSubDivZ {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ z ^ n / (n + 1 : ℂ)) (negLogOneSubDivZ z) :=
  if h0 : z = 0 then by
    subst h0; rw [negLogOneSubDivZ_zero]
    exact (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).congr_fun fun n ↦ by cases n <;> simp
  else by
    have hser := (Complex.hasSum_taylorSeries_neg_log' (mem_ball_zero_iff.mp hz)).div_const z
    rw [← negLogOneSubDivZ_of_ne_zero h0] at hser
    exact hser.congr_fun fun n ↦ by
      rw [pow_succ, div_div, mul_comm ((n : ℂ) + 1) z, ← div_div, mul_div_cancel_right₀ _ h0]

/-- **Gauss hypergeometric bridge:** `₂F₁ (1 : ℂ) 1 2 z = negLogOneSubDivZ z` on `ball 0 1`. -/
theorem ordinaryHypergeometric_one_one_two_eq_negLogOneSubDivZ {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : ₂F₁ (1 : ℂ) 1 2 z = negLogOneSubDivZ z := by
  have h1 := TauCeti.hasSum_ordinaryHypergeometric_self_one_self_add_one (a := (1 : ℂ))
    (fun k h ↦ by
      have := congrArg re h
      simp at this
      linarith [Nat.cast_nonneg (α := ℝ) k])
    (mem_ball_zero_iff.mp hz)
  rw [one_add_one_eq_two] at h1
  refine (h1.congr_fun fun n ↦ ?_).unique (hasSum_negLogOneSubDivZ hz)
  simp [smul_eq_mul, add_comm, div_eq_inv_mul]

/-! ### Half-plane bounds and Euler integral representation -/

/-- Pointwise lower bound `(1 + ‖z‖)⁻¹ ≤ ((1 - z)⁻¹).re` on `Metric.closedBall 0 1 \ {1}`. -/
theorem re_inv_one_sub_ge_inv_one_add_norm {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (h1 : z ≠ 1) :
    (1 + ‖z‖)⁻¹ ≤ ((1 - z)⁻¹).re := by
  have hnorm : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  rw [inv_re, inv_eq_one_div, div_le_div_iff₀ (by linarith [norm_nonneg z])
    (normSq_pos.mpr (sub_ne_zero.mpr h1.symm)), one_mul]
  have hnsq_z : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by rw [← normSq_apply, normSq_eq_norm_sq]
  have hnsq_1z : normSq (1 - z) = 1 - 2 * z.re + ‖z‖ ^ 2 := by
    rw [normSq_apply, sub_re, sub_im, one_re, one_im, zero_sub]; linarith [hnsq_z]
  rw [hnsq_1z, sub_re, one_re]
  have hre_ge := neg_le_of_abs_le (abs_re_le_norm z)
  nlinarith [mul_nonneg (show 0 ≤ ‖z‖ + z.re by linarith) (show 0 ≤ 1 - ‖z‖ by linarith)]

/-- Half-plane bound `1 / 2 < ((1 - z)⁻¹).re` for every `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem one_half_lt_re_inv_one_sub {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 / 2 : ℝ) < ((1 - z)⁻¹).re := by
  have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hinv : (1 / 2 : ℝ) < (1 + ‖z‖)⁻¹ := by
    rw [one_div]; exact inv_strictAnti₀ (by linarith [norm_nonneg z]) (by linarith)
  exact hinv.trans_le
    (re_inv_one_sub_ge_inv_one_add_norm (ball_subset_closedBall hz) fun h ↦ by simp [h] at hlt)

private lemma sInf_image_ball_eq_of_continuousAt_neg_one {φ : ℂ → ℝ} {L : ℝ}
    (hge : ∀ z ∈ ball (0 : ℂ) 1, L ≤ φ z) (hcont : ContinuousAt φ (-1)) (hval : φ (-1) = L) :
    sInf (φ '' ball (0 : ℂ) 1) = L := by
  have hbdd : BddBelow (φ '' ball (0 : ℂ) 1) := ⟨L, by rintro _ ⟨z, hz, rfl⟩; exact hge z hz⟩
  refine le_antisymm ?_
    (le_csInf ⟨_, 0, mem_ball_self one_pos, rfl⟩ fun _ ⟨z, hz, hy⟩ ↦ hy ▸ hge z hz)
  have hmem : ∀ n : ℕ, ((-(1 - ((n : ℝ) + 2)⁻¹) : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := fun n ↦ by
    have hge1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle := inv_le_one_of_one_le₀ hge1; have hpos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
    rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith)]
    linarith
  have htend : Tendsto (fun n : ℕ ↦ ((-(1 - ((n : ℝ) + 2)⁻¹) : ℝ) : ℂ)) atTop (𝓝 (-1 : ℂ)) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hreal : Tendsto (fun n : ℕ ↦ -(1 - ((n : ℝ) + 2)⁻¹)) atTop (𝓝 (-1 : ℝ)) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).neg; rwa [sub_zero] at h
    have hc := (continuous_ofReal.tendsto (-1 : ℝ)).comp hreal; rwa [ofReal_neg, ofReal_one] at hc
  exact ge_of_tendsto (hval ▸ hcont.tendsto.comp htend)
    (Eventually.of_forall fun n ↦ csInf_le hbdd ⟨_, hmem n, rfl⟩)

/-- Exact infimum `sInf (((1 - z)⁻¹).re '' Metric.ball 0 1) = 1 / 2`. -/
theorem sInf_re_inv_one_sub_ball :
    sInf ((fun z : ℂ ↦ ((1 - z)⁻¹).re) '' ball (0 : ℂ) 1) = 1 / 2 :=
  sInf_image_ball_eq_of_continuousAt_neg_one (fun _ hz ↦ (one_half_lt_re_inv_one_sub hz).le)
    (Complex.continuous_re.continuousAt.comp
      ((continuousAt_const.sub continuousAt_id).inv₀ (by norm_num)))
    (by rw [sub_neg_eq_add, show (1 : ℂ) + 1 = ((2 : ℝ) : ℂ) by norm_num, ← ofReal_inv,
      ofReal_re]; norm_num)

private lemma one_sub_ofReal_mul_re_pos {z : ℂ} (hz : 0 < (1 - z).re) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 < (1 - (t : ℂ) * z).re := by
  simp only [sub_re, one_re, re_ofReal_mul] at hz ⊢
  exact ht.1.eq_or_lt.elim (fun h ↦ by rw [← h]; norm_num) fun ht0 ↦ by
    nlinarith [mul_pos ht0 hz, ht.2]

private lemma one_sub_ofReal_mul_ne_zero {z : ℂ} (hz : 0 < (1 - z).re) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : 1 - (t : ℂ) * z ≠ 0 := fun h0 ↦
  lt_irrefl 0 (by simpa [h0] using one_sub_ofReal_mul_re_pos hz ht)

private lemma continuousOn_inv_one_sub_mul {z : ℂ} (hz : 0 < (1 - z).re) :
    ContinuousOn (fun t : ℝ ↦ (1 - (t : ℂ) * z)⁻¹) (Icc 0 1) :=
  ContinuousOn.inv₀ (continuous_const.sub (continuous_ofReal.mul continuous_const)).continuousOn
    fun _ ht ↦ one_sub_ofReal_mul_ne_zero hz ht

private lemma intervalIntegrable_inv_one_add :
    IntervalIntegrable (fun t : ℝ ↦ (1 + t)⁻¹) volume 0 1 :=
  (ContinuousOn.inv₀ (continuous_const.add continuous_id).continuousOn
    fun t ht ↦ by change 1 + t ≠ 0; linarith [ht.1]).intervalIntegrable_of_Icc zero_le_one

private lemma integral_inv_one_add_zero_one : ∫ t in (0 : ℝ)..1, (1 + t)⁻¹ = Real.log 2 := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 + t)⁻¹ t :=
    fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).log (by simp only [id_eq]; linarith [ht.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_inv_one_add]
  norm_num

/-- **Euler integral representation:** for `0 < (1 - z).re`,
`negLogOneSubDivZ z = ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) * z)⁻¹`. -/
theorem negLogOneSubDivZ_eq_integral_of_one_sub_re_pos {z : ℂ} (hz : 0 < (1 - z).re) :
    negLogOneSubDivZ z = ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) * z)⁻¹ :=
  if h0 : z = 0 then by subst h0; simp
  else by
    set F : ℝ → ℂ := fun t ↦ -z⁻¹ * Complex.log (1 - (t : ℂ) * z)
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F (1 - (t : ℂ) * z)⁻¹ t := fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 - (s : ℂ) * z) (-z) t := by
        simpa using ((hasDerivAt_id t).ofReal_comp.mul_const z).const_sub (1 : ℂ)
      exact (((Complex.hasDerivAt_log (Or.inl (one_sub_ofReal_mul_re_pos hz ht))).scomp t
        hlin).const_mul (-z⁻¹)).congr_deriv (by simp only [smul_eq_mul]; field_simp [h0])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuousOn_inv_one_sub_mul hz).intervalIntegrable_of_Icc zero_le_one)]
    simp only [F, ofReal_one, one_mul, ofReal_zero, zero_mul, sub_zero, Complex.log_one, mul_zero,
      sub_zero, negLogOneSubDivZ_of_ne_zero h0]; ring

/-- Euler integral representation of `negLogOneSubDivZ` on `Metric.ball (0 : ℂ) 1`. -/
theorem negLogOneSubDivZ_eq_integral {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    negLogOneSubDivZ z = ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) * z)⁻¹ :=
  negLogOneSubDivZ_eq_integral_of_one_sub_re_pos (one_sub_re_pos_of_mem_ball hz)

/-- Real part of the Euler integral representation for `0 < (1 - z).re`. -/
theorem re_negLogOneSubDivZ_eq_integral_of_one_sub_re_pos {z : ℂ} (hz : 0 < (1 - z).re) :
    (negLogOneSubDivZ z).re = ∫ t in (0 : ℝ)..1, ((1 - (t : ℂ) * z)⁻¹).re := by
  rw [negLogOneSubDivZ_eq_integral_of_one_sub_re_pos hz]
  simpa [RCLike.re_eq_complex_re] using (intervalIntegral.intervalIntegral_re
    ((continuousOn_inv_one_sub_mul hz).intervalIntegrable_of_Icc (μ := volume) zero_le_one)).symm

/-- Imaginary part of the Euler integral representation for `0 < (1 - z).re`. -/
theorem im_negLogOneSubDivZ_eq_integral_of_one_sub_re_pos {z : ℂ} (hz : 0 < (1 - z).re) :
    (negLogOneSubDivZ z).im = ∫ t in (0 : ℝ)..1, ((1 - (t : ℂ) * z)⁻¹).im := by
  rw [negLogOneSubDivZ_eq_integral_of_one_sub_re_pos hz]
  simpa [RCLike.im_eq_complex_im] using (intervalIntegral.intervalIntegral_im
    ((continuousOn_inv_one_sub_mul hz).intervalIntegrable_of_Icc (μ := volume) zero_le_one)).symm

/-- Evaluation at `-1`: `negLogOneSubDivZ (-1) = Real.log 2`. -/
theorem negLogOneSubDivZ_neg_one : negLogOneSubDivZ (-1) = (Real.log 2 : ℂ) := by
  rw [negLogOneSubDivZ_of_ne_zero (by norm_num), sub_neg_eq_add,
    show (1 : ℂ) + 1 = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log zero_le_two]; ring

/-- Quantitative lower bound `Real.log 2 + (1 - ‖z‖) / 8 ≤ (negLogOneSubDivZ z).re` on
`Metric.ball (0 : ℂ) 1`. -/
theorem log_two_add_le_re_negLogOneSubDivZ {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Real.log 2 + (1 - ‖z‖) / 8 ≤ (negLogOneSubDivZ z).re := by
  have hnorm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz; have hre_pos := one_sub_re_pos_of_mem_ball hz
  have hint_lin : IntervalIntegrable (fun t : ℝ ↦ t * ((1 - ‖z‖) / 4)) volume 0 1 :=
    (continuous_id.mul continuous_const).continuousOn.intervalIntegrable_of_Icc zero_le_one
  rw [re_negLogOneSubDivZ_eq_integral_of_one_sub_re_pos hre_pos, ← integral_inv_one_add_zero_one,
    show (1 - ‖z‖) / 8 = ∫ t in (0 : ℝ)..1, t * ((1 - ‖z‖) / 4) by
      rw [intervalIntegral.integral_mul_const, integral_id]; ring,
    ← intervalIntegral.integral_add intervalIntegrable_inv_one_add hint_lin]
  refine intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_inv_one_add.add hint_lin)
    ((Complex.continuous_re.comp_continuousOn
      (continuousOn_inv_one_sub_mul hre_pos)).intervalIntegrable_of_Icc zero_le_one) fun t ht ↦ ?_
  have htz_norm : ‖(t : ℂ) * z‖ = t * ‖z‖ := by rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1]
  have htz_lt : ‖(t : ℂ) * z‖ < 1 := by rw [htz_norm]; nlinarith [ht.1, ht.2, norm_nonneg z]
  have hge := re_inv_one_sub_ge_inv_one_add_norm
    (mem_closedBall_zero_iff.mpr htz_lt.le) (fun h ↦ by simp [h] at htz_lt)
  rw [htz_norm] at hge; refine le_trans ?_ hge
  have h1t : 0 < 1 + t := by linarith [ht.1]
  have h1tr : 0 < 1 + t * ‖z‖ := by nlinarith [ht.1, norm_nonneg z]
  have hdiff : (1 + t * ‖z‖)⁻¹ - (1 + t)⁻¹ = t * (1 - ‖z‖) / ((1 + t * ‖z‖) * (1 + t)) := by
    rw [inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ h1tr.ne' h1t.ne']; congr 1; ring
  linarith [div_le_div_of_nonneg_left (by nlinarith [ht.1] : 0 ≤ t * (1 - ‖z‖)) (mul_pos h1tr h1t)
    (by nlinarith [ht.1, ht.2, norm_nonneg z] : (1 + t * ‖z‖) * (1 + t) ≤ 4)]

/-- Strict lower bound `Real.log 2 < (negLogOneSubDivZ z).re` for `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem log_two_lt_re_negLogOneSubDivZ {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Real.log 2 < (negLogOneSubDivZ z).re :=
  by linarith [log_two_add_le_re_negLogOneSubDivZ hz, mem_ball_zero_iff.mp hz]

/-- `negLogOneSubDivZ` belongs to the normalized Carathéodory class on `Metric.ball (0 : ℂ) 1`. -/
theorem isNormalizedCaratheodory_negLogOneSubDivZ : IsNormalizedCaratheodory negLogOneSubDivZ :=
  isNormalizedCaratheodory_iff.mpr ⟨isCaratheodoryOnDisc_iff.mpr
    ⟨differentiableOn_negLogOneSubDivZ_ball, fun _ hz ↦ by
      linarith [Real.log_pos one_lt_two, log_two_lt_re_negLogOneSubDivZ hz]⟩, negLogOneSubDivZ_zero⟩

/-- Exact infimum `sInf ((negLogOneSubDivZ ·).re '' Metric.ball 0 1) = Real.log 2`. -/
theorem sInf_re_negLogOneSubDivZ_ball :
    sInf ((fun z : ℂ ↦ (negLogOneSubDivZ z).re) '' ball (0 : ℂ) 1) = Real.log 2 :=
  sInf_image_ball_eq_of_continuousAt_neg_one (fun _ hz ↦ (log_two_lt_re_negLogOneSubDivZ hz).le)
    (Complex.continuous_re.continuousAt.comp
      (continuousAt_negLogOneSubDivZ (by rw [sub_neg_eq_add]; norm_num)))
    (by rw [negLogOneSubDivZ_neg_one, ofReal_re])

/-! ### Closed-disc boundary estimates -/

private lemma re_sq_add_im_sq_le_one {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    z.re ^ 2 + z.im ^ 2 ≤ 1 := by
  have := mem_closedBall_zero_iff.mp hz
  rw [← sq_le_sq₀ (norm_nonneg z) zero_le_one, one_pow, ← normSq_eq_norm_sq, normSq_apply] at this
  nlinarith

/-- Closed-disc imaginary-part estimate: for `z ∈ closedBall 0 1`, `z ≠ 1`, `0 ≤ z.im`,
`z.im / 8 ≤ (negLogOneSubDivZ z).im`. -/
theorem im_negLogOneSubDivZ_ge_of_mem_closedBall_of_ne_one {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (h1 : z ≠ 1) (him : 0 ≤ z.im) :
    z.im / 8 ≤ (negLogOneSubDivZ z).im := by
  have hre_pos := re_one_sub_pos (mem_closedBall_zero_iff.mp hz) h1
  rw [im_negLogOneSubDivZ_eq_integral_of_one_sub_re_pos hre_pos,
    show z.im / 8 = ∫ t in (0 : ℝ)..1, t * (z.im / 4) by
      rw [intervalIntegral.integral_mul_const, integral_id]; ring]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((continuous_id.mul continuous_const).continuousOn.intervalIntegrable_of_Icc zero_le_one)
    ((Complex.continuous_im.comp_continuousOn
      (continuousOn_inv_one_sub_mul hre_pos)).intervalIntegrable_of_Icc zero_le_one) fun t ht ↦ ?_
  rw [inv_im, sub_im, one_im, zero_sub, neg_neg, im_ofReal_mul, ← mul_div_assoc]
  have hden_le : normSq (1 - (t : ℂ) * z) ≤ 4 := by
    have h1_le : ‖(t : ℂ) * z‖ ≤ 1 := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1]
      nlinarith [ht.1, ht.2, mem_closedBall_zero_iff.mp hz, norm_nonneg z]
    have htri : ‖1 - (t : ℂ) * z‖ ≤ 2 :=
      (norm_sub_le (1 : ℂ) ((t : ℂ) * z)).trans (by rw [norm_one]; linarith)
    rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg (1 - (t : ℂ) * z)]
  exact div_le_div_of_nonneg_left (mul_nonneg ht.1 him)
    (normSq_pos.mpr (one_sub_ofReal_mul_ne_zero hre_pos ht)) hden_le

/-- Closed-disc real-part estimate: for `z ∈ closedBall 0 1`, `z ≠ 1`,
`Real.log 2 + (1 + z.re) / 48 ≤ (negLogOneSubDivZ z).re`. -/
theorem re_negLogOneSubDivZ_ge_of_mem_closedBall_of_ne_one {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (h1 : z ≠ 1) :
    Real.log 2 + (1 + z.re) / 48 ≤ (negLogOneSubDivZ z).re := by
  have hre_pos := re_one_sub_pos (mem_closedBall_zero_iff.mp hz) h1
  have hz_sq := re_sq_add_im_sq_le_one hz; have hre_ge : -1 ≤ z.re := by nlinarith
  have hre_lt : z.re < 1 := by rw [sub_re, one_re] at hre_pos; linarith
  have hint_b : IntervalIntegrable (fun t : ℝ ↦ (t - t ^ 2) * ((1 + z.re) / 8)) volume 0 1 :=
    (((continuous_id.sub (continuous_pow 2)).mul
      continuous_const).continuousOn).intervalIntegrable_of_Icc zero_le_one
  have hval_b : ∫ t in (0 : ℝ)..1, (t - t ^ 2) * ((1 + z.re) / 8) = (1 + z.re) / 48 := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub (continuous_id'.intervalIntegrable 0 1)
        ((continuous_pow 2).intervalIntegrable 0 1), integral_id, integral_pow]; ring
  rw [re_negLogOneSubDivZ_eq_integral_of_one_sub_re_pos hre_pos, ← integral_inv_one_add_zero_one,
    ← hval_b, ← intervalIntegral.integral_add intervalIntegrable_inv_one_add hint_b]
  refine intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_inv_one_add.add hint_b)
    ((Complex.continuous_re.comp_continuousOn
      (continuousOn_inv_one_sub_mul hre_pos)).intervalIntegrable_of_Icc zero_le_one) fun t ht ↦ ?_
  rw [inv_re, sub_re, one_re, re_ofReal_mul]
  have hden_pos := normSq_pos.mpr (one_sub_ofReal_mul_ne_zero hre_pos ht)
  have hden_le : normSq (1 - (t : ℂ) * z) ≤ 1 - 2 * t * z.re + t ^ 2 := by
    rw [normSq_apply, sub_re, sub_im, one_re, one_im, re_ofReal_mul, im_ofReal_mul]
    nlinarith [sq_nonneg t]
  have hq_pos : 0 < 1 - 2 * t * z.re + t ^ 2 := lt_of_lt_of_le hden_pos hden_le
  refine le_trans ?_ (div_le_div_of_nonneg_left (by nlinarith [ht.1, ht.2]) hden_pos hden_le)
  have h1t : 0 < 1 + t := by linarith [ht.1]
  have hdiff : (1 - t * z.re) / (1 - 2 * t * z.re + t ^ 2) - (1 + t)⁻¹ =
      t * (1 - t) * (1 + z.re) / ((1 - 2 * t * z.re + t ^ 2) * (1 + t)) := by
    rw [inv_eq_one_div, div_sub_div _ _ hq_pos.ne' h1t.ne']; congr 1; ring
  have hq_le : 1 - 2 * t * z.re + t ^ 2 ≤ 4 := by nlinarith [ht.1, ht.2]
  have hbound := div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
    (by linarith : 0 ≤ 1 + z.re)) (mul_pos hq_pos h1t) (by nlinarith [ht.1, ht.2] :
      (1 - 2 * t * z.re + t ^ 2) * (1 + t) ≤ 8)
  linarith [show (t - t ^ 2) * ((1 + z.re) / 8) = t * (1 - t) * (1 + z.re) / 8 by ring]

/-! ### Differential identities, univalence, and image convexity of `negLogOneSubDivZ` -/

/-- First-order ODE `L(z) + z * L'(z) = (1 - z)⁻¹` on `{z : ℂ | 1 - z ∈ Complex.slitPlane}`. -/
theorem negLogOneSubDivZ_add_mul_deriv {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    negLogOneSubDivZ z + z * deriv negLogOneSubDivZ z = (1 - z)⁻¹ := by
  have hd_prod : HasDerivAt (fun w ↦ w * negLogOneSubDivZ w)
      (1 * negLogOneSubDivZ z + z * deriv negLogOneSubDivZ z) z :=
    (hasDerivAt_id z).fun_mul (differentiableAt_negLogOneSubDivZ hz).hasDerivAt
  rw [show (fun w ↦ w * negLogOneSubDivZ w) = fun w ↦ -Complex.log (1 - w) from
    funext mul_negLogOneSubDivZ] at hd_prod
  simpa using hd_prod.unique (hasDerivAt_neg_log_one_sub hz)

/-- Second-order ODE `2 * L'(z) + z * L''(z) = ((1 - z) ^ 2)⁻¹` on
`{z : ℂ | 1 - z ∈ Complex.slitPlane}`. -/
theorem two_mul_deriv_negLogOneSubDivZ_add_mul_deriv_deriv {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    2 * deriv negLogOneSubDivZ z + z * deriv (deriv negLogOneSubDivZ) z = ((1 - z) ^ 2)⁻¹ := by
  have hnhds := isOpen_setOf_one_sub_mem_slitPlane.mem_nhds hz
  have hd_lhs := (differentiableAt_negLogOneSubDivZ hz).hasDerivAt.fun_add
    ((hasDerivAt_id z).fun_mul ((differentiableOn_negLogOneSubDivZ.deriv
      isOpen_setOf_one_sub_mem_slitPlane).differentiableAt hnhds).hasDerivAt)
  have hd_rhs : HasDerivAt (fun w : ℂ ↦ (1 - w)⁻¹) (((1 - z) ^ 2)⁻¹) z :=
    (((hasDerivAt_id z).const_sub (1 : ℂ)).fun_inv (slitPlane_ne_zero hz)).congr_deriv
      (by simp [div_eq_mul_inv])
  have heq := (hd_lhs.congr_of_eventuallyEq (Filter.eventually_of_mem hnhds fun _ hw ↦
    (negLogOneSubDivZ_add_mul_deriv hw).symm)).unique hd_rhs
  simp only [id_eq, one_mul] at heq; linear_combination heq

/-- Value of the first derivative at `0`: `deriv negLogOneSubDivZ 0 = 1 / 2`. -/
theorem deriv_negLogOneSubDivZ_zero : deriv negLogOneSubDivZ 0 = 1 / 2 := by
  have h := two_mul_deriv_negLogOneSubDivZ_add_mul_deriv_deriv (z := 0) (by simp)
  simp only [zero_mul, add_zero, sub_zero, one_pow, inv_one] at h; linear_combination h / 2

private lemma continuousOn_one_sub_mul_div {z : ℂ} (hz : 0 < (1 - z).re) :
    ContinuousOn (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) * ((1 - z) / (1 - (t : ℂ) * z))) (Icc 0 1) :=
  (continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn.fun_mul
    (continuousOn_const.div (continuous_const.sub (continuous_ofReal.mul continuous_const)
      ).continuousOn fun _ ht ↦ one_sub_ofReal_mul_ne_zero hz ht)

private lemma one_sub_sq_mul_deriv_negLogOneSubDivZ_eq_integral {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - z) ^ 2 * deriv negLogOneSubDivZ z =
      ∫ t in (0 : ℝ)..1, ((1 - t : ℝ) : ℂ) * ((1 - z) / (1 - (t : ℂ) * z)) :=
  if h0 : z = 0 then by
    subst h0; rw [sub_zero, one_pow, one_mul, deriv_negLogOneSubDivZ_zero]
    simp only [mul_zero, sub_zero, div_one, mul_one, intervalIntegral.integral_ofReal]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (continuous_id'.intervalIntegrable 0 1), intervalIntegral.integral_const, integral_id]
    norm_num
  else by
    have hre_pos := one_sub_re_pos_of_mem_ball hz
    have h1z_ne := slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_ball hz)
    have hzd : z * deriv negLogOneSubDivZ z =
        ∫ t in (0 : ℝ)..1, ((1 - z)⁻¹ - (1 - (t : ℂ) * z)⁻¹) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        ((continuousOn_inv_one_sub_mul hre_pos).intervalIntegrable_of_Icc zero_le_one),
        intervalIntegral.integral_const, sub_zero, one_smul, ← negLogOneSubDivZ_eq_integral hz]
      linear_combination negLogOneSubDivZ_add_mul_deriv (one_sub_mem_slitPlane_of_mem_ball hz)
    have hident : ∀ t ∈ uIcc (0 : ℝ) 1, (1 - z)⁻¹ - (1 - (t : ℂ) * z)⁻¹ =
        z * (((1 - t : ℝ) : ℂ) / ((1 - z) * (1 - (t : ℂ) * z))) := fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht; rw [inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ h1z_ne
        (one_sub_ofReal_mul_ne_zero hre_pos ht), mul_div_assoc']; congr 1; push_cast; ring
    have hderiv_eq : deriv negLogOneSubDivZ z =
        ∫ t in (0 : ℝ)..1, ((1 - t : ℝ) : ℂ) / ((1 - z) * (1 - (t : ℂ) * z)) :=
      mul_left_cancel₀ h0 (by
        rw [hzd, intervalIntegral.integral_congr hident, intervalIntegral.integral_const_mul])
    rw [hderiv_eq, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    have htz_ne := one_sub_ofReal_mul_ne_zero hre_pos ht; field_simp [h1z_ne, htz_ne]

/-- Close-to-convexity inequality: `0 < ((1 - z) ^ 2 * deriv negLogOneSubDivZ z).re` on `ball 0 1`.
-/
theorem re_one_sub_sq_mul_deriv_negLogOneSubDivZ_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < ((1 - z) ^ 2 * deriv negLogOneSubDivZ z).re := by
  have hnorm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz; have hre_pos := one_sub_re_pos_of_mem_ball hz
  have hcont := continuousOn_one_sub_mul_div hre_pos
  have hre_int :=
    intervalIntegral.intervalIntegral_re (hcont.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
  simp only [RCLike.re_eq_complex_re] at hre_int
  rw [one_sub_sq_mul_deriv_negLogOneSubDivZ_eq_integral hz, ← hre_int]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((Complex.continuous_re.comp_continuousOn hcont).intervalIntegrable_of_Icc zero_le_one)
    (fun t ht ↦ ?_) zero_lt_one
  rw [re_ofReal_mul, div_re, ← add_div]; refine mul_pos (by linarith [ht.2]) (div_pos ?_
    (normSq_pos.mpr (one_sub_ofReal_mul_ne_zero hre_pos (Ioo_subset_Icc_self ht))))
  have hnsq : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by rw [← normSq_apply, normSq_eq_norm_sq]
  have hnum_eq : (1 - z).re * (1 - (t : ℂ) * z).re + (1 - z).im * (1 - (t : ℂ) * z).im =
      1 - (1 + t) * z.re + t * ‖z‖ ^ 2 := by
    simp only [sub_re, sub_im, one_re, one_im, re_ofReal_mul, im_ofReal_mul, zero_sub]
    linear_combination t * hnsq
  rw [hnum_eq]; nlinarith [re_le_norm z, ht.1, mul_pos (sub_pos.mpr hnorm)
    (by nlinarith [ht.1, ht.2, norm_nonneg z] : 0 < 1 - t * ‖z‖)]

/-- `negLogOneSubDivZ` is injective (univalent) on `Metric.ball (0 : ℂ) 1`. -/
theorem injOn_negLogOneSubDivZ_ball : InjOn negLogOneSubDivZ (ball (0 : ℂ) 1) := by
  set H : Set ℂ := {w : ℂ | (1 / 2 : ℝ) < w.re}; set ψ : ℂ → ℂ := fun w ↦ 1 - w⁻¹
  have hne_of_H : ∀ w ∈ H, w ≠ 0 := fun w hw h0 ↦ by
    rw [mem_ofPred_eq] at hw; rw [h0, zero_re] at hw; norm_num at hw
  have hψ_maps : MapsTo ψ H (ball 0 1) := fun w hw ↦ by
    have hw_ne := hne_of_H w hw
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← normSq_eq_norm_sq]
    dsimp only [ψ]
    rw [show 1 - w⁻¹ = (w - 1) / w by field_simp [hw_ne], map_div₀,
      div_lt_one (normSq_pos.mpr hw_ne)]
    simp only [normSq_apply, sub_re, sub_im, one_re, one_im, sub_zero]
    linarith [show (1 / 2 : ℝ) < w.re from hw]
  set F : ℂ → ℂ := fun w ↦ negLogOneSubDivZ (ψ w)
  have hF_deriv : ∀ w ∈ H, HasDerivAt F ((1 - ψ w) ^ 2 * deriv negLogOneSubDivZ (ψ w)) w :=
    fun w hw ↦ by
      have hψ_d : HasDerivAt ψ ((w ^ 2)⁻¹) w :=
        ((((hasDerivAt_id w).fun_inv (hne_of_H w hw)).congr_deriv
          (by simp [id_eq]; ring)).const_sub (1 : ℂ)).congr_deriv (neg_neg _)
      rw [show (1 - ψ w) ^ 2 = (w ^ 2)⁻¹ by simp [ψ, inv_pow], mul_comm]
      exact (differentiableOn_negLogOneSubDivZ_ball.differentiableAt
        (isOpen_ball.mem_nhds (hψ_maps hw))).hasDerivAt.comp w hψ_d
  have hF_inj : InjOn F H := (convex_halfSpace_re_gt (1 / 2 : ℝ)).injOn_of_re_mul_deriv_pos (1 : ℂ)
    fun w hw ↦ by
      simpa [(hF_deriv w hw).deriv] using re_one_sub_sq_mul_deriv_negLogOneSubDivZ_pos (hψ_maps hw)
  intro z₁ hz₁ z₂ hz₂ hEq
  have hweq := hF_inj (one_half_lt_re_inv_one_sub hz₁) (one_half_lt_re_inv_one_sub hz₂)
    (by simp only [F, ψ, inv_inv, sub_sub_cancel, hEq])
  linear_combination -(inv_injective hweq)

/-- The derivative `deriv negLogOneSubDivZ z` is nowhere zero on `Metric.ball (0 : ℂ) 1`. -/
theorem deriv_negLogOneSubDivZ_ne_zero {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv negLogOneSubDivZ z ≠ 0 :=
  fun h0 ↦ by have := re_one_sub_sq_mul_deriv_negLogOneSubDivZ_pos hz; simp [h0] at this

private lemma continuousOn_one_sub_div_one_add :
    ContinuousOn (fun t : ℝ ↦ (1 - t) / (1 + t)) (Icc 0 1) :=
  (continuous_const.sub continuous_id).continuousOn.div
    (continuous_const.add continuous_id).continuousOn fun t ht ↦ (by linarith [ht.1] : 1 + t ≠ 0)

private lemma integral_one_sub_div_one_add_zero_one :
    ∫ t in (0 : ℝ)..1, (1 - t) / (1 + t) = 2 * Real.log 2 - 1 := by
  have hcongr : ∀ t ∈ uIcc (0 : ℝ) 1, (1 - t) / (1 + t) = 2 * (1 + t)⁻¹ - 1 := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht; have h1t : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
    field_simp [h1t]; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub
    (intervalIntegrable_inv_one_add.const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_inv_one_add_zero_one,
    intervalIntegral.integral_const]; simp

/-- **Study's convexity inequality for `negLogOneSubDivZ`:** for `z ∈ Metric.ball (0 : ℂ) 1`,
`0 < (1 + z * deriv (deriv negLogOneSubDivZ) z / deriv negLogOneSubDivZ z).re`. -/
theorem re_one_add_mul_deriv_div_negLogOneSubDivZ_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < (1 + z * deriv (deriv negLogOneSubDivZ) z / deriv negLogOneSubDivZ z).re := by
  set W : ℂ := (1 - z) ^ 2 * deriv negLogOneSubDivZ z
  have hW_re : 0 < W.re := re_one_sub_sq_mul_deriv_negLogOneSubDivZ_pos hz
  have hW_ne : W ≠ 0 := fun h ↦ by simp [h] at hW_re
  have hid : 1 + z * deriv (deriv negLogOneSubDivZ) z / deriv negLogOneSubDivZ z = W⁻¹ - 1 := by
    have hode := two_mul_deriv_negLogOneSubDivZ_add_mul_deriv_deriv
      (one_sub_mem_slitPlane_of_mem_ball hz)
    rw [show W⁻¹ = ((1 - z) ^ 2)⁻¹ / deriv negLogOneSubDivZ z by
        simp only [W, mul_inv, div_eq_mul_inv], ← hode, add_div,
      mul_div_cancel_right₀ _ (deriv_negLogOneSubDivZ_ne_zero hz), mul_div_assoc]; ring
  rw [hid, sub_re, one_re, inv_re]
  set c₀ : ℝ := 2 * Real.log 2 - 1; have hc₀_lt : 2 * c₀ < 1 := by linarith [Real.log_two_lt_d9]
  have hre_pos := one_sub_re_pos_of_mem_ball hz
  have hcont_c₀ : ContinuousOn (fun t : ℝ ↦ (((1 - t) / (1 + t) : ℝ) : ℂ)) (Icc 0 1) :=
    continuous_ofReal.comp_continuousOn continuousOn_one_sub_div_one_add
  have hW_sub : W - (c₀ : ℂ) = ∫ t in (0 : ℝ)..1,
      (((1 - t) / (1 + t) : ℝ) : ℂ) * (((t : ℂ) - z) / (1 - (t : ℂ) * z)) := by
    rw [show W = ∫ t in (0 : ℝ)..1, ((1 - t : ℝ) : ℂ) * ((1 - z) / (1 - (t : ℂ) * z)) from
        one_sub_sq_mul_deriv_negLogOneSubDivZ_eq_integral hz,
      show (c₀ : ℂ) = ∫ t in (0 : ℝ)..1, (((1 - t) / (1 + t) : ℝ) : ℂ) by
        rw [intervalIntegral.integral_ofReal, integral_one_sub_div_one_add_zero_one],
      ← intervalIntegral.integral_sub
        ((continuousOn_one_sub_mul_div hre_pos).intervalIntegrable_of_Icc zero_le_one)
        (hcont_c₀.intervalIntegrable_of_Icc zero_le_one)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    have h1t : (1 : ℂ) + (t : ℂ) ≠ 0 := by exact_mod_cast (show (1 : ℝ) + t ≠ 0 by linarith [ht.1])
    have htz_ne := one_sub_ofReal_mul_ne_zero hre_pos ht; push_cast; field_simp [h1t, htz_ne]; ring
  have hnorm_le : ‖W - (c₀ : ℂ)‖ ≤ c₀ := by
    rw [hW_sub]
    have hcont_n : ContinuousOn (fun t : ℝ ↦
        ‖(((1 - t) / (1 + t) : ℝ) : ℂ) * (((t : ℂ) - z) / (1 - (t : ℂ) * z))‖) (Icc 0 1) :=
      (hcont_c₀.fun_mul ((continuous_ofReal.sub continuous_const).continuousOn.div
        (continuous_const.sub (continuous_ofReal.mul continuous_const)).continuousOn
        fun _ ht ↦ one_sub_ofReal_mul_ne_zero hre_pos ht)).norm
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
      ((intervalIntegral.integral_mono_on zero_le_one
        (hcont_n.intervalIntegrable_of_Icc zero_le_one)
        (continuousOn_one_sub_div_one_add.intervalIntegrable_of_Icc zero_le_one)
        fun t ht ↦ ?_).trans integral_one_sub_div_one_add_zero_one.le)
    have hfac : 0 ≤ (1 - t) / (1 + t) := div_nonneg (by linarith [ht.2]) (by linarith [ht.1])
    rw [norm_mul, norm_real, Real.norm_of_nonneg hfac, norm_div]
    have hmob : ‖(t : ℂ) - z‖ ≤ ‖1 - (t : ℂ) * z‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
      have hdiff : normSq (1 - (t : ℂ) * z) - normSq ((t : ℂ) - z) =
          (1 - t ^ 2) * (1 - normSq z) := by
        simp only [normSq_apply, sub_re, sub_im, one_re, one_im, ofReal_re, ofReal_im,
          re_ofReal_mul, im_ofReal_mul]; ring
      have hnsq_lt : normSq z < 1 := by
        rw [normSq_eq_norm_sq]; nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
      linarith [mul_nonneg (show 0 ≤ 1 - t ^ 2 by nlinarith [ht.1, ht.2])
        (sub_nonneg.mpr hnsq_lt.le)]
    nlinarith [(div_le_one (norm_pos_iff.mpr (one_sub_ofReal_mul_ne_zero hre_pos ht))).mpr hmob]
  have hsq : normSq (W - (c₀ : ℂ)) ≤ c₀ ^ 2 := by
    rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg (W - (c₀ : ℂ))]
  have hexp : normSq (W - (c₀ : ℂ)) = normSq W - 2 * c₀ * W.re + c₀ ^ 2 := by
    simp only [normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]; ring
  linarith [(one_lt_div (normSq_pos.mpr hW_ne)).mpr (by nlinarith : normSq W < W.re)]

/-- **Image convexity of `negLogOneSubDivZ`:** `negLogOneSubDivZ '' Metric.ball 0 1` is convex over
`ℝ` (positive non-vacuity witness for Study's convexity criterion). -/
theorem convex_image_negLogOneSubDivZ_ball : Convex ℝ (negLogOneSubDivZ '' ball (0 : ℂ) 1) :=
  convex_image_ball_of_re_one_add_mul_deriv_div_pos differentiableOn_negLogOneSubDivZ_ball
    injOn_negLogOneSubDivZ_ball fun _ hz ↦ re_one_add_mul_deriv_div_negLogOneSubDivZ_pos hz

end Complex
