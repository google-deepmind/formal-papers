/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.SturmLiouvilleNodal.SeparatedSpectrum
public import Mathlib.MeasureTheory.Function.EssSup

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Picone Identity, Ground-State Uniqueness, and Essential Potential Bounds

Picone's differential identity and Rayleigh-type ground-state uniqueness for regular weighted
separated-boundary Sturm–Liouville problems `-(y')' + q(x) y = λ w(x) y` on `[a, b]` (`a < b`)
with `w, q ∈ L¹([a, b])` and separated boundary conditions `(γ, δ) ∈ (0, π] × [0, π)`:

1. **Interior Picone identity (`ODE.picone_identity_weighted_sl`)**: exact integral identity on
   any closed subinterval `[c, d] ⊆ [a, b]` where the comparison solution `u` does not vanish.
2. **Boundary-limit Picone inequality and equality characterization
   (`ODE.picone_rayleigh_nonneg_of_separatedBC`,
   `ODE.picone_ae_eq_of_separatedBC_rayleigh_eq`)**: taking `[a + ε, b - ε]` with `ε → 0⁺` for
   separated-BC solutions nonvanishing on `(a, b)` kills all boundary terms (both Robin and
   Dirichlet), yielding Rayleigh minimality and a.e. congruence `q₁ - λ₁ w₁ =ᵐ q₂ - λ₂ w₂`.
3. **First-eigenvalue Ambarzumyan-type uniqueness and sharp `essInf`/`essSup` bounds**:
   ground-mode Rayleigh uniqueness (`ODE.ae_eq_of_slSeparatedEigenvalue_zero_rayleigh_eq`,
   Yurko 2013 and weighted string equations), constant-sign Green–Lagrange uniqueness
   (`ODE.ae_eq_of_slSeparatedEigenvalue_zero_const_sign`, Ashrafyan 2018 and weighted string
   equations), constant-reference unweighted Cauchy–Schwarz uniqueness
   (`ODE.ae_eq_of_slSeparatedEigenvalue_zero_const_ref_unweighted`), and sharp `EReal`/`ℝ`
   essential potential bounds (`ODE.slSeparatedEigenvalue_one_zero_sub_ge_essInf`,
   `ODE.slSeparatedEigenvalue_one_zero_sub_le_essSup`).

## Main declarations

* `ODE.picone_identity_weighted_sl`, `ODE.picone_rayleigh_nonneg_of_separatedBC`,
  `ODE.picone_ae_eq_of_separatedBC_rayleigh_eq`.
* `ODE.slSeparatedEigenvalue_zero_rayleigh_le`,
  `ODE.ae_eq_of_slSeparatedEigenvalue_zero_rayleigh_eq`,
  `ODE.ae_eq_of_slSeparatedEigenvalue_zero_const_sign`,
  `ODE.ae_eq_of_slSeparatedEigenvalue_zero_const_ref_unweighted`.
* `ODE.slSeparatedEigenvalue_one_zero_sub_ge_essInf`,
  `ODE.slSeparatedEigenvalue_one_zero_sub_le_essSup`,
  `ODE.slSeparatedEigenvalue_one_zero_sub_ge_of_ae_le`,
  `ODE.slSeparatedEigenvalue_one_zero_sub_le_of_ae_le`.

## References

* Yuri Ashrafyan, Dominik L. Michels, *On Ambarzumyan-type Inverse Problems of Vibrating String
  Equations*, arXiv:2008.13035 (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace ODE

section Helpers

private lemma integrableOn_mul_continuousOn_Icc_pic {k u : ℝ → ℝ} {a b : ℝ}
    (hk : IntegrableOn k (Icc a b)) (hu : ContinuousOn u (Icc a b)) :
    IntegrableOn (fun s ↦ k s * u s) (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine (hk.norm.mul_const (max M 0)).mono'
    (hk.aestronglyMeasurable.mul (hu.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)

private lemma intervalIntegral_pos_of_pos_ae_Ioo {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf_int : IntegrableOn f (Icc a b))
    (hf_pos : ∀ᵐ t ∂volume.restrict (Ioo a b), 0 < f t) :
    0 < ∫ t in Icc a b, f t := by
  have hf_nn : 0 ≤ᵐ[volume.restrict (uIoc a b)] f := by
    rw [uIoc_of_le hab.le]
    have h1 : ∀ᵐ t ∂volume.restrict (Ioo a b), 0 ≤ f t := hf_pos.mono fun _ h ↦ h.le
    have h2 : volume.restrict (Ioo a b) = volume.restrict (Ioc a b) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc
    rwa [← h2]
  have hf_iv : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hf_int
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hf_nn hf_iv]
  refine ⟨hab, ?_⟩
  have hae_supp : ∀ᵐ t ∂volume.restrict (Ioo a b), t ∈ support f ∩ Ioc a b := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hf_pos] with t ht hft
    exact ⟨mem_support.mpr hft.ne', Ioo_subset_Ioc_self ht⟩
  by_contra! hle
  have hsupp0 : volume (support f ∩ Ioc a b) = 0 := nonpos_iff_eq_zero.mp hle
  have hrest0 : volume.restrict (Ioo a b) (support f ∩ Ioc a b) = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans hsupp0.le)
  have hcompl0 : volume.restrict (Ioo a b) (support f ∩ Ioc a b)ᶜ = 0 := ae_iff.mp hae_supp
  have huniv0 : volume.restrict (Ioo a b) univ = 0 := by
    have hun : (univ : Set ℝ) = (support f ∩ Ioc a b) ∪ (support f ∩ Ioc a b)ᶜ :=
      (union_compl_self _).symm
    rw [hun]
    exact nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans (by rw [hrest0, hcompl0, zero_add]))
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter] at huniv0
  exact ((Measure.measure_Ioo_pos volume).mpr hab).ne' huniv0

private lemma continuousOn_eqOn_Icc_of_eqOn_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hioo : EqOn f g (Ioo a b)) : EqOn f g (Icc a b) := by
  intro x hx
  have hne : (𝓝[Ioo a b] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp <| by
    rw [closure_Ioo hab.ne]; exact hx
  exact tendsto_nhds_unique ((hf x hx).mono Ioo_subset_Icc_self).tendsto
    (((hg x hx).mono Ioo_subset_Icc_self).tendsto.congr'
      (eventually_nhdsWithin_of_forall fun _ ht ↦ (hioo ht).symm))

private lemma det_eq_zero_of_bc {x₀ y₀ x₁ y₁ θ : ℝ}
    (h₀ : x₀ * Real.cos θ + y₀ * Real.sin θ = 0)
    (h₁ : x₁ * Real.cos θ + y₁ * Real.sin θ = 0) :
    x₀ * y₁ - y₀ * x₁ = 0 := by
  have hs := Real.sin_sq_add_cos_sq θ
  have hcos : Real.cos θ * (x₀ * y₁ - y₀ * x₁) = 0 := by
    linear_combination y₁ * h₀ - y₀ * h₁
  have hsin : Real.sin θ * (x₀ * y₁ - y₀ * x₁) = 0 := by
    linear_combination x₀ * h₁ - x₁ * h₀
  nlinarith [sq_nonneg (x₀ * y₁ - y₀ * x₁),
    show Real.sin θ ^ 2 * (x₀ * y₁ - y₀ * x₁) = 0 by linear_combination Real.sin θ * hsin,
    show Real.cos θ ^ 2 * (x₀ * y₁ - y₀ * x₁) = 0 by linear_combination Real.cos θ * hcos]

private lemma continuousOn_eq_zero_of_intervalIntegral_eq_zero {F : ℝ → ℝ} {c d : ℝ}
    (hcd : c < d) (hF_cont : ContinuousOn F (Icc c d))
    (hF_nn : ∀ x ∈ Icc c d, 0 ≤ F x) (hF_eq : ∫ x in c..d, F x = 0) :
    ∀ x ∈ Icc c d, F x = 0 := by
  intro x hx
  by_contra hFx_ne
  have hFx_pos : 0 < F x := lt_of_le_of_ne (hF_nn x hx) (Ne.symm hFx_ne)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.continuousWithinAt_iff.mp (hF_cont x hx) (F x / 2) (half_pos hFx_pos)
  have hex_sub : ∃ c₁ d₁ : ℝ, c ≤ c₁ ∧ c₁ < d₁ ∧ d₁ ≤ d ∧ ∀ t ∈ Icc c₁ d₁, 0 < F t := by
    by_cases hxd : x < d
    · let d₁ := min d (x + δ / 2)
      refine ⟨x, d₁, hx.1, lt_min hxd (by linarith), min_le_left _ _, fun t ht ↦ ?_⟩
      have ht_cd : t ∈ Icc c d := ⟨hx.1.trans ht.1, ht.2.trans (min_le_left _ _)⟩
      have hdist : dist t x < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        linarith [ht.2.trans (min_le_right d (x + δ / 2))]
      have hclose := hδ_ball ht_cd hdist
      rw [Real.dist_eq] at hclose
      linarith [(abs_lt.mp hclose).1]
    · have hxeq : x = d := le_antisymm hx.2 (not_lt.mp hxd)
      let c₁ := max c (d - δ / 2)
      refine ⟨c₁, d, le_max_left _ _, max_lt hcd (by linarith), le_rfl, fun t ht ↦ ?_⟩
      have ht_cd : t ∈ Icc c d := ⟨(le_max_left _ _).trans ht.1, ht.2⟩
      have hdist : dist t x < δ := by
        rw [hxeq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
        linarith [(le_max_right c (d - δ / 2)).trans ht.1]
      have hclose := hδ_ball ht_cd hdist
      rw [Real.dist_eq] at hclose
      linarith [(abs_lt.mp hclose).1]
  obtain ⟨c₁, d₁, hcc₁, hc₁d₁, hd₁d, hpos_sub⟩ := hex_sub
  have hF_iv : IntervalIntegrable F volume c d :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hcd.le).mpr hF_cont.integrableOn_Icc
  have hint_sub : 0 < ∫ t in c₁..d₁, F t :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (hF_iv.mono_set (uIcc_of_le hc₁d₁.le ▸ uIcc_of_le hcd.le ▸ Icc_subset_Icc hcc₁ hd₁d))
      (fun t ht ↦ hpos_sub t (Ioo_subset_Icc_self ht)) hc₁d₁
  have hF_ae_nn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioc c d)] F := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun t ht ↦ by
      simpa only [Pi.zero_apply] using hF_nn t (Ioc_subset_Icc_self ht)
  have hle := intervalIntegral.integral_mono_interval hcc₁ hc₁d₁.le hd₁d hF_ae_nn hF_iv
  linarith

end Helpers

/-! ### 1. Interior Picone Identity and Boundary-Limit Rayleigh Uniqueness -/

section PiconeCore

/-- **Weighted Carathéodory Picone identity** on any closed subinterval `[c, d] ⊆ [a, b]` where
the comparison solution `u` is nonvanishing. -/
theorem picone_identity_weighted_sl
    {w₁ q₁ w₂ q₂ u u' v v' : ℝ → ℝ} {lam₁ lam₂ a b c d : ℝ}
    (hu : IsWeightedSLSolOn w₁ q₁ lam₁ a b u u')
    (hv : IsWeightedSLSolOn w₂ q₂ lam₂ a b v v')
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c ≤ d)
    (hu_ne : ∀ x ∈ Icc c d, u x ≠ 0) :
    ∫ x in c..d, (v' x - (u' x / u x) * v x) ^ 2 =
      (v d * v' d - (u' d / u d) * v d ^ 2) - (v c * v' c - (u' c / u c) * v c ^ 2) +
        ∫ x in c..d, ((q₁ x - lam₁ * w₁ x) - (q₂ x - lam₂ * w₂ x)) * v x ^ 2 := by
  rcases hcd.eq_or_lt with rfl | hcd_lt
  · simp
  let P : ℝ → ℝ := fun x ↦ v x * v' x - (u' x / u x) * (v x * v x)
  have hsub_uicc : uIcc c d ⊆ uIcc a b := by
    rw [uIcc_of_le hcd, uIcc_of_le hu.le]; exact Icc_subset_Icc hc.1 hd.2
  have hu_ac : AbsolutelyContinuousOnInterval u c d :=
    hu.absolutelyContinuousOnInterval_left.mono hsub_uicc
  have hu'_ac : AbsolutelyContinuousOnInterval u' c d :=
    hu.absolutelyContinuousOnInterval_right.mono hsub_uicc
  have hv_ac : AbsolutelyContinuousOnInterval v c d :=
    hv.absolutelyContinuousOnInterval_left.mono hsub_uicc
  have hv'_ac : AbsolutelyContinuousOnInterval v' c d :=
    hv.absolutelyContinuousOnInterval_right.mono hsub_uicc
  have hP_ac : AbsolutelyContinuousOnInterval P c d := by
    have hq_ac : AbsolutelyContinuousOnInterval (fun x ↦ u' x / u x) c d :=
      hu'_ac.fun_div hu_ac (uIcc_of_le hcd ▸ hu_ne)
    exact (hv_ac.fun_mul hv'_ac).sub (hq_ac.fun_mul (hv_ac.fun_mul hv_ac))
  have hsq_cont : ContinuousOn (fun x ↦ (v' x - (u' x / u x) * v x) ^ 2) (Icc c d) := by
    have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hc.1 hd.2
    exact ((hv.continuousOn_right.mono hsub).sub
      (((hu.continuousOn_right.mono hsub).div (hu.continuousOn_left.mono hsub) hu_ne).mul
        (hv.continuousOn_left.mono hsub))).pow 2
  have hsq_iv : IntervalIntegrable (fun x ↦ (v' x - (u' x / u x) * v x) ^ 2) volume c d :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr hsq_cont.integrableOn_Icc
  have hpot_int : IntegrableOn
      (fun x ↦ ((q₁ x - lam₁ * w₁ x) - (q₂ x - lam₂ * w₂ x)) * v x ^ 2) (Icc a b) :=
    integrableOn_mul_continuousOn_Icc_pic
      ((hu.integrableOn_potential.sub (hu.integrableOn_weight.const_mul lam₁)).sub
        (hv.integrableOn_potential.sub (hv.integrableOn_weight.const_mul lam₂)))
      (hv.continuousOn_left.pow 2)
  have hpot_iv : IntervalIntegrable
      (fun x ↦ ((q₁ x - lam₁ * w₁ x) - (q₂ x - lam₂ * w₂ x)) * v x ^ 2) volume c d :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr
      (hpot_int.mono_set (Icc_subset_Icc hc.1 hd.2))
  have hae_u' := (ae_restrict_iff' measurableSet_Icc).mp hu.ae_hasDerivAt_right
  have hae_v' := (ae_restrict_iff' measurableSet_Icc).mp hv.ae_hasDerivAt_right
  have hderiv_ae : ∀ᵐ x ∂volume.restrict (uIoc c d),
      deriv P x = (v' x - (u' x / u x) * v x) ^ 2 -
        ((q₁ x - lam₁ * w₁ x) - (q₂ x - lam₂ * w₂ x)) * v x ^ 2 := by
    rw [uIoc_of_le hcd, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae_u', hae_v'] with x hx_u' hx_v' hx_cd
    have hx_ab_oo : x ∈ Ioo a b := ⟨lt_of_le_of_lt hc.1 hx_cd.1, lt_of_lt_of_le hx_cd.2 hd.2⟩
    have hnhds : Icc a b ∈ 𝓝 x := Icc_mem_nhds hx_ab_oo.1 hx_ab_oo.2
    have hx_ab : x ∈ Icc a b := Ioo_subset_Icc_self hx_ab_oo
    have hdu : HasDerivAt u (u' x) x := (hu.hasDerivWithinAt_left hx_ab).hasDerivAt hnhds
    have hdv : HasDerivAt v (v' x) x := (hv.hasDerivWithinAt_left hx_ab).hasDerivAt hnhds
    have hdu' : HasDerivAt u' ((q₁ x - lam₁ * w₁ x) * u x) x := hx_u' hx_ab
    have hdv' : HasDerivAt v' ((q₂ x - lam₂ * w₂ x) * v x) x := hx_v' hx_ab
    have hux_ne : u x ≠ 0 := hu_ne x (Ioo_subset_Icc_self hx_cd)
    have hq_der : HasDerivAt (fun t ↦ u' t / u t)
        (((q₁ x - lam₁ * w₁ x) * u x * u x - u' x * u' x) / u x ^ 2) x :=
      hdu'.div hdu hux_ne
    have hv2_der : HasDerivAt (fun t ↦ v t * v t) (2 * v x * v' x) x :=
      (hdv.mul hdv).congr_deriv (by ring)
    have hdP : HasDerivAt P
        ((v' x - (u' x / u x) * v x) ^ 2 -
          ((q₁ x - lam₁ * w₁ x) - (q₂ x - lam₂ * w₂ x)) * v x ^ 2) x := by
      refine ((hdv.mul hdv').sub (hq_der.mul hv2_der)).congr_deriv ?_
      field_simp [hux_ne]; ring
    exact hdP.deriv
  have hftc := hP_ac.integral_deriv_eq_sub
  rw [intervalIntegral.integral_congr_ae (ae_restrict_iff' measurableSet_uIoc |>.mp hderiv_ae),
    intervalIntegral.integral_sub hsq_iv hpot_iv] at hftc
  dsimp only [P] at hftc
  have hP_sub : (v d * v' d - u' d / u d * (v d * v d)) -
      (v c * v' c - u' c / u c * (v c * v c)) =
      (v d * v' d - u' d / u d * v d ^ 2) - (v c * v' c - u' c / u c * v c ^ 2) := by ring
  linarith

private lemma tendsto_picone_left_zero
    {w₁ q₁ w₂ q₂ u u' v v' : ℝ → ℝ} {lam₁ lam₂ γ δ a b : ℝ}
    (hab : a < b) (hu : IsWeightedSLSolOn w₁ q₁ lam₁ a b u u')
    (hv : IsWeightedSLSolOn w₂ q₂ lam₂ a b v v')
    (hbc_u : HasSeparatedBC u u' a b γ δ) (hbc_v : HasSeparatedBC v v' a b γ δ)
    (hu_nontriv : u a ≠ 0 ∨ u' a ≠ 0) :
    Tendsto (fun t ↦ v t * v' t - (u' t / u t) * v t ^ 2) (𝓝[Ioo a b] a) (𝓝 0) := by
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hv_lim : Tendsto (fun t ↦ v t * v' t) (𝓝[Ioo a b] a) (𝓝 (v a * v' a)) :=
    ((hv.continuousOn_left a ha_mem).mul (hv.continuousOn_right a ha_mem)).mono_left
      (nhdsWithin_mono a Ioo_subset_Icc_self)
  have hdet : u a * v' a - u' a * v a = 0 := det_eq_zero_of_bc hbc_u.1 hbc_v.1
  by_cases hua : u a = 0
  · have hu'a_ne : u' a ≠ 0 := hu_nontriv.resolve_left (not_not.mpr hua)
    have hva : v a = 0 := by
      rw [hua, zero_mul, zero_sub, neg_eq_zero] at hdet
      exact (mul_eq_zero.mp hdet).resolve_left hu'a_ne
    have hvv'_lim : Tendsto (fun t ↦ v t * v' t) (𝓝[Ioo a b] a) (𝓝 0) := by
      simpa only [hva, zero_mul] using hv_lim
    have hsu : Tendsto (slope u a) (𝓝[Ioo a b] a) (𝓝 (u' a)) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp (hu.hasDerivWithinAt_left ha_mem)).mono_left
        (nhdsWithin_mono a fun t ht ↦ ⟨Ioo_subset_Icc_self ht, ht.1.ne'⟩)
    have hsv : Tendsto (slope v a) (𝓝[Ioo a b] a) (𝓝 (v' a)) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp (hv.hasDerivWithinAt_left ha_mem)).mono_left
        (nhdsWithin_mono a fun t ht ↦ ⟨Ioo_subset_Icc_self ht, ht.1.ne'⟩)
    have hu'_lim : Tendsto u' (𝓝[Ioo a b] a) (𝓝 (u' a)) :=
      (hu.continuousOn_right a ha_mem).mono_left (nhdsWithin_mono a Ioo_subset_Icc_self)
    have hta : Tendsto (fun t ↦ t - a) (𝓝[Ioo a b] a) (𝓝 0) := by
      simpa only [sub_self] using
        tendsto_nhdsWithin_of_tendsto_nhds ((continuous_sub_right a).tendsto a)
    have hq_lim : Tendsto (fun t ↦ u' t * (slope v a t ^ 2 / slope u a t) * (t - a))
        (𝓝[Ioo a b] a) (𝓝 0) := by
      have hbase : Tendsto (fun t ↦ u' t * (slope v a t ^ 2 / slope u a t) * (t - a))
          (𝓝[Ioo a b] a) (𝓝 (u' a * (v' a ^ 2 / u' a) * 0)) :=
        (hu'_lim.mul ((hsv.pow 2).div hsu hu'a_ne)).mul hta
      simpa only [mul_zero] using hbase
    have hcongr : ∀ t ∈ Ioo a b,
        u' t * (slope v a t ^ 2 / slope u a t) * (t - a) = (u' t / u t) * v t ^ 2 := fun t ht ↦ by
      have hta_ne : t - a ≠ 0 := sub_ne_zero.mpr ht.1.ne'
      simp only [slope_def_field, hua, hva, sub_zero]
      field_simp [hta_ne]
    exact (sub_zero (0 : ℝ) ▸ hvv'_lim.sub (hq_lim.congr' (eventually_nhdsWithin_of_forall hcongr)))
  · have hu'_lim : Tendsto u' (𝓝[Ioo a b] a) (𝓝 (u' a)) :=
      (hu.continuousOn_right a ha_mem).mono_left (nhdsWithin_mono a Ioo_subset_Icc_self)
    have hu_lim : Tendsto u (𝓝[Ioo a b] a) (𝓝 (u a)) :=
      (hu.continuousOn_left a ha_mem).mono_left (nhdsWithin_mono a Ioo_subset_Icc_self)
    have hv_sq : Tendsto (fun t ↦ v t ^ 2) (𝓝[Ioo a b] a) (𝓝 (v a ^ 2)) :=
      ((hv.continuousOn_left a ha_mem).pow 2).mono_left (nhdsWithin_mono a Ioo_subset_Icc_self)
    have hlim_a : Tendsto (fun t ↦ v t * v' t - (u' t / u t) * v t ^ 2) (𝓝[Ioo a b] a)
        (𝓝 (v a * v' a - (u' a / u a) * v a ^ 2)) :=
      hv_lim.sub ((hu'_lim.div hu_lim hua).mul hv_sq)
    have hzero : v a * v' a - (u' a / u a) * v a ^ 2 = 0 := by
      field_simp [hua]
      linear_combination v a * hdet
    rwa [hzero] at hlim_a

private lemma tendsto_picone_right_zero
    {w₁ q₁ w₂ q₂ u u' v v' : ℝ → ℝ} {lam₁ lam₂ γ δ a b : ℝ}
    (hab : a < b) (hu : IsWeightedSLSolOn w₁ q₁ lam₁ a b u u')
    (hv : IsWeightedSLSolOn w₂ q₂ lam₂ a b v v')
    (hbc_u : HasSeparatedBC u u' a b γ δ) (hbc_v : HasSeparatedBC v v' a b γ δ)
    (hu_nontriv : u b ≠ 0 ∨ u' b ≠ 0) :
    Tendsto (fun t ↦ v t * v' t - (u' t / u t) * v t ^ 2) (𝓝[Ioo a b] b) (𝓝 0) := by
  have hb_mem : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  have hv_lim : Tendsto (fun t ↦ v t * v' t) (𝓝[Ioo a b] b) (𝓝 (v b * v' b)) :=
    ((hv.continuousOn_left b hb_mem).mul (hv.continuousOn_right b hb_mem)).mono_left
      (nhdsWithin_mono b Ioo_subset_Icc_self)
  have hdet : u b * v' b - u' b * v b = 0 := det_eq_zero_of_bc hbc_u.2 hbc_v.2
  by_cases hub : u b = 0
  · have hu'b_ne : u' b ≠ 0 := hu_nontriv.resolve_left (not_not.mpr hub)
    have hvb : v b = 0 := by
      rw [hub, zero_mul, zero_sub, neg_eq_zero] at hdet
      exact (mul_eq_zero.mp hdet).resolve_left hu'b_ne
    have hvv'_lim : Tendsto (fun t ↦ v t * v' t) (𝓝[Ioo a b] b) (𝓝 0) := by
      simpa only [hvb, zero_mul] using hv_lim
    have hsu : Tendsto (slope u b) (𝓝[Ioo a b] b) (𝓝 (u' b)) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp (hu.hasDerivWithinAt_left hb_mem)).mono_left
        (nhdsWithin_mono b fun t ht ↦ ⟨Ioo_subset_Icc_self ht, ht.2.ne⟩)
    have hsv : Tendsto (slope v b) (𝓝[Ioo a b] b) (𝓝 (v' b)) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp (hv.hasDerivWithinAt_left hb_mem)).mono_left
        (nhdsWithin_mono b fun t ht ↦ ⟨Ioo_subset_Icc_self ht, ht.2.ne⟩)
    have hu'_lim : Tendsto u' (𝓝[Ioo a b] b) (𝓝 (u' b)) :=
      (hu.continuousOn_right b hb_mem).mono_left (nhdsWithin_mono b Ioo_subset_Icc_self)
    have htb : Tendsto (fun t ↦ t - b) (𝓝[Ioo a b] b) (𝓝 0) := by
      simpa only [sub_self] using
        tendsto_nhdsWithin_of_tendsto_nhds ((continuous_sub_right b).tendsto b)
    have hq_lim : Tendsto (fun t ↦ u' t * (slope v b t ^ 2 / slope u b t) * (t - b))
        (𝓝[Ioo a b] b) (𝓝 0) := by
      have hbase : Tendsto (fun t ↦ u' t * (slope v b t ^ 2 / slope u b t) * (t - b))
          (𝓝[Ioo a b] b) (𝓝 (u' b * (v' b ^ 2 / u' b) * 0)) :=
        (hu'_lim.mul ((hsv.pow 2).div hsu hu'b_ne)).mul htb
      simpa only [mul_zero] using hbase
    have hcongr : ∀ t ∈ Ioo a b,
        u' t * (slope v b t ^ 2 / slope u b t) * (t - b) = (u' t / u t) * v t ^ 2 := fun t ht ↦ by
      have htb_ne : t - b ≠ 0 := sub_ne_zero.mpr ht.2.ne
      simp only [slope_def_field, hub, hvb, sub_zero]
      field_simp [htb_ne]
    exact (sub_zero (0 : ℝ) ▸ hvv'_lim.sub (hq_lim.congr' (eventually_nhdsWithin_of_forall hcongr)))
  · have hu'_lim : Tendsto u' (𝓝[Ioo a b] b) (𝓝 (u' b)) :=
      (hu.continuousOn_right b hb_mem).mono_left (nhdsWithin_mono b Ioo_subset_Icc_self)
    have hu_lim : Tendsto u (𝓝[Ioo a b] b) (𝓝 (u b)) :=
      (hu.continuousOn_left b hb_mem).mono_left (nhdsWithin_mono b Ioo_subset_Icc_self)
    have hv_sq : Tendsto (fun t ↦ v t ^ 2) (𝓝[Ioo a b] b) (𝓝 (v b ^ 2)) :=
      ((hv.continuousOn_left b hb_mem).pow 2).mono_left (nhdsWithin_mono b Ioo_subset_Icc_self)
    have hlim_b : Tendsto (fun t ↦ v t * v' t - (u' t / u t) * v t ^ 2) (𝓝[Ioo a b] b)
        (𝓝 (v b * v' b - (u' b / u b) * v b ^ 2)) :=
      hv_lim.sub ((hu'_lim.div hu_lim hub).mul hv_sq)
    have hzero : v b * v' b - (u' b / u b) * v b ^ 2 = 0 := by
      field_simp [hub]
      linear_combination v b * hdet
    rwa [hzero] at hlim_b

private lemma endpoint_nontriv_of_interior_ne_zero
    {w q u u' : ℝ → ℝ} {lam a b x₀ : ℝ}
    (hab : a < b) (hu : IsWeightedSLSolOn w q lam a b u u')
    (hpt : x₀ ∈ Icc a b) (hu_ne : ∃ x ∈ Ioo a b, u x ≠ 0) :
    u x₀ ≠ 0 ∨ u' x₀ ≠ 0 := by
  by_contra! hboth
  obtain ⟨x, hx, hux⟩ := hu_ne
  exact hux ((eqOn_of_isWeightedSLSolOn hu
    (isWeightedSLSolOn_zero hab.le hu.integrableOn_weight hu.integrableOn_potential)
    hpt hboth.1 hboth.2).1 (Ioo_subset_Icc_self hx))

private lemma tendsto_picone_rhs
    {w₁ q₁ w₂ q₂ u u' v v' : ℝ → ℝ} {lam₁ lam₂ γ δ a b : ℝ}
    (hab : a < b) (hu : IsWeightedSLSolOn w₁ q₁ lam₁ a b u u')
    (hv : IsWeightedSLSolOn w₂ q₂ lam₂ a b v v')
    (hbc_u : HasSeparatedBC u u' a b γ δ) (hbc_v : HasSeparatedBC v v' a b γ δ)
    (hu_ne : ∀ x ∈ Ioo a b, u x ≠ 0) :
    Tendsto (fun ε ↦
        (v (b - ε) * v' (b - ε) - (u' (b - ε) / u (b - ε)) * v (b - ε) ^ 2) -
          (v (a + ε) * v' (a + ε) - (u' (a + ε) / u (a + ε)) * v (a + ε) ^ 2) +
          ∫ x in (a + ε)..(b - ε), ((q₁ x - lam₁ * w₁ x) - (q₂ x - lam₂ * w₂ x)) * v x ^ 2)
      (𝓝[>] 0)
      (𝓝 (∫ x in Icc a b, ((q₁ x - lam₁ * w₁ x) - (q₂ x - lam₂ * w₂ x)) * v x ^ 2)) := by
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hu_nontriv_pt : ∃ x ∈ Ioo a b, u x ≠ 0 := ⟨(a + b) / 2, hmid, hu_ne _ hmid⟩
  have ha_nt := endpoint_nontriv_of_interior_ne_zero hab hu (left_mem_Icc.mpr hab.le) hu_nontriv_pt
  have hb_nt := endpoint_nontriv_of_interior_ne_zero hab hu (right_mem_Icc.mpr hab.le) hu_nontriv_pt
  have hleft_tend : Tendsto (fun ε ↦ a + ε) (𝓝[>] 0) (𝓝[Ioo a b] a) := by
    have hcont : Continuous (fun ε ↦ a + ε) := continuous_const.add continuous_id
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa only [add_zero] using hcont.tendsto 0), ?_⟩
    rw [eventually_nhdsWithin_iff]
    refine Filter.Eventually.mono (Iio_mem_nhds (sub_pos.mpr hab)) fun ε hε hε0 ↦ ?_
    exact ⟨by linarith [mem_Ioi.mp hε0], by linarith [mem_Iio.mp hε]⟩
  have hright_tend : Tendsto (fun ε ↦ b - ε) (𝓝[>] 0) (𝓝[Ioo a b] b) := by
    have hcont : Continuous (fun ε ↦ b - ε) := continuous_const.sub continuous_id
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa only [sub_zero] using hcont.tendsto 0), ?_⟩
    rw [eventually_nhdsWithin_iff]
    refine Filter.Eventually.mono (Iio_mem_nhds (sub_pos.mpr hab)) fun ε hε hε0 ↦ ?_
    exact ⟨by linarith [mem_Iio.mp hε], by linarith [mem_Ioi.mp hε0]⟩
  have hPa : Tendsto (fun ε ↦ v (a + ε) * v' (a + ε) - (u' (a + ε) / u (a + ε)) * v (a + ε) ^ 2)
      (𝓝[>] 0) (𝓝 0) :=
    (tendsto_picone_left_zero hab hu hv hbc_u hbc_v ha_nt).comp hleft_tend
  have hPb : Tendsto (fun ε ↦ v (b - ε) * v' (b - ε) - (u' (b - ε) / u (b - ε)) * v (b - ε) ^ 2)
      (𝓝[>] 0) (𝓝 0) :=
    (tendsto_picone_right_zero hab hu hv hbc_u hbc_v hb_nt).comp hright_tend
  let g : ℝ → ℝ := fun x ↦ ((q₁ x - lam₁ * w₁ x) - (q₂ x - lam₂ * w₂ x)) * v x ^ 2
  have hg_int : IntegrableOn g (Icc a b) := integrableOn_mul_continuousOn_Icc_pic
    ((hu.integrableOn_potential.sub (hu.integrableOn_weight.const_mul lam₁)).sub
      (hv.integrableOn_potential.sub (hv.integrableOn_weight.const_mul lam₂)))
    (hv.continuousOn_left.pow 2)
  have hg_iv : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hg_int
  have hF_cont : ContinuousOn (fun t ↦ ∫ x in a..t, g x) (Icc a b) :=
    uIcc_of_le hab.le ▸ (hg_iv.absolutelyContinuousOnInterval_intervalIntegral'
      left_mem_uIcc).continuousOn
  have hFa : Tendsto (fun ε ↦ ∫ x in a..(a + ε), g x) (𝓝[>] 0) (𝓝 0) := by
    have h0 : (∫ x in a..a, g x) = 0 := intervalIntegral.integral_same
    have ht : Tendsto (fun ε ↦ ∫ x in a..(a + ε), g x) (𝓝[>] 0) (𝓝 (∫ x in a..a, g x)) :=
      (hF_cont a (left_mem_Icc.mpr hab.le)).tendsto.comp
        (hleft_tend.mono_right (nhdsWithin_mono a Ioo_subset_Icc_self))
    rwa [h0] at ht
  have hFb : Tendsto (fun ε ↦ ∫ x in a..(b - ε), g x) (𝓝[>] 0) (𝓝 (∫ x in Icc a b, g x)) := by
    have heq : ∫ x in a..b, g x = ∫ x in Icc a b, g x := by
      rw [intervalIntegral.integral_of_le hab.le, integral_Icc_eq_integral_Ioc]
    rw [← heq]
    exact (hF_cont b (right_mem_Icc.mpr hab.le)).tendsto.comp
      (hright_tend.mono_right (nhdsWithin_mono b Ioo_subset_Icc_self))
  have hint_ev : (fun ε ↦ ∫ x in (a + ε)..(b - ε), g x) =ᶠ[𝓝[>] 0]
      fun ε ↦ (∫ x in a..(b - ε), g x) - ∫ x in a..(a + ε), g x := by
    change ∀ᶠ ε in 𝓝[>] 0,
      ∫ x in (a + ε)..(b - ε), g x = (∫ x in a..(b - ε), g x) - ∫ x in a..(a + ε), g x
    rw [eventually_nhdsWithin_iff]
    refine Filter.Eventually.mono (Iio_mem_nhds (sub_pos.mpr hab)) fun ε hε hε0 ↦ ?_
    have hae : a + ε ∈ Icc a b := ⟨by linarith [mem_Ioi.mp hε0], by linarith [mem_Iio.mp hε]⟩
    have hbe : b - ε ∈ Icc a b := ⟨by linarith [mem_Iio.mp hε], by linarith [mem_Ioi.mp hε0]⟩
    have h1 := hg_iv.mono_set (uIcc_of_le hae.1 ▸ uIcc_of_le hab.le ▸ Icc_subset_Icc_right hae.2)
    have h2 := hg_iv.mono_set (uIcc_of_le hbe.1 ▸ uIcc_of_le hab.le ▸ Icc_subset_Icc_right hbe.2)
    exact (intervalIntegral.integral_interval_sub_left h2 h1).symm
  have hint_tend : Tendsto (fun ε ↦ ∫ x in (a + ε)..(b - ε), g x) (𝓝[>] 0)
      (𝓝 (∫ x in Icc a b, g x)) := by
    refine Tendsto.congr' hint_ev.symm ?_
    simpa only [sub_zero] using hFb.sub hFa
  simpa only [sub_zero, zero_add] using (hPb.sub hPa).add hint_tend

/-- **Picone–Rayleigh ground-state inequality**: for any weighted separated-BC solutions `(u, u')`
and `(v, v')` with `u` nonvanishing on `Ioo a b`,
`0 ≤ ∫ x in Icc a b, ((q₁ x - lam₁ * w₁ x) - (q₂ x - lam₂ * w₂ x)) * v x ^ 2`. -/
theorem picone_rayleigh_nonneg_of_separatedBC
    {w₁ q₁ w₂ q₂ u u' v v' : ℝ → ℝ} {lam₁ lam₂ γ δ a b : ℝ}
    (hab : a < b) (hu : IsWeightedSLSolOn w₁ q₁ lam₁ a b u u')
    (hv : IsWeightedSLSolOn w₂ q₂ lam₂ a b v v')
    (hbc_u : HasSeparatedBC u u' a b γ δ) (hbc_v : HasSeparatedBC v v' a b γ δ)
    (hu_ne : ∀ x ∈ Ioo a b, u x ≠ 0) :
    0 ≤ ∫ x in Icc a b, ((q₁ x - lam₁ * w₁ x) - (q₂ x - lam₂ * w₂ x)) * v x ^ 2 := by
  have hnonneg : ∀ᶠ ε in 𝓝[>] 0,
      0 ≤ (v (b - ε) * v' (b - ε) - (u' (b - ε) / u (b - ε)) * v (b - ε) ^ 2) -
        (v (a + ε) * v' (a + ε) - (u' (a + ε) / u (a + ε)) * v (a + ε) ^ 2) +
        ∫ x in (a + ε)..(b - ε), ((q₁ x - lam₁ * w₁ x) - (q₂ x - lam₂ * w₂ x)) * v x ^ 2 := by
    rw [eventually_nhdsWithin_iff]
    refine Filter.Eventually.mono (Iio_mem_nhds (half_pos (sub_pos.mpr hab))) fun ε hε hε0 ↦ ?_
    have hε_pos : 0 < ε := mem_Ioi.mp hε0
    have hε_lt : ε < (b - a) / 2 := mem_Iio.mp hε
    have hac : a + ε ∈ Icc a b := ⟨by linarith, by linarith⟩
    have hbd : b - ε ∈ Icc a b := ⟨by linarith, by linarith⟩
    have hle : a + ε ≤ b - ε := by linarith
    have hu_sub : ∀ x ∈ Icc (a + ε) (b - ε), u x ≠ 0 := fun x hx ↦
      hu_ne x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [← picone_identity_weighted_sl hu hv hac hbd hle hu_sub]
    exact intervalIntegral.integral_nonneg hle fun _ _ ↦ sq_nonneg _
  exact ge_of_tendsto (tendsto_picone_rhs hab hu hv hbc_u hbc_v hu_ne) hnonneg

/-- **Picone–Rayleigh equality characterization**: if `u` and `v` both do not vanish on `(a, b)`,
satisfy the same separated boundary conditions `(γ, δ)`, and attain equality
`∫ x in Icc a b, ((q₁ x - lam₁ * w₁ x) - (q₂ x - lam₂ * w₂ x)) * v x ^ 2 = 0`, then `v` is a
scalar multiple of `u` on `Icc a b` and `q₁ - lam₁ * w₁ =ᵐ q₂ - lam₂ * w₂` on `Icc a b`. -/
theorem picone_ae_eq_of_separatedBC_rayleigh_eq
    {w₁ q₁ w₂ q₂ u u' v v' : ℝ → ℝ} {lam₁ lam₂ γ δ a b : ℝ}
    (hab : a < b) (hu : IsWeightedSLSolOn w₁ q₁ lam₁ a b u u')
    (hv : IsWeightedSLSolOn w₂ q₂ lam₂ a b v v')
    (hbc_u : HasSeparatedBC u u' a b γ δ) (hbc_v : HasSeparatedBC v v' a b γ δ)
    (hu_ne : ∀ x ∈ Ioo a b, u x ≠ 0) (hv_ne : ∀ x ∈ Ioo a b, v x ≠ 0)
    (heq : ∫ x in Icc a b, ((q₁ x - lam₁ * w₁ x) - (q₂ x - lam₂ * w₂ x)) * v x ^ 2 = 0) :
    (∃ k : ℝ, EqOn v (fun x ↦ k * u x) (Icc a b)) ∧
      (fun x ↦ q₁ x - lam₁ * w₁ x) =ᵐ[volume.restrict (Icc a b)]
        fun x ↦ q₂ x - lam₂ * w₂ x := by
  have hzero_cd : ∀ {c d : ℝ}, a < c → c < d → d < b →
      ∀ x ∈ Icc c d, v' x - (u' x / u x) * v x = 0 := by
    intro c d hac hcd hdb
    let F : ℝ → ℝ := fun x ↦ (v' x - (u' x / u x) * v x) ^ 2
    have hsub_ab : Icc c d ⊆ Icc a b := Icc_subset_Icc hac.le hdb.le
    have hu_cd : ∀ x ∈ Icc c d, u x ≠ 0 := fun x hx ↦
      hu_ne x ⟨hac.trans_le hx.1, hx.2.trans_lt hdb⟩
    have hF_cont : ContinuousOn F (Icc c d) :=
      ((hv.continuousOn_right.mono hsub_ab).sub
        (((hu.continuousOn_right.mono hsub_ab).div
          (hu.continuousOn_left.mono hsub_ab) hu_cd).mul
          (hv.continuousOn_left.mono hsub_ab))).pow 2
    have hF_le : ∀ᶠ ε in 𝓝[>] 0, ∫ x in c..d, F x ≤
        (v (b - ε) * v' (b - ε) - (u' (b - ε) / u (b - ε)) * v (b - ε) ^ 2) -
          (v (a + ε) * v' (a + ε) - (u' (a + ε) / u (a + ε)) * v (a + ε) ^ 2) +
          ∫ x in (a + ε)..(b - ε), ((q₁ x - lam₁ * w₁ x) - (q₂ x - lam₂ * w₂ x)) * v x ^ 2 := by
      let δ₀ := min (c - a) (b - d)
      have hδ₀_pos : 0 < δ₀ := lt_min (sub_pos.mpr hac) (sub_pos.mpr hdb)
      rw [eventually_nhdsWithin_iff]
      refine Filter.Eventually.mono (Iio_mem_nhds hδ₀_pos) fun ε hε hε0 ↦ ?_
      have hε_pos : 0 < ε := mem_Ioi.mp hε0
      have hε_lt : ε < δ₀ := mem_Iio.mp hε
      have hae_le_c : a + ε ≤ c := by linarith [hε_lt.trans_le (min_le_left (c - a) (b - d))]
      have hd_le_be : d ≤ b - ε := by linarith [hε_lt.trans_le (min_le_right (c - a) (b - d))]
      have hac' : a + ε ∈ Icc a b := ⟨by linarith, by linarith⟩
      have hbe' : b - ε ∈ Icc a b := ⟨by linarith, by linarith⟩
      have hae_be : a + ε ≤ b - ε := hae_le_c.trans (hcd.le.trans hd_le_be)
      have hu_sub : ∀ x ∈ Icc (a + ε) (b - ε), u x ≠ 0 := fun x hx ↦
        hu_ne x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [← picone_identity_weighted_sl hu hv hac' hbe' hae_be hu_sub]
      have hF_sub_cont : ContinuousOn F (Icc (a + ε) (b - ε)) :=
        ((hv.continuousOn_right.mono (Icc_subset_Icc hac'.1 hbe'.2)).sub
          (((hu.continuousOn_right.mono (Icc_subset_Icc hac'.1 hbe'.2)).div
            (hu.continuousOn_left.mono (Icc_subset_Icc hac'.1 hbe'.2)) hu_sub).mul
            (hv.continuousOn_left.mono (Icc_subset_Icc hac'.1 hbe'.2)))).pow 2
      have hF_iv : IntervalIntegrable F volume (a + ε) (b - ε) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hae_be).mpr hF_sub_cont.integrableOn_Icc
      exact intervalIntegral.integral_mono_interval hae_le_c hcd.le hd_le_be
        (Eventually.of_forall fun _ ↦ sq_nonneg _) hF_iv
    have hF_int_le : ∫ x in c..d, F x ≤ 0 := by
      have htend := tendsto_picone_rhs hab hu hv hbc_u hbc_v hu_ne
      rw [heq] at htend
      exact ge_of_tendsto htend hF_le
    have hF_int_eq0 : ∫ x in c..d, F x = 0 :=
      le_antisymm hF_int_le (intervalIntegral.integral_nonneg hcd.le fun _ _ ↦ sq_nonneg _)
    have hF_zero_set := continuousOn_eq_zero_of_intervalIntegral_eq_zero hcd hF_cont
      (fun _ _ ↦ sq_nonneg _) hF_int_eq0
    exact fun x hx ↦ sq_eq_zero_iff.mp (hF_zero_set x hx)
  have hioo_eq : ∀ x ∈ Ioo a b, v' x - (u' x / u x) * v x = 0 := fun x hx ↦
    hzero_cd (c := (a + x) / 2) (d := (x + b) / 2) (by linarith [hx.1])
      (by linarith [hx.1, hx.2]) (by linarith [hx.2]) x
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let x₀ : ℝ := (a + b) / 2
  have hx₀_ioo : x₀ ∈ Ioo a b := by dsimp only [x₀]; exact ⟨by linarith, by linarith⟩
  let k : ℝ := v x₀ / u x₀
  have hv_ku_ioo : EqOn v (fun x ↦ k * u x) (Ioo a b) := by
    intro x hx
    have hconst : v x / u x = v x₀ / u x₀ := by
      have hdiff : ∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ v s / u s) 0 t := fun t ht ↦ by
        have hnhds : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
        have htab : t ∈ Icc a b := Ioo_subset_Icc_self ht
        have hdu := (hu.hasDerivWithinAt_left htab).hasDerivAt hnhds
        have hdv := (hv.hasDerivWithinAt_left htab).hasDerivAt hnhds
        have hzt' : v' t * u t - u' t * v t = 0 := by
          have hzt := hioo_eq t ht
          field_simp [hu_ne t ht] at hzt
          simpa only [mul_zero] using hzt
        refine (hdv.div hdu (hu_ne t ht)).congr_deriv ?_
        field_simp [hu_ne t ht]
        linear_combination hzt'
      rcases lt_trichotomy x₀ x with hlt | rfl | hgt
      · have hcont : ContinuousOn (fun s ↦ v s / u s) (Icc x₀ x) := fun t ht ↦
          ((hdiff t ⟨hx₀_ioo.1.trans_le ht.1, ht.2.trans_lt hx.2⟩).continuousAt).continuousWithinAt
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ v s / u s)
          (fun _ ↦ 0) hlt hcont fun t ht ↦
          hdiff t ⟨hx₀_ioo.1.trans_le ht.1.le, ht.2.le.trans_lt hx.2⟩
        rw [eq_comm, div_eq_zero_iff] at hslope
        exact sub_eq_zero.mp (hslope.resolve_right (sub_ne_zero.mpr hlt.ne'))
      · rfl
      · have hcont : ContinuousOn (fun s ↦ v s / u s) (Icc x x₀) := fun t ht ↦
          ((hdiff t ⟨hx.1.trans_le ht.1, ht.2.trans_lt hx₀_ioo.2⟩).continuousAt).continuousWithinAt
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ v s / u s)
          (fun _ ↦ 0) hgt hcont fun t ht ↦
          hdiff t ⟨hx.1.trans_le ht.1.le, ht.2.le.trans_lt hx₀_ioo.2⟩
        rw [eq_comm, div_eq_zero_iff] at hslope
        exact (sub_eq_zero.mp (hslope.resolve_right (sub_ne_zero.mpr hgt.ne'))).symm
    have hux := hu_ne x hx
    dsimp only [k]; rw [← hconst]; field_simp [hux]
  have hv_ku_icc : EqOn v (fun x ↦ k * u x) (Icc a b) :=
    continuousOn_eqOn_Icc_of_eqOn_Ioo hab hv.continuousOn_left (hu.continuousOn_left.const_mul k)
      hv_ku_ioo
  have hv'_ku'_ioo : EqOn v' (fun x ↦ k * u' x) (Ioo a b) := fun x hx ↦ by
    have hnhds : Icc a b ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hx_ab : x ∈ Icc a b := Ioo_subset_Icc_self hx
    have hdu := (hu.hasDerivWithinAt_left hx_ab).hasDerivAt hnhds
    have hdv := (hv.hasDerivWithinAt_left hx_ab).hasDerivAt hnhds
    have hev : (fun t ↦ k * u t) =ᶠ[𝓝 x] v := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      exact (hv_ku_ioo ht).symm
    have hdv2 := (hdu.const_mul k).congr_of_eventuallyEq hev.symm
    exact hdv.deriv.symm.trans hdv2.deriv
  have hv'_ku'_icc : EqOn v' (fun x ↦ k * u' x) (Icc a b) :=
    continuousOn_eqOn_Icc_of_eqOn_Ioo hab hv.continuousOn_right
      (hu.continuousOn_right.const_mul k) hv'_ku'_ioo
  refine ⟨⟨k, hv_ku_icc⟩, ?_⟩
  let D : ℝ → ℝ := fun x ↦ ((q₁ x - lam₁ * w₁ x) - (q₂ x - lam₂ * w₂ x)) * v x
  have hD_int : IntegrableOn D (Icc a b) := integrableOn_mul_continuousOn_Icc_pic
    ((hu.integrableOn_potential.sub (hu.integrableOn_weight.const_mul lam₁)).sub
      (hv.integrableOn_potential.sub (hv.integrableOn_weight.const_mul lam₂)))
    hv.continuousOn_left
  have hD_iv : IntervalIntegrable D volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hD_int
  have hint_zero : ∀ x ∈ Icc a b, ∫ t in a..x, D t = 0 := fun x hx ↦ by
    have h1 := hu.2.2.2.2.2.2 x hx
    have h2 := hv.2.2.2.2.2.2 x hx
    have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab.le
    have hx_v' : v' x = k * u' x := hv'_ku'_icc hx
    have ha_v' : v' a = k * u' a := hv'_ku'_icc ha_mem
    have hmul_int : (∫ t in a..x, (q₁ t - lam₁ * w₁ t) * v t) =
        k * ∫ t in a..x, (q₁ t - lam₁ * w₁ t) * u t := by
      have hsub_u : IntervalIntegrable (fun t ↦ (q₁ t - lam₁ * w₁ t) * u t) volume a x :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
          ((integrableOn_mul_continuousOn_Icc_pic
            (hu.integrableOn_potential.sub (hu.integrableOn_weight.const_mul lam₁))
            hu.continuousOn_left).mono_set (Icc_subset_Icc_right hx.2))
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      have ht_icc : t ∈ Icc a b :=
        ⟨(uIoc_of_le hx.1 ▸ ht).1.le, (uIoc_of_le hx.1 ▸ ht).2.trans hx.2⟩
      rw [hv_ku_icc ht_icc]; ring
    have hD_rew : ∫ t in a..x, D t = (∫ t in a..x, (q₁ t - lam₁ * w₁ t) * v t) -
        ∫ t in a..x, (q₂ t - lam₂ * w₂ t) * v t := by
      have h1_iv : IntervalIntegrable (fun t ↦ (q₁ t - lam₁ * w₁ t) * v t) volume a x :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
          ((integrableOn_mul_continuousOn_Icc_pic
            (hu.integrableOn_potential.sub (hu.integrableOn_weight.const_mul lam₁))
            hv.continuousOn_left).mono_set (Icc_subset_Icc_right hx.2))
      have h2_iv : IntervalIntegrable (fun t ↦ (q₂ t - lam₂ * w₂ t) * v t) volume a x :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
          ((integrableOn_mul_continuousOn_Icc_pic
            (hv.integrableOn_potential.sub (hv.integrableOn_weight.const_mul lam₂))
            hv.continuousOn_left).mono_set (Icc_subset_Icc_right hx.2))
      rw [← intervalIntegral.integral_sub h1_iv h2_iv]
      refine intervalIntegral.integral_congr fun t _ ↦ by dsimp only [D]; ring
    rw [hD_rew, hmul_int]
    linear_combination -(k * h1) + h2 - hx_v' + ha_v'
  have hD_ae' : ∀ᵐ x ∂volume.restrict (Ioo a b), D x = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hD_iv.ae_hasDerivAt_integral] with x hx_int hx_oo
    have hx_ab : x ∈ Icc a b := Ioo_subset_Icc_self hx_oo
    have hd1 : HasDerivAt (fun t ↦ ∫ s in a..t, D s) (D x) x :=
      hx_int (uIcc_of_le hab.le ▸ hx_ab) a left_mem_uIcc
    have hev : (fun t ↦ ∫ s in a..t, D s) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Icc_mem_nhds hx_oo.1 hx_oo.2] with t ht
      exact hint_zero t ht
    have hd2 : HasDerivAt (fun t ↦ ∫ s in a..t, D s) 0 x :=
      (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
    exact hd1.unique hd2
  have hD_ae : ∀ᵐ x ∂volume.restrict (Icc a b), D x = 0 := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have hv_ne_ae : ∀ᵐ x ∂volume.restrict (Icc a b), v x ≠ 0 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall hv_ne
  filter_upwards [hD_ae, hv_ne_ae] with x hx_D hx_v
  exact sub_eq_zero.mp ((mul_eq_zero.mp hx_D).resolve_right hx_v)

end PiconeCore

/-! ### 2. Ground-State Uniqueness and Sharp Essential Potential Bounds -/

section GroundUniquenessAndBounds

/-- **Ground-mode Rayleigh inequality** for `ODE.slSeparatedEigenvalue` and
`ODE.slSeparatedEigenfun`: for `n = 0` modes with the same separated boundary conditions `(γ, δ)`,
`0 ≤ ∫ x in Icc a b, ((q₁ x - λ₁ * w₁ x) - (q₂ x - λ₂ * w₂ x)) * φ₀₂ x ^ 2`. -/
theorem slSeparatedEigenvalue_zero_rayleigh_le
    {w₁ q₁ w₂ q₂ : ℝ → ℝ} {γ δ a b c₁ c₂ : ℝ}
    (hab : a < b) (hw₁ : IntegrableOn w₁ (Icc a b)) (hq₁ : IntegrableOn q₁ (Icc a b))
    (hw₂ : IntegrableOn w₂ (Icc a b)) (hq₂ : IntegrableOn q₂ (Icc a b))
    (hc₁ : 0 < c₁) (hw₁_lb : ∀ᵐ t ∂volume.restrict (Icc a b), c₁ ≤ w₁ t)
    (hc₂ : 0 < c₂) (hw₂_lb : ∀ᵐ t ∂volume.restrict (Icc a b), c₂ ≤ w₂ t)
    (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi) :
    0 ≤ ∫ x in Icc a b,
      ((q₁ x - slSeparatedEigenvalue w₁ q₁ γ δ a b 0 * w₁ x) -
        (q₂ x - slSeparatedEigenvalue w₂ q₂ γ δ a b 0 * w₂ x)) *
        slSeparatedEigenfun w₂ q₂ γ δ a b 0 x ^ 2 :=
  picone_rayleigh_nonneg_of_separatedBC hab
    (isWeightedSLSolOn_slSeparatedEigenfun hab hw₁ hq₁)
    (isWeightedSLSolOn_slSeparatedEigenfun hab hw₂ hq₂)
    (hasSeparatedBC_slSeparatedEigenfun hab hw₁ hq₁ hc₁ hw₁_lb hγ hδ)
    (hasSeparatedBC_slSeparatedEigenfun hab hw₂ hq₂ hc₂ hw₂_lb hγ hδ)
    fun _ hx ↦ slSeparatedEigenfun_zero_neg_of_mem_Ioo hab hw₁ hq₁ hc₁ hw₁_lb hγ hδ hx

/-- **Rayleigh-equality ground-mode uniqueness** (unifying Yurko 2013 for `L(q, γ, δ)` and
weighted vibrating-string Ambarzumyan uniqueness): if the Rayleigh difference against the
comparison ground eigenfunction `φ₀₂` vanishes, then
`q₁ - λ₁ * w₁ =ᵐ q₂ - λ₂ * w₂` on `Icc a b`. -/
theorem ae_eq_of_slSeparatedEigenvalue_zero_rayleigh_eq
    {w₁ q₁ w₂ q₂ : ℝ → ℝ} {γ δ a b c₁ c₂ : ℝ}
    (hab : a < b) (hw₁ : IntegrableOn w₁ (Icc a b)) (hq₁ : IntegrableOn q₁ (Icc a b))
    (hw₂ : IntegrableOn w₂ (Icc a b)) (hq₂ : IntegrableOn q₂ (Icc a b))
    (hc₁ : 0 < c₁) (hw₁_lb : ∀ᵐ t ∂volume.restrict (Icc a b), c₁ ≤ w₁ t)
    (hc₂ : 0 < c₂) (hw₂_lb : ∀ᵐ t ∂volume.restrict (Icc a b), c₂ ≤ w₂ t)
    (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi)
    (heq : ∫ x in Icc a b,
      ((q₁ x - slSeparatedEigenvalue w₁ q₁ γ δ a b 0 * w₁ x) -
        (q₂ x - slSeparatedEigenvalue w₂ q₂ γ δ a b 0 * w₂ x)) *
        slSeparatedEigenfun w₂ q₂ γ δ a b 0 x ^ 2 = 0) :
    (fun x ↦ q₁ x - slSeparatedEigenvalue w₁ q₁ γ δ a b 0 * w₁ x)
      =ᵐ[volume.restrict (Icc a b)]
      fun x ↦ q₂ x - slSeparatedEigenvalue w₂ q₂ γ δ a b 0 * w₂ x :=
  (picone_ae_eq_of_separatedBC_rayleigh_eq hab
    (isWeightedSLSolOn_slSeparatedEigenfun hab hw₁ hq₁)
    (isWeightedSLSolOn_slSeparatedEigenfun hab hw₂ hq₂)
    (hasSeparatedBC_slSeparatedEigenfun hab hw₁ hq₁ hc₁ hw₁_lb hγ hδ)
    (hasSeparatedBC_slSeparatedEigenfun hab hw₂ hq₂ hc₂ hw₂_lb hγ hδ)
    (fun _ hx ↦ slSeparatedEigenfun_zero_neg_of_mem_Ioo hab hw₁ hq₁ hc₁ hw₁_lb hγ hδ hx)
    (fun _ hx ↦ slSeparatedEigenfun_zero_neg_of_mem_Ioo hab hw₂ hq₂ hc₂ hw₂_lb hγ hδ hx)
    heq).2

/-- **Constant-sign Green–Lagrange ground-mode uniqueness** (unifying Ashrafyan 2018 and
extremal-ratio string uniqueness): if `(q₁ - λ₁ * w₁) - (q₂ - λ₂ * w₂)` has constant sign
(`≥ 0` a.e. or `≤ 0` a.e.) on `Icc a b`, then `q₁ - λ₁ * w₁ =ᵐ q₂ - λ₂ * w₂` on `Icc a b`. -/
theorem ae_eq_of_slSeparatedEigenvalue_zero_const_sign
    {w₁ q₁ w₂ q₂ : ℝ → ℝ} {γ δ a b c₁ c₂ : ℝ}
    (hab : a < b) (hw₁ : IntegrableOn w₁ (Icc a b)) (hq₁ : IntegrableOn q₁ (Icc a b))
    (hw₂ : IntegrableOn w₂ (Icc a b)) (hq₂ : IntegrableOn q₂ (Icc a b))
    (hc₁ : 0 < c₁) (hw₁_lb : ∀ᵐ t ∂volume.restrict (Icc a b), c₁ ≤ w₁ t)
    (hc₂ : 0 < c₂) (hw₂_lb : ∀ᵐ t ∂volume.restrict (Icc a b), c₂ ≤ w₂ t)
    (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi)
    (hsign :
      (fun x ↦ q₂ x - slSeparatedEigenvalue w₂ q₂ γ δ a b 0 * w₂ x)
        ≤ᵐ[volume.restrict (Icc a b)]
        (fun x ↦ q₁ x - slSeparatedEigenvalue w₁ q₁ γ δ a b 0 * w₁ x) ∨
      (fun x ↦ q₁ x - slSeparatedEigenvalue w₁ q₁ γ δ a b 0 * w₁ x)
        ≤ᵐ[volume.restrict (Icc a b)]
        fun x ↦ q₂ x - slSeparatedEigenvalue w₂ q₂ γ δ a b 0 * w₂ x) :
    (fun x ↦ q₁ x - slSeparatedEigenvalue w₁ q₁ γ δ a b 0 * w₁ x)
      =ᵐ[volume.restrict (Icc a b)]
      fun x ↦ q₂ x - slSeparatedEigenvalue w₂ q₂ γ δ a b 0 * w₂ x := by
  let u := slSeparatedEigenfun w₁ q₁ γ δ a b 0
  let v := slSeparatedEigenfun w₂ q₂ γ δ a b 0
  let lam₁ := slSeparatedEigenvalue w₁ q₁ γ δ a b 0
  let lam₂ := slSeparatedEigenvalue w₂ q₂ γ δ a b 0
  have hu := isWeightedSLSolOn_slSeparatedEigenfun (n := 0) (γ := γ) (δ := δ) hab hw₁ hq₁
  have hv := isWeightedSLSolOn_slSeparatedEigenfun (n := 0) (γ := γ) (δ := δ) hab hw₂ hq₂
  have hbc_u := hasSeparatedBC_slSeparatedEigenfun (n := 0) hab hw₁ hq₁ hc₁ hw₁_lb hγ hδ
  have hbc_v := hasSeparatedBC_slSeparatedEigenfun (n := 0) hab hw₂ hq₂ hc₂ hw₂_lb hγ hδ
  have hgl := green_lagrange_wronskian_weighted hu hv
    (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  rw [hasSeparatedBC_wronskian_sub_eq_zero hbc_u hbc_v, intervalIntegral.integral_of_le hab.le,
    ← integral_Icc_eq_integral_Ioc] at hgl
  have huv_pos : ∀ x ∈ Ioo a b, 0 < u x * v x := fun x hx ↦
    mul_pos (slSeparatedEigenfun_pos_of_mem_Ioo hab hw₁ hq₁ hc₁ hw₁_lb hγ hδ hx)
      (slSeparatedEigenfun_pos_of_mem_Ioo hab hw₂ hq₂ hc₂ hw₂_lb hγ hδ hx)
  have huv_ae : ∀ᵐ x ∂volume.restrict (Icc a b), 0 < u x * v x := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall huv_pos
  have hint_eq0 : ∫ x in Icc a b,
      ((q₁ x - lam₁ * w₁ x) - (q₂ x - lam₂ * w₂ x)) * (u x * v x) = 0 := by
    have hpt : ∀ x, ((q₁ x - lam₁ * w₁ x) - (q₂ x - lam₂ * w₂ x)) * (u x * v x) =
        -(((q₂ x - lam₂ * w₂ x) - (q₁ x - lam₁ * w₁ x)) * u x * v x) := fun _ ↦ by ring
    simp_rw [hpt, integral_neg]
    rw [← hgl, neg_zero]
  have hF_int : IntegrableOn
      (fun x ↦ ((q₁ x - lam₁ * w₁ x) - (q₂ x - lam₂ * w₂ x)) * (u x * v x)) (Icc a b) :=
    integrableOn_mul_continuousOn_Icc_pic
      ((hq₁.sub (hw₁.const_mul lam₁)).sub (hq₂.sub (hw₂.const_mul lam₂)))
      (hu.continuousOn_left.mul hv.continuousOn_left)
  rcases hsign with hge | hle
  · have hnn : ∀ᵐ x ∂volume.restrict (Icc a b),
        0 ≤ ((q₁ x - lam₁ * w₁ x) - (q₂ x - lam₂ * w₂ x)) * (u x * v x) := by
      filter_upwards [hge, huv_ae] with x hx huv
      exact mul_nonneg (sub_nonneg.mpr hx) huv.le
    have hz : (fun x ↦ ((q₁ x - lam₁ * w₁ x) - (q₂ x - lam₂ * w₂ x)) * (u x * v x))
        =ᵐ[volume.restrict (Icc a b)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn hF_int).mp hint_eq0
    filter_upwards [hz, huv_ae] with x hx huv
    exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right huv.ne')
  · have hnn : ∀ᵐ x ∂volume.restrict (Icc a b),
        0 ≤ -(((q₁ x - lam₁ * w₁ x) - (q₂ x - lam₂ * w₂ x)) * (u x * v x)) := by
      filter_upwards [hle, huv_ae] with x hx huv
      have h1 : 0 ≤ (q₂ x - lam₂ * w₂ x) - (q₁ x - lam₁ * w₁ x) := sub_nonneg.mpr hx
      have h2 := mul_nonneg h1 huv.le
      linarith
    have hint_neg0 : ∫ x in Icc a b,
        -(((q₁ x - lam₁ * w₁ x) - (q₂ x - lam₂ * w₂ x)) * (u x * v x)) = 0 := by
      rw [integral_neg, hint_eq0, neg_zero]
    have hz : (fun x ↦ -(((q₁ x - lam₁ * w₁ x) - (q₂ x - lam₂ * w₂ x)) * (u x * v x)))
        =ᵐ[volume.restrict (Icc a b)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn hF_int.neg).mp hint_neg0
    filter_upwards [hz, huv_ae] with x hx huv
    have hx' : ((q₁ x - lam₁ * w₁ x) - (q₂ x - lam₂ * w₂ x)) * (u x * v x) = 0 :=
      neg_eq_zero.mp hx
    exact sub_eq_zero.mp ((mul_eq_zero.mp hx').resolve_right huv.ne')

/-- **Constant-reference unweighted Cauchy–Schwarz Picone uniqueness**: when the comparison
weight is constant `w₂ ≡ c₂ > 0`, `q₁ = q₂ = 0`, and `0 < λ₂`, the unweighted Rayleigh quotient
identity `λ₁ = λ₂ * (∫ (c₂ / w₁) * φ₀₂²) / (∫ φ₀₂²)` forces `λ₁ * w₁ =ᵐ λ₂ * c₂` on `Icc a b`. -/
theorem ae_eq_of_slSeparatedEigenvalue_zero_const_ref_unweighted
    {w₁ : ℝ → ℝ} {γ δ a b c₁ c₂ : ℝ}
    (hab : a < b) (hw₁ : IntegrableOn w₁ (Icc a b))
    (hc₁ : 0 < c₁) (hw₁_lb : ∀ᵐ t ∂volume.restrict (Icc a b), c₁ ≤ w₁ t) (hc₂ : 0 < c₂)
    (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi)
    (hlam₂_pos : 0 < slSeparatedEigenvalue (fun _ ↦ c₂) 0 γ δ a b 0)
    (heq : slSeparatedEigenvalue w₁ 0 γ δ a b 0 =
      slSeparatedEigenvalue (fun _ ↦ c₂) 0 γ δ a b 0 *
        (∫ x in Icc a b, (c₂ / w₁ x) *
          slSeparatedEigenfun (fun _ ↦ c₂) 0 γ δ a b 0 x ^ 2) /
        ∫ x in Icc a b, slSeparatedEigenfun (fun _ ↦ c₂) 0 γ δ a b 0 x ^ 2) :
    (fun x ↦ slSeparatedEigenvalue w₁ 0 γ δ a b 0 * w₁ x)
      =ᵐ[volume.restrict (Icc a b)] fun _ ↦
        slSeparatedEigenvalue (fun _ ↦ c₂) 0 γ δ a b 0 * c₂ := by
  have hw₂ : IntegrableOn (fun _ ↦ c₂) (Icc a b) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hw₂_lb : ∀ᵐ _ ∂volume.restrict (Icc a b), c₂ ≤ c₂ := Eventually.of_forall fun _ ↦ le_rfl
  have hq0 : IntegrableOn (0 : ℝ → ℝ) (Icc a b) := integrableOn_zero
  let lam₁ := slSeparatedEigenvalue w₁ 0 γ δ a b 0
  let lam₂ := slSeparatedEigenvalue (fun _ ↦ c₂) 0 γ δ a b 0
  let v := slSeparatedEigenfun (fun _ ↦ c₂) 0 γ δ a b 0
  have hv_sol := isWeightedSLSolOn_slSeparatedEigenfun (n := 0) (γ := γ) (δ := δ) hab hw₂ hq0
  have hv_cont : ContinuousOn v (Icc a b) := hv_sol.continuousOn_left
  have hv2_cont : ContinuousOn (fun x ↦ v x ^ 2) (Icc a b) := hv_cont.pow 2
  have hinv_int : IntegrableOn (fun x ↦ (w₁ x)⁻¹) (Icc a b) := by
    have hmeas : AEStronglyMeasurable (fun x ↦ (w₁ x)⁻¹) (volume.restrict (Icc a b)) :=
      hw₁.aestronglyMeasurable.aemeasurable.inv.aestronglyMeasurable
    refine (integrableOn_const (C := c₁⁻¹) (hs := measure_Icc_lt_top.ne)).mono' hmeas ?_
    filter_upwards [hw₁_lb] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hc₁.trans_le hx))]
    exact inv_anti₀ hc₁ hx
  have hA_int : IntegrableOn (fun x ↦ w₁ x * v x ^ 2) (Icc a b) :=
    integrableOn_mul_continuousOn_Icc_pic hw₁ hv2_cont
  have hB_int : IntegrableOn (fun x ↦ (w₁ x)⁻¹ * v x ^ 2) (Icc a b) :=
    integrableOn_mul_continuousOn_Icc_pic hinv_int hv2_cont
  have hV_int : IntegrableOn (fun x ↦ v x ^ 2) (Icc a b) := hv2_cont.integrableOn_Icc
  let A : ℝ := ∫ x in Icc a b, w₁ x * v x ^ 2
  let B : ℝ := ∫ x in Icc a b, (w₁ x)⁻¹ * v x ^ 2
  let V : ℝ := ∫ x in Icc a b, v x ^ 2
  have hV_pos : 0 < V := by
    refine intervalIntegral_pos_of_pos_ae_Ioo hab hV_int ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun x hx ↦
      sq_pos_of_pos (slSeparatedEigenfun_pos_of_mem_Ioo hab hw₂ hq0 hc₂ hw₂_lb hγ hδ hx)
  have hB_pos : 0 < B := by
    refine intervalIntegral_pos_of_pos_ae_Ioo hab hB_int ?_
    have hw_oo : ∀ᵐ x ∂volume.restrict (Ioo a b), c₁ ≤ w₁ x :=
      ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hw₁_lb
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hw_oo] with x hx hwx
    exact mul_pos (inv_pos.mpr (hc₁.trans_le hwx))
      (sq_pos_of_pos (slSeparatedEigenfun_pos_of_mem_Ioo hab hw₂ hq0 hc₂ hw₂_lb hγ hδ hx))
  have hcs : V ^ 2 ≤ A * B := by
    let t : ℝ := V / B
    have hpoly_nn : 0 ≤ ∫ x in Icc a b,
        (w₁ x * v x ^ 2 - 2 * t * v x ^ 2 + t ^ 2 * ((w₁ x)⁻¹ * v x ^ 2)) := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hw₁_lb] with x hx
      have hwx_pos : 0 < w₁ x := hc₁.trans_le hx
      have hsq : 0 ≤ (Real.sqrt (w₁ x) * v x - t * (Real.sqrt (w₁ x)⁻¹ * v x)) ^ 2 := sq_nonneg _
      have hid : (Real.sqrt (w₁ x) * v x - t * (Real.sqrt (w₁ x)⁻¹ * v x)) ^ 2 =
          w₁ x * v x ^ 2 - 2 * t * v x ^ 2 + t ^ 2 * ((w₁ x)⁻¹ * v x ^ 2) := by
        have hs1 : Real.sqrt (w₁ x) ^ 2 = w₁ x := Real.sq_sqrt hwx_pos.le
        have hs2 : Real.sqrt (w₁ x)⁻¹ ^ 2 = (w₁ x)⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hwx_pos.le)
        have hs3 : Real.sqrt (w₁ x) * Real.sqrt (w₁ x)⁻¹ = 1 := by
          rw [← Real.sqrt_mul hwx_pos.le, mul_inv_cancel₀ hwx_pos.ne', Real.sqrt_one]
        linear_combination (v x ^ 2) * hs1 + (t ^ 2 * v x ^ 2) * hs2 - (2 * t * v x ^ 2) * hs3
      simpa only [Pi.zero_apply] using hid ▸ hsq
    have hint_eval : ∫ x in Icc a b,
        (w₁ x * v x ^ 2 - 2 * t * v x ^ 2 + t ^ 2 * ((w₁ x)⁻¹ * v x ^ 2)) =
        A - 2 * t * V + t ^ 2 * B := by
      have h_sub : IntegrableOn (fun x ↦ w₁ x * v x ^ 2 - 2 * t * v x ^ 2) (Icc a b) :=
        hA_int.sub (hV_int.const_mul (2 * t))
      rw [integral_add h_sub (hB_int.const_mul (t ^ 2)),
        integral_sub hA_int (hV_int.const_mul (2 * t)), integral_const_mul, integral_const_mul]
    rw [hint_eval] at hpoly_nn
    have hquad : A - 2 * (V / B) * V + (V / B) ^ 2 * B = A - V ^ 2 / B := by
      field_simp [hB_pos.ne']; ring
    have hV2_le : V ^ 2 / B ≤ A := by linarith [hpoly_nn, hquad]
    exact (div_le_iff₀ hB_pos).mp hV2_le
  have hpic := slSeparatedEigenvalue_zero_rayleigh_le
    hab hw₁ hq0 hw₂ hq0 hc₁ hw₁_lb hc₂ hw₂_lb hγ hδ
  have hpic_eval : ∫ x in Icc a b,
      (((0 : ℝ → ℝ) x - lam₁ * w₁ x) - ((0 : ℝ → ℝ) x - lam₂ * c₂)) * v x ^ 2 =
      lam₂ * c₂ * V - lam₁ * A := by
    have hpt : ∀ x, (((0 : ℝ → ℝ) x - lam₁ * w₁ x) - ((0 : ℝ → ℝ) x - lam₂ * c₂)) * v x ^ 2 =
        lam₂ * c₂ * v x ^ 2 - lam₁ * (w₁ x * v x ^ 2) := fun x ↦ by
      simp only [Pi.zero_apply]; ring
    simp_rw [hpt]
    rw [integral_sub (hV_int.const_mul (lam₂ * c₂)) (hA_int.const_mul lam₁),
      integral_const_mul, integral_const_mul]
  have hpic_le : lam₁ * A ≤ lam₂ * c₂ * V := by
    have h0 : 0 ≤ lam₂ * c₂ * V - lam₁ * A := hpic_eval ▸ hpic
    linarith
  have heq_rew : lam₁ = lam₂ * c₂ * B / V := by
    have hmul : ∫ x in Icc a b, (c₂ / w₁ x) * v x ^ 2 = c₂ * B := by
      have hpt : ∀ x, (c₂ / w₁ x) * v x ^ 2 = c₂ * ((w₁ x)⁻¹ * v x ^ 2) := fun x ↦ by
        rw [div_eq_mul_inv, mul_assoc]
      simp_rw [hpt, integral_const_mul]
      rfl
    rw [show lam₁ = slSeparatedEigenvalue w₁ 0 γ δ a b 0 from rfl, heq, hmul]
    dsimp only [lam₂, v, V]
    ring
  have hAB_le : lam₂ * c₂ * (B * A / V) ≤ lam₂ * c₂ * V := by
    rw [heq_rew] at hpic_le
    calc lam₂ * c₂ * (B * A / V) = lam₂ * c₂ * B / V * A := by ring
      _ ≤ lam₂ * c₂ * V := hpic_le
  have hBA_le_V2 : B * A ≤ V ^ 2 := by
    have hl_pos : 0 < lam₂ * c₂ := mul_pos hlam₂_pos hc₂
    have hdiv_le : B * A / V ≤ V := le_of_mul_le_mul_left hAB_le hl_pos
    exact (sq V).symm ▸ (div_le_iff₀ hV_pos).mp hdiv_le
  have hBA_eq : B * A = V ^ 2 := le_antisymm hBA_le_V2 (by linarith [hcs])
  have hpic0 : ∫ x in Icc a b,
      (((0 : ℝ → ℝ) x - lam₁ * w₁ x) - ((0 : ℝ → ℝ) x - lam₂ * c₂)) * v x ^ 2 = 0 := by
    rw [hpic_eval, heq_rew]
    calc lam₂ * c₂ * V - lam₂ * c₂ * B / V * A
        = lam₂ * c₂ * (V ^ 2 - B * A) / V := by field_simp [hV_pos.ne']
      _ = 0 := by rw [hBA_eq, sub_self, mul_zero, zero_div]
  have hae := ae_eq_of_slSeparatedEigenvalue_zero_rayleigh_eq
    hab hw₁ hq0 hw₂ hq0 hc₁ hw₁_lb hc₂ hw₂_lb hγ hδ hpic0
  filter_upwards [hae] with x hx
  simp only [Pi.zero_apply, zero_sub, neg_inj] at hx
  exact hx

/-- **Sharp `EReal` lower bound on `μ₀(q) - μ₀(0)` (`Theorem 3.1`, lower half)**:
`essInf (fun t ↦ (q t : EReal)) (volume.restrict (Icc a b)) ≤ (μ₀(q) - μ₀(0) : EReal)` for every
`q ∈ L¹([a, b])`. -/
theorem slSeparatedEigenvalue_one_zero_sub_ge_essInf
    {q : ℝ → ℝ} {γ δ a b : ℝ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b))
    (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi) :
    essInf (fun t ↦ (q t : EReal)) (volume.restrict (Icc a b)) ≤
      ((slSeparatedEigenvalue 1 q γ δ a b 0 -
        slSeparatedEigenvalue 1 0 γ δ a b 0 : ℝ) : EReal) := by
  by_contra! hlt
  have hae_ereal : ∀ᵐ t ∂volume.restrict (Icc a b),
      ((slSeparatedEigenvalue 1 q γ δ a b 0 -
          slSeparatedEigenvalue 1 0 γ δ a b 0 : ℝ) : EReal) < (q t : EReal) :=
    ae_lt_of_lt_essInf hlt
  have hae_lt : ∀ᵐ t ∂volume.restrict (Icc a b),
      slSeparatedEigenvalue 1 q γ δ a b 0 -
        slSeparatedEigenvalue 1 0 γ δ a b 0 < q t :=
    hae_ereal.mono fun _ ht ↦ EReal.coe_lt_coe_iff.mp ht
  have hw1 : IntegrableOn (1 : ℝ → ℝ) (Icc a b) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hw1_lb : ∀ᵐ t ∂volume.restrict (Icc a b), (1 : ℝ) ≤ (1 : ℝ → ℝ) t :=
    Eventually.of_forall fun _ ↦ le_rfl
  have hq0 : IntegrableOn (0 : ℝ → ℝ) (Icc a b) := integrableOn_zero
  let u := slSeparatedEigenfun 1 q γ δ a b 0
  let v := slSeparatedEigenfun 1 0 γ δ a b 0
  let μq := slSeparatedEigenvalue 1 q γ δ a b 0
  let μ0 := slSeparatedEigenvalue 1 0 γ δ a b 0
  have hu := isWeightedSLSolOn_slSeparatedEigenfun (n := 0) (γ := γ) (δ := δ) hab hw1 hq
  have hv := isWeightedSLSolOn_slSeparatedEigenfun (n := 0) (γ := γ) (δ := δ) hab hw1 hq0
  have hbc_u := hasSeparatedBC_slSeparatedEigenfun (n := 0) hab hw1 hq zero_lt_one hw1_lb hγ hδ
  have hbc_v := hasSeparatedBC_slSeparatedEigenfun (n := 0) hab hw1 hq0 zero_lt_one hw1_lb hγ hδ
  have hgl := green_lagrange_wronskian_weighted hu hv
    (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  rw [hasSeparatedBC_wronskian_sub_eq_zero hbc_u hbc_v, intervalIntegral.integral_of_le hab.le,
    ← integral_Icc_eq_integral_Ioc] at hgl
  have hpos_int : 0 < ∫ t in Icc a b, (q t - (μq - μ0)) * (u t * v t) := by
    have hF_int : IntegrableOn (fun t ↦ (q t - (μq - μ0)) * (u t * v t)) (Icc a b) :=
      integrableOn_mul_continuousOn_Icc_pic
        (hq.sub (integrableOn_const (hs := measure_Icc_lt_top.ne)))
        (hu.continuousOn_left.mul hv.continuousOn_left)
    refine intervalIntegral_pos_of_pos_ae_Ioo hab hF_int ?_
    have hae_oo : ∀ᵐ t ∂volume.restrict (Ioo a b), μq - μ0 < q t :=
      ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hae_lt
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_oo] with t ht hqt
    have huv : 0 < u t * v t :=
      mul_pos (slSeparatedEigenfun_pos_of_mem_Ioo hab hw1 hq zero_lt_one hw1_lb hγ hδ ht)
        (slSeparatedEigenfun_pos_of_mem_Ioo hab hw1 hq0 zero_lt_one hw1_lb hγ hδ ht)
    exact mul_pos (sub_pos.mpr hqt) huv
  have heq0 : ∫ t in Icc a b, (q t - (μq - μ0)) * (u t * v t) = 0 := by
    have hpt : ∀ t, (q t - (μq - μ0)) * (u t * v t) =
        -(((0 : ℝ → ℝ) t - μ0 * (1 : ℝ → ℝ) t - (q t - μq * (1 : ℝ → ℝ) t)) * u t * v t) :=
      fun _ ↦ by simp only [Pi.zero_apply, Pi.one_apply]; ring
    simp_rw [hpt, integral_neg]
    rw [← hgl, neg_zero]
  linarith

/-- **Sharp `EReal` upper bound on `μ₀(q) - μ₀(0)` (`Theorem 3.1`, upper half)**:
`(μ₀(q) - μ₀(0) : EReal) ≤ essSup (fun t ↦ (q t : EReal)) (volume.restrict (Icc a b))` for every
`q ∈ L¹([a, b])`. -/
theorem slSeparatedEigenvalue_one_zero_sub_le_essSup
    {q : ℝ → ℝ} {γ δ a b : ℝ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b))
    (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi) :
    ((slSeparatedEigenvalue 1 q γ δ a b 0 -
        slSeparatedEigenvalue 1 0 γ δ a b 0 : ℝ) : EReal) ≤
      essSup (fun t ↦ (q t : EReal)) (volume.restrict (Icc a b)) := by
  by_contra! hlt
  have hae_ereal : ∀ᵐ t ∂volume.restrict (Icc a b),
      (q t : EReal) < ((slSeparatedEigenvalue 1 q γ δ a b 0 -
          slSeparatedEigenvalue 1 0 γ δ a b 0 : ℝ) : EReal) :=
    ae_lt_of_essSup_lt hlt
  have hae_lt : ∀ᵐ t ∂volume.restrict (Icc a b),
      q t < slSeparatedEigenvalue 1 q γ δ a b 0 -
        slSeparatedEigenvalue 1 0 γ δ a b 0 :=
    hae_ereal.mono fun _ ht ↦ EReal.coe_lt_coe_iff.mp ht
  have hw1 : IntegrableOn (1 : ℝ → ℝ) (Icc a b) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hw1_lb : ∀ᵐ t ∂volume.restrict (Icc a b), (1 : ℝ) ≤ (1 : ℝ → ℝ) t :=
    Eventually.of_forall fun _ ↦ le_rfl
  have hq0 : IntegrableOn (0 : ℝ → ℝ) (Icc a b) := integrableOn_zero
  let u := slSeparatedEigenfun 1 q γ δ a b 0
  let v := slSeparatedEigenfun 1 0 γ δ a b 0
  let μq := slSeparatedEigenvalue 1 q γ δ a b 0
  let μ0 := slSeparatedEigenvalue 1 0 γ δ a b 0
  have hu := isWeightedSLSolOn_slSeparatedEigenfun (n := 0) (γ := γ) (δ := δ) hab hw1 hq
  have hv := isWeightedSLSolOn_slSeparatedEigenfun (n := 0) (γ := γ) (δ := δ) hab hw1 hq0
  have hbc_u := hasSeparatedBC_slSeparatedEigenfun (n := 0) hab hw1 hq zero_lt_one hw1_lb hγ hδ
  have hbc_v := hasSeparatedBC_slSeparatedEigenfun (n := 0) hab hw1 hq0 zero_lt_one hw1_lb hγ hδ
  have hgl := green_lagrange_wronskian_weighted hu hv
    (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  rw [hasSeparatedBC_wronskian_sub_eq_zero hbc_u hbc_v, intervalIntegral.integral_of_le hab.le,
    ← integral_Icc_eq_integral_Ioc] at hgl
  have hpos_int : 0 < ∫ t in Icc a b, ((μq - μ0) - q t) * (u t * v t) := by
    have hF_int : IntegrableOn (fun t ↦ ((μq - μ0) - q t) * (u t * v t)) (Icc a b) :=
      integrableOn_mul_continuousOn_Icc_pic
        ((integrableOn_const (hs := measure_Icc_lt_top.ne)).sub hq)
        (hu.continuousOn_left.mul hv.continuousOn_left)
    refine intervalIntegral_pos_of_pos_ae_Ioo hab hF_int ?_
    have hae_oo : ∀ᵐ t ∂volume.restrict (Ioo a b), q t < μq - μ0 :=
      ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hae_lt
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_oo] with t ht hqt
    have huv : 0 < u t * v t :=
      mul_pos (slSeparatedEigenfun_pos_of_mem_Ioo hab hw1 hq zero_lt_one hw1_lb hγ hδ ht)
        (slSeparatedEigenfun_pos_of_mem_Ioo hab hw1 hq0 zero_lt_one hw1_lb hγ hδ ht)
    exact mul_pos (sub_pos.mpr hqt) huv
  have heq0 : ∫ t in Icc a b, ((μq - μ0) - q t) * (u t * v t) = 0 := by
    have hpt : ∀ t, ((μq - μ0) - q t) * (u t * v t) =
        (((0 : ℝ → ℝ) t - μ0 * (1 : ℝ → ℝ) t - (q t - μq * (1 : ℝ → ℝ) t)) * u t * v t) :=
      fun _ ↦ by simp only [Pi.zero_apply, Pi.one_apply]; ring
    simp_rw [hpt]
    rw [← hgl]
  linarith

/-- Real-valued lower bound `c_lo ≤ μ₀(q) - μ₀(0)` whenever `c_lo ≤ᵐ q` on `Icc a b`. -/
theorem slSeparatedEigenvalue_one_zero_sub_ge_of_ae_le
    {q : ℝ → ℝ} {γ δ a b c_lo : ℝ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b))
    (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi)
    (hlo : ∀ᵐ t ∂volume.restrict (Icc a b), c_lo ≤ q t) :
    c_lo ≤ slSeparatedEigenvalue 1 q γ δ a b 0 - slSeparatedEigenvalue 1 0 γ δ a b 0 := by
  have h1 : (c_lo : EReal) ≤ essInf (fun t ↦ (q t : EReal)) (volume.restrict (Icc a b)) :=
    le_essInf_of_ae_le (c_lo : EReal) (hlo.mono fun _ ht ↦ EReal.coe_le_coe_iff.mpr ht)
  exact EReal.coe_le_coe_iff.mp
    (h1.trans (slSeparatedEigenvalue_one_zero_sub_ge_essInf hab hq hγ hδ))

/-- Real-valued upper bound `μ₀(q) - μ₀(0) ≤ c_hi` whenever `q ≤ᵐ c_hi` on `Icc a b`. -/
theorem slSeparatedEigenvalue_one_zero_sub_le_of_ae_le
    {q : ℝ → ℝ} {γ δ a b c_hi : ℝ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b))
    (hγ : γ ∈ Ioc 0 Real.pi) (hδ : δ ∈ Ico 0 Real.pi)
    (hhi : ∀ᵐ t ∂volume.restrict (Icc a b), q t ≤ c_hi) :
    slSeparatedEigenvalue 1 q γ δ a b 0 - slSeparatedEigenvalue 1 0 γ δ a b 0 ≤ c_hi := by
  have h1 : essSup (fun t ↦ (q t : EReal)) (volume.restrict (Icc a b)) ≤ (c_hi : EReal) :=
    essSup_le_of_ae_le (c_hi : EReal) (hhi.mono fun _ ht ↦ EReal.coe_le_coe_iff.mpr ht)
  exact EReal.coe_le_coe_iff.mp
    ((slSeparatedEigenvalue_one_zero_sub_le_essSup hab hq hγ hδ).trans h1)

end GroundUniquenessAndBounds

end ODE
