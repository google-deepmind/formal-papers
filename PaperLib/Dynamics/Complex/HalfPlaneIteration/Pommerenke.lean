/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Complex.HalfPlaneIteration.HyperbolicStep

import Mathlib.Analysis.Complex.OpenMapping
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Rigidity

/-!
# Pommerenke's Theorem and Basepoint Independence of Hyperbolic Step

Pommerenke's theorem for parabolic holomorphic self-maps of `ℍ = UpperHalfPlane.upperHalfPlaneSet`
at `∞` and Abate's basepoint independence of hyperbolic step on `ℍ` and `𝔻`.

## Main declarations

- `Complex.uhpPommerenkeStep`, `Complex.uhpPommerenkeStep_def`,
  `Complex.uhpPommerenkeStep_eq_of_tendsto`, `Complex.uhpPommerenkeLinearizer`,
  `Complex.uhpPommerenkeLinearizer_def`, `Complex.IsParabolicAtInf.uhpPommerenkeLinearizer_spec`
- `Complex.IsParabolicAtInf.tendsto_uhpPoincareDist_div_zero`,
  `Complex.IsParabolicAtInf.tendsto_iterate_succ_div`,
  `Complex.IsParabolicAtInf.tendsto_im_iterate_succ_div`,
  `Complex.IsParabolicAtInf.tendsto_step_quot_uhpPommerenkeStep`,
  `Complex.IsParabolicAtInf.tendsto_uhpPseudoHyperbolicDist_iterate_eq`,
  `Complex.IsParabolicAtInf.uhpPommerenkeStep_eq_zero_iff_tendsto`,
  `Complex.IsParabolicAtInf.exists_pommerenke_linearizer_subseq`,
  `Complex.IsParabolicAtInf.exists_pommerenke_linearizer`, `Complex.IsParabolicAtInf.pommerenke`
- `Complex.IsZeroHyperbolicStepUHP.forall_tendsto_zero`,
  `Complex.IsZeroHyperbolicStepUHP.forall_uhpPommerenkeStep_eq_zero`,
  `Complex.IsPositiveHyperbolicStepUHP.forall_uhpPommerenkeStep_ne_zero`,
  `Complex.IsParabolicAtInf.uhpPommerenkeStep_eq_zero_iff_isZeroHyperbolicStepUHP`,
  `Complex.IsParabolicAtInf.isZeroHyperbolicStepUHP_iff_tendsto_at`,
  `Complex.IsParabolicAtInf.isPositiveHyperbolicStepUHP_iff_not_tendsto_at`,
  `Complex.IsZeroHyperbolicStepDiscAt.forall_tendsto_zero`,
  `Complex.IsParabolicDiscAt.isZeroHyperbolicStepDiscAt_iff_tendsto_at`,
  `Complex.IsParabolicDiscAt.isPositiveHyperbolicStepDiscAt_iff_not_tendsto_at`
- `Complex.uhpPommerenkeStep_add_real`, `Complex.uhpPommerenkeStep_add_I`

## References

* Francisco J. Cruz-Zamorano, *Characterization of finite shift via Herglotz's representation*,
  arXiv:2407.10664 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology UpperHalfPlane
open scoped ComplexConjugate

namespace Complex

/-! ### Section 1: Normal Families and Hyperbolic Estimates on `ℍ` -/

section Helpers

private lemma add_I_ne_zero_of_uhp {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : z + I ≠ 0 := by
  simpa [Complex.conj_I, sub_neg_eq_add] using
    sub_conj_ne_zero_of_im_pos hz (show (0 : ℝ) < I.im by simp)

private lemma mul_I_mem_uhp {y : ℝ} (hy : 0 < y) : (y : ℂ) * I ∈ upperHalfPlaneSet := by
  change 0 < ((y : ℂ) * I).im; simpa using hy

private lemma differentiableOn_iterate_uhp {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f upperHalfPlaneSet)
    (hm : MapsTo f upperHalfPlaneSet upperHalfPlaneSet) :
    ∀ n : ℕ, DifferentiableOn ℂ (f^[n]) upperHalfPlaneSet
  | 0 => differentiableOn_id
  | n + 1 => by
      simpa only [Function.iterate_succ'] using
        hd.comp (differentiableOn_iterate_uhp hd hm n) (hm.iterate n)

private lemma uhpPoincareDist_iterate_le {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f upperHalfPlaneSet)
    (hm : MapsTo f upperHalfPlaneSet upperHalfPlaneSet) {z w : ℂ}
    (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) :
    ∀ n : ℕ, uhpPoincareDist (f^[n] z) (f^[n] w) ≤ uhpPoincareDist z w
  | 0 => le_rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (uhpPoincareDist_map_le hd hm (hm.iterate n hz) (hm.iterate n hw)).trans
        (uhpPoincareDist_iterate_le hd hm hz hw n)

private lemma uhpPoincareDist_iterate_self_le {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f upperHalfPlaneSet)
    (hm : MapsTo f upperHalfPlaneSet upperHalfPlaneSet) {p : ℂ} (hp : p ∈ upperHalfPlaneSet) :
    ∀ n : ℕ, uhpPoincareDist (f^[n] p) p ≤ (n : ℝ) * uhpPoincareDist (f p) p
  | 0 => by simp
  | n + 1 => by
      have htri := uhpPoincareDist_triangle (hm.iterate (n + 1) hp) (hm.iterate n hp) hp
      have hstep : uhpPoincareDist (f^[n + 1] p) (f^[n] p) ≤ uhpPoincareDist (f p) p := by
        rw [Function.iterate_succ_apply', ← Function.iterate_succ_apply' f n p,
          Function.iterate_succ_apply f n p]; exact uhpPoincareDist_iterate_le hd hm (hm hp) hp n
      have hind := uhpPoincareDist_iterate_self_le hd hm hp n; push_cast; linarith

private lemma exp_neg_two_mul_le_im {z : ℂ} {M : ℝ} (hz : z ∈ upperHalfPlaneSet)
    (hM : uhpPoincareDist z I ≤ M) : Real.exp (-2 * M) ≤ z.im := by
  have hhar := im_le_im_mul_exp_two_mul_uhpPoincareDist hz (show (0 : ℝ) < I.im by simp)
  rw [I_im] at hhar; have h1 := hhar.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hM zero_le_two)) hz.le)
  rw [neg_mul, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]; linarith

private lemma isLocallyBoundedOn_of_uhpPoincareDist_le {F : ℕ → ℂ → ℂ} {p : ℂ}
    (hp : p ∈ upperHalfPlaneSet) (hmaps : ∀ n : ℕ, MapsTo (F n) upperHalfPlaneSet upperHalfPlaneSet)
    {D : ℝ} (hbd : ∀ n : ℕ, ∀ z ∈ upperHalfPlaneSet,
      uhpPoincareDist (F n z) I ≤ uhpPoincareDist z p + D) :
    TauCeti.IsLocallyBoundedOn F upperHalfPlaneSet := by
  rw [TauCeti.isLocallyBoundedOn_def]; intro K hK hKcpt
  rcases K.eq_empty_or_nonempty with rfl | hne; · exact ⟨1, fun _ _ h ↦ False.elim h⟩
  obtain ⟨R, hR⟩ := hKcpt.isBounded.exists_norm_le
  obtain ⟨y₀, hy₀K, hy₀_min⟩ := hKcpt.exists_isMinOn hne Complex.continuous_im.continuousOn
  have hy₀_pos : 0 < y₀.im := hK hy₀K; have hp_pos : 0 < p.im := hp
  set B : ℝ := (R + ‖p‖) / (2 * Real.sqrt (y₀.im * p.im))
  have hbd_num : 0 ≤ R + ‖p‖ := add_nonneg ((norm_nonneg y₀).trans (hR y₀ hy₀K)) (norm_nonneg p)
  refine ⟨Real.exp (2 * (Real.arsinh B + D)), fun n z hzK ↦ ?_⟩
  have hsinh : Real.sinh (uhpPoincareDist z p) ≤ B := by
    rw [sinh_uhpPoincareDist (hK hzK) hp_pos]
    exact div_le_div₀ hbd_num (by linarith [norm_sub_le z p, hR z hzK]) (by positivity)
      (by gcongr; exact isMinOn_iff.mp hy₀_min z hzK)
  have hle : uhpPoincareDist (F n z) I ≤ Real.arsinh B + D := by
    have hzM : uhpPoincareDist z p ≤ Real.arsinh B := by
      rw [← Real.arsinh_sinh (uhpPoincareDist z p), Real.arsinh_le_arsinh]; exact hsinh
    linarith [hbd n z (hK hzK)]
  have h1 := UpperHalfPlane.dist_coe_le ⟨F n z, hmaps n (hK hzK)⟩ UpperHalfPlane.I
  rw [UpperHalfPlane.coe_mk, UpperHalfPlane.coe_I, UpperHalfPlane.I_im, one_mul,
    Complex.dist_eq, ← two_mul_uhpPoincareDist_eq_dist] at h1
  have hcoe := h1.trans (sub_le_sub_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hle zero_le_two)) 1)
  have htri : ‖F n z‖ ≤ ‖F n z - I‖ + ‖I‖ := by
    simpa [sub_add_cancel] using norm_add_le (F n z - I) I
  rw [Complex.norm_I] at htri; linarith

private lemma mapsTo_of_tendstoLocallyUniformlyOn {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ}
    (hmaps : ∀ n : ℕ, MapsTo (F n) upperHalfPlaneSet upperHalfPlaneSet)
    {B : ℂ → ℝ} (hbd : ∀ n : ℕ, ∀ z ∈ upperHalfPlaneSet, uhpPoincareDist (F n z) I ≤ B z)
    {φ : ℕ → ℕ} (htend : TendstoLocallyUniformlyOn (fun k ↦ F (φ k)) G atTop upperHalfPlaneSet) :
    MapsTo G upperHalfPlaneSet upperHalfPlaneSet := fun u hu ↦
  lt_of_lt_of_le (Real.exp_pos _) (ge_of_tendsto
    (Complex.continuous_im.continuousAt.tendsto.comp (htend.tendsto_at hu))
    (Eventually.of_forall fun k ↦ exp_neg_two_mul_le_im (hmaps (φ k) hu) (hbd (φ k) u hu)))

private lemma tendstoLocallyUniformlyOn_comp_tendsto {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ} {Ω : Set ℂ}
    (h : TendstoLocallyUniformlyOn F G atTop Ω) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    TendstoLocallyUniformlyOn (fun k ↦ F (φ k)) G atTop Ω :=
  fun u hu x hx ↦ let ⟨t, ht, H⟩ := h u hu x hx; ⟨t, ht, hφ.eventually H⟩

private lemma tendstoLocallyUniformlyOn_of_forall_subseq {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hsub : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ (ψ : ℕ → ℕ) (G' : ℂ → ℂ),
      StrictMono ψ ∧ TendstoLocallyUniformlyOn (fun k ↦ F (φ (ψ k))) G' atTop Ω ∧ EqOn G' G Ω) :
    TendstoLocallyUniformlyOn F G atTop Ω := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ]; intro K hK hKcpt; by_contra hnot
  rw [Metric.tendstoUniformlyOn_iff] at hnot; push Not at hnot; obtain ⟨ε, hε, hfreq⟩ := hnot
  obtain ⟨φ, hφ_mono, hφ_spec⟩ := extraction_of_frequently_atTop (hfreq : ∃ᶠ n in atTop, _)
  obtain ⟨ψ, G', _, hconv, heq⟩ := hsub φ hφ_mono
  obtain ⟨k, hk⟩ := ((Metric.tendstoUniformlyOn_iff.mp
    (((tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).mp hconv K hK hKcpt).congr_right
      fun z hz ↦ heq (hK hz))) ε hε).exists
  obtain ⟨z, hzK, hzdist⟩ := hφ_spec (ψ k); exact (hzdist.trans_lt (hk z hzK)).false

private lemma continuousAt_uhpPseudoHyperbolicDist_I {u : ℂ} (hu : u ∈ upperHalfPlaneSet) :
    ContinuousAt (fun z ↦ uhpPseudoHyperbolicDist z I) u := by
  rw [show (fun z ↦ uhpPseudoHyperbolicDist z I) = fun z ↦ ‖(z - I) / (z + I)‖ by
    ext z; rw [uhpPseudoHyperbolicDist_def, Complex.conj_I, sub_neg_eq_add]]
  exact ((continuousAt_id.sub continuousAt_const).div
    (continuousAt_id.add continuousAt_const) (add_I_ne_zero_of_uhp hu)).norm

end Helpers

/-! ### Section 2: Sublinear Hyperbolic Growth and Ratio Convergence -/

section SublinearGrowth

/-- **Sublinear hyperbolic growth**: `uhpPoincareDist (f^[n] z₀) z₀ / n → 0`. -/
theorem IsParabolicAtInf.tendsto_uhpPoincareDist_div_zero {f : ℂ → ℂ}
    (hf : IsParabolicAtInf f) {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) :
    Tendsto (fun n : ℕ ↦ uhpPoincareDist (f^[n] z₀) z₀ / (n : ℝ)) atTop (𝓝 0) := by
  have hd := hf.1.1; have hm := hf.1.2.1; have hquot := hf.2.2.tendsto_pure_im
  have hdiff0 : Tendsto (fun y : ℝ ↦ ‖f ((y : ℂ) * I) - (y : ℂ) * I‖ / y) atTop (𝓝 0) := by
    have h0 : Tendsto (fun y : ℝ ↦ ‖f ((y : ℂ) * I) / ((y : ℂ) * I) - 1‖) atTop (𝓝 0) := by
      simpa using (hquot.sub (tendsto_const_nhds (x := (1 : ℂ)))).norm
    refine h0.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ ?_)
    have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    rw [show f ((y : ℂ) * I) / ((y : ℂ) * I) - 1 =
        (f ((y : ℂ) * I) - (y : ℂ) * I) / ((y : ℂ) * I) by field_simp [hyc, Complex.I_ne_zero],
      norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.le, Complex.norm_I, mul_one]
  have him1 : Tendsto (fun y : ℝ ↦ (f ((y : ℂ) * I)).im / y) atTop (𝓝 1) := by
    have h1 : Tendsto (Complex.re ∘ fun y : ℝ ↦ f ((y : ℂ) * I) / ((y : ℂ) * I)) atTop (𝓝 1) := by
      simpa using Complex.continuous_re.continuousAt.tendsto.comp hquot
    refine h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ ?_)
    dsimp only [Function.comp_apply]; rw [Complex.div_re]; simp [Complex.normSq_apply]
    field_simp [hy.ne']
  have hstep0 : Tendsto (fun y : ℝ ↦ uhpPoincareDist (f ((y : ℂ) * I)) ((y : ℂ) * I))
      atTop (𝓝 0) := by
    have hratio : Tendsto (fun y : ℝ ↦ (‖f ((y : ℂ) * I) - (y : ℂ) * I‖ / y) /
        (2 * Real.sqrt ((f ((y : ℂ) * I)).im / y))) atTop (𝓝 (0 / (2 * Real.sqrt 1))) :=
      hdiff0.div (tendsto_const_nhds.mul him1.sqrt) (by norm_num)
    rw [Real.sqrt_one, mul_one, zero_div] at hratio
    have hsinh : Tendsto (fun y : ℝ ↦
        Real.sinh (uhpPoincareDist (f ((y : ℂ) * I)) ((y : ℂ) * I))) atTop (𝓝 0) := by
      refine hratio.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ ?_)
      have hfy_uhp := hm (mul_I_mem_uhp hy); dsimp only
      rw [sinh_uhpPoincareDist hfy_uhp (mul_I_mem_uhp hy), show ((y : ℂ) * I).im = y by simp,
        show (f ((y : ℂ) * I)).im * y = (f ((y : ℂ) * I)).im / y * y ^ 2 by field_simp [hy.ne'],
        Real.sqrt_mul (div_nonneg hfy_uhp.le hy.le), Real.sqrt_sq hy.le]
      field_simp [hy.ne', (Real.sqrt_pos.mpr (div_pos hfy_uhp hy)).ne']
    simpa using (Real.continuous_arsinh.continuousAt.tendsto.comp hsinh).congr
      (fun y ↦ Real.arsinh_sinh _)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨Y, hY⟩ := Metric.tendsto_atTop.mp hstep0 (ε / 2) (half_pos hε)
  set p : ℂ := ((max Y 1 : ℝ) : ℂ) * I
  have hp_uhp : p ∈ upperHalfPlaneSet := mul_I_mem_uhp (lt_of_lt_of_le one_pos (le_max_right Y 1))
  have hp_lt : uhpPoincareDist (f p) p < ε / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (uhpPoincareDist_nonneg _ _)] using hY _ (le_max_left Y 1)
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * uhpPoincareDist z₀ p / ε); refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast le_of_max_le_right hn
  have htri := uhpPoincareDist_triangle (hm.iterate n hz₀) (hm.iterate n hp_uhp) hz₀
  have htri2 := uhpPoincareDist_triangle (hm.iterate n hp_uhp) hp_uhp hz₀
  have h1 := uhpPoincareDist_iterate_le hd hm hz₀ hp_uhp n
  have h2 := uhpPoincareDist_iterate_self_le hd hm hp_uhp n
  rw [uhpPoincareDist_comm p z₀] at htri2
  have hbd : 2 * uhpPoincareDist (f^[n] z₀) z₀ ≤
      4 * uhpPoincareDist z₀ p + (n : ℝ) * (2 * uhpPoincareDist (f p) p) := by
    linarith only [htri, htri2, h1, h2]
  have hlt_N : 4 * uhpPoincareDist z₀ p < (n : ℝ) * ε :=
    (div_lt_iff₀ hε).mp (hN.trans_le (by exact_mod_cast le_of_max_le_left hn))
  have hfp2 : 2 * uhpPoincareDist (f p) p < ε :=
    (lt_div_iff₀' (by norm_num : (0 : ℝ) < 2)).mp hp_lt
  have hsum2 : 2 * uhpPoincareDist (f^[n] z₀) z₀ < 2 * ((n : ℝ) * ε) := by
    have hmul2 := mul_lt_mul_of_pos_left hfp2 hn_pos; linarith only [hbd, hlt_N, hmul2]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (uhpPoincareDist_nonneg _ _) hn_pos.le),
    div_lt_iff₀ hn_pos]; linarith only [hsum2]

/-- **Consecutive iterate ratio limit**:
`f^[n + 1] z₀ / f^[n] z₀ → 1` for `IsParabolicAtInf f` and `z₀ ∈ upperHalfPlaneSet`. -/
theorem IsParabolicAtInf.tendsto_iterate_succ_div {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) :
    Tendsto (fun n : ℕ ↦ f^[n + 1] z₀ / f^[n] z₀) atTop (𝓝 1) := by
  have hd := hf.1.1; have hm := hf.1.2.1
  set D₀ : ℝ := uhpPoincareDist (f z₀) z₀; set C₀ : ℝ := 2 * Real.exp D₀ * Real.sinh D₀
  have hC₀_nn : 0 ≤ C₀ := by have := uhpPoincareDist_nonneg (f z₀) z₀; positivity
  have hstep_bd : ∀ n : ℕ, ‖f^[n + 1] z₀ - f^[n] z₀‖ ≤ C₀ * (f^[n] z₀).im := fun n ↦ by
    have hfn := hm.iterate n hz₀; have hfn1 := hm.iterate (n + 1) hz₀
    have hd_le : uhpPoincareDist (f^[n + 1] z₀) (f^[n] z₀) ≤ D₀ := by
      rw [Function.iterate_succ_apply', ← Function.iterate_succ_apply' f n z₀,
        Function.iterate_succ_apply f n z₀]
      exact uhpPoincareDist_iterate_le hd hm (hm hz₀) hz₀ n
    have him_le : (f^[n + 1] z₀).im / (f^[n] z₀).im ≤ Real.exp (2 * D₀) :=
      (im_div_im_le_exp_two_mul_uhpPoincareDist hfn hfn1).trans
        (Real.exp_le_exp.mpr (by rw [uhpPoincareDist_comm]; linarith only [hd_le]))
    have hsqrt_le : Real.sqrt ((f^[n + 1] z₀).im / (f^[n] z₀).im) ≤ Real.exp D₀ :=
      (Real.sqrt_le_sqrt him_le).trans_eq (by
        rw [show Real.exp (2 * D₀) = (Real.exp D₀) ^ 2 by rw [← Real.exp_natCast_mul]; ring_nf,
          Real.sqrt_sq (Real.exp_pos D₀).le])
    have hfn_pos : 0 < (f^[n] z₀).im := hfn
    have hprod_sqrt : Real.sqrt ((f^[n + 1] z₀).im * (f^[n] z₀).im) =
        Real.sqrt ((f^[n + 1] z₀).im / (f^[n] z₀).im) * (f^[n] z₀).im := by
      rw [show (f^[n + 1] z₀).im * (f^[n] z₀).im =
          ((f^[n + 1] z₀).im / (f^[n] z₀).im) * (f^[n] z₀).im ^ 2 by field_simp [hfn_pos.ne'],
        Real.sqrt_mul (div_nonneg (hfn1 : 0 < (f^[n + 1] z₀).im).le hfn_pos.le),
        Real.sqrt_sq hfn_pos.le]
    have hsr_ne := (Real.sqrt_pos.mpr (div_pos hfn1 hfn_pos)).ne'
    rw [show ‖f^[n + 1] z₀ - f^[n] z₀‖ = 2 * Real.sqrt ((f^[n + 1] z₀).im / (f^[n] z₀).im) *
        Real.sinh (uhpPoincareDist (f^[n + 1] z₀) (f^[n] z₀)) * (f^[n] z₀).im by
      rw [sinh_uhpPoincareDist hfn1 hfn, hprod_sqrt]; field_simp [hfn_pos.ne', hsr_ne]]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le zero_le_two)
      (Real.sinh_le_sinh.mpr hd_le) (Real.sinh_nonneg_iff.mpr (uhpPoincareDist_nonneg _ _))
      (by positivity)) hfn_pos.le
  rw [Metric.tendsto_atTop]; intro ε hε
  set δ : ℝ := max 1 (C₀ / ε + 1); have hδ_pos : 0 < δ := by positivity
  have hC₀_lt : C₀ / δ < ε := (div_lt_iff₀ hδ_pos).mpr <| by
    calc C₀ = C₀ / ε * ε := by field_simp [hε.ne']
      _ < (C₀ / ε + 1) * ε := mul_lt_mul_of_pos_right (lt_add_one _) hε
      _ ≤ ε * δ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_max_right 1 _) hε.le
  obtain ⟨Y, hY⟩ := hasUHPInfNontangentialLimit_iff_forall.mp hf.2.2 δ hδ_pos ε hε
  obtain ⟨N, hN⟩ := hf.1.uhpDenjoyWolffPt_spec.2.2.2 hf.2.1 {z₀}
    (singleton_subset_iff.mpr hz₀) isCompact_singleton (Real.sqrt (1 + δ ^ 2) * max Y 0)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hfn := hm.iterate n hz₀; have hfn_pos : 0 < (f^[n] z₀).im := hfn
  have hfn_ne : f^[n] z₀ ≠ 0 := fun h0 ↦ by simp [h0] at hfn_pos
  rw [Complex.dist_eq]
  by_cases hcone : f^[n] z₀ ∈ uhpInfCone δ
  · have him_gt := lt_of_mul_lt_mul_left
      ((hN n hn z₀ rfl).trans (norm_lt_of_mem_uhpInfCone hδ_pos hcone).2)
      (by positivity : 0 ≤ Real.sqrt (1 + δ ^ 2))
    rw [Function.iterate_succ_apply']
    exact hY (f^[n] z₀) hcone (lt_of_le_of_lt (le_max_left Y 0) him_gt)
  · have hre_ge : δ * (f^[n] z₀).im ≤ |(f^[n] z₀).re| :=
      not_lt.mp fun hlt ↦ hcone (mem_uhpInfCone_iff.mpr ⟨hfn, hlt⟩)
    rw [show f^[n + 1] z₀ / f^[n] z₀ - 1 = (f^[n + 1] z₀ - f^[n] z₀) / f^[n] z₀ by
        field_simp [hfn_ne], norm_div]
    calc ‖f^[n + 1] z₀ - f^[n] z₀‖ / ‖f^[n] z₀‖
        ≤ (C₀ * (f^[n] z₀).im) / (δ * (f^[n] z₀).im) :=
          div_le_div₀ (mul_nonneg hC₀_nn hfn_pos.le) (hstep_bd n) (mul_pos hδ_pos hfn_pos)
            (hre_ge.trans (Complex.abs_re_le_norm _))
      _ = C₀ / δ := mul_div_mul_right _ _ hfn_pos.ne'
      _ < ε := hC₀_lt

end SublinearGrowth

/-! ### Section 3: Normalized Families, Zero/Positive Step Dichotomy, and Pommerenke's Core -/

section PommerenkeProof

open TauCeti

private noncomputable def uhpNormIterate (f : ℂ → ℂ) (z₀ : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  (f^[n] z - ((f^[n] z₀).re : ℂ)) / ((f^[n] z₀).im : ℂ)

private noncomputable def uhpNormStepMap (f : ℂ → ℂ) (z₀ : ℂ) (n : ℕ) (u : ℂ) : ℂ :=
  (f (((f^[n] z₀).re : ℂ) + ((f^[n] z₀).im : ℂ) * u) - ((f^[n] z₀).re : ℂ)) /
    ((f^[n] z₀).im : ℂ)

private lemma uhpNormIterate_mapsTo {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) (n : ℕ) :
    MapsTo (uhpNormIterate f z₀ n) upperHalfPlaneSet upperHalfPlaneSet := fun z hz ↦ by
  change 0 < (uhpNormIterate f z₀ n z).im; rw [uhpNormIterate, Complex.div_ofReal_im]
  simpa using div_pos (hf.1.2.1.iterate n hz) (hf.1.2.1.iterate n hz₀)

private lemma uhpNormIterate_apply_base {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) (n : ℕ) : uhpNormIterate f z₀ n z₀ = I := by
  rw [uhpNormIterate, show f^[n] z₀ - ((f^[n] z₀).re : ℂ) = ((f^[n] z₀).im : ℂ) * I by
      apply Complex.ext <;> simp,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (hf.1.2.1.iterate n hz₀).ne')]

private lemma uhpNormIterate_comp_self (f : ℂ → ℂ) (z₀ : ℂ) (n : ℕ) (z : ℂ)
    (hy : (f^[n] z₀).im ≠ 0) :
    uhpNormIterate f z₀ n (f z) = uhpNormStepMap f z₀ n (uhpNormIterate f z₀ n z) := by
  rw [uhpNormIterate, uhpNormStepMap, uhpNormIterate,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hy), add_sub_cancel,
    ← Function.iterate_succ_apply f n z, Function.iterate_succ_apply' f n z]

private lemma uhpNorm_shift_eq (f : ℂ → ℂ) (z₀ : ℂ) (n : ℕ) (u : ℂ) :
    (u - ((f^[n] z₀).re : ℂ)) / ((f^[n] z₀).im : ℂ) =
      (((f^[n] z₀).im⁻¹ : ℝ) : ℂ) * (u + (-((f^[n] z₀).re) : ℝ)) := by
  rw [div_eq_inv_mul, ← Complex.ofReal_inv, Complex.ofReal_neg, sub_eq_add_neg]

private lemma uhpNormIterate_hyperbolicDist_le {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) (n : ℕ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    uhpPoincareDist (uhpNormIterate f z₀ n z) I ≤ uhpPoincareDist z z₀ := by
  rw [uhpNormIterate, uhpNorm_shift_eq]
  conv_lhs => rhs; rw [← uhpNormIterate_apply_base hf hz₀ n, uhpNormIterate, uhpNorm_shift_eq]
  rw [uhpPoincareDist_mul_pos (inv_pos.mpr (hf.1.2.1.iterate n hz₀)), uhpPoincareDist_add_real]
  exact uhpPoincareDist_iterate_le hf.1.1 hf.1.2.1 hz hz₀ n

private lemma uhpNormStepMap_differentiableOn {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) (n : ℕ) :
    DifferentiableOn ℂ (uhpNormStepMap f z₀ n) upperHalfPlaneSet :=
  ((hf.1.1.comp ((differentiable_const _).add
    ((differentiable_const _).mul differentiable_id)).differentiableOn
    fun u hu ↦ show 0 < (((f^[n] z₀).re : ℂ) + ((f^[n] z₀).im : ℂ) * u).im by
      simpa using mul_pos (hf.1.2.1.iterate n hz₀) hu).sub (differentiableOn_const _)).div_const _

private lemma im_le_im_uhpNormStepMap {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) (n : ℕ) {u : ℂ} (hu : u ∈ upperHalfPlaneSet) :
    u.im ≤ (uhpNormStepMap f z₀ n u).im := by
  have hy_pos : 0 < (f^[n] z₀).im := hf.1.2.1.iterate n hz₀
  have him := hf.im_le_im (show 0 < (((f^[n] z₀).re : ℂ) + ((f^[n] z₀).im : ℂ) * u).im by
    simpa using mul_pos hy_pos hu)
  simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_add] at him
  rw [uhpNormStepMap, Complex.div_ofReal_im, sub_im, ofReal_im, sub_zero, le_div_iff₀ hy_pos]
  linarith

private lemma uhpNormStepMap_mapsTo {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) (n : ℕ) :
    MapsTo (uhpNormStepMap f z₀ n) upperHalfPlaneSet upperHalfPlaneSet := fun _ hu ↦
  lt_of_lt_of_le hu (im_le_im_uhpNormStepMap hf hz₀ n hu)

private lemma uhpNormStepMap_I {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) (n : ℕ) :
    uhpNormStepMap f z₀ n I = (((f^[n + 1] z₀).re - (f^[n] z₀).re) / (f^[n] z₀).im : ℝ) +
      (((f^[n + 1] z₀).im / (f^[n] z₀).im : ℝ) : ℂ) * I := by
  have hy_ne : ((f^[n] z₀).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hf.1.2.1.iterate n hz₀).ne'
  rw [uhpNormStepMap, Complex.re_add_im, ← Function.iterate_succ_apply' f n z₀]
  apply Complex.ext <;> simp [div_eq_mul_inv]

private lemma tendsto_step_quot_of_tendsto_uhpNormStepMap_I {f : ℂ → ℂ}
    (hf : IsParabolicAtInf f) {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet)
    {φ : ℕ → ℕ} {w : ℂ} (hw : Tendsto (fun k ↦ uhpNormStepMap f z₀ (φ k) I) atTop (𝓝 w)) :
    Tendsto (fun k ↦ ((f^[φ k + 1] z₀).re - (f^[φ k] z₀).re) / (f^[φ k] z₀).im) atTop (𝓝 w.re) ∧
    Tendsto (fun k ↦ (f^[φ k + 1] z₀).im / (f^[φ k] z₀).im) atTop (𝓝 w.im) :=
  ⟨(Complex.continuous_re.continuousAt.tendsto.comp hw).congr fun k ↦ by
      dsimp only [Function.comp_apply]; rw [uhpNormStepMap_I hf hz₀ (φ k)]; simp,
    (Complex.continuous_im.continuousAt.tendsto.comp hw).congr fun k ↦ by
      dsimp only [Function.comp_apply]; rw [uhpNormStepMap_I hf hz₀ (φ k)]; simp⟩

private lemma uhpNormStepMap_self_I {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) (n : ℕ) :
    uhpNormStepMap f z₀ n (uhpNormStepMap f z₀ n I) =
      (((f^[n + 1] z₀).re - (f^[n] z₀).re) / (f^[n] z₀).im : ℝ) +
        (((f^[n + 1] z₀).im / (f^[n] z₀).im : ℝ) : ℂ) * uhpNormStepMap f z₀ (n + 1) I := by
  have hy_ne : ((f^[n] z₀).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hf.1.2.1.iterate n hz₀).ne'
  have hy1_ne : ((f^[n + 1] z₀).im : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hf.1.2.1.iterate (n + 1) hz₀).ne'
  rw [uhpNormStepMap, uhpNormStepMap, uhpNormStepMap, Complex.re_add_im,
    ← Function.iterate_succ_apply' f n z₀, Complex.re_add_im, show ((f^[n] z₀).re : ℂ) +
      ((f^[n] z₀).im : ℂ) * ((f^[n + 1] z₀ - ((f^[n] z₀).re : ℂ)) / ((f^[n] z₀).im : ℂ)) =
      f^[n + 1] z₀ by field_simp [hy_ne]; ring, ← Function.iterate_succ_apply' f (n + 1) z₀]
  push_cast; field_simp [hy_ne, hy1_ne]; ring

private lemma uhpPseudoHyperbolicDist_uhpNormStepMap_I {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) (n : ℕ) :
    uhpPseudoHyperbolicDist (uhpNormStepMap f z₀ n I) I =
      uhpPseudoHyperbolicDist (f^[n + 1] z₀) (f^[n] z₀) := by
  rw [uhpNormStepMap, Complex.re_add_im, ← Function.iterate_succ_apply' f n z₀, uhpNorm_shift_eq]
  conv_lhs => rhs; rw [← uhpNormIterate_apply_base hf hz₀ n, uhpNormIterate, uhpNorm_shift_eq]
  rw [uhpPseudoHyperbolicDist_mul_pos (inv_pos.mpr (hf.1.2.1.iterate n hz₀)),
    uhpPseudoHyperbolicDist_add_real]

private lemma uhpNormStepMap_hyperbolicDist_le {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) (n : ℕ) {u : ℂ} (hu : u ∈ upperHalfPlaneSet) :
    uhpPoincareDist (uhpNormStepMap f z₀ n u) I ≤
      uhpPoincareDist u I + uhpPoincareDist (f z₀) z₀ := by
  have hg_maps := uhpNormStepMap_mapsTo hf hz₀ n; have hI : I ∈ upperHalfPlaneSet := by simp
  have htri := uhpPoincareDist_triangle (hg_maps hu) (hg_maps hI) hI
  have hsp := uhpPoincareDist_map_le (uhpNormStepMap_differentiableOn hf hz₀ n) hg_maps hu hI
  have hstep : uhpPoincareDist (uhpNormStepMap f z₀ n I) I ≤ uhpPoincareDist (f z₀) z₀ := by
    rw [uhpPoincareDist_def, uhpPseudoHyperbolicDist_uhpNormStepMap_I hf hz₀,
      ← uhpPoincareDist_def, Function.iterate_succ_apply',
      ← Function.iterate_succ_apply' f n z₀, Function.iterate_succ_apply f n z₀]
    exact uhpPoincareDist_iterate_le hf.1.1 hf.1.2.1 (hf.1.2.1 hz₀) hz₀ n
  linarith

private lemma montel_uhpNormIterate {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) (φ : ℕ → ℕ) :
    ∃ (ψ : ℕ → ℕ) (σ : ℂ → ℂ), StrictMono ψ ∧ DifferentiableOn ℂ σ upperHalfPlaneSet ∧
      MapsTo σ upperHalfPlaneSet upperHalfPlaneSet ∧
      TendstoLocallyUniformlyOn (fun k ↦ uhpNormIterate f z₀ (φ (ψ k))) σ atTop
        upperHalfPlaneSet ∧ σ z₀ = I := by
  obtain ⟨ψ, σ, hψ, hσ_diff, hσ_conv⟩ := montel isOpen_upperHalfPlaneSet
    (fun k ↦ ((differentiableOn_iterate_uhp hf.1.1 hf.1.2.1 (φ k)).sub
      (differentiableOn_const _)).div_const _)
    ((isLocallyBoundedOn_of_uhpPoincareDist_le hz₀ (uhpNormIterate_mapsTo hf hz₀) (D := 0)
      fun n z hz ↦ by rw [add_zero]; exact uhpNormIterate_hyperbolicDist_le hf hz₀ n hz).comp φ)
  exact ⟨ψ, σ, hψ, hσ_diff, mapsTo_of_tendstoLocallyUniformlyOn (uhpNormIterate_mapsTo hf hz₀)
      (fun n z hz ↦ uhpNormIterate_hyperbolicDist_le hf hz₀ n hz) hσ_conv,
    hσ_conv, tendsto_nhds_unique (hσ_conv.tendsto_at hz₀)
      (tendsto_const_nhds.congr fun k ↦ (uhpNormIterate_apply_base hf hz₀ (φ (ψ k))).symm)⟩

private lemma montel_uhpNormStepMap {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) (φ : ℕ → ℕ) :
    ∃ (ψ : ℕ → ℕ) (G : ℂ → ℂ), StrictMono ψ ∧ DifferentiableOn ℂ G upperHalfPlaneSet ∧
      MapsTo G upperHalfPlaneSet upperHalfPlaneSet ∧
      TendstoLocallyUniformlyOn (fun k ↦ uhpNormStepMap f z₀ (φ (ψ k))) G atTop
        upperHalfPlaneSet ∧ ∀ u ∈ upperHalfPlaneSet, u.im ≤ (G u).im := by
  obtain ⟨ψ, G, hψ, hG_diff, hG_conv⟩ := montel isOpen_upperHalfPlaneSet
    (fun k ↦ uhpNormStepMap_differentiableOn hf hz₀ (φ k))
    ((isLocallyBoundedOn_of_uhpPoincareDist_le (by simp) (uhpNormStepMap_mapsTo hf hz₀)
      (D := uhpPoincareDist (f z₀) z₀) fun n _ hu ↦
        uhpNormStepMap_hyperbolicDist_le hf hz₀ n hu).comp φ)
  exact ⟨ψ, G, hψ, hG_diff, mapsTo_of_tendstoLocallyUniformlyOn (uhpNormStepMap_mapsTo hf hz₀)
      (fun n u hu ↦ uhpNormStepMap_hyperbolicDist_le hf hz₀ n hu) hG_conv,
    hG_conv, fun u hu ↦ ge_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp
      (hG_conv.tendsto_at hu)) (Eventually.of_forall fun k ↦
      im_le_im_uhpNormStepMap hf hz₀ (φ (ψ k)) hu)⟩

private lemma uhpNormIterate_limit_abel {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) {φ : ℕ → ℕ} {σ G : ℂ → ℂ}
    (hσ_maps : MapsTo σ upperHalfPlaneSet upperHalfPlaneSet)
    (hG_diff : DifferentiableOn ℂ G upperHalfPlaneSet)
    (hσ_conv : TendstoLocallyUniformlyOn (fun k ↦ uhpNormIterate f z₀ (φ k))
      σ atTop upperHalfPlaneSet) (hG_conv : TendstoLocallyUniformlyOn
      (fun k ↦ uhpNormStepMap f z₀ (φ k)) G atTop upperHalfPlaneSet) :
    ∀ z ∈ upperHalfPlaneSet, σ (f z) = G (σ z) := fun z hz ↦
  tendsto_nhds_unique (hσ_conv.tendsto_at (hf.1.2.1 hz))
    ((hG_conv.tendsto_comp (hG_diff.continuousOn _ (hσ_maps hz)) (hσ_maps hz)
      (isOpen_upperHalfPlaneSet.nhdsWithin_eq (hσ_maps hz) ▸
        hσ_conv.tendsto_at hz)).congr fun k ↦
      (uhpNormIterate_comp_self f z₀ (φ k) z (hf.1.2.1.iterate (φ k) hz₀).ne').symm)

private lemma tendstoLocallyUniformlyOn_uhpNormStepMap_id_of_zero {f : ℂ → ℂ}
    (hf : IsParabolicAtInf f) {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet)
    (hρ0 : Tendsto (fun n : ℕ ↦ uhpPseudoHyperbolicDist (f^[n + 1] z₀) (f^[n] z₀)) atTop (𝓝 0)) :
    TendstoLocallyUniformlyOn (uhpNormStepMap f z₀) id atTop upperHalfPlaneSet := by
  have hI : I ∈ upperHalfPlaneSet := by simp
  refine tendstoLocallyUniformlyOn_of_forall_subseq isOpen_upperHalfPlaneSet fun φ hφ ↦ ?_
  obtain ⟨ψ, G, hψ, hG_diff, hG_maps, hG_conv, hG_im⟩ := montel_uhpNormStepMap hf hz₀ φ
  have hGI : G I = I := (uhpPseudoHyperbolicDist_eq_zero_iff (hG_maps hI) hI).mp
    (tendsto_nhds_unique ((continuousAt_uhpPseudoHyperbolicDist_I (hG_maps hI)).tendsto.comp
      (hG_conv.tendsto_at hI)) ((hρ0.comp (hφ.comp hψ).tendsto_atTop).congr fun k ↦
      (uhpPseudoHyperbolicDist_uhpNormStepMap_I hf hz₀ (φ (ψ k))).symm))
  have hΨ_max : IsMaxOn (norm ∘ fun u ↦ Complex.exp (I * (G u - u))) upperHalfPlaneSet I :=
    fun u hu ↦ by
      change ‖Complex.exp (I * (G u - u))‖ ≤ ‖Complex.exp (I * (G I - I))‖
      rw [Complex.norm_exp, Complex.norm_exp, hGI, sub_self, mul_zero, zero_re, Real.exp_zero,
        Real.exp_le_one_iff]
      simp only [mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, sub_im, neg_nonpos]
      linarith [hG_im u hu]
  have hΨ_eq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_halfSpace_im_gt 0).isPreconnected isOpen_upperHalfPlaneSet
    (((hG_diff.sub differentiableOn_id).const_mul I).cexp) hI hΨ_max
  have him_zero : ∀ u ∈ upperHalfPlaneSet, (G u - u).im = 0 := fun u hu ↦ by
    have hnorm := congrArg norm (hΨ_eq hu)
    dsimp only [Function.const_apply, Pi.sub_apply, id_eq] at hnorm
    rw [Complex.norm_exp, Complex.norm_exp, hGI, sub_self, mul_zero, zero_re] at hnorm
    have hre := Real.exp_injective hnorm
    simp only [mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, sub_im] at hre
    rw [sub_im]; linarith
  obtain ⟨c, hc⟩ := ((hG_diff.sub differentiableOn_id).analyticOnNhd
    isOpen_upperHalfPlaneSet).eq_const_of_im_eq_const him_zero isOpen_upperHalfPlaneSet
    ((convex_halfSpace_im_gt 0).isConnected ⟨I, by simp⟩)
  have hc0 : c = 0 := by simpa [hGI] using (hc I hI).symm
  exact ⟨ψ, G, hψ, hG_conv, fun u hu ↦ sub_eq_zero.mp (by simpa [hc0] using hc u hu)⟩

private lemma pommerenke_zero_step {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet)
    (hρ0 : Tendsto (fun n : ℕ ↦ uhpPseudoHyperbolicDist (f^[n + 1] z₀) (f^[n] z₀)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (f^[n + 1] z₀).im / (f^[n] z₀).im) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ ↦ ((f^[n + 1] z₀).re - (f^[n] z₀).re) / (f^[n] z₀).im) atTop (𝓝 0) ∧
    (∃ (σ : ℂ → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ DifferentiableOn ℂ σ upperHalfPlaneSet ∧
      MapsTo σ upperHalfPlaneSet upperHalfPlaneSet ∧ σ z₀ = I ∧
      TendstoLocallyUniformlyOn (fun k ↦ uhpNormIterate f z₀ (φ k)) σ atTop upperHalfPlaneSet ∧
      ∀ z ∈ upperHalfPlaneSet, σ (f z) = σ z + (0 : ℝ)) ∧
    (∀ w ∈ upperHalfPlaneSet,
      Tendsto (fun n : ℕ ↦ uhpPseudoHyperbolicDist (f^[n + 1] w) (f^[n] w)) atTop (𝓝 0)) := by
  have hg_lim := tendstoLocallyUniformlyOn_uhpNormStepMap_id_of_zero hf hz₀ hρ0
  obtain ⟨ha0, him1⟩ :=
    tendsto_step_quot_of_tendsto_uhpNormStepMap_I hf hz₀ (φ := id) (hg_lim.tendsto_at (by simp))
  simp only [id_eq, I_re, I_im] at ha0 him1
  obtain ⟨φ, σ, hφ, hσ_diff, hσ_maps, hσ_conv, hσ_base⟩ := montel_uhpNormIterate hf hz₀ id
  have hσ_abel := uhpNormIterate_limit_abel hf hz₀ hσ_maps differentiableOn_id hσ_conv
    (tendstoLocallyUniformlyOn_comp_tendsto hg_lim hφ.tendsto_atTop)
  refine ⟨him1, ha0, ⟨σ, φ, hφ, hσ_diff, hσ_maps, hσ_base, hσ_conv,
      fun z hz ↦ by simpa using hσ_abel z hz⟩, fun w hw ↦ ?_⟩
  set r : ℝ := uhpPoincareDist w z₀
  let K : Set ℂ := ((↑) : ℍ → ℂ) '' closedBall (UpperHalfPlane.I : ℍ) (2 * r)
  have hK_cpt : IsCompact K := by
    dsimp only [K]; rw [UpperHalfPlane.image_coe_closedBall]; exact isCompact_closedBall _ _
  have hK_mem : ∀ n : ℕ, uhpNormIterate f z₀ n w ∈ K := fun n ↦
    ⟨⟨uhpNormIterate f z₀ n w, uhpNormIterate_mapsTo hf hz₀ n hw⟩, by
      rw [mem_closedBall, ← two_mul_uhpPoincareDist_eq_dist, UpperHalfPlane.coe_mk,
        UpperHalfPlane.coe_I]
      exact mul_le_mul_of_nonneg_left (uhpNormIterate_hyperbolicDist_le hf hz₀ n hw) zero_le_two,
      rfl⟩
  have hK_unif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_upperHalfPlaneSet).mp
    hg_lim K (by rintro _ ⟨u, _, rfl⟩; exact u.im_pos) hK_cpt
  have hdiff0 : Tendsto (fun n ↦ ‖uhpNormStepMap f z₀ n (uhpNormIterate f z₀ n w) -
      uhpNormIterate f z₀ n w‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hK_unif) ε hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    simpa [Real.dist_eq, Complex.dist_eq, norm_sub_rev] using
      hN n hn (uhpNormIterate f z₀ n w) (hK_mem n)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hdiff0.mul (tendsto_const_nhds (x := Real.exp (2 * r))))
    (fun _ ↦ uhpPseudoHyperbolicDist_nonneg _ _) fun n ↦ ?_
  have hy_pos : 0 < (f^[n] z₀).im := hf.1.2.1.iterate n hz₀
  have hrho_eq : uhpPseudoHyperbolicDist (f^[n + 1] w) (f^[n] w) =
      uhpPseudoHyperbolicDist (uhpNormStepMap f z₀ n (uhpNormIterate f z₀ n w))
        (uhpNormIterate f z₀ n w) := by
    symm; rw [← uhpNormIterate_comp_self f z₀ n w hy_pos.ne', uhpNormIterate,
      ← Function.iterate_succ_apply f n w, uhpNorm_shift_eq, uhpNormIterate, uhpNorm_shift_eq,
      uhpPseudoHyperbolicDist_mul_pos (inv_pos.mpr hy_pos), uhpPseudoHyperbolicDist_add_real]
  rw [hrho_eq, uhpPseudoHyperbolicDist_def, norm_div]
  set u₁ := uhpNormStepMap f z₀ n (uhpNormIterate f z₀ n w)
  set u₀ := uhpNormIterate f z₀ n w
  have hu₀_pos : 0 < u₀.im := uhpNormIterate_mapsTo hf hz₀ n hw
  have hu₁_pos : 0 < u₁.im := uhpNormStepMap_mapsTo hf hz₀ n hu₀_pos
  have hden_ge : u₀.im ≤ ‖u₁ - starRingEnd ℂ u₀‖ := by
    have him : u₀.im ≤ |(u₁ - starRingEnd ℂ u₀).im| := by
      simp only [sub_im, conj_im, sub_neg_eq_add]
      rw [abs_of_pos (add_pos hu₁_pos hu₀_pos)]; linarith
    exact him.trans (Complex.abs_im_le_norm _)
  have him_low := exp_neg_two_mul_le_im hu₀_pos (uhpNormIterate_hyperbolicDist_le hf hz₀ n hw)
  refine (div_le_div_of_nonneg_left (norm_nonneg _) hu₀_pos hden_ge).trans ?_
  rw [div_le_iff₀ hu₀_pos]
  have h1_le : 1 ≤ Real.exp (2 * r) * u₀.im := by
    have := mul_le_mul_of_nonneg_left him_low (Real.exp_pos (2 * r)).le
    rwa [neg_mul, Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos _).ne'] at this
  calc ‖u₁ - u₀‖ = ‖u₁ - u₀‖ * 1 := (mul_one _).symm
    _ ≤ ‖u₁ - u₀‖ * (Real.exp (2 * r) * u₀.im) := mul_le_mul_of_nonneg_left h1_le (norm_nonneg _)
    _ = ‖u₁ - u₀‖ * Real.exp (2 * r) * u₀.im := by ring

private lemma cayley_automorphism_eq_affine_of_im_le {G : ℂ → ℂ}
    (hGd : DifferentiableOn ℂ G upperHalfPlaneSet)
    (hGm : MapsTo G upperHalfPlaneSet upperHalfPlaneSet)
    (hGim : ∀ u ∈ upperHalfPlaneSet, u.im ≤ (G u).im)
    (hGiso : uhpPseudoHyperbolicDist (G (G I)) (G I) = uhpPseudoHyperbolicDist (G I) I)
    (hGne : G I ≠ I) :
    ∃ (r d : ℝ), 1 ≤ r ∧ ∀ u ∈ upperHalfPlaneSet, G u = (r : ℂ) * u + (d : ℂ) := by
  have hI : I ∈ upperHalfPlaneSet := by simp
  let Φ := uhpToDiscConj 1 G; let w₀ : ℂ := uhpToDisc 1 (G I)
  have hΦd := differentiableOn_uhpToDiscConj norm_one hGd hGm
  have hΦm := mapsTo_uhpToDiscConj norm_one hGm
  have hw₀_ball : w₀ ∈ ball (0 : ℂ) 1 := (bijOn_uhpToDisc norm_one).mapsTo (hGm hI)
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ hGne ((bijOn_uhpToDisc norm_one).injOn (hGm hI) hI
    (by simpa [w₀, uhpToDisc_I] using h0))
  have hΦ0 : Φ 0 = w₀ := by
    rw [show Φ = uhpToDiscConj 1 G from rfl, uhpToDiscConj_def, cayleyToUHP_zero one_ne_zero]
  have hΦw₀ : Φ w₀ = uhpToDisc 1 (G (G I)) := by
    rw [show Φ = uhpToDiscConj 1 G from rfl, uhpToDiscConj_def,
      cayleyToUHP_uhpToDisc norm_one (add_I_ne_zero_of_uhp (hGm hI))]
  have hΦiso : pseudoHyperbolicExpr (Φ w₀) (Φ 0) = pseudoHyperbolicExpr w₀ 0 := by
    rw [hΦw₀, hΦ0, pseudoHyperbolicExpr_uhpToDisc norm_one (hGm (hGm hI)) (hGm hI)]
    conv_rhs => rw [show (0 : ℂ) = uhpToDisc 1 I from (uhpToDisc_I 1).symm,
      pseudoHyperbolicExpr_uhpToDisc norm_one (hGm hI) hI]
    exact hGiso
  have hΦ_bij := bijOn_ball_of_pseudoHyperbolicExpr_map_eq hΦd hΦm hw₀_ball
    (mem_ball_self one_pos) hw₀_ne hΦiso
  have hG_surj : SurjOn G upperHalfPlaneSet upperHalfPlaneSet := fun w hw ↦ by
    obtain ⟨v, hv_ball, hv_eq⟩ := hΦ_bij.surjOn ((bijOn_uhpToDisc norm_one).mapsTo hw)
    have hz : cayleyToUHP 1 v ∈ upperHalfPlaneSet := (bijOn_cayleyToUHP norm_one).mapsTo hv_ball
    exact ⟨cayleyToUHP 1 v, hz, (bijOn_uhpToDisc norm_one).injOn (hGm hz) hw
      (by simpa [Φ, uhpToDiscConj_def] using hv_eq)⟩
  obtain ⟨u₀, a, hΦ_eq⟩ :=
    exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv_of_pseudoHyperbolicExpr_map_eq
      hΦd hΦm hw₀_ball (mem_ball_self one_pos) hw₀_ne hΦiso
  set u_c : ℂ := (u₀ : ℂ); set a_c : ℂ := (a : ℂ)
  have hu_norm : ‖u_c‖ = 1 := Circle.norm_coe u₀; have ha_norm : ‖a_c‖ < 1 := a.norm_lt_one
  have ha_conj_norm : ‖starRingEnd ℂ a_c‖ < 1 := by simpa [RCLike.norm_conj] using ha_norm
  have h1ca_ne : 1 - starRingEnd ℂ a_c ≠ 0 := fun h ↦
    ha_conj_norm.ne (by rw [show starRingEnd ℂ a_c = 1 by linear_combination -h, norm_one])
  let ψ : ℂ → ℂ := fun ζ ↦ u_c * ((ζ - a_c) / (1 - starRingEnd ℂ a_c * ζ))
  have hG_cayley : ∀ z ∈ upperHalfPlaneSet, G z = cayleyToUHP 1 (ψ (uhpToDisc 1 z)) := fun z hz ↦ by
    have hΦv : Φ (uhpToDisc 1 z) = uhpToDisc 1 (G z) := by
      rw [show Φ = uhpToDiscConj 1 G from rfl, uhpToDiscConj_def,
        cayleyToUHP_uhpToDisc norm_one (add_I_ne_zero_of_uhp hz)]
    have hψv : Φ (uhpToDisc 1 z) = ψ (uhpToDisc 1 z) := by
      simpa [Φ, ψ, u_c, a_c, coe_unitDiscStandardAutomorphismEquiv_apply] using
        hΦ_eq (Complex.UnitDisc.mk _ (mem_ball_zero_iff.mp ((bijOn_uhpToDisc norm_one).mapsTo hz)))
    rw [← hψv, hΦv, cayleyToUHP_uhpToDisc norm_one (add_I_ne_zero_of_uhp (hGm hz))]
  have hψ1 : ψ 1 = 1 := by
    by_contra hne
    have hψ_cont : ContinuousAt ψ 1 := continuousAt_const.mul ((continuousAt_id.sub
      continuousAt_const).div (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
      (by simpa using h1ca_ne))
    have hS_cont : ContinuousAt (cayleyToUHP 1) (ψ 1) := by
      rw [show cayleyToUHP 1 = fun w : ℂ ↦ I * (1 + w) / (1 - w) from funext cayleyToUHP_one]
      exact (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div
        (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr (Ne.symm hne))
    have hv_lim : Tendsto (fun y : ℝ ↦ uhpToDisc 1 ((y : ℂ) * I)) atTop (𝓝 1) := by
      rw [Metric.tendsto_atTop]; intro ε hε; refine ⟨max (2 / ε) 1, fun y hy ↦ ?_⟩
      have hy_pos : 0 < y := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hy)
      rw [Complex.dist_eq, uhpToDisc_sub_eq (add_I_ne_zero_of_uhp (mul_I_mem_uhp hy_pos)),
        norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
        norm_one, mul_one, show (y : ℂ) * I + I = ((y + 1 : ℝ) : ℂ) * I by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_I, mul_one,
        div_lt_iff₀ (by positivity)]
      have hlt : 2 / ε < y + 1 := lt_of_le_of_lt (le_trans (le_max_left _ _) hy) (by linarith)
      linarith [(div_lt_iff₀ hε).mp hlt]
    have hG_lim : Tendsto (fun y : ℝ ↦ (G ((y : ℂ) * I)).im) atTop (𝓝 (cayleyToUHP 1 (ψ 1)).im) :=
      ((Complex.continuous_im.continuousAt.comp (hS_cont.comp hψ_cont)).tendsto.comp hv_lim).congr'
        ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ by
          dsimp only [Function.comp_apply]; rw [← hG_cayley _ (mul_I_mem_uhp hy)])
    have hG_top : Tendsto (fun y : ℝ ↦ (G ((y : ℂ) * I)).im) atTop atTop :=
      Filter.tendsto_atTop.mpr fun M ↦ (eventually_gt_atTop (max M 0)).mono fun y hy ↦
        (le_max_left M 0).trans (hy.le.trans (by
          simpa using hGim _ (mul_I_mem_uhp (lt_of_le_of_lt (le_max_right M 0) hy))))
    exact not_tendsto_atTop_of_tendsto_nhds hG_lim hG_top
  have hu_eq : u_c * (1 - a_c) = 1 - starRingEnd ℂ a_c := by
    have h1 : u_c * ((1 - a_c) / (1 - starRingEnd ℂ a_c)) = 1 := by simpa [ψ] using hψ1
    rwa [mul_div_assoc', div_eq_one_iff_eq h1ca_ne] at h1
  set A : ℂ := 1 + u_c * a_c
  have hA_ne : A ≠ 0 := fun hA0 ↦ ha_norm.ne (by
    have hn : ‖u_c * a_c‖ = 1 := by
      rw [show u_c * a_c = -1 by linear_combination hA0, norm_neg, norm_one]
    rwa [norm_mul, hu_norm, one_mul] at hn)
  set r_c : ℂ := ((1 - u_c * a_c) + (u_c - starRingEnd ℂ a_c)) / (2 * A)
  set d_c : ℂ := I * ((1 - u_c * a_c) - (u_c - starRingEnd ℂ a_c)) / (2 * A)
  have hG_aff : ∀ z ∈ upperHalfPlaneSet, G z = r_c * z + d_c := fun z hz ↦ by
    set v : ℂ := uhpToDisc 1 z
    have hv_lt : ‖v‖ < 1 := mem_ball_zero_iff.mp ((bijOn_uhpToDisc norm_one).mapsTo hz)
    have h1cav_ne : 1 - starRingEnd ℂ a_c * v ≠ 0 := fun h0 ↦ by
      have h1 : ‖starRingEnd ℂ a_c * v‖ = 1 := by
        simpa using (congrArg norm (sub_eq_zero.mp h0)).symm
      rw [norm_mul] at h1; linarith [mul_lt_mul' ha_conj_norm.le hv_lt (norm_nonneg _) one_pos]
    have hv1_ne : 1 - v ≠ 0 := fun h0 ↦
      hv_lt.ne (by rw [show v = 1 by linear_combination -h0, norm_one])
    have h1_sub : 1 - ψ v = A * (1 - v) / (1 - starRingEnd ℂ a_c * v) := by
      have hnum : (1 - starRingEnd ℂ a_c * v) - u_c * (v - a_c) = A * (1 - v) := by
        dsimp only [A]; linear_combination -v * hu_eq
      dsimp only [ψ]; rw [mul_div_assoc', one_sub_div h1cav_ne, hnum]
    have h1_add : 1 + ψ v = ((1 - starRingEnd ℂ a_c * v) + u_c * (v - a_c)) /
        (1 - starRingEnd ℂ a_c * v) := by dsimp only [ψ]; rw [mul_div_assoc', one_add_div h1cav_ne]
    rw [hG_cayley z hz, cayleyToUHP_one, h1_add, h1_sub,
      show I * (((1 - starRingEnd ℂ a_c * v + u_c * (v - a_c)) /
        (1 - starRingEnd ℂ a_c * v))) / (A * (1 - v) / (1 - starRingEnd ℂ a_c * v)) =
        I * ((1 - starRingEnd ℂ a_c * v) + u_c * (v - a_c)) / (A * (1 - v)) by
          field_simp [h1cav_ne, hA_ne, hv1_ne], show v = (z - I) / (z + I) from uhpToDisc_one z]
    dsimp only [r_c, d_c]; field_simp [add_I_ne_zero_of_uhp hz, hA_ne, Complex.I_ne_zero]; ring
  have hr_im : r_c.im = 0 := by
    by_contra hne; set x : ℝ := -(r_c.re + d_c.im) / r_c.im
    have hmem : (x : ℂ) + I ∈ upperHalfPlaneSet := by change 0 < ((x : ℂ) + I).im; simp
    have him := hGim _ hmem; rw [hG_aff _ hmem] at him
    simp only [add_im, mul_im, add_re, ofReal_re, I_re, add_zero, ofReal_im, I_im, zero_add,
      mul_one] at him; have := mul_div_cancel₀ (-(r_c.re + d_c.im)) hne; linarith
  have hr_ge : 1 ≤ r_c.re := by
    by_contra hlt; push Not at hlt; set y : ℝ := (|d_c.im| + 1) / (1 - r_c.re)
    have hy_pos : 0 < y := div_pos (by positivity) (sub_pos.mpr hlt)
    have him := hGim _ (mul_I_mem_uhp hy_pos); rw [hG_aff _ (mul_I_mem_uhp hy_pos)] at him
    simp only [mul_im, ofReal_re, I_re, mul_zero, ofReal_im, I_im, add_zero, zero_mul, add_im,
      mul_re, sub_zero, hr_im] at him
    have := mul_div_cancel₀ (|d_c.im| + 1) (sub_pos.mpr hlt).ne'; linarith [le_abs_self d_c.im]
  have hd_nn : 0 ≤ d_c.im := by
    by_contra hlt; push Not at hlt; set y : ℝ := -d_c.im / (2 * r_c.re)
    have hy_pos : 0 < y := div_pos (neg_pos.mpr hlt) (by linarith)
    have him : 0 < (G ((y : ℂ) * I)).im := hGm (mul_I_mem_uhp hy_pos)
    rw [hG_aff _ (mul_I_mem_uhp hy_pos)] at him
    simp only [add_im, mul_im, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_zero, hr_im, add_zero] at him
    have hmul : r_c.re * y = -d_c.im / 2 := by
      dsimp only [y]; field_simp [show r_c.re ≠ 0 by linarith]
    linarith
  have hd_le : d_c.im ≤ 0 := by
    by_contra hgt; push Not at hgt; obtain ⟨z, hz, hGz⟩ := hG_surj (mul_I_mem_uhp (half_pos hgt))
    have him := congrArg Complex.im hGz; rw [hG_aff z hz] at him
    simp only [add_im, mul_im, hr_im, zero_mul, add_zero, ofReal_im, I_re, I_im, mul_one,
      ofReal_re] at him; linarith [mul_pos (by linarith : 0 < r_c.re) hz]
  refine ⟨r_c.re, d_c.re, hr_ge, fun u hu ↦ ?_⟩; rw [hG_aff u hu]
  have hr_eq : r_c = (r_c.re : ℂ) := Complex.ext rfl (by simp [hr_im])
  have hd_eq : d_c = (d_c.re : ℂ) := Complex.ext rfl (by simp [le_antisymm hd_le hd_nn])
  conv_lhs => rw [hr_eq, hd_eq]

private lemma pommerenke_pos_step_limit_eq_add {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    (hρ_lim : Tendsto (fun n : ℕ ↦ uhpPseudoHyperbolicDist (f^[n + 1] z₀) (f^[n] z₀))
      atTop (𝓝 ρ))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {G : ℂ → ℂ}
    (hG_diff : DifferentiableOn ℂ G upperHalfPlaneSet)
    (hG_conv : TendstoLocallyUniformlyOn (fun k ↦ uhpNormStepMap f z₀ (φ k))
      G atTop upperHalfPlaneSet) :
    ∃ d : ℝ, |d| = 2 * ρ / Real.sqrt (1 - ρ ^ 2) ∧
      ∀ u ∈ upperHalfPlaneSet, G u = u + (d : ℂ) := by
  have hI : I ∈ upperHalfPlaneSet := by simp
  obtain ⟨ψ₁, G₁, hψ₁, _, hG₁_maps, hG₁_conv, _⟩ := montel_uhpNormStepMap hf hz₀ (fun k ↦ φ k + 1)
  obtain ⟨ψ₂, σ, hψ₂, hσ_diff, hσ_maps, hσ_conv, hσ_base⟩ :=
    montel_uhpNormIterate hf hz₀ (fun j ↦ φ (ψ₁ j))
  let η : ℕ → ℕ := fun k ↦ φ (ψ₁ (ψ₂ k))
  have hG_conv' := tendstoLocallyUniformlyOn_comp_tendsto hG_conv (hψ₁.comp hψ₂).tendsto_atTop
  have hG₁_conv' := tendstoLocallyUniformlyOn_comp_tendsto hG₁_conv hψ₂.tendsto_atTop
  have hη : StrictMono η := hφ.comp (hψ₁.comp hψ₂)
  have hG_maps := mapsTo_of_tendstoLocallyUniformlyOn (uhpNormStepMap_mapsTo hf hz₀)
    (fun n u hu ↦ uhpNormStepMap_hyperbolicDist_le hf hz₀ n hu) hG_conv'
  have hG_im : ∀ u ∈ upperHalfPlaneSet, u.im ≤ (G u).im := fun u hu ↦
    ge_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp (hG_conv'.tendsto_at hu))
      (Eventually.of_forall fun k ↦ im_le_im_uhpNormStepMap hf hz₀ (η k) hu)
  have hGGI : G (G I) = ((G I).re : ℂ) + ((G I).im : ℂ) * G₁ I := by
    have hLHS := hG_conv'.tendsto_comp (hG_diff.continuousOn _ (hG_maps hI)) (hG_maps hI)
      (isOpen_upperHalfPlaneSet.nhdsWithin_eq (hG_maps hI) ▸ hG_conv'.tendsto_at hI)
    obtain ⟨ha_at, hc_at⟩ :=
      tendsto_step_quot_of_tendsto_uhpNormStepMap_I hf hz₀ (hG_conv'.tendsto_at hI)
    have hRHS : Tendsto (fun k ↦ uhpNormStepMap f z₀ (η k) (uhpNormStepMap f z₀ (η k) I))
        atTop (𝓝 (((G I).re : ℂ) + ((G I).im : ℂ) * G₁ I)) :=
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp ha_at).add
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hc_at).mul
          (hG₁_conv'.tendsto_at hI))).congr fun k ↦ (uhpNormStepMap_self_I hf hz₀ (η k)).symm
    exact tendsto_nhds_unique hLHS hRHS
  have hρ_GI : uhpPseudoHyperbolicDist (G I) I = ρ := tendsto_nhds_unique
    ((continuousAt_uhpPseudoHyperbolicDist_I (hG_maps hI)).tendsto.comp (hG_conv'.tendsto_at hI))
    ((hρ_lim.comp hη.tendsto_atTop).congr fun k ↦
      (uhpPseudoHyperbolicDist_uhpNormStepMap_I hf hz₀ (η k)).symm)
  have hρ_G1I : uhpPseudoHyperbolicDist (G₁ I) I = ρ := tendsto_nhds_unique
    ((continuousAt_uhpPseudoHyperbolicDist_I (hG₁_maps hI)).tendsto.comp (hG₁_conv'.tendsto_at hI))
    ((hρ_lim.comp (tendsto_atTop_mono (fun k ↦ Nat.le_succ (η k)) hη.tendsto_atTop)).congr
      fun k ↦ (uhpPseudoHyperbolicDist_uhpNormStepMap_I hf hz₀ (η k + 1)).symm)
  have hGiso : uhpPseudoHyperbolicDist (G (G I)) (G I) = uhpPseudoHyperbolicDist (G I) I := by
    rw [hGGI]; conv_lhs => rhs; rw [(Complex.re_add_im (G I)).symm]
    rw [show ((G I).re : ℂ) + ((G I).im : ℂ) * G₁ I =
        ((G I).im : ℂ) * G₁ I + ((G I).re : ℂ) by ring,
      show ((G I).re : ℂ) + ((G I).im : ℂ) * I =
        ((G I).im : ℂ) * I + ((G I).re : ℂ) by ring,
      uhpPseudoHyperbolicDist_add_real, uhpPseudoHyperbolicDist_mul_pos (hG_maps hI),
      hρ_G1I, hρ_GI]
  have hGne : G I ≠ I := fun h0 ↦ by rw [h0, uhpPseudoHyperbolicDist_self] at hρ_GI; linarith
  obtain ⟨r, d, hr_ge, hG_aff⟩ :=
    cayley_automorphism_eq_affine_of_im_le hG_diff hG_maps hG_im hGiso hGne
  have hσ_abel := uhpNormIterate_limit_abel hf hz₀ hσ_maps hG_diff hσ_conv hG_conv'
  have hσ_im : ∀ k : ℕ, (σ (f^[k] z₀)).im = r ^ k := fun k ↦ by
    induction k with
    | zero => simp [hσ_base]
    | succ k ih =>
      rw [Function.iterate_succ_apply', hσ_abel _ (hf.1.2.1.iterate k hz₀),
        hG_aff _ (hσ_maps (hf.1.2.1.iterate k hz₀))]
      simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, ih]; ring
  have hlog_le : ∀ k : ℕ, 1 ≤ k →
      Real.log r ≤ 2 * (uhpPoincareDist (f^[k] z₀) z₀ / (k : ℝ)) := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hhar := im_le_im_mul_exp_two_mul_uhpPoincareDist (hσ_maps hz₀)
      (hσ_maps (hf.1.2.1.iterate k hz₀))
    have hsp := uhpPoincareDist_map_le hσ_diff hσ_maps hz₀ (hf.1.2.1.iterate k hz₀)
    rw [hσ_base, I_im, one_mul, hσ_im k] at hhar; rw [hσ_base] at hsp
    have hle_exp : r ^ k ≤ Real.exp (2 * uhpPoincareDist (f^[k] z₀) z₀) :=
      hhar.trans (Real.exp_le_exp.mpr (by rw [uhpPoincareDist_comm z₀ _] at hsp; linarith))
    have hlog := Real.log_le_log (pow_pos (by linarith) k) hle_exp
    rw [Real.log_pow, Real.log_exp] at hlog; rw [mul_div_assoc', le_div_iff₀ hk_pos]; linarith
  have hlog_le_0 : Real.log r ≤ 0 := ge_of_tendsto (by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
        (hf.tendsto_uhpPoincareDist_div_zero hz₀))
    ((eventually_ge_atTop 1).mono hlog_le)
  have hr_eq_1 : r = 1 := by
    have hexp := congrArg Real.exp (le_antisymm hlog_le_0 (Real.log_nonneg hr_ge))
    rwa [Real.exp_log (by linarith), Real.exp_zero] at hexp
  have h_abs : |d| = 2 * ρ / Real.sqrt (1 - ρ ^ 2) := by
    rw [hG_aff I hI, hr_eq_1, Complex.ofReal_one, one_mul,
      uhpPseudoHyperbolicDist_I_add_real] at hρ_GI
    have hpos_s : 0 < Real.sqrt (d ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
    have hpos_1 : 0 < 1 - ρ ^ 2 := by nlinarith [hρ_pos, hρ_lt]
    have hsq1 : d ^ 2 = ρ ^ 2 * (d ^ 2 + 4) := by
      have := congrArg (· ^ 2) ((div_eq_iff hpos_s.ne').mp hρ_GI)
      rwa [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at this
    have hsq3 : d ^ 2 = (2 * ρ / Real.sqrt (1 - ρ ^ 2)) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hpos_1.le]; field_simp [hpos_1.ne']; linarith
    rw [← Real.sqrt_sq_eq_abs, hsq3, Real.sqrt_sq (by positivity)]
  exact ⟨d, h_abs, fun u hu ↦ by rw [hG_aff u hu, hr_eq_1, Complex.ofReal_one, one_mul]⟩

private lemma tendsto_of_abs_tendsto_pos_of_sub_succ_tendsto_zero_aux {a : ℕ → ℝ} {B : ℝ} {N : ℕ}
    (hB : 0 < B) (habs : Tendsto (fun n ↦ |a n|) atTop (𝓝 B))
    (hbd_abs : ∀ n ≥ N, B / 2 < |a n|) (hbd_diff : ∀ n ≥ N, |a (n + 1) - a n| < B)
    (hsign : 0 ≤ a N) : Tendsto a atTop (𝓝 B) := by
  have hpos : ∀ k : ℕ, 0 < a (N + k) := fun k ↦ by
    induction k with
    | zero =>
      have h := hbd_abs N le_rfl; rw [abs_of_nonneg hsign] at h; simpa using h.trans' (by linarith)
    | succ k ih =>
      by_contra hle; push Not at hle
      have h1 := hbd_abs (N + k) (Nat.le_add_right N k)
      have h2 := hbd_abs (N + (k + 1)) (by omega)
      have h3 := hbd_diff (N + k) (Nat.le_add_right N k)
      rw [abs_of_pos ih] at h1; rw [abs_of_nonpos hle, ← Nat.add_assoc] at h2
      have h4 : a (N + k) - a (N + k + 1) ≤ |a (N + k + 1) - a (N + k)| := by
        rw [abs_sub_comm]; exact le_abs_self _
      linarith
  refine habs.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; exact abs_of_pos (hpos k)

private lemma tendsto_of_abs_tendsto_pos_of_sub_succ_tendsto_zero {a : ℕ → ℝ} {B : ℝ}
    (hB : 0 < B) (habs : Tendsto (fun n ↦ |a n|) atTop (𝓝 B))
    (hdiff : Tendsto (fun n ↦ a (n + 1) - a n) atTop (𝓝 0)) :
    ∃ b : ℝ, |b| = B ∧ Tendsto a atTop (𝓝 b) := by
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp habs (B / 2) (half_pos hB)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hdiff B hB; set N : ℕ := max N₁ N₂
  have hbd_abs : ∀ n ≥ N, B / 2 < |a n| := fun n hn ↦ by
    have h := hN₁ n (le_trans (le_max_left N₁ N₂) hn); rw [Real.dist_eq, abs_lt] at h; linarith
  have hbd_diff : ∀ n ≥ N, |a (n + 1) - a n| < B := fun n hn ↦ by
    simpa [Real.dist_eq] using hN₂ n (le_trans (le_max_right N₁ N₂) hn)
  by_cases hsign : 0 ≤ a N
  · exact ⟨B, abs_of_pos hB,
      tendsto_of_abs_tendsto_pos_of_sub_succ_tendsto_zero_aux hB habs hbd_abs hbd_diff hsign⟩
  · have hpos := tendsto_of_abs_tendsto_pos_of_sub_succ_tendsto_zero_aux (a := fun n ↦ -a n) hB
      (by simpa [abs_neg] using habs) (fun n hn ↦ by simpa [abs_neg] using hbd_abs n hn)
      (fun n hn ↦ by
        rw [show -a (n + 1) - -a n = -(a (n + 1) - a n) by ring, abs_neg]; exact hbd_diff n hn)
      (by linarith)
    exact ⟨-B, by simp [abs_of_pos hB], by simpa using hpos.neg⟩

private lemma pommerenke_pos_step {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    (hρ_lim : Tendsto (fun n : ℕ ↦ uhpPseudoHyperbolicDist (f^[n + 1] z₀) (f^[n] z₀))
      atTop (𝓝 ρ)) :
    ∃ b : ℝ, ρ = |b| / Real.sqrt (b ^ 2 + 4) ∧
      Tendsto (fun n : ℕ ↦ (f^[n + 1] z₀).im / (f^[n] z₀).im) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ ((f^[n + 1] z₀).re - (f^[n] z₀).re) / (f^[n] z₀).im) atTop (𝓝 b) ∧
      ∃ (σ : ℂ → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ DifferentiableOn ℂ σ upperHalfPlaneSet ∧
        MapsTo σ upperHalfPlaneSet upperHalfPlaneSet ∧ σ z₀ = I ∧
        TendstoLocallyUniformlyOn (fun k ↦ uhpNormIterate f z₀ (φ k)) σ atTop upperHalfPlaneSet ∧
        ∀ z ∈ upperHalfPlaneSet, σ (f z) = σ z + (b : ℂ) := by
  have hI : I ∈ upperHalfPlaneSet := by simp
  set B : ℝ := 2 * ρ / Real.sqrt (1 - ρ ^ 2)
  have hpos_1 : 0 < 1 - ρ ^ 2 := by nlinarith [hρ_pos, hρ_lt]
  have hB_pos : 0 < B := by positivity
  let a : ℕ → ℝ := fun n ↦ ((f^[n + 1] z₀).re - (f^[n] z₀).re) / (f^[n] z₀).im
  let c : ℕ → ℝ := fun n ↦ (f^[n + 1] z₀).im / (f^[n] z₀).im
  have hsub_pair : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop →
      ∃ (ms : ℕ → ℕ) (b' : ℝ), |b'| = B ∧ Tendsto (fun k ↦ c (ns (ms k))) atTop (𝓝 1) ∧
        Tendsto (fun k ↦ a (ns (ms k))) atTop (𝓝 b') ∧
        Tendsto (fun k ↦ a (ns (ms k) + 1) - a (ns (ms k))) atTop (𝓝 0) := by
    intro ns hns; obtain ⟨θ, _, hnsθ⟩ := strictMono_subseq_of_tendsto_atTop hns
    obtain ⟨ψ₁, G, hψ₁, hG_diff, _, hG_conv, _⟩ := montel_uhpNormStepMap hf hz₀ (ns ∘ θ)
    obtain ⟨ψ₂, G₁, hψ₂, hG₁_diff, _, hG₁_conv, _⟩ :=
      montel_uhpNormStepMap hf hz₀ (fun k ↦ ns (θ (ψ₁ k)) + 1)
    let ms : ℕ → ℕ := fun k ↦ θ (ψ₁ (ψ₂ k))
    have hη₁ : StrictMono (fun k ↦ ns (ms k)) := hnsθ.comp (hψ₁.comp hψ₂)
    have hη₂ : StrictMono (fun k ↦ ns (ms k) + 1) := fun _ _ hlt ↦ Nat.add_lt_add_right (hη₁ hlt) 1
    have hG_conv' := tendstoLocallyUniformlyOn_comp_tendsto hG_conv hψ₂.tendsto_atTop
    obtain ⟨b', hb'_abs, hG_eq⟩ :=
      pommerenke_pos_step_limit_eq_add hf hz₀ hρ_pos hρ_lt hρ_lim hη₁ hG_diff hG_conv'
    obtain ⟨b'', _, hG₁_eq⟩ :=
      pommerenke_pos_step_limit_eq_add hf hz₀ hρ_pos hρ_lt hρ_lim hη₂ hG₁_diff hG₁_conv
    have hG_at : Tendsto (fun k ↦ uhpNormStepMap f z₀ (ns (ms k)) I) atTop (𝓝 (I + (b' : ℂ))) := by
      rw [← hG_eq I hI]; exact hG_conv'.tendsto_at hI
    have hG₁_at : Tendsto (fun k ↦ uhpNormStepMap f z₀ (ns (ms k) + 1) I)
        atTop (𝓝 (I + (b'' : ℂ))) := by rw [← hG₁_eq I hI]; exact hG₁_conv.tendsto_at hI
    obtain ⟨ha_lim, hc_lim⟩ := tendsto_step_quot_of_tendsto_uhpNormStepMap_I hf hz₀ hG_at
    obtain ⟨ha1_lim, _⟩ := tendsto_step_quot_of_tendsto_uhpNormStepMap_I hf hz₀ hG₁_at
    simp only [add_re, I_re, zero_add, ofReal_re, add_im, I_im, ofReal_im, add_zero]
      at ha_lim hc_lim ha1_lim
    have hbb : b'' = b' := by
      have hLHS := hG_conv'.tendsto_comp (hG_diff.continuousOn _ (by
        change 0 < (I + (b' : ℂ)).im; simp)) (by change 0 < (I + (b' : ℂ)).im; simp)
        (isOpen_upperHalfPlaneSet.nhdsWithin_eq (by
          change 0 < (I + (b' : ℂ)).im; simp) ▸ hG_at)
      rw [hG_eq (I + (b' : ℂ)) (by change 0 < (I + (b' : ℂ)).im; simp)] at hLHS
      have hRHS : Tendsto
          (fun k ↦ uhpNormStepMap f z₀ (ns (ms k)) (uhpNormStepMap f z₀ (ns (ms k)) I))
          atTop (𝓝 ((b' : ℂ) + (1 : ℂ) * (I + (b'' : ℂ)))) :=
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp ha_lim).add
          ((Complex.continuous_ofReal.continuousAt.tendsto.comp hc_lim).mul hG₁_at)).congr
          fun k ↦ (uhpNormStepMap_self_I hf hz₀ (ns (ms k))).symm
      have heq := congrArg Complex.re (tendsto_nhds_unique hLHS hRHS)
      simp only [add_re, I_re, zero_add, ofReal_re, one_mul] at heq; linarith
    exact ⟨ms, b', hb'_abs, hc_lim, ha_lim, by simpa [a, hbb] using ha1_lim.sub ha_lim⟩
  have hc_lim : Tendsto c atTop (𝓝 1) := Filter.tendsto_of_subseq_tendsto fun ns hns ↦
    let ⟨ms, _, _, hc_l, _, _⟩ := hsub_pair ns hns; ⟨ms, hc_l⟩
  have habs_lim : Tendsto (fun n ↦ |a n|) atTop (𝓝 B) :=
    Filter.tendsto_of_subseq_tendsto fun ns hns ↦ by
      obtain ⟨ms, b', hb', _, ha_l, _⟩ := hsub_pair ns hns
      refine ⟨ms, ?_⟩; simpa [hb'] using ha_l.abs
  have hdiff_lim : Tendsto (fun n ↦ a (n + 1) - a n) atTop (𝓝 0) :=
    Filter.tendsto_of_subseq_tendsto fun ns hns ↦
      let ⟨ms, _, _, _, _, hd_l⟩ := hsub_pair ns hns; ⟨ms, hd_l⟩
  obtain ⟨b, hb_abs, hb_lim⟩ :=
    tendsto_of_abs_tendsto_pos_of_sub_succ_tendsto_zero hB_pos habs_lim hdiff_lim
  have hρ_eq : ρ = |b| / Real.sqrt (b ^ 2 + 4) := by
    have hsq : B ^ 2 + 4 = 4 / (1 - ρ ^ 2) := by
      dsimp only [B]; rw [div_pow, mul_pow, Real.sq_sqrt hpos_1.le]; field_simp [hpos_1.ne']; ring
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [← sq_abs b, hb_abs, hsq, Real.sqrt_div zero_le_four, h4]
    dsimp only [B]; field_simp [(Real.sqrt_pos.mpr hpos_1).ne']
  obtain ⟨φ₀, σ, hφ₀, hσ_diff, hσ_maps, hσ_conv, hσ_base⟩ := montel_uhpNormIterate hf hz₀ id
  obtain ⟨ψ, G, hψ, hG_diff, _, hG_conv, _⟩ := montel_uhpNormStepMap hf hz₀ φ₀
  let φ : ℕ → ℕ := φ₀ ∘ ψ; have hφ : StrictMono φ := hφ₀.comp hψ
  have hσ_conv' := tendstoLocallyUniformlyOn_comp_tendsto hσ_conv hψ.tendsto_atTop
  obtain ⟨b', _, hG_eq⟩ :=
    pommerenke_pos_step_limit_eq_add hf hz₀ hρ_pos hρ_lt hρ_lim hφ hG_diff hG_conv
  have hb'_eq : b' = b := by
    have h1 := (tendsto_step_quot_of_tendsto_uhpNormStepMap_I hf hz₀ (hG_conv.tendsto_at hI)).1
    rw [hG_eq I hI] at h1; simp only [add_re, I_re, zero_add, ofReal_re] at h1
    exact tendsto_nhds_unique h1 (hb_lim.comp hφ.tendsto_atTop)
  have hσ_abel := uhpNormIterate_limit_abel hf hz₀ hσ_maps hG_diff hσ_conv' hG_conv
  refine ⟨b, hρ_eq, hc_lim, hb_lim, σ, φ, hφ, hσ_diff, hσ_maps, hσ_base, hσ_conv', fun z hz ↦ ?_⟩
  rw [hσ_abel z hz, hG_eq _ (hσ_maps hz), hb'_eq]

private lemma pommerenke_core {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) :
    ∃ (b ρ : ℝ), Tendsto (fun n : ℕ ↦ uhpPseudoHyperbolicDist (f^[n + 1] z₀) (f^[n] z₀))
        atTop (𝓝 ρ) ∧ ρ = |b| / Real.sqrt (b ^ 2 + 4) ∧
      Tendsto (fun n : ℕ ↦ (f^[n + 1] z₀).im / (f^[n] z₀).im) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ ((f^[n + 1] z₀).re - (f^[n] z₀).re) / (f^[n] z₀).im) atTop (𝓝 b) ∧
      (b = 0 → ∀ w ∈ upperHalfPlaneSet,
        Tendsto (fun n : ℕ ↦ uhpPseudoHyperbolicDist (f^[n + 1] w) (f^[n] w)) atTop (𝓝 0)) ∧
      ∃ (σ : ℂ → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ DifferentiableOn ℂ σ upperHalfPlaneSet ∧
        MapsTo σ upperHalfPlaneSet upperHalfPlaneSet ∧ σ z₀ = I ∧
        TendstoLocallyUniformlyOn (fun k ↦ uhpNormIterate f z₀ (φ k)) σ atTop upperHalfPlaneSet ∧
        ∀ z ∈ upperHalfPlaneSet, σ (f z) = σ z + (b : ℂ) := by
  obtain ⟨ρ, ⟨hρ_nn, hρ_lt⟩, hρ_lim⟩ := hf.exists_tendsto_uhpPseudoHyperbolicDist_iterate hz₀
  rcases hρ_nn.eq_or_lt with rfl | hρ_pos
  · obtain ⟨him1, ha0, hlin, hbase⟩ := pommerenke_zero_step hf hz₀ hρ_lim
    refine ⟨0, 0, hρ_lim, by simp, him1, ha0, fun _ ↦ hbase, ?_⟩; simpa using hlin
  · obtain ⟨b, hρ_eq, him1, hb_lim, hlin⟩ := pommerenke_pos_step hf hz₀ hρ_pos hρ_lt hρ_lim
    refine ⟨b, ρ, hρ_lim, hρ_eq, him1, hb_lim, fun hb0 ↦ ?_, hlin⟩
    exfalso; rw [hb0, abs_zero, zero_div] at hρ_eq; linarith

end PommerenkeProof

/-! ### Section 4: Pommerenke's Theorem, Linearizer, and Basepoint Independence -/

section PublicAPI

/-- The **Pommerenke step** `lim_{n→∞} ((f^[n + 1] z₀).re - (f^[n] z₀).re) / (f^[n] z₀).im`
of `f` at `z₀`. -/
@[expose] noncomputable def uhpPommerenkeStep (f : ℂ → ℂ) (z₀ : ℂ) : ℝ :=
  Filter.limUnder atTop fun n : ℕ ↦ ((f^[n + 1] z₀).re - (f^[n] z₀).re) / (f^[n] z₀).im

/-- Definitional formula for `Complex.uhpPommerenkeStep`. -/
theorem uhpPommerenkeStep_def (f : ℂ → ℂ) (z₀ : ℂ) : uhpPommerenkeStep f z₀ =
    Filter.limUnder atTop fun n : ℕ ↦ ((f^[n + 1] z₀).re - (f^[n] z₀).re) / (f^[n] z₀).im := rfl

/-- Uniqueness of `Complex.uhpPommerenkeStep` from convergence of the step quotients. -/
theorem uhpPommerenkeStep_eq_of_tendsto {f : ℂ → ℂ} {z₀ : ℂ} {b : ℝ} (hb : Tendsto
    (fun n : ℕ ↦ ((f^[n + 1] z₀).re - (f^[n] z₀).re) / (f^[n] z₀).im) atTop (𝓝 b)) :
    uhpPommerenkeStep f z₀ = b := hb.limUnder_eq

/-- **Imaginary-part iterate ratio limit**:
`(f^[n + 1] z₀).im / (f^[n] z₀).im → 1` for `IsParabolicAtInf f` and `z₀ ∈ upperHalfPlaneSet`. -/
theorem IsParabolicAtInf.tendsto_im_iterate_succ_div {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) :
    Tendsto (fun n : ℕ ↦ (f^[n + 1] z₀).im / (f^[n] z₀).im) atTop (𝓝 1) :=
  let ⟨_, _, _, _, him1, _⟩ := pommerenke_core hf hz₀; him1

/-- **Existence of the Pommerenke step limit**:
`((f^[n + 1] z₀).re - (f^[n] z₀).re) / (f^[n] z₀).im → uhpPommerenkeStep f z₀`. -/
theorem IsParabolicAtInf.tendsto_step_quot_uhpPommerenkeStep {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) : Tendsto
      (fun n : ℕ ↦ ((f^[n + 1] z₀).re - (f^[n] z₀).re) / (f^[n] z₀).im) atTop
      (𝓝 (uhpPommerenkeStep f z₀)) := by
  obtain ⟨b, _, _, _, _, hb, _⟩ := pommerenke_core hf hz₀; rwa [uhpPommerenkeStep_eq_of_tendsto hb]

/-- **Exact limiting hyperbolic step formula**: `uhpPseudoHyperbolicDist (f^[n + 1] z₀) (f^[n] z₀)`
converges to `|b| / √(b^2 + 4)` where `b = uhpPommerenkeStep f z₀`. -/
theorem IsParabolicAtInf.tendsto_uhpPseudoHyperbolicDist_iterate_eq {f : ℂ → ℂ}
    (hf : IsParabolicAtInf f) {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) :
    Tendsto (fun n : ℕ ↦ uhpPseudoHyperbolicDist (f^[n + 1] z₀) (f^[n] z₀)) atTop
      (𝓝 (|uhpPommerenkeStep f z₀| / Real.sqrt (uhpPommerenkeStep f z₀ ^ 2 + 4))) := by
  obtain ⟨b, ρ, hρ_lim, hρ_eq, _, hb, _⟩ := pommerenke_core hf hz₀
  rwa [uhpPommerenkeStep_eq_of_tendsto hb, ← hρ_eq]

/-- **Zero-step equivalence via Pommerenke step**. -/
theorem IsParabolicAtInf.uhpPommerenkeStep_eq_zero_iff_tendsto {f : ℂ → ℂ}
    (hf : IsParabolicAtInf f) {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) :
    uhpPommerenkeStep f z₀ = 0 ↔
      Tendsto (fun n : ℕ ↦ uhpPseudoHyperbolicDist (f^[n + 1] z₀) (f^[n] z₀)) atTop (𝓝 0) := by
  have hlim := hf.tendsto_uhpPseudoHyperbolicDist_iterate_eq hz₀
  refine ⟨fun hb0 ↦ by simpa [hb0] using hlim, fun h0 ↦ ?_⟩
  have hpos : 0 < Real.sqrt (uhpPommerenkeStep f z₀ ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
  exact abs_eq_zero.mp ((div_eq_zero_iff.mp (tendsto_nhds_unique hlim h0)).resolve_right hpos.ne')

/-- **Existence of Pommerenke's linearizer as a locally uniform subsequential limit**. -/
theorem IsParabolicAtInf.exists_pommerenke_linearizer_subseq {f : ℂ → ℂ}
    (hf : IsParabolicAtInf f) {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) :
    ∃ (σ : ℂ → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ DifferentiableOn ℂ σ upperHalfPlaneSet ∧
      MapsTo σ upperHalfPlaneSet upperHalfPlaneSet ∧ σ z₀ = I ∧ TendstoLocallyUniformlyOn
        (fun k z ↦ (f^[φ k] z - ((f^[φ k] z₀).re : ℂ)) / ((f^[φ k] z₀).im : ℂ))
        σ atTop upperHalfPlaneSet ∧
      ∀ z ∈ upperHalfPlaneSet, σ (f z) = σ z + (uhpPommerenkeStep f z₀ : ℂ) := by
  obtain ⟨b, _, _, _, _, hb, _, σ, φ, hφ, hσ_diff, hσ_maps, hσ_base, hσ_conv, hσ_abel⟩ :=
    pommerenke_core hf hz₀
  rw [uhpPommerenkeStep_eq_of_tendsto hb]
  exact ⟨σ, φ, hφ, hσ_diff, hσ_maps, hσ_base, hσ_conv, hσ_abel⟩

/-- **Existence of Pommerenke's Abel linearizer**. -/
theorem IsParabolicAtInf.exists_pommerenke_linearizer {f : ℂ → ℂ}
    (hf : IsParabolicAtInf f) {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) :
    ∃ σ : ℂ → ℂ, DifferentiableOn ℂ σ upperHalfPlaneSet ∧
      MapsTo σ upperHalfPlaneSet upperHalfPlaneSet ∧ σ z₀ = I ∧
      ∀ z ∈ upperHalfPlaneSet, σ (f z) = σ z + (uhpPommerenkeStep f z₀ : ℂ) :=
  let ⟨σ, _, _, hσ_diff, hσ_maps, hσ_base, _, hσ_abel⟩ := hf.exists_pommerenke_linearizer_subseq hz₀
  ⟨σ, hσ_diff, hσ_maps, hσ_base, hσ_abel⟩

/-- Canonical **Pommerenke linearizer** `σ : ℂ → ℂ` with `σ z₀ = I` solving
`σ (f z) = σ z + uhpPommerenkeStep f z₀` (defaults to `fun _ ↦ I`). -/
@[expose] noncomputable def uhpPommerenkeLinearizer (f : ℂ → ℂ) (z₀ : ℂ) : ℂ → ℂ :=
  @dite (ℂ → ℂ) (IsParabolicAtInf f ∧ z₀ ∈ upperHalfPlaneSet) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (h.1.exists_pommerenke_linearizer h.2)) (fun _ _ ↦ I)

/-- Definitional formula for `Complex.uhpPommerenkeLinearizer`. -/
theorem uhpPommerenkeLinearizer_def (f : ℂ → ℂ) (z₀ : ℂ) : uhpPommerenkeLinearizer f z₀ =
    @dite (ℂ → ℂ) (IsParabolicAtInf f ∧ z₀ ∈ upperHalfPlaneSet) (Classical.propDecidable _)
      (fun h ↦ Classical.choose (h.1.exists_pommerenke_linearizer h.2)) (fun _ _ ↦ I) := rfl

/-- Specification of `Complex.uhpPommerenkeLinearizer`. -/
theorem IsParabolicAtInf.uhpPommerenkeLinearizer_spec {f : ℂ → ℂ}
    (hf : IsParabolicAtInf f) {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) :
    DifferentiableOn ℂ (uhpPommerenkeLinearizer f z₀) upperHalfPlaneSet ∧
      MapsTo (uhpPommerenkeLinearizer f z₀) upperHalfPlaneSet upperHalfPlaneSet ∧
      uhpPommerenkeLinearizer f z₀ z₀ = I ∧ ∀ z ∈ upperHalfPlaneSet,
        uhpPommerenkeLinearizer f z₀ (f z) =
          uhpPommerenkeLinearizer f z₀ z + (uhpPommerenkeStep f z₀ : ℂ) := by
  classical
  rw [show uhpPommerenkeLinearizer f z₀ = Classical.choose (hf.exists_pommerenke_linearizer hz₀) by
    rw [uhpPommerenkeLinearizer_def]; exact dite_eq_left_of_eq_true (eq_true ⟨hf, hz₀⟩)]
  exact Classical.choose_spec (hf.exists_pommerenke_linearizer hz₀)

/-- **Abate's basepoint independence on `ℍ`**:
`uhpPseudoHyperbolicDist (f^[n + 1] w) (f^[n] w) → 0` for all `w ∈ upperHalfPlaneSet`. -/
theorem IsZeroHyperbolicStepUHP.forall_tendsto_zero {f : ℂ → ℂ} (hf : IsZeroHyperbolicStepUHP f) :
    ∀ w ∈ upperHalfPlaneSet,
      Tendsto (fun n : ℕ ↦ uhpPseudoHyperbolicDist (f^[n + 1] w) (f^[n] w)) atTop (𝓝 0) := by
  obtain ⟨hp, z₀, hz₀, hlim⟩ := isZeroHyperbolicStepUHP_iff.mp hf
  obtain ⟨b, ρ, hρ_lim, hρ_eq, _, _, hzero, _⟩ := pommerenke_core hp hz₀
  have hρ0 : ρ = 0 := tendsto_nhds_unique hρ_lim hlim
  have hb0 : b = 0 := by
    have hpos : 0 < Real.sqrt (b ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
    rw [hρ0] at hρ_eq; exact abs_eq_zero.mp ((div_eq_zero_iff.mp hρ_eq.symm).resolve_right hpos.ne')
  exact hzero hb0

/-- Every `w ∈ upperHalfPlaneSet` has `uhpPommerenkeStep f w = 0` under `IsZeroHyperbolicStepUHP f`.
-/
theorem IsZeroHyperbolicStepUHP.forall_uhpPommerenkeStep_eq_zero {f : ℂ → ℂ}
    (hf : IsZeroHyperbolicStepUHP f) :
    ∀ w ∈ upperHalfPlaneSet, uhpPommerenkeStep f w = 0 := fun w hw ↦
  ((isZeroHyperbolicStepUHP_iff.mp hf).1.uhpPommerenkeStep_eq_zero_iff_tendsto hw).mpr
    (hf.forall_tendsto_zero w hw)

/-- Every `w ∈ upperHalfPlaneSet` has `uhpPommerenkeStep f w ≠ 0` under
`IsPositiveHyperbolicStepUHP f`. -/
theorem IsPositiveHyperbolicStepUHP.forall_uhpPommerenkeStep_ne_zero {f : ℂ → ℂ}
    (hf : IsPositiveHyperbolicStepUHP f) :
    ∀ w ∈ upperHalfPlaneSet, uhpPommerenkeStep f w ≠ 0 := fun w hw hb0 ↦
  (isPositiveHyperbolicStepUHP_iff.mp hf).2 w hw
    (((isPositiveHyperbolicStepUHP_iff.mp hf).1.uhpPommerenkeStep_eq_zero_iff_tendsto hw).mp hb0)

/-- Vanishing of `uhpPommerenkeStep f w` is equivalent to `IsZeroHyperbolicStepUHP f`. -/
theorem IsParabolicAtInf.uhpPommerenkeStep_eq_zero_iff_isZeroHyperbolicStepUHP {f : ℂ → ℂ}
    (hf : IsParabolicAtInf f) {w : ℂ} (hw : w ∈ upperHalfPlaneSet) :
    uhpPommerenkeStep f w = 0 ↔ IsZeroHyperbolicStepUHP f :=
  ⟨fun hb0 ↦ isZeroHyperbolicStepUHP_iff.mpr
      ⟨hf, w, hw, (hf.uhpPommerenkeStep_eq_zero_iff_tendsto hw).mp hb0⟩,
    fun hz ↦ hz.forall_uhpPommerenkeStep_eq_zero w hw⟩

/-- **Basepoint characterization of zero hyperbolic step on `ℍ`**. -/
theorem IsParabolicAtInf.isZeroHyperbolicStepUHP_iff_tendsto_at {f : ℂ → ℂ}
    (hf : IsParabolicAtInf f) {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) :
    IsZeroHyperbolicStepUHP f ↔
      Tendsto (fun n : ℕ ↦ uhpPseudoHyperbolicDist (f^[n + 1] z₀) (f^[n] z₀)) atTop (𝓝 0) :=
  ⟨fun hz ↦ hz.forall_tendsto_zero z₀ hz₀,
    fun ht ↦ isZeroHyperbolicStepUHP_iff.mpr ⟨hf, z₀, hz₀, ht⟩⟩

/-- **Basepoint characterization of positive hyperbolic step on `ℍ`**. -/
theorem IsParabolicAtInf.isPositiveHyperbolicStepUHP_iff_not_tendsto_at {f : ℂ → ℂ}
    (hf : IsParabolicAtInf f) {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) :
    IsPositiveHyperbolicStepUHP f ↔
      ¬ Tendsto (fun n : ℕ ↦ uhpPseudoHyperbolicDist (f^[n + 1] z₀) (f^[n] z₀)) atTop (𝓝 0) := by
  have ⟨hor, hnand⟩ := hf.zeroHyperbolicStep_or_positiveHyperbolicStep
  rw [← hf.isZeroHyperbolicStepUHP_iff_tendsto_at hz₀]
  exact ⟨fun hp hz ↦ hnand ⟨hz, hp⟩, fun hnz ↦ hor.resolve_left hnz⟩

/-- **Abate's basepoint independence on `𝔻`**. -/
theorem IsZeroHyperbolicStepDiscAt.forall_tendsto_zero {g : ℂ → ℂ} {τ : ℂ}
    (hg : IsZeroHyperbolicStepDiscAt g τ) : ∀ w ∈ ball (0 : ℂ) 1,
      Tendsto (fun n : ℕ ↦ TauCeti.pseudoHyperbolicExpr (g^[n + 1] w) (g^[n] w)) atTop (𝓝 0) := by
  obtain ⟨hp, _⟩ := isZeroHyperbolicStepDiscAt_iff.mp hg
  obtain ⟨hd, hm, _, hang⟩ := isParabolicDiscAt_iff.mp hp
  have hτ : ‖τ‖ = 1 := (hasAngularDerivAt_iff.mp hang).1
  have hτ0 : τ ≠ 0 := norm_ne_zero_iff.mp (by rw [hτ]; exact one_ne_zero)
  intro w hw; have hz : cayleyToUHP τ w ∈ upperHalfPlaneSet := (bijOn_cayleyToUHP hτ).mapsTo hw
  refine ((isZeroHyperbolicStepDiscAt_iff_isZeroHyperbolicStepUHP hτ hd hm).mp hg
    |>.forall_tendsto_zero (cayleyToUHP τ w) hz).congr fun n ↦ ?_
  rw [iterate_discToUHPConj hτ hm (n + 1) _ hz, iterate_discToUHPConj hτ hm n _ hz,
    uhpToDisc_cayleyToUHP hτ0 (fun h ↦ (mem_ball_zero_iff.mp hw).ne (by rw [h, hτ])),
    ← pseudoHyperbolicExpr_uhpToDisc hτ (im_cayleyToUHP_pos hτ (hm.iterate (n + 1) hw))
      (im_cayleyToUHP_pos hτ (hm.iterate n hw)),
    uhpToDisc_cayleyToUHP hτ0 (fun h ↦ (mem_ball_zero_iff.mp (hm.iterate (n + 1) hw)).ne
      (by rw [h, hτ])),
    uhpToDisc_cayleyToUHP hτ0 (fun h ↦ (mem_ball_zero_iff.mp (hm.iterate n hw)).ne (by rw [h, hτ]))]

/-- **Basepoint characterization of zero hyperbolic step on `𝔻`**. -/
theorem IsParabolicDiscAt.isZeroHyperbolicStepDiscAt_iff_tendsto_at {g : ℂ → ℂ} {τ : ℂ}
    (hg : IsParabolicDiscAt g τ) {w₀ : ℂ} (hw₀ : w₀ ∈ ball (0 : ℂ) 1) :
    IsZeroHyperbolicStepDiscAt g τ ↔
      Tendsto (fun n : ℕ ↦ TauCeti.pseudoHyperbolicExpr (g^[n + 1] w₀) (g^[n] w₀)) atTop (𝓝 0) :=
  ⟨fun hz ↦ hz.forall_tendsto_zero w₀ hw₀,
    fun ht ↦ isZeroHyperbolicStepDiscAt_iff.mpr ⟨hg, w₀, hw₀, ht⟩⟩

/-- **Basepoint characterization of positive hyperbolic step on `𝔻`**. -/
theorem IsParabolicDiscAt.isPositiveHyperbolicStepDiscAt_iff_not_tendsto_at {g : ℂ → ℂ} {τ : ℂ}
    (hg : IsParabolicDiscAt g τ) {w₀ : ℂ} (hw₀ : w₀ ∈ ball (0 : ℂ) 1) :
    IsPositiveHyperbolicStepDiscAt g τ ↔
      ¬ Tendsto (fun n : ℕ ↦ TauCeti.pseudoHyperbolicExpr (g^[n + 1] w₀) (g^[n] w₀))
        atTop (𝓝 0) := by
  have ⟨hor, hnand⟩ := hg.zeroHyperbolicStep_or_positiveHyperbolicStep
  rw [← hg.isZeroHyperbolicStepDiscAt_iff_tendsto_at hw₀]
  exact ⟨fun hp hz ↦ hnand ⟨hz, hp⟩, fun hnz ↦ hor.resolve_left hnz⟩

/-- **Pommerenke's Theorem**. -/
theorem IsParabolicAtInf.pommerenke {f : ℂ → ℂ} (hf : IsParabolicAtInf f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) :
    (∀ w ∈ upperHalfPlaneSet,
      (Tendsto (fun n : ℕ ↦ uhpPseudoHyperbolicDist (f^[n + 1] w) (f^[n] w)) atTop (𝓝 0) ↔
       Tendsto (fun n : ℕ ↦ uhpPseudoHyperbolicDist (f^[n + 1] z₀) (f^[n] z₀)) atTop (𝓝 0))) ∧
    Tendsto (fun n : ℕ ↦ f^[n + 1] z₀ / f^[n] z₀) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ ↦ (f^[n + 1] z₀).im / (f^[n] z₀).im) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ ↦ ((f^[n + 1] z₀).re - (f^[n] z₀).re) / (f^[n] z₀).im)
      atTop (𝓝 (uhpPommerenkeStep f z₀)) ∧
    (uhpPommerenkeStep f z₀ = 0 ↔ IsZeroHyperbolicStepUHP f) ∧
    (∃ σ : ℂ → ℂ, DifferentiableOn ℂ σ upperHalfPlaneSet ∧
      MapsTo σ upperHalfPlaneSet upperHalfPlaneSet ∧ σ z₀ = I ∧
      ∀ z ∈ upperHalfPlaneSet, σ (f z) = σ z + (uhpPommerenkeStep f z₀ : ℂ)) :=
  ⟨fun _ hw ↦ (hf.isZeroHyperbolicStepUHP_iff_tendsto_at hw).symm.trans
      (hf.isZeroHyperbolicStepUHP_iff_tendsto_at hz₀), hf.tendsto_iterate_succ_div hz₀,
    hf.tendsto_im_iterate_succ_div hz₀, hf.tendsto_step_quot_uhpPommerenkeStep hz₀,
    hf.uhpPommerenkeStep_eq_zero_iff_isZeroHyperbolicStepUHP hz₀,
    hf.exists_pommerenke_linearizer hz₀⟩

end PublicAPI

/-! ### Section 5: Non-Vacuity and Normalization Witnesses -/

section Witnesses

private lemma iterate_add_const_pomm (b z₀ : ℂ) :
    ∀ n : ℕ, (fun z : ℂ ↦ z + b)^[n] z₀ = z₀ + (n : ℂ) * b
  | 0 => by simp
  | n + 1 => by rw [Function.iterate_succ_apply', iterate_add_const_pomm b z₀ n]; push_cast; ring

/-- Horizontal translation witness: `uhpPommerenkeStep (fun z ↦ z + β) w = β / w.im`. -/
theorem uhpPommerenkeStep_add_real {β : ℝ} (w : ℂ) :
    uhpPommerenkeStep (fun z : ℂ ↦ z + (β : ℂ)) w = β / w.im := by
  refine uhpPommerenkeStep_eq_of_tendsto (tendsto_const_nhds.congr fun n ↦ ?_)
  rw [iterate_add_const_pomm, iterate_add_const_pomm]
  simp only [add_re, mul_re, natCast_re, ofReal_re, natCast_im, ofReal_im, mul_zero, sub_zero,
    add_im, mul_im, Nat.cast_add, Nat.cast_one, one_re, one_im, add_zero]; ring

/-- Vertical translation witness: `uhpPommerenkeStep (fun z ↦ z + I) w = 0`. -/
theorem uhpPommerenkeStep_add_I (w : ℂ) : uhpPommerenkeStep (fun z : ℂ ↦ z + I) w = 0 := by
  refine uhpPommerenkeStep_eq_of_tendsto (tendsto_const_nhds.congr fun n ↦ ?_)
  rw [iterate_add_const_pomm, iterate_add_const_pomm]; simp

end Witnesses

end Complex
