module

public import PaperLib.Analysis.Complex.UnivalentDistortion.KoebeRadius
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff

import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
import PaperLib.Analysis.HarmonicMapping.BoundaryDisc
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Characterization, Loewner Bounds, and Distortion Theory for Convex Univalent Maps

Develops the classical geometric and analytic theory of the normalized analytic convex class
$\mathcal{C}$ (`Complex.IsConvexAnalytic`) on `Metric.ball (0 : ℂ) 1`:

1. **Geometric characterization**: a normalized schlicht function `f ∈ IsSchlicht` has convex
   image `f '' Metric.ball 0 1` if and only if `IsConvexAnalytic f`.
2. **Loewner's coefficient bound**: every `f ∈ IsConvexAnalytic` satisfies
   `‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ 1` for all `n : ℕ`.
3. **Convex derivative, growth, and covering bounds**: every `f ∈ IsConvexAnalytic` satisfies
   `(1 + ‖z‖)⁻¹ ^ 2 ≤ ‖deriv f z‖ ≤ (1 - ‖z‖)⁻¹ ^ 2`,
   `‖z‖ / (1 + ‖z‖) ≤ ‖f z‖ ≤ ‖z‖ / (1 - ‖z‖)`, `Metric.ball (0 : ℂ) (1 / 2) ⊆ f '' ball 0 1`,
   and `(1 / 2 : ℝ) ≤ koebeRadius (f '' Metric.ball 0 1)`.
4. **Extremal sharpness and non-convex witness**: `Complex.convexHalfPlaneFun z = z / (1 - z)`
   lies in `IsConvexAnalytic`, attains all Taylor coefficients `1` and `koebeRadius = 1 / 2`,
   while `Complex.koebeFun` does not lie in `IsConvexAnalytic`.

## Main declarations

- `Complex.IsSchlicht.isConvexAnalytic_of_convex_image`,
  `Complex.IsSchlicht.isConvexAnalytic_iff_convex_image`
- `Complex.IsConvexAnalytic.norm_iteratedDeriv_zero_div_factorial_le_one`
- `Complex.IsConvexAnalytic.norm_deriv_bounds`, `Complex.IsConvexAnalytic.norm_bounds`,
  `Complex.IsConvexAnalytic.ball_half_subset_image`, `Complex.IsConvexAnalytic.half_le_koebeRadius`
- `Complex.convexHalfPlaneFun`, `Complex.convexHalfPlaneFun_def`,
  `Complex.convexHalfPlaneFun_apply`, `Complex.isConvexAnalytic_convexHalfPlaneFun`,
  `Complex.hasSum_convexHalfPlaneFun`,
  `Complex.iteratedDeriv_convexHalfPlaneFun_zero_div_factorial`,
  `Complex.koebeRadius_image_convexHalfPlaneFun`, `Complex.not_isConvexAnalytic_koebeFun`

## References

* Sujoy Majumder, Nabadwip Sarkar, Molla Basir Ahamed, *Differential Operators, Multiple Schwarz
  Functions, and the Bohr Radius of Stable Harmonic Maps*, arXiv:2511.11064 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Geometric characterization of analytic convex functions -/

section GeometricCharacterization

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

private lemma hasDerivAt_two_mul_re_conj_mul {u u' : ℝ → ℂ} {u''₀ : ℂ} {t₀ : ℝ}
    (hu : HasDerivAt u (u' t₀) t₀) (hu' : HasDerivAt u' u''₀ t₀) :
    HasDerivAt (fun s : ℝ ↦ 2 * (starRingEnd ℂ (u s) * u' s).re)
      (2 * (normSq (u' t₀) + (starRingEnd ℂ (u t₀) * u''₀).re)) t₀ := by
  have hre := reCLM.hasFDerivAt.comp_hasDerivAt t₀ hu
  have him := imCLM.hasFDerivAt.comp_hasDerivAt t₀ hu
  have hre' := reCLM.hasFDerivAt.comp_hasDerivAt t₀ hu'
  have him' := imCLM.hasFDerivAt.comp_hasDerivAt t₀ hu'
  refine ((((hre.fun_mul hre').fun_add (him.fun_mul him')).const_mul 2).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by
      simp only [Function.comp_apply, reCLM_apply, imCLM_apply, mul_re, conj_re, conj_im, neg_mul,
        sub_neg_eq_add])).congr_deriv ?_
  simp only [Function.comp_apply, reCLM_apply, imCLM_apply, normSq_apply, mul_re, conj_re, conj_im,
    neg_mul, sub_neg_eq_add]; ring

private lemma re_one_add_mul_deriv_div_nonneg_of_convex_image {f : ℂ → ℂ} (hf : IsSchlicht f)
    (hconv : Convex ℝ (f '' Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 ≤ (1 + z * deriv (deriv f) z / deriv f z).re := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  have hU_open : IsOpen (f '' Metric.ball 0 1) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hf.differentiableOn hf.injOn
  let g : ℂ → ℂ := Function.invFunOn f (Metric.ball 0 1)
  have hg_diff : DifferentiableOn ℂ g (f '' Metric.ball 0 1) :=
    DifferentiableOn.invFunOn hf.differentiableOn isOpen_ball hf.injOn
  let w : ℝ → ℂ → ℂ := fun θ ζ ↦
    (f (ζ * Complex.exp ((θ : ℂ) * I)) + f (ζ * Complex.exp (((-θ : ℝ) : ℂ) * I))) / 2
  have hw_mem : ∀ (θ : ℝ) {ζ : ℂ}, ζ ∈ Metric.ball (0 : ℂ) 1 → w θ ζ ∈ f '' Metric.ball 0 1 := by
    intro θ ζ hζ
    have hζp : ζ * Complex.exp ((θ : ℂ) * I) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact mem_ball_zero_iff.mp hζ
    have hζm : ζ * Complex.exp (((-θ : ℝ) : ℂ) * I) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact mem_ball_zero_iff.mp hζ
    have hc := hconv (mem_image_of_mem f hζp) (mem_image_of_mem f hζm)
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    convert hc using 1
    simp only [w, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  have hF_bound : ∀ θ : ℝ, ‖g (w θ z)‖ ≤ ‖z‖ := by
    intro θ
    have hwd : DifferentiableOn ℂ (w θ) (Metric.ball 0 1) := by
      have hp : DifferentiableOn ℂ (fun ζ ↦ f (ζ * Complex.exp ((θ : ℂ) * I)))
          (Metric.ball 0 1) :=
        hf.differentiableOn.comp (differentiableOn_id.mul (differentiableOn_const _)) fun ζ hζ ↦ by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact mem_ball_zero_iff.mp hζ
      have hm : DifferentiableOn ℂ (fun ζ ↦ f (ζ * Complex.exp (((-θ : ℝ) : ℂ) * I)))
          (Metric.ball 0 1) :=
        hf.differentiableOn.comp (differentiableOn_id.mul (differentiableOn_const _)) fun ζ hζ ↦ by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact mem_ball_zero_iff.mp hζ
      exact (hp.add hm).div_const 2
    have hFd : DifferentiableOn ℂ (fun ζ ↦ g (w θ ζ)) (Metric.ball 0 1) :=
      hg_diff.comp hwd fun _ hζ ↦ hw_mem θ hζ
    have hF_maps : MapsTo (fun ζ ↦ g (w θ ζ)) (Metric.ball 0 1) (Metric.closedBall 0 1) :=
      fun _ hζ ↦ ball_subset_closedBall (Function.invFunOn_mem (hw_mem θ hζ))
    have hF0 : g (w θ 0) = 0 := by
      have hw0 : w θ 0 = f 0 := by simp [w, hf.map_zero]
      rw [hw0]
      exact hf.injOn.leftInvOn_invFunOn (mem_ball_self one_pos)
    exact Complex.norm_le_norm_of_mapsTo_ball hFd hF_maps hF0 (mem_ball_zero_iff.mp hz)
  let ζp : ℝ → ℂ := fun θ ↦ z * Complex.exp ((θ : ℂ) * I)
  let ζm : ℝ → ℂ := fun θ ↦ z * Complex.exp (((-θ : ℝ) : ℂ) * I)
  have hζp_mem : ∀ θ : ℝ, ζp θ ∈ Metric.ball (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mem_ball_zero_iff.mp hz
  have hζm_mem : ∀ θ : ℝ, ζm θ ∈ Metric.ball (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mem_ball_zero_iff.mp hz
  have hζp_d : ∀ θ : ℝ, HasDerivAt ζp (I * ζp θ) θ := fun θ ↦
    ((((hasDerivAt_id θ).ofReal_comp.mul_const I).cexp).const_mul z).congr_deriv
      (by simp [ζp]; ring)
  have hζm_d : ∀ θ : ℝ, HasDerivAt ζm (-I * ζm θ) θ := fun θ ↦
    ((((((hasDerivAt_id θ).neg).ofReal_comp.mul_const I).cexp).const_mul z).congr_deriv
      (by simp [ζm]; ring))
  let γ : ℝ → ℂ := fun θ ↦ w θ z
  let γ' : ℝ → ℂ := fun θ ↦
    (deriv f (ζp θ) * (I * ζp θ) + deriv f (ζm θ) * (-I * ζm θ)) / 2
  have hγ_d : ∀ θ : ℝ, HasDerivAt γ (γ' θ) θ := fun θ ↦ by
    have hfp : HasDerivAt (fun s ↦ f (ζp s)) (deriv f (ζp θ) * (I * ζp θ)) θ :=
      ((hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hζp_mem θ))).hasDerivAt.scomp
        θ (hζp_d θ)).congr_deriv (by rw [smul_eq_mul, mul_comm])
    have hfm : HasDerivAt (fun s ↦ f (ζm s)) (deriv f (ζm θ) * (-I * ζm θ)) θ :=
      ((hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hζm_mem θ))).hasDerivAt.scomp
        θ (hζm_d θ)).congr_deriv (by rw [smul_eq_mul, mul_comm])
    exact (hfp.add hfm).div_const 2
  have hγ0 : γ 0 = f z := by simp [γ, w]
  have hγ'0 : γ' 0 = 0 := by simp [γ', ζp, ζm]
  have hγ''0 : HasDerivAt γ' (-(z ^ 2 * deriv (deriv f) z + z * deriv f z)) 0 := by
    have hf1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
      hf.differentiableOn.deriv isOpen_ball
    have hdf1_p : HasDerivAt (fun s ↦ deriv f (ζp s)) (deriv (deriv f) z * (I * z)) 0 := by
      have h := (hf1.differentiableAt (isOpen_ball.mem_nhds (hζp_mem 0))).hasDerivAt.scomp
        0 (hζp_d 0)
      simpa [ζp, Function.comp_def, smul_eq_mul, mul_comm] using h
    have hdf1_m : HasDerivAt (fun s ↦ deriv f (ζm s)) (deriv (deriv f) z * (-I * z)) 0 := by
      have h := (hf1.differentiableAt (isOpen_ball.mem_nhds (hζm_mem 0))).hasDerivAt.scomp
        0 (hζm_d 0)
      simpa [ζm, Function.comp_def, smul_eq_mul, mul_comm] using h
    have hp_d : HasDerivAt (fun s ↦ deriv f (ζp s) * (I * ζp s))
        (deriv (deriv f) z * (I * z) * (I * z) + deriv f z * (I * (I * z))) 0 := by
      simpa [ζp] using hdf1_p.fun_mul ((hζp_d 0).const_mul I)
    have hm_d : HasDerivAt (fun s ↦ deriv f (ζm s) * (-I * ζm s))
        (deriv (deriv f) z * (-I * z) * (-I * z) + deriv f z * (-I * (-I * z))) 0 := by
      simpa [ζm] using hdf1_m.fun_mul ((hζm_d 0).const_mul (-I))
    refine ((hp_d.add hm_d).div_const 2).congr_deriv ?_
    rw [show I * (I * z) = I ^ 2 * z by ring, show (-I) * (-I * z) = I ^ 2 * z by ring,
      show deriv (deriv f) z * (I * z) * (I * z) = deriv (deriv f) z * I ^ 2 * z ^ 2 by ring,
      show deriv (deriv f) z * (-I * z) * (-I * z) = deriv (deriv f) z * I ^ 2 * z ^ 2 by ring,
      Complex.I_sq]
    ring
  let u : ℝ → ℂ := fun θ ↦ g (γ θ)
  let u' : ℝ → ℂ := fun θ ↦ deriv g (γ θ) * γ' θ
  have hu_d : ∀ θ : ℝ, HasDerivAt u (u' θ) θ := fun θ ↦ by
    have h := ((hg_diff.differentiableAt (hU_open.mem_nhds (hw_mem θ hz))).hasDerivAt.scomp θ
      (hγ_d θ)).congr_deriv (by rw [smul_eq_mul, mul_comm])
    simpa [u, u', Function.comp_def] using h
  have hu'0 : u' 0 = 0 := by simp [u', hγ'0]
  have hdfz : deriv f z ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hf.differentiableOn isOpen_ball hf.injOn hz
  have hdg_fz : deriv g (γ 0) = (deriv f z)⁻¹ := by
    rw [hγ0]
    exact (TauCeti.hasDerivAt_invFunOn hf.differentiableOn isOpen_ball hf.injOn hz).deriv
  have hu''0 : HasDerivAt u' (-z * (1 + z * deriv (deriv f) z / deriv f z)) 0 := by
    have hdg_at : HasDerivAt (fun s ↦ deriv g (γ s))
        (deriv (deriv g) (γ 0) * γ' 0) 0 := by
      have h := (((hg_diff.deriv hU_open).differentiableAt
        (hU_open.mem_nhds (hw_mem 0 hz))).hasDerivAt.scomp 0 (hγ_d 0)).congr_deriv
        (by rw [smul_eq_mul, mul_comm])
      simpa [Function.comp_def] using h
    refine (hdg_at.fun_mul hγ''0).congr_deriv ?_
    simp only [hγ'0, hdg_fz, mul_zero, zero_add]
    field_simp [hdfz]; ring
  let ψ : ℝ → ℝ := fun θ ↦ normSq (u θ)
  let ψ' : ℝ → ℝ := fun θ ↦ 2 * (starRingEnd ℂ (u θ) * u' θ).re
  have hψ_d : ∀ θ : ℝ, HasDerivAt ψ (ψ' θ) θ := fun θ ↦ hasDerivAt_normSq_comp_real (hu_d θ)
  have hu0 : u 0 = z := by
    dsimp [u]; rw [hγ0]; exact hf.injOn.leftInvOn_invFunOn hz
  have hψ_max : IsMaxOn ψ (Icc (-1) 1) 0 := fun θ _ ↦ by
    dsimp [ψ]; rw [hu0, normSq_eq_norm_sq, normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hF_bound θ) 2
  have hψ'0 : ψ' 0 = 0 := by simp [ψ', hu'0]
  have hψ''0 : HasDerivAt ψ' (-2 * normSq z * (1 + z * deriv (deriv f) z / deriv f z).re) 0 := by
    refine (hasDerivAt_two_mul_re_conj_mul (hu_d 0) hu''0).congr_deriv ?_
    rw [hu0, hu'0, normSq_zero, zero_add]
    have hcz : starRingEnd ℂ z * z = (normSq z : ℂ) := by rw [mul_comm, mul_conj]
    rw [show starRingEnd ℂ z * (-z * (1 + z * deriv (deriv f) z / deriv f z)) =
        ((-normSq z : ℝ) : ℂ) * (1 + z * deriv (deriv f) z / deriv f z) by
      push_cast; linear_combination -(1 + z * deriv (deriv f) z / deriv f z) * hcz,
      re_ofReal_mul]
    ring
  by_contra hlt; push Not at hlt
  have hpos : 0 < -2 * normSq z * (1 + z * deriv (deriv f) z / deriv f z).re :=
    mul_pos_of_neg_of_neg (by linarith [normSq_pos.mpr hz0]) hlt
  exact not_isMaxOn_of_hasDerivAt_second_pos (a := -1) (b := 1) (by norm_num) hψ_max
    (fun t _ ↦ hψ_d t) hψ'0 hψ''0 hpos

/-- **Geometric characterization of analytic convex functions (converse).** A normalized schlicht
function `f ∈ Complex.IsSchlicht` with convex image `f '' Metric.ball 0 1` belongs to
`Complex.IsConvexAnalytic`. -/
theorem IsSchlicht.isConvexAnalytic_of_convex_image {f : ℂ → ℂ} (hf : IsSchlicht f)
    (hconv : Convex ℝ (f '' Metric.ball 0 1)) : IsConvexAnalytic f := by
  have hf_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0 := fun z hz ↦
    TauCeti.deriv_ne_zero_of_injOn hf.differentiableOn isOpen_ball hf.injOn hz
  let p : ℂ → ℂ := fun z ↦ 1 + z * deriv (deriv f) z / deriv f z
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (differentiableOn_const 1).add ((differentiableOn_id.mul
      ((hf.differentiableOn.deriv isOpen_ball).deriv isOpen_ball)).div
        (hf.differentiableOn.deriv isOpen_ball) hf_ne)
  have hp : IsNormalizedCaratheodory p := isNormalizedCaratheodory_iff.mpr
    ⟨isCaratheodoryOnDisc_iff.mpr ⟨hp_diff, fun _ hz ↦
      re_one_add_mul_deriv_div_nonneg_of_convex_image hf hconv hz⟩, by simp [p]⟩
  exact isConvexAnalytic_iff.mpr ⟨hf.isNormalizedAnalytic, hf_ne, fun _ hz ↦ hp.re_pos hz⟩

/-- **Geometric equivalence for analytic convex functions.** A normalized schlicht function
`f ∈ Complex.IsSchlicht` belongs to `Complex.IsConvexAnalytic` if and only if
`f '' Metric.ball 0 1` is real-convex. -/
theorem IsSchlicht.isConvexAnalytic_iff_convex_image {f : ℂ → ℂ} (hf : IsSchlicht f) :
    IsConvexAnalytic f ↔ Convex ℝ (f '' Metric.ball 0 1) :=
  ⟨fun hca ↦ hca.convex_image_ball, fun hconv ↦ hf.isConvexAnalytic_of_convex_image hconv⟩

end GeometricCharacterization

/-! ### Loewner's coefficient bound for convex functions -/

section LoewnerCoefficient

private lemma isNormalizedCaratheodory_one_add_mul_deriv_div {f : ℂ → ℂ}
    (hf : IsConvexAnalytic f) :
    IsNormalizedCaratheodory (fun z ↦ 1 + z * deriv (deriv f) z / deriv f z) := by
  have hf_diff := hf.isNormalizedAnalytic.differentiableOn
  have hp_diff : DifferentiableOn ℂ (fun z ↦ 1 + z * deriv (deriv f) z / deriv f z)
      (Metric.ball 0 1) :=
    (differentiableOn_const 1).add ((differentiableOn_id.mul
      ((hf_diff.deriv isOpen_ball).deriv isOpen_ball)).div
        (hf_diff.deriv isOpen_ball) fun _ hz ↦ hf.deriv_ne_zero hz)
  exact isNormalizedCaratheodory_iff.mpr ⟨isCaratheodoryOnDisc_iff.mpr
    ⟨hp_diff, fun _ hz ↦ (hf.re_one_add_mul_deriv_div_pos hz).le⟩, by simp⟩

private lemma two_mul_sum_range_add_one (m : ℕ) :
    2 * ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast; ring

/-- **Loewner's coefficient bound for convex functions.** Every `f ∈ Complex.IsConvexAnalytic`
satisfies `‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ 1` for all `n : ℕ`. -/
theorem IsConvexAnalytic.norm_iteratedDeriv_zero_div_factorial_le_one {f : ℂ → ℂ}
    (hf : IsConvexAnalytic f) (n : ℕ) :
    ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ 1 := by
  let p : ℂ → ℂ := fun z ↦ 1 + z * deriv (deriv f) z / deriv f z
  have hp : IsNormalizedCaratheodory p := isNormalizedCaratheodory_one_add_mul_deriv_div hf
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1
  have hf_diff := hf.isNormalizedAnalytic.differentiableOn
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf_an : AnalyticAt ℂ f 0 := hf_diff.analyticAt (isOpen_ball.mem_nhds h0)
  have hp_an : AnalyticAt ℂ p 0 := hp_diff.analyticAt (isOpen_ball.mem_nhds h0)
  let a : ℕ → ℂ := fun k ↦ iteratedDeriv k f 0 / (k.factorial : ℂ)
  let c : ℕ → ℂ := fun k ↦ iteratedDeriv k p 0 / (k.factorial : ℂ)
  have ha0 : a 0 = 0 := by simp [a, hf.isNormalizedAnalytic.map_zero]
  have ha1 : a 1 = 1 := by simp [a, hf.isNormalizedAnalytic.deriv_zero]
  have hc0 : c 0 = 1 := by simp [c, (isNormalizedCaratheodory_iff.mp hp).2]
  have hrec : ∀ m : ℕ, ((m + 1 : ℕ) : ℂ) ^ 2 * a (m + 1) =
      ∑ k ∈ Finset.range (m + 1), ((k + 1 : ℕ) : ℂ) * a (k + 1) * c (m - k) := by
    intro m
    have hd_ev : deriv (fun z ↦ z * deriv f z) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ deriv f z * p z := by
      filter_upwards [isOpen_ball.mem_nhds h0] with z hz
      have hfd1 := (hf_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      have hfd2 := ((hf_diff.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds hz)).hasDerivAt
      have hmul := ((hasDerivAt_id' z).fun_mul hfd2).deriv
      have hne := hf.deriv_ne_zero hz
      dsimp only [p]
      rw [hmul, one_mul]
      field_simp [hne]
    have hlhs : iteratedDeriv (m + 1) (fun z ↦ z * deriv f z) 0 / (m.factorial : ℂ) =
        ((m + 1 : ℕ) : ℂ) ^ 2 * a (m + 1) := by
      rw [show (fun z ↦ z * deriv f z) = (id * deriv f) from rfl,
        iteratedDeriv_mul (analyticAt_id.contDiffAt) (hf_an.deriv.contDiffAt)]
      have hsum_id : ∑ i ∈ Finset.range (m + 2),
          ((m + 1).choose i : ℂ) * iteratedDeriv i id 0 *
            iteratedDeriv (m + 1 - i) (deriv f) 0 =
          ((m + 1 : ℕ) : ℂ) * iteratedDeriv (m + 1) f 0 := by
        rw [Finset.sum_eq_single 1]
        · rw [Nat.choose_one_right, iteratedDeriv_id, ite_eq_right one_ne_zero, ite_eq_left rfl,
            mul_one, Nat.add_sub_cancel, ← iteratedDeriv_succ']
        · intro i _ hi
          rcases eq_or_ne i 0 with rfl | hi0
          · simp [iteratedDeriv_id]
          · simp [iteratedDeriv_id, hi0, hi]
        · intro hmem; simp at hmem
      rw [hsum_id]
      have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm1_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      dsimp only [a]
      rw [Nat.factorial_succ]
      push_cast
      field_simp [hm_ne, hm1_ne]
    have hrhs : iteratedDeriv m (fun z ↦ deriv f z * p z) 0 / (m.factorial : ℂ) =
        ∑ k ∈ Finset.range (m + 1), ((k + 1 : ℕ) : ℂ) * a (k + 1) * c (m - k) := by
      rw [show (fun z ↦ deriv f z * p z) = (deriv f * p) from rfl,
        iteratedDeriv_mul (hf_an.deriv.contDiffAt) (hp_an.contDiffAt), Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hfac_id : m.choose k * (k.factorial * (m - k).factorial) = m.factorial := by
        rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hk_le
      have hfac_m : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hfac_k : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hfac_mk : ((m - k).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
      have hfac_k1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hchoose : (m.choose k : ℂ) =
          (m.factorial : ℂ) / ((k.factorial : ℂ) * ((m - k).factorial : ℂ)) := by
        rw [eq_div_iff (mul_ne_zero hfac_k hfac_mk)]
        exact_mod_cast hfac_id
      dsimp only [a, c]
      rw [← iteratedDeriv_succ', Nat.factorial_succ k, hchoose]
      push_cast
      field_simp [hfac_m, hfac_k, hfac_mk, hfac_k1]
    have heq : iteratedDeriv (m + 1) (fun z ↦ z * deriv f z) 0 =
        iteratedDeriv m (fun z ↦ deriv f z * p z) 0 := by
      rw [iteratedDeriv_succ', hd_ev.iteratedDeriv_eq m]
    rw [← hlhs, heq, hrhs]
  change ‖a n‖ ≤ 1
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp [ha0]
    · simp [ha1]
    · have hm := hrec (m + 1)
      rw [Finset.sum_range_succ, Nat.sub_self, hc0, mul_one] at hm
      have hdiff : ((m + 1 + 1 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) * a (m + 1 + 1) =
          ∑ k ∈ Finset.range (m + 1), ((k + 1 : ℕ) : ℂ) * a (k + 1) * c (m + 1 - k) := by
        have hcoeff : ((m + 1 + 1 : ℕ) : ℂ) ^ 2 - ((m + 1 + 1 : ℕ) : ℂ) =
            ((m + 1 + 1 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) := by
          push_cast; ring
        rw [← hcoeff]
        linear_combination hm
      have hnorm : ((m + 1 + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * ‖a (m + 1 + 1)‖ ≤
          ∑ k ∈ Finset.range (m + 1), ((k + 1 : ℕ) : ℝ) * 1 * 2 := by
        have h1 : ((m + 1 + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * ‖a (m + 1 + 1)‖ =
            ‖((m + 1 + 1 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) * a (m + 1 + 1)‖ := by
          rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
        rw [h1, hdiff]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
        have hk_lt : k < m + 1 := Finset.mem_range.mp hk
        have ha_le : ‖a (k + 1)‖ ≤ 1 := ih (k + 1) (by omega)
        have hc_le : ‖c (m + 1 - k)‖ ≤ 2 :=
          hp.norm_iteratedDeriv_zero_div_factorial_le (n := m + 1 - k) (by omega)
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        exact mul_le_mul (mul_le_mul_of_nonneg_left ha_le (Nat.cast_nonneg _)) hc_le
          (norm_nonneg _) (by positivity)
      have hrhs_val : ∑ k ∈ Finset.range (m + 1), ((k + 1 : ℕ) : ℝ) * 1 * 2 =
          ((m + 1 + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
        have hsum : ∑ k ∈ Finset.range (m + 1), ((k + 1 : ℕ) : ℝ) * 1 * 2 =
            2 * ∑ k ∈ Finset.range (m + 1), ((k + 1 : ℕ) : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsum, two_mul_sum_range_add_one]
      rw [hrhs_val] at hnorm
      have hpos : (0 : ℝ) < ((m + 1 + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by positivity
      exact le_of_mul_le_mul_left (by simpa only [mul_one] using hnorm) hpos

end LoewnerCoefficient

/-! ### Convex derivative, growth, and covering distortion theorems -/

section DistortionAndCovering

private lemma hasDerivAt_ofReal_mul (u : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ) * u) u t :=
  (((hasDerivAt_id t).ofReal_comp).mul_const u).congr_deriv (one_mul u)

private lemma hasDerivAt_log_norm_deriv {f : ℂ → ℂ} {u : ℂ} {ρ : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hinj : InjOn f (Metric.ball 0 1))
    (hρu : (ρ : ℂ) * u ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (fun t : ℝ ↦ Real.log ‖deriv f ((t : ℂ) * u)‖)
      ((u * (deriv (deriv f) ((ρ : ℂ) * u) / deriv f ((ρ : ℂ) * u))).re) ρ := by
  have han : AnalyticAt ℂ f ((ρ : ℂ) * u) := hf.analyticAt (isOpen_ball.mem_nhds hρu)
  have hd_ne : deriv f ((ρ : ℂ) * u) ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hf isOpen_ball hinj hρu
  have hdf : HasDerivAt (deriv f ∘ fun t : ℝ ↦ (t : ℂ) * u)
      (u • deriv (deriv f) ((ρ : ℂ) * u)) ρ :=
    (han.deriv.differentiableAt.hasDerivAt).scomp ρ (hasDerivAt_ofReal_mul u ρ)
  have hlog_sq : HasDerivAt (fun t : ℝ ↦ Real.log (‖deriv f ((t : ℂ) * u)‖ ^ 2))
      (2 * inner ℝ (deriv f ((ρ : ℂ) * u)) (u • deriv (deriv f) ((ρ : ℂ) * u)) /
        ‖deriv f ((ρ : ℂ) * u)‖ ^ 2) ρ :=
    hdf.norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hd_ne))
  have hev : (fun t : ℝ ↦ Real.log ‖deriv f ((t : ℂ) * u)‖) =ᶠ[𝓝 ρ]
      (fun t : ℝ ↦ Real.log (‖deriv f ((t : ℂ) * u)‖ ^ 2) / 2) := by
    filter_upwards with t
    rw [Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero]
  refine (hlog_sq.div_const 2).congr_of_eventuallyEq hev |>.congr_deriv ?_
  rw [smul_eq_mul, Complex.inner, ← Complex.normSq_eq_norm_sq]
  have hdiv : u * (deriv (deriv f) ((ρ : ℂ) * u) / deriv f ((ρ : ℂ) * u)) =
      (starRingEnd ℂ (deriv f ((ρ : ℂ) * u)) * (u * deriv (deriv f) ((ρ : ℂ) * u))) /
        (Complex.normSq (deriv f ((ρ : ℂ) * u)) : ℂ) := by
    rw [_root_.div_eq_mul_inv, Complex.inv_def, ofReal_inv]; ring
  rw [hdiv, div_ofReal_re]
  have hns : Complex.normSq (deriv f ((ρ : ℂ) * u)) ≠ 0 := (Complex.normSq_pos.mpr hd_ne).ne'
  field_simp [hns]

private lemma radial_unit_ray {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    ‖z / (‖z‖ : ℂ)‖ = 1 ∧ (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) = z ∧
      ∀ t ∈ Icc (0 : ℝ) ‖z‖, (t : ℂ) * (z / (‖z‖ : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := by
  have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hu : ‖z / (‖z‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_self hr_pos.ne']
  refine ⟨hu, by field_simp [ofReal_ne_zero.mpr hr_pos.ne'], fun t ht ↦ ?_⟩
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, hu, mul_one]
  exact ht.2.trans_lt (mem_ball_zero_iff.mp hz)

/-- **Derivative distortion theorem for convex functions.** For every
`f ∈ Complex.IsConvexAnalytic` and `z ∈ Metric.ball (0 : ℂ) 1`,
`(1 + ‖z‖)⁻¹ ^ 2 ≤ ‖deriv f z‖ ≤ (1 - ‖z‖)⁻¹ ^ 2`. -/
theorem IsConvexAnalytic.norm_deriv_bounds {f : ℂ → ℂ} (hf : IsConvexAnalytic f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 + ‖z‖)⁻¹ ^ 2 ≤ ‖deriv f z‖ ∧ ‖deriv f z‖ ≤ (1 - ‖z‖)⁻¹ ^ 2 := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [hf.isNormalizedAnalytic.deriv_zero]
  let r : ℝ := ‖z‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hz0
  have hr_lt : r < 1 := mem_ball_zero_iff.mp hz
  obtain ⟨hu_norm, hru, hmem⟩ := radial_unit_ray hz hz0
  let u : ℂ := z / (r : ℂ)
  let L : ℝ → ℝ := fun t ↦ Real.log ‖deriv f ((t : ℂ) * u)‖
  have hf_sch := hf.isSchlicht
  have hL_deriv : ∀ t ∈ Icc (0 : ℝ) r,
      HasDerivAt L ((u * (deriv (deriv f) ((t : ℂ) * u) / deriv f ((t : ℂ) * u))).re) t :=
    fun t ht ↦ hasDerivAt_log_norm_deriv hf_sch.differentiableOn hf_sch.injOn (hmem t ht)
  have hL_cont : ContinuousOn L (Icc 0 r) :=
    fun t ht ↦ (hL_deriv t ht).continuousAt.continuousWithinAt
  have hL0 : L 0 = 0 := by simp [L, hf.isNormalizedAnalytic.deriv_zero]
  let B_up : ℝ → ℝ := fun t ↦ -2 * Real.log (1 - t)
  let B_low : ℝ → ℝ := fun t ↦ -2 * Real.log (1 + t)
  have hB_derivs : ∀ t ∈ Icc (0 : ℝ) r,
      HasDerivAt B_up (2 / (1 - t)) t ∧ HasDerivAt B_low (-2 / (1 + t)) t := by
    intro t ht
    have h1 : 1 - t ≠ 0 := by linarith [ht.2]
    have h2 : 1 + t ≠ 0 := by linarith [ht.1]
    have d1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1 / (1 - t)) t := by
      simpa using ((hasDerivAt_id t).const_sub 1).log h1
    have d2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log h2
    exact ⟨(d1.const_mul (-2)).congr_deriv (by field_simp [h1]),
      (d2.const_mul (-2)).congr_deriv (by field_simp [h2])⟩
  let p : ℂ → ℂ := fun w ↦ 1 + w * deriv (deriv f) w / deriv f w
  have hp : IsNormalizedCaratheodory p := isNormalizedCaratheodory_one_add_mul_deriv_div hf
  have hre_bounds : ∀ t ∈ Ico (0 : ℝ) r,
      -2 / (1 + t) ≤ (u * (deriv (deriv f) ((t : ℂ) * u) / deriv f ((t : ℂ) * u))).re ∧
        (u * (deriv (deriv f) ((t : ℂ) * u) / deriv f ((t : ℂ) * u))).re ≤ 2 / (1 - t) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have ha2 : ‖deriv (deriv f) 0‖ ≤ 2 := by
        have h2 := hf.norm_iteratedDeriv_zero_div_factorial_le_one 2
        rw [iteratedDeriv_succ, iteratedDeriv_one, Nat.factorial_two, Nat.cast_ofNat, norm_div,
          Complex.norm_ofNat] at h2
        linarith
      have habs : |(u * deriv (deriv f) 0).re| ≤ 2 :=
        (Complex.abs_re_le_norm _).trans (by rw [norm_mul, hu_norm, one_mul]; exact ha2)
      rw [abs_le] at habs
      simp only [ofReal_zero, zero_mul, hf.isNormalizedAnalytic.deriv_zero, div_one, add_zero,
        sub_zero]
      exact ⟨habs.1, habs.2⟩
    · have htu_mem := hmem t ⟨ht.1, ht.2.le⟩
      have htu_norm : ‖(t : ℂ) * u‖ = t := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, hu_norm, mul_one]
      have hlow := (isNormalizedCaratheodory_iff.mp hp).1.re_zero_mul_one_sub_div_one_add_le_re
        htu_mem
      have hup := (isNormalizedCaratheodory_iff.mp hp).1.re_le_re_zero_mul_one_add_div_one_sub
        htu_mem
      rw [(isNormalizedCaratheodory_iff.mp hp).2, one_re, one_mul, htu_norm] at hlow hup
      have hp_re : (p ((t : ℂ) * u)).re =
          1 + t * (u * (deriv (deriv f) ((t : ℂ) * u) / deriv f ((t : ℂ) * u))).re := by
        rw [show p ((t : ℂ) * u) =
            1 + (t : ℂ) * (u * (deriv (deriv f) ((t : ℂ) * u) / deriv f ((t : ℂ) * u))) by
          dsimp only [p]; ring, add_re, one_re, re_ofReal_mul]
      rw [hp_re] at hlow hup
      have h1pt : 0 < 1 + t := by linarith
      have h1mt : 0 < 1 - t := by linarith [ht.2]
      have hsub_low : -2 * t / (1 + t) ≤
          t * (u * (deriv (deriv f) ((t : ℂ) * u) / deriv f ((t : ℂ) * u))).re := by
        have hdiff : (1 - t) / (1 + t) - 1 = -2 * t / (1 + t) := by field_simp [h1pt.ne']; ring
        linarith
      have hsub_up : t * (u * (deriv (deriv f) ((t : ℂ) * u) / deriv f ((t : ℂ) * u))).re ≤
          2 * t / (1 - t) := by
        have hdiff : (1 + t) / (1 - t) - 1 = 2 * t / (1 - t) := by field_simp [h1mt.ne']; ring
        linarith
      have hml : -2 * t / (1 + t) = t * (-2 / (1 + t)) := by ring
      have hmu : 2 * t / (1 - t) = t * (2 / (1 - t)) := by ring
      exact ⟨le_of_mul_le_mul_left (by linarith) ht_pos,
        le_of_mul_le_mul_left (by linarith) ht_pos⟩
  have h_up := image_le_of_deriv_right_le_deriv_boundary hL_cont
    (fun t ht ↦ (hL_deriv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (by simp [hL0, B_up])
    (fun t ht ↦ (hB_derivs t ht).1.continuousAt.continuousWithinAt)
    (fun t ht ↦ (hB_derivs t ⟨ht.1, ht.2.le⟩).1.hasDerivWithinAt)
    (fun t ht ↦ (hre_bounds t ht).2) ⟨hr_pos.le, le_rfl⟩
  have h_low := image_le_of_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hB_derivs t ht).2.continuousAt.continuousWithinAt)
    (fun t ht ↦ (hB_derivs t ⟨ht.1, ht.2.le⟩).2.hasDerivWithinAt) (by simp [hL0, B_low]) hL_cont
    (fun t ht ↦ (hL_deriv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (fun t ht ↦ (hre_bounds t ht).1) ⟨hr_pos.le, le_rfl⟩
  have hdfz_pos : 0 < ‖deriv f z‖ := norm_pos_iff.mpr (hf.deriv_ne_zero hz)
  have h1mr : 0 < 1 - r := by linarith
  have h1pr : 0 < 1 + r := by linarith
  have hLr_val : L r = Real.log ‖deriv f z‖ := by dsimp [L, u, r]; rw [hru]
  rw [hLr_val, show B_up r = Real.log ((1 - r)⁻¹ ^ 2) by
    dsimp [B_up]; rw [Real.log_pow, Real.log_inv]; push_cast; ring] at h_up
  rw [hLr_val, show B_low r = Real.log ((1 + r)⁻¹ ^ 2) by
    dsimp [B_low]; rw [Real.log_pow, Real.log_inv]; push_cast; ring] at h_low
  exact ⟨(Real.log_le_log_iff (by positivity) hdfz_pos).mp h_low,
    (Real.log_le_log_iff hdfz_pos (by positivity)).mp h_up⟩

/-- **Growth distortion theorem for convex functions.** For every `f ∈ Complex.IsConvexAnalytic`
and `z ∈ Metric.ball (0 : ℂ) 1`, `‖z‖ / (1 + ‖z‖) ≤ ‖f z‖ ≤ ‖z‖ / (1 - ‖z‖)`. -/
theorem IsConvexAnalytic.norm_bounds {f : ℂ → ℂ} (hf : IsConvexAnalytic f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖z‖ / (1 + ‖z‖) ≤ ‖f z‖ ∧ ‖f z‖ ≤ ‖z‖ / (1 - ‖z‖) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [hf.isNormalizedAnalytic.map_zero]
  let r : ℝ := ‖z‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hz0
  have hr_lt : r < 1 := mem_ball_zero_iff.mp hz
  have hf_sch := hf.isSchlicht
  constructor
  · have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * f z ∈ f '' Metric.ball 0 1 := fun t ht ↦ by
      have hc := hf.convex_image_ball (mem_image_of_mem f (mem_ball_self one_pos))
        (mem_image_of_mem f hz) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      simpa [hf.isNormalizedAnalytic.map_zero, Complex.real_smul] using hc
    let β : ℝ → ℂ := fun t ↦ Function.invFunOn f (Metric.ball 0 1) ((t : ℂ) * f z)
    have hβ0 : β 0 = 0 := by
      simpa [β, hf.isNormalizedAnalytic.map_zero] using
        hf_sch.injOn.leftInvOn_invFunOn (mem_ball_self one_pos)
    have hβ1 : β 1 = z := by simpa [β] using hf_sch.injOn.leftInvOn_invFunOn hz
    have hβ_mem : ∀ t ∈ Icc (0 : ℝ) 1, β t ∈ Metric.ball (0 : ℂ) 1 := by
      intro t ht; obtain ⟨w, hw, hw_eq⟩ := hseg t ht
      change Function.invFunOn f (Metric.ball 0 1) ((t : ℂ) * f z) ∈ Metric.ball 0 1
      rwa [← hw_eq, hf_sch.injOn.leftInvOn_invFunOn hw]
    have hβ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt β (f z * (deriv f (β t))⁻¹) t := by
      intro t ht
      have hg_at := TauCeti.hasDerivAt_invFunOn hf_sch.differentiableOn isOpen_ball hf_sch.injOn
        (hβ_mem t ht)
      rw [Function.invFunOn_eq (hseg t ht)] at hg_at
      exact (hg_at.scomp t (hasDerivAt_ofReal_mul (f z) t)).congr_deriv (smul_eq_mul _ _)
    let Φ : ℝ → ℝ := fun t ↦ ‖β t‖ / (1 + ‖β t‖)
    have hΦ_cont : ContinuousOn Φ (Icc 0 1) := by
      have hnc : ContinuousOn (fun t ↦ ‖β t‖) (Icc 0 1) :=
        continuous_norm.comp_continuousOn fun t ht ↦
          (hβ_deriv t ht).continuousAt.continuousWithinAt
      exact hnc.div (continuousOn_const.add hnc) fun t _ ↦ by positivity
    have hliminf : ∀ t ∈ Ico (0 : ℝ) 1, ∀ bnd : ℝ, ‖f z‖ < bnd →
        ∃ᶠ s in 𝓝[>] t, slope Φ t s < bnd := by
      intro t ht bnd hbnd
      have hmem_t := hβ_mem t ⟨ht.1, ht.2.le⟩
      let c : ℝ := (1 + ‖β t‖)⁻¹ ^ 2
      have hc_pos : 0 < c := by dsimp [c]; positivity
      have hnorm_v : ‖f z * (deriv f (β t))⁻¹‖ ≤ ‖f z‖ / c := by
        rw [norm_mul, norm_inv, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left (norm_nonneg _) hc_pos (hf.norm_deriv_bounds hmem_t).1
      have hβ_at : ContinuousAt (fun s : ℝ ↦ ‖β s‖) t :=
        (hβ_deriv t ⟨ht.1, ht.2.le⟩).continuousAt.norm
      have hpos_t : (1 + ‖β t‖) * (1 + ‖β t‖) ≠ 0 :=
        (mul_pos (by positivity) (by positivity)).ne'
      have h2 : ContinuousAt (fun s : ℝ ↦ ((1 + ‖β s‖) * (1 + ‖β t‖))⁻¹) t :=
        ((continuousAt_const.add hβ_at).mul continuousAt_const).inv₀ hpos_t
      have h2_val : ((1 + ‖β t‖) * (1 + ‖β t‖))⁻¹ = c := by
        dsimp [c]; rw [inv_pow]; congr 1; ring
      have hlim_prod : Tendsto (fun s : ℝ ↦
          ‖slope β t s‖ * ((1 + ‖β s‖) * (1 + ‖β t‖))⁻¹)
          (𝓝[>] t) (𝓝 (‖f z * (deriv f (β t))⁻¹‖ * c)) :=
        (((hasDerivAt_iff_tendsto_slope.mp (hβ_deriv t ⟨ht.1, ht.2.le⟩)).mono_left
          (nhdsWithin_mono t fun s hs ↦ ne_of_gt hs)).norm).mul
          (h2_val ▸ h2.tendsto.mono_left nhdsWithin_le_nhds)
      have hprod_lt : ‖f z * (deriv f (β t))⁻¹‖ * c < bnd := by
        have := mul_le_mul_of_nonneg_right hnorm_v hc_pos.le
        rw [div_mul_cancel₀ _ hc_pos.ne'] at this; exact this.trans_lt hbnd
      refine Filter.Eventually.frequently ?_
      filter_upwards [self_mem_nhdsWithin, hlim_prod.eventually (gt_mem_nhds hprod_lt)]
        with s hs_gt hs_lt
      have hst_pos : 0 < s - t := sub_pos.mpr hs_gt
      have hnum_pos : 0 ≤ ((1 + ‖β s‖) * (1 + ‖β t‖))⁻¹ := by positivity
      have hΦ_diff : Φ s - Φ t = (‖β s‖ - ‖β t‖) * ((1 + ‖β s‖) * (1 + ‖β t‖))⁻¹ := by
        dsimp [Φ]; have hd1 : 1 + ‖β s‖ ≠ 0 := by positivity
        have hd2 : 1 + ‖β t‖ ≠ 0 := by positivity
        field_simp [hd1, hd2]; ring
      have hsl_le : slope Φ t s ≤ ‖slope β t s‖ * ((1 + ‖β s‖) * (1 + ‖β t‖))⁻¹ := by
        rw [slope_def_field, hΦ_diff, mul_div_right_comm]
        have hdiv_le : (‖β s‖ - ‖β t‖) / (s - t) ≤ ‖slope β t s‖ := by
          rw [slope_def_module, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hst_pos.le),
            div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left (norm_sub_norm_le _ _) (inv_nonneg.mpr hst_pos.le)
        exact mul_le_mul_of_nonneg_right hdiv_le hnum_pos
      exact hsl_le.trans_lt hs_lt
    have hB_cont : ContinuousOn (fun s : ℝ ↦ ‖f z‖ * s) (Icc 0 1) :=
      continuousOn_const.mul continuousOn_id
    have hB_deriv : ∀ t ∈ Ico (0 : ℝ) 1,
        HasDerivWithinAt (fun s : ℝ ↦ ‖f z‖ * s) ‖f z‖ (Ici t) t :=
      fun t _ ↦ (((hasDerivAt_id t).const_mul ‖f z‖).congr_deriv (mul_one _)).hasDerivWithinAt
    simpa [Φ, hβ1] using image_le_of_liminf_slope_right_le_deriv_boundary hΦ_cont
      (by simp [Φ, hβ0]) hB_cont hB_deriv hliminf (right_mem_Icc.mpr zero_le_one)
  · obtain ⟨hu_norm, hru, hmem⟩ := radial_unit_ray hz hz0
    let u : ℂ := z / (r : ℂ)
    let γ : ℝ → ℂ := fun t ↦ f ((t : ℂ) * u)
    have hγ_deriv : ∀ t ∈ Icc (0 : ℝ) r, HasDerivAt γ (u • deriv f ((t : ℂ) * u)) t := fun t ht ↦
      ((hf_sch.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds (hmem t ht))).hasDerivAt).scomp t (hasDerivAt_ofReal_mul u t)
    let B : ℝ → ℝ := fun t ↦ t / (1 - t)
    have hB_deriv : ∀ t ∈ Icc (0 : ℝ) r, HasDerivAt B ((1 - t)⁻¹ ^ 2) t := by
      intro t ht
      have h1 : 1 - t ≠ 0 := by linarith [ht.2]
      have dden : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub 1
      exact ((hasDerivAt_id (𝕜 := ℝ) t).div dden h1).congr_deriv
        (by dsimp [id]; field_simp [h1]; ring)
    simpa [γ, u, hru, B, r] using image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (fun t ht ↦ (hγ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hγ_deriv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
      (by simp [γ, hf.isNormalizedAnalytic.map_zero, B])
      (fun t ht ↦ (hB_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hB_deriv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (fun t ht ↦ by
        rw [norm_smul, hu_norm, one_mul]
        have hd_up := (hf.norm_deriv_bounds (hmem t ⟨ht.1, ht.2.le⟩)).2
        rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, hu_norm, mul_one] at hd_up)
      ⟨hr_pos.le, le_rfl⟩

/-- **Convex one-half covering theorem.** For every `f ∈ Complex.IsConvexAnalytic`,
`Metric.ball (0 : ℂ) (1 / 2) ⊆ f '' Metric.ball 0 1`. -/
theorem IsConvexAnalytic.ball_half_subset_image {f : ℂ → ℂ} (hf : IsConvexAnalytic f) :
    Metric.ball (0 : ℂ) (1 / 2) ⊆ f '' Metric.ball 0 1 := by
  intro w hw
  have hw_lt : ‖w‖ < 1 / 2 := mem_ball_zero_iff.mp hw
  let r : ℝ := (1 + 2 * ‖w‖) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith [norm_nonneg w]
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hw_lt_R : ‖w‖ < r / (1 + r) := by
    rw [lt_div_iff₀ (by linarith)]
    dsimp [r]
    nlinarith [norm_nonneg w]
  have hf_sch := hf.isSchlicht
  have hsub := ball_subset_image_ball_of_continuousOn_of_injOn (E := ℂ) hr_pos
    (hf_sch.differentiableOn.continuousOn.mono (Metric.closedBall_subset_ball hr_lt))
    (hf_sch.injOn.mono (Metric.ball_subset_ball hr_lt.le))
    (R := r / (1 + r)) fun z hz ↦ by
      have hz_norm : ‖z‖ = r := by simpa [mem_sphere_zero_iff_norm] using hz
      have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hz_norm]; exact hr_lt
      simpa [hf.isNormalizedAnalytic.map_zero, hz_norm] using (hf.norm_bounds hz_ball).1
  rw [hf.isNormalizedAnalytic.map_zero] at hsub
  exact image_mono (Metric.ball_subset_ball hr_lt.le) (hsub (mem_ball_zero_iff.mpr hw_lt_R))

/-- **Koebe in-radius lower bound for convex functions.** Every `f ∈ Complex.IsConvexAnalytic`
satisfies `(1 / 2 : ℝ) ≤ koebeRadius (f '' Metric.ball 0 1)`. -/
theorem IsConvexAnalytic.half_le_koebeRadius {f : ℂ → ℂ} (hf : IsConvexAnalytic f) :
    (1 / 2 : ℝ) ≤ koebeRadius (f '' Metric.ball 0 1) :=
  le_koebeRadius_of_ball_subset (nonempty_compl_image_ball_of_isSchlicht hf.isSchlicht)
    hf.ball_half_subset_image

end DistortionAndCovering

/-! ### Extremal convex half-plane map and non-convex Koebe witness -/

section ExtremalWitnesses

/-- The extremal convex half-plane map $l(z) = z / (1 - z)$ mapping `Metric.ball 0 1`
conformally onto `{w : ℂ | -1 / 2 < w.re}`. -/
noncomputable def convexHalfPlaneFun (z : ℂ) : ℂ := z / (1 - z)

/-- Definitional formula for `Complex.convexHalfPlaneFun` as a function `ℂ → ℂ`. -/
theorem convexHalfPlaneFun_def : convexHalfPlaneFun = fun z : ℂ ↦ z / (1 - z) := by rfl

/-- Pointwise evaluation formula `convexHalfPlaneFun z = z / (1 - z)`. -/
@[simp, grind =]
theorem convexHalfPlaneFun_apply (z : ℂ) : convexHalfPlaneFun z = z / (1 - z) := by rfl

private lemma one_sub_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z ≠ 0 :=
  (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero

private lemma hasDerivAt_convexHalfPlaneFun {z : ℂ} (hz : 1 - z ≠ 0) :
    HasDerivAt convexHalfPlaneFun (((1 - z) ^ 2)⁻¹) z := by
  rw [convexHalfPlaneFun_def]
  have dsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
    simpa using (hasDerivAt_id' z).const_sub 1
  exact ((hasDerivAt_id' z).div dsub hz).congr_deriv (by field_simp [hz]; ring)

/-- The extremal half-plane map `z ↦ z / (1 - z)` belongs to `Complex.IsConvexAnalytic`. -/
theorem isConvexAnalytic_convexHalfPlaneFun : IsConvexAnalytic convexHalfPlaneFun := by
  have hdiff : DifferentiableOn ℂ convexHalfPlaneFun (Metric.ball 0 1) := fun z hz ↦
    (hasDerivAt_convexHalfPlaneFun
      (one_sub_ne_zero_of_mem_ball hz)).differentiableAt.differentiableWithinAt
  have hd_ev : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv convexHalfPlaneFun =ᶠ[𝓝 z] fun w ↦ ((1 - w) ^ 2)⁻¹ := fun z hz ↦ by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (hasDerivAt_convexHalfPlaneFun (one_sub_ne_zero_of_mem_ball hw)).deriv
  have hd2 : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv (deriv convexHalfPlaneFun) z = 2 * ((1 - z) ^ 3)⁻¹ := by
    intro z hz
    have hne := one_sub_ne_zero_of_mem_ball hz
    have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      simpa using (hasDerivAt_id' z).const_sub 1
    have hpow : HasDerivAt (fun w : ℂ ↦ ((1 - w) ^ 2)⁻¹) (2 * ((1 - z) ^ 3)⁻¹) z :=
      ((hsub.fun_pow 2).fun_inv (pow_ne_zero 2 hne)).congr_deriv (by field_simp [hne]; ring)
    exact (hd_ev z hz).deriv_eq.trans hpow.deriv
  refine isConvexAnalytic_iff.mpr
    ⟨isNormalizedAnalytic_iff.mpr ⟨hdiff, by simp, by
      rw [(hd_ev 0 (mem_ball_self one_pos)).self_of_nhds]; simp⟩,
      fun z hz ↦ by
        rw [(hd_ev z hz).self_of_nhds]
        exact inv_ne_zero (pow_ne_zero 2 (one_sub_ne_zero_of_mem_ball hz)),
      fun z hz ↦ ?_⟩
  have hne := one_sub_ne_zero_of_mem_ball hz
  have hid : 1 + z * deriv (deriv convexHalfPlaneFun) z / deriv convexHalfPlaneFun z =
      cayleyCaratheodoryKernel z := by
    rw [(hd_ev z hz).self_of_nhds, hd2 z hz, cayleyCaratheodoryKernel_apply]
    field_simp [hne]; ring
  rw [hid]
  exact isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hz

/-- Convergent Taylor expansion `z / (1 - z) = ∑_{n=0}^∞ z ^ (n + 1)` on `Metric.ball 0 1`. -/
theorem hasSum_convexHalfPlaneFun {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ z ^ (n + 1)) (convexHalfPlaneFun z) := by
  have hgeom := (hasSum_geometric_of_norm_lt_one (mem_ball_zero_iff.mp hz)).mul_left z
  rw [← div_eq_mul_inv, ← convexHalfPlaneFun_apply] at hgeom
  exact hgeom.congr_fun fun n ↦ by rw [pow_succ']

private lemma iteratedDeriv_one_sub_inv_eventuallyEq (n : ℕ) :
    iteratedDeriv n (fun z : ℂ ↦ (1 - z)⁻¹) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ (n.factorial : ℂ) * ((1 - z) ^ (n + 1))⁻¹ := by
  induction n with
  | zero =>
    filter_upwards with z
    simp
  | succ n ih =>
    have hmem : ∀ᶠ z in 𝓝 (0 : ℂ), 1 - z ≠ 0 :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self (x := (0 : ℂ)) one_pos))
        fun _ hz ↦ one_sub_ne_zero_of_mem_ball hz
    filter_upwards [ih.eventuallyEq_nhds, hmem] with z hev hne
    have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      simpa using (hasDerivAt_id' z).const_sub 1
    have hpow := ((hsub.fun_pow (n + 1)).fun_inv (pow_ne_zero (n + 1) hne)).const_mul
      (n.factorial : ℂ)
    rw [iteratedDeriv_succ, hev.deriv_eq, hpow.deriv, Nat.factorial_succ]
    push_cast
    field_simp [hne]
    ring

/-- Every positive-order Taylor coefficient `l^{(n)}(0) / n!` (`1 ≤ n`) of
`Complex.convexHalfPlaneFun` equals `1`, showing sharpness of Loewner's coefficient bound. -/
theorem iteratedDeriv_convexHalfPlaneFun_zero_div_factorial {n : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv n convexHalfPlaneFun 0 / (n.factorial : ℂ) = 1 := by
  have heq : convexHalfPlaneFun =ᶠ[𝓝 (0 : ℂ)] fun z ↦ (1 - z)⁻¹ - 1 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    have hne := one_sub_ne_zero_of_mem_ball hz
    rw [convexHalfPlaneFun_apply]; field_simp [hne]; ring
  rw [heq.iteratedDeriv_eq n]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show (fun z : ℂ ↦ (1 - z)⁻¹ - 1) = (fun z ↦ (1 - z)⁻¹) - fun _ ↦ (1 : ℂ) from rfl,
    iteratedDeriv_succ']
  have hderiv : deriv ((fun z : ℂ ↦ (1 - z)⁻¹) - fun _ ↦ (1 : ℂ)) =
      deriv (fun z : ℂ ↦ (1 - z)⁻¹) := by
    ext z; simp [Pi.sub_def]
  rw [hderiv, ← iteratedDeriv_succ', (iteratedDeriv_one_sub_inv_eventuallyEq (m + 1)).self_of_nhds]
  have hfac : ((m + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp [div_self hfac]

/-- **Sharpness of the convex one-half covering theorem:** the Koebe in-radius of
`convexHalfPlaneFun '' Metric.ball 0 1` equals `1 / 2`. -/
theorem koebeRadius_image_convexHalfPlaneFun :
    koebeRadius (convexHalfPlaneFun '' Metric.ball 0 1) = 1 / 2 := by
  refine le_antisymm ?_ isConvexAnalytic_convexHalfPlaneFun.half_le_koebeRadius
  have hnot : -(1 / 2 : ℂ) ∉ convexHalfPlaneFun '' Metric.ball 0 1 := by
    rintro ⟨z, hz, heq⟩
    have hne := one_sub_ne_zero_of_mem_ball hz
    rw [convexHalfPlaneFun_apply] at heq
    have hz1 : z = -1 := by
      field_simp [hne] at heq
      linear_combination heq
    have hnorm := mem_ball_zero_iff.mp hz
    rw [hz1, norm_neg, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  rw [koebeRadius_def]
  calc Metric.infDist (0 : ℂ) (convexHalfPlaneFun '' Metric.ball 0 1)ᶜ
      ≤ dist (0 : ℂ) (-(1 / 2 : ℂ)) := Metric.infDist_le_dist_of_mem hnot
    _ = 1 / 2 := by rw [dist_zero_left, norm_neg]; norm_num

/-- **Negative non-convexity witness:** the Koebe function `Complex.koebeFun` does not belong to
`Complex.IsConvexAnalytic`. -/
theorem not_isConvexAnalytic_koebeFun : ¬ IsConvexAnalytic koebeFun := fun h ↦
  neg_one_fourth_notMem_image_koebeFun
    (h.ball_half_subset_image (by rw [mem_ball_zero_iff]; norm_num))

end ExtremalWitnesses

end Complex
