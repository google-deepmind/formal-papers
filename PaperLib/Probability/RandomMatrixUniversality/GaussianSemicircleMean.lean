module

public import PaperLib.Probability.RandomMatrixUniversality.GaussianCutoffBounds
public import TauCeti.Probability.Distributions.Semicircle.LocationScale

import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Semicircle.ResolventTransform

/-!
# Exterior Semicircle Stability and Individual-Row Mean Approximation

This file proves exterior stability of the semicircle Stieltjes transform
`m_{sc,ρ}(z) = resolventTransform (semicircleReal 0 ρ) z` on `ℂ \ [-2√ρ, 2√ρ]` and combines it
with the cutoff Poincaré variance bounds and individual-row Stein identity from
`GaussianCutoffBounds` to obtain uniform `O(N⁻¹)` individual-row mean approximation:

* `mul_norm_sq_resolventTransform_semicircleReal_lt_one`: `(v : ℝ) * ‖m_{sc,v}(z)‖ ^ 2 < 1` for
  every `z ∉ (↑) '' Icc (-2√v) (2√v)` (including real exterior points `|x| > 2√v`);
* `branch_lock_exteriorBox`: continuous IVT branch-locking on the compact exterior
  square-minus-strip envelope `exteriorBox R₃ r T`, connecting every exterior point to `T * I`;
* `norm_integral_specCutoff_resolvent_diag_sub_semicircle_le`: non-asymptotic `O(N⁻¹)` bound on
  `‖E[χ R_{ii}(z)] - m_{sc,ρ}(z)‖` uniformly over `i : Fin N` and `z ∈ exteriorBox R₃ r T`;
* `eventually_norm_integral_specCutoff_resolvent_diag_sub_semicircle_le`: asymptotic wrapper using
  the superpolynomial macroscopic operator-norm tail bound from `GaussianOpNorm`.
-/

public section

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ComplexConjugate
open Filter MeasureTheory Metric Set TauCeti.Probability

namespace ProbabilityTheory

section ExteriorSemicircleMean

/-- Real normed-algebra structure on complex matrices via the L2 operator norm. -/
private local instance matrixComplexNormedAlgebraRealMean (n : Type*) [Fintype n]
    [DecidableEq n] : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

/-- The semicircle resolvent transform is analytic off `[-2√v, 2√v]`. -/
theorem analyticOn_resolventTransform_semicircleReal (v : ℝ≥0) :
    AnalyticOn ℂ (resolventTransform (semicircleReal 0 v) : ℂ → ℂ)
      (((↑) : ℝ → ℂ) '' Icc (-(2 * Real.sqrt (v : ℝ))) (2 * Real.sqrt (v : ℝ)))ᶜ := by
  have hsupp : (semicircleReal 0 v).support =
      Icc (-(2 * Real.sqrt (v : ℝ))) (2 * Real.sqrt (v : ℝ)) := by
    simpa only [zero_sub, zero_add] using support_semicircleReal 0 v
  have hmap : algebraMap ℝ ℂ '' (semicircleReal 0 v).support =
      ((↑) : ℝ → ℂ) '' Icc (-(2 * Real.sqrt (v : ℝ))) (2 * Real.sqrt (v : ℝ)) := by
    rw [hsupp]; rfl
  rw [← hmap]
  exact analyticOn_resolventTransform

/-- Off `[-2√v, 2√v]`, the semicircle resolvent transform satisfies
`v * m(z)^2 + z * m(z) + 1 = 0`. -/
theorem resolventTransform_semicircleReal_zero_quadratic (v : ℝ≥0) {z : ℂ}
    (hz : z ∉ ((↑) : ℝ → ℂ) '' Icc (-(2 * Real.sqrt (v : ℝ))) (2 * Real.sqrt (v : ℝ))) :
    (v : ℂ) * (resolventTransform (semicircleReal 0 v) z *
      resolventTransform (semicircleReal 0 v) z) +
      z * resolventTransform (semicircleReal 0 v) z + 1 = 0 := by
  have hz' : z ∉ ((↑) : ℝ → ℂ) '' Icc (0 - 2 * Real.sqrt (v : ℝ)) (0 + 2 * Real.sqrt (v : ℝ)) := by
    simpa [zero_sub, zero_add] using hz
  simpa [sub_zero] using resolventTransform_semicircleReal_quadratic_eq_zero hz'

/-- Off `[-2√v, 2√v]`, the semicircle resolvent transform is nonzero. -/
theorem resolventTransform_semicircleReal_ne_zero_off_supp (v : ℝ≥0) {z : ℂ}
    (hz : z ∉ ((↑) : ℝ → ℂ) '' Icc (-(2 * Real.sqrt (v : ℝ))) (2 * Real.sqrt (v : ℝ))) :
    resolventTransform (semicircleReal 0 v) z ≠ 0 := by
  intro h0
  have hq := resolventTransform_semicircleReal_zero_quadratic v hz
  rw [h0] at hq
  simp at hq

/-- Pointwise norm bound `‖m_{sc,v}(z)‖ ≤ δ⁻¹` whenever `z` is at distance `≥ δ` from
`[-2√v, 2√v]`. -/
theorem norm_resolventTransform_semicircleReal_le (v : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) {z : ℂ}
    (hz : ∀ x ∈ Icc (-(2 * Real.sqrt (v : ℝ))) (2 * Real.sqrt (v : ℝ)), δ ≤ ‖(x : ℂ) - z‖) :
    ‖resolventTransform (semicircleReal 0 v) z‖ ≤ δ⁻¹ := by
  rw [resolventTransform_apply]
  have hae : ∀ᵐ x ∂semicircleReal 0 v, ‖resolvent (R := ℝ) z x‖ ≤ δ⁻¹ := by
    filter_upwards [ae_mem_Icc_semicircleReal 0 v] with x hx
    have hx' : x ∈ Icc (-(2 * Real.sqrt (v : ℝ))) (2 * Real.sqrt (v : ℝ)) := by
      simpa [zero_sub, zero_add] using hx
    have hdx : δ ≤ ‖(x : ℂ) - z‖ := hz x hx'
    have hne : (x : ℂ) - z ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hdx; linarith
    have hres : resolvent (R := ℝ) z x = ((x : ℂ) - z)⁻¹ := by
      simp [resolvent, Ring.inverse_eq_inv']
    rw [hres, norm_inv]
    exact inv_anti₀ hδ hdx
  calc ‖∫ x, resolvent (R := ℝ) z x ∂semicircleReal 0 v‖
      ≤ ∫ x, ‖resolvent (R := ℝ) z x‖ ∂semicircleReal 0 v := norm_integral_le_integral_norm _
    _ ≤ ∫ _, δ⁻¹ ∂semicircleReal 0 v := by
        by_cases hint : Integrable (fun x ↦ ‖resolvent (R := ℝ) z x‖) (semicircleReal 0 v)
        · exact integral_mono_ae hint (integrable_const _) hae
        · rw [integral_undef hint, integral_const, probReal_univ, one_smul]
          exact inv_nonneg.mpr hδ.le
    _ = δ⁻¹ := by rw [integral_const, probReal_univ, one_smul]

/-- **Exterior stability of the semicircle law**: for every `v > 0` and every `z` outside
`[-2√v, 2√v]` (including real exterior points), `(v : ℝ) * ‖m_{sc,v}(z)‖ ^ 2 < 1`. -/
theorem mul_norm_sq_resolventTransform_semicircleReal_lt_one {v : ℝ≥0} (hv : 0 < v) {z : ℂ}
    (hz : z ∉ ((↑) : ℝ → ℂ) '' Icc (-(2 * Real.sqrt (v : ℝ))) (2 * Real.sqrt (v : ℝ))) :
    (v : ℝ) * ‖resolventTransform (semicircleReal 0 v) z‖ ^ 2 < 1 := by
  have hvpos : (0 : ℝ) < (v : ℝ) := hv
  have hpos_im : ∀ w : ℂ, 0 < w.im →
      (v : ℝ) * ‖resolventTransform (semicircleReal 0 v) w‖ ^ 2 < 1 := by
    intro w hw
    have hw_out : w ∉ ((↑) : ℝ → ℂ) '' Icc (-(2 * Real.sqrt (v : ℝ))) (2 * Real.sqrt (v : ℝ)) := by
      rintro ⟨x, -, rfl⟩; simp at hw
    set m := resolventTransform (semicircleReal 0 v) w
    have hm_ne : m ≠ 0 := resolventTransform_semicircleReal_ne_zero_off_supp v hw_out
    have hq := resolventTransform_semicircleReal_zero_quadratic v hw_out
    have hw_eq : w = -((v : ℂ) * m + m⁻¹) := by
      have h1 : w * m = -((v : ℂ) * (m * m) + 1) := by linear_combination hq
      have h2 : w * m * m⁻¹ = -((v : ℂ) * (m * m) + 1) * m⁻¹ := congrArg (· * m⁻¹) h1
      rw [mul_assoc, mul_inv_cancel₀ hm_ne, mul_one] at h2
      rw [h2]; field_simp [hm_ne]
    have him : w.im = m.im * ((‖m‖ ^ 2)⁻¹ - (v : ℝ)) := by
      have h1 := congrArg Complex.im hw_eq
      simp only [Complex.neg_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.inv_im, Complex.normSq_eq_norm_sq] at h1
      rw [h1]; ring
    have hmim : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hw
    have hdiff : 0 < (‖m‖ ^ 2)⁻¹ - (v : ℝ) := by nlinarith
    have hmn : 0 < ‖m‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hm_ne)
    have hlt : (v : ℝ) < (‖m‖ ^ 2)⁻¹ := by linarith
    calc (v : ℝ) * ‖m‖ ^ 2 < (‖m‖ ^ 2)⁻¹ * ‖m‖ ^ 2 := mul_lt_mul_of_pos_right hlt hmn
      _ = 1 := inv_mul_cancel₀ hmn.ne'
  rcases lt_trichotomy z.im 0 with hlt | heq | hgt
  · have hconj : resolventTransform (semicircleReal 0 v) (conj z) =
        conj (resolventTransform (semicircleReal 0 v) z) := Measure.resolventTransform_conj _ z
    have h1 := hpos_im (conj z) (by simp [hlt])
    rwa [hconj, Complex.norm_conj] at h1
  · -- Real exterior point `z = x` with `|x| > 2√v`: take upper-half-plane limit, rule out `= 1`.
    have hopen : IsOpen (((↑) : ℝ → ℂ) ''
        Icc (-(2 * Real.sqrt (v : ℝ))) (2 * Real.sqrt (v : ℝ)))ᶜ :=
      (isCompact_Icc.image Complex.continuous_ofReal).isClosed.isOpen_compl
    have hcont : ContinuousAt (resolventTransform (semicircleReal 0 v) : ℂ → ℂ) z :=
      ((hopen.analyticOn_iff_analyticOnNhd.mp
        (analyticOn_resolventTransform_semicircleReal v)) z hz).continuousAt
    have hseq_tend : Tendsto (fun n : ℕ ↦ z + (((n : ℝ) + 1)⁻¹ : ℝ) * Complex.I) atTop (𝓝 z) := by
      have h0 : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun n : ℕ ↦ (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
        simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp h0).mul tendsto_const_nhds
      simpa using tendsto_const_nhds.add h1
    have hle : (v : ℝ) * ‖resolventTransform (semicircleReal 0 v) z‖ ^ 2 ≤ 1 := by
      refine le_of_tendsto (tendsto_const_nhds.mul ((hcont.tendsto.comp hseq_tend).norm.pow 2))
        (Eventually.of_forall fun n ↦ (hpos_im _ ?_).le)
      simp only [Complex.add_im, heq, zero_add, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
      positivity
    refine lt_of_le_of_ne hle fun h1 ↦ hz ?_
    set m := resolventTransform (semicircleReal 0 v) z
    have hm_ne : m ≠ 0 := resolventTransform_semicircleReal_ne_zero_off_supp v hz
    have hq := resolventTransform_semicircleReal_zero_quadratic v hz
    let w : ℂ := (Real.sqrt (v : ℝ) : ℂ) * m
    have hw_norm : ‖w‖ = 1 := by
      have hsq : ‖w‖ ^ 2 = 1 := by
        simp only [w, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
          Real.sq_sqrt hvpos.le]
        exact h1
      nlinarith [norm_nonneg w]
    have hw_ne : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw_norm; norm_num at hw_norm
    have hw_inv : w⁻¹ = conj w := by
      apply inv_eq_of_mul_eq_one_right
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw_norm]; norm_num
    have hz_eq : z = -((Real.sqrt (v : ℝ) : ℂ) * (w + w⁻¹)) := by
      have hsqrt_sq : ((Real.sqrt (v : ℝ) : ℂ)) ^ 2 = (v : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt hvpos.le]
      have hsqrt_ne : (Real.sqrt (v : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hvpos).ne'
      have h1' : w * w + z * m + 1 = 0 := by
        have hww : w * w = (v : ℂ) * (m * m) := by
          dsimp only [w]
          calc ((Real.sqrt (v : ℝ) : ℂ) * m) * ((Real.sqrt (v : ℝ) : ℂ) * m)
              = ((Real.sqrt (v : ℝ) : ℂ)) ^ 2 * (m * m) := by ring
            _ = (v : ℂ) * (m * m) := by rw [hsqrt_sq]
        rw [hww]; exact hq
      have h2' : z * (Real.sqrt (v : ℝ) : ℂ)⁻¹ * w = -(w * w + 1) := by
        have : z * (Real.sqrt (v : ℝ) : ℂ)⁻¹ * w = z * m := by
          dsimp only [w]; field_simp [hsqrt_ne]
        rw [this]; linear_combination h1'
      have h3' : z * (Real.sqrt (v : ℝ) : ℂ)⁻¹ = -(w + w⁻¹) := by
        have hmul := congrArg (· * w⁻¹) h2'
        rw [mul_assoc, mul_inv_cancel₀ hw_ne, mul_one] at hmul
        rw [hmul]; field_simp [hw_ne]
      calc z = z * (Real.sqrt (v : ℝ) : ℂ)⁻¹ * (Real.sqrt (v : ℝ) : ℂ) := by
            field_simp [hsqrt_ne]
        _ = -(w + w⁻¹) * (Real.sqrt (v : ℝ) : ℂ) := by rw [h3']
        _ = -((Real.sqrt (v : ℝ) : ℂ) * (w + w⁻¹)) := by ring
    refine ⟨-(2 * Real.sqrt (v : ℝ) * w.re), ⟨?_, ?_⟩, ?_⟩
    · have hwre : w.re ≤ 1 := (Complex.re_le_norm w).trans hw_norm.le
      nlinarith [Real.sqrt_nonneg (v : ℝ)]
    · have hwre : -1 ≤ w.re := by
        have := Complex.abs_re_le_norm w; rw [hw_norm] at this; exact (abs_le.mp this).1
      nlinarith [Real.sqrt_nonneg (v : ℝ)]
    · rw [hz_eq, hw_inv, Complex.add_conj]
      push_cast; ring
  · exact hpos_im z hgt

/-- Compact exterior box `[-T, T] × [-T, T]` minus the open `r`-neighborhood of `[-R₃, R₃]`. -/
def exteriorBox (R₃ r T : ℝ) : Set ℂ :=
  {w : ℂ | |w.re| ≤ T ∧ |w.im| ≤ T ∧ ∀ x ∈ Icc (-R₃) R₃, r ≤ ‖(x : ℂ) - w‖}

/-- `exteriorBox R₃ r T` is compact. -/
theorem isCompact_exteriorBox (R₃ r T : ℝ) : IsCompact (exteriorBox R₃ r T) := by
  have hsub : exteriorBox R₃ r T ⊆ closedBall (0 : ℂ) (Real.sqrt (T ^ 2 + T ^ 2)) := by
    intro w ⟨hre, him, _⟩
    rw [mem_closedBall_zero_iff]
    have h1 : ‖w‖ ^ 2 ≤ T ^ 2 + T ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hr2 : w.re * w.re ≤ T ^ 2 := by nlinarith [abs_le.mp hre]
      have hi2 : w.im * w.im ≤ T ^ 2 := by nlinarith [abs_le.mp him]
      linarith
    exact Real.le_sqrt_of_sq_le h1
  refine (isCompact_closedBall (0 : ℂ) (Real.sqrt (T ^ 2 + T ^ 2))).of_isClosed_subset ?_ hsub
  have h1 : IsClosed {w : ℂ | |w.re| ≤ T} := isClosed_le Complex.continuous_re.abs continuous_const
  have h2 : IsClosed {w : ℂ | |w.im| ≤ T} := isClosed_le Complex.continuous_im.abs continuous_const
  have h3 : IsClosed {w : ℂ | ∀ x ∈ Icc (-R₃) R₃, r ≤ ‖(x : ℂ) - w‖} := by
    have : {w : ℂ | ∀ x ∈ Icc (-R₃) R₃, r ≤ ‖(x : ℂ) - w‖} =
        ⋂ x ∈ Icc (-R₃) R₃, {w : ℂ | r ≤ ‖(x : ℂ) - w‖} := by ext w; simp
    rw [this]
    exact isClosed_biInter fun x _ ↦
      isClosed_le continuous_const (continuous_const.sub continuous_id').norm
  exact h1.inter (h2.inter h3)

/-- Single-segment IVT branch-locking lemma for a quadratic self-bounding inequality
`f t ≤ α + β * (f t)^2` with `4 * α * β < 1`. -/
private lemma segment_branch_lock {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hgap : 4 * α * β < 1)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (h0 : f 0 < (2 * β)⁻¹)
    (hquad : ∀ t ∈ Icc (0 : ℝ) 1, f t ≤ α + β * f t ^ 2) :
    f 1 ≤ 2 * α := by
  have h2α_lt : 2 * α < (2 * β)⁻¹ := by
    rw [← one_div, lt_div_iff₀ (by positivity)]
    nlinarith
  have hfb : ∀ t ∈ Icc (0 : ℝ) 1, f t ≤ 2 * α ∨ (2 * β)⁻¹ ≤ f t := by
    intro t ht
    by_contra h
    push Not at h
    have hlt1 : 2 * α < f t := h.1
    have hlt2 : f t < (2 * β)⁻¹ := h.2
    have h1 : β * f t < 1 / 2 := by
      rw [← one_div, lt_div_iff₀ (by positivity)] at hlt2
      nlinarith
    have h2 := hquad t ht
    nlinarith
  have hf0 : f 0 ≤ 2 * α := (hfb 0 ⟨le_rfl, zero_le_one⟩).resolve_right (not_le.mpr h0)
  by_contra h1gt
  push Not at h1gt
  have h1ge : (2 * β)⁻¹ ≤ f 1 := (hfb 1 ⟨zero_le_one, le_rfl⟩).resolve_left (not_le.mpr h1gt)
  let mid : ℝ := (2 * α + (2 * β)⁻¹) / 2
  have hmid_mem : mid ∈ Icc (f 0) (f 1) :=
    ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith⟩
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hf hmid_mem
  rcases hfb t ht with hle | hge <;> (dsimp only [mid] at hft; linarith)

/-- **Exterior-box IVT branch-locking lemma**: if `M : ℂ → ℝ` is continuous on `exteriorBox R₃ r T`
(with `R₃ + r ≤ T`), satisfies `M (T * I) < (2 * β)⁻¹` and `M w ≤ α + β * (M w)^2` on the box
with `4 * α * β < 1`, then `M w ≤ 2 * α` for EVERY `w ∈ exteriorBox R₃ r T`. -/
theorem branch_lock_exteriorBox {R₃ r T α β : ℝ} (hr : 0 < r) (hT : R₃ + r ≤ T)
    (hR₃ : 0 ≤ R₃) (hα : 0 ≤ α) (hβ : 0 < β) (hgap : 4 * α * β < 1)
    {M : ℂ → ℝ} (hM_cont : ContinuousOn M (exteriorBox R₃ r T))
    (hM_top : M ((T : ℂ) * Complex.I) < (2 * β)⁻¹)
    (hM_quad : ∀ w ∈ exteriorBox R₃ r T, M w ≤ α + β * M w ^ 2) :
    ∀ w ∈ exteriorBox R₃ r T, M w ≤ 2 * α := by
  have hT_pos : 0 < T := by linarith
  have h2α_lt : 2 * α < (2 * β)⁻¹ := by rw [← one_div, lt_div_iff₀ (by positivity)]; nlinarith
  have hstep : ∀ {u v : ℂ}, (∀ t ∈ Icc (0 : ℝ) 1, (1 - (t : ℂ)) * u + (t : ℂ) * v ∈
      exteriorBox R₃ r T) → M u < (2 * β)⁻¹ → M v ≤ 2 * α := by
    intro u v hseg hu
    let γ : ℝ → ℂ := fun t ↦ (1 - (t : ℂ)) * u + (t : ℂ) * v
    have hγ_cont : Continuous γ :=
      (continuous_const.sub Complex.continuous_ofReal |>.mul continuous_const).add
        (Complex.continuous_ofReal.mul continuous_const)
    have hcomp : ContinuousOn (M ∘ γ) (Icc 0 1) :=
      hM_cont.comp hγ_cont.continuousOn (fun t ht ↦ hseg t ht)
    have h0 : (M ∘ γ) 0 < (2 * β)⁻¹ := by simpa [γ] using hu
    have h1 := segment_branch_lock hα hβ hgap hcomp h0 (fun t ht ↦ hM_quad _ (hseg t ht))
    simpa [γ] using h1
  have hhoriz : ∀ {a b s : ℝ}, |a| ≤ T → |b| ≤ T → |s| = T →
      ∀ t ∈ Icc (0 : ℝ) 1,
        (1 - (t : ℂ)) * (⟨a, s⟩ : ℂ) + (t : ℂ) * (⟨b, s⟩ : ℂ) ∈ exteriorBox R₃ r T := by
    intro a b s ha hb hs t ⟨ht0, ht1⟩
    refine ⟨?_, ?_, ?_⟩
    · have hre : ((1 - (t : ℂ)) * (⟨a, s⟩ : ℂ) + (t : ℂ) * (⟨b, s⟩ : ℂ)).re =
          (1 - t) * a + t * b := by simp
      rw [hre, abs_le]
      constructor <;> nlinarith [abs_le.mp ha, abs_le.mp hb]
    · have him : ((1 - (t : ℂ)) * (⟨a, s⟩ : ℂ) + (t : ℂ) * (⟨b, s⟩ : ℂ)).im = s := by
        simp; ring
      rw [him, hs]
    · intro x _
      have him : (((x : ℂ) - ((1 - (t : ℂ)) * (⟨a, s⟩ : ℂ) + (t : ℂ) * (⟨b, s⟩ : ℂ))).im) = -s := by
        simp; ring
      calc r ≤ T := by linarith
        _ = |-s| := by rw [abs_neg, hs]
        _ = |((x : ℂ) - ((1 - (t : ℂ)) * (⟨a, s⟩ : ℂ) + (t : ℂ) * (⟨b, s⟩ : ℂ))).im| := by rw [him]
        _ ≤ ‖(x : ℂ) - ((1 - (t : ℂ)) * (⟨a, s⟩ : ℂ) + (t : ℂ) * (⟨b, s⟩ : ℂ))‖ :=
            Complex.abs_im_le_norm _
  have htop_eq : (T : ℂ) * Complex.I = (⟨0, T⟩ : ℂ) := by apply Complex.ext <;> simp
  have htop_bound : M (⟨0, T⟩ : ℂ) < (2 * β)⁻¹ := by rwa [← htop_eq]
  intro w ⟨hwre, hwim, hwdist⟩
  rcases lt_trichotomy w.im 0 with hneg | hzero | hpos
  · have hTT : M (⟨T, T⟩ : ℂ) ≤ 2 * α := hstep
      (hhoriz (by simp [hT_pos.le]) (by simp [abs_of_pos hT_pos]) (abs_of_pos hT_pos)) htop_bound
    have hTmT : M (⟨T, -T⟩ : ℂ) ≤ 2 * α := by
      refine hstep (fun t ⟨ht0, ht1⟩ ↦ ?_) (hTT.trans_lt h2α_lt)
      refine ⟨?_, ?_, ?_⟩
      · have hre : ((1 - (t : ℂ)) * (⟨T, T⟩ : ℂ) + (t : ℂ) * (⟨T, -T⟩ : ℂ)).re = T := by
          simp; ring
        rw [hre, abs_of_pos hT_pos]
      · have him : ((1 - (t : ℂ)) * (⟨T, T⟩ : ℂ) + (t : ℂ) * (⟨T, -T⟩ : ℂ)).im =
            (1 - 2 * t) * T := by simp; ring
        rw [him, abs_le]; constructor <;> nlinarith
      · intro x ⟨_, hx2⟩
        have hre : ((x : ℂ) - ((1 - (t : ℂ)) * (⟨T, T⟩ : ℂ) + (t : ℂ) * (⟨T, -T⟩ : ℂ))).re =
            x - T := by simp; ring
        calc r ≤ T - x := by linarith
          _ ≤ |x - T| := by rw [abs_sub_comm]; exact le_abs_self _
          _ = |((x : ℂ) - ((1 - (t : ℂ)) * (⟨T, T⟩ : ℂ) + (t : ℂ) * (⟨T, -T⟩ : ℂ))).re| := by
              rw [hre]
          _ ≤ ‖(x : ℂ) - ((1 - (t : ℂ)) * (⟨T, T⟩ : ℂ) + (t : ℂ) * (⟨T, -T⟩ : ℂ))‖ :=
              Complex.abs_re_le_norm _
    have hwmT : M (⟨w.re, -T⟩ : ℂ) ≤ 2 * α := hstep
      (hhoriz (by simp [abs_of_pos hT_pos]) hwre (by rw [abs_neg, abs_of_pos hT_pos]))
      (hTmT.trans_lt h2α_lt)
    refine hstep (fun t ⟨ht0, ht1⟩ ↦ ?_) (hwmT.trans_lt h2α_lt)
    have hre : ((1 - (t : ℂ)) * (⟨w.re, -T⟩ : ℂ) + (t : ℂ) * w).re = w.re := by simp; ring
    have him : ((1 - (t : ℂ)) * (⟨w.re, -T⟩ : ℂ) + (t : ℂ) * w).im =
        (1 - t) * (-T) + t * w.im := by simp
    refine ⟨by rw [hre]; exact hwre, ?_, ?_⟩
    · rw [him, abs_le]; constructor <;> nlinarith [abs_le.mp hwim]
    · intro x hx
      have hsq : ‖(x : ℂ) - w‖ ^ 2 ≤
          ‖(x : ℂ) - ((1 - (t : ℂ)) * (⟨w.re, -T⟩ : ℂ) + (t : ℂ) * w)‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply, Complex.normSq_apply]
        have hre1 : ((x : ℂ) - ((1 - (t : ℂ)) * (⟨w.re, -T⟩ : ℂ) + (t : ℂ) * w)).re =
            x - w.re := by simp [hre]
        have him1 : ((x : ℂ) - ((1 - (t : ℂ)) * (⟨w.re, -T⟩ : ℂ) + (t : ℂ) * w)).im =
            -((1 - t) * (-T) + t * w.im) := by simp [him]
        rw [hre1, him1]
        have hle_im : (1 - t) * (-T) + t * w.im ≤ w.im := by nlinarith [abs_le.mp hwim]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub]
        nlinarith
      exact (hwdist x hx).trans (le_of_sq_le_sq hsq (norm_nonneg _))
  · have hwT : M (⟨w.re, T⟩ : ℂ) ≤ 2 * α := hstep
      (hhoriz (by simp [hT_pos.le]) hwre (abs_of_pos hT_pos)) htop_bound
    refine hstep (fun t ⟨ht0, ht1⟩ ↦ ?_) (hwT.trans_lt h2α_lt)
    have hre : ((1 - (t : ℂ)) * (⟨w.re, T⟩ : ℂ) + (t : ℂ) * w).re = w.re := by simp; ring
    have him : ((1 - (t : ℂ)) * (⟨w.re, T⟩ : ℂ) + (t : ℂ) * w).im = (1 - t) * T := by
      simp [hzero]
    refine ⟨by rw [hre]; exact hwre, ?_, ?_⟩
    · rw [him, abs_le]; constructor <;> nlinarith
    · intro x hx
      have hdx : r ≤ |x - w.re| := by
        have h1 := hwdist x hx
        have heq : (x : ℂ) - w = ((x - w.re : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [hzero]
        rwa [heq, Complex.norm_real, Real.norm_eq_abs] at h1
      calc r ≤ |x - w.re| := hdx
        _ = |((x : ℂ) - ((1 - (t : ℂ)) * (⟨w.re, T⟩ : ℂ) + (t : ℂ) * w)).re| := by
            simp [hre]
        _ ≤ ‖(x : ℂ) - ((1 - (t : ℂ)) * (⟨w.re, T⟩ : ℂ) + (t : ℂ) * w)‖ :=
            Complex.abs_re_le_norm _
  · -- Positive imaginary part: `(0, T) → (w.re, T) → w`.
    have hwT : M (⟨w.re, T⟩ : ℂ) ≤ 2 * α := hstep
      (hhoriz (by simp [hT_pos.le]) hwre (abs_of_pos hT_pos)) htop_bound
    refine hstep (fun t ⟨ht0, ht1⟩ ↦ ?_) (hwT.trans_lt h2α_lt)
    have hre : ((1 - (t : ℂ)) * (⟨w.re, T⟩ : ℂ) + (t : ℂ) * w).re = w.re := by simp; ring
    have him : ((1 - (t : ℂ)) * (⟨w.re, T⟩ : ℂ) + (t : ℂ) * w).im =
        (1 - t) * T + t * w.im := by simp
    refine ⟨by rw [hre]; exact hwre, ?_, ?_⟩
    · rw [him, abs_le]; constructor <;> nlinarith [abs_le.mp hwim]
    · intro x hx
      have hsq : ‖(x : ℂ) - w‖ ^ 2 ≤
          ‖(x : ℂ) - ((1 - (t : ℂ)) * (⟨w.re, T⟩ : ℂ) + (t : ℂ) * w)‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply, Complex.normSq_apply]
        have hre1 : ((x : ℂ) - ((1 - (t : ℂ)) * (⟨w.re, T⟩ : ℂ) + (t : ℂ) * w)).re =
            x - w.re := by simp [hre]
        have him1 : ((x : ℂ) - ((1 - (t : ℂ)) * (⟨w.re, T⟩ : ℂ) + (t : ℂ) * w)).im =
            -((1 - t) * T + t * w.im) := by simp [him]
        rw [hre1, him1]
        have hge_im : w.im ≤ (1 - t) * T + t * w.im := by nlinarith [abs_le.mp hwim]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub]
        nlinarith
      exact (hwdist x hx).trans (le_of_sq_le_sq hsq (norm_nonneg _))

/-- Continuity in `z` of the cutoff expected resolvent entry `z ↦ E[χ(g) R_{uv}(g, z)]` on
`exteriorBox R₃ r T`. -/
theorem continuousOn_integral_specCutoff_resolvent_apply {N : ℕ}
    (a : Fin N → Fin N → ℝ) {k : ℕ} (hk : 0 < k) {R₂ R₃ r T : ℝ}
    (hR₂ : 0 < R₂) (hR₂₃ : R₂ < R₃) (hr : 0 < r) (u v : Fin N) :
    ContinuousOn (fun z : ℂ ↦ ∫ g, (specCutoff a k (R₂ ^ (2 * k)) g : ℂ) *
      (gaussianProfileMatrix a g - z • 1)⁻¹ u v ∂gaussianMatrixMeasure N)
      (exteriorBox R₃ r T) := by
  set χ := specCutoff a k (R₂ ^ (2 * k))
  set L := R₂ ^ (2 * k)
  have hL : 0 < L := pow_pos hR₂ (2 * k)
  have hT_cont : Continuous (fun g ↦ ((gaussianProfileMatrix a g ^ (2 * k)).trace).re) :=
    (contDiff_re_trace_pow a (2 * k)).continuous
  intro z hz
  refine continuousWithinAt_of_dominated (F := fun (w : ℂ) (g : Fin N × Fin N → ℝ) ↦
    (χ g : ℂ) * (gaussianProfileMatrix a g - w • 1)⁻¹ u v) (bound := fun _ ↦ r⁻¹)
    ?_ ?_ (integrable_const _) ?_
  · refine Filter.eventually_of_mem self_mem_nhdsWithin fun w hw ↦ ?_
    have hcw : Continuous (fun g ↦ (χ g : ℂ) * (gaussianProfileMatrix a g - w • 1)⁻¹ u v) := by
      rw [continuous_iff_continuousAt]
      intro g
      by_cases hgt : L < ((gaussianProfileMatrix a g ^ (2 * k)).trace).re
      · have hopen : IsOpen {h | L < ((gaussianProfileMatrix a h ^ (2 * k)).trace).re} :=
          isOpen_lt continuous_const hT_cont
        exact (continuousAt_const (y := (0 : ℂ))).congr
          (Filter.eventually_of_mem (hopen.mem_nhds hgt) fun h hh ↦ by
            have hz0 : χ h = 0 := specCutoff_eq_zero_of_le a k hL hh.le
            simp [hz0])
      · have hAlt : ‖gaussianProfileMatrix a g‖ < R₃ :=
          (le_of_pow_le_pow_left₀ (by omega) hR₂.le
            ((opNorm_pow_two_mul_le_re_trace (isHermitian_gaussianProfileMatrix a g) hk).trans
              (not_lt.mp hgt))).trans_lt hR₂₃
        have hu := isUnit_sub_smul_one_of_forall_Icc (isHermitian_gaussianProfileMatrix a g) hr
          hAlt.le hw.2.2
        have hRcd : ContinuousAt (fun h ↦ (gaussianProfileMatrix a h - w • 1)⁻¹) g := by
          have h1 := contDiffAt_resolvent_gaussianProfileMatrix a 0 w (by simpa using hu)
          simpa only [add_zero] using h1.continuousAt
        exact ((Complex.ofRealCLM.continuous.comp
          (contDiff_specCutoff a k L).continuous).continuousAt).mul
          ((Matrix.entryLinearMap ℝ ℂ u v).toContinuousLinearMap.continuous.continuousAt.comp hRcd)
    exact hcw.aestronglyMeasurable
  · refine Filter.eventually_of_mem self_mem_nhdsWithin fun w hw ↦ Eventually.of_forall fun g ↦ ?_
    by_cases hgt : L ≤ ((gaussianProfileMatrix a g ^ (2 * k)).trace).re
    · have hz0 : χ g = 0 := specCutoff_eq_zero_of_le a k hL hgt
      rw [hz0]; simp only [Complex.ofReal_zero, zero_mul, norm_zero]; exact inv_nonneg.mpr hr.le
    · have hAlt : ‖gaussianProfileMatrix a g‖ < R₃ :=
        (le_of_pow_le_pow_left₀ (by omega) hR₂.le
          ((opNorm_pow_two_mul_le_re_trace (isHermitian_gaussianProfileMatrix a g) hk).trans
            (le_of_not_ge hgt))).trans_lt hR₂₃
      have hRb : ‖(gaussianProfileMatrix a g - w • 1)⁻¹‖ ≤ r⁻¹ :=
        l2_opNorm_inv_sub_smul_one_le_of_forall_Icc (isHermitian_gaussianProfileMatrix a g) hr
          hAlt.le hw.2.2
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (specCutoff_nonneg _ _ _ _)]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hr.le) (specCutoff_le_one _ _ _ _) |>.trans'
        (mul_le_mul_of_nonneg_left ((Matrix.norm_apply_le_l2_opNorm _ u v).trans hRb)
          (specCutoff_nonneg _ _ _ _))
  · refine Eventually.of_forall fun g ↦ ?_
    by_cases hgt : L ≤ ((gaussianProfileMatrix a g ^ (2 * k)).trace).re
    · have hz0 : χ g = 0 := specCutoff_eq_zero_of_le a k hL hgt
      simp only [hz0, Complex.ofReal_zero, zero_mul]
      exact continuousWithinAt_const
    · have hAlt : ‖gaussianProfileMatrix a g‖ < R₃ :=
        (le_of_pow_le_pow_left₀ (by omega) hR₂.le
          ((opNorm_pow_two_mul_le_re_trace (isHermitian_gaussianProfileMatrix a g) hk).trans
            (le_of_not_ge hgt))).trans_lt hR₂₃
      have hu := isUnit_sub_smul_one_of_forall_Icc (isHermitian_gaussianProfileMatrix a g) hr
        hAlt.le hz.2.2
      have hsub_cont : ContinuousAt (fun w : ℂ ↦ gaussianProfileMatrix a g - w • 1) z :=
        (continuous_const.sub (continuous_id'.smul continuous_const)).continuousAt
      have hinv_cont : ContinuousAt (fun w : ℂ ↦ (gaussianProfileMatrix a g - w • 1)⁻¹) z := by
        obtain ⟨u, hux⟩ := hu
        have h1 : ContinuousAt (Ring.inverse : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
            (gaussianProfileMatrix a g - z • 1) := by
          rw [← hux]; exact (hasFDerivAt_ringInverse (𝕜 := ℂ) u).continuousAt
        have hcomp := ContinuousAt.comp
          (g := (Ring.inverse : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ))
          (f := fun w : ℂ ↦ gaussianProfileMatrix a g - w • 1) h1 hsub_cont
        simpa only [Function.comp_def, Matrix.nonsing_inv_eq_ringInverse] using hcomp
      exact continuousWithinAt_const.mul
        (((Matrix.entryLinearMap ℝ ℂ u v).toContinuousLinearMap.continuous.continuousAt.comp
          hinv_cont).continuousWithinAt)

/-- Elementary Cauchy-Schwarz bound on a probability space: `‖E[(X - E[X])(Y - E[Y])]‖ ≤
√(Var X) * √(Var Y)` via `0 ≤ ∫ (a ‖X - E[X]‖ - b ‖Y - E[Y]‖)^2`. -/
private lemma norm_covariance_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y : Ω → ℂ} {VX VY : ℝ}
    (hX2 : Integrable (fun g ↦ ‖X g - ∫ h, X h ∂μ‖ ^ 2) μ)
    (hY2 : Integrable (fun g ↦ ‖Y g - ∫ h, Y h ∂μ‖ ^ 2) μ)
    (hXY : Integrable (fun g ↦ (X g - ∫ h, X h ∂μ) * (Y g - ∫ h, Y h ∂μ)) μ)
    (hVX0 : 0 ≤ VX) (hVY0 : 0 ≤ VY)
    (hVX : ∫ g, ‖X g - ∫ h, X h ∂μ‖ ^ 2 ∂μ ≤ VX)
    (hVY : ∫ g, ‖Y g - ∫ h, Y h ∂μ‖ ^ 2 ∂μ ≤ VY) :
    ‖∫ g, (X g - ∫ h, X h ∂μ) * (Y g - ∫ h, Y h ∂μ) ∂μ‖ ≤ Real.sqrt VX * Real.sqrt VY := by
  have h1 : ‖∫ g, (X g - ∫ h, X h ∂μ) * (Y g - ∫ h, Y h ∂μ) ∂μ‖ ≤
      ∫ g, ‖X g - ∫ h, X h ∂μ‖ * ‖Y g - ∫ h, Y h ∂μ‖ ∂μ := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    congr 1; ext g; exact norm_mul _ _
  have hint_prod : Integrable (fun g ↦ ‖X g - ∫ h, X h ∂μ‖ * ‖Y g - ∫ h, Y h ∂μ‖) μ := by
    simpa only [norm_mul] using hXY.norm
  have hcs (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      ∫ g, ‖X g - ∫ h, X h ∂μ‖ * ‖Y g - ∫ h, Y h ∂μ‖ ∂μ ≤
        (a / (2 * b)) * VX + (b / (2 * a)) * VY := by
    have hpt : ∀ g, ‖X g - ∫ h, X h ∂μ‖ * ‖Y g - ∫ h, Y h ∂μ‖ ≤
        (a / (2 * b)) * ‖X g - ∫ h, X h ∂μ‖ ^ 2 + (b / (2 * a)) * ‖Y g - ∫ h, Y h ∂μ‖ ^ 2 := by
      intro g
      have hsq : 0 ≤ (a * ‖X g - ∫ h, X h ∂μ‖ - b * ‖Y g - ∫ h, Y h ∂μ‖) ^ 2 := sq_nonneg _
      have h2 : 2 * (a * b) * (‖X g - ∫ h, X h ∂μ‖ * ‖Y g - ∫ h, Y h ∂μ‖) ≤
          a ^ 2 * ‖X g - ∫ h, X h ∂μ‖ ^ 2 + b ^ 2 * ‖Y g - ∫ h, Y h ∂μ‖ ^ 2 := by nlinarith
      have hab : 0 < 2 * (a * b) := by positivity
      have hdiv := div_le_div_of_nonneg_right h2 hab.le
      have hsimp1 : 2 * (a * b) * (‖X g - ∫ h, X h ∂μ‖ * ‖Y g - ∫ h, Y h ∂μ‖) / (2 * (a * b)) =
          ‖X g - ∫ h, X h ∂μ‖ * ‖Y g - ∫ h, Y h ∂μ‖ := by field_simp [ha.ne', hb.ne']
      have hsimp2 : (a ^ 2 * ‖X g - ∫ h, X h ∂μ‖ ^ 2 + b ^ 2 * ‖Y g - ∫ h, Y h ∂μ‖ ^ 2) /
          (2 * (a * b)) = (a / (2 * b)) * ‖X g - ∫ h, X h ∂μ‖ ^ 2 +
            (b / (2 * a)) * ‖Y g - ∫ h, Y h ∂μ‖ ^ 2 := by field_simp [ha.ne', hb.ne']
      linarith
    calc ∫ g, ‖X g - ∫ h, X h ∂μ‖ * ‖Y g - ∫ h, Y h ∂μ‖ ∂μ
        ≤ ∫ g, ((a / (2 * b)) * ‖X g - ∫ h, X h ∂μ‖ ^ 2 +
            (b / (2 * a)) * ‖Y g - ∫ h, Y h ∂μ‖ ^ 2) ∂μ :=
          integral_mono hint_prod ((hX2.const_mul _).add (hY2.const_mul _)) hpt
      _ = (a / (2 * b)) * (∫ g, ‖X g - ∫ h, X h ∂μ‖ ^ 2 ∂μ) +
            (b / (2 * a)) * (∫ g, ‖Y g - ∫ h, Y h ∂μ‖ ^ 2 ∂μ) := by
          rw [integral_add (hX2.const_mul _) (hY2.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ (a / (2 * b)) * VX + (b / (2 * a)) * VY := by gcongr
  refine h1.trans ?_
  by_cases hV : VX = 0 ∨ VY = 0
  · rcases hV with rfl | rfl
    · rw [Real.sqrt_zero, zero_mul]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      have h := hcs (VY + 1) ε (by linarith) hε
      have hbound : (VY + 1) / (2 * ε) * 0 + ε / (2 * (VY + 1)) * VY ≤ ε := by
        rw [mul_zero, zero_add]
        have : VY / (2 * (VY + 1)) ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        calc ε / (2 * (VY + 1)) * VY = ε * (VY / (2 * (VY + 1))) := by ring
          _ ≤ ε * 1 := by gcongr
          _ = ε := mul_one _
      exact h.trans hbound
    · rw [Real.sqrt_zero, mul_zero]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      have h := hcs ε (VX + 1) hε (by linarith)
      have hbound : ε / (2 * (VX + 1)) * VX + (VX + 1) / (2 * ε) * 0 ≤ ε := by
        rw [mul_zero, add_zero]
        have : VX / (2 * (VX + 1)) ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        calc ε / (2 * (VX + 1)) * VX = ε * (VX / (2 * (VX + 1))) := by ring
          _ ≤ ε * 1 := by gcongr
          _ = ε := mul_one _
      exact h.trans hbound
  · push Not at hV
    have hVX_pos : 0 < VX := lt_of_le_of_ne hVX0 hV.1.symm
    have hVY_pos : 0 < VY := lt_of_le_of_ne hVY0 hV.2.symm
    have h := hcs (Real.sqrt VY) (Real.sqrt VX) (Real.sqrt_pos.mpr hVY_pos)
      (Real.sqrt_pos.mpr hVX_pos)
    refine h.trans_eq ?_
    have h1x : Real.sqrt VX ≠ 0 := (Real.sqrt_pos.mpr hVX_pos).ne'
    have h1y : Real.sqrt VY ≠ 0 := (Real.sqrt_pos.mpr hVY_pos).ne'
    field_simp [h1x, h1y]
    rw [Real.sq_sqrt hVX0, Real.sq_sqrt hVY0]
    ring

/-- Cutoff decoupling error between `E[χ R_{jj} R_{ii}]` and `E[χ R_{jj}] * E[χ R_{ii}]`. -/
private lemma norm_integral_specCutoff_mul_diag_sub_mul_le {N : ℕ} (hN : 0 < N)
    {a : Fin N → Fin N → ℝ} {c₂ : ℝ} (hsym : ∀ u v, a u v = a v u)
    (hnn : ∀ u v, 0 ≤ a u v) (hmax : ∀ i j, a i j ≤ c₂ / (N : ℝ)) (hc₂ : 0 ≤ c₂)
    {k : ℕ} (hk : 0 < k) {R₀ R₂ R₃ r : ℝ} (hR₂_pos : 0 < R₂) (hR₂₃ : R₂ < R₃) (hr : 0 < r)
    (hNR₀ : (N : ℝ) * R₀ ^ (2 * k) ≤ R₂ ^ (2 * k) / 2)
    {w : ℂ} (hw : ∀ x ∈ Icc (-R₃) R₃, r ≤ ‖(x : ℂ) - w‖) (i j : Fin N) :
    let χ := specCutoff a k (R₂ ^ (2 * k))
    let p_tail := (gaussianMatrixMeasure N {g | R₀ < ‖gaussianProfileMatrix a g‖}).toReal
    ‖(∫ g, (χ g : ℂ) * ((gaussianProfileMatrix a g - w • 1)⁻¹ j j *
        (gaussianProfileMatrix a g - w • 1)⁻¹ i i) ∂gaussianMatrixMeasure N) -
      (∫ g, (χ g : ℂ) * (gaussianProfileMatrix a g - w • 1)⁻¹ j j ∂gaussianMatrixMeasure N) *
      (∫ g, (χ g : ℂ) * (gaussianProfileMatrix a g - w • 1)⁻¹ i i ∂gaussianMatrixMeasure N)‖ ≤
      (4 * c₂ / ((N : ℝ) * r ^ 4) + (144 * (k : ℝ) ^ 2 * c₂ * r⁻¹ ^ 2 / R₂ ^ 2) * p_tail) +
        r⁻¹ ^ 2 * p_tail := by
  intro χ p_tail
  set L : ℝ := R₂ ^ (2 * k)
  have hL : 0 < L := pow_pos hR₂_pos (2 * k)
  set V : ℝ := 4 * c₂ / ((N : ℝ) * r ^ 4) + (144 * (k : ℝ) ^ 2 * c₂ * r⁻¹ ^ 2 / R₂ ^ 2) * p_tail
  have hV_nn : 0 ≤ V := by
    have : 0 ≤ p_tail := ENNReal.toReal_nonneg
    dsimp only [V]; positivity
  have hA_cont : Continuous (gaussianProfileMatrix a) :=
    (contDiff_gaussianProfileMatrix a).continuous
  have hmeas_E : MeasurableSet {g | R₀ < ‖gaussianProfileMatrix a g‖} :=
    (isOpen_lt continuous_const hA_cont.norm).measurableSet
  let X : (Fin N × Fin N → ℝ) → ℂ := fun g ↦
    (χ g : ℂ) * (gaussianProfileMatrix a g - w • 1)⁻¹ j j
  let Y : (Fin N × Fin N → ℝ) → ℂ := fun g ↦
    (χ g : ℂ) * (gaussianProfileMatrix a g - w • 1)⁻¹ i i
  let Z : (Fin N × Fin N → ℝ) → ℂ := fun g ↦
    (χ g : ℂ) * ((gaussianProfileMatrix a g - w • 1)⁻¹ j j *
      (gaussianProfileMatrix a g - w • 1)⁻¹ i i)
  have hXp := variance_specCutoff_resolvent_apply_le hN hsym hnn hmax hc₂ hk hR₂_pos hR₂₃ hr
    hNR₀ hw j j
  have hYp := variance_specCutoff_resolvent_apply_le hN hsym hnn hmax hc₂ hk hR₂_pos hR₂₃ hr
    hNR₀ hw i i
  have hXi : Integrable X (gaussianMatrixMeasure N) :=
    Integrable.of_bound hXp.1.continuous.aestronglyMeasurable r⁻¹ (Eventually.of_forall hXp.2.1)
  have hYi : Integrable Y (gaussianMatrixMeasure N) :=
    Integrable.of_bound hYp.1.continuous.aestronglyMeasurable r⁻¹ (Eventually.of_forall hYp.2.1)
  have hX2 : Integrable (fun g ↦ ‖X g - ∫ h, X h ∂gaussianMatrixMeasure N‖ ^ 2)
      (gaussianMatrixMeasure N) :=
    Integrable.of_bound ((hXp.1.continuous.sub continuous_const).norm.pow 2).aestronglyMeasurable
      ((2 * r⁻¹) ^ 2) (Eventually.of_forall fun g ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hmi_b : ‖∫ h, X h ∂gaussianMatrixMeasure N‖ ≤ r⁻¹ :=
          (norm_integral_le_integral_norm X).trans
            ((integral_mono hXi.norm (integrable_const _) hXp.2.1).trans_eq
              (by rw [integral_const, probReal_univ, one_smul]))
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (by linarith [hXp.2.1 g])) 2)
  have hY2 : Integrable (fun g ↦ ‖Y g - ∫ h, Y h ∂gaussianMatrixMeasure N‖ ^ 2)
      (gaussianMatrixMeasure N) :=
    Integrable.of_bound ((hYp.1.continuous.sub continuous_const).norm.pow 2).aestronglyMeasurable
      ((2 * r⁻¹) ^ 2) (Eventually.of_forall fun g ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hmi_b : ‖∫ h, Y h ∂gaussianMatrixMeasure N‖ ≤ r⁻¹ :=
          (norm_integral_le_integral_norm Y).trans
            ((integral_mono hYi.norm (integrable_const _) hYp.2.1).trans_eq
              (by rw [integral_const, probReal_univ, one_smul]))
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (by linarith [hYp.2.1 g])) 2)
  have hXYi : Integrable (fun g ↦ X g * Y g) (gaussianMatrixMeasure N) :=
    Integrable.of_bound (hXp.1.continuous.mul hYp.1.continuous).aestronglyMeasurable (r⁻¹ ^ 2)
      (Eventually.of_forall fun g ↦ by
        rw [norm_mul, sq]
        exact mul_le_mul (hXp.2.1 g) (hYp.2.1 g) (norm_nonneg _) (inv_nonneg.mpr hr.le))
  set mX : ℂ := ∫ h, X h ∂gaussianMatrixMeasure N
  set mY : ℂ := ∫ h, Y h ∂gaussianMatrixMeasure N
  have hrew : (fun g ↦ (X g - mX) * (Y g - mY)) =
      fun g ↦ (X g * Y g - X g * mY) - (mX * Y g - mX * mY) := by ext g; ring
  have h1i : Integrable (fun g ↦ X g * Y g - X g * mY) (gaussianMatrixMeasure N) :=
    hXYi.sub (hXi.mul_const mY)
  have h2i : Integrable (fun g ↦ mX * Y g - mX * mY) (gaussianMatrixMeasure N) :=
    (hYi.const_mul mX).sub (integrable_const (mX * mY))
  have hcov_int : Integrable (fun g ↦ (X g - mX) * (Y g - mY)) (gaussianMatrixMeasure N) := by
    rw [hrew]; exact h1i.sub h2i
  have hcov_eq : ∫ g, (X g - mX) * (Y g - mY) ∂gaussianMatrixMeasure N =
      (∫ g, X g * Y g ∂gaussianMatrixMeasure N) - mX * mY := by
    rw [hrew, integral_sub h1i h2i, integral_sub hXYi (hXi.mul_const mY),
      integral_sub (hYi.const_mul mX) (integrable_const (mX * mY)),
      integral_mul_const, integral_const_mul, integral_const, probReal_univ, one_smul]
    ring
  have hcov_bd : ‖(∫ g, X g * Y g ∂gaussianMatrixMeasure N) - mX * mY‖ ≤ V := by
    rw [← hcov_eq]
    exact (norm_covariance_le_sqrt_mul_sqrt hX2 hY2 hcov_int hV_nn hV_nn
      hXp.2.2 hYp.2.2).trans_eq (Real.mul_self_sqrt hV_nn)
  have hZi : Integrable Z (gaussianMatrixMeasure N) := by
    have hT_cont : Continuous (fun g ↦ ((gaussianProfileMatrix a g ^ (2 * k)).trace).re) :=
      (contDiff_re_trace_pow a (2 * k)).continuous
    have hcont : Continuous Z := by
      rw [continuous_iff_continuousAt]
      intro g
      by_cases hgt : L < ((gaussianProfileMatrix a g ^ (2 * k)).trace).re
      · have hopen : IsOpen {h | L < ((gaussianProfileMatrix a h ^ (2 * k)).trace).re} :=
          isOpen_lt continuous_const hT_cont
        exact (continuousAt_const (y := (0 : ℂ))).congr
          (Filter.eventually_of_mem (hopen.mem_nhds hgt) fun h hh ↦ by
            have hz0 : χ h = 0 := specCutoff_eq_zero_of_le a k hL hh.le
            simp [Z, hz0])
      · have hAlt : ‖gaussianProfileMatrix a g‖ < R₃ :=
          (le_of_pow_le_pow_left₀ (by omega) hR₂_pos.le
            ((opNorm_pow_two_mul_le_re_trace (isHermitian_gaussianProfileMatrix a g) hk).trans
              (not_lt.mp hgt))).trans_lt hR₂₃
        have hu := isUnit_sub_smul_one_of_forall_Icc (isHermitian_gaussianProfileMatrix a g) hr
          hAlt.le hw
        have hRcd : ContinuousAt (fun h ↦ (gaussianProfileMatrix a h - w • 1)⁻¹) g := by
          have h1 := contDiffAt_resolvent_gaussianProfileMatrix a 0 w (by simpa using hu)
          simpa only [add_zero] using h1.continuousAt
        exact ((Complex.ofRealCLM.continuous.comp
          (contDiff_specCutoff a k L).continuous).continuousAt).mul
          (((Matrix.entryLinearMap ℝ ℂ j j).toContinuousLinearMap.continuous.continuousAt.comp
            hRcd).mul
            ((Matrix.entryLinearMap ℝ ℂ i i).toContinuousLinearMap.continuous.continuousAt.comp
              hRcd))
    refine Integrable.of_bound hcont.aestronglyMeasurable (r⁻¹ ^ 2)
      (Eventually.of_forall fun g ↦ ?_)
    by_cases hgt : L ≤ ((gaussianProfileMatrix a g ^ (2 * k)).trace).re
    · have hz0 : χ g = 0 := specCutoff_eq_zero_of_le a k hL hgt
      dsimp only [Z]; rw [hz0]
      simp only [Complex.ofReal_zero, zero_mul, norm_zero]; positivity
    · have hAlt : ‖gaussianProfileMatrix a g‖ < R₃ :=
        (le_of_pow_le_pow_left₀ (by omega) hR₂_pos.le
          ((opNorm_pow_two_mul_le_re_trace (isHermitian_gaussianProfileMatrix a g) hk).trans
            (le_of_not_ge hgt))).trans_lt hR₂₃
      have hRb : ‖(gaussianProfileMatrix a g - w • 1)⁻¹‖ ≤ r⁻¹ :=
        l2_opNorm_inv_sub_smul_one_le_of_forall_Icc (isHermitian_gaussianProfileMatrix a g) hr
          hAlt.le hw
      dsimp only [Z]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (specCutoff_nonneg _ _ _ _), sq]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul ((Matrix.norm_apply_le_l2_opNorm _ j j).trans hRb)
          ((Matrix.norm_apply_le_l2_opNorm _ i i).trans hRb) (norm_nonneg _)
          (inv_nonneg.mpr hr.le)) (specCutoff_nonneg _ _ _ _)).trans
        (mul_le_of_le_one_left (by positivity) (specCutoff_le_one _ _ _ _))
  have hdiff_bd : ‖(∫ g, Z g ∂gaussianMatrixMeasure N) -
      (∫ g, X g * Y g ∂gaussianMatrixMeasure N)‖ ≤ r⁻¹ ^ 2 * p_tail := by
    rw [← integral_sub hZi hXYi]
    have hpt (g : Fin N × Fin N → ℝ) :
        ‖Z g - X g * Y g‖ ≤ r⁻¹ ^ 2 *
          Set.indicator {h | R₀ < ‖gaussianProfileMatrix a h‖} (fun _ ↦ (1 : ℝ)) g := by
      by_cases hg : R₀ < ‖gaussianProfileMatrix a g‖
      · simp only [Set.indicator, Set.mem_ofPred_eq, hg, ↓reduceIte, mul_one]
        by_cases hgt : L ≤ ((gaussianProfileMatrix a g ^ (2 * k)).trace).re
        · have hz0 : χ g = 0 := specCutoff_eq_zero_of_le a k hL hgt
          simp only [Z, X, Y, hz0, Complex.ofReal_zero, zero_mul, sub_zero, norm_zero]
          positivity
        · have hAlt : ‖gaussianProfileMatrix a g‖ < R₃ :=
            (le_of_pow_le_pow_left₀ (by omega) hR₂_pos.le
              ((opNorm_pow_two_mul_le_re_trace (isHermitian_gaussianProfileMatrix a g) hk).trans
                (le_of_not_ge hgt))).trans_lt hR₂₃
          have hRb : ‖(gaussianProfileMatrix a g - w • 1)⁻¹‖ ≤ r⁻¹ :=
            l2_opNorm_inv_sub_smul_one_le_of_forall_Icc (isHermitian_gaussianProfileMatrix a g)
              hr hAlt.le hw
          have hfac : Z g - X g * Y g = ((χ g * (1 - χ g) : ℝ) : ℂ) *
              ((gaussianProfileMatrix a g - w • 1)⁻¹ j j *
                (gaussianProfileMatrix a g - w • 1)⁻¹ i i) := by
            dsimp only [Z, X, Y]; push_cast; ring
          rw [hfac, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (specCutoff_nonneg _ _ _ _)
              (sub_nonneg.mpr (specCutoff_le_one _ _ _ _))), sq]
          have hprod1 : χ g * (1 - χ g) ≤ 1 := by
            nlinarith [specCutoff_nonneg a k L g, specCutoff_le_one a k L g]
          exact (mul_le_mul_of_nonneg_left
            (mul_le_mul ((Matrix.norm_apply_le_l2_opNorm _ j j).trans hRb)
              ((Matrix.norm_apply_le_l2_opNorm _ i i).trans hRb) (norm_nonneg _)
              (inv_nonneg.mpr hr.le)) (mul_nonneg (specCutoff_nonneg _ _ _ _)
              (sub_nonneg.mpr (specCutoff_le_one _ _ _ _)))).trans
            (mul_le_of_le_one_left (by positivity) hprod1)
      · simp only [Set.indicator, Set.mem_ofPred_eq, hg, ↓reduceIte, mul_zero]
        have hbd : (N : ℝ) * ‖gaussianProfileMatrix a g‖ ^ (2 * k) ≤ L / 2 :=
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (not_lt.mp hg) _)
            (Nat.cast_nonneg N)).trans hNR₀
        have h1 : χ g = 1 := specCutoff_eq_one hk hL hbd
        have h0 : Z g - X g * Y g = 0 := by dsimp only [Z, X, Y]; rw [h1]; push_cast; ring
        rw [h0, norm_zero]
    calc ‖∫ g, (Z g - X g * Y g) ∂gaussianMatrixMeasure N‖
        ≤ ∫ g, ‖Z g - X g * Y g‖ ∂gaussianMatrixMeasure N := norm_integral_le_integral_norm _
      _ ≤ ∫ g, r⁻¹ ^ 2 * Set.indicator {h | R₀ < ‖gaussianProfileMatrix a h‖}
            (fun _ ↦ (1 : ℝ)) g ∂gaussianMatrixMeasure N :=
          integral_mono (hZi.sub hXYi).norm
            (((integrable_const (1 : ℝ)).indicator hmeas_E).const_mul _) hpt
      _ = r⁻¹ ^ 2 * p_tail := by
          rw [integral_const_mul, integral_indicator hmeas_E, setIntegral_const, smul_eq_mul,
            mul_one, Measure.real_def]
  calc ‖(∫ g, Z g ∂gaussianMatrixMeasure N) - mX * mY‖
      = ‖((∫ g, Z g ∂gaussianMatrixMeasure N) - (∫ g, X g * Y g ∂gaussianMatrixMeasure N)) +
          ((∫ g, X g * Y g ∂gaussianMatrixMeasure N) - mX * mY)‖ := by ring_nf
    _ ≤ ‖(∫ g, Z g ∂gaussianMatrixMeasure N) - (∫ g, X g * Y g ∂gaussianMatrixMeasure N)‖ +
          ‖(∫ g, X g * Y g ∂gaussianMatrixMeasure N) - mX * mY‖ := norm_add_le _ _
    _ ≤ r⁻¹ ^ 2 * p_tail + V := add_le_add hdiff_bd hcov_bd
    _ = V + r⁻¹ ^ 2 * p_tail := add_comm _ _

/-- **Non-asymptotic individual-row mean approximation** on `exteriorBox R₃ r T`:
uniformly over `i : Fin N` and `z ∈ exteriorBox R₃ r T`, the cutoff expected diagonal resolvent
`E[χ R_{ii}(z)]` agrees with the semicircle Stieltjes transform `m_{sc,ρ}(z)` up to explicit
quantitative error `2 α`. -/
theorem norm_integral_specCutoff_resolvent_diag_sub_semicircle_le {N : ℕ} (hN : 0 < N)
    {a : Fin N → Fin N → ℝ} {ρ c₂ c₃ : ℝ} (hρ : 0 < ρ) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hsym : ∀ u v, a u v = a v u) (hnn : ∀ u v, 0 ≤ a u v)
    (hmax : ∀ i j, a i j ≤ c₂ / (N : ℝ))
    (hrow : ∀ i, |∑ j : Fin N, a i j - ρ| ≤ c₃ / (N : ℝ))
    {k : ℕ} (hk : 0 < k) {R₀ R₂ R₃ r T γ B_m α : ℝ}
    (hR₀ : 2 * Real.sqrt ρ < R₀) (hR₂ : R₀ < R₂) (hR₂₃ : R₂ < R₃) (hr : 0 < r)
    (hT : R₃ + r ≤ T) (hNR₀ : (N : ℝ) * R₀ ^ (2 * k) ≤ R₂ ^ (2 * k) / 2)
    (hγ : 0 < γ) (hBm : 0 < B_m)
    (hstab : ∀ w ∈ exteriorBox R₃ r T,
      γ ≤ 1 - ρ * ‖resolventTransform (semicircleReal 0 ⟨ρ, hρ.le⟩) w‖ ^ 2 ∧
      ‖resolventTransform (semicircleReal 0 ⟨ρ, hρ.le⟩) w‖ ≤ B_m)
    (hrow_small : 2 * (c₃ / (N : ℝ)) * B_m ^ 2 ≤ γ / 2)
    (hrow_le : c₃ / (N : ℝ) ≤ ρ)
    (hT_top : 2 * T⁻¹ < (2 * (4 * ρ * B_m / γ))⁻¹)
    (hα_ge : (2 * B_m / γ) *
      (((12 * (k : ℝ) * c₂ / (r * R₂)) *
          (gaussianMatrixMeasure N {g | R₀ < ‖gaussianProfileMatrix a g‖}).toReal +
        (gaussianMatrixMeasure N {g | R₀ < ‖gaussianProfileMatrix a g‖}).toReal +
        (2 * ρ) * ((4 * c₂ / ((N : ℝ) * r ^ 4) +
          (144 * (k : ℝ) ^ 2 * c₂ * r⁻¹ ^ 2 / R₂ ^ 2) *
            (gaussianMatrixMeasure N {g | R₀ < ‖gaussianProfileMatrix a g‖}).toReal) +
          r⁻¹ ^ 2 * (gaussianMatrixMeasure N {g | R₀ < ‖gaussianProfileMatrix a g‖}).toReal)) +
        (c₃ / (N : ℝ)) * B_m ^ 2) ≤ α)
    (hgap : 4 * α * (4 * ρ * B_m / γ) < 1) :
    ∀ z ∈ exteriorBox R₃ r T, ∀ i : Fin N,
      ‖(∫ g, (specCutoff a k (R₂ ^ (2 * k)) g : ℂ) *
          (gaussianProfileMatrix a g - z • 1)⁻¹ i i ∂gaussianMatrixMeasure N) -
        resolventTransform (semicircleReal 0 ⟨ρ, hρ.le⟩) z‖ ≤ 2 * α := by
  let v : ℝ≥0 := ⟨ρ, hρ.le⟩
  set χ := specCutoff a k (R₂ ^ (2 * k))
  set p_tail := (gaussianMatrixMeasure N {g | R₀ < ‖gaussianProfileMatrix a g‖}).toReal
  set V := 4 * c₂ / ((N : ℝ) * r ^ 4) + (144 * (k : ℝ) ^ 2 * c₂ * r⁻¹ ^ 2 / R₂ ^ 2) * p_tail
  set ε_row := (12 * (k : ℝ) * c₂ / (r * R₂)) * p_tail + p_tail +
    (2 * ρ) * (V + r⁻¹ ^ 2 * p_tail)
  set β := 4 * ρ * B_m / γ
  have hR₂_pos : 0 < R₂ := lt_trans (lt_trans (by positivity) hR₀) hR₂
  have hR₃_pos : 0 < R₃ := hR₂_pos.trans hR₂₃
  have hT_pos : 0 < T := by linarith
  have hp_nn : 0 ≤ p_tail := ENNReal.toReal_nonneg
  have hV_nn : 0 ≤ V := by dsimp only [V]; positivity
  have hε_nn : 0 ≤ ε_row := by dsimp only [ε_row]; positivity
  have hα_nn : 0 ≤ α := le_trans (by positivity) hα_ge
  have hβ_pos : 0 < β := by dsimp only [β]; positivity
  set L : ℝ := R₂ ^ (2 * k)
  have hL : 0 < L := pow_pos hR₂_pos (2 * k)
  have h2sq_lt : 2 * Real.sqrt ρ < R₃ := hR₀.trans (hR₂.trans hR₂₃)
  have hA_cont : Continuous (gaussianProfileMatrix a) :=
    (contDiff_gaussianProfileMatrix a).continuous
  have hmeas_E : MeasurableSet {g | R₀ < ‖gaussianProfileMatrix a g‖} :=
    (isOpen_lt continuous_const hA_cont.norm).measurableSet
  let mi : ℂ → Fin N → ℂ := fun w i ↦
    ∫ g, (χ g : ℂ) * (gaussianProfileMatrix a g - w • 1)⁻¹ i i ∂gaussianMatrixMeasure N
  let msc : ℂ → ℂ := fun w ↦ resolventTransform (semicircleReal 0 v) w
  have huniv_ne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)
  let M : ℂ → ℝ := fun w ↦ Finset.univ.sup' huniv_ne (fun i ↦ ‖mi w i - msc w‖)
  have hw_out (w : ℂ) (hw : w ∈ exteriorBox R₃ r T) :
      w ∉ ((↑) : ℝ → ℂ) '' Icc (-(2 * Real.sqrt (v : ℝ))) (2 * Real.sqrt (v : ℝ)) := by
    rintro ⟨x, hx, rfl⟩
    have hx' : -(2 * Real.sqrt ρ) ≤ x ∧ x ≤ 2 * Real.sqrt ρ := hx
    have hx3 : x ∈ Icc (-R₃) R₃ := ⟨by linarith, by linarith⟩
    have h1 := hw.2.2 x hx3
    rw [sub_self, norm_zero] at h1; linarith
  have hM_cont : ContinuousOn M (exteriorBox R₃ r T) := by
    have hmsc_cont : ContinuousOn msc (exteriorBox R₃ r T) := by
      have hopen : IsOpen (((↑) : ℝ → ℂ) ''
          Icc (-(2 * Real.sqrt (v : ℝ))) (2 * Real.sqrt (v : ℝ)))ᶜ :=
        (isCompact_Icc.image Complex.continuous_ofReal).isClosed.isOpen_compl
      exact ((hopen.analyticOn_iff_analyticOnNhd.mp
        (analyticOn_resolventTransform_semicircleReal v)).continuousOn).mono
        (fun w hw ↦ hw_out w hw)
    have hterm (i : Fin N) : ContinuousOn (fun w ↦ ‖mi w i - msc w‖) (exteriorBox R₃ r T) :=
      ((continuousOn_integral_specCutoff_resolvent_apply a hk hR₂_pos hR₂₃ hr i i).sub
        hmsc_cont).norm
    have hrec : ∀ (t : Finset (Fin N)) (ht : t.Nonempty),
        ContinuousOn (fun w ↦ t.sup' ht (fun j ↦ ‖mi w j - msc w‖)) (exteriorBox R₃ r T) := by
      intro t ht
      induction ht using Finset.Nonempty.cons_induction with
      | singleton u => simpa using hterm u
      | cons u s hus hs ihs =>
        have hsup : (fun w ↦ (Finset.cons u s hus).sup' (by simp)
            (fun j ↦ ‖mi w j - msc w‖)) =
            fun w ↦ ‖mi w u - msc w‖ ⊔ s.sup' hs (fun j ↦ ‖mi w j - msc w‖) := by
          ext w; exact Finset.sup'_cons (H := hs) (f := fun j ↦ ‖mi w j - msc w‖)
        rw [hsup]; exact (hterm u).sup ihs
    exact hrec Finset.univ huniv_ne
  have hM_top : M ((T : ℂ) * Complex.I) < (2 * β)⁻¹ := by
    have htop_mem : (T : ℂ) * Complex.I ∈ exteriorBox R₃ r T := by
      refine ⟨by simp [hT_pos.le], by simp [abs_of_pos hT_pos], fun x _ ↦ ?_⟩
      have h1 : ‖(x : ℂ) - (T : ℂ) * Complex.I‖ ≥ T := by
        calc T = |-T| := by rw [abs_neg, abs_of_pos hT_pos]
          _ = |((x : ℂ) - (T : ℂ) * Complex.I).im| := by simp
          _ ≤ ‖(x : ℂ) - (T : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
      linarith
    have hle : M ((T : ℂ) * Complex.I) ≤ 2 * T⁻¹ := by
      rw [Finset.sup'_le_iff]
      intro i _
      have hmi_le : ‖mi ((T : ℂ) * Complex.I) i‖ ≤ T⁻¹ := by
        dsimp only [mi]
        have hbd (g : Fin N × Fin N → ℝ) :
            ‖(χ g : ℂ) * (gaussianProfileMatrix a g - ((T : ℂ) * Complex.I) • 1)⁻¹ i i‖ ≤
              T⁻¹ := by
          have him : ((T : ℂ) * Complex.I).im ≠ 0 := by simp [hT_pos.ne']
          have hR : ‖(gaussianProfileMatrix a g - ((T : ℂ) * Complex.I) • 1)⁻¹‖ ≤ T⁻¹ := by
            have h1 := (isHermitian_gaussianProfileMatrix a g).l2_opNorm_inv_sub_smul_one_le him
            simpa [abs_of_pos hT_pos] using h1
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (specCutoff_nonneg _ _ _ _)]
          exact (mul_le_mul_of_nonneg_left ((Matrix.norm_apply_le_l2_opNorm _ i i).trans hR)
            (specCutoff_nonneg _ _ _ _)).trans
            (mul_le_of_le_one_left (inv_nonneg.mpr hT_pos.le) (specCutoff_le_one _ _ _ _))
        have hcd_top := (variance_specCutoff_resolvent_apply_le hN hsym hnn hmax hc₂ hk hR₂_pos
          hR₂₃ hr hNR₀ htop_mem.2.2 i i).1
        have hint : Integrable (fun g ↦ ‖(χ g : ℂ) *
            (gaussianProfileMatrix a g - ((T : ℂ) * Complex.I) • 1)⁻¹ i i‖)
            (gaussianMatrixMeasure N) :=
          Integrable.of_bound hcd_top.continuous.norm.aestronglyMeasurable T⁻¹
            (Eventually.of_forall fun g ↦ by
              rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbd g)
        calc ‖∫ g, (χ g : ℂ) * (gaussianProfileMatrix a g - ((T : ℂ) * Complex.I) • 1)⁻¹ i i
                ∂gaussianMatrixMeasure N‖
            ≤ ∫ g, ‖(χ g : ℂ) * (gaussianProfileMatrix a g - ((T : ℂ) * Complex.I) • 1)⁻¹ i i‖
                ∂gaussianMatrixMeasure N := norm_integral_le_integral_norm _
          _ ≤ ∫ _, T⁻¹ ∂gaussianMatrixMeasure N := integral_mono hint (integrable_const _) hbd
          _ = T⁻¹ := by rw [integral_const, probReal_univ, one_smul]
      have hmsc_le : ‖msc ((T : ℂ) * Complex.I)‖ ≤ T⁻¹ :=
        norm_resolventTransform_semicircleReal_le v hT_pos fun x _ ↦ by
          calc T = |-T| := by rw [abs_neg, abs_of_pos hT_pos]
            _ = |((x : ℂ) - (T : ℂ) * Complex.I).im| := by simp
            _ ≤ ‖(x : ℂ) - (T : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
      exact (norm_sub_le _ _).trans (by linarith)
    exact hle.trans_lt hT_top
  have hM_quad (w : ℂ) (hw : w ∈ exteriorBox R₃ r T) : M w ≤ α + β * M w ^ 2 := by
    have ⟨hγw, hBmw⟩ := hstab w hw
    have hq : (ρ : ℂ) * (msc w * msc w) + w * msc w + 1 = 0 :=
      resolventTransform_semicircleReal_zero_quadratic v (hw_out w hw)
    have hχ_int : Integrable (fun g ↦ (χ g : ℂ)) (gaussianMatrixMeasure N) :=
      Integrable.of_bound (Complex.ofRealCLM.continuous.comp
        (contDiff_specCutoff a k L).continuous).aestronglyMeasurable 1
        (Eventually.of_forall fun g ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (specCutoff_nonneg _ _ _ _)]
          exact specCutoff_le_one _ _ _ _)
    have h1_sub_χ : ‖(1 : ℂ) - ∫ g, (χ g : ℂ) ∂gaussianMatrixMeasure N‖ ≤ p_tail := by
      have hsub : (1 : ℂ) - ∫ g, (χ g : ℂ) ∂gaussianMatrixMeasure N =
          ∫ g, (1 - (χ g : ℂ)) ∂gaussianMatrixMeasure N := by
        rw [integral_sub (integrable_const _) hχ_int, integral_const, probReal_univ, one_smul]
      rw [hsub]
      have hpt (g : Fin N × Fin N → ℝ) :
          ‖(1 : ℂ) - (χ g : ℂ)‖ ≤ Set.indicator {h | R₀ < ‖gaussianProfileMatrix a h‖}
            (fun _ ↦ (1 : ℝ)) g := by
        by_cases hg : R₀ < ‖gaussianProfileMatrix a g‖
        · simp only [Set.indicator, Set.mem_ofPred_eq, hg, ↓reduceIte]
          rw [show (1 : ℂ) - (χ g : ℂ) = ((1 - χ g : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr (specCutoff_le_one _ _ _ _))]
          linarith [specCutoff_nonneg a k L g]
        · simp only [Set.indicator, Set.mem_ofPred_eq, hg, ↓reduceIte]
          have hbd : (N : ℝ) * ‖gaussianProfileMatrix a g‖ ^ (2 * k) ≤ L / 2 :=
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (not_lt.mp hg) _)
              (Nat.cast_nonneg N)).trans hNR₀
          have h1 : χ g = 1 := specCutoff_eq_one hk hL hbd
          simp [h1]
      calc ‖∫ g, (1 - (χ g : ℂ)) ∂gaussianMatrixMeasure N‖
          ≤ ∫ g, ‖(1 : ℂ) - (χ g : ℂ)‖ ∂gaussianMatrixMeasure N := norm_integral_le_integral_norm _
        _ ≤ ∫ g, Set.indicator {h | R₀ < ‖gaussianProfileMatrix a h‖} (fun _ ↦ (1 : ℝ)) g
              ∂gaussianMatrixMeasure N :=
            integral_mono ((integrable_const _).sub hχ_int).norm
              ((integrable_const (1 : ℝ)).indicator hmeas_E) hpt
        _ = p_tail := by
            rw [integral_indicator hmeas_E, setIntegral_const, smul_eq_mul, mul_one,
              Measure.real_def]
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_sup' huniv_ne (fun i : Fin N ↦ ‖mi w i - msc w‖)
    have hrow_sum_le : ∑ j : Fin N, a i₀ j ≤ 2 * ρ := by
      have h := (abs_le.mp (hrow i₀)).2; linarith
    have hstein := norm_individual_row_stein_ibp_le hN hsym hnn hmax hc₂ hk hR₂_pos hR₂₃ hr hNR₀
      hw.2.2 i₀
    let η : ℂ := w * mi w i₀ + 1 + (∑ j : Fin N, (a i₀ j : ℂ) * (mi w j * mi w i₀))
    have hη_le : ‖η‖ ≤ ε_row := by
      have hsplit : η =
          (w * mi w i₀ + (∫ g, (χ g : ℂ) ∂gaussianMatrixMeasure N) +
            ∑ j : Fin N, (a i₀ j : ℂ) *
              (∫ g, (χ g : ℂ) * ((gaussianProfileMatrix a g - w • 1)⁻¹ j j *
                (gaussianProfileMatrix a g - w • 1)⁻¹ i₀ i₀) ∂gaussianMatrixMeasure N)) +
          ((1 : ℂ) - ∫ g, (χ g : ℂ) ∂gaussianMatrixMeasure N) -
          ∑ j : Fin N, (a i₀ j : ℂ) *
            ((∫ g, (χ g : ℂ) * ((gaussianProfileMatrix a g - w • 1)⁻¹ j j *
              (gaussianProfileMatrix a g - w • 1)⁻¹ i₀ i₀) ∂gaussianMatrixMeasure N) -
              mi w j * mi w i₀) := by
        dsimp only [η]; simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
      rw [hsplit]
      have hsum_cov : ‖∑ j : Fin N, (a i₀ j : ℂ) *
            ((∫ g, (χ g : ℂ) * ((gaussianProfileMatrix a g - w • 1)⁻¹ j j *
              (gaussianProfileMatrix a g - w • 1)⁻¹ i₀ i₀) ∂gaussianMatrixMeasure N) -
              mi w j * mi w i₀)‖ ≤ (2 * ρ) * (V + r⁻¹ ^ 2 * p_tail) := by
        calc _ ≤ ∑ j : Fin N, ‖(a i₀ j : ℂ) *
                ((∫ g, (χ g : ℂ) * ((gaussianProfileMatrix a g - w • 1)⁻¹ j j *
                  (gaussianProfileMatrix a g - w • 1)⁻¹ i₀ i₀) ∂gaussianMatrixMeasure N) -
                  mi w j * mi w i₀)‖ := norm_sum_le _ _
          _ ≤ ∑ j : Fin N, a i₀ j * (V + r⁻¹ ^ 2 * p_tail) :=
              Finset.sum_le_sum fun j _ ↦ by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnn i₀ j)]
                exact mul_le_mul_of_nonneg_left
                  (norm_integral_specCutoff_mul_diag_sub_mul_le hN hsym hnn hmax hc₂ hk hR₂_pos
                    hR₂₃ hr hNR₀ hw.2.2 i₀ j) (hnn i₀ j)
          _ = (∑ j : Fin N, a i₀ j) * (V + r⁻¹ ^ 2 * p_tail) := (Finset.sum_mul _ _ _).symm
          _ ≤ (2 * ρ) * (V + r⁻¹ ^ 2 * p_tail) := by gcongr
      calc ‖_‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
        _ ≤ (‖_‖ + ‖_‖) + ‖_‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ ((12 * (k : ℝ) * c₂ / (r * R₂)) * p_tail + p_tail) +
              (2 * ρ) * (V + r⁻¹ ^ 2 * p_tail) :=
            add_le_add (add_le_add hstein h1_sub_χ) hsum_cov
        _ = ε_row := rfl
    let d : Fin N → ℂ := fun j ↦ mi w j - msc w
    have hd_le (j : Fin N) : ‖d j‖ ≤ M w :=
      Finset.le_sup' (fun u ↦ ‖mi w u - msc w‖) (Finset.mem_univ j)
    have hM_nn : 0 ≤ M w := by dsimp only [M]; rw [hi₀]; exact norm_nonneg _
    have halg : d i₀ - (msc w) ^ 2 * (∑ j : Fin N, (a i₀ j : ℂ) * d j) =
        -(msc w) * (η - ((∑ j : Fin N, (a i₀ j : ℂ)) - (ρ : ℂ)) * (msc w) ^ 2 -
          d i₀ * (∑ j : Fin N, (a i₀ j : ℂ) * d j) -
          ((∑ j : Fin N, (a i₀ j : ℂ)) - (ρ : ℂ)) * msc w * d i₀) := by
      have hsum_decomp : ∑ j : Fin N, (a i₀ j : ℂ) * (mi w j * mi w i₀) =
          (∑ j : Fin N, (a i₀ j : ℂ) * (d j + msc w)) * (d i₀ + msc w) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by dsimp only [d]; ring
      have hsum_lin : ∑ j : Fin N, (a i₀ j : ℂ) * (d j + msc w) =
          (∑ j : Fin N, (a i₀ j : ℂ) * d j) + (∑ j : Fin N, (a i₀ j : ℂ)) * msc w := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hmi0 : mi w i₀ = d i₀ + msc w := by dsimp only [d]; ring
      have h1 : η = (w + (ρ : ℂ) * msc w) * d i₀ + msc w * (∑ j : Fin N, (a i₀ j : ℂ) * d j) +
          ((∑ j : Fin N, (a i₀ j : ℂ)) - (ρ : ℂ)) * (msc w) ^ 2 +
          d i₀ * (∑ j : Fin N, (a i₀ j : ℂ) * d j) +
          ((∑ j : Fin N, (a i₀ j : ℂ)) - (ρ : ℂ)) * msc w * d i₀ := by
        dsimp only [η]
        rw [hsum_decomp, hsum_lin, hmi0]
        linear_combination hq
      have hwm : (w + (ρ : ℂ) * msc w) * msc w = -1 := by linear_combination hq
      rw [h1]
      linear_combination d i₀ * hwm
    have hrow_diff : ‖(∑ j : Fin N, (a i₀ j : ℂ)) - (ρ : ℂ)‖ ≤ c₃ / (N : ℝ) := by
      rw [show (∑ j : Fin N, (a i₀ j : ℂ)) - (ρ : ℂ) = (((∑ j : Fin N, a i₀ j) - ρ : ℝ) : ℂ) by
        push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]
      exact hrow i₀
    have hsum_d : ‖∑ j : Fin N, (a i₀ j : ℂ) * d j‖ ≤ (∑ j : Fin N, a i₀ j) * M w := by
      calc ‖∑ j : Fin N, (a i₀ j : ℂ) * d j‖
          ≤ ∑ j : Fin N, ‖(a i₀ j : ℂ) * d j‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin N, a i₀ j * M w := Finset.sum_le_sum fun j _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnn i₀ j)]
            exact mul_le_mul_of_nonneg_left (hd_le j) (hnn i₀ j)
        _ = (∑ j : Fin N, a i₀ j) * M w := (Finset.sum_mul _ _ _).symm
    have hlhs : (1 - (∑ j : Fin N, a i₀ j) * ‖msc w‖ ^ 2) * M w ≤
        ‖d i₀ - (msc w) ^ 2 * (∑ j : Fin N, (a i₀ j : ℂ) * d j)‖ := by
      have h1 : ‖d i₀‖ - ‖(msc w) ^ 2 * (∑ j : Fin N, (a i₀ j : ℂ) * d j)‖ ≤
          ‖d i₀ - (msc w) ^ 2 * (∑ j : Fin N, (a i₀ j : ℂ) * d j)‖ := norm_sub_norm_le _ _
      have h2 : ‖(msc w) ^ 2 * (∑ j : Fin N, (a i₀ j : ℂ) * d j)‖ ≤
          (∑ j : Fin N, a i₀ j) * ‖msc w‖ ^ 2 * M w := by
        rw [norm_mul, norm_pow]
        calc ‖msc w‖ ^ 2 * ‖∑ j : Fin N, (a i₀ j : ℂ) * d j‖
            ≤ ‖msc w‖ ^ 2 * ((∑ j : Fin N, a i₀ j) * M w) := by gcongr
          _ = (∑ j : Fin N, a i₀ j) * ‖msc w‖ ^ 2 * M w := by ring
      have h3 : ‖d i₀‖ = M w := hi₀.symm
      linarith only [h1, h2, h3]
    have hrhs : ‖d i₀ - (msc w) ^ 2 * (∑ j : Fin N, (a i₀ j : ℂ) * d j)‖ ≤
        B_m * (ε_row + (c₃ / (N : ℝ)) * B_m ^ 2 + (2 * ρ) * M w ^ 2 +
          (c₃ / (N : ℝ)) * B_m * M w) := by
      rw [halg, norm_mul, norm_neg]
      have ht1 : ‖((∑ j : Fin N, (a i₀ j : ℂ)) - (ρ : ℂ)) * (msc w) ^ 2‖ ≤
          (c₃ / (N : ℝ)) * B_m ^ 2 := by
        rw [norm_mul, norm_pow]
        exact mul_le_mul hrow_diff (pow_le_pow_left₀ (norm_nonneg _) hBmw 2) (sq_nonneg _)
          (by positivity)
      have ht2 : ‖d i₀ * (∑ j : Fin N, (a i₀ j : ℂ) * d j)‖ ≤ (2 * ρ) * M w ^ 2 := by
        rw [norm_mul, hi₀.symm]
        calc M w * ‖∑ j : Fin N, (a i₀ j : ℂ) * d j‖
            ≤ M w * ((∑ j : Fin N, a i₀ j) * M w) := by gcongr
          _ ≤ M w * ((2 * ρ) * M w) := by gcongr
          _ = (2 * ρ) * M w ^ 2 := by ring
      have ht3 : ‖((∑ j : Fin N, (a i₀ j : ℂ)) - (ρ : ℂ)) * msc w * d i₀‖ ≤
          (c₃ / (N : ℝ)) * B_m * M w := by
        rw [norm_mul, norm_mul, hi₀.symm]
        exact mul_le_mul (mul_le_mul hrow_diff hBmw (norm_nonneg _) (by positivity)) le_rfl
          hM_nn (by positivity)
      have hinner : ‖η - ((∑ j : Fin N, (a i₀ j : ℂ)) - (ρ : ℂ)) * (msc w) ^ 2 -
          d i₀ * (∑ j : Fin N, (a i₀ j : ℂ) * d j) -
          ((∑ j : Fin N, (a i₀ j : ℂ)) - (ρ : ℂ)) * msc w * d i₀‖ ≤
          ε_row + (c₃ / (N : ℝ)) * B_m ^ 2 + (2 * ρ) * M w ^ 2 +
            (c₃ / (N : ℝ)) * B_m * M w := by
        have s1 := norm_sub_le (η - ((∑ j : Fin N, (a i₀ j : ℂ)) - (ρ : ℂ)) * (msc w) ^ 2 -
          d i₀ * (∑ j : Fin N, (a i₀ j : ℂ) * d j))
          (((∑ j : Fin N, (a i₀ j : ℂ)) - (ρ : ℂ)) * msc w * d i₀)
        have s2 := norm_sub_le (η - ((∑ j : Fin N, (a i₀ j : ℂ)) - (ρ : ℂ)) * (msc w) ^ 2)
          (d i₀ * (∑ j : Fin N, (a i₀ j : ℂ) * d j))
        have s3 := norm_sub_le η (((∑ j : Fin N, (a i₀ j : ℂ)) - (ρ : ℂ)) * (msc w) ^ 2)
        linarith only [s1, s2, s3, hη_le, ht1, ht2, ht3]
      exact mul_le_mul hBmw hinner (norm_nonneg _) hBm.le
    have hcoeff : γ / 2 ≤ 1 - (∑ j : Fin N, a i₀ j) * ‖msc w‖ ^ 2 -
        B_m * ((c₃ / (N : ℝ)) * B_m) := by
      have h1 : (∑ j : Fin N, a i₀ j) ≤ ρ + c₃ / (N : ℝ) := by
        linarith only [(abs_le.mp (hrow i₀)).2]
      have h2 : (∑ j : Fin N, a i₀ j) * ‖msc w‖ ^ 2 ≤
          ρ * ‖msc w‖ ^ 2 + (c₃ / (N : ℝ)) * B_m ^ 2 := by
        have h3 : (∑ j : Fin N, a i₀ j) * ‖msc w‖ ^ 2 ≤ (ρ + c₃ / (N : ℝ)) * ‖msc w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        have h4 : (c₃ / (N : ℝ)) * ‖msc w‖ ^ 2 ≤ (c₃ / (N : ℝ)) * B_m ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hBmw 2) (by positivity)
        linarith only [h3, h4]
      have hBm_sq : B_m * ((c₃ / (N : ℝ)) * B_m) = (c₃ / (N : ℝ)) * B_m ^ 2 := by ring
      linarith only [hγw, h2, hBm_sq, hrow_small]
    have hmain : (γ / 2) * M w ≤
        B_m * (ε_row + (c₃ / (N : ℝ)) * B_m ^ 2) + (2 * ρ * B_m) * M w ^ 2 := by
      have h1 : (γ / 2) * M w ≤
          (1 - (∑ j : Fin N, a i₀ j) * ‖msc w‖ ^ 2 - B_m * ((c₃ / (N : ℝ)) * B_m)) * M w :=
        mul_le_mul_of_nonneg_right hcoeff hM_nn
      have h2 : (1 - (∑ j : Fin N, a i₀ j) * ‖msc w‖ ^ 2) * M w ≤
          B_m * (ε_row + (c₃ / (N : ℝ)) * B_m ^ 2 + (2 * ρ) * M w ^ 2 +
            (c₃ / (N : ℝ)) * B_m * M w) := hlhs.trans hrhs
      have h3 : B_m * (ε_row + (c₃ / (N : ℝ)) * B_m ^ 2 + (2 * ρ) * M w ^ 2 +
            (c₃ / (N : ℝ)) * B_m * M w) =
          B_m * (ε_row + (c₃ / (N : ℝ)) * B_m ^ 2) + (2 * ρ * B_m) * M w ^ 2 +
            B_m * ((c₃ / (N : ℝ)) * B_m) * M w := by ring
      have h4 : (1 - (∑ j : Fin N, a i₀ j) * ‖msc w‖ ^ 2 - B_m * ((c₃ / (N : ℝ)) * B_m)) * M w =
          (1 - (∑ j : Fin N, a i₀ j) * ‖msc w‖ ^ 2) * M w - B_m * ((c₃ / (N : ℝ)) * B_m) * M w := by
        ring
      linarith only [h1, h2, h3, h4]
    have hdiv := div_le_div_of_nonneg_right hmain (show (0 : ℝ) < γ / 2 by positivity).le
    calc M w = (γ / 2) * M w / (γ / 2) := by field_simp [hγ.ne']
      _ ≤ (B_m * (ε_row + (c₃ / (N : ℝ)) * B_m ^ 2) + (2 * ρ * B_m) * M w ^ 2) / (γ / 2) := hdiv
      _ = (2 * B_m / γ) * (ε_row + (c₃ / (N : ℝ)) * B_m ^ 2) + β * M w ^ 2 := by
          dsimp only [β]; field_simp [hγ.ne']; ring
      _ ≤ α + β * M w ^ 2 := add_le_add hα_ge le_rfl
  have hlock := branch_lock_exteriorBox hr hT hR₃_pos.le hα_nn hβ_pos hgap hM_cont hM_top hM_quad
  intro z hz i
  exact (Finset.le_sup' (fun j : Fin N ↦ ‖mi z j - msc z‖) (Finset.mem_univ i)).trans (hlock z hz)

/-- **Uniform exterior stability constants on an arbitrarily large box**: given `R₃ > 2√ρ`,
`r > 0`, and `T₀ ≥ R₃ + r`, there exist `γ > 0`, `B_m > 0`, and `T ≥ T₀` such that EVERY
`w ∈ exteriorBox R₃ r T` satisfies `γ ≤ 1 - ρ ‖m_{sc,ρ}(w)‖^2`, `‖m_{sc,ρ}(w)‖ ≤ B_m`, and
`2 * T⁻¹ < (2 * (4 * ρ * B_m / γ))⁻¹`. -/
theorem exists_exteriorBox_stability_params {ρ R₃ r T₀ : ℝ} (hρ : 0 < ρ)
    (hR₃ : 2 * Real.sqrt ρ < R₃) (hr : 0 < r) (hT₀ : R₃ + r ≤ T₀) :
    ∃ (γ B_m T : ℝ), 0 < γ ∧ 0 < B_m ∧ T₀ ≤ T ∧
      2 * T⁻¹ < (2 * (4 * ρ * B_m / γ))⁻¹ ∧
      ∀ w ∈ exteriorBox R₃ r T,
        γ ≤ 1 - ρ * ‖resolventTransform (semicircleReal 0 ⟨ρ, hρ.le⟩) w‖ ^ 2 ∧
        ‖resolventTransform (semicircleReal 0 ⟨ρ, hρ.le⟩) w‖ ≤ B_m := by
  let v : ℝ≥0 := ⟨ρ, hρ.le⟩
  have hv : 0 < v := hρ
  let T₁ : ℝ := max T₀ (max (2 * Real.sqrt ρ + 1) (2 * Real.sqrt ρ + Real.sqrt (2 * ρ)))
  have hT₁_ge : T₀ ≤ T₁ := le_max_left _ _
  have hT₁_1 : 2 * Real.sqrt ρ + 1 ≤ T₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hT₁_2 : 2 * Real.sqrt ρ + Real.sqrt (2 * ρ) ≤ T₁ :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hT₁_pos : 0 < T₁ := by linarith [Real.sqrt_nonneg ρ]
  have hS₁_ne : (exteriorBox R₃ r T₁).Nonempty := by
    refine ⟨(T₁ : ℂ) * Complex.I, by simp [hT₁_pos.le], by simp [abs_of_pos hT₁_pos], fun x _ ↦ ?_⟩
    have h1 : T₁ ≤ ‖(x : ℂ) - (T₁ : ℂ) * Complex.I‖ := by
      calc T₁ = |-T₁| := by rw [abs_neg, abs_of_pos hT₁_pos]
        _ = |((x : ℂ) - (T₁ : ℂ) * Complex.I).im| := by simp
        _ ≤ ‖(x : ℂ) - (T₁ : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
    have hR₃_pos : 0 < R₃ := lt_trans (by positivity) hR₃
    linarith
  have hw_out : ∀ w ∈ exteriorBox R₃ r T₁,
      w ∉ ((↑) : ℝ → ℂ) '' Icc (-(2 * Real.sqrt (v : ℝ))) (2 * Real.sqrt (v : ℝ)) := by
    rintro w hw ⟨x, hx, rfl⟩
    have hx' : -(2 * Real.sqrt ρ) ≤ x ∧ x ≤ 2 * Real.sqrt ρ := hx
    have h1 := hw.2.2 x ⟨by linarith, by linarith⟩
    rw [sub_self, norm_zero] at h1; linarith
  have hm_cont : ContinuousOn (resolventTransform (semicircleReal 0 v) : ℂ → ℂ)
      (exteriorBox R₃ r T₁) := by
    have hopen : IsOpen (((↑) : ℝ → ℂ) ''
        Icc (-(2 * Real.sqrt (v : ℝ))) (2 * Real.sqrt (v : ℝ)))ᶜ :=
      (isCompact_Icc.image Complex.continuous_ofReal).isClosed.isOpen_compl
    exact ((hopen.analyticOn_iff_analyticOnNhd.mp
      (analyticOn_resolventTransform_semicircleReal v)).continuousOn).mono hw_out
  have hγ_cont : ContinuousOn
      (fun w ↦ 1 - ρ * ‖resolventTransform (semicircleReal 0 v) w‖ ^ 2)
      (exteriorBox R₃ r T₁) :=
    continuousOn_const.sub (continuousOn_const.mul (hm_cont.norm.pow 2))
  obtain ⟨w₁, hw₁, hw₁_min⟩ := (isCompact_exteriorBox R₃ r T₁).exists_isMinOn hS₁_ne hγ_cont
  obtain ⟨w₂, hw₂, hw₂_max⟩ := (isCompact_exteriorBox R₃ r T₁).exists_isMaxOn hS₁_ne hm_cont.norm
  have hγ₁_pos : 0 < 1 - ρ * ‖resolventTransform (semicircleReal 0 v) w₁‖ ^ 2 :=
    sub_pos.mpr (mul_norm_sq_resolventTransform_semicircleReal_lt_one hv (hw_out w₁ hw₁))
  let γ : ℝ := min (1 / 2) (1 - ρ * ‖resolventTransform (semicircleReal 0 v) w₁‖ ^ 2)
  let B_m : ℝ := max 1 ‖resolventTransform (semicircleReal 0 v) w₂‖
  have hγ_pos : 0 < γ := lt_min (by norm_num) hγ₁_pos
  have hBm_pos : 0 < B_m := lt_of_lt_of_le one_pos (le_max_left _ _)
  let T : ℝ := max T₁ (16 * ρ * B_m / γ + 1)
  refine ⟨γ, B_m, T, hγ_pos, hBm_pos, hT₁_ge.trans (le_max_left _ _), ?_, ?_⟩
  · have hT_big : 16 * ρ * B_m / γ < T :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hT_pos : 0 < T := by positivity
    rw [← one_div (2 * (4 * ρ * B_m / γ)), lt_div_iff₀ (by positivity)]
    have h1 : 2 * T⁻¹ * (2 * (4 * ρ * B_m / γ)) = (16 * ρ * B_m / γ) / T := by ring
    rw [h1, div_lt_one hT_pos]
    exact hT_big
  · intro w hw
    by_cases hw1 : w ∈ exteriorBox R₃ r T₁
    · exact ⟨(min_le_right _ _).trans (hw₁_min hw1), (hw₂_max hw1).trans (le_max_right _ _)⟩
    · have hwnorm : T₁ < ‖w‖ := by
        have hnot : ¬(|w.re| ≤ T₁ ∧ |w.im| ≤ T₁) := fun ⟨h1, h2⟩ ↦ hw1 ⟨h1, h2, hw.2.2⟩
        rw [not_and_or, not_le, not_le] at hnot
        rcases hnot with h1 | h2
        · exact h1.trans_le (Complex.abs_re_le_norm w)
        · exact h2.trans_le (Complex.abs_im_le_norm w)
      have hdist (x : ℝ) (hx : x ∈ Icc (-(2 * Real.sqrt (v : ℝ))) (2 * Real.sqrt (v : ℝ))) :
          T₁ - 2 * Real.sqrt ρ ≤ ‖(x : ℂ) - w‖ := by
        have hx' : -(2 * Real.sqrt ρ) ≤ x ∧ x ≤ 2 * Real.sqrt ρ := hx
        have hxn : ‖(x : ℂ)‖ ≤ 2 * Real.sqrt ρ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact hx'
        have htri : ‖w‖ - ‖(x : ℂ)‖ ≤ ‖(x : ℂ) - w‖ := by
          rw [norm_sub_rev]; exact norm_sub_norm_le w (x : ℂ)
        linarith
      have hd_pos : 0 < T₁ - 2 * Real.sqrt ρ := by linarith
      have hm_le : ‖resolventTransform (semicircleReal 0 v) w‖ ≤ (T₁ - 2 * Real.sqrt ρ)⁻¹ :=
        norm_resolventTransform_semicircleReal_le v hd_pos hdist
      have hm_le1 : ‖resolventTransform (semicircleReal 0 v) w‖ ≤ 1 :=
        hm_le.trans (inv_le_one_of_one_le₀ (by linarith))
      have hρm2 : ρ * ‖resolventTransform (semicircleReal 0 v) w‖ ^ 2 ≤ 1 / 2 := by
        have h1 : Real.sqrt (2 * ρ) ≤ T₁ - 2 * Real.sqrt ρ := by linarith
        have h2 : 2 * ρ ≤ (T₁ - 2 * Real.sqrt ρ) ^ 2 := by
          have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
          rwa [Real.sq_sqrt (by positivity)] at this
        have h3 : ‖resolventTransform (semicircleReal 0 v) w‖ ^ 2 ≤
            ((T₁ - 2 * Real.sqrt ρ) ^ 2)⁻¹ := by
          rw [← inv_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hm_le 2
        calc ρ * ‖resolventTransform (semicircleReal 0 v) w‖ ^ 2
            ≤ ρ * ((T₁ - 2 * Real.sqrt ρ) ^ 2)⁻¹ := by gcongr
          _ ≤ ρ * (2 * ρ)⁻¹ := by gcongr
          _ = 1 / 2 := by field_simp [hρ.ne']
      exact ⟨(min_le_left _ _).trans (by linarith), hm_le1.trans (le_max_left _ _)⟩

/-- **Asymptotic `O(N⁻¹)` uniform individual-row mean approximation**: for any profile sequence
`a N` with `0 ≤ a N u v ≤ c₂ / N` and `|∑ j, a N i j - ρ| ≤ c₃ / N`, and any compact exterior
set `K` at distance `≥ r` from `[-R₃, R₃]` (where `2√ρ < R₀ < R₂ < R₃`), there exists a constant
`C_mean ≥ 0` such that eventually for all `N` (with `k_N = ⌈log(2N)/(2 log(R₂/R₀))⌉ + 1`),
every `z ∈ K` and every `i : Fin N` satisfy `‖E[χ_N R_{ii}(z)] - m_{sc,ρ}(z)‖ ≤ C_mean / N`. -/
theorem exists_const_eventually_norm_integral_specCutoff_resolvent_diag_sub_semicircle_le
    {ρ c₂ c₃ R₀ R₂ R₃ r : ℝ} (hρ : 0 < ρ) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hR₀ : 2 * Real.sqrt ρ < R₀) (hR₂ : R₀ < R₂) (hR₂₃ : R₂ < R₃) (hr : 0 < r)
    (a : (N : ℕ) → Fin N → Fin N → ℝ)
    (hsym : ∀ N u v, a N u v = a N v u) (hnn : ∀ N u v, 0 ≤ a N u v)
    (hmax : ∀ N i j, a N i j ≤ c₂ / (N : ℝ))
    (hrow : ∀ N i, |∑ j : Fin N, a N i j - ρ| ≤ c₃ / (N : ℝ))
    {K : Set ℂ} (hK_comp : IsCompact K) (hK_dist : ∀ z ∈ K, ∀ x ∈ Icc (-R₃) R₃, r ≤ ‖(x : ℂ) - z‖) :
    let kN : ℕ → ℕ := fun N ↦ Nat.ceil (Real.log (2 * (N : ℝ)) / (2 * Real.log (R₂ / R₀))) + 1
    ∃ C_mean : ℝ, 0 ≤ C_mean ∧ ∀ᶠ N : ℕ in atTop,
      (N : ℝ) * R₀ ^ (2 * kN N) ≤ R₂ ^ (2 * kN N) / 2 ∧
      (gaussianMatrixMeasure N {g | R₀ < ‖gaussianProfileMatrix (a N) g‖}).toReal ≤
        (N : ℝ)⁻¹ ^ 4 ∧
      ∀ z ∈ K, ∀ i : Fin N,
        ‖(∫ g, (specCutoff (a N) (kN N) (R₂ ^ (2 * kN N)) g : ℂ) *
            (gaussianProfileMatrix (a N) g - z • 1)⁻¹ i i ∂gaussianMatrixMeasure N) -
          resolventTransform (semicircleReal 0 ⟨ρ, hρ.le⟩) z‖ ≤ C_mean / (N : ℝ) := by
  intro kN
  have hR₀_pos : 0 < R₀ := lt_trans (by positivity) hR₀
  have hR₂_pos : 0 < R₂ := hR₀_pos.trans hR₂
  have hR₃_pos : 0 < R₃ := hR₂_pos.trans hR₂₃
  have hratio_gt : 1 < R₂ / R₀ := (one_lt_div hR₀_pos).mpr hR₂
  have hlog_pos : 0 < Real.log (R₂ / R₀) := Real.log_pos hratio_gt
  obtain ⟨M_K, hMK⟩ := hK_comp.isBounded.subset_closedBall (0 : ℂ)
  let T₀ : ℝ := max (R₃ + r) (max M_K 0)
  have hT₀ : R₃ + r ≤ T₀ := le_max_left _ _
  obtain ⟨γ, B_m, T, hγ, hBm, hT_ge, hT_top, hstab⟩ :=
    exists_exteriorBox_stability_params hρ (hR₀.trans (hR₂.trans hR₂₃)) hr hT₀
  have hK_sub : K ⊆ exteriorBox R₃ r T := by
    intro z hz
    have hzn : ‖z‖ ≤ M_K := by simpa [mem_closedBall_zero_iff] using hMK hz
    have hleT : M_K ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT_ge
    exact ⟨(Complex.abs_re_le_norm z).trans (hzn.trans hleT),
      (Complex.abs_im_le_norm z).trans (hzn.trans hleT), hK_dist z hz⟩
  have hδ₀ : 0 < R₀ - 2 * Real.sqrt ρ := sub_pos.mpr hR₀
  have hrow_ub : ∀ N i, ∑ j : Fin N, a N i j ≤ ρ + c₃ / (N : ℝ) := fun N i ↦ by
    linarith [(abs_le.mp (hrow N i)).2]
  have htail_ev := measure_opNorm_gt_le_inv_pow_gaussianProfileMatrix hρ hc₂ hδ₀ a hsym hnn
    hrow_ub hmax 4
  have htail_eq : ∀ N, {g | 2 * Real.sqrt ρ + (R₀ - 2 * Real.sqrt ρ) <
      ‖gaussianProfileMatrix (a N) g‖} = {g | R₀ < ‖gaussianProfileMatrix (a N) g‖} := by
    intro N; congr 1; ext g; ring_nf
  let C_k : ℝ := 1 / Real.log (R₂ / R₀) + 2
  have hCk_pos : 0 < C_k := by dsimp only [C_k]; positivity
  have hkN_le (N : ℕ) (hN : 1 ≤ N) : (kN N : ℝ) ≤ C_k * (N : ℝ) := by
    have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by linarith)
    have hlog_le : Real.log (2 * (N : ℝ)) ≤ 2 * (N : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hceil_le : (Nat.ceil (Real.log (2 * (N : ℝ)) / (2 * Real.log (R₂ / R₀))) : ℝ) ≤
        Real.log (2 * (N : ℝ)) / (2 * Real.log (R₂ / R₀)) + 1 :=
      (Nat.ceil_lt_add_one (div_nonneg hlog_nn (by positivity))).le
    have hdiv_le : Real.log (2 * (N : ℝ)) / (2 * Real.log (R₂ / R₀)) ≤
        (1 / Real.log (R₂ / R₀)) * (N : ℝ) := by
      calc Real.log (2 * (N : ℝ)) / (2 * Real.log (R₂ / R₀))
          ≤ (2 * (N : ℝ)) / (2 * Real.log (R₂ / R₀)) := by gcongr
        _ = (1 / Real.log (R₂ / R₀)) * (N : ℝ) := by field_simp [hlog_pos.ne']
    have hcast : (kN N : ℝ) =
        (Nat.ceil (Real.log (2 * (N : ℝ)) / (2 * Real.log (R₂ / R₀))) : ℝ) + 1 := by
      dsimp only [kN]; push_cast; rfl
    rw [hcast]; dsimp only [C_k]; nlinarith
  have hNR₀_all (N : ℕ) (hN : 1 ≤ N) :
      (N : ℝ) * R₀ ^ (2 * kN N) ≤ R₂ ^ (2 * kN N) / 2 := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    have hlog_ge : Real.log (2 * (N : ℝ)) ≤ (2 * (kN N : ℝ)) * Real.log (R₂ / R₀) := by
      have h1 : Real.log (2 * (N : ℝ)) / (2 * Real.log (R₂ / R₀)) ≤ (kN N : ℝ) := by
        have hle := Nat.le_ceil (Real.log (2 * (N : ℝ)) / (2 * Real.log (R₂ / R₀)))
        have hcast : (kN N : ℝ) =
            (Nat.ceil (Real.log (2 * (N : ℝ)) / (2 * Real.log (R₂ / R₀))) : ℝ) + 1 := by
          dsimp only [kN]; push_cast; rfl
        linarith
      have := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 * Real.log (R₂ / R₀) by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at this
      linarith
    have hexp := Real.exp_le_exp.mpr hlog_ge
    rw [Real.exp_log (by positivity), show (2 * (kN N : ℝ)) * Real.log (R₂ / R₀) =
        ((2 * kN N : ℕ) : ℝ) * Real.log (R₂ / R₀) by push_cast; ring,
      Real.exp_natCast_mul, Real.exp_log (by positivity), div_pow] at hexp
    have hmul := mul_le_mul_of_nonneg_right hexp (pow_nonneg hR₀_pos.le (2 * kN N))
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hR₀_pos.ne')] at hmul
    linarith
  let C_V : ℝ := 4 * c₂ / r ^ 4 + 144 * C_k ^ 2 * c₂ * r⁻¹ ^ 2 / R₂ ^ 2
  let C_ε : ℝ := 12 * C_k * c₂ / (r * R₂) + 1 + 2 * ρ * (C_V + r⁻¹ ^ 2)
  let C_α : ℝ := (2 * B_m / γ) * (C_ε + c₃ * B_m ^ 2)
  let C_mean : ℝ := 2 * C_α
  have hC_mean_nn : 0 ≤ C_mean := by dsimp only [C_mean, C_α, C_ε, C_V]; positivity
  refine ⟨C_mean, hC_mean_nn, ?_⟩
  let β : ℝ := 4 * ρ * B_m / γ
  have hβ_pos : 0 < β := by dsimp only [β]; positivity
  have hbig_ev : ∀ᶠ N : ℕ in atTop,
      1 ≤ N ∧
      2 * (c₃ / (N : ℝ)) * B_m ^ 2 ≤ γ / 2 ∧
      c₃ / (N : ℝ) ≤ ρ ∧
      4 * (C_α / (N : ℝ)) * β < 1 := by
    have h1 : ∀ᶠ N : ℕ in atTop, 1 ≤ N := eventually_ge_atTop 1
    have h2 : ∀ᶠ N : ℕ in atTop, 2 * (c₃ / (N : ℝ)) * B_m ^ 2 ≤ γ / 2 := by
      have ht : Tendsto (fun N : ℕ ↦ (2 * c₃ * B_m ^ 2) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have ht' : Tendsto (fun N : ℕ ↦ 2 * (c₃ / (N : ℝ)) * B_m ^ 2) atTop (𝓝 0) := by
        convert ht using 1; ext N; ring
      exact ht'.eventually (Iic_mem_nhds (by positivity))
    have h3 : ∀ᶠ N : ℕ in atTop, c₃ / (N : ℝ) ≤ ρ :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually (Iic_mem_nhds hρ)
    have h4 : ∀ᶠ N : ℕ in atTop, 4 * (C_α / (N : ℝ)) * β < 1 := by
      have ht : Tendsto (fun N : ℕ ↦ (4 * C_α * β) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have ht' : Tendsto (fun N : ℕ ↦ 4 * (C_α / (N : ℝ)) * β) atTop (𝓝 0) := by
        convert ht using 1; ext N; ring
      exact ht'.eventually (Iio_mem_nhds one_pos)
    filter_upwards [h1, h2, h3, h4] with N h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  filter_upwards [htail_ev, hbig_ev] with N htail ⟨hN1, hrow_small, hrow_le, hgap⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hp_le : (gaussianMatrixMeasure N {g | R₀ < ‖gaussianProfileMatrix (a N) g‖}).toReal ≤
      (N : ℝ)⁻¹ ^ 4 := by
    rw [htail_eq N] at htail
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top htail
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have hNR₀ := hNR₀_all N hN1
  refine ⟨hNR₀, hp_le, ?_⟩
  set p_tail := (gaussianMatrixMeasure N {g | R₀ < ‖gaussianProfileMatrix (a N) g‖}).toReal
  have hk2_p : (kN N : ℝ) ^ 2 * p_tail ≤ C_k ^ 2 / (N : ℝ) := by
    have h1 : (kN N : ℝ) ^ 2 ≤ (C_k * (N : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (hkN_le N hN1) 2
    calc (kN N : ℝ) ^ 2 * p_tail
        ≤ (C_k * (N : ℝ)) ^ 2 * (N : ℝ)⁻¹ ^ 4 :=
          mul_le_mul h1 hp_le ENNReal.toReal_nonneg (by positivity)
      _ = C_k ^ 2 / (N : ℝ) ^ 2 := by field_simp [hNpos.ne']
      _ ≤ C_k ^ 2 / (N : ℝ) := by gcongr; nlinarith
  have hk1_p : (kN N : ℝ) * p_tail ≤ C_k / (N : ℝ) := by
    have hN3 : (N : ℝ) ≤ (N : ℝ) ^ 3 := by
      calc (N : ℝ) = (N : ℝ) * 1 * 1 := by ring
        _ ≤ (N : ℝ) * (N : ℝ) * (N : ℝ) := by gcongr
        _ = (N : ℝ) ^ 3 := by ring
    calc (kN N : ℝ) * p_tail
        ≤ (C_k * (N : ℝ)) * (N : ℝ)⁻¹ ^ 4 :=
          mul_le_mul (hkN_le N hN1) hp_le ENNReal.toReal_nonneg (by positivity)
      _ = C_k / (N : ℝ) ^ 3 := by field_simp [hNpos.ne']
      _ ≤ C_k / (N : ℝ) := by gcongr
  have hp_inv : p_tail ≤ 1 / (N : ℝ) := by
    have hN4 : (N : ℝ) ≤ (N : ℝ) ^ 4 := by
      calc (N : ℝ) = (N : ℝ) * 1 * 1 * 1 := by ring
        _ ≤ (N : ℝ) * (N : ℝ) * (N : ℝ) * (N : ℝ) := by gcongr
        _ = (N : ℝ) ^ 4 := by ring
    calc p_tail ≤ (N : ℝ)⁻¹ ^ 4 := hp_le
      _ = 1 / (N : ℝ) ^ 4 := by field_simp [hNpos.ne']
      _ ≤ 1 / (N : ℝ) := by gcongr
  have hV_le : 4 * c₂ / ((N : ℝ) * r ^ 4) +
      (144 * (kN N : ℝ) ^ 2 * c₂ * r⁻¹ ^ 2 / R₂ ^ 2) * p_tail ≤ C_V / (N : ℝ) := by
    dsimp only [C_V]
    have h1 : (144 * (kN N : ℝ) ^ 2 * c₂ * r⁻¹ ^ 2 / R₂ ^ 2) * p_tail =
        (144 * c₂ * r⁻¹ ^ 2 / R₂ ^ 2) * ((kN N : ℝ) ^ 2 * p_tail) := by ring
    rw [h1]
    have h2 : (144 * c₂ * r⁻¹ ^ 2 / R₂ ^ 2) * ((kN N : ℝ) ^ 2 * p_tail) ≤
        (144 * c₂ * r⁻¹ ^ 2 / R₂ ^ 2) * (C_k ^ 2 / (N : ℝ)) := by gcongr
    have h3 : 4 * c₂ / ((N : ℝ) * r ^ 4) +
        (144 * c₂ * r⁻¹ ^ 2 / R₂ ^ 2) * (C_k ^ 2 / (N : ℝ)) =
        (4 * c₂ / r ^ 4 + 144 * C_k ^ 2 * c₂ * r⁻¹ ^ 2 / R₂ ^ 2) / (N : ℝ) := by
      field_simp [hNpos.ne', hr.ne', hR₂_pos.ne']
    linarith only [h2, h3]
  have hε_le : (12 * (kN N : ℝ) * c₂ / (r * R₂)) * p_tail + p_tail +
      (2 * ρ) * ((4 * c₂ / ((N : ℝ) * r ^ 4) +
        (144 * (kN N : ℝ) ^ 2 * c₂ * r⁻¹ ^ 2 / R₂ ^ 2) * p_tail) +
        r⁻¹ ^ 2 * p_tail) ≤ C_ε / (N : ℝ) := by
    dsimp only [C_ε]
    have h1 : (12 * (kN N : ℝ) * c₂ / (r * R₂)) * p_tail =
        (12 * c₂ / (r * R₂)) * ((kN N : ℝ) * p_tail) := by ring
    rw [h1]
    have h2 : (12 * c₂ / (r * R₂)) * ((kN N : ℝ) * p_tail) ≤
        (12 * c₂ / (r * R₂)) * (C_k / (N : ℝ)) := by gcongr
    have h3 : r⁻¹ ^ 2 * p_tail ≤ r⁻¹ ^ 2 * (1 / (N : ℝ)) := by gcongr
    have h4 : (2 * ρ) * ((4 * c₂ / ((N : ℝ) * r ^ 4) +
        (144 * (kN N : ℝ) ^ 2 * c₂ * r⁻¹ ^ 2 / R₂ ^ 2) * p_tail) + r⁻¹ ^ 2 * p_tail) ≤
        (2 * ρ) * (C_V / (N : ℝ) + r⁻¹ ^ 2 * (1 / (N : ℝ))) :=
      mul_le_mul_of_nonneg_left (add_le_add hV_le h3) (by positivity)
    have h5 : (12 * c₂ / (r * R₂)) * (C_k / (N : ℝ)) + 1 / (N : ℝ) +
        (2 * ρ) * (C_V / (N : ℝ) + r⁻¹ ^ 2 * (1 / (N : ℝ))) =
        (12 * C_k * c₂ / (r * R₂) + 1 + 2 * ρ * (C_V + r⁻¹ ^ 2)) / (N : ℝ) := by
      field_simp [hNpos.ne', hr.ne', hR₂_pos.ne']
    linarith only [h2, hp_inv, h4, h5]
  have hα_ge : (2 * B_m / γ) *
      (((12 * (kN N : ℝ) * c₂ / (r * R₂)) * p_tail + p_tail +
        (2 * ρ) * ((4 * c₂ / ((N : ℝ) * r ^ 4) +
          (144 * (kN N : ℝ) ^ 2 * c₂ * r⁻¹ ^ 2 / R₂ ^ 2) * p_tail) +
          r⁻¹ ^ 2 * p_tail)) +
        (c₃ / (N : ℝ)) * B_m ^ 2) ≤ C_α / (N : ℝ) := by
    have hsum : ((12 * (kN N : ℝ) * c₂ / (r * R₂)) * p_tail + p_tail +
        (2 * ρ) * ((4 * c₂ / ((N : ℝ) * r ^ 4) +
          (144 * (kN N : ℝ) ^ 2 * c₂ * r⁻¹ ^ 2 / R₂ ^ 2) * p_tail) +
          r⁻¹ ^ 2 * p_tail)) + (c₃ / (N : ℝ)) * B_m ^ 2 ≤ (C_ε + c₃ * B_m ^ 2) / (N : ℝ) := by
      have hc3 : c₃ / (N : ℝ) * B_m ^ 2 = c₃ * B_m ^ 2 / (N : ℝ) := by ring
      rw [add_div]; linarith only [hε_le, hc3]
    calc _ ≤ (2 * B_m / γ) * ((C_ε + c₃ * B_m ^ 2) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = C_α / (N : ℝ) := by dsimp only [C_α]; ring
  have hmain := norm_integral_specCutoff_resolvent_diag_sub_semicircle_le
    (Nat.pos_of_ne_zero (by omega)) hρ hc₂ hc₃ (hsym N) (hnn N) (hmax N) (hrow N)
    (Nat.succ_pos _) hR₀ hR₂ hR₂₃ hr (hT₀.trans hT_ge) hNR₀ hγ hBm hstab hrow_small hrow_le
    hT_top hα_ge hgap
  intro z hz i
  exact (hmain z (hK_sub hz) i).trans_eq (by dsimp only [C_mean]; ring)

end ExteriorSemicircleMean

end ProbabilityTheory
