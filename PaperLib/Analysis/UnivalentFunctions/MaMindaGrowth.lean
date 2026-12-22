module

public import PaperLib.Analysis.UnivalentFunctions.MaMindaExtremal

import PaperLib.Analysis.Complex.BoundarySchwarz.Interior
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Ma–Minda Convex Subordination, Distortion, Growth, and Rotation Rigidity

Develops Lemma 3.2 of Ma–Minda (1992) on `Metric.ball (0 : ℂ) 1` under standard Lean axioms:

1. **Alexander bridge (`Complex.IsMaMindaConvex.isMaMindaStarlike_mul_deriv`)**:
   if `f ∈ IsMaMindaConvex Φ`, then `z ↦ z * deriv f z` belongs to `IsMaMindaStarlike Φ`.
2. **Convex derivative subordination
   (`Complex.IsMaMindaConvex.deriv_isSubordinate_deriv_maMindaConvexExtremal`)**:
   `deriv f` is subordinate to `deriv (maMindaConvexExtremal Φ)` on `Metric.ball (0 : ℂ) 1`.
3. **Convex distortion and growth (`Complex.IsMaMindaConvex.norm_deriv_bounds`,
   `Complex.IsMaMindaConvex.norm_le_of_norm_le`, `Complex.IsMaMindaConvex.norm_bounds`)**:
   sharp bounds `k_Φ'(-r) ≤ |f'(z)| ≤ k_Φ'(r)` and `-k_Φ(-r) ≤ |f(z)| ≤ k_Φ(r)` on `‖z‖ = r < 1`.
4. **Rotation rigidity (`Complex.IsMaMindaConvex.eqOn_rotation_of_norm_deriv_eq`,
   `Complex.IsMaMindaConvex.eqOn_rotation_of_norm_eq`,
   `Complex.IsMaMindaConvex.norm_eq_iff_rotation`)**:
   attaining any distortion or growth bound at a nonzero interior point forces `f` to be a rotation
   of `maMindaConvexExtremal Φ`.

## References

* Molla Basir Ahamed, Taimur Rahman, *Bohr inequality and Bohr-Rogosinski inequality for
  $K$-Quasiconformal harmonic mappings*, arXiv:2508.00012 (2025) (source licensed under CC BY
  4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Interval Real

namespace Complex

/-! ### Private analytic helpers -/

private lemma hasDerivAt_re' {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ (f t).re) f'.re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf

private lemma ofReal_mem_ball' {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx

private lemma ofReal_mul_mem_ball' {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (mem_ball_zero_iff.mp hz)

private lemma deriv_eqOn_ball' {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (deriv f₁) (deriv f₂) (Metric.ball 0 1) :=
  fun _ hz ↦ (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq

private lemma norm_exp_neg_ofReal_mul_I' (θ : ℝ) : ‖Complex.exp (-(θ : ℂ) * I)‖ = 1 := by
  rw [show -(θ : ℂ) * I = ((-θ : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma exp_neg_mul_exp' (θ : ℝ) :
    Complex.exp (-(θ : ℂ) * I) * Complex.exp ((θ : ℂ) * I) = 1 := by
  rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]

private lemma rotation_witness_half' (θ : ℝ) :
    let z₀ : ℂ := (1 / 2 : ℝ) * Complex.exp (-(θ : ℂ) * I)
    z₀ ∈ Metric.ball (0 : ℂ) 1 \ {0} ∧ ‖z₀‖ = 1 / 2 ∧
      Complex.exp ((θ : ℂ) * I) * z₀ = (1 / 2 : ℝ) := by
  intro z₀
  have hnorm : ‖z₀‖ = 1 / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      norm_exp_neg_ofReal_mul_I', mul_one]
  refine ⟨⟨mem_ball_zero_iff.mpr (by linarith), fun h0 ↦ by rw [h0, norm_zero] at hnorm; linarith⟩,
    hnorm, by dsimp [z₀]; rw [mul_left_comm, mul_comm (Complex.exp _), exp_neg_mul_exp', mul_one]⟩

private lemma eqOn_rotation_of_isSchwarzMap_norm_eq' {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) (hnorm : ‖ω z‖ = ‖z‖) :
    ∃ α : ℝ, Set.EqOn ω (fun w ↦ Complex.exp ((α : ℂ) * I) * w) (Metric.ball 0 1) := by
  by_cases hrot : PaperLib.Complex.IsDiscRotation ω
  · exact PaperLib.Complex.isDiscRotation_iff.mp hrot
  · exfalso; exact (PaperLib.Complex.norm_lt_norm_of_not_isDiscRotation hω hrot hz hz0).ne hnorm

private lemma eq_zero_of_intervalIntegral_eq_zero_of_nonneg {φ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn φ (Set.Icc a b)) (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ φ x)
    (hint : ∫ x in a..b, φ x = 0) : ∀ x ∈ Set.Icc a b, φ x = 0 := by
  have hae0 : ∀ᵐ y ∂volume, y ∈ Set.Ioc a b → φ y = 0 :=
    (ae_restrict_iff' measurableSet_Ioc).mp
      ((intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab.le
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ hnn t ⟨ht.1.le, ht.2⟩)
        (hcont.intervalIntegrable_of_Icc hab.le)).mp hint)
  intro x hx; by_contra hne
  have hpos : 0 < φ x := lt_of_le_of_ne (hnn x hx) (Ne.symm hne)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hcont x hx) (φ x) hpos
  let u := max a (x - δ / 2); let v := min b (x + δ / 2)
  have huv : u < v := by
    dsimp [u, v]
    refine max_lt (lt_min hab (by linarith [hx.1])) (lt_min (by linarith [hx.2]) (by linarith))
  have hvol : 0 < volume (Set.Ioo u v) := by simp [Real.volume_Ioo, huv]
  have hsub : Set.Ioo u v ⊆ Set.Ioc a b :=
    fun y hy ↦ ⟨(le_max_left _ _).trans_lt hy.1, hy.2.le.trans (min_le_left _ _)⟩
  have hnull_set : volume {y | y ∈ Set.Ioc a b ∧ φ y ≠ 0} = 0 := by
    simpa [ae_iff, not_imp, and_assoc] using hae0
  have hsub_null : Set.Ioo u v ⊆ {y | y ∈ Set.Ioc a b ∧ φ y ≠ 0} :=
    fun y hy ↦ ⟨hsub hy, fun hy0 ↦ by
      have hd : dist y x < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hy.1, le_max_right a (x - δ / 2)],
          by linarith [hy.2, min_le_right b (x + δ / 2)]⟩
      have := hδ ⟨(hsub hy).1.le, (hsub hy).2⟩ hd
      rw [Real.dist_eq, hy0, zero_sub, abs_neg, abs_of_pos hpos] at this
      exact lt_irrefl _ this⟩
  exact hvol.ne' (measure_mono_null hsub_null hnull_set)

private lemma deriv_maMindaConvexExtremal_ofReal {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ)
    {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (deriv (maMindaConvexExtremal Φ) x).re = Real.exp (maMindaLogKernel Φ x).re := by
  have hq : maMindaLogKernel Φ x = ((maMindaLogKernel Φ x).re : ℂ) :=
    Complex.ext rfl (hΦ.maMindaLogKernel_ofReal_im_eq_zero hx)
  rw [(hΦ.hasDerivAt_maMindaConvexExtremal (ofReal_mem_ball' hx)).deriv]
  conv_lhs => rw [hq, ← Complex.ofReal_exp, Complex.ofReal_re]

private lemma maMindaConvexExtremal_ofReal_eq_integral {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ)
    {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (maMindaConvexExtremal Φ x).re =
      ∫ t in (0 : ℝ)..x, Real.exp (maMindaLogKernel Φ t).re := by
  have ht_mem : ∀ t ∈ Set.uIcc (0 : ℝ) x, t ∈ Set.Ioo (-1 : ℝ) 1 := fun t ht ↦ by
    rcases le_total 0 x with hx0 | hx0
    · rw [Set.uIcc_of_le hx0] at ht
      exact ⟨by linarith [ht.1], ht.2.trans_lt hx.2⟩
    · rw [Set.uIcc_of_ge hx0] at ht
      exact ⟨hx.1.trans_le ht.1, by linarith [ht.2]⟩
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun s : ℝ ↦ (maMindaConvexExtremal Φ s).re)
        (Real.exp (maMindaLogKernel Φ t).re) t := fun t ht ↦ by
    have hq : maMindaLogKernel Φ t = ((maMindaLogKernel Φ t).re : ℂ) :=
      Complex.ext rfl (hΦ.maMindaLogKernel_ofReal_im_eq_zero (ht_mem t ht))
    refine (hasDerivAt_re' (hΦ.hasDerivAt_maMindaConvexExtremal
      (ofReal_mem_ball' (ht_mem t ht))).comp_ofReal).congr_deriv ?_
    conv_lhs => rw [hq, ← Complex.ofReal_exp, Complex.ofReal_re]
  have hcont : ContinuousOn (fun s : ℝ ↦ Real.exp (maMindaLogKernel Φ s).re) (Set.uIcc 0 x) :=
    Real.continuous_exp.comp_continuousOn (Complex.continuous_re.comp_continuousOn
      (hΦ.differentiableOn_maMindaLogKernel.continuousOn.comp Complex.continuous_ofReal.continuousOn
        fun s hs ↦ ofReal_mem_ball' (ht_mem s hs)))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  simpa [maMindaConvexExtremal_zero] using hint.symm

/-! ### Lemma 3.2: Ma–Minda convex subordination, distortion, growth, and rotation rigidity -/

section ConvexGrowth

/-- **Alexander bridge for Ma–Minda classes:** if `f ∈ IsMaMindaConvex Φ`, then `z ↦ z * deriv f z`
belongs to `IsMaMindaStarlike Φ`. -/
theorem IsMaMindaConvex.isMaMindaStarlike_mul_deriv {Φ f : ℂ → ℂ} (hf : IsMaMindaConvex Φ f) :
    IsMaMindaStarlike Φ (fun z ↦ z * deriv f z) := by
  let g : ℂ → ℂ := fun z ↦ z * deriv f z
  have hf' : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball
  have hg_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt g (deriv f z + z * deriv (deriv f) z) z := fun z hz ↦
    ((hasDerivAt_id' z).fun_mul
      (hf'.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).congr_deriv (by rw [one_mul])
  have hg_norm : IsNormalizedAnalytic g := isNormalizedAnalytic_iff.mpr
    ⟨fun z hz ↦ (hg_deriv z hz).differentiableAt.differentiableWithinAt, by simp [g],
      by simpa [hf.isNormalizedAnalytic.deriv_zero] using
        (hg_deriv 0 (mem_ball_self one_pos)).deriv⟩
  have hds : Set.EqOn (dslope g 0) (deriv f) (Metric.ball 0 1) := fun z _ ↦ by
    by_cases hz0 : z = 0
    · subst hz0; simp [dslope_same, hg_norm.deriv_zero, hf.isNormalizedAnalytic.deriv_zero]
    · simp [g, dslope_of_ne _ hz0, slope_def_field, hz0]
  refine isMaMindaStarlike_iff.mpr ⟨hg_norm,
    fun z hz ↦ by rw [hds hz]; exact hf.deriv_ne_zero hz, ?_⟩
  refine hf.isSubordinate.congr_left fun z hz ↦ ?_
  rw [logDerivNormalized_def, deriv_eqOn_ball' hds hz, hds hz]

/-- **Lemma 3.2(a) (Convex derivative subordination):** for `f ∈ IsMaMindaConvex Φ`,
`deriv f` is subordinate to `deriv (maMindaConvexExtremal Φ)` on `Metric.ball 0 1`. -/
theorem IsMaMindaConvex.deriv_isSubordinate_deriv_maMindaConvexExtremal {Φ f : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) (hf : IsMaMindaConvex Φ f) :
    IsSubordinate (deriv f) (deriv (maMindaConvexExtremal Φ)) := by
  let g : ℂ → ℂ := fun z ↦ z * deriv f z
  have hsub :=
    (hf.isMaMindaStarlike_mul_deriv).dslope_isSubordinate_dslope_maMindaStarlikeExtremal hΦ
  have hds : Set.EqOn (dslope g 0) (deriv f) (Metric.ball 0 1) := fun z _ ↦ by
    by_cases hz0 : z = 0
    · subst hz0
      have hg0 : HasDerivAt g (deriv f 0) 0 := by
        have hf' := (hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball).differentiableAt
          (isOpen_ball.mem_nhds (mem_ball_self one_pos))
        simpa [g] using (hasDerivAt_id' (0 : ℂ)).fun_mul hf'.hasDerivAt
      rw [dslope_same, hg0.deriv]
    · simp [g, dslope_of_ne _ hz0, slope_def_field, hz0]
  exact (hsub.congr_left hds).congr_right fun z hz ↦
    (hΦ.deriv_maMindaConvexExtremal_eq_dslope hz).symm

/-- **Lemma 3.2(b) (Convex distortion theorem):** for `f ∈ IsMaMindaConvex Φ` and `‖z‖ = r < 1`,
`(deriv (maMindaConvexExtremal Φ) (-r)).re ≤ ‖deriv f z‖ ≤ (deriv (maMindaConvexExtremal Φ) r).re`.
-/
theorem IsMaMindaConvex.norm_deriv_bounds {Φ f : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ)
    (hf : IsMaMindaConvex Φ f) {r : ℝ} (hr : r < 1) {z : ℂ} (hz : ‖z‖ = r) :
    (deriv (maMindaConvexExtremal Φ) (-r)).re ≤ ‖deriv f z‖ ∧
      ‖deriv f z‖ ≤ (deriv (maMindaConvexExtremal Φ) r).re := by
  have hr0 : 0 ≤ r := hz ▸ norm_nonneg z
  obtain ⟨ω, hω, hsub⟩ := isSubordinate_iff.mp
    (hf.deriv_isSubordinate_deriv_maMindaConvexExtremal hΦ)
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz.le.trans_lt hr)
  have hωz_le : ‖ω z‖ ≤ r := (hω.norm_le_norm hz_ball).trans hz.le
  have hdz : ‖deriv f z‖ = Real.exp (maMindaLogKernel Φ (ω z)).re := by
    rw [hsub hz_ball]; dsimp only [Function.comp_def]
    rw [(hΦ.hasDerivAt_maMindaConvexExtremal (hω.mapsTo hz_ball)).deriv, Complex.norm_exp]
  have hb := hΦ.re_maMindaLogKernel_bounds hr0 hr hωz_le
  rw [hdz, show -(r : ℂ) = ((-r : ℝ) : ℂ) from (ofReal_neg r).symm,
    deriv_maMindaConvexExtremal_ofReal hΦ ⟨by linarith, by linarith⟩,
    deriv_maMindaConvexExtremal_ofReal hΦ ⟨by linarith, hr⟩]
  exact ⟨Real.exp_le_exp.mpr (by simpa [ofReal_neg] using hb.1), Real.exp_le_exp.mpr hb.2⟩

private lemma radial_integral_setup {Φ f : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ)
    (hf : IsMaMindaConvex Φ f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    let r : ℝ := ‖z‖
    ContinuousOn (fun s : ℝ ↦ z * deriv f ((s : ℂ) * z)) (Set.Icc 0 1) ∧
      f z = ∫ t in (0 : ℝ)..1, z * deriv f ((t : ℂ) * z) ∧
      ContinuousOn (fun s : ℝ ↦ r * Real.exp (maMindaLogKernel Φ ((s * r : ℝ) : ℂ)).re)
        (Set.Icc 0 1) ∧
      (maMindaConvexExtremal Φ r).re =
        ∫ t in (0 : ℝ)..1, r * Real.exp (maMindaLogKernel Φ ((t * r : ℝ) : ℂ)).re ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        r * ‖deriv f ((t : ℂ) * z)‖ ≤ r * Real.exp (maMindaLogKernel Φ ((t * r : ℝ) : ℂ)).re := by
  intro r
  have hr0 : 0 < r := norm_pos_iff.mpr hz0
  have hr1 : r < 1 := mem_ball_zero_iff.mp hz
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ f ((s : ℂ) * z)) (z * deriv f ((t : ℂ) * z)) t := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hfd := (hf.isNormalizedAnalytic.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (ofReal_mul_mem_ball' ht hz))).hasDerivAt
    have hc : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
      simpa using (hasDerivAt_id t).ofReal_comp.mul_const z
    exact (hfd.scomp t hc).congr_deriv (by rw [smul_eq_mul])
  have hcont_f : ContinuousOn (fun s : ℝ ↦ z * deriv f ((s : ℂ) * z)) (Set.Icc 0 1) :=
    continuousOn_const.mul
      ((hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball).continuousOn.comp
        (Complex.continuous_ofReal.mul continuous_const).continuousOn
        fun s hs ↦ ofReal_mul_mem_ball' hs hz)
  have hf_int : f z = ∫ t in (0 : ℝ)..1, z * deriv f ((t : ℂ) * z) := by
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_f.intervalIntegrable_of_Icc zero_le_one)
    simpa [hf.isNormalizedAnalytic.map_zero] using hint.symm
  have hcont_k : ContinuousOn (fun s : ℝ ↦ r * Real.exp (maMindaLogKernel Φ ((s * r : ℝ) : ℂ)).re)
      (Set.Icc 0 1) :=
    continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (Complex.continuous_re.comp_continuousOn
        (hΦ.differentiableOn_maMindaLogKernel.continuousOn.comp
          (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).continuousOn
          fun s hs ↦ ofReal_mem_ball' ⟨by nlinarith [hs.1, hr0], by nlinarith [hs.2, hr0, hr1]⟩)))
  have hk_int : (maMindaConvexExtremal Φ r).re =
      ∫ t in (0 : ℝ)..1, r * Real.exp (maMindaLogKernel Φ ((t * r : ℝ) : ℂ)).re := by
    rw [maMindaConvexExtremal_ofReal_eq_integral hΦ ⟨by linarith, hr1⟩]
    have hcomp := (intervalIntegral.integral_comp_mul_right
      (fun u : ℝ ↦ Real.exp (maMindaLogKernel Φ (u : ℂ)).re) hr0.ne' (a := 0) (b := 1)).symm
    simp only [zero_mul, one_mul, smul_eq_mul] at hcomp
    calc ∫ t in (0 : ℝ)..r, Real.exp (maMindaLogKernel Φ (t : ℂ)).re
        = r * (r⁻¹ * ∫ t in (0 : ℝ)..r, Real.exp (maMindaLogKernel Φ (t : ℂ)).re) := by
          rw [← mul_assoc, mul_inv_cancel₀ hr0.ne', one_mul]
      _ = r * ∫ t in (0 : ℝ)..1, Real.exp (maMindaLogKernel Φ ((t * r : ℝ) : ℂ)).re :=
          congrArg (r * ·) hcomp
      _ = ∫ t in (0 : ℝ)..1, r * Real.exp (maMindaLogKernel Φ ((t * r : ℝ) : ℂ)).re :=
          (intervalIntegral.integral_const_mul r _).symm
  refine ⟨hcont_f, hf_int, hcont_k, hk_int, fun t ht ↦ ?_⟩
  have htz_norm : ‖(t : ℂ) * z‖ = t * r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
  have htz_lt : t * r < 1 := by nlinarith [ht.2, hr0, hr1]
  have hbd := (hf.norm_deriv_bounds hΦ htz_lt htz_norm).2
  rw [deriv_maMindaConvexExtremal_ofReal hΦ ⟨by nlinarith [ht.1, hr0], htz_lt⟩] at hbd
  exact mul_le_mul_of_nonneg_left hbd hr0.le

private lemma norm_le_radial_of_isMaMindaConvex {Φ f : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ)
    (hf : IsMaMindaConvex Φ f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖f z‖ ≤ (maMindaConvexExtremal Φ ‖z‖).re := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [hf.isNormalizedAnalytic.map_zero]
  obtain ⟨hcont_f, hf_int, hcont_k, hk_int, hle_pt⟩ := radial_integral_setup hΦ hf hz hz0
  have hcont_n : ContinuousOn (fun s : ℝ ↦ ‖z‖ * ‖deriv f ((s : ℂ) * z)‖) (Set.Icc 0 1) := by
    simpa only [← norm_mul] using hcont_f.norm
  have hnorm_le : ‖f z‖ ≤ ∫ t in (0 : ℝ)..1, ‖z‖ * ‖deriv f ((t : ℂ) * z)‖ := by
    rw [hf_int]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_eq ?_
    refine intervalIntegral.integral_congr fun t _ ↦ norm_mul z _
  have hmono_int : (∫ t in (0 : ℝ)..1, ‖z‖ * ‖deriv f ((t : ℂ) * z)‖) ≤
      ∫ t in (0 : ℝ)..1, ‖z‖ * Real.exp (maMindaLogKernel Φ ((t * ‖z‖ : ℝ) : ℂ)).re :=
    intervalIntegral.integral_mono_on zero_le_one (hcont_n.intervalIntegrable_of_Icc zero_le_one)
      (hcont_k.intervalIntegrable_of_Icc zero_le_one) hle_pt
  exact (hnorm_le.trans hmono_int).trans_eq hk_int.symm

/-- **Lemma 3.2(a) (Convex growth upper bound on closed subdiscs):** for `f ∈ IsMaMindaConvex Φ`
and `‖z‖ ≤ r < 1`, `‖f z‖ ≤ (maMindaConvexExtremal Φ r).re`. -/
theorem IsMaMindaConvex.norm_le_of_norm_le {Φ f : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ)
    (hf : IsMaMindaConvex Φ f) {r : ℝ} (hr : r < 1) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖f z‖ ≤ (maMindaConvexExtremal Φ r).re := by
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz.trans_lt hr)
  refine (norm_le_radial_of_isMaMindaConvex hΦ hf hz_ball).trans ?_
  exact hΦ.strictMonoOn_re_maMindaConvexExtremal_ofReal.monotoneOn
    ⟨by linarith [norm_nonneg z], hz.trans_lt hr⟩ ⟨by linarith [norm_nonneg z], hr⟩ hz

private lemma isConvexAnalytic_rescale {Φ f : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ)
    (hf : IsMaMindaConvex Φ f) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    IsConvexAnalytic (fun u : ℂ ↦ f ((r : ℂ) * u) / (r : ℂ)) := by
  let f₀ : ℂ → ℂ := fun u ↦ f ((r : ℂ) * u) / (r : ℂ)
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  have hmem : ∀ {u : ℂ}, u ∈ Metric.ball (0 : ℂ) 1 → (r : ℂ) * u ∈ Metric.ball (0 : ℂ) 1 :=
    fun hu ↦ ofReal_mul_mem_ball' ⟨hr.1.le, hr.2.le⟩ hu
  have hd : ∀ u ∈ Metric.ball (0 : ℂ) 1, HasDerivAt f₀ (deriv f ((r : ℂ) * u)) u := fun u hu ↦ by
    have hfd := (hf.isNormalizedAnalytic.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (hmem hu))).hasDerivAt
    have hc : HasDerivAt (fun w : ℂ ↦ (r : ℂ) * w) (r : ℂ) u := by
      simpa using (hasDerivAt_id u).const_mul (r : ℂ)
    exact ((hfd.comp u hc).div_const (r : ℂ)).congr_deriv (mul_div_cancel_right₀ _ hrC)
  have hdf : Set.EqOn (deriv f₀) (fun u ↦ deriv f ((r : ℂ) * u)) (Metric.ball 0 1) :=
    fun u hu ↦ (hd u hu).deriv
  have hf_conv : IsConvexAnalytic f := hf.isConvexAnalytic hΦ.isNormalizedCaratheodory
  refine isConvexAnalytic_iff.mpr ⟨isNormalizedAnalytic_iff.mpr
    ⟨fun u hu ↦ (hd u hu).differentiableAt.differentiableWithinAt,
      by simp only [mul_zero, hf.isNormalizedAnalytic.map_zero, zero_div],
      by rw [hdf (mem_ball_self one_pos)]; simp [hf.isNormalizedAnalytic.deriv_zero]⟩,
    fun u hu ↦ by rw [hdf hu]; exact hf.deriv_ne_zero (hmem hu), fun u hu ↦ ?_⟩
  have hd2 : deriv (deriv f₀) u = (r : ℂ) * deriv (deriv f) ((r : ℂ) * u) := by
    rw [deriv_eqOn_ball' hdf hu]
    have hfd2 := ((hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds (hmem hu))).hasDerivAt
    have hc : HasDerivAt (fun w : ℂ ↦ (r : ℂ) * w) (r : ℂ) u := by
      simpa using (hasDerivAt_id u).const_mul (r : ℂ)
    exact (hfd2.comp u hc).deriv.trans (mul_comm _ _)
  rw [hd2, hdf hu, show 1 + u * ((r : ℂ) * deriv (deriv f) ((r : ℂ) * u)) /
      deriv f ((r : ℂ) * u) = 1 + ((r : ℂ) * u) * deriv (deriv f) ((r : ℂ) * u) /
      deriv f ((r : ℂ) * u) by ring]
  exact hf_conv.re_one_add_mul_deriv_div_pos (hmem hu)

private lemma segment_mem_image_ball_of_isMaMindaConvex {Φ f : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ)
    (hf : IsMaMindaConvex Φ f) {z : ℂ} {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hz : ‖z‖ = r) :
    ∀ t ∈ Set.Ico (0 : ℝ) 1, (t : ℂ) * f z ∈ f '' Metric.ball 0 r := by
  let U : Set ℂ := f '' Metric.ball 0 r
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  have hS := hf.isSchlicht hΦ.isNormalizedCaratheodory
  have hconv_U : Convex ℝ U := by
    let f₀ : ℂ → ℂ := fun u ↦ f ((r : ℂ) * u) / (r : ℂ)
    have him : U = (fun w ↦ (r : ℂ) * w) '' (f₀ '' Metric.ball 0 1) := by
      ext w; constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨f₀ (x / (r : ℂ)), ⟨x / (r : ℂ), ?_, rfl⟩, ?_⟩
        · rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
            div_lt_one hr.1]; exact mem_ball_zero_iff.mp hx
        · dsimp [f₀]; rw [mul_div_cancel₀ _ hrC, mul_div_cancel₀ _ hrC]
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        refine ⟨(r : ℂ) * u, ?_, ?_⟩
        · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
          simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hu) hr.1
        · dsimp [f₀]; rw [mul_div_cancel₀ _ hrC]
    rw [him]
    exact (isConvexAnalytic_rescale hΦ hf hr).convex_image_ball.linear_image
      ((LinearMap.mul ℂ ℂ (r : ℂ)).restrictScalars ℝ)
  have hU_open : IsOpen U := TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball
    (hf.isNormalizedAnalytic.differentiableOn.mono (ball_subset_ball hr.2.le))
    (hS.injOn.mono (ball_subset_ball hr.2.le))
  have h0_mem : (0 : ℂ) ∈ U := ⟨0, mem_ball_self hr.1, hf.isNormalizedAnalytic.map_zero⟩
  have hfz_cl : f z ∈ closure U := by
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz.le.trans_lt hr.2)
    have hcont : ContinuousAt f z :=
      (hf.isNormalizedAnalytic.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds hz_ball)).continuousAt
    have hseq : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 : ℝ)) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.sub hdiv
    have hlim : Tendsto (fun n : ℕ ↦ ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * z) atTop (𝓝 z) := by
      simpa using ((Complex.continuous_ofReal.tendsto 1).comp hseq).mul_const z
    refine mem_closure_of_tendsto (hcont.tendsto.comp hlim)
      (Eventually.of_forall fun n : ℕ ↦ ?_)
    refine ⟨((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * z, ?_, rfl⟩
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hlt1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by linarith
    have hnn : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
      have : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn, hz]
    exact (mul_lt_mul_of_pos_right hlt1 hr.1).trans_eq (one_mul r)
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [ofReal_zero, zero_mul]; exact h0_mem
  · obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hU_open 0 h0_mem
    have h1mt : 0 < 1 - t := sub_pos.mpr ht.2
    obtain ⟨u, hu_U, hu_cl⟩ := Metric.mem_closure_iff.mp hfz_cl (((1 - t) / t) * δ)
      (mul_pos (div_pos h1mt ht_pos) hδ_pos)
    let v : ℂ := (t / (1 - t)) • (f z - u)
    have hv_mem : v ∈ U := by
      refine hδ_ball ?_
      rw [dist_eq_norm] at hu_cl
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (div_pos ht_pos h1mt).le]
      calc (t / (1 - t)) * ‖f z - u‖ < (t / (1 - t)) * (((1 - t) / t) * δ) :=
            mul_lt_mul_of_pos_left hu_cl (div_pos ht_pos h1mt)
        _ = δ := by field_simp [ht_pos.ne', h1mt.ne']
    have hcomb := hconv_U hv_mem hu_U h1mt.le ht.1 (by ring)
    have heq : (1 - t) • v + t • u = (t : ℂ) * f z := by
      dsimp only [v]; simp only [Complex.real_smul]; push_cast
      have h1mtC : (1 - (t : ℂ)) ≠ 0 := by exact_mod_cast h1mt.ne'
      field_simp [h1mtC]; ring
    rwa [heq] at hcomb

private lemma geodesic_subinterval_props {Φ f : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ)
    (hf : IsMaMindaConvex Φ f) {z : ℂ} {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {γ : ℝ → ℂ} {ρ ρ' : ℝ → ℝ} (hρ_eq : ρ = fun t ↦ ‖γ t‖)
    (hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.ball (0 : ℂ) 1 ∧ f (γ t) = (t : ℂ) * f z)
    (hγ_norm_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t‖ ≤ r)
    (hγ_ne : ∀ t ∈ Set.Ioc (0 : ℝ) 1, γ t ≠ 0)
    (hγ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (f z / deriv f (γ t)) t)
    (hρ_deriv : ∀ t ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt ρ (ρ' t) t)
    (hρ'_eq : ρ' = fun t ↦ inner ℝ (γ t) (f z / deriv f (γ t)) / ‖γ t‖)
    (hρ'_bound : ∀ t ∈ Set.Ioc (0 : ℝ) 1, |ρ' t| ≤ ‖f z‖ / ‖deriv f (γ t)‖)
    (hF_deriv : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ -(maMindaConvexExtremal Φ (-s)).re)
        (Real.exp (maMindaLogKernel Φ (-x)).re) x)
    {a b : ℝ} (ha0 : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    ContinuousOn (fun t ↦ Real.exp (maMindaLogKernel Φ (-ρ t)).re * ρ' t) (Set.Icc a b) ∧
      (∀ t ∈ Set.Icc a b, Real.exp (maMindaLogKernel Φ (-ρ t)).re * ρ' t ≤ ‖f z‖) ∧
      (-(maMindaConvexExtremal Φ (-ρ b)).re) - (-(maMindaConvexExtremal Φ (-ρ a)).re) =
        ∫ t in a..b, Real.exp (maMindaLogKernel Φ (-ρ t)).re * ρ' t := by
  have hγ_cont : ContinuousOn γ (Set.Icc a b) := fun t ht ↦
    (hγ_deriv t ⟨ha0.le.trans ht.1, ht.2.trans hb1⟩).continuousAt.continuousWithinAt
  have hρ_cont : ContinuousOn ρ (Set.Icc a b) := by
    rw [hρ_eq]; exact continuous_norm.comp_continuousOn hγ_cont
  have hq_cont : ContinuousOn (fun t ↦ Real.exp (maMindaLogKernel Φ (-ρ t)).re) (Set.Icc a b) :=
    Real.continuous_exp.comp_continuousOn (Complex.continuous_re.comp_continuousOn
      (hΦ.differentiableOn_maMindaLogKernel.continuousOn.comp
        (Complex.continuous_ofReal.comp_continuousOn hρ_cont).neg fun t ht ↦ by
          have hρ_nn : 0 ≤ ρ t := by rw [hρ_eq]; exact norm_nonneg _
          have hρ_lt : ρ t < 1 := by
            rw [hρ_eq]; exact (hγ_norm_le t ⟨ha0.le.trans ht.1, ht.2.trans hb1⟩).trans_lt hr.2
          rw [← Complex.ofReal_neg]
          exact ofReal_mem_ball' ⟨by linarith, by linarith⟩))
  have hd_cont : ContinuousOn (fun t ↦ f z / deriv f (γ t)) (Set.Icc a b) :=
    continuousOn_const.div
      ((hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball).continuousOn.comp hγ_cont
        fun t ht ↦ (hγ_mem t ⟨ha0.le.trans ht.1, ht.2.trans hb1⟩).1)
      fun t ht ↦ hf.deriv_ne_zero (hγ_mem t ⟨ha0.le.trans ht.1, ht.2.trans hb1⟩).1
  have hρ'_cont : ContinuousOn ρ' (Set.Icc a b) := by
    rw [hρ'_eq]
    have hin : ContinuousOn (fun t ↦ inner ℝ (γ t) (f z / deriv f (γ t))) (Set.Icc a b) :=
      (Continuous.inner continuous_fst continuous_snd).comp_continuousOn (hγ_cont.prodMk hd_cont)
    exact hin.div (by simpa [hρ_eq] using hρ_cont)
      fun t ht ↦ norm_ne_zero_iff.mpr (hγ_ne t ⟨ha0.trans_le ht.1, ht.2.trans hb1⟩)
  have hI_cont := hq_cont.mul hρ'_cont
  have hI_le : ∀ t ∈ Set.Icc a b, Real.exp (maMindaLogKernel Φ (-ρ t)).re * ρ' t ≤ ‖f z‖ :=
    fun t ht ↦ by
      have ht_ioc : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ha0.trans_le ht.1, ht.2.trans hb1⟩
      have hρ_nn : 0 ≤ ρ t := by rw [hρ_eq]; exact norm_nonneg _
      have hρ_lt : ρ t < 1 := by
        rw [hρ_eq]; exact (hγ_norm_le t ⟨ht_ioc.1.le, ht_ioc.2⟩).trans_lt hr.2
      have hdist := (hf.norm_deriv_bounds hΦ hρ_lt (by rw [hρ_eq])).1
      rw [show -(ρ t : ℂ) = ((-ρ t : ℝ) : ℂ) from (ofReal_neg (ρ t)).symm,
        deriv_maMindaConvexExtremal_ofReal hΦ ⟨by linarith, by linarith⟩, ofReal_neg] at hdist
      have hd_pos : 0 < ‖deriv f (γ t)‖ :=
        norm_pos_iff.mpr (hf.deriv_ne_zero (hγ_mem t ⟨ht_ioc.1.le, ht_ioc.2⟩).1)
      have hprod : Real.exp (maMindaLogKernel Φ (-ρ t)).re * ρ' t ≤
          Real.exp (maMindaLogKernel Φ (-ρ t)).re * (‖f z‖ / ‖deriv f (γ t)‖) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hρ'_bound t ht_ioc))
          (Real.exp_pos _).le
      calc Real.exp (maMindaLogKernel Φ (-ρ t)).re * ρ' t
          ≤ Real.exp (maMindaLogKernel Φ (-ρ t)).re * (‖f z‖ / ‖deriv f (γ t)‖) := hprod
        _ ≤ ‖deriv f (γ t)‖ * (‖f z‖ / ‖deriv f (γ t)‖) :=
            mul_le_mul_of_nonneg_right hdist (div_nonneg (norm_nonneg _) hd_pos.le)
        _ = ‖f z‖ := mul_div_cancel₀ _ hd_pos.ne'
  have hint_eq : (-(maMindaConvexExtremal Φ (-ρ b)).re) -
      (-(maMindaConvexExtremal Φ (-ρ a)).re) =
      ∫ t in a..b, Real.exp (maMindaLogKernel Φ (-ρ t)).re * ρ' t := by
    have hcomp : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun s : ℝ ↦ -(maMindaConvexExtremal Φ (-ρ s)).re)
          (Real.exp (maMindaLogKernel Φ (-ρ t)).re * ρ' t) t := fun t ht ↦ by
      rw [Set.uIcc_of_le hab] at ht
      have ht_ioc : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ha0.trans_le ht.1, ht.2.trans hb1⟩
      have hρ_nn : 0 ≤ ρ t := by rw [hρ_eq]; exact norm_nonneg _
      have hρ_lt : ρ t < 1 := by
        rw [hρ_eq]; exact (hγ_norm_le t ⟨ht_ioc.1.le, ht_ioc.2⟩).trans_lt hr.2
      exact (hF_deriv (ρ t) ⟨by linarith, hρ_lt⟩).comp t (hρ_deriv t ht_ioc)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp
      (hI_cont.intervalIntegrable_of_Icc hab)).symm
  exact ⟨hI_cont, hI_le, hint_eq⟩

private lemma convex_geodesic_bounds {Φ f : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ)
    (hf : IsMaMindaConvex Φ f) {z : ℂ} {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hz : ‖z‖ = r) :
    ∃ (γ : ℝ → ℂ) (ρ ρ' : ℝ → ℝ),
      γ 0 = 0 ∧ γ 1 = z ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t‖ ≤ r) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, γ t ≠ 0 ∧ HasDerivAt ρ (ρ' t) t ∧
        |ρ' t| ≤ ‖f z‖ / ‖deriv f (γ t)‖) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ρ t = ‖γ t‖) ∧
      ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ 1 →
        ContinuousOn (fun t ↦ Real.exp (maMindaLogKernel Φ (-ρ t)).re * ρ' t) (Set.Icc a b) ∧
        (∀ t ∈ Set.Icc a b, Real.exp (maMindaLogKernel Φ (-ρ t)).re * ρ' t ≤ ‖f z‖) ∧
        (-(maMindaConvexExtremal Φ (-ρ b)).re) - (-(maMindaConvexExtremal Φ (-ρ a)).re) =
          ∫ t in a..b, Real.exp (maMindaLogKernel Φ (-ρ t)).re * ρ' t ∧
        -(maMindaConvexExtremal Φ (-ρ b)).re ≤ b * ‖f z‖ := by
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz.le.trans_lt hr.2)
  have hz0 : z ≠ 0 := norm_pos_iff.mp (hz.symm ▸ hr.1)
  have hS := hf.isSchlicht hΦ.isNormalizedCaratheodory
  have hfz0 : f z ≠ 0 := fun h0 ↦ hz0
    (hS.injOn hz_ball (mem_ball_self one_pos) (h0.trans hf.isNormalizedAnalytic.map_zero.symm))
  have hseg := segment_mem_image_ball_of_isMaMindaConvex hΦ hf hr hz
  let γ : ℝ → ℂ := fun t ↦ Function.invFunOn f (Metric.ball 0 1) ((t : ℂ) * f z)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.ball (0 : ℂ) 1 ∧ f (γ t) = (t : ℂ) * f z := by
    intro t ht
    have himg : (t : ℂ) * f z ∈ f '' Metric.ball 0 1 := by
      rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · exact ⟨z, hz_ball, by simp⟩
      · obtain ⟨w, hw, hfw⟩ := hseg t ⟨ht.1, ht1⟩
        exact ⟨w, ball_subset_ball hr.2.le hw, hfw⟩
    exact ⟨Function.invFunOn_mem himg, Function.invFunOn_eq himg⟩
  have hγ_norm_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t‖ ≤ r := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · have heq : γ 1 = z := hS.injOn (hγ_mem 1 ht).1 hz_ball (by simpa using (hγ_mem 1 ht).2)
      rw [heq, hz]
    · obtain ⟨w, hw, hfw⟩ := hseg t ⟨ht.1, ht1⟩
      have heq : γ t = w := hS.injOn (hγ_mem t ht).1 (ball_subset_ball hr.2.le hw)
        ((hγ_mem t ht).2.trans hfw.symm)
      rw [heq]; exact (mem_ball_zero_iff.mp hw).le
  have hγ0 : γ 0 = 0 := hS.injOn (hγ_mem 0 ⟨le_rfl, zero_le_one⟩).1 (mem_ball_self one_pos)
    (by rw [(hγ_mem 0 ⟨le_rfl, zero_le_one⟩).2, hf.isNormalizedAnalytic.map_zero]; simp)
  have hγ1 : γ 1 = z := hS.injOn (hγ_mem 1 ⟨zero_le_one, le_rfl⟩).1 hz_ball
    (by simpa using (hγ_mem 1 ⟨zero_le_one, le_rfl⟩).2)
  have hγ_ne : ∀ t ∈ Set.Ioc (0 : ℝ) 1, γ t ≠ 0 := fun t ht h0 ↦ by
    have h1 := (hγ_mem t ⟨ht.1.le, ht.2⟩).2
    rw [h0, hf.isNormalizedAnalytic.map_zero] at h1
    rcases mul_eq_zero.mp h1.symm with ht0 | hfz
    · exact ht.1.ne' (Complex.ofReal_eq_zero.mp ht0)
    · exact hfz0 hfz
  have hγ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (f z / deriv f (γ t)) t := fun t ht ↦ by
    have hmem := (hγ_mem t ht).1
    have hinv := TauCeti.hasDerivAt_invFunOn hf.isNormalizedAnalytic.differentiableOn isOpen_ball
      hS.injOn hmem
    have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * f z) (f z) t := by
      simpa using (hasDerivAt_id t).ofReal_comp.mul_const (f z)
    rw [(hγ_mem t ht).2] at hinv
    have hc := (hinv.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
    exact hc.congr_deriv (by simp [γ, smul_eq_mul, div_eq_mul_inv, mul_comm])
  let ρ : ℝ → ℝ := fun t ↦ ‖γ t‖
  let ρ' : ℝ → ℝ := fun t ↦ inner ℝ (γ t) (f z / deriv f (γ t)) / ‖γ t‖
  have hρ_deriv : ∀ t ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt ρ (ρ' t) t := fun t ht ↦ by
    have hne := hγ_ne t ht
    have hnorm_pos : 0 < ‖γ t‖ := norm_pos_iff.mpr hne
    have hsq := (hγ_deriv t ⟨ht.1.le, ht.2⟩).norm_sq
    have hrt := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hnorm_pos.ne')).comp t hsq
    dsimp only [Function.comp_def] at hrt
    have heq : (fun s : ℝ ↦ √(‖γ s‖ ^ 2)) = ρ := funext fun s ↦ Real.sqrt_sq (norm_nonneg (γ s))
    rw [heq, Real.sqrt_sq hnorm_pos.le] at hrt
    refine hrt.congr_deriv ?_
    dsimp only [ρ']; field_simp [hnorm_pos.ne']
  have hρ'_bound : ∀ t ∈ Set.Ioc (0 : ℝ) 1, |ρ' t| ≤ ‖f z‖ / ‖deriv f (γ t)‖ := fun t ht ↦ by
    have hnorm_pos : 0 < ‖γ t‖ := norm_pos_iff.mpr (hγ_ne t ht)
    dsimp only [ρ']
    rw [abs_div, abs_of_pos hnorm_pos, div_le_iff₀ hnorm_pos]
    calc |inner ℝ (γ t) (f z / deriv f (γ t))| ≤ ‖γ t‖ * ‖f z / deriv f (γ t)‖ :=
          abs_real_inner_le_norm _ _
      _ = (‖f z‖ / ‖deriv f (γ t)‖) * ‖γ t‖ := by rw [norm_div, mul_comm]
  have hF_deriv : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ -(maMindaConvexExtremal Φ (-s)).re)
        (Real.exp (maMindaLogKernel Φ (-x)).re) x := fun x hx ↦ by
    have hnx : -x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hk := (hasDerivAt_re' (hΦ.hasDerivAt_maMindaConvexExtremal
      (ofReal_mem_ball' hnx)).comp_ofReal).comp x (hasDerivAt_neg x)
    refine (hk.neg.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp [Function.comp_def, ofReal_neg])).congr_deriv ?_
    have hq : maMindaLogKernel Φ ((-x : ℝ) : ℂ) =
        ((maMindaLogKernel Φ ((-x : ℝ) : ℂ)).re : ℂ) :=
      Complex.ext rfl (hΦ.maMindaLogKernel_ofReal_im_eq_zero hnx)
    simp only [mul_one, mul_neg]
    conv_lhs => rw [hq, ← Complex.ofReal_exp, Complex.ofReal_re]
    rw [ofReal_neg]; ring
  refine ⟨γ, ρ, ρ', hγ0, hγ1, hγ_norm_le, fun t ht ↦ ⟨hγ_ne t ht, hρ_deriv t ht, hρ'_bound t ht⟩,
    fun _ _ ↦ rfl, fun a b ha0 hab hb1 ↦ ?_⟩
  obtain ⟨hI_cont, hI_le, hint_eq⟩ := geodesic_subinterval_props hΦ hf hr rfl hγ_mem hγ_norm_le
    hγ_ne hγ_deriv hρ_deriv rfl hρ'_bound hF_deriv ha0 hab hb1
  have hb_le : -(maMindaConvexExtremal Φ (-ρ b)).re ≤ b * ‖f z‖ := by
    have hsub_le : ∀ x : ℝ, x ∈ Set.Ioo 0 b →
        -(maMindaConvexExtremal Φ (-ρ b)).re - (-(maMindaConvexExtremal Φ (-ρ x)).re) ≤
          (b - x) * ‖f z‖ := fun x hx ↦ by
      obtain ⟨hC, hC_le, hint⟩ := geodesic_subinterval_props hΦ hf hr rfl hγ_mem hγ_norm_le
        hγ_ne hγ_deriv hρ_deriv rfl hρ'_bound hF_deriv hx.1 hx.2.le hb1
      rw [hint]
      have hmono := intervalIntegral.integral_mono_on (μ := volume) hx.2.le
        (hC.intervalIntegrable_of_Icc hx.2.le) (intervalIntegrable_const (μ := volume)) hC_le
      rwa [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hcont_F : ContinuousAt (fun x : ℝ ↦ -(maMindaConvexExtremal Φ (-ρ x)).re) 0 := by
      have hγ0_cont : ContinuousAt γ 0 := (hγ_deriv 0 ⟨le_rfl, zero_le_one⟩).continuousAt
      have hρ0_cont : ContinuousAt ρ 0 := hγ0_cont.norm
      have hk_cont : ContinuousAt (fun s : ℝ ↦ -(maMindaConvexExtremal Φ (-s)).re) (ρ 0) := by
        have hρ0_eq : ρ 0 = 0 := by dsimp [ρ]; rw [hγ0, norm_zero]
        rw [hρ0_eq]
        exact (hF_deriv 0 ⟨by norm_num, by norm_num⟩).continuousAt
      exact hk_cont.comp hρ0_cont
    have hlim_l : Tendsto (fun x : ℝ ↦ -(maMindaConvexExtremal Φ (-ρ b)).re -
        (-(maMindaConvexExtremal Φ (-ρ x)).re)) (𝓝[>] 0)
        (𝓝 (-(maMindaConvexExtremal Φ (-ρ b)).re)) := by
      have h0 : -(maMindaConvexExtremal Φ (-ρ 0)).re = 0 := by
        dsimp [ρ]; rw [hγ0, norm_zero, ofReal_zero, neg_zero, maMindaConvexExtremal_zero,
          zero_re, neg_zero]
      have hs : Tendsto (fun x : ℝ ↦ -(maMindaConvexExtremal Φ (-ρ b)).re -
          (-(maMindaConvexExtremal Φ (-ρ x)).re)) (𝓝[>] (0 : ℝ))
          (𝓝 (-(maMindaConvexExtremal Φ (-ρ b)).re - -(maMindaConvexExtremal Φ (-ρ 0)).re)) :=
        tendsto_const_nhds.sub (hcont_F.tendsto.mono_left nhdsWithin_le_nhds)
      rwa [h0, sub_zero] at hs
    have hlim_r : Tendsto (fun x : ℝ ↦ (b - x) * ‖f z‖) (𝓝[>] 0) (𝓝 (b * ‖f z‖)) := by
      have hs : Tendsto (fun x : ℝ ↦ (b - x) * ‖f z‖) (𝓝[>] (0 : ℝ)) (𝓝 ((b - 0) * ‖f z‖)) :=
        (tendsto_const_nhds.sub (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds)).mul_const _
      rwa [sub_zero] at hs
    exact le_of_tendsto_of_tendsto hlim_l hlim_r
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT (ha0.trans_le hab)) hsub_le)
  exact ⟨hI_cont, hI_le, hint_eq, hb_le⟩

/-- **Lemma 3.2(b) (Sharp convex growth bounds):** for `f ∈ IsMaMindaConvex Φ` and
`‖z‖ = r < 1`, `-(maMindaConvexExtremal Φ (-r)).re ≤ ‖f z‖ ≤ (maMindaConvexExtremal Φ r).re`. -/
theorem IsMaMindaConvex.norm_bounds {Φ f : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ)
    (hf : IsMaMindaConvex Φ f) {r : ℝ} (hr : r < 1) {z : ℂ} (hz : ‖z‖ = r) :
    -(maMindaConvexExtremal Φ (-r)).re ≤ ‖f z‖ ∧
      ‖f z‖ ≤ (maMindaConvexExtremal Φ r).re := by
  have hr0 : 0 ≤ r := hz ▸ norm_nonneg z
  refine ⟨?_, hf.norm_le_of_norm_le hΦ hr hz.le⟩
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · obtain rfl : z = 0 := norm_le_zero_iff.mp hz.le
    simp [hf.isNormalizedAnalytic.map_zero]
  obtain ⟨γ, ρ, _, _, hγ1, _, _, hρ_eq, hstep⟩ := convex_geodesic_bounds hΦ hf ⟨hr_pos, hr⟩ hz
  have h1 := (hstep 1 1 zero_lt_one le_rfl le_rfl).2.2.2
  rw [hρ_eq 1 ⟨zero_le_one, le_rfl⟩, hγ1, hz] at h1
  simpa only [one_mul] using h1

/-- **Lemma 3.2(c) (Derivative rotation rigidity for `IsMaMindaConvex`):** if
`f ∈ IsMaMindaConvex Φ` attains either distortion extremum at `z ∈ Metric.ball (0 : ℂ) 1 \ {0}`,
then `f` is a rotation of `maMindaConvexExtremal Φ`. -/
theorem IsMaMindaConvex.eqOn_rotation_of_norm_deriv_eq {Φ f : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ)
    (hf : IsMaMindaConvex Φ f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0)
    (heq : ‖deriv f z‖ = (deriv (maMindaConvexExtremal Φ) (-‖z‖)).re ∨
      ‖deriv f z‖ = (deriv (maMindaConvexExtremal Φ) ‖z‖).re) :
    ∃ θ : ℝ, Set.EqOn f (fun w ↦ Complex.exp (-(θ : ℂ) * I) *
      maMindaConvexExtremal Φ (Complex.exp ((θ : ℂ) * I) * w)) (Metric.ball 0 1) := by
  let r : ℝ := ‖z‖; have hr0 : 0 < r := norm_pos_iff.mpr hz0
  have hr1 : r < 1 := mem_ball_zero_iff.mp hz
  obtain ⟨ω, hω, hsub⟩ := isSubordinate_iff.mp
    (hf.deriv_isSubordinate_deriv_maMindaConvexExtremal hΦ)
  have hnorm_dz : ‖deriv f z‖ = Real.exp (maMindaLogKernel Φ (ω z)).re := by
    rw [hsub hz]; dsimp only [Function.comp_def]
    rw [(hΦ.hasDerivAt_maMindaConvexExtremal (hω.mapsTo hz)).deriv, Complex.norm_exp]
  have hq_eq : (maMindaLogKernel Φ (ω z)).re = (maMindaLogKernel Φ (-r)).re ∨
      (maMindaLogKernel Φ (ω z)).re = (maMindaLogKernel Φ r).re := by
    rcases heq with h | h
    · left
      rw [show -(r : ℂ) = ((-r : ℝ) : ℂ) from (ofReal_neg r).symm,
        deriv_maMindaConvexExtremal_ofReal hΦ ⟨by linarith, by linarith⟩, hnorm_dz] at h
      rw [← ofReal_neg r]
      exact Real.exp_injective h
    · right
      rw [deriv_maMindaConvexExtremal_ofReal hΦ ⟨by linarith, hr1⟩, hnorm_dz] at h
      exact Real.exp_injective h
  have hωz_norm : ‖ω z‖ = r := by
    rcases hq_eq with h | h
    · rw [(hΦ.eq_ofReal_of_re_maMindaLogKernel_eq hr0 hr1 (hω.norm_le_norm hz)).2 h, norm_neg,
        Complex.norm_real, Real.norm_of_nonneg hr0.le]
    · rw [(hΦ.eq_ofReal_of_re_maMindaLogKernel_eq hr0 hr1 (hω.norm_le_norm hz)).1 h,
        Complex.norm_real, Real.norm_of_nonneg hr0.le]
  obtain ⟨θ, hθ⟩ := eqOn_rotation_of_isSchwarzMap_norm_eq' hω hz hz0 hωz_norm
  let R : ℂ → ℂ := fun w ↦ Complex.exp (-(θ : ℂ) * I) *
    maMindaConvexExtremal Φ (Complex.exp ((θ : ℂ) * I) * w)
  have hR_mem : ∀ {w : ℂ}, w ∈ Metric.ball (0 : ℂ) 1 →
      Complex.exp ((θ : ℂ) * I) * w ∈ Metric.ball (0 : ℂ) 1 := fun hw ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact mem_ball_zero_iff.mp hw
  have hR_deriv : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt R (Complex.exp (maMindaLogKernel Φ (Complex.exp ((θ : ℂ) * I) * w))) w := by
    intro w hw
    have hk := hΦ.hasDerivAt_maMindaConvexExtremal (hR_mem hw)
    have hm : HasDerivAt (fun u : ℂ ↦ Complex.exp ((θ : ℂ) * I) * u)
        (Complex.exp ((θ : ℂ) * I)) w := by
      simpa using (hasDerivAt_id w).const_mul (Complex.exp ((θ : ℂ) * I))
    refine ((hk.comp w hm).const_mul (Complex.exp (-(θ : ℂ) * I))).congr_deriv ?_
    rw [mul_comm (Complex.exp (maMindaLogKernel Φ _)), ← mul_assoc, exp_neg_mul_exp', one_mul]
  have hd_diff : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasDerivAt (fun u ↦ f u - R u) 0 w := by
    intro w hw
    have hf_d := (hf.isNormalizedAnalytic.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds hw)).hasDerivAt
    refine (hf_d.sub (hR_deriv w hw)).congr_deriv ?_
    rw [sub_eq_zero, hsub hw]; dsimp only [Function.comp_def]
    rw [(hΦ.hasDerivAt_maMindaConvexExtremal (hω.mapsTo hw)).deriv, hθ hw]
  refine ⟨θ, fun w hw ↦ sub_eq_zero.mp ((isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected
    (fun u hu ↦ (hd_diff u hu).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ (hd_diff u hu).deriv) hw (mem_ball_self one_pos)).trans ?_)⟩
  simp [R, hf.isNormalizedAnalytic.map_zero]

/-- **Lemma 3.2(c) (Growth rotation rigidity for `IsMaMindaConvex`):** if `f ∈ IsMaMindaConvex Φ`
attains either growth extremum at `z ∈ Metric.ball (0 : ℂ) 1 \ {0}`, then `f` is a rotation of
`maMindaConvexExtremal Φ`. -/
theorem IsMaMindaConvex.eqOn_rotation_of_norm_eq {Φ f : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ)
    (hf : IsMaMindaConvex Φ f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0)
    (heq : ‖f z‖ = -(maMindaConvexExtremal Φ (-‖z‖)).re ∨
      ‖f z‖ = (maMindaConvexExtremal Φ ‖z‖).re) :
    ∃ θ : ℝ, Set.EqOn f (fun w ↦ Complex.exp (-(θ : ℂ) * I) *
      maMindaConvexExtremal Φ (Complex.exp ((θ : ℂ) * I) * w)) (Metric.ball 0 1) := by
  let r : ℝ := ‖z‖; have hr0 : 0 < r := norm_pos_iff.mpr hz0
  have hr1 : r < 1 := mem_ball_zero_iff.mp hz
  have hS := hf.isSchlicht hΦ.isNormalizedCaratheodory
  rcases heq with hlow | hup
  · obtain ⟨γ, ρ, ρ', _, hγ1, _, hγ_prop, hρ_eq, hstep⟩ :=
      convex_geodesic_bounds hΦ hf ⟨hr0, hr1⟩ rfl
    obtain ⟨hI_cont, hI_le, hint_eq, _⟩ := hstep (1 / 2) 1 (by norm_num) (by norm_num) le_rfl
    have hhalf_le := (hstep (1 / 2) (1 / 2) (by norm_num) le_rfl (by norm_num)).2.2.2
    have hr_ρ1 : ρ 1 = r := by rw [hρ_eq 1 ⟨zero_le_one, le_rfl⟩, hγ1]
    rw [hr_ρ1, ← hlow] at hint_eq
    have hdiff_le : ∫ t in (1 / 2 : ℝ)..1,
        (‖f z‖ - Real.exp (maMindaLogKernel Φ (-ρ t)).re * ρ' t) ≤ 0 := by
      have hint_const : ∫ _ in (1 / 2 : ℝ)..1, ‖f z‖ = (1 - 1 / 2) * ‖f z‖ := by
        simp [intervalIntegral.integral_const]
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        (hI_cont.intervalIntegrable_of_Icc (by norm_num)), hint_const, ← hint_eq]
      linarith
    have hdiff_ge : 0 ≤ ∫ t in (1 / 2 : ℝ)..1,
        (‖f z‖ - Real.exp (maMindaLogKernel Φ (-ρ t)).re * ρ' t) :=
      intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦ sub_nonneg.mpr (hI_le t ht)
    have hdiff_zero := le_antisymm hdiff_le hdiff_ge
    have hvanish := eq_zero_of_intervalIntegral_eq_zero_of_nonneg (by norm_num)
      (continuousOn_const.sub hI_cont) (fun t ht ↦ sub_nonneg.mpr (hI_le t ht)) hdiff_zero 1
      ⟨by norm_num, le_rfl⟩
    have hfz_pos : 0 < ‖f z‖ := norm_pos_iff.mpr fun h0 ↦ hz0
      (hS.injOn hz (mem_ball_self one_pos) (h0.trans hf.isNormalizedAnalytic.map_zero.symm))
    have hdz_pos : 0 < ‖deriv f z‖ := norm_pos_iff.mpr (hf.deriv_ne_zero hz)
    have hdz_ge : Real.exp (maMindaLogKernel Φ (-r)).re ≤ ‖deriv f z‖ := by
      have hb := (hf.norm_deriv_bounds hΦ hr1 (rfl : ‖z‖ = r)).1
      rw [show -(r : ℂ) = ((-r : ℝ) : ℂ) from (ofReal_neg r).symm,
        deriv_maMindaConvexExtremal_ofReal hΦ ⟨by linarith, by linarith⟩] at hb
      rwa [ofReal_neg] at hb
    have hρ1_bd := (hγ_prop 1 ⟨by norm_num, le_rfl⟩).2.2
    rw [hγ1] at hρ1_bd
    have hdz_le : ‖deriv f z‖ ≤ Real.exp (maMindaLogKernel Φ (-r)).re := by
      have heq1 : ‖f z‖ = Real.exp (maMindaLogKernel Φ (-r)).re * ρ' 1 := by
        change ‖f z‖ - Real.exp (maMindaLogKernel Φ (-ρ 1)).re * ρ' 1 = 0 at hvanish
        rw [hr_ρ1, sub_eq_zero] at hvanish; exact hvanish
      have hmul : ‖f z‖ ≤ Real.exp (maMindaLogKernel Φ (-r)).re * (‖f z‖ / ‖deriv f z‖) :=
        calc ‖f z‖ = Real.exp (maMindaLogKernel Φ (-r)).re * ρ' 1 := heq1
          _ ≤ Real.exp (maMindaLogKernel Φ (-r)).re * (‖f z‖ / ‖deriv f z‖) :=
              mul_le_mul_of_nonneg_left ((le_abs_self _).trans hρ1_bd) (Real.exp_pos _).le
      have hm2 := mul_le_mul_of_nonneg_right hmul hdz_pos.le
      rw [mul_assoc, div_mul_cancel₀ _ hdz_pos.ne'] at hm2
      exact le_of_mul_le_mul_right (by linarith) hfz_pos
    have hdz_eq : ‖deriv f z‖ = (deriv (maMindaConvexExtremal Φ) (-‖z‖)).re := by
      rw [show -(‖z‖ : ℂ) = ((-r : ℝ) : ℂ) from (ofReal_neg r).symm,
        deriv_maMindaConvexExtremal_ofReal hΦ ⟨by linarith, by linarith⟩, ofReal_neg]
      exact le_antisymm hdz_le hdz_ge
    exact hf.eqOn_rotation_of_norm_deriv_eq hΦ hz hz0 (Or.inl hdz_eq)
  · obtain ⟨hcont_f, hf_int, hcont_k, hk_int, hle_pt⟩ := radial_integral_setup hΦ hf hz hz0
    have hcont_n : ContinuousOn (fun s : ℝ ↦ r * ‖deriv f ((s : ℂ) * z)‖) (Set.Icc 0 1) := by
      change ContinuousOn (fun s : ℝ ↦ ‖z‖ * ‖deriv f ((s : ℂ) * z)‖) (Set.Icc 0 1)
      simpa only [← norm_mul] using hcont_f.norm
    have hnorm_le : ‖f z‖ ≤ ∫ t in (0 : ℝ)..1, r * ‖deriv f ((t : ℂ) * z)‖ := by
      rw [hf_int]; refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_eq ?_
      exact intervalIntegral.integral_congr fun t _ ↦ norm_mul z _
    have hmono_int : (∫ t in (0 : ℝ)..1, r * ‖deriv f ((t : ℂ) * z)‖) ≤
        ∫ t in (0 : ℝ)..1, r * Real.exp (maMindaLogKernel Φ ((t * r : ℝ) : ℂ)).re :=
      intervalIntegral.integral_mono_on zero_le_one (hcont_n.intervalIntegrable_of_Icc zero_le_one)
        (hcont_k.intervalIntegrable_of_Icc zero_le_one) hle_pt
    have hint_zero : ∫ t in (0 : ℝ)..1,
        (r * Real.exp (maMindaLogKernel Φ ((t * r : ℝ) : ℂ)).re -
          r * ‖deriv f ((t : ℂ) * z)‖) = 0 := by
      rw [intervalIntegral.integral_sub (hcont_k.intervalIntegrable_of_Icc zero_le_one)
        (hcont_n.intervalIntegrable_of_Icc zero_le_one), ← hk_int]; linarith
    have hvan := eq_zero_of_intervalIntegral_eq_zero_of_nonneg zero_lt_one (hcont_k.sub hcont_n)
      (fun t ht ↦ sub_nonneg.mpr (hle_pt t ht)) hint_zero 1 ⟨zero_le_one, le_rfl⟩
    change r * Real.exp (maMindaLogKernel Φ (((1 : ℝ) * r : ℝ) : ℂ)).re -
      r * ‖deriv f (((1 : ℝ) : ℂ) * z)‖ = 0 at hvan
    simp only [ofReal_one, one_mul, sub_eq_zero] at hvan
    have hdz_eq : ‖deriv f z‖ = (deriv (maMindaConvexExtremal Φ) ‖z‖).re := by
      rw [deriv_maMindaConvexExtremal_ofReal hΦ ⟨by linarith, hr1⟩]
      exact (mul_left_cancel₀ hr0.ne' hvan).symm
    exact hf.eqOn_rotation_of_norm_deriv_eq hΦ hz hz0 (Or.inr hdz_eq)

/-- **Lemma 3.2(c) (Rotation equality iff characterization for `IsMaMindaConvex`):** equality in
either growth bound holds at some nonzero `z ∈ Metric.ball 0 1` iff `f` is a rotation of
`maMindaConvexExtremal Φ`. -/
theorem IsMaMindaConvex.norm_eq_iff_rotation {Φ f : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ)
    (hf : IsMaMindaConvex Φ f) :
    (∃ z ∈ Metric.ball (0 : ℂ) 1 \ {0},
      ‖f z‖ = -(maMindaConvexExtremal Φ (-‖z‖)).re ∨
        ‖f z‖ = (maMindaConvexExtremal Φ ‖z‖).re) ↔
      ∃ θ : ℝ, Set.EqOn f (fun w ↦ Complex.exp (-(θ : ℂ) * I) *
        maMindaConvexExtremal Φ (Complex.exp ((θ : ℂ) * I) * w)) (Metric.ball 0 1) := by
  refine ⟨fun ⟨z, hz, heq⟩ ↦ hf.eqOn_rotation_of_norm_eq hΦ hz.1 hz.2 heq, fun ⟨θ, hθ⟩ ↦ ?_⟩
  obtain ⟨hz₀_mem, hz₀_norm, hrot⟩ := rotation_witness_half' θ
  refine ⟨_, hz₀_mem, Or.inr ?_⟩
  rw [hθ hz₀_mem.1, norm_mul, norm_exp_neg_ofReal_mul_I', one_mul, hrot, hz₀_norm]
  exact (hΦ.extremal_ofReal_signs (by norm_num) (by norm_num)).2.2.1

end ConvexGrowth

end Complex
