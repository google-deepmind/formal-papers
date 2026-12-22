module

public import PaperLib.Analysis.UnivalentFunctions.MaMindaGrowth

import PaperLib.Analysis.Complex.BoundarySchwarz.Interior
import PaperLib.Analysis.Complex.UnivalentDistortion.KoebeRadius
import PaperLib.Geometry.Euclidean.DirectionalCone
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected

/-!
# Ma–Minda Starlike Distortion, Boundary Limits, and Koebe Frontier Distances

Develops Lemma 3.4 of Ma–Minda (1992) and Koebe boundary-distance characterizations for Ma–Minda
convex and starlike functions on `Metric.ball (0 : ℂ) 1` under standard Lean axioms:

1. **Starlike distortion under circle extremals (Ma–Minda 1992, Lemma 3.4)**:
   strict real-axis monotonicity `IsMaMindaFunction.strictMonoOn_re_ofReal`, real-axis norm
   identity `IsMaMindaFunction.norm_ofReal_eq_re`, sharp derivative distortion
   `IsMaMindaStarlike.norm_deriv_bounds` (`h_Φ'(-r) ≤ |f'(z)| ≤ h_Φ'(r)`), and rotation rigidity
   `IsMaMindaStarlike.eqOn_rotation_of_norm_deriv_eq` / `.norm_deriv_eq_iff_rotation`.
2. **Boundary limits and Koebe frontier distances**:
   `Complex.negOneExtremalLimit` for `-g(-1) = lim_{r → 1⁻} (-Re g(-r))`, strict positivity and
   unit upper bound `(0, 1]` for `k_Φ` and `h_Φ`, universal lower frontier-distance bounds for
   `IsMaMindaConvex Φ` and `IsMaMindaStarlike Φ`, and exact frontier distances for `k_Φ` and `h_Φ`.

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

private lemma hasDerivAt_re_mmd {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ (f t).re) f'.re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf

private lemma ofReal_mem_ball_mmd {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx

private lemma norm_exp_neg_ofReal_mul_I_mmd (θ : ℝ) : ‖Complex.exp (-(θ : ℂ) * I)‖ = 1 := by
  rw [show -(θ : ℂ) * I = ((-θ : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma exp_neg_mul_exp_mmd (θ : ℝ) :
    Complex.exp (-(θ : ℂ) * I) * Complex.exp ((θ : ℂ) * I) = 1 := by
  rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]

private lemma rotation_witness_half_mmd (θ : ℝ) :
    let z₀ : ℂ := (1 / 2 : ℝ) * Complex.exp (-(θ : ℂ) * I)
    z₀ ∈ Metric.ball (0 : ℂ) 1 \ {0} ∧ ‖z₀‖ = 1 / 2 ∧
      Complex.exp ((θ : ℂ) * I) * z₀ = (1 / 2 : ℝ) := by
  intro z₀
  have hnorm : ‖z₀‖ = 1 / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      norm_exp_neg_ofReal_mul_I_mmd, mul_one]
  refine ⟨⟨mem_ball_zero_iff.mpr (by linarith), fun h0 ↦ by rw [h0, norm_zero] at hnorm; linarith⟩,
    hnorm, ?_⟩
  dsimp [z₀]
  rw [mul_left_comm, ← Complex.exp_add, show (θ : ℂ) * I + -(θ : ℂ) * I = 0 by ring,
    Complex.exp_zero, mul_one]

private lemma eqOn_rotation_of_isSchwarzMap_norm_eq_mmd {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) (hnorm : ‖ω z‖ = ‖z‖) :
    ∃ α : ℝ, Set.EqOn ω (fun w ↦ Complex.exp ((α : ℂ) * I) * w) (Metric.ball 0 1) := by
  by_cases hrot : PaperLib.Complex.IsDiscRotation ω
  · exact PaperLib.Complex.isDiscRotation_iff.mp hrot
  · exfalso; exact (PaperLib.Complex.norm_lt_norm_of_not_isDiscRotation hω hrot hz hz0).ne hnorm

private lemma eq_zero_of_intervalIntegral_eq_zero_mmd {φ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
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

private lemma maMindaConvexExtremal_ofReal_eq_integral_mmd {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ)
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
    refine (hasDerivAt_re_mmd (hΦ.hasDerivAt_maMindaConvexExtremal
      (ofReal_mem_ball_mmd (ht_mem t ht))).comp_ofReal).congr_deriv ?_
    conv_lhs => rw [hq, ← Complex.ofReal_exp, Complex.ofReal_re]
  have hcont : ContinuousOn (fun s : ℝ ↦ Real.exp (maMindaLogKernel Φ s).re) (Set.uIcc 0 x) :=
    Real.continuous_exp.comp_continuousOn (Complex.continuous_re.comp_continuousOn
      (hΦ.differentiableOn_maMindaLogKernel.continuousOn.comp Complex.continuous_ofReal.continuousOn
        fun s hs ↦ ofReal_mem_ball_mmd (ht_mem s hs)))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  simpa using hint.symm

/-! ### Lemma 3.4: Ma–Minda starlike distortion under circle extremals -/

section StarlikeDistortion

/-- Real-axis monotonicity of a Ma–Minda function: `x ↦ (Φ x).re` is strictly increasing on
`(-1, 1)`. -/
theorem IsMaMindaFunction.strictMonoOn_re_ofReal {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ) :
    StrictMonoOn (fun x : ℝ ↦ (Φ x).re) (Set.Ioo (-1 : ℝ) 1) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ (Φ x).re) (Set.Ioo (-1 : ℝ) 1) :=
    Complex.continuous_re.comp_continuousOn
      (hΦ.differentiableOn.continuousOn.comp Complex.continuous_ofReal.continuousOn
        fun _ hx ↦ ofReal_mem_ball_mmd hx)
  have hinj : Set.InjOn (fun x : ℝ ↦ (Φ x).re) (Set.Ioo (-1 : ℝ) 1) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hΦeq : Φ (x₁ : ℂ) = Φ (x₂ : ℂ) :=
      Complex.ext heq ((hΦ.ofReal_im_eq_zero hx₁).trans (hΦ.ofReal_im_eq_zero hx₂).symm)
    have h := congrArg Complex.re
      (hΦ.injOn (ofReal_mem_ball_mmd hx₁) (ofReal_mem_ball_mmd hx₂) hΦeq)
    simpa using h
  rcases hcont.strictMonoOn_of_injOn_Ioo (by norm_num : (-1 : ℝ) < 1) hinj with hmono | hanti
  · exact hmono
  · exfalso
    have hderiv : HasDerivAt (fun t : ℝ ↦ (Φ t).re) (deriv Φ 0).re 0 :=
      hasDerivAt_re_mmd (hΦ.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt.comp_ofReal
    have hlim : Tendsto (fun t : ℝ ↦ ((Φ t).re - (Φ 0).re) / t) (𝓝[>] 0)
        (𝓝 (deriv Φ 0).re) :=
      ((hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
        (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))).congr fun t ↦ by
          simp [slope_def_field]
    obtain ⟨t, ht_mem, ht_pos⟩ :=
      (Filter.Eventually.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))
        (hlim.eventually (lt_mem_nhds hΦ.deriv_zero_re_pos))).exists
    have hlt1 : (Φ 0).re < (Φ t).re := by
      have := mul_pos ht_pos ht_mem.1
      rw [div_mul_cancel₀ _ ht_mem.1.ne'] at this; linarith
    have hlt2 := hanti (by constructor <;> norm_num) ⟨by linarith [ht_mem.1], ht_mem.2⟩ ht_mem.1
    dsimp only at hlt2; simp only [ofReal_zero] at hlt2; linarith

/-- For a Ma–Minda function `Φ` and `x ∈ (-1, 1)`, `‖Φ x‖ = (Φ x).re`. -/
theorem IsMaMindaFunction.norm_ofReal_eq_re {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : ‖Φ x‖ = (Φ x).re := by
  have him := hΦ.ofReal_im_eq_zero hx
  have hre := hΦ.re_pos (ofReal_mem_ball_mmd hx)
  rw [show Φ x = ((Φ x).re : ℂ) from Complex.ext rfl him, Complex.norm_real,
    Real.norm_of_nonneg hre.le, Complex.ofReal_re]

private lemma deriv_maMindaStarlikeExtremal_ofReal {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ)
    {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (deriv (maMindaStarlikeExtremal Φ) x).re = Real.exp (maMindaLogKernel Φ x).re * (Φ x).re ∧
      ‖deriv (maMindaStarlikeExtremal Φ) x‖ = Real.exp (maMindaLogKernel Φ x).re * (Φ x).re := by
  have hx_b := ofReal_mem_ball_mmd hx
  have hq : maMindaLogKernel Φ x = ((maMindaLogKernel Φ x).re : ℂ) :=
    Complex.ext rfl (hΦ.maMindaLogKernel_ofReal_im_eq_zero hx)
  have hΦr : Φ x = ((Φ x).re : ℂ) := Complex.ext rfl (hΦ.ofReal_im_eq_zero hx)
  rw [(hΦ.hasDerivAt_maMindaStarlikeExtremal hx_b).deriv]
  have heq : Complex.exp (maMindaLogKernel Φ x) * Φ x =
      ((Real.exp (maMindaLogKernel Φ x).re * (Φ x).re : ℝ) : ℂ) := by
    conv_lhs => rw [hq, hΦr, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  rw [heq, Complex.ofReal_re, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hΦ.re_pos hx_b).le)]
  exact ⟨rfl, rfl⟩

/-- **Lemma 3.4 (Ma–Minda starlike distortion theorem):** assume `Φ` is a Ma–Minda function with
`‖Φ (-r)‖ ≤ ‖Φ w‖ ≤ ‖Φ r‖` on every circle `‖w‖ = r ∈ (0, 1)`. Then for `f ∈ IsMaMindaStarlike Φ`
and `‖z‖ = r < 1`,
`(deriv (maMindaStarlikeExtremal Φ) (-r)).re ≤ ‖deriv f z‖` and
`‖deriv f z‖ ≤ (deriv (maMindaStarlikeExtremal Φ) r).re`. -/
theorem IsMaMindaStarlike.norm_deriv_bounds {Φ f : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ)
    (hΦ_ext : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ w : ℂ, ‖w‖ = r → ‖Φ (-r)‖ ≤ ‖Φ w‖ ∧ ‖Φ w‖ ≤ ‖Φ r‖)
    (hf : IsMaMindaStarlike Φ f) {r : ℝ} (hr : r < 1) {z : ℂ} (hz : ‖z‖ = r) :
    (deriv (maMindaStarlikeExtremal Φ) (-r)).re ≤ ‖deriv f z‖ ∧
      ‖deriv f z‖ ≤ (deriv (maMindaStarlikeExtremal Φ) r).re := by
  have hr0 : 0 ≤ r := hz ▸ norm_nonneg z
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz.le.trans_lt hr)
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · obtain rfl : z = 0 := norm_le_zero_iff.mp hz.le
    simp [hf.isNormalizedAnalytic.deriv_zero,
      (hΦ.hasDerivAt_maMindaStarlikeExtremal (mem_ball_self one_pos)).deriv, hΦ.map_zero]
  obtain ⟨ω, hω, hω_eq⟩ := isSubordinate_iff.mp
    (hf.dslope_isSubordinate_dslope_maMindaStarlikeExtremal hΦ)
  obtain ⟨ψ, hψ, hψ_eq⟩ := isSubordinate_iff.mp hf.isSubordinate
  have hlog : logDerivNormalized f z = deriv f z / dslope f 0 z :=
    (hf.isSchlicht hΦ.isNormalizedCaratheodory).logDerivNormalized_eq_deriv_div_dslope hz_ball
  have hdz_eq : deriv f z = Complex.exp (maMindaLogKernel Φ (ω z)) * Φ (ψ z) := by
    have h1 := hψ_eq hz_ball; dsimp only [Function.comp_def] at h1
    rw [hlog, div_eq_iff (hf.dslope_ne_zero hz_ball)] at h1
    have h2 := hω_eq hz_ball; dsimp only [Function.comp_def] at h2
    rw [hΦ.dslope_maMindaStarlikeExtremal (hω.mapsTo hz_ball)] at h2
    rw [h1, h2, mul_comm]
  have hnorm_dz : ‖deriv f z‖ = Real.exp (maMindaLogKernel Φ (ω z)).re * ‖Φ (ψ z)‖ := by
    rw [hdz_eq, norm_mul, Complex.norm_exp]
  have hq_bd := hΦ.re_maMindaLogKernel_bounds hr0 hr ((hω.norm_le_norm hz_ball).trans hz.le)
  have hψ_norm_le : ‖ψ z‖ ≤ r := (hψ.norm_le_norm hz_ball).trans hz.le
  have hψ_lt1 : ‖ψ z‖ < 1 := hψ_norm_le.trans_lt hr
  have hm := hΦ.strictMonoOn_re_ofReal
  have hnr : -r ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hrm : r ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hr⟩
  have hΦ_lo : (Φ ((-r : ℝ) : ℂ)).re ≤ ‖Φ (ψ z)‖ := by
    rcases eq_or_ne (ψ z) 0 with hψ0 | hψ0
    · rw [hψ0, hΦ.map_zero, norm_one]
      simpa [hΦ.map_zero] using (hm hnr ⟨by norm_num, by norm_num⟩ (neg_lt_zero.mpr hr_pos)).le
    · have hρ0 : 0 < ‖ψ z‖ := norm_pos_iff.mpr hψ0
      have hc := (hΦ_ext ‖ψ z‖ ⟨hρ0, hψ_lt1⟩ (ψ z) rfl).1
      have hnρ : -‖ψ z‖ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
      rw [← Complex.ofReal_neg, hΦ.norm_ofReal_eq_re hnρ] at hc
      exact (hm.monotoneOn hnr hnρ (neg_le_neg hψ_norm_le)).trans hc
  have hΦ_hi : ‖Φ (ψ z)‖ ≤ (Φ r).re := by
    rcases eq_or_ne (ψ z) 0 with hψ0 | hψ0
    · rw [hψ0, hΦ.map_zero, norm_one]
      simpa [hΦ.map_zero] using (hm ⟨by norm_num, by norm_num⟩ hrm hr_pos).le
    · have hρ0 : 0 < ‖ψ z‖ := norm_pos_iff.mpr hψ0
      have hc := (hΦ_ext ‖ψ z‖ ⟨hρ0, hψ_lt1⟩ (ψ z) rfl).2
      rw [hΦ.norm_ofReal_eq_re ⟨by linarith, hψ_lt1⟩] at hc
      exact hc.trans (hm.monotoneOn ⟨by linarith, hψ_lt1⟩ hrm hψ_norm_le)
  have hΦ_nr_pos : 0 < (Φ ((-r : ℝ) : ℂ)).re := hΦ.re_pos (ofReal_mem_ball_mmd hnr)
  rw [show -(r : ℂ) = ((-r : ℝ) : ℂ) from (ofReal_neg r).symm,
    (deriv_maMindaStarlikeExtremal_ofReal hΦ hnr).1,
    (deriv_maMindaStarlikeExtremal_ofReal hΦ hrm).1, hnorm_dz]
  exact ⟨mul_le_mul (Real.exp_le_exp.mpr (by simpa [ofReal_neg] using hq_bd.1)) hΦ_lo
      hΦ_nr_pos.le (Real.exp_pos _).le,
    mul_le_mul (Real.exp_le_exp.mpr hq_bd.2) hΦ_hi (norm_nonneg _) (Real.exp_pos _).le⟩

/-- **Lemma 3.4 (Rotation rigidity for starlike distortion):** under the hypotheses of
`IsMaMindaStarlike.norm_deriv_bounds`, equality at any `z ∈ Metric.ball (0 : ℂ) 1 \ {0}` implies
`f` is a rotation of `maMindaStarlikeExtremal Φ`. -/
theorem IsMaMindaStarlike.eqOn_rotation_of_norm_deriv_eq {Φ f : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ)
    (hΦ_ext : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ w : ℂ, ‖w‖ = r → ‖Φ (-r)‖ ≤ ‖Φ w‖ ∧ ‖Φ w‖ ≤ ‖Φ r‖)
    (hf : IsMaMindaStarlike Φ f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0)
    (heq : ‖deriv f z‖ = (deriv (maMindaStarlikeExtremal Φ) (-‖z‖)).re ∨
      ‖deriv f z‖ = (deriv (maMindaStarlikeExtremal Φ) ‖z‖).re) :
    ∃ θ : ℝ, Set.EqOn f (fun w ↦ Complex.exp (-(θ : ℂ) * I) *
      maMindaStarlikeExtremal Φ (Complex.exp ((θ : ℂ) * I) * w)) (Metric.ball 0 1) := by
  let r : ℝ := ‖z‖; have hr0 : 0 < r := norm_pos_iff.mpr hz0
  have hr1 : r < 1 := mem_ball_zero_iff.mp hz
  obtain ⟨ω, hω, hω_eq⟩ := isSubordinate_iff.mp
    (hf.dslope_isSubordinate_dslope_maMindaStarlikeExtremal hΦ)
  obtain ⟨ψ, hψ, hψ_eq⟩ := isSubordinate_iff.mp hf.isSubordinate
  have hlog : logDerivNormalized f z = deriv f z / dslope f 0 z :=
    (hf.isSchlicht hΦ.isNormalizedCaratheodory).logDerivNormalized_eq_deriv_div_dslope hz
  have hnorm_dz : ‖deriv f z‖ = Real.exp (maMindaLogKernel Φ (ω z)).re * ‖Φ (ψ z)‖ := by
    have h1 := hψ_eq hz; dsimp only [Function.comp_def] at h1
    rw [hlog, div_eq_iff (hf.dslope_ne_zero hz)] at h1
    have h2 := hω_eq hz; dsimp only [Function.comp_def] at h2
    rw [hΦ.dslope_maMindaStarlikeExtremal (hω.mapsTo hz)] at h2
    rw [h1, h2, mul_comm, norm_mul, Complex.norm_exp]
  have hq_bd := hΦ.re_maMindaLogKernel_bounds hr0.le hr1 (hω.norm_le_norm hz)
  have hψ_norm_le : ‖ψ z‖ ≤ r := hψ.norm_le_norm hz
  have hψ_lt1 : ‖ψ z‖ < 1 := hψ_norm_le.trans_lt hr1
  have hm := hΦ.strictMonoOn_re_ofReal
  have hnr : -r ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hrm : r ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hr1⟩
  have hΦ_lo : (Φ ((-r : ℝ) : ℂ)).re ≤ ‖Φ (ψ z)‖ := by
    rcases eq_or_ne (ψ z) 0 with hψ0 | hψ0
    · rw [hψ0, hΦ.map_zero, norm_one]
      simpa [hΦ.map_zero] using (hm hnr ⟨by norm_num, by norm_num⟩ (neg_lt_zero.mpr hr0)).le
    · have hρ0 : 0 < ‖ψ z‖ := norm_pos_iff.mpr hψ0
      have hc := (hΦ_ext ‖ψ z‖ ⟨hρ0, hψ_lt1⟩ (ψ z) rfl).1
      have hnρ : -‖ψ z‖ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
      rw [← Complex.ofReal_neg, hΦ.norm_ofReal_eq_re hnρ] at hc
      exact (hm.monotoneOn hnr hnρ (neg_le_neg hψ_norm_le)).trans hc
  have hΦ_hi : ‖Φ (ψ z)‖ ≤ (Φ r).re := by
    rcases eq_or_ne (ψ z) 0 with hψ0 | hψ0
    · rw [hψ0, hΦ.map_zero, norm_one]
      simpa [hΦ.map_zero] using (hm ⟨by norm_num, by norm_num⟩ hrm hr0).le
    · have hρ0 : 0 < ‖ψ z‖ := norm_pos_iff.mpr hψ0
      have hc := (hΦ_ext ‖ψ z‖ ⟨hρ0, hψ_lt1⟩ (ψ z) rfl).2
      rw [hΦ.norm_ofReal_eq_re ⟨by linarith, hψ_lt1⟩] at hc
      exact hc.trans (hm.monotoneOn ⟨by linarith, hψ_lt1⟩ hrm hψ_norm_le)
  have hΦ_nr_pos : 0 < (Φ ((-r : ℝ) : ℂ)).re := hΦ.re_pos (ofReal_mem_ball_mmd hnr)
  have hω_norm_eq : ‖ω z‖ = r := by
    rcases heq with h | h
    · rw [show -(‖z‖ : ℂ) = ((-r : ℝ) : ℂ) from (ofReal_neg r).symm,
        (deriv_maMindaStarlikeExtremal_ofReal hΦ hnr).1, hnorm_dz] at h
      have hq_exp_le : Real.exp (maMindaLogKernel Φ ((-r : ℝ) : ℂ)).re ≤
          Real.exp (maMindaLogKernel Φ (ω z)).re :=
        Real.exp_le_exp.mpr (by simpa [ofReal_neg] using hq_bd.1)
      have hq_exp_ge : Real.exp (maMindaLogKernel Φ (ω z)).re ≤
          Real.exp (maMindaLogKernel Φ ((-r : ℝ) : ℂ)).re := by
        nlinarith [Real.exp_pos (maMindaLogKernel Φ (ω z)).re,
          Real.exp_pos (maMindaLogKernel Φ ((-r : ℝ) : ℂ)).re]
      have hq_eq : (maMindaLogKernel Φ (ω z)).re = (maMindaLogKernel Φ (-r)).re := by
        rw [← ofReal_neg r]
        exact Real.exp_injective (le_antisymm hq_exp_ge hq_exp_le)
      rw [(hΦ.eq_ofReal_of_re_maMindaLogKernel_eq hr0 hr1 (hω.norm_le_norm hz)).2 hq_eq, norm_neg,
        Complex.norm_real, Real.norm_of_nonneg hr0.le]
    · rw [(deriv_maMindaStarlikeExtremal_ofReal hΦ hrm).1, hnorm_dz] at h
      have hq_exp_le : Real.exp (maMindaLogKernel Φ (ω z)).re ≤
          Real.exp (maMindaLogKernel Φ r).re := Real.exp_le_exp.mpr hq_bd.2
      have hΦ_pos : 0 < ‖Φ (ψ z)‖ := hΦ_nr_pos.trans_le hΦ_lo
      have hq_exp_ge : Real.exp (maMindaLogKernel Φ r).re ≤
          Real.exp (maMindaLogKernel Φ (ω z)).re := by
        nlinarith [Real.exp_pos (maMindaLogKernel Φ (ω z)).re,
          Real.exp_pos (maMindaLogKernel Φ r).re]
      have hq_eq : (maMindaLogKernel Φ (ω z)).re = (maMindaLogKernel Φ r).re :=
        Real.exp_injective (le_antisymm hq_exp_le hq_exp_ge)
      rw [(hΦ.eq_ofReal_of_re_maMindaLogKernel_eq hr0 hr1 (hω.norm_le_norm hz)).1 hq_eq,
        Complex.norm_real, Real.norm_of_nonneg hr0.le]
  obtain ⟨θ, hθ⟩ := eqOn_rotation_of_isSchwarzMap_norm_eq_mmd hω hz hz0 hω_norm_eq
  refine ⟨θ, fun w hw ↦ ?_⟩
  rw [hf.isNormalizedAnalytic.eq_mul_dslope w, hω_eq hw]; dsimp only [Function.comp_def]
  rw [hΦ.dslope_maMindaStarlikeExtremal (hω.mapsTo hw), hθ hw, maMindaStarlikeExtremal_apply]
  dsimp only
  rw [← mul_assoc (Complex.exp (-(θ : ℂ) * I)), ← mul_assoc (Complex.exp (-(θ : ℂ) * I)),
    exp_neg_mul_exp_mmd, one_mul]

/-- **Lemma 3.4 (Rotation equality iff characterization for starlike distortion):** under the
circle extremal condition, distortion equality holds at some nonzero `z ∈ Metric.ball 0 1` iff
`f` is a rotation of `maMindaStarlikeExtremal Φ`. -/
theorem IsMaMindaStarlike.norm_deriv_eq_iff_rotation {Φ f : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ)
    (hΦ_ext : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ w : ℂ, ‖w‖ = r → ‖Φ (-r)‖ ≤ ‖Φ w‖ ∧ ‖Φ w‖ ≤ ‖Φ r‖)
    (hf : IsMaMindaStarlike Φ f) :
    (∃ z ∈ Metric.ball (0 : ℂ) 1 \ {0},
      ‖deriv f z‖ = (deriv (maMindaStarlikeExtremal Φ) (-‖z‖)).re ∨
        ‖deriv f z‖ = (deriv (maMindaStarlikeExtremal Φ) ‖z‖).re) ↔
      ∃ θ : ℝ, Set.EqOn f (fun w ↦ Complex.exp (-(θ : ℂ) * I) *
        maMindaStarlikeExtremal Φ (Complex.exp ((θ : ℂ) * I) * w)) (Metric.ball 0 1) := by
  refine ⟨fun ⟨z, hz, heq⟩ ↦ hf.eqOn_rotation_of_norm_deriv_eq hΦ hΦ_ext hz.1 hz.2 heq,
    fun ⟨θ, hθ⟩ ↦ ?_⟩
  obtain ⟨hz₀_mem, hz₀_norm, hrot⟩ := rotation_witness_half_mmd θ
  refine ⟨_, hz₀_mem, Or.inr ?_⟩
  have hderiv : deriv f ((1 / 2 : ℝ) * Complex.exp (-(θ : ℂ) * I)) =
      deriv (maMindaStarlikeExtremal Φ) (1 / 2 : ℝ) := by
    have hev : f =ᶠ[𝓝 ((1 / 2 : ℝ) * Complex.exp (-(θ : ℂ) * I))]
        fun w ↦ Complex.exp (-(θ : ℂ) * I) *
          maMindaStarlikeExtremal Φ (Complex.exp ((θ : ℂ) * I) * w) :=
      hθ.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz₀_mem.1)
    have hmem : Complex.exp ((θ : ℂ) * I) * ((1 / 2 : ℝ) * Complex.exp (-(θ : ℂ) * I)) ∈
        Metric.ball (0 : ℂ) 1 := by
      rw [hrot]; exact ofReal_mem_ball_mmd ⟨by norm_num, by norm_num⟩
    have hd := (hΦ.hasDerivAt_maMindaStarlikeExtremal hmem).comp
      ((1 / 2 : ℝ) * Complex.exp (-(θ : ℂ) * I))
      (by simpa using (hasDerivAt_id _).const_mul (Complex.exp ((θ : ℂ) * I)))
    have hhd := (hd.const_mul (Complex.exp (-(θ : ℂ) * I))).deriv
    dsimp only [Function.comp_def] at hhd
    rw [hev.deriv_eq, hhd, hrot]
    calc Complex.exp (-(θ : ℂ) * I) * (Complex.exp (maMindaLogKernel Φ ((1 / 2 : ℝ) : ℂ)) *
          Φ ((1 / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I))
        = (Complex.exp (-(θ : ℂ) * I) * Complex.exp ((θ : ℂ) * I)) *
            (Complex.exp (maMindaLogKernel Φ ((1 / 2 : ℝ) : ℂ)) * Φ ((1 / 2 : ℝ) : ℂ)) := by ring
      _ = deriv (maMindaStarlikeExtremal Φ) (1 / 2 : ℝ) := by
          rw [exp_neg_mul_exp_mmd, one_mul, (hΦ.hasDerivAt_maMindaStarlikeExtremal
            (ofReal_mem_ball_mmd ⟨by norm_num, by norm_num⟩)).deriv]
  rw [hderiv, hz₀_norm]
  exact (deriv_maMindaStarlikeExtremal_ofReal hΦ ⟨by norm_num, by norm_num⟩).2.trans
    (deriv_maMindaStarlikeExtremal_ofReal hΦ ⟨by norm_num, by norm_num⟩).1.symm

end StarlikeDistortion

/-! ### Boundary limits and Koebe frontier-distance bounds -/

section BoundaryLimitsAndFrontier

/-- The boundary limit $-g(-1) = \lim_{r \to 1^-} (-\mathrm{Re}\,g(-r))$ along the negative real
axis of `Metric.ball (0 : ℂ) 1`. -/
noncomputable def negOneExtremalLimit (g : ℂ → ℂ) : ℝ :=
  limUnder (𝓝[<] (1 : ℝ)) fun r : ℝ ↦ -(g (-r)).re

/-- Definitional formula for `Complex.negOneExtremalLimit`. -/
theorem negOneExtremalLimit_def (g : ℂ → ℂ) :
    negOneExtremalLimit g = limUnder (𝓝[<] (1 : ℝ)) fun r : ℝ ↦ -(g (-r)).re := by
  rw [negOneExtremalLimit]

private lemma tendsto_of_strictMonoOn_bddAbove_Ico {F : ℝ → ℝ}
    (hmono : StrictMonoOn F (Set.Ico (0 : ℝ) 1)) (hbdd : ∀ r ∈ Set.Ico (0 : ℝ) 1, F r ≤ 1) :
    Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 (sSup (F '' Set.Ico (0 : ℝ) 1))) := by
  let L : ℝ := sSup (F '' Set.Ico (0 : ℝ) 1)
  have hne : (F '' Set.Ico (0 : ℝ) 1).Nonempty := ⟨F 0, 0, ⟨le_rfl, zero_lt_one⟩, rfl⟩
  have hB : BddAbove (F '' Set.Ico (0 : ℝ) 1) := by
    refine ⟨1, ?_⟩; rintro _ ⟨r, hr, rfl⟩; exact hbdd r hr
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨y, ⟨r₀, hr₀, rfl⟩, hr₀_gt⟩ := (lt_csSup_iff hB hne).mp (sub_lt_self L hε)
  refine Filter.eventually_of_mem (Ioo_mem_nhdsLT hr₀.2) fun r hr ↦ ?_
  have hr_ico : r ∈ Set.Ico (0 : ℝ) 1 := ⟨hr₀.1.trans hr.1.le, hr.2⟩
  have h1 : F r₀ < F r := hmono hr₀ hr_ico hr.1
  have h2 : F r ≤ L := le_csSup hB ⟨r, hr_ico, rfl⟩
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma re_maMindaLogKernel_neg_lt_zero {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) : (maMindaLogKernel Φ (-r)).re < 0 := by
  have hm := hΦ.strictMonoOn_re_maMindaLogKernel_ofReal
  have h1 := hm ⟨by linarith [hr.2], by linarith [hr.1]⟩ ⟨by norm_num, by norm_num⟩
    (neg_lt_zero.mpr hr.1)
  simpa [ofReal_neg] using h1

private lemma neg_maMindaConvexExtremal_strictMonoOn_and_lt {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ) :
    StrictMonoOn (fun r : ℝ ↦ -(maMindaConvexExtremal Φ (-r)).re) (Set.Ico (0 : ℝ) 1) ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) 1, -(maMindaConvexExtremal Φ (-r)).re < r) ∧
      ∀ r ∈ Set.Ico (0 : ℝ) 1, -(maMindaConvexExtremal Φ (-r)).re ≤ 1 := by
  have hm := hΦ.strictMonoOn_re_maMindaConvexExtremal_ofReal
  have hmono : StrictMonoOn (fun r : ℝ ↦ -(maMindaConvexExtremal Φ (-r)).re) (Set.Ico (0 : ℝ) 1) :=
    fun r₁ hr₁ r₂ hr₂ hlt ↦ by
      dsimp only; rw [← ofReal_neg r₁, ← ofReal_neg r₂]; simp only [neg_lt_neg_iff]
      exact hm ⟨by linarith [hr₂.2], by linarith [hr₂.1]⟩
        ⟨by linarith [hr₁.2], by linarith [hr₁.1]⟩ (neg_lt_neg hlt)
  have hlt_r : ∀ r ∈ Set.Ioo (0 : ℝ) 1, -(maMindaConvexExtremal Φ (-r)).re < r := fun r hr ↦ by
    have hnr : -r ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hint := maMindaConvexExtremal_ofReal_eq_integral_mmd hΦ hnr
    rw [ofReal_neg] at hint
    have hpos_int : -(maMindaConvexExtremal Φ (-r)).re =
        ∫ t in (-r)..0, Real.exp (maMindaLogKernel Φ t).re := by
      rw [hint, intervalIntegral.integral_symm]; ring
    have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (maMindaLogKernel Φ t).re) (Set.Icc (-r) 0) :=
      Real.continuous_exp.comp_continuousOn (Complex.continuous_re.comp_continuousOn
        (hΦ.differentiableOn_maMindaLogKernel.continuousOn.comp
          Complex.continuous_ofReal.continuousOn
          fun t ht ↦ ofReal_mem_ball_mmd ⟨by linarith [ht.1, hr.2], by linarith [ht.2]⟩))
    have hle1 : ∀ t ∈ Set.Icc (-r) 0, Real.exp (maMindaLogKernel Φ t).re ≤ 1 := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.2 with rfl | ht0
      · simp
      · exact (Real.exp_lt_one_iff.mpr (by
          simpa using re_maMindaLogKernel_neg_lt_zero hΦ
            ⟨neg_pos.mpr ht0, by linarith [ht.1, hr.2]⟩)).le
    have hstrict : ∫ t in (-r)..0, (1 - Real.exp (maMindaLogKernel Φ t).re) ≠ 0 := fun h0 ↦ by
      have hvan := eq_zero_of_intervalIntegral_eq_zero_mmd (neg_lt_zero.mpr hr.1)
        (continuousOn_const.sub hcont) (fun t ht ↦ sub_nonneg.mpr (hle1 t ht)) h0 (-r)
        ⟨le_rfl, (neg_lt_zero.mpr hr.1).le⟩
      have hlt := Real.exp_lt_one_iff.mpr (re_maMindaLogKernel_neg_lt_zero hΦ hr)
      simp only [Pi.sub_apply, ofReal_neg] at hvan; linarith
    have hconst : ∫ _ in (-r)..0, (1 : ℝ) = r := by simp [intervalIntegral.integral_const]
    have hle_int : -(maMindaConvexExtremal Φ (-r)).re ≤ r := by
      conv_lhs => rw [hpos_int]
      conv_rhs => rw [← hconst]
      exact intervalIntegral.integral_mono_on (neg_lt_zero.mpr hr.1).le
        (hcont.intervalIntegrable_of_Icc (neg_lt_zero.mpr hr.1).le) intervalIntegrable_const hle1
    refine lt_of_le_of_ne hle_int fun heq ↦ hstrict ?_
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (hcont.intervalIntegrable_of_Icc (neg_lt_zero.mpr hr.1).le), hconst, ← hpos_int, heq,
      sub_self]
  refine ⟨hmono, hlt_r, fun r hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · simp
  · exact ((hlt_r r ⟨hr0, hr.2⟩).trans hr.2).le

private lemma strictMonoOn_re_maMindaStarlikeExtremal_ofReal {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) :
    StrictMonoOn (fun x : ℝ ↦ (maMindaStarlikeExtremal Φ x).re) (Set.Ioo (-1 : ℝ) 1) := by
  have hderiv : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (maMindaStarlikeExtremal Φ t).re)
        (Real.exp (maMindaLogKernel Φ x).re * (Φ x).re) x := fun x hx ↦ by
    have hq : maMindaLogKernel Φ x = ((maMindaLogKernel Φ x).re : ℂ) :=
      Complex.ext rfl (hΦ.maMindaLogKernel_ofReal_im_eq_zero hx)
    have hΦr : Φ x = ((Φ x).re : ℂ) := Complex.ext rfl (hΦ.ofReal_im_eq_zero hx)
    refine (hasDerivAt_re_mmd (hΦ.hasDerivAt_maMindaStarlikeExtremal
      (ofReal_mem_ball_mmd hx)).comp_ofReal).congr_deriv ?_
    conv_lhs => rw [hq, hΦr, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  refine strictMonoOn_of_deriv_pos (convex_Ioo (-1 : ℝ) 1)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioo] at hx; rw [(hderiv x hx).deriv]
  exact mul_pos (Real.exp_pos _) (hΦ.re_pos (ofReal_mem_ball_mmd hx))

private lemma neg_maMindaStarlikeExtremal_strictMonoOn_and_lt {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) :
    StrictMonoOn (fun r : ℝ ↦ -(maMindaStarlikeExtremal Φ (-r)).re) (Set.Ico (0 : ℝ) 1) ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) 1, -(maMindaStarlikeExtremal Φ (-r)).re < r) ∧
      ∀ r ∈ Set.Ico (0 : ℝ) 1, -(maMindaStarlikeExtremal Φ (-r)).re ≤ 1 := by
  have hm := strictMonoOn_re_maMindaStarlikeExtremal_ofReal hΦ
  have hmono :
      StrictMonoOn (fun r : ℝ ↦ -(maMindaStarlikeExtremal Φ (-r)).re) (Set.Ico (0 : ℝ) 1) :=
    fun r₁ hr₁ r₂ hr₂ hlt ↦ by
      dsimp only; rw [← ofReal_neg r₁, ← ofReal_neg r₂]; simp only [neg_lt_neg_iff]
      exact hm ⟨by linarith [hr₂.2], by linarith [hr₂.1]⟩
        ⟨by linarith [hr₁.2], by linarith [hr₁.1]⟩ (neg_lt_neg hlt)
  have hlt_r : ∀ r ∈ Set.Ioo (0 : ℝ) 1, -(maMindaStarlikeExtremal Φ (-r)).re < r := fun r hr ↦ by
    have hnr : -r ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩
    have hof := hΦ.maMindaStarlikeExtremal_ofReal hnr
    rw [ofReal_neg] at hof
    rw [hof, Complex.ofReal_re, neg_mul, neg_neg]
    have hexp : Real.exp (maMindaLogKernel Φ (-r)).re < 1 :=
      Real.exp_lt_one_iff.mpr (re_maMindaLogKernel_neg_lt_zero hΦ hr)
    exact (mul_lt_mul_of_pos_left hexp hr.1).trans_eq (mul_one r)
  refine ⟨hmono, hlt_r, fun r hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · simp
  · exact ((hlt_r r ⟨hr0, hr.2⟩).trans hr.2).le

/-- Boundary limit `-k_Φ(-1)`: as `r → 1⁻`, `-(maMindaConvexExtremal Φ (-r)).re` converges to
`negOneExtremalLimit (maMindaConvexExtremal Φ)`. -/
theorem IsMaMindaFunction.tendsto_negOneExtremalLimit_maMindaConvexExtremal {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) :
    Tendsto (fun r : ℝ ↦ -(maMindaConvexExtremal Φ (-r)).re) (𝓝[<] (1 : ℝ))
      (𝓝 (negOneExtremalLimit (maMindaConvexExtremal Φ))) := by
  obtain ⟨hmono, _, hbdd⟩ := neg_maMindaConvexExtremal_strictMonoOn_and_lt hΦ
  have ht := tendsto_of_strictMonoOn_bddAbove_Ico hmono hbdd
  rwa [negOneExtremalLimit_def, ht.limUnder_eq]

/-- Boundary limit `-h_Φ(-1)`: as `r → 1⁻`, `-(maMindaStarlikeExtremal Φ (-r)).re` converges to
`negOneExtremalLimit (maMindaStarlikeExtremal Φ)`. -/
theorem IsMaMindaFunction.tendsto_negOneExtremalLimit_maMindaStarlikeExtremal {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) :
    Tendsto (fun r : ℝ ↦ -(maMindaStarlikeExtremal Φ (-r)).re) (𝓝[<] (1 : ℝ))
      (𝓝 (negOneExtremalLimit (maMindaStarlikeExtremal Φ))) := by
  obtain ⟨hmono, _, hbdd⟩ := neg_maMindaStarlikeExtremal_strictMonoOn_and_lt hΦ
  have ht := tendsto_of_strictMonoOn_bddAbove_Ico hmono hbdd
  rwa [negOneExtremalLimit_def, ht.limUnder_eq]

/-- Strict positivity and unit upper bound for `-k_Φ(-1)`:
`0 < negOneExtremalLimit (maMindaConvexExtremal Φ) ≤ 1`, and `-(k_Φ (-r)).re < -k_Φ(-1)` for
`r ∈ [0, 1)`. -/
theorem IsMaMindaFunction.negOneExtremalLimit_maMindaConvexExtremal_bounds {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) :
    0 < negOneExtremalLimit (maMindaConvexExtremal Φ) ∧
      negOneExtremalLimit (maMindaConvexExtremal Φ) ≤ 1 ∧
      ∀ r ∈ Set.Ico (0 : ℝ) 1,
        -(maMindaConvexExtremal Φ (-r)).re < negOneExtremalLimit (maMindaConvexExtremal Φ) := by
  obtain ⟨hmono, _, hbdd⟩ := neg_maMindaConvexExtremal_strictMonoOn_and_lt hΦ
  have ht := hΦ.tendsto_negOneExtremalLimit_maMindaConvexExtremal
  have hlt : ∀ r ∈ Set.Ico (0 : ℝ) 1,
      -(maMindaConvexExtremal Φ (-r)).re < negOneExtremalLimit (maMindaConvexExtremal Φ) := by
    intro r hr
    let r₁ : ℝ := (r + 1) / 2
    have hr₁_mem : r₁ ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨by dsimp [r₁]; linarith [hr.1], by dsimp [r₁]; linarith [hr.2]⟩
    have h1 : -(maMindaConvexExtremal Φ (-r)).re < -(maMindaConvexExtremal Φ (-r₁)).re :=
      hmono hr hr₁_mem (by dsimp [r₁]; linarith [hr.2])
    have h2 : -(maMindaConvexExtremal Φ (-r₁)).re ≤
        negOneExtremalLimit (maMindaConvexExtremal Φ) :=
      ge_of_tendsto ht (Filter.eventually_of_mem (Ioo_mem_nhdsLT hr₁_mem.2) fun s hs ↦
        (hmono hr₁_mem ⟨hr₁_mem.1.trans hs.1.le, hs.2⟩ hs.1).le)
    exact lt_of_lt_of_le h1 h2
  have h0 := hlt 0 ⟨le_rfl, zero_lt_one⟩
  simp only [neg_zero, ofReal_zero, maMindaConvexExtremal_zero, zero_re] at h0
  have hle1 : negOneExtremalLimit (maMindaConvexExtremal Φ) ≤ 1 :=
    le_of_tendsto ht (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one)
      fun s hs ↦ hbdd s ⟨hs.1.le, hs.2⟩)
  exact ⟨h0, hle1, hlt⟩

/-- Strict positivity and unit upper bound for `-h_Φ(-1)`:
`0 < negOneExtremalLimit (maMindaStarlikeExtremal Φ) ≤ 1`, and `-(h_Φ (-r)).re < -h_Φ(-1)` for
`r ∈ [0, 1)`. -/
theorem IsMaMindaFunction.negOneExtremalLimit_maMindaStarlikeExtremal_bounds {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) :
    0 < negOneExtremalLimit (maMindaStarlikeExtremal Φ) ∧
      negOneExtremalLimit (maMindaStarlikeExtremal Φ) ≤ 1 ∧
      ∀ r ∈ Set.Ico (0 : ℝ) 1,
        -(maMindaStarlikeExtremal Φ (-r)).re <
          negOneExtremalLimit (maMindaStarlikeExtremal Φ) := by
  obtain ⟨hmono, _, hbdd⟩ := neg_maMindaStarlikeExtremal_strictMonoOn_and_lt hΦ
  have ht := hΦ.tendsto_negOneExtremalLimit_maMindaStarlikeExtremal
  have hlt : ∀ r ∈ Set.Ico (0 : ℝ) 1,
      -(maMindaStarlikeExtremal Φ (-r)).re <
        negOneExtremalLimit (maMindaStarlikeExtremal Φ) := by
    intro r hr
    let r₁ : ℝ := (r + 1) / 2
    have hr₁_mem : r₁ ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨by dsimp [r₁]; linarith [hr.1], by dsimp [r₁]; linarith [hr.2]⟩
    have h1 : -(maMindaStarlikeExtremal Φ (-r)).re < -(maMindaStarlikeExtremal Φ (-r₁)).re :=
      hmono hr hr₁_mem (by dsimp [r₁]; linarith [hr.2])
    have h2 : -(maMindaStarlikeExtremal Φ (-r₁)).re ≤
        negOneExtremalLimit (maMindaStarlikeExtremal Φ) :=
      ge_of_tendsto ht (Filter.eventually_of_mem (Ioo_mem_nhdsLT hr₁_mem.2) fun s hs ↦
        (hmono hr₁_mem ⟨hr₁_mem.1.trans hs.1.le, hs.2⟩ hs.1).le)
    exact lt_of_lt_of_le h1 h2
  have h0 := hlt 0 ⟨le_rfl, zero_lt_one⟩
  simp only [neg_zero, ofReal_zero, maMindaStarlikeExtremal_zero, zero_re] at h0
  have hle1 : negOneExtremalLimit (maMindaStarlikeExtremal Φ) ≤ 1 :=
    le_of_tendsto ht (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one)
      fun s hs ↦ hbdd s ⟨hs.1.le, hs.2⟩)
  exact ⟨h0, hle1, hlt⟩

private lemma norm_le_of_notMem_image_of_schlicht_lower {f : ℂ → ℂ} (hf : IsSchlicht f) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) {m : ℝ} (hlow : ∀ z : ℂ, ‖z‖ = r → m ≤ ‖f z‖) {w : ℂ}
    (hw : w ∉ f '' Metric.ball 0 1) : m ≤ ‖w‖ := by
  let V : Set ℂ := f '' Metric.ball 0 r
  have hV_open : IsOpen V := TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball
    (hf.differentiableOn.mono (ball_subset_ball hr.2.le))
    (hf.injOn.mono (ball_subset_ball hr.2.le))
  have h0_V : (0 : ℂ) ∈ V := ⟨0, mem_ball_self hr.1, hf.map_zero⟩
  have hw_V : w ∉ V := fun ⟨z, hz, hfz⟩ ↦ hw ⟨z, ball_subset_ball hr.2.le hz, hfz⟩
  obtain ⟨t, ht, hfr⟩ := EuclideanGeometry.exists_mem_Icc_line_mem_frontier h0_V hw_V
  have hw₀ : (1 - t) • (0 : ℂ) + t • w = (t : ℂ) * w := by simp [Complex.real_smul]
  rw [hw₀] at hfr
  have hcl_sub : closure V ⊆ f '' Metric.closedBall 0 r := by
    have hcomp : IsClosed (f '' Metric.closedBall 0 r) :=
      ((isCompact_closedBall (0 : ℂ) r).image_of_continuousOn
        (hf.differentiableOn.continuousOn.mono (closedBall_subset_ball hr.2))).isClosed
    exact closure_minimal (image_mono ball_subset_closedBall) hcomp
  rw [hV_open.frontier_eq] at hfr
  obtain ⟨z, hz_cl, hfz⟩ := hcl_sub hfr.1
  have hz_norm : ‖z‖ = r := by
    refine le_antisymm (mem_closedBall_zero_iff.mp hz_cl) (not_lt.mp fun hlt ↦ hfr.2 ?_)
    exact ⟨z, mem_ball_zero_iff.mpr hlt, hfz⟩
  calc m ≤ ‖f z‖ := hlow z hz_norm
    _ = ‖(t : ℂ) * w‖ := by rw [hfz]
    _ = t * ‖w‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w)
    _ = ‖w‖ := one_mul _

/-- **Koebe frontier distance lower bound for `IsMaMindaConvex Φ`:** every `f ∈ IsMaMindaConvex Φ`
satisfies `negOneExtremalLimit (maMindaConvexExtremal Φ) ≤
Metric.infDist (f 0) (frontier (f '' Metric.ball 0 1))`. -/
theorem IsMaMindaConvex.negOneExtremalLimit_le_infDist_frontier {Φ f : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) (hf : IsMaMindaConvex Φ f) :
    negOneExtremalLimit (maMindaConvexExtremal Φ) ≤
      Metric.infDist (f 0) (frontier (f '' Metric.ball 0 1)) := by
  have hS : IsSchlicht f := hf.isSchlicht hΦ.isNormalizedCaratheodory
  have hf0 : f 0 ∈ f '' Metric.ball (0 : ℂ) 1 := ⟨0, mem_ball_self one_pos, rfl⟩
  rw [EuclideanGeometry.infDist_frontier_eq_infDist_compl hf0]
  refine (Metric.le_infDist (nonempty_compl_image_ball_of_isSchlicht hS)).mpr fun w hw ↦ ?_
  have hw_le : ∀ r ∈ Set.Ioo (0 : ℝ) 1, -(maMindaConvexExtremal Φ (-r)).re ≤ dist (f 0) w :=
    fun r hr ↦ by
      rw [hf.isNormalizedAnalytic.map_zero, dist_zero_left]
      exact norm_le_of_notMem_image_of_schlicht_lower hS hr
        (fun z hz ↦ (hf.norm_bounds hΦ hr.2 hz).1) hw
  exact le_of_tendsto hΦ.tendsto_negOneExtremalLimit_maMindaConvexExtremal
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hw_le)

/-- **Koebe frontier distance lower bound for `IsMaMindaStarlike Φ`:** every
`f ∈ IsMaMindaStarlike Φ` satisfies `negOneExtremalLimit (maMindaStarlikeExtremal Φ) ≤
Metric.infDist (f 0) (frontier (f '' Metric.ball 0 1))`. -/
theorem IsMaMindaStarlike.negOneExtremalLimit_le_infDist_frontier {Φ f : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) (hf : IsMaMindaStarlike Φ f) :
    negOneExtremalLimit (maMindaStarlikeExtremal Φ) ≤
      Metric.infDist (f 0) (frontier (f '' Metric.ball 0 1)) := by
  have hS : IsSchlicht f := hf.isSchlicht hΦ.isNormalizedCaratheodory
  have hf0 : f 0 ∈ f '' Metric.ball (0 : ℂ) 1 := ⟨0, mem_ball_self one_pos, rfl⟩
  rw [EuclideanGeometry.infDist_frontier_eq_infDist_compl hf0]
  refine (Metric.le_infDist (nonempty_compl_image_ball_of_isSchlicht hS)).mpr fun w hw ↦ ?_
  have hw_le : ∀ r ∈ Set.Ioo (0 : ℝ) 1, -(maMindaStarlikeExtremal Φ (-r)).re ≤ dist (f 0) w :=
    fun r hr ↦ by
      rw [hf.isNormalizedAnalytic.map_zero, dist_zero_left]
      exact norm_le_of_notMem_image_of_schlicht_lower hS hr
        (fun z hz ↦ (hf.norm_bounds hΦ hr.2 hz).1) hw
  exact le_of_tendsto hΦ.tendsto_negOneExtremalLimit_maMindaStarlikeExtremal
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hw_le)

/-- Exact frontier distance for `maMindaConvexExtremal Φ`:
`Metric.infDist (k_Φ 0) (frontier (k_Φ '' Metric.ball 0 1)) = negOneExtremalLimit k_Φ`. -/
theorem IsMaMindaFunction.infDist_frontier_maMindaConvexExtremal {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) :
    Metric.infDist (maMindaConvexExtremal Φ 0)
        (frontier (maMindaConvexExtremal Φ '' Metric.ball 0 1)) =
      negOneExtremalLimit (maMindaConvexExtremal Φ) := by
  have hconv := hΦ.isMaMindaConvex_maMindaConvexExtremal
  have hS := hΦ.isSchlicht_maMindaConvexExtremal
  refine le_antisymm ?_ (hconv.negOneExtremalLimit_le_infDist_frontier hΦ)
  let L : ℝ := negOneExtremalLimit (maMindaConvexExtremal Φ)
  have hL_bd := hΦ.negOneExtremalLimit_maMindaConvexExtremal_bounds
  have h0_mem : maMindaConvexExtremal Φ 0 ∈ maMindaConvexExtremal Φ '' Metric.ball (0 : ℂ) 1 :=
    ⟨0, mem_ball_self one_pos, rfl⟩
  rw [EuclideanGeometry.infDist_frontier_eq_infDist_compl h0_mem]
  have hnot_mem : ((-L : ℝ) : ℂ) ∉ maMindaConvexExtremal Φ '' Metric.ball (0 : ℂ) 1 := by
    rintro ⟨z, hz, hkz⟩
    have hconj : maMindaConvexExtremal Φ (starRingEnd ℂ z) = maMindaConvexExtremal Φ z := by
      rw [hΦ.maMindaConvexExtremal_conj hz, hkz, Complex.conj_ofReal]
    have hzc : starRingEnd ℂ z = z := hS.injOn (by simpa using hz) hz hconj
    have hzim : z.im = 0 := by
      have him := congrArg Complex.im hzc; simp only [Complex.conj_im] at him; linarith
    have hx_mem : z.re ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp (by
      have := mem_ball_zero_iff.mp hz
      rw [show z = (z.re : ℂ) from Complex.ext rfl hzim, Complex.norm_real, Real.norm_eq_abs]
        at this
      exact this)
    have hre_neg : (maMindaConvexExtremal Φ (z.re : ℂ)).re = -L := by
      have hz_eq : z = (z.re : ℂ) := Complex.ext rfl hzim
      rw [← hz_eq, hkz, Complex.ofReal_re]
    have hxz_neg : z.re < 0 := by
      by_contra hge; push Not at hge
      have := hΦ.strictMonoOn_re_maMindaConvexExtremal_ofReal.monotoneOn
        ⟨by norm_num, by norm_num⟩ hx_mem hge
      simp only [ofReal_zero, maMindaConvexExtremal_zero, zero_re, hre_neg] at this
      linarith [hL_bd.1]
    have hlt_bd := hL_bd.2.2 (-z.re) ⟨(neg_pos.mpr hxz_neg).le, by linarith [hx_mem.1]⟩
    simp only [Complex.ofReal_neg, neg_neg, hre_neg] at hlt_bd
    linarith
  have hdist := Metric.infDist_le_dist_of_mem (x := maMindaConvexExtremal Φ 0)
    (Set.mem_compl hnot_mem)
  rw [maMindaConvexExtremal_zero, dist_zero_left, Complex.norm_real, Real.norm_eq_abs,
    abs_of_neg (neg_lt_zero.mpr hL_bd.1), neg_neg] at hdist
  simpa [maMindaConvexExtremal_zero] using hdist

/-- Exact frontier distance for `maMindaStarlikeExtremal Φ`:
`Metric.infDist (h_Φ 0) (frontier (h_Φ '' Metric.ball 0 1)) = negOneExtremalLimit h_Φ`. -/
theorem IsMaMindaFunction.infDist_frontier_maMindaStarlikeExtremal {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) :
    Metric.infDist (maMindaStarlikeExtremal Φ 0)
        (frontier (maMindaStarlikeExtremal Φ '' Metric.ball 0 1)) =
      negOneExtremalLimit (maMindaStarlikeExtremal Φ) := by
  have hstar := hΦ.isMaMindaStarlike_maMindaStarlikeExtremal
  have hS := hΦ.isSchlicht_maMindaStarlikeExtremal
  refine le_antisymm ?_ (hstar.negOneExtremalLimit_le_infDist_frontier hΦ)
  let L : ℝ := negOneExtremalLimit (maMindaStarlikeExtremal Φ)
  have hL_bd := hΦ.negOneExtremalLimit_maMindaStarlikeExtremal_bounds
  have h0_mem :
      maMindaStarlikeExtremal Φ 0 ∈ maMindaStarlikeExtremal Φ '' Metric.ball (0 : ℂ) 1 :=
    ⟨0, mem_ball_self one_pos, rfl⟩
  rw [EuclideanGeometry.infDist_frontier_eq_infDist_compl h0_mem]
  have hnot_mem : ((-L : ℝ) : ℂ) ∉ maMindaStarlikeExtremal Φ '' Metric.ball (0 : ℂ) 1 := by
    rintro ⟨z, hz, hhz⟩
    have hconj : maMindaStarlikeExtremal Φ (starRingEnd ℂ z) = maMindaStarlikeExtremal Φ z := by
      rw [hΦ.maMindaStarlikeExtremal_conj hz, hhz, Complex.conj_ofReal]
    have hzc : starRingEnd ℂ z = z := hS.injOn (by simpa using hz) hz hconj
    have hzim : z.im = 0 := by
      have him := congrArg Complex.im hzc; simp only [Complex.conj_im] at him; linarith
    have hx_mem : z.re ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp (by
      have := mem_ball_zero_iff.mp hz
      rw [show z = (z.re : ℂ) from Complex.ext rfl hzim, Complex.norm_real, Real.norm_eq_abs]
        at this
      exact this)
    have hre_neg : (maMindaStarlikeExtremal Φ (z.re : ℂ)).re = -L := by
      have hz_eq : z = (z.re : ℂ) := Complex.ext rfl hzim
      rw [← hz_eq, hhz, Complex.ofReal_re]
    have hxz_neg : z.re < 0 := by
      by_contra hge; push Not at hge
      have := (strictMonoOn_re_maMindaStarlikeExtremal_ofReal hΦ).monotoneOn
        ⟨by norm_num, by norm_num⟩ hx_mem hge
      simp only [ofReal_zero, maMindaStarlikeExtremal_zero, zero_re, hre_neg] at this
      linarith [hL_bd.1]
    have hlt_bd := hL_bd.2.2 (-z.re) ⟨(neg_pos.mpr hxz_neg).le, by linarith [hx_mem.1]⟩
    simp only [Complex.ofReal_neg, neg_neg, hre_neg] at hlt_bd
    linarith
  have hdist := Metric.infDist_le_dist_of_mem (x := maMindaStarlikeExtremal Φ 0)
    (Set.mem_compl hnot_mem)
  rw [maMindaStarlikeExtremal_zero, dist_zero_left, Complex.norm_real, Real.norm_eq_abs,
    abs_of_neg (neg_lt_zero.mpr hL_bd.1), neg_neg] at hdist
  simpa [maMindaStarlikeExtremal_zero] using hdist

end BoundaryLimitsAndFrontier

end Complex
