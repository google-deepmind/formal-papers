module

public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.KolmogorovExpectation

import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.KolmogorovClassical
import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.KolmogorovGenerator
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Foster–Lyapunov Drift Bounds for Overdamped Langevin Flows

This module establishes continuous-time semigroup Foster–Lyapunov drift inequalities under
standard Lean axioms for the overdamped Langevin SDE `dX_t = -g(X_t) dt + √2 dW_t` on `ℝ^d`:
* `PaperLib.ProbabilityTheory.langevinFlow_quad_lyapunov_drift`: quadratic bound for
  `‖y - xStar‖ ^ 2 + 1`.
* `PaperLib.ProbabilityTheory.langevinFlow_exp_lyapunov_drift`: exponential bound for
  `exp (α * √(1 + ‖y - xStar‖ ^ 2))`.
-/

public section

noncomputable section

open Filter MeasureTheory Matrix Set Topology WithLp ProbabilityTheory
open scoped ENNReal Gradient MatrixOrder NNReal Real RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

private lemma le_of_continuousOn_of_hasDerivWithinAt_Ioi_nonpos {F F' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn F (Icc a b))
    (hderiv : ∀ s ∈ Ico a b, HasDerivWithinAt F (F' s) (Ioi s) s)
    (hnonpos : ∀ s ∈ Ico a b, F' s ≤ 0) : F b ≤ F a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  suffices hε : ∀ ε > 0, F b ≤ F a + ε * (b - a) by
    by_contra hgt; push Not at hgt
    have h1 := hε ((F b - F a) / (2 * (b - a))) (div_pos (sub_pos.mpr hgt) (by linarith))
    have h2 : (F b - F a) / (2 * (b - a)) * (b - a) = (F b - F a) / 2 := by
      field_simp [(sub_pos.mpr hlt).ne']
    linarith
  intro ε hε
  let G : ℝ → ℝ := fun s ↦ F s - F a - ε * (s - a)
  have hG_cont : ContinuousOn G (Icc a b) := (hcont.sub continuousOn_const).sub
    (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hG_a : G a = 0 := by simp [G]
  suffices hGb : G b ≤ 0 by dsimp only [G] at hGb; linarith
  by_contra hGb_pos; push Not at hGb_pos
  let S : Set ℝ := {s ∈ Icc a b | ∀ r ∈ Icc a s, G r ≤ 0}
  have ha_mem : a ∈ S := ⟨⟨le_rfl, hab⟩, fun r hr ↦ by rw [le_antisymm hr.2 hr.1, hG_a]⟩
  have hS_ne : S.Nonempty := ⟨a, ha_mem⟩; have hS_bdd : BddAbove S := ⟨b, fun _ hs ↦ hs.1.2⟩
  let s₀ := sSup S
  have hs₀_ge : a ≤ s₀ := le_csSup hS_bdd ha_mem
  have hs₀_le : s₀ ≤ b := csSup_le hS_ne fun _ hs ↦ hs.1.2
  have hG_le_left : ∀ r ∈ Ico a s₀, G r ≤ 0 := fun r hr ↦ by
    obtain ⟨u, huS, hru⟩ := exists_lt_of_lt_csSup hS_ne hr.2; exact huS.2 r ⟨hr.1, hru.le⟩
  have hG_s₀ : G s₀ ≤ 0 := by
    rcases eq_or_lt_of_le hs₀_ge with ha_eq | ha_lt
    · rw [← ha_eq, hG_a]
    · by_contra hpos; push Not at hpos
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.continuousWithinAt_iff.mp (hG_cont s₀ ⟨hs₀_ge, hs₀_le⟩) (G s₀) hpos
      let r := max a (s₀ - δ / 2)
      have hr_mem : r ∈ Ico a s₀ := ⟨le_max_left _ _, max_lt ha_lt (by linarith)⟩
      have hdiff := hδ ⟨hr_mem.1, hr_mem.2.le.trans hs₀_le⟩ (by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr_mem.2)]; linarith [le_max_right a (s₀ -
          δ / 2)])
      rw [Real.dist_eq] at hdiff; linarith [(abs_lt.mp hdiff).1, hG_le_left r hr_mem]
  have hs₀_lt : s₀ < b := by
    by_contra hge; rw [le_antisymm hs₀_le (not_lt.mp hge)] at hG_s₀; linarith
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp
    (((hderiv s₀ ⟨hs₀_ge, hs₀_lt⟩).sub_const (F a)).sub
      (by simpa using ((hasDerivWithinAt_id s₀ (Ioi s₀)).sub_const a).const_mul ε))
  rw [Set.sdiff_singleton_eq_self (notMem_Ioi.mpr le_rfl)] at hslope
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (hslope.eventually (Iio_mem_nhds
      (show F' s₀ - ε < 0 by linarith [hnonpos s₀ ⟨hs₀_ge, hs₀_lt⟩]))))
  let u₁ := min b (s₀ + δ / 2); have hu₁_gt : s₀ < u₁ := lt_min hs₀_lt (by linarith)
  have hu₁_mem : u₁ ∈ S := ⟨⟨hs₀_ge.trans hu₁_gt.le, min_le_left _ _⟩, fun r hr ↦ by
    rcases lt_or_ge r s₀ with hlt_r | hge_r
    · exact hG_le_left r ⟨hr.1, hlt_r⟩
    · rcases eq_or_lt_of_le hge_r with rfl | hgt_r
      · exact hG_s₀
      · have hsr : slope G s₀ r < 0 := hδ (by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt_r)]
          linarith [hr.2, min_le_right b (s₀ + δ / 2)]) hgt_r
        rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hgt_r), zero_mul] at hsr; linarith⟩
  exact not_lt_of_ge (le_csSup hS_bdd hu₁_mem) hu₁_gt

private lemma tendsto_one_plus_div_pow_exp_of_pos {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (1 + c / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp c)) := by
  have hcomp : Tendsto (fun u : ℝ ↦ 1 + u) (𝓝[≠] 0) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (eventually_nhdsWithin_of_forall fun u hu ↦ by
        simp only [mem_compl_iff, mem_singleton_iff] at hu ⊢; intro h; exact hu (by linarith))
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)) (a := (0 : ℝ))))
  have hslope : Tendsto (fun u : ℝ ↦ Real.log (1 + u) / u) (𝓝[≠] 0) (𝓝 1) :=
    ((hasDerivAt_iff_tendsto_slope.mp (by simpa using Real.hasDerivAt_log one_ne_zero)).comp
      hcomp).congr fun u ↦ by simp [Function.comp, slope_def_field]
  have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (1 + c / (n : ℝ))) atTop (𝓝 c) := by
    have h1 := (hslope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      (eventually_atTop.mpr ⟨1, fun n hn ↦ (div_pos hc (Nat.cast_pos.mpr hn)).ne'⟩))).const_mul c
    rw [mul_one] at h1
    refine h1.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    dsimp only [Function.comp]; field_simp [hc.ne', (Nat.cast_pos.mpr hn).ne']
  refine ((Real.continuous_exp.tendsto c).comp hmul).congr' (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)
  dsimp only [Function.comp]; rw [Real.exp_natCast_mul, Real.exp_log (by positivity)]

private lemma integral_gronwall_exp_bound {u : ℝ → ℝ} {δ b₀ : ℝ} (hδ : 0 < δ) (hb₀ : 0 ≤ b₀)
    (hu_nn : ∀ s ≥ 0, 0 ≤ u s) (hu_ub : ∀ s ≥ 0, u s ≤ u 0 + b₀ * s)
    (hu_int : ∀ t ≥ 0, IntervalIntegrable u volume 0 t)
    (hu_diff : ∀ t₁ t₂, 0 ≤ t₁ → t₁ ≤ t₂ →
      u t₂ - u t₁ + δ * ∫ s in t₁..t₂, u s ≤ b₀ * (t₂ - t₁)) :
    ∀ t ≥ 0, u t ≤ Real.exp (-δ * t) * u 0 + b₀ / δ := by
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [mul_zero, Real.exp_zero, one_mul]; linarith [div_nonneg hb₀ hδ.le]
  let w : ℝ → ℝ := fun s ↦ u s - b₀ / δ; let M : ℝ := u 0 + b₀ * t + b₀ / δ
  have hM_nn : 0 ≤ M := by
    have := hu_nn 0 le_rfl; have := div_nonneg hb₀ hδ.le; dsimp only [M]; nlinarith
  have hw_abs : ∀ s ∈ Icc 0 t, |w s| ≤ M := fun s hs ↦ by
    rw [abs_le]
    have := hu_nn s hs.1; have := hu_ub s hs.1; have := hu_nn 0 le_rfl
    have := mul_le_mul_of_nonneg_left hs.2 hb₀; have := div_nonneg hb₀ hδ.le
    dsimp only [w, M]; constructor <;> nlinarith
  have hu_sub : ∀ s₁ s₂, 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ t → IntervalIntegrable u volume s₁ s₂ :=
    fun s₁ s₂ hs₁ hs₁₂ hs₂ ↦ (hu_int t ht).mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le ht]; exact ⟨hs₁, hs₁₂.trans hs₂⟩)
      (by rw [uIcc_of_le ht]; exact ⟨hs₁.trans hs₁₂, hs₂⟩))
  have hw_int : ∀ s₁ s₂, 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ t → IntervalIntegrable w volume s₁ s₂ :=
    fun s₁ s₂ hs₁ hs₁₂ hs₂ ↦ (hu_sub s₁ s₂ hs₁ hs₁₂ hs₂).sub intervalIntegrable_const
  have hw_diff : ∀ s₁ s₂, 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ t →
      w s₂ - w s₁ + δ * ∫ s in s₁..s₂, w s ≤ 0 := fun s₁ s₂ hs₁ hs₁₂ hs₂ ↦ by
    have hint : ∫ s in s₁..s₂, w s = (∫ s in s₁..s₂, u s) - (s₂ - s₁) * (b₀ / δ) := by
      dsimp only [w]; rw [intervalIntegral.integral_sub (hu_sub s₁ s₂ hs₁ hs₁₂ hs₂)
        intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    have hmul : δ * ((s₂ - s₁) * (b₀ / δ)) = b₀ * (s₂ - s₁) := by field_simp [hδ.ne']
    have hd := hu_diff s₁ s₂ hs₁ hs₁₂; dsimp only [w]; rw [hint, mul_sub, hmul]; linarith
  have hstep : ∀ n : ℕ, 0 < n →
      w t ≤ ((1 + δ * t / (n : ℝ)) ^ n)⁻¹ * w 0 + (δ ^ 2 * t ^ 2 * M) / (n : ℝ) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let h : ℝ := t / (n : ℝ); have hh_pos : 0 < h := div_pos ht_pos hn_pos
    let α : ℝ := (1 + δ * h)⁻¹; have h1dh_pos : 0 < 1 + δ * h := by positivity
    have hα_pos : 0 < α := inv_pos.mpr h1dh_pos
    have hα_le : α ≤ 1 := inv_le_one_of_one_le₀ (by linarith [mul_pos hδ hh_pos])
    have hind : ∀ k ≤ n, w ((k : ℝ) * h) ≤ α ^ k * w 0 + (k : ℝ) * (δ ^ 2 * h ^ 2 * M) := by
      intro k hk; induction k with
      | zero => simp [h]
      | succ k ih =>
        have hk_le : k ≤ n := Nat.le_of_succ_le hk
        have hkh_nn : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh_pos.le
        have hk1h_le : ((k + 1 : ℕ) : ℝ) * h ≤ t := by
          dsimp only [h]; exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk)
            (div_nonneg ht hn_pos.le)).trans_eq (mul_div_cancel₀ t hn_pos.ne')
        have hk1_eq : ((k + 1 : ℕ) : ℝ) * h = (k : ℝ) * h + h := by push_cast; ring
        have hlow : ∀ r ∈ Icc ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h),
            w (((k + 1 : ℕ) : ℝ) * h) - δ * h * M ≤ w r := fun r hr ↦ by
          have hrd := hw_diff r (((k + 1 : ℕ) : ℝ) * h) (hkh_nn.trans hr.1) hr.2 hk1h_le
          have hint_ge : -M * (((k + 1 : ℕ) : ℝ) * h - r) ≤
              ∫ s in r..(((k + 1 : ℕ) : ℝ) * h), w s := by
            simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
              intervalIntegral.integral_mono_on hr.2 intervalIntegrable_const
                (hw_int r _ (hkh_nn.trans hr.1) hr.2 hk1h_le) fun s hs ↦
                  (abs_le.mp (hw_abs s ⟨hkh_nn.trans (hr.1.trans hs.1), hs.2.trans hk1h_le⟩)).1
          have hMh : -M * h ≤ -M * (((k + 1 : ℕ) : ℝ) * h - r) := by nlinarith [hr.1, hk1_eq]
          nlinarith
        have hint_step : h * w (((k + 1 : ℕ) : ℝ) * h) - δ * h ^ 2 * M ≤
            ∫ r in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), w r := by
          have hle := intervalIntegral.integral_mono_on (by linarith [hk1_eq])
            intervalIntegrable_const (hw_int _ _ hkh_nn (by linarith [hk1_eq]) hk1h_le) hlow
          rw [intervalIntegral.integral_const, smul_eq_mul,
            show ((k + 1 : ℕ) : ℝ) * h - (k : ℝ) * h = h by linarith [hk1_eq]] at hle; linarith
        have hdiv : w (((k + 1 : ℕ) : ℝ) * h) ≤
            α * w ((k : ℝ) * h) + α * (δ ^ 2 * h ^ 2 * M) := by
          have h1 := hw_diff ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h)
            hkh_nn (by linarith [hk1_eq]) hk1h_le
          have h2 := mul_le_mul_of_nonneg_left hint_step hδ.le
          have hcomb : (1 + δ * h) * w (((k + 1 : ℕ) : ℝ) * h) ≤
              w ((k : ℝ) * h) + δ ^ 2 * h ^ 2 * M := by linarith
          have := mul_le_mul_of_nonneg_left hcomb hα_pos.le
          rwa [← mul_assoc, inv_mul_cancel₀ h1dh_pos.ne', one_mul, mul_add] at this
        have hih := ih hk_le
        calc w (((k + 1 : ℕ) : ℝ) * h)
            ≤ α * (α ^ k * w 0 + (k : ℝ) * (δ ^ 2 * h ^ 2 * M)) + α * (δ ^ 2 * h ^ 2 * M) := by
              nlinarith
          _ = α ^ (k + 1) * w 0 + (α * ((k : ℝ) + 1)) * (δ ^ 2 * h ^ 2 * M) := by
              rw [pow_succ']; ring
          _ ≤ α ^ (k + 1) * w 0 + (((k + 1 : ℕ) : ℝ)) * (δ ^ 2 * h ^ 2 * M) := by
              push_cast; nlinarith [mul_le_mul_of_nonneg_right hα_le
                (show 0 ≤ ((k : ℝ) + 1) * (δ ^ 2 * h ^ 2 * M) by positivity)]
    have hfin := hind n le_rfl
    rwa [show (n : ℝ) * h = t from mul_div_cancel₀ t hn_pos.ne',
      show (n : ℝ) * (δ ^ 2 * h ^ 2 * M) = (δ ^ 2 * t ^ 2 * M) / (n : ℝ) by
        dsimp only [h]; field_simp [hn_pos.ne'],
      show α ^ n = ((1 + δ * t / (n : ℝ)) ^ n)⁻¹ by
        dsimp only [α, h]; rw [inv_pow, mul_div_assoc]] at hfin
  have htend_inv : Tendsto (fun n : ℕ ↦ ((1 + δ * t / (n : ℝ)) ^ n)⁻¹) atTop
      (𝓝 (Real.exp (-δ * t))) := by
    rw [neg_mul, Real.exp_neg]
    exact (tendsto_one_plus_div_pow_exp_of_pos (mul_pos hδ ht_pos)).inv₀ (Real.exp_pos _).ne'
  have hwt : w t ≤ Real.exp (-δ * t) * w 0 := by
    refine ge_of_tendsto ?_ (eventually_atTop.mpr ⟨1, fun n hn ↦ hstep n hn⟩)
    simpa only [add_zero] using (htend_inv.mul_const (w 0)).add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  dsimp only [w] at hwt; linarith [mul_nonneg (Real.exp_pos (-δ * t)).le (div_nonneg hb₀ hδ.le)]

section SmoothDissipation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ} {W : ℝ → Ω → Euc(d)}

private lemma integrable_comp_pathwiseFlow_of_bound (hW : IsStandardBrownianVec W P)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁) (B : Matrix (Fin d) (Fin d) ℝ)
    {f : Euc(d) → ℝ} (hf : Continuous f) {M₀ : ℝ} (hbd : ∀ y, |f y| ≤ M₀)
    (x : Euc(d)) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun a ↦ f (pathwiseFlow φ₁ (fun r ↦ Matrix.toEuclideanLin B (W r a)) x s)) P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  exact Integrable.of_bound
    (hf.measurable.comp
      (IsStandardBrownianVec.measurable_pathwiseFlow hW hφ₁ B x hs)).aestronglyMeasurable
    (max M₀ 0) (.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact (hbd _).trans (le_max_left _ _))

private lemma continuous_integral_pathwiseFlow_right (hW : IsStandardBrownianVec W P)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁) (B : Matrix (Fin d) (Fin d) ℝ)
    {f : Euc(d) → ℝ} (hf : Continuous f) {M₀ : ℝ} (hbd : ∀ y, |f y| ≤ M₀) {h : ℝ} (hh : 0 ≤ h) :
    Continuous (fun y ↦ ∫ a,
      f (pathwiseFlow φ₁ (fun r ↦ Matrix.toEuclideanLin B (W r a)) y h) ∂P) :=
  (hW.continuous_uncurry_integral_pathwiseFlow hf hbd hφ₁ B).comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ ↦ ⟨hh, trivial⟩)

private lemma abs_integral_pathwiseFlow_le (hW : IsStandardBrownianVec W P)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁) (B : Matrix (Fin d) (Fin d) ℝ)
    {f : Euc(d) → ℝ} (hf : Continuous f) {M₀ : ℝ} (hbd : ∀ y, |f y| ≤ M₀)
    (x : Euc(d)) {s : ℝ} (hs : 0 ≤ s) :
    |∫ a, f (pathwiseFlow φ₁ (fun r ↦ Matrix.toEuclideanLin B (W r a)) x s) ∂P| ≤ max M₀ 0 := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  exact ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans
    ((integral_mono (integrable_comp_pathwiseFlow_of_bound hW hφ₁ B hf hbd x hs).norm
      (integrable_const (max M₀ 0)) fun _ ↦ by
        rw [Real.norm_eq_abs]; exact (hbd _).trans (le_max_left _ _)).trans_eq (by simp))

private lemma integral_clm_toEuclideanLin_eq_zero (hW : IsStandardBrownianVec W P)
    (B : Matrix (Fin d) (Fin d) ℝ) {h : ℝ} (hh : 0 ≤ h) (L : Euc(d) →L[ℝ] ℝ) :
    ∫ a, L (Matrix.toEuclideanLin B (W h a)) ∂P = 0 := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  simp_rw [show ∀ a, L (Matrix.toEuclideanLin B (W h a)) =
      ∑ i : Fin d, L (EuclideanSpace.single i 1) * Matrix.toEuclideanLin B (W h a) i from fun a ↦ by
    set v := Matrix.toEuclideanLin B (W h a)
    conv_lhs => rw [euclideanSpace_eq_sum_single v, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]]
  have hZ_int : Integrable (fun a ↦ Matrix.toEuclideanLin B (W h a)) P :=
    (show MemLp (fun a ↦ Matrix.toEuclideanLin B (W h a)) 1 P by
      simpa [hW.init_zero] using hW.memLp_toEuclideanLin_sub B le_rfl hh one_pos).integrable le_rfl
  have hint : ∀ i : Fin d, Integrable (fun a ↦
      L (EuclideanSpace.single i 1) * Matrix.toEuclideanLin B (W h a) i) P := fun i ↦
    ((EuclideanSpace.proj i : Euc(d) →L[ℝ] ℝ).integrable_comp hZ_int).const_mul _
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_const_mul]
  let v : ℝ≥0 := ⟨h * ∑ j : Fin d, B i j ^ 2,
    mul_nonneg hh (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)⟩
  have hlaw : HasLaw (fun a ↦ Matrix.toEuclideanLin B (W h a) i) (gaussianReal 0 v) P := by
    simpa only [hW.init_zero, sub_zero, v] using hW.hasLaw_toEuclideanLin_sub_coord B le_rfl hh i
  rw [hlaw.integral_eq, integral_id_gaussianReal, mul_zero]

private lemma memLp_norm_pathwiseFlow_two (hW : IsStandardBrownianVec W P)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    (x : Euc(d)) {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) :
    let B := diffSqrt A
    let Φ := fun s a ↦ pathwiseFlow φ₁ (fun r ↦ Matrix.toEuclideanLin B (W r a)) x s
    MemLp (fun a ↦ ‖Φ t a‖) 2 P ∧
    ∫ a, ‖Φ t a‖ ^ 2 ∂P ≤
      ((‖x‖ + ‖φ₁ 0‖ * t + √(2 * Matrix.trace A) * √t) * Real.exp (K * t)) ^ 2 := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let B : Matrix (Fin d) (Fin d) ℝ := diffSqrt A
  let Φ : ℝ → Ω → Euc(d) := fun s a ↦
    pathwiseFlow φ₁ (fun r ↦ Matrix.toEuclideanLin B (W r a)) x s
  have hBw : ∀ a, Continuous (fun s ↦ Matrix.toEuclideanLin B (W s a)) := fun a ↦
    (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path a)
  have hΦ_proc : IsAdditiveNoiseProcess T (fun _ ↦ x) φ₁ id B W (fun r a ↦ Φ (max 0 r) a) := by
    rw [isAdditiveNoiseProcess_iff]
    refine ⟨fun a ↦ (continuous_pathwiseFlow φ₁ (hBw a) x).continuousOn.comp
      (continuous_const.max continuous_id).continuousOn (mapsTo_univ _ _), fun r hr a ↦ ?_⟩
    rw [max_eq_right hr.1]
    have heq := pathwiseFlow_eq_integral hφ₁ (hBw a) x r
    simp only [hW.init_zero, map_zero, sub_zero] at heq
    refine heq.trans ?_; congr 2
    exact intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le hr.1] at hu; exact congrArg φ₁ (congrArg (Φ · a) (max_eq_right hu.1)).symm
  have hΦ_meas : Measurable (Function.uncurry fun s a ↦ Φ (max 0 s) a) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun a ↦ (continuous_pathwiseFlow φ₁ (hBw a) x).comp (continuous_const.max continuous_id))
      (fun s ↦ IsStandardBrownianVec.measurable_pathwiseFlow hW hφ₁ B x (le_max_left 0 s))
  have hgrowth : ∀ y, ‖φ₁ y‖ ≤ ‖φ₁ 0‖ + K * ‖y‖ := fun y ↦ by
    have h1 := hφ₁.norm_sub_le y 0; simp only [sub_zero] at h1
    linarith [norm_sub_norm_le (φ₁ y) (φ₁ 0)]
  have hmem : MemLp (fun a ↦ ‖Φ t a‖) 2 P := by
    simpa [max_eq_right ht.1, ENNReal.ofReal_ofNat] using
      memLp_norm_of_isAdditiveNoiseProcess hT (norm_nonneg _) K.coe_nonneg
        (by norm_num : (1 : ℝ) ≤ 2) (memLp_const ‖x‖) hφ₁.continuous.measurable hgrowth
        measurable_id (fun r hr ↦ ⟨hr.1, le_rfl⟩) hW hΦ_proc hΦ_meas ht
  have hbd := rpow_integral_norm_le_exp_of_isAdditiveNoiseProcess hT (norm_nonneg _) K.coe_nonneg
    (by norm_num : (1 : ℝ) ≤ 2) (memLp_const ‖x‖) hφ₁.continuous.measurable hgrowth
    measurable_id (fun r hr ↦ ⟨hr.1, le_rfl⟩) hW hΦ_proc hΦ_meas ht
  simp only [max_eq_right ht.1, integral_const, probReal_univ, one_smul] at hbd
  rw [trace_transpose_mul_diffSqrt hA, show √(max (1 : ℝ) (2 - 1)) = 1 by norm_num, one_mul,
    show (‖x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = ‖x‖ by
      rw [← Real.rpow_mul (norm_nonneg x)]; norm_num] at hbd
  have hsq := pow_le_pow_left₀ (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _) hbd 2
  rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
    show 1 / (2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at hsq
  exact ⟨hmem, by simpa only [Real.rpow_two] using hsq⟩

private lemma sq_intervalIntegral_le {g : ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h) (hg : Continuous g) :
    (∫ s in (0 : ℝ)..h, g s) ^ 2 ≤ h * ∫ s in (0 : ℝ)..h, g s ^ 2 := by
  set I₁ := ∫ s in (0 : ℝ)..h, g s; set I₂ := ∫ s in (0 : ℝ)..h, g s ^ 2
  have hq : ∀ t : ℝ, 0 ≤ t ^ 2 * I₂ - 2 * t * I₁ + h := fun t ↦ by
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..h, (t * g s - 1) ^ 2 :=
      intervalIntegral.integral_nonneg hh fun _ _ ↦ sq_nonneg _
    have hi1 : IntervalIntegrable (fun s ↦ t ^ 2 * g s ^ 2) volume 0 h :=
      (continuous_const.mul (hg.pow 2)).intervalIntegrable 0 h
    have hi2 : IntervalIntegrable (fun s ↦ 2 * t * g s) volume 0 h :=
      (continuous_const.mul hg).intervalIntegrable 0 h
    rw [show (fun s ↦ (t * g s - 1) ^ 2) = fun s ↦ (t ^ 2 * g s ^ 2 - 2 * t * g s) + 1 from
        funext fun _ ↦ by ring,
      intervalIntegral.integral_add (hi1.sub hi2) intervalIntegrable_const,
      intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_one] at hnn; exact hnn
  by_cases ha : I₂ = 0
  · have hI₁ : I₁ = 0 := by
      by_contra hne; have hbig := hq ((h + 1) / (2 * I₁)); rw [ha] at hbig
      have : 2 * ((h + 1) / (2 * I₁)) * I₁ = h + 1 := by field_simp [hne]
      linarith
    rw [hI₁, ha]; norm_num
  · have hapos : 0 < I₂ :=
      lt_of_le_of_ne (intervalIntegral.integral_nonneg hh fun _ _ ↦ sq_nonneg _) (Ne.symm ha)
    have hd := hq (I₁ / I₂)
    have halg : (I₁ / I₂) ^ 2 * I₂ - 2 * (I₁ / I₂) * I₁ + h = h - I₁ ^ 2 / I₂ := by
      field_simp [hapos.ne']; ring
    rw [halg, sub_nonneg, div_le_iff₀ hapos] at hd; linarith

private lemma taylor_first_order_rem_bound {f : Euc(d) → ℝ} (hf : ContDiff ℝ 2 f)
    {M₂ : ℝ} (hM₂ : 0 ≤ M₂) (hf_d2 : ∀ z, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M₂) (x y : Euc(d)) :
    |f (x + y) - f x - fderiv ℝ f x y| ≤ M₂ * ‖y‖ ^ 2 := by
  have hdiff2 : ∀ z, DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hbd : ∀ z ∈ Metric.closedBall x ‖y‖, ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ M₂ * ‖y‖ := fun z hz ↦
    (Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ) (fun w _ ↦ hdiff2 w)
      (fun w _ ↦ hf_d2 w) convex_univ (mem_univ x) (mem_univ z)).trans
      (mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz) hM₂)
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le' (s := Metric.closedBall x ‖y‖)
    (fun z _ ↦ hf.differentiable (by norm_num) z) hbd (convex_closedBall x ‖y‖)
    (Metric.mem_closedBall_self (norm_nonneg y))
    (show x + y ∈ Metric.closedBall x ‖y‖ by simp [Metric.mem_closedBall, dist_eq_norm])
  simpa [Real.norm_eq_abs, sq, mul_assoc] using hmvt

private lemma integral_norm_drift_rem_sq_le (hW : IsStandardBrownianVec W P)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    (y : Euc(d)) {h : ℝ} (hh : h ∈ Ioc (0 : ℝ) 1) :
    let B := diffSqrt A
    let C₂ := (‖y‖ + ‖φ₁ 0‖ + √(2 * Matrix.trace A)) * Real.exp K
    let R := fun a ↦ (pathwiseFlow φ₁ (fun r ↦ Matrix.toEuclideanLin B (W r a)) y h - y) -
      Matrix.toEuclideanLin B (W h a)
    MemLp R 2 P ∧ ∫ a, ‖R a‖ ^ 2 ∂P ≤ 2 * h ^ 2 * (‖φ₁ 0‖ ^ 2 + K ^ 2 * C₂ ^ 2) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let B : Matrix (Fin d) (Fin d) ℝ := diffSqrt A
  let Φ : ℝ → Ω → Euc(d) := fun s a ↦
    pathwiseFlow φ₁ (fun r ↦ Matrix.toEuclideanLin B (W r a)) y s
  let C₂ : ℝ := (‖y‖ + ‖φ₁ 0‖ + √(2 * Matrix.trace A)) * Real.exp K
  let R : Ω → Euc(d) := fun a ↦ (Φ h a - y) - Matrix.toEuclideanLin B (W h a)
  have hh_pos : 0 < h := hh.1; have hh1 : h ≤ 1 := hh.2
  have hBw : ∀ a, Continuous (fun s ↦ Matrix.toEuclideanLin B (W s a)) := fun a ↦
    (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path a)
  have hgrowth : ∀ z, ‖φ₁ z‖ ≤ ‖φ₁ 0‖ + K * ‖z‖ := fun z ↦ by
    have h1 := hφ₁.norm_sub_le z 0; simp only [sub_zero] at h1
    linarith [norm_sub_norm_le (φ₁ z) (φ₁ 0)]
  have hΦ_l2 : ∀ r ∈ Icc (0 : ℝ) 1,
      MemLp (fun a ↦ ‖Φ r a‖) 2 P ∧ ∫ a, ‖Φ r a‖ ^ 2 ∂P ≤ C₂ ^ 2 := fun r hr ↦ by
    obtain ⟨hm, hbd⟩ := memLp_norm_pathwiseFlow_two hW hA hφ₁ y zero_le_one hr
    have hbase_nn : 0 ≤ (‖y‖ + ‖φ₁ 0‖ * r + √(2 * Matrix.trace A) * √r) * Real.exp (K * r) :=
      mul_nonneg (add_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) hr.1))
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (Real.exp_pos _).le
    have hr_sq : √r ≤ 1 := by simpa using Real.sqrt_le_sqrt hr.2
    refine ⟨hm, hbd.trans (pow_le_pow_left₀ hbase_nn (mul_le_mul
      (by nlinarith [norm_nonneg (φ₁ 0), Real.sqrt_nonneg (2 * Matrix.trace A), hr.2])
      (Real.exp_le_exp.mpr (by nlinarith [K.coe_nonneg, hr.2])) (Real.exp_pos _).le
      (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.sqrt_nonneg _))) 2)⟩
  have hR_mem2 : MemLp R 2 P :=
    (((hΦ_l2 h ⟨hh_pos.le, hh1⟩).1.add (memLp_const ‖y‖)).mono'
      ((IsStandardBrownianVec.measurable_pathwiseFlow hW hφ₁ B y hh_pos.le).sub
        measurable_const).aestronglyMeasurable
      (.of_forall fun a ↦ by simp only [Pi.add_apply]; exact norm_sub_le _ _)).sub
      (by simpa [hW.init_zero, ENNReal.ofReal_ofNat] using
        hW.memLp_toEuclideanLin_sub B le_rfl hh_pos.le two_pos)
  refine ⟨hR_mem2, ?_⟩
  have hpt : ∀ a, ‖R a‖ ^ 2 ≤ 2 * h * ∫ r in (0 : ℝ)..h, (‖φ₁ 0‖ ^ 2 + K ^ 2 * ‖Φ r a‖ ^ 2) :=
    fun a ↦ by
    have hR_eq : R a = ∫ r in (0 : ℝ)..h, φ₁ (Φ r a) := by
      have heq : Φ h a = (y + ∫ r in (0 : ℝ)..h, φ₁ (Φ r a)) + Matrix.toEuclideanLin B (W h a) := by
        simpa [Φ, hW.init_zero] using pathwiseFlow_eq_integral hφ₁ (hBw a) y h
      dsimp only [R]; rw [heq]; abel
    have hcont_Φ := continuous_pathwiseFlow φ₁ (hBw a) y
    have hcont_g : Continuous (fun r ↦ ‖φ₁ 0‖ + (K : ℝ) * ‖Φ r a‖) :=
      continuous_const.add (continuous_const.mul hcont_Φ.norm)
    have h1 : ‖R a‖ ≤ ∫ r in (0 : ℝ)..h, (‖φ₁ 0‖ + K * ‖Φ r a‖) := by
      rw [hR_eq]; exact intervalIntegral.norm_integral_le_of_norm_le hh_pos.le
        (.of_forall fun r _ ↦ hgrowth (Φ r a)) (hcont_g.intervalIntegrable 0 h)
    have h3 : ∫ r in (0 : ℝ)..h, (‖φ₁ 0‖ + K * ‖Φ r a‖) ^ 2 ≤
        2 * ∫ r in (0 : ℝ)..h, (‖φ₁ 0‖ ^ 2 + K ^ 2 * ‖Φ r a‖ ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hh_pos.le ((hcont_g.pow 2).intervalIntegrable 0 h)
        ((continuous_const.mul (continuous_const.add
          (continuous_const.mul (hcont_Φ.norm.pow 2)))).intervalIntegrable 0 h)
        fun r _ ↦ by nlinarith [sq_nonneg (‖φ₁ 0‖ - (K : ℝ) * ‖Φ r a‖)]
    calc ‖R a‖ ^ 2 ≤ (∫ r in (0 : ℝ)..h, (‖φ₁ 0‖ + K * ‖Φ r a‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ h * ∫ r in (0 : ℝ)..h, (‖φ₁ 0‖ + K * ‖Φ r a‖) ^ 2 :=
        sq_intervalIntegral_le hh_pos.le hcont_g
      _ ≤ h * (2 * ∫ r in (0 : ℝ)..h, (‖φ₁ 0‖ ^ 2 + K ^ 2 * ‖Φ r a‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left h3 hh_pos.le
      _ = 2 * h * ∫ r in (0 : ℝ)..h, (‖φ₁ 0‖ ^ 2 + K ^ 2 * ‖Φ r a‖ ^ 2) := by ring
  let ν : Measure ℝ := volume.restrict (Ioc 0 h)
  let G : ℝ × Ω → ℝ := fun p ↦ ‖φ₁ 0‖ ^ 2 + (K : ℝ) ^ 2 * ‖Φ (max 0 p.1) p.2‖ ^ 2
  have hG_meas : Measurable G :=
    measurable_const.add (measurable_const.mul ((measurable_uncurry_of_continuous_of_measurable
      (fun a ↦ (continuous_pathwiseFlow φ₁ (hBw a) y).comp (continuous_const.max continuous_id))
      (fun s ↦ IsStandardBrownianVec.measurable_pathwiseFlow hW hφ₁ B y
        (le_max_left 0 s))).norm.pow_const 2))
  have htonelli : ∫⁻ a, ENNReal.ofReal (‖R a‖ ^ 2) ∂P ≤
      ENNReal.ofReal (2 * h ^ 2 * (‖φ₁ 0‖ ^ 2 + K ^ 2 * C₂ ^ 2)) := by
    have hle1 : ∫⁻ a, ENNReal.ofReal (‖R a‖ ^ 2) ∂P ≤
        ENNReal.ofReal (2 * h) * ∫⁻ a, ∫⁻ r, ENNReal.ofReal (G (r, a)) ∂ν ∂P := by
      have hm : Measurable (fun a ↦ ∫⁻ r, ENNReal.ofReal (G (r, a)) ∂ν) :=
        (hG_meas.comp measurable_swap).ennreal_ofReal.lintegral_prod_right'
      rw [← lintegral_const_mul _ hm]
      refine lintegral_mono fun a ↦ (ENNReal.ofReal_le_ofReal (hpt a)).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity)]; congr 1
      have hcont_g : Continuous (fun r ↦ ‖φ₁ 0‖ ^ 2 + (K : ℝ) ^ 2 * ‖Φ r a‖ ^ 2) :=
        continuous_const.add
          (continuous_const.mul ((continuous_pathwiseFlow φ₁ (hBw a) y).norm.pow 2))
      rw [intervalIntegral.integral_of_le hh_pos.le, ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hh_pos.le).mp
          (hcont_g.intervalIntegrable 0 h)) (.of_forall fun _ ↦ by positivity)]
      exact setLIntegral_congr_fun measurableSet_Ioc fun r hr ↦
        congrArg (fun z ↦ ENNReal.ofReal (‖φ₁ 0‖ ^ 2 + (K : ℝ) ^ 2 * ‖Φ z a‖ ^ 2))
          (max_eq_right hr.1.le).symm
    refine hle1.trans ?_
    rw [lintegral_lintegral_swap (hG_meas.comp measurable_swap).ennreal_ofReal.aemeasurable]
    have hinner : ∫⁻ r, ∫⁻ a, ENNReal.ofReal (G (r, a)) ∂P ∂ν ≤
        ENNReal.ofReal (h * (‖φ₁ 0‖ ^ 2 + K ^ 2 * C₂ ^ 2)) := by
      calc ∫⁻ r, ∫⁻ a, ENNReal.ofReal (G (r, a)) ∂P ∂ν
          ≤ ∫⁻ _r in Ioc 0 h, ENNReal.ofReal (‖φ₁ 0‖ ^ 2 + K ^ 2 * C₂ ^ 2) :=
            setLIntegral_mono' measurableSet_Ioc fun r hr ↦ by
              obtain ⟨hm2, hl2⟩ := hΦ_l2 r ⟨hr.1.le, hr.2.trans hh1⟩
              have hint_r : Integrable (fun a ↦ ‖φ₁ 0‖ ^ 2 + (K : ℝ) ^ 2 * ‖Φ r a‖ ^ 2) P :=
                (integrable_const _).add (hm2.integrable_sq.const_mul _)
              rw [lintegral_congr fun a ↦ congrArg (fun z ↦ ENNReal.ofReal
                  (‖φ₁ 0‖ ^ 2 + (K : ℝ) ^ 2 * ‖Φ z a‖ ^ 2)) (max_eq_right hr.1.le),
                ← ofReal_integral_eq_lintegral_ofReal hint_r (.of_forall fun _ ↦ by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [integral_add (integrable_const _) (hm2.integrable_sq.const_mul _),
                integral_const_mul, integral_const, probReal_univ, one_smul]
              nlinarith [sq_nonneg (K : ℝ)]
        _ = ENNReal.ofReal (h * (‖φ₁ 0‖ ^ 2 + K ^ 2 * C₂ ^ 2)) := by
            simp [Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul hh_pos.le, mul_comm]
    exact (mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq
      (by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    (by rwa [ofReal_integral_eq_lintegral_ofReal hR_mem2.norm.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)])

private lemma abs_generator_quotient_le (hW : IsStandardBrownianVec W P)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    {f : Euc(d) → ℝ} (hf_c2 : ContDiff ℝ 2 f) {M₀ M₁ M₂ : ℝ}
    (hf_bd : ∀ y, |f y| ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hf_d1 : ∀ y, ‖fderiv ℝ f y‖ ≤ M₁) (hf_d2 : ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M₂) :
    ∃ C_dom ≥ 0, ∀ (y : Euc(d)), ∀ h ∈ Ioc (0 : ℝ) 1,
      |h⁻¹ * ∫ a, (f (pathwiseFlow φ₁
          (fun r ↦ Matrix.toEuclideanLin (diffSqrt A) (W r a)) y h) - f y) ∂P| ≤
        C_dom * (1 + ‖y‖ ^ 2) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let B : Matrix (Fin d) (Fin d) ℝ := diffSqrt A
  let c₀ : ℝ := ‖φ₁ 0‖ + √(2 * Matrix.trace A); let eK2 : ℝ := 2 * (Real.exp K) ^ 2
  let Q₀ : ℝ := ‖φ₁ 0‖ ^ 2 + (K : ℝ) ^ 2 * eK2 * (1 + c₀ ^ 2)
  let C_dom : ℝ := M₁ * (1 / 2 + Q₀) + M₂ * (4 * Q₀ + 4 * Matrix.trace A)
  have htr_nn : 0 ≤ Matrix.trace A := hA.trace_nonneg
  refine ⟨C_dom, by dsimp only [C_dom, Q₀, eK2, c₀]; positivity, fun y h hh ↦ ?_⟩
  have hh_pos : 0 < h := hh.1; have hh1 : h ≤ 1 := hh.2
  let Φ : ℝ → Ω → Euc(d) := fun s a ↦
    pathwiseFlow φ₁ (fun r ↦ Matrix.toEuclideanLin B (W r a)) y s
  let Z : Ω → Euc(d) := fun a ↦ Matrix.toEuclideanLin B (W h a)
  let D : Ω → Euc(d) := fun a ↦ Φ h a - y; let R : Ω → Euc(d) := fun a ↦ D a - Z a
  let C₂ : ℝ := (‖y‖ + c₀) * Real.exp K
  obtain ⟨hR_mem2, hR_l2_h2⟩ := integral_norm_drift_rem_sq_le hW hA hφ₁ y hh
  have hZ_mem2 : MemLp Z 2 P := by
    simpa [Z, hW.init_zero, ENNReal.ofReal_ofNat] using
      hW.memLp_toEuclideanLin_sub B le_rfl hh_pos.le two_pos
  have hD_mem2 : MemLp D 2 P := by
    rw [show D = fun a ↦ R a + Z a from funext fun a ↦ by dsimp only [R]; abel]
    exact hR_mem2.add hZ_mem2
  have hR_l2_raw : ∫ a, ‖R a‖ ^ 2 ∂P ≤ 2 * h ^ 2 * (‖φ₁ 0‖ ^ 2 + K ^ 2 * C₂ ^ 2) := by
    simpa only [C₂, c₀, add_assoc] using hR_l2_h2
  have hR_l1 : ∫ a, ‖R a‖ ∂P ≤ h * (1 / 2 + (‖φ₁ 0‖ ^ 2 + K ^ 2 * C₂ ^ 2)) :=
    calc ∫ a, ‖R a‖ ∂P ≤ ∫ a, (h / 2 + (2 * h)⁻¹ * ‖R a‖ ^ 2) ∂P :=
          integral_mono (hR_mem2.norm.integrable one_le_two)
            ((integrable_const _).add (hR_mem2.norm.integrable_sq.const_mul _)) fun a ↦ by
              have hinv := mul_le_mul_of_nonneg_left
                (show 2 * h * ‖R a‖ ≤ h ^ 2 + ‖R a‖ ^ 2 by nlinarith [sq_nonneg (‖R a‖ - h)])
                (inv_nonneg.mpr (by positivity : 0 ≤ 2 * h))
              have h1 : (2 * h)⁻¹ * (2 * h * ‖R a‖) = ‖R a‖ := by field_simp [hh_pos.ne']
              have h2 : (2 * h)⁻¹ * (h ^ 2 + ‖R a‖ ^ 2) = h / 2 + (2 * h)⁻¹ * ‖R a‖ ^ 2 := by
                field_simp [hh_pos.ne']
              linarith
      _ = h / 2 + (2 * h)⁻¹ * ∫ a, ‖R a‖ ^ 2 ∂P := by
          rw [integral_add (integrable_const _) (hR_mem2.norm.integrable_sq.const_mul _),
            integral_const_mul, integral_const, probReal_univ, one_smul]
      _ ≤ h / 2 + (2 * h)⁻¹ * (2 * h ^ 2 * (‖φ₁ 0‖ ^ 2 + K ^ 2 * C₂ ^ 2)) := by gcongr
      _ = h * (1 / 2 + (‖φ₁ 0‖ ^ 2 + K ^ 2 * C₂ ^ 2)) := by field_simp [hh_pos.ne']
  have hZ_l2 : ∫ a, ‖Z a‖ ^ 2 ∂P = 2 * Matrix.trace A * h := by
    have hz := hW.integral_norm_toEuclideanLin_sub_sq B le_rfl hh_pos.le
    rw [trace_transpose_mul_diffSqrt hA] at hz; simpa only [Z, hW.init_zero, sub_zero] using hz
  have hD_l2 : ∫ a, ‖D a‖ ^ 2 ∂P ≤
    h * (4 * (‖φ₁ 0‖ ^ 2 + K ^ 2 * C₂ ^ 2) + 4 * Matrix.trace A) := by
    have hR_l2 : ∫ a, ‖R a‖ ^ 2 ∂P ≤ 2 * h * (‖φ₁ 0‖ ^ 2 + K ^ 2 * C₂ ^ 2) :=
      hR_l2_raw.trans (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
    calc ∫ a, ‖D a‖ ^ 2 ∂P ≤ ∫ a, (2 * ‖R a‖ ^ 2 + 2 * ‖Z a‖ ^ 2) ∂P :=
          integral_mono hD_mem2.norm.integrable_sq
            ((hR_mem2.norm.integrable_sq.const_mul 2).add (hZ_mem2.norm.integrable_sq.const_mul 2))
            fun a ↦ by
              rw [show D a = R a + Z a by dsimp only [R]; abel]
              nlinarith [sq_nonneg (‖R a‖ - ‖Z a‖),
                pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (R a) (Z a)) 2]
      _ = 2 * ∫ a, ‖R a‖ ^ 2 ∂P + 2 * ∫ a, ‖Z a‖ ^ 2 ∂P := by
          rw [integral_add (hR_mem2.norm.integrable_sq.const_mul 2)
            (hZ_mem2.norm.integrable_sq.const_mul 2), integral_const_mul, integral_const_mul]
      _ ≤ h * (4 * (‖φ₁ 0‖ ^ 2 + K ^ 2 * C₂ ^ 2) + 4 * Matrix.trace A) := by rw [hZ_l2]; linarith
  have hint_f : Integrable (fun a ↦ f (Φ h a) - f y) P :=
    (integrable_comp_pathwiseFlow_of_bound hW hφ₁ B hf_c2.continuous hf_bd y hh_pos.le).sub
      (integrable_const _)
  have hint_lin := (fderiv ℝ f y).integrable_comp (hD_mem2.integrable one_le_two)
  have hint_R := (fderiv ℝ f y).integrable_comp (hR_mem2.integrable one_le_two)
  have hrem_eq : ∫ a, (f (Φ h a) - f y) ∂P =
      (∫ a, fderiv ℝ f y (R a) ∂P) + ∫ a, (f (y + D a) - f y - fderiv ℝ f y (D a)) ∂P := by
    have hlin_eq : ∫ a, fderiv ℝ f y (D a) ∂P = ∫ a, fderiv ℝ f y (R a) ∂P := by
      simp_rw [show ∀ a, fderiv ℝ f y (D a) = fderiv ℝ f y (R a) + fderiv ℝ f y (Z a) from
        fun a ↦ by rw [show D a = R a + Z a by dsimp only [R]; abel, map_add]]
      rw [integral_add hint_R ((fderiv ℝ f y).integrable_comp (hZ_mem2.integrable one_le_two)),
        integral_clm_toEuclideanLin_eq_zero hW B hh_pos.le (fderiv ℝ f y), add_zero]
    rw [show (fun a ↦ f (y + D a) - f y - fderiv ℝ f y (D a)) =
        fun a ↦ (f (Φ h a) - f y) - fderiv ℝ f y (D a) from funext fun a ↦ by simp [D],
      integral_sub hint_f hint_lin, hlin_eq]; ring
  have hbound_R : |∫ a, fderiv ℝ f y (R a) ∂P| ≤ M₁ * ∫ a, ‖R a‖ ∂P :=
    ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans
      ((integral_mono hint_R.norm ((hR_mem2.norm.integrable one_le_two).const_mul M₁) fun a ↦
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hf_d1 y) (norm_nonneg _))).trans_eq (integral_const_mul _ _))
  have hbound_rem : |∫ a, (f (y + D a) - f y - fderiv ℝ f y (D a)) ∂P| ≤
    M₂ * ∫ a, ‖D a‖ ^ 2 ∂P := by
    have hint_rem : Integrable (fun a ↦ f (y + D a) - f y - fderiv ℝ f y (D a)) P := by
      have hsub : Integrable (fun a ↦ (f (Φ h a) - f y) - fderiv ℝ f y (D a)) P :=
        hint_f.sub hint_lin
      simpa only [D, add_sub_cancel] using hsub
    exact ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans
      ((integral_mono hint_rem.norm (hD_mem2.norm.integrable_sq.const_mul _) fun a ↦ by
        rw [Real.norm_eq_abs]; exact taylor_first_order_rem_bound hf_c2 hM₂ hf_d2 y (D a)).trans_eq
        (integral_const_mul _ _))
  have h1y : 1 ≤ 1 + ‖y‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have hQ_le : ‖φ₁ 0‖ ^ 2 + (K : ℝ) ^ 2 * C₂ ^ 2 ≤ Q₀ * (1 + ‖y‖ ^ 2) := by
    have hC₂_sq : C₂ ^ 2 ≤ eK2 * (1 + c₀ ^ 2) * (1 + ‖y‖ ^ 2) := by
      have h12 : (‖y‖ + c₀) ^ 2 ≤ 2 * ((1 + c₀ ^ 2) * (1 + ‖y‖ ^ 2)) := by
        nlinarith [sq_nonneg (‖y‖ - c₀), sq_nonneg ‖y‖, sq_nonneg c₀]
      dsimp only [C₂, eK2]; rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right h12 (sq_nonneg _)).trans_eq (by ring)
    dsimp only [Q₀]
    linarith [le_mul_of_one_le_right (sq_nonneg ‖φ₁ 0‖) h1y,
      mul_le_mul_of_nonneg_left hC₂_sq (sq_nonneg (K : ℝ))]
  have htot : |∫ a, (f (Φ h a) - f y) ∂P| ≤ h * (C_dom * (1 + ‖y‖ ^ 2)) := by
    have htri := abs_add_le (∫ a, fderiv ℝ f y (R a) ∂P)
      (∫ a, (f (y + D a) - f y - fderiv ℝ f y (D a)) ∂P)
    rw [← hrem_eq] at htri
    have h1 : M₁ * ∫ a, ‖R a‖ ∂P ≤ h * (M₁ * (1 / 2 + Q₀) * (1 + ‖y‖ ^ 2)) :=
      (mul_le_mul_of_nonneg_left hR_l1 hM₁).trans (by
        have hb : 1 / 2 + (‖φ₁ 0‖ ^ 2 + (K : ℝ) ^ 2 * C₂ ^ 2) ≤ (1 / 2 + Q₀) * (1 + ‖y‖ ^ 2) := by
          linarith
        linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hh_pos.le) hM₁])
    have h2 : M₂ * ∫ a, ‖D a‖ ^ 2 ∂P ≤
        h * (M₂ * (4 * Q₀ + 4 * Matrix.trace A) * (1 + ‖y‖ ^ 2)) :=
      (mul_le_mul_of_nonneg_left hD_l2 hM₂).trans (by
        have htr1 := le_mul_of_one_le_right (show 0 ≤ 4 * Matrix.trace A by positivity) h1y
        have hb : 4 * (‖φ₁ 0‖ ^ 2 + (K : ℝ) ^ 2 * C₂ ^ 2) + 4 * Matrix.trace A ≤
            (4 * Q₀ + 4 * Matrix.trace A) * (1 + ‖y‖ ^ 2) := by linarith
        linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hh_pos.le) hM₂])
    dsimp only [C_dom]; linarith
  rw [abs_mul, abs_of_pos (inv_pos.mpr hh_pos)]
  exact (mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hh_pos.le)).trans_eq
    (by field_simp [hh_pos.ne'])

private lemma integral_dissipation_of_contDiff_two (hW : IsStandardBrownianVec W P)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    {f q : Euc(d) → ℝ} (hf_c2 : ContDiff ℝ 2 f) {M₀ M₁ M₂ M_q : ℝ}
    (hf_bd : ∀ y, |f y| ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hf_d1 : ∀ y, ‖fderiv ℝ f y‖ ≤ M₁) (hf_d2 : ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M₂)
    (hq_cont : Continuous q) (hq_nn : ∀ y, 0 ≤ q y) (hq_bd : ∀ y, q y ≤ M_q) {δ b₀ : ℝ}
    (hgen : ∀ y, kolmogorovOperator A φ₁ 0 y (f y) (∇ f y)
        (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ f) 0 y) ≤ -δ * q y + b₀)
    (x : Euc(d)) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    let B := diffSqrt A
    let Pf := fun s ↦ ∫ a, f (pathwiseFlow φ₁ (fun r ↦ Matrix.toEuclideanLin B (W r a)) x s) ∂P
    let Pq := fun s ↦ ∫ a, q (pathwiseFlow φ₁ (fun r ↦ Matrix.toEuclideanLin B (W r a)) x s) ∂P
    Pf t₂ + δ * ∫ s in t₁..t₂, Pq s ≤ Pf t₁ + b₀ * (t₂ - t₁) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let B : Matrix (Fin d) (Fin d) ℝ := diffSqrt A
  let Φ : ℝ → Euc(d) → Ω → Euc(d) := fun s z a ↦
    pathwiseFlow φ₁ (fun r ↦ Matrix.toEuclideanLin B (W r a)) z s
  let Pf : ℝ → ℝ := fun s ↦ ∫ a, f (Φ s x a) ∂P
  let Pq : ℝ → ℝ := fun s ↦ ∫ a, q (Φ s x a) ∂P
  let Lf : Euc(d) → ℝ := fun y ↦
    kolmogorovOperator A φ₁ 0 y (f y) (∇ f y) (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ f) 0 y)
  rcases eq_or_lt_of_le ht₁₂ with rfl | ht_lt
  · simp
  have hPf_cont : ContinuousOn Pf (Ici 0) :=
    (hW.continuous_uncurry_integral_pathwiseFlow hf_c2.continuous hf_bd hφ₁ B).comp
      (continuousOn_id.prodMk continuousOn_const) (fun _ hs ↦ ⟨hs, trivial⟩)
  have hq_abs : ∀ y, |q y| ≤ M_q := fun y ↦ by rw [abs_of_nonneg (hq_nn y)]; exact hq_bd y
  have hPq_cont : ContinuousOn Pq (Ici 0) :=
    (hW.continuous_uncurry_integral_pathwiseFlow hq_cont hq_abs hφ₁ B).comp
      (continuousOn_id.prodMk continuousOn_const) (fun _ hs ↦ ⟨hs, trivial⟩)
  have hPq_int : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → IntervalIntegrable Pq volume a b := fun ha hab ↦
    (hPq_cont.mono (by rw [uIcc_of_le hab]; exact fun _ hr ↦ ha.trans hr.1)).intervalIntegrable
  let F : ℝ → ℝ := fun s ↦ Pf s + δ * (∫ r in (0 : ℝ)..s, Pq r) - b₀ * s
  have hF_cont : ContinuousOn F (Ici 0) :=
    (hPf_cont.add (continuousOn_const.mul fun s hs ↦ by
      have hs0 : 0 ≤ s := mem_Ici.mp hs; have hs1 : (0 : ℝ) ≤ s + 1 := by linarith
      have hint_on : IntegrableOn Pq (uIcc 0 (s + 1)) volume := by
        rw [uIcc_of_le hs1]
        exact (hPq_cont.mono fun _ (hr : _ ∈ Icc 0 (s + 1)) ↦ hr.1).integrableOn_Icc
      have hsub : ContinuousOn (fun u ↦ ∫ r in (0 : ℝ)..u, Pq r) (Icc 0 (s + 1)) := by
        simpa [uIcc_of_le hs1] using intervalIntegral.continuousOn_primitive_interval hint_on
      exact (hsub s ⟨hs0, by linarith⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Iio (s + 1), isOpen_Iio, show s < s + 1 by linarith,
          fun _ hr ↦ ⟨hr.2, hr.1.le⟩⟩))).sub (continuousOn_const.mul continuousOn_id)
  obtain ⟨C_dom, _, hdom⟩ := abs_generator_quotient_le hW hA hφ₁ hf_c2 hf_bd hM₁ hM₂ hf_d1 hf_d2
  have hcont_quot : ∀ {h : ℝ}, 0 ≤ h →
      Continuous (fun y ↦ h⁻¹ * ∫ a₂, (f (Φ h y a₂) - f y) ∂P) := fun {h} hh ↦ by
    have heq : (fun y ↦ h⁻¹ * ∫ a₂, (f (Φ h y a₂) - f y) ∂P) =
        fun y ↦ h⁻¹ * ((∫ a₂, f (Φ h y a₂) ∂P) - f y) := funext fun y ↦ by
      rw [integral_sub (integrable_comp_pathwiseFlow_of_bound hW hφ₁ B hf_c2.continuous hf_bd y hh)
        (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [heq]; exact continuous_const.mul
      ((continuous_integral_pathwiseFlow_right hW hφ₁ B hf_c2.continuous hf_bd hh).sub
        hf_c2.continuous)
  have hF_deriv : ∀ s > 0, HasDerivWithinAt F ((∫ a, Lf (Φ s x a) ∂P) +
    δ * Pq s - b₀) (Ioi s) s := by
    intro s hs_pos
    have hPf_deriv : HasDerivWithinAt Pf (∫ a, Lf (Φ s x a) ∂P) (Ioi s) s := by
      rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self (notMem_Ioi.mpr le_rfl)]
      have hshift : Tendsto (fun u : ℝ ↦ u - s) (𝓝[>] s) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by
            have h0 : Tendsto (fun u : ℝ ↦ u - s) (𝓝 s) (𝓝 (s - s)) := tendsto_id.sub_const s
            rw [sub_self] at h0; exact h0.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun _ hu ↦ sub_pos.mpr hu)
      suffices hlim : Tendsto (fun h : ℝ ↦ h⁻¹ * (Pf (s + h) - Pf s))
          (𝓝[>] 0) (𝓝 (∫ a, Lf (Φ s x a) ∂P)) from
        (hlim.comp hshift).congr' (eventually_nhdsWithin_of_forall fun u _ ↦ by
          simp [slope_def_field, div_eq_inv_mul, add_sub_cancel])
      have heq_quot : ∀ᶠ h in 𝓝[>] (0 : ℝ), h⁻¹ * (Pf (s + h) - Pf s) =
          ∫ a₁, (h⁻¹ * ∫ a₂, (f (Φ h (Φ s x a₁) a₂) - f (Φ s x a₁)) ∂P) ∂P := by
        filter_upwards [self_mem_nhdsWithin] with h hh
        have hadd := hW.integral_pathwiseFlow_add hf_c2.continuous.measurable hf_bd hφ₁ B x
          hs_pos.le hh.le
        have hint1 : Integrable (fun a₁ ↦ ∫ a₂, f (Φ h (Φ s x a₁) a₂) ∂P) P :=
          Integrable.of_bound ((continuous_integral_pathwiseFlow_right hW hφ₁ B hf_c2.continuous
            hf_bd hh.le).measurable.comp (IsStandardBrownianVec.measurable_pathwiseFlow hW hφ₁ B x
            hs_pos.le)).aestronglyMeasurable (max M₀ 0) (.of_forall fun _ ↦ by
              rw [Real.norm_eq_abs]
              exact abs_integral_pathwiseFlow_le hW hφ₁ B hf_c2.continuous hf_bd _ hh.le)
        have hsub : Pf (s + h) - Pf s =
            ∫ a₁, (∫ a₂, (f (Φ h (Φ s x a₁) a₂) - f (Φ s x a₁)) ∂P) ∂P := by
          dsimp only [Pf]
          rw [hadd, ← integral_sub hint1
            (integrable_comp_pathwiseFlow_of_bound hW hφ₁ B hf_c2.continuous hf_bd x hs_pos.le)]
          refine integral_congr_ae (.of_forall fun a₁ ↦ ?_); dsimp only
          rw [integral_sub
            (integrable_comp_pathwiseFlow_of_bound hW hφ₁ B hf_c2.continuous hf_bd _ hh.le)
            (integrable_const _), integral_const, probReal_univ, one_smul]
        rw [hsub, ← integral_const_mul]
      refine (tendsto_integral_filter_of_dominated_convergence
        (bound := fun a₁ ↦ C_dom * (1 + ‖Φ s x a₁‖ ^ 2)) ?_ ?_ ?_ ?_).congr'
        (heq_quot.mono fun _ h ↦ h.symm)
      · filter_upwards [self_mem_nhdsWithin] with h hh
        exact ((hcont_quot hh.le).measurable.comp
          (IsStandardBrownianVec.measurable_pathwiseFlow hW hφ₁ B x hs_pos.le)).aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
        exact .of_forall fun a₁ ↦ by rw [Real.norm_eq_abs]; exact hdom (Φ s x a₁) h ⟨hh.1, hh.2.le⟩
      · exact ((integrable_const 1).add
          (memLp_norm_pathwiseFlow_two hW hA hφ₁ x hs_pos.le ⟨hs_pos.le, le_rfl⟩).1.integrable_sq
          ).const_mul C_dom
      · exact .of_forall fun a₁ ↦
          hW.tendsto_generator_of_contDiff_two hA hφ₁ hf_c2 hf_bd hM₁ hM₂ hf_d1 hf_d2 (Φ s x a₁)
    have hPq_deriv : HasDerivAt (fun u ↦ ∫ r in (0 : ℝ)..u, Pq r) (Pq s) s := by
      have hsm : StronglyMeasurableAtFilter Pq (𝓝 s) volume := by
        have h1 := ContinuousOn.stronglyMeasurableAtFilter_nhdsWithin (μ := volume)
          (hPq_cont.mono Ioi_subset_Ici_self) measurableSet_Ioi s
        rwa [nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds hs_pos)] at h1
      exact intervalIntegral.integral_hasDerivAt_right (hPq_int le_rfl hs_pos.le) hsm
        (hPq_cont.continuousAt (mem_nhds_iff.mpr ⟨Ioi 0, Ioi_subset_Ici_self, isOpen_Ioi, hs_pos⟩))
    exact (hPf_deriv.add (hPq_deriv.hasDerivWithinAt.const_mul δ)).sub
      (by simpa using (hasDerivWithinAt_id s (Ioi s)).const_mul b₀)
  have hF_nonpos : ∀ s > 0, (∫ a, Lf (Φ s x a) ∂P) + δ * Pq s - b₀ ≤ 0 := fun s hs_pos ↦ by
    have hLf_bd : ∀ y, |Lf y| ≤ C_dom * (1 + ‖y‖ ^ 2) := fun y ↦
      le_of_tendsto (hW.tendsto_generator_of_contDiff_two hA hφ₁ hf_c2 hf_bd hM₁ hM₂
        hf_d1 hf_d2 y).abs (by
          filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh; exact hdom y h ⟨hh.1, hh.2.le⟩)
    have hLf_int : Integrable (fun a ↦ Lf (Φ s x a)) P :=
      (((integrable_const 1).add (memLp_norm_pathwiseFlow_two hW hA hφ₁ x hs_pos.le
        ⟨hs_pos.le, le_rfl⟩).1.integrable_sq).const_mul C_dom).mono'
        (aestronglyMeasurable_of_tendsto_ae (u := atTop)
          (f := fun n : ℕ ↦ fun a ↦ ((1 : ℝ) / ((n : ℝ) + 1))⁻¹ *
            ∫ a₂, (f (Φ (1 / ((n : ℝ) + 1)) (Φ s x a) a₂) - f (Φ s x a)) ∂P)
          (fun n ↦ ((hcont_quot (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1))).measurable.comp
            (IsStandardBrownianVec.measurable_pathwiseFlow hW hφ₁ B x
              hs_pos.le)).aestronglyMeasurable)
          (.of_forall fun a ↦ (hW.tendsto_generator_of_contDiff_two hA hφ₁ hf_c2 hf_bd hM₁ hM₂
            hf_d1 hf_d2 (Φ s x a)).comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (tendsto_const_nhds.div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
              (.of_forall fun n ↦ show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))))
        (.of_forall fun a ↦ by rw [Real.norm_eq_abs]; exact hLf_bd (Φ s x a))
    have hq_int := integrable_comp_pathwiseFlow_of_bound hW hφ₁ B hq_cont hq_abs x hs_pos.le
    have hrhs_int : Integrable (fun a ↦ -δ * q (Φ s x a) + b₀) P :=
      (hq_int.const_mul (-δ)).add (integrable_const b₀)
    have hmono := integral_mono hLf_int hrhs_int (fun a ↦ hgen (Φ s x a))
    rw [integral_add (hq_int.const_mul (-δ)) (integrable_const b₀), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hmono
    dsimp only [Pq]; linarith
  have hFt₂_le : F t₂ ≤ F t₁ := by
    rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
    · refine ge_of_tendsto ((hF_cont 0 (mem_Ici.mpr le_rfl)).mono_left
        (nhdsWithin_mono 0 Ioi_subset_Ici_self)) ?_
      filter_upwards [Ioo_mem_nhdsGT ht_lt] with a ha
      exact le_of_continuousOn_of_hasDerivWithinAt_Ioi_nonpos ha.2.le
        (hF_cont.mono fun _ hr ↦ ha.1.le.trans hr.1)
        (fun s hs ↦ hF_deriv s (ha.1.trans_le hs.1))
        (fun s hs ↦ hF_nonpos s (ha.1.trans_le hs.1))
    · exact le_of_continuousOn_of_hasDerivWithinAt_Ioi_nonpos ht_lt.le
        (hF_cont.mono fun _ hr ↦ ht₁.trans hr.1) (fun s hs ↦ hF_deriv s (ht₁_pos.trans_le hs.1))
        (fun s hs ↦ hF_nonpos s (ht₁_pos.trans_le hs.1))
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hPq_int le_rfl ht₁) (hPq_int ht₁ ht₁₂)
  dsimp only [F] at hFt₂_le; rw [← hadj, mul_add] at hFt₂_le
  dsimp only [Pf, Pq, Φ, B] at hFt₂_le ⊢; linarith

private lemma lyapunov_drift_of_cutoff_seq (hW : IsStandardBrownianVec W P)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    {V : Euc(d) → ℝ} (hV_cont : Continuous V) (hV_nn : ∀ y, 0 ≤ V y)
    {δ b₀ : ℝ} (hδ : 0 < δ) (hb₀ : 0 ≤ b₀) {f q : ℕ → Euc(d) → ℝ}
    (hf_c2 : ∀ n, ContDiff ℝ 2 (f n))
    (hf_bounds : ∀ n, ∃ M₀ M₁ M₂, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ (∀ y, |f n y| ≤ M₀) ∧
      (∀ y, ‖fderiv ℝ (f n) y‖ ≤ M₁) ∧ (∀ y, ‖fderiv ℝ (fderiv ℝ (f n)) y‖ ≤ M₂))
    (hq_cont : ∀ n, Continuous (q n)) (hq_bd : ∀ n, ∃ M_q, ∀ y, q n y ≤ M_q)
    (hf_nn : ∀ n y, 0 ≤ f n y) (hf_le : ∀ n y, f n y ≤ V y)
    (hq_nn : ∀ n y, 0 ≤ q n y) (hq_le : ∀ n y, q n y ≤ V y)
    (hf_lim : ∀ y, Tendsto (fun n ↦ f n y) atTop (𝓝 (V y)))
    (hq_lim : ∀ y, Tendsto (fun n ↦ q n y) atTop (𝓝 (V y)))
    (hgen : ∀ n y, kolmogorovOperator A φ₁ 0 y (f n y) (∇ (f n) y)
      (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ f n) 0 y) ≤ -δ * q n y + b₀) :
    ∀ t ≥ 0, ∀ x : Euc(d),
      let μ := P.map fun a ↦
        pathwiseFlow φ₁ (fun r ↦ Matrix.toEuclideanLin (diffSqrt A) (W r a)) x t
      Integrable V μ ∧ ∫ y, V y ∂μ ≤ Real.exp (-δ * t) * V x + b₀ / δ := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let B : Matrix (Fin d) (Fin d) ℝ := diffSqrt A
  let Φ : ℝ → Euc(d) → Ω → Euc(d) := fun s z a ↦
    pathwiseFlow φ₁ (fun r ↦ Matrix.toEuclideanLin B (W r a)) z s
  have hcut_int : ∀ n (x : Euc(d)) {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ →
      (∫ a, f n (Φ t₂ x a) ∂P) + δ * ∫ s in t₁..t₂, (∫ a, q n (Φ s x a) ∂P) ≤
        (∫ a, f n (Φ t₁ x a) ∂P) + b₀ * (t₂ - t₁) := fun n x t₁ t₂ ht₁ ht₁₂ ↦ by
    obtain ⟨M₀, M₁, M₂, hM₁, hM₂, hf0, hf1, hf2⟩ := hf_bounds n; obtain ⟨M_q, hqm⟩ := hq_bd n
    exact integral_dissipation_of_contDiff_two hW hA hφ₁ (hf_c2 n) hf0 hM₁ hM₂ hf1 hf2
      (hq_cont n) (hq_nn n) hqm (hgen n) x ht₁ ht₁₂
  have hV_int_ub : ∀ (x : Euc(d)) {s : ℝ}, 0 ≤ s →
      Integrable (fun a ↦ V (Φ s x a)) P ∧ ∫ a, V (Φ s x a) ∂P ≤ V x + b₀ * s := fun x s hs ↦ by
    have hfatou : ∫⁻ a, ENNReal.ofReal (V (Φ s x a)) ∂P ≤ ENNReal.ofReal (V x + b₀ * s) := by
      rw [show (fun a ↦ ENNReal.ofReal (V (Φ s x a))) =
          fun a ↦ liminf (fun n ↦ ENNReal.ofReal (f n (Φ s x a))) atTop from funext fun a ↦
          ((ENNReal.continuous_ofReal.tendsto _).comp (hf_lim (Φ s x a))).liminf_eq.symm]
      refine (lintegral_liminf_le fun n ↦ ((hf_c2 n).continuous.measurable.comp
        (IsStandardBrownianVec.measurable_pathwiseFlow hW hφ₁ B x hs)).ennreal_ofReal).trans
        (liminf_le_of_frequently_le' (Eventually.frequently (.of_forall fun n ↦ ?_)))
      obtain ⟨M₀, _, _, _, _, hf0, _, _⟩ := hf_bounds n
      change ∫⁻ a, ENNReal.ofReal (f n (Φ s x a)) ∂P ≤ _
      rw [← ofReal_integral_eq_lintegral_ofReal
        (integrable_comp_pathwiseFlow_of_bound hW hφ₁ B (hf_c2 n).continuous hf0 x hs)
        (.of_forall fun _ ↦ hf_nn n _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hstep := hcut_int n x le_rfl hs
      simp only [Φ, pathwiseFlow_zero, integral_const, probReal_univ, one_smul, sub_zero] at hstep
      have hq_nn' : 0 ≤ ∫ r in (0 : ℝ)..s, ∫ a, q n (Φ r x a) ∂P :=
        intervalIntegral.integral_nonneg hs fun _ _ ↦ integral_nonneg fun _ ↦ hq_nn n _
      nlinarith [hf_le n x]
    have hint : Integrable (fun a ↦ V (Φ s x a)) P :=
      ⟨(hV_cont.measurable.comp
        (IsStandardBrownianVec.measurable_pathwiseFlow hW hφ₁ B x hs)).aestronglyMeasurable,
        by rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ hV_nn _)]
           exact hfatou.trans_lt ENNReal.ofReal_lt_top⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ hV_nn _)] at hfatou
    exact ⟨hint,
      (ENNReal.ofReal_le_ofReal_iff (add_nonneg (hV_nn x) (mul_nonneg hb₀ hs))).mp hfatou⟩
  intro t ht x
  let u : ℝ → ℝ := fun s ↦ ∫ a, V (Φ s x a) ∂P
  have hu0 : u 0 = V x := by simp [u, Φ, pathwiseFlow_zero, integral_const, probReal_univ]
  have hu_nn : ∀ s ≥ 0, 0 ≤ u s := fun s _ ↦ integral_nonneg fun _ ↦ hV_nn _
  have hu_ub : ∀ s ≥ 0, u s ≤ u 0 + b₀ * s := fun s hs ↦ by rw [hu0]; exact (hV_int_ub x hs).2
  have hdct : ∀ {g : ℕ → Euc(d) → ℝ}, (∀ n, Continuous (g n)) → (∀ n y, 0 ≤ g n y) →
      (∀ n y, g n y ≤ V y) → (∀ y, Tendsto (fun n ↦ g n y) atTop (𝓝 (V y))) →
      ∀ s ≥ 0, Tendsto (fun n ↦ ∫ a, g n (Φ s x a) ∂P) atTop (𝓝 (u s)) :=
    fun hg_c hg_nn hg_le hg_lim s hs ↦
      tendsto_integral_of_dominated_convergence (fun a ↦ V (Φ s x a))
        (fun n ↦ ((hg_c n).measurable.comp
          (IsStandardBrownianVec.measurable_pathwiseFlow hW hφ₁ B x hs)).aestronglyMeasurable)
        (hV_int_ub x hs).1 (fun n ↦ .of_forall fun _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn n _)]; exact hg_le n _)
        (.of_forall fun a ↦ hg_lim (Φ s x a))
  have hfn_lim := hdct (fun n ↦ (hf_c2 n).continuous) hf_nn hf_le hf_lim
  have hqn_lim := hdct hq_cont hq_nn hq_le hq_lim
  have hu_int : ∀ s ≥ 0, IntervalIntegrable u volume 0 s := fun s hs ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs]
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) s)) := ⟨by simp [Real.volume_Ioc]⟩
    refine Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun n r ↦ ∫ a, f n (Φ r x a) ∂P)
      (fun n ↦ by
        obtain ⟨M₀, _, _, _, _, hf0, _, _⟩ := hf_bounds n
        exact (((hW.continuous_uncurry_integral_pathwiseFlow (hf_c2 n).continuous hf0 hφ₁ B).comp
          (continuousOn_id.prodMk continuousOn_const) (fun _ hr ↦ ⟨hr, trivial⟩)).mono
          (fun _ (hr : _ ∈ Ioc 0 s) ↦ hr.1.le)).aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_mem measurableSet_Ioc).mono fun r (hr : r ∈ Ioc 0 s) ↦ hfn_lim r hr.1.le))
      (u 0 + b₀ * s) ((ae_restrict_mem measurableSet_Ioc).mono fun r (hr : r ∈ Ioc 0 s) ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hu_nn r hr.1.le)]
        exact (hu_ub r hr.1.le).trans (by nlinarith [hr.2]))
  have hu_diff : ∀ t₁ t₂, 0 ≤ t₁ → t₁ ≤ t₂ →
      u t₂ - u t₁ + δ * ∫ s in t₁..t₂, u s ≤ b₀ * (t₂ - t₁) := fun t₁ t₂ ht₁ ht₁₂ ↦ by
    have htend_qint : Tendsto (fun n ↦ ∫ s in t₁..t₂, ∫ a, q n (Φ s x a) ∂P) atTop
        (𝓝 (∫ s in t₁..t₂, u s)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (bound := fun _ ↦ u 0 + b₀ * t₂) (.of_forall fun n ↦ ?_) (.of_forall fun n ↦ .of_forall
          fun s hs ↦ ?_) intervalIntegrable_const (.of_forall fun s hs ↦ by
            rw [uIoc_of_le ht₁₂] at hs; exact hqn_lim s (ht₁.trans hs.1.le))
      · obtain ⟨M_q, hqm⟩ := hq_bd n
        have hq_abs : ∀ y, |q n y| ≤ M_q := fun y ↦ by rw [abs_of_nonneg (hq_nn n y)]; exact hqm y
        exact (((hW.continuous_uncurry_integral_pathwiseFlow (hq_cont n) hq_abs hφ₁ B).comp
          (continuousOn_id.prodMk continuousOn_const) (fun _ hr ↦ ⟨hr, trivial⟩)).mono
          (by rw [uIoc_of_le ht₁₂]; exact fun _ hr ↦ ht₁.trans hr.1.le)).aestronglyMeasurable
          measurableSet_uIoc
      · rw [uIoc_of_le ht₁₂] at hs; have hs0 : 0 ≤ s := ht₁.trans hs.1.le
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ hq_nn n _)]
        obtain ⟨M_q, hqm⟩ := hq_bd n
        have hq_abs : ∀ y, |q n y| ≤ M_q := fun y ↦ by rw [abs_of_nonneg (hq_nn n y)]; exact hqm y
        exact (integral_mono
          (integrable_comp_pathwiseFlow_of_bound hW hφ₁ B (hq_cont n) hq_abs x hs0)
          (hV_int_ub x hs0).1 (fun _ ↦ hq_le n _)).trans ((hu_ub s hs0).trans (by nlinarith [hs.2]))
    have hle := le_of_tendsto_of_tendsto
      ((hfn_lim t₂ (ht₁.trans ht₁₂)).add (htend_qint.const_mul δ))
      ((hfn_lim t₁ ht₁).add tendsto_const_nhds) (.of_forall fun n ↦ hcut_int n x ht₁ ht₁₂)
    linarith
  have hgron := integral_gronwall_exp_bound hδ hb₀ hu_nn hu_ub hu_int hu_diff t ht
  rw [hu0] at hgron
  have hmeas_Φ := IsStandardBrownianVec.measurable_pathwiseFlow hW hφ₁ B x ht
  refine ⟨(integrable_map_measure hV_cont.aestronglyMeasurable hmeas_Φ.aemeasurable).mpr
    (hV_int_ub x ht).1, ?_⟩
  rw [integral_map hmeas_Φ.aemeasurable hV_cont.aestronglyMeasurable]; exact hgron

end SmoothDissipation

section CutoffCalculus

variable {d : ℕ}

private lemma kolmogorovOperator_one_eq (g : Euc(d) → Euc(d)) (f : Euc(d) → ℝ) (y : Euc(d)) :
    kolmogorovOperator (1 : Matrix (Fin d) (Fin d) ℝ) (-g) 0 y (f y) (∇ f y)
        (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ f) 0 y) =
      -fderiv ℝ f y (g y) + ∑ i : Fin d,
        fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  simp only [kolmogorovOperator_apply, inner_gradient_left, TauCeti.PDE.spatialHessianMatrix_apply,
    Pi.neg_apply, map_neg, Matrix.one_apply]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp

private lemma comp_scalar_fderiv_and_hessian {ψ ψ' ψ'' : ℝ → ℝ} {φ : Euc(d) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hψ : ∀ y, ContDiffAt ℝ 2 ψ (φ y))
    (hψ1 : ∀ y, HasDerivAt ψ (ψ' (φ y)) (φ y)) (hψ2 : ∀ y, HasDerivAt ψ' (ψ'' (φ y)) (φ y))
    (hψ1_all : ∀ y, ∀ᶠ r in 𝓝 (φ y), HasDerivAt ψ (ψ' r) r) :
    ContDiff ℝ 2 (ψ ∘ φ) ∧
    (∀ y u, fderiv ℝ (ψ ∘ φ) y u = ψ' (φ y) * fderiv ℝ φ y u) ∧
    (∀ y u w, fderiv ℝ (fderiv ℝ (ψ ∘ φ)) y u w =
      ψ'' (φ y) * (fderiv ℝ φ y u * fderiv ℝ φ y w) +
        ψ' (φ y) * fderiv ℝ (fderiv ℝ φ) y u w) :=
  ⟨contDiff_iff_contDiffAt.mpr fun y ↦ (hψ y).comp y hφ.contDiffAt, fun y u ↦ by
    have hd := (hψ1 y).hasFDerivAt.comp y (hφ.differentiable (by norm_num) y).hasFDerivAt
    simpa [ContinuousLinearMap.smulRight_apply, mul_comm] using DFunLike.congr_fun hd.fderiv u,
  fun y u w ↦ by
    rw [fderiv_fderiv_comp_apply (hψ y) hφ.contDiffAt u w]
    have hsm_eq : ∀ c : ℝ,
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c = c • (1 : ℝ →L[ℝ] ℝ) := fun c ↦ by
      ext; simp [ContinuousLinearMap.smulRight_apply]
    have hfd1 : fderiv ℝ ψ (φ y) = ψ' (φ y) • (1 : ℝ →L[ℝ] ℝ) := by
      rw [← hsm_eq]; exact (hψ1 y).hasFDerivAt.fderiv
    have hfd_eq : fderiv ℝ ψ =ᶠ[𝓝 (φ y)] fun r ↦ ψ' r • (1 : ℝ →L[ℝ] ℝ) :=
      (hψ1_all y).mono fun r hr ↦ by dsimp only; rw [← hsm_eq]; exact hr.hasFDerivAt.fderiv
    have hfd2 : fderiv ℝ (fderiv ℝ ψ) (φ y) =
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ψ'' (φ y) • (1 : ℝ →L[ℝ] ℝ)) := by
      rw [hfd_eq.fderiv_eq]; exact ((hψ2 y).smul_const (1 : ℝ →L[ℝ] ℝ)).hasFDerivAt.fderiv
    rw [hfd1, hfd2]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, one_apply_eq_self, smul_eq_mul]
    ring⟩

private lemma quadLyap_derivs (xStar : Euc(d)) :
    let V : Euc(d) → ℝ := fun y ↦ ‖y - xStar‖ ^ 2 + 1
    ContDiff ℝ 2 V ∧ (∀ y u, fderiv ℝ V y u = 2 * ⟪y - xStar, u⟫) ∧
    (∀ y u w, fderiv ℝ (fderiv ℝ V) y u w = 2 * ⟪u, w⟫) := by
  let V : Euc(d) → ℝ := fun y ↦ ‖y - xStar‖ ^ 2 + 1
  have hV_eq : V = fun y ↦ ⟪y - xStar, y - xStar⟫ + 1 := funext fun y ↦ by simp [V]
  have hV_fderiv : ∀ y, fderiv ℝ V y = (2 : ℝ) • innerSL ℝ (y - xStar) := fun y ↦ by
    have h1 := (((hasFDerivAt_id y).sub_const xStar).inner ℝ
      ((hasFDerivAt_id y).sub_const xStar)).add_const (1 : ℝ)
    have heq : fderivInnerCLM ℝ (id y - xStar, id y - xStar) ∘SL
        ((ContinuousLinearMap.id ℝ Euc(d)).prod (ContinuousLinearMap.id ℝ Euc(d))) =
        (2 : ℝ) • innerSL ℝ (y - xStar) := by
      ext u; simp [innerSL_apply_apply, two_mul, real_inner_comm (y - xStar) u, inner_sub_left]
    rw [heq] at h1; rw [hV_eq]; exact h1.fderiv
  have hV_d2 : ∀ y, fderiv ℝ (fderiv ℝ V) y = (2 : ℝ) • (innerSL ℝ : Euc(d) →L[ℝ] Euc(d) →L[ℝ] ℝ) :=
    fun y ↦ by
      rw [show fderiv ℝ V = (2 : ℝ) • ((innerSL ℝ : Euc(d) →L[ℝ] Euc(d) →L[ℝ] ℝ) ∘
        fun z ↦ z - xStar) from funext fun z ↦ by simp [hV_fderiv z]]
      exact (((innerSL ℝ : Euc(d) →L[ℝ] Euc(d) →L[ℝ] ℝ).hasFDerivAt.comp y
        ((hasFDerivAt_id y).sub_const xStar)).const_smul (2 : ℝ)).fderiv
  exact ⟨by change ContDiff ℝ 2 V; rw [hV_eq]; exact ((contDiff_id.sub contDiff_const).inner ℝ
      (contDiff_id.sub contDiff_const)).add contDiff_const,
    fun y u ↦ by rw [hV_fderiv y]; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul],
    fun y u w ↦ by
      rw [hV_d2 y]; simp only [smul_apply, smul_eq_mul]
      exact congrArg (2 * ·) (innerSL_apply_apply ℝ u w)⟩

private lemma sqrtQuad_derivs (xStar : Euc(d)) :
    let φ : Euc(d) → ℝ := fun y ↦ √(1 + ‖y - xStar‖ ^ 2)
    ContDiff ℝ 2 φ ∧ (∀ y u, fderiv ℝ φ y u = ⟪y - xStar, u⟫ / φ y) ∧
    (∀ y u w, fderiv ℝ (fderiv ℝ φ) y u w =
      ⟪u, w⟫ / φ y - ⟪y - xStar, u⟫ * ⟪y - xStar, w⟫ / (φ y) ^ 3) := by
  let Vq : Euc(d) → ℝ := fun y ↦ ‖y - xStar‖ ^ 2 + 1
  let φ : Euc(d) → ℝ := fun y ↦ √(1 + ‖y - xStar‖ ^ 2)
  have hφ_eq : φ = Real.sqrt ∘ Vq := funext fun y ↦ by simp [φ, Vq, add_comm]
  have hφ_pos : ∀ y, 0 < φ y := fun y ↦ Real.sqrt_pos.mpr (by positivity)
  have hφ_sq : ∀ y, φ y ^ 2 = 1 + ‖y - xStar‖ ^ 2 := fun y ↦ Real.sq_sqrt (by positivity)
  obtain ⟨hVq_c2, hVq_d1, hVq_d2⟩ := quadLyap_derivs xStar
  have hsqrt_d1 : ∀ s > 0, HasDerivAt Real.sqrt (1 / (2 * √s)) s := fun s hs ↦ by
    simpa [one_div] using Real.hasDerivAt_sqrt hs.ne'
  obtain ⟨hc2, hd1, hd2⟩ := comp_scalar_fderiv_and_hessian
    (ψ := Real.sqrt) (ψ' := fun r ↦ 1 / (2 * √r)) (ψ'' := fun r ↦ -1 / (4 * r * √r)) hVq_c2
    (fun y ↦ (Real.contDiffAt_rpow_const (p := (1 : ℝ) / 2)
      (Or.inl (show 0 < Vq y by dsimp only [Vq]; positivity).ne')).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds (show 0 < Vq y by dsimp only [Vq]; positivity))
        fun r _ ↦ Real.sqrt_eq_rpow r))
    (fun y ↦ hsqrt_d1 (Vq y) (by dsimp only [Vq]; positivity))
    (fun y ↦ by
      have hs : 0 < ‖y - xStar‖ ^ 2 + 1 := by positivity
      have h2 := (hasDerivAt_const (‖y - xStar‖ ^ 2 + 1) (1 : ℝ)).div
        ((Real.hasDerivAt_sqrt hs.ne').const_mul 2) (by positivity)
      convert h2 using 1
      have hsq : √(‖y - xStar‖ ^ 2 + 1) ^ 2 = ‖y - xStar‖ ^ 2 + 1 := Real.sq_sqrt hs.le
      field_simp [hs.ne', (Real.sqrt_pos.mpr hs).ne']; nlinarith [hsq])
    (fun y ↦ Filter.eventually_of_mem (Ioi_mem_nhds (show 0 < Vq y by dsimp only [Vq]; positivity))
      fun r hr ↦ hsqrt_d1 r hr)
  rw [← hφ_eq] at hc2 hd1 hd2
  refine ⟨hc2, fun y u ↦ ?_, fun y u w ↦ ?_⟩
  · dsimp only; rw [hd1 y u, hVq_d1 y u, show √(‖y - xStar‖ ^ 2 + 1) = φ y by simp [φ, add_comm]]
    dsimp only [φ]; field_simp [(hφ_pos y).ne']
  · dsimp only
    rw [hd2 y u w, hVq_d1 y u, hVq_d1 y w, hVq_d2 y u w,
      show √(‖y - xStar‖ ^ 2 + 1) = φ y by simp [φ, add_comm],
      show ‖y - xStar‖ ^ 2 + 1 = (φ y) ^ 2 by rw [hφ_sq]; ring]
    dsimp only [φ]; field_simp [(hφ_pos y).ne']; ring

private lemma sat_props (n : ℕ) :
    let K : ℝ := (n : ℝ) + 1; let θ : ℝ → ℝ := fun u ↦ K - K ^ 2 / (K + u)
    let θ' : ℝ → ℝ := fun u ↦ K ^ 2 / (K + u) ^ 2
    let θ'' : ℝ → ℝ := fun u ↦ -2 * K ^ 2 / (K + u) ^ 3
    (1 ≤ K) ∧ (∀ u, 0 ≤ u → ContDiffAt ℝ 2 θ u) ∧ (∀ u, 0 < K + u → HasDerivAt θ (θ' u) u) ∧
    (∀ u, 0 < K + u → HasDerivAt θ' (θ'' u) u) ∧
    (∀ u, 0 ≤ u → θ u = K * u / (K + u) ∧ 0 ≤ θ u ∧ θ u ≤ K ∧ θ u ≤ u) ∧
    (∀ u, 0 ≤ u → 0 ≤ θ' u ∧ θ' u ≤ 1 ∧ θ'' u ≤ 0) := by
  dsimp only
  let K : ℝ := (n : ℝ) + 1
  have hK1 : 1 ≤ K := by dsimp only [K]; linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨hK1, fun u hu ↦ contDiffAt_const.sub (contDiffAt_const.div
      (contDiffAt_const.add contDiffAt_id) (by linarith)), fun u hu ↦ ?_, fun u hu ↦ ?_,
      fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · have h2 := (hasDerivAt_const u K).fun_sub
      ((hasDerivAt_const u (K ^ 2)).fun_div
        ((hasDerivAt_const u K).fun_add (hasDerivAt_id' u)) hu.ne')
    convert h2 using 1; dsimp only [K]; field_simp [hu.ne']; ring
  · have hpow := ((hasDerivAt_const u K).fun_add (hasDerivAt_id' u)).fun_pow 2
    have h1 := (hasDerivAt_const u (K ^ 2)).fun_div hpow (pow_ne_zero 2 hu.ne')
    convert h1 using 1; dsimp only [K]; field_simp [hu.ne']; ring
  · have hden : 0 < K + u := by linarith
    have heq : K - K ^ 2 / (K + u) = K * u / (K + u) := by field_simp [hden.ne']; ring
    dsimp only [K] at hden heq ⊢
    exact ⟨heq, by rw [heq]; positivity, by rw [heq, div_le_iff₀ hden]; nlinarith,
      by rw [heq, div_le_iff₀ hden]; nlinarith⟩
  · have hden : 0 < K + u := by linarith
    dsimp only [K] at hden ⊢
    exact ⟨by positivity, by rw [div_le_one (pow_pos hden 2)]; nlinarith,
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg ((n : ℝ) + 1)])
        (pow_nonneg hden.le 3)⟩

private lemma sat_tendsto {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) - ((n : ℝ) + 1) ^ 2 / (((n : ℝ) + 1) + u)) atTop (𝓝 u) ∧
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 / (((n : ℝ) + 1) + u) ^ 2) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 + u / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := u)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  refine ⟨?_, ?_⟩
  · rw [show (fun n : ℕ ↦ ((n : ℝ) + 1) - ((n : ℝ) + 1) ^ 2 / (((n : ℝ) + 1) + u)) =
        fun n : ℕ ↦ u / (1 + u / ((n : ℝ) + 1)) from funext fun n ↦ by
      have hK : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hden : (0 : ℝ) < ((n : ℝ) + 1) + u := by linarith
      field_simp [hK.ne', hden.ne']; ring]
    have hlim : Tendsto (fun n : ℕ ↦ u / (1 + u / ((n : ℝ) + 1))) atTop (𝓝 (u / 1)) :=
      tendsto_const_nhds.div h1 one_ne_zero
    rwa [div_one] at hlim
  · rw [show (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 / (((n : ℝ) + 1) + u) ^ 2) =
        fun n : ℕ ↦ 1 / (1 + u / ((n : ℝ) + 1)) ^ 2 from funext fun n ↦ by
      have hK : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hden : (0 : ℝ) < ((n : ℝ) + 1) + u := by linarith
      field_simp [hK.ne', hden.ne']]
    have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (1 + u / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 (1 / 1 ^ 2)) :=
      tendsto_const_nhds.div (h1.pow 2) (by norm_num)
    rwa [one_pow, div_one] at hlim

private lemma opNorm_fderiv_le_of_apply {f : Euc(d) → ℝ} {y : Euc(d)} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u, |fderiv ℝ f y u| ≤ C * ‖u‖) : ‖fderiv ℝ f y‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun u ↦ by rw [Real.norm_eq_abs]; exact h u

private lemma opNorm_fderiv_fderiv_le_of_apply {f : Euc(d) → ℝ} {y : Euc(d)} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u w, |fderiv ℝ (fderiv ℝ f) y u w| ≤ C * ‖u‖ * ‖w‖) :
    ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun u ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (norm_nonneg u)) fun w ↦ by
      rw [Real.norm_eq_abs]; exact h u w

/-- Quadratic Foster–Lyapunov drift bound for `V(y) = ‖y - xStar‖ ^ 2 + 1` under global
Lipschitzness of `g` and quadratic coercivity `ρ * ‖x - xStar‖ ^ 2 ≤ ⟪g x, x - xStar⟫` for
`‖x - xStar‖ ≥ M`. -/
theorem langevinFlow_quad_lyapunov_drift {d : ℕ}
    {g : Euc(d) → Euc(d)} {L : ℝ≥0} (hlip : LipschitzWith L g)
    (xStar : Euc(d)) {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hdrift : ∀ x, M ≤ ‖x - xStar‖ → ρ * ‖x - xStar‖ ^ 2 ≤ ⟪g x, x - xStar⟫) :
    ∃ δ > 0, ∃ b ≥ 0, ∀ t ≥ 0, ∀ x : Euc(d),
      let μ := (canonicalBrownianMeasure d).map fun a ↦
        pathwiseFlow (-g)
          (fun r ↦ Matrix.toEuclideanLin (diffSqrt (1 : Matrix (Fin d) (Fin d) ℝ))
            (canonicalBrownianProcess d r a)) x t
      Integrable (fun y ↦ ‖y - xStar‖ ^ 2 + 1) μ ∧
      ∫ y, (‖y - xStar‖ ^ 2 + 1) ∂μ ≤
        Real.exp (-δ * t) * (‖x - xStar‖ ^ 2 + 1) + b / δ := by
  let V : Euc(d) → ℝ := fun y ↦ ‖y - xStar‖ ^ 2 + 1
  have hV_nn : ∀ y, 0 ≤ V y := fun y ↦ by dsimp only [V]; positivity
  obtain ⟨hV_c2, hV_d1, hV_d2⟩ := quadLyap_derivs xStar
  let K : ℕ → ℝ := fun n ↦ (n : ℝ) + 1; let η : ℕ → ℝ → ℝ := fun n u ↦ K n - (K n) ^ 2 / (K n + u)
  let f : ℕ → Euc(d) → ℝ := fun n ↦ η n ∘ V
  let q : ℕ → Euc(d) → ℝ := fun n y ↦ (K n) ^ 2 / (K n + V y) ^ 2 * V y
  let δ : ℝ := 2 * ρ
  let b₀ : ℝ := 2 * ρ * (M ^ 2 + 1) + 2 * (‖g xStar‖ + (L : ℝ) * M) * M + 2 * (d : ℝ)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hb₀_nn : 0 ≤ b₀ := by dsimp only [b₀]; positivity
  have hf_derivs : ∀ n, ContDiff ℝ 2 (f n) ∧
      (∀ y u, fderiv ℝ (f n) y u = (K n) ^ 2 / (K n + V y) ^ 2 * (2 * ⟪y - xStar, u⟫)) ∧
      (∀ y u w, fderiv ℝ (fderiv ℝ (f n)) y u w =
        (-2 * (K n) ^ 2 / (K n + V y) ^ 3) * ((2 * ⟪y - xStar, u⟫) * (2 * ⟪y - xStar, w⟫)) +
          ((K n) ^ 2 / (K n + V y) ^ 2) * (2 * ⟪u, w⟫)) := fun n ↦ by
    obtain ⟨hK1, hη_c2, hη1, hη2, _, _⟩ := sat_props n
    obtain ⟨hc2, hd1, hd2⟩ := comp_scalar_fderiv_and_hessian
      (ψ := η n) (ψ' := fun u ↦ (K n) ^ 2 / (K n + u) ^ 2)
      (ψ'' := fun u ↦ -2 * (K n) ^ 2 / (K n + u) ^ 3) hV_c2
      (fun y ↦ hη_c2 (V y) (hV_nn y)) (fun y ↦ hη1 (V y) (by linarith [hV_nn y]))
      (fun y ↦ hη2 (V y) (by linarith [hV_nn y]))
      (fun y ↦ Filter.eventually_of_mem
        (Ioi_mem_nhds (show -(K n) < V y by linarith [hV_nn y]))
        fun r hr ↦ hη1 r (by linarith [mem_Ioi.mp hr]))
    exact ⟨hc2, fun y u ↦ by rw [hd1 y u, hV_d1 y u],
      fun y u w ↦ by rw [hd2 y u w, hV_d1 y u, hV_d1 y w, hV_d2 y u w]⟩
  have hlip_neg : LipschitzWith L (-g) := fun x y ↦ by simpa [edist_neg_neg] using hlip x y
  refine ⟨δ, hδ_pos, b₀, hb₀_nn,
    lyapunov_drift_of_cutoff_seq (f := f) (q := q) (isStandardBrownianVec_canonical d)
      Matrix.PosSemidef.one hlip_neg hV_c2.continuous hV_nn hδ_pos hb₀_nn
      (fun n ↦ (hf_derivs n).1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro n
    obtain ⟨hK1, _, _, _, hθ_bd, hθ'_bd⟩ := sat_props n
    refine ⟨K n, 2 * K n, 10, by linarith, by norm_num,
      fun y ↦ (abs_of_nonneg (hθ_bd (V y) (hV_nn y)).2.1).trans_le (hθ_bd (V y) (hV_nn y)).2.2.1,
      fun y ↦ opNorm_fderiv_le_of_apply (by linarith) fun u ↦ ?_,
      fun y ↦ opNorm_fderiv_fderiv_le_of_apply (by norm_num) fun u w ↦ ?_⟩
    · rw [(hf_derivs n).2.1 y u, abs_mul, abs_of_nonneg (by positivity), abs_mul,
        abs_of_nonneg zero_le_two]
      have hden : 0 < K n + V y := by linarith [hV_nn y]
      have hfrac : (K n) ^ 2 / (K n + V y) ^ 2 * ‖y - xStar‖ ≤ K n := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hden 2)]
        have hnv : ‖y - xStar‖ ≤ V y := by dsimp only [V]; nlinarith [sq_nonneg (‖y - xStar‖ - 1)]
        have hsq2 : K n * V y ≤ (K n + V y) ^ 2 := by
          nlinarith [sq_nonneg (K n), sq_nonneg (V y), hV_nn y]
        calc (K n) ^ 2 * ‖y - xStar‖ ≤ K n * (K n * V y) := by
              nlinarith [mul_le_mul_of_nonneg_left hnv (sq_nonneg (K n))]
          _ ≤ K n * (K n + V y) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq2 (by dsimp only [K]; positivity)
      calc (K n) ^ 2 / (K n + V y) ^ 2 * (2 * |⟪y - xStar, u⟫|)
          ≤ (K n) ^ 2 / (K n + V y) ^ 2 * (2 * (‖y - xStar‖ * ‖u‖)) := by
            gcongr; exact abs_real_inner_le_norm _ _
        _ = 2 * ((K n) ^ 2 / (K n + V y) ^ 2 * ‖y - xStar‖) * ‖u‖ := by ring
        _ ≤ 2 * K n * ‖u‖ := by gcongr
    · rw [(hf_derivs n).2.2 y u w]
      have hden : 0 < K n + V y := by linarith [hV_nn y]
      have hterm1 : |(-2 * (K n) ^ 2 / (K n + V y) ^ 3) *
          ((2 * ⟪y - xStar, u⟫) * (2 * ⟪y - xStar, w⟫))| ≤ 8 * ‖u‖ * ‖w‖ := by
        have hfrac : (K n) ^ 2 * ‖y - xStar‖ ^ 2 / (K n + V y) ^ 3 ≤ 1 := by
          rw [div_le_one (pow_pos hden 3)]
          have := mul_le_mul_of_nonneg_left (show ‖y - xStar‖ ^ 2 ≤ V y by dsimp only [V]; linarith)
            (sq_nonneg (K n))
          nlinarith [hV_nn y, sq_nonneg (K n), sq_nonneg (V y)]
        rw [abs_mul, abs_div, abs_mul, abs_neg, abs_of_nonneg zero_le_two,
          abs_of_nonneg (sq_nonneg _), abs_of_nonneg (pow_nonneg hden.le 3), abs_mul, abs_mul,
          abs_mul, abs_of_nonneg zero_le_two]
        calc 2 * (K n) ^ 2 / (K n + V y) ^ 3 * (2 * |⟪y - xStar, u⟫| * (2 * |⟪y - xStar, w⟫|))
            ≤ 2 * (K n) ^ 2 / (K n + V y) ^ 3 *
                (2 * (‖y - xStar‖ * ‖u‖) * (2 * (‖y - xStar‖ * ‖w‖))) := by
              gcongr <;> exact abs_real_inner_le_norm _ _
          _ = 8 * ((K n) ^ 2 * ‖y - xStar‖ ^ 2 / (K n + V y) ^ 3) * ‖u‖ * ‖w‖ := by ring
          _ ≤ 8 * 1 * ‖u‖ * ‖w‖ := by gcongr
          _ = 8 * ‖u‖ * ‖w‖ := by ring
      have hterm2 : |((K n) ^ 2 / (K n + V y) ^ 2) * (2 * ⟪u, w⟫)| ≤ 2 * ‖u‖ * ‖w‖ := by
        rw [abs_mul, abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg zero_le_two]
        calc (K n) ^ 2 / (K n + V y) ^ 2 * (2 * |⟪u, w⟫|)
            ≤ 1 * (2 * (‖u‖ * ‖w‖)) := by
              gcongr
              · exact (hθ'_bd (V y) (hV_nn y)).2.1
              · exact abs_real_inner_le_norm _ _
          _ = 2 * ‖u‖ * ‖w‖ := by ring
      linarith [abs_add_le
        ((-2 * (K n) ^ 2 / (K n + V y) ^ 3) * ((2 * ⟪y - xStar, u⟫) * (2 * ⟪y - xStar, w⟫)))
        (((K n) ^ 2 / (K n + V y) ^ 2) * (2 * ⟪u, w⟫))]
  · intro n; have hK1 := (sat_props n).1
    exact (continuous_const.div ((continuous_const.add hV_c2.continuous).pow 2)
      fun y ↦ pow_ne_zero 2 (by dsimp only [Pi.add_apply]; linarith [hV_nn y])).mul hV_c2.continuous
  · intro n; have hK1 := (sat_props n).1
    refine ⟨K n, fun y ↦ ?_⟩; dsimp only [q]
    rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos (by linarith [hV_nn y]) 2)]
    dsimp only [K]; nlinarith [hV_nn y, sq_nonneg (V y)]
  · exact fun n y ↦ ((sat_props n).2.2.2.2.1 (V y) (hV_nn y)).2.1
  · exact fun n y ↦ ((sat_props n).2.2.2.2.1 (V y) (hV_nn y)).2.2.2
  · exact fun n y ↦ mul_nonneg ((sat_props n).2.2.2.2.2 (V y) (hV_nn y)).1 (hV_nn y)
  · intro n y; dsimp only [q]
    nlinarith [((sat_props n).2.2.2.2.2 (V y) (hV_nn y)).2.1, hV_nn y]
  · exact fun y ↦ (sat_tendsto (hV_nn y)).1
  · exact fun y ↦ by simpa only [one_mul] using (sat_tendsto (hV_nn y)).2.mul_const (V y)
  · intro n y
    obtain ⟨hη_nn, hη_le1, hη''_np⟩ := (sat_props n).2.2.2.2.2 (V y) (hV_nn y)
    rw [kolmogorovOperator_one_eq, (hf_derivs n).2.1 y (g y)]
    have hlap : ∑ i : Fin d, fderiv ℝ (fderiv ℝ (f n)) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) ≤
        (K n) ^ 2 / (K n + V y) ^ 2 * (2 * (d : ℝ)) :=
      (Finset.sum_le_sum (g := fun _ : Fin d ↦ (K n) ^ 2 / (K n + V y) ^ 2 * 2) fun i _ ↦ by
        rw [(hf_derivs n).2.2 y _ _,
          show ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)⟫ = 1 by simp,
          mul_one]
        linarith [mul_nonpos_of_nonpos_of_nonneg hη''_np
          (mul_self_nonneg (2 * ⟪y - xStar, EuclideanSpace.single i (1 : ℝ)⟫))]).trans_eq
        (by simp; ring)
    have hcore : -2 * ⟪g y, y - xStar⟫ + 2 * (d : ℝ) ≤ -δ * V y + b₀ := by
      by_cases hy : M ≤ ‖y - xStar‖
      · have h1 := hdrift y hy; dsimp only [V, δ, b₀]
        nlinarith [sq_nonneg M, mul_nonneg (add_nonneg (norm_nonneg (g xStar))
          (mul_nonneg L.coe_nonneg hM)) hM]
      · push Not at hy
        have hgy : ‖g y‖ ≤ ‖g xStar‖ + (L : ℝ) * M := by
          have := hlip.norm_sub_le y xStar
          nlinarith [norm_sub_norm_le (g y) (g xStar), L.coe_nonneg]
        have hin : |⟪g y, y - xStar⟫| ≤ (‖g xStar‖ + (L : ℝ) * M) * M :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul hgy hy.le (norm_nonneg _) (by positivity))
        have hV_le : V y ≤ M ^ 2 + 1 := by
          dsimp only [V]; nlinarith [sq_nonneg (M - ‖y - xStar‖), norm_nonneg (y - xStar)]
        dsimp only [δ, b₀]
        linarith [(abs_le.mp hin).1, mul_le_mul_of_nonneg_left hV_le (show 0 ≤ 2 * ρ by positivity)]
    have hcomb := mul_le_mul_of_nonneg_left hcore hη_nn
    dsimp only [q, K] at hcomb ⊢; rw [real_inner_comm (g y) (y - xStar)]; nlinarith

private lemma expCutoff_derivs_and_bounds (xStar : Euc(d)) {α : ℝ} (hα_pos : 0 < α) (n : ℕ) :
    let φ : Euc(d) → ℝ := fun y ↦ √(1 + ‖y - xStar‖ ^ 2)
    let K : ℝ := (n : ℝ) + 1; let θ : ℝ → ℝ := fun r ↦ K - K ^ 2 / (K + r)
    let θ' : ℝ → ℝ := fun r ↦ K ^ 2 / (K + r) ^ 2; let θ'' : ℝ → ℝ :=
      fun r ↦ -2 * K ^ 2 / (K + r) ^ 3
    let ψ : ℝ → ℝ := fun r ↦ Real.exp (α * θ r); let ψ' : ℝ → ℝ := fun r ↦ α * θ' r * ψ r
    let ψ'' : ℝ → ℝ := fun r ↦ (α * θ'' r + α ^ 2 * (θ' r) ^ 2) * ψ r
    ContDiff ℝ 2 (ψ ∘ φ) ∧
    (∀ y u, fderiv ℝ (ψ ∘ φ) y u = ψ' (φ y) * (⟪y - xStar, u⟫ / φ y)) ∧
    (∀ y u w, fderiv ℝ (fderiv ℝ (ψ ∘ φ)) y u w =
      ψ'' (φ y) * ((⟪y - xStar, u⟫ / φ y) * (⟪y - xStar, w⟫ / φ y)) +
        ψ' (φ y) * (⟪u, w⟫ / φ y - ⟪y - xStar, u⟫ * ⟪y - xStar, w⟫ / (φ y) ^ 3)) ∧
    (∃ M₀ M₁ M₂, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ (∀ y, |(ψ ∘ φ) y| ≤ M₀) ∧
      (∀ y, ‖fderiv ℝ (ψ ∘ φ) y‖ ≤ M₁) ∧ (∀ y, ‖fderiv ℝ (fderiv ℝ (ψ ∘ φ)) y‖ ≤ M₂)) := by
  let φ : Euc(d) → ℝ := fun y ↦ √(1 + ‖y - xStar‖ ^ 2)
  let K : ℝ := (n : ℝ) + 1; let θ : ℝ → ℝ := fun r ↦ K - K ^ 2 / (K + r)
  let θ' : ℝ → ℝ := fun r ↦ K ^ 2 / (K + r) ^ 2; let θ'' : ℝ → ℝ := fun r ↦ -2 * K ^ 2 / (K + r) ^ 3
  let ψ : ℝ → ℝ := fun r ↦ Real.exp (α * θ r); let ψ' : ℝ → ℝ := fun r ↦ α * θ' r * ψ r
  let ψ'' : ℝ → ℝ := fun r ↦ (α * θ'' r + α ^ 2 * (θ' r) ^ 2) * ψ r
  have hφ_ge1 : ∀ y, 1 ≤ φ y := fun y ↦
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖y - xStar‖]))
  have hφ_pos : ∀ y, 0 < φ y := fun y ↦ by linarith [hφ_ge1 y]
  have hnorm_le_φ : ∀ y, ‖y - xStar‖ ≤ φ y := fun y ↦
    (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  obtain ⟨hφ_c2, hφ_d1, hφ_d2⟩ := sqrtQuad_derivs xStar
  obtain ⟨hK1, hη_c2, hη1, hη2, hθ_bd, hθ'_bd⟩ := sat_props n
  have hψ1 : ∀ r, 0 < K + r → HasDerivAt ψ (ψ' r) r := fun r hr ↦ by
    have h1 := ((hη1 r hr).const_mul α).exp; convert h1 using 1; dsimp only [ψ', ψ, θ']; ring
  have hψ2 : ∀ r, 0 < K + r → HasDerivAt ψ' (ψ'' r) r := fun r hr ↦ by
    have h1 := ((hη2 r hr).const_mul α).mul (hψ1 r hr)
    convert h1 using 1; dsimp only [ψ'', ψ', θ'', θ']; ring
  obtain ⟨hc2, hd1, hd2⟩ := comp_scalar_fderiv_and_hessian (ψ := ψ) hφ_c2
    (fun y ↦ Real.contDiff_exp.contDiffAt.comp (φ y)
      (contDiffAt_const.mul (hη_c2 (φ y) (hφ_pos y).le)))
    (fun y ↦ hψ1 (φ y) (by linarith [hφ_pos y])) (fun y ↦ hψ2 (φ y) (by linarith [hφ_pos y]))
    (fun y ↦ Filter.eventually_of_mem (Ioi_mem_nhds (show -K < φ y by linarith [hφ_pos y]))
      fun r hr ↦ hψ1 r (by linarith [mem_Ioi.mp hr]))
  have hfd1 : ∀ y u, fderiv ℝ (ψ ∘ φ) y u = ψ' (φ y) * (⟪y - xStar, u⟫ / φ y) :=
    fun y u ↦ by rw [hd1 y u, hφ_d1 y u]
  have hfd2 : ∀ y u w, fderiv ℝ (fderiv ℝ (ψ ∘ φ)) y u w =
      ψ'' (φ y) * ((⟪y - xStar, u⟫ / φ y) * (⟪y - xStar, w⟫ / φ y)) +
        ψ' (φ y) * (⟪u, w⟫ / φ y - ⟪y - xStar, u⟫ * ⟪y - xStar, w⟫ / (φ y) ^ 3) :=
    fun y u w ↦ by rw [hd2 y u w, hφ_d1 y u, hφ_d1 y w, hφ_d2 y u w]
  let E : ℝ := Real.exp (α * K)
  have hψ_le_E : ∀ y, ψ (φ y) ≤ E := fun y ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hθ_bd (φ y) (hφ_pos y).le).2.2.1 hα_pos.le)
  have hψ'_abs : ∀ y, |ψ' (φ y)| ≤ α * E := fun y ↦ by
    obtain ⟨hnn, hle1, _⟩ := hθ'_bd (φ y) (hφ_pos y).le
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hα_pos.le hnn) (Real.exp_pos _).le)]
    calc α * θ' (φ y) * ψ (φ y) ≤ α * 1 * E := by gcongr; exact hψ_le_E y
      _ = α * E := by ring
  have hdφ : ∀ y u, |⟪y - xStar, u⟫ / φ y| ≤ ‖u‖ := fun y u ↦ by
    rw [abs_div, abs_of_pos (hφ_pos y), div_le_iff₀ (hφ_pos y)]
    exact ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hnorm_le_φ y) (norm_nonneg u))).trans_eq (mul_comm _ _)
  refine ⟨hc2, hfd1, hfd2, E, α * E, (4 * α + α ^ 2) * E, by positivity, by positivity,
    fun y ↦ (abs_of_pos (Real.exp_pos _)).trans_le (hψ_le_E y),
    fun y ↦ opNorm_fderiv_le_of_apply (by positivity) fun u ↦ by
      rw [hfd1 y u, abs_mul]; exact mul_le_mul (hψ'_abs y) (hdφ y u) (abs_nonneg _) (by positivity),
    fun y ↦ opNorm_fderiv_fderiv_le_of_apply (by positivity) fun u w ↦ ?_⟩
  rw [hfd2 y u w]
  have hden : 0 < K + φ y := by linarith [hφ_pos y]
  have hψ''_abs : |ψ'' (φ y)| ≤ (2 * α + α ^ 2) * E := by
    obtain ⟨hnn, hle1, _⟩ := hθ'_bd (φ y) (hφ_pos y).le
    have hθ''_abs : |θ'' (φ y)| ≤ 2 := by
      dsimp only [θ'']; rw [abs_div, abs_mul, abs_neg, abs_of_nonneg zero_le_two,
        abs_of_nonneg (sq_nonneg _), abs_of_nonneg (pow_nonneg hden.le 3),
        div_le_iff₀ (pow_pos hden 3)]
      nlinarith [hφ_ge1 y, sq_nonneg K, sq_nonneg (φ y)]
    dsimp only [ψ'']; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |α * θ'' (φ y) + α ^ 2 * θ' (φ y) ^ 2| ≤ 2 * α + α ^ 2 := by
      have ha : |α * θ'' (φ y)| ≤ 2 * α := by rw [abs_mul, abs_of_pos hα_pos]; nlinarith
      have hb : |α ^ 2 * θ' (φ y) ^ 2| ≤ α ^ 2 := by
        rw [abs_of_nonneg (by positivity)]
        have hsq1 : θ' (φ y) ^ 2 ≤ 1 := by
          rw [sq]; exact (mul_le_of_le_one_right hnn hle1).trans hle1
        exact (mul_le_mul_of_nonneg_left hsq1 (sq_nonneg α)).trans_eq (mul_one _)
      linarith [abs_add_le (α * θ'' (φ y)) (α ^ 2 * θ' (φ y) ^ 2)]
    exact mul_le_mul h1 (hψ_le_E y) (Real.exp_pos _).le (by positivity)
  have hd2φ : |⟪u, w⟫ / φ y - ⟪y - xStar, u⟫ * ⟪y - xStar, w⟫ / (φ y) ^ 3| ≤ 2 * ‖u‖ * ‖w‖ := by
    have h1 : |⟪u, w⟫ / φ y| ≤ ‖u‖ * ‖w‖ := by
      rw [abs_div, abs_of_pos (hφ_pos y), div_le_iff₀ (hφ_pos y)]
      exact (abs_real_inner_le_norm _ _).trans
        (le_mul_of_one_le_right (mul_nonneg (norm_nonneg u) (norm_nonneg w)) (hφ_ge1 y))
    have h2 : |⟪y - xStar, u⟫ * ⟪y - xStar, w⟫ / (φ y) ^ 3| ≤ ‖u‖ * ‖w‖ := by
      rw [show ⟪y - xStar, u⟫ * ⟪y - xStar, w⟫ / (φ y) ^ 3 =
          (⟪y - xStar, u⟫ / φ y) * (⟪y - xStar, w⟫ / φ y) / φ y by field_simp [(hφ_pos y).ne'],
        abs_div, abs_of_pos (hφ_pos y), abs_mul, div_le_iff₀ (hφ_pos y)]
      exact (mul_le_mul (hdφ y u) (hdφ y w) (abs_nonneg _) (norm_nonneg u)).trans
        (le_mul_of_one_le_right (mul_nonneg (norm_nonneg u) (norm_nonneg w)) (hφ_ge1 y))
    linarith [abs_sub (⟪u, w⟫ / φ y) (⟪y - xStar, u⟫ * ⟪y - xStar, w⟫ / (φ y) ^ 3)]
  have ht1 : |ψ'' (φ y) * ((⟪y - xStar, u⟫ / φ y) * (⟪y - xStar, w⟫ / φ y))| ≤
      (2 * α + α ^ 2) * E * ‖u‖ * ‖w‖ := by
    rw [abs_mul (ψ'' (φ y)), abs_mul (⟪y - xStar, u⟫ / φ y)]
    refine (mul_le_mul hψ''_abs (mul_le_mul (hdφ y u) (hdφ y w) (abs_nonneg _) (norm_nonneg u))
      (by positivity) (by positivity)).trans_eq ?_; ring
  have ht2 : |ψ' (φ y) * (⟪u, w⟫ / φ y - ⟪y - xStar, u⟫ * ⟪y - xStar, w⟫ / (φ y) ^ 3)| ≤
      2 * α * E * ‖u‖ * ‖w‖ := by
    rw [abs_mul (ψ' (φ y))]
    refine (mul_le_mul (hψ'_abs y) hd2φ (abs_nonneg _) (by positivity)).trans_eq ?_; ring
  linarith [abs_add_le (ψ'' (φ y) * ((⟪y - xStar, u⟫ / φ y) * (⟪y - xStar, w⟫ / φ y)))
    (ψ' (φ y) * (⟪u, w⟫ / φ y - ⟪y - xStar, u⟫ * ⟪y - xStar, w⟫ / (φ y) ^ 3))]

/-- Exponential Foster–Lyapunov drift bound for `W_α(y) = exp (α * √(1 + ‖y - xStar‖ ^ 2))` under
global Lipschitzness of `g`, linear coercivity `c * ‖x - xStar‖ ≤ ⟪g x, x - xStar⟫` for
`‖x - xStar‖ ≥ M`, and `0 < α ≤ c / 2`. -/
theorem langevinFlow_exp_lyapunov_drift {d : ℕ}
    {g : Euc(d) → Euc(d)} {L : ℝ≥0} (hlip : LipschitzWith L g)
    (xStar : Euc(d)) {c M α : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (hα_pos : 0 < α) (hα_le : α ≤ c / 2)
    (hdrift : ∀ x, M ≤ ‖x - xStar‖ → c * ‖x - xStar‖ ≤ ⟪g x, x - xStar⟫) :
    ∃ δ > 0, ∃ b ≥ 0, ∀ t ≥ 0, ∀ x : Euc(d),
      let μ := (canonicalBrownianMeasure d).map fun a ↦
        pathwiseFlow (-g)
          (fun r ↦ Matrix.toEuclideanLin (diffSqrt (1 : Matrix (Fin d) (Fin d) ℝ))
            (canonicalBrownianProcess d r a)) x t
      Integrable (fun y ↦ Real.exp (α * √(1 + ‖y - xStar‖ ^ 2))) μ ∧
      ∫ y, Real.exp (α * √(1 + ‖y - xStar‖ ^ 2)) ∂μ ≤
        Real.exp (-δ * t) * Real.exp (α * √(1 + ‖x - xStar‖ ^ 2)) + b / δ := by
  let φ : Euc(d) → ℝ := fun y ↦ √(1 + ‖y - xStar‖ ^ 2)
  let W : Euc(d) → ℝ := fun y ↦ Real.exp (α * φ y)
  have hφ_ge1 : ∀ y, 1 ≤ φ y := fun y ↦
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖y - xStar‖]))
  have hφ_pos : ∀ y, 0 < φ y := fun y ↦ by linarith [hφ_ge1 y]
  have hφ_sq : ∀ y, φ y ^ 2 = 1 + ‖y - xStar‖ ^ 2 := fun y ↦ Real.sq_sqrt (by positivity)
  have hnorm_le_φ : ∀ y, ‖y - xStar‖ ≤ φ y := fun y ↦
    (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  have hφ_c2 : ContDiff ℝ 2 φ := (sqrtQuad_derivs xStar).1
  let K : ℕ → ℝ := fun n ↦ (n : ℝ) + 1; let θ : ℕ → ℝ → ℝ := fun n r ↦ K n - (K n) ^ 2 / (K n + r)
  let θ' : ℕ → ℝ → ℝ := fun n r ↦ (K n) ^ 2 / (K n + r) ^ 2
  let θ'' : ℕ → ℝ → ℝ := fun n r ↦ -2 * (K n) ^ 2 / (K n + r) ^ 3
  let ψ : ℕ → ℝ → ℝ := fun n r ↦ Real.exp (α * θ n r)
  let ψ' : ℕ → ℝ → ℝ := fun n r ↦ α * θ' n r * ψ n r
  let ψ'' : ℕ → ℝ → ℝ := fun n r ↦ (α * θ'' n r + α ^ 2 * (θ' n r) ^ 2) * ψ n r
  let f : ℕ → Euc(d) → ℝ := fun n ↦ ψ n ∘ φ
  let q : ℕ → Euc(d) → ℝ := fun n y ↦ θ' n (φ y) * f n y
  have hψ_derivs := fun n ↦ expCutoff_derivs_and_bounds xStar hα_pos n
  let δ : ℝ := α * c / 8; let R₁ : ℝ := max M (max 2 (8 * (d : ℝ) / c))
  let C_loc : ℝ := (‖g xStar‖ + (L : ℝ) * R₁) * R₁ + α + (d : ℝ) + c / 8
  let b₀ : ℝ := α * Real.exp (α * (1 + R₁)) * C_loc
  have hR₁_nn : 0 ≤ R₁ := le_trans hM (le_max_left _ _)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hCloc_nn : 0 ≤ C_loc := by dsimp only [C_loc]; positivity
  have hb₀_nn : 0 ≤ b₀ := by dsimp only [b₀]; positivity
  have hlip_neg : LipschitzWith L (-g) := fun x y ↦ by simpa [edist_neg_neg] using hlip x y
  refine ⟨δ, hδ_pos, b₀, hb₀_nn,
    lyapunov_drift_of_cutoff_seq (f := f) (q := q) (isStandardBrownianVec_canonical d)
      Matrix.PosSemidef.one hlip_neg
      (Real.continuous_exp.comp (continuous_const.mul hφ_c2.continuous))
      (fun _ ↦ (Real.exp_pos _).le) hδ_pos hb₀_nn (fun n ↦ (hψ_derivs n).1)
      (fun n ↦ (hψ_derivs n).2.2.2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro n; have hK1 := (sat_props n).1
    exact (continuous_const.div ((continuous_const.add hφ_c2.continuous).pow 2)
      fun y ↦ pow_ne_zero 2 (by dsimp only [Pi.add_apply]; linarith [hφ_pos y])).mul
      (hψ_derivs n).1.continuous
  · intro n; obtain ⟨_, _, _, _, hθ_bd, hθ'_bd⟩ := sat_props n
    refine ⟨Real.exp (α * K n), fun y ↦ (mul_le_mul (hθ'_bd (φ y) (hφ_pos y).le).2.1
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hθ_bd (φ y) (hφ_pos y).le).2.2.1 hα_pos.le))
      (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _)⟩
  · exact fun _ _ ↦ (Real.exp_pos _).le
  · exact fun n y ↦ Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ((sat_props n).2.2.2.2.1 (φ y) (hφ_pos y).le).2.2.2 hα_pos.le)
  · exact fun n y ↦ mul_nonneg ((sat_props n).2.2.2.2.2 (φ y) (hφ_pos y).le).1 (Real.exp_pos _).le
  · intro n y; dsimp only [q]
    have hf_le : f n y ≤ W y := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ((sat_props n).2.2.2.2.1 (φ y) (hφ_pos y).le).2.2.2 hα_pos.le)
    exact (mul_le_mul ((sat_props n).2.2.2.2.2 (φ y) (hφ_pos y).le).2.1 hf_le
      (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _)
  · exact fun y ↦ (Real.continuous_exp.tendsto _).comp ((sat_tendsto (hφ_pos y).le).1.const_mul α)
  · intro y
    simpa only [one_mul, q, f, ψ, Function.comp, Pi.mul_apply] using
      (sat_tendsto (hφ_pos y).le).2.mul
        ((Real.continuous_exp.tendsto _).comp ((sat_tendsto (hφ_pos y).le).1.const_mul α))
  · intro n y
    obtain ⟨_, _, _, _, hθ_bd, hθ'_bd⟩ := sat_props n
    obtain ⟨hθ'_nn, hθ'_le1, hθ''_np⟩ := hθ'_bd (φ y) (hφ_pos y).le
    rw [kolmogorovOperator_one_eq, (hψ_derivs n).2.1 y (g y)]
    have hψ''_le : ψ'' n (φ y) ≤ α ^ 2 * θ' n (φ y) * f n y := by
      dsimp only [ψ'', f, Function.comp]
      have h1 : α * θ'' n (φ y) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα_pos.le hθ''_np
      have h2 : θ' n (φ y) ^ 2 ≤ θ' n (φ y) := by
        rw [sq]; exact mul_le_of_le_one_right hθ'_nn hθ'_le1
      have h3 : α * θ'' n (φ y) + α ^ 2 * θ' n (φ y) ^ 2 ≤ α ^ 2 * θ' n (φ y) := by
        linarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg α)]
      exact (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans_eq (by ring)
    have hsum_sq : ∑ i : Fin d, (⟪y - xStar, EuclideanSpace.single i (1 : ℝ)⟫ / φ y) ^ 2 ≤ 1 := by
      simp_rw [show ∀ i : Fin d, ⟪y - xStar, EuclideanSpace.single i (1 : ℝ)⟫ = (y - xStar) i from
        fun i ↦ by simp [EuclideanSpace.inner_single_right], div_pow, ← Finset.sum_div]
      rw [div_le_one (pow_pos (hφ_pos y) 2), hφ_sq y]
      have : ∑ i : Fin d, ((y - xStar) i) ^ 2 = ‖y - xStar‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
      linarith
    have hsum_lap : ∑ i : Fin d, fderiv ℝ (fderiv ℝ (f n)) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) ≤
        α * θ' n (φ y) * f n y * (α + (d : ℝ) / φ y) := by
      have hsplit : ∑ i : Fin d, fderiv ℝ (fderiv ℝ (f n)) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
          ψ'' n (φ y) * ∑ i : Fin d, (⟪y - xStar, EuclideanSpace.single i (1 : ℝ)⟫ / φ y) ^ 2 +
            ψ' n (φ y) * ∑ i : Fin d,
              (⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)⟫ / φ y -
                ⟪y - xStar, EuclideanSpace.single i (1 : ℝ)⟫ *
                  ⟪y - xStar, EuclideanSpace.single i (1 : ℝ)⟫ / (φ y) ^ 3) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [(hψ_derivs n).2.2.1 y _ _]; ring
      rw [hsplit]
      have hpart1 : ψ'' n (φ y) *
          ∑ i : Fin d, (⟪y - xStar, EuclideanSpace.single i (1 : ℝ)⟫ / φ y) ^ 2 ≤
          α ^ 2 * θ' n (φ y) * f n y := by
        rcases le_or_gt (ψ'' n (φ y)) 0 with hle0 | hgt0
        · exact (mul_nonpos_of_nonpos_of_nonneg hle0
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
            (mul_nonneg (by positivity) (Real.exp_pos _).le)
        · exact (mul_le_of_le_one_right hgt0.le hsum_sq).trans hψ''_le
      have hpart2 : ∑ i : Fin d,
          (⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)⟫ / φ y -
            ⟪y - xStar, EuclideanSpace.single i (1 : ℝ)⟫ *
              ⟪y - xStar, EuclideanSpace.single i (1 : ℝ)⟫ / (φ y) ^ 3) ≤ (d : ℝ) / φ y :=
        (Finset.sum_le_sum (g := fun _ : Fin d ↦ (1 : ℝ) / φ y) fun i _ ↦ by
          rw [show ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)⟫ = 1 by simp]
          linarith [div_nonneg (mul_self_nonneg ⟪y - xStar, EuclideanSpace.single i (1 : ℝ)⟫)
            (pow_nonneg (hφ_pos y).le 3)]).trans_eq (by simp [div_eq_mul_inv])
      have hpart2' := mul_le_mul_of_nonneg_left hpart2
        (show 0 ≤ ψ' n (φ y) from mul_nonneg (mul_nonneg hα_pos.le hθ'_nn) (Real.exp_pos _).le)
      dsimp only [ψ', f, Function.comp] at hpart1 hpart2' ⊢
      have hcomb_eq : α ^ 2 * θ' n (φ y) * ψ n (φ y) +
          α * θ' n (φ y) * ψ n (φ y) * ((d : ℝ) / φ y) =
          α * θ' n (φ y) * ψ n (φ y) * (α + (d : ℝ) / φ y) := by ring
      linarith
    have hgen_le : -(ψ' n (φ y) * (⟪y - xStar, g y⟫ / φ y)) +
        ∑ i : Fin d, fderiv ℝ (fderiv ℝ (f n)) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) ≤
        α * q n y * (-⟪g y, y - xStar⟫ / φ y + α + (d : ℝ) / φ y) := by
      rw [real_inner_comm (g y) (y - xStar)]
      dsimp only [ψ', q, f, Function.comp] at hsum_lap ⊢
      have hgen_eq : -(α * θ' n (φ y) * ψ n (φ y) * (⟪g y, y - xStar⟫ / φ y)) +
          α * θ' n (φ y) * ψ n (φ y) * (α + (d : ℝ) / φ y) =
          α * (θ' n (φ y) * ψ n (φ y)) * (-⟪g y, y - xStar⟫ / φ y + α + (d : ℝ) / φ y) := by ring
      linarith
    have hq_nn' : 0 ≤ α * q n y := mul_nonneg hα_pos.le (mul_nonneg hθ'_nn (Real.exp_pos _).le)
    refine hgen_le.trans ?_
    by_cases hy : R₁ ≤ ‖y - xStar‖
    · have hy2 : 2 ≤ ‖y - xStar‖ := ((le_max_left _ _).trans (le_max_right _ _)).trans hy
      have hratio : (3 : ℝ) / 4 ≤ ‖y - xStar‖ / φ y := by
        rw [div_le_div_iff₀ (by norm_num) (hφ_pos y), show 3 * φ y = √(9 * (1 + ‖y - xStar‖ ^ 2)) by
          rw [Real.sqrt_mul (by norm_num), show (√9 : ℝ) = 3 by
            rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]], Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        have h4 : (4 : ℝ) ≤ ‖y - xStar‖ ^ 2 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hy2 2; norm_num at this; exact this
        linarith [show (4 * ‖y - xStar‖) ^ 2 = 16 * ‖y - xStar‖ ^ 2 by ring]
      have hd_le : (d : ℝ) / φ y ≤ c / 8 := by
        rw [div_le_div_iff₀ (hφ_pos y) (by norm_num)]
        linarith [(div_le_iff₀ hc).mp
          ((((le_max_right _ _).trans (le_max_right _ _)).trans hy).trans (hnorm_le_φ y))]
      have hdrift_div : c * (3 / 4) ≤ ⟪g y, y - xStar⟫ / φ y := by
        rw [le_div_iff₀ (hφ_pos y)]
        linarith [hdrift y ((le_max_left _ _).trans hy),
          mul_le_mul_of_nonneg_left ((le_div_iff₀ (hφ_pos y)).mp hratio) hc.le]
      have hbr : -⟪g y, y - xStar⟫ / φ y + α + (d : ℝ) / φ y ≤ -(c / 8) := by rw [neg_div]; linarith
      have hmul := mul_le_mul_of_nonneg_left hbr hq_nn'; dsimp only [δ]; linarith
    · push Not at hy
      have hgy : ‖g y‖ ≤ ‖g xStar‖ + (L : ℝ) * R₁ := by
        linarith [hlip.norm_sub_le y xStar, mul_le_mul_of_nonneg_left hy.le L.coe_nonneg,
          norm_sub_norm_le (g y) (g xStar)]
      have hin : |⟪g y, y - xStar⟫| ≤ (‖g xStar‖ + (L : ℝ) * R₁) * R₁ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul hgy hy.le (norm_nonneg _) (by positivity))
      have hneg_div : -⟪g y, y - xStar⟫ / φ y ≤ (‖g xStar‖ + (L : ℝ) * R₁) * R₁ := by
        rw [div_le_iff₀ (hφ_pos y)]
        linarith [(abs_le.mp hin).1, mul_le_mul_of_nonneg_left (hφ_ge1 y)
          (show 0 ≤ (‖g xStar‖ + (L : ℝ) * R₁) * R₁ by positivity)]
      have hbr : -⟪g y, y - xStar⟫ / φ y + α + (d : ℝ) / φ y + c / 8 ≤ C_loc := by
        dsimp only [C_loc]; linarith [div_le_self (Nat.cast_nonneg d) (hφ_ge1 y)]
      have hφ_ub : φ y ≤ 1 + R₁ := Real.sqrt_le_iff.mpr ⟨by linarith, by
        linarith [pow_le_pow_left₀ (norm_nonneg _) hy.le 2,
          show (1 + R₁) ^ 2 = 1 + 2 * R₁ + R₁ ^ 2 by ring]⟩
      have hq_ub : q n y ≤ Real.exp (α * (1 + R₁)) :=
        (mul_le_mul hθ'_le1 (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          ((hθ_bd (φ y) (hφ_pos y).le).2.2.2.trans hφ_ub) hα_pos.le))
          (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _)
      have h1 : α * q n y * (-⟪g y, y - xStar⟫ / φ y + α + (d : ℝ) / φ y + c / 8) ≤ b₀ :=
        (mul_le_mul_of_nonneg_left hbr hq_nn').trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_ub hα_pos.le) hCloc_nn)
      dsimp only [δ]; linarith

end CutoffCalculus

end PaperLib.ProbabilityTheory
