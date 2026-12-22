module

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.Basic
public import PaperLib.Analysis.LaplaceTransform.EulerBinomialAcceleration
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Exact Aliasing Error, Geometric Bounds, Closed Forms, and Euler Acceleration

Proves the exact continuous aliasing error series for Abate–Whitt Laplace inversion under Dini and
exponential right-derivative bounds, derives uniform geometric bounds, evaluates exponential and
discontinuous step closed forms, and couples partial sums with Euler binomial acceleration.

## Main declarations

- `abateWhittDisc_sub_eq_tsum_of_dini`, `summable_abateWhittTerm_of_hasDeriv_right`,
  `abateWhittDisc_sub_eq_tsum_of_hasDeriv_right`,
  `abateWhittDisc_sub_eq_tsum_of_bounded_hasDeriv_right`: exact continuous aliasing error series.
- `abateWhittDisc_sub_nonneg_of_bounded_hasDeriv_right`, `tsum_abateWhittAliasingTerm_le_exp_div`,
  `abateWhittDisc_sub_le_exp_div_of_bounded_hasDeriv_right`: uniform geometric error bounds.
- `abateWhittDisc_exp_neg_mul`, `abateWhittDisc_indicator_Icc_eq_half`,
  `abateWhittDisc_indicator_Icc_zero_one_lt_aliasing`, `abateWhittEulerApprox`,
  `tendsto_abateWhittEulerApprox_atTop`: exponential/jump evaluations and Euler acceleration.
-/

@[expose] public section

section AliasingError

open Filter intervalIntegral LaplaceTransform MeasureTheory Real Set

private lemma tendsto_setIntegral_Ioc_inv_succ {h : ℝ → ℝ} (hh : IntegrableOn h (Ioi 0)) :
    Tendsto (fun N : ℕ ↦ ∫ t in Ioc (1 / ((N : ℝ) + 1)) ((N : ℝ) + 1), h t) atTop
      (nhds (∫ t in Ioi 0, h t)) := by
  have hc : AECover (volume.restrict (Ioi (0 : ℝ))) atTop
      (fun N : ℕ ↦ Ioc (1 / ((N : ℝ) + 1)) ((N : ℝ) + 1)) :=
    (aecover_Ioi_of_Ioi tendsto_one_div_add_atTop_nhds_zero_nat).inter
      (aecover_Iic (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
  refine (hc.integral_tendsto_of_countably_generated hh).congr fun N ↦ ?_
  rw [Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by positivity)))]

private lemma abs_tsum_le_div_one_sub {F : ℕ → ℝ} {C r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hF : ∀ m, |F m| ≤ C * r ^ m) : |∑' m : ℕ, F m| ≤ C / (1 - r) := by
  have hsm : Summable (fun m : ℕ ↦ C * r ^ m) := (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have hsa : Summable (fun m : ℕ ↦ |F m|) := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hF hsm
  have hts := norm_tsum_le_tsum_norm (f := F) hsa; simp only [Real.norm_eq_abs] at hts
  exact (hts.trans (Summable.tsum_le_tsum hF hsa hsm)).trans_eq
    (by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]; ring)

private lemma hasDerivAt_exp_const_mul (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ exp (c * s)) (c * exp (c * t)) t :=
  (((hasDerivAt_id' t).const_mul c).exp).congr_deriv (by ring)

private lemma hasDerivWithinAt_damped_of_hasDeriv_right {f : ℝ → ℝ} {σ d t : ℝ}
    (hderiv : HasDerivWithinAt f d (Ioi t) t) : HasDerivWithinAt (fun s : ℝ ↦ exp (-σ * s) * f s)
      (exp (-σ * t) * (d - σ * f t)) (Ioi t) t :=
  ((hasDerivAt_exp_const_mul (-σ) t).hasDerivWithinAt.mul hderiv).congr_deriv (by ring)

private lemma damped_val_bound {f : ℝ → ℝ} {σ γ C t : ℝ} (ht : 0 < t)
    (hf : ∀ s > 0, |f s| ≤ C * exp (γ * s)) :
    |exp (-σ * t) * f t| ≤ max C 0 * exp (-(σ - γ) * t) := by
  rw [abs_mul, abs_of_pos (exp_pos _)]
  exact (mul_le_mul_of_nonneg_left ((hf t ht).trans (mul_le_mul_of_nonneg_right
    (le_max_left C 0) (exp_nonneg _))) (exp_nonneg _)).trans_eq
    (by rw [mul_left_comm, ← exp_add]; congr 2; ring)

private lemma damped_deriv_bound {f f' : ℝ → ℝ} {σ γ C C' t : ℝ} (ht : 0 < t)
    (hf : ∀ s > 0, |f s| ≤ C * exp (γ * s)) (hf' : ∀ s > 0, |f' s| ≤ C' * exp (γ * s)) :
    |exp (-σ * t) * (f' t - σ * f t)| ≤ (max C' 0 + |σ| * max C 0) * exp (-(σ - γ) * t) := by
  rw [abs_mul, abs_of_pos (exp_pos _)]
  have h1 : |f' t - σ * f t| ≤ (max C' 0 + |σ| * max C 0) * exp (γ * t) := by
    calc |f' t - σ * f t| ≤ |f' t| + |σ * f t| := abs_sub _ _
      _ = |f' t| + |σ| * |f t| := by rw [abs_mul]
      _ ≤ max C' 0 * exp (γ * t) + |σ| * (max C 0 * exp (γ * t)) := add_le_add
          ((hf' t ht).trans (mul_le_mul_of_nonneg_right (le_max_left C' 0) (exp_nonneg _)))
          (mul_le_mul_of_nonneg_left ((hf t ht).trans (mul_le_mul_of_nonneg_right
            (le_max_left C 0) (exp_nonneg _))) (abs_nonneg _))
      _ = (max C' 0 + |σ| * max C 0) * exp (γ * t) := by ring
  exact (mul_le_mul_of_nonneg_left h1 (exp_nonneg _)).trans_eq
    (by rw [mul_left_comm, ← exp_add]; congr 2; ring)

/-- Exact continuous aliasing error identity under the symmetric Dini condition at $x > 0$. -/
theorem abateWhittDisc_sub_eq_tsum_of_dini {f : ℝ → ℝ} {a x δ : ℝ} (hx : 0 < x)
    (hf : IntegrableOn (fun t ↦ exp (-(a / (2 * x)) * t) * f t) (Ioi 0))
    (hsum_lap : Summable (fun k : ℕ ↦ abateWhittTerm f a x (k + 1)))
    (hsum_alias : Summable (abateWhittAliasingTerm f a x)) (hδ_pos : 0 < δ) (hδ_le : δ ≤ x)
    (hdini : IntervalIntegrable (fun τ : ℝ ↦ (abateWhittFoldedProfile f a x (x + τ) +
      abateWhittFoldedProfile f a x (x - τ) - 2 * abateWhittFoldedProfile f a x x) / τ)
      volume 0 δ) :
    abateWhittDisc f a x - f x = ∑' k : ℕ, abateWhittAliasingTerm f a x k := by
  rw [tendsto_nhds_unique (tendsto_abateWhittPartialSum_of_summable hsum_lap)
    (tendsto_abateWhittPartialSum_of_dini hx hf hδ_pos hδ_le hdini),
    exp_half_mul_abateWhittFoldedProfile_self hx.ne' hsum_alias, add_sub_cancel_left]

/-- Damped half-line integrability under $|f(t)| \le C e^{\gamma t}$ for $\gamma < a / (2x)$. -/
theorem integrableOn_exp_neg_div_two_mul_of_exp_bound {f : ℝ → ℝ} {a x γ C : ℝ}
    (hγ : γ < a / (2 * x)) (hcont : ContinuousOn f (Ioi 0))
    (hf : ∀ t > 0, |f t| ≤ C * exp (γ * t)) :
    IntegrableOn (fun t ↦ exp (-(a / (2 * x)) * t) * f t) (Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sub_pos.mpr hγ)) 0).const_mul
    (max C 0)).mono' (((Continuous.continuousOn (by fun_prop)).mul hcont).aestronglyMeasurable
    measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simpa only [Real.norm_eq_abs] using damped_val_bound ht hf

/-- `abateWhittAliasingTerm` is summable under $|f(t)| \le C e^{\gamma t}$ ($\gamma < a / (2x)$). -/
theorem summable_abateWhittAliasingTerm_of_exp_bound {f : ℝ → ℝ} {a x γ C : ℝ} (hx : 0 < x)
    (hγ : γ < a / (2 * x)) (hf : ∀ t > 0, |f t| ≤ C * exp (γ * t)) :
    Summable (abateWhittAliasingTerm f a x) := by
  let r : ℝ := exp (-(a - 2 * γ * x)); have hr0 : 0 ≤ r := exp_nonneg _
  have hr1 : r < 1 := exp_lt_one_iff.mpr (by
    have hmul := mul_lt_mul_of_pos_right hγ (by positivity : 0 < 2 * x)
    rw [div_mul_cancel₀ _ (by positivity)] at hmul; linarith)
  have hmaj : Summable (fun k : ℕ ↦ (max C 0 * exp (γ * x) * r) * r ^ k) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  refine hmaj.of_norm_bounded fun k ↦ ?_
  have htk : 0 < (2 * ((k + 1 : ℕ) : ℝ) + 1) * x := by positivity
  rw [Real.norm_eq_abs, abateWhittAliasingTerm_def, abs_mul, abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left ((hf _ htk).trans (mul_le_mul_of_nonneg_right
    (le_max_left C 0) (exp_nonneg _))) (exp_nonneg _)).trans_eq ?_
  dsimp [r]; rw [mul_left_comm, ← exp_add, mul_assoc (max C 0), mul_assoc (max C 0),
    ← exp_natCast_mul, ← exp_add, ← exp_add]; congr 2; push_cast; ring

private lemma aestronglyMeasurable_of_hasDeriv_right {f f' : ℝ → ℝ} (hcont : ContinuousOn f (Ioi 0))
    (hderiv : ∀ t > 0, HasDerivWithinAt f (f' t) (Ioi t) t) :
    AEStronglyMeasurable f' (volume.restrict (Ioi 0)) := by
  let dq : ℕ → ℝ → ℝ := fun n t ↦ ((n : ℝ) + 1) * (f (t + 1 / ((n : ℝ) + 1)) - f t)
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := dq) (fun n ↦ ?_) ?_
  · refine (ContinuousOn.const_smul (ContinuousOn.sub (hcont.comp
      (Continuous.continuousOn (by fun_prop)) fun t ht ↦ mem_Ioi.mpr
        (lt_add_of_pos_of_le (mem_Ioi.mp ht) (by positivity))) hcont)
      ((n : ℝ) + 1)).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hslope := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp (hderiv t ht)
    let s : ℕ → ℝ := fun n ↦ t + 1 / ((n : ℝ) + 1)
    have hnhds : Tendsto s atTop (nhdsWithin t (Ioi t)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n ↦ mem_Ioi.mpr (lt_add_of_pos_right t (by positivity))⟩
      simpa only [add_zero] using
        (tendsto_const_nhds (x := t)).add tendsto_one_div_add_atTop_nhds_zero_nat
    refine (hslope.comp hnhds).congr fun n ↦ ?_
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [Function.comp_apply, slope_def_field, s, dq]; field_simp [hn]; ring

private lemma integrableOn_damped_deriv_of_hasDeriv_right {f f' : ℝ → ℝ} {a x γ C C' : ℝ}
    (hγ : γ < a / (2 * x)) (hcont : ContinuousOn f (Ioi 0))
    (hderiv : ∀ t > 0, HasDerivWithinAt f (f' t) (Ioi t) t)
    (hf : ∀ t > 0, |f t| ≤ C * exp (γ * t)) (hf' : ∀ t > 0, |f' t| ≤ C' * exp (γ * t)) :
    IntegrableOn (fun t ↦ exp (-(a / (2 * x)) * t) * (f' t - (a / (2 * x)) * f t)) (Ioi 0) := by
  let σ : ℝ := a / (2 * x); have hδ : 0 < σ - γ := sub_pos.mpr hγ
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0).const_mul
    (max C' 0 + |σ| * max C 0)).mono'
    (((Continuous.continuousOn (by fun_prop)).aestronglyMeasurable measurableSet_Ioi).mul
      ((aestronglyMeasurable_of_hasDeriv_right hcont hderiv).sub
        ((hcont.aestronglyMeasurable measurableSet_Ioi).const_mul σ))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simpa only [Real.norm_eq_abs] using damped_deriv_bound ht hf hf'

/-- Integration by parts for $\mathrm{Re}(\mathcal{L}\{f\}(s_k))$ ($k \ge 1$) via $f'$. -/
theorem re_laplaceTransform_abateWhittFreq_eq_neg_div_mul_integral_sin
    {f f' : ℝ → ℝ} {a x γ C C' : ℝ} {k : ℕ} (hx : 0 < x) (hγ : γ < a / (2 * x))
    (hcont : ContinuousOn f (Ioi 0)) (hderiv : ∀ t > 0, HasDerivWithinAt f (f' t) (Ioi t) t)
    (hf : ∀ t > 0, |f t| ≤ C * exp (γ * t)) (hf' : ∀ t > 0, |f' t| ≤ C' * exp (γ * t))
    (hk : 1 ≤ k) : (laplaceTransform f (abateWhittFreq a x k)).re = -(x / ((k : ℝ) * Real.pi)) *
      ∫ t in Ioi (0 : ℝ), exp (-(a / (2 * x)) * t) * (f' t - (a / (2 * x)) * f t) *
        sin ((k : ℝ) * Real.pi / x * t) := by
  have hx_ne : x ≠ 0 := hx.ne'; let σ : ℝ := a / (2 * x); let δ : ℝ := σ - γ
  have hδ : 0 < δ := sub_pos.mpr hγ; let C₀ : ℝ := max C 0
  let g : ℝ → ℝ := fun t ↦ exp (-σ * t) * f t
  let g' : ℝ → ℝ := fun t ↦ exp (-σ * t) * (f' t - σ * f t)
  have hg_int : IntegrableOn g (Ioi 0) := integrableOn_exp_neg_div_two_mul_of_exp_bound hγ hcont hf
  have hg'_int : IntegrableOn g' (Ioi 0) :=
    integrableOn_damped_deriv_of_hasDeriv_right hγ hcont hderiv hf hf'
  let ω : ℝ := (k : ℝ) * Real.pi / x; have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hω : 0 < ω := by dsimp [ω]; positivity
  let S : ℕ → Set ℝ := fun N ↦ Ioc (1 / ((N : ℝ) + 1)) ((N : ℝ) + 1)
  have ht1 := tendsto_setIntegral_Ioc_inv_succ (integrableOn_mul_unit_bdd
    (fun t ↦ cos (ω * t)) hg_int (by fun_prop) fun _ ↦ abs_cos_le_one _)
  have ht2 := tendsto_setIntegral_Ioc_inv_succ (integrableOn_mul_unit_bdd
    (fun t ↦ sin (ω * t)) hg'_int (by fun_prop) fun _ ↦ abs_sin_le_one _)
  have hb_top : Tendsto (fun N : ℕ ↦ g ((N : ℝ) + 1) * (sin (ω * ((N : ℝ) + 1)) / ω))
      atTop (nhds 0) := by
    have hexp0 : Tendsto (fun N : ℕ ↦ exp (-(δ * ((N : ℝ) + 1)))) atTop (nhds 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hδ
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    have hlim0 : Tendsto (fun N : ℕ ↦ C₀ / ω * exp (-(δ * ((N : ℝ) + 1)))) atTop (nhds 0) := by
      simpa only [mul_zero] using hexp0.const_mul (C₀ / ω)
    refine squeeze_zero_norm (fun N ↦ ?_) hlim0
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hω]
    exact (mul_le_mul (damped_val_bound hN hf)
      (div_le_div_of_nonneg_right (abs_sin_le_one _) hω.le)
      (by positivity) (by positivity)).trans_eq (by dsimp [C₀, δ]; ring_nf)
  have hb_bot : Tendsto (fun N : ℕ ↦ g (1 / ((N : ℝ) + 1)) *
      (sin (ω * (1 / ((N : ℝ) + 1))) / ω)) atTop (nhds 0) := by
    have hlim0 : Tendsto (fun N : ℕ ↦ C₀ * exp |γ - σ| * (1 / ((N : ℝ) + 1))) atTop (nhds 0) := by
      simpa only [mul_zero] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (C₀ * exp |γ - σ|)
    refine squeeze_zero_norm (fun N ↦ ?_) hlim0
    have hε : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
    have hε1 : 1 / ((N : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hω]
    have hgε : |g (1 / ((N : ℝ) + 1))| ≤ C₀ * exp |γ - σ| := by
      refine (damped_val_bound hε hf).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
        (le_max_right C 0))
      refine (le_abs_self _).trans ((abs_mul _ _).trans_le ?_)
      rw [abs_neg, abs_sub_comm, abs_of_pos hε]; exact mul_le_of_le_one_right (abs_nonneg _) hε1
    have hsinε : |sin (ω * (1 / ((N : ℝ) + 1)))| / ω ≤ 1 / ((N : ℝ) + 1) := by
      rw [div_le_iff₀ hω]; exact abs_sin_le_abs.trans_eq
        (by rw [abs_mul, abs_of_pos hω, abs_of_pos hε, mul_comm])
    exact mul_le_mul hgε hsinε (by positivity) (by positivity)
  have hstep : ∀ N : ℕ, (∫ t in S N, g t * cos (ω * t)) =
      g ((N : ℝ) + 1) * (sin (ω * ((N : ℝ) + 1)) / ω) -
        g (1 / ((N : ℝ) + 1)) * (sin (ω * (1 / ((N : ℝ) + 1))) / ω) -
        (1 / ω) * ∫ t in S N, g' t * sin (ω * t) := fun N ↦ by
    let aN : ℝ := 1 / ((N : ℝ) + 1); let bN : ℝ := (N : ℝ) + 1; have haN : 0 < aN := by positivity
    have habN : aN ≤ bN := (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])
      (by positivity)).trans (by dsimp [bN]; linarith [Nat.cast_nonneg (α := ℝ) N])
    have hu_cont : ContinuousOn g (uIcc aN bN) := (Continuous.continuousOn (by fun_prop)).mul
      (hcont.mono fun t ht ↦ by rw [uIcc_of_le habN] at ht; exact lt_of_lt_of_le haN ht.1)
    have hu_deriv : ∀ t ∈ Ioo (min aN bN) (max aN bN), HasDerivWithinAt g (g' t) (Ioi t) t :=
      fun t ht ↦ by
        rw [min_eq_left habN] at ht
        exact hasDerivWithinAt_damped_of_hasDeriv_right (hderiv t (lt_trans haN ht.1))
    have hv_deriv : ∀ t ∈ Ioo (min aN bN) (max aN bN),
        HasDerivWithinAt (fun s : ℝ ↦ sin (ω * s) / ω) (cos (ω * t)) (Ioi t) t :=
      fun t _ ↦ ((((hasDerivAt_sin (ω * t)).comp t
        ((hasDerivAt_id t).const_mul ω)).div_const ω).congr_deriv
        (by field_simp [hω.ne'])).hasDerivWithinAt
    have hu'_int : IntervalIntegrable g' volume aN bN :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le habN).mpr
        (hg'_int.mono_set fun t ht ↦ lt_trans haN ht.1)
    have hparts := integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
      hu_cont (Continuous.continuousOn (by fun_prop)) hu_deriv hv_deriv hu'_int
      (Continuous.intervalIntegrable (by fun_prop) aN bN)
    rw [← integral_of_le habN, hparts, ← integral_of_le habN, ← intervalIntegral.integral_const_mul]
    dsimp only [aN, bN]; congr 1; exact integral_congr fun t _ ↦ by ring
  have heq := tendsto_nhds_unique ht1
    (((hb_top.sub hb_bot).sub (ht2.const_mul _)).congr fun N ↦ (hstep N).symm)
  simp only [sub_zero, zero_sub] at heq; dsimp only [g, g', σ, ω] at heq
  rw [abateWhittFreq_eq_add_I a hx_ne k, re_laplaceTransform_eq_integral_cos hg_int, heq]
  field_simp [hx_ne, hk_pos.ne', Real.pi_ne_zero]

private lemma integral_sin_mul_sin_two_mul {x : ℝ} (hx : 0 < x) (j k : ℕ) (hj : 1 ≤ j)
    (hk : 1 ≤ k) :
    (∫ u in (0 : ℝ)..(2 * x), sin ((j : ℝ) * Real.pi * u / x) * sin ((k : ℝ) * Real.pi * u / x)) =
      if j = k then x else 0 := by
  have hx_ne : x ≠ 0 := hx.ne'
  have hint_cos : ∀ r : ℤ, (∫ u in (0 : ℝ)..(2 * x), cos ((r : ℝ) * Real.pi * u / x)) =
      if r = 0 then 2 * x else 0 := fun r ↦ by
    split_ifs with hr
    · subst hr; simp
    · set c : ℝ := (r : ℝ) * Real.pi / x
      have hc : c ≠ 0 := div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hr) Real.pi_ne_zero) hx_ne
      have hderiv : ∀ u ∈ uIcc (0 : ℝ) (2 * x), HasDerivAt (fun v : ℝ ↦ sin (c * v) / c)
          (cos ((r : ℝ) * Real.pi * u / x)) u := fun u _ ↦ by
        have hin : HasDerivAt (fun v : ℝ ↦ c * v) c u := by
          simpa using (hasDerivAt_id u).const_mul c
        exact (((hasDerivAt_sin (c * u)).comp u hin).div_const c).congr_deriv
          (by rw [mul_div_cancel_right₀ _ hc]; congr 1; dsimp [c]; ring)
      rw [integral_eq_sub_of_hasDerivAt hderiv
        ((Continuous.intervalIntegrable (by fun_prop)) 0 (2 * x)),
        show c * (2 * x) = ((2 * r : ℤ) : ℝ) * Real.pi by dsimp [c]; push_cast; field_simp [hx_ne],
        sin_int_mul_pi, mul_zero, sin_zero, zero_div, sub_self]
  have hpt : ∀ u : ℝ, sin ((j : ℝ) * Real.pi * u / x) * sin ((k : ℝ) * Real.pi * u / x) =
      (1 / 2) * (cos (((j : ℤ) - (k : ℤ) : ℤ) * Real.pi * u / x) -
        cos (((j : ℤ) + (k : ℤ) : ℤ) * Real.pi * u / x)) := fun u ↦ by
    rw [show (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * u / x =
        (j : ℝ) * Real.pi * u / x - (k : ℝ) * Real.pi * u / x by push_cast; ring,
      show (((j : ℤ) + (k : ℤ) : ℤ) : ℝ) * Real.pi * u / x =
        (j : ℝ) * Real.pi * u / x + (k : ℝ) * Real.pi * u / x by push_cast; ring,
      cos_sub, cos_add]; ring
  simp_rw [hpt, intervalIntegral.integral_const_mul]
  rw [integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 (2 * x))
    (Continuous.intervalIntegrable (by fun_prop) 0 (2 * x)), hint_cos, hint_cos]
  have hsum_ne : ((j : ℤ) + (k : ℤ)) ≠ 0 := by omega
  have hsub_iff : ((j : ℤ) - (k : ℤ)) = 0 ↔ j = k := by omega
  simp only [hsum_ne, ↓reduceIte, sub_zero, hsub_iff]; split_ifs <;> ring

/-- Summability of `abateWhittTerm` under exponential bounds on $f$ and right-derivative $f'$. -/
theorem summable_abateWhittTerm_of_hasDeriv_right {f f' : ℝ → ℝ} {a x γ C C' : ℝ}
    (hx : 0 < x) (hγ : γ < a / (2 * x)) (hcont : ContinuousOn f (Ioi 0))
    (hderiv : ∀ t > 0, HasDerivWithinAt f (f' t) (Ioi t) t)
    (hf : ∀ t > 0, |f t| ≤ C * exp (γ * t)) (hf' : ∀ t > 0, |f' t| ≤ C' * exp (γ * t)) :
    Summable (fun k : ℕ ↦ abateWhittTerm f a x (k + 1)) := by
  have hx_ne : x ≠ 0 := hx.ne'; let σ : ℝ := a / (2 * x); let δ : ℝ := σ - γ
  have hδ : 0 < δ := sub_pos.mpr hγ; let C₀ : ℝ := max C 0; let C₁ : ℝ := max C' 0 + |σ| * C₀
  let g' : ℝ → ℝ := fun t ↦ exp (-σ * t) * (f' t - σ * f t)
  have hg'_bound : ∀ t > 0, |g' t| ≤ C₁ * exp (-δ * t) := fun t ht ↦ damped_deriv_bound ht hf hf'
  have hg'_int : IntegrableOn g' (Ioi 0) :=
    integrableOn_damped_deriv_of_hasDeriv_right hγ hcont hderiv hf hf'
  let Q : ℝ → ℝ := fun u ↦ ∑' m : ℕ, g' (2 * (m : ℝ) * x + u)
  have hQ_fold : IntegrableOn Q (Ioc 0 (2 * x)) := integrableOn_tsum_shift hx hg'_int
  let r : ℝ := exp (-2 * δ * x); have hr0 : 0 ≤ r := exp_nonneg _
  have hr1 : r < 1 := exp_lt_one_iff.mpr (by nlinarith); let B : ℝ := C₁ / (1 - r)
  have hQ_bound : ∀ u ∈ Ioc 0 (2 * x), |Q u| ≤ B := fun u hu ↦
    abs_tsum_le_div_one_sub hr0 hr1 fun m ↦ by
      have hpos : 0 < 2 * (m : ℝ) * x + u := add_pos_of_nonneg_of_pos (by positivity) hu.1
      refine (hg'_bound _ hpos).trans (mul_le_mul_of_nonneg_left ?_ (by dsimp [C₁, C₀]; positivity))
      dsimp [r]; rw [← exp_natCast_mul]; exact exp_le_exp.mpr (by nlinarith [hu.1])
  have hQ_int : IntervalIntegrable Q volume 0 (2 * x) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr hQ_fold
  have hQ2_int : IntervalIntegrable (fun u ↦ Q u ^ 2) volume 0 (2 * x) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      ((continuous_pow 2).comp_aestronglyMeasurable hQ_fold.1) (B ^ 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hQ_bound u hu) 2
  let b : ℕ → ℝ := fun k ↦ ∫ u in (0 : ℝ)..(2 * x), Q u * sin ((k : ℝ) * Real.pi * u / x)
  have hb_eq : ∀ (k : ℕ), 1 ≤ k →
      (∫ t in Ioi (0 : ℝ), g' t * sin ((k : ℝ) * Real.pi / x * t)) = b k := fun k _ ↦ by
    let hs : ℝ → ℝ := fun t ↦ g' t * sin ((k : ℝ) * Real.pi / x * t)
    have hhs := integrableOn_mul_unit_bdd (fun t ↦ sin ((k : ℝ) * Real.pi / x * t)) hg'_int
      (by fun_prop) (fun _ ↦ abs_sin_le_one _)
    have hsin_shift : ∀ (m : ℕ) (u : ℝ), sin ((k : ℝ) * Real.pi / x * (2 * (m : ℝ) * x + u)) =
        sin ((k : ℝ) * Real.pi * u / x) := fun m u ↦ by
      rw [show (k : ℝ) * Real.pi / x * (2 * (m : ℝ) * x + u) =
        (k : ℝ) * Real.pi * u / x + (((m * k : ℕ) : ℤ) : ℝ) * (2 * Real.pi) by
          push_cast; field_simp [hx_ne]; ring, sin_add_int_mul_two_pi]
    have htsum : (fun u ↦ ∑' m : ℕ, hs (2 * (m : ℝ) * x + u)) =
        fun u ↦ Q u * sin ((k : ℝ) * Real.pi * u / x) := by
      ext u; dsimp [hs, Q]; simp_rw [hsin_shift, tsum_mul_right]
    rw [← setIntegral_tsum_shift hx hhs, htsum, ← integral_of_le (by positivity)]
  have hb_sq_sum : Summable (fun k : ℕ ↦ b (k + 1) ^ 2) := by
    refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
      (c := x * ∫ u in (0 : ℝ)..(2 * x), Q u ^ 2) fun N ↦ ?_
    rw [← sum_Icc_succ_eq_sum_range (fun k ↦ b k ^ 2) N]
    let SN : ℝ → ℝ := fun u ↦ ∑ k ∈ Finset.Icc 1 N, (b k / x) * sin ((k : ℝ) * Real.pi * u / x)
    have hSN_cont : Continuous SN := continuous_finsetSum _ fun _ _ ↦ by fun_prop
    have hnonneg : 0 ≤ ∫ u in (0 : ℝ)..(2 * x), (Q u - SN u) ^ 2 :=
      integral_nonneg (by positivity) fun _ _ ↦ sq_nonneg _
    have hexp1 : (∫ u in (0 : ℝ)..(2 * x), 2 * Q u * SN u) =
        (2 / x) * ∑ k ∈ Finset.Icc 1 N, b k ^ 2 := by
      have hpt : (fun u ↦ 2 * Q u * SN u) = fun u ↦
          ∑ k ∈ Finset.Icc 1 N, (2 * b k / x) * (Q u * sin ((k : ℝ) * Real.pi * u / x)) := by
        ext u; dsimp [SN]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have ht_int : ∀ k ∈ Finset.Icc 1 N, IntervalIntegrable
          (fun u ↦ (2 * b k / x) * (Q u * sin ((k : ℝ) * Real.pi * u / x))) volume 0 (2 * x) :=
        fun _ _ ↦ (hQ_int.mul_continuousOn (Continuous.continuousOn (by fun_prop))).const_mul _
      rw [hpt, integral_finsetSum ht_int, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]; dsimp only [b]; ring
    have hexp2 : (∫ u in (0 : ℝ)..(2 * x), SN u ^ 2) =
        (1 / x) * ∑ k ∈ Finset.Icc 1 N, b k ^ 2 := by
      have hpt : (fun u ↦ SN u ^ 2) = fun u ↦ ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
          (b j * b k / x ^ 2) *
            (sin ((j : ℝ) * Real.pi * u / x) * sin ((k : ℝ) * Real.pi * u / x)) := by
        ext u; dsimp [SN]; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hpt, integral_finsetSum fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 (2 * x)]
      trans ∑ j ∈ Finset.Icc 1 N, b j ^ 2 / x
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [integral_finsetSum fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 (2 * x)]
        have hinner : ∀ k ∈ Finset.Icc 1 N, (∫ u in (0 : ℝ)..(2 * x), (b j * b k / x ^ 2) *
            (sin ((j : ℝ) * Real.pi * u / x) * sin ((k : ℝ) * Real.pi * u / x))) =
            if j = k then b j ^ 2 / x else 0 := fun k hk ↦ by
          rw [intervalIntegral.integral_const_mul,
            integral_sin_mul_sin_two_mul hx j k (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hk).1]
          split_ifs with hjk; · subst hjk; field_simp [hx_ne]
          · ring
        rw [Finset.sum_congr rfl hinner]; simp [hj]
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2QS_int : IntervalIntegrable (fun u ↦ 2 * Q u * SN u) volume 0 (2 * x) := by
      simpa [mul_assoc] using (hQ_int.mul_continuousOn hSN_cont.continuousOn).const_mul 2
    have hSN2_int : IntervalIntegrable (fun u ↦ SN u ^ 2) volume 0 (2 * x) :=
      (hSN_cont.pow 2).intervalIntegrable 0 (2 * x)
    have hsq : (∫ u in (0 : ℝ)..(2 * x), (Q u - SN u) ^ 2) =
        (∫ u in (0 : ℝ)..(2 * x), Q u ^ 2) - (1 / x) * ∑ k ∈ Finset.Icc 1 N, b k ^ 2 := by
      have hid : (fun u ↦ (Q u - SN u) ^ 2) = fun u ↦ (Q u ^ 2 - 2 * Q u * SN u) + SN u ^ 2 :=
        funext fun _ ↦ by ring
      rw [hid, integral_add (hQ2_int.sub h2QS_int) hSN2_int,
        integral_sub hQ2_int h2QS_int, hexp1, hexp2]; ring
    rw [hsq] at hnonneg; have hmul := mul_le_mul_of_nonneg_left hnonneg hx.le
    rw [mul_zero, mul_sub, ← mul_assoc, mul_one_div_cancel hx_ne, one_mul] at hmul; linarith
  have hp2 : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective
  have hmaj : Summable (fun k : ℕ ↦
      (x / (2 * Real.pi)) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2 + b (k + 1) ^ 2)) :=
    (hp2.add hb_sq_sum).mul_left _
  refine hmaj.of_norm_bounded fun k ↦ ?_
  have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
  rw [Real.norm_eq_abs, abateWhittTerm_def, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    re_laplaceTransform_abateWhittFreq_eq_neg_div_mul_integral_sin hx hγ hcont hderiv hf hf' hk1,
    hb_eq (k + 1) hk1, abs_mul, abs_neg,
    abs_of_pos (by positivity : 0 < x / (((k + 1 : ℕ) : ℝ) * Real.pi))]
  have hamgm : |b (k + 1)| / ((k + 1 : ℕ) : ℝ) ≤
      (1 / ((k + 1 : ℕ) : ℝ) ^ 2 + b (k + 1) ^ 2) / 2 := by
    have hsq : 0 ≤ (1 / ((k + 1 : ℕ) : ℝ) - |b (k + 1)|) ^ 2 := sq_nonneg _
    have hexp : (1 / ((k + 1 : ℕ) : ℝ) - |b (k + 1)|) ^ 2 =
        1 / ((k + 1 : ℕ) : ℝ) ^ 2 + b (k + 1) ^ 2 - 2 * (|b (k + 1)| / ((k + 1 : ℕ) : ℝ)) := by
      rw [sub_sq, sq_abs, div_pow, one_pow]; ring
    linarith
  exact ((by ring : x / (((k + 1 : ℕ) : ℝ) * Real.pi) * |b (k + 1)| =
    (x / Real.pi) * (|b (k + 1)| / ((k + 1 : ℕ) : ℝ))).trans_le
    (mul_le_mul_of_nonneg_left hamgm (by positivity))).trans_eq (by ring)

/-- Exact `HasSum` aliasing identity under exponential bounds on $f$ and right-derivative $f'$. -/
theorem hasSum_abateWhittAliasingTerm_of_hasDeriv_right {f f' : ℝ → ℝ} {a x γ C C' : ℝ}
    (hx : 0 < x) (hγ : γ < a / (2 * x)) (hcont : ContinuousOn f (Ioi 0))
    (hderiv : ∀ t > 0, HasDerivWithinAt f (f' t) (Ioi t) t)
    (hf : ∀ t > 0, |f t| ≤ C * exp (γ * t)) (hf' : ∀ t > 0, |f' t| ≤ C' * exp (γ * t)) :
    HasSum (abateWhittAliasingTerm f a x) (abateWhittDisc f a x - f x) := by
  have hg_int := integrableOn_exp_neg_div_two_mul_of_exp_bound hγ hcont hf
  have hsum_lap := summable_abateWhittTerm_of_hasDeriv_right hx hγ hcont hderiv hf hf'
  have hsum_alias := summable_abateWhittAliasingTerm_of_exp_bound hx hγ hf
  let σ : ℝ := a / (2 * x); let δ : ℝ := σ - γ; have hδ : 0 < δ := sub_pos.mpr hγ
  let C₁ : ℝ := max C' 0 + |σ| * max C 0
  let gm : ℕ → ℝ → ℝ := fun m u ↦ exp (-σ * (2 * (m : ℝ) * x + u)) * f (2 * (m : ℝ) * x + u)
  let gm' : ℕ → ℝ → ℝ := fun m u ↦
    exp (-σ * (2 * (m : ℝ) * x + u)) * (f' (2 * (m : ℝ) * x + u) - σ * f (2 * (m : ℝ) * x + u))
  let M₀ : ℝ := C₁ * exp (-δ * (x / 2)); let r : ℝ := exp (-2 * δ * x)
  have hr0 : 0 ≤ r := exp_nonneg _; have hr1 : r < 1 := exp_lt_one_iff.mpr (by nlinarith)
  have hgm_lip : ∀ (m : ℕ) {u v : ℝ}, x / 2 ≤ u → u ≤ v → v ≤ 3 * x / 2 →
      |gm m v - gm m u| ≤ M₀ * r ^ m * (v - u) := fun m {u v} hu huv _ ↦ by
    have hcont_m : ContinuousOn (gm m) (Icc u v) := (Continuous.continuousOn (by fun_prop)).mul
      (hcont.comp (Continuous.continuousOn (by fun_prop)) fun w hw ↦
        mem_Ioi.mpr (by linarith [hw.1, show 0 ≤ 2 * (m : ℝ) * x by positivity]))
    have hderiv_m : ∀ w ∈ Ico u v, HasDerivWithinAt (gm m) (gm' m w) (Ici w) w := fun w hw ↦ by
      have hw_pos : 0 < 2 * (m : ℝ) * x + w :=
        add_pos_of_nonneg_of_pos (by positivity) (by linarith [hw.1])
      have hshift : HasDerivAt (fun z : ℝ ↦ 2 * (m : ℝ) * x + z) 1 w := by
        simpa using (hasDerivAt_id w).const_add (2 * (m : ℝ) * x)
      exact (((hasDerivWithinAt_damped_of_hasDeriv_right (σ := σ) (hderiv _ hw_pos)).comp w
        hshift.hasDerivWithinAt
        (fun z hz ↦ mem_Ioi.mpr (by linarith [mem_Ioi.mp hz]))).congr_deriv (mul_one _)).Ici_of_Ioi
    have hbound_m : ∀ w ∈ Ico u v, ‖gm' m w‖ ≤ M₀ * r ^ m := fun w hw ↦ by
      have hw_pos : 0 < 2 * (m : ℝ) * x + w :=
        add_pos_of_nonneg_of_pos (by positivity) (by linarith [hw.1])
      rw [Real.norm_eq_abs]; refine (damped_deriv_bound hw_pos hf hf').trans ?_
      have hrp : M₀ * r ^ m =
          C₁ * exp (-(σ - γ) * (x / 2) + (m : ℝ) * (-2 * (σ - γ) * x)) := by
        dsimp [M₀, r, δ]; rw [mul_assoc, ← exp_natCast_mul, ← exp_add]
      rw [hrp]; exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [hw.1]))
        (by positivity)
    simpa [Real.norm_eq_abs] using
      norm_image_sub_le_of_norm_deriv_right_le_segment hcont_m hderiv_m hbound_m v ⟨huv, le_rfl⟩
  have hsum_u : ∀ u : ℝ, x / 2 ≤ u → Summable (fun m : ℕ ↦ gm m u) := fun u hu ↦ by
    have hmaj : Summable (fun m : ℕ ↦ max C 0 * exp (-δ * (x / 2)) * r ^ m) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left _
    refine hmaj.of_norm_bounded fun m ↦ ?_
    have hpos : 0 < 2 * (m : ℝ) * x + u := by linarith [show 0 ≤ 2 * (m : ℝ) * x by positivity]
    rw [Real.norm_eq_abs]; refine (damped_val_bound hpos hf).trans ?_
    dsimp [r, δ]; rw [← exp_natCast_mul, mul_assoc (max C 0), ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) (le_max_right C 0)
  let K : ℝ := M₀ / (1 - r)
  have hG_lip : ∀ {u v : ℝ}, x / 2 ≤ u → u ≤ v → v ≤ 3 * x / 2 →
      |abateWhittFoldedProfile f a x v - abateWhittFoldedProfile f a x u| ≤ K * (v - u) :=
    fun {u v} hu huv hv ↦ by
      rw [abateWhittFoldedProfile_def, abateWhittFoldedProfile_def,
        ((hsum_u v (hu.trans huv)).tsum_sub (hsum_u u hu)).symm]
      exact (abs_tsum_le_div_one_sub (C := M₀ * (v - u)) hr0 hr1 fun m ↦
        (hgm_lip m hu huv hv).trans_eq (by ring)).trans_eq (by dsimp [K]; ring)
  have hdisc := abateWhittDisc_eq_midpoint_of_summable (Gpos := abateWhittFoldedProfile f a x x)
    (Gneg := abateWhittFoldedProfile f a x x) (δ := x / 2) (C := K) hx hg_int hsum_lap
    (half_pos hx) (by linarith)
    (fun τ hτ ↦ (hG_lip (u := x) (v := x + τ) (by linarith) (by linarith [hτ.1])
      (by linarith [hτ.2])).trans_eq (by ring))
    (fun τ hτ ↦ by rw [abs_sub_comm]; exact (hG_lip (u := x - τ) (v := x) (by linarith [hτ.2])
      (by linarith [hτ.1]) (by linarith)).trans_eq (by ring))
  rw [add_self_div_two] at hdisc
  rw [hdisc, exp_half_mul_abateWhittFoldedProfile_self hx.ne' hsum_alias, add_sub_cancel_left]
  exact hsum_alias.hasSum

/-- Exact `tsum` aliasing identity under exponential bounds on $f$ and right-derivative $f'$. -/
theorem abateWhittDisc_sub_eq_tsum_of_hasDeriv_right {f f' : ℝ → ℝ} {a x γ C C' : ℝ}
    (hx : 0 < x) (hγ : γ < a / (2 * x)) (hcont : ContinuousOn f (Ioi 0))
    (hderiv : ∀ t > 0, HasDerivWithinAt f (f' t) (Ioi t) t)
    (hf : ∀ t > 0, |f t| ≤ C * exp (γ * t)) (hf' : ∀ t > 0, |f' t| ≤ C' * exp (γ * t)) :
    abateWhittDisc f a x - f x = ∑' k : ℕ, abateWhittAliasingTerm f a x k :=
  (hasSum_abateWhittAliasingTerm_of_hasDeriv_right hx hγ hcont hderiv hf hf').tsum_eq.symm

/-- Exact `tsum` aliasing identity for bounded continuous $f$ with bounded right-derivative. -/
theorem abateWhittDisc_sub_eq_tsum_of_bounded_hasDeriv_right {f f' : ℝ → ℝ} {a x C C' : ℝ}
    (ha : 0 < a) (hx : 0 < x) (hcont : ContinuousOn f (Ioi 0))
    (hderiv : ∀ t > 0, HasDerivWithinAt f (f' t) (Ioi t) t)
    (hf : ∀ t > 0, |f t| ≤ C) (hf' : ∀ t > 0, |f' t| ≤ C') :
    abateWhittDisc f a x - f x = ∑' k : ℕ, abateWhittAliasingTerm f a x k :=
  abateWhittDisc_sub_eq_tsum_of_hasDeriv_right (γ := 0) hx (div_pos ha (by positivity)) hcont
    hderiv (fun t ht ↦ by simpa using hf t ht) (fun t ht ↦ by simpa using hf' t ht)

/-- Nonnegativity $0 \le f_{\mathrm{disc}}(f, a, x) - f(x)$ when $f \ge 0$ and aliasing holds. -/
theorem abateWhittDisc_sub_nonneg_of_aliasing_eq {f : ℝ → ℝ} {a x : ℝ} (hx : 0 < x)
    (h_nonneg : ∀ t > 0, 0 ≤ f t)
    (h_alias : abateWhittDisc f a x - f x = ∑' k : ℕ, abateWhittAliasingTerm f a x k) :
    0 ≤ abateWhittDisc f a x - f x := by
  rw [h_alias]; refine tsum_nonneg fun k ↦ ?_
  rw [abateWhittAliasingTerm_def]; exact mul_nonneg (exp_nonneg _) (h_nonneg _ (by positivity))

/-- Lower bound $f(x) \le f_{\mathrm{disc}}(f, a, x)$ when $f \ge 0$ and aliasing holds. -/
theorem le_abateWhittDisc_of_aliasing_eq {f : ℝ → ℝ} {a x : ℝ} (hx : 0 < x)
    (h_nonneg : ∀ t > 0, 0 ≤ f t)
    (h_alias : abateWhittDisc f a x - f x = ∑' k : ℕ, abateWhittAliasingTerm f a x k) :
    f x ≤ abateWhittDisc f a x :=
  sub_nonneg.mp (abateWhittDisc_sub_nonneg_of_aliasing_eq hx h_nonneg h_alias)

/-- Nonnegativity $0 \le f_{\mathrm{disc}}(f, a, x) - f(x)$ for nonnegative bounded $f, f'$. -/
theorem abateWhittDisc_sub_nonneg_of_bounded_hasDeriv_right {f f' : ℝ → ℝ} {a x C C' : ℝ}
    (ha : 0 < a) (hx : 0 < x) (hcont : ContinuousOn f (Ioi 0))
    (hderiv : ∀ t > 0, HasDerivWithinAt f (f' t) (Ioi t) t) (h0 : ∀ t > 0, 0 ≤ f t)
    (hf : ∀ t > 0, f t ≤ C) (hf' : ∀ t > 0, |f' t| ≤ C') : 0 ≤ abateWhittDisc f a x - f x :=
  abateWhittDisc_sub_nonneg_of_aliasing_eq hx h0
    (abateWhittDisc_sub_eq_tsum_of_bounded_hasDeriv_right ha hx hcont hderiv
      (fun t ht ↦ by rw [abs_of_nonneg (h0 t ht)]; exact hf t ht) hf')

/-- Lower bound $f(x) \le f_{\mathrm{disc}}(f, a, x)$ for nonnegative bounded $f, f'$. -/
theorem le_abateWhittDisc_of_bounded_hasDeriv_right {f f' : ℝ → ℝ} {a x C C' : ℝ}
    (ha : 0 < a) (hx : 0 < x) (hcont : ContinuousOn f (Ioi 0))
    (hderiv : ∀ t > 0, HasDerivWithinAt f (f' t) (Ioi t) t) (h0 : ∀ t > 0, 0 ≤ f t)
    (hf : ∀ t > 0, f t ≤ C) (hf' : ∀ t > 0, |f' t| ≤ C') : f x ≤ abateWhittDisc f a x :=
  sub_nonneg.mp (abateWhittDisc_sub_nonneg_of_bounded_hasDeriv_right ha hx hcont hderiv h0 hf hf')

/-- Summability of `abateWhittAliasingTerm` for $[0, 1]$-valued functions ($a > 0$, $x > 0$). -/
theorem summable_abateWhittAliasingTerm_of_unit_bounds {f : ℝ → ℝ} {a x : ℝ} (ha : 0 < a)
    (hx : 0 < x) (h0 : ∀ t > 0, 0 ≤ f t) (h1 : ∀ t > 0, f t ≤ 1) :
    Summable (abateWhittAliasingTerm f a x) :=
  summable_abateWhittAliasingTerm_of_exp_bound (γ := 0) (C := 1) hx (div_pos ha (by positivity))
    fun t ht ↦ by rw [abs_of_nonneg (h0 t ht), zero_mul, exp_zero, mul_one]; exact h1 t ht

/-- Geometric bound $\sum_k \alpha_k(f, a, x) \le e^{-a}/(1 - e^{-a})$ for $0 \le f \le 1$. -/
theorem tsum_abateWhittAliasingTerm_le_exp_div {f : ℝ → ℝ} {a x : ℝ} (ha : 0 < a) (hx : 0 < x)
    (h0 : ∀ t > 0, 0 ≤ f t) (h1 : ∀ t > 0, f t ≤ 1) :
    (∑' k : ℕ, abateWhittAliasingTerm f a x k) ≤ exp (-a) / (1 - exp (-a)) := by
  have hr0 : 0 ≤ exp (-a) := exp_nonneg _
  have hr1 : exp (-a) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  have hgeom : Summable (fun k : ℕ ↦ exp (-a) * exp (-a) ^ k) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hle : ∀ k : ℕ, abateWhittAliasingTerm f a x k ≤ exp (-a) * exp (-a) ^ k := fun k ↦ by
    have htk : 0 < (2 * ((k + 1 : ℕ) : ℝ) + 1) * x := by positivity
    rw [abateWhittAliasingTerm_def]
    refine (mul_le_of_le_one_right (exp_nonneg _) (h1 _ htk)).trans_eq ?_
    rw [← exp_natCast_mul, ← exp_add]; congr 1; push_cast; ring
  exact (Summable.tsum_le_tsum hle (summable_abateWhittAliasingTerm_of_unit_bounds ha hx h0 h1)
    hgeom).trans_eq (by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]; ring)

/-- Geometric upper bound $f_{\mathrm{disc}}(f, a, x) - f(x) \le e^{-a} / (1 - e^{-a})$. -/
theorem abateWhittDisc_sub_le_exp_div_of_aliasing_eq {f : ℝ → ℝ} {a x : ℝ} (ha : 0 < a)
    (hx : 0 < x) (h0 : ∀ t > 0, 0 ≤ f t) (h1 : ∀ t > 0, f t ≤ 1)
    (h_alias : abateWhittDisc f a x - f x = ∑' k : ℕ, abateWhittAliasingTerm f a x k) :
    abateWhittDisc f a x - f x ≤ exp (-a) / (1 - exp (-a)) := by
  rw [h_alias]; exact tsum_abateWhittAliasingTerm_le_exp_div ha hx h0 h1

/-- Uniform geometric bound $f_{\mathrm{disc}}(f, a, x) - f(x) \le e^{-a} / (1 - e^{-a})$. -/
theorem abateWhittDisc_sub_le_exp_div_of_bounded_hasDeriv_right {f f' : ℝ → ℝ} {a x C' : ℝ}
    (ha : 0 < a) (hx : 0 < x) (hcont : ContinuousOn f (Ioi 0))
    (hderiv : ∀ t > 0, HasDerivWithinAt f (f' t) (Ioi t) t) (h0 : ∀ t > 0, 0 ≤ f t)
    (h1 : ∀ t > 0, f t ≤ 1) (hf' : ∀ t > 0, |f' t| ≤ C') :
    abateWhittDisc f a x - f x ≤ exp (-a) / (1 - exp (-a)) :=
  abateWhittDisc_sub_le_exp_div_of_aliasing_eq ha hx h0 h1
    (abateWhittDisc_sub_eq_tsum_of_bounded_hasDeriv_right (C := 1) ha hx hcont hderiv
      (fun t ht ↦ by rw [abs_of_nonneg (h0 t ht)]; exact h1 t ht) hf')

private lemma abs_exp_neg_mul_le (β t : ℝ) : |exp (-β * t)| ≤ 1 * exp (-β * t) := by
  rw [abs_of_pos (exp_pos _), one_mul]

private lemma abs_neg_mul_exp_le (β t : ℝ) : |-β * exp (-β * t)| ≤ |β| * exp (-β * t) := by
  rw [abs_mul, abs_neg, abs_of_pos (exp_pos _)]

/-- Summability of `abateWhittTerm` for $f(t) = e^{-\beta t}$ ($x > 0$, $a + 2\beta x > 0$). -/
theorem summable_abateWhittTerm_exp_neg_mul {a x β : ℝ} (hx : 0 < x) (hβ : 0 < a + 2 * β * x) :
    Summable (fun k : ℕ ↦ abateWhittTerm (fun t ↦ exp (-β * t)) a x (k + 1)) :=
  summable_abateWhittTerm_of_hasDeriv_right (f' := fun t ↦ -β * exp (-β * t)) (γ := -β)
    (C := 1) (C' := |β|) hx (by rw [lt_div_iff₀ (by positivity)]; linarith)
    (Continuous.continuousOn (by fun_prop))
    (fun t _ ↦ (hasDerivAt_exp_const_mul (-β) t).hasDerivWithinAt)
    (fun t _ ↦ abs_exp_neg_mul_le β t) (fun t _ ↦ abs_neg_mul_exp_le β t)

/-- Aliasing error series for $f(t) = e^{-\beta t}$ ($x > 0$, $a + 2\beta x > 0$). -/
theorem abateWhittDisc_exp_neg_mul_sub_eq_tsum {a x β : ℝ} (hx : 0 < x) (hβ : 0 < a + 2 * β * x) :
    abateWhittDisc (fun t ↦ exp (-β * t)) a x - exp (-β * x) =
      ∑' k : ℕ, abateWhittAliasingTerm (fun t ↦ exp (-β * t)) a x k :=
  abateWhittDisc_sub_eq_tsum_of_hasDeriv_right (f' := fun t ↦ -β * exp (-β * t)) (γ := -β)
    (C := 1) (C' := |β|) hx (by rw [lt_div_iff₀ (by positivity)]; linarith)
    (Continuous.continuousOn (by fun_prop))
    (fun t _ ↦ (hasDerivAt_exp_const_mul (-β) t).hasDerivWithinAt)
    (fun t _ ↦ abs_exp_neg_mul_le β t) (fun t _ ↦ abs_neg_mul_exp_le β t)

/-- Exact closed-form aliasing error for $f(t) = e^{-\beta t}$ ($x > 0$, $a + 2\beta x > 0$). -/
theorem abateWhittDisc_exp_neg_mul_sub {a x β : ℝ} (hx : 0 < x) (hβ : 0 < a + 2 * β * x) :
    abateWhittDisc (fun t ↦ exp (-β * t)) a x - exp (-β * x) =
      exp (-(a + 3 * β * x)) / (1 - exp (-(a + 2 * β * x))) := by
  rw [abateWhittDisc_exp_neg_mul_sub_eq_tsum hx hβ]; let r : ℝ := exp (-(a + 2 * β * x))
  have hr0 : 0 ≤ r := exp_nonneg _; have hr1 : r < 1 := exp_lt_one_iff.mpr (by linarith)
  have hterm : (abateWhittAliasingTerm (fun t ↦ exp (-β * t)) a x) =
      fun k : ℕ ↦ exp (-(a + 3 * β * x)) * r ^ k := by
    ext k; rw [abateWhittAliasingTerm_def]; dsimp [r]; rw [← exp_add, ← exp_natCast_mul, ← exp_add]
    congr 1; push_cast; ring
  rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]; ring

/-- Closed-form evaluation of `abateWhittDisc` on $f(t) = e^{-\beta t}$ ($a + 2\beta x > 0$). -/
theorem abateWhittDisc_exp_neg_mul {a x β : ℝ} (hx : 0 < x) (hβ : 0 < a + 2 * β * x) :
    abateWhittDisc (fun t ↦ exp (-β * t)) a x = exp (-β * x) / (1 - exp (-(a + 2 * β * x))) := by
  have hsub := abateWhittDisc_exp_neg_mul_sub hx hβ
  have hne : 1 - exp (-(a + 2 * β * x)) ≠ 0 :=
    sub_ne_zero.mpr (exp_lt_one_iff.mpr (by linarith)).ne'
  have hexp : exp (-β * x) * exp (-(a + 2 * β * x)) = exp (-(a + 3 * β * x)) := by
    rw [← exp_add]; congr 1; ring
  have hcalc : exp (-β * x) + exp (-(a + 3 * β * x)) / (1 - exp (-(a + 2 * β * x))) =
      exp (-β * x) / (1 - exp (-(a + 2 * β * x))) := by
    refine mul_right_cancel₀ hne ?_
    rw [add_mul, div_mul_cancel₀ _ hne, div_mul_cancel₀ _ hne, ← hexp]; ring
  linarith

/-- Sharpness at $f \equiv 1$: $f_{\mathrm{disc}}(1, a, x) - 1 = e^{-a} / (1 - e^{-a})$. -/
theorem abateWhittDisc_const_one_sub {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    abateWhittDisc (fun _ ↦ 1) a x - 1 = exp (-a) / (1 - exp (-a)) := by
  simpa using abateWhittDisc_exp_neg_mul_sub (β := 0) hx (by linarith)

private lemma integrableOn_exp_mul_indicator_Icc {σ x : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun t ↦ exp (-σ * t) * (Set.indicator (Icc 0 x) (1 : ℝ → ℝ) t)) (Ioi 0) := by
  refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hσ) 0).mono'
    (((Continuous.continuousOn (by fun_prop)).aestronglyMeasurable measurableSet_Ioi).mul
      ((aestronglyMeasurable_const.indicator measurableSet_Icc).mono_measure
        Measure.restrict_le_self)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  by_cases ht : t ∈ Icc 0 x <;> simp [ht, exp_nonneg]

/-- Real part of `LaplaceTransform.laplaceTransform` of $\mathbf{1}_{[0, x]}$ at $s_k(a, x)$. -/
theorem re_laplaceTransform_indicator_Icc_abateWhittFreq {a x : ℝ} (ha : 0 < a) (hx : 0 < x)
    (k : ℕ) : (laplaceTransform (Set.indicator (Icc 0 x) 1) (abateWhittFreq a x k)).re =
      (a / (2 * x)) * (1 - (-1 : ℝ) ^ k * exp (-(a / 2))) /
        ((a / (2 * x)) ^ 2 + ((k : ℝ) * Real.pi / x) ^ 2) := by
  have hx_ne : x ≠ 0 := hx.ne'; let σ := a / (2 * x); let ω := (k : ℝ) * Real.pi / x
  have hσ : 0 < σ := div_pos ha (by positivity); have hden : 0 < σ ^ 2 + ω ^ 2 := by positivity
  let f : ℝ → ℝ := Set.indicator (Icc 0 x) 1; rw [abateWhittFreq_eq_add_I a hx_ne k,
    re_laplaceTransform_eq_integral_cos (integrableOn_exp_mul_indicator_Icc hσ)]
  have hsplit : (∫ t in Ioi 0, exp (-σ * t) * f t * cos (ω * t)) =
      ∫ t in (0 : ℝ)..x, exp (-σ * t) * cos (ω * t) := by
    have h1 : (fun t ↦ exp (-σ * t) * f t * cos (ω * t)) =
        Set.indicator (Icc 0 x) (fun t ↦ exp (-σ * t) * cos (ω * t)) := by
      ext t; by_cases ht : t ∈ Icc 0 x <;> simp [f, ht]
    have h2 : Ioi 0 ∩ Icc 0 x = Ioc 0 x := Set.ext fun t ↦
      ⟨fun ⟨hp, _, h⟩ ↦ ⟨hp, h⟩, fun ⟨hp, h⟩ ↦ ⟨hp, hp.le, h⟩⟩
    rw [h1, setIntegral_indicator measurableSet_Icc, h2, integral_of_le hx.le]
  rw [hsplit]
  let F : ℝ → ℝ := fun t ↦ exp (-σ * t) * (ω * sin (ω * t) - σ * cos (ω * t)) / (σ ^ 2 + ω ^ 2)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt F (exp (-σ * t) * cos (ω * t)) t := fun t _ ↦ by
    have hexp := hasDerivAt_exp_const_mul (-σ) t
    have hsin : HasDerivAt (fun s : ℝ ↦ ω * sin (ω * s)) (ω * (cos (ω * t) * ω)) t := by
      simpa using ((hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).const_mul ω
    have hcos : HasDerivAt (fun s : ℝ ↦ σ * cos (ω * s)) (σ * (-sin (ω * t) * ω)) t := by
      simpa using ((hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).const_mul σ
    exact (((hexp.mul (hsin.sub hcos)).div_const (σ ^ 2 + ω ^ 2)).congr_deriv
      (by simp only [Pi.sub_apply]; field_simp [hden.ne']; ring))
  rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) 0 x)]
  dsimp [F]; rw [show ω * x = (k : ℝ) * Real.pi by dsimp [ω]; field_simp [hx_ne],
    show -σ * x = -(a / 2) by dsimp [σ]; field_simp [hx_ne],
    sin_nat_mul_pi, cos_nat_mul_pi]
  simp only [mul_zero, sin_zero, cos_zero, exp_zero]; dsimp [σ, ω]; field_simp [hden.ne']; ring

/-- Summability of `abateWhittTerm` for $\mathbf{1}_{[0, x]}$ ($a > 0$, $x > 0$). -/
theorem summable_abateWhittTerm_indicator_Icc {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    Summable (fun k : ℕ ↦ abateWhittTerm (Set.indicator (Icc 0 x) 1) a x (k + 1)) := by
  let C : ℝ := (a / (2 * x)) * (1 + exp (-(a / 2))) * (x / Real.pi) ^ 2
  have hp2 : Summable (fun k : ℕ ↦ C * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) :=
    ((summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective).mul_left C
  refine hp2.of_norm_bounded fun k ↦ ?_
  rw [Real.norm_eq_abs, abateWhittTerm_def, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    re_laplaceTransform_indicator_Icc_abateWhittFreq ha hx (k + 1), abs_div]
  have hden_pos : 0 < (((k + 1 : ℕ) : ℝ) * Real.pi / x) ^ 2 := by positivity
  have hden_le : (((k + 1 : ℕ) : ℝ) * Real.pi / x) ^ 2 ≤
      (a / (2 * x)) ^ 2 + (((k + 1 : ℕ) : ℝ) * Real.pi / x) ^ 2 :=
    le_add_of_nonneg_left (sq_nonneg _)
  have hnum_le : |(a / (2 * x)) * (1 - (-1 : ℝ) ^ (k + 1) * exp (-(a / 2)))| ≤
      (a / (2 * x)) * (1 + exp (-(a / 2))) := by
    rw [abs_mul, abs_of_pos (div_pos ha (by positivity))]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (by positivity)
    rw [abs_one, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (exp_pos _)]
  rw [abs_of_pos (lt_of_lt_of_le hden_pos hden_le)]
  exact (div_le_div₀ (by positivity) hnum_le hden_pos hden_le).trans_eq
    (by dsimp [C]; field_simp [hx.ne', Real.pi_ne_zero])

/-- Jump midpoint evaluation $f_{\mathrm{disc}}(\mathbf{1}_{[0, x]}, a, x) = 1 / 2$ on $[0, x]$. -/
theorem abateWhittDisc_indicator_Icc_eq_half {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    abateWhittDisc (Set.indicator (Icc 0 x) 1) a x = 1 / 2 := by
  let f : ℝ → ℝ := Set.indicator (Icc 0 x) 1; let σ : ℝ := a / (2 * x)
  have hσ : 0 < σ := div_pos ha (by positivity)
  have hG_pos : ∀ u > 0, abateWhittFoldedProfile f a x u = exp (-σ * u) * f u := fun u hu ↦ by
    rw [abateWhittFoldedProfile_def, tsum_eq_single 0]
    · simp [σ]
    · intro m hm; have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
      have hnot : 2 * (m : ℝ) * x + u ∉ Icc 0 x := fun h ↦ by nlinarith [h.2]
      simp [f, hnot]
  have hdisc := abateWhittDisc_eq_midpoint_of_summable (f := f) (Gpos := 0)
    (Gneg := exp (-(a / 2))) (δ := x / 2) (C := σ) hx
    (integrableOn_exp_mul_indicator_Icc hσ) (summable_abateWhittTerm_indicator_Icc ha hx)
    (half_pos hx) (by linarith)
    (fun τ hτ ↦ by
      rw [hG_pos (x + τ) (by linarith [hτ.1])]
      have hnot : x + τ ∉ Icc 0 x := fun h ↦ (by linarith [hτ.1] : ¬ x + τ ≤ x) h.2
      simp only [f, indicator_of_notMem hnot, mul_zero, sub_zero, abs_zero]
      exact mul_nonneg hσ.le hτ.1.le)
    (fun τ hτ ↦ by
      have hτ0 : 0 < τ := hτ.1; rw [hG_pos (x - τ) (by linarith [hτ.2])]
      have hmem : x - τ ∈ Icc 0 x := ⟨by linarith [hτ.2], by linarith [hτ0]⟩
      simp only [f, indicator_of_mem hmem, Pi.one_apply, mul_one]
      have hexp_eq : exp (-σ * (x - τ)) = exp (-(a / 2)) * exp (σ * τ) := by
        rw [← exp_add]; congr 1; dsimp [σ]; field_simp [hx.ne']; ring
      have hσx : exp (-(a / 2)) * exp (σ * (x / 2)) ≤ 1 := by
        rw [← exp_add, exp_le_one_iff]; dsimp [σ]; field_simp [hx.ne']; linarith
      have hmvt : |exp (σ * τ) - 1| ≤ σ * exp (σ * (x / 2)) * τ := by
        have hseg := norm_image_sub_le_of_norm_deriv_right_le_segment
          (f := fun s : ℝ ↦ exp (σ * s)) (f' := fun s : ℝ ↦ σ * exp (σ * s))
          (C := σ * exp (σ * (x / 2))) (a := 0) (b := τ)
          (Continuous.continuousOn (by fun_prop))
          (fun s _ ↦ (hasDerivAt_exp_const_mul σ s).hasDerivWithinAt)
          (fun s hs ↦ by
            rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; exact mul_le_mul_of_nonneg_left
              (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hs.2.le.trans hτ.2) hσ.le)) hσ.le)
          τ ⟨hτ0.le, le_rfl⟩
        simpa [Real.norm_eq_abs] using hseg
      rw [hexp_eq, show exp (-(a / 2)) * exp (σ * τ) - exp (-(a / 2)) =
        exp (-(a / 2)) * (exp (σ * τ) - 1) by ring, abs_mul, abs_of_pos (exp_pos _)]
      exact ((mul_le_mul_of_nonneg_left hmvt (exp_nonneg _)).trans_eq (by ring)).trans
        ((mul_le_mul_of_nonneg_right hσx (by positivity)).trans_eq (one_mul _)))
  rw [hdisc, zero_add, ← mul_div_assoc, ← exp_add, add_neg_cancel, exp_zero, one_div]

/-- At the jump endpoint $x = 1$ of $\mathbf{1}_{[0, 1]}$, `abateWhittDisc` equals $1 / 2$. -/
theorem abateWhittDisc_indicator_Icc_zero_one {a : ℝ} (ha : 0 < a) :
    abateWhittDisc (Set.indicator (Icc 0 1) 1) a 1 = 1 / 2 :=
  abateWhittDisc_indicator_Icc_eq_half ha zero_lt_one

/-- Naive continuous aliasing series at $x = 1$ for $\mathbf{1}_{[0, 1]}$ evaluates to $1$. -/
theorem indicator_Icc_zero_one_add_tsum_aliasing (a : ℝ) : Set.indicator (Icc (0 : ℝ) 1) 1 1 +
      ∑' k : ℕ, abateWhittAliasingTerm (Set.indicator (Icc 0 1) 1) a 1 k = 1 := by
  have h1 : Set.indicator (Icc (0 : ℝ) 1) (1 : ℝ → ℝ) 1 = 1 :=
    indicator_of_mem (mem_Icc.mpr ⟨zero_le_one, le_rfl⟩) _
  have hk : ∀ k : ℕ, abateWhittAliasingTerm (Set.indicator (Icc 0 1) 1) a 1 k = 0 := fun k ↦ by
    rw [abateWhittAliasingTerm_def]
    have hnot : (2 * ((k + 1 : ℕ) : ℝ) + 1) * 1 ∉ Icc (0 : ℝ) 1 := fun h ↦ by
      have h2 := h.2; push_cast at h2; linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [indicator_of_notMem hnot, mul_zero]
  simp_rw [hk, tsum_zero, h1, add_zero]

/-- Jump counterexample at $x = 1$: `abateWhittDisc` equals $1 / 2 < 1$ on $\mathbf{1}_{[0, 1]}$. -/
theorem abateWhittDisc_indicator_Icc_zero_one_lt_aliasing {a : ℝ} (ha : 0 < a) :
    abateWhittDisc (Set.indicator (Icc 0 1) 1) a 1 <
      Set.indicator (Icc (0 : ℝ) 1) 1 1 +
        ∑' k : ℕ, abateWhittAliasingTerm (Set.indicator (Icc 0 1) 1) a 1 k := by
  rw [abateWhittDisc_indicator_Icc_zero_one ha, indicator_Icc_zero_one_add_tsum_aliasing]; norm_num

end AliasingError

section EulerAcceleration

open Filter

/-- Euler-accelerated Abate–Whitt approximation $\mathcal{E}(s(f, a, x), M_1, M_2)$. -/
noncomputable def abateWhittEulerApprox (f : ℝ → ℝ) (a : ℝ) (M₁ M₂ : ℕ) (x : ℝ) : ℝ :=
  eulerAccel (abateWhittPartialSum f a x) M₁ M₂

/-- Unfolding lemma for `abateWhittEulerApprox`. -/
lemma abateWhittEulerApprox_def (f : ℝ → ℝ) (a : ℝ) (M₁ M₂ : ℕ) (x : ℝ) :
    abateWhittEulerApprox f a M₁ M₂ x = eulerAccel (abateWhittPartialSum f a x) M₁ M₂ := rfl

/-- Order-zero Euler acceleration reduces `abateWhittEulerApprox` to `abateWhittPartialSum`. -/
@[simp, grind =] lemma abateWhittEulerApprox_zero_order (f : ℝ → ℝ) (a : ℝ) (M₂ : ℕ) (x : ℝ) :
    abateWhittEulerApprox f a 0 M₂ x = abateWhittPartialSum f a x M₂ := by
  simp [abateWhittEulerApprox_def]

/-- The Euler-accelerated Abate–Whitt approximation vanishes identically for the zero profile. -/
@[simp, grind =] lemma abateWhittEulerApprox_zero_fun (a : ℝ) (M₁ M₂ : ℕ) (x : ℝ) :
    abateWhittEulerApprox 0 a M₁ M₂ x = 0 := by
  have h0 : abateWhittPartialSum 0 a x = fun _ ↦ 0 := funext (abateWhittPartialSum_zero_fun a x)
  rw [abateWhittEulerApprox_def, h0, eulerAccel_const]

/-- `abateWhittEulerApprox` converges to `abateWhittDisc` as $M_2 \to \infty$ under summability. -/
theorem tendsto_abateWhittEulerApprox_atTop {f : ℝ → ℝ} {a x : ℝ}
    (hsum : Summable (fun k : ℕ ↦ abateWhittTerm f a x (k + 1))) (M₁ : ℕ) :
    Tendsto (fun M₂ : ℕ ↦ abateWhittEulerApprox f a M₁ M₂ x) atTop
      (nhds (abateWhittDisc f a x)) :=
  tendsto_eulerAccel_atTop (tendsto_abateWhittPartialSum_of_summable hsum) M₁

end EulerAcceleration
