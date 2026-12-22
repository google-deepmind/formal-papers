module

public import PaperLib.Probability.RandomMatrixUniversality.AiryFredholmCore
public import PaperLib.Probability.RandomMatrixUniversality.AiryGoeDet
public import PaperLib.Probability.RandomMatrixUniversality.AiryHankelIter
public import PaperLib.Probability.RandomMatrixUniversality.AiryGoeFactor

/-!
# Tracy–Widom / Ferrari–Spohn ODE Identification for GOE Airy Determinant

This module proves the exact differentiation formulas for the shifted Airy Hankel traces
`twKerTrPow₁ (volume.restrict (Ioi 0)) (airyHankelShift s) m` and iterates
`airyHankelIterOne s n x`, solves the resulting first-order ODE for `airyPhiZero s`, and deduces
that for all sufficiently large `s`,
```
goeAiryFredholmDet s = (airyHankelCdf s) ^ 2.
```
-/

open scoped BigOperators Topology
open MeasureTheory Set Filter

public section

noncomputable section

namespace ProbabilityTheory

private lemma continuous_deriv_airyAi_real : Continuous (deriv Real.airyAi) := by
  have hre : deriv Real.airyAi = fun t : ℝ ↦ (deriv TauCeti.airyAi (t : ℂ)).re :=
    funext fun t ↦ by
      have hc := congrArg Complex.re (TauCeti.deriv_airyAi_ofReal t)
      rw [Complex.ofReal_re] at hc; exact hc.symm
  rw [hre]
  have hd : Differentiable ℂ (deriv TauCeti.airyAi) := fun z ↦
    ((TauCeti.differentiable_airyAi.differentiableOn.analyticOnNhd isOpen_univ).deriv z
      (Set.mem_univ z)).differentiableAt
  exact Complex.continuous_re.comp (hd.continuous.comp Complex.continuous_ofReal)

private lemma hasDerivAt_airyAi_real (x : ℝ) :
    HasDerivAt Real.airyAi (deriv Real.airyAi x) x := by
  have hd := (TauCeti.differentiable_airyAi (x : ℂ)).hasDerivAt
  have hre : HasDerivAt (fun t : ℝ ↦ (TauCeti.airyAi (t : ℂ)).re)
      ((deriv TauCeti.airyAi (x : ℂ)).re) x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd.comp_ofReal
  have hfun : (fun t : ℝ ↦ (TauCeti.airyAi (t : ℂ)).re) = Real.airyAi :=
    funext fun t ↦ by rw [TauCeti.airyAi_ofReal, Complex.ofReal_re]
  rw [hfun] at hre
  have hval : (deriv TauCeti.airyAi (x : ℂ)).re = deriv Real.airyAi x := by
    have hc := congrArg Complex.re (TauCeti.deriv_airyAi_ofReal x)
    rw [Complex.ofReal_re] at hc; exact hc
  rw [hval] at hre; exact hre

private lemma airy_decay_const :
    ∃ C : ℝ, 0 < C ∧ (∀ t : ℝ, |Real.airyAi t| ≤ C * Real.exp (-t)) ∧
      (∀ t : ℝ, |deriv Real.airyAi t| ≤ C * Real.exp (-t)) := by
  obtain ⟨C₁, hC₁, h1⟩ := abs_airyAi_le_exp_mul (σ := 1) zero_lt_one
  obtain ⟨C₂, hC₂, h2⟩ := abs_deriv_airyAi_le_exp_mul (σ := 1) zero_lt_one
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun t ↦ ?_, fun t ↦ ?_⟩
  · have h := h1 t; rw [neg_one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have h := h2 t; rw [neg_one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

private lemma exp_triple_bound {C : ℝ} {f : ℝ → ℝ} (hf : ∀ t, |f t| ≤ C * Real.exp (-t))
    (a b c : ℝ) : |f (a + b + c)| ≤ C * Real.exp (-c) * Real.exp (-a) * Real.exp (-b) :=
  (hf _).trans_eq (by rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring)

private lemma hasDerivAt_intervalIntegral_zero_id {F : ℝ → ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont0 : ContinuousAt (Function.uncurry F) (0, 0))
    (hcont_w : ∀ t ∈ Metric.ball (0 : ℝ) δ, Continuous (F t)) :
    HasDerivAt (fun t : ℝ ↦ ∫ w in (0 : ℝ)..t, F t w) (F 0 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr0, hr⟩ := Metric.continuousAt_iff.mp hcont0 (ε / 2) (half_pos hε)
  let ρ : ℝ := min δ r
  have hρ : 0 < ρ := lt_min hδ hr0
  filter_upwards [eventually_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hρ)] with t ht0 htr
  have ht_ne : t ≠ 0 := by simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using ht0
  have ht_abs : |t| < ρ := by simpa [Metric.mem_ball, Real.dist_eq] using htr
  have ht_δ : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact lt_of_lt_of_le ht_abs (min_le_left _ _)
  have ht_r : |t| < r := lt_of_lt_of_le ht_abs (min_le_right _ _)
  have hsub : t⁻¹ • ((∫ w in (0 : ℝ)..t, F t w) - (∫ w in (0 : ℝ)..0, F 0 w)) - F 0 0 =
      t⁻¹ * ∫ w in (0 : ℝ)..t, (F t w - F 0 0) := by
    simp only [intervalIntegral.integral_same, sub_zero, smul_eq_mul]
    rw [intervalIntegral.integral_sub ((hcont_w t ht_δ).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [ht_ne]
  rw [Real.dist_eq]; simp only [zero_add]; rw [hsub, abs_mul, abs_inv]
  have hbd : ∀ w ∈ Set.uIoc (0 : ℝ) t, ‖F t w - F 0 0‖ ≤ ε / 2 := fun w hw ↦ by
    have hw_abs : |w| ≤ |t| := by
      rcases le_total 0 t with h0t | ht0'
      · rw [Set.uIoc_of_le h0t] at hw
        rw [abs_of_pos hw.1, abs_of_nonneg h0t]; exact hw.2
      · rw [Set.uIoc_of_ge ht0'] at hw
        rw [abs_of_nonpos hw.2, abs_of_nonpos ht0']; linarith [hw.1]
    have hdist : dist ((t, w) : ℝ × ℝ) (0, 0) < r := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      exact max_lt ht_r (lt_of_le_of_lt hw_abs ht_r)
    have hlt := hr hdist
    simpa [Function.uncurry, Real.dist_eq, Real.norm_eq_abs] using hlt.le
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs, sub_zero] at hint
  have hle : |t|⁻¹ * |∫ w in (0 : ℝ)..t, (F t w - F 0 0)| ≤ ε / 2 := by
    calc |t|⁻¹ * |∫ w in (0 : ℝ)..t, (F t w - F 0 0)|
        ≤ |t|⁻¹ * (ε / 2 * |t|) := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr (abs_nonneg _))
      _ = ε / 2 := by field_simp [abs_ne_zero.mpr ht_ne]
  linarith

private lemma hasDerivAt_Ioi_shift_param {F F' : ℝ → ℝ → ℝ} {bound : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont_F : Continuous (Function.uncurry F))
    (hF_int : ∀ t ∈ Metric.ball (0 : ℝ) δ, IntegrableOn (F t) (Ioi (-δ)))
    (hF'_meas : AEStronglyMeasurable (F' 0) (volume.restrict (Ioi (0 : ℝ))))
    (hderiv : ∀ w > 0, ∀ t ∈ Metric.ball (0 : ℝ) δ, HasDerivAt (fun u ↦ F u w) (F' t w) t)
    (hbd : ∀ w > 0, ∀ t ∈ Metric.ball (0 : ℝ) δ, |F' t w| ≤ bound w)
    (hbd_int : IntegrableOn bound (Ioi (0 : ℝ))) :
    HasDerivAt (fun t : ℝ ↦ ∫ w in Ioi t, F t w)
      ((∫ w in Ioi (0 : ℝ), F' 0 w) - F 0 0) 0 := by
  have hcont_w : ∀ t ∈ Metric.ball (0 : ℝ) δ, Continuous (F t) := fun t _ ↦
    hcont_F.comp (continuous_const.prodMk continuous_id)
  have hsplit : (fun t : ℝ ↦ ∫ w in Ioi t, F t w) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ (∫ w in Ioi (0 : ℝ), F t w) - ∫ w in (0 : ℝ)..t, F t w := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    have ht_gt : -δ < t := by
      have := Metric.mem_ball.mp ht; rw [Real.dist_eq, sub_zero] at this
      linarith [(abs_lt.mp this).1]
    have hint_t : IntegrableOn (F t) (Ioi t) :=
      (hF_int t ht).mono_set (Ioi_subset_Ioi ht_gt.le)
    have hint_0 : IntegrableOn (F t) (Ioi (0 : ℝ)) :=
      (hF_int t ht).mono_set (Ioi_subset_Ioi (by linarith))
    rcases le_total 0 t with h0t | ht0
    · have hunion : Ioc (0 : ℝ) t ∪ Ioi t = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi h0t
      have hdisj : Disjoint (Ioc (0 : ℝ) t) (Ioi t) := Ioc_disjoint_Ioi_same
      have hadd := setIntegral_union hdisj measurableSet_Ioi
        ((hcont_w t ht).integrableOn_Ioc) hint_t
      rw [hunion] at hadd
      rw [intervalIntegral.integral_of_le h0t, hadd]; ring
    · have hunion : Ioc t (0 : ℝ) ∪ Ioi (0 : ℝ) = Ioi t := Ioc_union_Ioi_eq_Ioi ht0
      have hdisj : Disjoint (Ioc t (0 : ℝ)) (Ioi (0 : ℝ)) := Ioc_disjoint_Ioi_same
      have hadd := setIntegral_union hdisj measurableSet_Ioi
        ((hcont_w t ht).integrableOn_Ioc) hint_0
      rw [hunion] at hadd
      rw [intervalIntegral.integral_of_ge ht0, hadd]; ring
  have hd_fixed : HasDerivAt (fun t : ℝ ↦ ∫ w in Ioi (0 : ℝ), F t w)
      (∫ w in Ioi (0 : ℝ), F' 0 w) 0 := by
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (Metric.ball_mem_nhds (0 : ℝ) hδ)
      (Eventually.of_forall fun t ↦ (hcont_F.comp (continuous_const.prodMk continuous_id)
        ).aestronglyMeasurable)
      ((hF_int 0 (Metric.mem_ball_self hδ)).mono_set (Ioi_subset_Ioi (by linarith)))
      hF'_meas
      ((ae_restrict_mem measurableSet_Ioi).mono fun w hw t ht ↦ by
        rw [Real.norm_eq_abs]; exact hbd w hw.out t ht)
      hbd_int
      ((ae_restrict_mem measurableSet_Ioi).mono fun w hw t ht ↦ hderiv w hw.out t ht)
    exact h.2
  have hd_ivl := hasDerivAt_intervalIntegral_zero_id hδ hcont_F.continuousAt hcont_w
  exact (hd_fixed.sub hd_ivl).congr_of_eventuallyEq hsplit

/-- Joint continuity of `(s, x, y) ↦ kernelPow μ (airyHankelShift s) m x y`. -/
private lemma continuous_kernelPow_shift (m : ℕ) :
    Continuous fun p : (ℝ × ℝ) × ℝ ↦
      kernelPow (volume.restrict (Ioi (0 : ℝ))) (airyHankelShift p.1.1) m p.1.2 p.2 := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  obtain ⟨C, hC, hAi, _⟩ := airy_decay_const
  induction m with
  | zero =>
    have hfun : (fun p : (ℝ × ℝ) × ℝ ↦ kernelPow μ (airyHankelShift p.1.1) 0 p.1.2 p.2) =
        fun p ↦ Real.airyAi (p.1.2 + p.2 + p.1.1) :=
      funext fun p ↦ by rw [kernelPow_zero, airyHankelShift_def]
    rw [hfun]
    exact Real.continuous_airyAi.comp
      (((continuous_snd.comp continuous_fst).add continuous_snd).add
        (continuous_fst.comp continuous_fst))
  | succ m ih =>
    refine continuous_iff_continuousAt.mpr fun p₀ ↦ ?_
    have hfun : (fun p : (ℝ × ℝ) × ℝ ↦ kernelPow μ (airyHankelShift p.1.1) (m + 1) p.1.2 p.2) =
        fun p ↦ ∫ z in Ioi (0 : ℝ),
          kernelPow μ (airyHankelShift p.1.1) m p.1.2 z * Real.airyAi (z + p.2 + p.1.1) :=
      funext fun p ↦ by
        rw [kernelPow_succ, kernelMul_def]; simp_rw [airyHankelShift_def]; rfl
    rw [hfun]
    let M : ℝ := (C * Real.exp (-(p₀.1.1 - 1))) ^ (m + 2) *
      Real.exp (-(p₀.1.2 - 1)) * Real.exp (-(p₀.2 - 1))
    exact continuousAt_of_dominated (bound := fun z ↦ M * Real.exp (-2 * z))
      (Eventually.of_forall fun p ↦
        ((ih.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id)).mul
          (Real.continuous_airyAi.comp
            ((continuous_id.add continuous_const).add continuous_const))).aestronglyMeasurable)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds p₀ zero_lt_one) fun p hp ↦
        Eventually.of_forall fun z ↦ by
          have hd := Metric.mem_ball.mp hp
          rw [Prod.dist_eq, Prod.dist_eq] at hd
          have h1 : |p.1.1 - p₀.1.1| < 1 := by
            simpa [Real.dist_eq] using (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hd)
          have h2 : |p.1.2 - p₀.1.2| < 1 := by
            simpa [Real.dist_eq] using (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hd)
          have h3 : |p.2 - p₀.2| < 1 := by
            simpa [Real.dist_eq] using (le_max_right _ _).trans_lt hd
          have hs : p₀.1.1 - 1 ≤ p.1.1 := by linarith [(abs_lt.mp h1).1]
          have hx : p₀.1.2 - 1 ≤ p.1.2 := by linarith [(abs_lt.mp h2).1]
          have hy : p₀.2 - 1 ≤ p.2 := by linarith [(abs_lt.mp h3).1]
          rw [Real.norm_eq_abs, abs_mul]
          have hkm := (kernelPow_airyHankel_bound (s := p.1.1) hC hAi m).2 p.1.2 z
          have hA := exp_triple_bound hAi z p.2 p.1.1
          have ex : Real.exp (-z) * Real.exp (-z) = Real.exp (-2 * z) := by
            rw [← Real.exp_add]; congr 1; ring
          have he_s : Real.exp (-p.1.1) ≤ Real.exp (-(p₀.1.1 - 1)) :=
            Real.exp_le_exp.mpr (by linarith)
          have he_x : Real.exp (-p.1.2) ≤ Real.exp (-(p₀.1.2 - 1)) :=
            Real.exp_le_exp.mpr (by linarith)
          have he_y : Real.exp (-p.2) ≤ Real.exp (-(p₀.2 - 1)) := Real.exp_le_exp.mpr (by linarith)
          calc _ ≤ ((C * Real.exp (-p.1.1)) ^ (m + 1) * Real.exp (-p.1.2) * Real.exp (-z)) *
                (C * Real.exp (-p.1.1) * Real.exp (-z) * Real.exp (-p.2)) :=
                mul_le_mul hkm hA (abs_nonneg _) (by positivity)
            _ = (C * Real.exp (-p.1.1)) ^ (m + 2) * Real.exp (-p.1.2) * Real.exp (-p.2) *
                (Real.exp (-z) * Real.exp (-z)) := by rw [pow_succ]; ring
            _ = (C * Real.exp (-p.1.1)) ^ (m + 2) * Real.exp (-p.1.2) * Real.exp (-p.2) *
                Real.exp (-2 * z) := by rw [ex]
            _ ≤ M * Real.exp (-2 * z) := by dsimp only [M]; gcongr)
      ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul M)
      (Eventually.of_forall fun z ↦
        ((ih.comp (((continuous_fst.comp continuous_fst).prodMk
          (continuous_snd.comp continuous_fst)).prodMk continuous_const)).mul
          (Real.continuous_airyAi.comp
            ((continuous_const.add continuous_snd).add
              (continuous_fst.comp continuous_fst)))).continuousAt)

/-- Derivative of the shifted Hankel power `t ↦ B_{s + 2t}^{m + 1}(x - t, y - t)` at `t = 0`. -/
private lemma hasDerivAt_kernelPow_shift (m : ℕ) :
    ∀ s x y : ℝ,
      HasDerivAt (fun t : ℝ ↦
        kernelPow (volume.restrict (Ioi (0 : ℝ))) (airyHankelShift (s + 2 * t)) m (x - t) (y - t))
        (-∑ j ∈ Finset.range m,
          kernelPow (volume.restrict (Ioi (0 : ℝ))) (airyHankelShift s) j x 0 *
          kernelPow (volume.restrict (Ioi (0 : ℝ))) (airyHankelShift s) (m - 1 - j) 0 y) 0 := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  obtain ⟨C, hC, hAi, _⟩ := airy_decay_const
  induction m with
  | zero =>
    intro s x y
    have hfun : (fun t : ℝ ↦ kernelPow μ (airyHankelShift (s + 2 * t)) 0 (x - t) (y - t)) =
        fun _ ↦ Real.airyAi (x + y + s) := funext fun t ↦ by
      rw [kernelPow_zero, airyHankelShift_def]; congr 1; ring
    rw [hfun]; simp only [Finset.range_zero, Finset.sum_empty, neg_zero]
    exact hasDerivAt_const 0 _
  | succ m ih =>
    intro s x y
    let F : ℝ → ℝ → ℝ := fun t w ↦
      kernelPow μ (airyHankelShift (s + 2 * t)) m (x - t) (w - t) * airyHankelShift s w y
    let F' : ℝ → ℝ → ℝ := fun t w ↦
      (-∑ j ∈ Finset.range m,
        kernelPow μ (airyHankelShift (s + 2 * t)) j (x - t) 0 *
        kernelPow μ (airyHankelShift (s + 2 * t)) (m - 1 - j) 0 (w - t)) * airyHankelShift s w y
    have hrec : ∀ t : ℝ,
        kernelPow μ (airyHankelShift (s + 2 * t)) (m + 1) (x - t) (y - t) =
          ∫ w in Ioi t, F t w := fun t ↦ by
      rw [kernelPow_succ, kernelMul_def]
      have hm := (measurePreserving_add_right (volume : Measure ℝ) (-t)).setIntegral_preimage_emb
        (measurableEmbedding_addRight (-t)) (fun z ↦
          kernelPow μ (airyHankelShift (s + 2 * t)) m (x - t) z *
            airyHankelShift (s + 2 * t) z (y - t)) (Ioi (0 : ℝ))
      have hp : (fun w : ℝ ↦ w + (-t)) ⁻¹' Ioi (0 : ℝ) = Ioi t := by
        ext w; simp only [mem_preimage, mem_Ioi]; constructor <;> intro h <;> linarith
      rw [hp] at hm; rw [← hm]
      refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
      dsimp only [F]; rw [airyHankelShift_def, airyHankelShift_def]
      have hw : w + -t = w - t := (sub_eq_add_neg w t).symm
      rw [hw]; congr 2; ring
    have hcont_F : Continuous (Function.uncurry F) := by
      have h1 : Continuous fun p : ℝ × ℝ ↦
          kernelPow μ (airyHankelShift (s + 2 * p.1)) m (x - p.1) (p.2 - p.1) :=
        (continuous_kernelPow_shift m).comp
          (((continuous_const.add (continuous_const.mul continuous_fst)).prodMk
            (continuous_const.sub continuous_fst)).prodMk (continuous_snd.sub continuous_fst))
      have h2 : Continuous fun p : ℝ × ℝ ↦ airyHankelShift s p.2 y :=
        (show (fun p : ℝ × ℝ ↦ airyHankelShift s p.2 y) = fun p ↦ Real.airyAi (p.2 + y + s) from
          funext fun _ ↦ airyHankelShift_def _ _ _) ▸
          Real.continuous_airyAi.comp ((continuous_snd.add continuous_const).add continuous_const)
      exact h1.mul h2
    have hF_int : ∀ t ∈ Metric.ball (0 : ℝ) 1, IntegrableOn (F t) (Ioi (-1 : ℝ)) := fun t _ ↦
      ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) (-1 : ℝ)).const_mul
        ((C * Real.exp (-(s + 2 * t))) ^ (m + 1) * Real.exp (-(x - t)) * Real.exp t *
          (C * Real.exp (-s) * Real.exp (-y)))).mono'
        (hcont_F.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun w ↦ by
          dsimp only [F]; rw [Real.norm_eq_abs, abs_mul, airyHankelShift_def]
          have h1 := (kernelPow_airyHankel_bound (s := s + 2 * t) hC hAi m).2 (x - t) (w - t)
          have h2 := exp_triple_bound hAi w y s
          have hex : Real.exp (-(w - t)) * Real.exp (-w) = Real.exp t * Real.exp (-2 * w) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc _ ≤ ((C * Real.exp (-(s + 2 * t))) ^ (m + 1) * Real.exp (-(x - t)) *
                Real.exp (-(w - t))) * (C * Real.exp (-s) * Real.exp (-w) * Real.exp (-y)) :=
                mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
            _ = (C * Real.exp (-(s + 2 * t))) ^ (m + 1) * Real.exp (-(x - t)) *
                (C * Real.exp (-s) * Real.exp (-y)) * (Real.exp (-(w - t)) * Real.exp (-w)) := by
                ring
            _ = _ := by rw [hex]; ring)
    have hderiv_F : ∀ w > 0, ∀ t ∈ Metric.ball (0 : ℝ) 1,
        HasDerivAt (fun u ↦ F u w) (F' t w) t := fun w _ t _ ↦ by
      have hlin : HasDerivAt (fun u : ℝ ↦ u - t) 1 t := (hasDerivAt_id t).sub_const t
      have hcomp := HasDerivAt.comp (h := fun u : ℝ ↦ u - t) t
        (show HasDerivAt _ _ ((fun u : ℝ ↦ u - t) t) by
          dsimp only; rw [sub_self]; exact ih (s + 2 * t) (x - t) (w - t)) hlin
      have hfun : ((fun u ↦ kernelPow μ (airyHankelShift (s + 2 * t + 2 * u)) m
            (x - t - u) (w - t - u)) ∘ fun u ↦ u - t) =
          fun u ↦ kernelPow μ (airyHankelShift (s + 2 * u)) m (x - u) (w - u) := funext fun u ↦ by
        simp only [Function.comp_apply]
        congr 1
        · congr 1; ring
        · ring
        · ring
      rw [hfun, mul_one] at hcomp
      exact hcomp.mul_const (airyHankelShift s w y)
    let B₀ : ℝ := (m : ℝ) * (C * Real.exp (-(s - 2))) ^ (m + 1) *
      Real.exp (-(x - 1)) * Real.exp 1 * (C * Real.exp (-s) * Real.exp (-y))
    have hbd_F' : ∀ w > 0, ∀ t ∈ Metric.ball (0 : ℝ) 1, |F' t w| ≤ B₀ * Real.exp (-2 * w) :=
      fun w _ t ht ↦ by
        have ht1 : |t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
        have ht_ge : -1 ≤ t := by linarith [(abs_lt.mp ht1).1]
        have ht_le : t ≤ 1 := (abs_lt.mp ht1).2.le
        dsimp only [F']; rw [abs_mul, abs_neg, airyHankelShift_def]
        have hsum : |∑ j ∈ Finset.range m,
            kernelPow μ (airyHankelShift (s + 2 * t)) j (x - t) 0 *
            kernelPow μ (airyHankelShift (s + 2 * t)) (m - 1 - j) 0 (w - t)| ≤
            (m : ℝ) * ((C * Real.exp (-(s - 2))) ^ (m + 1) *
              Real.exp (-(x - 1)) * Real.exp 1 * Real.exp (-w)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hterm : ∀ j ∈ Finset.range m,
              |kernelPow μ (airyHankelShift (s + 2 * t)) j (x - t) 0 *
                kernelPow μ (airyHankelShift (s + 2 * t)) (m - 1 - j) 0 (w - t)| ≤
              (C * Real.exp (-(s - 2))) ^ (m + 1) * Real.exp (-(x - 1)) * Real.exp 1 *
                Real.exp (-w) := fun j hj ↦ by
            have hjm : j < m := Finset.mem_range.mp hj
            rw [abs_mul]
            have ha := (kernelPow_airyHankel_bound (s := s + 2 * t) hC hAi j).2 (x - t) 0
            have hb := (kernelPow_airyHankel_bound (s := s + 2 * t) hC hAi (m - 1 - j)).2 0 (w - t)
            simp only [neg_zero, Real.exp_zero, mul_one] at ha hb
            have he_s : Real.exp (-(s + 2 * t)) ≤ Real.exp (-(s - 2)) :=
              Real.exp_le_exp.mpr (by linarith)
            have he_x : Real.exp (-(x - t)) ≤ Real.exp (-(x - 1)) :=
              Real.exp_le_exp.mpr (by linarith)
            have he_w : Real.exp (-(w - t)) = Real.exp t * Real.exp (-w) := by
              rw [← Real.exp_add]; congr 1; ring
            have he_t : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.mpr ht_le
            calc _ ≤ ((C * Real.exp (-(s + 2 * t))) ^ (j + 1) * Real.exp (-(x - t))) *
                  ((C * Real.exp (-(s + 2 * t))) ^ (m - 1 - j + 1) * Real.exp (-(w - t))) :=
                  mul_le_mul ha hb (abs_nonneg _) (by positivity)
              _ = (C * Real.exp (-(s + 2 * t))) ^ (m + 1) * Real.exp (-(x - t)) *
                  Real.exp t * Real.exp (-w) := by
                  rw [he_w, show (C * Real.exp (-(s + 2 * t))) ^ (j + 1) * Real.exp (-(x - t)) *
                    ((C * Real.exp (-(s + 2 * t))) ^ (m - 1 - j + 1) *
                      (Real.exp t * Real.exp (-w))) =
                    ((C * Real.exp (-(s + 2 * t))) ^ (j + 1) *
                      (C * Real.exp (-(s + 2 * t))) ^ (m - 1 - j + 1)) *
                    Real.exp (-(x - t)) * Real.exp t * Real.exp (-w) by ring, ← pow_add,
                    show j + 1 + (m - 1 - j + 1) = m + 1 by omega]
              _ ≤ (C * Real.exp (-(s - 2))) ^ (m + 1) * Real.exp (-(x - 1)) * Real.exp 1 *
                  Real.exp (-w) := by gcongr
          calc ∑ j ∈ Finset.range m, _ ≤ ∑ _j ∈ Finset.range m, _ := Finset.sum_le_sum hterm
            _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hA := exp_triple_bound hAi w y s
        have ex : Real.exp (-w) * Real.exp (-w) = Real.exp (-2 * w) := by
          rw [← Real.exp_add]; congr 1; ring
        calc _ ≤ ((m : ℝ) * ((C * Real.exp (-(s - 2))) ^ (m + 1) *
              Real.exp (-(x - 1)) * Real.exp 1 * Real.exp (-w))) *
              (C * Real.exp (-s) * Real.exp (-w) * Real.exp (-y)) :=
              mul_le_mul hsum hA (abs_nonneg _) (by positivity)
          _ = B₀ * (Real.exp (-w) * Real.exp (-w)) := by dsimp only [B₀]; ring
          _ = _ := by rw [ex]
    have hF'0_ct : Continuous (F' 0) := by
      have h1 : Continuous fun w : ℝ ↦ ∑ j ∈ Finset.range m,
          kernelPow μ (airyHankelShift (s + 2 * 0)) j (x - 0) 0 *
          kernelPow μ (airyHankelShift (s + 2 * 0)) (m - 1 - j) 0 (w - 0) := by
        have hsum : ∀ N : ℕ, Continuous fun w : ℝ ↦ ∑ j ∈ Finset.range N,
            kernelPow μ (airyHankelShift (s + 2 * 0)) j (x - 0) 0 *
            kernelPow μ (airyHankelShift (s + 2 * 0)) (m - 1 - j) 0 (w - 0) := fun N ↦ by
          induction N with
          | zero => simpa using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))
          | succ N ihN =>
            have hct : Continuous fun w : ℝ ↦
                kernelPow μ (airyHankelShift (s + 2 * 0)) N (x - 0) 0 *
                kernelPow μ (airyHankelShift (s + 2 * 0)) (m - 1 - N) 0 (w - 0) :=
              continuous_const.mul ((kernelPow_airyHankel_bound (s := s + 2 * 0) hC hAi
                (m - 1 - N)).1.comp (continuous_const.prodMk (continuous_id.sub continuous_const)))
            exact (ihN.add hct).congr fun _ ↦ (Finset.sum_range_succ _ _).symm
        exact hsum m
      have h2 : Continuous fun w : ℝ ↦ airyHankelShift s w y :=
        (show (fun w : ℝ ↦ airyHankelShift s w y) = fun w ↦ Real.airyAi (w + y + s) from
          funext fun _ ↦ airyHankelShift_def _ _ _) ▸
          Real.continuous_airyAi.comp ((continuous_id.add continuous_const).add continuous_const)
      exact h1.neg.mul h2
    have hmain := hasDerivAt_Ioi_shift_param zero_lt_one hcont_F hF_int
      hF'0_ct.aestronglyMeasurable hderiv_F hbd_F'
      ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul B₀)
    have heval : (∫ w in Ioi (0 : ℝ), F' 0 w) - F 0 0 =
        -∑ j ∈ Finset.range (m + 1),
          kernelPow μ (airyHankelShift s) j x 0 * kernelPow μ (airyHankelShift s) (m - j) 0 y := by
      have hterm_int : ∀ j ∈ Finset.range m, IntegrableOn (fun w : ℝ ↦
          kernelPow μ (airyHankelShift s) j x 0 *
          (kernelPow μ (airyHankelShift s) (m - 1 - j) 0 w * airyHankelShift s w y)) (Ioi 0) :=
        fun j _ ↦ ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul
          (|kernelPow μ (airyHankelShift s) j x 0| *
            ((C * Real.exp (-s)) ^ (m - 1 - j + 1) * (C * Real.exp (-s) * Real.exp (-y))))).mono'
          (continuous_const.mul (((kernelPow_airyHankel_bound (s := s) hC hAi (m - 1 - j)).1.comp
            (continuous_const.prodMk continuous_id)).mul
            ((show (fun w ↦ airyHankelShift s w y) = fun w ↦ Real.airyAi (w + y + s) from
              funext fun _ ↦ airyHankelShift_def _ _ _) ▸
              Real.continuous_airyAi.comp
                ((continuous_id.add continuous_const).add continuous_const)))).aestronglyMeasurable
          (Eventually.of_forall fun w ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, airyHankelShift_def]
            have h1 := (kernelPow_airyHankel_bound (s := s) hC hAi (m - 1 - j)).2 0 w
            simp only [neg_zero, Real.exp_zero, mul_one] at h1
            have h2 := exp_triple_bound hAi w y s
            have ex : Real.exp (-w) * Real.exp (-w) = Real.exp (-2 * w) := by
              rw [← Real.exp_add]; congr 1; ring
            calc _ ≤ |kernelPow μ (airyHankelShift s) j x 0| *
                  (((C * Real.exp (-s)) ^ (m - 1 - j + 1) * Real.exp (-w)) *
                    (C * Real.exp (-s) * Real.exp (-w) * Real.exp (-y))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
                    (abs_nonneg _)
              _ = _ := by rw [← ex]; ring)
      have hF'0 : F' 0 = fun w ↦ -∑ j ∈ Finset.range m,
          kernelPow μ (airyHankelShift s) j x 0 *
            (kernelPow μ (airyHankelShift s) (m - 1 - j) 0 w * airyHankelShift s w y) :=
        funext fun w ↦ by
          dsimp only [F']
          simp only [mul_zero, add_zero, sub_zero, neg_mul, Finset.sum_mul, mul_assoc]
      rw [hF'0, integral_neg, integral_finsetSum _ hterm_int]
      have hstep : ∀ j ∈ Finset.range m,
          ∫ w in Ioi (0 : ℝ), kernelPow μ (airyHankelShift s) j x 0 *
            (kernelPow μ (airyHankelShift s) (m - 1 - j) 0 w * airyHankelShift s w y) =
          kernelPow μ (airyHankelShift s) j x 0 *
            kernelPow μ (airyHankelShift s) (m - j) 0 y := fun j hj ↦ by
        have hjm : j < m := Finset.mem_range.mp hj
        rw [integral_const_mul, ← kernelMul_def, ← kernelPow_succ,
          show m - 1 - j + 1 = m - j by omega]
      rw [Finset.sum_congr rfl hstep]
      have hF00 : F 0 0 = kernelPow μ (airyHankelShift s) m x 0 *
          kernelPow μ (airyHankelShift s) 0 0 y := by
        dsimp only [F]; simp only [mul_zero, add_zero, sub_zero, kernelPow_zero]
      rw [hF00, Finset.sum_range_succ, Nat.sub_self]; ring
    rw [heval] at hmain
    simpa only [Nat.add_sub_cancel] using (show (fun t ↦
      kernelPow μ (airyHankelShift (s + 2 * t)) (m + 1) (x - t) (y - t)) =
      fun t ↦ ∫ w in Ioi t, F t w from funext hrec).symm ▸ hmain

/-- Exact derivative of the Airy Hankel power trace:
`d/ds Tr(B_s^{m + 1}) = -((m + 1) / 2) * B_s^{m + 1}(0, 0)`. -/
theorem tw_hda_kerTrPow_aiHankel₁ (m : ℕ) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦
      twKerTrPow₁ (volume.restrict (Ioi (0 : ℝ))) (airyHankelShift u) m)
      (-(((m + 1 : ℕ) : ℝ) / 2) *
        kernelPow (volume.restrict (Ioi (0 : ℝ))) (airyHankelShift s) m 0 0) s := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  obtain ⟨C, hC, hAi, _⟩ := airy_decay_const
  let F : ℝ → ℝ → ℝ := fun t w ↦
    kernelPow μ (airyHankelShift (s + 2 * t)) m (w - t) (w - t)
  let F' : ℝ → ℝ → ℝ := fun t w ↦
    -∑ j ∈ Finset.range m,
      kernelPow μ (airyHankelShift (s + 2 * t)) j (w - t) 0 *
      kernelPow μ (airyHankelShift (s + 2 * t)) (m - 1 - j) 0 (w - t)
  have htr : ∀ t : ℝ, twKerTrPow₁ μ (airyHankelShift (s + 2 * t)) m =
      ∫ w in Ioi t, F t w := fun t ↦ by
    rw [twKerTrPow_def₁]
    have hm := (measurePreserving_add_right (volume : Measure ℝ) (-t)).setIntegral_preimage_emb
      (measurableEmbedding_addRight (-t))
      (fun x ↦ kernelPow μ (airyHankelShift (s + 2 * t)) m x x) (Ioi (0 : ℝ))
    have hp : (fun w : ℝ ↦ w + (-t)) ⁻¹' Ioi (0 : ℝ) = Ioi t := by
      ext w; simp only [mem_preimage, mem_Ioi]; constructor <;> intro h <;> linarith
    rw [hp] at hm; rw [← hm]
    exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by
      dsimp only [F]; rw [sub_eq_add_neg]
  have hcont_F : Continuous (Function.uncurry F) :=
    (continuous_kernelPow_shift m).comp
      (((continuous_const.add (continuous_const.mul continuous_fst)).prodMk
        (continuous_snd.sub continuous_fst)).prodMk (continuous_snd.sub continuous_fst))
  have hF_int : ∀ t ∈ Metric.ball (0 : ℝ) 1, IntegrableOn (F t) (Ioi (-1 : ℝ)) := fun t _ ↦
    ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) (-1 : ℝ)).const_mul
      ((C * Real.exp (-(s + 2 * t))) ^ (m + 1) * Real.exp (2 * t))).mono'
      (hcont_F.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun w ↦ by
        dsimp only [F]; rw [Real.norm_eq_abs]
        have h1 := (kernelPow_airyHankel_bound (s := s + 2 * t) hC hAi m).2 (w - t) (w - t)
        have hex : Real.exp (-(w - t)) * Real.exp (-(w - t)) =
            Real.exp (2 * t) * Real.exp (-2 * w) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc _ ≤ (C * Real.exp (-(s + 2 * t))) ^ (m + 1) *
              (Real.exp (-(w - t)) * Real.exp (-(w - t))) := by linarith
          _ = _ := by rw [hex]; ring)
  have hderiv_F : ∀ w > 0, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun u ↦ F u w) (F' t w) t := fun w _ t _ ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ u - t) 1 t := (hasDerivAt_id t).sub_const t
    have hcomp := HasDerivAt.comp (h := fun u : ℝ ↦ u - t) t
      (show HasDerivAt _ _ ((fun u : ℝ ↦ u - t) t) by
        dsimp only; rw [sub_self]
        exact hasDerivAt_kernelPow_shift m (s + 2 * t) (w - t) (w - t)) hlin
    have hfun : ((fun u ↦ kernelPow μ (airyHankelShift (s + 2 * t + 2 * u)) m
          (w - t - u) (w - t - u)) ∘ fun u ↦ u - t) = fun u ↦ F u w := funext fun u ↦ by
      simp only [Function.comp_apply, F]
      congr 1
      · congr 1; ring
      · ring
      · ring
    rw [hfun, mul_one] at hcomp; exact hcomp
  let B₀ : ℝ := (m : ℝ) * (C * Real.exp (-(s - 2))) ^ (m + 1) * Real.exp 2
  have hbd_F' : ∀ w > 0, ∀ t ∈ Metric.ball (0 : ℝ) 1, |F' t w| ≤ B₀ * Real.exp (-2 * w) :=
    fun w _ t ht ↦ by
      have ht1 : |t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have ht_ge : -1 ≤ t := by linarith [(abs_lt.mp ht1).1]
      have ht_le : t ≤ 1 := (abs_lt.mp ht1).2.le
      dsimp only [F']; rw [abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ j ∈ Finset.range m,
          |kernelPow μ (airyHankelShift (s + 2 * t)) j (w - t) 0 *
            kernelPow μ (airyHankelShift (s + 2 * t)) (m - 1 - j) 0 (w - t)| ≤
          (C * Real.exp (-(s - 2))) ^ (m + 1) * Real.exp 2 * Real.exp (-2 * w) := fun j hj ↦ by
        have hjm : j < m := Finset.mem_range.mp hj
        rw [abs_mul]
        have ha := (kernelPow_airyHankel_bound (s := s + 2 * t) hC hAi j).2 (w - t) 0
        have hb := (kernelPow_airyHankel_bound (s := s + 2 * t) hC hAi (m - 1 - j)).2 0 (w - t)
        simp only [neg_zero, Real.exp_zero, mul_one] at ha hb
        have he_s : Real.exp (-(s + 2 * t)) ≤ Real.exp (-(s - 2)) :=
          Real.exp_le_exp.mpr (by linarith)
        have he_w : Real.exp (-(w - t)) * Real.exp (-(w - t)) =
            Real.exp (2 * t) * Real.exp (-2 * w) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have he_t : Real.exp (2 * t) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
        calc _ ≤ ((C * Real.exp (-(s + 2 * t))) ^ (j + 1) * Real.exp (-(w - t))) *
              ((C * Real.exp (-(s + 2 * t))) ^ (m - 1 - j + 1) * Real.exp (-(w - t))) :=
              mul_le_mul ha hb (abs_nonneg _) (by positivity)
          _ = (C * Real.exp (-(s + 2 * t))) ^ (m + 1) * Real.exp (2 * t) * Real.exp (-2 * w) := by
              rw [show (C * Real.exp (-(s + 2 * t))) ^ (j + 1) * Real.exp (-(w - t)) *
                ((C * Real.exp (-(s + 2 * t))) ^ (m - 1 - j + 1) * Real.exp (-(w - t))) =
                ((C * Real.exp (-(s + 2 * t))) ^ (j + 1) *
                  (C * Real.exp (-(s + 2 * t))) ^ (m - 1 - j + 1)) *
                (Real.exp (-(w - t)) * Real.exp (-(w - t))) by ring, ← pow_add,
                show j + 1 + (m - 1 - j + 1) = m + 1 by omega, he_w]; ring
          _ ≤ (C * Real.exp (-(s - 2))) ^ (m + 1) * Real.exp 2 * Real.exp (-2 * w) := by gcongr
      calc ∑ j ∈ Finset.range m, _ ≤ ∑ _j ∈ Finset.range m, _ := Finset.sum_le_sum hterm
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp only [B₀]; ring
  have hF'0_ct : Continuous (F' 0) := by
    have hsum : ∀ N : ℕ, Continuous fun w : ℝ ↦ ∑ j ∈ Finset.range N,
        kernelPow μ (airyHankelShift (s + 2 * 0)) j (w - 0) 0 *
        kernelPow μ (airyHankelShift (s + 2 * 0)) (m - 1 - j) 0 (w - 0) := fun N ↦ by
      induction N with
      | zero => simpa using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))
      | succ N ihN =>
        have hct : Continuous fun w : ℝ ↦
            kernelPow μ (airyHankelShift (s + 2 * 0)) N (w - 0) 0 *
            kernelPow μ (airyHankelShift (s + 2 * 0)) (m - 1 - N) 0 (w - 0) :=
          ((kernelPow_airyHankel_bound (s := s + 2 * 0) hC hAi N).1.comp
            ((continuous_id.sub continuous_const).prodMk continuous_const)).mul
          ((kernelPow_airyHankel_bound (s := s + 2 * 0) hC hAi (m - 1 - N)).1.comp
            (continuous_const.prodMk (continuous_id.sub continuous_const)))
        exact (ihN.add hct).congr fun _ ↦ (Finset.sum_range_succ _ _).symm
    exact (hsum m).neg
  have h0 := hasDerivAt_Ioi_shift_param zero_lt_one hcont_F hF_int
    hF'0_ct.aestronglyMeasurable hderiv_F hbd_F'
    ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul B₀)
  have heval : (∫ w in Ioi (0 : ℝ), F' 0 w) - F 0 0 =
      -((m + 1 : ℕ) : ℝ) * kernelPow μ (airyHankelShift s) m 0 0 := by
    have hterm_int : ∀ j ∈ Finset.range m, IntegrableOn (fun w : ℝ ↦
        kernelPow μ (airyHankelShift s) j w 0 *
        kernelPow μ (airyHankelShift s) (m - 1 - j) 0 w) (Ioi 0) := fun j _ ↦
      ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul
        ((C * Real.exp (-s)) ^ (j + 1) * (C * Real.exp (-s)) ^ (m - 1 - j + 1))).mono'
        (((kernelPow_airyHankel_bound (s := s) hC hAi j).1.comp
          (continuous_id.prodMk continuous_const)).mul
        ((kernelPow_airyHankel_bound (s := s) hC hAi (m - 1 - j)).1.comp
          (continuous_const.prodMk continuous_id))).aestronglyMeasurable
        (Eventually.of_forall fun w ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          have ha := (kernelPow_airyHankel_bound (s := s) hC hAi j).2 w 0
          have hb := (kernelPow_airyHankel_bound (s := s) hC hAi (m - 1 - j)).2 0 w
          simp only [neg_zero, Real.exp_zero, mul_one] at ha hb
          have ex : Real.exp (-w) * Real.exp (-w) = Real.exp (-2 * w) := by
            rw [← Real.exp_add]; congr 1; ring
          calc _ ≤ ((C * Real.exp (-s)) ^ (j + 1) * Real.exp (-w)) *
                ((C * Real.exp (-s)) ^ (m - 1 - j + 1) * Real.exp (-w)) :=
                mul_le_mul ha hb (abs_nonneg _) (by positivity)
            _ = _ := by rw [← ex]; ring)
    have hF'0 : F' 0 = fun w ↦ -∑ j ∈ Finset.range m,
        kernelPow μ (airyHankelShift s) j w 0 *
        kernelPow μ (airyHankelShift s) (m - 1 - j) 0 w := funext fun w ↦ by
      dsimp only [F']; simp only [mul_zero, add_zero, sub_zero]
    rw [hF'0, integral_neg, integral_finsetSum _ hterm_int]
    have hstep : ∀ j ∈ Finset.range m,
        ∫ w in Ioi (0 : ℝ), kernelPow μ (airyHankelShift s) j w 0 *
          kernelPow μ (airyHankelShift s) (m - 1 - j) 0 w =
        kernelPow μ (airyHankelShift s) m 0 0 := fun j hj ↦ by
      have hjm : j < m := Finset.mem_range.mp hj
      have hsym : (fun w ↦ kernelPow μ (airyHankelShift s) j w 0 *
          kernelPow μ (airyHankelShift s) (m - 1 - j) 0 w) =
          fun w ↦ kernelPow μ (airyHankelShift s) j 0 w *
          kernelPow μ (airyHankelShift s) (m - 1 - j) w 0 := funext fun w ↦ by
        rw [kernelPow_airyHankel_symm s j w 0, kernelPow_airyHankel_symm s (m - 1 - j) 0 w]
      rw [hsym, ← kernelMul_def, kernelMul_kernelPow_airyHankel,
        show j + (m - 1 - j) + 1 = m by omega]
    rw [Finset.sum_congr rfl hstep, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hF00 : F 0 0 = kernelPow μ (airyHankelShift s) m 0 0 := by
      dsimp only [F]; simp only [mul_zero, add_zero, sub_zero]
    rw [hF00]; push_cast; ring
  rw [heval] at h0
  have htr_hd : HasDerivAt (fun t ↦ twKerTrPow₁ μ (airyHankelShift (s + 2 * t)) m)
      (-((m + 1 : ℕ) : ℝ) * kernelPow μ (airyHankelShift s) m 0 0) 0 :=
    (show (fun t ↦ twKerTrPow₁ μ (airyHankelShift (s + 2 * t)) m) =
      fun t ↦ ∫ w in Ioi t, F t w from funext htr).symm ▸ h0
  have hlin : HasDerivAt (fun u : ℝ ↦ (u - s) / 2) (1 / 2) s := by
    simpa using ((hasDerivAt_id s).sub_const s).div_const (2 : ℝ)
  have hcomp := (show HasDerivAt (fun t ↦ twKerTrPow₁ μ (airyHankelShift (s + 2 * t)) m)
      (-((m + 1 : ℕ) : ℝ) * kernelPow μ (airyHankelShift s) m 0 0) ((s - s) / 2) by
    simpa using htr_hd).comp s hlin
  have hfun : (fun u : ℝ ↦ twKerTrPow₁ μ (airyHankelShift (s + 2 * ((u - s) / 2))) m) =
      fun u ↦ twKerTrPow₁ μ (airyHankelShift u) m := funext fun u ↦ by congr 2; ring
  rw [Function.comp_def, hfun] at hcomp
  exact hcomp.congr_deriv (by ring)

/-- Simultaneous exact derivatives of `airyHankelIterOne s n x` with respect to `x` and `s`. -/
theorem hasDerivAt_airyHankelIterOne (n : ℕ) :
    ∀ s x : ℝ,
      HasDerivAt (fun u : ℝ ↦ airyHankelIterOne s n u)
        (-∑ j ∈ Finset.range n,
          (-1 : ℝ) ^ (n - 1 - j) *
            kernelPow (volume.restrict (Ioi (0 : ℝ))) (airyHankelShift s) (n - 1 - j) x 0 *
            airyHankelIterOne s j 0) x ∧
      HasDerivAt (fun t : ℝ ↦ airyHankelIterOne t n x)
        (-∑ j ∈ Finset.range n,
          if (n - j) % 2 = 1 then
            kernelPow (volume.restrict (Ioi (0 : ℝ))) (airyHankelShift s) (n - 1 - j) x 0 *
              airyHankelIterOne s j 0
          else 0) s := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  obtain ⟨C, hC, hAi, hdAi⟩ := airy_decay_const
  induction n with
  | zero =>
    intro s x
    simp only [airyHankelIterOne_zero, Finset.range_zero, Finset.sum_empty, neg_zero]
    exact ⟨hasDerivAt_const x 1, hasDerivAt_const s 1⟩
  | succ n ih =>
    intro s x
    -- Part A: derivative w.r.t. `x` by differentiating under the integral sign + IBP on `Ioi 0`
    have hd_x_raw : HasDerivAt (fun u : ℝ ↦ airyHankelIterOne s (n + 1) u)
        (∫ y in Ioi (0 : ℝ), deriv Real.airyAi (x + y + s) * airyHankelIterOne s n y) x := by
      have hfun : (fun u : ℝ ↦ airyHankelIterOne s (n + 1) u) = fun u ↦
          ∫ y in Ioi (0 : ℝ), Real.airyAi (u + y + s) * airyHankelIterOne s n y :=
        funext fun u ↦ airyHankelIterOne_succ s n u
      rw [hfun]
      have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun u y ↦ Real.airyAi (u + y + s) * airyHankelIterOne s n y)
        (F' := fun u y ↦ deriv Real.airyAi (u + y + s) * airyHankelIterOne s n y)
        (Metric.ball_mem_nhds x zero_lt_one)
        (Eventually.of_forall fun u ↦
          ((Real.continuous_airyAi.comp ((continuous_const.add continuous_id).add continuous_const)
            ).mul (airyHankelIterOne_bound (s := s) hC hAi n).1).aestronglyMeasurable)
        (((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul
          ((C * Real.exp (-s)) ^ (n + 1) * Real.exp (-x))).mono'
          ((Real.continuous_airyAi.comp ((continuous_const.add continuous_id).add continuous_const)
            ).mul (airyHankelIterOne_bound (s := s) hC hAi n).1).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ by
            rw [Real.norm_eq_abs, abs_mul, neg_one_mul]
            have hA := exp_triple_bound hAi x y s
            calc _ ≤ (C * Real.exp (-s) * Real.exp (-x) * Real.exp (-y)) *
                  (C * Real.exp (-s)) ^ n :=
                  mul_le_mul hA ((airyHankelIterOne_bound (s := s) hC hAi n).2.1 y hy.out.le)
                    (abs_nonneg _) (by positivity)
              _ = _ := by rw [pow_succ]; ring))
        ((continuous_deriv_airyAi_real.comp
          ((continuous_const.add continuous_id).add continuous_const)).mul
          (airyHankelIterOne_bound (s := s) hC hAi n).1).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioi).mono fun y hy u hu ↦ by
          have hux : x - 1 ≤ u := by
            have := Metric.mem_ball.mp hu; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
          rw [Real.norm_eq_abs, abs_mul, neg_one_mul]
          have hA : |deriv Real.airyAi (u + y + s)| ≤
              C * Real.exp (-s) * Real.exp (-(x - 1)) * Real.exp (-y) := by
            have he : Real.exp (-u) ≤ Real.exp (-(x - 1)) := Real.exp_le_exp.mpr (by linarith)
            exact (exp_triple_bound hdAi u y s).trans (by gcongr)
          calc _ ≤ (C * Real.exp (-s) * Real.exp (-(x - 1)) * Real.exp (-y)) *
                (C * Real.exp (-s)) ^ n :=
                mul_le_mul hA ((airyHankelIterOne_bound (s := s) hC hAi n).2.1 y hy.out.le)
                  (abs_nonneg _) (by positivity)
            _ = (C * Real.exp (-s)) ^ (n + 1) * Real.exp (-(x - 1)) * Real.exp (-y) := by
                rw [pow_succ]; ring)
        ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul
          ((C * Real.exp (-s)) ^ (n + 1) * Real.exp (-(x - 1))))
        ((ae_restrict_mem measurableSet_Ioi).mono fun y _ u _ ↦ by
          have h1 := (hasDerivAt_airyAi_real (u + y + s)).comp u
            (((hasDerivAt_id u).add_const y).add_const s)
          simpa using h1.mul_const (airyHankelIterOne s n y))
      exact h.2
    have hint1 : IntegrableOn (fun y ↦ deriv Real.airyAi (x + y + s) * airyHankelIterOne s n y)
        (Ioi 0) :=
      ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul
        ((C * Real.exp (-s)) ^ (n + 1) * Real.exp (-x))).mono'
        ((continuous_deriv_airyAi_real.comp
          ((continuous_const.add continuous_id).add continuous_const)).mul
          (airyHankelIterOne_bound (s := s) hC hAi n).1).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ by
          rw [Real.norm_eq_abs, abs_mul, neg_one_mul]
          calc _ ≤ (C * Real.exp (-s) * Real.exp (-x) * Real.exp (-y)) *
                (C * Real.exp (-s)) ^ n :=
                mul_le_mul (exp_triple_bound hdAi x y s)
                  ((airyHankelIterOne_bound (s := s) hC hAi n).2.1 y hy.out.le)
                  (abs_nonneg _) (by positivity)
            _ = _ := by rw [pow_succ]; ring)
    have hibp : ∫ y in Ioi (0 : ℝ), deriv Real.airyAi (x + y + s) * airyHankelIterOne s n y =
        -∑ j ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ (n - j) * kernelPow μ (airyHankelShift s) (n - j) x 0 *
            airyHankelIterOne s j 0 := by
      let f' : ℝ → ℝ := fun y ↦ -∑ j ∈ Finset.range n,
        (-1 : ℝ) ^ (n - 1 - j) * kernelPow μ (airyHankelShift s) (n - 1 - j) y 0 *
          airyHankelIterOne s j 0
      have hint_term : ∀ j ∈ Finset.range n, IntegrableOn (fun y ↦
          Real.airyAi (x + y + s) * ((-1 : ℝ) ^ (n - 1 - j) *
            kernelPow μ (airyHankelShift s) (n - 1 - j) y 0 * airyHankelIterOne s j 0)) (Ioi 0) :=
        fun j hj ↦ by
          have hjn : j < n := Finset.mem_range.mp hj
          refine ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul
            ((C * Real.exp (-s)) ^ (n + 1) * Real.exp (-x))).mono'
            ((Real.continuous_airyAi.comp
              ((continuous_const.add continuous_id).add continuous_const)).mul
              ((continuous_const.mul ((kernelPow_airyHankel_bound (s := s) hC hAi
                (n - 1 - j)).1.comp (continuous_id.prodMk continuous_const))).mul
                continuous_const)).aestronglyMeasurable
            (Eventually.of_forall fun y ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
                one_pow, one_mul]
              have hA := exp_triple_bound hAi x y s
              have hK := (kernelPow_airyHankel_bound (s := s) hC hAi (n - 1 - j)).2 y 0
              simp only [neg_zero, Real.exp_zero, mul_one] at hK
              have hI := (airyHankelIterOne_bound (s := s) hC hAi j).2.1 0 le_rfl
              have ex : Real.exp (-y) * Real.exp (-y) = Real.exp (-2 * y) := by
                rw [← Real.exp_add]; congr 1; ring
              calc _ ≤ (C * Real.exp (-s) * Real.exp (-x) * Real.exp (-y)) *
                    (((C * Real.exp (-s)) ^ (n - 1 - j + 1) * Real.exp (-y)) *
                      (C * Real.exp (-s)) ^ j) :=
                    mul_le_mul hA (mul_le_mul hK hI (abs_nonneg _) (by positivity))
                      (by positivity) (by positivity)
                _ = (C * Real.exp (-s)) ^ (n + 1) * Real.exp (-x) *
                    (Real.exp (-y) * Real.exp (-y)) := by
                    rw [show (C * Real.exp (-s) * Real.exp (-x) * Real.exp (-y)) *
                      ((C * Real.exp (-s)) ^ (n - 1 - j + 1) * Real.exp (-y) *
                        (C * Real.exp (-s)) ^ j) =
                      ((C * Real.exp (-s)) * ((C * Real.exp (-s)) ^ (n - 1 - j + 1) *
                        (C * Real.exp (-s)) ^ j)) * Real.exp (-x) *
                      (Real.exp (-y) * Real.exp (-y)) by ring, ← pow_add, ← pow_succ',
                      show n - 1 - j + 1 + j + 1 = n + 1 by omega]
                _ = _ := by rw [ex])
      have hint2 : IntegrableOn (fun y ↦ Real.airyAi (x + y + s) * f' y) (Ioi 0) := by
        have hf2 : (fun y ↦ Real.airyAi (x + y + s) * f' y) = fun y ↦
            -∑ j ∈ Finset.range n, Real.airyAi (x + y + s) *
              ((-1 : ℝ) ^ (n - 1 - j) * kernelPow μ (airyHankelShift s) (n - 1 - j) y 0 *
                airyHankelIterOne s j 0) := funext fun y ↦ by
          dsimp only [f']; rw [mul_neg, Finset.mul_sum]
        rw [hf2]; exact (integrable_finsetSum _ hint_term).neg
      have hftc : ∫ y in Ioi (0 : ℝ),
          (deriv Real.airyAi (x + y + s) * airyHankelIterOne s n y +
            Real.airyAi (x + y + s) * f' y) =
          0 - Real.airyAi (x + 0 + s) * airyHankelIterOne s n 0 := by
        have hint_add : IntegrableOn (fun y ↦
            deriv Real.airyAi (x + y + s) * airyHankelIterOne s n y +
              Real.airyAi (x + y + s) * f' y) (Ioi 0) := hint1.add hint2
        refine integral_Ioi_of_hasDerivAt_of_tendsto'
          (f := fun y ↦ Real.airyAi (x + y + s) * airyHankelIterOne s n y)
          (m := 0) (fun y _ ↦ ?_) hint_add ?_
        · have hA : HasDerivAt (fun u : ℝ ↦ Real.airyAi (x + u + s))
              (deriv Real.airyAi (x + y + s)) y := by
            simpa [Function.comp_def] using (hasDerivAt_airyAi_real (x + y + s)).comp y
              (((hasDerivAt_id y).const_add x).add_const s)
          exact hA.mul (ih s y).1
        · refine squeeze_zero_norm' (a := fun y ↦ (C * Real.exp (-s)) ^ (n + 1) *
              Real.exp (-x) * Real.exp (-y)) ?_ ?_
          · filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
            rw [Real.norm_eq_abs, abs_mul]
            calc _ ≤ (C * Real.exp (-s) * Real.exp (-x) * Real.exp (-y)) *
                  (C * Real.exp (-s)) ^ n :=
                  mul_le_mul (exp_triple_bound hAi x y s)
                    ((airyHankelIterOne_bound (s := s) hC hAi n).2.1 y hy)
                    (abs_nonneg _) (by positivity)
              _ = _ := by rw [pow_succ]; ring
          · simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul
              ((C * Real.exp (-s)) ^ (n + 1) * Real.exp (-x))
      rw [integral_add hint1 hint2, add_zero, zero_sub] at hftc
      have hterm_eval : ∫ y in Ioi (0 : ℝ), Real.airyAi (x + y + s) * f' y =
          -∑ j ∈ Finset.range n, (-1 : ℝ) ^ (n - 1 - j) *
            kernelPow μ (airyHankelShift s) (n - j) x 0 * airyHankelIterOne s j 0 := by
        have hf2 : (fun y ↦ Real.airyAi (x + y + s) * f' y) = fun y ↦
            -∑ j ∈ Finset.range n, Real.airyAi (x + y + s) *
              ((-1 : ℝ) ^ (n - 1 - j) * kernelPow μ (airyHankelShift s) (n - 1 - j) y 0 *
                airyHankelIterOne s j 0) := funext fun y ↦ by
          dsimp only [f']; rw [mul_neg, Finset.mul_sum]
        rw [hf2, integral_neg, integral_finsetSum _ hint_term]; congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn : j < n := Finset.mem_range.mp hj
        have hrw : (fun y ↦ Real.airyAi (x + y + s) * ((-1 : ℝ) ^ (n - 1 - j) *
            kernelPow μ (airyHankelShift s) (n - 1 - j) y 0 * airyHankelIterOne s j 0)) =
            fun y ↦ ((-1 : ℝ) ^ (n - 1 - j) * airyHankelIterOne s j 0) *
              (airyHankelShift s x y * kernelPow μ (airyHankelShift s) (n - 1 - j) y 0) :=
          funext fun y ↦ by rw [airyHankelShift_def]; ring
        rw [hrw, integral_const_mul, ← kernelMul_def, kernelMul_airyHankel_kernelPow,
          show n - 1 - j + 1 = n - j by omega]; ring
      have h0_eq : Real.airyAi (x + s) * airyHankelIterOne s n 0 =
          (-1 : ℝ) ^ (n - n) * kernelPow μ (airyHankelShift s) (n - n) x 0 *
            airyHankelIterOne s n 0 := by
        rw [Nat.sub_self, pow_zero, one_mul, kernelPow_zero, airyHankelShift_def, add_zero]
      have hsign : ∀ j ∈ Finset.range n,
          -((-1 : ℝ) ^ (n - 1 - j) * kernelPow μ (airyHankelShift s) (n - j) x 0 *
            airyHankelIterOne s j 0) =
          (-1 : ℝ) ^ (n - j) * kernelPow μ (airyHankelShift s) (n - j) x 0 *
            airyHankelIterOne s j 0 := fun j hj ↦ by
        have hjn : j < n := Finset.mem_range.mp hj
        have hp : (-1 : ℝ) ^ (n - j) = -((-1 : ℝ) ^ (n - 1 - j)) := by
          rw [show n - j = (n - 1 - j) + 1 by omega, pow_succ]; ring
        rw [hp]; ring
      rw [hterm_eval] at hftc
      have hstep : ∫ y in Ioi (0 : ℝ), deriv Real.airyAi (x + y + s) * airyHankelIterOne s n y =
          -Real.airyAi (x + s) * airyHankelIterOne s n 0 +
            ∑ j ∈ Finset.range n, (-1 : ℝ) ^ (n - 1 - j) *
              kernelPow μ (airyHankelShift s) (n - j) x 0 * airyHankelIterOne s j 0 := by linarith
      rw [hstep, Finset.sum_range_succ, neg_add, ← h0_eq]
      have hneg_sum : -∑ j ∈ Finset.range n, (-1 : ℝ) ^ (n - j) *
          kernelPow μ (airyHankelShift s) (n - j) x 0 * airyHankelIterOne s j 0 =
          ∑ j ∈ Finset.range n, (-1 : ℝ) ^ (n - 1 - j) *
            kernelPow μ (airyHankelShift s) (n - j) x 0 * airyHankelIterOne s j 0 := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have := hsign j hj; linarith
      rw [hneg_sum]; ring
    have hd_x : HasDerivAt (fun u : ℝ ↦ airyHankelIterOne s (n + 1) u)
        (-∑ j ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ (n + 1 - 1 - j) * kernelPow μ (airyHankelShift s) (n + 1 - 1 - j) x 0 *
            airyHankelIterOne s j 0) x := by
      simpa only [Nat.add_sub_cancel] using hibp ▸ hd_x_raw
    -- Part B: derivative w.r.t. `s` under the integral sign using Part A + IH
    let g' : ℝ → ℝ → ℝ := fun t y ↦
      -∑ j ∈ Finset.range n, if (n - j) % 2 = 1 then
        kernelPow μ (airyHankelShift t) (n - 1 - j) y 0 * airyHankelIterOne t j 0 else 0
    have hd_s_raw : HasDerivAt (fun t : ℝ ↦ airyHankelIterOne t (n + 1) x)
        (∫ y in Ioi (0 : ℝ), (deriv Real.airyAi (x + y + s) * airyHankelIterOne s n y +
          Real.airyAi (x + y + s) * g' s y)) s := by
      have hfun : (fun t : ℝ ↦ airyHankelIterOne t (n + 1) x) = fun t ↦
          ∫ y in Ioi (0 : ℝ), Real.airyAi (x + y + t) * airyHankelIterOne t n y :=
        funext fun t ↦ airyHankelIterOne_succ t n x
      rw [hfun]
      have hg'_ct : Continuous (g' s) := by
        have hsum : ∀ N : ℕ, Continuous fun y : ℝ ↦ ∑ j ∈ Finset.range N,
            if (n - j) % 2 = 1 then
              kernelPow μ (airyHankelShift s) (n - 1 - j) y 0 * airyHankelIterOne s j 0 else 0 :=
          fun N ↦ by
            induction N with
            | zero => simpa using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))
            | succ N ihN =>
              have hct : Continuous fun y : ℝ ↦ if (n - N) % 2 = 1 then
                  kernelPow μ (airyHankelShift s) (n - 1 - N) y 0 * airyHankelIterOne s N 0
                else 0 := by
                split_ifs
                · exact ((kernelPow_airyHankel_bound (s := s) hC hAi (n - 1 - N)).1.comp
                    (continuous_id.prodMk continuous_const)).mul continuous_const
                · exact continuous_const
              exact (ihN.add hct).congr fun _ ↦ (Finset.sum_range_succ _ _).symm
        exact (hsum n).neg
      let M : ℝ := (1 + (n : ℝ)) * (C * Real.exp (-(s - 1))) ^ (n + 1) * Real.exp (-x)
      have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun t y ↦ Real.airyAi (x + y + t) * airyHankelIterOne t n y)
        (F' := fun t y ↦ deriv Real.airyAi (x + y + t) * airyHankelIterOne t n y +
          Real.airyAi (x + y + t) * g' t y)
        (Metric.ball_mem_nhds s zero_lt_one)
        (Eventually.of_forall fun t ↦
          ((Real.continuous_airyAi.comp ((continuous_const.add continuous_id).add continuous_const)
            ).mul (airyHankelIterOne_bound (s := t) hC hAi n).1).aestronglyMeasurable)
        (((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul
          ((C * Real.exp (-s)) ^ (n + 1) * Real.exp (-x))).mono'
          ((Real.continuous_airyAi.comp ((continuous_const.add continuous_id).add continuous_const)
            ).mul (airyHankelIterOne_bound (s := s) hC hAi n).1).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ by
            rw [Real.norm_eq_abs, abs_mul, neg_one_mul]
            calc _ ≤ (C * Real.exp (-s) * Real.exp (-x) * Real.exp (-y)) *
                  (C * Real.exp (-s)) ^ n :=
                  mul_le_mul (exp_triple_bound hAi x y s)
                    ((airyHankelIterOne_bound (s := s) hC hAi n).2.1 y hy.out.le)
                    (abs_nonneg _) (by positivity)
              _ = _ := by rw [pow_succ]; ring))
        (((continuous_deriv_airyAi_real.comp
          ((continuous_const.add continuous_id).add continuous_const)).mul
          (airyHankelIterOne_bound (s := s) hC hAi n).1).add
          ((Real.continuous_airyAi.comp
            ((continuous_const.add continuous_id).add continuous_const)).mul hg'_ct)
          ).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioi).mono fun y hy t ht ↦ by
          have hts : s - 1 ≤ t := by
            have := Metric.mem_ball.mp ht; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
          have he_t : Real.exp (-t) ≤ Real.exp (-(s - 1)) := Real.exp_le_exp.mpr (by linarith)
          rw [Real.norm_eq_abs, neg_one_mul]
          have h1 : |deriv Real.airyAi (x + y + t) * airyHankelIterOne t n y| ≤
              (C * Real.exp (-(s - 1))) ^ (n + 1) * Real.exp (-x) * Real.exp (-y) := by
            rw [abs_mul]
            have hA : |deriv Real.airyAi (x + y + t)| ≤
                C * Real.exp (-(s - 1)) * Real.exp (-x) * Real.exp (-y) :=
              (exp_triple_bound hdAi x y t).trans (by gcongr)
            have hI : |airyHankelIterOne t n y| ≤ (C * Real.exp (-(s - 1))) ^ n :=
              ((airyHankelIterOne_bound (s := t) hC hAi n).2.1 y hy.out.le).trans (by gcongr)
            calc _ ≤ (C * Real.exp (-(s - 1)) * Real.exp (-x) * Real.exp (-y)) *
                  (C * Real.exp (-(s - 1))) ^ n := mul_le_mul hA hI (abs_nonneg _) (by positivity)
              _ = _ := by rw [pow_succ]; ring
          have h2 : |Real.airyAi (x + y + t) * g' t y| ≤
              (n : ℝ) * (C * Real.exp (-(s - 1))) ^ (n + 1) * Real.exp (-x) * Real.exp (-y) := by
            rw [abs_mul]
            have hA : |Real.airyAi (x + y + t)| ≤
                C * Real.exp (-(s - 1)) * Real.exp (-x) * Real.exp (-y) :=
              (exp_triple_bound hAi x y t).trans (by gcongr)
            have hg : |g' t y| ≤ (n : ℝ) * (C * Real.exp (-(s - 1))) ^ n := by
              dsimp only [g']; rw [abs_neg]
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              have htm : ∀ j ∈ Finset.range n,
                  |if (n - j) % 2 = 1 then
                    kernelPow μ (airyHankelShift t) (n - 1 - j) y 0 * airyHankelIterOne t j 0
                  else 0| ≤ (C * Real.exp (-(s - 1))) ^ n := fun j hj ↦ by
                have hjn : j < n := Finset.mem_range.mp hj
                split_ifs
                · rw [abs_mul]
                  have hK := (kernelPow_airyHankel_bound (s := t) hC hAi (n - 1 - j)).2 y 0
                  simp only [neg_zero, Real.exp_zero, mul_one] at hK
                  have hK' : |kernelPow μ (airyHankelShift t) (n - 1 - j) y 0| ≤
                      (C * Real.exp (-t)) ^ (n - 1 - j + 1) :=
                    hK.trans (mul_le_of_le_one_right (by positivity)
                      (Real.exp_le_one_iff.mpr (by linarith [hy.out])))
                  have hI := (airyHankelIterOne_bound (s := t) hC hAi j).2.1 0 le_rfl
                  calc _ ≤ (C * Real.exp (-t)) ^ (n - 1 - j + 1) * (C * Real.exp (-t)) ^ j :=
                        mul_le_mul hK' hI (abs_nonneg _) (by positivity)
                    _ = (C * Real.exp (-t)) ^ n := by
                        rw [← pow_add, show n - 1 - j + 1 + j = n by omega]
                    _ ≤ (C * Real.exp (-(s - 1))) ^ n := by gcongr
                · rw [abs_zero]; positivity
              calc ∑ j ∈ Finset.range n, _ ≤ ∑ _j ∈ Finset.range n, _ := Finset.sum_le_sum htm
                _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            calc _ ≤ (C * Real.exp (-(s - 1)) * Real.exp (-x) * Real.exp (-y)) *
                  ((n : ℝ) * (C * Real.exp (-(s - 1))) ^ n) :=
                  mul_le_mul hA hg (abs_nonneg _) (by positivity)
              _ = _ := by rw [pow_succ]; ring
          exact (abs_add_le _ _).trans (by dsimp only [M]; linarith))
        ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul M)
        ((ae_restrict_mem measurableSet_Ioi).mono fun y _ t _ ↦ by
          have hA : HasDerivAt (fun u : ℝ ↦ Real.airyAi (x + y + u))
              (deriv Real.airyAi (x + y + t)) t := by
            simpa [Function.comp_def] using (hasDerivAt_airyAi_real (x + y + t)).comp t
              ((hasDerivAt_id t).const_add (x + y))
          exact hA.mul (ih t y).2)
      exact h.2
    have hsplit_s : ∫ y in Ioi (0 : ℝ), (deriv Real.airyAi (x + y + s) * airyHankelIterOne s n y +
        Real.airyAi (x + y + s) * g' s y) =
        -∑ j ∈ Finset.range (n + 1), if (n + 1 - j) % 2 = 1 then
          kernelPow μ (airyHankelShift s) (n - j) x 0 * airyHankelIterOne s j 0 else 0 := by
      have hi_term : ∀ j ∈ Finset.range n, IntegrableOn (fun y ↦
          Real.airyAi (x + y + s) * (if (n - j) % 2 = 1 then
            kernelPow μ (airyHankelShift s) (n - 1 - j) y 0 * airyHankelIterOne s j 0 else 0))
          (Ioi 0) := fun j hj ↦ by
        have hjn : j < n := Finset.mem_range.mp hj
        by_cases hp : (n - j) % 2 = 1
        · simp only [hp, ↓reduceIte]
          refine ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul
            ((C * Real.exp (-s)) ^ (n + 1) * Real.exp (-x))).mono'
            ((Real.continuous_airyAi.comp
              ((continuous_const.add continuous_id).add continuous_const)).mul
              (((kernelPow_airyHankel_bound (s := s) hC hAi (n - 1 - j)).1.comp
                (continuous_id.prodMk continuous_const)).mul continuous_const)
              ).aestronglyMeasurable
            (Eventually.of_forall fun y ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_mul]
              have hA := exp_triple_bound hAi x y s
              have hK := (kernelPow_airyHankel_bound (s := s) hC hAi (n - 1 - j)).2 y 0
              simp only [neg_zero, Real.exp_zero, mul_one] at hK
              have hI := (airyHankelIterOne_bound (s := s) hC hAi j).2.1 0 le_rfl
              have ex : Real.exp (-y) * Real.exp (-y) = Real.exp (-2 * y) := by
                rw [← Real.exp_add]; congr 1; ring
              calc _ ≤ (C * Real.exp (-s) * Real.exp (-x) * Real.exp (-y)) *
                    (((C * Real.exp (-s)) ^ (n - 1 - j + 1) * Real.exp (-y)) *
                      (C * Real.exp (-s)) ^ j) :=
                    mul_le_mul hA (mul_le_mul hK hI (abs_nonneg _) (by positivity))
                      (by positivity) (by positivity)
                _ = (C * Real.exp (-s)) ^ (n + 1) * Real.exp (-x) *
                    (Real.exp (-y) * Real.exp (-y)) := by
                    rw [show (C * Real.exp (-s) * Real.exp (-x) * Real.exp (-y)) *
                      ((C * Real.exp (-s)) ^ (n - 1 - j + 1) * Real.exp (-y) *
                        (C * Real.exp (-s)) ^ j) =
                      ((C * Real.exp (-s)) * ((C * Real.exp (-s)) ^ (n - 1 - j + 1) *
                        (C * Real.exp (-s)) ^ j)) * Real.exp (-x) *
                      (Real.exp (-y) * Real.exp (-y)) by ring, ← pow_add, ← pow_succ',
                      show n - 1 - j + 1 + j + 1 = n + 1 by omega]
                _ = _ := by rw [ex])
        · simp only [hp, ↓reduceIte, mul_zero]; exact integrable_zero _ _ _
      have hi2 : IntegrableOn (fun y ↦ Real.airyAi (x + y + s) * g' s y) (Ioi 0) := by
        have hf : (fun y ↦ Real.airyAi (x + y + s) * g' s y) = fun y ↦
            -∑ j ∈ Finset.range n, Real.airyAi (x + y + s) * (if (n - j) % 2 = 1 then
              kernelPow μ (airyHankelShift s) (n - 1 - j) y 0 * airyHankelIterOne s j 0 else 0) :=
          funext fun y ↦ by dsimp only [g']; rw [mul_neg, Finset.mul_sum]
        rw [hf]; exact (integrable_finsetSum _ hi_term).neg
      rw [integral_add hint1 hi2, hibp]
      have hg_eval : ∫ y in Ioi (0 : ℝ), Real.airyAi (x + y + s) * g' s y =
          -∑ j ∈ Finset.range n, if (n - j) % 2 = 1 then
            kernelPow μ (airyHankelShift s) (n - j) x 0 * airyHankelIterOne s j 0 else 0 := by
        have hf : (fun y ↦ Real.airyAi (x + y + s) * g' s y) = fun y ↦
            -∑ j ∈ Finset.range n, Real.airyAi (x + y + s) * (if (n - j) % 2 = 1 then
              kernelPow μ (airyHankelShift s) (n - 1 - j) y 0 * airyHankelIterOne s j 0 else 0) :=
          funext fun y ↦ by dsimp only [g']; rw [mul_neg, Finset.mul_sum]
        rw [hf, integral_neg, integral_finsetSum _ hi_term]; congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn : j < n := Finset.mem_range.mp hj
        by_cases hp : (n - j) % 2 = 1
        · simp only [hp, ↓reduceIte]
          have hrw : (fun y ↦ Real.airyAi (x + y + s) *
              (kernelPow μ (airyHankelShift s) (n - 1 - j) y 0 * airyHankelIterOne s j 0)) =
              fun y ↦ airyHankelIterOne s j 0 *
                (airyHankelShift s x y * kernelPow μ (airyHankelShift s) (n - 1 - j) y 0) :=
            funext fun y ↦ by rw [airyHankelShift_def]; ring
          rw [hrw, integral_const_mul, ← kernelMul_def, kernelMul_airyHankel_kernelPow,
            show n - 1 - j + 1 = n - j by omega, mul_comm]
        · simp only [hp, ↓reduceIte, mul_zero, integral_zero]
      rw [hg_eval, Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self]
      have hlast : (n + 1 - n) % 2 = 1 := by omega
      simp only [hlast, ↓reduceIte, pow_zero, one_mul]
      rw [show -(∑ j ∈ Finset.range n, (-1 : ℝ) ^ (n - j) *
            kernelPow μ (airyHankelShift s) (n - j) x 0 * airyHankelIterOne s j 0 +
            kernelPow μ (airyHankelShift s) 0 x 0 * airyHankelIterOne s n 0) +
          -∑ j ∈ Finset.range n, (if (n - j) % 2 = 1 then
            kernelPow μ (airyHankelShift s) (n - j) x 0 * airyHankelIterOne s j 0 else 0) =
          -(∑ j ∈ Finset.range n, ((-1 : ℝ) ^ (n - j) *
              kernelPow μ (airyHankelShift s) (n - j) x 0 * airyHankelIterOne s j 0 +
            if (n - j) % 2 = 1 then
              kernelPow μ (airyHankelShift s) (n - j) x 0 * airyHankelIterOne s j 0 else 0) +
            kernelPow μ (airyHankelShift s) 0 x 0 * airyHankelIterOne s n 0) by
        rw [Finset.sum_add_distrib]; ring]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j < n := Finset.mem_range.mp hj
      by_cases hp : (n - j) % 2 = 1
      · have hp2 : (n + 1 - j) % 2 ≠ 1 := by omega
        have hpow : (-1 : ℝ) ^ (n - j) = -1 := by
          obtain ⟨k, hk⟩ : ∃ k, n - j = 2 * k + 1 := ⟨(n - j) / 2, by omega⟩
          rw [hk, pow_succ, pow_mul]; norm_num
        simp only [hp, hp2, ↓reduceIte, hpow]; ring
      · have hp2 : (n + 1 - j) % 2 = 1 := by omega
        have hpow : (-1 : ℝ) ^ (n - j) = 1 := by
          obtain ⟨k, hk⟩ : ∃ k, n - j = 2 * k := ⟨(n - j) / 2, by omega⟩
          rw [hk, pow_mul]; norm_num
        simp only [hp, hp2, ↓reduceIte, hpow]; ring
    exact ⟨hd_x, by simpa only [Nat.add_sub_cancel] using hsplit_s ▸ hd_s_raw⟩

private lemma abs_kernelTracePow_airyHankel_le {C : ℝ} (hC : 0 < C)
    (hAi : ∀ t, |Real.airyAi t| ≤ C * Real.exp (-t)) (s : ℝ) (m : ℕ) :
    |twKerTrPow₁ (volume.restrict (Ioi (0 : ℝ))) (airyHankelShift s) m| ≤
      (C * Real.exp (-s)) ^ (m + 1) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  rw [twKerTrPow_def₁]
  have hcont := (kernelPow_airyHankel_bound (s := s) hC hAi m).1.comp
    (continuous_id.prodMk continuous_id)
  have hpt : ∀ x : ℝ, |kernelPow μ (airyHankelShift s) m x x| ≤
      (C * Real.exp (-s)) ^ (m + 1) * Real.exp (-2 * x) := fun x ↦ by
    have h := (kernelPow_airyHankel_bound (s := s) hC hAi m).2 x x
    have ex : Real.exp (-x) * Real.exp (-x) = Real.exp (-2 * x) := by
      rw [← Real.exp_add]; congr 1; ring
    calc _ ≤ (C * Real.exp (-s)) ^ (m + 1) * (Real.exp (-x) * Real.exp (-x)) := by linarith
      _ = _ := by rw [ex]
  have h1 : |∫ x in Ioi (0 : ℝ), kernelPow μ (airyHankelShift s) m x x| ≤
      ∫ x in Ioi (0 : ℝ), |kernelPow μ (airyHankelShift s) m x x| := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (μ := μ) (fun x ↦ kernelPow μ (airyHankelShift s) m x x)
  have hint : IntegrableOn (fun x ↦ kernelPow μ (airyHankelShift s) m x x) (Ioi 0) :=
    ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul
      ((C * Real.exp (-s)) ^ (m + 1))).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hpt x)
  have h2 : ∫ x in Ioi (0 : ℝ), |kernelPow μ (airyHankelShift s) m x x| ≤
      ∫ x in Ioi (0 : ℝ), (C * Real.exp (-s)) ^ (m + 1) * Real.exp (-2 * x) :=
    setIntegral_mono_on hint.abs
      ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul _)
      measurableSet_Ioi fun x _ ↦ hpt x
  rw [integral_const_mul, integral_exp_mul_Ioi (a := -2) (by norm_num) 0] at h2
  simp only [mul_zero, Real.exp_zero] at h2
  have hnn : 0 ≤ (C * Real.exp (-s)) ^ (m + 1) := by positivity
  linarith

private lemma exp_small_of_gt_log_four {C : ℝ} (hC : 0 < C) {s : ℝ} (hs : Real.log (4 * C) < s) :
    C * Real.exp (-s) < 1 / 4 := by
  have h4 : 4 * C < Real.exp s := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 4 * C)]; exact Real.exp_lt_exp.mpr hs
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos s)]; linarith

private lemma hasDerivAt_airyOddTraceSum {C : ℝ} (hC : 0 < C)
    (hAi : ∀ t, |Real.airyAi t| ≤ C * Real.exp (-t)) {s : ℝ} (hs : Real.log (4 * C) < s) :
    HasDerivAt
      (fun u ↦ -2 * ∑' k : ℕ,
        twKerTrPow₁ (volume.restrict (Ioi (0 : ℝ))) (airyHankelShift u) (2 * k) /
          ((2 * k + 1 : ℕ) : ℝ))
      (∑' k : ℕ,
        kernelPow (volume.restrict (Ioi (0 : ℝ))) (airyHankelShift s) (2 * k) 0 0) s := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hgeom_odd : Summable fun k : ℕ ↦ (1 / 4 : ℝ) ^ (2 * k + 1) :=
    (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).comp_injective
      (show Function.Injective (fun k : ℕ ↦ 2 * k + 1) from fun _ _ h ↦ by dsimp at h; omega)
  have hderiv_k : ∀ (k : ℕ) (y : ℝ), y ∈ Ioi (Real.log (4 * C)) →
      HasDerivAt
        (fun u ↦ twKerTrPow₁ μ (airyHankelShift u) (2 * k) / ((2 * k + 1 : ℕ) : ℝ))
        (-(1 / 2 : ℝ) * kernelPow μ (airyHankelShift y) (2 * k) 0 0) y := fun k y _ ↦ by
    have h := (tw_hda_kerTrPow_aiHankel₁ (2 * k) y).div_const ((2 * k + 1 : ℕ) : ℝ)
    refine h.congr_deriv ?_
    have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp only [μ]; field_simp [hne]
  have hbd_k : ∀ (k : ℕ) (y : ℝ), y ∈ Ioi (Real.log (4 * C)) →
      ‖-(1 / 2 : ℝ) * kernelPow μ (airyHankelShift y) (2 * k) 0 0‖ ≤
        (1 / 4 : ℝ) ^ (2 * k + 1) := fun k y hy ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h1 := (kernelPow_airyHankel_bound (s := y) hC hAi (2 * k)).2 0 0
    simp only [neg_zero, Real.exp_zero, mul_one] at h1
    have h2 : (C * Real.exp (-y)) ^ (2 * k + 1) ≤ (1 / 4 : ℝ) ^ (2 * k + 1) :=
      pow_le_pow_left₀ (by positivity) (exp_small_of_gt_log_four hC hy).le _
    linarith [show 0 ≤ (1 / 4 : ℝ) ^ (2 * k + 1) by positivity]
  have hsm_s : Summable fun k : ℕ ↦
      twKerTrPow₁ μ (airyHankelShift s) (2 * k) / ((2 * k + 1 : ℕ) : ℝ) :=
    hgeom_odd.of_norm_bounded fun k ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 * k + 1 : ℕ))]
      have h1 := abs_kernelTracePow_airyHankel_le hC hAi s (2 * k)
      have h2 : (C * Real.exp (-s)) ^ (2 * k + 1) ≤ (1 / 4 : ℝ) ^ (2 * k + 1) :=
        pow_le_pow_left₀ (by positivity) (exp_small_of_gt_log_four hC hs).le _
      have hge : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
      exact (div_le_self (abs_nonneg _) hge).trans (h1.trans h2)
  have hS_tsum : HasDerivAt (fun u ↦ ∑' k : ℕ,
      twKerTrPow₁ μ (airyHankelShift u) (2 * k) / ((2 * k + 1 : ℕ) : ℝ))
      (∑' k : ℕ, -(1 / 2 : ℝ) * kernelPow μ (airyHankelShift s) (2 * k) 0 0) s :=
    hasDerivAt_tsum_of_isPreconnected hgeom_odd isOpen_Ioi isPreconnected_Ioi
      hderiv_k hbd_k hs hsm_s hs
  refine (hS_tsum.const_mul (-2 : ℝ)).congr_deriv ?_
  rw [tsum_mul_left]; ring

private lemma hasDerivAt_airyPhiZero_ode {C : ℝ} (hC : 0 < C)
    (hAi : ∀ t, |Real.airyAi t| ≤ C * Real.exp (-t)) {s : ℝ} (hs : Real.log (4 * C) < s) :
    HasDerivAt airyPhiZero
      ((∑' k : ℕ, kernelPow (volume.restrict (Ioi (0 : ℝ))) (airyHankelShift s) (2 * k) 0 0) *
        airyPhiZero s) s := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hgeom_odd : Summable fun k : ℕ ↦ (1 / 4 : ℝ) ^ (2 * k + 1) :=
    (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).comp_injective
      (show Function.Injective (fun k : ℕ ↦ 2 * k + 1) from fun _ _ h ↦ by dsimp at h; omega)
  have hphi_tsum : HasDerivAt airyPhiZero (∑' n : ℕ, (-1 : ℝ) ^ n *
      (-∑ j ∈ Finset.range n, if (n - j) % 2 = 1 then
        kernelPow μ (airyHankelShift s) (n - 1 - j) 0 0 *
          airyHankelIterOne s j 0 else 0)) s := by
    have hfun : airyPhiZero = fun u ↦ ∑' n : ℕ, (-1 : ℝ) ^ n * airyHankelIterOne u n 0 :=
      funext airyPhiZero_def
    rw [hfun]
    have hu : Summable fun n : ℕ ↦ (n : ℝ) * (1 / 4 : ℝ) ^ n := by
      have h1 := summable_pow_mul_geometric_of_norm_lt_one (k := 1) (r := (1 / 4 : ℝ))
        (by norm_num)
      simpa only [pow_one] using h1
    refine hasDerivAt_tsum_of_isPreconnected (u := fun n : ℕ ↦ (n : ℝ) * (1 / 4 : ℝ) ^ n)
      (t := Ioi (Real.log (4 * C))) hu isOpen_Ioi isPreconnected_Ioi
      (fun n y _ ↦ ((hasDerivAt_airyHankelIterOne n y 0).2).const_mul ((-1 : ℝ) ^ n))
      (fun n y hy ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_neg]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have htm : ∀ j ∈ Finset.range n, |if (n - j) % 2 = 1 then
            kernelPow μ (airyHankelShift y) (n - 1 - j) 0 0 * airyHankelIterOne y j 0 else 0| ≤
            (1 / 4 : ℝ) ^ n := fun j hj ↦ by
          have hjn : j < n := Finset.mem_range.mp hj
          split_ifs
          · rw [abs_mul]
            have hK := (kernelPow_airyHankel_bound (s := y) hC hAi (n - 1 - j)).2 0 0
            simp only [neg_zero, Real.exp_zero, mul_one] at hK
            have hI := (airyHankelIterOne_bound (s := y) hC hAi j).2.1 0 le_rfl
            calc _ ≤ (C * Real.exp (-y)) ^ (n - 1 - j + 1) * (C * Real.exp (-y)) ^ j :=
                  mul_le_mul hK hI (abs_nonneg _) (by positivity)
              _ = (C * Real.exp (-y)) ^ n := by
                  rw [← pow_add, show n - 1 - j + 1 + j = n by omega]
              _ ≤ (1 / 4 : ℝ) ^ n :=
                  pow_le_pow_left₀ (by positivity) (exp_small_of_gt_log_four hC hy).le _
          · rw [abs_zero]; positivity
        calc ∑ j ∈ Finset.range n, _ ≤ ∑ _j ∈ Finset.range n, _ := Finset.sum_le_sum htm
          _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      hs
      ((summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
        ).of_norm_bounded fun n ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact ((airyHankelIterOne_bound (s := s) hC hAi n).2.1 0 le_rfl).trans
            (pow_le_pow_left₀ (by positivity) (exp_small_of_gt_log_four hC hs).le _))
      hs
  refine hphi_tsum.congr_deriv ?_
  let a : ℕ → ℝ := fun k ↦ kernelPow μ (airyHankelShift s) (2 * k) 0 0
  let b : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * airyHankelIterOne s j 0
  have ha_sm : Summable fun k : ℕ ↦ ‖a k‖ :=
    hgeom_odd.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
      rw [Real.norm_eq_abs]
      have h1 := (kernelPow_airyHankel_bound (s := s) hC hAi (2 * k)).2 0 0
      simp only [neg_zero, Real.exp_zero, mul_one] at h1
      exact h1.trans (pow_le_pow_left₀ (by positivity) (exp_small_of_gt_log_four hC hs).le _)
  have hb_sm : Summable fun j : ℕ ↦ ‖b j‖ :=
    (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
      ).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact ((airyHankelIterOne_bound (s := s) hC hAi j).2.1 0 le_rfl).trans
          (pow_le_pow_left₀ (by positivity) (exp_small_of_gt_log_four hC hs).le _)
  have hprod_sm : Summable fun p : ℕ × ℕ ↦ a p.1 * b p.2 := by
    refine Summable.of_norm ?_
    simpa only [norm_mul] using ha_sm.mul_of_nonneg hb_sm (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_nonneg _)
  have hprod : (∑' k : ℕ, a k) * airyPhiZero s = ∑' p : ℕ × ℕ, a p.1 * b p.2 := by
    rw [airyPhiZero_def]; exact tsum_mul_tsum_of_summable_norm ha_sm hb_sm
  rw [hprod]
  let g : ℕ × ℕ → ℕ := fun p ↦ 2 * p.1 + 1 + p.2
  have hsig : Summable fun c : (y : ℕ) × { x // g x = y } ↦ a c.2.val.1 * b c.2.val.2 :=
    hprod_sm.comp_injective (Equiv.sigmaFiberEquiv g).injective
  rw [← Equiv.tsum_eq (Equiv.sigmaFiberEquiv g) (fun p ↦ a p.1 * b p.2)]
  change _ = ∑' c : (y : ℕ) × { x // g x = y }, a c.2.val.1 * b c.2.val.2
  rw [hsig.tsum_sigma' (fun _ ↦ hsig.comp_injective sigma_mk_injective)]
  congr 1; funext n
  have hfib : (∑' p : {q : ℕ × ℕ // g q = n}, a p.val.1 * b p.val.2) =
      ∑ j ∈ Finset.range n, if (n - j) % 2 = 1 then a ((n - 1 - j) / 2) * b j else 0 := by
    let S_n : Finset (ℕ × ℕ) :=
      ((Finset.range n).filter fun j ↦ (n - j) % 2 = 1).image fun j ↦ ((n - 1 - j) / 2, j)
    have hmem : ∀ q : ℕ × ℕ, g q = n ↔ q ∈ S_n := fun ⟨k, j⟩ ↦ by
      simp only [S_n, g, Finset.mem_image, Finset.mem_filter, Finset.mem_range, Prod.mk.injEq]
      constructor
      · intro h; exact ⟨j, ⟨by omega, by omega⟩, by omega, rfl⟩
      · rintro ⟨j', ⟨hj', hodd⟩, hk, rfl⟩; omega
    have htsum_eq : (∑' p : {q : ℕ × ℕ // g q = n}, a p.val.1 * b p.val.2) =
        ∑ q ∈ S_n, a q.1 * b q.2 := by
      have heq : (∑' p : {q : ℕ × ℕ // g q = n}, a p.val.1 * b p.val.2) =
          ∑' p : {q : ℕ × ℕ // q ∈ S_n}, a p.val.1 * b p.val.2 :=
        Equiv.tsum_eq (Equiv.subtypeEquivRight hmem) (fun p ↦ a p.val.1 * b p.val.2)
      rw [heq, tsum_fintype, ← Finset.sum_coe_sort S_n]
    rw [htsum_eq, Finset.sum_image (fun j₁ _ j₂ _ h ↦ (Prod.mk.inj h).2), Finset.sum_filter]
  rw [hfib, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j < n := Finset.mem_range.mp hj
  by_cases hp : (n - j) % 2 = 1
  · simp only [hp, ↓reduceIte]
    have heven : 2 * ((n - 1 - j) / 2) = n - 1 - j := by omega
    have hpow : -((-1 : ℝ) ^ n) = (-1 : ℝ) ^ j := by
      obtain ⟨k, hk⟩ : ∃ k, n = j + (2 * k + 1) := ⟨(n - 1 - j) / 2, by omega⟩
      rw [hk, pow_add, pow_succ, pow_mul]; norm_num
    dsimp only [a, b]; rw [heven]
    calc -((-1 : ℝ) ^ n * (kernelPow μ (airyHankelShift s) (n - 1 - j) 0 0 *
            airyHankelIterOne s j 0))
        = (-((-1 : ℝ) ^ n)) * (kernelPow μ (airyHankelShift s) (n - 1 - j) 0 0 *
            airyHankelIterOne s j 0) := by ring
      _ = (-1 : ℝ) ^ j * (kernelPow μ (airyHankelShift s) (n - 1 - j) 0 0 *
            airyHankelIterOne s j 0) := by rw [hpow]
      _ = _ := by ring
  · simp only [hp, ↓reduceIte, mul_zero, neg_zero]

private lemma airyPhiZero_eq_exp_oddTraceSum {C : ℝ} (hC : 0 < C)
    (hAi : ∀ t, |Real.airyAi t| ≤ C * Real.exp (-t)) {s : ℝ} (hs : Real.log (4 * C) < s) :
    airyPhiZero s =
      Real.exp (-2 * ∑' k : ℕ,
        twKerTrPow₁ (volume.restrict (Ioi (0 : ℝ))) (airyHankelShift s) (2 * k) /
          ((2 * k + 1 : ℕ) : ℝ)) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let s₁ : ℝ := Real.log (4 * C)
  let S : ℝ → ℝ := fun u ↦ -2 * ∑' k : ℕ,
    twKerTrPow₁ μ (airyHankelShift u) (2 * k) / ((2 * k + 1 : ℕ) : ℝ)
  let G : ℝ → ℝ := fun u ↦ airyPhiZero u * Real.exp (-S u)
  have hd_G : ∀ u ∈ Ioi s₁, HasDerivAt G 0 u := fun u hu ↦ by
    have h := (hasDerivAt_airyPhiZero_ode hC hAi hu).mul
      ((hasDerivAt_airyOddTraceSum hC hAi hu).neg.exp)
    exact h.congr_deriv (by ring)
  have hG_eq : ∀ u ∈ Ioi s₁, ∀ t ∈ Ioi s₁, G u = G t := fun u hu t ht ↦
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx ↦ (hd_G x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hd_G x hx).deriv) hu ht
  have hphi_lim : Tendsto airyPhiZero atTop (𝓝 1) := by
    have h1 : ∀ u > s₁, |airyPhiZero u - 1| ≤ 2 * (C * Real.exp (-u)) := fun u hu ↦ by
      have hsm : Summable fun n : ℕ ↦ (-1 : ℝ) ^ n * airyHankelIterOne u n 0 :=
        (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
          ).of_norm_bounded fun n ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            exact ((airyHankelIterOne_bound (s := u) hC hAi n).2.1 0 le_rfl).trans
              (pow_le_pow_left₀ (by positivity) (exp_small_of_gt_log_four hC hu).le _)
      rw [airyPhiZero_def, hsm.tsum_eq_zero_add, pow_zero, one_mul, airyHankelIterOne_zero,
        add_sub_cancel_left]
      have hsm' : Summable fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) * airyHankelIterOne u (n + 1) 0 :=
        (summable_nat_add_iff 1).mpr hsm
      have hgeom : Summable fun n : ℕ ↦ (C * Real.exp (-u)) * (1 / 4 : ℝ) ^ n :=
        (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left _
      have hle : ∑' n : ℕ, ‖(-1 : ℝ) ^ (n + 1) * airyHankelIterOne u (n + 1) 0‖ ≤
          ∑' n : ℕ, (C * Real.exp (-u)) * (1 / 4 : ℝ) ^ n :=
        hsm'.norm.tsum_le_tsum (fun n ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          refine ((airyHankelIterOne_bound (s := u) hC hAi (n + 1)).2.1 0 le_rfl).trans ?_
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (exp_small_of_gt_log_four hC hu).le _)
            (by positivity)) hgeom
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
      have hnorm := (norm_tsum_le_tsum_norm hsm'.norm).trans hle
      rw [Real.norm_eq_abs] at hnorm
      have hnn : 0 ≤ C * Real.exp (-u) := by positivity
      linarith
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero_norm'
      (a := fun u ↦ 2 * (C * Real.exp (-u))) ?_
      (by simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C).const_mul 2))
    filter_upwards [eventually_gt_atTop s₁] with u hu
    simpa [Real.norm_eq_abs] using h1 u hu
  have hS_lim : Tendsto S atTop (𝓝 0) := by
    have h1 : ∀ u > s₁, |S u| ≤ 4 * (C * Real.exp (-u)) := fun u hu ↦ by
      dsimp only [S]; rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hgeom : Summable fun k : ℕ ↦ (C * Real.exp (-u)) * (1 / 4 : ℝ) ^ k :=
        (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left _
      have hbd_k : ∀ k : ℕ,
          ‖twKerTrPow₁ μ (airyHankelShift u) (2 * k) / ((2 * k + 1 : ℕ) : ℝ)‖ ≤
            (C * Real.exp (-u)) * (1 / 4 : ℝ) ^ k := fun k ↦ by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 * k + 1 : ℕ))]
        have hge : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
        refine (div_le_self (abs_nonneg _) hge).trans
          ((abs_kernelTracePow_airyHankel_le hC hAi u (2 * k)).trans ?_)
        rw [pow_succ', pow_mul]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity)
        nlinarith [exp_small_of_gt_log_four hC hu, show 0 ≤ C * Real.exp (-u) by positivity]
      have hsm : Summable fun k : ℕ ↦
          twKerTrPow₁ μ (airyHankelShift u) (2 * k) / ((2 * k + 1 : ℕ) : ℝ) :=
        hgeom.of_norm_bounded hbd_k
      have hle := (norm_tsum_le_tsum_norm hsm.norm).trans (hsm.norm.tsum_le_tsum hbd_k hgeom)
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
        Real.norm_eq_abs] at hle
      have hnn : 0 ≤ C * Real.exp (-u) := by positivity
      linarith
    refine squeeze_zero_norm' (a := fun u ↦ 4 * (C * Real.exp (-u))) ?_
      (by simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C).const_mul 4)
    filter_upwards [eventually_gt_atTop s₁] with u hu
    simpa [Real.norm_eq_abs] using h1 u hu
  have hG_lim : Tendsto G atTop (𝓝 1) := by
    simpa [G] using hphi_lim.mul (Real.continuous_exp.continuousAt.tendsto.comp hS_lim.neg)
  have hG_ev : G =ᶠ[atTop] fun _ ↦ G s := by
    filter_upwards [eventually_gt_atTop s₁] with t ht; exact hG_eq t ht s hs
  have hconst : G s = 1 := tendsto_nhds_unique (tendsto_const_nhds.congr' hG_ev.symm) hG_lim
  calc airyPhiZero s = G s * Real.exp (S s) := by
        dsimp only [G]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = Real.exp (S s) := by rw [hconst, one_mul]

/-- ODE identification of `airyPhiZero s`: for sufficiently large `s`,
`airyPhiZero s * det(I + B_s) = airyHankelCdf s`. -/
theorem airyPhiZero_mul_det_neg_eq_airyHankelCdf :
    ∃ s₀ : ℝ, ∀ s ≥ s₀,
      airyPhiZero s *
        measureFredholmDet (volume.restrict (Ioi (0 : ℝ))) (fun x y ↦ -airyHankelShift s x y) =
      airyHankelCdf s := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  obtain ⟨C, hC, hAi, _⟩ := airy_decay_const
  let s₁ : ℝ := Real.log (4 * C)
  refine ⟨s₁ + 1, fun s hs ↦ ?_⟩
  have hs_gt : s₁ < s := by linarith
  have hr_s : C * Real.exp (-s) < 1 / 4 := exp_small_of_gt_log_four hC hs_gt
  have hphi_eq := airyPhiZero_eq_exp_oddTraceSum hC hAi hs_gt
  let w : ℝ → ℝ := fun x ↦ Real.sqrt (C * Real.exp (-s)) * Real.exp (-x)
  have hw_nn : ∀ x, 0 ≤ w x := fun x ↦ by positivity
  have hsq : Real.sqrt (C * Real.exp (-s)) * Real.sqrt (C * Real.exp (-s)) =
      C * Real.exp (-s) := Real.mul_self_sqrt (by positivity)
  have hw_mul : (fun x ↦ w x * w x) = fun x ↦ (C * Real.exp (-s)) * Real.exp (-2 * x) :=
    funext fun x ↦ by
      dsimp only [w]
      have ex : Real.exp (-x) * Real.exp (-x) = Real.exp (-2 * x) := by
        rw [← Real.exp_add]; congr 1; ring
      calc _ = (Real.sqrt (C * Real.exp (-s)) * Real.sqrt (C * Real.exp (-s))) *
            (Real.exp (-x) * Real.exp (-x)) := by ring
        _ = _ := by rw [hsq, ex]
  have hw_int : Integrable (fun x ↦ w x * w x) μ :=
    hw_mul ▸ (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul _
  have hw_small : ∫ x, w x * w x ∂μ < 1 := by
    rw [hw_mul, integral_const_mul, integral_exp_mul_Ioi (a := -2) (by norm_num) 0]
    simp only [mul_zero, Real.exp_zero]; linarith
  have hB_bd : ∀ x y : ℝ, |airyHankelShift s x y| ≤ w x * w y := fun x y ↦ by
    rw [airyHankelShift_def]; dsimp only [w]
    exact (hAi _).trans_eq (by
      rw [show Real.sqrt (C * Real.exp (-s)) * Real.exp (-x) *
        (Real.sqrt (C * Real.exp (-s)) * Real.exp (-y)) =
        (Real.sqrt (C * Real.exp (-s)) * Real.sqrt (C * Real.exp (-s))) *
        (Real.exp (-x) * Real.exp (-y)) by ring, hsq, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2; ring)
  have hB_meas : Measurable (Function.uncurry (airyHankelShift s)) := by
    have hfun : Function.uncurry (airyHankelShift s) =
        fun p : ℝ × ℝ ↦ Real.airyAi (p.1 + p.2 + s) :=
      funext fun ⟨_, _⟩ ↦ airyHankelShift_def _ _ _
    rw [hfun]
    exact (Real.continuous_airyAi.comp
      ((continuous_fst.add continuous_snd).add continuous_const)).measurable
  have hdet_pos :=
    measureFredholmDet_eq_exp_neg_tsum_trace hB_meas hw_nn hw_nn hB_bd hw_int hw_small
  have hdet_neg := measureFredholmDet_eq_exp_neg_tsum_trace
    (K := fun x y ↦ -airyHankelShift s x y)
    hB_meas.neg hw_nn hw_nn (fun x y ↦ by rw [abs_neg]; exact hB_bd x y) hw_int hw_small
  have hcdf : measureFredholmDet μ (airyHankelShift s) = airyHankelCdf s := by
    rw [airyHankelCdf_eq_measureFredholmDet]
    exact measureFredholmDet_congr_ae_Ioi fun x _ y _ ↦ airyHankelShift_def s x y
  have htr_neg : ∀ m : ℕ, twKerTrPow₁ μ (fun x y ↦ -airyHankelShift s x y) m =
      (-1 : ℝ) ^ (m + 1) * twKerTrPow₁ μ (airyHankelShift s) m := fun m ↦ by
    have hpow : ∀ (k : ℕ) (x y : ℝ), kernelPow μ (fun a b ↦ -airyHankelShift s a b) k x y =
        (-1 : ℝ) ^ (k + 1) * kernelPow μ (airyHankelShift s) k x y := fun k ↦ by
      induction k with
      | zero => intro x y; simp [kernelPow_zero]
      | succ k ihk =>
        intro x y; rw [kernelPow_succ, kernelPow_succ, kernelMul_def, kernelMul_def]
        have hf : (fun z ↦ kernelPow μ (fun a b ↦ -airyHankelShift s a b) k x z *
            (-airyHankelShift s z y)) =
            fun z ↦ (-1 : ℝ) ^ (k + 2) * (kernelPow μ (airyHankelShift s) k x z *
              airyHankelShift s z y) := funext fun z ↦ by
          rw [ihk x z, pow_succ]; ring
        rw [hf, integral_const_mul]
    rw [twKerTrPow_def₁, twKerTrPow_def₁]
    simp_rw [hpow m]; rw [integral_const_mul]
  rw [hphi_eq, hdet_neg, ← hcdf, hdet_pos, ← Real.exp_add]; congr 1
  simp_rw [htr_neg]
  have hsm_all : Summable fun m : ℕ ↦
      twKerTrPow₁ μ (airyHankelShift s) m / ((m + 1 : ℕ) : ℝ) :=
    (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
      ).of_norm_bounded fun m ↦ by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (m + 1 : ℕ))]
        have hge : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
        have h1 := (abs_kernelTracePow_airyHankel_le hC hAi s m).trans
          (pow_le_pow_left₀ (by positivity) hr_s.le _)
        have h2 : (1 / 4 : ℝ) ^ (m + 1) ≤ (1 / 4 : ℝ) ^ m := by
          rw [pow_succ]; linarith [show 0 ≤ (1 / 4 : ℝ) ^ m by positivity]
        exact (div_le_self (abs_nonneg _) hge).trans (h1.trans h2)
  have hsm_ev : Summable fun k : ℕ ↦
      twKerTrPow₁ μ (airyHankelShift s) (2 * k) / ((2 * k + 1 : ℕ) : ℝ) :=
    hsm_all.comp_injective fun _ _ h ↦ by omega
  have hsm_od : Summable fun k : ℕ ↦
      twKerTrPow₁ μ (airyHankelShift s) (2 * k + 1) / ((2 * k + 2 : ℕ) : ℝ) :=
    hsm_all.comp_injective fun _ _ h ↦ by omega
  have hsplit1 : ∑' m : ℕ, twKerTrPow₁ μ (airyHankelShift s) m / ((m + 1 : ℕ) : ℝ) =
      (∑' k : ℕ, twKerTrPow₁ μ (airyHankelShift s) (2 * k) / ((2 * k + 1 : ℕ) : ℝ)) +
      ∑' k : ℕ, twKerTrPow₁ μ (airyHankelShift s) (2 * k + 1) / ((2 * k + 2 : ℕ) : ℝ) :=
    (tsum_even_add_odd hsm_ev hsm_od).symm
  have hsplit2 : ∑' m : ℕ,
      ((-1 : ℝ) ^ (m + 1) * twKerTrPow₁ μ (airyHankelShift s) m) / ((m + 1 : ℕ) : ℝ) =
      -(∑' k : ℕ, twKerTrPow₁ μ (airyHankelShift s) (2 * k) / ((2 * k + 1 : ℕ) : ℝ)) +
      ∑' k : ℕ, twKerTrPow₁ μ (airyHankelShift s) (2 * k + 1) / ((2 * k + 2 : ℕ) : ℝ) := by
    have hf_ev : (fun k : ℕ ↦
        ((-1 : ℝ) ^ (2 * k + 1) * twKerTrPow₁ μ (airyHankelShift s) (2 * k)) /
          ((2 * k + 1 : ℕ) : ℝ)) = fun k ↦
        -(twKerTrPow₁ μ (airyHankelShift s) (2 * k) / ((2 * k + 1 : ℕ) : ℝ)) :=
      funext fun k ↦ by rw [pow_succ, pow_mul]; norm_num; ring
    have hf_od : (fun k : ℕ ↦
        ((-1 : ℝ) ^ (2 * k + 1 + 1) * twKerTrPow₁ μ (airyHankelShift s) (2 * k + 1)) /
          ((2 * k + 1 + 1 : ℕ) : ℝ)) = fun k ↦
        twKerTrPow₁ μ (airyHankelShift s) (2 * k + 1) / ((2 * k + 2 : ℕ) : ℝ) :=
      funext fun k ↦ by
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]; norm_num
    rw [← tsum_even_add_odd (hf_ev ▸ hsm_ev.neg) (hf_od ▸ hsm_od)]
    rw [hf_ev, tsum_neg, hf_od]
  rw [hsplit1, hsplit2]; ring

/-- For sufficiently large `s`, `goeAiryFredholmDet s = (airyHankelCdf s) ^ 2`. -/
theorem goeAiryFredholmDet_eq_airyHankelCdf_sq_of_large :
    ∃ s₀ : ℝ, ∀ s ≥ s₀, goeAiryFredholmDet s = (airyHankelCdf s) ^ 2 := by
  obtain ⟨s₁, h₁⟩ := goeAiryFredholmDet_eq_det_mul_airyPhiZero
  obtain ⟨s₂, h₂⟩ := airyPhiZero_mul_det_neg_eq_airyHankelCdf
  refine ⟨max s₁ s₂, fun s hs ↦ ?_⟩
  rw [h₁ s ((le_max_left _ _).trans hs), mul_assoc,
    mul_comm (measureFredholmDet (volume.restrict (Ioi (0 : ℝ)))
      (fun x y ↦ -airyHankelShift s x y)),
    h₂ s ((le_max_right _ _).trans hs), sq]

end ProbabilityTheory

end
