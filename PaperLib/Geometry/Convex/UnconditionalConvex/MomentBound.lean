module

public import PaperLib.Geometry.Convex.UnconditionalConvex.Basic

import PaperLib.Geometry.IsotropicConvex.LogConcaveMarginals

/-!
# Log-Concave Fourth-Moment Comparison on the Half-Line and Symmetric Marginals

Elementary, self-contained proof (under standard Lean axioms) of the sharp fourth-moment
inequality $\mathbb{E}[X^4] \le 6 (\mathbb{E}[X^2])^2$ for symmetric one-dimensional log-concave
probability measures and symmetric coordinate marginals of log-concave probability measures on
$\mathbb{R}^n$, via single-crossing exponential comparison on $(0, \infty)$.

## Main declarations

- **Half-line comparison and equality characterization**:
  `PaperLib.MeasureTheory.logConcave_setIntegral_Ioi_pow_four_le`,
  `PaperLib.MeasureTheory.logConcave_setIntegral_Ioi_pow_four_eq_iff`.
- **Symmetric 1D, coordinate-marginal & unconditional-body fourth-moment bounds**:
  `PaperLib.MeasureTheory.IsLogConcaveMeasure.integrable_abs_pow_real`,
  `PaperLib.MeasureTheory.IsLogConcaveMeasure.integral_pow_four_le_six_mul_sq`,
  `PaperLib.MeasureTheory.integral_pow_four_le_six_mul_sq_of_dirac_or_isLogConcaveMeasure`,
  `PaperLib.MeasureTheory.IsLogConcaveMeasure.integral_coord_pow_four_le_six_mul_sq`,
  `PaperLib.Convex.IsUnconditional.integral_uniformBodyMeasure_coord_pow_four_le_six_mul`.
- **Sharpness & counterexample witnesses**:
  `PaperLib.MeasureTheory.isLogConcaveMeasure_laplace`,
  `PaperLib.MeasureTheory.map_neg_laplace`,
  `PaperLib.MeasureTheory.integral_pow_four_eq_six_mul_sq_laplace`,
  `PaperLib.MeasureTheory.bimodalStepDensity`,
  `PaperLib.MeasureTheory.bimodalStepMeasure`,
  `PaperLib.MeasureTheory.bimodalStepMeasure_moments_and_fourth_moment_gt`,
  `PaperLib.MeasureTheory.exists_symmetric_probabilityDensity_pow_four_gt_six_mul_sq`.

## References

* Jakub Onufry Wojtaszczyk, *The square negative correlation property for generalized Orlicz
  balls*, arXiv:0803.0433 (2008) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

/-! ### 1. Half-Line Exponential Moments and Log-Concave Crossing Comparison -/

section HalfLineComparison

private lemma tendsto_pow_mul_exp_neg_mul_atTop (k : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun t : ℝ ↦ t ^ k * Real.exp (-lam * t)) atTop (𝓝 0) := by
  have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (tendsto_id.const_mul_atTop hlam)).const_mul (lam⁻¹ ^ k)
  rw [mul_zero] at h1
  refine h1.congr fun t ↦ ?_
  dsimp only [Function.comp_apply, id_eq]
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel_left₀ hlam.ne', neg_mul]

private lemma exp_neg_mul_Ioi_zero {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) = 1 / lam :=
  ⟨integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0, by
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0, mul_zero, Real.exp_zero, neg_div_neg_eq]⟩

private lemma sq_mul_exp_neg_mul_Ioi_zero {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun t : ℝ ↦ t ^ 2 * Real.exp (-lam * t)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t ^ 2 * Real.exp (-lam * t) = 2 / lam ^ 3 := by
  let F : ℝ → ℝ := fun t ↦ -(t ^ 2 / lam + 2 * t / lam ^ 2 + 2 / lam ^ 3) * Real.exp (-lam * t)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (t ^ 2 * Real.exp (-lam * t)) t := fun t _ ↦ by
    have hp : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 / lam + 2 * x / lam ^ 2 + 2 / lam ^ 3))
        (-(2 * t / lam + 2 / lam ^ 2)) t := by
      convert ((((hasDerivAt_pow 2 t).div_const lam).add
        (((hasDerivAt_id' t).const_mul 2).div_const (lam ^ 2))).add_const
        (2 / lam ^ 3)).neg using 1; ring
    have he : HasDerivAt (fun x : ℝ ↦ Real.exp (-lam * x)) (-lam * Real.exp (-lam * t)) t := by
      convert ((hasDerivAt_id' t).const_mul (-lam)).exp using 1; ring
    convert hp.mul he using 1; field_simp [hlam.ne']; ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have hsum := ((((tendsto_pow_mul_exp_neg_mul_atTop 2 hlam).const_mul lam⁻¹).add
      ((tendsto_pow_mul_exp_neg_mul_atTop 1 hlam).const_mul (2 / lam ^ 2))).add
      ((tendsto_pow_mul_exp_neg_mul_atTop 0 hlam).const_mul (2 / lam ^ 3))).neg
    simp only [mul_zero, add_zero, neg_zero] at hsum
    exact hsum.congr fun t ↦ by simp only [F, pow_one, pow_zero]; ring
  have hint := integrableOn_Ioi_deriv_of_nonneg' hderiv
    (fun t _ ↦ mul_nonneg (sq_nonneg t) (Real.exp_nonneg _)) htend
  refine ⟨hint, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]; simp [F]

private lemma pow_four_mul_exp_neg_mul_Ioi_zero {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun t : ℝ ↦ t ^ 4 * Real.exp (-lam * t)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t ^ 4 * Real.exp (-lam * t) = 24 / lam ^ 5 := by
  let F : ℝ → ℝ := fun t ↦ -(t ^ 4 / lam + 4 * t ^ 3 / lam ^ 2 + 12 * t ^ 2 / lam ^ 3 +
    24 * t / lam ^ 4 + 24 / lam ^ 5) * Real.exp (-lam * t)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (t ^ 4 * Real.exp (-lam * t)) t := fun t _ ↦ by
    have hp : HasDerivAt (fun x : ℝ ↦ -(x ^ 4 / lam + 4 * x ^ 3 / lam ^ 2 +
        12 * x ^ 2 / lam ^ 3 + 24 * x / lam ^ 4 + 24 / lam ^ 5))
        (-(4 * t ^ 3 / lam + 12 * t ^ 2 / lam ^ 2 + 24 * t / lam ^ 3 + 24 / lam ^ 4)) t := by
      convert ((((((hasDerivAt_pow 4 t).div_const lam).add
        (((hasDerivAt_pow 3 t).const_mul 4).div_const (lam ^ 2))).add
        (((hasDerivAt_pow 2 t).const_mul 12).div_const (lam ^ 3))).add
        (((hasDerivAt_id' t).const_mul 24).div_const (lam ^ 4))).add_const
        (24 / lam ^ 5)).neg using 1; ring
    have he : HasDerivAt (fun x : ℝ ↦ Real.exp (-lam * x)) (-lam * Real.exp (-lam * t)) t := by
      convert ((hasDerivAt_id' t).const_mul (-lam)).exp using 1; ring
    convert hp.mul he using 1; field_simp [hlam.ne']; ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have hsum := ((((((tendsto_pow_mul_exp_neg_mul_atTop 4 hlam).const_mul lam⁻¹).add
      ((tendsto_pow_mul_exp_neg_mul_atTop 3 hlam).const_mul (4 / lam ^ 2))).add
      ((tendsto_pow_mul_exp_neg_mul_atTop 2 hlam).const_mul (12 / lam ^ 3))).add
      ((tendsto_pow_mul_exp_neg_mul_atTop 1 hlam).const_mul (24 / lam ^ 4))).add
      ((tendsto_pow_mul_exp_neg_mul_atTop 0 hlam).const_mul (24 / lam ^ 5))).neg
    simp only [mul_zero, add_zero, neg_zero] at hsum
    exact hsum.congr fun t ↦ by simp only [F, pow_one, pow_zero]; ring
  have hint := integrableOn_Ioi_deriv_of_nonneg' hderiv
    (fun t ht ↦ mul_nonneg (pow_nonneg (mem_Ioi.mp ht).le 4) (Real.exp_nonneg _)) htend
  refine ⟨hint, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]; simp [F]

private lemma convex_superlevel_exp {h : ℝ → ℝ}
    (h_lc : ∀ ⦃x y a b : ℝ⦄, 0 < x → 0 < y → 0 ≤ a → 0 ≤ b → a + b = 1 →
      h x ^ a * h y ^ b ≤ h (a * x + b * y))
    {c : ℝ} (hc : 0 < c) (lam : ℝ) :
    Convex ℝ {t : ℝ | 0 < t ∧ c * Real.exp (-lam * t) ≤ h t} := by
  intro x hx y hy a b ha hb hab
  have hxy_pos : 0 < a * x + b * y := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; simpa using hy.1
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx.1) (mul_nonneg hb hy.1.le)
  refine ⟨by simpa only [smul_eq_mul] using hxy_pos, ?_⟩
  have hgx_nn : 0 ≤ c * Real.exp (-lam * x) := mul_nonneg hc.le (Real.exp_nonneg _)
  have hgy_nn : 0 ≤ c * Real.exp (-lam * y) := mul_nonneg hc.le (Real.exp_nonneg _)
  have hexp_eq : c * Real.exp (-lam * (a * x + b * y)) =
      (c * Real.exp (-lam * x)) ^ a * (c * Real.exp (-lam * y)) ^ b := by
    rw [Real.mul_rpow hc.le (Real.exp_nonneg _), Real.mul_rpow hc.le (Real.exp_nonneg _),
      ← Real.exp_mul, ← Real.exp_mul]
    calc c * Real.exp (-lam * (a * x + b * y))
        = (c ^ a * c ^ b) * (Real.exp (-lam * x * a) * Real.exp (-lam * y * b)) := by
          rw [← Real.rpow_add hc, hab, Real.rpow_one, ← Real.exp_add]; congr 2; ring
      _ = c ^ a * Real.exp (-lam * x * a) * (c ^ b * Real.exp (-lam * y * b)) := by ring
  simpa only [smul_eq_mul] using
    calc c * Real.exp (-lam * (a * x + b * y))
        = (c * Real.exp (-lam * x)) ^ a * (c * Real.exp (-lam * y)) ^ b := hexp_eq
      _ ≤ h x ^ a * h y ^ b :=
          mul_le_mul (Real.rpow_le_rpow hgx_nn hx.2 ha) (Real.rpow_le_rpow hgy_nn hy.2 hb)
            (Real.rpow_nonneg hgy_nn b) (Real.rpow_nonneg (hgx_nn.trans hx.2) a)
      _ ≤ h (a * x + b * y) := h_lc hx.1 hy.1 ha hb hab

private lemma crossing_bddAbove_nonpos {h g : ℝ → ℝ}
    (hS_conv : Convex ℝ {t : ℝ | 0 < t ∧ g t ≤ h t})
    (hS_ne : {t : ℝ | 0 < t ∧ g t ≤ h t}.Nonempty)
    (hS_bdd : BddAbove {t : ℝ | 0 < t ∧ g t ≤ h t}) :
    let a : ℝ := sInf {t : ℝ | 0 < t ∧ g t ≤ h t}
    let b : ℝ := sSup {t : ℝ | 0 < t ∧ g t ≤ h t}
    ∀ t > 0, (t ^ 2 - a ^ 2) * (t ^ 2 - b ^ 2) * (h t - g t) ≤ 0 := by
  set S : Set ℝ := {t : ℝ | 0 < t ∧ g t ≤ h t}
  intro a b t ht
  have hS_below : BddBelow S := ⟨0, fun u hu ↦ hu.1.le⟩
  have ha0 : 0 ≤ a := le_csInf hS_ne fun u hu ↦ hu.1.le
  have hab : a ≤ b := (csInf_le hS_below hS_ne.some_mem).trans (le_csSup hS_bdd hS_ne.some_mem)
  rcases lt_trichotomy t a with hta | rfl | hat
  · have hlt : h t < g t := not_le.mp fun hle ↦ (csInf_le hS_below ⟨ht, hle⟩).not_gt hta
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg_of_nonpos_of_nonpos (by nlinarith) (by nlinarith)) (by linarith)
  · simp
  · rcases lt_trichotomy t b with htb | rfl | hbt
    · obtain ⟨u, huS, hut⟩ := exists_lt_of_csInf_lt hS_ne hat
      obtain ⟨v, hvS, htv⟩ := exists_lt_of_lt_csSup hS_ne htb
      have htS : t ∈ S := hS_conv.ordConnected.out huS hvS ⟨hut.le, htv.le⟩
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by nlinarith) (by nlinarith)) (sub_nonneg.mpr htS.2)
    · simp
    · have hlt : h t < g t := not_le.mp fun hle ↦ (le_csSup hS_bdd ⟨ht, hle⟩).not_gt hbt
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by nlinarith) (by nlinarith)) (by linarith)

private lemma crossing_not_bddAbove_nonneg {h g : ℝ → ℝ}
    (hS_conv : Convex ℝ {t : ℝ | 0 < t ∧ g t ≤ h t})
    (hS_ne : {t : ℝ | 0 < t ∧ g t ≤ h t}.Nonempty)
    (hS_unbdd : ¬ BddAbove {t : ℝ | 0 < t ∧ g t ≤ h t}) :
    let a : ℝ := sInf {t : ℝ | 0 < t ∧ g t ≤ h t}
    0 ≤ a ∧ ∀ t > 0, 0 ≤ (t ^ 2 - a ^ 2) * (h t - g t) := by
  set S : Set ℝ := {t : ℝ | 0 < t ∧ g t ≤ h t}
  intro a
  have hS_below : BddBelow S := ⟨0, fun u hu ↦ hu.1.le⟩
  have ha0 : 0 ≤ a := le_csInf hS_ne fun u hu ↦ hu.1.le
  refine ⟨ha0, fun t ht ↦ ?_⟩
  rcases lt_trichotomy t a with hta | rfl | hat
  · have hlt : h t < g t := not_le.mp fun hle ↦ (csInf_le hS_below ⟨ht, hle⟩).not_gt hta
    exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith) (by linarith)
  · simp
  · obtain ⟨u, huS, hut⟩ := exists_lt_of_csInf_lt hS_ne hat
    obtain ⟨v, hvS, htv⟩ := not_bddAbove_iff.mp hS_unbdd t
    have htS : t ∈ S := hS_conv.ordConnected.out huS hvS ⟨hut.le, htv.le⟩
    exact mul_nonneg (by nlinarith) (sub_nonneg.mpr htS.2)

private lemma matching_exp_moments {M₀ M₂ : ℝ} (hM₀ : 0 < M₀) (hM₂ : 0 < M₂) :
    ∃ (c lam : ℝ), 0 < c ∧ 0 < lam ∧
      let g : ℝ → ℝ := fun t ↦ c * Real.exp (-lam * t)
      IntegrableOn g (Ioi 0) ∧
      IntegrableOn (fun t ↦ t ^ 2 * g t) (Ioi 0) ∧
      IntegrableOn (fun t ↦ t ^ 4 * g t) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), g t = M₀) ∧
      (∫ t in Ioi (0 : ℝ), t ^ 2 * g t = M₂) ∧
      (M₀ * ∫ t in Ioi (0 : ℝ), t ^ 4 * g t = 6 * M₂ ^ 2) := by
  set lam : ℝ := Real.sqrt (2 * M₀ / M₂)
  have hlam : 0 < lam := Real.sqrt_pos.mpr (by positivity)
  have hlam_sq : lam ^ 2 = 2 * M₀ / M₂ := Real.sq_sqrt (by positivity)
  set c : ℝ := lam * M₀
  refine ⟨c, lam, mul_pos hlam hM₀, hlam, (exp_neg_mul_Ioi_zero hlam).1.const_mul c,
    ((sq_mul_exp_neg_mul_Ioi_zero hlam).1.const_mul c).congr (ae_of_all _ fun _ ↦ by ring),
    ((pow_four_mul_exp_neg_mul_Ioi_zero hlam).1.const_mul c).congr (ae_of_all _ fun _ ↦ by ring),
    ?_, ?_, ?_⟩
  · rw [integral_const_mul, (exp_neg_mul_Ioi_zero hlam).2]; dsimp [c]; field_simp [hlam.ne']
  · rw [show (∫ t in Ioi (0 : ℝ), t ^ 2 * (c * Real.exp (-lam * t))) =
        c * ∫ t in Ioi (0 : ℝ), t ^ 2 * Real.exp (-lam * t) by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring,
      (sq_mul_exp_neg_mul_Ioi_zero hlam).2,
      show lam ^ 3 = lam * (2 * M₀ / M₂) by rw [← hlam_sq]; ring]
    dsimp [c]; field_simp [hlam.ne', hM₀.ne', hM₂.ne']
  · rw [show (∫ t in Ioi (0 : ℝ), t ^ 4 * (c * Real.exp (-lam * t))) =
        c * ∫ t in Ioi (0 : ℝ), t ^ 4 * Real.exp (-lam * t) by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring,
      (pow_four_mul_exp_neg_mul_Ioi_zero hlam).2,
      show lam ^ 5 = lam * (2 * M₀ / M₂) ^ 2 by
        calc lam ^ 5 = lam * (lam ^ 2) ^ 2 := by ring
          _ = lam * (2 * M₀ / M₂) ^ 2 := by rw [hlam_sq]]
    dsimp [c]; field_simp [hlam.ne', hM₀.ne', hM₂.ne']; ring

private lemma pos_second_moment_of_pos_zeroth {h : ℝ → ℝ}
    (h_nonneg : ∀ t > 0, 0 ≤ h t)
    (h2 : IntegrableOn (fun t ↦ t ^ 2 * h t) (Ioi 0))
    (hM₀_pos : 0 < ∫ t in Ioi (0 : ℝ), h t) :
    0 < ∫ t in Ioi (0 : ℝ), t ^ 2 * h t := by
  have hM₂_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), t ^ 2 * h t :=
    setIntegral_nonneg measurableSet_Ioi fun t ht ↦ mul_nonneg (sq_nonneg t) (h_nonneg t ht)
  refine hM₂_nn.eq_or_lt.resolve_left fun hM₂_zero ↦ ?_
  have hae2 := (integral_eq_zero_iff_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      mul_nonneg (sq_nonneg t) (h_nonneg t ht)) h2).mp hM₂_zero.symm
  have hae0 : h =ᵐ[volume.restrict (Ioi 0)] 0 := by
    filter_upwards [hae2, ae_restrict_mem measurableSet_Ioi] with t ht2 ht
    exact (mul_eq_zero.mp ht2).resolve_left (pow_ne_zero 2 (mem_Ioi.mp ht).ne')
  exact hM₀_pos.ne' (by rw [integral_congr_ae hae0]; simp)

private lemma integral_crossing_poly_eq {d : ℝ → ℝ} (a b : ℝ)
    (hd0 : IntegrableOn d (Ioi 0))
    (hd2 : IntegrableOn (fun t ↦ t ^ 2 * d t) (Ioi 0))
    (hd4 : IntegrableOn (fun t ↦ t ^ 4 * d t) (Ioi 0))
    (hd0_int : ∫ t in Ioi (0 : ℝ), d t = 0)
    (hd2_int : ∫ t in Ioi (0 : ℝ), t ^ 2 * d t = 0) :
    IntegrableOn (fun t ↦ (t ^ 2 - a ^ 2) * (t ^ 2 - b ^ 2) * d t) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (t ^ 2 - a ^ 2) * (t ^ 2 - b ^ 2) * d t =
        ∫ t in Ioi (0 : ℝ), t ^ 4 * d t := by
  have hsub_int : IntegrableOn
      (fun t : ℝ ↦ t ^ 4 * d t - (a ^ 2 + b ^ 2) * (t ^ 2 * d t)) (Ioi 0) :=
    hd4.sub (hd2.const_mul (a ^ 2 + b ^ 2))
  have hrew : (fun t : ℝ ↦ (t ^ 2 - a ^ 2) * (t ^ 2 - b ^ 2) * d t) =
      fun t ↦ (t ^ 4 * d t - (a ^ 2 + b ^ 2) * (t ^ 2 * d t)) + (a ^ 2 * b ^ 2) * d t :=
    funext fun _ ↦ by ring
  rw [hrew]
  refine ⟨hsub_int.add (hd0.const_mul (a ^ 2 * b ^ 2)), ?_⟩
  rw [integral_add hsub_int (hd0.const_mul (a ^ 2 * b ^ 2)),
    integral_sub hd4 (hd2.const_mul (a ^ 2 + b ^ 2)),
    integral_const_mul, integral_const_mul, hd2_int, hd0_int]; ring

private lemma ae_eq_of_crossing_not_bddAbove {h g : ℝ → ℝ}
    (hS_conv : Convex ℝ {t : ℝ | 0 < t ∧ g t ≤ h t})
    (hS_ne : {t : ℝ | 0 < t ∧ g t ≤ h t}.Nonempty)
    (hS_unbdd : ¬ BddAbove {t : ℝ | 0 < t ∧ g t ≤ h t})
    (hd0 : IntegrableOn (fun t ↦ h t - g t) (Ioi 0))
    (hd2 : IntegrableOn (fun t ↦ t ^ 2 * (h t - g t)) (Ioi 0))
    (hd0_int : ∫ t in Ioi (0 : ℝ), (h t - g t) = 0)
    (hd2_int : ∫ t in Ioi (0 : ℝ), t ^ 2 * (h t - g t) = 0) :
    h =ᵐ[volume.restrict (Ioi 0)] g := by
  set a : ℝ := sInf {t : ℝ | 0 < t ∧ g t ≤ h t}
  obtain ⟨ha0, hpt⟩ := crossing_not_bddAbove_nonneg hS_conv hS_ne hS_unbdd
  have hquad_int : IntegrableOn (fun t ↦ (t ^ 2 - a ^ 2) * (h t - g t)) (Ioi 0) :=
    (hd2.sub (hd0.const_mul (a ^ 2))).congr
      (ae_of_all _ fun _ ↦ by simp only [Pi.sub_apply]; ring)
  have hquad_zero : ∫ t in Ioi (0 : ℝ), (t ^ 2 - a ^ 2) * (h t - g t) = 0 := by
    rw [show (fun t : ℝ ↦ (t ^ 2 - a ^ 2) * (h t - g t)) =
        fun t ↦ t ^ 2 * (h t - g t) - a ^ 2 * (h t - g t) from funext fun _ ↦ by ring,
      integral_sub hd2 (hd0.const_mul (a ^ 2)), integral_const_mul, hd2_int, hd0_int]; ring
  have hae_quad := (integral_eq_zero_iff_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ hpt t ht) hquad_int).mp hquad_zero
  filter_upwards [hae_quad, ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton a)),
    ae_restrict_mem measurableSet_Ioi] with t hq hne ht
  have hsq_ne : t ^ 2 - a ^ 2 ≠ 0 := fun hsub ↦
    hne ((sq_eq_sq₀ (mem_Ioi.mp ht).le ha0).mp (sub_eq_zero.mp hsub))
  exact sub_eq_zero.mp ((mul_eq_zero.mp hq).resolve_left hsq_ne)

private lemma logConcave_setIntegral_Ioi_pow_four_le_and_eq {h : ℝ → ℝ}
    (h_nonneg : ∀ t > 0, 0 ≤ h t)
    (h_lc : ∀ ⦃x y a b : ℝ⦄, 0 < x → 0 < y → 0 ≤ a → 0 ≤ b → a + b = 1 →
      h x ^ a * h y ^ b ≤ h (a * x + b * y))
    (h0 : IntegrableOn h (Ioi 0))
    (h2 : IntegrableOn (fun t ↦ t ^ 2 * h t) (Ioi 0))
    (h4 : IntegrableOn (fun t ↦ t ^ 4 * h t) (Ioi 0))
    (hM0 : 0 < ∫ t in Ioi (0 : ℝ), h t) :
    (∫ t in Ioi (0 : ℝ), h t) * (∫ t in Ioi (0 : ℝ), t ^ 4 * h t) ≤
        6 * (∫ t in Ioi (0 : ℝ), t ^ 2 * h t) ^ 2 ∧
      ((∫ t in Ioi (0 : ℝ), h t) * (∫ t in Ioi (0 : ℝ), t ^ 4 * h t) =
          6 * (∫ t in Ioi (0 : ℝ), t ^ 2 * h t) ^ 2 →
        ∃ c > 0, ∃ lam > 0,
          h =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t ↦ c * Real.exp (-lam * t)) := by
  have hM₂_pos := pos_second_moment_of_pos_zeroth h_nonneg h2 hM0
  obtain ⟨c, lam, hc, hlam, hg0, hg2, hg4, hg0_val, hg2_val, hg4_val⟩ :=
    matching_exp_moments hM0 hM₂_pos
  let g : ℝ → ℝ := fun t ↦ c * Real.exp (-lam * t)
  let d : ℝ → ℝ := fun t ↦ h t - g t
  have hd0 : IntegrableOn d (Ioi 0) := h0.sub hg0
  have hd2 : IntegrableOn (fun t ↦ t ^ 2 * d t) (Ioi 0) :=
    (h2.sub hg2).congr (ae_of_all _ fun _ ↦ by simp only [Pi.sub_apply]; dsimp [d, g]; ring)
  have hd4 : IntegrableOn (fun t ↦ t ^ 4 * d t) (Ioi 0) :=
    (h4.sub hg4).congr (ae_of_all _ fun _ ↦ by simp only [Pi.sub_apply]; dsimp [d, g]; ring)
  have hd0_int : ∫ t in Ioi (0 : ℝ), d t = 0 := by
    change ∫ t in Ioi (0 : ℝ), (h t - g t) = 0
    rw [integral_sub h0 hg0, hg0_val, sub_self]
  have hd2_int : ∫ t in Ioi (0 : ℝ), t ^ 2 * d t = 0 := by
    rw [show (fun t : ℝ ↦ t ^ 2 * d t) = fun t ↦ t ^ 2 * h t - t ^ 2 * g t from
      funext fun _ ↦ by dsimp [d]; ring, integral_sub h2 hg2, hg2_val, sub_self]
  have hd4_iff_le : ∫ t in Ioi (0 : ℝ), t ^ 4 * d t ≤ 0 →
      (∫ t in Ioi (0 : ℝ), h t) * (∫ t in Ioi (0 : ℝ), t ^ 4 * h t) ≤
        6 * (∫ t in Ioi (0 : ℝ), t ^ 2 * h t) ^ 2 := fun hd4_le ↦ by
    rw [show (fun t : ℝ ↦ t ^ 4 * d t) = fun t ↦ t ^ 4 * h t - t ^ 4 * g t from
      funext fun _ ↦ by dsimp [d]; ring, integral_sub h4 hg4, sub_nonpos] at hd4_le
    exact (mul_le_mul_of_nonneg_left hd4_le hM0.le).trans_eq hg4_val
  set S : Set ℝ := {t : ℝ | 0 < t ∧ g t ≤ h t}
  have hS_conv : Convex ℝ S := convex_superlevel_exp h_lc hc lam
  by_cases hS_ne : S.Nonempty
  · by_cases hS_bdd : BddAbove S
    · set a : ℝ := sInf S
      set b : ℝ := sSup S
      obtain ⟨hP_int, hP_val⟩ := integral_crossing_poly_eq a b hd0 hd2 hd4 hd0_int hd2_int
      have hle : ∫ t in Ioi (0 : ℝ), t ^ 4 * d t ≤ 0 := by
        rw [← hP_val]
        exact setIntegral_nonpos measurableSet_Ioi fun t ht ↦
          crossing_bddAbove_nonpos hS_conv hS_ne hS_bdd t ht
      refine ⟨hd4_iff_le hle, fun heq ↦ ?_⟩
      have hm4 : ∫ t in Ioi (0 : ℝ), t ^ 4 * h t = ∫ t in Ioi (0 : ℝ), t ^ 4 * g t :=
        mul_left_cancel₀ hM0.ne' (heq.trans hg4_val.symm)
      have hd4_int : ∫ t in Ioi (0 : ℝ), t ^ 4 * d t = 0 := by
        rw [show (fun t : ℝ ↦ t ^ 4 * d t) = fun t ↦ t ^ 4 * h t - t ^ 4 * g t from
          funext fun _ ↦ by dsimp [d]; ring, integral_sub h4 hg4, hm4, sub_self]
      have hnegP_zero : ∫ t in Ioi (0 : ℝ), -((t ^ 2 - a ^ 2) * (t ^ 2 - b ^ 2) * d t) = 0 := by
        rw [integral_neg, hP_val, hd4_int, neg_zero]
      have haeP := (integral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
          neg_nonneg.mpr (crossing_bddAbove_nonpos hS_conv hS_ne hS_bdd t ht))
        hP_int.neg).mp hnegP_zero
      have hS_below : BddBelow S := ⟨0, fun _ hu ↦ hu.1.le⟩
      have ha0 : 0 ≤ a := le_csInf hS_ne fun _ hu ↦ hu.1.le
      have hab : a ≤ b := (csInf_le hS_below hS_ne.some_mem).trans (le_csSup hS_bdd hS_ne.some_mem)
      set m : ℝ := max b 1
      set J : Set ℝ := Ioc m (m + 1)
      have hJ_sub : J ⊆ Ioi 0 := fun t ht ↦
        lt_of_lt_of_le zero_lt_one ((le_max_right b 1).trans ht.1.le)
      have hJ_one : (volume.restrict (Ioi (0 : ℝ))) J = 1 := by
        rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr hJ_sub, Real.volume_Ioc,
          add_sub_cancel_left, ENNReal.ofReal_one]
      have hJ_null : (volume.restrict (Ioi (0 : ℝ))) J = 0 := by
        refine measure_mono_null (fun t ht ↦ ?_) (ae_iff.mp haeP)
        have hbt : b < t := (le_max_left b 1).trans_lt ht.1
        have hlt : h t < g t := not_le.mp fun hle ↦ (le_csSup hS_bdd ⟨hJ_sub ht, hle⟩).not_gt hbt
        have hP_neg : (t ^ 2 - a ^ 2) * (t ^ 2 - b ^ 2) * d t < 0 :=
          mul_neg_of_pos_of_neg (mul_pos (by nlinarith) (by nlinarith)) (by dsimp [d]; linarith)
        exact (neg_pos.mpr hP_neg).ne'
      exact False.elim (one_ne_zero (hJ_one.symm.trans hJ_null))
    · have hae_hg := ae_eq_of_crossing_not_bddAbove hS_conv hS_ne hS_bdd hd0 hd2 hd0_int hd2_int
      have hae_d4 : (fun t : ℝ ↦ t ^ 4 * d t) =ᵐ[volume.restrict (Ioi 0)] 0 :=
        hae_hg.mono fun t ht ↦ by simp [d, ht]
      exact ⟨hd4_iff_le (by rw [integral_congr_ae hae_d4]; simp),
        fun _ ↦ ⟨c, hc, lam, hlam, hae_hg⟩⟩
  · have hneg_d : ∫ t in Ioi (0 : ℝ), -d t = 0 := by rw [integral_neg, hd0_int, neg_zero]
    have hae_nd := (integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        have hlt : h t < g t := not_le.mp fun hle ↦ hS_ne ⟨t, ht, hle⟩
        dsimp [d]; linarith) hd0.neg).mp hneg_d
    have hae_hg : h =ᵐ[volume.restrict (Ioi 0)] g :=
      hae_nd.mono fun t ht ↦ by dsimp [d] at ht; linarith
    have hae_d4 : (fun t : ℝ ↦ t ^ 4 * d t) =ᵐ[volume.restrict (Ioi 0)] 0 :=
      hae_hg.mono fun t ht ↦ by simp [d, ht]
    exact ⟨hd4_iff_le (by rw [integral_congr_ae hae_d4]; simp),
      fun _ ↦ ⟨c, hc, lam, hlam, hae_hg⟩⟩

/-- **Half-line log-concave fourth-moment inequality**: if `h : ℝ → ℝ` is nonnegative and
multiplicatively log-concave on `(0, ∞)` with integrable zeroth, second, and fourth moments on
`(0, ∞)`, then
`(∫_{(0, ∞)} h(t) dt) * (∫_{(0, ∞)} t^4 h(t) dt) ≤ 6 * (∫_{(0, ∞)} t^2 h(t) dt)^2`. -/
theorem logConcave_setIntegral_Ioi_pow_four_le {h : ℝ → ℝ}
    (h_nonneg : ∀ t > 0, 0 ≤ h t)
    (h_lc : ∀ ⦃x y a b : ℝ⦄, 0 < x → 0 < y → 0 ≤ a → 0 ≤ b → a + b = 1 →
      h x ^ a * h y ^ b ≤ h (a * x + b * y))
    (h0 : IntegrableOn h (Ioi 0))
    (h2 : IntegrableOn (fun t ↦ t ^ 2 * h t) (Ioi 0))
    (h4 : IntegrableOn (fun t ↦ t ^ 4 * h t) (Ioi 0)) :
    (∫ t in Ioi (0 : ℝ), h t) * (∫ t in Ioi (0 : ℝ), t ^ 4 * h t) ≤
      6 * (∫ t in Ioi (0 : ℝ), t ^ 2 * h t) ^ 2 := by
  rcases (setIntegral_nonneg measurableSet_Ioi fun t ht ↦ h_nonneg t ht).eq_or_lt with h0_eq | hM0
  · rw [← h0_eq, zero_mul]; positivity
  · exact (logConcave_setIntegral_Ioi_pow_four_le_and_eq h_nonneg h_lc h0 h2 h4 hM0).1

/-- **Equality characterization in the half-line log-concave fourth-moment inequality**: when
`h : ℝ → ℝ` is nonnegative and multiplicatively log-concave on `(0, ∞)` with integrable zeroth,
second, and fourth moments and positive zeroth moment `0 < ∫_{(0, ∞)} h(t) dt`, equality
`(∫_{(0, ∞)} h(t) dt) * (∫_{(0, ∞)} t^4 h(t) dt) = 6 * (∫_{(0, ∞)} t^2 h(t) dt)^2` holds if and
only if `h` agrees Lebesgue almost everywhere on `(0, ∞)` with `t ↦ c * exp (-lam * t)` for some
`c > 0` and `lam > 0`. -/
theorem logConcave_setIntegral_Ioi_pow_four_eq_iff {h : ℝ → ℝ}
    (h_nonneg : ∀ t > 0, 0 ≤ h t)
    (h_lc : ∀ ⦃x y a b : ℝ⦄, 0 < x → 0 < y → 0 ≤ a → 0 ≤ b → a + b = 1 →
      h x ^ a * h y ^ b ≤ h (a * x + b * y))
    (h0 : IntegrableOn h (Ioi 0))
    (h2 : IntegrableOn (fun t ↦ t ^ 2 * h t) (Ioi 0))
    (h4 : IntegrableOn (fun t ↦ t ^ 4 * h t) (Ioi 0))
    (hM0 : 0 < ∫ t in Ioi (0 : ℝ), h t) :
    (∫ t in Ioi (0 : ℝ), h t) * (∫ t in Ioi (0 : ℝ), t ^ 4 * h t) =
        6 * (∫ t in Ioi (0 : ℝ), t ^ 2 * h t) ^ 2 ↔
      ∃ c > 0, ∃ lam > 0,
        h =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t ↦ c * Real.exp (-lam * t) := by
  refine ⟨(logConcave_setIntegral_Ioi_pow_four_le_and_eq h_nonneg h_lc h0 h2 h4 hM0).2, ?_⟩
  rintro ⟨c, -, lam, hlam, hae⟩
  have hm0 : ∫ t in Ioi (0 : ℝ), h t = c * (1 / lam) := by
    rw [integral_congr_ae hae, integral_const_mul, (exp_neg_mul_Ioi_zero hlam).2]
  have hm2 : ∫ t in Ioi (0 : ℝ), t ^ 2 * h t = c * (2 / lam ^ 3) := by
    rw [integral_congr_ae (hae.mono fun t ht ↦ congrArg (t ^ 2 * ·) ht),
      show (∫ t in Ioi (0 : ℝ), t ^ 2 * (c * Real.exp (-lam * t))) =
        c * ∫ t in Ioi (0 : ℝ), t ^ 2 * Real.exp (-lam * t) by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring,
      (sq_mul_exp_neg_mul_Ioi_zero hlam).2]
  have hm4 : ∫ t in Ioi (0 : ℝ), t ^ 4 * h t = c * (24 / lam ^ 5) := by
    rw [integral_congr_ae (hae.mono fun t ht ↦ congrArg (t ^ 4 * ·) ht),
      show (∫ t in Ioi (0 : ℝ), t ^ 4 * (c * Real.exp (-lam * t))) =
        c * ∫ t in Ioi (0 : ℝ), t ^ 4 * Real.exp (-lam * t) by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring,
      (pow_four_mul_exp_neg_mul_Ioi_zero hlam).2]
  rw [hm0, hm2, hm4]
  field_simp [hlam.ne']; ring

end HalfLineComparison

/-! ### 2. Symmetric 1D and Coordinate-Marginal Fourth-Moment Bounds -/

section SymmetricLogConcaveMoments

private lemma logConcave_rpow {E : Type*} [AddCommMonoid E] [Module ℝ E] {f : E → ℝ≥0∞}
    (hf : TauCeti.LogConcave f) {p : ℝ} (hp : 0 ≤ p) :
    TauCeti.LogConcave (fun x ↦ f x ^ p) :=
  TauCeti.logConcave_def.mpr fun _ _ a b ha hb hab ↦ by
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm p a, mul_comm p b,
      ENNReal.rpow_mul, ENNReal.rpow_mul, ← ENNReal.mul_rpow_of_nonneg _ _ hp]
    exact ENNReal.rpow_le_rpow (hf.rpow_mul_rpow_le ha hb hab) hp

private lemma integrable_of_even_of_integrableOn_Ioi {F : ℝ → ℝ}
    (heven : ∀ t : ℝ, F (-t) = F t) (hpos : IntegrableOn F (Ioi 0)) :
    Integrable F volume := by
  have hIci : IntegrableOn F (Ici 0) := hpos.congr_set_ae Ioi_ae_eq_Ici.symm
  have hIio : IntegrableOn F (Iio 0) := by
    have hcomp := ((integrable_indicator_iff measurableSet_Ioi).mpr hpos).comp_neg
    refine (integrable_indicator_iff measurableSet_Iio).mp (hcomp.congr (ae_of_all _ fun t ↦ ?_))
    by_cases ht : t < 0
    · dsimp only; rw [indicator_of_mem (neg_pos.mpr ht), indicator_of_mem ht, heven]
    · dsimp only; rw [indicator_of_notMem (fun h ↦ ht (neg_pos.mp h)), indicator_of_notMem ht]
  have hu := hIio.union hIci
  rwa [Iio_union_Ici, integrableOn_univ] at hu

private lemma integral_even_eq_two_mul_Ioi {F : ℝ → ℝ} (heven : ∀ t : ℝ, F (-t) = F t)
    (hint : Integrable F volume) :
    ∫ t : ℝ, F t = 2 * ∫ t in Ioi (0 : ℝ), F t := by
  have hsplit := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hint
  rw [compl_Iic] at hsplit
  have hrefl : ∫ t in Iic (0 : ℝ), F t = ∫ t in Ioi (0 : ℝ), F t := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic.symm, ← integral_indicator measurableSet_Iio,
      ← integral_indicator measurableSet_Ioi, ← integral_neg_eq_self]
    congr 1; ext t
    by_cases ht : 0 < t
    · rw [indicator_of_mem (mem_Iio.mpr (neg_lt_zero.mpr ht)), indicator_of_mem ht, heven]
    · rw [indicator_of_notMem (fun h ↦ ht (neg_lt_zero.mp h)), indicator_of_notMem ht]
  linarith

private lemma map_neg_withDensity_real (f : ℝ → ℝ≥0∞) :
    (volume.withDensity f).map Neg.neg = volume.withDensity (fun t ↦ f (-t)) := by
  have h := MeasurableEquiv.map_withDensity (MeasurableEquiv.neg ℝ) (volume : Measure ℝ) f
  have hvol : (volume : Measure ℝ).map (MeasurableEquiv.neg ℝ) = volume :=
    Measure.map_neg_eq_self (volume : Measure ℝ)
  rwa [hvol] at h

private lemma exists_even_logConcave_density {μ : Measure ℝ} (hμ : IsLogConcaveMeasure μ)
    (hsym : μ.map Neg.neg = μ) :
    ∃ f_sym : ℝ → ℝ≥0∞, Measurable f_sym ∧ TauCeti.LogConcave f_sym ∧
      (∀ t : ℝ, f_sym (-t) = f_sym t) ∧ (∀ t : ℝ, f_sym t < ⊤) ∧
      μ = volume.withDensity f_sym := by
  obtain ⟨hprob, f, hf_meas, hf_lc, hμf⟩ := (isLogConcaveMeasure_def μ).mp hμ
  obtain ⟨_, _, _, _, _, hbound⟩ := IsLogConcaveMeasure.exists_exp_decay_density hprob hf_lc hμf
  have hf_lt_top : ∀ t : ℝ, f t < ⊤ := fun t ↦ (hbound t).trans_lt ENNReal.ofReal_lt_top
  let f_sym : ℝ → ℝ≥0∞ := fun t ↦ f t ^ (1 / 2 : ℝ) * f (-t) ^ (1 / 2 : ℝ)
  have hf_sym_meas : Measurable f_sym :=
    (hf_meas.pow_const (1 / 2 : ℝ)).mul ((hf_meas.comp measurable_neg).pow_const (1 / 2 : ℝ))
  have hf_sym_lc : TauCeti.LogConcave f_sym :=
    (logConcave_rpow hf_lc (by norm_num)).mul
      (logConcave_rpow (hf_lc.comp_affineMap (-LinearMap.id : ℝ →ₗ[ℝ] ℝ).toAffineMap)
        (by norm_num))
  have hf_sym_lt_top : ∀ t : ℝ, f_sym t < ⊤ := fun t ↦
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hf_lt_top t).ne)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hf_lt_top (-t)).ne)
  have hmap_eq : volume.withDensity (fun t ↦ f (-t)) = volume.withDensity f :=
    (map_neg_withDensity_real f).symm.trans (hμf ▸ hsym)
  have hae_neg : (fun t : ℝ ↦ f (-t)) =ᵐ[volume] f :=
    (withDensity_eq_iff_of_sigmaFinite (hf_meas.comp measurable_neg).aemeasurable
      hf_meas.aemeasurable).mp hmap_eq
  have hae_sym : f_sym =ᵐ[volume] f := by
    filter_upwards [hae_neg] with t ht
    dsimp only [f_sym]
    rw [ht, ← ENNReal.rpow_add_of_nonneg (1 / 2) (1 / 2) (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
  exact ⟨f_sym, hf_sym_meas, hf_sym_lc, fun t ↦ by simp only [f_sym, neg_neg, mul_comm],
    hf_sym_lt_top, hμf.trans (withDensity_congr_ae hae_sym.symm)⟩

/-- Under any log-concave probability measure `μ` on `ℝ`, every polynomial absolute moment
`t ↦ |t| ^ k` (`k : ℕ`) is integrable. -/
theorem IsLogConcaveMeasure.integrable_abs_pow_real {μ : Measure ℝ}
    (hμ : IsLogConcaveMeasure μ) (k : ℕ) :
    Integrable (fun t : ℝ ↦ |t| ^ k) μ := by
  simpa only [Real.norm_eq_abs] using hμ.integrable_norm_pow k

/-- **Fourth-moment inequality for symmetric 1D log-concave probability measures**: for every
log-concave probability measure `μ` on `ℝ` invariant under negation (`μ.map Neg.neg = μ`),
`∫ t, t ^ 4 ∂μ ≤ 6 * (∫ t, t ^ 2 ∂μ) ^ 2`. -/
theorem IsLogConcaveMeasure.integral_pow_four_le_six_mul_sq {μ : Measure ℝ}
    (hμ : IsLogConcaveMeasure μ) (hsym : μ.map Neg.neg = μ) :
    ∫ t : ℝ, t ^ 4 ∂μ ≤ 6 * (∫ t : ℝ, t ^ 2 ∂μ) ^ 2 := by
  have hprob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  obtain ⟨f_sym, hf_meas, hf_lc, hf_even, hf_lt_top, hμ_eq⟩ :=
    exists_even_logConcave_density hμ hsym
  let h : ℝ → ℝ := fun t ↦ (f_sym t).toReal
  have hofReal : ∀ t : ℝ, ENNReal.ofReal (h t) = f_sym t := fun t ↦
    ENNReal.ofReal_toReal (hf_lt_top t).ne
  have hh_nn : ∀ t : ℝ, 0 ≤ h t := fun _ ↦ ENNReal.toReal_nonneg
  have hh_even : ∀ t : ℝ, h (-t) = h t := fun t ↦ by simp only [h, hf_even]
  have hh_lc : ∀ ⦃x y a b : ℝ⦄, 0 < x → 0 < y → 0 ≤ a → 0 ≤ b → a + b = 1 →
      h x ^ a * h y ^ b ≤ h (a * x + b * y) := fun x y a b _ _ ha hb hab ↦ by
    refine (ENNReal.ofReal_le_ofReal_iff (hh_nn _)).mp ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hh_nn x) a),
      ← ENNReal.ofReal_rpow_of_nonneg (hh_nn x) ha, ← ENNReal.ofReal_rpow_of_nonneg (hh_nn y) hb,
      hofReal, hofReal, hofReal]
    simpa only [smul_eq_mul] using hf_lc.rpow_mul_rpow_le ha hb hab
  have hmom (m : ℕ) : Integrable (fun t : ℝ ↦ t ^ (2 * m)) μ ∧
      Integrable (fun t : ℝ ↦ t ^ (2 * m) * h t) volume ∧
      ∫ t : ℝ, t ^ (2 * m) ∂μ = 2 * ∫ t in Ioi (0 : ℝ), t ^ (2 * m) * h t := by
    have hm_μ : Integrable (fun t : ℝ ↦ t ^ (2 * m)) μ :=
      (hμ.integrable_norm_pow (2 * m)).congr (ae_of_all _ fun t ↦ by
        dsimp only; rw [Real.norm_eq_abs, pow_mul, pow_mul, sq_abs])
    have hm_vol : Integrable (fun t : ℝ ↦ t ^ (2 * m) * h t) volume :=
      ((integrable_withDensity_iff_integrable_smul₀' hf_meas.aemeasurable
        (ae_of_all _ hf_lt_top)).mp (hμ_eq ▸ hm_μ)).congr
        (ae_of_all _ fun _ ↦ by simp [h, smul_eq_mul, mul_comm])
    refine ⟨hm_μ, hm_vol, ?_⟩
    rw [hμ_eq, integral_withDensity_eq_integral_toReal_smul₀ hf_meas.aemeasurable
      (ae_of_all _ hf_lt_top),
      show (∫ t : ℝ, (f_sym t).toReal • t ^ (2 * m)) = ∫ t : ℝ, t ^ (2 * m) * h t from
        integral_congr_ae (ae_of_all _ fun _ ↦ by simp [h, smul_eq_mul, mul_comm])]
    exact integral_even_eq_two_mul_Ioi
      (fun t ↦ by rw [hh_even t, pow_mul, pow_mul, neg_sq]) hm_vol
  have hm0 := hmom 0
  have hm1 := hmom 1
  have hm2 := hmom 2
  simp only [Nat.mul_zero, pow_zero, one_mul, Nat.mul_one] at hm0 hm1 hm2
  have hIoi0 : ∫ t in Ioi (0 : ℝ), h t = 1 / 2 := by
    have hu : ∫ _ : ℝ, (1 : ℝ) ∂μ = 1 := by simp
    linarith [hm0.2.2]
  have hhalf := logConcave_setIntegral_Ioi_pow_four_le (fun t _ ↦ hh_nn t) hh_lc
    hm0.2.1.integrableOn hm1.2.1.integrableOn hm2.2.1.integrableOn
  rw [hIoi0] at hhalf
  rw [hm2.2.2, hm1.2.2]
  nlinarith

/-- **Symmetric 1D fourth-moment inequality and polynomial moment finiteness**: for every symmetric
probability measure `μ` on `ℝ` (`μ.map Neg.neg = μ`) that is either the Dirac point mass at `0` or
absolutely continuous with respect to Lebesgue measure with a log-concave density
(`IsLogConcaveMeasure μ`), all polynomial absolute moments `t ↦ |t| ^ k` (`k : ℕ`) are integrable
and `∫ t, t ^ 4 ∂μ ≤ 6 * (∫ t, t ^ 2 ∂μ) ^ 2`. -/
theorem integral_pow_four_le_six_mul_sq_of_dirac_or_isLogConcaveMeasure {μ : Measure ℝ}
    (hμ : μ = Measure.dirac 0 ∨ IsLogConcaveMeasure μ) (hsym : μ.map Neg.neg = μ) :
    (∀ k : ℕ, Integrable (fun t : ℝ ↦ |t| ^ k) μ) ∧
      ∫ t : ℝ, t ^ 4 ∂μ ≤ 6 * (∫ t : ℝ, t ^ 2 ∂μ) ^ 2 := by
  rcases hμ with rfl | hlc
  · refine ⟨fun k ↦ integrable_dirac (by simp), ?_⟩
    simp
  · exact ⟨IsLogConcaveMeasure.integrable_abs_pow_real hlc,
      IsLogConcaveMeasure.integral_pow_four_le_six_mul_sq hlc hsym⟩

/-- **Fourth-moment inequality for symmetric coordinate marginals of log-concave measures**: if `μ`
is a log-concave probability measure on `EuclideanSpace ℝ (Fin n)` whose `i`-th coordinate marginal
is symmetric under negation, then `∫ x, (x i) ^ 4 ∂μ ≤ 6 * (∫ x, (x i) ^ 2 ∂μ) ^ 2`. -/
theorem IsLogConcaveMeasure.integral_coord_pow_four_le_six_mul_sq {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsLogConcaveMeasure μ) (i : Fin n)
    (hsym : (μ.map (fun x : EuclideanSpace ℝ (Fin n) ↦ x i)).map Neg.neg =
      μ.map (fun x : EuclideanSpace ℝ (Fin n) ↦ x i)) :
    ∫ x, (x i) ^ 4 ∂μ ≤ 6 * (∫ x, (x i) ^ 2 ∂μ) ^ 2 := by
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hL_lc : IsLogConcaveMeasure (μ.map L) :=
    IsLogConcaveMeasure.map_surjective_linearMap hμ L fun r ↦ ⟨WithLp.toLp 2 fun _ ↦ r, rfl⟩
  have hL_meas : AEMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) μ :=
    (PiLp.continuous_apply 2 _ i).measurable.aemeasurable
  have hbound := IsLogConcaveMeasure.integral_pow_four_le_six_mul_sq hL_lc hsym
  change ∫ t : ℝ, t ^ 4 ∂(μ.map (fun x : EuclideanSpace ℝ (Fin n) ↦ x i)) ≤
    6 * (∫ t : ℝ, t ^ 2 ∂(μ.map (fun x : EuclideanSpace ℝ (Fin n) ↦ x i))) ^ 2 at hbound
  rwa [integral_map hL_meas (continuous_pow 4).aestronglyMeasurable,
    integral_map hL_meas (continuous_pow 2).aestronglyMeasurable] at hbound

end SymmetricLogConcaveMoments

/-! ### 3. Sharpness (Laplace Equality) and Non-Log-Concave Counterexample -/

section SharpnessWitnesses

private lemma integrable_and_moments_laplace :
    let ρ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * Real.exp (-|t|)
    Integrable ρ volume ∧ (∫ t : ℝ, ρ t = 1) ∧
      (∫ t : ℝ, t ^ 2 * ρ t = 2) ∧ (∫ t : ℝ, t ^ 4 * ρ t = 24) := by
  intro ρ
  have hρ_even : ∀ t : ℝ, ρ (-t) = ρ t := fun t ↦ by simp [ρ]
  have hpos0 : IntegrableOn ρ (Ioi 0) :=
    ((exp_neg_mul_Ioi_zero one_pos).1.const_mul (1 / 2)).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        simp [ρ, abs_of_pos (mem_Ioi.mp ht)])
  have hpos2 : IntegrableOn (fun t : ℝ ↦ t ^ 2 * ρ t) (Ioi 0) :=
    ((sq_mul_exp_neg_mul_Ioi_zero one_pos).1.const_mul (1 / 2)).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        dsimp only [ρ]; rw [abs_of_pos (mem_Ioi.mp ht), neg_one_mul]; ring)
  have hpos4 : IntegrableOn (fun t : ℝ ↦ t ^ 4 * ρ t) (Ioi 0) :=
    ((pow_four_mul_exp_neg_mul_Ioi_zero one_pos).1.const_mul (1 / 2)).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        dsimp only [ρ]; rw [abs_of_pos (mem_Ioi.mp ht), neg_one_mul]; ring)
  have hdom : Integrable ρ volume := integrable_of_even_of_integrableOn_Ioi hρ_even hpos0
  have hint2 : Integrable (fun t : ℝ ↦ t ^ 2 * ρ t) volume :=
    integrable_of_even_of_integrableOn_Ioi (fun t ↦ by rw [hρ_even t]; ring) hpos2
  have hint4 : Integrable (fun t : ℝ ↦ t ^ 4 * ρ t) volume :=
    integrable_of_even_of_integrableOn_Ioi (fun t ↦ by rw [hρ_even t]; ring) hpos4
  refine ⟨hdom, ?_, ?_, ?_⟩
  · rw [integral_even_eq_two_mul_Ioi hρ_even hdom,
      show (∫ t in Ioi (0 : ℝ), ρ t) = (1 / 2 : ℝ) * ∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
          simp [ρ, abs_of_pos (mem_Ioi.mp ht)],
      (exp_neg_mul_Ioi_zero one_pos).2]; norm_num
  · rw [integral_even_eq_two_mul_Ioi (fun t ↦ by rw [hρ_even t]; ring) hint2,
      show (∫ t in Ioi (0 : ℝ), t ^ 2 * ρ t) =
        (1 / 2 : ℝ) * ∫ t in Ioi (0 : ℝ), t ^ 2 * Real.exp (-1 * t) by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
            simp only [ρ, abs_of_pos (mem_Ioi.mp ht), neg_one_mul]; ring,
      (sq_mul_exp_neg_mul_Ioi_zero one_pos).2]; norm_num
  · rw [integral_even_eq_two_mul_Ioi (fun t ↦ by rw [hρ_even t]; ring) hint4,
      show (∫ t in Ioi (0 : ℝ), t ^ 4 * ρ t) =
        (1 / 2 : ℝ) * ∫ t in Ioi (0 : ℝ), t ^ 4 * Real.exp (-1 * t) by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
            simp only [ρ, abs_of_pos (mem_Ioi.mp ht), neg_one_mul]; ring,
      (pow_four_mul_exp_neg_mul_Ioi_zero one_pos).2]; norm_num

/-- The two-sided Laplace measure `(1 / 2) exp(-|t|) dt` on `ℝ` is a log-concave probability
measure. -/
theorem isLogConcaveMeasure_laplace :
    IsLogConcaveMeasure
      (volume.withDensity (fun t : ℝ ↦ ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-|t|)))) := by
  obtain ⟨hdom, hval0, _, _⟩ := integrable_and_moments_laplace
  have hprob : IsProbabilityMeasure
      (volume.withDensity (fun t : ℝ ↦ ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-|t|)))) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hdom (ae_of_all _ fun _ ↦ by positivity),
      hval0, ENNReal.ofReal_one]⟩
  have hlc : TauCeti.LogConcave
      (fun t : ℝ ↦ ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-|t|))) := by
    rw [show (fun t : ℝ ↦ ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-|t|))) =
        (fun _ : ℝ ↦ ENNReal.ofReal (1 / 2)) * (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-|t|))) by
          ext t; rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by norm_num)]]
    refine (TauCeti.logConcave_const _).mul (TauCeti.logConcave_ofReal_exp_iff.mpr
      ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩)
    simp only [smul_eq_mul]
    have habs := (abs_add_le (a * x) (b * y)).trans_eq
      (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    linarith
  exact (isLogConcaveMeasure_def _).mpr ⟨hprob,
    fun t ↦ ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-|t|)), by fun_prop, hlc, rfl⟩

/-- The two-sided Laplace measure `(1 / 2) exp(-|t|) dt` on `ℝ` is symmetric under negation. -/
theorem map_neg_laplace :
    (volume.withDensity (fun t : ℝ ↦ ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-|t|)))).map
      Neg.neg =
    volume.withDensity (fun t : ℝ ↦ ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-|t|))) := by
  rw [map_neg_withDensity_real]; congr 1; ext t; simp

/-- **Sharpness of the constant `6`**: the two-sided Laplace measure
`μ = (1 / 2) exp(-|t|) dt` on `ℝ` is a symmetric log-concave probability measure with second moment
`∫ t, t ^ 2 ∂μ = 2`, fourth moment `∫ t, t ^ 4 ∂μ = 24`, and exact equality
`∫ t, t ^ 4 ∂μ = 6 * (∫ t, t ^ 2 ∂μ) ^ 2`. -/
theorem integral_pow_four_eq_six_mul_sq_laplace :
    let μ : Measure ℝ :=
      volume.withDensity (fun t : ℝ ↦ ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-|t|)))
    IsLogConcaveMeasure μ ∧ μ.map Neg.neg = μ ∧
      (∫ t : ℝ, t ^ 2 ∂μ = 2) ∧ (∫ t : ℝ, t ^ 4 ∂μ = 24) ∧
      ∫ t : ℝ, t ^ 4 ∂μ = 6 * (∫ t : ℝ, t ^ 2 ∂μ) ^ 2 := by
  intro μ
  obtain ⟨_, _, hval2, hval4⟩ := integrable_and_moments_laplace
  have hf_meas : Measurable (fun t : ℝ ↦ ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-|t|))) := by
    fun_prop
  have hmom (k : ℕ) : ∫ t : ℝ, t ^ k ∂μ =
      ∫ t : ℝ, t ^ k * ((1 / 2 : ℝ) * Real.exp (-|t|)) := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hf_meas.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm])
  have hm2 : ∫ t : ℝ, t ^ 2 ∂μ = 2 := (hmom 2).trans hval2
  have hm4 : ∫ t : ℝ, t ^ 4 ∂μ = 24 := (hmom 4).trans hval4
  refine ⟨isLogConcaveMeasure_laplace, map_neg_laplace, hm2, hm4, ?_⟩
  rw [hm4, hm2]; norm_num

/-- The compactly supported symmetric bimodal probability density
`f(t) = (9 / 20) * 1_{[1, 2]}(|t|) + (1 / 200) * 1_{(2, 12]}(|t|)` on `ℝ`. -/
noncomputable def bimodalStepDensity (t : ℝ) : ℝ :=
  (9 / 20 : ℝ) * (Set.Icc (1 : ℝ) 2).indicator 1 |t| +
    (1 / 200 : ℝ) * (Set.Ioc (2 : ℝ) 12).indicator 1 |t|

theorem bimodalStepDensity_def (t : ℝ) :
    bimodalStepDensity t =
      (9 / 20 : ℝ) * (Set.Icc (1 : ℝ) 2).indicator 1 |t| +
        (1 / 200 : ℝ) * (Set.Ioc (2 : ℝ) 12).indicator 1 |t| := by rfl

@[simp, grind =]
theorem bimodalStepDensity_neg (t : ℝ) :
    bimodalStepDensity (-t) = bimodalStepDensity t := by
  simp [bimodalStepDensity]

@[simp]
theorem bimodalStepDensity_zero : bimodalStepDensity 0 = 0 := by
  norm_num [bimodalStepDensity]

/-- The bimodal step density `PaperLib.MeasureTheory.bimodalStepDensity` is everywhere
nonnegative. -/
theorem bimodalStepDensity_nonneg (t : ℝ) : 0 ≤ bimodalStepDensity t :=
  add_nonneg (mul_nonneg (by norm_num) (indicator_nonneg (fun _ _ ↦ zero_le_one) |t|))
    (mul_nonneg (by norm_num) (indicator_nonneg (fun _ _ ↦ zero_le_one) |t|))

/-- The bimodal step density `PaperLib.MeasureTheory.bimodalStepDensity` is Borel measurable. -/
theorem measurable_bimodalStepDensity : Measurable bimodalStepDensity :=
  (measurable_const.mul
    ((measurable_const.indicator measurableSet_Icc).comp continuous_abs.measurable)).add
    (measurable_const.mul
      ((measurable_const.indicator measurableSet_Ioc).comp continuous_abs.measurable))

/-- The bimodal step density `PaperLib.MeasureTheory.bimodalStepDensity` has compact support
(contained in `[-12, 12]`). -/
theorem hasCompactSupport_bimodalStepDensity : HasCompactSupport bimodalStepDensity := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (-12 : ℝ)) (b := 12)) fun t ht ↦ ?_
  have habs : 12 < |t| := by
    rw [mem_Icc, not_and_or] at ht
    rcases ht with hlt | hgt
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have h1 : |t| ∉ Icc (1 : ℝ) 2 := fun h ↦ by linarith [h.2]
  have h2 : |t| ∉ Ioc (2 : ℝ) 12 := fun h ↦ by linarith [h.2]
  simp [bimodalStepDensity, indicator_of_notMem h1, indicator_of_notMem h2]

/-- The symmetric bimodal probability measure on `ℝ` with Lebesgue density
`PaperLib.MeasureTheory.bimodalStepDensity`. -/
noncomputable def bimodalStepMeasure : Measure ℝ :=
  volume.withDensity (fun t ↦ ENNReal.ofReal (bimodalStepDensity t))

theorem bimodalStepMeasure_def :
    bimodalStepMeasure =
      volume.withDensity (fun t ↦ ENNReal.ofReal (bimodalStepDensity t)) := by rfl

private lemma setIntegral_Ioi_pow_mul_indicator_of_subset (k : ℕ) {s : Set ℝ}
    (hs : MeasurableSet s) (hsub : s ⊆ Ioi 0) {a b : ℝ} (hs_bdd : s ⊆ Icc a b) :
    IntegrableOn (fun t : ℝ ↦ t ^ k * s.indicator 1 t) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t ^ k * s.indicator 1 t = ∫ t in s, t ^ k := by
  have heq : (fun t : ℝ ↦ t ^ k * s.indicator 1 t) = s.indicator (fun t ↦ t ^ k) := by
    ext t; by_cases ht : t ∈ s <;> simp [ht]
  rw [heq]
  have hint : Integrable (s.indicator (fun t : ℝ ↦ t ^ k)) volume :=
    (integrable_indicator_iff hs).mpr
      (((continuous_id.pow k).continuousOn.integrableOn_Icc).mono_set hs_bdd)
  refine ⟨hint.integrableOn, ?_⟩
  rw [setIntegral_indicator hs, inter_eq_right.mpr hsub]

private lemma even_moment_bimodalStepDensity (m : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ (2 * m) * bimodalStepDensity t) volume ∧
      ∫ t : ℝ, t ^ (2 * m) * bimodalStepDensity t =
        2 * ((9 / 20 : ℝ) * ((2 ^ (2 * m + 1) - 1 ^ (2 * m + 1)) / ((2 * m : ℕ) + 1 : ℝ)) +
          (1 / 200 : ℝ) * ((12 ^ (2 * m + 1) - 2 ^ (2 * m + 1)) / ((2 * m : ℕ) + 1 : ℝ))) := by
  have h1 := setIntegral_Ioi_pow_mul_indicator_of_subset (2 * m) measurableSet_Icc
    (fun t ht ↦ lt_of_lt_of_le zero_lt_one ht.1) (Subset.refl (Icc (1 : ℝ) 2))
  have h2 := setIntegral_Ioi_pow_mul_indicator_of_subset (2 * m) measurableSet_Ioc
    (fun t ht ↦ lt_trans (by norm_num : (0 : ℝ) < 2) ht.1) (Ioc_subset_Icc_self (a := 2) (b := 12))
  have hcongr : ∀ t ∈ Ioi (0 : ℝ), t ^ (2 * m) * bimodalStepDensity t =
      (9 / 20 : ℝ) * (t ^ (2 * m) * (Icc (1 : ℝ) 2).indicator 1 t) +
        (1 / 200 : ℝ) * (t ^ (2 * m) * (Ioc (2 : ℝ) 12).indicator 1 t) := fun t ht ↦ by
    simp only [bimodalStepDensity, abs_of_pos (mem_Ioi.mp ht)]; ring
  have hpos_int : IntegrableOn (fun t : ℝ ↦ t ^ (2 * m) * bimodalStepDensity t) (Ioi 0) :=
    ((h1.1.const_mul (9 / 20)).add (h2.1.const_mul (1 / 200))).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ (hcongr t ht).symm)
  have heven : ∀ t : ℝ, (-t) ^ (2 * m) * bimodalStepDensity (-t) =
      t ^ (2 * m) * bimodalStepDensity t := fun t ↦ by
    rw [pow_mul, pow_mul, neg_sq, bimodalStepDensity_neg]
  have hint : Integrable (fun t : ℝ ↦ t ^ (2 * m) * bimodalStepDensity t) volume :=
    integrable_of_even_of_integrableOn_Ioi heven hpos_int
  refine ⟨hint, ?_⟩
  rw [integral_even_eq_two_mul_Ioi heven hint,
    setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_add (h1.1.const_mul (9 / 20)) (h2.1.const_mul (1 / 200)),
    integral_const_mul, integral_const_mul, h1.2, h2.2,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
    ← intervalIntegral.integral_of_le (by norm_num : (2 : ℝ) ≤ 12), integral_pow, integral_pow]

/-- Exact second Lebesgue moment `∫ t, t ^ 2 * bimodalStepDensity t = 47 / 6`. -/
theorem integral_sq_mul_bimodalStepDensity :
    ∫ t : ℝ, t ^ 2 * bimodalStepDensity t = 47 / 6 := by
  have h := (even_moment_bimodalStepDensity 1).2
  norm_num at h ⊢
  exact h

/-- Exact fourth Lebesgue moment `∫ t, t ^ 4 * bimodalStepDensity t = 25159 / 50`. -/
theorem integral_pow_four_mul_bimodalStepDensity :
    ∫ t : ℝ, t ^ 4 * bimodalStepDensity t = 25159 / 50 := by
  have h := (even_moment_bimodalStepDensity 2).2
  norm_num at h ⊢
  exact h

/-- **Exact moments and fourth-moment inequality failure for the symmetric bimodal step density**:
`bimodalStepDensity` integrates to `1`, and `bimodalStepMeasure` is a symmetric non-log-concave
probability measure on `ℝ` with `∫ t, t ^ 2 ∂bimodalStepMeasure = 47 / 6`,
`∫ t, t ^ 4 ∂bimodalStepMeasure = 25159 / 50`, and
`6 * (∫ t, t ^ 2 ∂bimodalStepMeasure) ^ 2 = 2209 / 6 < ∫ t, t ^ 4 ∂bimodalStepMeasure`. -/
theorem bimodalStepMeasure_moments_and_fourth_moment_gt :
    (∫ t : ℝ, bimodalStepDensity t = 1) ∧
      IsProbabilityMeasure bimodalStepMeasure ∧
      bimodalStepMeasure.map Neg.neg = bimodalStepMeasure ∧
      ¬ IsLogConcaveMeasure bimodalStepMeasure ∧
      (∫ t : ℝ, t ^ 2 ∂bimodalStepMeasure = 47 / 6) ∧
      (∫ t : ℝ, t ^ 4 ∂bimodalStepMeasure = 25159 / 50) ∧
      6 * (∫ t : ℝ, t ^ 2 ∂bimodalStepMeasure) ^ 2 = 2209 / 6 ∧
      6 * (∫ t : ℝ, t ^ 2 ∂bimodalStepMeasure) ^ 2 < ∫ t : ℝ, t ^ 4 ∂bimodalStepMeasure := by
  have h0 := even_moment_bimodalStepDensity 0
  simp only [Nat.mul_zero, pow_zero, one_mul] at h0
  have hint0 : ∫ t : ℝ, bimodalStepDensity t = 1 := by norm_num at h0; exact h0.2
  have hprob : IsProbabilityMeasure bimodalStepMeasure :=
    ⟨by rw [bimodalStepMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal h0.1 (ae_of_all _ bimodalStepDensity_nonneg),
      hint0, ENNReal.ofReal_one]⟩
  have hsym : bimodalStepMeasure.map Neg.neg = bimodalStepMeasure := by
    rw [bimodalStepMeasure, map_neg_withDensity_real]
    congr 1; ext t; rw [bimodalStepDensity_neg]
  have hf_meas : Measurable (fun t ↦ ENNReal.ofReal (bimodalStepDensity t)) :=
    measurable_bimodalStepDensity.ennreal_ofReal
  have hmom_μ (k : ℕ) :
      ∫ t : ℝ, t ^ k ∂bimodalStepMeasure = ∫ t : ℝ, t ^ k * bimodalStepDensity t := by
    rw [bimodalStepMeasure, integral_withDensity_eq_integral_toReal_smul₀ hf_meas.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by
      dsimp only
      rw [ENNReal.toReal_ofReal (bimodalStepDensity_nonneg t), smul_eq_mul, mul_comm])
  have hm2 : ∫ t : ℝ, t ^ 2 ∂bimodalStepMeasure = 47 / 6 :=
    (hmom_μ 2).trans integral_sq_mul_bimodalStepDensity
  have hm4 : ∫ t : ℝ, t ^ 4 ∂bimodalStepMeasure = 25159 / 50 :=
    (hmom_μ 4).trans integral_pow_four_mul_bimodalStepDensity
  have hsix : 6 * (∫ t : ℝ, t ^ 2 ∂bimodalStepMeasure) ^ 2 = 2209 / 6 := by
    rw [hm2]; norm_num
  have hgt : 6 * (∫ t : ℝ, t ^ 2 ∂bimodalStepMeasure) ^ 2 < ∫ t : ℝ, t ^ 4 ∂bimodalStepMeasure := by
    rw [hsix, hm4]; norm_num
  exact ⟨hint0, hprob, hsym,
    fun hlc ↦ hgt.not_ge (IsLogConcaveMeasure.integral_pow_four_le_six_mul_sq hlc hsym),
    hm2, hm4, hsix, hgt⟩

/-- **Necessity of log-concavity**: there exists a measurable, nonnegative, even probability
density `ρ : ℝ → ℝ` whose weighted Lebesgue measure `μ = volume.withDensity (ENNReal.ofReal ∘ ρ)`
is symmetric under negation yet satisfies `6 * (∫ t, t ^ 2 ∂μ) ^ 2 < ∫ t, t ^ 4 ∂μ`. -/
theorem exists_symmetric_probabilityDensity_pow_four_gt_six_mul_sq :
    ∃ ρ : ℝ → ℝ, Measurable ρ ∧ (∀ t : ℝ, 0 ≤ ρ t) ∧ (∀ t : ℝ, ρ (-t) = ρ t) ∧
      IsProbabilityMeasure (volume.withDensity (ENNReal.ofReal ∘ ρ)) ∧
      (volume.withDensity (ENNReal.ofReal ∘ ρ)).map Neg.neg =
        volume.withDensity (ENNReal.ofReal ∘ ρ) ∧
      ¬ IsLogConcaveMeasure (volume.withDensity (ENNReal.ofReal ∘ ρ)) ∧
      6 * (∫ t : ℝ, t ^ 2 ∂(volume.withDensity (ENNReal.ofReal ∘ ρ))) ^ 2 <
        ∫ t : ℝ, t ^ 4 ∂(volume.withDensity (ENNReal.ofReal ∘ ρ)) := by
  obtain ⟨_, hprob, hsym, hnlc, _, _, _, hgt⟩ := bimodalStepMeasure_moments_and_fourth_moment_gt
  exact ⟨bimodalStepDensity, measurable_bimodalStepDensity, bimodalStepDensity_nonneg,
    bimodalStepDensity_neg, hprob, hsym, hnlc, hgt⟩

end SharpnessWitnesses

end PaperLib.MeasureTheory

namespace PaperLib.Convex

open _root_.Convex

/-- **Coordinate fourth-moment bound on isotropic unconditional convex bodies**: for any
unconditional full-dimensional convex body `K ⊆ EuclideanSpace ℝ (Fin n)` in isotropic position and
every coordinate index `i : Fin n`,
`∫ x, (x i) ^ 4 ∂(uniformBodyMeasure K) ≤ 6 * (isotropicConstant K) ^ 4`. -/
theorem IsUnconditional.integral_uniformBodyMeasure_coord_pow_four_le_six_mul {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K) (hunc : IsUnconditional K)
    (hiso : IsIsotropic K) (i : Fin n) :
    ∫ x, (x i) ^ 4 ∂(uniformBodyMeasure K) ≤ 6 * (isotropicConstant K) ^ 4 := by
  have hlc : IsLogConcaveMeasure (uniformBodyMeasure K) :=
    isLogConcaveMeasure_uniformBodyMeasure hK.convex hK.isCompact hK.nonempty_interior
  let ε : Fin n → Bool := fun k ↦ decide (k = i)
  have hmp := hunc.measurePreserving_signFlip_uniformBodyMeasure ε
  have hproj_meas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
    (EuclideanSpace.proj i).continuous.measurable
  have hsym_i : ((uniformBodyMeasure K).map (fun x : EuclideanSpace ℝ (Fin n) ↦ x i)).map
      Neg.neg = (uniformBodyMeasure K).map (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) := by
    rw [Measure.map_map measurable_neg hproj_meas,
      show (Neg.neg ∘ fun x : EuclideanSpace ℝ (Fin n) ↦ x i) =
        (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ∘ PaperLib.EuclideanSpace.signFlip ε by
          ext x; simp [ε],
      ← Measure.map_map hproj_meas (PaperLib.EuclideanSpace.signFlip ε).continuous.measurable,
      hmp.map_eq]
  exact (PaperLib.MeasureTheory.IsLogConcaveMeasure.integral_coord_pow_four_le_six_mul_sq
      hlc i hsym_i).trans_eq
    (by
      rw [IsIsotropic.integral_uniformBodyMeasure_coord_sq_eq_isotropicConstant_sq
        hK.isCompact hiso i]
      ring)

end PaperLib.Convex

end
