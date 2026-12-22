/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SakhanenkoQuantile.LocalClt
public import PaperLib.Probability.SakhanenkoQuantile.CondDensity

/-!
# Smoothness Closure and Marginal Density Identification for Sakhanenko Sums

This module proves monotonicity in the smoothness parameter `mu` and `Fin.append` closure for
`ProbabilityTheory.IsSakhanenkoSum` and `ProbabilityTheory.IsSmoothSakhanenkoSum`, together with
the convolution formula, continuity, and Fourier-inversion identification of
`ProbabilityTheory.smoothMargDensity` for two independent smooth Sakhanenko sums.

## Main declarations

* `ProbabilityTheory.IsSmoothSakhanenkoSum.mono_mu`: monotonicity of `IsSmoothSakhanenkoSum` in
  `mu`.
* `ProbabilityTheory.IsSakhanenkoSum.append`: closure of `IsSakhanenkoSum` under `Fin.append`.
* `ProbabilityTheory.finsetSumLaw_append`: convolution law of `finsetSumLaw (Fin.append μ₁ μ₂)`.
* `ProbabilityTheory.IsSmoothSakhanenkoSum.append`: closure of `IsSmoothSakhanenkoSum` under
  `Fin.append` with smoothness constant `2 * (mu₁ + mu₂)`.
* `ProbabilityTheory.smoothMargDensity_eq_integral_conv`: convolution integral representation of
  `smoothMargDensity`.
* `ProbabilityTheory.continuous_smoothMargDensity`: continuity of `smoothMargDensity`.
* `ProbabilityTheory.smoothMargDensity_eq_charFunDensity`: equality of `smoothMargDensity` with
  `(finsetSumLaw (Fin.append μ₁ μ₂)).charFunDensity`.

## References

* Ion Grama, Michael Nussbaum, *A functional Hungarian construction for sums of independent
  random variables*, arXiv:2412.15043 (2002) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Smoothness Monotonicity and Append Closure -/

section AppendClosure

/-- Monotonicity of `IsSmoothSakhanenkoSum` in the smoothness parameter `mu`. -/
theorem IsSmoothSakhanenkoSum.mono_mu {n : ℕ} {μ : Fin n → Measure ℝ} {lam mu mu' : ℝ}
    (h : IsSmoothSakhanenkoSum μ lam mu) (hle : mu ≤ mu') :
    IsSmoothSakhanenkoSum μ lam mu' := by
  obtain ⟨hs, hmu, hcf⟩ := (isSmoothSakhanenkoSum_def _ _ _).mp h
  refine (isSmoothSakhanenkoSum_def _ _ _).mpr ⟨hs, lt_of_lt_of_le hmu hle, fun ε hε h_t hh ↦ ?_⟩
  have hden : 0 ≤ ε * ∫ x, x ^ 2 ∂finsetSumLaw μ :=
    mul_nonneg hε.1.le hs.integral_sq_finsetSumLaw_pos.le
  exact (hcf ε hε h_t hh).trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hle hden))

private lemma isProbabilityMeasure_append {n₁ n₂ : ℕ} (μ₁ : Fin n₁ → Measure ℝ)
    (μ₂ : Fin n₂ → Measure ℝ) [∀ i, IsProbabilityMeasure (μ₁ i)]
    [∀ j, IsProbabilityMeasure (μ₂ j)] :
    ∀ k : Fin (n₁ + n₂), IsProbabilityMeasure (Fin.append μ₁ μ₂ k) :=
  Fin.addCases
    (fun i ↦ by simpa only [Fin.append_left] using (inferInstance : IsProbabilityMeasure (μ₁ i)))
    (fun j ↦ by simpa only [Fin.append_right] using (inferInstance : IsProbabilityMeasure (μ₂ j)))

/-- Concatenating two independent Sakhanenko sum families preserves `IsSakhanenkoSum`. -/
theorem IsSakhanenkoSum.append {n₁ n₂ : ℕ} {μ₁ : Fin n₁ → Measure ℝ}
    {μ₂ : Fin n₂ → Measure ℝ} {lam : ℝ}
    (h₁ : IsSakhanenkoSum μ₁ lam) (h₂ : IsSakhanenkoSum μ₂ lam) :
    IsSakhanenkoSum (Fin.append μ₁ μ₂) lam :=
  (isSakhanenkoSum_def _ _).mpr ⟨h₁.lam_pos, Nat.add_pos_left h₁.n_pos n₂,
    Fin.addCases (fun i ↦ by simpa only [Fin.append_left] using h₁.cond i)
      (fun j ↦ by simpa only [Fin.append_right] using h₂.cond j)⟩

private lemma charFun_finsetSumLaw_eq_prod {n : ℕ} (ρ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ρ i)] (t : ℝ) :
    charFun (finsetSumLaw ρ) t = ∏ i : Fin n, charFun (ρ i) t := by
  have hsum : Measurable (fun x : Fin n → ℝ ↦ ∑ i : Fin n, x i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  rw [finsetSumLaw_def, charFun_apply_real, integral_map hsum.aemeasurable (by fun_prop)]
  have hprod : (fun x : Fin n → ℝ ↦
      Complex.exp ((t : ℂ) * ((∑ i : Fin n, x i : ℝ) : ℂ) * Complex.I)) =
      fun x ↦ ∏ i : Fin n, Complex.exp ((t : ℂ) * (x i : ℂ) * Complex.I) := by
    ext x; rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]
  rw [hprod, integral_fintype_prod_eq_prod (μ := ρ)
    (f := fun (_ : Fin n) (y : ℝ) ↦ Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I))]
  exact Finset.prod_congr rfl fun i _ ↦ (charFun_apply_real t).symm

/-- The sum law of `Fin.append μ₁ μ₂` equals the convolution pushforward of `finsetSumLaw μ₁`
and `finsetSumLaw μ₂`. -/
theorem finsetSumLaw_append {n₁ n₂ : ℕ} (μ₁ : Fin n₁ → Measure ℝ) (μ₂ : Fin n₂ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ₁ i)] [∀ j, IsProbabilityMeasure (μ₂ j)] :
    finsetSumLaw (Fin.append μ₁ μ₂) =
      ((finsetSumLaw μ₁).prod (finsetSumLaw μ₂)).map (fun p : ℝ × ℝ ↦ p.1 + p.2) := by
  have _ := isProbabilityMeasure_append μ₁ μ₂
  have _ : IsProbabilityMeasure (finsetSumLaw (Fin.append μ₁ μ₂)) := inferInstance
  have hadd : AEMeasurable (fun p : ℝ × ℝ ↦ p.1 + p.2)
      ((finsetSumLaw μ₁).prod (finsetSumLaw μ₂)) :=
    (measurable_fst.add measurable_snd).aemeasurable
  have _ : IsProbabilityMeasure
      (((finsetSumLaw μ₁).prod (finsetSumLaw μ₂)).map (fun p : ℝ × ℝ ↦ p.1 + p.2)) :=
    (Measure.isProbabilityMeasure_map_iff hadd).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have hcf_lhs : charFun (finsetSumLaw (Fin.append μ₁ μ₂)) t =
      charFun (finsetSumLaw μ₁) t * charFun (finsetSumLaw μ₂) t := by
    rw [charFun_finsetSumLaw_eq_prod, Fin.prod_univ_add]
    simp_rw [Fin.append_left, Fin.append_right, ← charFun_finsetSumLaw_eq_prod]
  let e : ℝ → ℂ := fun x ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)
  have hcf_rhs : charFun (((finsetSumLaw μ₁).prod (finsetSumLaw μ₂)).map
      (fun p : ℝ × ℝ ↦ p.1 + p.2)) t =
      charFun (finsetSumLaw μ₁) t * charFun (finsetSumLaw μ₂) t := by
    rw [charFun_apply_real, integral_map hadd (by fun_prop : Continuous e).aestronglyMeasurable]
    have hprod : (fun p : ℝ × ℝ ↦ e (p.1 + p.2)) = fun p ↦ e p.1 * e p.2 := by
      ext p; dsimp only [e]; push_cast; rw [← Complex.exp_add]; congr 1; ring
    rw [hprod, integral_prod_mul (f := e) (g := e), charFun_apply_real, charFun_apply_real]
  rw [hcf_lhs, hcf_rhs]

/-- Concatenating two independent smooth Sakhanenko sum families preserves `IsSmoothSakhanenkoSum`
with smoothness constant `2 * (mu₁ + mu₂)`. -/
theorem IsSmoothSakhanenkoSum.append {n₁ n₂ : ℕ} {μ₁ : Fin n₁ → Measure ℝ}
    {μ₂ : Fin n₂ → Measure ℝ} {lam mu₁ mu₂ : ℝ}
    (h₁ : IsSmoothSakhanenkoSum μ₁ lam mu₁) (h₂ : IsSmoothSakhanenkoSum μ₂ lam mu₂) :
    IsSmoothSakhanenkoSum (Fin.append μ₁ μ₂) lam (2 * (mu₁ + mu₂)) := by
  obtain ⟨hs₁, hmu₁, _⟩ := (isSmoothSakhanenkoSum_def _ _ _).mp h₁
  obtain ⟨hs₂, hmu₂, _⟩ := (isSmoothSakhanenkoSum_def _ _ _).mp h₂
  have hs := hs₁.append hs₂
  have _ := hs₁.isProbabilityMeasure_coord; have _ := hs₂.isProbabilityMeasure_coord
  have _ := hs.isProbabilityMeasure_coord
  refine (isSmoothSakhanenkoSum_def _ _ _).mpr ⟨hs, by positivity, fun ε hε h hh ↦ ?_⟩
  have hle_lam : |h| ≤ lam := hh.trans hε.2.le
  have _ (i : Fin n₁) := isProbabilityMeasure_tilted ((hs₁.cond i).integrable_exp_mul hle_lam)
  have _ (j : Fin n₂) := isProbabilityMeasure_tilted ((hs₂.cond j).integrable_exp_mul hle_lam)
  have _ (k : Fin (n₁ + n₂)) := isProbabilityMeasure_tilted ((hs.cond k).integrable_exp_mul hle_lam)
  have _ := isProbabilityMeasure_tilted (hs₁.integrable_exp_mul_finsetSumLaw hle_lam)
  have _ := isProbabilityMeasure_tilted (hs₂.integrable_exp_mul_finsetSumLaw hle_lam)
  have hcf_prod : ∀ t : ℝ,
      charFun ((finsetSumLaw (Fin.append μ₁ μ₂)).tilted (h * ·)) t =
        charFun ((finsetSumLaw μ₁).tilted (h * ·)) t *
          charFun ((finsetSumLaw μ₂).tilted (h * ·)) t := fun t ↦ by
    rw [tilted_finsetSumLaw hs hle_lam, tilted_finsetSumLaw hs₁ hle_lam,
      tilted_finsetSumLaw hs₂ hle_lam, charFun_finsetSumLaw_eq_prod, Fin.prod_univ_add]
    simp_rw [Fin.append_left, Fin.append_right, ← charFun_finsetSumLaw_eq_prod]
  have hB1 := hs₁.integral_sq_finsetSumLaw_pos; have hB2 := hs₂.integral_sq_finsetSumLaw_pos
  have hB_eq : ∫ x, x ^ 2 ∂finsetSumLaw (Fin.append μ₁ μ₂) =
      (∫ x, x ^ 2 ∂finsetSumLaw μ₁) + ∫ x, x ^ 2 ∂finsetSumLaw μ₂ := by
    rw [hs.integral_sq_finsetSumLaw, Fin.sum_univ_add, hs₁.integral_sq_finsetSumLaw,
      hs₂.integral_sq_finsetSumLaw]; simp_rw [Fin.append_left, Fin.append_right]
  have hnorm_le : ∀ a b : ℂ, ‖b‖ ≤ 1 → ‖a * b‖ₑ ≤ ‖a‖ₑ := fun a b hb ↦ by
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal
      ((norm_mul a b).symm ▸ mul_le_of_le_one_right (norm_nonneg _) hb)
  have hnorm_le' : ∀ a b : ℂ, ‖a‖ ≤ 1 → ‖a * b‖ₑ ≤ ‖b‖ₑ := fun a b ha ↦
    mul_comm a b ▸ hnorm_le b a ha
  have hle_side : ∀ {m : ℕ} {ρ : Fin m → Measure ℝ} {m_s : ℝ},
      IsSmoothSakhanenkoSum ρ lam m_s →
      (∀ t : ℝ, ‖charFun ((finsetSumLaw (Fin.append μ₁ μ₂)).tilted (h * ·)) t‖ₑ ≤
        ‖charFun ((finsetSumLaw ρ).tilted (h * ·)) t‖ₑ) →
      (∫ x, x ^ 2 ∂finsetSumLaw μ₁) + ∫ x, x ^ 2 ∂finsetSumLaw μ₂ ≤
        2 * ∫ x, x ^ 2 ∂finsetSumLaw ρ →
      m_s ≤ mu₁ + mu₂ →
      ∫⁻ t in {t : ℝ | ε < |t|},
          ‖charFun ((finsetSumLaw (Fin.append μ₁ μ₂)).tilted (h * ·)) t‖ₑ ≤
        ENNReal.ofReal (2 * (mu₁ + mu₂) /
          (ε * ((∫ x, x ^ 2 ∂finsetSumLaw μ₁) + ∫ x, x ^ 2 ∂finsetSumLaw μ₂))) := by
    intro m ρ m_s hρ hdom h2B hmm
    obtain ⟨hsρ, _, hcfρ⟩ := (isSmoothSakhanenkoSum_def _ _ _).mp hρ
    have hBs := hsρ.integral_sq_finsetSumLaw_pos
    refine (setLIntegral_mono_ae' (measurableSet_lt measurable_const continuous_abs.measurable)
      (ae_of_all _ fun t _ ↦ hdom t)).trans ((hcfρ ε hε h hh).trans (ENNReal.ofReal_le_ofReal ?_))
    calc m_s / (ε * ∫ x, x ^ 2 ∂finsetSumLaw ρ) =
          (2 * m_s) / (ε * (2 * ∫ x, x ^ 2 ∂finsetSumLaw ρ)) := by field_simp [hε.1.ne', hBs.ne']
      _ ≤ 2 * (mu₁ + mu₂) /
            (ε * ((∫ x, x ^ 2 ∂finsetSumLaw μ₁) + ∫ x, x ^ 2 ∂finsetSumLaw μ₂)) :=
          div_le_div₀ (by positivity) (by linarith) (mul_pos hε.1 (add_pos hB1 hB2))
            (mul_le_mul_of_nonneg_left h2B hε.1.le)
  rw [hB_eq]
  rcases le_total (∫ x, x ^ 2 ∂finsetSumLaw μ₂) (∫ x, x ^ 2 ∂finsetSumLaw μ₁) with hleB | hleB
  · exact hle_side h₁ (fun t ↦ (hcf_prod t).symm ▸ hnorm_le _ _ (norm_charFun_le_one t))
      (by linarith) (by linarith)
  · exact hle_side h₂ (fun t ↦ (hcf_prod t).symm ▸ hnorm_le' _ _ (norm_charFun_le_one t))
      (by linarith) (by linarith)

end AppendClosure

/-! ### Continuity and Density Identification for `smoothMargDensity` -/

section SmoothMargDensity

/-- Convolution representation of `smoothMargDensity`: whenever `0 < α₁ + α₂`,
`smoothMargDensity ν₁ ν₂ α₁ α₂ s = ∫ u, ν₁.charFunDensity u * ν₂.charFunDensity (s - u)`. -/
theorem smoothMargDensity_eq_integral_conv (ν₁ ν₂ : Measure ℝ) {α₁ α₂ : ℝ} (hα : 0 < α₁ + α₂)
    (s : ℝ) :
    smoothMargDensity ν₁ ν₂ α₁ α₂ s =
      ∫ u : ℝ, ν₁.charFunDensity u * ν₂.charFunDensity (s - u) := by
  let g : ℝ → ℝ := fun u ↦ ν₁.charFunDensity u * ν₂.charFunDensity (s - u)
  have hrew : (fun t : ℝ ↦ smoothJointDensity ν₁ ν₂ α₁ α₂ s t) =
      fun t : ℝ ↦ (α₁ + α₂)⁻¹ * g ((α₁ + α₂)⁻¹ * t + α₁ * s / (α₁ + α₂)) := by
    ext t; rw [smoothJointDensity_def]
    have h1 : (t + α₁ * s) / (α₁ + α₂) = (α₁ + α₂)⁻¹ * t + α₁ * s / (α₁ + α₂) := by
      field_simp [hα.ne']
    have h2 : (α₂ * s - t) / (α₁ + α₂) = s - ((α₁ + α₂)⁻¹ * t + α₁ * s / (α₁ + α₂)) := by
      field_simp [hα.ne']; ring
    dsimp only [g]; rw [h1, h2, mul_assoc]
  rw [smoothMargDensity_def, hrew, integral_const_mul,
    Measure.integral_comp_mul_left (fun x : ℝ ↦ g (x + α₁ * s / (α₁ + α₂))) (α₁ + α₂)⁻¹,
    integral_add_right_eq_self g (α₁ * s / (α₁ + α₂))]
  simp only [inv_inv, smul_eq_mul]
  rw [abs_of_pos hα, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]

private lemma integrable_charFunDensity_of_integrable {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hcf : Integrable (charFun ν) volume) : Integrable ν.charFunDensity volume := by
  have h1 : (volume.withDensity fun x ↦ ENNReal.ofReal (ν.charFunDensity x)) univ = ν univ := by
    rw [← Measure.eq_withDensity_charFunDensity hcf]
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  refine ⟨Measure.continuous_charFunDensity.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ Measure.charFunDensity_nonneg), h1]
  exact measure_lt_top ν univ

/-- Continuity of `smoothMargDensity ν₁ ν₂ α₁ α₂` when `ν₁` is a finite measure,
`Integrable (charFun ν₁) volume`, and `0 < α₁ + α₂`. -/
theorem continuous_smoothMargDensity (ν₁ ν₂ : Measure ℝ) [IsFiniteMeasure ν₁]
    (hcf₁ : Integrable (charFun ν₁) volume)
    {α₁ α₂ : ℝ} (hα : 0 < α₁ + α₂) :
    Continuous (smoothMargDensity ν₁ ν₂ α₁ α₂) := by
  rw [show smoothMargDensity ν₁ ν₂ α₁ α₂ =
      fun s : ℝ ↦ ∫ u : ℝ, ν₁.charFunDensity u * ν₂.charFunDensity (s - u) from
    funext (smoothMargDensity_eq_integral_conv ν₁ ν₂ hα)]
  set M₂ : ℝ := max 0 ((2 * Real.pi)⁻¹ * ∫ u, ‖charFun ν₂ u‖)
  refine continuous_of_dominated (bound := fun u : ℝ ↦ M₂ * ν₁.charFunDensity u) ?_ ?_ ?_ ?_
  · exact fun s ↦ (Measure.continuous_charFunDensity.mul
      (Measure.continuous_charFunDensity.comp (continuous_const.sub continuous_id)))
      |>.aestronglyMeasurable
  · refine fun s ↦ ae_of_all _ fun u ↦ ?_
    have hnn1 := Measure.charFunDensity_nonneg (μ := ν₁) u
    rw [Real.norm_of_nonneg (mul_nonneg hnn1 (Measure.charFunDensity_nonneg (s - u)))]
    exact (mul_le_mul_of_nonneg_left
      ((Measure.charFunDensity_le ν₂ _).trans (le_max_right _ _)) hnn1).trans_eq (mul_comm _ _)
  · exact (integrable_charFunDensity_of_integrable hcf₁).const_mul M₂
  · exact ae_of_all _ fun u ↦ continuous_const.mul
      (Measure.continuous_charFunDensity.comp (continuous_id.sub continuous_const))

/-- Pointwise identification of `smoothMargDensity` for two independent smooth Sakhanenko sums
with the Fourier-inversion density of the concatenated sum `finsetSumLaw (Fin.append μ₁ μ₂)`. -/
theorem smoothMargDensity_eq_charFunDensity {n₁ n₂ : ℕ} {μ₁ : Fin n₁ → Measure ℝ}
    {μ₂ : Fin n₂ → Measure ℝ} {lam mu₁ mu₂ : ℝ}
    (h₁ : IsSmoothSakhanenkoSum μ₁ lam mu₁) (h₂ : IsSmoothSakhanenkoSum μ₂ lam mu₂)
    {α₁ α₂ : ℝ} (hα : 0 < α₁ + α₂) (s : ℝ) :
    smoothMargDensity (finsetSumLaw μ₁) (finsetSumLaw μ₂) α₁ α₂ s =
      (finsetSumLaw (Fin.append μ₁ μ₂)).charFunDensity s := by
  let ν₁ := finsetSumLaw μ₁; let ν₂ := finsetSumLaw μ₂
  let ν := finsetSumLaw (Fin.append μ₁ μ₂)
  have _ := h₁.1.isProbabilityMeasure_coord; have _ := h₂.1.isProbabilityMeasure_coord
  have _ := h₁.1.isProbabilityMeasure_sum; have _ := h₂.1.isProbabilityMeasure_sum
  have _ := (h₁.append h₂).1.isProbabilityMeasure_sum
  have hcf₁ := h₁.integrable_charFun_finsetSumLaw; have hcf₂ := h₂.integrable_charFun_finsetSumLaw
  have hwd₁ : ν = volume.withDensity fun x : ℝ ↦
      ENNReal.ofReal (smoothMargDensity ν₁ ν₂ α₁ α₂ x) := by
    rw [show ν = ((ν₁.prod ν₂).map (fun p : ℝ × ℝ ↦ p.1 + p.2)) from finsetSumLaw_append μ₁ μ₂]
    exact map_add_prod_eq_withDensity_smoothMargDensity hcf₁ hcf₂ hα
  have hwd₂ := (h₁.append h₂).eq_withDensity_charFunDensity_finsetSumLaw
  have hlint : ∀ A : Set ℝ, MeasurableSet A → volume A < ∞ →
      ∫⁻ x in A, ENNReal.ofReal (smoothMargDensity ν₁ ν₂ α₁ α₂ x) ∂volume =
        ∫⁻ x in A, ENNReal.ofReal (ν.charFunDensity x) ∂volume := fun A hA _ ↦ by
    rw [← withDensity_apply _ hA, ← withDensity_apply _ hA, ← hwd₁, ← hwd₂]
  have hf₁ := continuous_smoothMargDensity ν₁ ν₂ hcf₁ hα
  have hf₂ : Continuous ν.charFunDensity := Measure.continuous_charFunDensity
  have hae : smoothMargDensity ν₁ ν₂ α₁ α₂ =ᵐ[volume] ν.charFunDensity := by
    filter_upwards [ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      hf₁.measurable.ennreal_ofReal hf₂.measurable.ennreal_ofReal hlint] with x hx
    have hto := congrArg ENNReal.toReal hx
    rwa [ENNReal.toReal_ofReal (smoothMargDensity_nonneg ν₁ ν₂ hα.le x),
      ENNReal.toReal_ofReal (Measure.charFunDensity_nonneg x)] at hto
  exact congrFun ((hf₁.ae_eq_iff_eq volume hf₂).mp hae) s

end SmoothMargDensity

end ProbabilityTheory
