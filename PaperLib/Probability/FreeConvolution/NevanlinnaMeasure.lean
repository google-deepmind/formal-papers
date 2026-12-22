module

public import PaperLib.Probability.FreeProbability.BooleanConvolution.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Nevanlinna Uniqueness, Three-Way Lebesgue Decomposition, and Vertical Boundary Recovery

This module develops three foundational measure-theoretic and complex-analytic ingredients for
analytic free probability on the upper half-plane `ℂ⁺`:

1. **Uniqueness of Nevanlinna representations and the $F$-representing measure**: canonical
   extraction and uniqueness of `(a, b, ρ)` for Pick functions on `ℂ⁺`, together with the
   $F$-representing measure `ρ_ν` of a Borel probability measure `ν` on `ℝ` and its Dirac
   rigidity criteria.
2. **Three-way Lebesgue decomposition on `ℝ`**: decomposition `μ = μ.acPart + μ.scPart + μ.ppPart`
   of a finite Borel measure on `ℝ` into pairwise mutually singular absolutely continuous,
   singular continuous, and pure point parts.
3. **Vertical boundary recovery of Cauchy transforms**: Besicovitch differentiation of the Poisson
   integral `-Im G_μ(x + i η) / π` recovering `(dμ / dλ)(x)` almost everywhere and concentrating
   `μ.singularPart volume` on the vertical blowup locus `{-Im G_μ(x + i η) → +∞}`.

## Main declarations

* `ProbabilityTheory.nevanlinna_eq_sub_cauchyTransform`: algebraic rewrite of a Nevanlinna
  representation in terms of `cauchyTransform`.
* `ProbabilityTheory.nevanlinna_shift_eq_re`, `ProbabilityTheory.nevanlinna_slope_tendsto`,
  `ProbabilityTheory.nevanlinna_unique_of_eq`: parameter recovery (`a = Re F(i)`,
  `F(i y) / (i y) → b`) and uniqueness of `(a, b, ρ)` on `ℂ⁺`.
* `ProbabilityTheory.exists_nevanlinna_of_pick`,
  `ProbabilityTheory.existsUnique_nevanlinna_of_pick`: existence and uniqueness of the Nevanlinna
  representation of a holomorphic Pick function on `ℂ⁺`.
* `ProbabilityTheory.recipShift`, `ProbabilityTheory.recipNevanlinnaMeasure`,
  `ProbabilityTheory.recipCauchyTransform_eq_nevanlinna`,
  `ProbabilityTheory.recipCauchyTransform_eq_sub_cauchyTransform`,
  `ProbabilityTheory.eq_recipNevanlinnaMeasure_of_nevanlinna`: the real shift `Re F_ν(i)` and
  unique finite $F$-representing measure `ρ_ν` of `recipCauchyTransform ν`.
* `ProbabilityTheory.recipNevanlinnaMeasure_eq_zero_iff`,
  `ProbabilityTheory.exists_im_recipCauchyTransform_eq_im_iff`: characterizations of Dirac point
  masses via `ρ_ν = 0` and equality `Im F_ν(z) = Im z` at a point of `ℂ⁺`.
* `MeasureTheory.Measure.acPart`, `MeasureTheory.Measure.scPart`, `MeasureTheory.Measure.ppPart`,
  `MeasureTheory.Measure.acPart_add_scPart_add_ppPart`: the three-way Lebesgue decomposition of a
  finite Borel measure on `ℝ`, together with atomlessness, mutual singularity, and finite singular
  support lemmas.
* `ProbabilityTheory.ae_tendsto_neg_im_cauchyTransform_div_pi`: vertical boundary limit
  `-Im G_μ(x + i η) / π → (μ.rnDeriv volume x).toReal` as `η → 0⁺` for `volume`-a.e. `x : ℝ`.
* `ProbabilityTheory.singularPart_compl_infinite_im_cauchyTransform_eq_zero`: concentration of
  `μ.singularPart volume` on `{x : ℝ | -Im G_μ(x + i η) → +∞}`.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Set Metric
open PaperLib.ProbabilityTheory
open scoped Topology ComplexConjugate ENNReal Real

/-! ### Section 1: Unique Nevanlinna Representation and F-Representing Measure -/

namespace ProbabilityTheory

private lemma nevanlinnaKernel_I (s : ℝ) : TauCeti.nevanlinnaKernel I s = I := by
  have hne : (s : ℂ) - I ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp at this
  rw [TauCeti.nevanlinnaKernel_def, div_eq_iff hne]
  calc (1 : ℂ) + (s : ℂ) * I = I * (s : ℂ) - I * I := by rw [I_mul_I]; ring
    _ = I * ((s : ℂ) - I) := by ring

private lemma norm_nevanlinnaKernel_mul_I_div_le (x : ℝ) {y : ℝ} (hy : 1 ≤ y) :
    ‖TauCeti.nevanlinnaKernel ((y : ℂ) * I) x / ((y : ℂ) * I)‖ ≤ 2 := by
  rw [TauCeti.nevanlinnaKernel_def, div_div, norm_div]
  have hypos : 0 < y := zero_lt_one.trans_le hy
  have hnum : ‖(1 : ℂ) + (x : ℂ) * ((y : ℂ) * I)‖ ≤ 1 + |x| * y :=
    (norm_add_le _ _).trans_eq (by simp [Complex.norm_real, abs_of_pos hypos])
  have hden1 : |x| ≤ ‖(x : ℂ) - (y : ℂ) * I‖ := by
    simpa using abs_re_le_norm ((x : ℂ) - (y : ℂ) * I)
  have hden2 : y ≤ ‖(x : ℂ) - (y : ℂ) * I‖ := by
    simpa [abs_of_pos hypos] using abs_im_le_norm ((x : ℂ) - (y : ℂ) * I)
  have hden_norm : ‖((x : ℂ) - (y : ℂ) * I) * ((y : ℂ) * I)‖ = ‖(x : ℂ) - (y : ℂ) * I‖ * y := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, abs_of_pos hypos]
  rw [hden_norm, div_le_iff₀ (mul_pos (hypos.trans_le hden2) hypos)]
  nlinarith

private lemma tendsto_inv_mul_I_atTop :
    Tendsto (fun y : ℝ ↦ ((y : ℂ) * I)⁻¹) atTop (𝓝 (0 : ℂ)) := by
  have hy : Tendsto (fun y : ℝ ↦ (y : ℂ)⁻¹) atTop (𝓝 (0 : ℂ)) := by
    simpa [Function.comp_def] using
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
  simpa [mul_inv, mul_comm] using hy.mul_const I⁻¹

private lemma tendsto_nevanlinnaKernel_mul_I_div (x : ℝ) :
    Tendsto (fun y : ℝ ↦ TauCeti.nevanlinnaKernel ((y : ℂ) * I) x / ((y : ℂ) * I))
      atTop (𝓝 (0 : ℂ)) := by
  have hnum : Tendsto (fun y : ℝ ↦ ((y : ℂ) * I)⁻¹ + (x : ℂ)) atTop (𝓝 (x : ℂ)) := by
    simpa [zero_add] using tendsto_inv_mul_I_atTop.add tendsto_const_nhds
  have hden_inv : Tendsto (fun y : ℝ ↦ ((x : ℂ) - (y : ℂ) * I)⁻¹) atTop (𝓝 (0 : ℂ)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [norm_inv]
    exact inv_anti₀ hy (by simpa [abs_of_pos hy] using abs_im_le_norm ((x : ℂ) - (y : ℂ) * I))
  refine (by simpa using hnum.mul hden_inv :
    Tendsto (fun y : ℝ ↦ (((y : ℂ) * I)⁻¹ + (x : ℂ)) * ((x : ℂ) - (y : ℂ) * I)⁻¹)
      atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
  have hyI : (y : ℂ) * I ≠ 0 := mul_ne_zero hy0 I_ne_zero
  have hxz : (x : ℂ) - (y : ℂ) * I ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  rw [TauCeti.nevanlinnaKernel_def]; field_simp [hy0, I_ne_zero, hyI, hxz]

private lemma tendsto_integral_nevanlinnaKernel_div_mul_I (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    Tendsto (fun y : ℝ ↦ (∫ x, TauCeti.nevanlinnaKernel ((y : ℂ) * I) x ∂ρ) / ((y : ℂ) * I))
      atTop (𝓝 (0 : ℂ)) := by
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := ρ) (fun _ ↦ (2 : ℝ))
    (Eventually.of_forall fun y ↦
      ((TauCeti.measurable_nevanlinnaKernel _).div_const _).aestronglyMeasurable)
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ hy ↦
      ae_of_all _ fun x ↦ norm_nevanlinnaKernel_mul_I_div_le x hy)
    (integrable_const 2) (ae_of_all _ tendsto_nevanlinnaKernel_mul_I_div)
  rw [integral_zero] at hlim
  exact hlim.congr fun y ↦ by rw [integral_div]

/-- Algebraic rewrite of the Nevanlinna representation in terms of the Cauchy transform:
`a + b z + ∫ (1 + s z)/(s - z) dρ(s) = a + (b + ρ(ℝ)) z - (1 + z^2) G_ρ(z)` on `ℂ⁺`. -/
theorem nevanlinna_eq_sub_cauchyTransform (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) (a b : ℝ) :
    (a : ℂ) + (b : ℂ) * z + ∫ s, TauCeti.nevanlinnaKernel z s ∂ρ =
      (a : ℂ) + ((b + ρ.real Set.univ : ℝ) : ℂ) * z - (1 + z ^ 2) * cauchyTransform ρ z := by
  have hne (s : ℝ) : (s : ℂ) - z ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith [show 0 < z.im from hz]
  have hsplit : ∫ s, TauCeti.nevanlinnaKernel z s ∂ρ =
      ∫ s, (z - (1 + z ^ 2) * (z - (s : ℂ))⁻¹) ∂ρ := by
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    rw [TauCeti.nevanlinnaKernel_eq_add_div (hne s)]
    have h1 : (1 + z ^ 2) / ((s : ℂ) - z) = -((1 + z ^ 2) * (z - (s : ℂ))⁻¹) := by
      rw [show z - (s : ℂ) = -((s : ℂ) - z) by ring, inv_neg, mul_neg, neg_neg, div_eq_mul_inv]
    rw [h1, ← sub_eq_add_neg]
  have hint_res : Integrable (fun s : ℝ ↦ (z - (s : ℂ))⁻¹) ρ :=
    (integrable_resolvent_of_im_ne_zero (μ := ρ) hz.ne').neg.congr (ae_of_all _ fun s ↦ by
      simp only [Pi.neg_apply, resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, ← inv_neg,
        neg_sub])
  rw [hsplit, integral_sub (integrable_const z) (hint_res.const_mul (1 + z ^ 2)),
    integral_const, Complex.real_smul, integral_const_mul, ← cauchyTransform_eq_integral]
  push_cast; ring

/-- In any Nevanlinna representation `F z = a + b z + ∫ nevanlinnaKernel z s ∂ρ` on `ℂ⁺`,
the real constant `a` equals `(F I).re`. -/
theorem nevanlinna_shift_eq_re {F : ℂ → ℂ} {a b : ℝ} {ρ : Measure ℝ}
    (hrep : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      F z = (a : ℂ) + (b : ℂ) * z + ∫ s, TauCeti.nevanlinnaKernel z s ∂ρ) :
    a = (F I).re := by
  have hI := hrep I (by simp [UpperHalfPlane.upperHalfPlaneSet])
  have hint : ∫ s, TauCeti.nevanlinnaKernel I s ∂ρ = (ρ.real Set.univ : ℂ) * I := by
    rw [integral_congr_ae (ae_of_all _ nevanlinnaKernel_I), integral_const, Complex.real_smul]
  rw [hint] at hI
  have hre := congrArg Complex.re hI
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at hre
  exact hre.symm

/-- In any Nevanlinna representation `F z = a + b z + ∫ nevanlinnaKernel z s ∂ρ` on `ℂ⁺`,
`F (i y) / (i y) → b` as `y → +∞`. -/
theorem nevanlinna_slope_tendsto {F : ℂ → ℂ} {a b : ℝ} {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hrep : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      F z = (a : ℂ) + (b : ℂ) * z + ∫ s, TauCeti.nevanlinnaKernel z s ∂ρ) :
    Tendsto (fun y : ℝ ↦ F ((y : ℂ) * I) / ((y : ℂ) * I)) atTop (𝓝 (b : ℂ)) := by
  have h1 : Tendsto (fun y : ℝ ↦ (a : ℂ) * ((y : ℂ) * I)⁻¹ + (b : ℂ) +
      (∫ s, TauCeti.nevanlinnaKernel ((y : ℂ) * I) s ∂ρ) / ((y : ℂ) * I))
      atTop (𝓝 (b : ℂ)) := by
    simpa using ((tendsto_const_nhds.mul tendsto_inv_mul_I_atTop).add tendsto_const_nhds).add
      (tendsto_integral_nevanlinnaKernel_div_mul_I ρ)
  refine h1.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦ ?_)
  have hyI : (y : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hy.ne') I_ne_zero
  dsimp only
  rw [hrep _ (by simpa using hy), add_div, add_div, mul_div_cancel_right₀ _ hyI,
    div_eq_mul_inv (a : ℂ)]

/-- Uniqueness of `(a, b, ρ)` in the Nevanlinna representation of a function `F` on `ℂ⁺`
with finite Borel measure `ρ`. -/
theorem nevanlinna_unique_of_eq {F : ℂ → ℂ} {a₁ b₁ a₂ b₂ : ℝ} {ρ₁ ρ₂ : Measure ℝ}
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (h₁ : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      F z = (a₁ : ℂ) + (b₁ : ℂ) * z + ∫ s, TauCeti.nevanlinnaKernel z s ∂ρ₁)
    (h₂ : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      F z = (a₂ : ℂ) + (b₂ : ℂ) * z + ∫ s, TauCeti.nevanlinnaKernel z s ∂ρ₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ ρ₁ = ρ₂ := by
  have ha : a₁ = a₂ := (nevanlinna_shift_eq_re h₁).trans (nevanlinna_shift_eq_re h₂).symm
  have hb : b₁ = b₂ := by
    exact_mod_cast tendsto_nhds_unique (nevanlinna_slope_tendsto h₁) (nevanlinna_slope_tendsto h₂)
  subst ha hb; refine ⟨rfl, rfl, ?_⟩
  have hker_eq z (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
      ∫ s, TauCeti.nevanlinnaKernel z s ∂ρ₁ = ∫ s, TauCeti.nevanlinnaKernel z s ∂ρ₂ :=
    add_left_cancel ((h₁ z hz).symm.trans (h₂ z hz))
  have hmass : ρ₁.real Set.univ = ρ₂.real Set.univ := by
    have hI := hker_eq I (by simp [UpperHalfPlane.upperHalfPlaneSet])
    have hint (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
        ∫ s, TauCeti.nevanlinnaKernel I s ∂ρ = (ρ.real Set.univ : ℂ) * I := by
      rw [integral_congr_ae (ae_of_all _ nevanlinnaKernel_I), integral_const, Complex.real_smul]
    rw [hint ρ₁, hint ρ₂] at hI; simpa using congrArg Complex.im hI
  have hG_ne_I : ∀ z : ℂ, 0 < z.im → z ≠ I → cauchyTransform ρ₁ z = cauchyTransform ρ₂ z := by
    intro z hz hzI
    have heq : (1 + z ^ 2) * cauchyTransform ρ₁ z = (1 + z ^ 2) * cauchyTransform ρ₂ z := by
      have h1 := nevanlinna_eq_sub_cauchyTransform ρ₁ hz a₁ b₁
      have h2 := nevanlinna_eq_sub_cauchyTransform ρ₂ hz a₁ b₁
      rw [hmass] at h1; linear_combination h1 - h2 - hker_eq z hz
    have h1z2 : 1 + z ^ 2 ≠ 0 := fun h0 ↦ by
      rcases mul_eq_zero.mp (by linear_combination h0 - I_mul_I : (z - I) * (z + I) = 0) with h | h
      · exact hzI (sub_eq_zero.mp h)
      · have := congrArg Complex.im h; simp at this; linarith
    exact mul_left_cancel₀ h1z2 heq
  refine Measure.ext_of_cauchyTransform fun z hz ↦ ?_
  by_cases hzI : z = I
  · subst hzI
    have hcont (ρ : Measure ℝ) [IsFiniteMeasure ρ] : ContinuousAt (cauchyTransform ρ) I :=
      (differentiableOn_cauchyTransform.differentiableAt
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (by simp))).continuousAt
    have hseq : Tendsto (fun n : ℕ ↦ ((1 + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I) atTop (𝓝 I) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (1 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa using ((Complex.continuous_ofReal.tendsto 1).comp h1).mul_const I
    have hz_im (n : ℕ) : 0 < (((1 + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I).im := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      positivity
    have hz_ne (n : ℕ) : (((1 + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I) ≠ I := fun h0 ↦ by
      have him := congrArg Complex.im h0
      rw [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] at him
      have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
    refine tendsto_nhds_unique ((hcont ρ₁).tendsto.comp hseq)
      (((hcont ρ₂).tendsto.comp hseq).congr fun n ↦ (hG_ne_I _ (hz_im n) (hz_ne n)).symm)
  · exact hG_ne_I z hz hzI

/-- **Nevanlinna representation of a Pick function**: every holomorphic function `F` on `ℂ⁺`
with nonnegative imaginary part admits `a : ℝ`, `b ≥ 0`, and a finite Borel measure `ρ` on `ℝ`
with `a = (F I).re`, `F (i y) / (i y) → b` as `y → +∞`, and
`F z = a + b z + ∫ nevanlinnaKernel z s ∂ρ` on `ℂ⁺`. -/
theorem exists_nevanlinna_of_pick {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet)
    (him : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 ≤ (F z).im) :
    ∃ (a b : ℝ) (ρ : Measure ℝ), 0 ≤ b ∧ IsFiniteMeasure ρ ∧
      a = (F I).re ∧
      Tendsto (fun y : ℝ ↦ F ((y : ℂ) * I) / ((y : ℂ) * I)) atTop (𝓝 (b : ℂ)) ∧
      ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
        F z = (a : ℂ) + (b : ℂ) * z + ∫ s, TauCeti.nevanlinnaKernel z s ∂ρ := by
  obtain ⟨ρ, b, hρ, hb, hrep⟩ := TauCeti.exists_isFiniteMeasure_eq_nevanlinnaKernel_add hF him
  have := hρ
  have hrep' : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      F z = ((F I).re : ℂ) + (b : ℂ) * z + ∫ s, TauCeti.nevanlinnaKernel z s ∂ρ := fun z hz ↦ by
    rw [hrep z hz]; ring
  exact ⟨(F I).re, b, ρ, hb, hρ, rfl, nevanlinna_slope_tendsto hrep', hrep'⟩

/-- **Unique Nevanlinna representation of a Pick function**: for every holomorphic function `F`
on `ℂ⁺` with nonnegative imaginary part, there exists a unique triple `(a, b, ρ)` with `b ≥ 0`
and finite Borel measure `ρ` representing `F` on `ℂ⁺`. -/
theorem existsUnique_nevanlinna_of_pick {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet)
    (him : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 ≤ (F z).im) :
    ∃! p : ℝ × {b : ℝ // 0 ≤ b} × Measure ℝ, IsFiniteMeasure p.2.2 ∧
      ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
        F z = (p.1 : ℂ) + (p.2.1.val : ℂ) * z + ∫ s, TauCeti.nevanlinnaKernel z s ∂p.2.2 := by
  obtain ⟨a, b, ρ, hb, hρ, _, _, hrep⟩ := exists_nevanlinna_of_pick hF him
  refine ⟨⟨a, ⟨b, hb⟩, ρ⟩, ⟨hρ, hrep⟩, ?_⟩
  rintro ⟨a', ⟨b', hb'⟩, ρ'⟩ ⟨hρ', hrep'⟩
  have := hρ; have := hρ'
  obtain ⟨rfl, hbeq, rfl⟩ := nevanlinna_unique_of_eq hrep' hrep
  exact Prod.ext rfl (Prod.ext (Subtype.ext hbeq) rfl)

/-- Real shift `Re F_ν(i)` in the Nevanlinna representation of `recipCauchyTransform ν`. -/
def recipShift (ν : Measure ℝ) : ℝ := (recipCauchyTransform ν I).re

/-- Definitional unfolding of `ProbabilityTheory.recipShift`. -/
theorem recipShift_def (ν : Measure ℝ) : recipShift ν = (recipCauchyTransform ν I).re := by
  rw [recipShift]

private lemma exists_recipNevanlinnaMeasure (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∃ ρ : Measure ℝ, IsFiniteMeasure ρ ∧
      ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
        recipCauchyTransform ν z =
          (recipShift ν : ℂ) + z + ∫ s, TauCeti.nevanlinnaKernel z s ∂ρ := by
  obtain ⟨_, b, ρ, _, hρ, ha, hlim, hrep⟩ := exists_nevanlinna_of_pick
    (differentiableOn_recipCauchyTransform (IsProbabilityMeasure.ne_zero ν))
    (fun z hz ↦ le_trans (le_of_lt hz) (im_recipCauchyTransform_ge hz))
  have hb : b = 1 := by
    exact_mod_cast tendsto_nhds_unique hlim (tendsto_recipCauchyTransform_div_mul_I (μ := ν))
  exact ⟨ρ, hρ, fun z hz ↦ by have h := hrep z hz; rwa [ha, hb, Complex.ofReal_one, one_mul] at h⟩

/-- The **$F$-representing measure** `ρ_ν` of a Borel probability measure `ν` on `ℝ`
(equal to `0` when `ν` is not a probability measure). -/
def recipNevanlinnaMeasure (ν : Measure ℝ) : Measure ℝ :=
  @dite _ (IsProbabilityMeasure ν) (Classical.propDecidable _)
    (fun h ↦ let _ := h; Classical.choose (exists_recipNevanlinnaMeasure ν))
    (fun _ ↦ 0)

/-- The $F$-representing measure `recipNevanlinnaMeasure ν` is always a finite measure on `ℝ`. -/
instance isFiniteMeasure_recipNevanlinnaMeasure (ν : Measure ℝ) :
    IsFiniteMeasure (recipNevanlinnaMeasure ν) := by
  unfold recipNevanlinnaMeasure
  by_cases h : IsProbabilityMeasure ν
  · rw [dite_eq_left h]; exact (Classical.choose_spec (exists_recipNevanlinnaMeasure ν)).1
  · rw [dite_eq_right h]; infer_instance

/-- **Nevanlinna representation of the reciprocal Cauchy transform `F_ν`** of a Borel probability
measure `ν` on `ℝ`: `F_ν(z) = recipShift ν + z + ∫ nevanlinnaKernel z s ∂(recipNevanlinnaMeasure ν)`
for `z ∈ ℂ⁺`. -/
theorem recipCauchyTransform_eq_nevanlinna (ν : Measure ℝ) [hν : IsProbabilityMeasure ν]
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    recipCauchyTransform ν z =
      (recipShift ν : ℂ) + z +
        ∫ s, TauCeti.nevanlinnaKernel z s ∂(recipNevanlinnaMeasure ν) := by
  unfold recipNevanlinnaMeasure; rw [dite_eq_left hν]
  exact (Classical.choose_spec (exists_recipNevanlinnaMeasure ν)).2 z hz

/-- Cauchy-transform form of the Nevanlinna representation of `F_ν` for a Borel probability
measure `ν` on `ℝ`. -/
theorem recipCauchyTransform_eq_sub_cauchyTransform (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    recipCauchyTransform ν z =
      (recipShift ν : ℂ) + ((1 + (recipNevanlinnaMeasure ν).real Set.univ : ℝ) : ℂ) * z -
        (1 + z ^ 2) * cauchyTransform (recipNevanlinnaMeasure ν) z := by
  rw [recipCauchyTransform_eq_nevanlinna ν hz]
  simpa using nevanlinna_eq_sub_cauchyTransform (recipNevanlinnaMeasure ν) hz (recipShift ν) 1

/-- Uniqueness of the $F$-representing measure `recipNevanlinnaMeasure ν` of a Borel probability
measure `ν` on `ℝ`. -/
theorem eq_recipNevanlinnaMeasure_of_nevanlinna {ν ρ : Measure ℝ}
    [IsProbabilityMeasure ν] [IsFiniteMeasure ρ] {a : ℝ}
    (hrep : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      recipCauchyTransform ν z = (a : ℂ) + z + ∫ s, TauCeti.nevanlinnaKernel z s ∂ρ) :
    ρ = recipNevanlinnaMeasure ν :=
  (nevanlinna_unique_of_eq (a₁ := a) (b₁ := 1) (a₂ := recipShift ν) (b₂ := 1)
    (fun z hz ↦ by simpa using hrep z hz)
    (fun z hz ↦ by simpa using recipCauchyTransform_eq_nevanlinna ν hz)).2.2

/-- A probability measure `ν` has zero $F$-representing measure iff `ν` is a Dirac point mass. -/
theorem recipNevanlinnaMeasure_eq_zero_iff (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    recipNevanlinnaMeasure ν = 0 ↔ ∃ c : ℝ, ν = Measure.dirac c := by
  constructor
  · intro h0
    refine ⟨-recipShift ν, Measure.ext_of_recipCauchyTransform fun z hz ↦ ?_⟩
    rw [recipCauchyTransform_eq_nevanlinna ν hz, h0, integral_zero_measure, add_zero,
      recipCauchyTransform_dirac]
    push_cast; ring
  · rintro ⟨c, rfl⟩
    exact (eq_recipNevanlinnaMeasure_of_nevanlinna (a := -c) fun z _ ↦ by
      rw [recipCauchyTransform_dirac, integral_zero_measure, add_zero]; push_cast; ring).symm

/-- Equality `Im F_ν(z) = Im z` holds at some `z ∈ ℂ⁺` iff `ν` is a Dirac point mass. -/
theorem exists_im_recipCauchyTransform_eq_im_iff (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (∃ z ∈ UpperHalfPlane.upperHalfPlaneSet, (recipCauchyTransform ν z).im = z.im) ↔
      ∃ c : ℝ, ν = Measure.dirac c := by
  constructor
  · rintro ⟨z, hz, him_eq⟩
    rw [← recipNevanlinnaMeasure_eq_zero_iff]
    set ρ := recipNevanlinnaMeasure ν
    have hint := TauCeti.integrable_nevanlinnaKernel hz ρ
    have hswap : (∫ s, TauCeti.nevanlinnaKernel z s ∂ρ).im =
        ∫ s, (TauCeti.nevanlinnaKernel z s).im ∂ρ := by
      simpa using (Complex.imCLM.integral_comp_comm hint).symm
    have him := congrArg Complex.im (recipCauchyTransform_eq_nevanlinna ν hz)
    simp only [Complex.add_im, Complex.ofReal_im, zero_add] at him
    rw [hswap] at him
    have hpos (s : ℝ) : 0 < (TauCeti.nevanlinnaKernel z s).im := by
      rw [TauCeti.nevanlinnaKernel_im]
      exact div_pos (mul_pos hz (by positivity))
        (Complex.normSq_pos.mpr fun h ↦ by
          have := congrArg Complex.im h; simp at this; linarith [show 0 < z.im from hz])
    by_contra hne
    have hsupp : Function.support (fun s : ℝ ↦ (TauCeti.nevanlinnaKernel z s).im) = Set.univ := by
      ext s; simp only [Function.mem_support, ne_eq, Set.mem_univ, iff_true]; exact (hpos s).ne'
    have hpos_int : 0 < ∫ s, (TauCeti.nevanlinnaKernel z s).im ∂ρ :=
      (integral_pos_iff_support_of_nonneg (fun s ↦ (hpos s).le) hint.im).mpr
        (hsupp ▸ Measure.measure_univ_pos.mpr hne)
    linarith
  · rintro ⟨c, rfl⟩
    exact ⟨I, by simp [UpperHalfPlane.upperHalfPlaneSet], by simp⟩

end ProbabilityTheory

/-! ### Section 2: Three-Way Lebesgue Decomposition on ℝ -/

namespace MeasureTheory.Measure

/-- The Lebesgue **absolutely continuous part** of a Borel measure `μ` on `ℝ`. -/
def acPart (μ : Measure ℝ) : Measure ℝ := volume.withDensity (μ.rnDeriv volume)

/-- Definitional unfolding of `MeasureTheory.Measure.acPart`. -/
theorem acPart_def (μ : Measure ℝ) : μ.acPart = volume.withDensity (μ.rnDeriv volume) := by
  rw [acPart]

/-- The **pure point (atomic) part** of a Borel measure `μ` on `ℝ`. -/
def ppPart (μ : Measure ℝ) : Measure ℝ := μ.restrict {x : ℝ | μ {x} ≠ 0}

/-- Definitional unfolding of `MeasureTheory.Measure.ppPart`. -/
theorem ppPart_def (μ : Measure ℝ) : μ.ppPart = μ.restrict {x : ℝ | μ {x} ≠ 0} := by
  rw [ppPart]

/-- The **singular continuous part** of a Borel measure `μ` on `ℝ`. -/
def scPart (μ : Measure ℝ) : Measure ℝ :=
  (μ.singularPart volume).restrict {x : ℝ | μ {x} = 0}

/-- Definitional unfolding of `MeasureTheory.Measure.scPart`. -/
theorem scPart_def (μ : Measure ℝ) :
    μ.scPart = (μ.singularPart volume).restrict {x : ℝ | μ {x} = 0} := by
  rw [scPart]

/-- The absolutely continuous part `μ.acPart` is bounded above by `μ`. -/
theorem acPart_le (μ : Measure ℝ) : μ.acPart ≤ μ := withDensity_rnDeriv_le μ volume

/-- The pure point part `μ.ppPart` is bounded above by `μ`. -/
theorem ppPart_le (μ : Measure ℝ) : μ.ppPart ≤ μ := Measure.restrict_le_self

/-- The singular continuous part `μ.scPart` is bounded above by `μ`. -/
theorem scPart_le (μ : Measure ℝ) : μ.scPart ≤ μ :=
  Measure.restrict_le_self.trans (singularPart_le μ volume)

/-- The absolutely continuous part of a finite measure on `ℝ` is finite. -/
instance isFiniteMeasure_acPart (μ : Measure ℝ) [IsFiniteMeasure μ] : IsFiniteMeasure μ.acPart :=
  isFiniteMeasure_of_le μ (acPart_le μ)

/-- The pure point part of a finite measure on `ℝ` is finite. -/
instance isFiniteMeasure_ppPart (μ : Measure ℝ) [IsFiniteMeasure μ] : IsFiniteMeasure μ.ppPart :=
  isFiniteMeasure_of_le μ (ppPart_le μ)

/-- The singular continuous part of a finite measure on `ℝ` is finite. -/
instance isFiniteMeasure_scPart (μ : Measure ℝ) [IsFiniteMeasure μ] : IsFiniteMeasure μ.scPart :=
  isFiniteMeasure_of_le μ (scPart_le μ)

private lemma countable_atoms_of_isFiniteMeasure (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ({x : ℝ | μ {x} ≠ 0} : Set ℝ).Countable := by
  have h : {x : ℝ | μ {x} ≠ 0} = ⋃ n : ℕ, {x : ℝ | ((n : ℝ≥0∞) + 1)⁻¹ ≤ μ {x}} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, ne_eq]
    refine ⟨fun hne ↦ ?_, fun ⟨n, hn⟩ h0 ↦
      absurd (le_antisymm (h0 ▸ hn) bot_le) (ENNReal.inv_ne_zero.mpr (by simp))⟩
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hne
    exact ⟨n, (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_add_right n 1)).trans hn.le⟩
  rw [h]; refine Set.countable_iUnion fun n ↦ ?_; by_contra hunc
  have hinf : ({x : ℝ | ((n : ℝ≥0∞) + 1)⁻¹ ≤ μ {x}} : Set ℝ).Infinite := fun hf ↦ hunc hf.countable
  obtain ⟨s, hs_sub, hs_card⟩ :=
    hinf.exists_subset_card_eq (Nat.floor (μ.real Set.univ * (n + 1)) + 1)
  have hsum : ∑ x ∈ s, μ {x} ≤ μ Set.univ := by
    rw [← measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun x _ ↦ measurableSet_singleton x)]
    exact measure_mono (Set.subset_univ _)
  have hlow : (s.card : ℝ≥0∞) * ((n : ℝ≥0∞) + 1)⁻¹ ≤ ∑ x ∈ s, μ {x} :=
    (by simp : (s.card : ℝ≥0∞) * ((n : ℝ≥0∞) + 1)⁻¹ = ∑ _x ∈ s, ((n : ℝ≥0∞) + 1)⁻¹).trans_le
      (Finset.sum_le_sum fun x hx ↦ hs_sub hx)
  have hle : (s.card : ℝ) / ((n : ℝ) + 1) ≤ μ.real Set.univ := by
    have h1 := ENNReal.toReal_mono (measure_ne_top μ Set.univ) (hlow.trans hsum)
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_add (by simp) (by simp)] at h1
    rw [measureReal_def]; simpa [div_eq_mul_inv] using h1
  have hgt : μ.real Set.univ < (s.card : ℝ) / ((n : ℝ) + 1) := by
    rw [lt_div_iff₀ (by positivity), hs_card]; push_cast; exact Nat.lt_floor_add_one _
  linarith

private lemma measurableSet_atoms (μ : Measure ℝ) [IsFiniteMeasure μ] :
    MeasurableSet ({x : ℝ | μ {x} ≠ 0} : Set ℝ) :=
  (countable_atoms_of_isFiniteMeasure μ).measurableSet

private lemma volume_atoms_eq_zero (μ : Measure ℝ) [IsFiniteMeasure μ] :
    volume ({x : ℝ | μ {x} ≠ 0} : Set ℝ) = 0 :=
  (countable_atoms_of_isFiniteMeasure μ).measure_zero volume

/-- **Three-way Lebesgue decomposition**: `μ.acPart + μ.scPart + μ.ppPart = μ` for every
finite Borel measure `μ` on `ℝ`. -/
theorem acPart_add_scPart_add_ppPart (μ : Measure ℝ) [IsFiniteMeasure μ] :
    μ.acPart + μ.scPart + μ.ppPart = μ := by
  let A : Set ℝ := {x : ℝ | μ {x} ≠ 0}
  have hacA : μ.acPart A = 0 :=
    withDensity_absolutelyContinuous volume (μ.rnDeriv volume) (volume_atoms_eq_zero μ)
  have hsing_A : (μ.singularPart volume).restrict A = μ.ppPart := by
    ext s hs
    rw [Measure.restrict_apply hs, ppPart_def, Measure.restrict_apply hs]
    have hsplit : μ (s ∩ A) = (μ.singularPart volume) (s ∩ A) + μ.acPart (s ∩ A) := by
      conv_lhs => rw [← singularPart_add_rnDeriv μ volume]
      simp [acPart_def]
    rw [hsplit, measure_mono_null Set.inter_subset_right hacA, add_zero]
  have hsc_pp : μ.scPart + μ.ppPart = μ.singularPart volume := by
    rw [← hsing_A, scPart_def, show {x : ℝ | μ {x} = 0} = Aᶜ by ext x; simp [A]]
    exact Measure.restrict_compl_add_restrict (measurableSet_atoms μ)
  rw [add_assoc, hsc_pp, acPart_def]
  exact rnDeriv_add_singularPart μ volume

/-- The absolutely continuous part `μ.acPart` has no atoms. -/
instance nullSingletonClass_acPart (μ : Measure ℝ) : NullSingletonClass μ.acPart :=
  ⟨fun _ ↦ withDensity_absolutelyContinuous _ _ Real.volume_singleton⟩

/-- The singular continuous part `μ.scPart` has no atoms. -/
instance nullSingletonClass_scPart (μ : Measure ℝ) : NullSingletonClass μ.scPart := ⟨fun x ↦ by
  rw [scPart_def, Measure.restrict_apply (measurableSet_singleton x)]
  by_cases hx : μ {x} = 0
  · exact measure_mono_null Set.inter_subset_left
      (le_antisymm ((singularPart_le μ volume {x}).trans hx.le) bot_le)
  · have h0 : ({x} ∩ {y : ℝ | μ {y} = 0} : Set ℝ) = ∅ := Set.singleton_inter_eq_empty.mpr hx
    simp [h0]⟩

/-- The pure point part `μ.ppPart` agrees with `μ` on singletons. -/
@[simp]
theorem ppPart_apply_singleton (μ : Measure ℝ) (x : ℝ) : μ.ppPart {x} = μ {x} := by
  rw [ppPart_def, Measure.restrict_apply (measurableSet_singleton x)]
  by_cases hx : μ {x} = 0
  · have h0 : ({x} ∩ {y : ℝ | μ {y} ≠ 0} : Set ℝ) = ∅ :=
      Set.singleton_inter_eq_empty.mpr (not_not.mpr hx)
    simp [hx, h0]
  · have h1 : ({x} ∩ {y : ℝ | μ {y} ≠ 0} : Set ℝ) = {x} :=
      Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hx)
    simp [h1]

/-- The absolutely continuous and singular continuous parts of `μ` are mutually singular. -/
theorem mutuallySingular_acPart_scPart (μ : Measure ℝ) : μ.acPart ⟂ₘ μ.scPart :=
  (((mutuallySingular_singularPart μ volume).mono
    (Measure.restrict_le_self (s := {x : ℝ | μ {x} = 0})) le_rfl).mono_ac
    Measure.AbsolutelyContinuous.rfl (withDensity_absolutelyContinuous _ _)).symm

/-- The absolutely continuous and pure point parts of a finite measure `μ` on `ℝ` are mutually
singular. -/
theorem mutuallySingular_acPart_ppPart (μ : Measure ℝ) [IsFiniteMeasure μ] :
    μ.acPart ⟂ₘ μ.ppPart :=
  ⟨{x : ℝ | μ {x} ≠ 0}, measurableSet_atoms μ,
    withDensity_absolutelyContinuous _ _ (volume_atoms_eq_zero μ),
    by rw [ppPart_def, Measure.restrict_apply (measurableSet_atoms μ).compl,
      Set.compl_inter_self, measure_empty]⟩

/-- The singular continuous and pure point parts of a finite measure `μ` on `ℝ` are mutually
singular. -/
theorem mutuallySingular_scPart_ppPart (μ : Measure ℝ) [IsFiniteMeasure μ] :
    μ.scPart ⟂ₘ μ.ppPart :=
  ⟨{x : ℝ | μ {x} ≠ 0}, measurableSet_atoms μ,
    by rw [scPart_def, Measure.restrict_apply (measurableSet_atoms μ),
      show ({x : ℝ | μ {x} ≠ 0} ∩ {x : ℝ | μ {x} = 0} : Set ℝ) = ∅ by ext x; simp, measure_empty],
    by rw [ppPart_def, Measure.restrict_apply (measurableSet_atoms μ).compl,
      Set.compl_inter_self, measure_empty]⟩

/-- If the singular part `μ.singularPart volume` is supported on a finite set `S`, then
`μ.scPart = 0`. -/
theorem scPart_eq_zero_of_finite_singular_support (μ : Measure ℝ) {S : Set ℝ}
    (hS : (μ.singularPart volume) Sᶜ = 0) (hfin : S.Finite) :
    μ.scPart = 0 := by
  rw [← Measure.measure_univ_eq_zero, scPart_def, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter]
  let T : Set ℝ := {x : ℝ | μ {x} = 0}
  have hfin_ts : (T ∩ S).Finite := hfin.subset Set.inter_subset_right
  have hTS : (μ.singularPart volume) (T ∩ S) = 0 := by
    rw [← hfin_ts.coe_toFinset]; refine le_antisymm ?_ bot_le
    calc (μ.singularPart volume) ↑hfin_ts.toFinset
        = (μ.singularPart volume) (⋃ x ∈ hfin_ts.toFinset, ({x} : Set ℝ)) := by
            congr 1; ext x; simp
      _ ≤ ∑ x ∈ hfin_ts.toFinset, (μ.singularPart volume) {x} := measure_biUnion_finset_le _ _
      _ = 0 := Finset.sum_eq_zero fun x hx ↦ le_antisymm
            ((singularPart_le μ volume {x}).trans ((hfin_ts.mem_toFinset).mp hx).1.le) bot_le
  have hsplit : (μ.singularPart volume) T ≤
      (μ.singularPart volume) (T ∩ S) + (μ.singularPart volume) Sᶜ :=
    (measure_mono fun x hx ↦ by
      by_cases hxs : x ∈ S <;> [exact Or.inl ⟨hx, hxs⟩; exact Or.inr hxs]).trans
      (measure_union_le _ _)
  rw [hTS, hS, add_zero] at hsplit; exact le_antisymm hsplit bot_le

/-- Witness on a Dirac point mass: `(Measure.dirac a).acPart = 0`. -/
theorem acPart_dirac (a : ℝ) : (Measure.dirac a).acPart = 0 := by
  rw [← Measure.measure_univ_eq_zero]
  have h0 : (Measure.dirac a).acPart {a}ᶜ = 0 :=
    le_antisymm ((acPart_le (Measure.dirac a) {a}ᶜ).trans (by simp)) bot_le
  have hu : (Measure.dirac a).acPart Set.univ ≤
      (Measure.dirac a).acPart {a} + (Measure.dirac a).acPart {a}ᶜ := by
    calc (Measure.dirac a).acPart Set.univ = (Measure.dirac a).acPart ({a} ∪ {a}ᶜ) := by simp
      _ ≤ (Measure.dirac a).acPart {a} + (Measure.dirac a).acPart {a}ᶜ := measure_union_le _ _
  rw [measure_singleton a, h0, add_zero] at hu; exact le_antisymm hu bot_le

end MeasureTheory.Measure

/-! ### Section 3: Vertical Boundary Behavior of Cauchy Transforms -/

namespace ProbabilityTheory

private lemma cauchyTransform_im_neg_eq (μ : Measure ℝ) [IsFiniteMeasure μ] (x η : ℝ) :
    -(cauchyTransform μ ((x : ℂ) + (η : ℂ) * I)).im = ∫ s, η / ((s - x) ^ 2 + η ^ 2) ∂μ := by
  rw [im_cauchyTransform, neg_neg]; simp

private lemma deriv_poisson_hasDerivAt {η : ℝ} (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -η / (x ^ 2 + η ^ 2)) ((2 * η * r) / (r ^ 2 + η ^ 2) ^ 2) r := by
  by_cases h0 : r ^ 2 + η ^ 2 = 0
  · obtain ⟨rfl, rfl⟩ : r = 0 ∧ η = 0 := ⟨by nlinarith, by nlinarith⟩
    simpa [HasDerivAt, hasDerivAtFilter_iff_tendsto] using
      (tendsto_const_nhds (x := (0 : ℝ))).congr fun _ ↦ by simp
  · exact (((hasDerivAt_const r (-η)).div
      (by simpa using (hasDerivAt_pow 2 r).add_const (η ^ 2)) h0)).congr_deriv (by ring)

private lemma integrableOn_deriv_poisson {a η : ℝ} (ha : 0 ≤ a) (hη : 0 < η) :
    IntegrableOn (fun r : ℝ ↦ (2 * η * r) / (r ^ 2 + η ^ 2) ^ 2) (Ioi a) := by
  let k : ℝ → ℝ := fun r ↦ (2 * η * r) / (r ^ 2 + η ^ 2) ^ 2
  have hk_cont : Continuous k := (continuous_const.mul continuous_id).div
    (((continuous_id.pow 2).add continuous_const).pow 2) fun r ↦ by positivity
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (η / (a ^ 2 + η ^ 2)) a
    (fun _ ↦ hk_cont.integrableOn_Ioc) tendsto_id ?_
  filter_upwards [eventually_ge_atTop a] with b hb
  change ∫ r in a..b, ‖k r‖ ≤ η / (a ^ 2 + η ^ 2)
  rw [intervalIntegral.integral_of_le hb, setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
    have : 0 ≤ r := ha.trans hr.1.le
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [k]; positivity)]]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ deriv_poisson_hasDerivAt r) (hk_cont.intervalIntegrable a b)
  rw [intervalIntegral.integral_of_le hb] at hftc
  have : -η / (b ^ 2 + η ^ 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  linarith [hftc, show -(-η / (a ^ 2 + η ^ 2)) = η / (a ^ 2 + η ^ 2) by ring]

private lemma integral_Ioi_deriv_poisson {a η : ℝ} (ha : 0 ≤ a) (hη : 0 < η) :
    ∫ r in Ioi a, (2 * η * r) / (r ^ 2 + η ^ 2) ^ 2 = η / (a ^ 2 + η ^ 2) := by
  have hF_lim : Tendsto (fun r : ℝ ↦ -η / (r ^ 2 + η ^ 2)) atTop (𝓝 (0 : ℝ)) :=
    (tendsto_const_nhds (x := -η)).div_atTop
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add tendsto_const_nhds)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ ↦ deriv_poisson_hasDerivAt r)
    (integrableOn_deriv_poisson ha hη) hF_lim]
  ring

private lemma ker_poisson_hasDerivAt {η : ℝ} (hη : 0 < η) (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (2 / Real.pi) * (Real.arctan (x / η) - η * x / (x ^ 2 + η ^ 2)))
      ((4 / Real.pi) * (η * r ^ 2 / (r ^ 2 + η ^ 2) ^ 2)) r := by
  have hden : r ^ 2 + η ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun x : ℝ ↦ Real.arctan (x / η)) (η / (r ^ 2 + η ^ 2)) r :=
    (((hasDerivAt_id' r).div_const η).arctan).congr_deriv (by field_simp [hη.ne', hden]; ring)
  have h2 : HasDerivAt (fun x : ℝ ↦ η * x / (x ^ 2 + η ^ 2))
      (η * (η ^ 2 - r ^ 2) / (r ^ 2 + η ^ 2) ^ 2) r :=
    (((hasDerivAt_id' r).const_mul η).div
      (by simpa using (hasDerivAt_pow 2 r).add_const (η ^ 2)) hden).congr_deriv (by ring)
  exact ((h1.sub h2).const_mul (2 / Real.pi)).congr_deriv
    (by field_simp [hden, Real.pi_pos.ne']; ring)

private lemma integrableOn_ker_poisson {δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η) :
    IntegrableOn (fun r : ℝ ↦ (4 / Real.pi) * (η * r ^ 2 / (r ^ 2 + η ^ 2) ^ 2)) (Ioi δ) := by
  let K : ℝ → ℝ := fun r ↦ (4 / Real.pi) * (η * r ^ 2 / (r ^ 2 + η ^ 2) ^ 2)
  let G : ℝ → ℝ := fun r ↦ (2 / Real.pi) * (Real.arctan (r / η) - η * r / (r ^ 2 + η ^ 2))
  have hK_cont : Continuous K := continuous_const.mul
    ((continuous_const.mul (continuous_id.pow 2)).div
      (((continuous_id.pow 2).add continuous_const).pow 2) fun r ↦ by positivity)
  have hG_cont : Continuous G := continuous_const.mul ((Real.continuous_arctan.comp
    (continuous_id.div_const η)).sub ((continuous_const.mul continuous_id).div
      ((continuous_id.pow 2).add continuous_const) fun r ↦ by positivity))
  have hG_mono : MonotoneOn G (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    hG_cont.continuousOn
    (fun r _ ↦ (ker_poisson_hasDerivAt hη r).differentiableAt.differentiableWithinAt)
    fun r _ ↦ by rw [(ker_poisson_hasDerivAt hη r).deriv]; positivity
  have hG_lb : 0 ≤ G δ := (by simp [G] : G 0 = 0) ▸ hG_mono (by simp : (0 : ℝ) ∈ Ici 0) hδ hδ
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded 1 δ
    (fun _ ↦ hK_cont.integrableOn_Ioc) tendsto_id ?_
  filter_upwards [eventually_ge_atTop δ] with b hb
  change ∫ r in δ..b, ‖K r‖ ≤ 1
  rw [intervalIntegral.integral_of_le hb, setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [K]; positivity)]]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ ker_poisson_hasDerivAt hη r) (hK_cont.intervalIntegrable δ b)
  rw [intervalIntegral.integral_of_le hb] at hftc
  have hG_ub : G b ≤ 1 := by
    have harctan : Real.arctan (b / η) ≤ Real.pi / 2 := (Real.arctan_lt_pi_div_two _).le
    have hb0 : 0 ≤ b := hδ.trans hb
    have hnn : 0 ≤ η * b / (b ^ 2 + η ^ 2) := by positivity
    calc G b ≤ (2 / Real.pi) * (Real.pi / 2 - 0) := by dsimp only [G]; gcongr
      _ = 1 := by rw [sub_zero]; field_simp [Real.pi_pos.ne']
  linarith

private lemma integral_Ioi_ker_poisson {δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η) :
    ∫ r in Ioi δ, (4 / Real.pi) * (η * r ^ 2 / (r ^ 2 + η ^ 2) ^ 2) =
      (2 / Real.pi) * (Real.pi / 2 - Real.arctan (δ / η) + η * δ / (δ ^ 2 + η ^ 2)) := by
  have harctan : Tendsto (fun r : ℝ ↦ Real.arctan (r / η)) atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atTop_div_const hη)
  have hrat : Tendsto (fun r : ℝ ↦ η * r / (r ^ 2 + η ^ 2)) atTop (𝓝 (0 : ℝ)) :=
    ((tendsto_const_nhds.div_atTop (tendsto_id.atTop_add
      (tendsto_const_nhds.div_atTop tendsto_id))) :
        Tendsto (fun r : ℝ ↦ η / (r + η ^ 2 / r)) atTop (𝓝 0)).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ by field_simp [hr.ne'])
  have hG_lim : Tendsto
      (fun r : ℝ ↦ (2 / Real.pi) * (Real.arctan (r / η) - η * r / (r ^ 2 + η ^ 2)))
      atTop (𝓝 (1 : ℝ)) := by
    have h := (harctan.sub hrat).const_mul (2 / Real.pi)
    rwa [sub_zero, show (2 / Real.pi) * (Real.pi / 2) = 1 by field_simp [Real.pi_pos.ne']] at h
  rw [integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun r _ ↦ ker_poisson_hasDerivAt hη r) (integrableOn_ker_poisson hδ hη) hG_lim]
  field_simp [Real.pi_pos.ne']; ring

private lemma integrable_poisson_kernel (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ)
    {η : ℝ} (hη : 0 < η) :
    Integrable (fun s : ℝ ↦ η / ((s - x) ^ 2 + η ^ 2)) μ := by
  have hmeas : Measurable (fun s : ℝ ↦ η / ((s - x) ^ 2 + η ^ 2)) :=
    measurable_const.div (((measurable_id.sub measurable_const).pow_const 2).add measurable_const)
  refine Integrable.of_bound hmeas.aestronglyMeasurable η⁻¹ (ae_of_all _ fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity),
    inv_mul_eq_div, le_div_iff₀ hη]
  nlinarith [sq_nonneg (s - x)]

private lemma neg_im_cauchyTransform_div_pi_eq_layerCake (μ : Measure ℝ) [IsFiniteMeasure μ]
    (x : ℝ) {η : ℝ} (hη : 0 < η) :
    -(cauchyTransform μ ((x : ℂ) + (η : ℂ) * I)).im / Real.pi =
      ∫ r in Ioi (0 : ℝ),
        ((4 / Real.pi) * (η * r ^ 2 / (r ^ 2 + η ^ 2) ^ 2)) *
          (μ.real (closedBall x r) / (2 * r)) := by
  let k : ℝ → ℝ := fun r ↦ (2 * η * r) / (r ^ 2 + η ^ 2) ^ 2
  have hk_nn (r : ℝ) (hr : 0 ≤ r) : 0 ≤ k r := by dsimp only [k]; positivity
  have hker_eq (s : ℝ) : ENNReal.ofReal (η / ((s - x) ^ 2 + η ^ 2)) =
      ∫⁻ r in Ioi (0 : ℝ),
        Set.indicator {r : ℝ | |s - x| ≤ r} (fun r ↦ ENNReal.ofReal (k r)) r := by
    have h1 : η / ((s - x) ^ 2 + η ^ 2) = ∫ r in Ioi |s - x|, k r := by
      rw [← sq_abs (s - x)]; exact (integral_Ioi_deriv_poisson (abs_nonneg _) hη).symm
    have hint_k : IntegrableOn k (Ioi |s - x|) :=
      (integrableOn_deriv_poisson le_rfl hη).mono_set (Ioi_subset_Ioi (abs_nonneg _))
    rw [h1, ofReal_integral_eq_lintegral_ofReal hint_k ((ae_restrict_mem measurableSet_Ioi).mono
      fun r hr ↦ hk_nn r ((abs_nonneg _).trans hr.le)),
      ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := |s - x|))] with r hr
    have hne : r ≠ |s - x| := hr
    simp only [Set.indicator_apply, Set.mem_Ioi, Set.mem_ofPred_eq]
    by_cases hrs : |s - x| < r
    · have hr0 : 0 < r := (abs_nonneg _).trans_lt hrs
      simp [hrs, hrs.le, hr0]
    · have hnotle : ¬ |s - x| ≤ r := fun hle ↦ hrs (lt_of_le_of_ne hle hne.symm)
      simp [hrs, hnotle]
  have hton : ∫⁻ s, ENNReal.ofReal (η / ((s - x) ^ 2 + η ^ 2)) ∂μ =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (k r) * μ (closedBall x r) := by
    calc ∫⁻ s, ENNReal.ofReal (η / ((s - x) ^ 2 + η ^ 2)) ∂μ
        = ∫⁻ s, (∫⁻ r in Ioi (0 : ℝ),
            Set.indicator {r : ℝ | |s - x| ≤ r} (fun r ↦ ENNReal.ofReal (k r)) r) ∂μ :=
          lintegral_congr hker_eq
      _ = ∫⁻ r in Ioi (0 : ℝ), (∫⁻ s,
            Set.indicator {r : ℝ | |s - x| ≤ r} (fun r ↦ ENNReal.ofReal (k r)) r ∂μ) := by
          refine lintegral_lintegral_swap ?_
          have hmeas : Measurable (fun p : ℝ × ℝ ↦
              Set.indicator {p : ℝ × ℝ | |p.1 - x| ≤ p.2} (fun p ↦ ENNReal.ofReal (k p.2)) p) :=
            Measurable.indicator (by dsimp only [k]; fun_prop)
              (measurableSet_le (measurable_fst.sub measurable_const).norm measurable_snd)
          exact hmeas.aemeasurable.congr (ae_of_all _ fun p ↦ by
            change Set.indicator {p : ℝ × ℝ | |p.1 - x| ≤ p.2} (fun p ↦ ENNReal.ofReal (k p.2)) p =
              Set.indicator {r : ℝ | |p.1 - x| ≤ r} (fun r ↦ ENNReal.ofReal (k r)) p.2
            simp only [Set.indicator_apply, Set.mem_ofPred_eq])
      _ = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (k r) * μ (closedBall x r) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
          have hset : (fun s : ℝ ↦ Set.indicator {r' : ℝ | |s - x| ≤ r'}
              (fun r' ↦ ENNReal.ofReal (k r')) r) =
              Set.indicator (closedBall x r) (fun _ ↦ ENNReal.ofReal (k r)) := by
            ext s; simp [Set.indicator, Metric.mem_closedBall, Real.dist_eq]
          rw [hset, lintegral_indicator measurableSet_closedBall, lintegral_const,
            Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  have hint_im := integrable_poisson_kernel μ x hη
  have hint_rhs : IntegrableOn (fun r : ℝ ↦
      ((4 / Real.pi) * (η * r ^ 2 / (r ^ 2 + η ^ 2) ^ 2)) *
        (μ.real (closedBall x r) / (2 * r))) (Ioi (0 : ℝ)) := by
    refine ((integrableOn_deriv_poisson le_rfl hη).const_mul
      (μ.real Set.univ / Real.pi)).mono' ?_ ?_
    · have hm : Measurable (fun r : ℝ ↦ μ.real (closedBall x r)) :=
        Monotone.measurable fun _ _ hab ↦ measureReal_mono (closedBall_subset_closedBall hab)
          (measure_ne_top _ _)
      exact ((by fun_prop : Measurable (fun r : ℝ ↦
        (4 / Real.pi) * (η * r ^ 2 / (r ^ 2 + η ^ 2) ^ 2))).mul
        (hm.div (measurable_const.mul measurable_id))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr0 : 0 < r)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hle_m : μ.real (closedBall x r) ≤ μ.real Set.univ :=
        measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)
      refine (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hle_m (by positivity)) (by positivity)).trans_eq ?_
      field_simp [Real.pi_pos.ne', hr0.ne']; ring
  have hmeas_lhs : Measurable (fun r : ℝ ↦ ENNReal.ofReal (k r) * μ (closedBall x r)) :=
    (by dsimp only [k]; fun_prop : Measurable (fun r ↦ ENNReal.ofReal (k r))).mul
      (Monotone.measurable fun _ _ hab ↦ measure_mono (closedBall_subset_closedBall hab))
  have heq_enn : ENNReal.ofReal (-(cauchyTransform μ ((x : ℂ) + (η : ℂ) * I)).im / Real.pi) =
      ENNReal.ofReal (∫ r in Ioi (0 : ℝ), ((4 / Real.pi) * (η * r ^ 2 / (r ^ 2 + η ^ 2) ^ 2)) *
        (μ.real (closedBall x r) / (2 * r))) := by
    rw [cauchyTransform_im_neg_eq, ← integral_div,
      ofReal_integral_eq_lintegral_ofReal (hint_im.div_const Real.pi)
        (ae_of_all _ fun _ ↦ by positivity),
      ofReal_integral_eq_lintegral_ofReal hint_rhs
        ((ae_restrict_mem measurableSet_Ioi).mono fun _ (hr : 0 < _) ↦ by positivity)]
    have hL : ∫⁻ s, ENNReal.ofReal (η / ((s - x) ^ 2 + η ^ 2) / Real.pi) ∂μ =
        ENNReal.ofReal Real.pi⁻¹ * ∫⁻ s, ENNReal.ofReal (η / ((s - x) ^ 2 + η ^ 2)) ∂μ := by
      simp_rw [div_eq_mul_inv, mul_comm _ Real.pi⁻¹]
      rw [← lintegral_const_mul _ (by fun_prop)]
      exact lintegral_congr fun _ ↦ ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)
    rw [hL, hton, ← lintegral_const_mul _ hmeas_lhs]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr0 : 0 < r) ↦ ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (closedBall x r)), ← measureReal_def,
      ← ENNReal.ofReal_mul (hk_nn r hr0.le), ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
    congr 1; dsimp only [k]; field_simp [Real.pi_pos.ne', hr0.ne']; ring
  have hnn_lhs : 0 ≤ -(cauchyTransform μ ((x : ℂ) + (η : ℂ) * I)).im / Real.pi := by
    rw [cauchyTransform_im_neg_eq]
    exact div_nonneg (integral_nonneg fun _ ↦ by positivity) Real.pi_pos.le
  have hnn_rhs : 0 ≤ ∫ r in Ioi (0 : ℝ),
      ((4 / Real.pi) * (η * r ^ 2 / (r ^ 2 + η ^ 2) ^ 2)) *
        (μ.real (closedBall x r) / (2 * r)) :=
    setIntegral_nonneg measurableSet_Ioi fun _ (hr : 0 < _) ↦ by positivity
  exact (ENNReal.ofReal_eq_ofReal_iff hnn_lhs hnn_rhs).mp heq_enn

/-- **Besicovitch vertical density recovery**: for `volume`-almost every `x : ℝ`,
`-Im G_μ(x + i η) / π → (dμ / dλ)(x)` as `η → 0⁺`. -/
theorem ae_tendsto_neg_im_cauchyTransform_div_pi (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun η : ℝ ↦ -(cauchyTransform μ ((x : ℂ) + (η : ℂ) * I)).im / Real.pi)
        (𝓝[>] (0 : ℝ)) (𝓝 (μ.rnDeriv volume x).toReal) := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv μ volume,
    Measure.rnDeriv_lt_top μ volume] with x hx_lim hx_top
  set d : ℝ := (μ.rnDeriv volume x).toReal
  let g : ℝ → ℝ := fun r ↦ μ.real (closedBall x r) / (2 * r)
  have hg_meas : Measurable g :=
    (Monotone.measurable fun _ _ hab ↦ measureReal_mono (closedBall_subset_closedBall hab)
      (measure_ne_top _ _)).div (measurable_const.mul measurable_id)
  have hx_real : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 d) := by
    refine ((ENNReal.tendsto_toReal hx_top.ne).comp hx_lim).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr0 : 0 < r)
    simp only [g, Function.comp_apply, ENNReal.toReal_div, ← measureReal_def,
      Real.volume_closedBall]
    rw [ENNReal.toReal_ofReal (by linarith)]
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ₀, hδ₀, hδ₀_spec⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hx_real (ε / 2) (half_pos hε)))
  set δ : ℝ := δ₀ / 2; have hδ : 0 < δ := half_pos hδ₀
  have hδ_bound : ∀ r ∈ Ioc 0 δ, |g r - d| ≤ ε / 2 := fun r ⟨hr0, hrδ⟩ ↦ by
    have hdist : dist r 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr0]; dsimp only [δ] at hrδ; linarith
    simpa [Real.dist_eq] using (hδ₀_spec hdist hr0).le
  set M : ℝ := μ.real Set.univ / (2 * δ) + |d| + 1; have hM : 0 < M := by positivity
  have htail_lim : Tendsto (fun η : ℝ ↦
      M * ((2 / Real.pi) * (Real.pi / 2 - Real.arctan (δ / η) + η * δ / (δ ^ 2 + η ^ 2))))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hdiv_top : Tendsto (fun η : ℝ ↦ δ / η) (𝓝[>] (0 : ℝ)) atTop := by
      rw [Filter.tendsto_atTop]; intro B
      filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr (by positivity : 0 < (max B 1) / δ))]
        with η ⟨hη0, hη1⟩
      have hmul := mul_lt_mul_of_pos_right hη1 (by positivity : 0 < (max B 1) / δ)
      rw [inv_mul_cancel₀ (by positivity), mul_div_assoc', div_lt_one hδ] at hmul
      exact (le_max_left B 1).trans ((lt_div_iff₀ hη0).mpr (by rw [mul_comm]; exact hmul)).le
    have harctan : Tendsto (fun η : ℝ ↦ Real.arctan (δ / η)) (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv_top
    have hid : Tendsto (fun η : ℝ ↦ η) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hrat : Tendsto (fun η : ℝ ↦ η * δ / (δ ^ 2 + η ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h := (hid.mul_const δ).div ((tendsto_const_nhds (x := δ ^ 2)).add (hid.pow 2))
        (by positivity)
      simpa only [Pi.div_def, zero_mul, zero_div] using h
    simpa using (((tendsto_const_nhds (x := Real.pi / 2)).sub harctan).add hrat).const_mul
      (2 / Real.pi) |>.const_mul M
  filter_upwards [self_mem_nhdsWithin, htail_lim.eventually (gt_mem_nhds (half_pos hε))]
    with η (hη0 : 0 < η) htail
  let K : ℝ → ℝ := fun r ↦ (4 / Real.pi) * (η * r ^ 2 / (r ^ 2 + η ^ 2) ^ 2)
  have hK_nn (r : ℝ) : 0 ≤ K r := by dsimp only [K]; positivity
  have hK_meas : Measurable K := by dsimp only [K]; fun_prop
  have hK_int0 := integrableOn_ker_poisson le_rfl hη0
  have hK_intδ := integrableOn_ker_poisson hδ.le hη0
  have hK_int_ioc : IntegrableOn K (Ioc 0 δ) := hK_int0.mono_set Ioc_subset_Ioi_self
  have hK_int_eq : ∫ r in Ioi (0 : ℝ), K r = 1 := by
    simpa [div_self Real.pi_pos.ne'] using integral_Ioi_ker_poisson le_rfl hη0
  have htail_bd : ∀ r ∈ Ioi δ, |g r - d| ≤ M := fun r (hr : δ < r) ↦ by
    have hr0 : 0 < r := hδ.trans hr
    have h1 : g r ≤ μ.real Set.univ / (2 * δ) := div_le_div₀ measureReal_nonneg
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)) (by positivity) (by linarith)
    calc |g r - d| ≤ |g r| + |d| := abs_sub _ _
      _ = g r + |d| := by rw [abs_of_nonneg (by dsimp only [g]; positivity)]
      _ ≤ M := by linarith
  have mk_int {S : Set ℝ} {B : ℝ} (hKS : IntegrableOn K S) (hbd : ∀ r ∈ S, |g r - d| ≤ B)
      (hS : MeasurableSet S) :
      IntegrableOn (fun r ↦ K r * (g r - d)) S ∧ IntegrableOn (fun r ↦ K r * |g r - d|) S := by
    have hm1 : Measurable (fun r ↦ K r * (g r - d)) := by fun_prop
    have hm2 : Measurable (fun r ↦ K r * |g r - d|) := by fun_prop
    refine ⟨(hKS.mul_const B).mono' hm1.aestronglyMeasurable
      ((ae_restrict_mem hS).mono fun r hr ↦ ?_),
      (hKS.mul_const B).mono' hm2.aestronglyMeasurable
      ((ae_restrict_mem hS).mono fun r hr ↦ ?_)⟩
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn r)]
      exact mul_le_mul_of_nonneg_left (hbd r hr) (hK_nn r)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn r), abs_abs]
      exact mul_le_mul_of_nonneg_left (hbd r hr) (hK_nn r)
  obtain ⟨h1_ioc, h2_ioc⟩ := mk_int hK_int_ioc hδ_bound measurableSet_Ioc
  obtain ⟨h1_ioi, h2_ioi⟩ := mk_int hK_intδ htail_bd measurableSet_Ioi
  have h1_union : IntegrableOn (fun r ↦ K r * (g r - d)) (Ioi (0 : ℝ)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hδ.le]
    exact h1_ioc.union h1_ioi
  have hKg_int : IntegrableOn (fun r ↦ K r * g r) (Ioi (0 : ℝ)) :=
    (h1_union.add (hK_int0.mul_const d)).congr_fun
      (fun r _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
  rw [Real.dist_eq, neg_im_cauchyTransform_div_pi_eq_layerCake μ x hη0]
  have hsub_eq : (∫ r in Ioi (0 : ℝ), K r * g r) - d = ∫ r in Ioi (0 : ℝ), K r * (g r - d) := by
    conv_lhs =>
      rw [show d = ∫ r in Ioi (0 : ℝ), K r * d by rw [integral_mul_const, hK_int_eq, one_mul]]
    rw [← integral_sub hKg_int (hK_int0.mul_const d)]; congr 1; ext r; ring
  have habs : |∫ r in Ioi (0 : ℝ), K r * (g r - d)| ≤ ∫ r in Ioi (0 : ℝ), K r * |g r - d| :=
    (Real.norm_eq_abs _).symm.trans_le ((norm_integral_le_integral_norm _).trans_eq (by
      congr 1; ext r; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn r)]))
  have hsplit : ∫ r in Ioi (0 : ℝ), K r * |g r - d| =
      (∫ r in Ioc 0 δ, K r * |g r - d|) + ∫ r in Ioi δ, K r * |g r - d| := by
    rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi h2_ioc h2_ioi,
      Set.Ioc_union_Ioi_eq_Ioi hδ.le]
  have hioc_le : ∫ r in Ioc 0 δ, K r * |g r - d| ≤ ε / 2 := by
    have h1 := setIntegral_mono_on h2_ioc (hK_int_ioc.mul_const _) measurableSet_Ioc fun r hr ↦
      mul_le_mul_of_nonneg_left (hδ_bound r hr) (hK_nn r)
    have h2 : ∫ r in Ioc 0 δ, K r * (ε / 2) ≤ ∫ r in Ioi (0 : ℝ), K r * (ε / 2) :=
      setIntegral_mono_set (hK_int0.mul_const _)
        (ae_of_all _ fun r ↦ mul_nonneg (hK_nn r) (half_pos hε).le)
        Set.Ioc_subset_Ioi_self.eventuallySubset
    conv_rhs at h2 => rw [integral_mul_const, hK_int_eq, one_mul]
    exact h1.trans h2
  have hioi_lt : ∫ r in Ioi δ, K r * |g r - d| < ε / 2 := by
    have h1 := setIntegral_mono_on h2_ioi (hK_intδ.mul_const _) measurableSet_Ioi fun r hr ↦
      mul_le_mul_of_nonneg_left (htail_bd r hr) (hK_nn r)
    rw [integral_mul_const, mul_comm _ M, integral_Ioi_ker_poisson hδ.le hη0] at h1
    exact h1.trans_lt htail
  change |(∫ r in Ioi (0 : ℝ), K r * g r) - d| < ε; rw [hsub_eq]; linarith

/-- **Singular part blowup**: `(μ.singularPart volume)` is supported on the set where
`-Im G_μ(x + i η) → +∞` as `η → 0⁺`. -/
theorem singularPart_compl_infinite_im_cauchyTransform_eq_zero (μ : Measure ℝ)
    [IsFiniteMeasure μ] :
    (μ.singularPart volume)
      {x : ℝ | ¬ Tendsto (fun η : ℝ ↦ -(cauchyTransform μ ((x : ℂ) + (η : ℂ) * I)).im)
        (𝓝[>] (0 : ℝ)) atTop} = 0 := by
  rw [← ae_iff]
  filter_upwards [VitaliFamily.ae_eventually_measure_zero_of_singular
    (Besicovitch.vitaliFamily (μ.singularPart volume))
    (Measure.mutuallySingular_singularPart μ volume).symm] with x hx
  have hzero : Tendsto (fun r : ℝ ↦ volume (closedBall x r) / μ (closedBall x r))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0∞)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hx.comp (Besicovitch.tendsto_filterAt (μ.singularPart volume) x))
      (Eventually.of_forall fun _ ↦ bot_le)
      (eventually_nhdsWithin_of_forall fun r _ ↦
        ENNReal.div_le_div_left (Measure.singularPart_le μ volume (closedBall x r)) _)
  have htop : Tendsto (fun r : ℝ ↦ μ.real (closedBall x r) / (2 * r)) (𝓝[>] (0 : ℝ)) atTop := by
    rw [Filter.tendsto_atTop]; intro M
    have hM_pos : (0 : ℝ≥0∞) < (ENNReal.ofReal (max M 1))⁻¹ := by
      rw [ENNReal.inv_pos]; exact ENNReal.ofReal_ne_top
    filter_upwards [hzero.eventually (gt_mem_nhds hM_pos), self_mem_nhdsWithin]
      with r hr (hr0 : 0 < r)
    rw [Real.volume_closedBall x r] at hr
    have hne : μ (closedBall x r) ≠ 0 := fun h0 ↦ by
      rw [h0, ENNReal.div_zero (by positivity)] at hr; exact not_lt_of_ge le_top hr
    have hreal_lt := (ENNReal.toReal_lt_toReal (ENNReal.div_ne_top ENNReal.ofReal_ne_top hne)
      (by rw [ENNReal.inv_ne_top]; positivity)).mpr hr
    rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (by linarith), ← measureReal_def,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity)] at hreal_lt
    have hμ_pos : 0 < μ.real (closedBall x r) := ENNReal.toReal_pos hne (measure_ne_top _ _)
    rw [div_lt_iff₀ hμ_pos] at hreal_lt
    have hmul := mul_lt_mul_of_pos_left hreal_lt (show 0 < max M 1 by positivity)
    rw [← mul_assoc (max M 1) (max M 1)⁻¹, mul_inv_cancel₀ (by positivity), one_mul] at hmul
    exact (le_max_left M 1).trans ((lt_div_iff₀ (by linarith)).mpr (by linarith)).le
  refine tendsto_atTop_mono' (𝓝[>] (0 : ℝ)) ?_ htop
  filter_upwards [self_mem_nhdsWithin] with η (hη0 : 0 < η)
  rw [cauchyTransform_im_neg_eq]
  have hint := integrable_poisson_kernel μ x hη0
  have hset :=
    setIntegral_le_integral (s := closedBall x η) hint (ae_of_all _ fun _ ↦ by positivity)
  have hlow : (2 * η)⁻¹ * μ.real (closedBall x η) ≤
      ∫ s in closedBall x η, η / ((s - x) ^ 2 + η ^ 2) ∂μ := by
    refine setIntegral_ge_of_const_le_real measurableSet_closedBall (measure_ne_top _ _)
      (fun s hs ↦ ?_) hint.integrableOn
    have hsq : (s - x) ^ 2 ≤ η ^ 2 := by
      rw [← sq_abs (s - x)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (by simpa [Metric.mem_closedBall, Real.dist_eq] using hs) 2
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  linarith [show μ.real (closedBall x η) / (2 * η) = (2 * η)⁻¹ * μ.real (closedBall x η) by ring]

end ProbabilityTheory
