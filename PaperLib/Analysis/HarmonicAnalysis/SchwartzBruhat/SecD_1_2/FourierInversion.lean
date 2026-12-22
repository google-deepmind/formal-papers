module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_2.PlancherelMeasure

import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Function.AEEqOfIntegral.Continuous
import TauCeti.MeasureTheory.Group.Convolution.Kernel
import TauCeti.MeasureTheory.Group.SigmaCompactSupport
import TauCeti.MeasureTheory.Measure.Regular
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Fourier Inversion Theorem on Locally Compact Abelian Groups

For a locally compact Hausdorff abelian topological group $G$ equipped with a regular Haar measure
$\mu_G$ and its canonical Plancherel measure `PontryaginDual.plancherelMeasure μG` on
`PontryaginDual G`, this module defines the $L^1$ inverse Fourier transform, proves its continuity
for integrable transforms, establishes Fourier inversion for self-convolutions and
cross-convolutions of compactly supported continuous functions, and proves both the
almost-everywhere and pointwise Fourier inversion theorems for functions $f \in L^1(G, \mu_G)$ with
$\widehat{f} \in L^1(\widehat{G}, \widehat{\mu}_G)$.

## Main declarations

* `PontryaginDual.l1InverseFourierTransform`: the $L^1$ inverse Fourier transform
  $x \mapsto \int_{\widehat{G}} F(\chi)\,\chi(x)\,\mathrm{d}\widehat{\mu}_G(\chi)$.
* `PontryaginDual.continuous_l1InverseFourierTransform`: continuity of the inverse Fourier
  transform of any integrable function with respect to a regular measure on `PontryaginDual G`.
* `PontryaginDual.selfConv_eq_l1InverseFourierTransform` and
  `PontryaginDual.conv_star_eq_l1InverseFourierTransform`: Fourier inversion for self-convolutions
  and cross-convolutions in $C_c(G, \mathbb{C})$.
* `PontryaginDual.ae_eq_l1InverseFourierTransform_l1FourierTransform`: almost-everywhere Fourier
  inversion theorem on $L^1(G, \mu_G)$.
* `PontryaginDual.eq_l1InverseFourierTransform_l1FourierTransform_of_continuous`: pointwise Fourier
  inversion theorem for continuous functions in $L^1(G, \mu_G)$ with integrable Fourier transform.

## Source correspondence

* Fourier inversion theorem underlying Theorem D.1.2.7 (Poisson Summation Formula).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped CompactlySupported ComplexOrder ENNReal NNReal Pointwise

namespace PontryaginDual

private lemma norm_integral_sub_mul_le {G : Type*} [MeasurableSpace G] {μG : Measure G}
    {a b f : G → ℂ} (ha : Integrable (fun x ↦ a x * f x) μG)
    (hb : Integrable (fun x ↦ b x * f x) μG) {k : G → ℝ} (hk : Integrable k μG)
    (hbound : ∀ x, ‖a x - b x‖ * ‖f x‖ ≤ k x) :
    ‖(∫ x, a x * f x ∂μG) - ∫ x, b x * f x ∂μG‖ ≤ ∫ x, k x ∂μG := by
  have hd := (ha.sub hb).congr (.of_forall fun x ↦ (sub_mul _ _ _).symm)
  rw [← integral_sub ha hb,
    show (fun x ↦ a x * f x - b x * f x) = fun x ↦ (a x - b x) * f x by ext; ring]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono hd.norm hk fun x ↦ by rw [norm_mul]; exact hbound x)

private def ccOfReal {G : Type*} [TopologicalSpace G] [T2Space G] (ψ : C_c(G, ℝ)) : C_c(G, ℂ) :=
  ⟨⟨fun x ↦ (ψ x : ℂ), Complex.continuous_ofReal.comp ψ.continuous⟩,
    HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport fun _ hx ↦ by
      by_contra h; exact hx (by simp [image_eq_zero_of_notMem_tsupport h])⟩

/-! ### Section 4: General Fourier Inversion Theorem -/

section InverseFourierDef

variable {G : Type*} [Monoid G] [TopologicalSpace G] [MeasurableSpace (PontryaginDual G)]

/-- The $L^1$ inverse Fourier transform of `F : PontryaginDual G → ℂ` with respect to a measure
`μHat` on `PontryaginDual G`: `x ↦ ∫ χ, F χ * (χ x : ℂ) ∂μHat`. -/
def l1InverseFourierTransform (μHat : Measure (PontryaginDual G))
    (F : PontryaginDual G → ℂ) (x : G) : ℂ := ∫ χ, F χ * (χ x : ℂ) ∂μHat

/-- Definitional unfolding of `l1InverseFourierTransform`. -/
theorem l1InverseFourierTransform_def (μHat : Measure (PontryaginDual G))
    (F : PontryaginDual G → ℂ) (x : G) :
    l1InverseFourierTransform μHat F x = ∫ χ, F χ * (χ x : ℂ) ∂μHat := rfl

/-- Evaluation formula for `l1InverseFourierTransform`. -/
@[simp, grind =]
theorem l1InverseFourierTransform_apply (μHat : Measure (PontryaginDual G))
    (F : PontryaginDual G → ℂ) (x : G) :
    l1InverseFourierTransform μHat F x = ∫ χ, F χ * (χ x : ℂ) ∂μHat := rfl

end InverseFourierDef

section FourierInversion

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

omit [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
/-- Continuity of `l1InverseFourierTransform μHat F` when `μHat` is regular and `F` is
integrable. -/
theorem continuous_l1InverseFourierTransform {μHat : Measure (PontryaginDual G)} [μHat.Regular]
    {F : PontryaginDual G → ℂ} (hF : Integrable F μHat) :
    Continuous (l1InverseFourierTransform μHat F) := by
  have hint_char (x : G) : Integrable (fun χ ↦ F χ * (χ x : ℂ)) μHat :=
    hF.norm.mono' (hF.aestronglyMeasurable.mul
      (TauCeti.PontryaginDual.continuous_coe_eval_const x).aestronglyMeasurable)
      (.of_forall fun χ ↦ by rw [norm_mul, Circle.norm_coe, mul_one])
  rw [continuous_iff_continuousAt]; intro x₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have hε8 : ENNReal.ofReal (ε / 8) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨s, hs_meas, hs_fin, hs_tail⟩ := exists_setLIntegral_compl_lt hF.2.ne hε8
  obtain ⟨δm, hδm_pos, hδm⟩ := exists_pos_setLIntegral_lt_of_measure_lt hF.2.ne hε8
  obtain ⟨K, _, hK_comp, hdiff_lt⟩ := hs_meas.exists_isCompact_sdiff_lt hs_fin.ne hδm_pos.ne'
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have htail_lt : ∫ χ in Kᶜ, ‖F χ‖ ∂μHat < ε / 4 := by
    have hlint : ∫⁻ χ in Kᶜ, ‖F χ‖ₑ ∂μHat < ENNReal.ofReal (ε / 4) := calc
      _ ≤ ∫⁻ χ in sᶜ ∪ (s \ K), ‖F χ‖ₑ ∂μHat := lintegral_mono_set fun χ hχ ↦ by
            by_cases h : χ ∈ s; exacts [Or.inr ⟨h, hχ⟩, Or.inl h]
      _ ≤ (∫⁻ χ in sᶜ, ‖F χ‖ₑ ∂μHat) + ∫⁻ χ in s \ K, ‖F χ‖ₑ ∂μHat := lintegral_union_le _ _ _
      _ < ENNReal.ofReal (ε / 8) + ENNReal.ofReal (ε / 8) :=
            ENNReal.add_lt_add hs_tail (hδm (s \ K) hdiff_lt)
      _ = ENNReal.ofReal (ε / 4) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    rw [integral_norm_eq_lintegral_eNorm hF.aestronglyMeasurable.restrict]
    simpa [ENNReal.toReal_ofReal (show 0 ≤ ε / 4 by positivity)] using
      (ENNReal.toReal_lt_toReal (hlint.trans_le le_top).ne ENNReal.ofReal_ne_top).mpr hlint
  let M : ℝ := (∫ χ, ‖F χ‖ ∂μHat) + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ norm_nonneg _) one_pos
  let δ : ℝ := ε / (4 * M); have hδ : 0 < δ := by positivity
  filter_upwards [TauCeti.PontryaginDual.eventually_forall_norm_coe_eval_sub_le x₀ hK_comp hδ]
    with x hx
  rw [dist_eq_norm, l1InverseFourierTransform_def, l1InverseFourierTransform_def,
    ← integral_sub (hint_char x) (hint_char x₀)]
  have hdiff_int : Integrable (fun χ ↦ F χ * ((χ x : ℂ) - (χ x₀ : ℂ))) μHat :=
    ((hint_char x).sub (hint_char x₀)).congr (.of_forall fun χ ↦ (mul_sub _ _ _).symm)
  rw [show (fun χ ↦ F χ * (χ x : ℂ) - F χ * (χ x₀ : ℂ)) =
      fun χ ↦ F χ * ((χ x : ℂ) - (χ x₀ : ℂ)) by ext χ; ring, ← integral_add_compl hK_meas hdiff_int]
  have hK_part : ‖∫ χ in K, F χ * ((χ x : ℂ) - (χ x₀ : ℂ)) ∂μHat‖ ≤ ε / 4 := calc
    _ ≤ ∫ χ in K, ‖F χ * ((χ x : ℂ) - (χ x₀ : ℂ))‖ ∂μHat := norm_integral_le_integral_norm _
    _ ≤ ∫ χ in K, δ * ‖F χ‖ ∂μHat := setIntegral_mono_on hdiff_int.norm.integrableOn
          (hF.norm.const_mul δ).integrableOn hK_meas fun χ hχ ↦ by
            rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hx χ hχ) (norm_nonneg _)
    _ ≤ ∫ χ, δ * ‖F χ‖ ∂μHat :=
          setIntegral_le_integral (hF.norm.const_mul δ) (.of_forall fun _ ↦ by positivity)
    _ = δ * ∫ χ, ‖F χ‖ ∂μHat := integral_const_mul δ _
    _ ≤ δ * M := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le
    _ = ε / 4 := by dsimp [δ]; field_simp [hM.ne']
  have hKc_part : ‖∫ χ in Kᶜ, F χ * ((χ x : ℂ) - (χ x₀ : ℂ)) ∂μHat‖ ≤ ε / 2 := calc
    _ ≤ ∫ χ in Kᶜ, ‖F χ * ((χ x : ℂ) - (χ x₀ : ℂ))‖ ∂μHat := norm_integral_le_integral_norm _
    _ ≤ ∫ χ in Kᶜ, 2 * ‖F χ‖ ∂μHat := setIntegral_mono_on hdiff_int.norm.integrableOn
          (hF.norm.const_mul 2).integrableOn hK_meas.compl fun χ _ ↦ by
            rw [norm_mul, mul_comm]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            have h2 := norm_sub_le (χ x : ℂ) (χ x₀ : ℂ)
            rw [Circle.norm_coe, Circle.norm_coe] at h2; linarith
    _ = 2 * ∫ χ in Kᶜ, ‖F χ‖ ∂μHat := integral_const_mul 2 _
    _ ≤ ε / 2 := by linarith
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- **Fourier inversion for self-convolutions**: for every `f : C_c(G, ℂ)` and `x : G`,
`selfConv μG f x` equals the inverse Fourier transform of
`l1FourierTransform μG (selfConv μG f)`. -/
theorem selfConv_eq_l1InverseFourierTransform (μG : Measure G) [μG.IsHaarMeasure] [μG.Regular]
    (f : C_c(G, ℂ)) (x : G) :
    selfConv μG f x =
      l1InverseFourierTransform (plancherelMeasure μG)
        (l1FourierTransform μG (selfConv μG f)) x := by
  rw [← integral_char_bochnerMeasure μG f x, bochnerMeasure_eq_withDensity_plancherelMeasure μG f,
    integral_withDensity_eq_integral_toReal_smul
      (continuous_norm_sq_l1FourierTransform μG f).measurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top), l1InverseFourierTransform_def]
  exact integral_congr_ae (.of_forall fun χ ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul,
      l1FourierTransform_selfConv μG f χ])

private lemma complex_polarize (u v : ℂ) :
    u * star v = (1 / 4 : ℂ) * ((((‖u + v‖ ^ 2 : ℝ) : ℂ) - ((‖u - v‖ ^ 2 : ℝ) : ℂ)) +
      Complex.I * (((‖u + Complex.I * v‖ ^ 2 : ℝ) : ℂ) -
        ((‖u - Complex.I * v‖ ^ 2 : ℝ) : ℂ))) := by
  have hsq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
  rw [hsq, hsq, hsq, hsq, RCLike.star_def, map_add, map_sub, map_add, map_sub, _root_.map_mul,
    Complex.conj_I]; ring_nf; rw [Complex.I_sq]; ring

private lemma integral_polarize {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f₁ f₂ f₃ f₄ : α → ℂ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    (1 / 4 : ℂ) * (((∫ x, f₁ x ∂μ) - ∫ x, f₂ x ∂μ) +
        Complex.I * ((∫ x, f₃ x ∂μ) - ∫ x, f₄ x ∂μ)) =
      ∫ x, (1 / 4 : ℂ) * ((f₁ x - f₂ x) + Complex.I * (f₃ x - f₄ x)) ∂μ := by
  have h12 : Integrable (fun x ↦ f₁ x - f₂ x) μ := h₁.sub h₂
  have h34 : Integrable (fun x ↦ Complex.I * (f₃ x - f₄ x)) μ := (h₃.sub h₄).const_mul Complex.I
  rw [← integral_sub h₁ h₂, ← integral_sub h₃ h₄, ← integral_const_mul,
    ← integral_add h12 h34, ← integral_const_mul]

/-- **Fourier inversion for convolutions of compactly supported continuous functions**: for any
`f, g : C_c(G, ℂ)`, `x ↦ ∫ y, f (x * y) * star (g y) ∂μG` equals the inverse Fourier transform of
`χ ↦ l1FourierTransform μG f χ * star (l1FourierTransform μG g χ)`. -/
theorem conv_star_eq_l1InverseFourierTransform (μG : Measure G) [μG.IsHaarMeasure] [μG.Regular]
    (f g : C_c(G, ℂ)) (x : G) :
    ∫ y, f (x * y) * star (g y) ∂μG =
      l1InverseFourierTransform (plancherelMeasure μG)
        (fun χ ↦ l1FourierTransform μG f χ * star (l1FourierTransform μG g χ)) x := by
  have hhat_lin (c : ℂ) (a b : C_c(G, ℂ)) (χ : PontryaginDual G) :
      l1FourierTransform μG ((a + c • b : C_c(G, ℂ)) : G → ℂ) χ =
        l1FourierTransform μG a χ + c * l1FourierTransform μG b χ := by
    have ha : Integrable (fun y : G ↦ a y * star (χ y : ℂ)) μG := integrable_mul_star_char
      (a.continuous.integrable_of_hasCompactSupport (μ := μG) a.hasCompactSupport) χ
    have hb : Integrable (fun y : G ↦ c * (b y * star (χ y : ℂ))) μG := (integrable_mul_star_char
      (b.continuous.integrable_of_hasCompactSupport (μ := μG) b.hasCompactSupport) χ).const_mul c
    rw [l1FourierTransform_def, l1FourierTransform_def, l1FourierTransform_def,
      ← integral_const_mul, ← integral_add ha hb]
    exact integral_congr_ae (.of_forall fun y ↦ by
      change (a y + c * b y) * star (χ y : ℂ) = _; ring)
  let h₁ : C_c(G, ℂ) := f + (1 : ℂ) • g; let h₂ : C_c(G, ℂ) := f + (-1 : ℂ) • g
  let h₃ : C_c(G, ℂ) := f + Complex.I • g; let h₄ : C_c(G, ℂ) := f + (-Complex.I) • g
  have hint_sc (h : C_c(G, ℂ)) : Integrable (fun y : G ↦ h (x * y) * star (h y)) μG :=
    ((h.continuous.comp (continuous_const_mul x)).mul
      (continuous_star.comp h.continuous)).integrable_of_hasCompactSupport
      ((h.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft x)).mul_right)
  have hlhs : ∫ y, f (x * y) * star (g y) ∂μG = (1 / 4 : ℂ) * ((selfConv μG h₁ x -
      selfConv μG h₂ x) + Complex.I * (selfConv μG h₃ x - selfConv μG h₄ x)) := by
    rw [selfConv_def, selfConv_def, selfConv_def, selfConv_def,
      integral_polarize μG (hint_sc h₁) (hint_sc h₂) (hint_sc h₃) (hint_sc h₄)]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    change f (x * y) * star (g y) = (1 / 4 : ℂ) *
      (((f (x * y) + (1 : ℂ) * g (x * y)) * star (f y + (1 : ℂ) * g y) -
        (f (x * y) + (-1 : ℂ) * g (x * y)) * star (f y + (-1 : ℂ) * g y)) +
      Complex.I * ((f (x * y) + Complex.I * g (x * y)) * star (f y + Complex.I * g y) -
        (f (x * y) + (-Complex.I) * g (x * y)) * star (f y + (-Complex.I) * g y)))
    simp only [star_add, star_mul', star_neg, star_one, Complex.star_def, Complex.conj_I]
    ring_nf; simp [Complex.I_sq]; ring
  have hint_hat (h : C_c(G, ℂ)) :
      Integrable (fun χ ↦ l1FourierTransform μG (selfConv μG h) χ * (χ x : ℂ))
        (plancherelMeasure μG) := by
    simp_rw [l1FourierTransform_selfConv]
    have hc : Integrable (fun χ ↦ ((‖l1FourierTransform μG h χ‖ ^ 2 : ℝ) : ℂ))
        (plancherelMeasure μG) :=
      Complex.ofRealCLM.integrable_comp (integrable_norm_sq_l1FourierTransform μG h)
    exact hc.norm.mono' (hc.aestronglyMeasurable.mul
      (TauCeti.PontryaginDual.continuous_coe_eval_const x).aestronglyMeasurable)
      (.of_forall fun χ ↦ by rw [norm_mul, Circle.norm_coe, mul_one])
  rw [hlhs, selfConv_eq_l1InverseFourierTransform μG h₁ x,
    selfConv_eq_l1InverseFourierTransform μG h₂ x, selfConv_eq_l1InverseFourierTransform μG h₃ x,
    selfConv_eq_l1InverseFourierTransform μG h₄ x, l1InverseFourierTransform_def,
    l1InverseFourierTransform_def, l1InverseFourierTransform_def, l1InverseFourierTransform_def,
    l1InverseFourierTransform_def, integral_polarize (plancherelMeasure μG)
      (hint_hat h₁) (hint_hat h₂) (hint_hat h₃) (hint_hat h₄)]
  refine integral_congr_ae (.of_forall fun χ ↦ ?_); dsimp only
  simp only [l1FourierTransform_selfConv, hhat_lin, h₁, h₂, h₃, h₄, one_mul, neg_mul,
    ← sub_eq_add_neg]
  rw [complex_polarize (l1FourierTransform μG f χ) (l1FourierTransform μG g χ)]; ring

private lemma integrable_l1FourierTransform_mul_star (μG : Measure G) [μG.IsHaarMeasure]
    [μG.Regular] (f g : C_c(G, ℂ)) :
    Integrable (fun χ ↦ l1FourierTransform μG f χ * star (l1FourierTransform μG g χ))
      (plancherelMeasure μG) := by
  have hc := (continuous_l1FourierTransform (f.continuous.integrable_of_hasCompactSupport
    (μ := μG) f.hasCompactSupport)).mul (continuous_star.comp (continuous_l1FourierTransform
      (g.continuous.integrable_of_hasCompactSupport (μ := μG) g.hasCompactSupport)))
  refine ((integrable_norm_sq_l1FourierTransform μG f).add
    (integrable_norm_sq_l1FourierTransform μG g)).mono' hc.aestronglyMeasurable
    (.of_forall fun χ ↦ ?_)
  change ‖l1FourierTransform μG f χ * star (l1FourierTransform μG g χ)‖ ≤
    ‖l1FourierTransform μG f χ‖ ^ 2 + ‖l1FourierTransform μG g χ‖ ^ 2
  rw [norm_mul, norm_star]
  nlinarith [sq_nonneg (‖l1FourierTransform μG f χ‖ - ‖l1FourierTransform μG g χ‖)]

private lemma integral_mul_l1InverseFourierTransform_eq (μG : Measure G) [μG.IsHaarMeasure]
    [μG.Regular] {f : G → ℂ} (hf : Integrable f μG)
    {F : PontryaginDual G → ℂ} (hF : Integrable F (plancherelMeasure μG)) :
    ∫ x, f x * l1InverseFourierTransform (plancherelMeasure μG) F x ∂μG =
      ∫ χ, F χ * (∫ x, f x * (χ x : ℂ) ∂μG) ∂(plancherelMeasure μG) := by
  obtain ⟨H, hH_sc, hf_off⟩ := exists_openSubgroup_isSigmaCompact_forall_ae_eq_zero
    (μ := μG) (ι := Unit) (fun _ ↦ hf.aefinStronglyMeasurable)
  obtain ⟨Hhat, hHhat_sc, hF_off⟩ := exists_openSubgroup_isSigmaCompact_forall_ae_eq_zero
    (μ := plancherelMeasure μG) (ι := Unit) (fun _ ↦ hF.aefinStronglyMeasurable)
  have hf_ae : ∀ᵐ x ∂μG, x ∉ (H : Set G) → f x = 0 :=
    (ae_restrict_iff' H.isOpen.measurableSet.compl).mp (hf_off ())
  have hF_ae : ∀ᵐ χ ∂(plancherelMeasure μG), χ ∉ (Hhat : Set (PontryaginDual G)) → F χ = 0 :=
    (ae_restrict_iff' Hhat.isOpen.measurableSet.compl).mp (hF_off ())
  have _ : SigmaFinite (μG.restrict (H : Set G)) := hH_sc.sigmaFinite_restrict
  have _ : SigmaFinite ((plancherelMeasure μG).restrict (Hhat : Set (PontryaginDual G))) :=
    hHhat_sc.sigmaFinite_restrict
  obtain ⟨K, hKc, hKcov⟩ := hH_sc; obtain ⟨L, hLc, hLcov⟩ := hHhat_sc
  have hchar_meas : AEStronglyMeasurable (fun p : G × PontryaginDual G ↦ (p.2 p.1 : ℂ))
      ((μG.restrict (H : Set G)).prod
        ((plancherelMeasure μG).restrict (Hhat : Set (PontryaginDual G)))) :=
    aestronglyMeasurable_prod_of_continuous_of_exhaustion hKc
      (by simpa [hKcov] using ae_restrict_mem H.isOpen.measurableSet) hLc
      (by simpa [hLcov] using ae_restrict_mem Hhat.isOpen.measurableSet)
      ((continuous_subtypeVal.comp (continuous_eval (F := G →ₜ* Circle))).comp continuous_swap)
  have hprod_int : Integrable (Function.uncurry fun x χ ↦ f x * (F χ * (χ x : ℂ)))
      ((μG.restrict (H : Set G)).prod
        ((plancherelMeasure μG).restrict (Hhat : Set (PontryaginDual G)))) :=
    (hf.norm.integrableOn.mul_prod hF.norm.integrableOn).mono'
      ((hf.aestronglyMeasurable.restrict.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul
        ((hF.aestronglyMeasurable.restrict.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd).mul hchar_meas))
      (.of_forall fun p ↦ by
        change ‖f p.1 * (F p.2 * (p.2 p.1 : ℂ))‖ ≤ ‖f p.1‖ * ‖F p.2‖
        rw [norm_mul, norm_mul, Circle.norm_coe, mul_one])
  have hL1 : ∫ x, f x * l1InverseFourierTransform (plancherelMeasure μG) F x ∂μG =
      ∫ x in (H : Set G), ∫ χ in (Hhat : Set (PontryaginDual G)),
        f x * (F χ * (χ x : ℂ)) ∂(plancherelMeasure μG) ∂μG := by
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero
      (hf_ae.mono fun x hx hn ↦ by rw [hx hn, zero_mul])]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [l1InverseFourierTransform_def, ← integral_const_mul]
    exact (setIntegral_eq_integral_of_ae_compl_eq_zero (hF_ae.mono fun χ hχ hn ↦ by
      rw [hχ hn, zero_mul, mul_zero])).symm
  have hR1 : ∫ χ, F χ * (∫ x, f x * (χ x : ℂ) ∂μG) ∂(plancherelMeasure μG) =
      ∫ χ in (Hhat : Set (PontryaginDual G)), ∫ x in (H : Set G),
        f x * (F χ * (χ x : ℂ)) ∂μG ∂(plancherelMeasure μG) := by
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero
      (hF_ae.mono fun χ hχ hn ↦ by rw [hχ hn, zero_mul])]
    refine integral_congr_ae (.of_forall fun χ ↦ ?_); dsimp only; rw [← integral_const_mul]
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (hf_ae.mono fun x hx hn ↦ by
      rw [hx hn, zero_mul, mul_zero])]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
  rw [hL1, hR1]; exact integral_integral_swap hprod_int

private lemma integral_mul_convStar_eq (μG : Measure G) [μG.IsHaarMeasure] [μG.Regular]
    {f : G → ℂ} (hf : Integrable f μG)
    (hf_hat : Integrable (l1FourierTransform μG f) (plancherelMeasure μG)) (a b : C_c(G, ℂ)) :
    ∫ x, f x * (∫ y, a (x * y) * star (b y) ∂μG) ∂μG =
      ∫ x, l1InverseFourierTransform (plancherelMeasure μG) (l1FourierTransform μG f) x *
        (∫ y, a (x * y) * star (b y) ∂μG) ∂μG := by
  let φ : G → ℂ := fun x ↦ ∫ y, a (x * y) * star (b y) ∂μG
  have hφ_eq : φ = l1InverseFourierTransform (plancherelMeasure μG)
      (fun χ ↦ l1FourierTransform μG a χ * star (l1FourierTransform μG b χ)) :=
    funext fun x ↦ conv_star_eq_l1InverseFourierTransform μG a b x
  have hφ_int : Integrable φ μG := ((hφ_eq ▸ continuous_l1InverseFourierTransform
    (integrable_l1FourierTransform_mul_star μG a b))).integrable_of_hasCompactSupport
      (hasCompactSupport_convStar μG a b)
  have hinv_char (χ : PontryaginDual G) (y : G) : star ((χ⁻¹ y : Circle) : ℂ) = (χ y : ℂ) := by
    change star (((χ y)⁻¹ : Circle) : ℂ) = _
    rw [Circle.coe_inv_eq_conj, RCLike.star_def, Complex.conj_conj]
  have hφ_hat (χ : PontryaginDual G) : ∫ x, φ x * (χ x : ℂ) ∂μG =
      l1FourierTransform μG a χ⁻¹ * star (l1FourierTransform μG b χ⁻¹) := by
    rw [← l1FourierTransform_convStar μG a b χ⁻¹, l1FourierTransform_def]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only [φ]; rw [hinv_char])
  have hlhs : ∫ x, f x * φ x ∂μG = ∫ χ, (l1FourierTransform μG a χ *
      star (l1FourierTransform μG b χ)) * (∫ x, f x * (χ x : ℂ) ∂μG) ∂(plancherelMeasure μG) := by
    rw [hφ_eq]; exact integral_mul_l1InverseFourierTransform_eq μG hf
      (integrable_l1FourierTransform_mul_star μG a b)
  have hrhs : ∫ x, l1InverseFourierTransform (plancherelMeasure μG)
        (l1FourierTransform μG f) x * φ x ∂μG =
      ∫ χ, l1FourierTransform μG f χ * (∫ x, φ x * (χ x : ℂ) ∂μG) ∂(plancherelMeasure μG) := by
    rw [integral_congr_ae (.of_forall fun x ↦ mul_comm _ (φ x))]
    exact integral_mul_l1InverseFourierTransform_eq μG hφ_int hf_hat
  change ∫ x, f x * φ x ∂μG =
    ∫ x, l1InverseFourierTransform (plancherelMeasure μG) (l1FourierTransform μG f) x * φ x ∂μG
  rw [hlhs, hrhs]; simp_rw [hφ_hat]
  rw [← integral_inv_eq_self (μ := plancherelMeasure μG)
    (fun χ ↦ l1FourierTransform μG f χ *
      (l1FourierTransform μG a χ⁻¹ * star (l1FourierTransform μG b χ⁻¹)))]
  refine integral_congr_ae (.of_forall fun χ ↦ ?_); dsimp only
  rw [inv_inv, mul_comm (l1FourierTransform μG f χ⁻¹)]; congr 1; rw [l1FourierTransform_def]
  exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hinv_char])

omit [CommGroup G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
private lemma integrable_cc_mul_left {h f : G → ℂ} {μG : Measure G}
    (hf : Integrable f μG) (hhc : Continuous h) (hhs : HasCompactSupport h) :
    Integrable (fun x ↦ h x * f x) μG := by
  obtain ⟨Mh, hMh⟩ := hhc.bounded_above_of_compact_support hhs
  exact (hf.norm.const_mul Mh).mono' (hhc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (.of_forall fun x ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hMh x) (norm_nonneg _))

omit [CommGroup G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
private lemma integrable_ccOfReal_mul {φ : C_c(G, ℝ)} {g : G → ℂ} {μG : Measure G}
    [IsFiniteMeasureOnCompacts μG] (hg : Continuous g) :
    Integrable (fun x ↦ (φ x : ℂ) * g x) μG :=
  ((Complex.continuous_ofReal.comp φ.continuous).mul hg).integrable_of_hasCompactSupport
    ((HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun x hx ↦ by
      by_contra hn; exact hx (by simp [image_eq_zero_of_notMem_tsupport hn])).mul_right)

private lemma integral_cc_mul_eq_l1InverseFourierTransform (μG : Measure G) [μG.IsHaarMeasure]
    [μG.Regular] {f : G → ℂ} (hf : Integrable f μG)
    (hf_hat : Integrable (l1FourierTransform μG f) (plancherelMeasure μG)) (ψ : C_c(G, ℝ)) :
    ∫ x, (ψ x : ℂ) * f x ∂μG =
      ∫ x, (ψ x : ℂ) *
        l1InverseFourierTransform (plancherelMeasure μG) (l1FourierTransform μG f) x ∂μG := by
  let g : G → ℂ := l1InverseFourierTransform (plancherelMeasure μG) (l1FourierTransform μG f)
  have hg_cont : Continuous g := continuous_l1InverseFourierTransform hf_hat
  let ψc : C_c(G, ℂ) := ccOfReal ψ
  obtain ⟨V₀, hV₀_comp, hV₀_nhds⟩ := exists_compact_mem_nhds (1 : G)
  let S : Set G := (fun p : G × G ↦ p.1 * p.2⁻¹) '' (tsupport (ψ : G → ℝ) ×ˢ V₀)
  have hS_comp : IsCompact S :=
    (ψ.hasCompactSupport.prod hV₀_comp).image (continuous_fst.mul continuous_snd.inv)
  have hS_meas : MeasurableSet S := hS_comp.isClosed.measurableSet
  obtain ⟨Mg, hMg⟩ := hS_comp.exists_bound_of_continuousOn hg_cont.continuousOn
  suffices hdiff : ‖(∫ x, (ψ x : ℂ) * f x ∂μG) - ∫ x, (ψ x : ℂ) * g x ∂μG‖ = 0 from
    sub_eq_zero.mp (norm_eq_zero.mp hdiff)
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _); rw [zero_add]
  let C : ℝ := (∫ x, ‖f x‖ ∂μG) + max Mg 0 * μG.real S + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ ∫ x, ‖f x‖ ∂μG := integral_nonneg fun _ ↦ norm_nonneg _
    have h2 : 0 ≤ max Mg 0 * μG.real S := mul_nonneg (le_max_right _ _) measureReal_nonneg; linarith
  let η : ℝ := ε / (2 * C); have hη : 0 < η := by positivity
  have hnear : ∀ᶠ y in 𝓝 (1 : G), ∀ x ∈ S, ‖(ψ (x * y) : ℂ) - (ψ x : ℂ)‖ < η :=
    hS_comp.eventually_forall_of_forall_eventually fun x _ ↦
      (((Complex.continuous_ofReal.comp
        (ψ.continuous.comp (continuous_snd.mul continuous_fst))).sub
          (Complex.continuous_ofReal.comp
            (ψ.continuous.comp continuous_snd))).norm).continuousAt.eventually
              (isOpen_Iio.mem_nhds (by simpa using hη))
  obtain ⟨W, hW_sub, hW_open, h1W⟩ :=
    mem_nhds_iff.mp ((Filter.eventually_mem_set.mpr hV₀_nhds).and hnear)
  let U : TopologicalSpace.OpenNhdsOf (1 : G) := ⟨⟨W, hW_open⟩, h1W⟩
  let kR : C_c(G, ℝ) := μG.approximateIdentity U; let kC : C_c(G, ℂ) := ccOfReal kR
  let φ : G → ℂ := fun x ↦ ∫ y, ψc (x * y) * star (kC y) ∂μG
  have hφ_supp_S (x : G) (hxS : x ∉ S) : φ x = 0 := by
    have hz (y : G) : ψc (x * y) * star (kC y) = 0 := by
      change (ψ (x * y) : ℂ) * star (kR y : ℂ) = 0
      by_cases hy : y ∈ tsupport (kR : G → ℝ)
      · rw [image_eq_zero_of_notMem_tsupport (fun hm ↦
          hxS ⟨(x * y, y), ⟨hm, (hW_sub (μG.tsupport_approximateIdentity_subset U hy)).1⟩,
            by simp⟩), Complex.ofReal_zero, zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport hy, Complex.ofReal_zero, star_zero, mul_zero]
    change ∫ y, ψc (x * y) * star (kC y) ∂μG = 0; simp_rw [hz]; simp
  have hψ_supp_S (x : G) (hxS : x ∉ S) : (ψ x : ℂ) = 0 := by
    rw [image_eq_zero_of_notMem_tsupport
      (fun hm ↦ hxS ⟨(x, 1), ⟨hm, mem_of_mem_nhds hV₀_nhds⟩, by simp⟩), Complex.ofReal_zero]
  have hφ_sub_le (x : G) : ‖φ x - (ψ x : ℂ)‖ ≤ η := by
    by_cases hxS : x ∈ S
    · have hk_int : Integrable (kR : G → ℝ) μG :=
        kR.continuous.integrable_of_hasCompactSupport (μ := μG) kR.hasCompactSupport
      have hcomp : ∫ y, (kR y : ℂ) ∂μG = ((∫ y, kR y ∂μG : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm hk_int
      have hk1 : ∫ y, (kR y : ℂ) ∂μG = 1 := by
        rw [hcomp, μG.integral_approximateIdentity U, Complex.ofReal_one]
      have hdiff_eq : φ x - (ψ x : ℂ) = ∫ y, ((ψ (x * y) : ℂ) - (ψ x : ℂ)) * (kR y : ℂ) ∂μG := by
        have hint1 : Integrable (fun y : G ↦ (ψ (x * y) : ℂ) * (kR y : ℂ)) μG :=
          ((Complex.continuous_ofReal.comp (ψ.continuous.comp (continuous_const_mul x))).mul
            (Complex.continuous_ofReal.comp kR.continuous)).integrable_of_hasCompactSupport
            (kC.hasCompactSupport.mul_left)
        have hφx : φ x = ∫ y, (ψ (x * y) : ℂ) * (kR y : ℂ) ∂μG := integral_congr_ae (.of_forall
          fun y ↦ by
            change (ψ (x * y) : ℂ) * star (kR y : ℂ) = _
            rw [Complex.star_def, Complex.conj_ofReal])
        have hψx : (ψ x : ℂ) = ∫ y, (ψ x : ℂ) * (kR y : ℂ) ∂μG := by
          rw [integral_const_mul, hk1, mul_one]
        calc φ x - (ψ x : ℂ)
            = (∫ y, (ψ (x * y) : ℂ) * (kR y : ℂ) ∂μG) - ∫ y, (ψ x : ℂ) * (kR y : ℂ) ∂μG := by
              rw [hφx, ← hψx]
          _ = ∫ y, ((ψ (x * y) : ℂ) * (kR y : ℂ) - (ψ x : ℂ) * (kR y : ℂ)) ∂μG :=
              (integral_sub hint1 ((Complex.ofRealCLM.integrable_comp hk_int).const_mul _)).symm
          _ = ∫ y, ((ψ (x * y) : ℂ) - (ψ x : ℂ)) * (kR y : ℂ) ∂μG :=
              integral_congr_ae (.of_forall fun y ↦ by dsimp only; ring)
      have hint_lhs : Integrable (fun y : G ↦ ((ψ (x * y) : ℂ) - (ψ x : ℂ)) * (kR y : ℂ)) μG :=
        (((Complex.continuous_ofReal.comp (ψ.continuous.comp (continuous_const_mul x))).sub
          continuous_const).mul
          (Complex.continuous_ofReal.comp kR.continuous)).integrable_of_hasCompactSupport
          (kC.hasCompactSupport.mul_left)
      rw [hdiff_eq]
      calc ‖∫ y, ((ψ (x * y) : ℂ) - (ψ x : ℂ)) * (kR y : ℂ) ∂μG‖
          ≤ ∫ y, ‖((ψ (x * y) : ℂ) - (ψ x : ℂ)) * (kR y : ℂ)‖ ∂μG :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y, η * kR y ∂μG := integral_mono hint_lhs.norm (hk_int.const_mul η) fun y ↦ by
            by_cases hy : y ∈ tsupport (kR : G → ℝ)
            · have hk0 :=
                CompactlySupportedContinuousMap.le_def.1 (μG.approximateIdentity_nonneg U) y
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk0]
              exact mul_le_mul_of_nonneg_right
                ((hW_sub (μG.tsupport_approximateIdentity_subset U hy)).2 x hxS).le hk0
            · rw [image_eq_zero_of_notMem_tsupport hy, Complex.ofReal_zero, mul_zero,
                norm_zero, mul_zero]
        _ = η := by rw [integral_const_mul, μG.integral_approximateIdentity U, mul_one]
    · rw [hφ_supp_S x hxS, hψ_supp_S x hxS, sub_self, norm_zero]; exact hη.le
  have hφ_cont : Continuous φ := by
    rw [show φ = l1InverseFourierTransform (plancherelMeasure μG)
      (fun χ ↦ l1FourierTransform μG ψc χ * star (l1FourierTransform μG kC χ)) from
        funext fun x ↦ conv_star_eq_l1InverseFourierTransform μG ψc kC x]
    exact continuous_l1InverseFourierTransform (integrable_l1FourierTransform_mul_star μG ψc kC)
  have hφ_supp : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact hS_comp
    fun x hx ↦ by by_contra hxS; exact hx (hφ_supp_S x hxS)
  have hψ_f_int : Integrable (fun x ↦ (ψ x : ℂ) * f x) μG :=
    integrable_cc_mul_left hf (Complex.continuous_ofReal.comp ψ.continuous) ψc.hasCompactSupport
  have hφ_f_int : Integrable (fun x ↦ φ x * f x) μG := integrable_cc_mul_left hf hφ_cont hφ_supp
  have hψ_g_int := integrable_ccOfReal_mul (μG := μG) (φ := ψ) hg_cont
  have hφ_g_int : Integrable (fun x ↦ φ x * g x) μG :=
    (hφ_cont.mul hg_cont).integrable_of_hasCompactSupport (hφ_supp.mul_right)
  have htest' : ∫ x, φ x * f x ∂μG = ∫ x, φ x * g x ∂μG := by
    rw [integral_congr_ae (.of_forall fun x ↦ mul_comm (φ x) (f x)),
      integral_mul_convStar_eq μG hf hf_hat ψc kC]
    exact integral_congr_ae (.of_forall fun x ↦ mul_comm (g x) (φ x))
  have hpart1 : ‖(∫ x, (ψ x : ℂ) * f x ∂μG) - ∫ x, φ x * f x ∂μG‖ ≤ η * ∫ x, ‖f x‖ ∂μG := by
    simpa [integral_const_mul] using norm_integral_sub_mul_le hψ_f_int hφ_f_int
      (hf.norm.const_mul η) fun x ↦ by
        rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right (hφ_sub_le x) (norm_nonneg _)
  have hpart2 : ‖(∫ x, φ x * g x ∂μG) - ∫ x, (ψ x : ℂ) * g x ∂μG‖ ≤
      η * (max Mg 0 * μG.real S) := by
    have hind := norm_integral_sub_mul_le hφ_g_int hψ_g_int
      ((integrableOn_const hS_comp.measure_lt_top.ne).integrable_indicator hS_meas)
      (k := S.indicator fun _ ↦ η * max Mg 0) fun x ↦ by
        by_cases hxS : x ∈ S
        · rw [Set.indicator_of_mem hxS]
          exact mul_le_mul (hφ_sub_le x) ((hMg x hxS).trans (le_max_left _ _)) (norm_nonneg _) hη.le
        · rw [Set.indicator_of_notMem hxS, hφ_supp_S x hxS, hψ_supp_S x hxS, sub_self,
            norm_zero, zero_mul]
    rw [integral_indicator_const _ hS_meas, smul_eq_mul] at hind; exact hind.trans_eq (by ring)
  calc ‖(∫ x, (ψ x : ℂ) * f x ∂μG) - ∫ x, (ψ x : ℂ) * g x ∂μG‖
      = ‖((∫ x, (ψ x : ℂ) * f x ∂μG) - ∫ x, φ x * f x ∂μG) +
          ((∫ x, φ x * g x ∂μG) - ∫ x, (ψ x : ℂ) * g x ∂μG)‖ := by rw [htest']; ring_nf
    _ ≤ ‖(∫ x, (ψ x : ℂ) * f x ∂μG) - ∫ x, φ x * f x ∂μG‖ +
          ‖(∫ x, φ x * g x ∂μG) - ∫ x, (ψ x : ℂ) * g x ∂μG‖ := norm_add_le _ _
    _ ≤ η * ∫ x, ‖f x‖ ∂μG + η * (max Mg 0 * μG.real S) := add_le_add hpart1 hpart2
    _ ≤ η * C := by dsimp [C]; nlinarith [hη]
    _ = ε / 2 := by dsimp [η]; field_simp [hC_pos.ne']
    _ ≤ ε := by linarith

/-- **Almost everywhere Fourier Inversion Theorem**: for any `f : G → ℂ` with `Integrable f μG`
and `Integrable (l1FourierTransform μG f) (plancherelMeasure μG)`,
`f =ᵐ[μG] l1InverseFourierTransform (plancherelMeasure μG) (l1FourierTransform μG f)`. -/
theorem ae_eq_l1InverseFourierTransform_l1FourierTransform (μG : Measure G) [μG.IsHaarMeasure]
    [μG.Regular] {f : G → ℂ} (hf : Integrable f μG)
    (hf_hat : Integrable (l1FourierTransform μG f) (plancherelMeasure μG)) :
    f =ᵐ[μG] l1InverseFourierTransform (plancherelMeasure μG) (l1FourierTransform μG f) := by
  let g : G → ℂ := l1InverseFourierTransform (plancherelMeasure μG) (l1FourierTransform μG f)
  have hg_cont : Continuous g := continuous_l1InverseFourierTransform hf_hat
  have hae_on_compact (K : Set G) (hK : IsCompact K) : f =ᵐ[μG.restrict K] g := by
    obtain ⟨U, hU_open, hKU, _⟩ := exists_open_between_and_isCompact_closure hK isOpen_univ
      (subset_univ K)
    obtain ⟨ρ, hρK, _, hρ_supp, _⟩ := exists_continuous_one_zero_of_isCompact hK
      hU_open.isClosed_compl (disjoint_compl_right_iff_subset.mpr hKU)
    let ρc : C_c(G, ℝ) := ⟨ρ, hρ_supp⟩
    have hρ_int : Integrable (fun x ↦ (ρ x : ℂ) * (f x - g x)) μG :=
      ((integrable_cc_mul_left hf (Complex.continuous_ofReal.comp ρ.continuous)
        (ccOfReal ρc).hasCompactSupport).sub
        (integrable_ccOfReal_mul (μG := μG) (φ := ρc) hg_cont)).congr
          (.of_forall fun x ↦ (mul_sub _ _ _).symm)
    have hzero : (fun x ↦ (ρ x : ℂ) * (f x - g x)) =ᵐ[μG] 0 := by
      refine hρ_int.ae_eq_zero_of_forall_integral_hasCompactSupport_smul_eq_zero fun φ hφc hφs ↦ ?_
      let ψ : C_c(G, ℝ) := ⟨⟨fun x ↦ φ x * ρ x, hφc.mul ρ.continuous⟩, hφs.mul_right⟩
      have h1 : Integrable (fun x ↦ (ψ x : ℂ) * f x) μG :=
        integrable_cc_mul_left hf (Complex.continuous_ofReal.comp ψ.continuous)
          (ccOfReal ψ).hasCompactSupport
      have h2 := integrable_ccOfReal_mul (μG := μG) (φ := ψ) hg_cont
      have hstep : (fun x ↦ φ x • ((ρ x : ℂ) * (f x - g x))) =
          fun x ↦ (ψ x : ℂ) * f x - (ψ x : ℂ) * g x := by
        ext x; change (φ x : ℂ) * ((ρ x : ℂ) * (f x - g x)) =
          ((φ x * ρ x : ℝ) : ℂ) * f x - ((φ x * ρ x : ℝ) : ℂ) * g x
        rw [Complex.ofReal_mul]; ring
      rw [hstep, integral_sub h1 h2, integral_cc_mul_eq_l1InverseFourierTransform μG hf hf_hat ψ,
        sub_self]
    filter_upwards [ae_restrict_of_ae hzero, ae_restrict_mem hK.isClosed.measurableSet]
      with x hx hxK
    change (ρ x : ℂ) * (f x - g x) = 0 at hx
    have hρ1 : ρ x = 1 := hρK hxK
    rw [hρ1, Complex.ofReal_one, one_mul, sub_eq_zero] at hx; exact hx
  obtain ⟨H₀, ⟨Kn, hKn_comp, hKn_cov⟩, hf_H₀⟩ :=
    exists_openSubgroup_isSigmaCompact_forall_ae_eq_zero
      (μ := μG) (ι := Unit) (fun _ ↦ hf.aefinStronglyMeasurable)
  have hf_off : f =ᵐ[μG.restrict (H₀ : Set G)ᶜ] 0 := hf_H₀ ()
  have hae_H₀ : f =ᵐ[μG.restrict (H₀ : Set G)] g := by
    rw [← hKn_cov]
    exact (ae_restrict_iUnion_iff Kn (fun x ↦ f x = g x)).mpr fun n ↦
      hae_on_compact (Kn n) (hKn_comp n)
  have hg_off (x : G) (hx : x ∉ (H₀ : Set G)) : g x = 0 := by
    obtain ⟨V, hV_comp, hV_int, hV_sub⟩ := exists_compact_subset H₀.isClosed.isOpen_compl hx
    have hgV : g =ᵐ[μG.restrict V] 0 :=
      (hae_on_compact V hV_comp).symm.trans (ae_restrict_of_ae_restrict_of_subset hV_sub hf_off)
    by_contra hgx
    have hpos := (isOpen_interior.inter (isOpen_ne_fun hg_cont continuous_const)).measure_pos μG
      ⟨x, hV_int, hgx⟩
    have h1 : μG.restrict V {y : G | g y ≠ 0} = 0 := ae_iff.mp hgV
    rw [Measure.restrict_apply (isOpen_ne_fun hg_cont continuous_const).measurableSet] at h1
    exact hpos.ne'
      (measure_mono_null (inter_subset_inter_left _ interior_subset) (inter_comm _ _ ▸ h1))
  refine ae_of_ae_restrict_of_ae_restrict_compl (H₀ : Set G) hae_H₀ ?_
  filter_upwards [hf_off, ae_restrict_mem H₀.isOpen.measurableSet.compl] with x hfx hx
  change f x = 0 at hfx; change f x = g x; rw [hfx, hg_off x hx]

/-- **Pointwise Fourier Inversion Theorem for continuous functions**: if `f : G → ℂ` is continuous
and integrable with respect to `μG`, and its Fourier transform `l1FourierTransform μG f` is
integrable with respect to `plancherelMeasure μG`, then
`f x = l1InverseFourierTransform (plancherelMeasure μG) (l1FourierTransform μG f) x` for every
`x : G`. -/
theorem eq_l1InverseFourierTransform_l1FourierTransform_of_continuous (μG : Measure G)
    [μG.IsHaarMeasure] [μG.Regular] {f : G → ℂ} (hcont : Continuous f) (hf : Integrable f μG)
    (hf_hat : Integrable (l1FourierTransform μG f) (plancherelMeasure μG)) (x : G) :
    f x = l1InverseFourierTransform (plancherelMeasure μG) (l1FourierTransform μG f) x :=
  congrFun ((hcont.ae_eq_iff_eq μG (continuous_l1InverseFourierTransform hf_hat)).mp
    (ae_eq_l1InverseFourierTransform_l1FourierTransform μG hf hf_hat)) x

end FourierInversion

end PontryaginDual
