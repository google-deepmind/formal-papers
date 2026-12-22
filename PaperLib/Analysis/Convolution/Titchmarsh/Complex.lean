module

public import PaperLib.Analysis.Convolution.Titchmarsh.InitialZero

import PaperLib.Analysis.Convolution.Titchmarsh.Phragmen
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Convolution.Holder
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Complex-Valued Causal Convolutions and Left-Supported Whole-Line Kernels

This module develops the complex-valued forward causal convolution
`posConvolution f g (ContinuousLinearMap.mul ℝ ℂ) volume` and the whole-line left-supported
complex convolution `f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g`:

1. **Evaluation, continuity, Young bounds, and associativity**: interval-integral evaluation,
   commutativity, truncation bridges to `f ⋆[mul ℂ ℂ, volume] g`, `C([0, T])` continuity and
   supremum bounds when one factor is continuous and the other is integrable, `Lᵖ([0, T])` Young
   estimates, and associative laws on `(0, T)` and `[0, T]`.
2. **Complex Phragmén theorem, self-convolution vanishing, and Mikusiński's multiplier**: bounded
   exponential moments over `ℂ`, self-convolution vanishing on `[0, a]` from `[0, 2a]`,
   Mikusiński's `s ↦ s * f s` bootstrap, and continuous product vanishing for `u + v ≤ T`.
3. **Complex finite-interval, iterated, and half-line Titchmarsh theorems**: norm-based
   initial-vanishing characterizations, finite-horizon `L¹(0, T)` equivalence and exact
   `min(T, ℓ_T(‖f‖) + ℓ_T(‖g‖))` additivity, `m`-fold iterated causal convolution vanishing, and
   the half-line domain-of-integrity theorem on `L¹_loc([0, ∞); ℂ)`.
4. **Whole-line left-supported `LocallyIntegrable` convolutions and witnesses**: shift
   identification with `posConvolution`, causal support propagation to `(-∞, a + b)`, local
   integrability, commutativity, almost-everywhere associativity, whole-line Titchmarsh uniqueness,
   and concrete sharpness and oscillatory exponential witnesses.

## Main declarations

* `posConvolution_mul_complex_apply_of_pos`, `posConvolution_mul_complex_comm`,
  `posConvolution_mul_complex_eq_convolution_of_nonpos`,
  `posConvolution_mul_complex_eq_convolution_indicator_Ioo`,
  `continuousOn_posConvolution_mul_complex_of_continuousOn_of_integrableOn`,
  `norm_posConvolution_mul_complex_le_of_norm_le`, `eLpNorm_posConvolution_mul_complex_Icc_le`,
  `memLp_posConvolution_mul_complex_Icc`, `posConvolution_mul_complex_assoc_ae_Ioo`,
  `posConvolution_mul_complex_assoc_eqOn_Icc`
* `eqOn_zero_of_norm_integral_exp_mul_complex_le`,
  `eqOn_zero_of_posConvolution_self_complex_eq_zero`,
  `posConvolution_mul_id_left_complex_eq_zero`,
  `mul_eq_zero_of_posConvolution_complex_eq_zero_of_continuousOn`
* `min_le_initialZeroLen_norm_posConvolution_complex`,
  `posConvolution_complex_ae_eq_zero_Ioo_iff`, `initialZeroLen_norm_posConvolution_complex_eq_min`,
  `iteratedPosConvolutionComplex`, `initialZeroLen_norm_iteratedPosConvolutionComplex_eq_min`,
  `iteratedPosConvolutionComplex_ae_eq_zero_Ioo_iff`,
  `le_sum_initialZeroLen_of_iteratedPosConvolutionComplex_ae_eq_zero`,
  `ae_eq_zero_or_ae_eq_zero_of_posConvolution_complex_ae_eq_zero_Ioi`,
  `posConvolution_complex_ae_eq_zero_Ioi_iff`
* `leftSupported_convolution_mul_complex_eq_posConvolution`,
  `leftSupported_convolution_mul_complex_eqOn_zero_Iio`,
  `leftSupported_convolution_mul_complex_ae_eq_zero_Iio`,
  `locallyIntegrable_leftSupported_convolution_mul_complex`,
  `leftSupported_convolution_mul_complex_assoc_ae`,
  `ae_eq_zero_or_ae_eq_zero_of_leftSupported_convolution_complex_ae_eq_zero`,
  `leftSupported_convolution_complex_ae_eq_zero_iff`,
  `half_horizon_indicator_complex_self_posConvolution_witness`,
  `initialZeroLen_norm_exp_I_mul_ofReal`, `posConvolution_exp_I_mul_ofReal_self`,
  `posConvolution_exp_I_mul_ofReal_ae_eq_zero_Ioo_iff`

## References

* Ceren Özden, Arran Fernandez, *Unique axiomatisation of fractional integral operators on the
  real line*, arXiv:2608.00021 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Set Filter ContinuousLinearMap
open scoped Topology Convolution ENNReal

/-! ### Complex Forward Convolution: Evaluation, Continuity, Young Bounds, and Associativity -/

section PosConvolutionComplexBasic

private lemma ind_Ioo_nonpos (T : ℝ) (f : ℝ → ℂ) : ∀ x ≤ 0, (Ioo 0 T).indicator f x = 0 :=
  fun _ hx ↦ indicator_of_notMem (fun h : _ ∈ Ioo 0 T ↦ hx.not_gt h.1) f

private lemma mul_complex_eq_lsmul : mul ℂ ℂ = lsmul ℂ ℂ := by ext; simp

/-- For `0 < τ`, `posConvolution f g (mul ℝ ℂ) volume τ = ∫ s in 0..τ, f s * g (τ - s)`. -/
theorem posConvolution_mul_complex_apply_of_pos (f g : ℝ → ℂ) {τ : ℝ} (hτ : 0 < τ) :
    posConvolution f g (mul ℝ ℂ) volume τ = ∫ s in (0 : ℝ)..τ, f s * g (τ - s) :=
  posConvolution_apply_of_pos f g (mul ℝ ℂ) volume hτ

/-- For `0 ≤ τ`, `posConvolution f g (mul ℝ ℂ) volume τ = ∫ s in 0..τ, f s * g (τ - s)`. -/
theorem posConvolution_mul_complex_eq_intervalIntegral_of_nonneg (f g : ℝ → ℂ) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    posConvolution f g (mul ℝ ℂ) volume τ = ∫ s in (0 : ℝ)..τ, f s * g (τ - s) := by
  rcases eq_or_lt_of_le hτ with rfl | hpos; · simp
  exact posConvolution_mul_complex_apply_of_pos f g hpos

/-- Reflected formula: for `0 ≤ τ`, `posConvolution f g (mul ℝ ℂ) volume τ =
∫ s in 0..τ, f (τ - s) * g s`. -/
theorem posConvolution_mul_complex_eq_intervalIntegral_swap_of_nonneg (f g : ℝ → ℂ) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    posConvolution f g (mul ℝ ℂ) volume τ = ∫ s in (0 : ℝ)..τ, f (τ - s) * g s := by
  rw [posConvolution_mul_complex_eq_intervalIntegral_of_nonneg f g hτ]
  simpa only [sub_self, sub_zero, sub_sub_cancel] using
    (intervalIntegral.integral_comp_sub_left (fun u ↦ f u * g (τ - u)) τ (a := 0) (b := τ)).symm

/-- Commutativity of complex forward convolution on `ℝ` with respect to Lebesgue measure. -/
theorem posConvolution_mul_complex_comm (f g : ℝ → ℂ) :
    posConvolution f g (mul ℝ ℂ) volume = posConvolution g f (mul ℝ ℂ) volume := by
  ext τ; rcases le_or_gt τ 0 with hτ | hτ
  · rw [posConvolution_apply_of_nonpos _ _ _ _ hτ, posConvolution_apply_of_nonpos _ _ _ _ hτ]
  · rw [posConvolution_mul_complex_eq_intervalIntegral_swap_of_nonneg f g hτ.le,
      posConvolution_mul_complex_eq_intervalIntegral_of_nonneg g f hτ.le]
    exact intervalIntegral.integral_congr fun s _ ↦ mul_comm (f (τ - s)) (g s)

/-- Whole-line complex convolutions paired via `mul ℂ ℂ` and `mul ℝ ℂ` coincide identically. -/
theorem convolution_mul_complex_eq_mul_real (f g : ℝ → ℂ) (ν : Measure ℝ) :
    (f ⋆[mul ℂ ℂ, ν] g) = (f ⋆[mul ℝ ℂ, ν] g) := by
  ext x; simp only [convolution_def, mul_apply']

/-- Commutativity of whole-line Lebesgue complex convolution on `ℝ`. -/
theorem convolution_mul_complex_comm (f g : ℝ → ℂ) :
    (f ⋆[mul ℂ ℂ, volume] g) = (g ⋆[mul ℂ ℂ, volume] f) :=
  (convolution_symm (mul ℂ ℂ) flip_mul).symm

/-- If `f, g : ℝ → ℂ` vanish on `(-∞, 0]`, their forward and whole-line convolutions agree. -/
theorem posConvolution_mul_complex_eq_convolution_of_nonpos {f g : ℝ → ℂ}
    (hf : ∀ x ≤ 0, f x = 0) (hg : ∀ x ≤ 0, g x = 0) :
    posConvolution f g (mul ℝ ℂ) volume = f ⋆[mul ℂ ℂ, volume] g := by
  have h_ind : ∀ u : ℝ → ℂ, (∀ x ≤ 0, u x = 0) → (Ioi (0 : ℝ)).indicator u = u := fun u hu ↦ by
    ext x; by_cases hx : 0 < x
    · exact indicator_of_mem (mem_Ioi.mpr hx) u
    · exact (indicator_of_notMem (mem_Ioi.not.mpr hx) u).trans (hu x (not_lt.mp hx)).symm
  rw [convolution_mul_complex_eq_mul_real, posConvolution_eq_convolution_indicator f g (mul ℝ ℂ)
    volume, h_ind f hf, h_ind g hg]

/-- If `f, g : ℝ → ℂ` vanish on `(-∞, 0]`, then `f ⋆[mul ℂ ℂ, volume] g` vanishes on `(-∞, 0]`. -/
theorem convolution_mul_complex_eq_zero_of_nonpos {f g : ℝ → ℂ}
    (hf : ∀ x ≤ 0, f x = 0) (hg : ∀ x ≤ 0, g x = 0) {x : ℝ} (hx : x ≤ 0) :
    (f ⋆[mul ℂ ℂ, volume] g) x = 0 := by
  rw [← posConvolution_mul_complex_eq_convolution_of_nonpos hf hg]
  exact posConvolution_apply_of_nonpos _ _ _ _ hx

private lemma conv_ind_Ioo_nonpos (T : ℝ) (f g : ℝ → ℂ) :
    ∀ x ≤ 0, ((Ioo 0 T).indicator f ⋆[mul ℂ ℂ, volume] (Ioo 0 T).indicator g) x = 0 :=
  fun _ hx ↦ convolution_mul_complex_eq_zero_of_nonpos (ind_Ioo_nonpos T f) (ind_Ioo_nonpos T g) hx

/-- For `0 ≤ τ ≤ T`, `posConvolution f g (mul ℝ ℂ) volume τ` agrees with the whole-line
convolution of `(Set.Ioo 0 T).indicator f` and `(Set.Ioo 0 T).indicator g`. -/
theorem posConvolution_mul_complex_eq_convolution_indicator_Ioo {T : ℝ} (f g : ℝ → ℂ) {τ : ℝ}
    (h0 : 0 ≤ τ) (hT : τ ≤ T) :
    posConvolution f g (mul ℝ ℂ) volume τ =
      ((Ioo 0 T).indicator f ⋆[mul ℂ ℂ, volume] (Ioo 0 T).indicator g) τ := by
  rw [← posConvolution_mul_complex_eq_convolution_of_nonpos (ind_Ioo_nonpos T f)
    (ind_Ioo_nonpos T g)]
  rcases eq_or_lt_of_le h0 with rfl | hpos; · simp
  rw [posConvolution_mul_complex_apply_of_pos _ _ hpos,
    posConvolution_mul_complex_apply_of_pos _ _ hpos,
    intervalIntegral.integral_of_le hpos.le, intervalIntegral.integral_of_le hpos.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  rw [indicator_of_mem (show s ∈ Ioo 0 T from ⟨hs.1, hs.2.trans_le hT⟩),
    indicator_of_mem
      (show τ - s ∈ Ioo 0 T from ⟨sub_pos.mpr hs.2, (sub_lt_self τ hs.1).trans_le hT⟩)]

private lemma continuous_conv_complex_of_integrable_of_bdd {f g : ℝ → ℂ} {M : ℝ}
    (hf : Integrable f volume) (hg : AEStronglyMeasurable g volume) (hgM : ∀ x, ‖g x‖ ≤ M) :
    Continuous (f ⋆[mul ℂ ℂ, volume] g) := by
  rw [continuous_iff_continuousAt]; intro x₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) (by
    simpa only [zero_mul] using
      (hf.comp_neg.tendsto_integral_norm_translate_sub tendsto_id (b := x₀)).mul_const M)
  have hex (y : ℝ) : Integrable (fun t ↦ f (y - t) * g t) volume := by
    simpa only [mul_apply', sub_sub_cancel] using
      (convolutionExists_of_integrable_of_ae_norm_le (mul ℂ ℂ) hf hg (.of_forall hgM)
        y).integrable.comp_sub_left y
  rw [convolution_eq_swap, convolution_eq_swap]; simp only [mul_apply']
  rw [← integral_sub (hex x) (hex x₀), ← integral_mul_const]
  refine norm_integral_le_of_norm_le (((hf.comp_neg.comp_sub_right x).sub
    (hf.comp_neg.comp_sub_right x₀)).norm.mul_const M) (.of_forall fun t ↦ ?_)
  simpa only [Function.comp_apply, id_eq, neg_sub, ← sub_mul, norm_mul] using
    mul_le_mul_of_nonneg_left (hgM t) (norm_nonneg _)

private lemma integrable_and_bdd_ind_Ioo_complex {T : ℝ} {u : ℝ → ℂ}
    (hu : ContinuousOn u (Icc 0 T)) :
    Integrable ((Ioo 0 T).indicator u) volume ∧ ∃ M ≥ 0, ∀ x, ‖(Ioo 0 T).indicator u x‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine ⟨(integrable_indicator_iff measurableSet_Ioo).mpr
    ((hu.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self), max M₀ 0, le_max_right M₀ 0,
    fun x ↦ ?_⟩
  by_cases hx : x ∈ Ioo 0 T
  · rw [indicator_of_mem hx]; exact (hM₀ x (Ioo_subset_Icc_self hx)).trans (le_max_left _ _)
  · simp [hx]

/-- If `f, g ∈ L¹((0, T); ℂ)`, then `posConvolution f g (mul ℝ ℂ) volume ∈ L¹((0, T); ℂ)`. -/
theorem integrableOn_posConvolution_mul_complex_Ioo {T : ℝ} {f g : ℝ → ℂ}
    (hf : IntegrableOn f (Ioo 0 T) volume) (hg : IntegrableOn g (Ioo 0 T) volume) :
    IntegrableOn (posConvolution f g (mul ℝ ℂ) volume) (Ioo 0 T) volume :=
  ((((integrable_indicator_iff measurableSet_Ioo).mpr hf).integrable_convolution (mul ℂ ℂ)
    ((integrable_indicator_iff measurableSet_Ioo).mpr hg)).integrableOn).congr_fun
    (fun _ hτ ↦ (posConvolution_mul_complex_eq_convolution_indicator_Ioo f g hτ.1.le hτ.2.le).symm)
    measurableSet_Ioo

/-- If `f : ℝ → ℂ` is continuous on `[0, T]` and `g : ℝ → ℂ` is integrable on `(0, T)`, then
`posConvolution f g (mul ℝ ℂ) volume` is continuous on `[0, T]`. -/
theorem continuousOn_posConvolution_mul_complex_of_continuousOn_of_integrableOn {T : ℝ}
    {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 T)) (hg : IntegrableOn g (Ioo 0 T) volume) :
    ContinuousOn (posConvolution f g (mul ℝ ℂ) volume) (Icc 0 T) := by
  obtain ⟨hF_int, _, _, hF_bdd⟩ := integrable_and_bdd_ind_Ioo_complex hf
  have hG_int : Integrable ((Ioo 0 T).indicator g) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hg
  refine (continuous_conv_complex_of_integrable_of_bdd hG_int hF_int.aestronglyMeasurable
    hF_bdd).continuousOn.congr fun τ hτ ↦ ?_
  rw [posConvolution_mul_complex_eq_convolution_indicator_Ioo f g hτ.1 hτ.2,
    convolution_mul_complex_comm]

/-- Supremum bound for complex forward convolution on `[0, T]` when `‖f t‖ ≤ C` (`0 ≤ C`) and
`g ∈ L¹((0, T); ℂ)`. -/
theorem norm_posConvolution_mul_complex_le_of_norm_le {T C : ℝ} {f g : ℝ → ℂ}
    (hC : 0 ≤ C) (hfC : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ C) (hg : IntegrableOn g (Ioo 0 T) volume)
    {x : ℝ} (hx : x ∈ Icc 0 T) :
    ‖posConvolution f g (mul ℝ ℂ) volume x‖ ≤ C * ∫ t in Ioo 0 T, ‖g t‖ := by
  have hR_nn : 0 ≤ C * ∫ t in Ioo 0 T, ‖g t‖ :=
    mul_nonneg hC (integral_nonneg fun _ ↦ norm_nonneg _)
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · simpa only [posConvolution_zero, norm_zero] using hR_nn
  · rw [posConvolution_mul_complex_eq_intervalIntegral_swap_of_nonneg f g hx_pos.le,
      intervalIntegral.integral_of_le hx_pos.le, integral_Ioc_eq_integral_Ioo,
      ← ENNReal.ofReal_le_ofReal_iff hR_nn, ofReal_norm]
    calc
      ‖∫ s in Ioo 0 x, f (x - s) * g s‖ₑ
        ≤ ∫⁻ s in Ioo 0 x, ‖f (x - s) * g s‖ₑ := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ s in Ioo 0 x, ENNReal.ofReal (C * ‖g s‖) :=
        setLIntegral_mono' measurableSet_Ioo fun s hs ↦ by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right
              (hfC (x - s) ⟨sub_nonneg.mpr hs.2.le, (sub_le_self x hs.1.le).trans hx.2⟩)
              (norm_nonneg _))
      _ ≤ ∫⁻ s in Ioo 0 T, ENNReal.ofReal (C * ‖g s‖) :=
        lintegral_mono_set (Ioo_subset_Ioo_right hx.2)
      _ = ENNReal.ofReal (C * ∫ t in Ioo 0 T, ‖g t‖) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hg.norm.const_mul C)
          (.of_forall fun _ ↦ mul_nonneg hC (norm_nonneg _)), integral_const_mul]

/-- Young's `Lᵖ` seminorm inequality on `[0, T]` (`1 ≤ p`) for complex forward convolution. -/
theorem eLpNorm_posConvolution_mul_complex_Icc_le {T : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : ℝ → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hg : AEStronglyMeasurable g (volume.restrict (Icc 0 T))) :
    eLpNorm (posConvolution f g (mul ℝ ℂ) volume) p (volume.restrict (Icc 0 T)) ≤
      eLpNorm f p (volume.restrict (Icc 0 T)) * eLpNorm g 1 (volume.restrict (Icc 0 T)) := by
  have hres : volume.restrict (Ioo 0 T) = volume.restrict (Icc 0 T) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  let F := (Ioo 0 T).indicator f; let G := (Ioo 0 T).indicator g
  have hF_meas : AEStronglyMeasurable F volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr (hres.symm ▸ hf)
  have hG_meas : AEStronglyMeasurable G volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr (hres.symm ▸ hg)
  have h_eq : posConvolution f g (mul ℝ ℂ) volume =ᵐ[volume.restrict (Icc 0 T)]
      (G ⋆[mul ℂ ℂ, volume] F) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    rw [posConvolution_mul_complex_eq_convolution_indicator_Ioo f g hτ.1 hτ.2,
      convolution_mul_complex_comm]
  have hop : ‖mul ℂ ℂ‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (opNorm_mul_le ℂ ℂ)
  calc
    eLpNorm (posConvolution f g (mul ℝ ℂ) volume) p (volume.restrict (Icc 0 T))
      = eLpNorm (G ⋆[mul ℂ ℂ, volume] F) p (volume.restrict (Icc 0 T)) := eLpNorm_congr_ae h_eq
    _ ≤ eLpNorm (G ⋆[mul ℂ ℂ, volume] F) p volume :=
      eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ ‖mul ℂ ℂ‖ₑ * eLpNorm G 1 volume * eLpNorm F p volume :=
      eLpNorm_convolution_le (mul ℂ ℂ) hG_meas hF_meas hp
    _ ≤ 1 * eLpNorm G 1 volume * eLpNorm F p volume := by gcongr
    _ = eLpNorm f p (volume.restrict (Icc 0 T)) * eLpNorm g 1 (volume.restrict (Icc 0 T)) := by
      rw [one_mul, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet,
        eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet, hres, mul_comm]

/-- Young's `MemLp` theorem on `[0, T]` (`1 ≤ p`) for complex forward convolution. -/
theorem memLp_posConvolution_mul_complex_Icc {T : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : ℝ → ℂ}
    (hf : MemLp f p (volume.restrict (Icc 0 T))) (hg : IntegrableOn g (Icc 0 T) volume) :
    MemLp (posConvolution f g (mul ℝ ℂ) volume) p (volume.restrict (Icc 0 T)) :=
  (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)).mpr
    ((eLpNorm_posConvolution_mul_complex_Icc_le hp hf.aestronglyMeasurable
      hg.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top hf.eLpNorm_lt_top (memLp_one_iff_integrable.mpr hg).eLpNorm_lt_top))

private lemma posConv_three_left_eq_ind {T : ℝ} (f g h : ℝ → ℂ) {x : ℝ}
    (hx0 : 0 ≤ x) (hxT : x ≤ T) :
    posConvolution (posConvolution f g (mul ℝ ℂ) volume) h (mul ℝ ℂ) volume x =
      (((Ioo 0 T).indicator f ⋆[mul ℂ ℂ, volume] (Ioo 0 T).indicator g) ⋆[mul ℂ ℂ, volume]
        (Ioo 0 T).indicator h) x := by
  rw [← posConvolution_mul_complex_eq_convolution_of_nonpos (conv_ind_Ioo_nonpos T f g)
    (ind_Ioo_nonpos T h)]
  rcases eq_or_lt_of_le hx0 with rfl | hpos; · simp
  rw [posConvolution_mul_complex_apply_of_pos _ _ hpos,
    posConvolution_mul_complex_apply_of_pos _ _ hpos,
    intervalIntegral.integral_of_le hpos.le, intervalIntegral.integral_of_le hpos.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  rw [posConvolution_mul_complex_eq_convolution_indicator_Ioo f g hs.1.le (hs.2.le.trans hxT),
    indicator_of_mem
      (show x - s ∈ Ioo 0 T from ⟨sub_pos.mpr hs.2, (sub_lt_self x hs.1).trans_le hxT⟩)]

private lemma posConv_three_right_eq_ind {T : ℝ} (f g h : ℝ → ℂ) {x : ℝ}
    (hx0 : 0 ≤ x) (hxT : x ≤ T) :
    posConvolution f (posConvolution g h (mul ℝ ℂ) volume) (mul ℝ ℂ) volume x =
      ((Ioo 0 T).indicator f ⋆[mul ℂ ℂ, volume]
        ((Ioo 0 T).indicator g ⋆[mul ℂ ℂ, volume] (Ioo 0 T).indicator h)) x := by
  rw [posConvolution_mul_complex_comm f _, posConvolution_mul_complex_comm g h,
    posConv_three_left_eq_ind h g f hx0 hxT,
    convolution_mul_complex_comm _ ((Ioo 0 T).indicator f),
    convolution_mul_complex_comm ((Ioo 0 T).indicator h) ((Ioo 0 T).indicator g)]

/-- Almost-everywhere associativity of complex forward convolution on `(0, T)` for
`f, g, h ∈ L¹((0, T); ℂ)`. -/
theorem posConvolution_mul_complex_assoc_ae_Ioo {T : ℝ} {f g h : ℝ → ℂ}
    (hf : IntegrableOn f (Ioo 0 T) volume) (hg : IntegrableOn g (Ioo 0 T) volume)
    (hh : IntegrableOn h (Ioo 0 T) volume) :
    posConvolution (posConvolution f g (mul ℝ ℂ) volume) h (mul ℝ ℂ) volume
      =ᵐ[volume.restrict (Ioo 0 T)]
    posConvolution f (posConvolution g h (mul ℝ ℂ) volume) (mul ℝ ℂ) volume := by
  have hF : Integrable ((Ioo 0 T).indicator f) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hf
  have hG : Integrable ((Ioo 0 T).indicator g) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hg
  have hH : Integrable ((Ioo 0 T).indicator h) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hh
  have hFG_ex := hF.ae_convolution_exists (mul ℂ ℂ) hG
  have hGH_ex := hG.norm.ae_convolution_exists (mul ℝ ℝ) hH.norm
  have hFGH_ex := hF.norm.ae_convolution_exists (mul ℝ ℝ)
    (hG.norm.integrable_convolution (mul ℝ ℝ) hH.norm)
  filter_upwards [ae_restrict_of_ae hFGH_ex, ae_restrict_mem measurableSet_Ioo] with x hx_ex hx_mem
  rw [posConv_three_left_eq_ind f g h hx_mem.1.le hx_mem.2.le,
    posConv_three_right_eq_ind f g h hx_mem.1.le hx_mem.2.le]
  exact convolution_assoc (mul ℂ ℂ) (mul ℂ ℂ) (mul ℂ ℂ) (mul ℂ ℂ) (fun a b c ↦ mul_assoc a b c)
    hF.aestronglyMeasurable hG.aestronglyMeasurable hH.aestronglyMeasurable hFG_ex hGH_ex hx_ex

/-- Pointwise associativity of complex forward convolution on `[0, T]` when `f` is continuous on
`[0, T]` and `g, h` are integrable on `(0, T)`. -/
theorem posConvolution_mul_complex_assoc_eqOn_Icc {T : ℝ} {f g h : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 T)) (hg : IntegrableOn g (Ioo 0 T) volume)
    (hh : IntegrableOn h (Ioo 0 T) volume) :
    EqOn (posConvolution (posConvolution f g (mul ℝ ℂ) volume) h (mul ℝ ℂ) volume)
      (posConvolution f (posConvolution g h (mul ℝ ℂ) volume) (mul ℝ ℂ) volume) (Icc 0 T) := by
  intro x hx
  obtain ⟨hF, _, _, hF_bdd⟩ := integrable_and_bdd_ind_Ioo_complex hf
  have hG : Integrable ((Ioo 0 T).indicator g) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hg
  have hH : Integrable ((Ioo 0 T).indicator h) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hh
  rw [posConv_three_left_eq_ind f g h hx.1 hx.2, posConv_three_right_eq_ind f g h hx.1 hx.2,
    convolution_mul_complex_comm ((Ioo 0 T).indicator f) ((Ioo 0 T).indicator g),
    convolution_mul_complex_comm (_ ⋆[mul ℂ ℂ, volume] _) ((Ioo 0 T).indicator h),
    convolution_mul_complex_comm ((Ioo 0 T).indicator g) ((Ioo 0 T).indicator h),
    convolution_mul_complex_comm ((Ioo 0 T).indicator f) (_ ⋆[mul ℂ ℂ, volume] _),
    mul_complex_eq_lsmul]
  exact (congr_fun (convolution_assoc_of_integrable_of_ae_norm_le
    (lsmul ℂ ℂ) (lsmul ℂ ℂ) (lsmul ℂ ℂ) (lsmul ℂ ℂ) (fun a b c ↦ mul_assoc a b c) hH hG
    hF.aestronglyMeasurable (.of_forall hF_bdd)) x).symm

end PosConvolutionComplexBasic

/-! ### Complex Phragmén Theorem and Self-Convolution Vanishing -/

section PhragmenComplex

/-- Complex Phragmén exponential moment theorem: if `0 < a`, `g : ℝ → ℂ` is continuous on `[0, a]`,
and `‖∫ u in 0..a, (Real.exp (σ * u) : ℂ) * g u‖ ≤ C` for all `σ ≥ 0`, then `g = 0` on `[0, a]`. -/
theorem eqOn_zero_of_norm_integral_exp_mul_complex_le {a C : ℝ} {g : ℝ → ℂ}
    (ha : 0 < a) (hg : ContinuousOn g (Icc 0 a))
    (hbound : ∀ σ ≥ 0, ‖∫ u in (0 : ℝ)..a, (Real.exp (σ * u) : ℂ) * g u‖ ≤ C) :
    EqOn g 0 (Icc 0 a) := by
  have hint : ∀ σ : ℝ, IntervalIntegrable (fun u ↦ (Real.exp (σ * u) : ℂ) * g u) volume 0 a :=
    fun _ ↦ (((Continuous.continuousOn (by fun_prop)).mul hg).intervalIntegrable_of_Icc ha.le)
  have hre : EqOn (fun u ↦ (g u).re) 0 (Icc 0 a) :=
    eqOn_zero_of_abs_integral_exp_mul_le (C := C) ha (Complex.continuous_re.comp_continuousOn hg)
      fun σ hσ ↦ by
        have hcomm := Complex.reCLM.intervalIntegral_comp_comm (hint σ)
        simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero] at hcomm
        exact hcomm ▸ (Complex.abs_re_le_norm _).trans (hbound σ hσ)
  have him : EqOn (fun u ↦ (g u).im) 0 (Icc 0 a) :=
    eqOn_zero_of_abs_integral_exp_mul_le (C := C) ha (Complex.continuous_im.comp_continuousOn hg)
      fun σ hσ ↦ by
        have hcomm := Complex.imCLM.intervalIntegral_comp_comm (hint σ)
        simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero] at hcomm
        exact hcomm ▸ (Complex.abs_im_le_norm _).trans (hbound σ hσ)
  exact fun u hu ↦ Complex.ext (hre hu) (him hu)

private lemma norm_integral_two_mul_complex_le_of_self_eq_zero {a K σ : ℝ} {f : ℝ → ℂ}
    (ha : 0 < a) (hK_nn : 0 ≤ K) (hσ : 0 ≤ σ) (hf : ContinuousOn f (Icc 0 (2 * a)))
    (hf_le : ∀ t ∈ Icc 0 (2 * a), ‖f t‖ ≤ K)
    (hff : ∀ t ∈ Icc 0 (2 * a), posConvolution f f (mul ℝ ℂ) volume t = 0) :
    ‖∫ t in (0 : ℝ)..(2 * a), (Real.exp (-(σ * t)) : ℂ) * f t‖ ≤
      2 * a * K * Real.exp (-(σ * a)) := by
  let fσ : ℝ → ℂ := fun t ↦ (Real.exp (-(σ * t)) : ℂ) * f t
  let Fσ : ℝ → ℂ := (Ioo 0 (2 * a)).indicator fσ
  have hfσ_cont : ContinuousOn fσ (Icc 0 (2 * a)) := (Continuous.continuousOn (by fun_prop)).mul hf
  have hFσ_ioi : IntegrableOn Fσ (Ioi 0) := (((integrable_indicator_iff measurableSet_Ioo).mpr
    ((hfσ_cont.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self)).integrableOn)
  have h_Fσ_eval : ∫ t in Ioi (0 : ℝ), Fσ t = ∫ t in (0 : ℝ)..(2 * a), fσ t := by
    rw [← integral_indicator measurableSet_Ioi, indicator_indicator,
      inter_eq_right.mpr Ioo_subset_Ioi_self, integral_indicator measurableSet_Ioo,
      intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
  have h_prod_eq : (∫ t in (0 : ℝ)..(2 * a), fσ t) ^ 2 =
      ∫ u in Icc (2 * a) (4 * a), posConvolution Fσ Fσ (mul ℝ ℂ) volume u := by
    have h_ip := integral_posConvolution hFσ_ioi hFσ_ioi (mul ℝ ℂ)
    rw [mul_apply', h_Fσ_eval, ← sq, ← integral_indicator measurableSet_Ioi] at h_ip
    rw [← h_ip, ← integral_indicator measurableSet_Icc]; congr 1 with u
    change posConvolution Fσ Fσ (mul ℝ ℂ) volume u = _
    by_cases hm : u ∈ Icc (2 * a) (4 * a); · exact (indicator_of_mem hm _).symm
    rw [indicator_of_notMem hm]; rcases le_or_gt u 0 with hu0 | hu0
    · exact posConvolution_apply_of_nonpos _ _ _ _ hu0
    · rcases le_or_gt u (2 * a) with hu2 | hu2
      · rw [posConvolution_mul_complex_eq_convolution_of_nonpos (ind_Ioo_nonpos _ _)
            (ind_Ioo_nonpos _ _),
          ← posConvolution_mul_complex_eq_convolution_indicator_Ioo fσ fσ hu0.le hu2,
          posConvolution_mul_complex_eq_intervalIntegral_of_nonneg _ _ hu0.le]
        have h_sc : ∫ s in (0 : ℝ)..u, fσ s * fσ (u - s) =
            (Real.exp (-(σ * u)) : ℂ) * posConvolution f f (mul ℝ ℂ) volume u := by
          rw [posConvolution_mul_complex_eq_intervalIntegral_of_nonneg _ _ hu0.le,
            ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          have hexp : (Real.exp (-(σ * u)) : ℂ) =
              (Real.exp (-(σ * s)) : ℂ) * (Real.exp (-(σ * (u - s))) : ℂ) := by
            rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
          dsimp only [fσ]; rw [hexp]; ring
        rw [h_sc, hff u ⟨hu0.le, hu2⟩, mul_zero]
      · have hu4 : 4 * a < u := not_le.mp fun h4 ↦ hm ⟨hu2.le, h4⟩
        rw [posConvolution_mul_complex_apply_of_pos _ _ hu0]
        refine (intervalIntegral.integral_congr fun s _ ↦ ?_).trans intervalIntegral.integral_zero
        by_cases hs : s < 2 * a
        · rw [show Fσ (u - s) = 0 from indicator_of_notMem
            (fun h : u - s ∈ Ioo 0 (2 * a) ↦ by linarith [h.2]) _, mul_zero]
        · rw [show Fσ s = 0 from indicator_of_notMem
            (fun h : s ∈ Ioo 0 (2 * a) ↦ hs h.2) _, zero_mul]
  have h_pt : ∀ u ∈ Icc (2 * a) (4 * a),
      ‖posConvolution Fσ Fσ (mul ℝ ℂ) volume u‖ ≤ 2 * a * K ^ 2 * Real.exp (-(2 * σ * a)) := by
    intro u hu
    rw [posConvolution_mul_complex_eq_convolution_of_nonpos (ind_Ioo_nonpos _ _)
      (ind_Ioo_nonpos _ _), convolution_def]
    let dom : ℝ → ℝ := (Ioo 0 (2 * a)).indicator fun _ ↦ K ^ 2 * Real.exp (-(2 * σ * a))
    have hdom_int : Integrable dom volume := (integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (.of_forall fun _ ↦ norm_nonneg _) hdom_int (.of_forall fun s ↦ ?_)).trans_eq ?_)
    · simp only [mul_apply']
      by_cases hs : s ∈ Ioo 0 (2 * a); swap
      · rw [indicator_of_notMem hs, zero_mul, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ by positivity) s
      rw [indicator_of_mem hs]
      by_cases hus : u - s ∈ Ioo 0 (2 * a); swap
      · rw [indicator_of_notMem hus, mul_zero, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ by positivity) s
      rw [indicator_of_mem hus]; simp only [dom, indicator_of_mem hs, fσ]
      have hexp : ‖(Real.exp (-(σ * s)) : ℂ) * f s *
          ((Real.exp (-(σ * (u - s))) : ℂ) * f (u - s))‖ =
          Real.exp (-(σ * u)) * (‖f s‖ * ‖f (u - s)‖) := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, mul_mul_mul_comm, ← Real.exp_add]
        congr 2; ring
      rw [hexp]
      exact (mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hu.1, hσ] : -(σ * u) ≤ -(2 * σ * a)))
        (mul_le_mul (hf_le s ⟨hs.1.le, hs.2.le⟩) (hf_le (u - s) ⟨hus.1.le, hus.2.le⟩)
          (norm_nonneg _) hK_nn)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le).trans_eq (by ring)
    · simp only [dom, integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
        Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * a)]
      ring
  have h_int : ‖∫ u in Icc (2 * a) (4 * a), posConvolution Fσ Fσ (mul ℝ ℂ) volume u‖ ≤
      (2 * a) * (2 * a * K ^ 2 * Real.exp (-(2 * σ * a))) := by
    refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
      (integrable_posConvolution hFσ_ioi hFσ_ioi (mul ℝ ℂ)).integrableOn.norm
      (integrableOn_const (C := 2 * a * K ^ 2 * Real.exp (-(2 * σ * a)))
        (hs := measure_Icc_lt_top.ne)) measurableSet_Icc h_pt).trans_eq ?_)
    simp only [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ 4 * a - 2 * a)]; ring
  have hexp2 : Real.exp (-(2 * σ * a)) = Real.exp (-(σ * a)) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have h_sq : ‖∫ t in (0 : ℝ)..(2 * a), fσ t‖ ^ 2 ≤ (2 * a * K * Real.exp (-(σ * a))) ^ 2 := by
    rw [← norm_pow, h_prod_eq]; exact h_int.trans_eq (by rw [hexp2]; ring)
  simpa only [sq_le_sq, abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (by positivity : 0 ≤ 2 * a * K * Real.exp (-(σ * a)))] using h_sq

private lemma norm_integral_exp_mul_sub_complex_le {a K σ : ℝ} {f : ℝ → ℂ}
    (ha : 0 < a) (hK_nn : 0 ≤ K) (hσ : 0 ≤ σ) (hf : ContinuousOn f (Icc 0 (2 * a)))
    (hf_le : ∀ t ∈ Icc 0 (2 * a), ‖f t‖ ≤ K)
    (hff : ∀ t ∈ Icc 0 (2 * a), posConvolution f f (mul ℝ ℂ) volume t = 0) :
    ‖∫ u in (0 : ℝ)..a, (Real.exp (σ * u) : ℂ) * f (a - u)‖ ≤ 3 * a * K := by
  let fσ : ℝ → ℂ := fun t ↦ (Real.exp (-(σ * t)) : ℂ) * f t
  have hfσ_cont : ContinuousOn fσ (Icc 0 (2 * a)) := (Continuous.continuousOn (by fun_prop)).mul hf
  have h_2a := norm_integral_two_mul_complex_le_of_self_eq_zero ha hK_nn hσ hf hf_le hff
  have h_tail : ‖∫ t in a..(2 * a), fσ t‖ ≤ a * K * Real.exp (-(σ * a)) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
      (((hfσ_cont.mono (Icc_subset_Icc_left ha.le)).integrableOn_Icc (μ := volume)).mono_set
        Ioc_subset_Icc_self).norm
      (integrableOn_const (C := K * Real.exp (-(σ * a))) (hs := measure_Ioc_lt_top.ne)
        (hC := eNorm_ne_top)) measurableSet_Ioc fun t ht ↦ ?_).trans_eq ?_)
    · simp only [fσ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [ht.1] : -(σ * t) ≤ -(σ * a)))
        (hf_le t ⟨ha.le.trans ht.1.le, ht.2⟩) (norm_nonneg _) (Real.exp_pos _).le).trans_eq
        (mul_comm _ _)
    · simp only [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * a - a)]; ring
  have h_adj := intervalIntegral.integral_add_adjacent_intervals
    ((hfσ_cont.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc
      (μ := volume) ha.le)
    ((hfσ_cont.mono (Icc_subset_Icc_left ha.le)).intervalIntegrable_of_Icc
      (μ := volume) (by linarith))
  have h_0a : ‖∫ t in (0 : ℝ)..a, fσ t‖ ≤ 3 * a * K * Real.exp (-(σ * a)) := by
    rw [eq_sub_of_add_eq h_adj]; exact (norm_sub_le _ _).trans (by dsimp only [fσ] at *; linarith)
  have h_sub := intervalIntegral.integral_comp_sub_left
    (fun t ↦ (Real.exp (σ * (a - t)) : ℂ) * f t) a (a := 0) (b := a)
  simp only [sub_zero, sub_self, sub_sub_cancel] at h_sub
  have h_ch : ∫ u in (0 : ℝ)..a, (Real.exp (σ * u) : ℂ) * f (a - u) =
      (Real.exp (σ * a) : ℂ) * ∫ t in (0 : ℝ)..a, fσ t := by
    rw [h_sub, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      simp only [fσ, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; congr 3; ring
  rw [h_ch, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_mul_of_nonneg_left h_0a (Real.exp_pos _).le).trans_eq (by
    rw [show Real.exp (σ * a) * (3 * a * K * Real.exp (-(σ * a))) =
      3 * a * K * (Real.exp (σ * a) * Real.exp (-(σ * a))) by ring,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one])

/-- Complex finite-interval self-convolution vanishing: if `0 < a`, `f : ℝ → ℂ` is continuous on
`[0, 2a]`, and `posConvolution f f (mul ℝ ℂ) volume` vanishes on `[0, 2a]`, then `f = 0` on
`[0, a]`. -/
theorem eqOn_zero_of_posConvolution_self_complex_eq_zero {a : ℝ} {f : ℝ → ℂ}
    (ha : 0 < a) (hf : ContinuousOn f (Icc 0 (2 * a)))
    (hff : ∀ t ∈ Icc 0 (2 * a), posConvolution f f (mul ℝ ℂ) volume t = 0) :
    EqOn f 0 (Icc 0 a) := by
  obtain ⟨M, hM_bound⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hg_cont : ContinuousOn (fun u ↦ f (a - u)) (Icc 0 a) :=
    hf.comp (continuousOn_const.sub continuousOn_id)
      fun u hu ↦ ⟨sub_nonneg.mpr hu.2, (sub_le_self a hu.1).trans (by linarith)⟩
  have hg_zero := eqOn_zero_of_norm_integral_exp_mul_complex_le ha hg_cont fun σ hσ ↦
    norm_integral_exp_mul_sub_complex_le ha (le_max_right M 0) hσ hf
      (fun t ht ↦ (hM_bound t ht).trans (le_max_left M 0)) hff
  intro t ht
  simpa only [sub_sub_cancel, Pi.zero_apply] using
    hg_zero (show a - t ∈ Icc 0 a from ⟨sub_nonneg.mpr ht.2, sub_le_self a ht.1⟩)

end PhragmenComplex

/-! ### Complex Mikusiński Multiplier and Finite-Interval, Iterated, and Half-Line Titchmarsh -/

section MikusinskiAndTitchmarshComplex

private def quadUnitIterC : ℕ → ℝ
  | 0 => 0
  | n + 1 => (1 + quadUnitIterC n ^ 2) / 2

private lemma quadUnitIterC_bounds (n : ℕ) : 0 ≤ quadUnitIterC n ∧ quadUnitIterC n ≤ 1 := by
  induction n with
  | zero => exact ⟨le_rfl, zero_le_one⟩
  | succ m ihm =>
    change 0 ≤ (1 + quadUnitIterC m ^ 2) / 2 ∧ (1 + quadUnitIterC m ^ 2) / 2 ≤ 1
    exact ⟨by positivity, by nlinarith [ihm.1, ihm.2]⟩

private lemma tendsto_quadUnitIterC : Tendsto quadUnitIterC atTop (𝓝 1) := by
  have h_mono : Monotone quadUnitIterC := monotone_nat_of_le_succ fun n ↦ by
    change quadUnitIterC n ≤ (1 + quadUnitIterC n ^ 2) / 2
    linarith [sq_nonneg (1 - quadUnitIterC n)]
  have h_bdd : BddAbove (range quadUnitIterC) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (quadUnitIterC_bounds n).2⟩
  have h_lim := tendsto_atTop_ciSup h_mono h_bdd
  have hL_eq := tendsto_nhds_unique (h_lim.comp (tendsto_add_atTop_nat 1))
    (((tendsto_const_nhds (x := (1 : ℝ))).add (h_lim.pow 2)).div_const 2)
  rwa [show iSup quadUnitIterC = 1 by nlinarith] at h_lim

private lemma conv_four_reassoc_complex {F G F₁ G₁ : ℝ → ℂ} {MG MG₁ : ℝ}
    (hF : Integrable F volume) (hG : Integrable G volume)
    (hF₁ : Integrable F₁ volume) (hG₁ : Integrable G₁ volume)
    (hbG : ∀ x, ‖G x‖ ≤ MG) (hbG₁ : ∀ x, ‖G₁ x‖ ≤ MG₁) :
    (F₁ ⋆[mul ℂ ℂ, volume] G) ⋆[mul ℂ ℂ, volume] (F ⋆[mul ℂ ℂ, volume] G₁) =
      (F₁ ⋆[mul ℂ ℂ, volume] G₁) ⋆[mul ℂ ℂ, volume] (F ⋆[mul ℂ ℂ, volume] G) := by
  rw [mul_complex_eq_lsmul, convolution_assoc_of_integrable_of_ae_norm_le
      (lsmul ℂ ℂ) (lsmul ℂ ℂ) (lsmul ℂ ℂ) (lsmul ℂ ℂ) (fun a b c ↦ mul_assoc a b c) hF₁ hG
      (hF.integrable_convolution (lsmul ℂ ℂ) hG₁).aestronglyMeasurable
      (.of_forall fun _ ↦ TauCeti.norm_integral_kernel_smul_sub_le hF (.of_forall fun _ ↦ hbG₁ _)),
    convolution_assoc_of_integrable_of_ae_norm_le
      (lsmul ℂ ℂ) (lsmul ℂ ℂ) (lsmul ℂ ℂ) (lsmul ℂ ℂ) (fun a b c ↦ mul_assoc a b c) hF₁ hG₁
      (hF.integrable_convolution (lsmul ℂ ℂ) hG).aestronglyMeasurable
      (.of_forall fun _ ↦ TauCeti.norm_integral_kernel_smul_sub_le hF (.of_forall fun _ ↦ hbG _)),
    ← convolution_assoc_of_integrable_of_ae_norm_le
      (lsmul ℂ ℂ) (lsmul ℂ ℂ) (lsmul ℂ ℂ) (lsmul ℂ ℂ) (fun a b c ↦ mul_assoc a b c) hG hF
      hG₁.aestronglyMeasurable (.of_forall hbG₁),
    ← mul_complex_eq_lsmul, convolution_symm (mul ℂ ℂ) flip_mul (f := G) (f' := F),
    convolution_symm (mul ℂ ℂ) flip_mul (f := F ⋆[mul ℂ ℂ, volume] G) (f' := G₁)]

private lemma posConv_mul_id_quadUnitIterC (n : ℕ) {T : ℝ} (hT : 0 < T)
    {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hfg : ∀ t ∈ Icc 0 T, posConvolution f g (mul ℝ ℂ) volume t = 0) :
    ∀ t ∈ Icc 0 (quadUnitIterC n * T),
      posConvolution (fun s ↦ (s : ℂ) * f s) g (mul ℝ ℂ) volume t = 0 := by
  induction n generalizing T f g with
  | zero => intro t ht; simp [le_antisymm (by simpa [quadUnitIterC] using ht.2) ht.1]
  | succ m ihm =>
    let θ := quadUnitIterC m
    obtain ⟨hθ0, hθ1⟩ := quadUnitIterC_bounds m
    have hθ_sq_le : θ ^ 2 ≤ θ := by nlinarith
    let f₁ : ℝ → ℂ := fun s ↦ (s : ℂ) * f s; let g₁ : ℝ → ℂ := fun s ↦ (s : ℂ) * g s
    have hf1_cont : ContinuousOn f₁ (Icc 0 T) := Complex.continuous_ofReal.continuousOn.mul hf
    have hg1_cont : ContinuousOn g₁ (Icc 0 T) := Complex.continuous_ofReal.continuousOn.mul hg
    have hf1_g : ∀ t ∈ Icc 0 (θ ^ 2 * T), posConvolution f₁ g (mul ℝ ℂ) volume t = 0 :=
      fun t ht ↦ ihm hT hf hg hfg t ⟨ht.1, ht.2.trans (mul_le_mul_of_nonneg_right hθ_sq_le hT.le)⟩
    have hf1_g1 : ∀ t ∈ Icc 0 (θ ^ 2 * T), posConvolution f₁ g₁ (mul ℝ ℂ) volume t = 0 := by
      rcases eq_or_lt_of_le hθ0 with hθ_zero | hθ_pos
      · intro t ht
        have hθz : θ = 0 := hθ_zero.symm
        simp [le_antisymm (ht.2.trans (by rw [hθz]; ring_nf; rfl)) ht.1]
      · intro t ht
        have hsub : Icc 0 (θ * T) ⊆ Icc 0 T :=
          Icc_subset_Icc_right (mul_le_of_le_one_left hT.le hθ1)
        have h_res := ihm (mul_pos hθ_pos hT) (hg.mono hsub) (hf1_cont.mono hsub)
          (fun u hu ↦ by rw [posConvolution_mul_complex_comm]; exact ihm hT hf hg hfg u hu) t
          ⟨ht.1, by simpa only [sq, mul_assoc] using ht.2⟩
        rwa [posConvolution_mul_complex_comm] at h_res
    obtain ⟨hF_int, _, _, _⟩ := integrable_and_bdd_ind_Ioo_complex hf
    obtain ⟨hG_int, _, _, hG_bdd⟩ := integrable_and_bdd_ind_Ioo_complex hg
    obtain ⟨hF1_int, _, _, _⟩ := integrable_and_bdd_ind_Ioo_complex hf1_cont
    obtain ⟨hG1_int, _, _, hG1_bdd⟩ := integrable_and_bdd_ind_Ioo_complex hg1_cont
    let H := (Ioo 0 T).indicator f₁ ⋆[mul ℂ ℂ, volume] (Ioo 0 T).indicator g
    let K := (Ioo 0 T).indicator f ⋆[mul ℂ ℂ, volume] (Ioo 0 T).indicator g₁
    have hH_cont : Continuous H :=
      continuous_conv_complex_of_integrable_of_bdd hF1_int hG_int.aestronglyMeasurable hG_bdd
    have hK_cont : Continuous K :=
      continuous_conv_complex_of_integrable_of_bdd hF_int hG1_int.aestronglyMeasurable hG1_bdd
    have hHK_sum : ∀ s ∈ Icc 0 T, H s + K s = 0 := fun s hs ↦ by
      dsimp only [H, K]
      rw [← posConvolution_mul_complex_eq_convolution_indicator_Ioo f₁ g hs.1 hs.2,
        ← posConvolution_mul_complex_eq_convolution_indicator_Ioo f g₁ hs.1 hs.2,
        posConvolution_mul_complex_eq_intervalIntegral_of_nonneg f₁ g hs.1,
        posConvolution_mul_complex_eq_intervalIntegral_of_nonneg f g₁ hs.1]
      have hi1 : IntervalIntegrable (fun u ↦ f₁ u * g (s - u)) volume 0 s :=
        ((hf1_cont.mono (Icc_subset_Icc_right hs.2)).mul (hg.comp
          (continuousOn_const.sub continuousOn_id) fun u hu ↦
            ⟨sub_nonneg.mpr hu.2, (sub_le_self s hu.1).trans hs.2⟩)).intervalIntegrable_of_Icc hs.1
      have hi2 : IntervalIntegrable (fun u ↦ f u * g₁ (s - u)) volume 0 s :=
        ((hf.mono (Icc_subset_Icc_right hs.2)).mul (hg1_cont.comp
          (continuousOn_const.sub continuousOn_id) fun u hu ↦
            ⟨sub_nonneg.mpr hu.2, (sub_le_self s hu.1).trans hs.2⟩)).intervalIntegrable_of_Icc hs.1
      rw [← intervalIntegral.integral_add hi1 hi2]
      have h_leib : ∫ u in (0 : ℝ)..s, (f₁ u * g (s - u) + f u * g₁ (s - u)) =
          (s : ℂ) * posConvolution f g (mul ℝ ℂ) volume s := by
        rw [posConvolution_mul_complex_eq_intervalIntegral_of_nonneg f g hs.1,
          ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun u _ ↦ by dsimp only [f₁, g₁]; push_cast; ring
      rw [h_leib, hfg s hs, mul_zero]
    let A := (1 + θ ^ 2) / 2 * T
    have hHH_zero : ∀ t ∈ Icc 0 (2 * A), posConvolution H H (mul ℝ ℂ) volume t = 0 := fun t ht ↦ by
      have ht_le : t ≤ (1 + θ ^ 2) * T := ht.2.trans_eq (by dsimp only [A]; ring)
      have hiH : IntervalIntegrable (fun s ↦ H (t - s) * H s) volume 0 t :=
        ((hH_cont.comp (continuous_const.sub continuous_id)).mul hH_cont).intervalIntegrable 0 t
      have hiK : IntervalIntegrable (fun s ↦ H (t - s) * K s) volume 0 t :=
        ((hH_cont.comp (continuous_const.sub continuous_id)).mul hK_cont).intervalIntegrable 0 t
      have h_sum_conv :
          posConvolution H H (mul ℝ ℂ) volume t + posConvolution H K (mul ℝ ℂ) volume t = 0 := by
        rw [posConvolution_mul_complex_eq_intervalIntegral_swap_of_nonneg H H ht.1,
          posConvolution_mul_complex_eq_intervalIntegral_swap_of_nonneg H K ht.1,
          ← intervalIntegral.integral_add hiH hiK]
        refine (intervalIntegral.integral_congr fun s hs_u ↦ ?_).trans
          intervalIntegral.integral_zero
        rw [uIcc_of_le ht.1] at hs_u
        rcases le_or_gt s T with hsT | hsT
        · rw [← mul_add, hHK_sum s ⟨hs_u.1, hsT⟩, mul_zero]
        · have hts_mem : t - s ∈ Icc 0 (θ ^ 2 * T) := ⟨by linarith [hs_u.2], by linarith⟩
          have hH0 : H (t - s) = 0 := by
            dsimp only [H]
            rw [← posConvolution_mul_complex_eq_convolution_indicator_Ioo f₁ g hts_mem.1
              (hts_mem.2.trans (mul_le_of_le_one_left hT.le (hθ_sq_le.trans hθ1)))]
            exact hf1_g (t - s) hts_mem
          rw [hH0, zero_mul, zero_mul, add_zero]
      have hHK_zero : posConvolution H K (mul ℝ ℂ) volume t = 0 := by
        rw [posConvolution_mul_complex_eq_convolution_of_nonpos (conv_ind_Ioo_nonpos T f₁ g)
            (conv_ind_Ioo_nonpos T f g₁),
          conv_four_reassoc_complex hF_int hG_int hF1_int hG1_int hG_bdd hG1_bdd,
          ← posConvolution_mul_complex_eq_convolution_of_nonpos (conv_ind_Ioo_nonpos T f₁ g₁)
            (conv_ind_Ioo_nonpos T f g),
          posConvolution_mul_complex_eq_intervalIntegral_swap_of_nonneg _ _ ht.1]
        refine (intervalIntegral.integral_congr fun u hu_u ↦ ?_).trans
          intervalIntegral.integral_zero
        rw [uIcc_of_le ht.1] at hu_u
        rcases le_or_gt u T with huT | huT
        · rw [← posConvolution_mul_complex_eq_convolution_indicator_Ioo f g hu_u.1 huT,
            hfg u ⟨hu_u.1, huT⟩, mul_zero]
        · have htu_mem : t - u ∈ Icc 0 (θ ^ 2 * T) := ⟨by linarith [hu_u.2], by linarith⟩
          rw [← posConvolution_mul_complex_eq_convolution_indicator_Ioo f₁ g₁ htu_mem.1
            (htu_mem.2.trans (mul_le_of_le_one_left hT.le (hθ_sq_le.trans hθ1))),
            hf1_g1 (t - u) htu_mem, zero_mul]
      rw [hHK_zero, add_zero] at h_sum_conv; exact h_sum_conv
    have hH_zero_A := eqOn_zero_of_posConvolution_self_complex_eq_zero (by positivity : 0 < A)
      hH_cont.continuousOn hHH_zero
    intro t (ht : t ∈ Icc 0 A)
    have hAT : A ≤ T := mul_le_of_le_one_left hT.le (by nlinarith : (1 + θ ^ 2) / 2 ≤ 1)
    rw [posConvolution_mul_complex_eq_convolution_indicator_Ioo f₁ g ht.1 (ht.2.trans hAT)]
    exact hH_zero_A ht

/-- Complex Mikusiński `t`-multiplier theorem: if `0 ≤ T`, `f, g : ℝ → ℂ` are continuous on
`[0, T]`, and `posConvolution f g (mul ℝ ℂ) volume = 0` on `[0, T]`, then
`posConvolution (fun s ↦ (s : ℂ) * f s) g (mul ℝ ℂ) volume = 0` on `[0, T]`. -/
theorem posConvolution_mul_id_left_complex_eq_zero {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hfg : ∀ t ∈ Icc 0 T, posConvolution f g (mul ℝ ℂ) volume t = 0) :
    ∀ t ∈ Icc 0 T, posConvolution (fun s ↦ (s : ℂ) * f s) g (mul ℝ ℂ) volume t = 0 := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos; · intro t ht; simp [le_antisymm ht.2 ht.1]
  have h_lim : Tendsto (fun n ↦ quadUnitIterC n * T) atTop (𝓝 T) := by
    simpa only [one_mul] using tendsto_quadUnitIterC.mul_const T
  refine EqOn.of_subset_closure (fun t ht ↦ ?_)
    (continuousOn_posConvolution_mul_complex_of_continuousOn_of_integrableOn
      (Complex.continuous_ofReal.continuousOn.mul hf)
      ((hg.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self))
    continuousOn_const Ico_subset_Icc_self (by rw [closure_Ico hT_pos.ne])
  obtain ⟨n, hn⟩ := (h_lim.eventually (Ioi_mem_nhds ht.2)).exists
  exact posConv_mul_id_quadUnitIterC n hT_pos hf hg hfg t ⟨ht.1, hn.le⟩

private lemma eqOn_zero_of_forall_pow_real {t : ℝ} (ht : 0 < t) {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Icc 0 t)) (h_mom : ∀ k : ℕ, ∫ s in (0 : ℝ)..t, s ^ k * ψ s = 0) :
    EqOn ψ 0 (Icc 0 t) := by
  have h_poly : ∀ P : Polynomial ℝ, ∫ s in (0 : ℝ)..t, P.eval s * ψ s = 0 := fun P ↦ by
    simp_rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    have h_int : ∀ i ∈ Finset.range (P.natDegree + 1),
        IntervalIntegrable (fun s ↦ P.coeff i * s ^ i * ψ s) volume 0 t := fun _ _ ↦
      (((Continuous.continuousOn (by fun_prop)).mul hψ).intervalIntegrable_of_Icc ht.le)
    rw [intervalIntegral.integral_finsetSum h_int]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp_rw [mul_assoc (P.coeff i), intervalIntegral.integral_const_mul, h_mom i, mul_zero]
  have h_sq_zero : ∫ s in (0 : ℝ)..t, ψ s ^ 2 = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (intervalIntegral.integral_nonneg ht.le fun s _ ↦ sq_nonneg (ψ s))
    rw [zero_add]; set C := ∫ s in (0 : ℝ)..t, |ψ s|; set δ := ε / (C + 1)
    have hC_nn : 0 ≤ C := intervalIntegral.integral_nonneg ht.le fun _ _ ↦ abs_nonneg _
    have hδ_pos : 0 < δ := div_pos hε (by linarith)
    obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 t ψ hψ δ hδ_pos
    have h_sub_eq : ∫ s in (0 : ℝ)..t, ψ s ^ 2 = ∫ s in (0 : ℝ)..t, (ψ s - P.eval s) * ψ s := by
      have hdiff := intervalIntegral.integral_sub
        ((hψ.pow 2).intervalIntegrable_of_Icc (μ := volume) ht.le)
        ((P.continuousOn.mul hψ).intervalIntegrable_of_Icc (μ := volume) ht.le)
      simp only [Pi.pow_apply, Pi.mul_apply] at hdiff; rw [h_poly P, sub_zero] at hdiff
      exact hdiff.symm.trans (intervalIntegral.integral_congr fun _ _ ↦ by ring)
    rw [h_sub_eq, intervalIntegral.integral_of_le ht.le]
    refine (setIntegral_mono_on
      ((((hψ.sub P.continuousOn).mul hψ).integrableOn_Icc (μ := volume)).mono_set
        Ioc_subset_Icc_self)
      (((hψ.norm.const_mul δ).integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self)
      measurableSet_Ioc fun s hs ↦ ?_).trans ?_
    · have h1 : (ψ s - P.eval s) * ψ s ≤ |P.eval s - ψ s| * |ψ s| := by
        simpa only [abs_mul, abs_sub_comm] using le_abs_self ((ψ s - P.eval s) * ψ s)
      exact h1.trans (mul_le_mul_of_nonneg_right (hP s ⟨hs.1.le, hs.2⟩).le (abs_nonneg _))
    · rw [integral_const_mul, ← intervalIntegral.integral_of_le ht.le]
      exact (mul_le_mul_of_nonneg_left (by linarith : C ≤ C + 1) hδ_pos.le).trans_eq
        (div_mul_cancel₀ ε (by linarith))
  rw [intervalIntegral.integral_of_le ht.le, ← integral_Icc_eq_integral_Ioc] at h_sq_zero
  have h_ae_sq := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun s ↦ sq_nonneg (ψ s))
    ((hψ.pow 2).integrableOn_Icc (μ := volume))).mp h_sq_zero
  exact fun s hs ↦ sq_eq_zero_iff.mp
    (Measure.eqOn_Icc_of_ae_eq volume ht.ne h_ae_sq (hψ.pow 2) continuousOn_const hs)

/-- Continuous complex finite-interval Titchmarsh product vanishing: if `0 < T`, `f, g : ℝ → ℂ`
are continuous on `[0, T]`, and `posConvolution f g (mul ℝ ℂ) volume = 0` on `[0, T]`, then
`f u * g v = 0` for all `u, v ≥ 0` with `u + v ≤ T`. -/
theorem mul_eq_zero_of_posConvolution_complex_eq_zero_of_continuousOn {T : ℝ} (hT : 0 < T)
    {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hfg : ∀ t ∈ Icc 0 T, posConvolution f g (mul ℝ ℂ) volume t = 0)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ T) : f u * g v = 0 := by
  have h_pow : ∀ k : ℕ, ∀ t ∈ Icc 0 T,
      posConvolution (fun s ↦ (s : ℂ) ^ k * f s) g (mul ℝ ℂ) volume t = 0 := fun k ↦ by
    induction k with
    | zero => intro t ht; simpa only [pow_zero, one_mul] using hfg t ht
    | succ m ihm =>
      have h_step := posConvolution_mul_id_left_complex_eq_zero hT.le
        ((Complex.continuous_ofReal.continuousOn.pow m).mul hf) hg ihm
      intro t ht
      have h_eq : (fun s : ℝ ↦ (s : ℂ) ^ (m + 1) * f s) =
          fun s : ℝ ↦ (s : ℂ) * ((s : ℂ) ^ m * f s) := funext fun _ ↦ by ring
      rw [h_eq]; exact h_step t ht
  have h_pos_sum : ∀ t ∈ Ioo 0 T, ∀ s ∈ Icc 0 t, f s * g (t - s) = 0 := fun t ht ↦ by
    let φ : ℝ → ℂ := fun s ↦ f s * g (t - s)
    have hφ_cont : ContinuousOn φ (Icc 0 t) := (hf.mono (Icc_subset_Icc_right ht.2.le)).mul
      (hg.comp (continuousOn_const.sub continuousOn_id)
        fun s hs ↦ ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1).trans ht.2.le⟩)
    have h_mom_c : ∀ k : ℕ, ∫ s in (0 : ℝ)..t, ((s ^ k : ℝ) : ℂ) * φ s = 0 := fun k ↦ by
      have hk0 := h_pow k t ⟨ht.1.le, ht.2.le⟩
      rw [posConvolution_mul_complex_eq_intervalIntegral_of_nonneg _ _ ht.1.le] at hk0
      simpa only [φ, Complex.ofReal_pow, mul_assoc] using hk0
    have hint : ∀ k : ℕ, IntervalIntegrable (fun s ↦ ((s ^ k : ℝ) : ℂ) * φ s) volume 0 t :=
      fun _ ↦ (((Continuous.continuousOn (by fun_prop)).mul hφ_cont).intervalIntegrable_of_Icc
        ht.1.le)
    have hre : EqOn (fun s ↦ (φ s).re) 0 (Icc 0 t) :=
      eqOn_zero_of_forall_pow_real ht.1 (Complex.continuous_re.comp_continuousOn hφ_cont) fun k ↦ by
        have hc := Complex.reCLM.intervalIntegral_comp_comm (hint k)
        simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero] at hc
        exact hc.trans (by rw [h_mom_c k, Complex.zero_re])
    have him : EqOn (fun s ↦ (φ s).im) 0 (Icc 0 t) :=
      eqOn_zero_of_forall_pow_real ht.1 (Complex.continuous_im.comp_continuousOn hφ_cont) fun k ↦ by
        have hc := Complex.imCLM.intervalIntegral_comp_comm (hint k)
        simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero] at hc
        exact hc.trans (by rw [h_mom_c k, Complex.zero_im])
    exact fun s hs ↦ Complex.ext (hre hs) (him hs)
  let r : ℕ → ℝ := fun n ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)
  have hr_lim : Tendsto r atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hr_mem (n : ℕ) : r n ∈ Ioo 0 1 :=
    ⟨by positivity, div_lt_self zero_lt_one (by push_cast; linarith)⟩
  let uSeq : ℕ → ℝ := fun n ↦ (1 - r n) * u
  let vSeq : ℕ → ℝ := fun n ↦ (1 - r n) * v + r n * (T / 2)
  have h_bounds (n : ℕ) : 0 ≤ uSeq n ∧ 0 ≤ vSeq n ∧ 0 < uSeq n + vSeq n ∧ uSeq n + vSeq n < T := by
    obtain ⟨hr0, hr1⟩ := hr_mem n; dsimp only [uSeq, vSeq]
    exact ⟨mul_nonneg (by linarith) hu, by nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - r n) hv],
      by nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - r n) hu,
        mul_nonneg (by linarith : 0 ≤ 1 - r n) hv], by nlinarith⟩
  have h_seq (n : ℕ) : f (uSeq n) * g (vSeq n) = 0 := by
    obtain ⟨hu0, hv0, hpos, hlt⟩ := h_bounds n
    simpa only [add_sub_cancel_left] using
      h_pos_sum (uSeq n + vSeq n) ⟨hpos, hlt⟩ (uSeq n) ⟨hu0, by linarith⟩
  have h1_lim : Tendsto (fun n ↦ 1 - r n) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hr_lim
  have hu_arg : Tendsto uSeq atTop (𝓝[Icc 0 T] u) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa only [one_mul] using h1_lim.mul_const u,
      .of_forall fun n ↦ ⟨(h_bounds n).1, by linarith [(h_bounds n).2.1, (h_bounds n).2.2.2]⟩⟩
  have hv_arg : Tendsto vSeq atTop (𝓝[Icc 0 T] v) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using (h1_lim.mul_const v).add (hr_lim.mul_const (T / 2)),
      .of_forall fun n ↦ ⟨(h_bounds n).2.1, by linarith [(h_bounds n).1, (h_bounds n).2.2.2]⟩⟩
  exact tendsto_nhds_unique (((hf u ⟨hu, by linarith⟩).tendsto.comp hu_arg).mul
    ((hg v ⟨hv, by linarith⟩).tendsto.comp hv_arg))
    (tendsto_const_nhds.congr fun n ↦ (h_seq n).symm)

/-- Order equivalence for `initialZeroLen T (fun t ↦ ‖f t‖)` on any normed group. -/
theorem le_initialZeroLen_norm_iff {E : Type*} [NormedAddCommGroup E] {T ℓ : ℝ} {f : ℝ → E}
    (hℓT : ℓ ≤ T) :
    ℓ ≤ initialZeroLen T (fun t ↦ ‖f t‖) ↔ f =ᵐ[volume.restrict (Ioo 0 ℓ)] 0 := by
  rw [le_initialZeroLen_iff hℓT]
  exact ⟨fun h ↦ h.mono fun _ hx ↦ norm_eq_zero.mp hx,
    fun h ↦ h.mono fun _ hx ↦ norm_eq_zero.mpr hx⟩

/-- Full-interval vanishing characterization for `initialZeroLen T (fun t ↦ ‖f t‖)`. -/
theorem initialZeroLen_norm_eq_self_iff {E : Type*} [NormedAddCommGroup E] {T : ℝ} (hT : 0 ≤ T)
    (f : ℝ → E) :
    initialZeroLen T (fun t ↦ ‖f t‖) = T ↔ f =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
  rw [initialZeroLen_eq_self_iff hT]
  exact ⟨fun h ↦ h.mono fun _ hx ↦ norm_eq_zero.mp hx,
    fun h ↦ h.mono fun _ hx ↦ norm_eq_zero.mpr hx⟩

/-- Sharp almost-everywhere vanishing of `f` on `(0, initialZeroLen T (fun t ↦ ‖f t‖))`. -/
theorem ae_eq_zero_on_initialZeroLen_norm {E : Type*} [NormedAddCommGroup E] (T : ℝ)
    (f : ℝ → E) :
    f =ᵐ[volume.restrict (Ioo 0 (initialZeroLen T (fun t ↦ ‖f t‖)))] 0 :=
  (ae_eq_zero_on_initialZeroLen T (fun t ↦ ‖f t‖)).mono fun _ hx ↦ norm_eq_zero.mp hx

/-- Pointwise causal sufficiency for complex forward convolution up to
`initialZeroLen T (fun t ↦ ‖f t‖) + initialZeroLen T (fun t ↦ ‖g t‖)`. -/
theorem posConvolution_mul_complex_eq_zero_of_le_add_initialZeroLen_norm {τ T : ℝ} {f g : ℝ → ℂ}
    (hτ : τ ≤ initialZeroLen T (fun t ↦ ‖f t‖) + initialZeroLen T (fun t ↦ ‖g t‖)) :
    posConvolution f g (mul ℝ ℂ) volume τ = 0 := by
  rcases le_or_gt τ 0 with hτ0 | hτ0; · exact posConvolution_apply_of_nonpos _ _ _ _ hτ0
  set a := initialZeroLen T (fun t ↦ ‖f t‖); set b := initialZeroLen T (fun t ↦ ‖g t‖)
  rw [posConvolution_mul_complex_apply_of_pos f g hτ0, intervalIntegral.integral_of_le hτ0.le,
    integral_Ioc_eq_integral_Ioo]
  have hf0 : ∀ᵐ s ∂volume, s ∈ Ioo 0 a → f s = 0 :=
    (ae_restrict_iff' measurableSet_Ioo).mp (ae_eq_zero_on_initialZeroLen_norm T f)
  have hg0 : ∀ᵐ u ∂volume, u ∈ Ioo 0 b → g u = 0 :=
    (ae_restrict_iff' measurableSet_Ioo).mp (ae_eq_zero_on_initialZeroLen_norm T g)
  have hg_sub : ∀ᵐ s ∂volume, τ - s ∈ Ioo 0 b → g (τ - s) = 0 :=
    (volume.measurePreserving_sub_left τ).quasiMeasurePreserving.tendsto_ae.eventually hg0
  have h_ne : ∀ᵐ s : ℝ ∂volume, s ≠ a := by rw [ae_iff]; simp
  refine setIntegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [hf0, hg_sub, h_ne] with s hfs hgs hs_ne hs_mem
  rcases lt_or_ge s a with hsa | has
  · rw [hfs ⟨hs_mem.1, hsa⟩, zero_mul]
  · have : a < s := lt_of_le_of_ne has hs_ne.symm
    rw [hgs ⟨sub_pos.mpr hs_mem.2, by linarith⟩, mul_zero]

/-- Causal sufficiency lower bound on initial-vanishing length for complex forward convolution. -/
theorem min_le_initialZeroLen_norm_posConvolution_complex (T : ℝ) (f g : ℝ → ℂ) :
    min T (initialZeroLen T (fun t ↦ ‖f t‖) + initialZeroLen T (fun t ↦ ‖g t‖)) ≤
      initialZeroLen T (fun t ↦ ‖posConvolution f g (mul ℝ ℂ) volume t‖) := by
  rw [le_initialZeroLen_norm_iff (min_le_left _ _)]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  exact posConvolution_mul_complex_eq_zero_of_le_add_initialZeroLen_norm
    (hτ.2.le.trans (min_le_right _ _))

private lemma primitive_eq_conv_ind_one_complex {T : ℝ} {A : ℝ → ℂ}
    (hA_supp : ∀ s ∉ Ioo 0 T, A s = 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ s in (0 : ℝ)..t, A s = ((Ioo 0 T).indicator (fun _ ↦ (1 : ℂ)) ⋆[mul ℂ ℂ, volume] A) t := by
  rw [← convolution_symm (mul ℂ ℂ) flip_mul, convolution_def,
    intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo]
  congr 1 with s; simp only [mul_apply']
  by_cases hs : s ∈ Ioo 0 t
  · rw [indicator_of_mem hs, indicator_of_mem
      (show t - s ∈ Ioo 0 T from ⟨sub_pos.mpr hs.2, (sub_lt_self t hs.1).trans_le ht.2⟩), mul_one]
  · rw [indicator_of_notMem hs]; by_cases hsT : s ∈ Ioo 0 T
    · rw [indicator_of_notMem (fun hts : t - s ∈ Ioo 0 T ↦ hs ⟨hsT.1, by linarith [hts.1]⟩),
        mul_zero]
    · rw [hA_supp s hsT, zero_mul]

private lemma ae_eq_zero_Ioo_of_primitive_complex {T a : ℝ} {f : ℝ → ℂ}
    (ha : a ≤ T) (hf : IntegrableOn f (Ioo 0 T) volume)
    (hF : ∀ t ∈ Ioo 0 a, ∫ s in (0 : ℝ)..t, (Ioo 0 T).indicator f s = 0) :
    f =ᵐ[volume.restrict (Ioo 0 a)] 0 := by
  have hA_loc := ((integrable_indicator_iff measurableSet_Ioo).mpr hf).locallyIntegrable
  filter_upwards [ae_restrict_of_ae (LocallyIntegrable.ae_hasDerivAt_integral hA_loc),
    ae_restrict_mem measurableSet_Ioo] with x hderiv hx
  have h_ev : (fun y ↦ ∫ s in (0 : ℝ)..y, (Ioo 0 T).indicator f s) =ᶠ[𝓝 x] 0 := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy; exact hF y hy
  have hAx : (Ioo 0 T).indicator f x = 0 :=
    (hderiv 0).unique ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq h_ev)
  rwa [indicator_of_mem (show x ∈ Ioo 0 T from ⟨hx.1, hx.2.trans_le ha⟩)] at hAx

private lemma continuousOn_and_posConv_primitives_complex {T : ℝ} {f g : ℝ → ℂ}
    (hf : IntegrableOn f (Ioo 0 T) volume) (hg : IntegrableOn g (Ioo 0 T) volume)
    (h_ae : posConvolution f g (mul ℝ ℂ) volume =ᵐ[volume.restrict (Ioo 0 T)] 0) :
    let F : ℝ → ℂ := fun t ↦ ∫ s in (0 : ℝ)..t, (Ioo 0 T).indicator f s
    let G : ℝ → ℂ := fun t ↦ ∫ s in (0 : ℝ)..t, (Ioo 0 T).indicator g s
    ContinuousOn F (Icc 0 T) ∧ ContinuousOn G (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, posConvolution F G (mul ℝ ℂ) volume t = 0 := by
  intro F G
  let A := (Ioo 0 T).indicator f; let B := (Ioo 0 T).indicator g
  let J := (Ioo 0 T).indicator (fun _ ↦ (1 : ℂ))
  have hA_int : Integrable A volume := (integrable_indicator_iff measurableSet_Ioo).mpr hf
  have hB_int : Integrable B volume := (integrable_indicator_iff measurableSet_Ioo).mpr hg
  have hJ_int : Integrable J volume := (integrable_indicator_iff measurableSet_Ioo).mpr
    (integrableOn_const (hs := measure_Ioo_lt_top.ne))
  have hJ_bdd : ∀ x, ‖J x‖ ≤ 1 := fun x ↦ by by_cases hx : x ∈ Ioo 0 T <;> simp [J, hx]
  have hJA : ∀ t ∈ Icc 0 T, F t = (J ⋆[mul ℂ ℂ, volume] A) t := fun t ht ↦
    primitive_eq_conv_ind_one_complex (fun s hs ↦ indicator_of_notMem hs f) ht
  have hJB : ∀ t ∈ Icc 0 T, G t = (J ⋆[mul ℂ ℂ, volume] B) t := fun t ht ↦
    primitive_eq_conv_ind_one_complex (fun s hs ↦ indicator_of_notMem hs g) ht
  refine ⟨(continuous_conv_complex_of_integrable_of_bdd hA_int hJ_int.aestronglyMeasurable
      hJ_bdd).continuousOn.congr fun t ht ↦ (hJA t ht).trans
        (by rw [convolution_symm (mul ℂ ℂ) flip_mul]),
    (continuous_conv_complex_of_integrable_of_bdd hB_int hJ_int.aestronglyMeasurable
      hJ_bdd).continuousOn.congr fun t ht ↦ (hJB t ht).trans
        (by rw [convolution_symm (mul ℂ ℂ) flip_mul]), fun t ht ↦ ?_⟩
  have h_eq : posConvolution F G (mul ℝ ℂ) volume t =
      ((J ⋆[mul ℂ ℂ, volume] A) ⋆[mul ℂ ℂ, volume] (J ⋆[mul ℂ ℂ, volume] B)) t := by
    rw [← posConvolution_mul_complex_eq_convolution_of_nonpos (conv_ind_Ioo_nonpos T _ f)
      (conv_ind_Ioo_nonpos T _ g)]
    rcases eq_or_lt_of_le ht.1 with rfl | hpos; · simp
    rw [posConvolution_mul_complex_apply_of_pos _ _ hpos,
      posConvolution_mul_complex_apply_of_pos _ _ hpos]
    refine intervalIntegral.integral_congr fun s hs_u ↦ ?_; rw [uIcc_of_le hpos.le] at hs_u
    rw [hJA s ⟨hs_u.1, hs_u.2.trans ht.2⟩,
      hJB (t - s) ⟨sub_nonneg.mpr hs_u.2, (sub_le_self t hs_u.1).trans ht.2⟩]
  have hJB_bdd : ∀ x, ‖(J ⋆[lsmul ℂ ℂ, volume] B) x‖ ≤ (∫ u, ‖B u‖) * 1 := fun x ↦ by
    rw [← mul_complex_eq_lsmul, convolution_symm (mul ℂ ℂ) flip_mul, mul_complex_eq_lsmul]
    exact TauCeti.norm_integral_kernel_smul_sub_le hB_int (.of_forall fun _ ↦ hJ_bdd _)
  have h_assoc : (J ⋆[mul ℂ ℂ, volume] A) ⋆[mul ℂ ℂ, volume] (J ⋆[mul ℂ ℂ, volume] B) =
      J ⋆[mul ℂ ℂ, volume] (J ⋆[mul ℂ ℂ, volume] (A ⋆[mul ℂ ℂ, volume] B)) := by
    rw [mul_complex_eq_lsmul, convolution_assoc_of_integrable_of_ae_norm_le
      (lsmul ℂ ℂ) (lsmul ℂ ℂ) (lsmul ℂ ℂ) (lsmul ℂ ℂ) (fun a b c ↦ mul_assoc a b c) hJ_int hA_int
      (hJ_int.integrable_convolution (lsmul ℂ ℂ) hB_int).aestronglyMeasurable
      (.of_forall hJB_bdd)]; congr 1
    rw [← mul_complex_eq_lsmul, convolution_symm (mul ℂ ℂ) flip_mul (f := J) (f' := B),
      mul_complex_eq_lsmul, ← convolution_assoc_of_integrable_of_ae_norm_le
        (lsmul ℂ ℂ) (lsmul ℂ ℂ) (lsmul ℂ ℂ) (lsmul ℂ ℂ) (fun a b c ↦ mul_assoc a b c) hA_int hB_int
        hJ_int.aestronglyMeasurable (.of_forall hJ_bdd),
      ← mul_complex_eq_lsmul, convolution_symm (mul ℂ ℂ) flip_mul (f := A ⋆[mul ℂ ℂ, volume] B)
        (f' := J)]
  have h_AB_ioo : ∀ᵐ u ∂volume, u ∈ Ioo 0 T → (A ⋆[mul ℂ ℂ, volume] B) u = 0 := by
    rw [← ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [h_ae, ae_restrict_mem measurableSet_Ioo] with u hu hu_mem
    rwa [← posConvolution_mul_complex_eq_convolution_indicator_Ioo f g hu_mem.1.le hu_mem.2.le]
  have h_inner : ∀ s ≤ T, (J ⋆[mul ℂ ℂ, volume] (A ⋆[mul ℂ ℂ, volume] B)) s = 0 := fun s hsT ↦ by
    rw [← convolution_symm (mul ℂ ℂ) flip_mul, convolution_def]; refine integral_eq_zero_of_ae ?_
    filter_upwards [h_AB_ioo] with u hu; simp only [mul_apply', J, Pi.zero_apply]
    rcases le_or_gt u 0 with hu0 | hu0
    · rw [conv_ind_Ioo_nonpos T f g u hu0, zero_mul]
    · by_cases hsu : s - u ∈ Ioo 0 T
      · rw [hu ⟨hu0, by linarith [hsu.1]⟩, zero_mul]
      · rw [indicator_of_notMem hsu, mul_zero]
  rw [h_eq, h_assoc, ← convolution_symm (mul ℂ ℂ) flip_mul, convolution_def]
  refine integral_eq_zero_of_ae (.of_forall fun s ↦ ?_)
  simp only [mul_apply', J, Pi.zero_apply]
  by_cases hts : t - s ∈ Ioo 0 T
  · rw [h_inner s (by linarith [hts.1, ht.2]), zero_mul]
  · rw [indicator_of_notMem hts, mul_zero]

/-- **Complex finite-interval Titchmarsh convolution theorem**: for `0 < T` and
`f, g ∈ L¹((0, T); ℂ)`, `posConvolution f g (mul ℝ ℂ) volume =ᵐ 0` on `(0, T)` iff
`T ≤ initialZeroLen T (fun t ↦ ‖f t‖) + initialZeroLen T (fun t ↦ ‖g t‖)`. -/
theorem posConvolution_complex_ae_eq_zero_Ioo_iff {T : ℝ} (hT : 0 < T) {f g : ℝ → ℂ}
    (hf : IntegrableOn f (Ioo 0 T) volume) (hg : IntegrableOn g (Ioo 0 T) volume) :
    posConvolution f g (mul ℝ ℂ) volume =ᵐ[volume.restrict (Ioo 0 T)] 0 ↔
      T ≤ initialZeroLen T (fun t ↦ ‖f t‖) + initialZeroLen T (fun t ↦ ‖g t‖) := by
  refine ⟨fun h_ae ↦ ?_, fun h_sum ↦ ?_⟩
  · let F : ℝ → ℂ := fun t ↦ ∫ s in (0 : ℝ)..t, (Ioo 0 T).indicator f s
    let G : ℝ → ℂ := fun t ↦ ∫ s in (0 : ℝ)..t, (Ioo 0 T).indicator g s
    obtain ⟨hF_cont, hG_cont, hFG_zero⟩ := continuousOn_and_posConv_primitives_complex hf hg h_ae
    set S := {u : ℝ | u ∈ Icc 0 T ∧ F u ≠ 0}
    by_cases hS : S.Nonempty
    · set a := sInf S
      have hS_bdd : BddBelow S := ⟨0, fun _ hu ↦ hu.1.1⟩
      have ha0 : 0 ≤ a := le_csInf hS fun _ hu ↦ hu.1.1
      have ha_le : a ≤ T := (csInf_le hS_bdd hS.some_mem).trans hS.some_mem.1.2
      have ha_len : a ≤ initialZeroLen T (fun t ↦ ‖f t‖) := (le_initialZeroLen_norm_iff ha_le).mpr
        (ae_eq_zero_Ioo_of_primitive_complex ha_le hf fun u hu ↦ by
          by_contra hne; exact hu.2.not_ge (csInf_le hS_bdd ⟨⟨hu.1.le, hu.2.le.trans ha_le⟩, hne⟩))
      have hb_len : T - a ≤ initialZeroLen T (fun t ↦ ‖g t‖) :=
        (le_initialZeroLen_norm_iff (sub_le_self T ha0)).mpr
          (ae_eq_zero_Ioo_of_primitive_complex (sub_le_self T ha0) hg fun v hv ↦ by
            obtain ⟨u, huS, _⟩ := exists_lt_of_csInf_lt hS (by linarith [hv.2] : sInf S < T - v)
            exact (mul_eq_zero.mp (mul_eq_zero_of_posConvolution_complex_eq_zero_of_continuousOn hT
              hF_cont hG_cont hFG_zero huS.1.1 hv.1.le (by linarith))).resolve_left huS.2)
      linarith
    · have hf_len : T ≤ initialZeroLen T (fun t ↦ ‖f t‖) := (le_initialZeroLen_norm_iff le_rfl).mpr
        (ae_eq_zero_Ioo_of_primitive_complex le_rfl hf fun u hu ↦ by
          by_contra hne; exact hS ⟨u, ⟨hu.1.le, hu.2.le⟩, hne⟩)
      linarith [initialZeroLen_nonneg T (fun t ↦ ‖g t‖)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    exact posConvolution_mul_complex_eq_zero_of_le_add_initialZeroLen_norm (hτ.2.le.trans h_sum)

/-- Exact Titchmarsh initial-vanishing additivity on `(0, T)` for `f, g ∈ L¹((0, T); ℂ)` and
`0 ≤ T`. -/
theorem initialZeroLen_norm_posConvolution_complex_eq_min {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → ℂ}
    (hf : IntegrableOn f (Ioo 0 T) volume) (hg : IntegrableOn g (Ioo 0 T) volume) :
    initialZeroLen T (fun t ↦ ‖posConvolution f g (mul ℝ ℂ) volume t‖) =
      min T (initialZeroLen T (fun t ↦ ‖f t‖) + initialZeroLen T (fun t ↦ ‖g t‖)) := by
  refine le_antisymm ?_ (min_le_initialZeroLen_norm_posConvolution_complex T f g)
  set L := initialZeroLen T (fun t ↦ ‖posConvolution f g (mul ℝ ℂ) volume t‖)
  have hLT : L ≤ T := initialZeroLen_le hT _
  refine le_min hLT ?_
  by_contra! hlt
  have hL_pos : 0 < L :=
    lt_of_le_of_lt (add_nonneg (initialZeroLen_nonneg T _) (initialZeroLen_nonneg T _)) hlt
  have h_sum := (posConvolution_complex_ae_eq_zero_Ioo_iff hL_pos
    (hf.mono_set (Ioo_subset_Ioo_right hLT)) (hg.mono_set (Ioo_subset_Ioo_right hLT))).mp
    (ae_eq_zero_on_initialZeroLen_norm T _)
  rw [initialZeroLen_of_le hL_pos.le hLT, initialZeroLen_of_le hL_pos.le hLT] at h_sum
  linarith [min_le_right L (initialZeroLen T (fun t ↦ ‖f t‖)),
    min_le_right L (initialZeroLen T (fun t ↦ ‖g t‖))]

/-- Iterated `m`-fold forward complex convolution of `gs : Fin m → ℝ → ℂ`, defined by
right-folding `posConvolution · · (mul ℝ ℂ) volume` for `m ≥ 1` (and `0` when `m = 0`). -/
noncomputable def iteratedPosConvolutionComplex : ∀ {m : ℕ}, (Fin m → ℝ → ℂ) → ℝ → ℂ
  | 0, _ => 0
  | 1, gs => gs 0
  | _ + 2, gs =>
      posConvolution (gs 0) (iteratedPosConvolutionComplex (Fin.tail gs)) (mul ℝ ℂ) volume

/-- Definitional recursion for `MeasureTheory.iteratedPosConvolutionComplex`. -/
lemma iteratedPosConvolutionComplex_def {m : ℕ} (gs : Fin m → ℝ → ℂ) :
    iteratedPosConvolutionComplex gs =
      match m, gs with
      | 0, _ => 0
      | 1, gs => gs 0
      | _ + 2, gs =>
          posConvolution (gs 0) (iteratedPosConvolutionComplex (Fin.tail gs)) (mul ℝ ℂ) volume := by
  cases m with
  | zero => rfl
  | succ n => cases n <;> rfl

@[simp, grind =] lemma iteratedPosConvolutionComplex_zero (gs : Fin 0 → ℝ → ℂ) :
    iteratedPosConvolutionComplex gs = 0 := by rw [iteratedPosConvolutionComplex_def]

@[simp, grind =] lemma iteratedPosConvolutionComplex_one (gs : Fin 1 → ℝ → ℂ) :
    iteratedPosConvolutionComplex gs = gs 0 := by rw [iteratedPosConvolutionComplex_def]

@[simp, grind =] lemma iteratedPosConvolutionComplex_succ_succ {m : ℕ} (gs : Fin (m + 2) → ℝ → ℂ) :
    iteratedPosConvolutionComplex gs =
      posConvolution (gs 0) (iteratedPosConvolutionComplex (Fin.tail gs)) (mul ℝ ℂ) volume := by
  rw [iteratedPosConvolutionComplex_def]

lemma iteratedPosConvolutionComplex_two (gs : Fin 2 → ℝ → ℂ) :
    iteratedPosConvolutionComplex gs = posConvolution (gs 0) (gs 1) (mul ℝ ℂ) volume := by
  rw [iteratedPosConvolutionComplex_succ_succ, iteratedPosConvolutionComplex_one]; rfl

/-- If each `gs i ∈ L¹((0, T); ℂ)`, then `iteratedPosConvolutionComplex gs ∈ L¹((0, T); ℂ)`. -/
theorem integrableOn_iteratedPosConvolutionComplex_Ioo {T : ℝ} {m : ℕ} {gs : Fin m → ℝ → ℂ}
    (hgs : ∀ i, IntegrableOn (gs i) (Ioo 0 T) volume) :
    IntegrableOn (iteratedPosConvolutionComplex gs) (Ioo 0 T) volume := by
  induction m with
  | zero => rw [iteratedPosConvolutionComplex_zero]; exact integrableOn_zero
  | succ n ih =>
    cases n with
    | zero => rw [iteratedPosConvolutionComplex_one]; exact hgs 0
    | succ _ =>
      rw [iteratedPosConvolutionComplex_succ_succ]
      exact integrableOn_posConvolution_mul_complex_Ioo (hgs 0) (ih fun i ↦ hgs i.succ)

/-- Exact Titchmarsh initial-vanishing formula for `m`-fold (`m ≥ 1`) complex forward convolution
on `(0, T)` when `0 ≤ T`. -/
theorem initialZeroLen_norm_iteratedPosConvolutionComplex_eq_min {T : ℝ} (hT : 0 ≤ T) {m : ℕ}
    (hm : 1 ≤ m) {gs : Fin m → ℝ → ℂ} (hgs : ∀ i, IntegrableOn (gs i) (Ioo 0 T) volume) :
    initialZeroLen T (fun t ↦ ‖iteratedPosConvolutionComplex gs t‖) =
      min T (∑ i : Fin m, initialZeroLen T (fun t ↦ ‖gs i t‖)) := by
  induction m with
  | zero => exact (Nat.not_succ_le_zero 0 hm).elim
  | succ n ih =>
    cases n with
    | zero =>
      rw [iteratedPosConvolutionComplex_one, Fin.sum_univ_one]
      exact (min_eq_right (initialZeroLen_le hT _)).symm
    | succ k =>
      have htail : ∀ i, IntegrableOn (Fin.tail gs i) (Ioo 0 T) volume := fun i ↦ hgs i.succ
      rw [iteratedPosConvolutionComplex_succ_succ,
        initialZeroLen_norm_posConvolution_complex_eq_min hT (hgs 0)
          (integrableOn_iteratedPosConvolutionComplex_Ioo htail),
        ih (Nat.succ_le_succ (Nat.zero_le _)) htail]
      set a := initialZeroLen T (fun t ↦ ‖gs 0 t‖)
      set b := ∑ x : Fin (k + 1), initialZeroLen T (fun t ↦ ‖Fin.tail gs x t‖)
      have hsum : ∑ i : Fin (k + 2), initialZeroLen T (fun t ↦ ‖gs i t‖) = a + b :=
        Fin.sum_univ_succ _
      rw [hsum]
      have ha : 0 ≤ a := initialZeroLen_nonneg T _
      rcases le_total T b with hTb | hbT
      · rw [min_eq_left hTb, min_eq_left (by linarith), min_eq_left (by linarith)]
      · rw [min_eq_right hbT]

/-- Equivalence form of `m`-fold (`m ≥ 1`) complex finite-interval Titchmarsh vanishing on `(0, T)`.
-/
theorem iteratedPosConvolutionComplex_ae_eq_zero_Ioo_iff {T : ℝ} (hT : 0 < T) {m : ℕ} (hm : 1 ≤ m)
    {gs : Fin m → ℝ → ℂ} (hgs : ∀ i, IntegrableOn (gs i) (Ioo 0 T) volume) :
    iteratedPosConvolutionComplex gs =ᵐ[volume.restrict (Ioo 0 T)] 0 ↔
      T ≤ ∑ i : Fin m, initialZeroLen T (fun t ↦ ‖gs i t‖) := by
  rw [← initialZeroLen_norm_eq_self_iff hT.le,
    initialZeroLen_norm_iteratedPosConvolutionComplex_eq_min hT.le hm hgs, min_eq_left_iff]

/-- If `0 < T`, `1 ≤ m`, each `gs i ∈ L¹((0, T); ℂ)`, and `iteratedPosConvolutionComplex gs =ᵐ 0`
on `(0, T)`, then `T ≤ ∑ i : Fin m, initialZeroLen T (fun t ↦ ‖gs i t‖)`. -/
theorem le_sum_initialZeroLen_of_iteratedPosConvolutionComplex_ae_eq_zero {T : ℝ} (hT : 0 < T)
    {m : ℕ} (hm : 1 ≤ m) {gs : Fin m → ℝ → ℂ} (hgs : ∀ i, IntegrableOn (gs i) (Ioo 0 T) volume)
    (hconv : iteratedPosConvolutionComplex gs =ᵐ[volume.restrict (Ioo 0 T)] 0) :
    T ≤ ∑ i : Fin m, initialZeroLen T (fun t ↦ ‖gs i t‖) :=
  (iteratedPosConvolutionComplex_ae_eq_zero_Ioo_iff hT hm hgs).mp hconv

/-- **Complex half-line Titchmarsh domain-of-integrity theorem** on `L¹_loc([0, ∞); ℂ)`. -/
theorem ae_eq_zero_or_ae_eq_zero_of_posConvolution_complex_ae_eq_zero_Ioi {f g : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0) volume) (hg : LocallyIntegrableOn g (Ici 0) volume)
    (hconv : posConvolution f g (mul ℝ ℂ) volume =ᵐ[volume.restrict (Ioi 0)] 0) :
    f =ᵐ[volume.restrict (Ioi 0)] 0 ∨ g =ᵐ[volume.restrict (Ioi 0)] 0 := by
  by_contra! hnot; obtain ⟨hf_ne, hg_ne⟩ := hnot
  have h_union : (Ioi (0 : ℝ)) = ⋃ n : ℕ, Ioo 0 ((n : ℝ) + 1) := by
    ext x; simp only [mem_Ioi, mem_iUnion, mem_Ioo]
    refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
    obtain ⟨n, hn⟩ := exists_nat_gt x; exact ⟨n, hx, hn.trans (by linarith)⟩
  have h_ex : ∀ {u : ℝ → ℂ}, ¬ u =ᵐ[volume.restrict (Ioi 0)] 0 →
      ∃ N : ℕ, ¬ u =ᵐ[volume.restrict (Ioo 0 ((N : ℝ) + 1))] 0 := fun hu ↦ by
    by_contra! hall; exact hu (by rw [EventuallyEq, h_union, ae_restrict_iUnion_iff]; exact hall)
  obtain ⟨N₁, hN₁⟩ := h_ex hf_ne; obtain ⟨N₂, hN₂⟩ := h_ex hg_ne
  let T₁ := (N₁ : ℝ) + 1; let T₂ := (N₂ : ℝ) + 1; let T := T₁ + T₂
  have h_titch := (posConvolution_complex_ae_eq_zero_Ioo_iff (by positivity : 0 < T)
    ((hf.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set
      Ioo_subset_Icc_self)
    ((hg.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set
      Ioo_subset_Icc_self)).mp (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hconv)
  have h_lt₁ : initialZeroLen T (fun t ↦ ‖f t‖) < T₁ := by
    by_contra! hge
    exact hN₁ ((le_initialZeroLen_norm_iff (le_add_of_nonneg_right (by positivity))).mp hge)
  have h_lt₂ : initialZeroLen T (fun t ↦ ‖g t‖) < T₂ := by
    by_contra! hge
    exact hN₂ ((le_initialZeroLen_norm_iff (le_add_of_nonneg_left (by positivity))).mp hge)
  dsimp only [T] at h_titch; linarith

/-- Equivalence form of the complex half-line Titchmarsh theorem for `f, g ∈ L¹_loc([0, ∞); ℂ)`. -/
theorem posConvolution_complex_ae_eq_zero_Ioi_iff {f g : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0) volume) (hg : LocallyIntegrableOn g (Ici 0) volume) :
    posConvolution f g (mul ℝ ℂ) volume =ᵐ[volume.restrict (Ioi 0)] 0 ↔
      f =ᵐ[volume.restrict (Ioi 0)] 0 ∨ g =ᵐ[volume.restrict (Ioi 0)] 0 := by
  refine ⟨ae_eq_zero_or_ae_eq_zero_of_posConvolution_complex_ae_eq_zero_Ioi hf hg, ?_⟩
  have h_left : ∀ u v : ℝ → ℂ, u =ᵐ[volume.restrict (Ioi 0)] 0 →
      posConvolution u v (mul ℝ ℂ) volume =ᵐ[volume.restrict (Ioi 0)] 0 := fun u v hu ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hT := (initialZeroLen_norm_eq_self_iff hx.le u).mpr
      (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hu)
    exact posConvolution_mul_complex_eq_zero_of_le_add_initialZeroLen_norm (T := x)
      (by linarith [initialZeroLen_nonneg x (fun t ↦ ‖v t‖)])
  rintro (hf0 | hg0); · exact h_left f g hf0
  rw [posConvolution_mul_complex_comm]; exact h_left g f hg0

end MikusinskiAndTitchmarshComplex

/-! ### Whole-Line Left-Supported Locally Integrable Complex Convolutions and Witnesses -/

section LeftSupportedConvolutionComplex

private lemma locallyIntegrable_comp_add_right_complex {f : ℝ → ℂ}
    (hf : LocallyIntegrable f volume) (a : ℝ) :
    LocallyIntegrable (fun t ↦ f (t + a)) volume := by
  rw [locallyIntegrable_iff]; intro K hK
  let S := (· + a) '' K
  have hS : IsCompact S := hK.image (continuous_id.add continuous_const)
  have h_int : Integrable (S.indicator f) volume :=
    (integrable_indicator_iff hS.measurableSet).mpr (hf.integrableOn_isCompact hS)
  exact (h_int.comp_add_right a).integrableOn.congr_fun
    (fun t ht ↦ indicator_of_mem (mem_image_of_mem (· + a) ht) f) hK.measurableSet

private lemma shift_ae_eq_ind_Ioi {a : ℝ} {f : ℝ → ℂ}
    (hf0 : f =ᵐ[volume.restrict (Iio a)] 0) :
    (fun t ↦ f (t + a)) =ᵐ[volume] (Ioi (0 : ℝ)).indicator (fun t ↦ f (t + a)) := by
  have hf_all : ∀ᵐ s ∂volume, s ∈ Iio a → f s = 0 := (ae_restrict_iff' measurableSet_Iio).mp hf0
  have hf_shift : ∀ᵐ t ∂volume, t + a ∈ Iio a → f (t + a) = 0 :=
    (measurePreserving_add_right volume a).quasiMeasurePreserving.tendsto_ae.eventually hf_all
  have h_ne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hf_shift, h_ne0] with t ht hne
  by_cases ht_pos : 0 < t
  · exact (indicator_of_mem (mem_Ioi.mpr ht_pos) (fun s ↦ f (s + a))).symm
  · rw [indicator_of_notMem (mem_Ioi.not.mpr ht_pos) (fun s ↦ f (s + a))]
    have ht_neg : t < 0 := lt_of_le_of_ne (not_lt.mp ht_pos) hne
    exact ht (mem_Iio.mpr (by linarith))

/-- Shift reduction from whole-line left-supported complex convolution to `posConvolution`: if
`f =ᵐ 0` on `(-∞, a)` and `g =ᵐ 0` on `(-∞, b)`, then `(f ⋆[mul ℂ ℂ, volume] g) x =
posConvolution (fun t ↦ f (t + a)) (fun t ↦ g (t + b)) (mul ℝ ℂ) volume (x - (a + b))`. -/
theorem leftSupported_convolution_mul_complex_eq_posConvolution {a b : ℝ} {f g : ℝ → ℂ}
    (hf0 : f =ᵐ[volume.restrict (Iio a)] 0) (hg0 : g =ᵐ[volume.restrict (Iio b)] 0) (x : ℝ) :
    (f ⋆[mul ℂ ℂ, volume] g) x =
      posConvolution (fun t ↦ f (t + a)) (fun t ↦ g (t + b)) (mul ℝ ℂ) volume (x - (a + b)) := by
  let u : ℝ → ℂ := fun t ↦ f (t + a); let v : ℝ → ℂ := fun t ↦ g (t + b); set y := x - (a + b)
  rw [posConvolution_eq_convolution_indicator u v (mul ℝ ℂ) volume, convolution_def,
    convolution_def]
  simp only [mul_apply']
  rw [← integral_add_right_eq_self (fun s ↦ f s * g (x - s)) a]
  have hv_ae : ∀ᵐ t ∂volume, v (y - t) = (Ioi (0 : ℝ)).indicator v (y - t) :=
    (volume.measurePreserving_sub_left y).quasiMeasurePreserving.tendsto_ae.eventually
      (shift_ae_eq_ind_Ioi hg0)
  refine integral_congr_ae ?_
  filter_upwards [shift_ae_eq_ind_Ioi hf0, hv_ae] with t hut hvt
  rw [show x - (t + a) = y - t + b by dsimp only [y]; ring]
  exact congr_arg₂ (· * ·) hut hvt

/-- If `f =ᵐ 0` on `(-∞, a)` and `g =ᵐ 0` on `(-∞, b)`, then `(f ⋆[mul ℂ ℂ, volume] g) x = 0` for
every `x ≤ a + b`. -/
theorem leftSupported_convolution_mul_complex_eq_zero_of_le {a b x : ℝ} {f g : ℝ → ℂ}
    (hf0 : f =ᵐ[volume.restrict (Iio a)] 0) (hg0 : g =ᵐ[volume.restrict (Iio b)] 0)
    (hx : x ≤ a + b) :
    (f ⋆[mul ℂ ℂ, volume] g) x = 0 := by
  rw [leftSupported_convolution_mul_complex_eq_posConvolution hf0 hg0 x]
  exact posConvolution_apply_of_nonpos _ _ _ _ (sub_nonpos.mpr hx)

/-- Pointwise causal support propagation to `(-∞, a + b)`. -/
theorem leftSupported_convolution_mul_complex_eqOn_zero_Iio {a b : ℝ} {f g : ℝ → ℂ}
    (hf0 : ∀ x < a, f x = 0) (hg0 : ∀ x < b, g x = 0) :
    EqOn (f ⋆[mul ℂ ℂ, volume] g) 0 (Iio (a + b)) := by
  have hf_ae : f =ᵐ[volume.restrict (Iio a)] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx; exact hf0 x hx
  have hg_ae : g =ᵐ[volume.restrict (Iio b)] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx; exact hg0 x hx
  exact fun x hx ↦ leftSupported_convolution_mul_complex_eq_zero_of_le hf_ae hg_ae hx.le

/-- Almost-everywhere causal support propagation to `(-∞, a + b)`. -/
theorem leftSupported_convolution_mul_complex_ae_eq_zero_Iio {a b : ℝ} {f g : ℝ → ℂ}
    (hf0 : f =ᵐ[volume.restrict (Iio a)] 0) (hg0 : g =ᵐ[volume.restrict (Iio b)] 0) :
    (f ⋆[mul ℂ ℂ, volume] g) =ᵐ[volume.restrict (Iio (a + b))] 0 := by
  filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
  exact leftSupported_convolution_mul_complex_eq_zero_of_le hf0 hg0 hx.le

private lemma locallyIntegrable_posConv_complex {u v : ℝ → ℂ}
    (hu : LocallyIntegrableOn u (Ici 0) volume) (hv : LocallyIntegrableOn v (Ici 0) volume) :
    LocallyIntegrable (posConvolution u v (mul ℝ ℂ) volume) volume := by
  rw [locallyIntegrable_iff]; intro K hK
  obtain ⟨R, hKR⟩ := hK.bddAbove; set M := max R 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have h_ioo : IntegrableOn (posConvolution u v (mul ℝ ℂ) volume) (Ioo 0 M) volume :=
    integrableOn_posConvolution_mul_complex_Ioo
      ((hu.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set
        Ioo_subset_Icc_self)
      ((hv.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set
        Ioo_subset_Icc_self)
  have h_icc : IntegrableOn (posConvolution u v (mul ℝ ℂ) volume) (Icc 0 M) volume := by
    rwa [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have h_split : Iic M = Iio (0 : ℝ) ∪ Icc 0 M := by
    ext x; simp only [mem_Iic, mem_union, mem_Iio, mem_Icc]
    exact ⟨fun hx ↦ (lt_or_ge x 0).imp id fun h0 ↦ ⟨h0, hx⟩,
      fun h ↦ h.elim (fun h0 ↦ h0.le.trans hM_pos.le) And.right⟩
  refine (IntegrableOn.union ((integrableOn_zero (s := Iio 0) (μ := volume)).congr_fun
    (fun x hx ↦ (posConvolution_apply_of_nonpos _ _ _ _ hx.le).symm) measurableSet_Iio)
    h_icc).mono_set fun x hx ↦ ?_
  exact (h_split ▸ (mem_Iic.mpr ((hKR hx).trans (le_max_left R 1))))

/-- Local integrability on `ℝ` of `f ⋆[mul ℂ ℂ, volume] g` for left-supported locally integrable
`f, g : ℝ → ℂ`. -/
theorem locallyIntegrable_leftSupported_convolution_mul_complex {a b : ℝ} {f g : ℝ → ℂ}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (hf0 : f =ᵐ[volume.restrict (Iio a)] 0) (hg0 : g =ᵐ[volume.restrict (Iio b)] 0) :
    LocallyIntegrable (f ⋆[mul ℂ ℂ, volume] g) volume := by
  have hp := locallyIntegrable_posConv_complex
    ((locallyIntegrable_comp_add_right_complex hf a).locallyIntegrableOn (Ici 0))
    ((locallyIntegrable_comp_add_right_complex hg b).locallyIntegrableOn (Ici 0))
  exact (locallyIntegrable_comp_add_right_complex hp (-(a + b))).congr (.of_forall fun x ↦ by
    simpa only [sub_eq_add_neg] using
      (leftSupported_convolution_mul_complex_eq_posConvolution hf0 hg0 x).symm)

/-- Almost-everywhere associativity on `ℝ` for three left-supported locally integrable complex
functions. -/
theorem leftSupported_convolution_mul_complex_assoc_ae {a b c : ℝ} {f g h : ℝ → ℂ}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (hh : LocallyIntegrable h volume)
    (hf0 : f =ᵐ[volume.restrict (Iio a)] 0) (hg0 : g =ᵐ[volume.restrict (Iio b)] 0)
    (hh0 : h =ᵐ[volume.restrict (Iio c)] 0) :
    ((f ⋆[mul ℂ ℂ, volume] g) ⋆[mul ℂ ℂ, volume] h) =ᵐ[volume]
      (f ⋆[mul ℂ ℂ, volume] (g ⋆[mul ℂ ℂ, volume] h)) := by
  let u : ℝ → ℂ := fun t ↦ f (t + a); let v : ℝ → ℂ := fun t ↦ g (t + b)
  let w : ℝ → ℂ := fun t ↦ h (t + c)
  have hu := locallyIntegrable_comp_add_right_complex hf a
  have hv := locallyIntegrable_comp_add_right_complex hg b
  have hw := locallyIntegrable_comp_add_right_complex hh c
  have hfg0 := leftSupported_convolution_mul_complex_ae_eq_zero_Iio hf0 hg0
  have hgh0 := leftSupported_convolution_mul_complex_ae_eq_zero_Iio hg0 hh0
  have h_lhs (x : ℝ) : ((f ⋆[mul ℂ ℂ, volume] g) ⋆[mul ℂ ℂ, volume] h) x =
      posConvolution (posConvolution u v (mul ℝ ℂ) volume) w (mul ℝ ℂ) volume
        (x - (a + b + c)) := by
    rw [leftSupported_convolution_mul_complex_eq_posConvolution hfg0 hh0 x]
    congr 1; funext t
    rw [leftSupported_convolution_mul_complex_eq_posConvolution hf0 hg0 (t + (a + b)),
      add_sub_cancel_right]
  have h_rhs (x : ℝ) : (f ⋆[mul ℂ ℂ, volume] (g ⋆[mul ℂ ℂ, volume] h)) x =
      posConvolution u (posConvolution v w (mul ℝ ℂ) volume) (mul ℝ ℂ) volume
        (x - (a + b + c)) := by
    rw [leftSupported_convolution_mul_complex_eq_posConvolution hf0 hgh0 x, add_assoc]
    congr 1; funext t
    rw [leftSupported_convolution_mul_complex_eq_posConvolution hg0 hh0 (t + (b + c)),
      add_sub_cancel_right]
  have h_ioi : posConvolution (posConvolution u v (mul ℝ ℂ) volume) w (mul ℝ ℂ) volume
      =ᵐ[volume.restrict (Ioi 0)]
      posConvolution u (posConvolution v w (mul ℝ ℂ) volume) (mul ℝ ℂ) volume := by
    have h_union : (Ioi (0 : ℝ)) = ⋃ n : ℕ, Ioo 0 ((n : ℝ) + 1) := by
      ext t; simp only [mem_Ioi, mem_iUnion, mem_Ioo]
      refine ⟨fun ht ↦ ?_, fun ⟨_, ht, _⟩ ↦ ht⟩
      obtain ⟨n, hn⟩ := exists_nat_gt t; exact ⟨n, ht, hn.trans (by linarith)⟩
    rw [EventuallyEq, h_union, ae_restrict_iUnion_iff]; intro n
    exact posConvolution_mul_complex_assoc_ae_Ioo
      ((hu.integrableOn_isCompact isCompact_Icc).mono_set Ioo_subset_Icc_self)
      ((hv.integrableOn_isCompact isCompact_Icc).mono_set Ioo_subset_Icc_self)
      ((hw.integrableOn_isCompact isCompact_Icc).mono_set Ioo_subset_Icc_self)
  have h_pos_ae : posConvolution (posConvolution u v (mul ℝ ℂ) volume) w (mul ℝ ℂ) volume
      =ᵐ[volume] posConvolution u (posConvolution v w (mul ℝ ℂ) volume) (mul ℝ ℂ) volume := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp h_ioi] with t ht
    rcases le_or_gt t 0 with ht0 | ht0
    · rw [posConvolution_apply_of_nonpos _ _ _ _ ht0, posConvolution_apply_of_nonpos _ _ _ _ ht0]
    · exact ht ht0
  filter_upwards [(measurePreserving_add_right volume (-(a + b + c)))
      |>.quasiMeasurePreserving.tendsto_ae.eventually h_pos_ae] with x hx
  rw [h_lhs x, h_rhs x, sub_eq_add_neg]; exact hx

/-- **Whole-line Titchmarsh theorem for left-supported `LocallyIntegrable` complex functions**. -/
theorem ae_eq_zero_or_ae_eq_zero_of_leftSupported_convolution_complex_ae_eq_zero {a b : ℝ}
    {f g : ℝ → ℂ} (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (hf0 : f =ᵐ[volume.restrict (Iio a)] 0) (hg0 : g =ᵐ[volume.restrict (Iio b)] 0)
    (hconv : f ⋆[mul ℂ ℂ, volume] g =ᵐ[volume] 0) :
    f =ᵐ[volume] 0 ∨ g =ᵐ[volume] 0 := by
  have hpos_ae : posConvolution (fun t ↦ f (t + a)) (fun t ↦ g (t + b)) (mul ℝ ℂ) volume
      =ᵐ[volume] 0 := by
    filter_upwards [(measurePreserving_add_right volume (a + b))
        |>.quasiMeasurePreserving.tendsto_ae.eventually hconv] with t ht
    change (f ⋆[mul ℂ ℂ, volume] g) (t + (a + b)) = 0 at ht
    rwa [leftSupported_convolution_mul_complex_eq_posConvolution hf0 hg0 (t + (a + b)),
      add_sub_cancel_right] at ht
  have hor := ae_eq_zero_or_ae_eq_zero_of_posConvolution_complex_ae_eq_zero_Ioi
    ((locallyIntegrable_comp_add_right_complex hf a).locallyIntegrableOn (Ici 0))
    ((locallyIntegrable_comp_add_right_complex hg b).locallyIntegrableOn (Ici 0))
    (ae_restrict_of_ae hpos_ae)
  have h_lift : ∀ {c : ℝ} {w : ℝ → ℂ}, w =ᵐ[volume.restrict (Iio c)] 0 →
      (fun t ↦ w (t + c)) =ᵐ[volume.restrict (Ioi 0)] 0 → w =ᵐ[volume] 0 :=
    fun {c w} hw_iio hw_ioi ↦ by
      have hw_shift : (fun t ↦ w (t + c)) =ᵐ[volume] 0 := by
        filter_upwards [shift_ae_eq_ind_Ioi hw_iio,
          (ae_restrict_iff' measurableSet_Ioi).mp hw_ioi] with t hind hpos
        rw [hind]; by_cases ht : 0 < t
        · rw [indicator_of_mem (mem_Ioi.mpr ht)]; exact hpos ht
        · exact indicator_of_notMem (mem_Ioi.not.mpr ht) _
      filter_upwards [(measurePreserving_add_right volume (-c))
          |>.quasiMeasurePreserving.tendsto_ae.eventually hw_shift] with s hs
      change w (s + -c + c) = 0 at hs; rwa [neg_add_cancel_right] at hs
  exact hor.imp (h_lift hf0) (h_lift hg0)

/-- Equivalence form of whole-line Titchmarsh vanishing for left-supported `LocallyIntegrable`
complex functions. -/
theorem leftSupported_convolution_complex_ae_eq_zero_iff {a b : ℝ} {f g : ℝ → ℂ}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (hf0 : f =ᵐ[volume.restrict (Iio a)] 0) (hg0 : g =ᵐ[volume.restrict (Iio b)] 0) :
    f ⋆[mul ℂ ℂ, volume] g =ᵐ[volume] 0 ↔ f =ᵐ[volume] 0 ∨ g =ᵐ[volume] 0 := by
  refine ⟨ae_eq_zero_or_ae_eq_zero_of_leftSupported_convolution_complex_ae_eq_zero hf hg hf0 hg0,
    ?_⟩
  have hz : ∀ u v : ℝ → ℂ, u =ᵐ[volume] 0 → u ⋆[mul ℂ ℂ, volume] v =ᵐ[volume] 0 :=
    fun u v hu ↦ .of_forall fun x ↦ integral_eq_zero_of_ae (hu.mono fun _ hs ↦ by simp [hs])
  rintro (hf_z | hg_z); · exact hz f g hf_z
  rw [convolution_mul_complex_comm]; exact hz g f hg_z

/-! ### Concrete Sharpness and Oscillatory Complex Exponential Witnesses -/

/-- Half-horizon sharpness witness: for `0 < T` and `c ≠ 0` in `ℂ`, the indicator
`f = (Icc (T / 2) T).indicator (fun _ ↦ c)` lies in `L¹((0, T); ℂ)`, is not almost-everywhere
zero on `(0, T)`, satisfies `initialZeroLen T (fun t ↦ ‖f t‖) = T / 2`, and has vanishing causal
self-convolution on `[0, T]`. -/
theorem half_horizon_indicator_complex_self_posConvolution_witness {T : ℝ} (hT : 0 < T) {c : ℂ}
    (hc : c ≠ 0) :
    let f : ℝ → ℂ := (Icc (T / 2) T).indicator fun _ ↦ c
    IntegrableOn f (Ioo 0 T) volume ∧ ¬ f =ᵐ[volume.restrict (Ioo 0 T)] 0 ∧
      initialZeroLen T (fun t ↦ ‖f t‖) = T / 2 ∧
      ∀ x ∈ Icc 0 T, posConvolution f f (mul ℝ ℂ) volume x = 0 := by
  intro f
  have h_int : IntegrableOn f (Ioo 0 T) volume := (((integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (hs := measure_Icc_lt_top.ne))).integrableOn)
  have h_len : initialZeroLen T (fun t ↦ ‖f t‖) = T / 2 := by
    refine initialZeroLen_eq_of_ae_eq_zero_of_ae_ne_zero (by positivity) (half_lt_self hT) ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      simp [f, indicator_of_notMem (fun h : x ∈ Icc (T / 2) T ↦ hx.2.not_ge h.1)]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      simp [f, indicator_of_mem (show x ∈ Icc (T / 2) T from ⟨hx.1.le, hx.2.le⟩), hc]
  exact ⟨h_int, fun h_ae ↦ by linarith [(initialZeroLen_norm_eq_self_iff hT.le f).mpr h_ae, h_len],
    h_len, fun x hx ↦ posConvolution_mul_complex_eq_zero_of_le_add_initialZeroLen_norm (T := T)
      (by linarith [hx.2, h_len])⟩

/-- The oscillatory complex exponential `t ↦ Complex.exp (Complex.I * t)` has zero
initial-vanishing length for every `T : ℝ`. -/
theorem initialZeroLen_norm_exp_I_mul_ofReal (T : ℝ) :
    initialZeroLen T (fun t : ℝ ↦ ‖Complex.exp (Complex.I * (t : ℂ))‖) = 0 := by
  rcases le_or_gt T 0 with hT | hT; · exact initialZeroLen_of_nonpos hT _
  simp_rw [Complex.norm_exp_I_mul_ofReal]; rw [initialZeroLen_eq_zero_iff]; intro ℓ hℓ h_ae
  have h_false : ∀ᵐ _ ∂volume.restrict (Ioo 0 ℓ), False := h_ae.mono fun _ hx ↦ by norm_num at hx
  rw [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, Real.volume_Ioo] at h_false
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hℓ.1)).ne' h_false

/-- Explicit causal self-convolution of `t ↦ Complex.exp (Complex.I * t)` for `0 ≤ x`. -/
theorem posConvolution_exp_I_mul_ofReal_self {x : ℝ} (hx : 0 ≤ x) :
    posConvolution (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)))
      (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) (mul ℝ ℂ) volume x =
      (x : ℂ) * Complex.exp (Complex.I * (x : ℂ)) := by
  rw [posConvolution_mul_complex_eq_intervalIntegral_of_nonneg _ _ hx]
  have hcongr (s : ℝ) : Complex.exp (Complex.I * (s : ℂ)) *
      Complex.exp (Complex.I * ((x - s : ℝ) : ℂ)) = Complex.exp (Complex.I * (x : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hcongr, intervalIntegral.integral_const, sub_zero, Complex.real_smul]

/-- Injectivity of causal convolution against `t ↦ Complex.exp (Complex.I * t)` on
`L¹((0, T); ℂ)` for `0 < T`. -/
theorem posConvolution_exp_I_mul_ofReal_ae_eq_zero_Ioo_iff {T : ℝ} (hT : 0 < T) {g : ℝ → ℂ}
    (hg : IntegrableOn g (Ioo 0 T) volume) :
    posConvolution (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) g (mul ℝ ℂ) volume
      =ᵐ[volume.restrict (Ioo 0 T)] 0 ↔ g =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
  rw [posConvolution_complex_ae_eq_zero_Ioo_iff hT
      (((Continuous.continuousOn (by fun_prop)).integrableOn_Icc (μ := volume)).mono_set
        Ioo_subset_Icc_self) hg,
    initialZeroLen_norm_exp_I_mul_ofReal T, zero_add, ← le_initialZeroLen_norm_iff le_rfl]

end LeftSupportedConvolutionComplex

end MeasureTheory

end
