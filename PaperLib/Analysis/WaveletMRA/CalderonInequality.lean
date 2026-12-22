module

public import PaperLib.Analysis.Fourier.ContinuousWavelet.Basic
public import PaperLib.Analysis.WaveletMRA.MallatWavelet

import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Calderón Inequality for Wavelet Frames in $L^2(\mathbb{R}, \mathbb{C})$

This module defines continuous-parameter affine wavelet systems
$\psi_{j,k} = D_{a^j} T_{k b} \psi$ ($j, k \in \mathbb{Z}$) in $L^2(\mathbb{R}, \mathbb{C})$
for any dilation base $a > 0$ and translation step $b \in \mathbb{R}$. For $a > 1$ and $b > 0$,
it proves the Calderón admissibility inequalities for every wavelet Hilbert frame with frame
bounds $A, B > 0$:
$$b A \le \sum_{j \in \mathbb{Z}} |\widehat{\psi}(a^j \gamma)|^2 \le b B
  \qquad \text{for almost every } \gamma \in \mathbb{R},$$
and constructs explicit band-limited Parseval wavelet frames alongside negative witnesses.

## Main declarations

* `MeasureTheory.affineWaveletAtomLp`, `MeasureTheory.coeFn_affineWaveletAtomLp`,
  `MeasureTheory.affineWaveletAtomLp_two_one_eq_dyadicAtomLp`,
  `MeasureTheory.affineWaveletAtomLp_eq_waveletAtomLp`,
  `MeasureTheory.fourierTransform_affineWaveletAtomLp`, `MeasureTheory.waveletSystemLp`,
  `MeasureTheory.IsWaveletFrameLp`, `MeasureTheory.IsWaveletFrame`.
* `MeasureTheory.calderon_inequality_of_isHilbertFrame_waveletSystemLp`,
  `MeasureTheory.calderon_inequality_ae_eq`.
* `MeasureTheory.exists_bandLimited_isWaveletFrame`, `MeasureTheory.not_isWaveletFrameLp_zero`.

## References

* Ole Christensen, Marzieh Hasannasab, Friedrich Philipp, Diana Stoeva, *The mystery of Carleson
  frames*, arXiv:2312.11978 (2023) (source licensed under CC0 1.0).
-/

public section
noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate

namespace MeasureTheory

section Helpers

private lemma dilate_congr {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (h : c₁ = c₂) :
    Lp.dilateLinearIsometryEquiv ℝ ℂ c₁ hc₁ = Lp.dilateLinearIsometryEquiv ℝ ℂ c₂ hc₂ := by
  subst h; rfl

private lemma fourierTransform_dilateLinearIsometryEquiv {c : ℝ} (hc : c ≠ 0)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.fourierTransformₗᵢ ℝ ℂ (Lp.dilateLinearIsometryEquiv ℝ ℂ c hc f) =
      Lp.dilateLinearIsometryEquiv ℝ ℂ c⁻¹ (inv_ne_zero hc) (Lp.fourierTransformₗᵢ ℝ ℂ f) := by
  let D2pi := Lp.dilateLinearIsometryEquiv ℝ ℂ (2 * Real.pi)⁻¹ (by positivity)
  apply D2pi.injective
  have h1 : D2pi (Lp.fourierTransformₗᵢ ℝ ℂ (Lp.dilateLinearIsometryEquiv ℝ ℂ c hc f)) =
      Lp.bochnerPlancherelEquiv ℝ ℂ (Lp.dilateLinearIsometryEquiv ℝ ℂ c hc f) := by
    rw [Lp.bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply]
  have h2 : D2pi (Lp.dilateLinearIsometryEquiv ℝ ℂ c⁻¹ (inv_ne_zero hc)
      (Lp.fourierTransformₗᵢ ℝ ℂ f)) = Lp.dilateLinearIsometryEquiv ℝ ℂ c⁻¹ (inv_ne_zero hc)
      (Lp.bochnerPlancherelEquiv ℝ ℂ f) := by
    rw [Lp.bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply]
    have hl := DFunLike.congr_fun (Lp.dilateLinearIsometryEquiv_trans (E := ℝ) (H := ℂ)
      c⁻¹ (2 * Real.pi)⁻¹ (inv_ne_zero hc) (by positivity)) (Lp.fourierTransformₗᵢ ℝ ℂ f)
    have hr := DFunLike.congr_fun (Lp.dilateLinearIsometryEquiv_trans (E := ℝ) (H := ℂ)
      (2 * Real.pi)⁻¹ c⁻¹ (by positivity) (inv_ne_zero hc)) (Lp.fourierTransformₗᵢ ℝ ℂ f)
    dsimp only [LinearIsometryEquiv.trans_apply] at hl hr
    rw [hl, hr]; exact DFunLike.congr_fun (dilate_congr _ _ (mul_comm _ _)) _
  rw [h1, h2, bochnerPlancherelEquiv_dilateLinearIsometryEquiv]

private lemma ae_iff_ae_comp_mul_left {c : ℝ} (hc : c ≠ 0) {P : ℝ → Prop} :
    (∀ᵐ η ∂volume, P η) ↔ ∀ᵐ ξ ∂volume, P (c * ξ) := by
  refine ⟨fun h ↦ by simpa only [smul_eq_mul] using
    (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc).ae h, fun h ↦ ?_⟩
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    (inv_ne_zero hc)).ae h] with η hη
  simpa only [smul_eq_mul, mul_inv_cancel_left₀ hc] using hη

private lemma memLp_comp_mul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : MemLp g 2 volume) {c : ℝ} (hc : c ≠ 0) :
    MemLp (fun x : ℝ ↦ g (c * x)) 2 volume := by
  have hpos : (|c| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos (abs_pos.mpr hc) _).ne'
  rw [show (fun x : ℝ ↦ g (c * x)) = ((|c| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ)⁻¹ •
      fun x : ℝ ↦ (|c| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) • g (c * x)) by
    ext x; simp only [Pi.smul_apply, smul_smul, inv_mul_cancel₀ hpos, one_smul]]
  exact (hg.unitaryDilate hc).const_smul _

private lemma aestronglyMeasurable_comp_mul_left {E : Type*} [TopologicalSpace E]
    {g : ℝ → E} (hg : AEStronglyMeasurable g volume) {c : ℝ} (hc : c ≠ 0) :
    AEStronglyMeasurable (fun x : ℝ ↦ g (c * x)) volume :=
  hg.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc)

private lemma integral_ioc_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℤ) (g : ℝ → E) :
    (∫ v in Set.Ioc (-1 / 2 : ℝ) (1 / 2), g (v + (n : ℝ))) =
      ∫ u in Set.Ioc (-1 / 2 + (n : ℝ)) (1 / 2 + n), g u := by
  have hpre : (fun v : ℝ ↦ v + (n : ℝ)) ⁻¹' Set.Ioc (-1 / 2 + (n : ℝ)) (1 / 2 + n) =
      Set.Ioc (-1 / 2 : ℝ) (1 / 2) := by
    ext v; simp only [Set.mem_preimage, Set.mem_Ioc]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [← (measurePreserving_add_right (volume : Measure ℝ) (n : ℝ)).setIntegral_preimage_emb
    (MeasurableEquiv.addRight (n : ℝ)).measurableEmbedding g _, hpre]

private lemma integral_sq_eq_scale_mul_integral {c : ℝ} (hc : 0 < c) (g : ℝ → ℂ) :
    (∫ u : ℝ, ‖g u‖ ^ 2) = ∫ x : ℝ, c * ‖g (c * x)‖ ^ 2 := by
  have hsub := Measure.integral_comp_mul_left (fun u : ℝ ↦ ‖g u‖ ^ 2) c
  simp only [smul_eq_mul, abs_inv, abs_of_pos hc] at hsub
  rw [integral_const_mul, hsub, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

private lemma norm_sum_sq_le_card_mul_sum_norm_sq {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (g : ι → E) : ‖∑ i ∈ s, g i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖g i‖ ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖g i‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s g) 2).trans hcs

private lemma tendsto_sum_Icc_of_hasSum {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ℤ → E} {a : E} (h : HasSum f a) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, f k) atTop (𝓝 a) :=
  h.comp (Filter.tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup Int.natAbs, fun N hN k hk ↦
    Finset.mem_Icc.mpr (by have := (Finset.le_sup (f := Int.natAbs) hk).trans hN; omega)⟩)

private lemma lp_norm_sq_eq_integral_norm_sq (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖g‖ ^ 2 = ∫ x : ℝ, ‖g x‖ ^ 2 := by
  rw [(inner_self_eq_norm_sq (𝕜 := ℂ) g).symm, L2.inner_def,
    ← integral_re (L2.integrable_inner g g)]
  exact integral_congr_ae (.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (g x))

private lemma level_norm_sq_comp_neg_scale {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (j : ℤ)
    (ψhat g : ℝ → ℂ) (γ : ℝ) :
    (b * a ^ (-j)) * ‖(((a ^ ((j : ℝ) / 2) / b : ℝ) : ℂ) *
      star (ψhat (b⁻¹ * ((b * a ^ (-j)) * γ))) * g (a ^ j * b⁻¹ * ((b * a ^ (-j)) * γ)))‖ ^ 2 =
      b⁻¹ * ‖ψhat (a ^ (-j) * γ)‖ ^ 2 * ‖g γ‖ ^ 2 := by
  have h1 : b⁻¹ * ((b * a ^ (-j)) * γ) = a ^ (-j) * γ := by
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
  have h2 : a ^ j * b⁻¹ * ((b * a ^ (-j)) * γ) = γ := by
    rw [show a ^ j * b⁻¹ * ((b * a ^ (-j)) * γ) = (a ^ j * a ^ (-j)) * (b⁻¹ * b) * γ by ring,
      ← zpow_add₀ ha.ne', add_neg_cancel, zpow_zero, inv_mul_cancel₀ hb.ne', one_mul, one_mul]
  rw [h1, h2, norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ a ^ ((j : ℝ) / 2) / b), mul_pow, mul_pow, div_pow,
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul ha.le,
    show ((j : ℝ) / 2) * (2 : ℕ) = (j : ℝ) by norm_num, Real.rpow_intCast,
    show (b * a ^ (-j)) * (a ^ j / b ^ 2 * ‖ψhat (a ^ (-j) * γ)‖ ^ 2 * ‖g γ‖ ^ 2) =
      (b / b ^ 2) * (a ^ (-j) * a ^ j) * ‖ψhat (a ^ (-j) * γ)‖ ^ 2 * ‖g γ‖ ^ 2 by ring,
    ← zpow_add₀ ha.ne', neg_add_cancel, zpow_zero, mul_one]; field_simp [hb.ne']

private lemma level_norm_sq_comp_b {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (j : ℤ)
    (ψhat g : ℝ → ℂ) (η : ℝ) :
    b * ‖(((a ^ ((j : ℝ) / 2) / b : ℝ) : ℂ) *
      star (ψhat (b⁻¹ * (b * η))) * g (a ^ j * b⁻¹ * (b * η)))‖ ^ 2 =
      (a ^ j / b) * ‖ψhat η‖ ^ 2 * ‖g (a ^ j * η)‖ ^ 2 := by
  rw [inv_mul_cancel_left₀ hb.ne', mul_assoc (a ^ j), inv_mul_cancel_left₀ hb.ne',
    norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ a ^ ((j : ℝ) / 2) / b), mul_pow, mul_pow, div_pow,
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul ha.le,
    show ((j : ℝ) / 2) * (2 : ℕ) = (j : ℝ) by norm_num, Real.rpow_intCast]
  field_simp [hb.ne']

end Helpers

/-! ### 1. Affine wavelet systems and frame predicates -/

section Definitions

/-- The affine wavelet atom `ψ_{j, k} = D_{a^j} T_{k b} ψ` in `L²(ℝ, ℂ)` with dilation base
`a > 0` and translation step `b`, acting a.e. by `x ↦ a^{j / 2} * ψ (a^j * x - k * b)`. -/
def affineWaveletAtomLp (ψ : Lp ℂ 2 (volume : Measure ℝ)) (a b : ℝ) (ha : 0 < a) (j k : ℤ) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.dilateLinearIsometryEquiv ℝ ℂ (a ^ j) (zpow_ne_zero j ha.ne')
    (Gabor.translateLp ((k : ℝ) * b) ψ)

/-- Definitional unfolding of `affineWaveletAtomLp`. -/
theorem affineWaveletAtomLp_def (ψ : Lp ℂ 2 (volume : Measure ℝ)) (a b : ℝ) (ha : 0 < a) (j k : ℤ) :
    affineWaveletAtomLp ψ a b ha j k = Lp.dilateLinearIsometryEquiv ℝ ℂ (a ^ j)
      (zpow_ne_zero j ha.ne') (Gabor.translateLp ((k : ℝ) * b) ψ) := by rfl

/-- Almost-everywhere evaluation formula for `affineWaveletAtomLp`:
`affineWaveletAtomLp ψ a b ha j k x = a^{j / 2} * ψ (a^j * x - k * b)` for almost every `x ∈ ℝ`. -/
theorem coeFn_affineWaveletAtomLp (ψ : Lp ℂ 2 (volume : Measure ℝ)) (a b : ℝ) (ha : 0 < a) (j k : ℤ)
    :
    (affineWaveletAtomLp ψ a b ha j k : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ (((a ^ ((j : ℝ) / 2) : ℝ) : ℂ) * ψ (a ^ j * x - (k : ℝ) * b)) := by
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (zpow_ne_zero j ha.ne')
  rw [affineWaveletAtomLp_def]
  filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (a ^ j) (zpow_ne_zero j ha.ne')
      (Gabor.translateLp ((k : ℝ) * b) ψ),
    hq.ae_eq_comp (Gabor.coeFn_translateLp ((k : ℝ) * b) ψ)] with x hx1 hx2
  dsimp only [Function.comp_apply] at hx2
  rw [hx1, hx2, Gabor.translateFun_apply, Module.finrank_self, Nat.cast_one,
    abs_of_pos (zpow_pos ha j), Complex.real_smul, smul_eq_mul, ← Real.rpow_intCast a j,
    ← Real.rpow_mul ha.le, mul_one_div]

/-- When `a = 2` and `b = 1`, `affineWaveletAtomLp` coincides with `dyadicAtomLp`. -/
@[simp, grind =]
theorem affineWaveletAtomLp_two_one_eq_dyadicAtomLp (ψ : Lp ℂ 2 (volume : Measure ℝ))
    (ha : 0 < (2 : ℝ)) (j k : ℤ) : affineWaveletAtomLp ψ 2 1 ha j k = dyadicAtomLp ψ j k := by
  rw [affineWaveletAtomLp_def, dyadicAtomLp_def, mul_one]

/-- Relation between `affineWaveletAtomLp` and the continuous wavelet transform atom
`MeasureTheory.waveletAtomLp`:
`affineWaveletAtomLp ψ a b ha j k = waveletAtomLp ψ (a ^ (-j)) (a ^ (-j) * ((k : ℝ) * b))`. -/
theorem affineWaveletAtomLp_eq_waveletAtomLp (ψ : Lp ℂ 2 (volume : Measure ℝ))
    (a b : ℝ) (ha : 0 < a) (j k : ℤ) :
    affineWaveletAtomLp ψ a b ha j k =
      waveletAtomLp ψ (a ^ (-j)) (a ^ (-j) * ((k : ℝ) * b)) := by
  have hne_neg : a ^ (-j) ≠ 0 := zpow_ne_zero (-j) ha.ne'
  have hne_pos : a ^ j ≠ 0 := zpow_ne_zero j ha.ne'
  rw [waveletAtomLp_apply_of_ne_zero ψ hne_neg (a ^ (-j) * ((k : ℝ) * b)),
    affineWaveletAtomLp_def,
    dilate_congr (inv_ne_zero hne_neg) hne_pos (by rw [zpow_neg, inv_inv])]
  have htr : Gabor.translateLp ((k : ℝ) * b) ψ = Gabor.timeFreqShiftLp ((k : ℝ) * b) 0 ψ := by
    rw [Gabor.timeFreqShiftLp_apply, Gabor.modulateLp_zero]
  have hdil := Gabor.dilateLinearIsometryEquiv_timeFreqShiftLp hne_pos ((k : ℝ) * b) 0 ψ
  rw [← htr] at hdil
  rw [hdil, mul_zero, Gabor.timeFreqShiftLp_apply, Gabor.modulateLp_zero,
    div_eq_inv_mul, ← zpow_neg]

/-- Fourier transform formula for `affineWaveletAtomLp`: for almost every `γ ∈ ℝ`,
`(𝓕 ψ_{j, k}) γ = a^{-j / 2} * exp (-2π i k b a^{-j} γ) * (𝓕 ψ) (a^{-j} γ)`. -/
theorem fourierTransform_affineWaveletAtomLp (ψ : Lp ℂ 2 (volume : Measure ℝ))
    (a b : ℝ) (ha : 0 < a) (j k : ℤ) :
    (Lp.fourierTransformₗᵢ ℝ ℂ (affineWaveletAtomLp ψ a b ha j k) : ℝ → ℂ) =ᵐ[volume]
      fun γ ↦ (((a ^ (-(j : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (((k : ℝ) * b : ℝ) : ℂ) *
          ((a ^ (-j) * γ : ℝ) : ℂ)) * (Lp.fourierTransformₗᵢ ℝ ℂ ψ) (a ^ (-j) * γ)) := by
  have htr : Gabor.translateLp ((k : ℝ) * b) ψ = Gabor.timeFreqShiftLp ((k : ℝ) * b) 0 ψ := by
    rw [Gabor.timeFreqShiftLp_apply, Gabor.modulateLp_zero]
  have hF_tr : Lp.fourierTransformₗᵢ ℝ ℂ (Gabor.translateLp ((k : ℝ) * b) ψ) =
      Gabor.modulateLp (-((k : ℝ) * b)) (Lp.fourierTransformₗᵢ ℝ ℂ ψ) := by
    rw [htr, Gabor.fourierTransform_timeFreqShiftLp]; simp [Gabor.timeFreqShiftLp_apply]
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (zpow_ne_zero (-j) ha.ne')
  rw [affineWaveletAtomLp_def, fourierTransform_dilateLinearIsometryEquiv, hF_tr, dilate_congr
    (inv_ne_zero (zpow_ne_zero j ha.ne')) (zpow_ne_zero (-j) ha.ne') (zpow_neg a j).symm]
  filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (a ^ (-j)) (zpow_ne_zero (-j) ha.ne')
      (Gabor.modulateLp (-((k : ℝ) * b)) (Lp.fourierTransformₗᵢ ℝ ℂ ψ)),
    hq.ae_eq_comp (Gabor.coeFn_modulateLp (-((k : ℝ) * b)) (Lp.fourierTransformₗᵢ ℝ ℂ ψ))]
    with γ hγ1 hγ2
  dsimp only [Function.comp_apply] at hγ2
  have hexp_eq : Complex.exp (2 * Real.pi * Complex.I * ((-((k : ℝ) * b) : ℝ) : ℂ) *
      ((a ^ (-j) * γ : ℝ) : ℂ)) = Complex.exp (-2 * Real.pi * Complex.I *
      (((k : ℝ) * b : ℝ) : ℂ) * ((a ^ (-j) * γ : ℝ) : ℂ)) := by congr 1; push_cast; ring
  rw [hγ1, hγ2, Gabor.modulateFun_apply, Module.finrank_self, Nat.cast_one,
    abs_of_pos (zpow_pos ha (-j)), Complex.real_smul, smul_eq_mul, hexp_eq,
    ← Real.rpow_intCast a (-j), ← Real.rpow_mul ha.le, Int.cast_neg, neg_mul, mul_one_div,
    neg_div, ← mul_assoc]

/-- The affine wavelet system `{(j, k) ↦ D_{a^j} T_{k b} ψ}` indexed by `ℤ × ℤ`. -/
def waveletSystemLp (ψ : Lp ℂ 2 (volume : Measure ℝ)) (a b : ℝ) (ha : 0 < a) :
    ℤ × ℤ → Lp ℂ 2 (volume : Measure ℝ) := fun jk ↦ affineWaveletAtomLp ψ a b ha jk.1 jk.2

/-- Definitional unfolding of `waveletSystemLp`. -/
theorem waveletSystemLp_def (ψ : Lp ℂ 2 (volume : Measure ℝ)) (a b : ℝ) (ha : 0 < a) :
    waveletSystemLp ψ a b ha = fun jk ↦ affineWaveletAtomLp ψ a b ha jk.1 jk.2 := by rfl

/-- Evaluation of `waveletSystemLp` at `(j, k)`. -/
@[simp, grind =]
theorem waveletSystemLp_apply (ψ : Lp ℂ 2 (volume : Measure ℝ)) (a b : ℝ) (ha : 0 < a)
    (jk : ℤ × ℤ) : waveletSystemLp ψ a b ha jk = affineWaveletAtomLp ψ a b ha jk.1 jk.2 := by rfl

/-- Predicate that `ψ ∈ L²(ℝ, ℂ)` generates an affine wavelet Hilbert frame at `(a, b)`. -/
def IsWaveletFrameLp (ψ : Lp ℂ 2 (volume : Measure ℝ)) (a b : ℝ) (ha : 0 < a) : Prop :=
  ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ (waveletSystemLp ψ a b ha) A B

/-- Definitional unfolding of `IsWaveletFrameLp`. -/
theorem isWaveletFrameLp_def (ψ : Lp ℂ 2 (volume : Measure ℝ)) (a b : ℝ) (ha : 0 < a) :
    IsWaveletFrameLp ψ a b ha =
      ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ (waveletSystemLp ψ a b ha) A B := by rfl

/-- Equivalence characterization of `IsWaveletFrameLp`. -/
theorem isWaveletFrameLp_iff {ψ : Lp ℂ 2 (volume : Measure ℝ)} {a b : ℝ} {ha : 0 < a} :
    IsWaveletFrameLp ψ a b ha ↔
      ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ (waveletSystemLp ψ a b ha) A B := by rfl

/-- Predicate that `ψ : ℝ → ℂ` lies in `L²(ℝ, ℂ)` and generates a wavelet Hilbert frame. -/
def IsWaveletFrame (ψ : ℝ → ℂ) (a b : ℝ) (ha : 0 < a) : Prop :=
  ∃ hψ : MemLp ψ 2 volume, IsWaveletFrameLp (hψ.toLp ψ) a b ha

/-- Definitional unfolding of `IsWaveletFrame`. -/
theorem isWaveletFrame_def (ψ : ℝ → ℂ) (a b : ℝ) (ha : 0 < a) :
    IsWaveletFrame ψ a b ha =
      ∃ hψ : MemLp ψ 2 volume, IsWaveletFrameLp (hψ.toLp ψ) a b ha := by rfl

/-- Equivalence characterization of `IsWaveletFrame`. -/
theorem isWaveletFrame_iff {ψ : ℝ → ℂ} {a b : ℝ} {ha : 0 < a} :
    IsWaveletFrame ψ a b ha ↔
      ∃ hψ : MemLp ψ 2 volume, IsWaveletFrameLp (hψ.toLp ψ) a b ha := by rfl

end Definitions

/-! ### 2. Parseval periodization identity on fixed dilation levels -/

section LevelParseval

private lemma ioc_unit_shift_pairwiseDisjoint :
    Pairwise (Function.onFun Disjoint fun n : ℤ ↦ Set.Ioc (-1 / 2 + (n : ℝ)) (1 / 2 + n)) := by
  intro m n hmn; rw [Function.onFun, Set.disjoint_left]; intro x ⟨hm1, hm2⟩ ⟨hn1, hn2⟩
  have h1 : m < n + 1 := by exact_mod_cast (by linarith : (m : ℝ) < (n : ℝ) + 1)
  have h2 : n < m + 1 := by exact_mod_cast (by linarith : (n : ℝ) < (m : ℝ) + 1)
  omega

private lemma parseval_wavelet_level
    {ψ f : Lp ℂ 2 (volume : Measure ℝ)} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {ψhat fhat : ℝ → ℂ} (hψ : (Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) =ᵐ[volume] ψhat)
    (hf : (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) =ᵐ[volume] fhat)
    (hψ_m : MemLp ψhat 2 volume) (hf_m : MemLp fhat 2 volume) (j : ℤ) (s : Finset ℤ)
    (hs : ∀ v ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2), ∀ n ∉ s, (((a ^ ((j : ℝ) / 2) / b : ℝ) : ℂ) *
      star (ψhat (b⁻¹ * (v + n))) * fhat (a ^ j * b⁻¹ * (v + n))) = 0)
    (hh2 : MemLp (fun u : ℝ ↦ (((a ^ ((j : ℝ) / 2) / b : ℝ) : ℂ) *
      star (ψhat (b⁻¹ * u)) * fhat (a ^ j * b⁻¹ * u))) 2 volume) :
    HasSum (fun k : ℤ ↦ ‖⟪affineWaveletAtomLp ψ a b ha j k, f⟫_ℂ‖ ^ 2)
      (∫ v in Set.Ioc (-1 / 2 : ℝ) (1 / 2), ‖∑ n ∈ s, (((a ^ ((j : ℝ) / 2) / b : ℝ) : ℂ) *
        star (ψhat (b⁻¹ * (v + n))) * fhat (a ^ j * b⁻¹ * (v + n)))‖ ^ 2) := by
  let h : ℝ → ℂ := fun u ↦
    (((a ^ ((j : ℝ) / 2) / b : ℝ) : ℂ) * star (ψhat (b⁻¹ * u)) * fhat (a ^ j * b⁻¹ * u))
  let H : ℝ → ℂ := fun v ↦ ∑ n ∈ s, h (v + n)
  have hh_int : Integrable h volume := by
    have h1 := (memLp_comp_mul_left hψ_m (inv_ne_zero hb.ne')).star
    have h2 := memLp_comp_mul_left hf_m (mul_ne_zero (zpow_ne_zero j ha.ne') (inv_ne_zero hb.ne'))
    rw [show h = fun u ↦ (((a ^ ((j : ℝ) / 2) / b : ℝ) : ℂ) *
        ((star fun x ↦ ψhat (b⁻¹ * x)) * fun x ↦ fhat (a ^ j * b⁻¹ * x)) u) by
      ext u; simp [h, mul_assoc]]
    exact (h1.integrable_mul h2).const_mul _
  have hh_compl_zero : ∀ u ∉ ⋃ n ∈ s, Set.Ioc (-1 / 2 + (n : ℝ)) (1 / 2 + n), h u = 0 := by
    intro u hu; let m : ℤ := ⌈u - 1 / 2⌉
    have hm : u - (m : ℝ) ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2) :=
      ⟨by linarith [Int.ceil_lt_add_one (u - 1 / 2)], by linarith [Int.le_ceil (u - 1 / 2)]⟩
    simpa only [sub_add_cancel] using hs (u - (m : ℝ)) hm m
      (fun hms ↦ hu (Set.mem_biUnion hms ⟨by linarith [hm.1], by linarith [hm.2]⟩))
  have hH_L2 : MemLp H 2 (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))) :=
    memLp_finsetSum s fun n _ ↦
      (hh2.comp_measurePreserving (measurePreserving_add_right volume (n : ℝ))).restrict _
  have hinner : ∀ k : ℤ, ⟪affineWaveletAtomLp ψ a b ha j k, f⟫_ℂ =
      AddCircle.fourierCoeffOn (by norm_num : (-1 / 2 : ℝ) < 1 / 2) H (-k) := by
    intro k; have hc_pos : 0 < a ^ j * b⁻¹ := mul_pos (zpow_pos ha j) (inv_pos.mpr hb)
    have hq := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (zpow_ne_zero (-j) ha.ne')
    have h0 : ⟪affineWaveletAtomLp ψ a b ha j k, f⟫_ℂ =
        ∫ γ : ℝ, ((a ^ (-(j : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
          (((k : ℝ) * b : ℝ) : ℂ) * ((a ^ (-j) * γ : ℝ) : ℂ)) *
          star (ψhat (a ^ (-j) * γ)) * fhat γ := by
      rw [← (Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [fourierTransform_affineWaveletAtomLp ψ a b ha j k, hq.ae_eq_comp hψ, hf] with
        γ hγ1 hγ2 hγ3
      dsimp only [Function.comp_apply] at hγ2; rw [smul_eq_mul] at hγ2
      have hstar_exp : star (Complex.exp (-2 * Real.pi * Complex.I *
          (((k : ℝ) * b : ℝ) : ℂ) * ((a ^ (-j) * γ : ℝ) : ℂ))) = Complex.exp (2 * Real.pi *
          Complex.I * (((k : ℝ) * b : ℝ) : ℂ) * ((a ^ (-j) * γ : ℝ) : ℂ)) := by
        rw [RCLike.star_def, ← Complex.exp_conj]; congr 1
        simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
      rw [hγ1, hγ2, hγ3, RCLike.inner_apply, map_mul, map_mul, Complex.conj_ofReal,
        ← RCLike.star_def, hstar_exp]; ring
    have h1 : ⟪affineWaveletAtomLp ψ a b ha j k, f⟫_ℂ =
        ∫ u : ℝ, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) * h u := by
      rw [h0]
      have hsub := Measure.integral_comp_mul_left (fun γ : ℝ ↦ ((a ^ (-(j : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) * b : ℝ) : ℂ) *
          ((a ^ (-j) * γ : ℝ) : ℂ)) * star (ψhat (a ^ (-j) * γ)) * fhat γ) (a ^ j * b⁻¹)
      rw [Complex.real_smul] at hsub
      have hsc : ∀ E : ℂ, ((|a ^ j * b⁻¹| : ℝ) : ℂ) * ((|(a ^ j * b⁻¹)⁻¹| : ℝ) : ℂ) * E = E :=
        fun E ↦ by rw [← Complex.ofReal_mul, abs_inv,
          mul_inv_cancel₀ (abs_pos.mpr hc_pos.ne').ne', Complex.ofReal_one, one_mul]
      rw [← hsc (∫ γ : ℝ, _), mul_assoc, ← hsub, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun u ↦ ?_); rw [abs_of_pos hc_pos]
      have hcoeff : ((a ^ j * b⁻¹ : ℝ) : ℂ) * ((a ^ (-(j : ℝ) / 2) : ℝ) : ℂ) =
          ((a ^ ((j : ℝ) / 2) / b : ℝ) : ℂ) := by exact_mod_cast (by
        rw [← Real.rpow_intCast a j, mul_comm (a ^ (j : ℝ)) b⁻¹, mul_assoc, ← Real.rpow_add ha,
          show (j : ℝ) + -(j : ℝ) / 2 = (j : ℝ) / 2 by ring, ← div_eq_inv_mul] :
        (a ^ j * b⁻¹) * a ^ (-(j : ℝ) / 2) = a ^ ((j : ℝ) / 2) / b)
      have har1 : a ^ (-j) * ((a ^ j * b⁻¹) * u) = b⁻¹ * u := by
        rw [← mul_assoc, ← mul_assoc, ← zpow_add₀ ha.ne', neg_add_cancel, zpow_zero, one_mul]
      have har2' : 2 * Real.pi * Complex.I * (((k : ℝ) * b : ℝ) : ℂ) * ((b⁻¹ * u : ℝ) : ℂ) =
          2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ) := by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hb.ne']
      dsimp only [h]; rw [har1, har2', ← hcoeff]; ring
    have h2 : (∫ u : ℝ, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) * h u) =
        ∫ v in Set.Ioc (-1 / 2 : ℝ) (1 / 2),
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (v : ℂ)) * H v := by
      have hexp_per : ∀ (n : ℤ) (v : ℝ),
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((v + n : ℝ) : ℂ)) =
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (v : ℂ)) := fun n v ↦ by
        rw [show 2 * Real.pi * Complex.I * (k : ℂ) * ((v + n : ℝ) : ℂ) = 2 * Real.pi * Complex.I *
            (k : ℂ) * (v : ℂ) + ((k * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have hint_exp : Integrable (fun u : ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) * h u) volume := by
        refine hh_int.norm.mono' ((Complex.continuous_exp.comp (continuous_const.mul
          Complex.continuous_ofReal)).aestronglyMeasurable.mul hh_int.aestronglyMeasurable)
          (.of_forall fun u ↦ ?_)
        rw [norm_mul, show 2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ) =
          (((2 * Real.pi * (k : ℝ) * u : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
      have hshift : ∀ n ∈ s, (∫ u in Set.Ioc (-1 / 2 + (n : ℝ)) (1 / 2 + n),
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) * h u) =
          ∫ v in Set.Ioc (-1 / 2 : ℝ) (1 / 2),
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (v : ℂ)) * h (v + n) := fun n _ ↦ by
        rw [← integral_ioc_shift n]
        exact setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ by rw [hexp_per n v]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := ⋃ n ∈ s, Set.Ioc (-1 / 2 + (n : ℝ)) (1 / 2 + n))
        fun u hu ↦ by rw [hh_compl_zero u hu, mul_zero],
        integral_biUnion_finset s (fun _ _ ↦ measurableSet_Ioc)
          (ioc_unit_shift_pairwiseDisjoint.set_pairwise _) (fun _ _ ↦ hint_exp.integrableOn),
        Finset.sum_congr rfl hshift, ← integral_finsetSum s fun n _ ↦
          ((hint_exp.comp_add_right (n : ℝ)).integrableOn).congr_fun
            (fun v _ ↦ by dsimp only; rw [hexp_per n v]) measurableSet_Ioc]
      exact setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ by simp only [H, Finset.mul_sum]
    have h3 : (∫ v in Set.Ioc (-1 / 2 : ℝ) (1 / 2),
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (v : ℂ)) * H v) =
        AddCircle.fourierCoeffOn (by norm_num : (-1 / 2 : ℝ) < 1 / 2) H (-k) := by
      rw [AddCircle.fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le (by norm_num)]
      simp only [show (1 / (1 / 2 - (-1 / 2 : ℝ)) : ℝ) = 1 by norm_num, one_smul]
      exact setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ by
        rw [smul_eq_mul, AddCircle.fourier_coe_apply]; congr 2; push_cast; norm_num
    exact h1.trans (h2.trans h3)
  have hsum := AddCircle.hasSum_sq_fourierCoeffOn (by norm_num : (-1 / 2 : ℝ) < 1 / 2) hH_L2
  rw [intervalIntegral.integral_of_le (by norm_num),
    show (1 / 2 - (-1 / 2 : ℝ))⁻¹ = (1 : ℝ) by norm_num, one_smul] at hsum
  refine (((Equiv.neg ℤ).hasSum_iff).mpr hsum).congr_fun fun k ↦ ?_
  dsimp only [Function.comp_apply, Equiv.neg_apply]; rw [hinner k]; rfl

end LevelParseval

/-! ### 3. The Calderón inequality for wavelet frames -/

section CalderonTheorem

private def bumpSpectrumFun (ξ₀ r : ℝ) : ℝ → ℂ :=
  (Metric.closedBall ξ₀ r).indicator (fun _ ↦ (((2 * r) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))

private lemma memLp_bumpSpectrumFun (ξ₀ r : ℝ) : MemLp (bumpSpectrumFun ξ₀ r) 2 volume :=
  memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet _
    (Or.inr (by rw [Real.volume_closedBall]; exact ENNReal.ofReal_ne_top))

private def bumpWaveletTestLp (ξ₀ r : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).symm ((memLp_bumpSpectrumFun ξ₀ r).toLp (bumpSpectrumFun ξ₀ r))

private lemma coeFn_fourierTransform_bumpWaveletTestLp (ξ₀ r : ℝ) :
    (Lp.fourierTransformₗᵢ ℝ ℂ (bumpWaveletTestLp ξ₀ r) : ℝ → ℂ) =ᵐ[volume]
      bumpSpectrumFun ξ₀ r := by
  rw [bumpWaveletTestLp, LinearIsometryEquiv.apply_symm_apply]
  exact (memLp_bumpSpectrumFun ξ₀ r).coeFn_toLp

private lemma norm_sq_bumpWaveletTestLp {ξ₀ r : ℝ} (hr : 0 < r) :
    ‖bumpWaveletTestLp ξ₀ r‖ ^ 2 = 1 := by
  rw [bumpWaveletTestLp, LinearIsometryEquiv.norm_map]
  have hto : (memLp_bumpSpectrumFun ξ₀ r).toLp (bumpSpectrumFun ξ₀ r) =
      indicatorConstLp 2 (s := Metric.closedBall ξ₀ r) measurableSet_closedBall
        (by rw [Real.volume_closedBall]; exact ENNReal.ofReal_ne_top)
        (((2 * r) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) :=
    Lp.ext ((memLp_bumpSpectrumFun ξ₀ r).coeFn_toLp.trans indicatorConstLp_coeFn.symm)
  rw [hto, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, Measure.real,
    Real.volume_closedBall, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * r),
    ENNReal.toReal_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_add (by positivity : 0 < 2 * r), neg_add_cancel, Real.rpow_zero, one_pow]

private lemma norm_sq_bumpSpectrumFun {ξ₀ r : ℝ} (hr : 0 < r) (x : ℝ) :
    ‖bumpSpectrumFun ξ₀ r x‖ ^ 2 =
      (2 * r)⁻¹ * (Metric.closedBall ξ₀ r).indicator (fun _ ↦ (1 : ℝ)) x := by
  by_cases hx : x ∈ Metric.closedBall ξ₀ r
  · simp only [bumpSpectrumFun, Set.indicator_of_mem hx, Complex.norm_real,
      Real.norm_eq_abs, mul_one]
    rw [abs_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 2 * r) _),
      ← Real.rpow_natCast ((2 * r) ^ (-(1 / 2 : ℝ))) 2,
      ← Real.rpow_mul (by positivity : 0 ≤ 2 * r),
      show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  · simp only [bumpSpectrumFun, Set.indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero,
      mul_zero]

private def bumpSupportFinset (a b ξ₀ r : ℝ) (j : ℤ) : Finset ℤ :=
  Finset.Icc ⌈b * a ^ (-j) * (ξ₀ - r) - 1 / 2⌉ ⌊b * a ^ (-j) * (ξ₀ + r) + 1 / 2⌋

private def bumpProd (ψ : Lp ℂ 2 (volume : Measure ℝ)) (a b ξ₀ r : ℝ) (j : ℤ) : ℝ → ℂ :=
  fun u ↦ (((a ^ ((j : ℝ) / 2) / b : ℝ) : ℂ) *
    star ((Lp.fourierTransformₗᵢ ℝ ℂ ψ) (b⁻¹ * u)) * bumpSpectrumFun ξ₀ r (a ^ j * b⁻¹ * u))

private lemma memLp_bumpProd {ψ : Lp ℂ 2 (volume : Measure ℝ)} {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) {ξ₀ r : ℝ} (hr : 0 < r) (j : ℤ) : MemLp (bumpProd ψ a b ξ₀ r j) 2 volume := by
  have hc_pos : 0 < a ^ j * b⁻¹ := mul_pos (zpow_pos ha j) (inv_pos.mpr hb)
  have h1 : MemLp (fun u : ℝ ↦ (((a ^ ((j : ℝ) / 2) / b : ℝ) : ℂ) *
      star ((Lp.fourierTransformₗᵢ ℝ ℂ ψ) (b⁻¹ * u)))) 2 volume :=
    (memLp_comp_mul_left (Lp.memLp _) (inv_ne_zero hb.ne')).star.const_mul _
  have h2 : MemLp (fun u : ℝ ↦ bumpSpectrumFun ξ₀ r (a ^ j * b⁻¹ * u)) ∞ volume := by
    refine memLp_top_of_bound (aestronglyMeasurable_comp_mul_left ((aestronglyMeasurable_const
      ).indicator measurableSet_closedBall) hc_pos.ne') ((2 * r) ^ (-(1 / 2 : ℝ)))
      (.of_forall fun u ↦ ?_)
    by_cases hu : a ^ j * b⁻¹ * u ∈ Metric.closedBall ξ₀ r
    · simp only [bumpSpectrumFun, Set.indicator_of_mem hu, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 2 * r) _)).le
    · simp only [bumpSpectrumFun, Set.indicator_of_notMem hu, norm_zero]
      exact Real.rpow_nonneg (by positivity) _
  exact h1.mul h2

private lemma not_mem_closedBall_of_not_mem_Icc {a b ξ₀ r v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (j : ℤ) (hv : v ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)) {n : ℤ}
    (hn : n ∉ bumpSupportFinset a b ξ₀ r j) :
    a ^ j * b⁻¹ * (v + (n : ℝ)) ∉ Metric.closedBall ξ₀ r := by
  intro hmem; rw [Real.closedBall_eq_Icc] at hmem
  have hinv_pos : 0 < b * a ^ (-j) := mul_pos hb (zpow_pos ha (-j))
  have hmul : b * a ^ (-j) * (a ^ j * b⁻¹ * (v + (n : ℝ))) = v + (n : ℝ) := by
    rw [show b * a ^ (-j) * (a ^ j * b⁻¹ * (v + (n : ℝ))) =
        (b * b⁻¹) * (a ^ (-j) * a ^ j) * (v + (n : ℝ)) by ring,
      mul_inv_cancel₀ hb.ne', ← zpow_add₀ ha.ne', neg_add_cancel, zpow_zero, one_mul, one_mul]
  have hlo : b * a ^ (-j) * (ξ₀ - r) ≤ v + (n : ℝ) :=
    hmul ▸ mul_le_mul_of_nonneg_left hmem.1 hinv_pos.le
  have hhi : v + (n : ℝ) ≤ b * a ^ (-j) * (ξ₀ + r) :=
    hmul ▸ mul_le_mul_of_nonneg_left hmem.2 hinv_pos.le
  exact hn (Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith [hv.2]),
    Int.le_floor.mpr (by linarith [hv.1])⟩)

private lemma level_sum_bumpWaveletTestLp
    {ψ : Lp ℂ 2 (volume : Measure ℝ)} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {ξ₀ r : ℝ} (hr : 0 < r) (j : ℤ) :
    HasSum (fun k : ℤ ↦ ‖⟪affineWaveletAtomLp ψ a b ha j k, bumpWaveletTestLp ξ₀ r⟫_ℂ‖ ^ 2)
      (∫ v in Set.Ioc (-1 / 2 : ℝ) (1 / 2),
        ‖∑ n ∈ bumpSupportFinset a b ξ₀ r j, bumpProd ψ a b ξ₀ r j (v + n)‖ ^ 2) :=
  parseval_wavelet_level ha hb (.of_forall fun _ ↦ rfl)
    (coeFn_fourierTransform_bumpWaveletTestLp ξ₀ r) (Lp.memLp _) (memLp_bumpSpectrumFun ξ₀ r)
    j (bumpSupportFinset a b ξ₀ r j) (fun v hv n hn ↦ by simp only [bumpSpectrumFun,
      Set.indicator_of_notMem (not_mem_closedBall_of_not_mem_Icc ha hb j hv hn), mul_zero])
    (memLp_bumpProd ha hb hr j)

private lemma sum_shift_integral_bumpProduct
    {ψ : Lp ℂ 2 (volume : Measure ℝ)} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {ξ₀ r : ℝ} (hr : 0 < r) (j : ℤ) :
    (∑ n ∈ bumpSupportFinset a b ξ₀ r j,
        ∫ v in Set.Ioc (-1 / 2 : ℝ) (1 / 2), ‖bumpProd ψ a b ξ₀ r j (v + n)‖ ^ 2) =
      ∫ u : ℝ, ‖bumpProd ψ a b ξ₀ r j u‖ ^ 2 := by
  have hint_hsq := (memLp_bumpProd (ψ := ψ) ha hb (ξ₀ := ξ₀) hr j).norm.integrable_sq
  have hshift : ∀ n ∈ bumpSupportFinset a b ξ₀ r j,
      (∫ v in Set.Ioc (-1 / 2 : ℝ) (1 / 2), ‖bumpProd ψ a b ξ₀ r j (v + n)‖ ^ 2) =
        ∫ u in Set.Ioc (-1 / 2 + (n : ℝ)) (1 / 2 + n), ‖bumpProd ψ a b ξ₀ r j u‖ ^ 2 :=
    fun n _ ↦ integral_ioc_shift n (fun u ↦ ‖bumpProd ψ a b ξ₀ r j u‖ ^ 2)
  rw [Finset.sum_congr rfl hshift, ← integral_biUnion_finset (bumpSupportFinset a b ξ₀ r j)
    (fun _ _ ↦ measurableSet_Ioc) (ioc_unit_shift_pairwiseDisjoint.set_pairwise _)
    (fun _ _ ↦ hint_hsq.integrableOn)]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ ?_
  let m : ℤ := ⌈u - 1 / 2⌉
  have hm : u - (m : ℝ) ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2) :=
    ⟨by linarith [Int.ceil_lt_add_one (u - 1 / 2)], by linarith [Int.le_ceil (u - 1 / 2)]⟩
  have hnot := not_mem_closedBall_of_not_mem_Icc (ξ₀ := ξ₀) (r := r) (n := m) ha hb j hm
    (fun hms ↦ hu (Set.mem_biUnion hms ⟨by linarith [hm.1], by linarith [hm.2]⟩))
  rw [sub_add_cancel] at hnot
  simp only [bumpProd, bumpSpectrumFun, Set.indicator_of_notMem hnot, mul_zero, norm_zero,
    zero_pow two_ne_zero]

private lemma no_overlap_level_bumpWaveletTestLp
    {ψ : Lp ℂ 2 (volume : Measure ℝ)} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {ξ₀ r : ℝ} (hr : 0 < r) {j : ℤ} (hno : 2 * r * b < a ^ j) :
    ∑' k : ℤ, ‖⟪affineWaveletAtomLp ψ a b ha j k, bumpWaveletTestLp ξ₀ r⟫_ℂ‖ ^ 2 =
      b⁻¹ * ⨍ γ in Metric.closedBall ξ₀ r,
        ‖(Lp.fourierTransformₗᵢ ℝ ℂ ψ) (a ^ (-j) * γ)‖ ^ 2 ∂volume := by
  let s := bumpSupportFinset a b ξ₀ r j; let h := bumpProd ψ a b ξ₀ r j
  rw [(level_sum_bumpWaveletTestLp (ψ := ψ) ha hb (ξ₀ := ξ₀) hr j).tsum_eq]
  have huniq : ∀ v : ℝ, ∀ n₁ n₂ : ℤ, a ^ j * b⁻¹ * (v + n₁) ∈ Metric.closedBall ξ₀ r →
      a ^ j * b⁻¹ * (v + n₂) ∈ Metric.closedBall ξ₀ r → n₁ = n₂ := by
    intro v n₁ n₂ hn₁ hn₂; rw [Real.closedBall_eq_Icc] at hn₁ hn₂
    have habs : |a ^ j * b⁻¹ * (v + n₁) - a ^ j * b⁻¹ * (v + n₂)| ≤ 2 * r :=
      abs_le.mpr ⟨by linarith [hn₁.1, hn₂.2], by linarith [hn₁.2, hn₂.1]⟩
    rw [← mul_sub, show (v + (n₁ : ℝ)) - (v + n₂) = (n₁ : ℝ) - n₂ by ring, abs_mul,
      abs_of_pos (mul_pos (zpow_pos ha j) (inv_pos.mpr hb))] at habs
    have h1 := mul_le_mul_of_nonneg_left habs (mul_pos hb (zpow_pos ha (-j))).le
    rw [show b * a ^ (-j) * (a ^ j * b⁻¹ * |(n₁ : ℝ) - n₂|) =
        (b * b⁻¹) * (a ^ (-j) * a ^ j) * |(n₁ : ℝ) - n₂| by ring, mul_inv_cancel₀ hb.ne',
      ← zpow_add₀ ha.ne', neg_add_cancel, zpow_zero, one_mul, one_mul] at h1
    have h3 := mul_lt_mul_of_pos_right hno (zpow_pos ha (-j))
    rw [← zpow_add₀ ha.ne', add_neg_cancel, zpow_zero] at h3
    have hlt_abs := abs_lt.mp (by exact_mod_cast (by linarith : |(n₁ : ℝ) - n₂| < 1) :
      |(n₁ - n₂ : ℤ)| < 1)
    omega
  have hpt : ∀ v : ℝ, ‖∑ n ∈ s, h (v + n)‖ ^ 2 = ∑ n ∈ s, ‖h (v + n)‖ ^ 2 := by
    intro v; by_cases hex : ∃ n₀ ∈ s, a ^ j * b⁻¹ * (v + n₀) ∈ Metric.closedBall ξ₀ r
    · obtain ⟨n₀, hn₀s, hn₀m⟩ := hex
      have heq : ∀ n ∈ s, n ≠ n₀ → h (v + n) = 0 := fun n _ hne ↦ by
        simp only [h, bumpProd, bumpSpectrumFun,
          Set.indicator_of_notMem (fun hm ↦ hne (huniq v n n₀ hm hn₀m)), mul_zero]
      rw [Finset.sum_eq_single_of_mem n₀ hn₀s heq, Finset.sum_eq_single_of_mem n₀ hn₀s fun n hn
        hne ↦ by rw [heq n hn hne, norm_zero, zero_pow two_ne_zero]]
    · push Not at hex
      have hz : ∀ n ∈ s, h (v + n) = 0 := fun n hn ↦ by
        simp only [h, bumpProd, bumpSpectrumFun, Set.indicator_of_notMem (hex n hn), mul_zero]
      rw [Finset.sum_eq_zero hz, norm_zero, zero_pow two_ne_zero,
        Finset.sum_eq_zero fun n hn ↦ by rw [hz n hn, norm_zero, zero_pow two_ne_zero]]
  have hint_hsq := (memLp_bumpProd (ψ := ψ) ha hb (ξ₀ := ξ₀) hr j).norm.integrable_sq
  rw [setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ hpt v,
    integral_finsetSum s fun n _ ↦ (hint_hsq.comp_add_right (n : ℝ)).integrableOn,
    sum_shift_integral_bumpProduct ha hb hr j,
    integral_sq_eq_scale_mul_integral (mul_pos hb (zpow_pos ha (-j)))]
  have heq : ∀ γ : ℝ, (b * a ^ (-j)) * ‖bumpProd ψ a b ξ₀ r j ((b * a ^ (-j)) * γ)‖ ^ 2 =
      (b⁻¹ * (2 * r)⁻¹) * (Metric.closedBall ξ₀ r).indicator
        (fun γ ↦ ‖(Lp.fourierTransformₗᵢ ℝ ℂ ψ) (a ^ (-j) * γ)‖ ^ 2) γ := fun γ ↦ by
    dsimp only [bumpProd]
    rw [level_norm_sq_comp_neg_scale ha hb j _ (bumpSpectrumFun ξ₀ r) γ,
      norm_sq_bumpSpectrumFun hr]
    by_cases hγ : γ ∈ Metric.closedBall ξ₀ r
    · simp only [Set.indicator_of_mem hγ, mul_one]; ring
    · simp only [Set.indicator_of_notMem hγ, mul_zero]
  rw [integral_congr_ae (.of_forall heq), integral_const_mul,
    integral_indicator measurableSet_closedBall, setAverage_eq, Measure.real,
    Real.volume_closedBall, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * r), smul_eq_mul,
    mul_assoc]

private lemma overlap_level_le_bumpWaveletTestLp
    {ψ : Lp ℂ 2 (volume : Measure ℝ)} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {ξ₀ r : ℝ} (hr : 0 < r) {j : ℤ} (hle : a ^ j ≤ 2 * r * b) :
    ∑' k : ℤ, ‖⟪affineWaveletAtomLp ψ a b ha j k, bumpWaveletTestLp ξ₀ r⟫_ℂ‖ ^ 2 ≤
      2 * ∫ η in {η : ℝ | a ^ j * η ∈ Metric.closedBall ξ₀ r},
        ‖(Lp.fourierTransformₗᵢ ℝ ℂ ψ) η‖ ^ 2 := by
  classical
  let s := bumpSupportFinset a b ξ₀ r j; let h := bumpProd ψ a b ξ₀ r j
  rw [(level_sum_bumpWaveletTestLp (ψ := ψ) ha hb (ξ₀ := ξ₀) hr j).tsum_eq]
  have hpt : ∀ v : ℝ,
      ‖∑ n ∈ s, h (v + n)‖ ^ 2 ≤ (4 * r * b * a ^ (-j)) * ∑ n ∈ s, ‖h (v + n)‖ ^ 2 := by
    intro v; let T : Finset ℤ :=
      s.filter (fun n : ℤ ↦ a ^ j * b⁻¹ * (v + n) ∈ Metric.closedBall ξ₀ r)
    have hH_T : ∑ n ∈ s, h (v + n) = ∑ n ∈ T, h (v + n) := by
      have hz : ∑ n ∈ s.filter (fun n : ℤ ↦ a ^ j * b⁻¹ * (v + n) ∉ Metric.closedBall ξ₀ r),
          h (v + n) = 0 := Finset.sum_eq_zero fun n hn ↦ by
        simp only [Finset.mem_filter] at hn
        simp only [h, bumpProd, bumpSpectrumFun, Set.indicator_of_notMem hn.2, mul_zero]
      rw [← Finset.sum_filter_add_sum_filter_not s
        (fun n : ℤ ↦ a ^ j * b⁻¹ * (v + n) ∈ Metric.closedBall ξ₀ r), hz, add_zero]
    rw [hH_T]
    have hcard : (T.card : ℝ) ≤ 4 * r * b * a ^ (-j) := by
      by_cases hT : T.Nonempty
      · let nmin := T.min' hT; let nmax := T.max' hT
        have hnmin_le : nmin ≤ nmax := T.min'_le nmax (T.max'_mem hT)
        have hcard_le : (T.card : ℝ) ≤ ((nmax : ℝ) - nmin + 1) := by
          have hc1 : T.card ≤ (Finset.Icc nmin nmax).card :=
            Finset.card_le_card fun n hn ↦ Finset.mem_Icc.mpr ⟨T.min'_le n hn, T.le_max' n hn⟩
          rw [Int.card_Icc] at hc1
          have hc2 : (T.card : ℝ) ≤ (((nmax + 1 - nmin).toNat : ℤ) : ℝ) := by exact_mod_cast hc1
          rw [Int.toNat_of_nonneg (by omega)] at hc2; push_cast at hc2; linarith
        have hmin_m := (Finset.mem_filter.mp (show nmin ∈ s.filter _ from T.min'_mem hT)).2
        have hmax_m := (Finset.mem_filter.mp (show nmax ∈ s.filter _ from T.max'_mem hT)).2
        rw [Real.closedBall_eq_Icc] at hmin_m hmax_m
        have hdiff_m : a ^ j * b⁻¹ * ((nmax : ℝ) - nmin) ≤ 2 * r := by
          linarith [sub_le_sub hmax_m.2 hmin_m.1, show a ^ j * b⁻¹ * (v + nmax) -
            a ^ j * b⁻¹ * (v + nmin) = a ^ j * b⁻¹ * ((nmax : ℝ) - nmin) by ring]
        have hdiff_n : (nmax : ℝ) - nmin ≤ 2 * r * b * a ^ (-j) := by
          have h1 := mul_le_mul_of_nonneg_left hdiff_m (mul_pos hb (zpow_pos ha (-j))).le
          rw [show b * a ^ (-j) * (a ^ j * b⁻¹ * ((nmax : ℝ) - nmin)) = (b * b⁻¹) *
              (a ^ (-j) * a ^ j) * ((nmax : ℝ) - nmin) by ring, mul_inv_cancel₀ hb.ne',
            ← zpow_add₀ ha.ne', neg_add_cancel, zpow_zero, one_mul, one_mul] at h1
          linarith
        have hge1 : 1 ≤ 2 * r * b * a ^ (-j) := by
          have h1 := mul_le_mul_of_nonneg_right hle (zpow_pos ha (-j)).le
          rwa [← zpow_add₀ ha.ne', add_neg_cancel, zpow_zero] at h1
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hT
        rw [hT, Finset.card_empty, Nat.cast_zero]; have := zpow_pos ha (-j); positivity
    have hsum_sub : ∑ n ∈ T, ‖h (v + n)‖ ^ 2 ≤ ∑ n ∈ s, ‖h (v + n)‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
    exact (norm_sum_sq_le_card_mul_sum_norm_sq T (fun n ↦ h (v + n))).trans
      ((mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hsum_sub (by positivity)))
  have hint_hsq := (memLp_bumpProd (ψ := ψ) ha hb (ξ₀ := ξ₀) hr j).norm.integrable_sq
  have hint_lhs : Integrable (fun v : ℝ ↦ ‖∑ n ∈ s, h (v + n)‖ ^ 2)
      (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))) :=
    (memLp_finsetSum s fun n _ ↦ ((memLp_bumpProd ha hb hr j).comp_measurePreserving
      (measurePreserving_add_right volume (n : ℝ))).restrict _).norm.integrable_sq
  have hint_rhs : Integrable (fun v : ℝ ↦ (4 * r * b * a ^ (-j)) * ∑ n ∈ s, ‖h (v + n)‖ ^ 2)
      (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))) :=
    (integrable_finsetSum s fun n _ ↦ (hint_hsq.comp_add_right (n : ℝ)).integrableOn).const_mul _
  have hmono := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc fun v _ ↦ hpt v
  rw [integral_const_mul, integral_finsetSum s fun n _ ↦
    (hint_hsq.comp_add_right (n : ℝ)).integrableOn, sum_shift_integral_bumpProduct ha hb hr j,
    integral_sq_eq_scale_mul_integral hb] at hmono
  have heq : ∀ η : ℝ, b * ‖bumpProd ψ a b ξ₀ r j (b * η)‖ ^ 2 =
      (a ^ j / (b * (2 * r))) * ({η : ℝ | a ^ j * η ∈ Metric.closedBall ξ₀ r}.indicator
        (fun η ↦ ‖(Lp.fourierTransformₗᵢ ℝ ℂ ψ) η‖ ^ 2) η) := fun η ↦ by
    dsimp only [bumpProd]; rw [level_norm_sq_comp_b ha hb j _ (bumpSpectrumFun ξ₀ r) η,
      norm_sq_bumpSpectrumFun hr (a ^ j * η)]
    by_cases hη : a ^ j * η ∈ Metric.closedBall ξ₀ r
    · have hmem : η ∈ {η : ℝ | a ^ j * η ∈ Metric.closedBall ξ₀ r} := hη
      simp only [Set.indicator_of_mem hη, Set.indicator_of_mem hmem, mul_one]; ring
    · have hnotmem : η ∉ {η : ℝ | a ^ j * η ∈ Metric.closedBall ξ₀ r} := hη
      simp only [Set.indicator_of_notMem hη, Set.indicator_of_notMem hnotmem, mul_zero]
  have hmeas_Ij : MeasurableSet {η : ℝ | a ^ j * η ∈ Metric.closedBall ξ₀ r} :=
    measurableSet_closedBall.preimage (continuous_const.mul continuous_id).measurable
  rw [integral_congr_ae (.of_forall heq), integral_const_mul, integral_indicator hmeas_Ij,
    ← mul_assoc, show (4 * r * b * a ^ (-j)) * (a ^ j / (b * (2 * r))) = 2 by
      rw [show (4 * r * b * a ^ (-j)) * (a ^ j / (b * (2 * r))) =
          ((4 * r) / (2 * r)) * (b / b) * (a ^ (-j) * a ^ j) by ring,
        ← zpow_add₀ ha.ne', neg_add_cancel, zpow_zero, mul_one]
      field_simp [hr.ne', hb.ne']; norm_num] at hmono
  exact hmono

private lemma calderon_upper
    {ψ : Lp ℂ 2 (volume : Measure ℝ)} {a b A B : ℝ} (ha : 1 < a) (hb : 0 < b)
    (hf : InnerProductSpace.IsHilbertFrame ℂ (waveletSystemLp ψ a b (zero_lt_one.trans ha)) A B) :
    ∀ᵐ γ ∂(volume : Measure ℝ),
      Summable (fun j : ℤ ↦ ‖(Lp.fourierTransformₗᵢ ℝ ℂ ψ) (a ^ j * γ)‖ ^ 2) ∧
        (∑' j : ℤ, ‖(Lp.fourierTransformₗᵢ ℝ ℂ ψ) (a ^ j * γ)‖ ^ 2) ≤ b * B := by
  have ha_pos : 0 < a := zero_lt_one.trans ha
  let ψhat : ℝ → ℂ := ⇑(Lp.fourierTransformₗᵢ ℝ ℂ ψ)
  have hterm_int : ∀ j : ℤ, Integrable (fun γ : ℝ ↦ ‖ψhat (a ^ (-j) * γ)‖ ^ 2) volume :=
    fun j ↦ (memLp_comp_mul_left (Lp.memLp _) (zpow_ne_zero (-j) ha_pos.ne')).norm.integrable_sq
  have hN_le : ∀ N : ℕ, ∀ᵐ γ ∂(volume : Measure ℝ),
      (∑ j ∈ Finset.Icc (-(N : ℤ)) N, ‖ψhat (a ^ (-j) * γ)‖ ^ 2) ≤ b * B := by
    intro N
    let G_N : ℝ → ℝ := fun γ ↦ ∑ j ∈ Finset.Icc (-(N : ℤ)) N, ‖ψhat (a ^ (-j) * γ)‖ ^ 2
    have hGN_loc : LocallyIntegrable G_N volume :=
      (integrable_finsetSum _ fun j _ ↦ hterm_int j).locallyIntegrable
    have havg_le : ∀ (ξ₀ : ℝ) {r : ℝ}, 0 < r → r < a ^ (-(N : ℤ)) / (2 * b) →
        ⨍ γ in Metric.closedBall ξ₀ r, G_N γ ∂volume ≤ b * B := by
      intro ξ₀ r hr hrmax
      have hno : ∀ j ∈ Finset.Icc (-(N : ℤ)) N, 2 * r * b < a ^ j := fun j hj ↦
        (by linarith [(lt_div_iff₀ (by positivity : 0 < 2 * b)).mp hrmax] :
          2 * r * b < a ^ (-(N : ℤ))).trans_le
          (zpow_le_zpow_right₀ ha.le (Finset.mem_Icc.mp hj).1)
      have hsum_j : ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
          ∑' k : ℤ, ‖⟪affineWaveletAtomLp ψ a b ha_pos j k, bumpWaveletTestLp ξ₀ r⟫_ℂ‖ ^ 2 ≤ B := by
        have hprod := hf.isBesselFamily.summable (bumpWaveletTestLp ξ₀ r)
        simp_rw [waveletSystemLp_apply] at hprod
        refine ((summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mp hprod).2.sum_le_tsum _
          (fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) |>.trans ?_
        rw [← hprod.tsum_prod]
        simpa only [waveletSystemLp_apply] using (hf.isBesselFamily.tsum_le
          (bumpWaveletTestLp ξ₀ r)).trans_eq (by rw [norm_sq_bumpWaveletTestLp hr, mul_one])
      have hrewrite : b⁻¹ * ⨍ γ in Metric.closedBall ξ₀ r, G_N γ ∂volume =
          ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
            ∑' k : ℤ, ‖⟪affineWaveletAtomLp ψ a b ha_pos j k, bumpWaveletTestLp ξ₀ r⟫_ℂ‖ ^ 2 := by
        rw [setAverage_eq, smul_eq_mul, integral_finsetSum _ fun j _ ↦
          (hterm_int j).integrableOn, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [no_overlap_level_bumpWaveletTestLp ha_pos hb hr (hno j hj),
          setAverage_eq, smul_eq_mul]
      calc ⨍ γ in Metric.closedBall ξ₀ r, G_N γ ∂volume
        _ = b * (b⁻¹ * ⨍ γ in Metric.closedBall ξ₀ r, G_N γ ∂volume) := by
          rw [← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]
        _ ≤ b * B := mul_le_mul_of_nonneg_left (hrewrite ▸ hsum_j) hb.le
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume hGN_loc 1] with γ hγ
    refine le_of_tendsto (hγ (fun _ : ℝ ↦ γ) id tendsto_id (eventually_mem_nhdsWithin.mono
      fun r hr ↦ by rw [Metric.mem_closedBall, dist_self, one_mul]; exact le_of_lt hr)) ?_
    filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds
      (Iio_mem_nhds (div_pos (zpow_pos ha_pos _) (by positivity) : 0 < a ^ (-(N : ℤ)) / (2 * b)))]
      with r hr0 hr1
    exact havg_le γ hr0 hr1
  filter_upwards [ae_all_iff.mpr hN_le] with γ hγ
  have hsum_le : ∀ s : Finset ℤ, (∑ j ∈ s, ‖ψhat (a ^ (-j) * γ)‖ ^ 2) ≤ b * B := fun s ↦ by
    let N : ℕ := s.sup Int.natAbs
    have hsub : s ⊆ Finset.Icc (-(N : ℤ)) N := fun j hj ↦
      Finset.mem_Icc.mpr (by have := Finset.le_sup (f := Int.natAbs) hj; omega)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _).trans (hγ N)
  have hsum_pos : Summable (fun j : ℤ ↦ ‖ψhat (a ^ j * γ)‖ ^ 2) :=
    (Equiv.neg ℤ).summable_iff.mp (by
      simpa only [Function.comp_def, Equiv.neg_apply] using
        summable_of_sum_le (fun _ ↦ sq_nonneg _) hsum_le)
  have htsum_eq : ∑' j : ℤ, ‖ψhat (a ^ j * γ)‖ ^ 2 = ∑' j : ℤ, ‖ψhat (a ^ (-j) * γ)‖ ^ 2 := by
    simpa only [Equiv.neg_apply] using
      ((Equiv.neg ℤ).tsum_eq (fun j : ℤ ↦ ‖ψhat (a ^ j * γ)‖ ^ 2)).symm
  exact ⟨hsum_pos, htsum_eq ▸ Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) hsum_le⟩

private lemma calderon_lower
    {ψ : Lp ℂ 2 (volume : Measure ℝ)} {a b A B : ℝ} (ha : 1 < a) (hb : 0 < b)
    (hf : InnerProductSpace.IsHilbertFrame ℂ (waveletSystemLp ψ a b (zero_lt_one.trans ha)) A B)
    (hup : ∀ᵐ γ ∂(volume : Measure ℝ),
      Summable (fun j : ℤ ↦ ‖(Lp.fourierTransformₗᵢ ℝ ℂ ψ) (a ^ j * γ)‖ ^ 2) ∧
        (∑' j : ℤ, ‖(Lp.fourierTransformₗᵢ ℝ ℂ ψ) (a ^ j * γ)‖ ^ 2) ≤ b * B) :
    ∀ᵐ γ ∂(volume : Measure ℝ),
      b * A ≤ ∑' j : ℤ, ‖(Lp.fourierTransformₗᵢ ℝ ℂ ψ) (a ^ j * γ)‖ ^ 2 := by
  have ha_pos : 0 < a := zero_lt_one.trans ha
  let ψhat : ℝ → ℂ := ⇑(Lp.fourierTransformₗᵢ ℝ ℂ ψ)
  have hψ_m : MemLp ψhat 2 volume := Lp.memLp _
  let G : ℝ → ℝ := fun γ ↦ ∑' j : ℤ, ‖ψhat (a ^ j * γ)‖ ^ 2
  have hG_meas : AEStronglyMeasurable G volume := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun N : ℕ ↦ fun γ : ℝ ↦ ∑ j ∈ Finset.Icc (-(N : ℤ)) N, ‖ψhat (a ^ j * γ)‖ ^ 2)
      (fun N ↦ (integrable_finsetSum _ fun j _ ↦
        (memLp_comp_mul_left hψ_m
          (zpow_ne_zero j ha_pos.ne')).norm.integrable_sq).aestronglyMeasurable) ?_
    filter_upwards [hup] with γ hγ; exact tendsto_sum_Icc_of_hasSum hγ.1.hasSum
  have hG_loc : LocallyIntegrable G volume := by
    refine (locallyIntegrable_const (b * B)).mono hG_meas ?_
    filter_upwards [hup] with γ hγ
    rw [Real.norm_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _), Real.norm_eq_abs]
    exact hγ.2.trans (le_abs_self _)
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume hG_loc 1,
    (by rw [ae_iff]; simp : ∀ᵐ γ ∂(volume : Measure ℝ), γ ≠ 0)] with ξ₀ hξ₀_leb hξ₀_ne
  have hbound_r : ∀ {r : ℝ}, 0 < r → r < |ξ₀| * (a - 1) / (a + 1) → r < |ξ₀| / 2 →
      A ≤ b⁻¹ * ⨍ γ in Metric.closedBall ξ₀ r, G γ ∂volume +
        2 * ∫ η : ℝ, {η : ℝ | |ξ₀| / (4 * r * b) ≤ |η|}.indicator
          (fun η ↦ ‖ψhat η‖ ^ 2) η := by
    intro r hr hr1 hr2
    let I : ℤ → Set ℝ := fun j ↦ {η : ℝ | a ^ j * η ∈ Metric.closedBall ξ₀ r}
    let J : ℤ → Set ℝ := fun j ↦ if a ^ j ≤ 2 * r * b then I j else ∅
    have hI_meas : ∀ j : ℤ, MeasurableSet (I j) := fun j ↦
      measurableSet_closedBall.preimage (continuous_const.mul continuous_id).measurable
    have hJ_meas : ∀ j : ℤ, MeasurableSet (J j) := fun j ↦ by
      by_cases h : a ^ j ≤ 2 * r * b <;> simp [J, h, hI_meas j]
    have hdisj_lt : ∀ {j₁ j₂ : ℤ}, j₁ < j₂ → Disjoint (I j₁) (I j₂) := by
      intro j₁ j₂ hlt; rw [Set.disjoint_left]; intro η h1 h2
      have htri1 := abs_sub_abs_le_abs_sub ξ₀ (a ^ j₁ * η)
      have hd1 : |ξ₀ - a ^ j₁ * η| ≤ r := by
        simpa only [Real.dist_eq, abs_sub_comm] using Metric.mem_closedBall.mp h1
      rw [abs_mul, abs_of_pos (zpow_pos ha_pos j₁)] at htri1
      have htri2 : |a ^ j₂ * η| ≤ |a ^ j₂ * η - ξ₀| + |ξ₀| := by
        simpa only [sub_add_cancel] using abs_add_le (a ^ j₂ * η - ξ₀) ξ₀
      have hd2 : |a ^ j₂ * η - ξ₀| ≤ r := by
        simpa only [Real.dist_eq] using Metric.mem_closedBall.mp h2
      rw [abs_mul, abs_of_pos (zpow_pos ha_pos j₂)] at htri2
      have hpow : a * (a ^ j₁ * |η|) ≤ a ^ j₂ * |η| := by
        rw [← mul_assoc, mul_comm a (a ^ j₁), ← zpow_add_one₀ ha_pos.ne']
        exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ ha.le (by omega)) (abs_nonneg η)
      have h1' : |ξ₀| - r ≤ a ^ j₁ * |η| := by linarith
      have h2' : a ^ j₂ * |η| ≤ |ξ₀| + r := by linarith
      have hdiv : |ξ₀| * (a - 1) / (a + 1) ≤ r := (div_le_iff₀ (by linarith)).mpr
        (by linarith [(mul_le_mul_of_nonneg_left h1' ha_pos.le).trans (hpow.trans h2')])
      linarith
    have hJ_disj : Pairwise (Function.onFun Disjoint J) := by
      have hJI : ∀ j, J j ⊆ I j := fun j ↦ by by_cases h : a ^ j ≤ 2 * r * b <;> simp [J, h]
      intro j₁ j₂ hne; rcases lt_or_gt_of_ne hne with h | h
      · exact (hdisj_lt h).mono (hJI j₁) (hJI j₂)
      · exact (hdisj_lt h).symm.mono (hJI j₁) (hJI j₂)
    have hJ_sub : (⋃ j : ℤ, J j) ⊆ {η : ℝ | |ξ₀| / (4 * r * b) ≤ |η|} := by
      intro η hη; rcases Set.mem_iUnion.mp hη with ⟨j, hj⟩
      by_cases hle_j : a ^ j ≤ 2 * r * b
      · have hdist : |ξ₀ - a ^ j * η| ≤ r := by
          simpa only [Real.dist_eq, abs_sub_comm] using
            Metric.mem_closedBall.mp (by simpa only [J, hle_j, ↓reduceIte] using hj : η ∈ I j)
        have htri := abs_sub_abs_le_abs_sub ξ₀ (a ^ j * η)
        rw [abs_mul, abs_of_pos (zpow_pos ha_pos j)] at htri
        have h2 := mul_le_mul_of_nonneg_right hle_j (abs_nonneg η)
        refine (div_le_iff₀ (by positivity : 0 < 4 * r * b)).mpr ?_
        linarith [show 2 * (2 * r * b * |η|) = |η| * (4 * r * b) by ring]
      · simp [J, hle_j] at hj
    have hf_int : ∀ j : ℤ, Integrable (fun γ : ℝ ↦ ‖ψhat (a ^ (-j) * γ)‖ ^ 2) volume :=
      fun j ↦ (memLp_comp_mul_left hψ_m (zpow_ne_zero (-j) ha_pos.ne')).norm.integrable_sq
    have hterm1_sum : Summable (fun j : ℤ ↦ ∫ γ in Metric.closedBall ξ₀ r,
        ‖ψhat (a ^ (-j) * γ)‖ ^ 2) := by
      refine summable_of_sum_le (c := (2 * r) * (b * B))
        (fun _ ↦ setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ sq_nonneg _) fun s ↦ ?_
      have hsum_ae : ∀ᵐ γ ∂(volume.restrict (Metric.closedBall ξ₀ r)),
          (∑ j ∈ s, ‖ψhat (a ^ (-j) * γ)‖ ^ 2) ≤ b * B := by
        filter_upwards [ae_restrict_of_ae hup] with γ hγ
        rw [show ∑ j ∈ s, ‖ψhat (a ^ (-j) * γ)‖ ^ 2 = ∑ j ∈ s.image (- ·), ‖ψhat (a ^ j * γ)‖ ^ 2
          from (Finset.sum_image (f := fun j : ℤ ↦ ‖ψhat (a ^ j * γ)‖ ^ 2)
            fun _ _ _ _ h ↦ neg_inj.mp h).symm]
        exact (hγ.1.sum_le_tsum (s.image (- ·)) fun _ _ ↦ sq_nonneg _).trans hγ.2
      rw [← integral_finsetSum s fun j _ ↦ (hf_int j).integrableOn]
      have hle_int := integral_mono_ae (integrable_finsetSum s fun j _ ↦ (hf_int j).integrableOn)
        (integrableOn_const (by rw [Real.volume_closedBall]; exact ENNReal.ofReal_ne_top)) hsum_ae
      simpa only [setIntegral_const, Measure.real, Real.volume_closedBall,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * r), smul_eq_mul] using hle_int
    have hterm1_eq : (∑' j : ℤ, ∫ γ in Metric.closedBall ξ₀ r, ‖ψhat (a ^ (-j) * γ)‖ ^ 2) =
        ∫ γ in Metric.closedBall ξ₀ r, G γ := by
      have hlint : (∑' j : ℤ, ∫⁻ γ in Metric.closedBall ξ₀ r,
          ‖‖ψhat (a ^ (-j) * γ)‖ ^ 2‖ₑ ∂volume) ≠ ∞ := by
        have hterm_en : ∀ j : ℤ, (∫⁻ γ in Metric.closedBall ξ₀ r,
            ‖‖ψhat (a ^ (-j) * γ)‖ ^ 2‖ₑ ∂volume) = ENNReal.ofReal
              (∫ γ in Metric.closedBall ξ₀ r, ‖ψhat (a ^ (-j) * γ)‖ ^ 2) := fun j ↦ by
          rw [show (fun γ : ℝ ↦ ‖‖ψhat (a ^ (-j) * γ)‖ ^ 2‖ₑ) =
              fun γ : ℝ ↦ ENNReal.ofReal (‖ψhat (a ^ (-j) * γ)‖ ^ 2) by
            ext γ; exact Real.eNorm_of_nonneg (sq_nonneg _),
            ← ofReal_integral_eq_lintegral_ofReal (hf_int j).integrableOn
              (.of_forall fun _ ↦ sq_nonneg _)]
        simp_rw [hterm_en]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ setIntegral_nonneg measurableSet_closedBall
          fun _ _ ↦ sq_nonneg _) hterm1_sum]
        exact ENNReal.ofReal_ne_top
      rw [← integral_tsum (fun j ↦ (hf_int j).integrableOn.aestronglyMeasurable) hlint]
      refine setIntegral_congr_fun measurableSet_closedBall fun γ _ ↦ ?_
      dsimp only [G]; simpa only [Equiv.neg_apply] using
        (Equiv.neg ℤ).tsum_eq (fun j : ℤ ↦ ‖ψhat (a ^ j * γ)‖ ^ 2)
    have hterm2_hasSum :=
      hasSum_integral_iUnion hJ_meas hJ_disj hψ_m.norm.integrable_sq.integrableOn
    let t1 : ℤ → ℝ := fun j ↦
      b⁻¹ * ⨍ γ in Metric.closedBall ξ₀ r, ‖ψhat (a ^ (-j) * γ)‖ ^ 2 ∂volume
    let t2 : ℤ → ℝ := fun j ↦ 2 * ∫ η in J j, ‖ψhat η‖ ^ 2
    have ht1_fun : t1 = fun j ↦ (b⁻¹ * (2 * r)⁻¹) *
        ∫ γ in Metric.closedBall ξ₀ r, ‖ψhat (a ^ (-j) * γ)‖ ^ 2 := by
      ext j; dsimp only [t1]
      rw [setAverage_eq, Measure.real, Real.volume_closedBall,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * r), smul_eq_mul, mul_assoc]
    have ht1_eq : (∑' j : ℤ, t1 j) = b⁻¹ * ⨍ γ in Metric.closedBall ξ₀ r, G γ ∂volume := by
      rw [ht1_fun, tsum_mul_left, hterm1_eq, setAverage_eq, Measure.real, Real.volume_closedBall,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * r), smul_eq_mul, mul_assoc]
    have hprod_sum : Summable (fun jk : ℤ × ℤ ↦
        ‖⟪affineWaveletAtomLp ψ a b ha_pos jk.1 jk.2, bumpWaveletTestLp ξ₀ r⟫_ℂ‖ ^ 2) := by
      simpa only [waveletSystemLp_apply] using hf.isBesselFamily.summable (bumpWaveletTestLp ξ₀ r)
    have hA_le : A ≤ ∑' j : ℤ, ∑' k : ℤ,
        ‖⟪affineWaveletAtomLp ψ a b ha_pos j k, bumpWaveletTestLp ξ₀ r⟫_ℂ‖ ^ 2 := by
      rw [← hprod_sum.tsum_prod]
      have hlow := ((InnerProductSpace.isHilbertFrame_iff.mp hf).2.2 (bumpWaveletTestLp ξ₀ r)).2.1
      rw [norm_sq_bumpWaveletTestLp hr, mul_one] at hlow
      simpa only [waveletSystemLp_apply] using hlow
    have hlev_le : ∀ j : ℤ,
        (∑' k : ℤ, ‖⟪affineWaveletAtomLp ψ a b ha_pos j k, bumpWaveletTestLp ξ₀ r⟫_ℂ‖ ^ 2) ≤
          t1 j + t2 j := by
      intro j; by_cases hle : a ^ j ≤ 2 * r * b
      · have h0 : 0 ≤ t1 j :=
          mul_nonneg (inv_nonneg.mpr hb.le) (integral_nonneg fun _ ↦ sq_nonneg _)
        exact (overlap_level_le_bumpWaveletTestLp ha_pos hb hr hle).trans
          (by dsimp only [t2]; rw [show J j = I j by simp [J, hle]]; linarith)
      · have h0 : 0 ≤ t2 j := mul_nonneg (by norm_num)
          (setIntegral_nonneg (hJ_meas j) fun _ _ ↦ sq_nonneg _)
        exact (no_overlap_level_bumpWaveletTestLp ha_pos hb hr (lt_of_not_ge hle)).le.trans
          (by dsimp only [t1]; linarith)
    have hsum_le : A ≤ (∑' j : ℤ, t1 j) + (∑' j : ℤ, t2 j) :=
      hA_le.trans (((summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mp hprod_sum).2.tsum_le_tsum
        hlev_le ((ht1_fun ▸ hterm1_sum.mul_left _).add (hterm2_hasSum.summable.mul_left 2))
        |>.trans_eq
          ((ht1_fun ▸ hterm1_sum.mul_left _).tsum_add (hterm2_hasSum.summable.mul_left 2)))
    have ht2_le : (∑' j : ℤ, t2 j) ≤ 2 * ∫ η : ℝ,
        {η : ℝ | |ξ₀| / (4 * r * b) ≤ |η|}.indicator (fun η ↦ ‖ψhat η‖ ^ 2) η := by
      dsimp only [t2]; rw [tsum_mul_left, hterm2_hasSum.tsum_eq, integral_indicator
        (measurableSet_le measurable_const continuous_abs.measurable)]
      exact mul_le_mul_of_nonneg_left (setIntegral_mono_set
        hψ_m.norm.integrable_sq.integrableOn (.of_forall fun _ ↦ sq_nonneg _)
        (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hJ_sub, measure_empty]))) (by norm_num)
    linarith [ht1_eq, hsum_le, ht2_le]
  have hlim1 : Tendsto (fun r : ℝ ↦ b⁻¹ * ⨍ γ in Metric.closedBall ξ₀ r, G γ ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 (b⁻¹ * G ξ₀)) :=
    (hξ₀_leb (fun _ : ℝ ↦ ξ₀) id tendsto_id (eventually_mem_nhdsWithin.mono fun r hr ↦ by
      rw [Metric.mem_closedBall, dist_self, one_mul]; exact le_of_lt hr)).const_mul b⁻¹
  have hlim2 : Tendsto (fun r : ℝ ↦ 2 * ∫ η : ℝ,
      {η : ℝ | |ξ₀| / (4 * r * b) ≤ |η|}.indicator (fun η ↦ ‖ψhat η‖ ^ 2) η)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h_int_lim : Tendsto (fun r : ℝ ↦ ∫ η : ℝ,
        {η : ℝ | |ξ₀| / (4 * r * b) ≤ |η|}.indicator (fun η ↦ ‖ψhat η‖ ^ 2) η)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ _ : ℝ, (0 : ℝ))) :=
      tendsto_integral_filter_of_dominated_convergence (fun η ↦ ‖ψhat η‖ ^ 2)
      (.of_forall fun r ↦ hψ_m.norm.integrable_sq.aestronglyMeasurable.indicator
        (measurableSet_le measurable_const continuous_abs.measurable))
      (.of_forall fun r ↦ .of_forall fun η ↦ by
        by_cases hη : |ξ₀| / (4 * r * b) ≤ |η|
        · rw [Set.indicator_of_mem hη, Real.norm_of_nonneg (sq_nonneg _)]
        · rw [Set.indicator_of_notMem hη, norm_zero]; exact sq_nonneg _)
      hψ_m.norm.integrable_sq (.of_forall fun η ↦ by
        have hscale := Tendsto.const_mul_atTop (div_pos (abs_pos.mpr hξ₀_ne) (by positivity :
          0 < 4 * b)) tendsto_inv_nhdsGT_zero
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hscale.eventually_gt_atTop |η|, eventually_mem_nhdsWithin] with r hr_gt _
        have hnot : η ∉ {η : ℝ | |ξ₀| / (4 * r * b) ≤ |η|} := by
          simp only [Set.mem_ofPred_eq, not_le]
          simpa only [div_eq_mul_inv, mul_inv, mul_assoc, mul_left_comm, mul_comm] using hr_gt
        exact (Set.indicator_of_notMem hnot _).symm)
    simpa only [integral_zero, mul_zero] using h_int_lim.const_mul 2
  have hA_le_lim : A ≤ b⁻¹ * G ξ₀ := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds
      (by simpa only [add_zero] using hlim1.add hlim2) ?_
    filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (div_pos (mul_pos (abs_pos.mpr hξ₀_ne)
        (sub_pos.mpr ha)) (by linarith) : 0 < |ξ₀| * (a - 1) / (a + 1))),
      nhdsWithin_le_nhds (Iio_mem_nhds (div_pos (abs_pos.mpr hξ₀_ne) (by norm_num) :
        0 < |ξ₀| / 2))] with r hr0 hr1 hr2
    exact hbound_r hr0 hr1 hr2
  calc b * A ≤ b * (b⁻¹ * G ξ₀) := mul_le_mul_of_nonneg_left hA_le_lim hb.le
    _ = G ξ₀ := by rw [← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]

/-- **Calderón's admissibility inequality for wavelet frames**: if the affine wavelet system
`{(j, k) ↦ D_{a^j} T_{k b} ψ}` (`a > 1`, `b > 0`) forms a Hilbert frame of `L²(ℝ, ℂ)` with
frame bounds `A, B`, then for almost every frequency `γ ∈ ℝ`,
`b * A ≤ ∑' j : ℤ, ‖(Lp.fourierTransformₗᵢ ℝ ℂ ψ) (a ^ j * γ)‖ ^ 2 ≤ b * B`. -/
theorem calderon_inequality_of_isHilbertFrame_waveletSystemLp
    {ψ : Lp ℂ 2 (volume : Measure ℝ)} {a b A B : ℝ} (ha : 1 < a) (hb : 0 < b)
    (hf : InnerProductSpace.IsHilbertFrame ℂ (waveletSystemLp ψ a b (zero_lt_one.trans ha)) A B) :
    ∀ᵐ γ ∂(volume : Measure ℝ),
      Summable (fun j : ℤ ↦ ‖(Lp.fourierTransformₗᵢ ℝ ℂ ψ) (a ^ j * γ)‖ ^ 2) ∧
        b * A ≤ (∑' j : ℤ, ‖(Lp.fourierTransformₗᵢ ℝ ℂ ψ) (a ^ j * γ)‖ ^ 2) ∧
        (∑' j : ℤ, ‖(Lp.fourierTransformₗᵢ ℝ ℂ ψ) (a ^ j * γ)‖ ^ 2) ≤ b * B := by
  have hup := calderon_upper ha hb hf
  filter_upwards [hup, calderon_lower ha hb hf hup] with γ ⟨hsum, hle⟩ hge
  exact ⟨hsum, hge, hle⟩

/-- Transfer of Calderón's inequality to any measurable representative `ψhat` agreeing almost
everywhere with `Lp.fourierTransformₗᵢ ℝ ℂ ψ`. -/
theorem calderon_inequality_ae_eq
    {ψ : Lp ℂ 2 (volume : Measure ℝ)} {a b A B : ℝ} (ha : 1 < a) (hb : 0 < b)
    (hf : InnerProductSpace.IsHilbertFrame ℂ (waveletSystemLp ψ a b (zero_lt_one.trans ha)) A B)
    {ψhat : ℝ → ℂ} (hψ : (Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) =ᵐ[volume] ψhat) :
    ∀ᵐ γ ∂(volume : Measure ℝ),
      Summable (fun j : ℤ ↦ ‖ψhat (a ^ j * γ)‖ ^ 2) ∧
        b * A ≤ (∑' j : ℤ, ‖ψhat (a ^ j * γ)‖ ^ 2) ∧
        (∑' j : ℤ, ‖ψhat (a ^ j * γ)‖ ^ 2) ≤ b * B := by
  have ha_pos : 0 < a := zero_lt_one.trans ha
  have hall : ∀ᵐ γ ∂(volume : Measure ℝ),
      ∀ j : ℤ, (Lp.fourierTransformₗᵢ ℝ ℂ ψ) (a ^ j * γ) = ψhat (a ^ j * γ) :=
    ae_all_iff.mpr fun j ↦ (ae_iff_ae_comp_mul_left (zpow_ne_zero j ha_pos.ne')).mp hψ
  filter_upwards [calderon_inequality_of_isHilbertFrame_waveletSystemLp ha hb hf, hall] with
    γ ⟨hsum, hlo, hup⟩ heq
  simp_rw [← heq]; exact ⟨hsum, hlo, hup⟩

end CalderonTheorem

/-! ### 4. Band-limited Parseval wavelet frames and negative witnesses -/

section Witnesses

private def bandLimitedSet (a b : ℝ) : Set ℝ :=
  Set.Ico (-(2 * b)⁻¹) (-(2 * a * b)⁻¹) ∪ Set.Ioc ((2 * a * b)⁻¹) ((2 * b)⁻¹)

private def bandLimitedSpectrum (a b : ℝ) : ℝ → ℂ :=
  (bandLimitedSet a b).indicator (fun _ ↦ ((Real.sqrt b : ℝ) : ℂ))

private lemma bandLimitedSet_subset_Icc {a b : ℝ} (ha : 1 < a) (hb : 0 < b) :
    bandLimitedSet a b ⊆ Set.Icc (-(2 * b)⁻¹) ((2 * b)⁻¹) := by
  intro x hx; have h1 : (0 : ℝ) < (2 * a * b)⁻¹ := inv_pos.mpr (by positivity)
  rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
  · exact ⟨hx1, hx2.le.trans (by linarith)⟩
  · exact ⟨(by linarith [(inv_pos.mpr (by positivity) : (0 : ℝ) < (2 * b)⁻¹)] :
      -(2 * b)⁻¹ ≤ (2 * a * b)⁻¹).trans hx1.le, hx2⟩

private lemma bandLimitedSet_mul_mem_Icc {a b v : ℝ} (ha : 1 < a) (hb : 0 < b)
    (hv : b⁻¹ * v ∈ bandLimitedSet a b) : -1 / 2 ≤ v ∧ v ≤ 1 / 2 := by
  obtain ⟨hlo, hhi⟩ := bandLimitedSet_subset_Icc ha hb hv
  have h1 := mul_le_mul_of_nonneg_left hlo hb.le
  have h2 := mul_le_mul_of_nonneg_left hhi hb.le
  rw [← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul, show b * -(2 * b)⁻¹ = -1 / 2 by field_simp]
    at h1
  rw [← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul, show b * (2 * b)⁻¹ = 1 / 2 by field_simp]
    at h2
  exact ⟨h1, h2⟩

private lemma memLp_bandLimitedSpectrum {a b : ℝ} (ha : 1 < a) (hb : 0 < b) :
    MemLp (bandLimitedSpectrum a b) 2 volume :=
  memLp_indicator_const 2 (measurableSet_Ico.union measurableSet_Ioc).nullMeasurableSet _
    (Or.inr (ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono (bandLimitedSet_subset_Icc ha hb))))

private lemma bandLimited_wavelet_hasSum_level {a b : ℝ} (ha : 1 < a) (hb : 0 < b)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (j : ℤ) :
    let ψ : Lp ℂ 2 (volume : Measure ℝ) := (Lp.fourierTransformₗᵢ ℝ ℂ).symm
      ((memLp_bandLimitedSpectrum ha hb).toLp (bandLimitedSpectrum a b))
    HasSum (fun k : ℤ ↦ ‖⟪affineWaveletAtomLp ψ a b (zero_lt_one.trans ha) j k, f⟫_ℂ‖ ^ 2)
      (∫ γ in {γ : ℝ | a ^ (-j) * γ ∈ bandLimitedSet a b},
        ‖(Lp.fourierTransformₗᵢ ℝ ℂ f) γ‖ ^ 2) := by
  intro ψ; have ha_pos : 0 < a := zero_lt_one.trans ha
  let fhat : ℝ → ℂ := ⇑(Lp.fourierTransformₗᵢ ℝ ℂ f)
  have hψ_ae : (Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) =ᵐ[volume] bandLimitedSpectrum a b := by
    dsimp only [ψ]; rw [LinearIsometryEquiv.apply_symm_apply]
    exact (memLp_bandLimitedSpectrum ha hb).coeFn_toLp
  let h : ℝ → ℂ := fun u ↦ (((a ^ ((j : ℝ) / 2) / b : ℝ) : ℂ) *
    star (bandLimitedSpectrum a b (b⁻¹ * u)) * fhat (a ^ j * b⁻¹ * u))
  have hh2 : MemLp h 2 volume := by
    have h1 : MemLp (fun u : ℝ ↦ (((a ^ ((j : ℝ) / 2) / b : ℝ) : ℂ) *
        star (bandLimitedSpectrum a b (b⁻¹ * u)))) ∞ volume := by
      refine memLp_top_of_bound ((aestronglyMeasurable_comp_mul_left (memLp_bandLimitedSpectrum
        ha hb).aestronglyMeasurable (inv_ne_zero hb.ne')).star.const_mul _)
        ((a ^ ((j : ℝ) / 2) / b) * Real.sqrt b) (.of_forall fun u ↦ ?_)
      rw [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ a ^ ((j : ℝ) / 2) / b)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      by_cases hu : b⁻¹ * u ∈ bandLimitedSet a b
      · simp [bandLimitedSpectrum, hu, abs_of_nonneg (Real.sqrt_nonneg b)]
      · simp [bandLimitedSpectrum, hu, Real.sqrt_nonneg b]
    have h2 := memLp_comp_mul_left (Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ f))
      (mul_ne_zero (zpow_ne_zero j ha_pos.ne') (inv_ne_zero hb.ne'))
    rw [show h = (fun u : ℝ ↦ fhat (a ^ j * b⁻¹ * u)) * (fun u : ℝ ↦
        (((a ^ ((j : ℝ) / 2) / b : ℝ) : ℂ) * star (bandLimitedSpectrum a b (b⁻¹ * u)))) by
      ext u; simp [h, mul_comm]]
    exact h2.mul h1
  have hsum := parseval_wavelet_level (f := f) ha_pos hb hψ_ae (.of_forall fun _ ↦ rfl)
    (memLp_bandLimitedSpectrum ha hb) (Lp.memLp _) j (Finset.Icc (-1 : ℤ) 0) (fun v hv n hn ↦ by
      have hn_cases : n ≤ -2 ∨ 1 ≤ n := by rw [Finset.mem_Icc] at hn; omega
      have hnot : b⁻¹ * (v + (n : ℝ)) ∉ bandLimitedSet a b := fun hm ↦ by
        obtain ⟨hlo', hhi'⟩ := bandLimitedSet_mul_mem_Icc ha hb hm
        rcases hn_cases with h2 | h1
        · have : (n : ℝ) ≤ -2 := by exact_mod_cast h2
          linarith [hv.2]
        · have : (1 : ℝ) ≤ n := by exact_mod_cast h1
          linarith [hv.1]
      simp only [bandLimitedSpectrum, Set.indicator_of_notMem hnot,
        star_zero, mul_zero, zero_mul]) hh2
  have heq_int :
      (∫ v in Set.Ioc (-1 / 2 : ℝ) (1 / 2), ‖∑ n ∈ Finset.Icc (-1 : ℤ) 0, h (v + n)‖ ^ 2) =
        ∫ γ in {γ : ℝ | a ^ (-j) * γ ∈ bandLimitedSet a b}, ‖fhat γ‖ ^ 2 := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    have hIoo : (∫ v in Set.Ioo (-1 / 2 : ℝ) (1 / 2),
        ‖∑ n ∈ Finset.Icc (-1 : ℤ) 0, h (v + n)‖ ^ 2) =
        ∫ v in Set.Ioo (-1 / 2 : ℝ) (1 / 2), ‖h v‖ ^ 2 := by
      refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
      have hm1 : h (v + (-1 : ℤ)) = 0 := by
        have hnot : b⁻¹ * (v + ((-1 : ℤ) : ℝ)) ∉ bandLimitedSet a b := fun hm ↦ by
          linarith [(bandLimitedSet_mul_mem_Icc ha hb hm).1, hv.2]
        simp only [h, bandLimitedSpectrum, Set.indicator_of_notMem hnot,
          star_zero, mul_zero, zero_mul]
      rw [show (Finset.Icc (-1 : ℤ) 0) = {-1, 0} by decide, Finset.sum_pair (by decide), hm1,
        zero_add, Int.cast_zero, add_zero]
    rw [hIoo, setIntegral_congr_set (Ioo_ae_eq_Ioc.trans Ioc_ae_eq_Icc),
      setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦ ?_]
    · rw [integral_sq_eq_scale_mul_integral (mul_pos hb (zpow_pos ha_pos (-j)))]
      have hnorm : ∀ γ : ℝ, (b * a ^ (-j)) * ‖h ((b * a ^ (-j)) * γ)‖ ^ 2 =
          {γ : ℝ | a ^ (-j) * γ ∈ bandLimitedSet a b}.indicator (fun γ ↦ ‖fhat γ‖ ^ 2) γ :=
        fun γ ↦ by
        dsimp only [h]; rw [level_norm_sq_comp_neg_scale ha_pos hb j (bandLimitedSpectrum a b)]
        by_cases hγ : a ^ (-j) * γ ∈ bandLimitedSet a b
        · have hmem : γ ∈ {γ : ℝ | a ^ (-j) * γ ∈ bandLimitedSet a b} := hγ
          simp only [bandLimitedSpectrum, Set.indicator_of_mem hγ, Set.indicator_of_mem hmem,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg b),
            Real.sq_sqrt hb.le]; rw [inv_mul_cancel₀ hb.ne', one_mul]
        · have hnotmem : γ ∉ {γ : ℝ | a ^ (-j) * γ ∈ bandLimitedSet a b} := hγ
          simp only [bandLimitedSpectrum, Set.indicator_of_notMem hγ,
            Set.indicator_of_notMem hnotmem, norm_zero, zero_pow two_ne_zero, mul_zero, zero_mul]
      simp_rw [hnorm]; exact integral_indicator ((measurableSet_Ico.union
        measurableSet_Ioc).preimage (continuous_const.mul continuous_id).measurable)
    · have hnot : b⁻¹ * v ∉ bandLimitedSet a b :=
        fun hm ↦ hv (bandLimitedSet_mul_mem_Icc ha hb hm)
      simp only [h, bandLimitedSpectrum, Set.indicator_of_notMem hnot, star_zero, mul_zero,
        zero_mul, norm_zero, zero_pow two_ne_zero]
  exact heq_int ▸ hsum

/-- **Band-limited Parseval wavelet frame existence**: for every `a > 1` and `b > 0`, there exists
a band-limited `ψ ∈ L²(ℝ, ℂ)` whose Fourier transform is supported in
`[-(2b)⁻¹, -(2ab)⁻¹] ∪ [(2ab)⁻¹, (2b)⁻¹]` and whose affine system `waveletSystemLp ψ a b` is a
`(1, 1)`-Hilbert (Parseval) frame of `L²(ℝ, ℂ)`. -/
theorem exists_bandLimited_isWaveletFrame {a b : ℝ} (ha : 1 < a) (hb : 0 < b) :
    ∃ ψ : Lp ℂ 2 (volume : Measure ℝ),
      InnerProductSpace.IsHilbertFrame ℂ (waveletSystemLp ψ a b (zero_lt_one.trans ha)) 1 1 ∧
        IsWaveletFrameLp ψ a b (zero_lt_one.trans ha) ∧
        ∀ᵐ γ ∂(volume : Measure ℝ),
          γ ∉ Set.Icc (-(2 * b)⁻¹) (-(2 * a * b)⁻¹) ∪ Set.Icc ((2 * a * b)⁻¹) ((2 * b)⁻¹) →
            (Lp.fourierTransformₗᵢ ℝ ℂ ψ) γ = 0 := by
  have ha_pos : 0 < a := zero_lt_one.trans ha
  let ψ : Lp ℂ 2 (volume : Measure ℝ) := (Lp.fourierTransformₗᵢ ℝ ℂ).symm
    ((memLp_bandLimitedSpectrum ha hb).toLp (bandLimitedSpectrum a b))
  have hS_norm : ∀ x ∈ bandLimitedSet a b, (2 * a * b)⁻¹ < |x| ∧ |x| ≤ (2 * b)⁻¹ := fun x hx ↦ by
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_neg (h2.trans (neg_lt_zero.mpr (inv_pos.mpr (by positivity))))]
      exact ⟨by linarith, by linarith⟩
    · rw [abs_of_pos ((inv_pos.mpr (by positivity)).trans h1)]; exact ⟨h1, h2⟩
  let D : ℤ → Set ℝ := fun j ↦ {γ : ℝ | a ^ (-j) * γ ∈ bandLimitedSet a b}
  have hD_meas : ∀ j : ℤ, MeasurableSet (D j) := fun j ↦ (measurableSet_Ico.union
    measurableSet_Ioc).preimage (continuous_const.mul continuous_id).measurable
  have hD_disj : Pairwise (Function.onFun Disjoint D) := by
    have hlt : ∀ {j₁ j₂ : ℤ}, j₁ < j₂ → Disjoint (D j₁) (D j₂) := by
      intro j₁ j₂ h12; rw [Set.disjoint_left]; intro γ hγ1 hγ2
      have hhi := (hS_norm _ hγ1).2; have hlo := (hS_norm _ hγ2).1
      rw [abs_mul, abs_of_pos (zpow_pos ha_pos _)] at hhi hlo
      have hpow : a ^ (-j₂) ≤ a⁻¹ * a ^ (-j₁) := by
        rw [← zpow_neg_one, ← zpow_add₀ ha_pos.ne']; exact zpow_le_zpow_right₀ ha.le (by omega)
      have hle : a ^ (-j₂) * |γ| ≤ a⁻¹ * (2 * b)⁻¹ :=
        (mul_le_mul_of_nonneg_right hpow (abs_nonneg γ)).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr ha_pos.le))
      have heq : a⁻¹ * (2 * b)⁻¹ = (2 * a * b)⁻¹ := by rw [← mul_inv]; ring_nf
      linarith
    intro j₁ j₂ hne; rcases lt_or_gt_of_ne hne with h | h <;> [exact hlt h; exact (hlt h).symm]
  have hD_union : (⋃ j : ℤ, D j) = {γ : ℝ | γ ≠ 0} := by
    ext γ; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, D]; refine ⟨?_, fun hγ ↦ ?_⟩
    · rintro ⟨j, hj⟩ rfl; have := (hS_norm _ hj).1; simp only [mul_zero, abs_zero] at this
      exact not_lt_of_ge (inv_nonneg.mpr (by positivity)) this
    · let j : ℤ := ⌈Real.log (2 * b * |γ|) / Real.log a⌉
      have hlog : 0 < Real.log a := Real.log_pos ha
      have h2b : 0 < 2 * b * |γ| := mul_pos (by positivity) (abs_pos.mpr hγ)
      have hj_lo : Real.log (2 * b * |γ|) ≤ (j : ℝ) * Real.log a := by
        linarith [(div_le_iff₀ hlog).mp (Int.le_ceil (Real.log (2 * b * |γ|) / Real.log a))]
      have hj_hi : (j : ℝ) * Real.log a < Real.log (a * (2 * b * |γ|)) := by
        have h1 := mul_lt_mul_of_pos_right
          (Int.ceil_lt_add_one (Real.log (2 * b * |γ|) / Real.log a)) hlog
        rw [add_mul, div_mul_cancel₀ _ hlog.ne', one_mul] at h1
        rw [Real.log_mul ha_pos.ne' h2b.ne']; linarith
      have hpow_lo : 2 * b * |γ| ≤ a ^ j := by
        rw [← Real.rpow_intCast a j, Real.rpow_def_of_pos ha_pos, mul_comm (Real.log a)]
        exact (Real.exp_log h2b).symm.trans_le (Real.exp_le_exp.mpr hj_lo)
      have hpow_hi : a ^ j < a * (2 * b * |γ|) := by
        rw [← Real.rpow_intCast a j, Real.rpow_def_of_pos ha_pos, mul_comm (Real.log a)]
        exact (Real.exp_lt_exp.mpr hj_hi).trans_eq (Real.exp_log (mul_pos ha_pos h2b))
      have haj : 0 < a ^ j := zpow_pos ha_pos j
      have habs_hi : a ^ (-j) * |γ| ≤ (2 * b)⁻¹ := by
        rw [zpow_neg, inv_mul_eq_div, div_le_iff₀ haj]
        exact (by field_simp [hb.ne'] : |γ| = (2 * b)⁻¹ * (2 * b * |γ|)).trans_le
          (mul_le_mul_of_nonneg_left hpow_lo (by positivity))
      have habs_lo : (2 * a * b)⁻¹ < a ^ (-j) * |γ| := by
        rw [zpow_neg, inv_mul_eq_div, lt_div_iff₀ haj]
        exact (mul_lt_mul_of_pos_left hpow_hi (by positivity)).trans_eq
          (by field_simp [ha_pos.ne', hb.ne'])
      refine ⟨j, ?_⟩; rcases lt_or_gt_of_ne hγ with hneg | hpos
      · left; rw [abs_of_neg hneg] at habs_lo habs_hi; exact ⟨by linarith, by linarith⟩
      · right; rw [abs_of_pos hpos] at habs_lo habs_hi; exact ⟨habs_lo, habs_hi⟩
  have hframe : InnerProductSpace.IsHilbertFrame ℂ (waveletSystemLp ψ a b ha_pos) 1 1 := by
    rw [InnerProductSpace.isHilbertFrame_iff]; refine ⟨zero_lt_one, le_rfl, fun f ↦ ?_⟩
    have hlev : ∀ j : ℤ, HasSum (fun k : ℤ ↦ ‖⟪affineWaveletAtomLp ψ a b ha_pos j k, f⟫_ℂ‖ ^ 2)
        (∫ γ in D j, ‖(Lp.fourierTransformₗᵢ ℝ ℂ f) γ‖ ^ 2) :=
      fun j ↦ bandLimited_wavelet_hasSum_level ha hb f j
    have houter : HasSum (fun j : ℤ ↦ ∫ γ in D j, ‖(Lp.fourierTransformₗᵢ ℝ ℂ f) γ‖ ^ 2)
        (‖f‖ ^ 2) := by
      have h1 := hasSum_integral_iUnion hD_meas hD_disj
        (Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ f)).norm.integrable_sq.integrableOn
      rwa [hD_union, setIntegral_congr_set (ae_eq_univ.mpr (by simp)), setIntegral_univ,
        ← lp_norm_sq_eq_integral_norm_sq, LinearIsometryEquiv.norm_map] at h1
    have hprod : Summable (fun jk : ℤ × ℤ ↦ ‖⟪waveletSystemLp ψ a b ha_pos jk, f⟫_ℂ‖ ^ 2) := by
      simp_rw [waveletSystemLp_apply]
      exact (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mpr ⟨fun j ↦ (hlev j).summable,
        by simpa only [fun j ↦ (hlev j).tsum_eq] using houter.summable⟩
    have htsum : ∑' jk : ℤ × ℤ, ‖⟪waveletSystemLp ψ a b ha_pos jk, f⟫_ℂ‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [hprod.tsum_prod]; simp_rw [waveletSystemLp_apply]
      simpa only [fun j ↦ (hlev j).tsum_eq] using houter.tsum_eq
    exact ⟨hprod, by rw [htsum, one_mul], by rw [htsum, one_mul]⟩
  refine ⟨ψ, hframe, ⟨1, 1, hframe⟩, ?_⟩
  have hψ_ae : (Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) =ᵐ[volume] bandLimitedSpectrum a b := by
    dsimp only [ψ]; rw [LinearIsometryEquiv.apply_symm_apply]
    exact (memLp_bandLimitedSpectrum ha hb).coeFn_toLp
  filter_upwards [hψ_ae] with γ hγ hnot
  rw [hγ]; refine Set.indicator_of_notMem (fun hm ↦ hnot ?_) _
  rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inl ⟨h1, h2.le⟩; exact Or.inr ⟨h1.le, h2⟩]

/-- The zero function in `L²(ℝ, ℂ)` does not generate a wavelet frame for any `a > 0`, `b : ℝ`. -/
theorem not_isWaveletFrameLp_zero (a b : ℝ) (ha : 0 < a) :
    ¬ IsWaveletFrameLp (0 : Lp ℂ 2 (volume : Measure ℝ)) a b ha := by
  intro ⟨A, B, hf⟩; obtain ⟨hA, -, hbounds⟩ := InnerProductSpace.isHilbertFrame_iff.mp hf
  have hlow := (hbounds (bumpWaveletTestLp 0 1)).2.1
  rw [norm_sq_bumpWaveletTestLp zero_lt_one, mul_one] at hlow
  have hzero : ∀ jk : ℤ × ℤ, waveletSystemLp (0 : Lp ℂ 2 (volume : Measure ℝ)) a b ha jk = 0 :=
    fun jk ↦ by rw [waveletSystemLp_apply, affineWaveletAtomLp_def, map_zero, map_zero]
  simp only [hzero, inner_zero_left, norm_zero, zero_pow two_ne_zero, tsum_zero] at hlow; linarith

end Witnesses

end MeasureTheory
