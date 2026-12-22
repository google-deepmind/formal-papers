/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.W1p.Extension

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Sobolev.Embedding
import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.W1p.DifferenceQuotient
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Fractional Gagliardo--Sobolev Spaces `W^{s,p}(Ω)` and `W^{1,p}` Embeddings

This module develops the canonical fractional Sobolev infrastructure `W^{s,p}(Ω)` and
`W_0^{s,p}(Ω)` on finite-dimensional real inner product spaces `E` equipped with Lebesgue
volume `volume` (`n = Module.finrank ℝ E`), together with whole-space, zero-boundary, and
Lipschitz-domain embeddings from `TauCeti.W1p` and `TauCeti.W1p0`, and the unified finite-measure
Gagliardo--Nirenberg--Sobolev inequality.

## Main declarations

* `TauCeti.gagliardoEnergy`, `TauCeti.gagliardoSeminorm`, `TauCeti.wspNorm`,
  `TauCeti.MemWsp`, `TauCeti.MemWspZero`: Gagliardo energy, seminorm, fractional Sobolev norm, and
  membership predicates for `W^{s,p}(Ω)` and `W_0^{s,p}(Ω)`, with contraction, truncation,
  scaling, monotonicity, and algebraic closure properties.
* `TauCeti.exists_gagliardoEnergy_univ_le_w1p`, `TauCeti.W1p.memWsp_top`,
  `TauCeti.W1p.exists_wspNorm_univ_le`: whole-space embedding `W^{1,p}(E) ↪ W^{s,p}(E)` for
  `1 ≤ p < ∞` and `0 < s < 1`.
* `TauCeti.W1p0.exists_gagliardoEnergy_indicator_le`,
  `TauCeti.W1p0.memWspZero_indicator`,
  `TauCeti.W1p0.exists_gagliardoEnergy_extendByZeroL_le`,
  `TauCeti.W1p0.exists_toReal_gagliardoEnergy_indicator_le`: zero-boundary embedding
  `W_0^{1,p}(Ω) ↪ W_0^{s,p}(Ω)` on finite-measure (in particular bounded) open sets.
* `TauCeti.W1p.exists_wspNorm_le_of_isLipschitzDomainWith`: bounded Lipschitz-domain embedding
  `W^{1,p}(Ω) ↪ W^{s,p}(Ω)` via `TauCeti.W1p.exists_extensionL_of_isLipschitzDomainWith`.
* `TauCeti.sobolevGainKappa`, `TauCeti.W1p0.exists_eLpNorm_sobolevGainKappa_le`,
  `TauCeti.W1p0.exists_setIntegral_sobolevGainKappa_le`: unified finite-measure
  Gagliardo--Nirenberg--Sobolev inequality in both subcritical (`p < n`) and
  supercritical/borderline (`p ≥ n`) regimes.
* `TauCeti.exists_ne_zero_memWspZero`, `TauCeti.memWsp_const_of_measure_lt_top`,
  `TauCeti.not_memWsp_const_univ`, `TauCeti.memWsp_and_not_memWspZero_const_of_isBounded`:
  positive and negative non-vacuity and sharpness witnesses.

## References

* Prashanta Garain, Juha Kinnunen, *On the regularity theory for mixed local and nonlocal
  quasilinear elliptic equations*, arXiv:2102.13365 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### Private `L^p` / `lintegral` conversion helpers -/

section Helpers

private theorem lintegral_enorm_rpow_eq_enorm_rpow {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    (f : Lp F p μ) :
    ∫⁻ x : α, ‖f x‖ₑ ^ p.toReal ∂μ = ‖f‖ₑ ^ p.toReal := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (Lp.aestronglyMeasurable f),
    ← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one]

private theorem lintegral_enorm_rpow_ne_top_of_memLp {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    {f : α → F} (hf : MemLp f p μ) :
    ∫⁻ x : α, ‖f x‖ₑ ^ p.toReal ∂μ ≠ ⊤ := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hv := hf.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf.aestronglyMeasurable] at hv
  intro htop
  rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hpr)] at hv
  exact lt_irrefl ⊤ hv

private theorem lintegral_enorm_rpow_eq_ofReal_integral {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    {f : α → F} (hf : MemLp f p μ) :
    ∫⁻ x : α, ‖f x‖ₑ ^ p.toReal ∂μ =
      ENNReal.ofReal (∫ x : α, ‖f x‖ ^ p.toReal ∂μ) := by
  have hpr : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  rw [ofReal_integral_eq_lintegral_ofReal (hf.integrable_norm_rpow hp0 hp_top)
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  exact lintegral_congr fun x ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpr]

end Helpers

/-! ### Gagliardo fractional energy, seminorm, norm, and membership -/

section GagliardoSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The `p`-th power of the fractional Gagliardo seminorm
`∫_Ω ∫_Ω |u x - u y| ^ p / ‖x - y‖ ^ (finrank ℝ E + p * s) dx dy` in `ℝ≥0∞`. -/
def gagliardoEnergy (p s : ℝ) (Ω : Set E) (u : E → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ω, ∫⁻ y in Ω,
    ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂volume ∂volume

/-- Unfolding lemma for `TauCeti.gagliardoEnergy`. -/
theorem gagliardoEnergy_def (p s : ℝ) (Ω : Set E) (u : E → ℝ) :
    gagliardoEnergy p s Ω u =
      ∫⁻ x in Ω, ∫⁻ y in Ω,
        ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂volume ∂volume := by
  rfl

/-- Almost-everywhere equal functions on `Ω` have equal Gagliardo energy. -/
theorem gagliardoEnergy_congr_ae {p s : ℝ} {Ω : Set E} {u v : E → ℝ}
    (h : u =ᵐ[volume.restrict Ω] v) :
    gagliardoEnergy p s Ω u = gagliardoEnergy p s Ω v := by
  refine lintegral_congr_ae ?_
  filter_upwards [h] with x hx
  refine lintegral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hx, hy]

/-- Constant functions have zero Gagliardo energy when `0 < p`. -/
@[simp]
theorem gagliardoEnergy_const {p : ℝ} (hp : 0 < p) (s : ℝ) (Ω : Set E) (c : ℝ) :
    gagliardoEnergy p s Ω (fun _ ↦ c) = 0 := by
  simp [gagliardoEnergy_def, ENNReal.zero_rpow_of_pos hp]

/-- The zero function has zero Gagliardo energy when `0 < p`. -/
@[simp]
theorem gagliardoEnergy_zero {p : ℝ} (hp : 0 < p) (s : ℝ) (Ω : Set E) :
    gagliardoEnergy p s Ω 0 = 0 :=
  gagliardoEnergy_const hp s Ω 0

/-- Negating a function preserves `gagliardoEnergy`. -/
@[simp]
theorem gagliardoEnergy_neg (p s : ℝ) (Ω : Set E) (u : E → ℝ) :
    gagliardoEnergy p s Ω (-u) = gagliardoEnergy p s Ω u := by
  refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
  simp only [Pi.neg_apply, neg_sub_neg, eNorm_sub_rev]

/-- Scalar multiplication scales `gagliardoEnergy` by `‖c‖ₑ ^ p` when `0 ≤ p`. -/
theorem gagliardoEnergy_smul {p : ℝ} (hp : 0 ≤ p) (s : ℝ) (Ω : Set E) (c : ℝ) (u : E → ℝ) :
    gagliardoEnergy p s Ω (c • u) = ‖c‖ₑ ^ p * gagliardoEnergy p s Ω u := by
  have hc : ‖c‖ₑ ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp eNorm_lt_top.ne
  rw [gagliardoEnergy_def, gagliardoEnergy_def, ← lintegral_const_mul' _ _ hc]
  refine lintegral_congr fun x ↦ ?_
  rw [← lintegral_const_mul' _ _ hc]
  refine lintegral_congr fun y ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, eNorm_mul,
    ENNReal.mul_rpow_of_nonneg _ _ hp, mul_div_assoc]

/-- Monotonicity of `gagliardoEnergy` with respect to the domain `Ω`. -/
theorem gagliardoEnergy_mono {p s : ℝ} {Ω₁ Ω₂ : Set E} (hΩ : Ω₁ ⊆ Ω₂) (u : E → ℝ) :
    gagliardoEnergy p s Ω₁ u ≤ gagliardoEnergy p s Ω₂ u :=
  (lintegral_mono_set hΩ).trans (lintegral_mono fun _ ↦ lintegral_mono_set hΩ)

/-- Postcomposition by an `L`-Lipschitz map scales `gagliardoEnergy` by at most `L ^ p`. -/
theorem gagliardoEnergy_comp_le_of_lipschitz {p : ℝ} (hp : 0 ≤ p) (s : ℝ) (Ω : Set E)
    {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|) (u : E → ℝ) :
    gagliardoEnergy p s Ω (fun x ↦ f (u x)) ≤ ENNReal.ofReal L ^ p * gagliardoEnergy p s Ω u := by
  have hLc : ENNReal.ofReal L ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp ENNReal.ofReal_ne_top
  rw [gagliardoEnergy_def, gagliardoEnergy_def, ← lintegral_const_mul' _ _ hLc]
  refine lintegral_mono fun x ↦ ?_
  rw [← lintegral_const_mul' _ _ hLc]
  refine lintegral_mono fun y ↦ ?_
  rw [← mul_div_assoc]
  refine ENNReal.div_le_div_right ?_ _
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hp]
  refine ENNReal.rpow_le_rpow ?_ hp
  simp only [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hL]
  exact ENNReal.ofReal_le_ofReal (hf (u x) (u y))

/-- Taking pointwise absolute values does not increase `gagliardoEnergy` when `0 ≤ p`. -/
theorem gagliardoEnergy_abs_le {p : ℝ} (hp : 0 ≤ p) (s : ℝ) (Ω : Set E) (u : E → ℝ) :
    gagliardoEnergy p s Ω (fun x ↦ |u x|) ≤ gagliardoEnergy p s Ω u := by
  simpa using gagliardoEnergy_comp_le_of_lipschitz hp s Ω zero_le_one
    (fun a b ↦ by simpa using abs_abs_sub_abs_le a b) u

/-- Truncating `u` above `k` via `(u - k)_+` does not increase `gagliardoEnergy` when `0 ≤ p`. -/
theorem gagliardoEnergy_posPartAbove_le {p : ℝ} (hp : 0 ≤ p) (s : ℝ) (Ω : Set E) (k : ℝ)
    (u : E → ℝ) :
    gagliardoEnergy p s Ω (fun x ↦ max (u x - k) 0) ≤ gagliardoEnergy p s Ω u := by
  have h := gagliardoEnergy_comp_le_of_lipschitz hp s Ω zero_le_one (f := fun t : ℝ ↦ max (t - k) 0)
    (fun a b ↦ by
      rw [one_mul]
      rcases le_total (a - k) 0 with ha | ha <;> rcases le_total (b - k) 0 with hb | hb
      · simp [max_eq_right ha, max_eq_right hb]
      · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb]
        exact le_trans (by linarith) (neg_le_abs _)
      · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha]
        exact le_trans (by linarith) (le_abs_self _)
      · rw [max_eq_left ha, max_eq_left hb, sub_sub_sub_cancel_right]) u
  simpa using h

/-- Taking the positive part `u_+ = max u 0` does not increase `gagliardoEnergy` when `0 ≤ p`. -/
theorem gagliardoEnergy_posPart_le {p : ℝ} (hp : 0 ≤ p) (s : ℝ) (Ω : Set E) (u : E → ℝ) :
    gagliardoEnergy p s Ω (fun x ↦ max (u x) 0) ≤ gagliardoEnergy p s Ω u := by
  simpa using gagliardoEnergy_posPartAbove_le hp s Ω 0 u

/-- Taking the negative part `u_- = max (-u) 0` does not increase `gagliardoEnergy` when `0 ≤ p`. -/
theorem gagliardoEnergy_negPart_le {p : ℝ} (hp : 0 ≤ p) (s : ℝ) (Ω : Set E) (u : E → ℝ) :
    gagliardoEnergy p s Ω (fun x ↦ max (-u x) 0) ≤ gagliardoEnergy p s Ω u := by
  simpa [Pi.neg_apply, gagliardoEnergy_neg] using gagliardoEnergy_posPart_le hp s Ω (-u)

private theorem enorm_add_rpow_le {p : ℝ} (hp : 0 ≤ p) (a b : ℝ) :
    ‖a + b‖ₑ ^ p ≤ (2 : ℝ≥0∞) ^ p * (‖a‖ₑ ^ p + ‖b‖ₑ ^ p) := by
  have htri : ‖a + b‖ₑ ≤ 2 * max ‖a‖ₑ ‖b‖ₑ :=
    (eNorm_add_le a b).trans ((add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq
      (two_mul _).symm)
  calc ‖a + b‖ₑ ^ p
      ≤ (2 * max ‖a‖ₑ ‖b‖ₑ) ^ p := ENNReal.rpow_le_rpow htri hp
    _ = (2 : ℝ≥0∞) ^ p * (max ‖a‖ₑ ‖b‖ₑ) ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp
    _ ≤ (2 : ℝ≥0∞) ^ p * (‖a‖ₑ ^ p + ‖b‖ₑ ^ p) := by
        refine mul_le_mul_right ?_ _
        rcases le_total ‖a‖ₑ ‖b‖ₑ with h | h
        · rw [max_eq_right h]; exact le_add_self
        · rw [max_eq_left h]; exact le_self_add

/-- Triangle-type energy bound for sums when `1 ≤ p` and `u` is a.e. measurable on `Ω`:
`gagliardoEnergy p s Ω (u + v) ≤ 2 ^ p * (gagliardoEnergy p s Ω u + gagliardoEnergy p s Ω v)`. -/
theorem gagliardoEnergy_add_le {p : ℝ} (hp : 1 ≤ p) (s : ℝ) (Ω : Set E) {u v : E → ℝ}
    (hu : AEMeasurable u (volume.restrict Ω)) :
    gagliardoEnergy p s Ω (u + v) ≤
      (2 : ℝ≥0∞) ^ p * (gagliardoEnergy p s Ω u + gagliardoEnergy p s Ω v) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hc : (2 : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0 (by norm_num)
  have hu_eq : u =ᵐ[volume.restrict Ω] hu.mk u := hu.ae_eq_mk
  rw [gagliardoEnergy_congr_ae (hu_eq.add EventuallyEq.rfl), gagliardoEnergy_congr_ae hu_eq]
  generalize hu' : hu.mk u = u'
  have hu'_m : Measurable u' := hu' ▸ hu.measurable_mk
  have hF_m : Measurable (fun z : E × E ↦
      ‖u' z.1 - u' z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s)) :=
    ((((hu'_m.comp measurable_fst).sub (hu'_m.comp measurable_snd)).eNorm).pow_const p).div
      (((measurable_fst.sub measurable_snd).eNorm).pow_const _)
  have hF_x : ∀ x : E, Measurable (fun y : E ↦
      ‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s)) :=
    fun x ↦ hF_m.comp measurable_prodMk_left
  have hF_int : Measurable (fun x : E ↦ ∫⁻ y in Ω,
      ‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂volume) :=
    hF_m.lintegral_prod_right' (ν := volume.restrict Ω)
  have hpt : ∀ x y : E,
      ‖(u' + v) x - (u' + v) y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) ≤
        (2 : ℝ≥0∞) ^ p *
          (‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) +
           ‖v x - v y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s)) := fun x y ↦ by
    have hpow : ‖(u' + v) x - (u' + v) y‖ₑ ^ p ≤
        (2 : ℝ≥0∞) ^ p * (‖u' x - u' y‖ₑ ^ p + ‖v x - v y‖ₑ ^ p) := by
      have hsub : (u' + v) x - (u' + v) y = (u' x - u' y) + (v x - v y) := by
        simp only [Pi.add_apply]; ring
      rw [hsub]; exact enorm_add_rpow_le hp0 _ _
    exact (ENNReal.div_le_div_right hpow _).trans_eq (by rw [mul_div_assoc, ENNReal.add_div])
  rw [gagliardoEnergy_def, gagliardoEnergy_def, gagliardoEnergy_def]
  calc ∫⁻ x in Ω, ∫⁻ y in Ω,
        ‖(u' + v) x - (u' + v) y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s)
          ∂volume ∂volume
      ≤ ∫⁻ x in Ω, ∫⁻ y in Ω, (2 : ℝ≥0∞) ^ p *
          (‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) +
           ‖v x - v y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s))
          ∂volume ∂volume := lintegral_mono fun x ↦ lintegral_mono fun y ↦ hpt x y
    _ = ∫⁻ x in Ω, (2 : ℝ≥0∞) ^ p *
          ((∫⁻ y in Ω, ‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂volume) +
           ∫⁻ y in Ω, ‖v x - v y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂volume)
          ∂volume := by
        refine lintegral_congr fun x ↦ ?_
        rw [lintegral_const_mul' _ _ hc, lintegral_add_left (hF_x x)]
    _ = (2 : ℝ≥0∞) ^ p *
          ((∫⁻ x in Ω, ∫⁻ y in Ω,
              ‖u' x - u' y‖ₑ ^ p /
                ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂volume ∂volume) +
           ∫⁻ x in Ω, ∫⁻ y in Ω,
              ‖v x - v y‖ₑ ^ p /
                ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂volume ∂volume) := by
        rw [lintegral_const_mul' _ _ hc, lintegral_add_left hF_int]

/-- The real-valued fractional Gagliardo seminorm
`[u]_{W^{s,p}(Ω)} = (gagliardoEnergy p s Ω u)^{1/p}`. -/
def gagliardoSeminorm (p s : ℝ) (Ω : Set E) (u : E → ℝ) : ℝ :=
  (gagliardoEnergy p s Ω u).toReal ^ (1 / p)

/-- Unfolding lemma for `TauCeti.gagliardoSeminorm`. -/
theorem gagliardoSeminorm_def (p s : ℝ) (Ω : Set E) (u : E → ℝ) :
    gagliardoSeminorm p s Ω u = (gagliardoEnergy p s Ω u).toReal ^ (1 / p) := by
  rfl

/-- Nonnegativity of `TauCeti.gagliardoSeminorm`. -/
theorem gagliardoSeminorm_nonneg (p s : ℝ) (Ω : Set E) (u : E → ℝ) :
    0 ≤ gagliardoSeminorm p s Ω u :=
  Real.rpow_nonneg ENNReal.toReal_nonneg _

/-- Almost-everywhere equal functions on `Ω` have equal Gagliardo seminorm. -/
theorem gagliardoSeminorm_congr_ae {p s : ℝ} {Ω : Set E} {u v : E → ℝ}
    (h : u =ᵐ[volume.restrict Ω] v) :
    gagliardoSeminorm p s Ω u = gagliardoSeminorm p s Ω v := by
  simp only [gagliardoSeminorm_def, gagliardoEnergy_congr_ae h]

/-- Constant functions have zero Gagliardo seminorm when `0 < p`. -/
@[simp]
theorem gagliardoSeminorm_const {p : ℝ} (hp : 0 < p) (s : ℝ) (Ω : Set E) (c : ℝ) :
    gagliardoSeminorm p s Ω (fun _ ↦ c) = 0 := by
  rw [gagliardoSeminorm_def, gagliardoEnergy_const hp, ENNReal.toReal_zero,
    Real.zero_rpow (one_div_pos.mpr hp).ne']

/-- The zero function has zero Gagliardo seminorm when `0 < p`. -/
@[simp]
theorem gagliardoSeminorm_zero {p : ℝ} (hp : 0 < p) (s : ℝ) (Ω : Set E) :
    gagliardoSeminorm p s Ω 0 = 0 :=
  gagliardoSeminorm_const hp s Ω 0

/-- Negating a function preserves `TauCeti.gagliardoSeminorm`. -/
@[simp]
theorem gagliardoSeminorm_neg (p s : ℝ) (Ω : Set E) (u : E → ℝ) :
    gagliardoSeminorm p s Ω (-u) = gagliardoSeminorm p s Ω u := by
  simp only [gagliardoSeminorm_def, gagliardoEnergy_neg]

/-- Positive homogeneity of `TauCeti.gagliardoSeminorm` under scalar multiplication for `0 < p`. -/
theorem gagliardoSeminorm_smul {p : ℝ} (hp : 0 < p) (s : ℝ) (Ω : Set E) (c : ℝ) (u : E → ℝ) :
    gagliardoSeminorm p s Ω (c • u) = |c| * gagliardoSeminorm p s Ω u := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [zero_smul, hp]
  rw [gagliardoSeminorm_def, gagliardoEnergy_smul hp.le, ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow, toReal_eNorm, Real.norm_eq_abs,
    Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p) ENNReal.toReal_nonneg,
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one, gagliardoSeminorm_def]

/-- The real-valued fractional Sobolev `W^{s,p}(Ω)` norm
`(∫_Ω |u| ^ p + [u]_{W^{s,p}(Ω)} ^ p) ^ (1 / p)`. -/
def wspNorm (p s : ℝ) (Ω : Set E) (u : E → ℝ) : ℝ :=
  (∫⁻ x in Ω, ‖u x‖ₑ ^ p ∂volume + gagliardoEnergy p s Ω u).toReal ^ (1 / p)

/-- Unfolding lemma for `TauCeti.wspNorm`. -/
theorem wspNorm_def (p s : ℝ) (Ω : Set E) (u : E → ℝ) :
    wspNorm p s Ω u =
      (∫⁻ x in Ω, ‖u x‖ₑ ^ p ∂volume + gagliardoEnergy p s Ω u).toReal ^ (1 / p) := by
  rfl

/-- Nonnegativity of `TauCeti.wspNorm`. -/
theorem wspNorm_nonneg (p s : ℝ) (Ω : Set E) (u : E → ℝ) :
    0 ≤ wspNorm p s Ω u :=
  Real.rpow_nonneg ENNReal.toReal_nonneg _

/-- Almost-everywhere equal functions on `Ω` have equal `W^{s,p}(Ω)` norm. -/
theorem wspNorm_congr_ae {p s : ℝ} {Ω : Set E} {u v : E → ℝ}
    (h : u =ᵐ[volume.restrict Ω] v) :
    wspNorm p s Ω u = wspNorm p s Ω v := by
  rw [wspNorm_def, wspNorm_def, gagliardoEnergy_congr_ae h]
  have hlp : ∫⁻ x in Ω, ‖u x‖ₑ ^ p ∂volume = ∫⁻ x in Ω, ‖v x‖ₑ ^ p ∂volume :=
    lintegral_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hlp]

/-- The zero function has zero `W^{s,p}(Ω)` norm when `0 < p`. -/
@[simp]
theorem wspNorm_zero {p : ℝ} (hp : 0 < p) (s : ℝ) (Ω : Set E) :
    wspNorm p s Ω 0 = 0 := by
  rw [wspNorm_def, gagliardoEnergy_zero hp]
  simp [ENNReal.zero_rpow_of_pos hp, Real.zero_rpow (inv_pos.mpr hp).ne']

/-- Negating a function preserves `TauCeti.wspNorm`. -/
@[simp]
theorem wspNorm_neg (p s : ℝ) (Ω : Set E) (u : E → ℝ) :
    wspNorm p s Ω (-u) = wspNorm p s Ω u := by
  simp [wspNorm_def, gagliardoEnergy_neg]

/-- Positive homogeneity of `TauCeti.wspNorm` under scalar multiplication for `0 < p`. -/
theorem wspNorm_smul {p : ℝ} (hp : 0 < p) (s : ℝ) (Ω : Set E) (c : ℝ) (u : E → ℝ) :
    wspNorm p s Ω (c • u) = |c| * wspNorm p s Ω u := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [zero_smul, hp]
  have hlp : ∫⁻ x in Ω, ‖(c • u) x‖ₑ ^ p ∂volume =
      ‖c‖ₑ ^ p * ∫⁻ x in Ω, ‖u x‖ₑ ^ p ∂volume := by
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le eNorm_lt_top.ne)]
    refine lintegral_congr fun x ↦ ?_
    simp [Pi.smul_apply, smul_eq_mul, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [wspNorm_def, hlp, gagliardoEnergy_smul hp.le, ← mul_add, ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow, toReal_eNorm, Real.norm_eq_abs,
    Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p) ENNReal.toReal_nonneg,
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one, wspNorm_def]

/-- The Gagliardo seminorm is bounded by the `W^{s,p}(Ω)` norm when both energy terms are finite. -/
theorem gagliardoSeminorm_le_wspNorm {p : ℝ} (hp : 0 < p) (s : ℝ) (Ω : Set E) {u : E → ℝ}
    (hu_lp : ∫⁻ x in Ω, ‖u x‖ₑ ^ p ∂volume ≠ ⊤) (hu_g : gagliardoEnergy p s Ω u ≠ ⊤) :
    gagliardoSeminorm p s Ω u ≤ wspNorm p s Ω u := by
  rw [gagliardoSeminorm_def, wspNorm_def]
  refine Real.rpow_le_rpow ENNReal.toReal_nonneg ?_ (one_div_pos.mpr hp).le
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hu_lp, hu_g⟩) le_add_self

/-- Membership in the fractional Sobolev space `W^{s,p}(Ω)`: `u ∈ L^p(Ω)` and `u` has finite
Gagliardo energy on `Ω`. -/
def MemWsp (p s : ℝ) (Ω : Set E) (u : E → ℝ) : Prop :=
  MemLp u (ENNReal.ofReal p) (volume.restrict Ω) ∧ gagliardoEnergy p s Ω u ≠ ⊤

/-- Unfolding lemma for `TauCeti.MemWsp`. -/
theorem memWsp_def (p s : ℝ) (Ω : Set E) (u : E → ℝ) :
    MemWsp p s Ω u ↔
      MemLp u (ENNReal.ofReal p) (volume.restrict Ω) ∧ gagliardoEnergy p s Ω u ≠ ⊤ :=
  Iff.rfl

/-- Characterization of `TauCeti.MemWsp`. -/
@[simp, grind =]
theorem memWsp_iff (p s : ℝ) (Ω : Set E) (u : E → ℝ) :
    MemWsp p s Ω u ↔
      MemLp u (ENNReal.ofReal p) (volume.restrict Ω) ∧ gagliardoEnergy p s Ω u ≠ ⊤ :=
  Iff.rfl

/-- Extracting the `L^p(Ω)` membership from `TauCeti.MemWsp`. -/
theorem MemWsp.memLp {p s : ℝ} {Ω : Set E} {u : E → ℝ} (hu : MemWsp p s Ω u) :
    MemLp u (ENNReal.ofReal p) (volume.restrict Ω) :=
  hu.1

/-- Extracting finiteness of the Gagliardo energy from `TauCeti.MemWsp`. -/
theorem MemWsp.gagliardoEnergy_ne_top {p s : ℝ} {Ω : Set E} {u : E → ℝ} (hu : MemWsp p s Ω u) :
    gagliardoEnergy p s Ω u ≠ ⊤ :=
  hu.2

/-- The `L^p(Ω)` norm is bounded by `TauCeti.wspNorm` for `u ∈ W^{s,p}(Ω)` when `0 < p`. -/
theorem MemWsp.eLpNorm_toReal_le_wspNorm {p : ℝ} (hp : 0 < p) {s : ℝ} {Ω : Set E} {u : E → ℝ}
    (hu : MemWsp p s Ω u) :
    (eLpNorm u (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤ wspNorm p s Ω u := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hfin_lp : ∫⁻ x in Ω, ‖u x‖ₑ ^ p ∂volume ≠ ⊤ := by
    simpa [htoReal] using lintegral_enorm_rpow_ne_top_of_memLp hp0 ENNReal.ofReal_ne_top hu.1
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hu.1.aestronglyMeasurable,
    htoReal, wspNorm_def, ← ENNReal.toReal_rpow]
  exact Real.rpow_le_rpow ENNReal.toReal_nonneg
    (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_lp, hu.2⟩) le_self_add)
    (one_div_pos.mpr hp).le

/-- The zero function belongs to `W^{s,p}(Ω)` when `0 < p`. -/
theorem memWsp_zero {p : ℝ} (hp : 0 < p) (s : ℝ) (Ω : Set E) :
    MemWsp p s Ω 0 :=
  ⟨MemLp.zero, by simp [hp]⟩

/-- Constant functions belong to `W^{s,p}(Ω)` on finite-measure sets when `0 < p`. -/
theorem memWsp_const_of_measure_lt_top {p : ℝ} (hp : 0 < p) (s : ℝ) {Ω : Set E}
    (hΩ : (volume : Measure E) Ω < ⊤) (c : ℝ) :
    MemWsp p s Ω (fun _ ↦ c) := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩ.ne
  exact ⟨memLp_const c, by simp [hp]⟩

/-- `W^{s,p}(Ω)` is closed under negation. -/
theorem MemWsp.neg {p s : ℝ} {Ω : Set E} {u : E → ℝ} (hu : MemWsp p s Ω u) :
    MemWsp p s Ω (-u) :=
  ⟨hu.1.neg, by simpa only [gagliardoEnergy_neg] using hu.2⟩

/-- `W^{s,p}(Ω)` is closed under scalar multiplication when `0 ≤ p`. -/
theorem MemWsp.smul {p : ℝ} (hp : 0 ≤ p) {s : ℝ} {Ω : Set E} (c : ℝ) {u : E → ℝ}
    (hu : MemWsp p s Ω u) : MemWsp p s Ω (c • u) := by
  refine ⟨hu.1.const_smul c, ?_⟩
  rw [gagliardoEnergy_smul hp]
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp eNorm_lt_top.ne) hu.2

/-- `W^{s,p}(Ω)` is closed under addition when `1 ≤ p`. -/
theorem MemWsp.add {p : ℝ} (hp : 1 ≤ p) {s : ℝ} {Ω : Set E} {u v : E → ℝ}
    (hu : MemWsp p s Ω u) (hv : MemWsp p s Ω v) : MemWsp p s Ω (u + v) := by
  refine ⟨hu.1.add hv.1, ne_top_of_le_ne_top ?_
    (gagliardoEnergy_add_le hp s Ω hu.1.aestronglyMeasurable.aemeasurable)⟩
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (zero_le_one.trans hp) (by norm_num))
    (ENNReal.add_ne_top.mpr ⟨hu.2, hv.2⟩)

/-- `W^{s,p}(Ω)` is closed under subtraction when `1 ≤ p`. -/
theorem MemWsp.sub {p : ℝ} (hp : 1 ≤ p) {s : ℝ} {Ω : Set E} {u v : E → ℝ}
    (hu : MemWsp p s Ω u) (hv : MemWsp p s Ω v) : MemWsp p s Ω (u - v) := by
  simpa only [sub_eq_add_neg] using hu.add hp hv.neg

/-- `W^{s,p}` membership is antitone in the domain `Ω`. -/
theorem MemWsp.mono {p s : ℝ} {Ω₁ Ω₂ : Set E} (hΩ : Ω₁ ⊆ Ω₂) {u : E → ℝ}
    (hu : MemWsp p s Ω₂ u) : MemWsp p s Ω₁ u :=
  ⟨hu.1.mono_measure (Measure.restrict_mono hΩ le_rfl),
    ne_top_of_le_ne_top hu.2 (gagliardoEnergy_mono hΩ u)⟩

/-- `W^{s,p}(Ω)` membership is invariant under `volume.restrict Ω`-a.e. equality. -/
theorem MemWsp.congr_ae {p s : ℝ} {Ω : Set E} {u v : E → ℝ}
    (hu : MemWsp p s Ω u) (h : u =ᵐ[volume.restrict Ω] v) : MemWsp p s Ω v :=
  ⟨hu.1.ae_eq h, by rw [← gagliardoEnergy_congr_ae h]; exact hu.2⟩

/-- Membership in the zero-boundary fractional Sobolev space `W_0^{s,p}(Ω)`: `u ∈ W^{s,p}(E)` and
`u = 0` almost everywhere on `Ωᶜ`. -/
def MemWspZero (p s : ℝ) (Ω : Set E) (u : E → ℝ) : Prop :=
  MemWsp p s Set.univ u ∧ ∀ᵐ x ∂volume.restrict Ωᶜ, u x = 0

/-- Unfolding lemma for `TauCeti.MemWspZero`. -/
theorem memWspZero_def (p s : ℝ) (Ω : Set E) (u : E → ℝ) :
    MemWspZero p s Ω u ↔ MemWsp p s Set.univ u ∧ ∀ᵐ x ∂volume.restrict Ωᶜ, u x = 0 :=
  Iff.rfl

/-- Characterization of `TauCeti.MemWspZero`. -/
@[simp, grind =]
theorem memWspZero_iff (p s : ℝ) (Ω : Set E) (u : E → ℝ) :
    MemWspZero p s Ω u ↔ MemWsp p s Set.univ u ∧ ∀ᵐ x ∂volume.restrict Ωᶜ, u x = 0 :=
  Iff.rfl

/-- A function in `W_0^{s,p}(Ω)` belongs to `W^{s,p}(E)`. -/
theorem MemWspZero.memWsp_univ {p s : ℝ} {Ω : Set E} {u : E → ℝ} (hu : MemWspZero p s Ω u) :
    MemWsp p s Set.univ u :=
  hu.1

/-- A function in `W_0^{s,p}(Ω)` belongs to `W^{s,p}(Ω)`. -/
theorem MemWspZero.memWsp {p s : ℝ} {Ω : Set E} {u : E → ℝ} (hu : MemWspZero p s Ω u) :
    MemWsp p s Ω u :=
  hu.1.mono (Set.subset_univ Ω)

/-- A function in `W_0^{s,p}(Ω)` vanishes almost everywhere on `Ωᶜ`. -/
theorem MemWspZero.ae_eq_zero_compl {p s : ℝ} {Ω : Set E} {u : E → ℝ} (hu : MemWspZero p s Ω u) :
    ∀ᵐ x ∂volume.restrict Ωᶜ, u x = 0 :=
  hu.2

/-- The zero function belongs to `W_0^{s,p}(Ω)` when `0 < p`. -/
theorem memWspZero_zero {p : ℝ} (hp : 0 < p) (s : ℝ) (Ω : Set E) :
    MemWspZero p s Ω 0 :=
  ⟨memWsp_zero hp s Set.univ, Filter.Eventually.of_forall fun _ ↦ rfl⟩

/-- `W_0^{s,p}(Ω)` is closed under negation. -/
theorem MemWspZero.neg {p s : ℝ} {Ω : Set E} {u : E → ℝ} (hu : MemWspZero p s Ω u) :
    MemWspZero p s Ω (-u) :=
  ⟨hu.1.neg, hu.2.mono fun _ hx ↦ by simp [hx]⟩

/-- `W_0^{s,p}(Ω)` is closed under scalar multiplication when `0 ≤ p`. -/
theorem MemWspZero.smul {p : ℝ} (hp : 0 ≤ p) {s : ℝ} {Ω : Set E} (c : ℝ) {u : E → ℝ}
    (hu : MemWspZero p s Ω u) : MemWspZero p s Ω (c • u) :=
  ⟨hu.1.smul hp c, hu.2.mono fun _ hx ↦ by simp [hx]⟩

/-- `W_0^{s,p}(Ω)` is closed under addition when `1 ≤ p`. -/
theorem MemWspZero.add {p : ℝ} (hp : 1 ≤ p) {s : ℝ} {Ω : Set E} {u v : E → ℝ}
    (hu : MemWspZero p s Ω u) (hv : MemWspZero p s Ω v) : MemWspZero p s Ω (u + v) := by
  refine ⟨hu.1.add hp hv.1, ?_⟩
  filter_upwards [hu.2, hv.2] with x hxu hxv
  simp [hxu, hxv]

/-- `W_0^{s,p}(Ω)` is closed under subtraction when `1 ≤ p`. -/
theorem MemWspZero.sub {p : ℝ} (hp : 1 ≤ p) {s : ℝ} {Ω : Set E} {u v : E → ℝ}
    (hu : MemWspZero p s Ω u) (hv : MemWspZero p s Ω v) : MemWspZero p s Ω (u - v) := by
  simpa only [sub_eq_add_neg] using hu.add hp hv.neg

/-- `W_0^{s,p}` membership is monotone in the domain `Ω`. -/
theorem MemWspZero.mono {p s : ℝ} {Ω₁ Ω₂ : Set E} (hΩ : Ω₁ ⊆ Ω₂) {u : E → ℝ}
    (hu : MemWspZero p s Ω₁ u) : MemWspZero p s Ω₂ u :=
  ⟨hu.1, hu.2.filter_mono (ae_mono (Measure.restrict_mono (Set.compl_subset_compl.mpr hΩ) le_rfl))⟩

end GagliardoSpace

/-! ### Whole-space embedding `W^{1,p}(E) ↪ W^{s,p}(E)` -/

section WholeSpaceEmbedding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Finiteness of `∫_{‖h‖ > R} ‖h‖^{-(n + α)} dh` for `α > 0` and `R > 0`. -/
private theorem setLIntegral_compl_closedBall_enorm_rpow_lt_top [Nontrivial E] {α R : ℝ}
    (hα : 0 < α) (hR : 0 < R) :
    ∫⁻ h in (closedBall (0 : E) R)ᶜ,
      ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + α)) ∂volume < ⊤ := by
  have hint : IntegrableOn (fun h : E ↦ ‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + α)))
      (closedBall (0 : E) R)ᶜ (volume : Measure E) :=
    (integrableOn_norm_rpow_compl_closedBall_iff (E := E) (mu := volume) hR).mpr (by linarith)
  have hlt : ∫⁻ h in (closedBall (0 : E) R)ᶜ,
      ENNReal.ofReal (‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + α))) ∂volume < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun h ↦ Real.rpow_nonneg (norm_nonneg h) _)]
    exact ENNReal.ofReal_lt_top
  refine (lintegral_congr_ae ?_).trans_lt hlt
  filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with h hh
  have hh0 : 0 < ‖h‖ := hR.trans (by simpa [mem_closedBall_zero_iff] using hh)
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hh0]

/-- Finiteness of `∫_{‖h‖ ≤ R} ‖h‖^{p - (n + p s)} dh` for `0 < p`, `s < 1`, and `0 ≤ R`. -/
private theorem setLIntegral_closedBall_enorm_rpow_lt_top {p s R : ℝ} (hp : 0 < p) (hs : s < 1)
    (hR : 0 ≤ R) :
    ∫⁻ h in closedBall (0 : E) R,
      ‖h‖ₑ ^ (p - ((Module.finrank ℝ E : ℝ) + p * s)) ∂volume < ⊤ := by
  have hexp : -(Module.finrank ℝ E : ℝ) < p - ((Module.finrank ℝ E : ℝ) + p * s) := by nlinarith
  have h0 := setLIntegral_closedBall_enorm_sub_rpow (E := E) (mu := volume) hexp hR 0
  have heq : ∫⁻ h in closedBall (0 : E) R,
      ‖h‖ₑ ^ (p - ((Module.finrank ℝ E : ℝ) + p * s)) ∂volume =
      ∫⁻ h in closedBall (0 : E) R,
        ‖(0 : E) - h‖ₑ ^ (p - ((Module.finrank ℝ E : ℝ) + p * s)) ∂volume :=
    lintegral_congr fun h ↦ by simp [zero_sub]
  rw [heq, h0]
  exact ENNReal.ofReal_lt_top

/-- Whole-space translation `L^p` bound for `u : W1p volume ⊤ p` (`p < ∞`). -/
private theorem lintegral_enorm_value_add_sub_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (u : W1p (volume : Measure E) ⊤ p) (h : E) :
    ∫⁻ x : E, ‖W1p.value u (x + h) - W1p.value u x‖ₑ ^ p.toReal ∂volume ≤
      ‖h‖ₑ ^ p.toReal * ∫⁻ x : E, ‖W1p.gradient u x‖ₑ ^ p.toReal ∂volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have htrans := W1p.eLpNorm_value_comp_add_sub_le_of_top (mu := (volume : Measure E)) hp_top u h
    (K := Set.univ) (T := Set.univ) MeasurableSet.univ (fun _ _ _ _ ↦ trivial)
  simp only [Measure.restrict_univ] at htrans
  have hgrad_m : AEStronglyMeasurable (W1p.gradient u : E → E) volume := by
    simpa using Lp.aestronglyMeasurable (W1p.gradient u)
  have hinner : eLpNorm (fun x : E ↦ ⟪h, W1p.gradient u x⟫_ℝ) p (volume : Measure E) ≤
      ‖h‖ₑ * eLpNorm (W1p.gradient u : E → E) p (volume : Measure E) := by
    calc eLpNorm (fun x : E ↦ ⟪h, W1p.gradient u x⟫_ℝ) p volume
        ≤ eLpNorm (‖h‖ • (W1p.gradient u : E → E)) p volume :=
          eLpNorm_mono_ae (aestronglyMeasurable_const.inner hgrad_m)
            (Filter.Eventually.of_forall fun x ↦ by
              rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_norm]
              exact abs_real_inner_le_norm h _)
      _ = ‖h‖ₑ * eLpNorm (W1p.gradient u : E → E) p volume := by rw [eLpNorm_const_smul, eNorm_norm]
  have hval_m : AEStronglyMeasurable (W1p.value u : E → ℝ) volume := by
    simpa using Lp.aestronglyMeasurable (W1p.value u)
  have hdiff_m : AEStronglyMeasurable (fun x : E ↦ W1p.value u (x + h) - W1p.value u x) volume :=
    (hval_m.comp_measurePreserving (measurePreserving_add_right volume h)).sub hval_m
  have hpow := ENNReal.rpow_le_rpow (htrans.trans hinner) hpr.le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hdiff_m,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hgrad_m,
    ENNReal.mul_rpow_of_nonneg _ _ hpr.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hpr.ne', ENNReal.rpow_one, ENNReal.rpow_one] at hpow
  exact hpow

/-- Whole-space difference bound for `u : W1p volume ⊤ p`. -/
private theorem lintegral_enorm_value_add_sub_le_two {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (u : W1p (volume : Measure E) ⊤ p) (h : E) :
    ∫⁻ x : E, ‖W1p.value u (x + h) - W1p.value u x‖ₑ ^ p.toReal ∂volume ≤
      (2 : ℝ≥0∞) ^ p.toReal * (2 * ∫⁻ x : E, ‖W1p.value u x‖ₑ ^ p.toReal ∂volume) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hc : (2 : ℝ≥0∞) ^ p.toReal ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hpr.le (by norm_num)
  have hval_m : AEStronglyMeasurable (W1p.value u : E → ℝ) volume := by
    simpa using Lp.aestronglyMeasurable (W1p.value u)
  have hshift_m : AEMeasurable (fun x : E ↦ ‖W1p.value u (x + h)‖ₑ ^ p.toReal) volume :=
    (hval_m.comp_measurePreserving (measurePreserving_add_right volume h)).eNorm.pow_const _
  have hshift_eq : ∫⁻ x : E, ‖W1p.value u (x + h)‖ₑ ^ p.toReal ∂volume =
      ∫⁻ x : E, ‖W1p.value u x‖ₑ ^ p.toReal ∂volume :=
    lintegral_add_right_eq_self (fun x : E ↦ ‖W1p.value u x‖ₑ ^ p.toReal) h
  calc ∫⁻ x : E, ‖W1p.value u (x + h) - W1p.value u x‖ₑ ^ p.toReal ∂volume
      ≤ ∫⁻ x : E, (2 : ℝ≥0∞) ^ p.toReal *
          (‖W1p.value u (x + h)‖ₑ ^ p.toReal + ‖W1p.value u x‖ₑ ^ p.toReal) ∂volume :=
        lintegral_mono fun x ↦ by
          simpa [sub_eq_add_neg, eNorm_neg] using
            enorm_add_rpow_le hpr.le (W1p.value u (x + h)) (-(W1p.value u x))
    _ = (2 : ℝ≥0∞) ^ p.toReal *
          ((∫⁻ x : E, ‖W1p.value u (x + h)‖ₑ ^ p.toReal ∂volume) +
           ∫⁻ x : E, ‖W1p.value u x‖ₑ ^ p.toReal ∂volume) := by
        rw [lintegral_const_mul' _ _ hc, lintegral_add_left' hshift_m]
    _ = (2 : ℝ≥0∞) ^ p.toReal * (2 * ∫⁻ x : E, ‖W1p.value u x‖ₑ ^ p.toReal ∂volume) := by
        rw [hshift_eq, two_mul]

/-- Change-of-variables formula writing whole-space Gagliardo energy in increment coordinates. -/
private theorem gagliardoEnergy_univ_eq_lintegral_add {p s : ℝ} {u : E → ℝ}
    (hu : AEMeasurable u volume) :
    gagliardoEnergy p s Set.univ u =
      ∫⁻ h : E, (‖h‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s))⁻¹ *
        ∫⁻ x : E, ‖u (x + h) - u x‖ₑ ^ p ∂volume ∂volume := by
  have hu_eq : u =ᵐ[volume] hu.mk u := hu.ae_eq_mk
  have hcongr_lhs : gagliardoEnergy p s Set.univ u = gagliardoEnergy p s Set.univ (hu.mk u) :=
    gagliardoEnergy_congr_ae (by simpa using hu_eq)
  have hcongr_rhs :
      ∫⁻ h : E, (‖h‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s))⁻¹ *
        ∫⁻ x : E, ‖u (x + h) - u x‖ₑ ^ p ∂volume ∂volume =
      ∫⁻ h : E, (‖h‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s))⁻¹ *
        ∫⁻ x : E, ‖hu.mk u (x + h) - hu.mk u x‖ₑ ^ p ∂volume ∂volume := by
    refine lintegral_congr fun h ↦ congrArg _ (lintegral_congr_ae ?_)
    have hshift : (fun x : E ↦ u (x + h)) =ᵐ[volume] fun x : E ↦ hu.mk u (x + h) :=
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp hu_eq
    filter_upwards [hu_eq, hshift] with x hx1 hx2
    rw [hx1, hx2]
  rw [hcongr_lhs, hcongr_rhs]
  generalize hu' : hu.mk u = u'
  have hu'_m : Measurable u' := hu' ▸ hu.measurable_mk
  rw [gagliardoEnergy_def, Measure.restrict_univ]
  have hinner_eq : ∀ x : E,
      ∫⁻ y : E, ‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂volume =
      ∫⁻ h : E, ‖u' (x + h) - u' x‖ₑ ^ p / ‖h‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂volume := by
    intro x
    rw [← lintegral_add_left_eq_self (μ := (volume : Measure E))
      (fun y : E ↦ ‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s)) x]
    exact lintegral_congr fun h ↦ by simp only [sub_add_cancel_left, eNorm_neg, eNorm_sub_rev]
  simp_rw [hinner_eq]
  have hjoint : Measurable (fun z : E × E ↦
      ‖u' (z.1 + z.2) - u' z.1‖ₑ ^ p / ‖z.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s)) :=
    ((((hu'_m.comp (measurable_fst.add measurable_snd)).sub
      (hu'_m.comp measurable_fst)).eNorm).pow_const p).div ((measurable_snd.eNorm).pow_const _)
  rw [lintegral_lintegral_swap hjoint.aemeasurable]
  refine lintegral_congr fun h ↦ ?_
  have hm_x : Measurable (fun x : E ↦ ‖u' (x + h) - u' x‖ₑ ^ p) :=
    (((hu'_m.comp (measurable_id.add measurable_const)).sub hu'_m).eNorm).pow_const p
  rw [← lintegral_const_mul _ hm_x]
  exact lintegral_congr fun x ↦ by rw [div_eq_mul_inv, mul_comm]

/-- **Whole-space fractional Sobolev embedding `W^{1,p}(E) ↪ W^{s,p}(E)` (energy form).**
For any `1 ≤ p < ∞` and `0 < s < 1`, there exists `C > 0` (depending only on `E`, `p`, and `s`)
such that every `u ∈ W^{1,p}(E)` satisfies
`gagliardoEnergy p.toReal s Set.univ (W1p.value u) ≤
  ENNReal.ofReal C * (∫⁻ x, ‖W1p.value u x‖ₑ ^ p.toReal + ∫⁻ x, ‖W1p.gradient u x‖ₑ ^ p.toReal)`. -/
theorem exists_gagliardoEnergy_univ_le_w1p [Nontrivial E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p (volume : Measure E) ⊤ p,
      gagliardoEnergy p.toReal s Set.univ (W1p.value u) ≤
        ENNReal.ofReal C *
          (∫⁻ x : E, ‖W1p.value u x‖ₑ ^ p.toReal ∂volume +
           ∫⁻ x : E, ‖W1p.gradient u x‖ₑ ^ p.toReal ∂volume) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  set I₁ : ℝ≥0∞ := ∫⁻ h in closedBall (0 : E) 1,
    ‖h‖ₑ ^ (p.toReal - ((Module.finrank ℝ E : ℝ) + p.toReal * s)) ∂volume
  set I₂ : ℝ≥0∞ := ∫⁻ h in (closedBall (0 : E) 1)ᶜ,
    ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + p.toReal * s)) ∂volume
  have hI₁_lt : I₁ < ⊤ := setLIntegral_closedBall_enorm_rpow_lt_top hpr hs1 zero_le_one
  have hI₂_lt : I₂ < ⊤ :=
    setLIntegral_compl_closedBall_enorm_rpow_lt_top (mul_pos hpr hs0) zero_lt_one
  set C₀ : ℝ≥0∞ := max I₁ ((2 : ℝ≥0∞) ^ p.toReal * 2 * I₂)
  have hC₀_lt : C₀ < ⊤ := max_lt hI₁_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top
    (ENNReal.rpow_ne_top_of_nonneg hpr.le (by norm_num)).lt_top (by norm_num)) hI₂_lt)
  set C : ℝ := C₀.toReal + 1
  have hC₀_le : C₀ ≤ ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_toReal hC₀_lt.ne]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨C, by positivity, fun u ↦ ?_⟩
  have hval_m : AEMeasurable (W1p.value u : E → ℝ) volume := by
    simpa using (Lp.aestronglyMeasurable (W1p.value u)).aemeasurable
  rw [gagliardoEnergy_univ_eq_lintegral_add hval_m]
  have hsplit := (lintegral_add_compl (μ := (volume : Measure E))
    (fun h : E ↦ (‖h‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p.toReal * s))⁻¹ *
      ∫⁻ x : E, ‖W1p.value u (x + h) - W1p.value u x‖ₑ ^ p.toReal ∂volume)
    (isClosed_closedBall (x := (0 : E)) (ε := 1)).measurableSet).symm
  rw [hsplit]
  set G_int : ℝ≥0∞ := ∫⁻ x : E, ‖W1p.gradient u x‖ₑ ^ p.toReal ∂volume
  set U_int : ℝ≥0∞ := ∫⁻ x : E, ‖W1p.value u x‖ₑ ^ p.toReal ∂volume
  have hnear :
      ∫⁻ h in closedBall (0 : E) 1,
        (‖h‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p.toReal * s))⁻¹ *
          ∫⁻ x : E, ‖W1p.value u (x + h) - W1p.value u x‖ₑ ^ p.toReal ∂volume ∂volume ≤
      I₁ * G_int := by
    refine (lintegral_mono fun h ↦
      mul_le_mul_right (lintegral_enorm_value_add_sub_le hp_top u h) _).trans ?_
    have h2 :
        ∫⁻ h in closedBall (0 : E) 1,
          (‖h‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p.toReal * s))⁻¹ *
            (‖h‖ₑ ^ p.toReal * G_int) ∂volume =
        ∫⁻ h in closedBall (0 : E) 1,
          ‖h‖ₑ ^ (p.toReal - ((Module.finrank ℝ E : ℝ) + p.toReal * s)) * G_int ∂volume := by
      refine setLIntegral_congr_fun_ae isClosed_closedBall.measurableSet ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure E)) 0)]
        with h hh _
      rw [← mul_assoc, mul_comm ((‖h‖ₑ ^ _)⁻¹), ← ENNReal.rpow_neg,
        ← ENNReal.rpow_add _ _ (by simpa using hh) eNorm_lt_top.ne, sub_eq_add_neg]
    rw [h2, lintegral_mul_const _ (by fun_prop)]
  have hfar :
      ∫⁻ h in (closedBall (0 : E) 1)ᶜ,
        (‖h‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p.toReal * s))⁻¹ *
          ∫⁻ x : E, ‖W1p.value u (x + h) - W1p.value u x‖ₑ ^ p.toReal ∂volume ∂volume ≤
      ((2 : ℝ≥0∞) ^ p.toReal * 2 * I₂) * U_int := by
    refine (lintegral_mono fun h ↦
      mul_le_mul_right (lintegral_enorm_value_add_sub_le_two hp_top u h) _).trans_eq ?_
    have h2 :
        ∫⁻ h in (closedBall (0 : E) 1)ᶜ,
          (‖h‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p.toReal * s))⁻¹ *
            ((2 : ℝ≥0∞) ^ p.toReal * (2 * U_int)) ∂volume =
        ∫⁻ h in (closedBall (0 : E) 1)ᶜ,
          ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + p.toReal * s)) *
            ((2 : ℝ≥0∞) ^ p.toReal * (2 * U_int)) ∂volume :=
      lintegral_congr fun h ↦ by rw [← ENNReal.rpow_neg]
    rw [h2, lintegral_mul_const _ (by fun_prop)]; ring
  calc (∫⁻ h in closedBall (0 : E) 1,
          (‖h‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p.toReal * s))⁻¹ *
            ∫⁻ x : E, ‖W1p.value u (x + h) - W1p.value u x‖ₑ ^ p.toReal ∂volume ∂volume) +
        (∫⁻ h in (closedBall (0 : E) 1)ᶜ,
          (‖h‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p.toReal * s))⁻¹ *
            ∫⁻ x : E, ‖W1p.value u (x + h) - W1p.value u x‖ₑ ^ p.toReal ∂volume ∂volume)
      ≤ I₁ * G_int + ((2 : ℝ≥0∞) ^ p.toReal * 2 * I₂) * U_int := add_le_add hnear hfar
    _ ≤ C₀ * G_int + C₀ * U_int :=
        add_le_add (mul_le_mul_left (le_max_left _ _) _) (mul_le_mul_left (le_max_right _ _) _)
    _ = C₀ * (U_int + G_int) := by rw [add_comm, mul_add]
    _ ≤ ENNReal.ofReal C * (U_int + G_int) := mul_le_mul_left hC₀_le _

/-- Every whole-space Sobolev function `u ∈ W^{1,p}(E)` (`1 ≤ p < ∞`) belongs to `W^{s,p}(E)`
for every `0 < s < 1`. -/
theorem W1p.memWsp_top [Nontrivial E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (u : W1p (volume : Measure E) ⊤ p) :
    MemWsp p.toReal s Set.univ (W1p.value u) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  refine ⟨by rw [ENNReal.ofReal_toReal hp_top, Measure.restrict_univ]; exact W1p.memLp_value u, ?_⟩
  obtain ⟨C, _, hC⟩ := exists_gagliardoEnergy_univ_le_w1p (E := E) (p := p) hp_top hs0 hs1
  refine ne_top_of_le_ne_top ?_ (hC u)
  have hval_lt : ∫⁻ x : E, ‖W1p.value u x‖ₑ ^ p.toReal ∂volume ≠ ⊤ :=
    lintegral_enorm_rpow_ne_top_of_memLp hp0 hp_top (W1p.memLp_value u)
  have hgrad_lt : ∫⁻ x : E, ‖W1p.gradient u x‖ₑ ^ p.toReal ∂volume ≠ ⊤ := by
    have hg_mem : MemLp (W1p.gradient u : E → E) p volume := by
      simpa using Lp.memLp (W1p.gradient u)
    exact lintegral_enorm_rpow_ne_top_of_memLp hp0 hp_top hg_mem
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hval_lt, hgrad_lt⟩)

/-- **Whole-space fractional Sobolev embedding `W^{1,p}(E) ↪ W^{s,p}(E)` (norm form).**
For any `1 ≤ p < ∞` and `0 < s < 1`, there exists `C > 0` such that every `u ∈ W^{1,p}(E)`
satisfies `wspNorm p.toReal s Set.univ (W1p.value u) ≤ C * ‖u‖`. -/
theorem W1p.exists_wspNorm_univ_le [Nontrivial E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p (volume : Measure E) ⊤ p,
      wspNorm p.toReal s Set.univ (W1p.value u) ≤ C * ‖u‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_gagliardoEnergy_univ_le_w1p (E := E) (p := p) hp_top hs0 hs1
  refine ⟨((1 + 2 * C₀) ^ (1 / p.toReal)), by positivity, fun u ↦ ?_⟩
  have hval_eq : ∫⁻ x : E, ‖W1p.value u x‖ₑ ^ p.toReal ∂volume = ‖W1p.value u‖ₑ ^ p.toReal := by
    simpa [Opens.coe_top, Measure.restrict_univ] using
      lintegral_enorm_rpow_eq_enorm_rpow hp0 hp_top (W1p.value u)
  have hgrad_eq : ∫⁻ x : E, ‖W1p.gradient u x‖ₑ ^ p.toReal ∂volume =
      ‖W1p.gradient u‖ₑ ^ p.toReal := by
    simpa [Opens.coe_top, Measure.restrict_univ] using
      lintegral_enorm_rpow_eq_enorm_rpow hp0 hp_top (W1p.gradient u)
  have hv_le : ‖W1p.value u‖ₑ ≤ ‖u‖ₑ := by
    simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal (W1p.norm_value_le u)
  have hg_le : ‖W1p.gradient u‖ₑ ≤ ‖u‖ₑ := by
    simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal (W1p.norm_gradient_le u)
  have henergy :
      (∫⁻ x in (Set.univ : Set E), ‖W1p.value u x‖ₑ ^ p.toReal ∂volume) +
        gagliardoEnergy p.toReal s Set.univ (W1p.value u) ≤
      ENNReal.ofReal (1 + 2 * C₀) * ‖u‖ₑ ^ p.toReal := by
    rw [Measure.restrict_univ]
    calc (∫⁻ x : E, ‖W1p.value u x‖ₑ ^ p.toReal ∂volume) +
            gagliardoEnergy p.toReal s Set.univ (W1p.value u)
        ≤ ‖W1p.value u‖ₑ ^ p.toReal +
            ENNReal.ofReal C₀ * (‖W1p.value u‖ₑ ^ p.toReal + ‖W1p.gradient u‖ₑ ^ p.toReal) := by
          rw [← hval_eq, ← hgrad_eq]; exact add_le_add le_rfl (hC₀ u)
      _ ≤ ‖u‖ₑ ^ p.toReal + ENNReal.ofReal C₀ * (‖u‖ₑ ^ p.toReal + ‖u‖ₑ ^ p.toReal) := by gcongr
      _ = ENNReal.ofReal (1 + 2 * C₀) * ‖u‖ₑ ^ p.toReal := by
          rw [← two_mul, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
            ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
          ring
  have hfin : ENNReal.ofReal (1 + 2 * C₀) * ‖u‖ₑ ^ p.toReal ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg hpr.le eNorm_lt_top.ne)
  rw [wspNorm_def]
  calc ((∫⁻ x in (Set.univ : Set E), ‖W1p.value u x‖ₑ ^ p.toReal ∂volume) +
          gagliardoEnergy p.toReal s Set.univ (W1p.value u)).toReal ^ (1 / p.toReal)
      ≤ (ENNReal.ofReal (1 + 2 * C₀) * ‖u‖ₑ ^ p.toReal).toReal ^ (1 / p.toReal) :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono hfin henergy)
          (one_div_pos.mpr hpr).le
    _ = (1 + 2 * C₀) ^ (1 / p.toReal) * ‖u‖ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← ENNReal.toReal_rpow,
          toReal_eNorm, Real.mul_rpow (by positivity) (Real.rpow_nonneg (norm_nonneg u) _),
          ← Real.rpow_mul (norm_nonneg u), mul_one_div_cancel hpr.ne', Real.rpow_one]

end WholeSpaceEmbedding

/-! ### Zero-boundary embedding `W_0^{1,p}(Ω) ↪ W_0^{s,p}(Ω)` -/

section ZeroBoundaryEmbedding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem W1p0.value_extendByZeroL_top_ae_indicator {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W1p0 (volume : Measure E) Ω p) :
    (W1p.value ((W1p0.extendByZeroL (le_top : Ω ≤ ⊤) u : W1p0 (volume : Measure E) ⊤ p) :
        W1p (volume : Measure E) ⊤ p) : E → ℝ) =ᵐ[volume]
      (Ω : Set E).indicator (W1p.value (u : W1p (volume : Measure E) Ω p)) := by
  rw [W1p0.value_extendByZeroL (le_top : Ω ≤ ⊤) u]
  simpa only [Opens.coe_top, Measure.restrict_univ] using
    coeFn_extendByZeroLpₗᵢ ℝ Ω.isOpen.measurableSet.nullMeasurableSet (Set.subset_univ _)
      (W1p.value (u : W1p (volume : Measure E) Ω p))

/-- **Zero-boundary fractional Sobolev embedding `W_0^{1,p}(Ω) ↪ W_0^{s,p}(Ω)` (indicator form).**
For any open set `Ω` of finite Lebesgue measure (in particular any bounded open set), `1 ≤ p < ∞`,
and `0 < s < 1`, there exists `C > 0` such that the zero extension `(Ω : Set E).indicator u` of
every `u ∈ W_0^{1,p}(Ω)` satisfies
`gagliardoEnergy p.toReal s Set.univ ((Ω : Set E).indicator (W1p.value u)) ≤
  ENNReal.ofReal C * ∫⁻ x in Ω, ‖W1p.gradient u x‖ₑ ^ p.toReal`. -/
theorem W1p0.exists_gagliardoEnergy_indicator_le [Nontrivial E] {Ω : Opens E}
    (hΩ : (volume : Measure E) (Ω : Set E) < ⊤) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p0 (volume : Measure E) Ω p,
      gagliardoEnergy p.toReal s Set.univ
          ((Ω : Set E).indicator (W1p.value (u : W1p (volume : Measure E) Ω p))) ≤
        ENNReal.ofReal C *
          ∫⁻ x in (Ω : Set E),
            ‖W1p.gradient (u : W1p (volume : Measure E) Ω p) x‖ₑ ^ p.toReal ∂volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_gagliardoEnergy_univ_le_w1p (E := E) (p := p) hp_top hs0 hs1
  set q₀ : ℝ≥0 := p.toNNReal
  have hq₀ : (q₀ : ℝ≥0∞) = p := ENNReal.coe_toNNReal hp_top
  have hq₀_real : (q₀ : ℝ) = p.toReal := ENNReal.coe_toNNReal_eq_toReal p
  have hpoinc_base := fun u : W1p0 (volume : Measure E) Ω p ↦
    W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient_of_lt (mu := volume) (Omega := Ω)
      (p := p) hΩ.ne (q := q₀) hq₀.ge (δ := 0) (by rw [hq₀_real, sub_self])
      (inv_pos.mpr (Nat.cast_pos.mpr (Module.finrank_pos (R := ℝ) (M := E)))) u.property
  have hexp_nn : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ)⁻¹ - 0 := by
    rw [sub_zero]; positivity
  set A_p : ℝ≥0∞ :=
    ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹ *
      (volume : Measure E).real (ball 0 1) ^ (-(Module.finrank ℝ E : ℝ)⁻¹) *
      ((1 - 0) / ((Module.finrank ℝ E : ℝ)⁻¹ - 0)) ^ (1 - (0 : ℝ))) *
    (volume : Measure E) (Ω : Set E) ^ ((Module.finrank ℝ E : ℝ)⁻¹ - 0)
  have hAp_ne_top : A_p ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hexp_nn hΩ.ne)
  set C_P : ℝ := A_p.toReal
  have hCp_nonneg : 0 ≤ C_P := ENNReal.toReal_nonneg
  have hAp_eq : A_p = ENNReal.ofReal C_P := (ENNReal.ofReal_toReal hAp_ne_top).symm
  refine ⟨C₁ * (C_P ^ p.toReal + 1), by positivity, fun u ↦ ?_⟩
  set u_ext0 : W1p0 (volume : Measure E) ⊤ p := W1p0.extendByZeroL (le_top : Ω ≤ ⊤) u
  set u_ext : W1p (volume : Measure E) ⊤ p := (u_ext0 : W1p (volume : Measure E) ⊤ p)
  have hval_ae := W1p0.value_extendByZeroL_top_ae_indicator u
  have hval_int : ∫⁻ x : E, ‖W1p.value u_ext x‖ₑ ^ p.toReal ∂volume =
      ‖W1p.value (u : W1p (volume : Measure E) Ω p)‖ₑ ^ p.toReal := by
    have hnorm : ‖W1p.value u_ext‖ₑ = ‖W1p.value (u : W1p (volume : Measure E) Ω p)‖ₑ := by
      simp only [← ofReal_norm]
      exact congrArg ENNReal.ofReal (W1p0.norm_value_extendByZeroL (mu := volume) le_top u)
    simpa [Opens.coe_top, Measure.restrict_univ, hnorm] using
      lintegral_enorm_rpow_eq_enorm_rpow hp0 hp_top (W1p.value u_ext)
  have hgrad_int : ∫⁻ x : E, ‖W1p.gradient u_ext x‖ₑ ^ p.toReal ∂volume =
      ∫⁻ x in (Ω : Set E),
        ‖W1p.gradient (u : W1p (volume : Measure E) Ω p) x‖ₑ ^ p.toReal ∂volume := by
    have hnorm : ‖W1p.gradient u_ext‖ₑ =
        ‖W1p.gradient (u : W1p (volume : Measure E) Ω p)‖ₑ := by
      simp only [← ofReal_norm]
      exact congrArg ENNReal.ofReal (W1p0.norm_gradient_extendByZeroL (mu := volume) le_top u)
    have hL : ∫⁻ x : E, ‖W1p.gradient u_ext x‖ₑ ^ p.toReal ∂volume =
        ‖W1p.gradient u_ext‖ₑ ^ p.toReal := by
      simpa [Opens.coe_top, Measure.restrict_univ] using
        lintegral_enorm_rpow_eq_enorm_rpow hp0 hp_top (W1p.gradient u_ext)
    rw [hL, hnorm, ← lintegral_enorm_rpow_eq_enorm_rpow hp0 hp_top
      (W1p.gradient (u : W1p (volume : Measure E) Ω p))]
  have hpoinc_enorm : ‖W1p.value (u : W1p (volume : Measure E) Ω p)‖ₑ ≤
      ENNReal.ofReal C_P * ‖W1p.gradient (u : W1p (volume : Measure E) Ω p)‖ₑ := by
    have h := hpoinc_base u
    rwa [hq₀, ← Lp.eNorm_def, hAp_eq] at h
  have hpoinc_rpow : ‖W1p.value (u : W1p (volume : Measure E) Ω p)‖ₑ ^ p.toReal ≤
      ENNReal.ofReal (C_P ^ p.toReal) *
        ∫⁻ x in (Ω : Set E),
          ‖W1p.gradient (u : W1p (volume : Measure E) Ω p) x‖ₑ ^ p.toReal ∂volume := by
    rw [lintegral_enorm_rpow_eq_enorm_rpow hp0 hp_top
        (W1p.gradient (u : W1p (volume : Measure E) Ω p)),
      ← ENNReal.ofReal_rpow_of_nonneg hCp_nonneg hpr.le, ← ENNReal.mul_rpow_of_nonneg _ _ hpr.le]
    exact ENNReal.rpow_le_rpow hpoinc_enorm hpr.le
  rw [← gagliardoEnergy_congr_ae (by simpa using hval_ae)]
  calc gagliardoEnergy p.toReal s Set.univ (W1p.value u_ext)
      ≤ ENNReal.ofReal C₁ *
          ((∫⁻ x : E, ‖W1p.value u_ext x‖ₑ ^ p.toReal ∂volume) +
           ∫⁻ x : E, ‖W1p.gradient u_ext x‖ₑ ^ p.toReal ∂volume) := hC₁ u_ext
    _ = ENNReal.ofReal C₁ *
          (‖W1p.value (u : W1p (volume : Measure E) Ω p)‖ₑ ^ p.toReal +
           ∫⁻ x in (Ω : Set E),
             ‖W1p.gradient (u : W1p (volume : Measure E) Ω p) x‖ₑ ^ p.toReal ∂volume) := by
        rw [hval_int, hgrad_int]
    _ ≤ ENNReal.ofReal C₁ *
          (ENNReal.ofReal (C_P ^ p.toReal) *
              (∫⁻ x in (Ω : Set E),
                ‖W1p.gradient (u : W1p (volume : Measure E) Ω p) x‖ₑ ^ p.toReal ∂volume) +
           ∫⁻ x in (Ω : Set E),
             ‖W1p.gradient (u : W1p (volume : Measure E) Ω p) x‖ₑ ^ p.toReal ∂volume) := by gcongr
    _ = ENNReal.ofReal (C₁ * (C_P ^ p.toReal + 1)) *
          ∫⁻ x in (Ω : Set E),
            ‖W1p.gradient (u : W1p (volume : Measure E) Ω p) x‖ₑ ^ p.toReal ∂volume := by
        rw [ENNReal.ofReal_mul hC₁_pos.le, ENNReal.ofReal_add (Real.rpow_nonneg hCp_nonneg _)
          zero_le_one, ENNReal.ofReal_one]
        ring

/-- Every `u ∈ W_0^{1,p}(Ω)` (`1 ≤ p < ∞`, `0 < s < 1`) extended by zero outside `Ω` belongs
to `W_0^{s,p}(Ω)`. -/
theorem W1p0.memWspZero_indicator [Nontrivial E] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (u : W1p0 (volume : Measure E) Ω p) :
    MemWspZero p.toReal s (Ω : Set E)
      ((Ω : Set E).indicator (W1p.value (u : W1p (volume : Measure E) Ω p))) := by
  set u_ext : W1p (volume : Measure E) ⊤ p :=
    ((W1p0.extendByZeroL (le_top : Ω ≤ ⊤) u : W1p0 (volume : Measure E) ⊤ p) :
      W1p (volume : Measure E) ⊤ p)
  refine ⟨(W1p.memWsp_top hp_top hs0 hs1 u_ext).congr_ae
    (by simpa using W1p0.value_extendByZeroL_top_ae_indicator u), ?_⟩
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet.compl] with x hx
  exact Set.indicator_of_notMem hx _

/-- **Zero-boundary fractional Sobolev embedding (bundled `extendByZeroL` form).**
On any bounded open set `Ω`, `1 ≤ p < ∞`, and `0 < s < 1`, there exists `C > 0` such that
`gagliardoEnergy p.toReal s Set.univ (W1p.value (W1p0.extendByZeroL le_top u : W1p volume ⊤ p)) ≤
  ENNReal.ofReal C * ∫⁻ x in Ω, ‖W1p.gradient u x‖ₑ ^ p.toReal`. -/
theorem W1p0.exists_gagliardoEnergy_extendByZeroL_le [Nontrivial E] {Ω : Opens E}
    (hb : Bornology.IsBounded (Ω : Set E)) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p0 (volume : Measure E) Ω p,
      gagliardoEnergy p.toReal s Set.univ
          (W1p.value ((W1p0.extendByZeroL (le_top : Ω ≤ ⊤) u : W1p0 (volume : Measure E) ⊤ p) :
            W1p (volume : Measure E) ⊤ p)) ≤
        ENNReal.ofReal C *
          ∫⁻ x in (Ω : Set E),
            ‖W1p.gradient (u : W1p (volume : Measure E) Ω p) x‖ₑ ^ p.toReal ∂volume := by
  obtain ⟨C, hC_pos, hC⟩ :=
    W1p0.exists_gagliardoEnergy_indicator_le hb.measure_lt_top hp_top hs0 hs1
  refine ⟨C, hC_pos, fun u ↦ ?_⟩
  rw [gagliardoEnergy_congr_ae (by simpa using W1p0.value_extendByZeroL_top_ae_indicator u)]
  exact hC u

/-- **Zero-boundary fractional Sobolev embedding (real `setIntegral` form).**
On any bounded open set `Ω`, `1 ≤ p < ∞`, and `0 < s < 1`, there exists `C > 0` such that the zero
extension `u_ext = (Ω : Set E).indicator (W1p.value u)` satisfies
`(gagliardoEnergy p.toReal s Set.univ u_ext).toReal ≤ C * ∫ x in Ω, ‖W1p.gradient u x‖ ^ p.toReal`.
-/
theorem W1p0.exists_toReal_gagliardoEnergy_indicator_le [Nontrivial E] {Ω : Opens E}
    (hb : Bornology.IsBounded (Ω : Set E)) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p0 (volume : Measure E) Ω p,
      (gagliardoEnergy p.toReal s Set.univ
          ((Ω : Set E).indicator (W1p.value (u : W1p (volume : Measure E) Ω p)))).toReal ≤
        C * ∫ x in (Ω : Set E),
          ‖W1p.gradient (u : W1p (volume : Measure E) Ω p) x‖ ^ p.toReal ∂volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  obtain ⟨C, hC_pos, hC⟩ :=
    W1p0.exists_gagliardoEnergy_indicator_le hb.measure_lt_top hp_top hs0 hs1
  refine ⟨C, hC_pos, fun u ↦ ?_⟩
  have hle := hC u
  rw [lintegral_enorm_rpow_eq_ofReal_integral hp0 hp_top
    (Lp.memLp (W1p.gradient (u : W1p (volume : Measure E) Ω p))), ← ENNReal.ofReal_mul hC_pos.le]
    at hle
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (mul_nonneg hC_pos.le (integral_nonneg fun _ ↦
    Real.rpow_nonneg (norm_nonneg _) _))] at hreal

end ZeroBoundaryEmbedding

/-! ### Bounded Lipschitz-domain embedding `W^{1,p}(Ω) ↪ W^{s,p}(Ω)` -/

section LipschitzDomainEmbedding

variable {E₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀]

/-- **Lipschitz-domain fractional Sobolev embedding `W^{1,p}(Ω) ↪ W^{s,p}(Ω)`.**
For any bounded Lipschitz domain `Ω ⊆ WithLp 2 (ℝ × E₀)`, `1 ≤ p < ∞`, and `0 < s < 1`, there
exists `C > 0` such that every `u ∈ W^{1,p}(Ω)` belongs to `W^{s,p}(Ω)` and satisfies
`wspNorm p.toReal s Ω (W1p.value u) ≤ C * ‖u‖`. -/
theorem W1p.exists_wspNorm_le_of_isLipschitzDomainWith {Ω : Opens (WithLp 2 (ℝ × E₀))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E₀))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E₀))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p (volume : Measure (WithLp 2 (ℝ × E₀))) Ω p,
      MemWsp p.toReal s (Ω : Set (WithLp 2 (ℝ × E₀))) (W1p.value u) ∧
        wspNorm p.toReal s (Ω : Set (WithLp 2 (ℝ × E₀))) (W1p.value u) ≤ C * ‖u‖ := by
  have : Nontrivial (WithLp 2 (ℝ × E₀)) :=
    ⟨⟨WithLp.toLp 2 (0, 0), WithLp.toLp 2 (1, 0), by
      intro h; have := congrArg WithLp.fst h; norm_num at this⟩⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  obtain ⟨T, hT⟩ := W1p.exists_extensionL_of_isLipschitzDomainWith (p := p) hΩ hb
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    W1p.exists_wspNorm_univ_le (E := WithLp 2 (ℝ × E₀)) (p := p) hp_top hs0 hs1
  refine ⟨C₀ * (‖T‖ + 1), mul_pos hC₀_pos (by positivity), fun u ↦ ?_⟩
  have hres : W1p.restrictL (le_top : Ω ≤ ⊤) (T u) = u := by simpa using congrArg (· u) hT.1
  have hval_ae : (W1p.value (T u) : WithLp 2 (ℝ × E₀) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      W1p.value u := by
    have h := W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) (T u)
    rw [hres] at h
    exact h.symm
  have hmem_top : MemWsp p.toReal s Set.univ (W1p.value (T u)) :=
    W1p.memWsp_top hp_top hs0 hs1 (T u)
  refine ⟨(hmem_top.mono (Set.subset_univ _)).congr_ae hval_ae, ?_⟩
  have hmono_norm : wspNorm p.toReal s (Ω : Set _) (W1p.value (T u)) ≤
      wspNorm p.toReal s Set.univ (W1p.value (T u)) := by
    rw [wspNorm_def, wspNorm_def]
    have hfin_lp : ∫⁻ x in (Set.univ : Set (WithLp 2 (ℝ × E₀))),
        ‖W1p.value (T u) x‖ₑ ^ p.toReal ∂volume ≠ ⊤ := by
      simpa [Measure.restrict_univ] using
        lintegral_enorm_rpow_ne_top_of_memLp hp0 hp_top (W1p.memLp_value (T u))
    refine Real.rpow_le_rpow ENNReal.toReal_nonneg ?_ (one_div_pos.mpr hpr).le
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_lp, hmem_top.gagliardoEnergy_ne_top⟩)
      (add_le_add (lintegral_mono_set (Set.subset_univ _))
        (gagliardoEnergy_mono (Set.subset_univ _) _))
  calc wspNorm p.toReal s (Ω : Set _) (W1p.value u)
      = wspNorm p.toReal s (Ω : Set _) (W1p.value (T u)) := (wspNorm_congr_ae hval_ae).symm
    _ ≤ wspNorm p.toReal s Set.univ (W1p.value (T u)) := hmono_norm
    _ ≤ C₀ * ‖T u‖ := hC₀ (T u)
    _ ≤ C₀ * (‖T‖ * ‖u‖) := mul_le_mul_of_nonneg_left (T.le_opNorm u) hC₀_pos.le
    _ ≤ C₀ * ((‖T‖ + 1) * ‖u‖) := by gcongr; linarith
    _ = C₀ * (‖T‖ + 1) * ‖u‖ := by ring

end LipschitzDomainEmbedding

/-! ### Unified finite-measure Gagliardo--Nirenberg--Sobolev inequality -/

section FiniteMeasureSobolevGain

/-- The unified Sobolev integrability gain exponent `κ(n, p)`: equal to `n / (n - p)` in the
subcritical regime `p < n`, and equal to `2` in the critical/supercritical regime `p ≥ n`. -/
def sobolevGainKappa (n : ℕ) (p : ℝ) : ℝ :=
  if p < (n : ℝ) then (n : ℝ) / ((n : ℝ) - p) else 2

/-- Unfolding lemma for `TauCeti.sobolevGainKappa`. -/
theorem sobolevGainKappa_def (n : ℕ) (p : ℝ) :
    sobolevGainKappa n p = if p < (n : ℝ) then (n : ℝ) / ((n : ℝ) - p) else 2 := by
  rfl

/-- Evaluation of `TauCeti.sobolevGainKappa` in the subcritical regime `p < n`. -/
@[simp]
theorem sobolevGainKappa_of_lt {n : ℕ} {p : ℝ} (hpn : p < (n : ℝ)) :
    sobolevGainKappa n p = (n : ℝ) / ((n : ℝ) - p) := by
  simp [sobolevGainKappa, hpn]

/-- Evaluation of `TauCeti.sobolevGainKappa` in the borderline/supercritical regime `n ≤ p`. -/
@[simp]
theorem sobolevGainKappa_of_ge {n : ℕ} {p : ℝ} (hnp : (n : ℝ) ≤ p) :
    sobolevGainKappa n p = 2 := by
  simp [sobolevGainKappa, not_lt.mpr hnp]

/-- For every `n : ℕ` and `0 < p`, the gain exponent satisfies `1 < sobolevGainKappa n p`. -/
theorem one_lt_sobolevGainKappa (n : ℕ) {p : ℝ} (hp : 0 < p) :
    1 < sobolevGainKappa n p := by
  by_cases hpn : p < (n : ℝ)
  · rw [sobolevGainKappa_of_lt hpn, one_lt_div (sub_pos.mpr hpn)]; linarith
  · rw [sobolevGainKappa_of_ge (not_lt.mp hpn)]; norm_num

/-- Positivity of `TauCeti.sobolevGainKappa` for `0 < p`. -/
theorem sobolevGainKappa_pos (n : ℕ) {p : ℝ} (hp : 0 < p) :
    0 < sobolevGainKappa n p :=
  zero_lt_one.trans (one_lt_sobolevGainKappa n hp)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- **Unified finite-measure Gagliardo--Nirenberg--Sobolev inequality (`eLpNorm` form).**
For any `1 ≤ p < ∞` (in particular `1 < p < ∞`) and any open set `Ω ⊆ E` with finite Lebesgue
measure, letting `n = Module.finrank ℝ E` and `κ = sobolevGainKappa n p.toReal`, there exists a
constant `C > 0` depending only on `E` and `p` (independent of `Ω`) such that every
`u ∈ W_0^{1,p}(Ω)` satisfies
`eLpNorm (W1p.value u) (ENNReal.ofReal (κ * p.toReal)) (volume.restrict Ω) ≤
  ENNReal.ofReal C * volume (Ω : Set E) ^ (1 / n - 1 / p.toReal + 1 / (κ * p.toReal)) *
    ‖W1p.gradient u‖ₑ`. -/
theorem W1p0.exists_eLpNorm_sobolevGainKappa_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Opens E), (volume : Measure E) (Ω : Set E) < ⊤ →
      ∀ u : W1p0 (volume : Measure E) Ω p,
        let n : ℕ := Module.finrank ℝ E
        let κ : ℝ := sobolevGainKappa n p.toReal
        eLpNorm (W1p.value (u : W1p (volume : Measure E) Ω p) : E → ℝ)
            (ENNReal.ofReal (κ * p.toReal)) (volume.restrict (Ω : Set E)) ≤
          ENNReal.ofReal C *
            (volume : Measure E) (Ω : Set E) ^
              ((1 : ℝ) / n - 1 / p.toReal + 1 / (κ * p.toReal)) *
            ‖W1p.gradient (u : W1p (volume : Measure E) Ω p)‖ₑ := by
  set n : ℕ := Module.finrank ℝ E
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Module.finrank_pos (R := ℝ) (M := E))
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hp1_real : 1 ≤ p.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top).mpr hp1
  by_cases hpn : p.toReal < (n : ℝ)
  · set κ : ℝ := sobolevGainKappa n p.toReal
    have hκ : κ = (n : ℝ) / ((n : ℝ) - p.toReal) := sobolevGainKappa_of_lt hpn
    have hκp_pos : 0 < κ * p.toReal := mul_pos (sobolevGainKappa_pos n hpr) hpr
    set pstar : ℝ≥0∞ := ENNReal.ofReal (κ * p.toReal)
    have hsub : (n : ℝ) - p.toReal ≠ 0 := (sub_pos.mpr hpn).ne'
    have hexp_real : (κ * p.toReal)⁻¹ + (n : ℝ)⁻¹ = p.toReal⁻¹ := by
      rw [hκ]; field_simp [hn_pos.ne', hpr.ne', hsub]; ring
    have hexp_zero : (1 : ℝ) / n - 1 / p.toReal + 1 / (κ * p.toReal) = 0 := by
      simp only [one_div]; linarith
    have hexp_enn : pstar⁻¹ + (n : ℝ≥0∞)⁻¹ = p⁻¹ := by
      have hpstar_ne_zero : pstar ≠ 0 := (ENNReal.ofReal_pos.mpr hκp_pos).ne'
      have hn_ne_zero : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
      refine (ENNReal.toReal_eq_toReal_iff'
        (ENNReal.add_ne_top.mpr ⟨ENNReal.inv_ne_top.mpr hpstar_ne_zero,
          ENNReal.inv_ne_top.mpr hn_ne_zero⟩)
        (ENNReal.inv_ne_top.mpr hp0)).mp ?_
      rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hpstar_ne_zero)
          (ENNReal.inv_ne_top.mpr hn_ne_zero),
        ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv,
        ENNReal.toReal_ofReal hκp_pos.le, ENNReal.toReal_natCast]
      exact hexp_real
    set C : ℝ := (SNormLESNormFDerivOfEqConst ℝ (volume : Measure E) p.toReal : ℝ) + 1
    refine ⟨C, by positivity, fun Ω _ u ↦ ?_⟩
    dsimp only
    rw [hexp_zero, ENNReal.rpow_zero, mul_one]
    refine (W1p.eLpNorm_value_le_mul_enorm_gradient (mu := volume) (Omega := Ω) (p := p)
      ENNReal.ofReal_ne_top hexp_enn u.property).trans (mul_le_mul_left ?_ _)
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · have hnp : (n : ℝ) ≤ p.toReal := not_lt.mp hpn
    set κ : ℝ := sobolevGainKappa n p.toReal
    have hκ : κ = 2 := sobolevGainKappa_of_ge hnp
    set δ : ℝ := p.toReal⁻¹ - (2 * p.toReal)⁻¹
    have hδ_eq : δ = (2 * p.toReal)⁻¹ := by simp only [δ]; field_simp [hpr.ne']; ring
    have hδn : δ < (n : ℝ)⁻¹ := by rw [hδ_eq]; exact inv_strictAnti₀ hn_pos (by linarith)
    set q : ℝ≥0 := Real.toNNReal (2 * p.toReal)
    have hq_real : (q : ℝ) = 2 * p.toReal := Real.coe_toNNReal _ (by positivity)
    have hq_enn : (q : ℝ≥0∞) = ENNReal.ofReal (κ * p.toReal) := by
      rw [hκ, ENNReal.ofReal_eq_coe_nnreal (by positivity)]
      congr 1; ext; exact hq_real
    have hpq : p ≤ (q : ℝ≥0∞) := by
      rw [hq_enn]
      calc p = ENNReal.ofReal p.toReal := (ENNReal.ofReal_toReal hp_top).symm
        _ ≤ ENNReal.ofReal (κ * p.toReal) := ENNReal.ofReal_le_ofReal (by rw [hκ]; linarith)
    have hδ_q : p.toReal⁻¹ - (q : ℝ)⁻¹ = δ := by rw [hq_real]
    have hexp_eq : (n : ℝ)⁻¹ - δ = (1 : ℝ) / n - 1 / p.toReal + 1 / (κ * p.toReal) := by
      rw [hκ]; simp only [δ, one_div]; ring
    set C₀ : ℝ := (n : ℝ)⁻¹ * (volume : Measure E).real (ball 0 1) ^ (-(n : ℝ)⁻¹) *
      ((1 - δ) / ((n : ℝ)⁻¹ - δ)) ^ (1 - δ)
    have hC₀_pos : 0 < C₀ := by
      have hω : 0 < (volume : Measure E).real (ball (0 : E) 1) :=
        Metric.measureReal_ball_pos volume 0 one_pos
      have h1δ : 0 < 1 - δ := by
        rw [hδ_eq]
        have : (2 * p.toReal)⁻¹ < 1 := (inv_lt_one_iff₀).mpr (Or.inr (by linarith))
        linarith
      exact mul_pos (mul_pos (inv_pos.mpr hn_pos) (Real.rpow_pos_of_pos hω _))
        (Real.rpow_pos_of_pos (div_pos h1δ (sub_pos.mpr hδn)) _)
    refine ⟨C₀, hC₀_pos, fun Ω hΩ u ↦ ?_⟩
    dsimp only
    rw [← hq_enn, ← hexp_eq]
    exact W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient_of_lt (mu := volume)
      (Omega := Ω) (p := p) hΩ.ne hpq hδ_q hδn u.property

/-- **Unified finite-measure Gagliardo--Nirenberg--Sobolev inequality (`setIntegral` form).**
For any `1 ≤ p < ∞` and any open set `Ω ⊆ E` with finite Lebesgue measure, letting
`n = Module.finrank ℝ E` and `κ = sobolevGainKappa n p.toReal`, there exists a constant `C > 0`
depending only on `E` and `p` such that every `u ∈ W_0^{1,p}(Ω)` satisfies
`(∫ x in Ω, |W1p.value u x| ^ (κ * p.toReal)) ^ (1 / (κ * p.toReal)) ≤
  C * volume.real Ω ^ (1 / n - 1 / p.toReal + 1 / (κ * p.toReal)) *
    (∫ x in Ω, ‖W1p.gradient u x‖ ^ p.toReal) ^ (1 / p.toReal)`. -/
theorem W1p0.exists_setIntegral_sobolevGainKappa_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Opens E), (volume : Measure E) (Ω : Set E) < ⊤ →
      ∀ u : W1p0 (volume : Measure E) Ω p,
        let n : ℕ := Module.finrank ℝ E
        let κ : ℝ := sobolevGainKappa n p.toReal
        (∫ x in (Ω : Set E),
            |W1p.value (u : W1p (volume : Measure E) Ω p) x| ^ (κ * p.toReal) ∂volume) ^
            (1 / (κ * p.toReal)) ≤
          C * (volume : Measure E).real (Ω : Set E) ^
              ((1 : ℝ) / n - 1 / p.toReal + 1 / (κ * p.toReal)) *
            (∫ x in (Ω : Set E),
                ‖W1p.gradient (u : W1p (volume : Measure E) Ω p) x‖ ^ p.toReal ∂volume) ^
              (1 / p.toReal) := by
  set n : ℕ := Module.finrank ℝ E
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Module.finrank_pos (R := ℝ) (M := E))
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  set κ : ℝ := sobolevGainKappa n p.toReal
  have hκp_pos : 0 < κ * p.toReal := mul_pos (sobolevGainKappa_pos n hpr) hpr
  have hq0 : ENNReal.ofReal (κ * p.toReal) ≠ 0 := (ENNReal.ofReal_pos.mpr hκp_pos).ne'
  have hexp_nn : 0 ≤ (1 : ℝ) / n - 1 / p.toReal + 1 / (κ * p.toReal) := by
    by_cases hpn : p.toReal < (n : ℝ)
    · have hκ : κ = (n : ℝ) / ((n : ℝ) - p.toReal) := sobolevGainKappa_of_lt hpn
      have hsub : (n : ℝ) - p.toReal ≠ 0 := (sub_pos.mpr hpn).ne'
      have hzero : (1 : ℝ) / n - 1 / p.toReal + 1 / (κ * p.toReal) = 0 := by
        rw [hκ]; field_simp [hn_pos.ne', hpr.ne', hsub]; ring
      linarith
    · have hκ : κ = 2 := sobolevGainKappa_of_ge (not_lt.mp hpn)
      have h1 : (1 : ℝ) / (2 * p.toReal) < 1 / n :=
        (one_div_lt_one_div (by positivity) hn_pos).mpr (by linarith [not_lt.mp hpn])
      have h2 : (1 : ℝ) / p.toReal - 1 / (2 * p.toReal) = 1 / (2 * p.toReal) := by
        field_simp [hpr.ne']; ring
      rw [hκ]; linarith
  obtain ⟨C, hC_pos, hC⟩ := W1p0.exists_eLpNorm_sobolevGainKappa_le (E := E) (p := p) hp_top
  refine ⟨C, hC_pos, fun Ω hΩ u ↦ ?_⟩
  dsimp only
  have hbd := hC Ω hΩ u
  dsimp only at hbd
  have hfin_rhs : ENNReal.ofReal C *
      (volume : Measure E) (Ω : Set E) ^ ((1 : ℝ) / n - 1 / p.toReal + 1 / (κ * p.toReal)) *
      ‖W1p.gradient (u : W1p (volume : Measure E) Ω p)‖ₑ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hexp_nn hΩ.ne)) eNorm_lt_top.ne
  have hmem_q : MemLp (W1p.value (u : W1p (volume : Measure E) Ω p) : E → ℝ)
      (ENNReal.ofReal (κ * p.toReal)) (volume.restrict (Ω : Set E)) :=
    (memLp_iff_eLpNorm_of_ne_zero hq0).mpr (lt_of_le_of_lt hbd hfin_rhs.lt_top)
  have hLHS : (eLpNorm (W1p.value (u : W1p (volume : Measure E) Ω p) : E → ℝ)
      (ENNReal.ofReal (κ * p.toReal)) (volume.restrict (Ω : Set E))).toReal =
      (∫ x in (Ω : Set E),
          |W1p.value (u : W1p (volume : Measure E) Ω p) x| ^ (κ * p.toReal) ∂volume) ^
        (1 / (κ * p.toReal)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top
        (Lp.aestronglyMeasurable _),
      ENNReal.toReal_ofReal hκp_pos.le, ← ENNReal.toReal_rpow]
    have hlint := lintegral_enorm_rpow_eq_ofReal_integral hq0 ENNReal.ofReal_ne_top
      (by simpa [ENNReal.toReal_ofReal hκp_pos.le] using hmem_q)
    rw [ENNReal.toReal_ofReal hκp_pos.le] at hlint
    rw [hlint, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    simp only [Real.norm_eq_abs]
  have hGRAD : ‖W1p.gradient (u : W1p (volume : Measure E) Ω p)‖ =
      (∫ x in (Ω : Set E),
          ‖W1p.gradient (u : W1p (volume : Measure E) Ω p) x‖ ^ p.toReal ∂volume) ^
        (1 / p.toReal) := by
    rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (Lp.aestronglyMeasurable _),
      ← ENNReal.toReal_rpow,
      lintegral_enorm_rpow_eq_ofReal_integral hp0 hp_top (Lp.memLp _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  have hreal := ENNReal.toReal_mono hfin_rhs hbd
  rwa [hLHS, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_pos.le,
    ← ENNReal.toReal_rpow, ← measureReal_def, toReal_eNorm, hGRAD] at hreal

end FiniteMeasureSobolevGain

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- Positive non-vacuity witness for `TauCeti.MemWspZero`: on any nonempty open set `Ω ⊆ E`, for
`1 ≤ p` and `0 < s < 1`, there exists a smooth compactly supported function `u ∈ W_0^{s,p}(Ω)`
which is nonzero at some point of `Ω`. -/
theorem exists_ne_zero_memWspZero {Ω : Opens E} (hne : (Ω : Set E).Nonempty)
    {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ u : E → ℝ, (∃ x ∈ (Ω : Set E), u x ≠ 0) ∧ MemWspZero p s (Ω : Set E) u := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨g, hgs, hgc, hg, _, hgx₀⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (Ω.isOpen.mem_nhds hx₀)
  let _ : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩
  have hpt : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (zero_le_one.trans hp)
  let φ : 𝓓(Ω, ℝ) := ⟨g, hg, hgc, hgs⟩
  let w : W1p0 (volume : Measure E) Ω (ENNReal.ofReal p) :=
    ⟨W1p.ofTestFunctionₗ volume Ω (ENNReal.ofReal p) φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  have hmem_ind := W1p0.memWspZero_indicator hpt hs0 hs1 w
  rw [htoReal] at hmem_ind
  have hae : (Ω : Set E).indicator
      (W1p.value (w : W1p (volume : Measure E) Ω (ENNReal.ofReal p))) =ᵐ[volume] g := by
    have hφ_ae :=
      W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := ENNReal.ofReal p) φ
    have hind_ae : (Ω : Set E).indicator
        (W1p.value (w : W1p (volume : Measure E) Ω (ENNReal.ofReal p))) =ᵐ[volume]
          (Ω : Set E).indicator (g : E → ℝ) :=
      (ae_eq_restrict_iff_indicator_ae_eq Ω.isOpen.measurableSet).mp hφ_ae
    refine hind_ae.trans (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ (Ω : Set E)
    · exact Set.indicator_of_mem hx g
    · rw [Set.indicator_of_notMem hx]
      exact (image_eq_zero_of_notMem_tsupport (fun hxt ↦ hx (hgs hxt))).symm
  refine ⟨g, ⟨x₀, hx₀, by linarith⟩, hmem_ind.1.congr_ae (by simpa using hae), ?_⟩
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet.compl] with x hx
  exact image_eq_zero_of_notMem_tsupport (fun hxt ↦ hx (hgs hxt))

/-- Negative sharpness witness for `TauCeti.MemWsp`: a nonzero constant function does not belong
to `W^{s,p}(Set.univ)` for `0 < p`, because `volume (Set.univ : Set E) = ⊤`. -/
theorem not_memWsp_const_univ {p s c : ℝ} (hp : 0 < p) (hc : c ≠ 0) :
    ¬ MemWsp p s (Set.univ : Set E) (fun _ ↦ c) := by
  intro hmem
  have hlt := hmem.1.eLpNorm_lt_top
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hμne : (volume : Measure E) ≠ 0 := NeZero.ne (volume : Measure E)
  have huniv : (volume : Measure E) Set.univ = ⊤ := by
    by_contra hne
    set M : ℝ := ((volume : Measure E) Set.univ).toReal
    have hω : 0 < (volume : Measure E).real (ball (0 : E) 1) :=
      Metric.measureReal_ball_pos volume 0 one_pos
    set R : ℝ := max 1 ((M + 1) / (volume : Measure E).real (ball (0 : E) 1))
    have hR : 1 ≤ R := le_max_left _ _
    have hball : (volume : Measure E).real (ball (0 : E) R) ≤ M :=
      ENNReal.toReal_mono hne (measure_mono (Set.subset_univ _))
    have hpow : R ^ Module.finrank ℝ E = R * R ^ (Module.finrank ℝ E - 1) := by
      have hn : 1 ≤ Module.finrank ℝ E := Module.finrank_pos (R := ℝ) (M := E)
      conv_lhs => rw [← Nat.sub_add_cancel hn]
      rw [pow_add, pow_one, mul_comm]
    have hpow_ge : R ≤ R ^ Module.finrank ℝ E := by
      rw [hpow]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR)
    have hcalc : M + 1 ≤ (volume : Measure E).real (ball (0 : E) R) := by
      rw [measureReal_def, Measure.addHaar_ball volume (0 : E) (by positivity),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← measureReal_def]
      calc M + 1 = ((M + 1) / (volume : Measure E).real (ball (0 : E) 1)) *
            (volume : Measure E).real (ball (0 : E) 1) := by field_simp [hω.ne']
        _ ≤ R * (volume : Measure E).real (ball (0 : E) 1) := by
            gcongr; exact le_max_right _ _
        _ ≤ R ^ Module.finrank ℝ E * (volume : Measure E).real (ball (0 : E) 1) := by gcongr
    linarith
  rw [Measure.restrict_univ, eLpNorm_const c hp0 hμne, huniv] at hlt
  have hpos : 0 < 1 / (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal hp.le]; positivity
  rw [ENNReal.top_rpow_of_pos hpos, ENNReal.mul_top (by simp [hc])] at hlt
  exact lt_irrefl ⊤ hlt

/-- Strict-inclusion sharpness witness separating `W_0^{s,p}(Ω)` from `W^{s,p}(Ω)`: on any bounded
set `Ω`, a nonzero constant function belongs to `W^{s,p}(Ω)` yet fails `MemWspZero p s Ω`. -/
theorem memWsp_and_not_memWspZero_const_of_isBounded {Ω : Set E} (hb : Bornology.IsBounded Ω)
    {p s c : ℝ} (hp : 0 < p) (hc : c ≠ 0) :
    MemWsp p s Ω (fun _ ↦ c) ∧ ¬ MemWspZero p s Ω (fun _ ↦ c) :=
  ⟨memWsp_const_of_measure_lt_top hp s hb.measure_lt_top c,
    fun h ↦ not_memWsp_const_univ hp hc h.1⟩

end Witnesses

end TauCeti
