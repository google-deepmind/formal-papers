/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.GagliardoWsp

import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Vector-Valued Fractional Gagliardo Energies

This module extends the scalar fractional Gagliardo energy `TauCeti.gagliardoEnergy` from
`PaperLib.Analysis.Sobolev.GagliardoWsp` to maps taking values in an arbitrary normed additive
commutative group `F`, together with the cross-domain Gagliardo energy `gagliardoVecCrossEnergy`
used to decompose fractional seminorms across almost-disjoint open partitions.

## Main declarations

* `MeasureTheory.gagliardoVecEnergy`, `MeasureTheory.gagliardoVecCrossEnergy`: vector-valued `p`-th
  power Gagliardo energy and pairwise cross-domain energy on `E → F`.
* `MeasureTheory.gagliardoVecEnergy_congr_ae`, `MeasureTheory.gagliardoVecCrossEnergy_congr_ae`:
  almost-everywhere invariance.
* `MeasureTheory.gagliardoVecEnergy_smul`, `MeasureTheory.gagliardoVecEnergy_add_le`,
  `MeasureTheory.gagliardoVecEnergy_mono`, `MeasureTheory.gagliardoVecEnergy_le_of_norm_sub_le`:
  homogeneity, subadditivity (`1 ≤ p`), domain monotonicity, and comparison bounds.
* `MeasureTheory.gagliardoVecEnergy_le_split`, `MeasureTheory.gagliardoVecCrossEnergy_le_of_norm`:
  almost-everywhere domain splitting and Tonelli norm-factoring of cross terms.
* `MeasureTheory.gagliardoVecEnergy_of_exponent_le`: lower-exponent inheritance (`0 < s₁ ≤ s₂` for
  `u ∈ L^p(Ω)`).

## References

* Thomas Apel, Philipp Zilk, *Isogeometric analysis of the Laplace eigenvalue problem on
  circular sectors: Regularity properties, graded meshes & variational crimes*, arXiv:2402.16589
  (2024) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Module Set TauCeti
open scoped ENNReal

section VectorGagliardo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The `p`-th power of the vector-valued fractional Gagliardo seminorm
`∫_Ω ∫_Ω ‖u x - u y‖ ^ p / ‖x - y‖ ^ (finrank ℝ E + p * s) dx dy` in `ℝ≥0∞`. -/
def gagliardoVecEnergy {F : Type*} [NormedAddCommGroup F] (p s : ℝ) (Ω : Set E)
    (u : E → F) : ℝ≥0∞ :=
  ∫⁻ x in Ω, ∫⁻ y in Ω,
    ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂volume ∂volume

/-- Unfolding lemma for `MeasureTheory.gagliardoVecEnergy`. -/
theorem gagliardoVecEnergy_def {F : Type*} [NormedAddCommGroup F] (p s : ℝ) (Ω : Set E)
    (u : E → F) :
    gagliardoVecEnergy p s Ω u =
      ∫⁻ x in Ω, ∫⁻ y in Ω,
        ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂volume ∂volume := by
  rfl

/-- For scalar functions, `MeasureTheory.gagliardoVecEnergy` coincides with
`TauCeti.gagliardoEnergy`. -/
@[simp]
theorem gagliardoVecEnergy_eq_gagliardoEnergy (p s : ℝ) (Ω : Set E) (u : E → ℝ) :
    gagliardoVecEnergy p s Ω u = gagliardoEnergy p s Ω u := by
  rw [gagliardoVecEnergy_def, gagliardoEnergy_def]

/-- Cross-domain fractional Gagliardo energy between sets `A` and `B`. -/
def gagliardoVecCrossEnergy {F : Type*} [NormedAddCommGroup F] (p s : ℝ) (A B : Set E)
    (u : E → F) : ℝ≥0∞ :=
  ∫⁻ x in A, ∫⁻ y in B,
    ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂volume ∂volume

/-- Unfolding lemma for `MeasureTheory.gagliardoVecCrossEnergy`. -/
theorem gagliardoVecCrossEnergy_def {F : Type*} [NormedAddCommGroup F] (p s : ℝ) (A B : Set E)
    (u : E → F) :
    gagliardoVecCrossEnergy p s A B u =
      ∫⁻ x in A, ∫⁻ y in B,
        ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂volume ∂volume := by
  rfl

/-- Self cross energy coincides with `MeasureTheory.gagliardoVecEnergy`. -/
@[simp]
theorem gagliardoVecCrossEnergy_self {F : Type*} [NormedAddCommGroup F] (p s : ℝ) (Ω : Set E)
    (u : E → F) :
    gagliardoVecCrossEnergy p s Ω Ω u = gagliardoVecEnergy p s Ω u := by
  rfl

/-- Almost-everywhere equal functions on `Ω` have equal `gagliardoVecEnergy`. -/
theorem gagliardoVecEnergy_congr_ae {F : Type*} [NormedAddCommGroup F] {p s : ℝ} {Ω : Set E}
    {u v : E → F} (h : u =ᵐ[volume.restrict Ω] v) :
    gagliardoVecEnergy p s Ω u = gagliardoVecEnergy p s Ω v := by
  refine lintegral_congr_ae ?_
  filter_upwards [h] with x hx
  refine lintegral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hx, hy]

/-- Almost-everywhere equal functions on `A` and `B` have equal cross Gagliardo energy. -/
theorem gagliardoVecCrossEnergy_congr_ae {F : Type*} [NormedAddCommGroup F] {p s : ℝ}
    {A B : Set E} {u v : E → F} (hA : u =ᵐ[volume.restrict A] v)
    (hB : u =ᵐ[volume.restrict B] v) :
    gagliardoVecCrossEnergy p s A B u = gagliardoVecCrossEnergy p s A B v := by
  refine lintegral_congr_ae ?_
  filter_upwards [hA] with x hx
  refine lintegral_congr_ae ?_
  filter_upwards [hB] with y hy
  rw [hx, hy]

/-- Constant functions have zero `gagliardoVecEnergy` when `0 < p`. -/
@[simp]
theorem gagliardoVecEnergy_const {F : Type*} [NormedAddCommGroup F] {p : ℝ} (hp : 0 < p)
    (s : ℝ) (Ω : Set E) (c : F) :
    gagliardoVecEnergy p s Ω (fun _ ↦ c) = 0 := by
  simp [gagliardoVecEnergy_def, ENNReal.zero_rpow_of_pos hp]

/-- The zero function has zero `gagliardoVecEnergy` when `0 < p`. -/
@[simp]
theorem gagliardoVecEnergy_zero {F : Type*} [NormedAddCommGroup F] {p : ℝ} (hp : 0 < p)
    (s : ℝ) (Ω : Set E) :
    gagliardoVecEnergy p s Ω (0 : E → F) = 0 :=
  gagliardoVecEnergy_const hp s Ω 0

/-- Negating a function preserves `gagliardoVecEnergy`. -/
@[simp]
theorem gagliardoVecEnergy_neg {F : Type*} [NormedAddCommGroup F] (p s : ℝ) (Ω : Set E)
    (u : E → F) :
    gagliardoVecEnergy p s Ω (-u) = gagliardoVecEnergy p s Ω u := by
  refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
  simp only [Pi.neg_apply, neg_sub_neg, eNorm_sub_rev]

/-- Scalar multiplication scales `gagliardoVecEnergy` by `‖c‖ₑ ^ p` when `0 ≤ p`. -/
theorem gagliardoVecEnergy_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ} (hp : 0 ≤ p) (s : ℝ) (Ω : Set E) (c : ℝ) (u : E → F) :
    gagliardoVecEnergy p s Ω (c • u) = ‖c‖ₑ ^ p * gagliardoVecEnergy p s Ω u := by
  have hc : ‖c‖ₑ ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp eNorm_lt_top.ne
  rw [gagliardoVecEnergy_def, gagliardoVecEnergy_def, ← lintegral_const_mul' _ _ hc]
  refine lintegral_congr fun x ↦ ?_
  rw [← lintegral_const_mul' _ _ hc]
  refine lintegral_congr fun y ↦ ?_
  have hnorm : ‖(c • u) x - (c • u) y‖ₑ = ‖c‖ₑ * ‖u x - u y‖ₑ := by
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, ← ofReal_norm, norm_smul,
      ENNReal.ofReal_mul (norm_nonneg c), ofReal_norm, ofReal_norm]
  rw [hnorm, ENNReal.mul_rpow_of_nonneg _ _ hp, mul_div_assoc]

/-- Domain monotonicity of `gagliardoVecEnergy`. -/
theorem gagliardoVecEnergy_mono {F : Type*} [NormedAddCommGroup F] {p s : ℝ} {Ω₁ Ω₂ : Set E}
    (hΩ : Ω₁ ⊆ Ω₂) (u : E → F) :
    gagliardoVecEnergy p s Ω₁ u ≤ gagliardoVecEnergy p s Ω₂ u :=
  (lintegral_mono_set hΩ).trans (lintegral_mono fun _ ↦ lintegral_mono_set hΩ)

/-- Domain monotonicity of `gagliardoVecCrossEnergy`. -/
theorem gagliardoVecCrossEnergy_mono {F : Type*} [NormedAddCommGroup F] {p s : ℝ}
    {A₁ A₂ B₁ B₂ : Set E} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) (u : E → F) :
    gagliardoVecCrossEnergy p s A₁ B₁ u ≤ gagliardoVecCrossEnergy p s A₂ B₂ u :=
  (lintegral_mono_set hA).trans (lintegral_mono fun _ ↦ lintegral_mono_set hB)

/-- Comparison bound: if `‖f x - f y‖ ≤ C * ‖g x - g y‖` on `Ω × Ω`, then
`gagliardoVecEnergy p s Ω f ≤ ENNReal.ofReal C ^ p * gagliardoVecEnergy p s Ω g`. -/
theorem gagliardoVecEnergy_le_of_norm_sub_le {F G : Type*} [NormedAddCommGroup F]
    [NormedAddCommGroup G] {p : ℝ} (hp : 0 ≤ p) (s : ℝ) {Ω : Set E} (hΩ : MeasurableSet Ω)
    {C : ℝ} (hC : 0 ≤ C) (f : E → F) (g : E → G)
    (hfg : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖f x - f y‖ ≤ C * ‖g x - g y‖) :
    gagliardoVecEnergy p s Ω f ≤ ENNReal.ofReal C ^ p * gagliardoVecEnergy p s Ω g := by
  have hCc : ENNReal.ofReal C ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp ENNReal.ofReal_ne_top
  rw [gagliardoVecEnergy_def, gagliardoVecEnergy_def, ← lintegral_const_mul' _ _ hCc]
  refine setLIntegral_mono_ae' hΩ ?_
  refine Filter.Eventually.of_forall fun x hx ↦ ?_
  rw [← lintegral_const_mul' _ _ hCc]
  refine setLIntegral_mono_ae' hΩ ?_
  refine Filter.Eventually.of_forall fun y hy ↦ ?_
  rw [← mul_div_assoc]
  refine ENNReal.div_le_div_right ?_ _
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hp]
  refine ENNReal.rpow_le_rpow ?_ hp
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (hfg x hx y hy)

private theorem enorm_add_rpow_le_vec {F : Type*} [NormedAddCommGroup F] {p : ℝ} (hp : 0 ≤ p)
    (a b : F) :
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

/-- Triangle-type energy bound for sums of vector-valued functions when `1 ≤ p` and `u` is
`AEStronglyMeasurable` on `Ω`. -/
theorem gagliardoVecEnergy_add_le {F : Type*} [NormedAddCommGroup F] {p : ℝ} (hp : 1 ≤ p)
    (s : ℝ) (Ω : Set E) {u v : E → F}
    (hu : AEStronglyMeasurable u (volume.restrict Ω)) :
    gagliardoVecEnergy p s Ω (u + v) ≤
      (2 : ℝ≥0∞) ^ p * (gagliardoVecEnergy p s Ω u + gagliardoVecEnergy p s Ω v) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hc : (2 : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0 (by norm_num)
  have hu_eq : u =ᵐ[volume.restrict Ω] hu.mk u := hu.ae_eq_mk
  rw [gagliardoVecEnergy_congr_ae (hu_eq.add EventuallyEq.rfl), gagliardoVecEnergy_congr_ae hu_eq]
  generalize hu' : hu.mk u = u'
  have hu'_m : StronglyMeasurable u' := hu' ▸ hu.stronglyMeasurable_mk
  have hF_m : Measurable (fun z : E × E ↦
      ‖u' z.1 - u' z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s)) :=
    ((((hu'_m.comp_measurable measurable_fst).sub
      (hu'_m.comp_measurable measurable_snd)).eNorm).pow_const p).div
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
        simp only [Pi.add_apply]; abel
      rw [hsub]; exact enorm_add_rpow_le_vec hp0 _ _
    exact (ENNReal.div_le_div_right hpow _).trans_eq (by rw [mul_div_assoc, ENNReal.add_div])
  rw [gagliardoVecEnergy_def, gagliardoVecEnergy_def, gagliardoVecEnergy_def]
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

/-- Domain-splitting bound: if `A` and `B` cover `Ω` almost everywhere and `u` is
`AEStronglyMeasurable` on `Ω`, then `gagliardoVecEnergy` over `Ω` is bounded by the sum of the
two diagonal energies and the two cross energies. -/
theorem gagliardoVecEnergy_le_split {F : Type*} [NormedAddCommGroup F] (p s : ℝ) {Ω A B : Set E}
    (hΩ : MeasurableSet Ω)
    (hcov : ∀ᵐ x ∂volume.restrict Ω, x ∈ A ∨ x ∈ B) {u : E → F}
    (hu : AEStronglyMeasurable u (volume.restrict Ω)) :
    gagliardoVecEnergy p s Ω u ≤
      gagliardoVecEnergy p s (Ω ∩ A) u + gagliardoVecEnergy p s (Ω ∩ B) u +
        gagliardoVecCrossEnergy p s (Ω ∩ A) (Ω ∩ B) u +
        gagliardoVecCrossEnergy p s (Ω ∩ B) (Ω ∩ A) u := by
  have hu_eq : u =ᵐ[volume.restrict Ω] hu.mk u := hu.ae_eq_mk
  have hu_A : u =ᵐ[volume.restrict (Ω ∩ A)] hu.mk u :=
    (ae_mono (Measure.restrict_mono inter_subset_left le_rfl)) hu_eq
  have hu_B : u =ᵐ[volume.restrict (Ω ∩ B)] hu.mk u :=
    (ae_mono (Measure.restrict_mono inter_subset_left le_rfl)) hu_eq
  rw [gagliardoVecEnergy_congr_ae hu_eq, gagliardoVecEnergy_congr_ae hu_A,
    gagliardoVecEnergy_congr_ae hu_B, gagliardoVecCrossEnergy_congr_ae hu_A hu_B,
    gagliardoVecCrossEnergy_congr_ae hu_B hu_A]
  generalize hu' : hu.mk u = u'
  have hu'_m : StronglyMeasurable u' := hu' ▸ hu.stronglyMeasurable_mk
  have hle_meas : volume.restrict Ω ≤ volume.restrict (Ω ∩ A) + volume.restrict (Ω ∩ B) := by
    rw [Measure.le_iff]
    intro S hS
    rw [add_apply, Measure.restrict_apply hS, Measure.restrict_apply hS,
      Measure.restrict_apply hS]
    have hnull : volume ((S ∩ Ω) ∩ (A ∪ B)ᶜ) = 0 := by
      rw [ae_restrict_iff' hΩ] at hcov
      refine measure_mono_null (fun x hx ↦ ?_) hcov
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq]
      exact fun h ↦ hx.2 (h hx.1.2)
    have hle1 : volume (S ∩ Ω) ≤ volume ((S ∩ Ω) ∩ (A ∪ B)) := by
      calc volume (S ∩ Ω) ≤ volume ((S ∩ Ω) ∩ (A ∪ B)) + volume ((S ∩ Ω) \ (A ∪ B)) :=
            measure_le_inter_add_sdiff volume (S ∩ Ω) (A ∪ B)
        _ = volume ((S ∩ Ω) ∩ (A ∪ B)) := by
            rw [Set.sdiff_eq, hnull, add_zero]
    calc volume (S ∩ Ω)
        ≤ volume ((S ∩ (Ω ∩ A)) ∪ (S ∩ (Ω ∩ B))) :=
          hle1.trans (measure_mono fun x hx ↦ by
            rcases hx.2 with hAx | hBx
            · exact Or.inl ⟨hx.1.1, hx.1.2, hAx⟩
            · exact Or.inr ⟨hx.1.1, hx.1.2, hBx⟩)
      _ ≤ volume (S ∩ (Ω ∩ A)) + volume (S ∩ (Ω ∩ B)) := measure_union_le _ _
  let K : E → E → ℝ≥0∞ := fun x y ↦
    ‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s)
  have hK_m : Measurable (fun z : E × E ↦ K z.1 z.2) :=
    ((((hu'_m.comp_measurable measurable_fst).sub
      (hu'_m.comp_measurable measurable_snd)).eNorm).pow_const p).div
      (((measurable_fst.sub measurable_snd).eNorm).pow_const _)
  have hIA : Measurable (fun x : E ↦ ∫⁻ y in Ω ∩ A, K x y ∂volume) :=
    hK_m.lintegral_prod_right' (ν := volume.restrict (Ω ∩ A))
  have hinner (x : E) :
      ∫⁻ y in Ω, K x y ∂volume ≤
        ∫⁻ y in Ω ∩ A, K x y ∂volume + ∫⁻ y in Ω ∩ B, K x y ∂volume :=
    (lintegral_mono' hle_meas le_rfl).trans_eq (lintegral_add_measure _ _ _)
  calc gagliardoVecEnergy p s Ω u'
      ≤ ∫⁻ x in Ω, (∫⁻ y in Ω ∩ A, K x y ∂volume + ∫⁻ y in Ω ∩ B, K x y ∂volume) ∂volume :=
        lintegral_mono hinner
    _ ≤ ∫⁻ x in Ω ∩ A, (∫⁻ y in Ω ∩ A, K x y ∂volume + ∫⁻ y in Ω ∩ B, K x y ∂volume) ∂volume +
          ∫⁻ x in Ω ∩ B, (∫⁻ y in Ω ∩ A, K x y ∂volume + ∫⁻ y in Ω ∩ B, K x y ∂volume) ∂volume :=
        (lintegral_mono' hle_meas le_rfl).trans_eq (lintegral_add_measure _ _ _)
    _ = gagliardoVecEnergy p s (Ω ∩ A) u' + gagliardoVecEnergy p s (Ω ∩ B) u' +
          gagliardoVecCrossEnergy p s (Ω ∩ A) (Ω ∩ B) u' +
          gagliardoVecCrossEnergy p s (Ω ∩ B) (Ω ∩ A) u' := by
        rw [lintegral_add_left hIA, lintegral_add_left hIA]
        simp only [gagliardoVecEnergy_def, gagliardoVecCrossEnergy_def, K]
        ring

/-- Cross-energy norm bound via Tonelli factoring: for `1 ≤ p` and `u` strongly measurable
on `A` and `B`, `gagliardoVecCrossEnergy p s A B u` is bounded by
`2 ^ p * (∫_A ‖u x‖^p ∫_B ‖x-y‖^{-(d+ps)} + ∫_B ‖u y‖^p ∫_A ‖y-x‖^{-(d+ps)})`. -/
theorem gagliardoVecCrossEnergy_le_of_norm {F : Type*} [NormedAddCommGroup F] {p : ℝ} (hp : 1 ≤ p)
    (s : ℝ) {A B : Set E} {u : E → F}
    (huA : AEStronglyMeasurable u (volume.restrict A))
    (huB : AEStronglyMeasurable u (volume.restrict B)) :
    gagliardoVecCrossEnergy p s A B u ≤
      (2 : ℝ≥0∞) ^ p *
        ((∫⁻ x in A, ‖u x‖ₑ ^ p *
            (∫⁻ y in B, (‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s))⁻¹ ∂volume) ∂volume) +
         (∫⁻ y in B, ‖u y‖ₑ ^ p *
            (∫⁻ x in A, (‖y - x‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s))⁻¹ ∂volume) ∂volume)) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hc : (2 : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0 (by norm_num)
  have hAu : u =ᵐ[volume.restrict A] huA.mk u := huA.ae_eq_mk
  have hBu : u =ᵐ[volume.restrict B] huB.mk u := huB.ae_eq_mk
  have hcongr_lhs :
      gagliardoVecCrossEnergy p s A B u =
        ∫⁻ x in A, ∫⁻ y in B,
          ‖huA.mk u x - huB.mk u y‖ₑ ^ p /
            ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂volume ∂volume := by
    refine lintegral_congr_ae ?_
    filter_upwards [hAu] with x hx
    refine lintegral_congr_ae ?_
    filter_upwards [hBu] with y hy
    rw [hx, hy]
  have hcongr_1 :
      ∫⁻ x in A, ‖u x‖ₑ ^ p *
          (∫⁻ y in B, (‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s))⁻¹ ∂volume) ∂volume =
      ∫⁻ x in A, ‖huA.mk u x‖ₑ ^ p *
          (∫⁻ y in B, (‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s))⁻¹ ∂volume) ∂volume := by
    refine lintegral_congr_ae ?_
    filter_upwards [hAu] with x hx; rw [hx]
  have hcongr_2 :
      ∫⁻ y in B, ‖u y‖ₑ ^ p *
          (∫⁻ x in A, (‖y - x‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s))⁻¹ ∂volume) ∂volume =
      ∫⁻ y in B, ‖huB.mk u y‖ₑ ^ p *
          (∫⁻ x in A, (‖y - x‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s))⁻¹ ∂volume) ∂volume := by
    refine lintegral_congr_ae ?_
    filter_upwards [hBu] with y hy; rw [hy]
  rw [hcongr_lhs, hcongr_1, hcongr_2]
  generalize hu1 : huA.mk u = u1
  generalize hu2 : huB.mk u = u2
  have hu1_m : StronglyMeasurable u1 := hu1 ▸ huA.stronglyMeasurable_mk
  have hu2_m : StronglyMeasurable u2 := hu2 ▸ huB.stronglyMeasurable_mk
  let d : ℝ := (Module.finrank ℝ E : ℝ) + p * s
  have hM1 : Measurable (fun z : E × E ↦ ‖u1 z.1‖ₑ ^ p * (‖z.1 - z.2‖ₑ ^ d)⁻¹) :=
    ((hu1_m.comp_measurable measurable_fst).eNorm.pow_const p).mul
      (((measurable_fst.sub measurable_snd).eNorm.pow_const d).inv)
  have hM2 : Measurable (fun z : E × E ↦ ‖u2 z.2‖ₑ ^ p * (‖z.1 - z.2‖ₑ ^ d)⁻¹) :=
    ((hu2_m.comp_measurable measurable_snd).eNorm.pow_const p).mul
      (((measurable_fst.sub measurable_snd).eNorm.pow_const d).inv)
  have hpt : ∀ x y : E,
      ‖u1 x - u2 y‖ₑ ^ p / ‖x - y‖ₑ ^ d ≤
        (2 : ℝ≥0∞) ^ p *
          (‖u1 x‖ₑ ^ p * (‖x - y‖ₑ ^ d)⁻¹ + ‖u2 y‖ₑ ^ p * (‖x - y‖ₑ ^ d)⁻¹) := fun x y ↦ by
    have hpow : ‖u1 x - u2 y‖ₑ ^ p ≤ (2 : ℝ≥0∞) ^ p * (‖u1 x‖ₑ ^ p + ‖u2 y‖ₑ ^ p) := by
      simpa [sub_eq_add_neg, eNorm_neg] using enorm_add_rpow_le_vec hp0 (u1 x) (-u2 y)
    rw [div_eq_mul_inv]
    exact (mul_le_mul_left hpow _).trans_eq (by rw [mul_assoc, add_mul])
  calc ∫⁻ x in A, ∫⁻ y in B, ‖u1 x - u2 y‖ₑ ^ p / ‖x - y‖ₑ ^ d ∂volume ∂volume
      ≤ ∫⁻ x in A, ∫⁻ y in B, (2 : ℝ≥0∞) ^ p *
          (‖u1 x‖ₑ ^ p * (‖x - y‖ₑ ^ d)⁻¹ + ‖u2 y‖ₑ ^ p * (‖x - y‖ₑ ^ d)⁻¹) ∂volume ∂volume :=
        lintegral_mono fun x ↦ lintegral_mono fun y ↦ hpt x y
    _ = (2 : ℝ≥0∞) ^ p *
          ((∫⁻ x in A, ∫⁻ y in B, ‖u1 x‖ₑ ^ p * (‖x - y‖ₑ ^ d)⁻¹ ∂volume ∂volume) +
           (∫⁻ x in A, ∫⁻ y in B, ‖u2 y‖ₑ ^ p * (‖x - y‖ₑ ^ d)⁻¹ ∂volume ∂volume)) := by
        have h_x (x : E) :
            (∫⁻ y in B, (2 : ℝ≥0∞) ^ p *
              (‖u1 x‖ₑ ^ p * (‖x - y‖ₑ ^ d)⁻¹ + ‖u2 y‖ₑ ^ p * (‖x - y‖ₑ ^ d)⁻¹) ∂volume) =
            (2 : ℝ≥0∞) ^ p *
              ((∫⁻ y in B, ‖u1 x‖ₑ ^ p * (‖x - y‖ₑ ^ d)⁻¹ ∂volume) +
               (∫⁻ y in B, ‖u2 y‖ₑ ^ p * (‖x - y‖ₑ ^ d)⁻¹ ∂volume)) := by
          have hm_inner : Measurable (fun y : E ↦ ‖u1 x‖ₑ ^ p * (‖x - y‖ₑ ^ d)⁻¹) :=
            measurable_const.mul (((measurable_const.sub measurable_id).eNorm.pow_const d).inv)
          rw [lintegral_const_mul' _ _ hc, lintegral_add_left hm_inner]
        simp_rw [h_x]
        have hm_outer : Measurable (fun x : E ↦
            ∫⁻ y in B, ‖u1 x‖ₑ ^ p * (‖x - y‖ₑ ^ d)⁻¹ ∂volume) :=
          hM1.lintegral_prod_right' (ν := volume.restrict B)
        rw [lintegral_const_mul' _ _ hc, lintegral_add_left hm_outer]
    _ = (2 : ℝ≥0∞) ^ p *
          ((∫⁻ x in A, ‖u1 x‖ₑ ^ p * (∫⁻ y in B, (‖x - y‖ₑ ^ d)⁻¹ ∂volume) ∂volume) +
           (∫⁻ y in B, ‖u2 y‖ₑ ^ p * (∫⁻ x in A, (‖y - x‖ₑ ^ d)⁻¹ ∂volume) ∂volume)) := by
        congr 2
        · refine lintegral_congr fun x ↦ ?_
          exact lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0 eNorm_lt_top.ne)
        · rw [lintegral_lintegral_swap hM2.aemeasurable]
          refine lintegral_congr fun y ↦ ?_
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0 eNorm_lt_top.ne)]
          congr 1
          exact lintegral_congr fun x ↦ by rw [eNorm_sub_rev]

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

/-- Lower-exponent inheritance for `gagliardoVecEnergy`: if `u ∈ L^p(Ω)` (`1 ≤ p`), `0 < s₁ ≤ s₂`,
and `gagliardoVecEnergy p s₂ Ω u < ∞`, then `gagliardoVecEnergy p s₁ Ω u < ∞`. -/
theorem gagliardoVecEnergy_of_exponent_le {F : Type*} [NormedAddCommGroup F]
    {p s₁ s₂ : ℝ} (hp : 1 ≤ p) (hs₁ : 0 < s₁) (hs : s₁ ≤ s₂) {Ω : Set E} {u : E → F}
    (hu_lp : MemLp u (ENNReal.ofReal p) (volume.restrict Ω))
    (hu_fin : gagliardoVecEnergy p s₂ Ω u ≠ ⊤) :
    gagliardoVecEnergy p s₁ Ω u ≠ ⊤ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hp0 : 0 < p := zero_lt_one.trans_le hp
    have hpt : ∀ x y : E,
        ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s₁) = 0 := fun x y ↦ by
      rw [Subsingleton.elim x y, sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hp0,
        ENNReal.zero_div]
    rw [gagliardoVecEnergy_def]
    simp_rw [hpt, lintegral_zero]
    exact ENNReal.zero_ne_top
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp0_enn : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hu_eq : u =ᵐ[volume.restrict Ω] hu_lp.aestronglyMeasurable.mk u :=
    hu_lp.aestronglyMeasurable.ae_eq_mk
  rw [gagliardoVecEnergy_congr_ae hu_eq]
  have hu_fin' : gagliardoVecEnergy p s₂ Ω (hu_lp.aestronglyMeasurable.mk u) ≠ ⊤ := by
    rwa [← gagliardoVecEnergy_congr_ae hu_eq]
  have hu_lp' : MemLp (hu_lp.aestronglyMeasurable.mk u) (ENNReal.ofReal p) (volume.restrict Ω) :=
    hu_lp.ae_eq hu_eq
  generalize hu' : hu_lp.aestronglyMeasurable.mk u = u' at *
  have hu'_m : StronglyMeasurable u' := hu' ▸ hu_lp.aestronglyMeasurable.stronglyMeasurable_mk
  set d₁ : ℝ := (Module.finrank ℝ E : ℝ) + p * s₁
  set d₂ : ℝ := (Module.finrank ℝ E : ℝ) + p * s₂
  have hd₁₂ : d₁ ≤ d₂ := by dsimp [d₁, d₂]; gcongr
  have hc : (2 : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le (by norm_num)
  have hpt (x y : E) :
      ‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ d₁ ≤
        (closedBall x 1).indicator (fun z ↦ ‖u' x - u' z‖ₑ ^ p / ‖x - z‖ₑ ^ d₂) y +
        (closedBall x 1)ᶜ.indicator
          (fun z ↦ (2 : ℝ≥0∞) ^ p * ((‖u' x‖ₑ ^ p + ‖u' z‖ₑ ^ p) * (‖x - z‖ₑ ^ d₁)⁻¹)) y := by
    by_cases hy : y ∈ closedBall x 1
    · rw [indicator_of_mem hy, indicator_of_notMem (Set.notMem_compl_iff.mpr hy), add_zero]
      by_cases hxy : x = y
      · subst hxy
        simp [ENNReal.zero_rpow_of_pos hp0]
      · have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        have hnorm_le : ‖x - y‖ ≤ 1 := by
          simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hy
        refine ENNReal.div_le_div le_rfl ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hnorm_pos,
          ENNReal.ofReal_rpow_of_pos hnorm_pos]
        exact ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow_of_exponent_ge hnorm_pos hnorm_le hd₁₂)
    · rw [indicator_of_notMem hy, indicator_of_mem (mem_compl hy), zero_add, div_eq_mul_inv]
      have hpow : ‖u' x - u' y‖ₑ ^ p ≤ (2 : ℝ≥0∞) ^ p * (‖u' x‖ₑ ^ p + ‖u' y‖ₑ ^ p) := by
        simpa [sub_eq_add_neg, eNorm_neg] using enorm_add_rpow_le_vec hp0.le (u' x) (-u' y)
      exact (mul_le_mul_left hpow _).trans_eq (by rw [mul_assoc])
  have hfar_int_bd (x : E) :
      ∫⁻ z in (closedBall x 1)ᶜ, (‖x - z‖ₑ ^ d₁)⁻¹ ∂volume =
        ∫⁻ h in (closedBall (0 : E) 1)ᶜ, ‖h‖ₑ ^ (-d₁) ∂volume := by
    have hsub : (closedBall x 1)ᶜ = (fun h : E ↦ x - h) '' (closedBall (0 : E) 1)ᶜ := by
      ext z
      simp only [mem_compl_iff, mem_closedBall, mem_image, dist_eq_norm]
      exact ⟨fun hz ↦ ⟨x - z, by simpa [norm_sub_rev] using hz, sub_sub_cancel x z⟩,
        fun ⟨h, hh, hhz⟩ ↦ by subst hhz; simpa [sub_sub_cancel_left, norm_neg] using hh⟩
    have hmp : MeasurePreserving (fun h : E ↦ x - h) volume volume :=
      (volume : Measure E).measurePreserving_sub_left x
    have hemb : MeasurableEmbedding (fun h : E ↦ x - h) :=
      (Homeomorph.subLeft x).measurableEmbedding
    rw [hsub, ← hmp.setLIntegral_comp_emb hemb]
    refine lintegral_congr fun h ↦ ?_
    simp [ENNReal.rpow_neg]
  set C_far : ℝ≥0∞ := ∫⁻ h in (closedBall (0 : E) 1)ᶜ, ‖h‖ₑ ^ (-d₁) ∂volume
  have hC_far_lt : C_far < ⊤ :=
    setLIntegral_compl_closedBall_enorm_rpow_lt_top (mul_pos hp0 hs₁) zero_lt_one
  have hu_norm_lt : ∫⁻ x in Ω, ‖u' x‖ₑ ^ p ∂volume < ⊤ := by
    have hv := hu_lp'.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0_enn ENNReal.ofReal_ne_top
        hu'_m.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le] at hv
    exact lt_top_iff_ne_top.mpr fun htop ↦ by
      rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0)] at hv
      exact lt_irrefl ⊤ hv
  have houter_far1 :
      ∫⁻ x in Ω, ∫⁻ z in Ω ∩ (closedBall x 1)ᶜ, ‖u' x‖ₑ ^ p * (‖x - z‖ₑ ^ d₁)⁻¹ ∂volume ∂volume ≤
        C_far * ∫⁻ x in Ω, ‖u' x‖ₑ ^ p ∂volume := by
    calc ∫⁻ x in Ω, ∫⁻ z in Ω ∩ (closedBall x 1)ᶜ, ‖u' x‖ₑ ^ p * (‖x - z‖ₑ ^ d₁)⁻¹ ∂volume ∂volume
        ≤ ∫⁻ x in Ω, ∫⁻ z in (closedBall x 1)ᶜ,
            ‖u' x‖ₑ ^ p * (‖x - z‖ₑ ^ d₁)⁻¹ ∂volume ∂volume :=
          lintegral_mono fun _ ↦ lintegral_mono_set inter_subset_right
      _ = ∫⁻ x in Ω, ‖u' x‖ₑ ^ p * C_far ∂volume := by
          refine lintegral_congr fun x ↦ ?_
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le eNorm_lt_top.ne),
            hfar_int_bd x]
      _ = C_far * ∫⁻ x in Ω, ‖u' x‖ₑ ^ p ∂volume := by
          rw [lintegral_mul_const _ (hu'_m.eNorm.pow_const p), mul_comm]
  have hs_far_m : MeasurableSet {p : E × E | p.2 ∈ (closedBall p.1 1)ᶜ} := by
    simpa only [Set.mem_compl_iff, mem_closedBall, not_le] using
      (isOpen_lt (continuous_const : Continuous fun _ : E × E ↦ (1 : ℝ))
        (continuous_snd.dist continuous_fst)).measurableSet
  have houter_far2 :
      ∫⁻ x in Ω, ∫⁻ z in Ω ∩ (closedBall x 1)ᶜ, ‖u' z‖ₑ ^ p * (‖x - z‖ₑ ^ d₁)⁻¹ ∂volume ∂volume ≤
        C_far * ∫⁻ z in Ω, ‖u' z‖ₑ ^ p ∂volume := by
    let G : E → E → ℝ≥0∞ := fun x z ↦
      if z ∈ (closedBall x 1)ᶜ then ‖u' z‖ₑ ^ p * (‖x - z‖ₑ ^ d₁)⁻¹ else 0
    have hGm : Measurable (fun p : E × E ↦ G p.1 p.2) :=
      Measurable.ite hs_far_m (((hu'_m.comp_measurable measurable_snd).eNorm.pow_const p).mul
        (((measurable_fst.sub measurable_snd).eNorm.pow_const d₁).inv)) measurable_const
    have h1 (x : E) :
        ∫⁻ z in Ω ∩ (closedBall x 1)ᶜ, ‖u' z‖ₑ ^ p * (‖x - z‖ₑ ^ d₁)⁻¹ ∂volume =
          ∫⁻ z in Ω, G x z ∂volume := by
      rw [inter_comm Ω _, ← setLIntegral_indicator isClosed_closedBall.measurableSet.compl]
      exact lintegral_congr fun z ↦ by simp only [Set.indicator_apply, G]
    simp_rw [h1]
    rw [lintegral_lintegral_swap hGm.aemeasurable]
    refine (lintegral_mono fun z ↦ ?_).trans_eq (by
      rw [lintegral_mul_const _ (hu'_m.eNorm.pow_const p), mul_comm])
    calc ∫⁻ x in Ω, G x z ∂volume
        ≤ ∫⁻ x : E, G x z ∂volume := setLIntegral_le_lintegral _ _
      _ = ∫⁻ x in (closedBall z 1)ᶜ, ‖u' z‖ₑ ^ p * (‖z - x‖ₑ ^ d₁)⁻¹ ∂volume := by
          rw [← lintegral_indicator isClosed_closedBall.measurableSet.compl]
          refine lintegral_congr fun x ↦ ?_
          by_cases hx : x ∈ (closedBall z 1)ᶜ
          · have hx' : z ∈ (closedBall x 1)ᶜ := by simpa [mem_closedBall, dist_comm] using hx
            rw [indicator_of_mem hx]; simp only [G, hx', ↓reduceIte, eNorm_sub_rev]
          · have hx' : z ∉ (closedBall x 1)ᶜ := by simpa [mem_closedBall, dist_comm] using hx
            rw [indicator_of_notMem hx]; simp only [G, hx', ↓reduceIte]
      _ = ‖u' z‖ₑ ^ p * C_far := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le eNorm_lt_top.ne),
            hfar_int_bd z]
  have houter_far :
      ∫⁻ x in Ω, ∫⁻ z in Ω, (closedBall x 1)ᶜ.indicator
          (fun y ↦ (2 : ℝ≥0∞) ^ p * ((‖u' x‖ₑ ^ p + ‖u' y‖ₑ ^ p) * (‖x - y‖ₑ ^ d₁)⁻¹)) z
          ∂volume ∂volume ≤
        (2 : ℝ≥0∞) ^ p * (2 * (C_far * ∫⁻ x in Ω, ‖u' x‖ₑ ^ p ∂volume)) := by
    have hsplit_inner (x : E) :
        (∫⁻ z in Ω, (closedBall x 1)ᶜ.indicator
            (fun y ↦ (2 : ℝ≥0∞) ^ p * ((‖u' x‖ₑ ^ p + ‖u' y‖ₑ ^ p) * (‖x - y‖ₑ ^ d₁)⁻¹)) z
            ∂volume) =
        (2 : ℝ≥0∞) ^ p *
          ((∫⁻ z in Ω ∩ (closedBall x 1)ᶜ, ‖u' x‖ₑ ^ p * (‖x - z‖ₑ ^ d₁)⁻¹ ∂volume) +
           (∫⁻ z in Ω ∩ (closedBall x 1)ᶜ, ‖u' z‖ₑ ^ p * (‖x - z‖ₑ ^ d₁)⁻¹ ∂volume)) := by
      have h_eq :
          ∫⁻ z in Ω, (closedBall x 1)ᶜ.indicator
              (fun y ↦ (2 : ℝ≥0∞) ^ p * ((‖u' x‖ₑ ^ p + ‖u' y‖ₑ ^ p) * (‖x - y‖ₑ ^ d₁)⁻¹)) z
              ∂volume =
          ∫⁻ z in Ω ∩ (closedBall x 1)ᶜ,
            (2 : ℝ≥0∞) ^ p * ((‖u' x‖ₑ ^ p + ‖u' z‖ₑ ^ p) * (‖x - z‖ₑ ^ d₁)⁻¹) ∂volume := by
        rw [inter_comm Ω _, ← setLIntegral_indicator isClosed_closedBall.measurableSet.compl]
      rw [h_eq, lintegral_const_mul' _ _ hc]
      congr 1
      simp_rw [add_mul]
      have hm_term : Measurable (fun z : E ↦ ‖u' x‖ₑ ^ p * (‖x - z‖ₑ ^ d₁)⁻¹) :=
        measurable_const.mul (((measurable_const.sub measurable_id).eNorm.pow_const d₁).inv)
      exact lintegral_add_left hm_term _
    simp_rw [hsplit_inner]
    rw [lintegral_const_mul' _ _ hc]
    refine mul_le_mul_right ?_ _
    have hm1 : Measurable (fun x : E ↦
        ∫⁻ z in Ω ∩ (closedBall x 1)ᶜ, ‖u' x‖ₑ ^ p * (‖x - z‖ₑ ^ d₁)⁻¹ ∂volume) := by
      have hrewrite (x : E) :
          (∫⁻ z in Ω ∩ (closedBall x 1)ᶜ, ‖u' x‖ₑ ^ p * (‖x - z‖ₑ ^ d₁)⁻¹ ∂volume) =
          ∫⁻ z in Ω, (if z ∈ (closedBall x 1)ᶜ then ‖u' x‖ₑ ^ p * (‖x - z‖ₑ ^ d₁)⁻¹ else 0)
            ∂volume := by
        rw [inter_comm Ω _, ← setLIntegral_indicator isClosed_closedBall.measurableSet.compl]
        exact lintegral_congr fun z ↦ by simp only [Set.indicator_apply]
      simp_rw [hrewrite]
      exact Measurable.lintegral_prod_right' (ν := volume.restrict Ω)
        (Measurable.ite hs_far_m (((hu'_m.comp_measurable measurable_fst).eNorm.pow_const p).mul
          (((measurable_fst.sub measurable_snd).eNorm.pow_const d₁).inv)) measurable_const)
    rw [lintegral_add_left hm1]
    exact (add_le_add houter_far1 houter_far2).trans_eq (two_mul _).symm
  have hM_near : Measurable (fun x : E ↦ ∫⁻ y in Ω,
      (closedBall x 1).indicator (fun z ↦ ‖u' x - u' z‖ₑ ^ p / ‖x - z‖ₑ ^ d₂) y ∂volume) := by
    have hs_m : MeasurableSet {p : E × E | p.2 ∈ closedBall p.1 1} := by
      simpa only [mem_closedBall] using
        (isClosed_le (continuous_snd.dist continuous_fst)
          (continuous_const : Continuous fun _ : E × E ↦ (1 : ℝ))).measurableSet
    exact Measurable.lintegral_prod_right' (ν := volume.restrict Ω)
      (Measurable.ite hs_m ((((hu'_m.comp_measurable measurable_fst).sub
        (hu'_m.comp_measurable measurable_snd)).eNorm.pow_const p).div
        (((measurable_fst.sub measurable_snd).eNorm).pow_const d₂)) measurable_const)
  have houter_near :
      ∫⁻ x in Ω, ∫⁻ y in Ω, (closedBall x 1).indicator
          (fun z ↦ ‖u' x - u' z‖ₑ ^ p / ‖x - z‖ₑ ^ d₂) y ∂volume ∂volume ≤
        gagliardoVecEnergy p s₂ Ω u' := by
    rw [gagliardoVecEnergy_def]
    refine lintegral_mono fun x ↦ lintegral_mono fun y ↦ ?_
    dsimp only [d₂]
    exact indicator_le_self _ _ y
  have hsum :
      gagliardoVecEnergy p s₁ Ω u' ≤
        gagliardoVecEnergy p s₂ Ω u' +
          (2 : ℝ≥0∞) ^ p * (2 * (C_far * ∫⁻ x in Ω, ‖u' x‖ₑ ^ p ∂volume)) := by
    calc gagliardoVecEnergy p s₁ Ω u'
        ≤ ∫⁻ x in Ω,
            ((∫⁻ y in Ω, (closedBall x 1).indicator
                (fun z ↦ ‖u' x - u' z‖ₑ ^ p / ‖x - z‖ₑ ^ d₂) y ∂volume) +
             (∫⁻ y in Ω, (closedBall x 1)ᶜ.indicator
                (fun z ↦ (2 : ℝ≥0∞) ^ p * ((‖u' x‖ₑ ^ p + ‖u' z‖ₑ ^ p) * (‖x - z‖ₑ ^ d₁)⁻¹))
                y ∂volume)) ∂volume := by
          refine lintegral_mono fun x ↦ (lintegral_mono (hpt x)).trans_eq ?_
          exact lintegral_add_left (Measurable.indicator
            (((stronglyMeasurable_const.sub hu'_m).eNorm.pow_const p).div
              ((measurable_const.sub measurable_id).eNorm.pow_const d₂))
            isClosed_closedBall.measurableSet) _
      _ = (∫⁻ x in Ω, ∫⁻ y in Ω, (closedBall x 1).indicator
                (fun z ↦ ‖u' x - u' z‖ₑ ^ p / ‖x - z‖ₑ ^ d₂) y ∂volume ∂volume) +
            (∫⁻ x in Ω, ∫⁻ y in Ω, (closedBall x 1)ᶜ.indicator
                (fun z ↦ (2 : ℝ≥0∞) ^ p * ((‖u' x‖ₑ ^ p + ‖u' z‖ₑ ^ p) * (‖x - z‖ₑ ^ d₁)⁻¹))
                y ∂volume ∂volume) := lintegral_add_left hM_near _
      _ ≤ gagliardoVecEnergy p s₂ Ω u' +
            (2 : ℝ≥0∞) ^ p * (2 * (C_far * ∫⁻ x in Ω, ‖u' x‖ₑ ^ p ∂volume)) :=
          add_le_add houter_near houter_far
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hu_fin', ENNReal.mul_ne_top hc
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top hC_far_lt.ne hu_norm_lt.ne))⟩) hsum

end VectorGagliardo

end MeasureTheory
end
