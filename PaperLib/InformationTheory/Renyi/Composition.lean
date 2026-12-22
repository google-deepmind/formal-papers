/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.InformationTheory.Renyi.Divergence
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Gaussian
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.RadonNikodym

/-!
# Adaptive Rényi Divergence Composition and RDP-to-DP Conversion

This module proves adaptive Markov-kernel composition (`compProd`) for Hellinger integrals and
supercritical Rényi divergences $D_q$ ($q > 1$), together with the Mironov (2017) conversion from
Rényi divergence bounds to $(\varepsilon, \delta)$-approximate indistinguishability
(`InformationTheory.IsApproxIndistinguishable`), plus Gaussian non-vacuity and sharpness witnesses.

## Main declarations

* `InformationTheory.hellingerIntegral_compProd_le`: adaptive composition upper bound
  $H_q(\mu \otimes \kappa \Vert \nu \otimes \eta) \le C \cdot H_q(\mu \Vert \nu)$ for $q > 1$.
* `InformationTheory.renyiDiv_compProd_le`: adaptive Rényi divergence composition
  $D_q(\mu \otimes \kappa \Vert \nu \otimes \eta) \le D_q(\mu \Vert \nu) + c$ for $q > 1$.
* `InformationTheory.measureReal_le_exp_mul_add_of_renyiDiv`: one-sided event bound
  $P(E) \le e^\varepsilon Q(E) + \delta$ from $D_q(P \Vert Q) \le \bar{\varepsilon}$ ($q > 1$).
* `InformationTheory.isApproxIndistinguishable_of_renyiDiv`,
  `InformationTheory.isApproxIndistinguishable_of_renyiDiv_half`: symmetric conversion from Rényi
  divergence bounds at order $q > 1$ to `IsApproxIndistinguishable`.
* `InformationTheory.isApproxIndistinguishable_gaussianReal_of_renyiDiv_witness`,
  `InformationTheory.not_isApproxIndistinguishable_gaussianReal_zero_delta`: positive and negative
  Gaussian witnesses showing that $\delta = 0$ fails even when all finite-order Rényi divergences
  are bounded.

## References

* Egor Shulgin, Sarit Khirirat, Peter Richtárik, *Smoothed Normalization for Efficient
  Distributed Private Optimization*, arXiv:2502.13482 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Adaptive composition of Hellinger integrals and Rényi divergences -/

section AdaptiveComposition

private lemma nonempty_of_isProbabilityMeasure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] : Nonempty X := by
  by_contra h
  rw [not_nonempty_iff] at h
  have huniv : μ Set.univ = 1 := measure_univ
  rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at huniv
  exact zero_ne_one huniv

private lemma ereal_exp_coe_mul_ennreal (a : ℝ) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    EReal.exp ((a : EReal) * (c : EReal)) = ENNReal.ofReal (Real.exp (a * c.toReal)) := by
  have hcoe : (c : EReal) = ((c.toReal : ℝ) : EReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hc]
    rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
  rw [hcoe, ← EReal.coe_mul, EReal.exp_coe]

private lemma ae_ac_of_hellingerIntegral_lt_top {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {κ η : Kernel X Y} {q : ℝ} (hq : 1 < q) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hκ : ∀ᵐ x ∂μ, hellingerIntegral q (κ x) (η x) ≤ C) :
    ∀ᵐ x ∂μ, κ x ≪ η x := by
  filter_upwards [hκ] with x hx
  by_contra hnot
  rw [hellingerIntegral_of_one_lt_of_not_ac hq hnot, top_le_iff] at hx
  exact hC hx

private lemma absolutelyContinuous_of_hellingerIntegral_lt_top {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} {q : ℝ} (hq : 1 < q) (hfin : hellingerIntegral q μ ν ≠ ∞) :
    μ ≪ ν := by
  by_contra hnot
  rw [hellingerIntegral_of_one_lt_of_not_ac hq hnot] at hfin
  exact hfin rfl

/-- **Adaptive composition of Hellinger integrals ($q > 1$)**: for probability measures $\mu, \nu$
on $X$ and Markov kernels $\kappa, \eta$ from $X$ to $Y$ with `CountableOrCountablyGenerated X Y`,
if $H_q(\kappa(x) \Vert \eta(x)) \le C$ for every $x \in X$, then
$H_q(\mu \otimes \kappa \Vert \nu \otimes \eta) \le H_q(\mu \Vert \nu) \cdot C$. -/
theorem hellingerIntegral_compProd_le' {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated X Y]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {κ η : Kernel X Y} [IsMarkovKernel κ] [IsMarkovKernel η]
    {q : ℝ} (hq : 1 < q) {C : ℝ≥0∞}
    (hκ : ∀ x : X, hellingerIntegral q (κ x) (η x) ≤ C) :
    hellingerIntegral q (μ ⊗ₘ κ) (ν ⊗ₘ η) ≤ hellingerIntegral q μ ν * C := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  by_cases hC : C = ∞
  · subst hC
    have h1le : 1 ≤ hellingerIntegral q μ ν := one_le_hellingerIntegral hq
    have hne0 : hellingerIntegral q μ ν ≠ 0 := (zero_lt_one.trans_le h1le).ne'
    rw [ENNReal.mul_top hne0]
    exact le_top
  by_cases hμν : μ ≪ ν
  · have hκη : ∀ᵐ x ∂μ, κ x ≪ η x :=
      ae_ac_of_hellingerIntegral_lt_top hq hC (ae_of_all μ hκ)
    have hac : μ ⊗ₘ κ ≪ ν ⊗ₘ η := hμν.compProd hκη
    have hκη_ν : ∀ x : X, κ x ≪ η x := fun x ↦ by
      have hx := hκ x
      by_contra hnot
      rw [hellingerIntegral_of_one_lt_of_not_ac hq hnot, top_le_iff] at hx
      exact hC hx
    rw [hellingerIntegral_of_one_lt_of_ac hq hac, hellingerIntegral_of_one_lt_of_ac hq hμν]
    have hrn := ProbabilityTheory.rnDeriv_measure_compProd μ ν κ η
    have hcongr : ∫⁻ p, (μ ⊗ₘ κ).rnDeriv (ν ⊗ₘ η) p ^ q ∂(ν ⊗ₘ η) =
        ∫⁻ p, μ.rnDeriv ν p.1 ^ q * κ.rnDeriv η p.1 p.2 ^ q ∂(ν ⊗ₘ η) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hrn] with p hp
      rw [hp, ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
    rw [hcongr]
    have hmeas : Measurable fun p : X × Y ↦
        μ.rnDeriv ν p.1 ^ q * κ.rnDeriv η p.1 p.2 ^ q :=
      ((Measure.measurable_rnDeriv μ ν).comp measurable_fst |>.pow_const q).mul
        ((Kernel.measurable_rnDeriv κ η).pow_const q)
    rw [Measure.lintegral_compProd hmeas]
    have hinner : ∀ x : X,
        ∫⁻ y : Y, μ.rnDeriv ν x ^ q * κ.rnDeriv η x y ^ q ∂η x ≤
          μ.rnDeriv ν x ^ q * C := fun x ↦ by
      rw [lintegral_const_mul _ ((Kernel.measurable_rnDeriv κ η).of_uncurry_left.pow_const q)]
      refine mul_le_mul_right ?_ _
      have hkx := hκ x
      rw [hellingerIntegral_of_one_lt_of_ac hq (hκη_ν x)] at hkx
      refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hkx
      filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := x)] with y hy
      rw [hy]
    calc
      ∫⁻ x : X, ∫⁻ y : Y, μ.rnDeriv ν x ^ q * κ.rnDeriv η x y ^ q ∂η x ∂ν
          ≤ ∫⁻ x : X, μ.rnDeriv ν x ^ q * C ∂ν := lintegral_mono hinner
      _ = (∫⁻ x : X, μ.rnDeriv ν x ^ q ∂ν) * C :=
        lintegral_mul_const C ((Measure.measurable_rnDeriv μ ν).pow_const q)
  · have hnot : ¬ μ ⊗ₘ κ ≪ ν ⊗ₘ η := fun hac ↦
      hμν (Measure.absolutelyContinuous_of_compProd hac)
    have hC0 : C ≠ 0 := by
      obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
      have h1 := one_le_hellingerIntegral (μ := κ x₀) (ν := η x₀) hq
      exact (zero_lt_one.trans_le (h1.trans (hκ x₀))).ne'
    rw [hellingerIntegral_of_one_lt_of_not_ac hq hnot,
      hellingerIntegral_of_one_lt_of_not_ac hq hμν, ENNReal.top_mul hC0]

/-- **Adaptive composition of supercritical Rényi divergences ($q > 1$)**: for probability measures
$\mu, \nu$ on $X$ and Markov kernels $\kappa, \eta$ from $X$ to $Y$ with
`CountableOrCountablyGenerated X Y`, if $D_q(\kappa(x) \Vert \eta(x)) \le c$ for every $x \in X$,
then $D_q(\mu \otimes \kappa \Vert \nu \otimes \eta) \le D_q(\mu \Vert \nu) + c$. -/
theorem renyiDiv_compProd_le' {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated X Y]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {κ η : Kernel X Y} [IsMarkovKernel κ] [IsMarkovKernel η]
    {q : ℝ} (hq : 1 < q) {c : ℝ≥0∞}
    (hκ : ∀ x : X, renyiDiv (ENNReal.ofReal q) (κ x) (η x) ≤ c) :
    renyiDiv (ENNReal.ofReal q) (μ ⊗ₘ κ) (ν ⊗ₘ η) ≤
      renyiDiv (ENNReal.ofReal q) μ ν + c := by
  by_cases hc : c = ∞
  · subst hc; simp
  by_cases hμ : renyiDiv (ENNReal.ofReal q) μ ν = ∞
  · simp [hμ]
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq0_enn : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hq1_enn : ENNReal.ofReal q ≠ 1 := fun h ↦
    hq.ne' (by simpa [hq0.le] using congrArg ENNReal.toReal h)
  have hq_toReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq
  have hμ_exp := exp_mul_renyiDiv (μ := μ) (ν := ν) hq0_enn hq1_enn ENNReal.ofReal_ne_top
  rw [hq_toReal] at hμ_exp
  let C : ℝ≥0∞ := EReal.exp (((q - 1 : ℝ) : EReal) * (c : EReal))
  have hκ_H : ∀ x : X, hellingerIntegral q (κ x) (η x) ≤ C := fun x ↦ by
    have hx := exp_mul_renyiDiv (μ := κ x) (ν := η x) hq0_enn hq1_enn ENNReal.ofReal_ne_top
    rw [hq_toReal] at hx
    rw [← hx]
    refine EReal.exp_monotone (mul_le_mul_of_nonneg_left ?_ (EReal.coe_nonneg.2 hq1_pos.le))
    exact EReal.coe_ennreal_le_coe_ennreal_iff.2 (hκ x)
  have hcomp := hellingerIntegral_compProd_le' (μ := μ) (ν := ν) (κ := κ) (η := η) hq hκ_H
  have hcomp_exp :=
    exp_mul_renyiDiv (μ := μ ⊗ₘ κ) (ν := ν ⊗ₘ η) hq0_enn hq1_enn ENNReal.ofReal_ne_top
  rw [hq_toReal] at hcomp_exp
  have hC_eq : C = ENNReal.ofReal (Real.exp ((q - 1) * c.toReal)) :=
    ereal_exp_coe_mul_ennreal (q - 1) hc
  have hμ_eq : EReal.exp (((q - 1 : ℝ) : EReal) * (renyiDiv (ENNReal.ofReal q) μ ν : EReal)) =
      ENNReal.ofReal (Real.exp ((q - 1) * (renyiDiv (ENNReal.ofReal q) μ ν).toReal)) :=
    ereal_exp_coe_mul_ennreal (q - 1) hμ
  have hsum_fin : renyiDiv (ENNReal.ofReal q) μ ν + c ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hμ, hc⟩
  have hsum_eq : EReal.exp (((q - 1 : ℝ) : EReal) *
        ((renyiDiv (ENNReal.ofReal q) μ ν + c : ℝ≥0∞) : EReal)) =
      ENNReal.ofReal (Real.exp ((q - 1) * (renyiDiv (ENNReal.ofReal q) μ ν + c).toReal)) :=
    ereal_exp_coe_mul_ennreal (q - 1) hsum_fin
  have hrhs_eq : hellingerIntegral q μ ν * C =
      EReal.exp (((q - 1 : ℝ) : EReal) *
        ((renyiDiv (ENNReal.ofReal q) μ ν + c : ℝ≥0∞) : EReal)) := by
    rw [← hμ_exp, hμ_eq, hC_eq, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
      show (q - 1) * (renyiDiv (ENNReal.ofReal q) μ ν).toReal + (q - 1) * c.toReal =
        (q - 1) * ((renyiDiv (ENNReal.ofReal q) μ ν).toReal + c.toReal) by ring,
      ← ENNReal.toReal_add hμ hc, ← hsum_eq]
  rw [← hcomp_exp, hrhs_eq] at hcomp
  have hlog := ENNReal.log_monotone hcomp
  rw [EReal.log_exp, EReal.log_exp] at hlog
  have hinv_pos : (0 : ℝ) < (q - 1)⁻¹ := inv_pos.mpr hq1_pos
  have hdiv := mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.2 hinv_pos.le)
  rw [← mul_assoc, ← mul_assoc, ← EReal.coe_mul,
    inv_mul_cancel₀ hq1_pos.ne', EReal.coe_one, one_mul, one_mul,
    EReal.coe_ennreal_le_coe_ennreal_iff] at hdiv
  exact hdiv

end AdaptiveComposition

/-! ### Conversion from Rényi divergence to approximate differential privacy -/

section RDPToDP

/-- **One-sided Rényi-to-approximate-DP conversion**: if probability measures $P, Q$ on $X$
satisfy $D_q(P \Vert Q) \le \bar{\varepsilon}$ for some $q > 1$ and $\bar{\varepsilon} \ge 0$,
then for every $\delta > 0$, $\varepsilon \ge \bar{\varepsilon} + \frac{\log(1/\delta)}{q - 1}$,
and subset $E \subseteq X$, we have $P(E) \le e^\varepsilon Q(E) + \delta$. -/
theorem measureReal_le_exp_mul_add_of_renyiDiv {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {q εbar ε δ : ℝ} (hq : 1 < q) (hεbar : 0 ≤ εbar) (hδ : 0 < δ)
    (hR : renyiDiv (ENNReal.ofReal q) P Q ≤ ENNReal.ofReal εbar)
    (hε : εbar + Real.log (1 / δ) / (q - 1) ≤ ε)
    (E : Set X) :
    P.real E ≤ Real.exp ε * Q.real E + δ := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq0_enn : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hq1_enn : ENNReal.ofReal q ≠ 1 := fun h ↦
    hq.ne' (by simpa [hq0.le] using congrArg ENNReal.toReal h)
  have hq_toReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq
  have hH_exp := exp_mul_renyiDiv (μ := P) (ν := Q) hq0_enn hq1_enn ENNReal.ofReal_ne_top
  rw [hq_toReal] at hH_exp
  have hH_le : hellingerIntegral q P Q ≤ ENNReal.ofReal (Real.exp ((q - 1) * εbar)) := by
    rw [← hH_exp]
    have hmul : (((q - 1 : ℝ) : EReal) * (renyiDiv (ENNReal.ofReal q) P Q : EReal)) ≤
        (((q - 1) * εbar : ℝ) : EReal) := by
      rw [EReal.coe_mul]
      refine mul_le_mul_of_nonneg_left ?_ (EReal.coe_nonneg.2 hq1_pos.le)
      have hcoe := EReal.coe_ennreal_le_coe_ennreal_iff.2 hR
      rwa [EReal.coe_ennreal_ofReal, max_eq_left hεbar] at hcoe
    have hexp := EReal.exp_monotone hmul
    rwa [EReal.exp_coe] at hexp
  have hH_ne_top : hellingerIntegral q P Q ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hH_le
  have hPQ : P ≪ Q := absolutelyContinuous_of_hellingerIntegral_lt_top hq hH_ne_top
  rw [hellingerIntegral_of_one_lt_of_ac hq hPQ] at hH_le
  let t : ℝ≥0∞ := ENNReal.ofReal (Real.exp ε)
  let A : Set X := {x : X | P.rnDeriv Q x ≤ t}
  have hA : MeasurableSet A := measurableSet_le (Measure.measurable_rnDeriv P Q) measurable_const
  have hgood : P (E ∩ A) ≤ t * Q E := by
    rw [← Measure.setLIntegral_rnDeriv hPQ]
    calc
      ∫⁻ x in E ∩ A, P.rnDeriv Q x ∂Q
          ≤ ∫⁻ _ in E ∩ A, t ∂Q := setLIntegral_mono_ae aemeasurable_const
            (ae_of_all Q fun x hx ↦ hx.2)
      _ = t * Q (E ∩ A) := by rw [setLIntegral_const, mul_comm]
      _ ≤ t * Q E := mul_le_mul_right (measure_mono Set.inter_subset_left) t
  have ht_pos : 0 < t := ENNReal.ofReal_pos.mpr (Real.exp_pos ε)
  have ht_ne_top : t ≠ ∞ := ENNReal.ofReal_ne_top
  have htail_eq : t ^ (q - 1) * P Aᶜ = ∫⁻ x in Aᶜ, t ^ (q - 1) * P.rnDeriv Q x ∂Q := by
    rw [← Measure.setLIntegral_rnDeriv hPQ,
      ← lintegral_const_mul _ (Measure.measurable_rnDeriv P Q)]
  have htail_le : t ^ (q - 1) * P Aᶜ ≤ ENNReal.ofReal (Real.exp ((q - 1) * εbar)) := by
    rw [htail_eq]
    calc
      ∫⁻ x in Aᶜ, t ^ (q - 1) * P.rnDeriv Q x ∂Q
          ≤ ∫⁻ x in Aᶜ, P.rnDeriv Q x ^ q ∂Q := by
            refine setLIntegral_mono_ae ((Measure.measurable_rnDeriv P Q).pow_const q).aemeasurable
              (ae_of_all Q fun x hx ↦ ?_)
            have hlt : t < P.rnDeriv Q x := lt_of_not_ge (by simpa [A] using hx)
            have hrp : t ^ (q - 1) ≤ P.rnDeriv Q x ^ (q - 1) :=
              ENNReal.rpow_le_rpow hlt.le hq1_pos.le
            have hmul := mul_le_mul_left hrp (P.rnDeriv Q x)
            rcases eq_or_ne (P.rnDeriv Q x) ∞ with htop | hnt
            · rw [htop, ENNReal.top_rpow_of_pos hq0]
              exact le_top
            · have hpos_rn : P.rnDeriv Q x ≠ 0 := (ht_pos.trans hlt).ne'
              have hpow : P.rnDeriv Q x ^ (q - 1) * P.rnDeriv Q x = P.rnDeriv Q x ^ q := by
                nth_rw 2 [← ENNReal.rpow_one (P.rnDeriv Q x)]
                rw [← ENNReal.rpow_add _ _ hpos_rn hnt, sub_add_cancel]
              rwa [hpow] at hmul
      _ ≤ ∫⁻ x, P.rnDeriv Q x ^ q ∂Q := setLIntegral_le_lintegral _ _
      _ ≤ ENNReal.ofReal (Real.exp ((q - 1) * εbar)) := hH_le
  have htpow_eq : t ^ (q - 1) = ENNReal.ofReal (Real.exp ((q - 1) * ε)) := by
    dsimp [t]
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos ε), ← Real.exp_mul, mul_comm ε (q - 1)]
  have hbad : P Aᶜ ≤ ENNReal.ofReal δ := by
    rw [htpow_eq] at htail_le
    have hexp_pos : 0 < ENNReal.ofReal (Real.exp ((q - 1) * ε)) :=
      ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    have hle_div : P Aᶜ ≤ ENNReal.ofReal (Real.exp ((q - 1) * εbar)) /
        ENNReal.ofReal (Real.exp ((q - 1) * ε)) := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl hexp_pos.ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact htail_le
    refine hle_div.trans ?_
    rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsub : (q - 1) * εbar - (q - 1) * ε ≤ -Real.log (1 / δ) := by
      have h1 : (q - 1) * (εbar - ε) ≤ (q - 1) * (-Real.log (1 / δ) / (q - 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ hq1_pos.le
        rw [neg_div]
        linarith
      have h2 : (q - 1) * (-Real.log (1 / δ) / (q - 1)) = -Real.log (1 / δ) := by
        field_simp [hq1_pos.ne']
      linarith
    calc
      Real.exp ((q - 1) * εbar - (q - 1) * ε) ≤ Real.exp (-Real.log (1 / δ)) :=
        Real.exp_le_exp.mpr hsub
      _ = δ := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ]
  have hE_split : P E ≤ P (E ∩ A) + P Aᶜ := by
    calc
      P E ≤ P ((E ∩ A) ∪ Aᶜ) := measure_mono fun x hx ↦ by
        by_cases hxA : x ∈ A
        · exact Or.inl ⟨hx, hxA⟩
        · exact Or.inr hxA
      _ ≤ P (E ∩ A) + P Aᶜ := measure_union_le _ _
  have hE_enn : P E ≤ t * Q E + ENNReal.ofReal δ :=
    hE_split.trans (add_le_add hgood hbad)
  have hrhs_fin : t * Q E + ENNReal.ofReal δ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ht_ne_top (measure_ne_top Q E), ENNReal.ofReal_ne_top⟩
  have hreal := ENNReal.toReal_mono hrhs_fin hE_enn
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ht_ne_top (measure_ne_top Q E)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg ε), ENNReal.toReal_ofReal hδ.le]
    at hreal
  exact hreal

/-- **Symmetric Mironov (2017) RDP-to-$(\varepsilon, \delta)$-indistinguishability conversion**: if
probability measures $P, Q$ satisfy $D_q(P \Vert Q) \le \bar{\varepsilon}$ and
$D_q(Q \Vert P) \le \bar{\varepsilon}$ for some $q > 1$ and $\bar{\varepsilon} \ge 0$, then for
every $\delta > 0$, $P \approx_{\bar{\varepsilon} + \log(1/\delta)/(q - 1), \delta} Q$. -/
theorem isApproxIndistinguishable_of_renyiDiv {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {q εbar δ : ℝ} (hq : 1 < q) (hεbar : 0 ≤ εbar) (hδ : 0 < δ)
    (hPQ : renyiDiv (ENNReal.ofReal q) P Q ≤ ENNReal.ofReal εbar)
    (hQP : renyiDiv (ENNReal.ofReal q) Q P ≤ ENNReal.ofReal εbar) :
    IsApproxIndistinguishable (εbar + Real.log (1 / δ) / (q - 1)) δ P Q := by
  rw [isApproxIndistinguishable_iff_forall]
  intro E _
  rw [approxIndistinguishableReal_iff]
  refine ⟨measureReal_le_exp_mul_add_of_renyiDiv hq hεbar hδ hPQ le_rfl E,
    measureReal_le_exp_mul_add_of_renyiDiv hq hεbar hδ hQP le_rfl E⟩

/-- **Balanced-order RDP-to-$(\varepsilon, \delta)$-indistinguishability conversion**: for
$\varepsilon > 0$ and $\delta \in (0, 1)$, setting
$q = 1 + \frac{2\log(1/\delta)}{\varepsilon} > 1$, if probability measures $P, Q$ satisfy
$D_q(P \Vert Q) \le \varepsilon / 2$ and $D_q(Q \Vert P) \le \varepsilon / 2$, then
$P \approx_{\varepsilon, \delta} Q$. -/
theorem isApproxIndistinguishable_of_renyiDiv_half {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hPQ : renyiDiv (ENNReal.ofReal (1 + 2 * Real.log (1 / δ) / ε)) P Q ≤
      ENNReal.ofReal (ε / 2))
    (hQP : renyiDiv (ENNReal.ofReal (1 + 2 * Real.log (1 / δ) / ε)) Q P ≤
      ENNReal.ofReal (ε / 2)) :
    IsApproxIndistinguishable ε δ P Q := by
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
  let q : ℝ := 1 + 2 * Real.log (1 / δ) / ε
  have hq : 1 < q := by dsimp [q]; linarith [div_pos (mul_pos zero_lt_two hlog_pos) hε]
  have hInd := isApproxIndistinguishable_of_renyiDiv hq (half_pos hε).le hδ0 hPQ hQP
  have heq : ε / 2 + Real.log (1 / δ) / (q - 1) = ε := by
    have hq1 : q - 1 = 2 * Real.log (1 / δ) / ε := by dsimp [q]; ring
    rw [hq1]
    field_simp [hε.ne', hlog_pos.ne']
    ring
  rwa [heq] at hInd

end RDPToDP

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Positive Gaussian witness**: `gaussianReal 0 1` and `gaussianReal 1 1` satisfy
`IsApproxIndistinguishable 2 (1 / 2) (gaussianReal 0 1) (gaussianReal 1 1)`, verified via the
balanced-order Rényi conversion. -/
theorem isApproxIndistinguishable_gaussianReal_of_renyiDiv_witness :
    IsApproxIndistinguishable 2 (1 / 2) (gaussianReal 0 1) (gaussianReal 1 1) := by
  have hδ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hδ1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hlog_pos : 0 < Real.log (1 / (1 / 2 : ℝ)) := Real.log_pos (by norm_num)
  let q : ℝ := 1 + 2 * Real.log (1 / (1 / 2 : ℝ)) / 2
  have hq : 1 < q := by dsimp [q]; linarith
  have h0q : 0 < q := zero_lt_one.trans hq
  have hlog_le : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    calc
      Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log zero_lt_two h2e
      _ = 1 := Real.log_exp 1
  have hq_le : q ≤ 2 := by
    dsimp [q]
    have h12 : (1 / (1 / 2 : ℝ)) = 2 := by norm_num
    rw [h12]
    linarith
  have hPQ : renyiDiv (ENNReal.ofReal q) (gaussianReal 0 1) (gaussianReal 1 1) ≤
      ENNReal.ofReal (2 / 2) := by
    rw [renyiDiv_gaussianReal_same_var 0 1 one_ne_zero h0q]
    refine ENNReal.ofReal_le_ofReal ?_
    norm_num
    linarith
  have hQP : renyiDiv (ENNReal.ofReal q) (gaussianReal 1 1) (gaussianReal 0 1) ≤
      ENNReal.ofReal (2 / 2) := by
    rw [renyiDiv_gaussianReal_same_var 1 0 one_ne_zero h0q]
    refine ENNReal.ofReal_le_ofReal ?_
    norm_num
    linarith
  exact isApproxIndistinguishable_of_renyiDiv_half zero_lt_two hδ0 hδ1 hPQ hQP

/-- **Negative sharpness witness**: even though `gaussianReal 0 1` and `gaussianReal 1 1` have
finite Rényi divergence at every order $q > 0$, they fail `(ε, 0)`-pure indistinguishability for
every `ε : ℝ`, showing that the $\delta > 0$ additive slack in RDP-to-DP conversion is essential. -/
theorem not_isApproxIndistinguishable_gaussianReal_zero_delta (ε : ℝ) :
    ¬ IsApproxIndistinguishable ε 0 (gaussianReal 0 1) (gaussianReal 1 1) := by
  intro hInd
  let a : ℝ := max ε 0 + 1
  let E : Set ℝ := Set.Icc a (a + 1)
  have hE : MeasurableSet E := measurableSet_Icc
  have hbound : (gaussianReal 1 1).real E ≤ Real.exp ε * (gaussianReal 0 1).real E := by
    have := (hInd.approxIndistinguishableReal hE).2
    simpa [add_zero] using this
  have hreal_eq (m : ℝ) :
      (gaussianReal m 1).real E = ∫ x in E, gaussianPDFReal m 1 x := by
    rw [measureReal_def, gaussianReal_of_var_ne_zero m one_ne_zero,
      withDensity_apply _ hE]
    have hpdf : ∫⁻ x in E, gaussianPDF m 1 x ∂volume =
        ∫⁻ x in E, ENNReal.ofReal (gaussianPDFReal m 1 x) ∂volume := by
      refine setLIntegral_congr_fun hE fun x _ ↦ ?_
      simp [gaussianPDF_def]
    rw [hpdf, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_gaussianPDFReal m 1).integrableOn
      (ae_of_all _ fun x ↦ gaussianPDFReal_nonneg m 1 x)]
    exact ENNReal.toReal_ofReal
      (setIntegral_nonneg hE fun x _ ↦ gaussianPDFReal_nonneg m 1 x)
  have hP1 : (gaussianReal 1 1).real E = ∫ x in E, gaussianPDFReal 1 1 x := hreal_eq 1
  have hP0 : (gaussianReal 0 1).real E = ∫ x in E, gaussianPDFReal 0 1 x := hreal_eq 0
  have hdiff : ∀ x ∈ E,
      Real.exp (ε + 1 / 2) * gaussianPDFReal 0 1 x ≤ gaussianPDFReal 1 1 x := by
    intro x hx
    have hxa : a ≤ x := hx.1
    have hx_ge : ε + 1 / 2 ≤ x - 1 / 2 := by
      have : max ε 0 + 1 ≤ x := hxa
      linarith [le_max_left ε 0]
    rw [gaussianPDFReal, gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one]
    have hcoeff : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    have hexp : Real.exp (ε + 1 / 2) * Real.exp (-(x - 0) ^ 2 / 2) ≤
        Real.exp (-(x - 1) ^ 2 / 2) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith
    calc
      Real.exp (ε + 1 / 2) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x - 0) ^ 2 / 2))
          = (Real.sqrt (2 * Real.pi))⁻¹ *
              (Real.exp (ε + 1 / 2) * Real.exp (-(x - 0) ^ 2 / 2)) := by ring
      _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x - 1) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hexp hcoeff
  have hlow : ∀ x ∈ E, gaussianPDFReal 0 1 (a + 1) ≤ gaussianPDFReal 0 1 x := by
    intro x hx
    have ha0 : 0 ≤ a := by dsimp [a]; linarith [le_max_right ε 0]
    have hx_nonneg : 0 ≤ x := ha0.trans hx.1
    have hsq : x ^ 2 ≤ (a + 1) ^ 2 :=
      pow_le_pow_left₀ hx_nonneg hx.2 2
    rw [gaussianPDFReal, gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have hpos0 : 0 < (gaussianReal 0 1).real E := by
    have hc_pos : 0 < gaussianPDFReal 0 1 (a + 1) :=
      gaussianPDFReal_pos 0 1 (a + 1) one_ne_zero
    have hvol : volume.real E = 1 := by
      simp [E, measureReal_def]
    have hconst : ∫ _x in E, gaussianPDFReal 0 1 (a + 1) ∂volume =
        gaussianPDFReal 0 1 (a + 1) := by
      rw [setIntegral_const, smul_eq_mul, hvol, one_mul]
    have hint_le : ∫ _x in E, gaussianPDFReal 0 1 (a + 1) ∂volume ≤
        ∫ x in E, gaussianPDFReal 0 1 x :=
      setIntegral_mono_on continuousOn_const.integrableOn_Icc
        (integrable_gaussianPDFReal 0 1).integrableOn hE hlow
    rw [hP0]
    linarith
  have hle_int : Real.exp (ε + 1 / 2) * (gaussianReal 0 1).real E ≤
      (gaussianReal 1 1).real E := by
    rw [hP0, hP1, ← integral_const_mul]
    exact setIntegral_mono_on ((integrable_gaussianPDFReal 0 1).integrableOn.const_mul _)
      (integrable_gaussianPDFReal 1 1).integrableOn hE hdiff
  have hstrict : Real.exp ε < Real.exp (ε + 1 / 2) := Real.exp_lt_exp.mpr (by linarith)
  linarith [mul_lt_mul_of_pos_right hstrict hpos0]

end Witnesses

end InformationTheory
