/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Push

/-!
# Fourier Representation of the Two-Dimensional Lattice Potential Kernel

On the two-dimensional integer square lattice `ℤ × ℤ`, the recurrent potential kernel `A(p)` of
the five-point discrete negative Laplacian is given by the iterated Fourier integral
`(2π)⁻² ∫_{-π}^{π} ∫_{-π}^{π} (1 - cos(p.1 ξ + p.2 η)) / (4 - 2 cos ξ - 2 cos η) dη dξ`
(McCrea and Whipple 1940; Stöhr 1950; Duffin 1953; Spitzer 1976).

## Main definitions

* `PaperLib.NumericalAnalysis.latticeSymbol`: the five-point Fourier symbol
  `σ(ξ, η) = 4 - 2 cos ξ - 2 cos η`.
* `PaperLib.NumericalAnalysis.latticePotentialIntegrand`: the bounded Fourier integrand
  `(1 - cos(p.1 ξ + p.2 η)) / σ(ξ, η)` (`0` at `(0, 0)`).
* `PaperLib.NumericalAnalysis.latticePotentialKernel`: the two-dimensional lattice potential
  kernel `A : ℤ × ℤ → ℝ`.

## Main results

* `PaperLib.NumericalAnalysis.four_div_pi_sq_mul_le_latticeSymbol`: quadratic coercivity
  `(4 / π ^ 2) * (ξ ^ 2 + η ^ 2) ≤ latticeSymbol ξ η` on `[-π, π]²`.
* `PaperLib.NumericalAnalysis.latticePotentialIntegrand_nonneg`,
  `PaperLib.NumericalAnalysis.latticePotentialIntegrand_le`: nonnegativity and global bound
  `latticePotentialIntegrand p ξ η ≤ (π ^ 2 / 4) * (p.1 ^ 2 + p.2 ^ 2)` on `[-π, π]²`.
* `PaperLib.NumericalAnalysis.latticePotentialKernel_zero`,
  `PaperLib.NumericalAnalysis.latticePotentialKernel_nonneg`,
  `PaperLib.NumericalAnalysis.latticePotentialKernel_swap`,
  `PaperLib.NumericalAnalysis.latticePotentialKernel_neg_fst`,
  `PaperLib.NumericalAnalysis.latticePotentialKernel_neg_snd`,
  `PaperLib.NumericalAnalysis.latticePotentialKernel_one_zero`,
  `PaperLib.NumericalAnalysis.latticePotentialKernel_fivePoint_eq`: normalization, symmetries,
  exact axial value `1 / 4`, and the fundamental-solution PDE `-δ_{p, (0, 0)}`.
* `PaperLib.NumericalAnalysis.abs_latticePotentialKernel_sub_le`: uniform `ℓ¹` Lipschitz estimate
  `|A(p) - A(q)| ≤ (π ^ 2 / 8) * (|p.1 - q.1| + |p.2 - q.2|)`.
* `PaperLib.NumericalAnalysis.tendsto_latticePotentialKernel_add_fst_sub`,
  `PaperLib.NumericalAnalysis.tendsto_latticePotentialKernel_add_snd_sub`: first differences vanish
  at infinity along `Filter.cofinite`.

## References

* W. H. McCrea and F. J. W. Whipple, *Random paths in two and three dimensions*, Proc. Roy. Soc.
  Edinburgh **60** (1940), 281–298.
* A. Stöhr, *Über einige lineare partielle Differenzengleichungen mit konstanten Koeffizienten III*,
  Math. Nachr. **3** (1950), 330–357.
* R. J. Duffin, *Discrete potential theory*, Duke Math. J. **20** (1953), 233–251.
* F. Spitzer, *Principles of Random Walk*, 2nd ed., Springer, 1976, ISBN 978-0-387-95154-6.
* Akif Ibragimov, Ernest Zakirov, Ilya Indrupskiy, Daniil Anikeev, *Fundamentals in Peaceman
  Model for Well-Block radius For Non-Linear Flows Near Well*, arXiv:2203.10140 (2022) (source
  licensed under CC BY 4.0).

## Tags

lattice potential kernel, discrete Laplacian, Fourier integral, Riemann-Lebesgue lemma, random walk
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Real

namespace PaperLib.NumericalAnalysis

/-! ### 1. Five-Point Lattice Fourier Symbol and Integrand Bounds -/

/-- Five-point square-lattice Fourier symbol `σ(ξ, η) = 4 - 2 cos ξ - 2 cos η`. -/
@[expose]
def latticeSymbol (ξ η : ℝ) : ℝ :=
  4 - 2 * Real.cos ξ - 2 * Real.cos η

/-- Bounded Fourier integrand for the two-dimensional lattice potential kernel (`0` at `(0, 0)`). -/
@[expose]
def latticePotentialIntegrand (p : ℤ × ℤ) (ξ η : ℝ) : ℝ :=
  if ξ = 0 ∧ η = 0 then 0
  else (1 - Real.cos ((p.1 : ℝ) * ξ + (p.2 : ℝ) * η)) / latticeSymbol ξ η

/-- Two-dimensional square-lattice potential kernel `A : ℤ × ℤ → ℝ`. -/
@[expose]
def latticePotentialKernel (p : ℤ × ℤ) : ℝ :=
  (2 * Real.pi)⁻¹ ^ 2 *
    ∫ ξ in -Real.pi..Real.pi, ∫ η in -Real.pi..Real.pi, latticePotentialIntegrand p ξ η

private lemma one_sub_cos_eq_two_sin_sq (θ : ℝ) :
    1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
  have h1 : Real.cos θ = Real.cos (2 * (θ / 2)) := by ring_nf
  rw [h1, Real.cos_two_mul]
  linarith [Real.sin_sq_add_cos_sq (θ / 2)]

private lemma one_sub_cos_nonneg (θ : ℝ) : 0 ≤ 1 - Real.cos θ := by
  rw [one_sub_cos_eq_two_sin_sq]
  positivity

private lemma one_sub_cos_le_half_sq (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  rw [one_sub_cos_eq_two_sin_sq]
  have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  linarith

private lemma two_div_pi_sq_mul_le_one_sub_cos {ξ : ℝ} (hξ : ξ ∈ Icc (-Real.pi) Real.pi) :
    (2 / Real.pi ^ 2) * ξ ^ 2 ≤ 1 - Real.cos ξ := by
  rw [one_sub_cos_eq_two_sin_sq]
  have habs_le : |ξ| / 2 ≤ Real.pi / 2 := by
    have : |ξ| ≤ Real.pi := abs_le.mpr hξ
    linarith
  have hjordan : (2 / Real.pi) * (|ξ| / 2) ≤ Real.sin (|ξ| / 2) :=
    Real.mul_le_sin (by positivity) habs_le
  have hsin_sq : Real.sin (|ξ| / 2) ^ 2 = Real.sin (ξ / 2) ^ 2 := by
    rcases le_or_gt 0 ξ with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_neg h0, neg_div, Real.sin_neg, neg_sq]
  have hsq : ((2 / Real.pi) * (|ξ| / 2)) ^ 2 ≤ Real.sin (ξ / 2) ^ 2 := by
    rw [← hsin_sq]
    exact pow_le_pow_left₀ (by positivity) hjordan 2
  have hlhs : 2 * ((2 / Real.pi) * (|ξ| / 2)) ^ 2 = (2 / Real.pi ^ 2) * ξ ^ 2 := by
    have : |ξ| ^ 2 = ξ ^ 2 := sq_abs ξ
    calc 2 * ((2 / Real.pi) * (|ξ| / 2)) ^ 2
        = (2 / Real.pi ^ 2) * |ξ| ^ 2 := by field_simp
      _ = (2 / Real.pi ^ 2) * ξ ^ 2 := by rw [this]
  linarith

/-- Quadratic coercivity of `latticeSymbol` on `[-π, π] × [-π, π]`. -/
theorem four_div_pi_sq_mul_le_latticeSymbol {ξ η : ℝ}
    (hξ : ξ ∈ Icc (-Real.pi) Real.pi) (hη : η ∈ Icc (-Real.pi) Real.pi) :
    (4 / Real.pi ^ 2) * (ξ ^ 2 + η ^ 2) ≤ latticeSymbol ξ η := by
  have h1 := two_div_pi_sq_mul_le_one_sub_cos hξ
  have h2 := two_div_pi_sq_mul_le_one_sub_cos hη
  have hsym : latticeSymbol ξ η = 2 * (1 - Real.cos ξ) + 2 * (1 - Real.cos η) := by
    simp only [latticeSymbol]; ring
  rw [hsym]
  calc (4 / Real.pi ^ 2) * (ξ ^ 2 + η ^ 2)
      = 2 * ((2 / Real.pi ^ 2) * ξ ^ 2) + 2 * ((2 / Real.pi ^ 2) * η ^ 2) := by ring
    _ ≤ 2 * (1 - Real.cos ξ) + 2 * (1 - Real.cos η) := by linarith

private lemma latticeSymbol_nonneg (ξ η : ℝ) : 0 ≤ latticeSymbol ξ η := by
  have : latticeSymbol ξ η = 2 * (1 - Real.cos ξ) + 2 * (1 - Real.cos η) := by
    simp only [latticeSymbol]; ring
  rw [this]
  linarith [one_sub_cos_nonneg ξ, one_sub_cos_nonneg η]

private lemma latticeSymbol_pos_of_ne_zero {ξ η : ℝ}
    (hξ : ξ ∈ Icc (-Real.pi) Real.pi) (hη : η ∈ Icc (-Real.pi) Real.pi)
    (hne : ¬ (ξ = 0 ∧ η = 0)) : 0 < latticeSymbol ξ η := by
  have hsq_pos : 0 < ξ ^ 2 + η ^ 2 := by
    by_contra hle
    have h1 : ξ = 0 := by nlinarith [sq_nonneg ξ, sq_nonneg η]
    have h2 : η = 0 := by nlinarith [sq_nonneg ξ, sq_nonneg η]
    exact hne ⟨h1, h2⟩
  exact lt_of_lt_of_le (by positivity) (four_div_pi_sq_mul_le_latticeSymbol hξ hη)

/-- Nonnegativity of `latticePotentialIntegrand` everywhere on `ℝ²`. -/
theorem latticePotentialIntegrand_nonneg (p : ℤ × ℤ) (ξ η : ℝ) :
    0 ≤ latticePotentialIntegrand p ξ η := by
  unfold latticePotentialIntegrand
  split_ifs
  · exact le_rfl
  · exact div_nonneg (one_sub_cos_nonneg _) (latticeSymbol_nonneg ξ η)

/-- Global upper bound `(π ^ 2 / 4) * (p.1 ^ 2 + p.2 ^ 2)` on `latticePotentialIntegrand p` over
`[-π, π] × [-π, π]`. -/
theorem latticePotentialIntegrand_le (p : ℤ × ℤ) {ξ η : ℝ}
    (hξ : ξ ∈ Icc (-Real.pi) Real.pi) (hη : η ∈ Icc (-Real.pi) Real.pi) :
    latticePotentialIntegrand p ξ η ≤
      (Real.pi ^ 2 / 4) * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
  unfold latticePotentialIntegrand
  split_ifs with h0
  · positivity
  · have hden_pos : 0 < latticeSymbol ξ η := latticeSymbol_pos_of_ne_zero hξ hη h0
    have hden_ge := four_div_pi_sq_mul_le_latticeSymbol hξ hη
    have hcs : ((p.1 : ℝ) * ξ + (p.2 : ℝ) * η) ^ 2 ≤
        2 * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * (ξ ^ 2 + η ^ 2) := by
      nlinarith [sq_nonneg ((p.1 : ℝ) * η - (p.2 : ℝ) * ξ),
        sq_nonneg ((p.1 : ℝ) * ξ), sq_nonneg ((p.2 : ℝ) * η)]
    have hnum_le : 1 - Real.cos ((p.1 : ℝ) * ξ + (p.2 : ℝ) * η) ≤
        ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * (ξ ^ 2 + η ^ 2) := by
      linarith [one_sub_cos_le_half_sq ((p.1 : ℝ) * ξ + (p.2 : ℝ) * η)]
    rw [div_le_iff₀ hden_pos]
    calc 1 - Real.cos ((p.1 : ℝ) * ξ + (p.2 : ℝ) * η)
        ≤ ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * (ξ ^ 2 + η ^ 2) := hnum_le
      _ = ((Real.pi ^ 2 / 4) * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) *
            ((4 / Real.pi ^ 2) * (ξ ^ 2 + η ^ 2)) := by
            have : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
            field_simp
      _ ≤ ((Real.pi ^ 2 / 4) * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) * latticeSymbol ξ η :=
            mul_le_mul_of_nonneg_left hden_ge (by positivity)

/-! ### 2. Product Integrability, Fubini Swap, and Interval Integrability -/

private lemma uIcc_neg_pi_pi : uIcc (-Real.pi) Real.pi = Icc (-Real.pi) Real.pi :=
  uIcc_of_le (by linarith [Real.pi_pos])

private lemma measurable_latticePotentialIntegrand_prod (p : ℤ × ℤ) :
    Measurable fun x : ℝ × ℝ ↦ latticePotentialIntegrand p x.1 x.2 := by
  have heq : (fun x : ℝ × ℝ ↦ latticePotentialIntegrand p x.1 x.2) =
      fun x : ℝ × ℝ ↦ if x = (0, 0) then 0
        else (1 - Real.cos ((p.1 : ℝ) * x.1 + (p.2 : ℝ) * x.2)) / latticeSymbol x.1 x.2 := by
    ext ⟨ξ, η⟩
    simp [latticePotentialIntegrand, Prod.ext_iff]
  rw [heq]
  refine Measurable.ite (measurableSet_singleton (0, 0)) measurable_const ?_
  unfold latticeSymbol
  fun_prop

private lemma integrable_latticePotentialIntegrand_prod (p : ℤ × ℤ) :
    Integrable (fun x : ℝ × ℝ ↦ latticePotentialIntegrand p x.1 x.2)
      ((volume.restrict (Ioc (-Real.pi) Real.pi)).prod
        (volume.restrict (Ioc (-Real.pi) Real.pi))) := by
  let I : Set ℝ := Ioc (-Real.pi) Real.pi
  let M : ℝ := (Real.pi ^ 2 / 4) * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)
  rw [MeasureTheory.Measure.prod_restrict]
  have hfin : (volume.prod volume) (I ×ˢ I) < ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
  refine Integrable.mono' (integrableOn_const (C := M) (hs := hfin.ne))
    (measurable_latticePotentialIntegrand_prod p).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with ⟨ξ, η⟩ ⟨hξ, hη⟩
  rw [Real.norm_of_nonneg (latticePotentialIntegrand_nonneg p ξ η)]
  exact latticePotentialIntegrand_le p (Ioc_subset_Icc_self hξ) (Ioc_subset_Icc_self hη)

private lemma intervalIntegrable_inner (p : ℤ × ℤ) {ξ : ℝ}
    (hξ : ξ ∈ Icc (-Real.pi) Real.pi) :
    IntervalIntegrable (latticePotentialIntegrand p ξ) volume (-Real.pi) Real.pi := by
  let M : ℝ := (Real.pi ^ 2 / 4) * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)
  have hmeas : Measurable (latticePotentialIntegrand p ξ) :=
    (measurable_latticePotentialIntegrand_prod p).comp (measurable_const.prodMk measurable_id)
  refine ⟨?_, ?_⟩
  · refine Integrable.mono' (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne))
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
    rw [Real.norm_of_nonneg (latticePotentialIntegrand_nonneg p ξ η)]
    exact latticePotentialIntegrand_le p hξ (Ioc_subset_Icc_self hη)
  · rw [Ioc_eq_empty (by linarith [Real.pi_pos])]
    exact integrableOn_empty

private lemma intervalIntegrable_outer (p : ℤ × ℤ) :
    IntervalIntegrable
      (fun ξ ↦ ∫ η in -Real.pi..Real.pi, latticePotentialIntegrand p ξ η)
      volume (-Real.pi) Real.pi := by
  have hle_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  refine ⟨?_, ?_⟩
  · simp only [intervalIntegral.integral_of_le hle_pi]
    exact (integrable_latticePotentialIntegrand_prod p).integral_prod_left
  · rw [Ioc_eq_empty (by linarith [Real.pi_pos])]
    exact integrableOn_empty

private lemma intervalIntegral_swap {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {g : ℝ × ℝ → ℝ}
    (hg : Integrable g
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))) :
    (∫ x in a..b, ∫ y in c..d, g (x, y)) = ∫ y in c..d, ∫ x in a..b, g (x, y) := by
  let μa := volume.restrict (Ioc a b)
  let μc := volume.restrict (Ioc c d)
  calc (∫ x in a..b, ∫ y in c..d, g (x, y))
      = ∫ x, (∫ y, g (x, y) ∂μc) ∂μa := by
          simp [μa, μc, intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
    _ = ∫ z, g z ∂(μa.prod μc) := (MeasureTheory.integral_prod g hg).symm
    _ = ∫ y, (∫ x, g (x, y) ∂μa) ∂μc := MeasureTheory.integral_prod_symm g hg
    _ = ∫ y in c..d, ∫ x in a..b, g (x, y) := by
          simp [μa, μc, intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]

/-! ### 3. Normalization, Symmetries, and Fundamental-Solution PDE -/

/-- `latticePotentialKernel (0, 0) = 0`. -/
@[simp]
theorem latticePotentialKernel_zero : latticePotentialKernel (0, 0) = 0 := by
  have h0 : ∀ ξ η : ℝ, latticePotentialIntegrand (0, 0) ξ η = 0 := fun ξ η ↦ by
    simp [latticePotentialIntegrand]
  simp [latticePotentialKernel, h0]

/-- Nonnegativity of `latticePotentialKernel` everywhere on `ℤ × ℤ`. -/
theorem latticePotentialKernel_nonneg (p : ℤ × ℤ) : 0 ≤ latticePotentialKernel p := by
  unfold latticePotentialKernel
  refine mul_nonneg (by positivity) ?_
  refine intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun ξ _ ↦ ?_
  exact intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
    fun η _ ↦ latticePotentialIntegrand_nonneg p ξ η

/-- Negating the first lattice coordinate preserves `latticePotentialKernel`. -/
theorem latticePotentialKernel_neg_fst (p : ℤ × ℤ) :
    latticePotentialKernel (-p.1, p.2) = latticePotentialKernel p := by
  unfold latticePotentialKernel
  congr 1
  have hchg := intervalIntegral.integral_comp_neg
    (f := fun ξ ↦ ∫ η in -Real.pi..Real.pi, latticePotentialIntegrand p ξ η)
    (a := -Real.pi) (b := Real.pi)
  rw [neg_neg] at hchg
  rw [← hchg]
  refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
  refine intervalIntegral.integral_congr fun η _ ↦ ?_
  unfold latticePotentialIntegrand latticeSymbol
  have hiff : (-ξ = 0 ∧ η = 0) ↔ (ξ = 0 ∧ η = 0) := by simp
  simp only [hiff, Real.cos_neg, Int.cast_neg]
  congr 2
  ring

/-- Negating the second lattice coordinate preserves `latticePotentialKernel`. -/
theorem latticePotentialKernel_neg_snd (p : ℤ × ℤ) :
    latticePotentialKernel (p.1, -p.2) = latticePotentialKernel p := by
  unfold latticePotentialKernel
  congr 1
  refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
  have hchg := intervalIntegral.integral_comp_neg
    (f := fun η ↦ latticePotentialIntegrand p ξ η) (a := -Real.pi) (b := Real.pi)
  rw [neg_neg] at hchg
  rw [← hchg]
  refine intervalIntegral.integral_congr fun η _ ↦ ?_
  unfold latticePotentialIntegrand latticeSymbol
  have hiff : (ξ = 0 ∧ -η = 0) ↔ (ξ = 0 ∧ η = 0) := by simp
  simp only [hiff, Real.cos_neg, Int.cast_neg]
  congr 2
  ring

/-- Swapping the two lattice coordinates preserves `latticePotentialKernel`. -/
theorem latticePotentialKernel_swap (p : ℤ × ℤ) :
    latticePotentialKernel (p.2, p.1) = latticePotentialKernel p := by
  have hle_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  unfold latticePotentialKernel
  congr 1
  rw [intervalIntegral_swap hle_pi hle_pi (integrable_latticePotentialIntegrand_prod (p.2, p.1))]
  refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
  refine intervalIntegral.integral_congr fun η _ ↦ ?_
  simp only [latticePotentialIntegrand, latticeSymbol, and_comm]
  split_ifs
  · rfl
  · congr 1 <;> ring

private lemma integral_sin_int_mul (k : ℤ) :
    (∫ x in -Real.pi..Real.pi, Real.sin ((k : ℝ) * x)) = 0 := by
  have h := intervalIntegral.integral_comp_neg (f := fun x ↦ Real.sin ((k : ℝ) * x))
    (a := -Real.pi) (b := Real.pi)
  rw [neg_neg] at h
  have hodd : ∀ x : ℝ, Real.sin ((k : ℝ) * (-x)) = -Real.sin ((k : ℝ) * x) := fun x ↦ by
    rw [mul_neg, Real.sin_neg]
  simp_rw [hodd, intervalIntegral.integral_neg] at h
  linarith

private lemma integral_cos_int_mul (k : ℤ) :
    (∫ x in -Real.pi..Real.pi, Real.cos ((k : ℝ) * x)) =
      if k = 0 then 2 * Real.pi else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [intervalIntegral.integral_const, sub_neg_eq_add, two_mul]
  · simp only [hk, ↓reduceIte]
    have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hderiv : ∀ x ∈ uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t ↦ Real.sin ((k : ℝ) * t) / (k : ℝ)) (Real.cos ((k : ℝ) * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t ↦ (k : ℝ) * t) (k : ℝ) x := by
        simpa using (hasDerivAt_id x).const_mul (k : ℝ)
      have h2 : HasDerivAt (fun t ↦ Real.sin ((k : ℝ) * t))
          (Real.cos ((k : ℝ) * x) * (k : ℝ)) x :=
        (Real.hasDerivAt_sin ((k : ℝ) * x)).comp x h1
      convert h2.div_const (k : ℝ) using 1
      exact (mul_div_cancel_right₀ _ hk_ne).symm
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hsin1 : Real.sin ((k : ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi k
    simp [hsin1]

/-- **Fundamental-solution PDE** for `latticePotentialKernel` on `ℤ × ℤ`:
`4 A(p) - ∑_{|q - p|₁ = 1} A(q) = -δ_{p, (0, 0)}`. -/
theorem latticePotentialKernel_fivePoint_eq (p : ℤ × ℤ) :
    4 * latticePotentialKernel p -
      (latticePotentialKernel (p.1 + 1, p.2) + latticePotentialKernel (p.1 - 1, p.2) +
        latticePotentialKernel (p.1, p.2 + 1) + latticePotentialKernel (p.1, p.2 - 1)) =
      if p = (0, 0) then -1 else 0 := by
  have hout := intervalIntegrable_outer
  unfold latticePotentialKernel
  have hlin_out :
      4 * ((2 * Real.pi)⁻¹ ^ 2 *
        ∫ ξ in -Real.pi..Real.pi, ∫ η in -Real.pi..Real.pi, latticePotentialIntegrand p ξ η) -
      ((2 * Real.pi)⁻¹ ^ 2 *
        (∫ ξ in -Real.pi..Real.pi,
          ∫ η in -Real.pi..Real.pi, latticePotentialIntegrand (p.1 + 1, p.2) ξ η) +
       (2 * Real.pi)⁻¹ ^ 2 *
        (∫ ξ in -Real.pi..Real.pi,
          ∫ η in -Real.pi..Real.pi, latticePotentialIntegrand (p.1 - 1, p.2) ξ η) +
       (2 * Real.pi)⁻¹ ^ 2 *
        (∫ ξ in -Real.pi..Real.pi,
          ∫ η in -Real.pi..Real.pi, latticePotentialIntegrand (p.1, p.2 + 1) ξ η) +
       (2 * Real.pi)⁻¹ ^ 2 *
        (∫ ξ in -Real.pi..Real.pi,
          ∫ η in -Real.pi..Real.pi, latticePotentialIntegrand (p.1, p.2 - 1) ξ η)) =
      (2 * Real.pi)⁻¹ ^ 2 *
        ∫ ξ in -Real.pi..Real.pi,
          (4 * (∫ η in -Real.pi..Real.pi, latticePotentialIntegrand p ξ η) -
            ((∫ η in -Real.pi..Real.pi, latticePotentialIntegrand (p.1 + 1, p.2) ξ η) +
             (∫ η in -Real.pi..Real.pi, latticePotentialIntegrand (p.1 - 1, p.2) ξ η) +
             (∫ η in -Real.pi..Real.pi, latticePotentialIntegrand (p.1, p.2 + 1) ξ η) +
             (∫ η in -Real.pi..Real.pi, latticePotentialIntegrand (p.1, p.2 - 1) ξ η))) := by
    rw [intervalIntegral.integral_sub ((hout p).const_mul 4)
          ((((hout (p.1 + 1, p.2)).add (hout (p.1 - 1, p.2))).add (hout (p.1, p.2 + 1))).add
            (hout (p.1, p.2 - 1))),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add
          (((hout (p.1 + 1, p.2)).add (hout (p.1 - 1, p.2))).add (hout (p.1, p.2 + 1)))
          (hout (p.1, p.2 - 1)),
        intervalIntegral.integral_add
          ((hout (p.1 + 1, p.2)).add (hout (p.1 - 1, p.2)))
          (hout (p.1, p.2 + 1)),
        intervalIntegral.integral_add (hout (p.1 + 1, p.2)) (hout (p.1 - 1, p.2))]
    ring
  rw [hlin_out]
  have hae : ∀ᵐ ξ ∂volume, ξ ∈ uIoc (-Real.pi) Real.pi →
      4 * (∫ η in -Real.pi..Real.pi, latticePotentialIntegrand p ξ η) -
        ((∫ η in -Real.pi..Real.pi, latticePotentialIntegrand (p.1 + 1, p.2) ξ η) +
         (∫ η in -Real.pi..Real.pi, latticePotentialIntegrand (p.1 - 1, p.2) ξ η) +
         (∫ η in -Real.pi..Real.pi, latticePotentialIntegrand (p.1, p.2 + 1) ξ η) +
         (∫ η in -Real.pi..Real.pi, latticePotentialIntegrand (p.1, p.2 - 1) ξ η)) =
      ∫ η in -Real.pi..Real.pi, (-Real.cos ((p.1 : ℝ) * ξ + (p.2 : ℝ) * η)) := by
    have h0 : ({(0 : ℝ)}ᶜ : Set ℝ) ∈ ae volume :=
      compl_mem_ae_iff.mpr (measure_singleton 0)
    filter_upwards [h0] with ξ hξ0 hξ_mem
    have hξ_Icc : ξ ∈ Icc (-Real.pi) Real.pi := by
      rw [← uIcc_neg_pi_pi]; exact uIoc_subset_uIcc hξ_mem
    have hin := fun q ↦ intervalIntegrable_inner q hξ_Icc
    have hcomb_in :
        4 * (∫ η in -Real.pi..Real.pi, latticePotentialIntegrand p ξ η) -
          ((∫ η in -Real.pi..Real.pi, latticePotentialIntegrand (p.1 + 1, p.2) ξ η) +
           (∫ η in -Real.pi..Real.pi, latticePotentialIntegrand (p.1 - 1, p.2) ξ η) +
           (∫ η in -Real.pi..Real.pi, latticePotentialIntegrand (p.1, p.2 + 1) ξ η) +
           (∫ η in -Real.pi..Real.pi, latticePotentialIntegrand (p.1, p.2 - 1) ξ η)) =
        ∫ η in -Real.pi..Real.pi,
          (4 * latticePotentialIntegrand p ξ η -
            (latticePotentialIntegrand (p.1 + 1, p.2) ξ η +
             latticePotentialIntegrand (p.1 - 1, p.2) ξ η +
             latticePotentialIntegrand (p.1, p.2 + 1) ξ η +
             latticePotentialIntegrand (p.1, p.2 - 1) ξ η)) := by
      rw [intervalIntegral.integral_sub ((hin p).const_mul 4)
            ((((hin (p.1 + 1, p.2)).add (hin (p.1 - 1, p.2))).add (hin (p.1, p.2 + 1))).add
              (hin (p.1, p.2 - 1))),
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add
            (((hin (p.1 + 1, p.2)).add (hin (p.1 - 1, p.2))).add (hin (p.1, p.2 + 1)))
            (hin (p.1, p.2 - 1)),
          intervalIntegral.integral_add
            ((hin (p.1 + 1, p.2)).add (hin (p.1 - 1, p.2)))
            (hin (p.1, p.2 + 1)),
          intervalIntegral.integral_add (hin (p.1 + 1, p.2)) (hin (p.1 - 1, p.2))]
    rw [hcomb_in]
    refine intervalIntegral.integral_congr fun η hη ↦ ?_
    rw [uIcc_neg_pi_pi] at hη
    have hne : ¬ (ξ = 0 ∧ η = 0) := fun h ↦ hξ0 h.1
    have hden : latticeSymbol ξ η ≠ 0 := (latticeSymbol_pos_of_ne_zero hξ_Icc hη hne).ne'
    simp only [latticePotentialIntegrand, hne, ↓reduceIte]
    set θ : ℝ := (p.1 : ℝ) * ξ + (p.2 : ℝ) * η
    have ha1 : ((p.1 + 1 : ℤ) : ℝ) * ξ + (p.2 : ℝ) * η = θ + ξ := by push_cast; dsimp [θ]; ring
    have ha2 : ((p.1 - 1 : ℤ) : ℝ) * ξ + (p.2 : ℝ) * η = θ - ξ := by push_cast; dsimp [θ]; ring
    have hb1 : (p.1 : ℝ) * ξ + ((p.2 + 1 : ℤ) : ℝ) * η = θ + η := by push_cast; dsimp [θ]; ring
    have hb2 : (p.1 : ℝ) * ξ + ((p.2 - 1 : ℤ) : ℝ) * η = θ - η := by push_cast; dsimp [θ]; ring
    rw [ha1, ha2, hb1, hb2,
      Real.cos_add θ ξ, Real.cos_sub θ ξ, Real.cos_add θ η, Real.cos_sub θ η]
    have hcomb_div :
        4 * ((1 - Real.cos θ) / latticeSymbol ξ η) -
          ((1 - (Real.cos θ * Real.cos ξ - Real.sin θ * Real.sin ξ)) / latticeSymbol ξ η +
           (1 - (Real.cos θ * Real.cos ξ + Real.sin θ * Real.sin ξ)) / latticeSymbol ξ η +
           (1 - (Real.cos θ * Real.cos η - Real.sin θ * Real.sin η)) / latticeSymbol ξ η +
           (1 - (Real.cos θ * Real.cos η + Real.sin θ * Real.sin η)) / latticeSymbol ξ η) =
        (-Real.cos θ * latticeSymbol ξ η) / latticeSymbol ξ η := by
      unfold latticeSymbol; ring
    rw [hcomb_div, mul_div_cancel_right₀ _ hden]
  rw [intervalIntegral.integral_congr_ae hae]
  have hcos_eval :
      (∫ ξ in -Real.pi..Real.pi, ∫ η in -Real.pi..Real.pi,
        -Real.cos ((p.1 : ℝ) * ξ + (p.2 : ℝ) * η)) =
      if p = (0, 0) then -(2 * Real.pi) ^ 2 else 0 := by
    have hin_eval : ∀ ξ : ℝ,
        (∫ η in -Real.pi..Real.pi, -Real.cos ((p.1 : ℝ) * ξ + (p.2 : ℝ) * η)) =
        -Real.cos ((p.1 : ℝ) * ξ) * (if p.2 = 0 then 2 * Real.pi else 0) := fun ξ ↦ by
      have hexp : ∀ η : ℝ, -Real.cos ((p.1 : ℝ) * ξ + (p.2 : ℝ) * η) =
          (-Real.cos ((p.1 : ℝ) * ξ)) * Real.cos ((p.2 : ℝ) * η) +
          Real.sin ((p.1 : ℝ) * ξ) * Real.sin ((p.2 : ℝ) * η) := fun η ↦ by
        rw [Real.cos_add]; ring
      simp_rw [hexp]
      rw [intervalIntegral.integral_add
        ((Continuous.intervalIntegrable (by fun_prop) _ _).const_mul _)
        ((Continuous.intervalIntegrable (by fun_prop) _ _).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_cos_int_mul p.2, integral_sin_int_mul p.2, mul_zero, add_zero]
    simp_rw [hin_eval, intervalIntegral.integral_mul_const, intervalIntegral.integral_neg,
      integral_cos_int_mul p.1]
    by_cases hp1 : p.1 = 0 <;> by_cases hp2 : p.2 = 0
    · have hp0 : p = (0, 0) := Prod.ext hp1 hp2
      simp [hp0]; ring
    · have hp0 : p ≠ (0, 0) := fun h ↦ hp2 (congrArg Prod.snd h)
      simp [hp1, hp2, hp0]
    · have hp0 : p ≠ (0, 0) := fun h ↦ hp1 (congrArg Prod.fst h)
      simp [hp1, hp2, hp0]
    · have hp0 : p ≠ (0, 0) := fun h ↦ hp1 (congrArg Prod.fst h)
      simp [hp1, hp2, hp0]
  rw [hcos_eval]
  have h2pi_ne : 2 * Real.pi ≠ 0 := by positivity
  split_ifs
  · field_simp
  · simp

/-- Exact value at `(1, 0)`: `latticePotentialKernel (1, 0) = 1 / 4`. -/
theorem latticePotentialKernel_one_zero : latticePotentialKernel (1, 0) = 1 / 4 := by
  have hpde := latticePotentialKernel_fivePoint_eq (0, 0)
  simp only [zero_add, zero_sub, ↓reduceIte, latticePotentialKernel_zero, mul_zero] at hpde
  have hs1 : latticePotentialKernel (-1, 0) = latticePotentialKernel (1, 0) :=
    latticePotentialKernel_neg_fst (1, 0)
  have hs2 : latticePotentialKernel (0, 1) = latticePotentialKernel (1, 0) :=
    latticePotentialKernel_swap (1, 0)
  have hs3 : latticePotentialKernel (0, -1) = latticePotentialKernel (1, 0) := by
    rw [latticePotentialKernel_neg_snd (0, 1), hs2]
  linarith

/-! ### 4. Uniform Lattice Lipschitz Bound and Vanishing First Differences -/

private lemma integral_div_sq_add_sq {a : ℝ} (ha : 0 < a) :
    (∫ η in -Real.pi..Real.pi, a / (a ^ 2 + η ^ 2)) = 2 * Real.arctan (Real.pi / a) := by
  have hderiv : ∀ η ∈ uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun t ↦ Real.arctan (t / a)) (a / (a ^ 2 + η ^ 2)) η := by
    intro η _
    have h1 : HasDerivAt (fun t ↦ t / a) (1 / a) η := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id η).div_const a
    have h2 := h1.arctan
    convert h2 using 1
    have hpos : 0 < a ^ 2 + η ^ 2 := by positivity
    field_simp
  have hcont : ContinuousOn (fun η : ℝ ↦ a / (a ^ 2 + η ^ 2)) (uIcc (-Real.pi) Real.pi) := by
    intro η _
    exact (continuousAt_const.div (by fun_prop) (by positivity)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    neg_div, Real.arctan_neg, sub_neg_eq_add, two_mul]

private lemma abs_inner_diff_fst_le (p : ℤ × ℤ) {ξ : ℝ}
    (hξ : ξ ∈ Icc (-Real.pi) Real.pi) (hξ0 : ξ ≠ 0) :
    |∫ η in -Real.pi..Real.pi,
      (latticePotentialIntegrand (p.1 + 1, p.2) ξ η - latticePotentialIntegrand p ξ η)| ≤
      Real.pi ^ 3 / 4 := by
  have hle_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have habs_pos : 0 < |ξ| := abs_pos.mpr hξ0
  have hpt : ∀ η ∈ Icc (-Real.pi) Real.pi,
      ‖latticePotentialIntegrand (p.1 + 1, p.2) ξ η - latticePotentialIntegrand p ξ η‖ ≤
        (Real.pi ^ 2 / 4) * (|ξ| / (|ξ| ^ 2 + η ^ 2)) := by
    intro η hη
    have hne : ¬ (ξ = 0 ∧ η = 0) := fun h ↦ hξ0 h.1
    have hden_pos : 0 < latticeSymbol ξ η := latticeSymbol_pos_of_ne_zero hξ hη hne
    have hden_ge := four_div_pi_sq_mul_le_latticeSymbol hξ hη
    simp only [latticePotentialIntegrand, hne, ↓reduceIte, Real.norm_eq_abs]
    have hsub_div :
        (1 - Real.cos (((p.1 + 1 : ℤ) : ℝ) * ξ + (p.2 : ℝ) * η)) / latticeSymbol ξ η -
          (1 - Real.cos ((p.1 : ℝ) * ξ + (p.2 : ℝ) * η)) / latticeSymbol ξ η =
        (Real.cos ((p.1 : ℝ) * ξ + (p.2 : ℝ) * η) -
          Real.cos (((p.1 + 1 : ℤ) : ℝ) * ξ + (p.2 : ℝ) * η)) / latticeSymbol ξ η := by ring
    rw [hsub_div, abs_div, abs_of_pos hden_pos]
    set θ : ℝ := (p.1 : ℝ) * ξ + (p.2 : ℝ) * η
    have hcos_diff : |Real.cos θ - Real.cos (((p.1 + 1 : ℤ) : ℝ) * ξ + (p.2 : ℝ) * η)| ≤ |ξ| := by
      have ha : ((p.1 + 1 : ℤ) : ℝ) * ξ + (p.2 : ℝ) * η = θ + ξ := by push_cast; dsimp [θ]; ring
      rw [ha]
      have htrig : Real.cos θ - Real.cos (θ + ξ) =
          2 * Real.sin (θ + ξ / 2) * Real.sin (ξ / 2) := by
        have harg : Real.cos θ - Real.cos (θ + ξ) =
            Real.cos ((θ + ξ / 2) - ξ / 2) - Real.cos ((θ + ξ / 2) + ξ / 2) := by
          congr 1 <;> ring
        rw [harg, Real.cos_sub (θ + ξ / 2) (ξ / 2), Real.cos_add (θ + ξ / 2) (ξ / 2)]
        ring
      rw [htrig, abs_mul, abs_mul, abs_of_pos two_pos]
      have hs1 : |Real.sin (θ + ξ / 2)| ≤ 1 := Real.abs_sin_le_one _
      have hs2 : |Real.sin (ξ / 2)| ≤ |ξ| / 2 := by
        simpa [abs_div] using (Real.abs_sin_le_abs (x := ξ / 2))
      nlinarith [abs_nonneg (Real.sin (ξ / 2))]
    have hsq_abs : |ξ| ^ 2 = ξ ^ 2 := sq_abs ξ
    rw [hsq_abs]
    have hpos_q : 0 < (4 / Real.pi ^ 2) * (ξ ^ 2 + η ^ 2) := by
      have : 0 < ξ ^ 2 + η ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hξ0) (sq_nonneg η)
      positivity
    calc |Real.cos θ - Real.cos (((p.1 + 1 : ℤ) : ℝ) * ξ + (p.2 : ℝ) * η)| / latticeSymbol ξ η
        ≤ |ξ| / ((4 / Real.pi ^ 2) * (ξ ^ 2 + η ^ 2)) :=
          div_le_div₀ (abs_nonneg _) hcos_diff hpos_q hden_ge
      _ = (Real.pi ^ 2 / 4) * (|ξ| / (ξ ^ 2 + η ^ 2)) := by
          have : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
          field_simp
  have hmaj_int : IntervalIntegrable
      (fun η ↦ (Real.pi ^ 2 / 4) * (|ξ| / (|ξ| ^ 2 + η ^ 2))) volume (-Real.pi) Real.pi := by
    refine ContinuousOn.intervalIntegrable ?_
    intro η _
    exact (continuousAt_const.mul
      (continuousAt_const.div (by fun_prop) (by positivity))).continuousWithinAt
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le hle_pi
    (Eventually.of_forall fun η hη ↦ hpt η (Ioc_subset_Icc_self hη)) hmaj_int
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
    integral_div_sq_add_sq habs_pos] at hnorm_le
  have harctan : Real.arctan (Real.pi / |ξ|) ≤ Real.pi / 2 :=
    (Real.arctan_lt_pi_div_two _).le
  calc |∫ η in -Real.pi..Real.pi,
          (latticePotentialIntegrand (p.1 + 1, p.2) ξ η - latticePotentialIntegrand p ξ η)|
      ≤ (Real.pi ^ 2 / 4) * (2 * Real.arctan (Real.pi / |ξ|)) := hnorm_le
    _ ≤ (Real.pi ^ 2 / 4) * (2 * (Real.pi / 2)) := by gcongr
    _ = Real.pi ^ 3 / 4 := by ring

private lemma abs_latticePotentialKernel_add_fst_sub_le (p : ℤ × ℤ) :
    |latticePotentialKernel (p.1 + 1, p.2) - latticePotentialKernel p| ≤ Real.pi ^ 2 / 8 := by
  have hout1 := intervalIntegrable_outer (p.1 + 1, p.2)
  have hout2 := intervalIntegrable_outer p
  have hsub : latticePotentialKernel (p.1 + 1, p.2) - latticePotentialKernel p =
      (2 * Real.pi)⁻¹ ^ 2 * ∫ ξ in -Real.pi..Real.pi,
        ((∫ η in -Real.pi..Real.pi, latticePotentialIntegrand (p.1 + 1, p.2) ξ η) -
          (∫ η in -Real.pi..Real.pi, latticePotentialIntegrand p ξ η)) := by
    unfold latticePotentialKernel
    rw [← mul_sub, intervalIntegral.integral_sub hout1 hout2]
  rw [hsub, abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹ ^ 2)]
  have hae : ∀ᵐ ξ ∂volume, ξ ∈ Ioc (-Real.pi) Real.pi →
      ‖(∫ η in -Real.pi..Real.pi, latticePotentialIntegrand (p.1 + 1, p.2) ξ η) -
        (∫ η in -Real.pi..Real.pi, latticePotentialIntegrand p ξ η)‖ ≤ Real.pi ^ 3 / 4 := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with ξ hξ0 hξ
    have hξ_Icc : ξ ∈ Icc (-Real.pi) Real.pi := Ioc_subset_Icc_self hξ
    rw [Real.norm_eq_abs,
      ← intervalIntegral.integral_sub (intervalIntegrable_inner (p.1 + 1, p.2) hξ_Icc)
        (intervalIntegrable_inner p hξ_Icc)]
    exact abs_inner_diff_fst_le p hξ_Icc hξ0
  have hle_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hnorm_out := intervalIntegral.norm_integral_le_of_norm_le hle_pi hae intervalIntegrable_const
  rw [Real.norm_eq_abs, intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul,
    smul_eq_mul] at hnorm_out
  calc (2 * Real.pi)⁻¹ ^ 2 *
        |∫ ξ in -Real.pi..Real.pi,
          ((∫ η in -Real.pi..Real.pi, latticePotentialIntegrand (p.1 + 1, p.2) ξ η) -
            (∫ η in -Real.pi..Real.pi, latticePotentialIntegrand p ξ η))|
      ≤ (2 * Real.pi)⁻¹ ^ 2 * (2 * Real.pi * (Real.pi ^ 3 / 4)) :=
        mul_le_mul_of_nonneg_left hnorm_out (by positivity)
    _ = Real.pi ^ 2 / 8 := by
        have : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp; ring

/-- Uniform `ℓ¹` Lipschitz bound on `latticePotentialKernel` across `ℤ × ℤ`. -/
theorem abs_latticePotentialKernel_sub_le (p q : ℤ × ℤ) :
    |latticePotentialKernel p - latticePotentialKernel q| ≤
      (Real.pi ^ 2 / 8) * ((|p.1 - q.1| : ℝ) + (|p.2 - q.2| : ℝ)) := by
  have hstep1 : ∀ (a : ℤ) (b : ℤ) (n : ℕ),
      |latticePotentialKernel (a + (n : ℤ), b) - latticePotentialKernel (a, b)| ≤
        (Real.pi ^ 2 / 8) * (n : ℝ) := by
    intro a b n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : (a + ((n + 1 : ℕ) : ℤ), b) = (a + (n : ℤ) + 1, b) := by push_cast; ring_nf
      rw [h1]
      calc |latticePotentialKernel (a + (n : ℤ) + 1, b) - latticePotentialKernel (a, b)|
          ≤ |latticePotentialKernel (a + (n : ℤ) + 1, b) -
              latticePotentialKernel (a + (n : ℤ), b)| +
            |latticePotentialKernel (a + (n : ℤ), b) - latticePotentialKernel (a, b)| :=
              abs_sub_le _ _ _
        _ ≤ Real.pi ^ 2 / 8 + (Real.pi ^ 2 / 8) * (n : ℝ) :=
              add_le_add (abs_latticePotentialKernel_add_fst_sub_le (a + (n : ℤ), b)) ih
        _ = (Real.pi ^ 2 / 8) * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  have hfst : ∀ a₁ a₂ b : ℤ,
      |latticePotentialKernel (a₁, b) - latticePotentialKernel (a₂, b)| ≤
        (Real.pi ^ 2 / 8) * (|a₁ - a₂| : ℝ) := by
    intro a₁ a₂ b
    rcases le_or_gt a₂ a₁ with hle | hlt
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hle)
      have ha₁ : a₁ = a₂ + (n : ℤ) := by omega
      have habs : (|a₁ - a₂| : ℝ) = (n : ℝ) := by
        rw [ha₁]; push_cast
        rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg n)]
      rw [habs, ha₁]
      exact hstep1 a₂ b n
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hlt.le)
      have ha₂ : a₂ = a₁ + (n : ℤ) := by omega
      have habs : (|a₁ - a₂| : ℝ) = (n : ℝ) := by
        rw [ha₂]; push_cast
        have hsub : (a₁ : ℝ) - ((a₁ : ℝ) + (n : ℝ)) = -(n : ℝ) := by ring
        rw [hsub, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
      rw [abs_sub_comm (latticePotentialKernel (a₁, b)), habs, ha₂]
      exact hstep1 a₁ b n
  have hsnd : ∀ a b₁ b₂ : ℤ,
      |latticePotentialKernel (a, b₁) - latticePotentialKernel (a, b₂)| ≤
        (Real.pi ^ 2 / 8) * (|b₁ - b₂| : ℝ) := by
    intro a b₁ b₂
    rw [← latticePotentialKernel_swap (a, b₁), ← latticePotentialKernel_swap (a, b₂)]
    exact hfst b₁ b₂ a
  calc |latticePotentialKernel p - latticePotentialKernel q|
      ≤ |latticePotentialKernel (p.1, p.2) - latticePotentialKernel (q.1, p.2)| +
        |latticePotentialKernel (q.1, p.2) - latticePotentialKernel (q.1, q.2)| :=
          abs_sub_le _ _ _
    _ ≤ (Real.pi ^ 2 / 8) * (|p.1 - q.1| : ℝ) + (Real.pi ^ 2 / 8) * (|p.2 - q.2| : ℝ) :=
          add_le_add (hfst p.1 q.1 p.2) (hsnd q.1 p.2 q.2)
    _ = (Real.pi ^ 2 / 8) * ((|p.1 - q.1| : ℝ) + (|p.2 - q.2| : ℝ)) := by ring

private lemma abs_integral_mul_cos_le {a b M M' : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x)
    (hf'_int : IntervalIntegrable f' volume a b)
    (hM : ∀ x ∈ Icc a b, |f x| ≤ M) (hM' : ∀ x ∈ Icc a b, |f' x| ≤ M')
    (m : ℤ) (hm : m ≠ 0) (φ : ℝ) :
    |∫ x in a..b, f x * Real.cos ((m : ℝ) * x + φ)| ≤
      (2 * M + (b - a) * M') / |(m : ℝ)| := by
  have hm_ne : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hm_pos : 0 < |(m : ℝ)| := abs_pos.mpr hm_ne
  let g : ℝ → ℝ := fun x ↦ Real.sin ((m : ℝ) * x + φ) / (m : ℝ)
  have hg_deriv : ∀ x ∈ uIcc a b, HasDerivAt g (Real.cos ((m : ℝ) * x + φ)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t ↦ (m : ℝ) * t + φ) (m : ℝ) x := by
      simpa using ((hasDerivAt_id x).const_mul (m : ℝ)).add_const φ
    convert h1.sin.div_const (m : ℝ) using 1
    exact (mul_div_cancel_right₀ _ hm_ne).symm
  have hg'_int : IntervalIntegrable (fun x ↦ Real.cos ((m : ℝ) * x + φ)) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf hg_deriv hf'_int hg'_int
  rw [hibp]
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hga : |g a| ≤ 1 / |(m : ℝ)| := by
    dsimp [g]; rw [abs_div]; exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hm_pos.le
  have hgb : |g b| ≤ 1 / |(m : ℝ)| := by
    dsimp [g]; rw [abs_div]; exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hm_pos.le
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM a ha_mem)
  have hM'_nn : 0 ≤ M' := (abs_nonneg _).trans (hM' a ha_mem)
  have hbnd_end : |f b * g b - f a * g a| ≤ 2 * M / |(m : ℝ)| := by
    calc |f b * g b - f a * g a|
        ≤ |f b * g b| + |f a * g a| := abs_sub _ _
      _ = |f b| * |g b| + |f a| * |g a| := by rw [abs_mul, abs_mul]
      _ ≤ M * (1 / |(m : ℝ)|) + M * (1 / |(m : ℝ)|) :=
          add_le_add (mul_le_mul (hM b hb_mem) hgb (abs_nonneg _) hM_nn)
            (mul_le_mul (hM a ha_mem) hga (abs_nonneg _) hM_nn)
      _ = 2 * M / |(m : ℝ)| := by ring
  have hint_le : |∫ x in a..b, f' x * g x| ≤ (b - a) * M' / |(m : ℝ)| := by
    have hpt : ∀ x ∈ Ioc a b, ‖f' x * g x‖ ≤ M' / |(m : ℝ)| := fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have hgx : |g x| ≤ 1 / |(m : ℝ)| := by
        dsimp [g]; rw [abs_div]; exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hm_pos.le
      calc |f' x| * |g x| ≤ M' * (1 / |(m : ℝ)|) :=
            mul_le_mul (hM' x (Ioc_subset_Icc_self hx)) hgx (abs_nonneg _) hM'_nn
        _ = M' / |(m : ℝ)| := by ring
    have hn := intervalIntegral.norm_integral_le_of_norm_le hab
      (Eventually.of_forall hpt) (intervalIntegrable_const (μ := volume))
    rw [Real.norm_eq_abs, intervalIntegral.integral_const, smul_eq_mul] at hn
    exact hn.trans_eq (by ring)
  calc |f b * g b - f a * g a - ∫ x in a..b, f' x * g x|
      ≤ |f b * g b - f a * g a| + |∫ x in a..b, f' x * g x| := abs_sub _ _
    _ ≤ 2 * M / |(m : ℝ)| + (b - a) * M' / |(m : ℝ)| := add_le_add hbnd_end hint_le
    _ = (2 * M + (b - a) * M') / |(m : ℝ)| := by ring

private lemma tendsto_rect_oscillatory_cofinite {a b : ℝ} (hab : a ≤ b)
    (hden : ∃ c > 0, ∀ ξ ∈ Icc a b, ∀ η ∈ Icc (-Real.pi) Real.pi, c ≤ latticeSymbol ξ η)
    {num num' : ℝ → ℝ} (hnum_d : ∀ ξ, HasDerivAt num (num' ξ) ξ)
    (hnum_c : Continuous num) (hnum'_c : Continuous num') (φ : ℝ) :
    Tendsto (fun p : ℤ × ℤ ↦
      ∫ ξ in a..b, ∫ η in -Real.pi..Real.pi,
        (num ξ / latticeSymbol ξ η) * Real.cos ((p.1 : ℝ) * ξ + (p.2 : ℝ) * η + φ))
      cofinite (𝓝 0) := by
  obtain ⟨c, hc_pos, hc_le⟩ := hden
  let W : ℝ → ℝ → ℝ := fun ξ η ↦ num ξ / latticeSymbol ξ η
  let dW_ξ : ℝ → ℝ → ℝ := fun ξ η ↦
    (num' ξ * latticeSymbol ξ η - num ξ * (2 * Real.sin ξ)) / latticeSymbol ξ η ^ 2
  let dW_η : ℝ → ℝ → ℝ := fun ξ η ↦
    -(num ξ * (2 * Real.sin η)) / latticeSymbol ξ η ^ 2
  obtain ⟨B_n, hBn⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hnum_c.continuousOn
  obtain ⟨B_dn, hBdn⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hnum'_c.continuousOn
  let M₀ : ℝ := (|B_n| + 1) / c
  let M₁ : ℝ := ((|B_dn| + 1) * 8 + (|B_n| + 1) * 2) / c ^ 2
  have hW_le : ∀ ξ ∈ Icc a b, ∀ η ∈ Icc (-Real.pi) Real.pi, |W ξ η| ≤ M₀ := fun ξ hξ η hη ↦ by
    have hcs : c ≤ latticeSymbol ξ η := hc_le ξ hξ η hη
    have hn : |num ξ| ≤ |B_n| + 1 := by
      have := hBn ξ hξ; rw [Real.norm_eq_abs] at this; linarith [le_abs_self B_n]
    dsimp [W, M₀]
    rw [abs_div, abs_of_pos (lt_of_lt_of_le hc_pos hcs)]
    exact div_le_div₀ (by positivity) hn hc_pos hcs
  have hsym_le8 : ∀ ξ η : ℝ, |latticeSymbol ξ η| ≤ 8 := fun ξ η ↦ by
    rw [abs_of_nonneg (latticeSymbol_nonneg ξ η)]
    unfold latticeSymbol
    linarith [Real.neg_one_le_cos ξ, Real.neg_one_le_cos η]
  have hdW_ξ_le : ∀ ξ ∈ Icc a b, ∀ η ∈ Icc (-Real.pi) Real.pi, |dW_ξ ξ η| ≤ M₁ :=
    fun ξ hξ η hη ↦ by
      have hcs : c ≤ latticeSymbol ξ η := hc_le ξ hξ η hη
      have hcs2 : c ^ 2 ≤ latticeSymbol ξ η ^ 2 := pow_le_pow_left₀ hc_pos.le hcs 2
      have hn : |num ξ| ≤ |B_n| + 1 := by
        have := hBn ξ hξ; rw [Real.norm_eq_abs] at this; linarith [le_abs_self B_n]
      have hdn : |num' ξ| ≤ |B_dn| + 1 := by
        have := hBdn ξ hξ; rw [Real.norm_eq_abs] at this; linarith [le_abs_self B_dn]
      dsimp [dW_ξ, M₁]
      rw [abs_div, abs_of_pos (sq_pos_of_pos (lt_of_lt_of_le hc_pos hcs))]
      refine div_le_div₀ (by positivity) ?_ (sq_pos_of_pos hc_pos) hcs2
      calc |num' ξ * latticeSymbol ξ η - num ξ * (2 * Real.sin ξ)|
          ≤ |num' ξ| * |latticeSymbol ξ η| + |num ξ| * (2 * |Real.sin ξ|) := by
            have := abs_sub (num' ξ * latticeSymbol ξ η) (num ξ * (2 * Real.sin ξ))
            simpa [abs_mul] using this
        _ ≤ (|B_dn| + 1) * 8 + (|B_n| + 1) * (2 * 1) := by
            gcongr
            · exact hsym_le8 ξ η
            · exact Real.abs_sin_le_one ξ
        _ = (|B_dn| + 1) * 8 + (|B_n| + 1) * 2 := by ring
  have hdW_η_le : ∀ ξ ∈ Icc a b, ∀ η ∈ Icc (-Real.pi) Real.pi, |dW_η ξ η| ≤ M₁ :=
    fun ξ hξ η hη ↦ by
      have hcs : c ≤ latticeSymbol ξ η := hc_le ξ hξ η hη
      have hcs2 : c ^ 2 ≤ latticeSymbol ξ η ^ 2 := pow_le_pow_left₀ hc_pos.le hcs 2
      have hn : |num ξ| ≤ |B_n| + 1 := by
        have := hBn ξ hξ; rw [Real.norm_eq_abs] at this; linarith [le_abs_self B_n]
      dsimp [dW_η, M₁]
      rw [abs_div, abs_neg, abs_of_pos (sq_pos_of_pos (lt_of_lt_of_le hc_pos hcs))]
      refine div_le_div₀ (by positivity) ?_ (sq_pos_of_pos hc_pos) hcs2
      calc |num ξ * (2 * Real.sin η)| = |num ξ| * (2 * |Real.sin η|) := by simp [abs_mul]
        _ ≤ (|B_n| + 1) * (2 * 1) := by gcongr; exact Real.abs_sin_le_one η
        _ ≤ (|B_dn| + 1) * 8 + (|B_n| + 1) * 2 := by linarith [abs_nonneg B_dn]
  let C_tot : ℝ := max ((b - a) * (2 * M₀ + 2 * Real.pi * M₁))
    (2 * Real.pi * (2 * M₀ + (b - a) * M₁)) + 1
  have hC_pos : 0 < C_tot := by
    have : 0 ≤ b - a := sub_nonneg.mpr hab
    have : 0 < M₀ := by dsimp [M₀]; positivity
    have : 0 < M₁ := by dsimp [M₁]; positivity
    positivity
  have hle_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hbound_p : ∀ p : ℤ × ℤ, p ≠ (0, 0) →
      |∫ ξ in a..b, ∫ η in -Real.pi..Real.pi,
        W ξ η * Real.cos ((p.1 : ℝ) * ξ + (p.2 : ℝ) * η + φ)| ≤
        C_tot / ((max |p.1| |p.2| : ℤ) : ℝ) := by
    intro p hp_ne
    rcases le_or_gt |p.1| |p.2| with h12 | h21
    · have hp2_ne : p.2 ≠ 0 := by
        intro h0
        have hp2_0 : |p.2| = 0 := by simp [h0]
        have hp1_0 : |p.1| = 0 := le_antisymm (h12.trans_eq hp2_0) (abs_nonneg _)
        exact hp_ne (Prod.ext (abs_eq_zero.mp hp1_0) h0)
      have hmax_eq : ((max |p.1| |p.2| : ℤ) : ℝ) = |(p.2 : ℝ)| := by
        rw [max_eq_right h12, Int.cast_abs]
      rw [hmax_eq]
      have hin_le : ∀ ξ ∈ Ioc a b,
          ‖∫ η in -Real.pi..Real.pi,
            W ξ η * Real.cos ((p.1 : ℝ) * ξ + (p.2 : ℝ) * η + φ)‖ ≤
          (2 * M₀ + 2 * Real.pi * M₁) / |(p.2 : ℝ)| := by
        intro ξ hξ
        have hξ_Icc : ξ ∈ Icc a b := Ioc_subset_Icc_self hξ
        rw [Real.norm_eq_abs]
        have hrew : ∀ η : ℝ, (p.1 : ℝ) * ξ + (p.2 : ℝ) * η + φ =
            (p.2 : ℝ) * η + ((p.1 : ℝ) * ξ + φ) := fun _ ↦ by ring
        simp_rw [hrew]
        have hderiv_η : ∀ η ∈ uIcc (-Real.pi) Real.pi,
            HasDerivAt (W ξ) (dW_η ξ η) η := fun η hη ↦ by
          rw [uIcc_neg_pi_pi] at hη
          have hden_ne : latticeSymbol ξ η ≠ 0 :=
            (lt_of_lt_of_le hc_pos (hc_le ξ hξ_Icc η hη)).ne'
          have hsym_d : HasDerivAt (latticeSymbol ξ) (2 * Real.sin η) η := by
            unfold latticeSymbol
            convert ((Real.hasDerivAt_cos η).const_mul 2).const_sub (4 - 2 * Real.cos ξ) using 1
            ring
          convert (hasDerivAt_const η (num ξ)).div hsym_d hden_ne using 1
          dsimp [dW_η]; ring
        have hdW_int : IntervalIntegrable (dW_η ξ) volume (-Real.pi) Real.pi := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_neg_pi_pi]
          intro η hη
          have hden_ne : latticeSymbol ξ η ≠ 0 :=
            (lt_of_lt_of_le hc_pos (hc_le ξ hξ_Icc η hη)).ne'
          have hnum_cont : ContinuousAt (fun t ↦ -(num ξ * (2 * Real.sin t))) η := by fun_prop
          have hden_cont : ContinuousAt (fun t ↦ latticeSymbol ξ t ^ 2) η := by
            unfold latticeSymbol; fun_prop
          exact (hnum_cont.div hden_cont (pow_ne_zero 2 hden_ne)).continuousWithinAt
        have hbnd := abs_integral_mul_cos_le hle_pi hderiv_η hdW_int
          (hW_le ξ hξ_Icc) (hdW_η_le ξ hξ_Icc) p.2 hp2_ne ((p.1 : ℝ) * ξ + φ)
        simpa [sub_neg_eq_add, two_mul] using hbnd
      have hn := intervalIntegral.norm_integral_le_of_norm_le hab
        (Eventually.of_forall hin_le) (intervalIntegrable_const (μ := volume))
      rw [Real.norm_eq_abs, intervalIntegral.integral_const, smul_eq_mul] at hn
      refine hn.trans ?_
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
      have : (b - a) * (2 * M₀ + 2 * Real.pi * M₁) ≤
          max ((b - a) * (2 * M₀ + 2 * Real.pi * M₁))
            (2 * Real.pi * (2 * M₀ + (b - a) * M₁)) := le_max_left _ _
      dsimp [C_tot]; linarith
    · have hp1_ne : p.1 ≠ 0 := by
        intro h0; rw [h0, abs_zero] at h21; linarith [abs_nonneg p.2]
      have hmax_eq : ((max |p.1| |p.2| : ℤ) : ℝ) = |(p.1 : ℝ)| := by
        rw [max_eq_left h21.le, Int.cast_abs]
      rw [hmax_eq]
      let g_prod : ℝ × ℝ → ℝ := fun x ↦
        W x.1 x.2 * Real.cos ((p.1 : ℝ) * x.1 + (p.2 : ℝ) * x.2 + φ)
      have hg_cont : ContinuousOn g_prod (Icc a b ×ˢ Icc (-Real.pi) Real.pi) := by
        rintro ⟨ξ, η⟩ ⟨hξ, hη⟩
        have hden_ne : latticeSymbol ξ η ≠ 0 := (lt_of_lt_of_le hc_pos (hc_le ξ hξ η hη)).ne'
        have hn_c : ContinuousAt (fun x : ℝ × ℝ ↦ num x.1) (ξ, η) :=
          hnum_c.continuousAt.comp continuous_fst.continuousAt
        have hd_c : ContinuousAt (fun x : ℝ × ℝ ↦ latticeSymbol x.1 x.2) (ξ, η) := by
          unfold latticeSymbol; fun_prop
        have hc_c : ContinuousAt
            (fun x : ℝ × ℝ ↦ Real.cos ((p.1 : ℝ) * x.1 + (p.2 : ℝ) * x.2 + φ)) (ξ, η) := by
          fun_prop
        exact ((hn_c.div hd_c hden_ne).mul hc_c).continuousWithinAt
      let Ia : Set ℝ := Ioc a b
      let Ip : Set ℝ := Ioc (-Real.pi) Real.pi
      have hg_int : Integrable g_prod ((volume.restrict Ia).prod (volume.restrict Ip)) := by
        rw [MeasureTheory.Measure.prod_restrict]
        have hfin : (volume.prod volume) (Ia ×ˢ Ip) < ⊤ := by
          rw [Measure.prod_prod]
          exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
        have haesm : AEStronglyMeasurable g_prod ((volume.prod volume).restrict (Ia ×ˢ Ip)) := by
          have hm := hg_cont.mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
          exact hm.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc)
        refine Integrable.mono' (integrableOn_const (C := M₀) (hs := hfin.ne)) haesm ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)]
          with ⟨ξ, η⟩ ⟨hξ, hη⟩
        rw [Real.norm_eq_abs]
        calc |W ξ η * Real.cos ((p.1 : ℝ) * ξ + (p.2 : ℝ) * η + φ)|
            = |W ξ η| * |Real.cos ((p.1 : ℝ) * ξ + (p.2 : ℝ) * η + φ)| := abs_mul _ _
          _ ≤ M₀ * 1 := mul_le_mul (hW_le ξ (Ioc_subset_Icc_self hξ) η (Ioc_subset_Icc_self hη))
              (Real.abs_cos_le_one _) (abs_nonneg _)
              ((abs_nonneg _).trans
                (hW_le ξ (Ioc_subset_Icc_self hξ) η (Ioc_subset_Icc_self hη)))
          _ = M₀ := mul_one M₀
      rw [intervalIntegral_swap hab hle_pi hg_int]
      have hin_le : ∀ η ∈ Ioc (-Real.pi) Real.pi,
          ‖∫ ξ in a..b, W ξ η * Real.cos ((p.1 : ℝ) * ξ + (p.2 : ℝ) * η + φ)‖ ≤
          (2 * M₀ + (b - a) * M₁) / |(p.1 : ℝ)| := by
        intro η hη
        have hη_Icc : η ∈ Icc (-Real.pi) Real.pi := Ioc_subset_Icc_self hη
        rw [Real.norm_eq_abs]
        have hrew : ∀ ξ : ℝ, (p.1 : ℝ) * ξ + (p.2 : ℝ) * η + φ =
            (p.1 : ℝ) * ξ + ((p.2 : ℝ) * η + φ) := fun _ ↦ by ring
        simp_rw [hrew]
        have hderiv_ξ : ∀ ξ ∈ uIcc a b,
            HasDerivAt (fun t ↦ W t η) (dW_ξ ξ η) ξ := fun ξ hξ ↦ by
          rw [uIcc_of_le hab] at hξ
          have hden_ne : latticeSymbol ξ η ≠ 0 :=
            (lt_of_lt_of_le hc_pos (hc_le ξ hξ η hη_Icc)).ne'
          have hsym_d : HasDerivAt (fun t ↦ latticeSymbol t η) (2 * Real.sin ξ) ξ := by
            unfold latticeSymbol
            have h1 : HasDerivAt (fun t ↦ 4 - 2 * Real.cos t) (2 * Real.sin ξ) ξ := by
              convert ((Real.hasDerivAt_cos ξ).const_mul 2).const_sub 4 using 1
              ring
            simpa using h1.sub_const (2 * Real.cos η)
          exact (hnum_d ξ).div hsym_d hden_ne
        have hdW_int : IntervalIntegrable (fun ξ ↦ dW_ξ ξ η) volume a b := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le hab]
          intro ξ hξ
          have hden_ne : latticeSymbol ξ η ≠ 0 :=
            (lt_of_lt_of_le hc_pos (hc_le ξ hξ η hη_Icc)).ne'
          have hn_c : ContinuousAt
              (fun t ↦ num' t * latticeSymbol t η - num t * (2 * Real.sin t)) ξ := by
            refine ContinuousAt.sub (hnum'_c.continuousAt.mul ?_)
              (hnum_c.continuousAt.mul (by fun_prop))
            unfold latticeSymbol; fun_prop
          have hd_c : ContinuousAt (fun t ↦ latticeSymbol t η ^ 2) ξ := by
            unfold latticeSymbol; fun_prop
          exact (hn_c.div hd_c (pow_ne_zero 2 hden_ne)).continuousWithinAt
        exact abs_integral_mul_cos_le hab hderiv_ξ hdW_int
          (fun ξ hξ ↦ hW_le ξ hξ η hη_Icc) (fun ξ hξ ↦ hdW_ξ_le ξ hξ η hη_Icc)
          p.1 hp1_ne ((p.2 : ℝ) * η + φ)
      have hn := intervalIntegral.norm_integral_le_of_norm_le hle_pi
        (Eventually.of_forall hin_le) (intervalIntegrable_const (μ := volume))
      rw [Real.norm_eq_abs, intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul,
        smul_eq_mul] at hn
      refine hn.trans ?_
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
      have : 2 * Real.pi * (2 * M₀ + (b - a) * M₁) ≤
          max ((b - a) * (2 * M₀ + 2 * Real.pi * M₁))
            (2 * Real.pi * (2 * M₀ + (b - a) * M₁)) := le_max_right _ _
      dsimp [C_tot]; linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  let N : ℤ := ⌈C_tot / ε⌉ + 1
  have hN_pos : 0 < N := by
    have : (0 : ℤ) ≤ ⌈C_tot / ε⌉ := Int.ceil_nonneg (div_nonneg hC_pos.le hε.le)
    dsimp [N]; omega
  have hfin : (Icc (-N) N ×ˢ Icc (-N) N : Set (ℤ × ℤ)).Finite :=
    (Set.finite_Icc (-N) N).prod (Set.finite_Icc (-N) N)
  have hmem_cof : (Icc (-N) N ×ˢ Icc (-N) N : Set (ℤ × ℤ))ᶜ ∈ cofinite :=
    Filter.mem_cofinite.mpr (by rw [compl_compl]; exact hfin)
  filter_upwards [hmem_cof] with p hp
  rw [Set.mem_compl_iff] at hp
  have hmax_gt : N < max |p.1| |p.2| := by
    by_contra hle
    push Not at hle
    have hp1 : |p.1| ≤ N := (le_max_left _ _).trans hle
    have hp2 : |p.2| ≤ N := (le_max_right _ _).trans hle
    exact hp ⟨abs_le.mp hp1, abs_le.mp hp2⟩
  have hp_ne : p ≠ (0, 0) := by
    rintro rfl
    simp only [abs_zero, max_self] at hmax_gt
    omega
  have hN_gt : C_tot / ε < ((max |p.1| |p.2| : ℤ) : ℝ) := by
    calc C_tot / ε ≤ (⌈C_tot / ε⌉ : ℝ) := Int.le_ceil _
      _ < (N : ℝ) := by dsimp [N]; push_cast; linarith
      _ < ((max |p.1| |p.2| : ℤ) : ℝ) := by exact_mod_cast hmax_gt
  have hmax_pos_r : (0 : ℝ) < ((max |p.1| |p.2| : ℤ) : ℝ) := by
    exact_mod_cast (lt_trans hN_pos hmax_gt)
  rw [Real.dist_eq, sub_zero]
  calc |∫ ξ in a..b, ∫ η in -Real.pi..Real.pi,
          W ξ η * Real.cos ((p.1 : ℝ) * ξ + (p.2 : ℝ) * η + φ)|
      ≤ C_tot / ((max |p.1| |p.2| : ℤ) : ℝ) := hbound_p p hp_ne
    _ < ε := (div_lt_iff₀ hmax_pos_r).mpr (by simpa [mul_comm] using (div_lt_iff₀ hε).mp hN_gt)

private lemma intervalIntegrable_parametric_eta {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun x : ℝ × ℝ ↦ F x.1 x.2) (Icc a b ×ˢ Icc (-Real.pi) Real.pi)) :
    IntervalIntegrable (fun ξ ↦ ∫ η in -Real.pi..Real.pi, F ξ η) volume a b := by
  have hle_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hucont := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF
  have hcont : ContinuousOn (fun ξ ↦ ∫ η in -Real.pi..Real.pi, F ξ η) (Icc a b) := by
    intro ξ₀ hξ₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hucont
      (ε / (2 * Real.pi + 1)) (by positivity)
    refine ⟨δ, hδ_pos, fun ξ hξ hdist ↦ ?_⟩
    have hint_ξ : IntervalIntegrable (F ξ) volume (-Real.pi) Real.pi := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_neg_pi_pi]
      intro η hη
      exact (hF (ξ, η) ⟨hξ, hη⟩).comp
        (Continuous.continuousWithinAt (by fun_prop) : ContinuousWithinAt (fun t ↦ (ξ, t)) _ _)
        fun t ht ↦ ⟨hξ, ht⟩
    have hint_ξ₀ : IntervalIntegrable (F ξ₀) volume (-Real.pi) Real.pi := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_neg_pi_pi]
      intro η hη
      exact (hF (ξ₀, η) ⟨hξ₀, hη⟩).comp
        (Continuous.continuousWithinAt (by fun_prop) : ContinuousWithinAt (fun t ↦ (ξ₀, t)) _ _)
        fun t ht ↦ ⟨hξ₀, ht⟩
    rw [Real.dist_eq, ← intervalIntegral.integral_sub hint_ξ hint_ξ₀]
    have hpt : ∀ η ∈ Ioc (-Real.pi) Real.pi,
        ‖F ξ η - F ξ₀ η‖ ≤ ε / (2 * Real.pi + 1) := fun η hη ↦ by
      have hη_Icc : η ∈ Icc (-Real.pi) Real.pi := Ioc_subset_Icc_self hη
      have hd_prod : dist (ξ, η) (ξ₀, η) < δ := by
        simpa [Prod.dist_eq] using hdist
      rw [Real.norm_eq_abs]
      exact (Real.dist_eq (F ξ η) (F ξ₀ η) ▸
        hδ (ξ, η) ⟨hξ, hη_Icc⟩ (ξ₀, η) ⟨hξ₀, hη_Icc⟩ hd_prod).le
    have hn := intervalIntegral.norm_integral_le_of_norm_le hle_pi
      (Eventually.of_forall hpt) (intervalIntegrable_const (μ := volume))
    rw [Real.norm_eq_abs, intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul,
      smul_eq_mul] at hn
    calc |∫ η in -Real.pi..Real.pi, (F ξ η - F ξ₀ η)|
        ≤ 2 * Real.pi * (ε / (2 * Real.pi + 1)) := hn
      _ < (2 * Real.pi + 1) * (ε / (2 * Real.pi + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  exact hcont.intervalIntegrable_of_Icc hab

private lemma tendsto_rect_diff_fst_cofinite {a b : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ Icc (-Real.pi) Real.pi) (h0 : (0 : ℝ) ∉ Icc a b)
    (hden : ∃ c > 0, ∀ ξ ∈ Icc a b, ∀ η ∈ Icc (-Real.pi) Real.pi, c ≤ latticeSymbol ξ η) :
    Tendsto (fun p : ℤ × ℤ ↦
      ∫ ξ in a..b,
        ((∫ η in -Real.pi..Real.pi, latticePotentialIntegrand (p.1 + 1, p.2) ξ η) -
          (∫ η in -Real.pi..Real.pi, latticePotentialIntegrand p ξ η)))
      cofinite (𝓝 0) := by
  have ht1 := tendsto_rect_oscillatory_cofinite hab hden
    (num := fun ξ ↦ 1 - Real.cos ξ) (num' := Real.sin)
    (fun ξ ↦ by convert (Real.hasDerivAt_cos ξ).const_sub 1 using 1; ring)
    (by fun_prop) Real.continuous_sin 0
  have ht2 := tendsto_rect_oscillatory_cofinite hab hden
    (num := Real.sin) (num' := Real.cos)
    Real.hasDerivAt_sin Real.continuous_sin Real.continuous_cos (-Real.pi / 2)
  have hsum := ht1.add ht2
  rw [add_zero] at hsum
  refine hsum.congr fun p ↦ ?_
  obtain ⟨c, hc_pos, hc_le⟩ := hden
  let F₁ : ℝ → ℝ → ℝ := fun ξ η ↦
    ((1 - Real.cos ξ) / latticeSymbol ξ η) * Real.cos ((p.1 : ℝ) * ξ + (p.2 : ℝ) * η + 0)
  let F₂ : ℝ → ℝ → ℝ := fun ξ η ↦
    (Real.sin ξ / latticeSymbol ξ η) *
      Real.cos ((p.1 : ℝ) * ξ + (p.2 : ℝ) * η + (-Real.pi / 2))
  have hF₁_cont : ContinuousOn (fun x : ℝ × ℝ ↦ F₁ x.1 x.2)
      (Icc a b ×ˢ Icc (-Real.pi) Real.pi) := by
    rintro ⟨ξ, η⟩ ⟨hξ, hη⟩
    have hden_ne : latticeSymbol ξ η ≠ 0 := (lt_of_lt_of_le hc_pos (hc_le ξ hξ η hη)).ne'
    refine ContinuousAt.continuousWithinAt (ContinuousAt.mul (ContinuousAt.div (by fun_prop) ?_
      hden_ne) (by fun_prop))
    unfold latticeSymbol; fun_prop
  have hF₂_cont : ContinuousOn (fun x : ℝ × ℝ ↦ F₂ x.1 x.2)
      (Icc a b ×ˢ Icc (-Real.pi) Real.pi) := by
    rintro ⟨ξ, η⟩ ⟨hξ, hη⟩
    have hden_ne : latticeSymbol ξ η ≠ 0 := (lt_of_lt_of_le hc_pos (hc_le ξ hξ η hη)).ne'
    refine ContinuousAt.continuousWithinAt (ContinuousAt.mul (ContinuousAt.div (by fun_prop) ?_
      hden_ne) (by fun_prop))
    unfold latticeSymbol; fun_prop
  rw [← intervalIntegral.integral_add (intervalIntegrable_parametric_eta hab hF₁_cont)
    (intervalIntegrable_parametric_eta hab hF₂_cont)]
  refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
  rw [uIcc_of_le hab] at hξ
  have hξ_ne : ξ ≠ 0 := fun heq ↦ h0 (heq ▸ hξ)
  have hξ_Icc : ξ ∈ Icc (-Real.pi) Real.pi := hsub hξ
  have hi1 : IntervalIntegrable (F₁ ξ) volume (-Real.pi) Real.pi := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_neg_pi_pi]
    intro η hη
    exact (hF₁_cont (ξ, η) ⟨hξ, hη⟩).comp
      (Continuous.continuousWithinAt (by fun_prop) : ContinuousWithinAt (fun t ↦ (ξ, t)) _ _)
      fun t ht ↦ ⟨hξ, ht⟩
  have hi2 : IntervalIntegrable (F₂ ξ) volume (-Real.pi) Real.pi := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_neg_pi_pi]
    intro η hη
    exact (hF₂_cont (ξ, η) ⟨hξ, hη⟩).comp
      (Continuous.continuousWithinAt (by fun_prop) : ContinuousWithinAt (fun t ↦ (ξ, t)) _ _)
      fun t ht ↦ ⟨hξ, ht⟩
  rw [← intervalIntegral.integral_add hi1 hi2,
    ← intervalIntegral.integral_sub (intervalIntegrable_inner (p.1 + 1, p.2) hξ_Icc)
      (intervalIntegrable_inner p hξ_Icc)]
  refine intervalIntegral.integral_congr fun η _ ↦ ?_
  have hne : ¬ (ξ = 0 ∧ η = 0) := fun h ↦ hξ_ne h.1
  simp only [F₁, F₂, latticePotentialIntegrand, hne, ↓reduceIte, add_zero]
  set θ : ℝ := (p.1 : ℝ) * ξ + (p.2 : ℝ) * η
  have hshift : θ + -Real.pi / 2 = θ - Real.pi / 2 := by ring
  have ha : ((p.1 + 1 : ℤ) : ℝ) * ξ + (p.2 : ℝ) * η = θ + ξ := by push_cast; dsimp [θ]; ring
  rw [hshift, Real.cos_sub_pi_div_two, ha, Real.cos_add θ ξ]
  ring

/-- Horizontal first differences of `latticePotentialKernel` vanish along `Filter.cofinite`. -/
theorem tendsto_latticePotentialKernel_add_fst_sub :
    Tendsto (fun p : ℤ × ℤ ↦ latticePotentialKernel (p.1 + 1, p.2) - latticePotentialKernel p)
      cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := min (Real.pi / 2) (ε / Real.pi)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_half : δ ≤ Real.pi / 2 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε / Real.pi := min_le_right _ _
  have ha_le : -Real.pi ≤ -δ := by linarith [Real.pi_pos]
  have hm_le : -δ ≤ δ := by linarith
  have hb_le : δ ≤ Real.pi := by linarith [Real.pi_pos]
  let c : ℝ := (4 / Real.pi ^ 2) * δ ^ 2
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hleft := tendsto_rect_diff_fst_cofinite ha_le
    (fun ξ hξ ↦ ⟨hξ.1, by linarith [hξ.2]⟩)
    (fun h0 ↦ by linarith [h0.2])
    ⟨c, hc_pos, fun ξ hξ η hη ↦ by
      have hsq : δ ^ 2 ≤ ξ ^ 2 + η ^ 2 := by nlinarith [hξ.2, sq_nonneg η]
      calc c = (4 / Real.pi ^ 2) * δ ^ 2 := rfl
        _ ≤ (4 / Real.pi ^ 2) * (ξ ^ 2 + η ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ ≤ latticeSymbol ξ η :=
            four_div_pi_sq_mul_le_latticeSymbol ⟨hξ.1, by linarith [hξ.2]⟩ hη⟩
  have hright := tendsto_rect_diff_fst_cofinite hb_le
    (fun ξ hξ ↦ ⟨by linarith [hξ.1], hξ.2⟩)
    (fun h0 ↦ by linarith [h0.1])
    ⟨c, hc_pos, fun ξ hξ η hη ↦ by
      have hsq : δ ^ 2 ≤ ξ ^ 2 + η ^ 2 := by nlinarith [hξ.1, sq_nonneg η]
      calc c = (4 / Real.pi ^ 2) * δ ^ 2 := rfl
        _ ≤ (4 / Real.pi ^ 2) * (ξ ^ 2 + η ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ ≤ latticeSymbol ξ η :=
            four_div_pi_sq_mul_le_latticeSymbol ⟨by linarith [hξ.1], hξ.2⟩ hη⟩
  have hleft_sc := hleft.const_mul ((2 * Real.pi)⁻¹ ^ 2)
  have hright_sc := hright.const_mul ((2 * Real.pi)⁻¹ ^ 2)
  rw [mul_zero] at hleft_sc hright_sc
  have hev1 := (Metric.tendsto_nhds.mp hleft_sc) (ε / 3) (by positivity)
  have hev2 := (Metric.tendsto_nhds.mp hright_sc) (ε / 3) (by positivity)
  filter_upwards [hev1, hev2] with p hp1 hp2
  rw [Real.dist_eq, sub_zero] at hp1 hp2 ⊢
  let D : ℝ → ℝ := fun ξ ↦
    (∫ η in -Real.pi..Real.pi, latticePotentialIntegrand (p.1 + 1, p.2) ξ η) -
      (∫ η in -Real.pi..Real.pi, latticePotentialIntegrand p ξ η)
  have hD_int : IntervalIntegrable D volume (-Real.pi) Real.pi :=
    (intervalIntegrable_outer (p.1 + 1, p.2)).sub (intervalIntegrable_outer p)
  have hD_1 : IntervalIntegrable D volume (-Real.pi) (-δ) :=
    hD_int.mono_set (by
      rw [uIcc_of_le ha_le, uIcc_neg_pi_pi]
      exact fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩)
  have hD_2 : IntervalIntegrable D volume (-δ) δ :=
    hD_int.mono_set (by
      rw [uIcc_of_le hm_le, uIcc_neg_pi_pi]
      exact fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hD_3 : IntervalIntegrable D volume δ Real.pi :=
    hD_int.mono_set (by
      rw [uIcc_of_le hb_le, uIcc_neg_pi_pi]
      exact fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩)
  have hsplit : (∫ ξ in -Real.pi..Real.pi, D ξ) =
      (∫ ξ in -Real.pi..(-δ), D ξ) + (∫ ξ in -δ..δ, D ξ) + (∫ ξ in δ..Real.pi, D ξ) := by
    calc (∫ ξ in -Real.pi..Real.pi, D ξ)
        = (∫ ξ in -Real.pi..δ, D ξ) + (∫ ξ in δ..Real.pi, D ξ) :=
          (intervalIntegral.integral_add_adjacent_intervals (hD_1.trans hD_2) hD_3).symm
      _ = (∫ ξ in -Real.pi..(-δ), D ξ) + (∫ ξ in -δ..δ, D ξ) + (∫ ξ in δ..Real.pi, D ξ) := by
          rw [← intervalIntegral.integral_add_adjacent_intervals hD_1 hD_2]
  have hker_sub : latticePotentialKernel (p.1 + 1, p.2) - latticePotentialKernel p =
      (2 * Real.pi)⁻¹ ^ 2 * ∫ ξ in -Real.pi..Real.pi, D ξ := by
    unfold latticePotentialKernel
    rw [← mul_sub, intervalIntegral.integral_sub
      (intervalIntegrable_outer (p.1 + 1, p.2)) (intervalIntegrable_outer p)]
  have hmid_ae : ∀ᵐ ξ ∂volume, ξ ∈ Ioc (-δ) δ → ‖D ξ‖ ≤ Real.pi ^ 3 / 4 := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with ξ hξ0 hξ
    have hξ_Icc : ξ ∈ Icc (-Real.pi) Real.pi := ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    rw [Real.norm_eq_abs]
    dsimp [D]
    rw [← intervalIntegral.integral_sub (intervalIntegrable_inner (p.1 + 1, p.2) hξ_Icc)
      (intervalIntegrable_inner p hξ_Icc)]
    exact abs_inner_diff_fst_le p hξ_Icc hξ0
  have hmid_norm := intervalIntegral.norm_integral_le_of_norm_le hm_le hmid_ae
    intervalIntegrable_const
  rw [Real.norm_eq_abs, intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul,
    smul_eq_mul] at hmid_norm
  have hmid_sc : |(2 * Real.pi)⁻¹ ^ 2 * ∫ ξ in -δ..δ, D ξ| ≤ ε / 8 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹ ^ 2)]
    calc (2 * Real.pi)⁻¹ ^ 2 * |∫ ξ in -δ..δ, D ξ|
        ≤ (2 * Real.pi)⁻¹ ^ 2 * (2 * δ * (Real.pi ^ 3 / 4)) :=
          mul_le_mul_of_nonneg_left hmid_norm (by positivity)
      _ = (Real.pi / 8) * δ := by
          have : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp; ring
      _ ≤ (Real.pi / 8) * (ε / Real.pi) :=
          mul_le_mul_of_nonneg_left hδ_le_eps (by positivity)
      _ = ε / 8 := by
          have : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp
  rw [hker_sub, hsplit, mul_add, mul_add]
  have ht1 := abs_add_le
    ((2 * Real.pi)⁻¹ ^ 2 * (∫ ξ in -Real.pi..(-δ), D ξ) +
      (2 * Real.pi)⁻¹ ^ 2 * (∫ ξ in -δ..δ, D ξ))
    ((2 * Real.pi)⁻¹ ^ 2 * (∫ ξ in δ..Real.pi, D ξ))
  have ht2 := abs_add_le
    ((2 * Real.pi)⁻¹ ^ 2 * (∫ ξ in -Real.pi..(-δ), D ξ))
    ((2 * Real.pi)⁻¹ ^ 2 * (∫ ξ in -δ..δ, D ξ))
  linarith

/-- Vertical first differences of `latticePotentialKernel` vanish along `Filter.cofinite`. -/
theorem tendsto_latticePotentialKernel_add_snd_sub :
    Tendsto (fun p : ℤ × ℤ ↦ latticePotentialKernel (p.1, p.2 + 1) - latticePotentialKernel p)
      cofinite (𝓝 0) := by
  have hcomp := tendsto_latticePotentialKernel_add_fst_sub.comp
    (Prod.swap_injective (α := ℤ) (β := ℤ)).tendsto_cofinite
  refine hcomp.congr fun p ↦ ?_
  dsimp [Function.comp, Prod.swap]
  rw [latticePotentialKernel_swap (p.1, p.2 + 1), latticePotentialKernel_swap p]

end PaperLib.NumericalAnalysis

end
