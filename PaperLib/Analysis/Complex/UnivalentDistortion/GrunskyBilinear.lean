/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.UnivalentDistortion.GrunskyKernel
public import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
public import PaperLib.NumberTheory.ModularForms.FaberPolynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Analysis.Calculus.DSlope.Continuous
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Analysis.Complex.PowerSeries.FourierCoeff
import TauCeti.Analysis.Fourier.AreaEnergy
import TauCeti.Analysis.Green.Examples.CurveArea.Jordan
import TauCeti.Analysis.Green.Winding
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Faber--Grunsky Bridge and Finite/Infinite Bilinear Grunsky Inequalities

This module connects the holomorphic Grunsky matrix coefficients $\gamma_{n,k}(f)$ of a
normalized schlicht function $f \in \mathcal{S}$ to the Faber polynomials of its inverted
exterior map $g(\zeta) = 1 / f(1 / \zeta)$, and establishes the finite, infinite, and
bilinear Grunsky inequalities via Green's theorem and circle Parseval identities.

## Main declarations

* `Complex.hasExteriorSchlichtExpansion_inv_of_isSchlicht`,
  `Complex.grunskyCoeff_eq_neg_mul_grunskyMatrixCoeff`.
* `Complex.summable_mul_norm_sq_sum_grunskyMatrixCoeff`,
  `Complex.tsum_mul_norm_sq_sum_grunskyMatrixCoeff_le`,
  `Complex.summable_grunskyMatrixCoeff_mul`,
  `Complex.summable_mul_norm_sq_tsum_grunskyMatrixCoeff`,
  `Complex.tsum_mul_norm_sq_tsum_grunskyMatrixCoeff_le`,
  `Complex.summable_tsum_grunskyMatrixCoeff_mul`, `Complex.norm_tsum_grunskyMatrixCoeff_sq_le`.

## References

* Jianjun Jin, *Sharp multiplier estimates for the higher-order Schwarzian derivatives of the
  Koebe function*, arXiv:2604.20326 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology

namespace Complex

private lemma dslope_ne_zero_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f)
    {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    dslope f w z ≠ 0 := by
  rcases eq_or_ne z w with rfl | hzw
  · rw [dslope_same]
    exact TauCeti.deriv_ne_zero_of_injOn hf.differentiableOn isOpen_ball hf.injOn hw
  · rw [dslope_of_ne _ hzw, slope_def_field]
    exact div_ne_zero (sub_ne_zero.mpr fun hfz ↦ hzw (hf.injOn hz hw hfz)) (sub_ne_zero.mpr hzw)

/-! ### Exterior inversion and Faber–Grunsky bridge -/

private lemma dslope_zero_ne_zero_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope f 0 z ≠ 0 :=
  dslope_ne_zero_of_isSchlicht hf hz (mem_ball_self one_pos)

/-- For $f \in \mathcal{S}$, the inverted exterior map $g(\zeta) = 1 / f(1 / \zeta)$ has an
exterior schlicht expansion on $\{1 < \|\zeta\|\}$ with $b_0 = -f''(0) / 2$. -/
theorem hasExteriorSchlichtExpansion_inv_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ∃ b : ℕ → ℂ, HasExteriorSchlichtExpansion (fun ζ ↦ (f ζ⁻¹)⁻¹) (-iteratedDeriv 2 f 0 / 2) b := by
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h_ne : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 → z ≠ 0 → f z ≠ 0 := fun hz hz0 hfz ↦
    hz0 (hf.injOn hz h0_mem (hfz.trans hf.map_zero.symm))
  have hinv_mem : ∀ {ζ : ℂ}, 1 < ‖ζ‖ → ζ⁻¹ ∈ Metric.ball (0 : ℂ) 1 := fun hζ ↦ by
    rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_one_of_one_lt₀ hζ
  let g : ℂ → ℂ := fun ζ ↦ (f ζ⁻¹)⁻¹
  have hg_diff : DifferentiableOn ℂ g {z : ℂ | 1 < ‖z‖} := fun ζ hζ ↦ by
    have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hζ)
    exact ((hf.differentiableOn ζ⁻¹ (hinv_mem hζ)).comp ζ
      (differentiableWithinAt_inv hζ0 {z : ℂ | 1 < ‖z‖})
      fun _ hw ↦ hinv_mem hw).inv (h_ne (hinv_mem hζ) (inv_ne_zero hζ0))
  have hg_inj : InjOn g {z : ℂ | 1 < ‖z‖} := fun ζ₁ hζ₁ ζ₂ hζ₂ heq ↦
    inv_inj.mp (hf.injOn (hinv_mem hζ₁) (hinv_mem hζ₂) (inv_inj.mp heq))
  let q : ℂ → ℂ := fun z ↦ (dslope f 0 z)⁻¹
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    ((differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr hf.differentiableOn).inv
      fun z hz ↦ dslope_zero_ne_zero_of_isSchlicht hf hz
  obtain ⟨Ff, hFf, hEf⟩ := ((hf.differentiableOn.analyticOnNhd isOpen_ball) 0
    h0_mem).exists_eq_sum_add_pow_mul 3
  have hds_eq : ∀ w : ℂ, dslope f 0 w =
      1 + (iteratedDeriv 2 f 0 / 2) * w + w ^ 2 * Ff w := fun w ↦ by
    rcases eq_or_ne w 0 with rfl | hw0
    · simp [hf.deriv_zero]
    · have he := hEf w
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, iteratedDeriv_zero,
        iteratedDeriv_one, hf.map_zero, hf.deriv_zero, Nat.factorial_zero, Nat.factorial_one,
        Nat.factorial_two, pow_zero, Nat.cast_one, div_one, pow_one, smul_eq_mul,
        Nat.cast_ofNat] at he
      rw [dslope_of_ne _ hw0, slope_def_field, hf.map_zero, sub_zero, sub_zero, he]
      field_simp [hw0]; ring
  have hds_deriv : deriv (dslope f 0) 0 = iteratedDeriv 2 f 0 / 2 := by
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 + (iteratedDeriv 2 f 0 / 2) * w)
        (iteratedDeriv 2 f 0 / 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (iteratedDeriv 2 f 0 / 2)).const_add 1
    have h2 : HasDerivAt (fun w : ℂ ↦ w ^ 2 * Ff w) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℂ)).fun_mul hFf.differentiableAt.hasDerivAt
    have hd : HasDerivAt (dslope f 0) (iteratedDeriv 2 f 0 / 2) 0 := by
      rw [funext hds_eq]; simpa using h1.fun_add h2
    exact hd.deriv
  have hq1 : deriv q 0 = -iteratedDeriv 2 f 0 / 2 := by
    have hd_ds := ((differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr
      hf.differentiableOn).differentiableAt (isOpen_ball.mem_nhds h0_mem)
    have hqi := hd_ds.hasDerivAt.fun_inv (dslope_zero_ne_zero_of_isSchlicht hf h0_mem)
    rw [hqi.deriv, hds_deriv, dslope_same, hf.deriv_zero]; ring
  let c : ℕ → ℂ := fun m ↦ (m.factorial : ℂ)⁻¹ * iteratedDeriv m q 0
  refine ⟨fun n ↦ c (n + 1), hasExteriorSchlichtExpansion_iff.mpr ⟨hg_diff, hg_inj, fun ζ hζ ↦ ?_⟩⟩
  have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hζ)
  have htay : HasSum (fun m : ℕ ↦ c m * (ζ⁻¹) ^ m) (q ζ⁻¹) :=
    (Complex.hasSum_taylorSeries_on_ball hq_diff (hinv_mem hζ)).congr_fun fun m ↦ by
      simp [c, smul_eq_mul]; ring
  have hc0 : c 0 = 1 := by simp [c, q, hf.deriv_zero]
  have hc1 : c 1 = -iteratedDeriv 2 f 0 / 2 := by simp [c, iteratedDeriv_one, hq1]
  have hshift := (hasSum_nat_add_iff' 2).mpr htay
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, hc0,
    pow_one, hc1] at hshift
  have hg_eq : g ζ - ζ - (-iteratedDeriv 2 f 0 / 2) =
      ζ * (q ζ⁻¹ - (1 + (-iteratedDeriv 2 f 0 / 2) * ζ⁻¹)) := by
    have hinv_ne : ζ⁻¹ ≠ 0 := inv_ne_zero hζ0
    have hfz_ne : f ζ⁻¹ ≠ 0 := h_ne (hinv_mem hζ) hinv_ne
    dsimp [g, q]; rw [dslope_of_ne _ hinv_ne, slope_def_field, hf.map_zero, sub_zero, sub_zero]
    field_simp [hζ0, hfz_ne]; ring
  rw [hg_eq]
  refine (hshift.mul_left ζ).congr_fun fun n ↦ ?_
  have hexp : ζ * (ζ⁻¹) ^ (n + 2) = ζ ^ (-((n + 1 : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_natCast, inv_pow, show n + 2 = (n + 1) + 1 by omega, pow_succ ζ (n + 1)]
    field_simp [hζ0]
  rw [show c (n + 1 + 1) = c (n + 2) by rfl, ← hexp]; ring

private lemma hasLaurentSeriesOnAnnulus_of_ball_hasSum {g : ℂ → ℂ} {a : ℕ → ℂ} {R : ℝ}
    (hR : 0 < R) (ha : ∀ z ∈ Metric.ball (0 : ℂ) R, HasSum (fun n : ℕ ↦ a n * z ^ n) (g z)) :
    TauCeti.HasLaurentSeriesOnAnnulus g (fun n : ℤ ↦ if 0 ≤ n then a n.toNat else 0)
      0 0 (ENNReal.ofReal R) := by
  refine ⟨le_rfl, by rw [ENNReal.ofReal_zero]; exact ENNReal.ofReal_pos.mpr hR, fun {z} hz ↦ ?_⟩
  have hz_ball : z ∈ Metric.ball (0 : ℂ) R := by
    have he := hz.1
    rw [mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hR] at he
    exact mem_ball_zero_iff.mpr he
  have hp : HasSum (fun n : ℕ ↦ (z - 0) ^ (n : ℤ) •
      (if 0 ≤ (n : ℤ) then a (n : ℤ).toNat else 0)) (g z) :=
    (ha z hz_ball).congr_fun fun n ↦ by
      simp only [sub_zero, zpow_natCast, smul_eq_mul, Nat.cast_nonneg, ↓reduceIte,
        Int.toNat_natCast]; ring
  have hn : HasSum (fun n : ℕ ↦ (z - 0) ^ (-((n : ℤ) + 1)) •
      (if 0 ≤ -((n : ℤ) + 1) then a (-((n : ℤ) + 1)).toNat else 0)) 0 := by
    simp_rw [show ∀ n : ℕ, ¬(0 : ℤ) ≤ -((n : ℤ) + 1) by omega, ite_false, smul_zero]
    exact hasSum_zero
  have htot := HasSum.of_nat_of_neg_add_one
    (f := fun n : ℤ ↦ (z - 0) ^ n • (if 0 ≤ n then a n.toNat else 0)) hp hn
  simpa only [add_zero] using htot

private lemma analyticOnNhd_of_ball_hasSum {g : ℂ → ℂ} {a : ℕ → ℂ}
    (ha : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (g z)) :
    AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1) := by
  have han := (hasLaurentSeriesOnAnnulus_of_ball_hasSum
    one_pos ha).analyticOnNhd_update_of_neg_eq_zero fun s ↦ by rw [ite_eq_right (by omega)]
  have ha0 : (if (0 : ℤ) ≤ 0 then a (0 : ℤ).toNat else 0) = g 0 :=
    ((hasSum_ite_eq 0 (a 0)).congr_fun fun n ↦ by rcases n with _ | n <;> simp).unique
      (ha 0 (mem_ball_self one_pos))
  rw [ha0, Function.update_eq_self] at han
  exact han.mono fun z hz ↦ by
    rw [mem_eball, edist_zero_right, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (mem_ball_zero_iff.mp hz)

private lemma hasSum_mul_deriv_taylor_ball {φ : ℂ → ℂ}
    (hφ : AnalyticOnNhd ℂ φ (Metric.ball 0 1)) {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun j : ℕ ↦ ((j : ℂ) * ((j.factorial : ℂ)⁻¹ * iteratedDeriv j φ 0)) * u ^ j)
      (u * deriv φ u) := by
  have ht := (Complex.hasSum_taylorSeries_on_ball hφ.deriv.differentiableOn hu).mul_left u
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, pow_zero, sub_zero, Nat.cast_add,
    Nat.cast_one]
  refine ht.congr_fun fun j ↦ ?_
  simp only [sub_zero, smul_eq_mul, iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, mul_inv]
  have hj1 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have hjf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [pow_succ u j]; push_cast; field_simp [hj1, hjf]

private lemma powerSeries_coeff_unique_ball {g : ℂ → ℂ} {a b : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (ha : ∀ z ∈ Metric.ball (0 : ℂ) R, HasSum (fun n : ℕ ↦ a n * z ^ n) (g z))
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) R, HasSum (fun n : ℕ ↦ b n * z ^ n) (g z)) : a = b := by
  have heq := (hasLaurentSeriesOnAnnulus_of_ball_hasSum hR ha).coeff_unique
    (hasLaurentSeriesOnAnnulus_of_ball_hasSum hR hb)
  ext n; simpa using congrFun heq (n : ℤ)

private lemma hasSum_cauchyProduct_ball {f₁ f₂ : ℂ → ℂ} {a b : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (ha : ∀ z ∈ Metric.ball (0 : ℂ) R, HasSum (fun n : ℕ ↦ a n * z ^ n) (f₁ z))
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) R, HasSum (fun n : ℕ ↦ b n * z ^ n) (f₂ z)) :
    ∀ z ∈ Metric.ball (0 : ℂ) R,
      HasSum (fun n : ℕ ↦ (PowerSeries.coeff n (PowerSeries.mk a * PowerSeries.mk b)) * z ^ n)
        (f₁ z * f₂ z) := by
  have hLa := hasLaurentSeriesOnAnnulus_of_ball_hasSum hR ha
  have hLb := hasLaurentSeriesOnAnnulus_of_ball_hasSum hR hb
  intro z hz
  rcases eq_or_ne z 0 with rfl | hz0
  · have ha0 : a 0 = f₁ 0 := ((hasSum_ite_eq 0 (a 0)).congr_fun fun n ↦ by
      rcases n with _ | n <;> simp).unique (ha 0 hz)
    have hb0 : b 0 = f₂ 0 := ((hasSum_ite_eq 0 (b 0)).congr_fun fun n ↦ by
      rcases n with _ | n <;> simp).unique (hb 0 hz)
    rw [← ha0, ← hb0]
    exact (hasSum_ite_eq 0 (a 0 * b 0)).congr_fun fun n ↦ by
      rcases n with _ | n <;> simp [PowerSeries.coeff_mul]
  · have hz_lt : ENNReal.ofReal ‖z‖ < ENNReal.ofReal R :=
      (ENNReal.ofReal_lt_ofReal_iff hR).mpr (mem_ball_zero_iff.mp hz)
    have hsa : Summable (fun n : ℕ ↦ ‖a n * z ^ n‖) := by
      simpa [norm_mul, norm_pow] using hLa.summable_norm_mul_pow (norm_pos_iff.mpr hz0) hz_lt
    have hsb : Summable (fun n : ℕ ↦ ‖b n * z ^ n‖) := by
      simpa [norm_mul, norm_pow] using hLb.summable_norm_mul_pow (norm_pos_iff.mpr hz0) hz_lt
    have hprod := hasSum_sum_range_mul_of_summable_norm hsa hsb
    rw [(ha z hz).tsum_eq, (hb z hz).tsum_eq] at hprod
    refine hprod.congr_fun fun n ↦ ?_
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [PowerSeries.coeff_mk]
    have hpow : z ^ n = z ^ k * z ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hk_le]
    rw [hpow]; ring

private lemma hasLaurentSeriesOnAnnulus_mul_hahn {f₁ f₂ : ℂ → ℂ} {A₁ A₂ : LaurentSeries ℂ}
    (hf₁ : TauCeti.HasLaurentSeriesOnAnnulus f₁ A₁.coeff 0 0 1)
    (hf₂ : TauCeti.HasLaurentSeriesOnAnnulus f₂ A₂.coeff 0 0 1) :
    TauCeti.HasLaurentSeriesOnAnnulus (fun w ↦ f₁ w * f₂ w) (A₁ * A₂).coeff 0 0 1 := by
  refine ⟨le_rfl, by simp, fun {w} hw ↦ ?_⟩
  have hw0 : w ≠ 0 := by simpa using hw.2
  have hw_lt : ENNReal.ofReal ‖w‖ < 1 := by
    have he := hw.1; rwa [mem_eball, edist_zero_right, ← ofReal_norm] at he
  have hs₁ : Summable (fun n : ℤ ↦ ‖(w - 0) ^ n • A₁.coeff n‖) := by
    simpa [sub_zero, norm_smul, norm_zpow, mul_comm] using
      hf₁.summable_norm_mul_zpow (norm_pos_iff.mpr hw0) hw_lt
  have hs₂ : Summable (fun n : ℤ ↦ ‖(w - 0) ^ n • A₂.coeff n‖) := by
    simpa [sub_zero, norm_smul, norm_zpow, mul_comm] using
      hf₂.summable_norm_mul_zpow (norm_pos_iff.mpr hw0) hw_lt
  have hprod := (tsum_mul_tsum_of_summable_norm hs₁ hs₂).symm
  rw [(hf₁.hasSum hw).tsum_eq, (hf₂.hasSum hw).tsum_eq] at hprod
  have hsum_prod : HasSum (fun p : ℤ × ℤ ↦ (w ^ p.1 * A₁.coeff p.1) * (w ^ p.2 * A₂.coeff p.2))
      (f₁ w * f₂ w) := by
    rw [← hprod]
    exact (summable_mul_of_summable_norm hs₁ hs₂).hasSum.congr_fun fun p ↦ by
      simp only [sub_zero, smul_eq_mul]
  let σ : ℤ × ℤ → ℤ := fun p ↦ p.1 + p.2
  refine ((Equiv.sigmaFiberEquiv σ).hasSum_iff.mpr hsum_prod).sigma fun a ↦ ?_
  let S : Finset {p : ℤ × ℤ // σ p = a} :=
    (Finset.antidiagonal A₁.isPWO_support A₂.isPWO_support a).subtype fun p ↦ σ p = a
  have hfin : HasSum (fun p : {p : ℤ × ℤ // σ p = a} ↦
      (w ^ p.val.1 * A₁.coeff p.val.1) * (w ^ p.val.2 * A₂.coeff p.val.2))
      (∑ p ∈ S, (w ^ p.val.1 * A₁.coeff p.val.1) * (w ^ p.val.2 * A₂.coeff p.val.2)) :=
    hasSum_sum_of_ne_finset_zero fun p hp ↦ by
      by_cases h1 : A₁.coeff p.val.1 = 0
      · simp [h1]
      · by_cases h2 : A₂.coeff p.val.2 = 0
        · simp [h2]
        · exact absurd (Finset.mem_subtype.mpr
            (Finset.mem_antidiagonal.mpr ⟨h1, h2, p.property⟩)) hp
  have hval : (∑ p ∈ S, (w ^ p.val.1 * A₁.coeff p.val.1) * (w ^ p.val.2 * A₂.coeff p.val.2)) =
      (w - 0) ^ a • (A₁ * A₂).coeff a := by
    have hsum_sub : (∑ p ∈ S, (w ^ p.val.1 * A₁.coeff p.val.1) * (w ^ p.val.2 * A₂.coeff p.val.2)) =
        ∑ ij ∈ Finset.antidiagonal A₁.isPWO_support A₂.isPWO_support a,
          (w ^ ij.1 * A₁.coeff ij.1) * (w ^ ij.2 * A₂.coeff ij.2) :=
      Finset.sum_bij (fun p _ ↦ p.val) (fun _ hp ↦ Finset.mem_subtype.mp hp)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun ij hij ↦ ⟨⟨ij, (Finset.mem_antidiagonal.mp hij).2.2⟩, Finset.mem_subtype.mpr hij, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsum_sub, HahnSeries.coeff_mul, sub_zero, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [← (Finset.mem_antidiagonal.mp hij).2.2, zpow_add₀ hw0]; ring
  rwa [hval] at hfin

private lemma hasLaurentSeriesOnAnnulus_eval_simplePole {g : ℂ → ℂ} {b₀ : ℂ} {b : ℕ → ℂ}
    (hg : HasExteriorSchlichtExpansion g b₀ b) (P : Polynomial ℂ) :
    TauCeti.HasLaurentSeriesOnAnnulus (fun w ↦ P.eval (g w⁻¹))
      (P.eval₂ HahnSeries.C
        (LaurentSeries.simplePoleLaurent (fun n ↦ if n = 0 then b₀ else b n))).coeff
      0 0 1 := by
  let c : ℕ → ℂ := fun n ↦ if n = 0 then b₀ else b n
  let S : LaurentSeries ℂ := LaurentSeries.simplePoleLaurent c
  have hLg : TauCeti.HasLaurentSeriesOnAnnulus (fun w ↦ g w⁻¹) S.coeff 0 0 1 := by
    refine ⟨le_rfl, by simp, fun {w} hw ↦ ?_⟩
    have hw0 : w ≠ 0 := by simpa using hw.2
    have hw1 : ‖w‖ < 1 := by
      have he := hw.1
      rwa [mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_one,
        ENNReal.ofReal_lt_ofReal_iff one_pos] at he
    have h1 : 1 < ‖w⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr hw0)).mpr hw1
    have hpos : HasSum (fun n : ℕ ↦ (w - 0) ^ (n : ℤ) • S.coeff (n : ℤ))
        (b₀ + (g w⁻¹ - w⁻¹ - b₀)) := by
      rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
      have hc0 : (w - 0) ^ ((0 : ℕ) : ℤ) • S.coeff ((0 : ℕ) : ℤ) = b₀ := by simp [S, c]
      rw [hc0, add_sub_cancel_left]
      refine ((hasExteriorSchlichtExpansion_iff.mp hg).2.2 h1).congr_fun fun n ↦ ?_
      simp only [S, LaurentSeries.coeff_simplePoleLaurent_natCast, c, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ↓reduceIte, sub_zero, zpow_natCast, smul_eq_mul, zpow_neg]
      simp only [inv_pow, inv_inv]; ring
    have hneg : HasSum (fun n : ℕ ↦ (w - 0) ^ (-((n : ℤ) + 1)) • S.coeff (-((n : ℤ) + 1))) w⁻¹ :=
      (hasSum_ite_eq 0 (w⁻¹ : ℂ)).congr_fun fun n ↦ by
        rcases n with _ | n
        · simp [S, LaurentSeries.coeff_simplePoleLaurent_neg_one]
        · rw [LaurentSeries.coeff_simplePoleLaurent_of_lt_neg_one _ (by omega)]; simp
    have htot := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ ↦ (w - 0) ^ n • S.coeff n) hpos hneg
    rwa [show b₀ + (g w⁻¹ - w⁻¹ - b₀) + w⁻¹ = g w⁻¹ by ring] at htot
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.eval_add, Polynomial.eval₂_add]; exact ihp.add ihq
  | monomial n a =>
    simp only [Polynomial.eval_monomial, Polynomial.eval₂_monomial]
    have hpow : ∀ k : ℕ, TauCeti.HasLaurentSeriesOnAnnulus (fun w ↦ (g w⁻¹) ^ k) (S ^ k).coeff
        0 0 1 := fun k ↦ by
      induction k with
      | zero =>
        refine ⟨le_rfl, by simp, fun {w} _ ↦ ?_⟩
        simpa [pow_zero] using (hasSum_ite_eq (0 : ℤ) (1 : ℂ)).congr_fun fun m ↦ by
          by_cases hm : m = 0 <;> simp [hm]
      | succ k ihk => simpa [pow_succ] using hasLaurentSeriesOnAnnulus_mul_hahn ihk hLg
    have hsmul := (hpow n).const_smul a
    simp only [smul_eq_mul] at hsmul
    rw [HahnSeries.C_mul_eq_smul,
      show (a • (LaurentSeries.simplePoleLaurent c) ^ n).coeff =
          fun m : ℤ ↦ a * (S ^ n).coeff m from
        funext fun m ↦ by simp [S]]
    exact hsmul

private lemma one_sub_inv_mul_ne_zero {w v : ℂ} (hw : 0 < ‖w‖) (hvw : ‖v‖ < ‖w‖) :
    1 - w⁻¹ * v ≠ 0 := fun h ↦ by
  have h1 : ‖w⁻¹ * v‖ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one]
  rw [norm_mul, norm_inv] at h1
  have h2 : ‖w‖ = ‖v‖ := by field_simp [hw.ne'] at h1; linarith
  linarith

/-- Bridge between formal polynomial Grunsky coefficients (`Polynomial.grunskyCoeff`) of the
inverted exterior map $g(\zeta) = 1 / f(1 / \zeta)$ and the analytic Grunsky matrix coefficients:
`grunskyCoeff c m k = -m * grunskyMatrixCoeff f m k` for $1 \le m$. -/
theorem grunskyCoeff_eq_neg_mul_grunskyMatrixCoeff {f : ℂ → ℂ} (hf : IsSchlicht f)
    {b₀ : ℂ} {b : ℕ → ℂ} (hg : HasExteriorSchlichtExpansion (fun ζ ↦ (f ζ⁻¹)⁻¹) b₀ b)
    {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    Polynomial.grunskyCoeff (fun n ↦ if n = 0 then b₀ else b n) m k =
      -(m : ℂ) * grunskyMatrixCoeff f m k := by
  let g : ℂ → ℂ := fun ζ ↦ (f ζ⁻¹)⁻¹
  let c : ℕ → ℂ := fun n ↦ if n = 0 then b₀ else b n
  have hpoint : ∀ w ∈ Metric.ball (0 : ℂ) 1, w ≠ 0 →
      (Polynomial.faberPoly c m).eval (g w⁻¹) = w ^ (-(m : ℤ)) - (m : ℂ) *
        ((m.factorial : ℂ)⁻¹ * iteratedDeriv m (fun u ↦ grunskyKernel f u w) 0) := by
    intro w hw hw0
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    let Hw : ℂ → ℂ := fun u ↦ if u = 0 then 1 else u * (g u⁻¹ - g w⁻¹)
    let Bw : ℕ → ℂ := fun j ↦ match j with | 0 => 1 | 1 => c 0 - g w⁻¹ | s + 2 => c (s + 1)
    have hHw_sum : ∀ u ∈ Metric.ball (0 : ℂ) 1, HasSum (fun j : ℕ ↦ Bw j * u ^ j) (Hw u) := by
      intro u hu; rcases eq_or_ne u 0 with rfl | hu0
      · simpa [Hw] using (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun j ↦ by
          rcases j with _ | j <;> simp [Bw]
      · have hu1 : 1 < ‖u⁻¹‖ := by
          rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr hu0)).mpr (mem_ball_zero_iff.mp hu)
        have hgs' : HasSum (fun s : ℕ ↦ c (s + 1) * u ^ (s + 2))
            (Hw u - (1 + (c 0 - g w⁻¹) * u)) := by
          have hraw := ((hasExteriorSchlichtExpansion_iff.mp hg).2.2 hu1).mul_left u
          rw [show u * (g u⁻¹ - u⁻¹ - b₀) = Hw u - (1 + (c 0 - g w⁻¹) * u) by
            simp only [Hw, c, ite_eq_right hu0, ite_true, mul_sub, mul_inv_cancel₀ hu0]; ring]
            at hraw
          refine hraw.congr_fun fun s ↦ ?_
          simp only [c, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zpow_neg,
            zpow_natCast]
          simp only [inv_pow, inv_inv, pow_succ u (s + 1)]; ring
        rw [← hasSum_nat_add_iff' 2]
        simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
          pow_one, Bw, add_sub_cancel] using hgs'
    have hHw_an : AnalyticOnNhd ℂ Hw (Metric.ball (0 : ℂ) 1) := analyticOnNhd_of_ball_hasSum hHw_sum
    have hHw_coeff : ∀ j : ℕ, (j.factorial : ℂ)⁻¹ * iteratedDeriv j Hw 0 = Bw j :=
      funext_iff.mp (powerSeries_coeff_unique_ball one_pos (fun u hu ↦
        (Complex.hasSum_taylorSeries_on_ball hHw_an.differentiableOn hu).congr_fun fun j ↦ by
          simp [smul_eq_mul]; ring) hHw_sum)
    let Kw : ℂ → ℂ := fun u ↦ u * deriv (fun x ↦ grunskyKernel f x w) u
    have hKw_an : AnalyticOnNhd ℂ (fun x ↦ grunskyKernel f x w) (Metric.ball 0 1) := fun u hu ↦
      (analyticOnNhd_grunskyKernel hf (u, w) ⟨hu, hw⟩).comp₂ analyticAt_id analyticAt_const
    let Rw : ℂ → ℂ := fun u ↦ (1 - w⁻¹ * u)⁻¹ - Kw u
    let rseq : ℕ → ℂ := fun j ↦ w ^ (-(j : ℤ)) - (j : ℂ) *
      ((j.factorial : ℂ)⁻¹ * iteratedDeriv j (fun x ↦ grunskyKernel f x w) 0)
    have hRw_sum : ∀ u ∈ Metric.ball (0 : ℂ) ‖w‖, HasSum (fun j : ℕ ↦ rseq j * u ^ j) (Rw u) := by
      intro u hu
      have huw : ‖w⁻¹ * u‖ < 1 := by
        rw [norm_mul, norm_inv]; exact (inv_mul_lt_one₀ hw_pos).mpr (mem_ball_zero_iff.mp hu)
      have hgeo' : HasSum (fun j : ℕ ↦ w ^ (-(j : ℤ)) * u ^ j) (1 - w⁻¹ * u)⁻¹ :=
        (hasSum_geometric_of_norm_lt_one huw).congr_fun fun j ↦ by simp [zpow_neg, inv_pow, mul_pow]
      have hu1 : u ∈ Metric.ball (0 : ℂ) 1 :=
        mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hu).trans hw1)
      simpa [rseq, sub_mul, Rw] using hgeo'.sub (hasSum_mul_deriv_taylor_ball hKw_an hu1)
    have hprod_id : ∀ u ∈ Metric.ball (0 : ℂ) ‖w‖, Rw u * Hw u = Hw u - u * deriv Hw u := by
      intro u hu; rcases eq_or_ne u 0 with rfl | hu0
      · simp [Rw, Kw, Hw]
      · have hu_norm : ‖u‖ < ‖w‖ := mem_ball_zero_iff.mp hu
        have hu1 : u ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hu_norm.trans hw1)
        have h1wu := one_sub_inv_mul_ne_zero hw_pos hu_norm
        have hHw_ne : Hw u ≠ 0 := by
          simp only [Hw, ite_eq_right hu0]
          refine mul_ne_zero hu0 (sub_ne_zero.mpr fun heq ↦ ?_)
          have hu1' : 1 < ‖u⁻¹‖ := by
            rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr hu0)).mpr (mem_ball_zero_iff.mp hu1)
          have hw1' : 1 < ‖w⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ hw_pos).mpr hw1
          have := inv_inj.mp ((hasExteriorSchlichtExpansion_iff.mp hg).2.1 hu1' hw1' heq)
          rw [this] at hu_norm; exact lt_irrefl _ hu_norm
        have hev_Q : (fun v ↦ grunskyQuotient f v w) =ᶠ[𝓝 u] fun v ↦ Hw v / (1 - w⁻¹ * v) := by
          filter_upwards [(isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hu, hu0⟩] with v hv
          have hv0 : v ≠ 0 := hv.2
          have hv_norm : ‖v‖ < ‖w‖ := mem_ball_zero_iff.mp hv.1
          have hv1 : v ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hv_norm.trans hw1)
          have hvw : v ≠ w := fun h ↦ by rw [h] at hv_norm; exact lt_irrefl _ hv_norm
          have hfv_ne : f v ≠ 0 := fun h ↦
            hv0 (hf.injOn hv1 (mem_ball_self one_pos) (h.trans hf.map_zero.symm))
          have hfw_ne : f w ≠ 0 := fun h ↦
            hw0 (hf.injOn hw (mem_ball_self one_pos) (h.trans hf.map_zero.symm))
          rw [grunskyQuotient_def, dslope_of_ne _ hvw, dslope_of_ne _ hv0, dslope_of_ne _ hw0,
            slope_def_field, slope_def_field, slope_def_field, hf.map_zero, sub_zero, sub_zero,
            sub_zero, sub_zero, show 1 - w⁻¹ * v = (w - v) / w by field_simp [hw0]]
          simp only [Hw, ite_eq_right hv0, g, inv_inv]
          field_simp [hv0, hw0, hvw, sub_ne_zero.mpr hvw.symm, hfv_ne, hfw_ne]; ring
        have hlin : HasDerivAt (fun v : ℂ ↦ 1 - w⁻¹ * v) (-w⁻¹) u := by
          simpa using ((hasDerivAt_id u).const_mul w⁻¹).const_sub 1
        have hdiv_d := ((hHw_an u hu1).differentiableAt.hasDerivAt).fun_div hlin h1wu
        have hKw_eq : Kw u = u * (deriv Hw u / Hw u + w⁻¹ / (1 - w⁻¹ * u)) := by
          dsimp [Kw]
          rw [(hasDerivAt_grunskyKernel_left hf hu1 hw).deriv, hev_Q.deriv_eq, hdiv_d.deriv,
            hev_Q.eq_of_nhds]
          have hwu_ne : w - u ≠ 0 := sub_ne_zero.mpr fun h ↦ by
            rw [h] at hu_norm; exact lt_irrefl _ hu_norm
          field_simp [hHw_ne, h1wu, hwu_ne]; ring
        dsimp [Rw]; rw [hKw_eq]
        rw [show (1 - w⁻¹ * u)⁻¹ - u * (deriv Hw u / Hw u + w⁻¹ / (1 - w⁻¹ * u)) =
            (1 - w⁻¹ * u) / (1 - w⁻¹ * u) - u * deriv Hw u / Hw u by ring,
          div_self h1wu]
        field_simp [hHw_ne]
    let rhs : ℕ → ℂ := fun j ↦ match j with
      | 0 => 1 | 1 => 0 | s + 2 => -((s + 1 : ℕ) : ℂ) * c (s + 1)
    have hrhs_sum : ∀ u ∈ Metric.ball (0 : ℂ) ‖w‖,
        HasSum (fun j : ℕ ↦ rhs j * u ^ j) (Hw u - u * deriv Hw u) := fun u hu ↦ by
      have hu1 : u ∈ Metric.ball (0 : ℂ) 1 :=
        mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hu).trans hw1)
      have hds := (hasSum_mul_deriv_taylor_ball hHw_an hu1).congr_fun fun j ↦ by rw [hHw_coeff j]
      refine ((hHw_sum u hu1).sub hds).congr_fun fun j ↦ ?_
      rcases j with _ | _ | s <;> [simp [Bw, rhs]; simp [Bw, rhs];
        (simp only [Bw, rhs, ← sub_mul]; congr 1; push_cast; ring)]
    have hprod_sum := hasSum_cauchyProduct_ball hw_pos hRw_sum
      (fun u hu ↦ hHw_sum u (mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hu).trans hw1)))
    have hPS_eq : PowerSeries.mk rseq * PowerSeries.mk Bw = PowerSeries.mk rhs := by
      ext j; rw [PowerSeries.coeff_mk]
      exact congrFun (powerSeries_coeff_unique_ball hw_pos (fun u hu ↦ by
        rw [← hprod_id u hu]; exact hprod_sum u hu) hrhs_sum) j
    let L2_poly : PowerSeries (Polynomial ℂ) :=
      1 + PowerSeries.C (Polynomial.C (c 0) - Polynomial.X) * PowerSeries.X +
        PowerSeries.mk fun n ↦ match n with | 0 | 1 => 0 | s + 2 => Polynomial.C (c (s + 1))
    let R_poly : PowerSeries (Polynomial ℂ) :=
      1 - PowerSeries.mk fun n ↦ match n with
        | 0 | 1 => 0 | s + 2 => Polynomial.C (((s + 1 : ℕ) : ℂ) * c (s + 1))
    have hfab := congrArg (PowerSeries.map (Polynomial.evalRingHom (g w⁻¹)))
      (Polynomial.faberPoly_generating_series c)
    change PowerSeries.map (Polynomial.evalRingHom (g w⁻¹))
        (PowerSeries.mk (Polynomial.faberPoly c) * L2_poly) =
      PowerSeries.map (Polynomial.evalRingHom (g w⁻¹)) R_poly at hfab
    have hL1 : PowerSeries.map (Polynomial.evalRingHom (g w⁻¹))
        (PowerSeries.mk (Polynomial.faberPoly c)) =
        PowerSeries.mk fun j ↦ (Polynomial.faberPoly c j).eval (g w⁻¹) := by ext j; simp
    have hL2 : PowerSeries.map (Polynomial.evalRingHom (g w⁻¹)) L2_poly =
        PowerSeries.mk Bw := by
      ext j; dsimp only [L2_poly]; rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
      rcases j with _ | _ | s <;> simp [Bw, PowerSeries.coeff_one]
    have hR : PowerSeries.map (Polynomial.evalRingHom (g w⁻¹)) R_poly =
        PowerSeries.mk rhs := by
      ext j; dsimp only [R_poly]; rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
      rcases j with _ | _ | s
      · simp [rhs]
      · simp [rhs, PowerSeries.coeff_one]
      · simp [rhs, PowerSeries.coeff_one]; ring
    rw [RingHom.map_mul, hL1, hL2, hR] at hfab
    have hunit : IsUnit (PowerSeries.mk Bw) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [Bw])
    have hm_eq := congrArg (PowerSeries.coeff m) (hunit.mul_right_cancel (hPS_eq.trans hfab.symm))
    simpa only [PowerSeries.coeff_mk] using hm_eq.symm
  let A_fab : LaurentSeries ℂ :=
    (Polynomial.faberPoly c m).eval₂ HahnSeries.C (LaurentSeries.simplePoleLaurent c)
  have hL_fab := hasLaurentSeriesOnAnnulus_eval_simplePole hg (Polynomial.faberPoly c m)
  let Φ : ℂ → ℂ := fun w ↦ w ^ (-(m : ℤ)) - (m : ℂ) *
    ((m.factorial : ℂ)⁻¹ * iteratedDeriv m (fun u ↦ grunskyKernel f u w) 0)
  have hΦ_eq : EqOn (fun w ↦ (Polynomial.faberPoly c m).eval (g w⁻¹)) Φ
      (Metric.eball (0 : ℂ) 1 \ Metric.closedBall 0 0) := fun w hw ↦ by
    have he := hw.1
    rw [mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff one_pos] at he
    exact hpoint w (mem_ball_zero_iff.mpr he) (by simpa using hw.2)
  let rhs_fun : ℂ → ℂ := fun w ↦ -(m : ℂ) *
    ((m.factorial : ℂ)⁻¹ * iteratedDeriv m (fun u ↦ grunskyKernel f u w) 0)
  have hrhs_diff : DifferentiableOn ℂ rhs_fun (Metric.ball 0 1) := by
    refine DifferentiableOn.const_mul (DifferentiableOn.const_mul (fun w hw ↦ ?_) _) _
    have han := analyticOnNhd_bidisc_iteratedDeriv (analyticOnNhd_grunskyKernel hf) m 0
      (0, w) ⟨mem_ball_self one_pos, hw⟩
    simpa [Function.comp_def, iteratedDeriv_zero] using (han.differentiableAt.hasFDerivAt.comp w
      ((hasFDerivAt_const (0 : ℂ) w).prodMk (hasFDerivAt_id w))).differentiableAt
      |>.differentiableWithinAt
  have hL_rhs : TauCeti.HasLaurentSeriesOnAnnulus rhs_fun
      (fun n : ℤ ↦ if 0 ≤ n then (n.toNat.factorial : ℂ)⁻¹ *
        iteratedDeriv n.toNat rhs_fun 0 else 0) 0 0 1 := by
    have hL_raw := hasLaurentSeriesOnAnnulus_of_ball_hasSum
      (a := fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n rhs_fun 0) one_pos fun w hw ↦
        (Complex.hasSum_taylorSeries_on_ball hrhs_diff hw).congr_fun fun n ↦ by
          simp only [sub_zero, smul_eq_mul]; ring
    rwa [ENNReal.ofReal_one] at hL_raw
  have hL_pole : TauCeti.HasLaurentSeriesOnAnnulus (fun w : ℂ ↦ w ^ (-(m : ℤ)))
      (fun n : ℤ ↦ if n = -(m : ℤ) then 1 else 0) 0 0 1 := by
    simpa [sub_zero, smul_eq_mul] using
      TauCeti.HasLaurentSeriesOnAnnulus.sub_zpow_smul (1 : ℂ) 0 (-(m : ℤ)) le_rfl (by simp)
  have hL_Φ : TauCeti.HasLaurentSeriesOnAnnulus Φ
      (fun n : ℤ ↦ (if n = -(m : ℤ) then 1 else 0) +
        (if 0 ≤ n then (n.toNat.factorial : ℂ)⁻¹ * iteratedDeriv n.toNat rhs_fun 0 else 0))
      0 0 1 := (hL_pole.add hL_rhs).congr fun w _ ↦ by dsimp [Φ, rhs_fun]; ring
  have hcoeff_eq := congrFun ((hL_fab.congr hΦ_eq).coeff_unique hL_Φ) (k : ℤ)
  rw [Polynomial.grunskyCoeff_def]
  change A_fab.coeff (k : ℤ) = -(m : ℂ) * grunskyMatrixCoeff f m k
  rw [hcoeff_eq, ite_eq_right (by omega : (k : ℤ) ≠ -(m : ℤ)), zero_add]
  simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
  have hrhs_it : iteratedDeriv k rhs_fun 0 = -(m : ℂ) * ((m.factorial : ℂ)⁻¹ *
      iteratedDeriv k (fun w ↦ iteratedDeriv m (fun u ↦ grunskyKernel f u w) 0) 0) := by
    have hfun : rhs_fun = fun w ↦ (-(m : ℂ) * (m.factorial : ℂ)⁻¹) *
        iteratedDeriv m (fun u ↦ grunskyKernel f u w) 0 := by ext w; dsimp [rhs_fun]; ring
    rw [hfun, iteratedDeriv_const_mul_field]; ring
  rw [hrhs_it, grunskyMatrixCoeff_comm hf m k, grunskyMatrixCoeff_def,
    iteratedDeriv_bidisc_comm (analyticOnNhd_grunskyKernel hf) m k (mem_ball_self one_pos)
      (mem_ball_self one_pos)]; ring

/-! ### Green's theorem and Grunsky inequalities -/

private lemma fourierCoeffOn_circleMap_of_hasLaurentSeries {ψ : ℂ → ℂ} {a : ℤ → ℂ}
    (hL : TauCeti.HasLaurentSeriesOnAnnulus (fun w ↦ ψ w⁻¹) a 0 0 1) {r : ℝ} (hr : 1 < r)
    (n : ℤ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ ψ (circleMap 0 r θ)) n =
        r ^ n * a (-n) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hrinv_pos : 0 < r⁻¹ := inv_pos.mpr hr0
  have hrinv_lt : ENNReal.ofReal r⁻¹ < 1 := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (inv_lt_one_of_one_lt₀ hr)
  rw [← hL.circleLaurentCoeff_eq hrinv_pos hrinv_lt (-n), TauCeti.circleLaurentCoeff_def]
  have h1 := TauCeti.circleIntegral_sub_zpow_sub_one_smul (fun w ↦ ψ w⁻¹) 0 hrinv_pos.ne' n
  rw [show -(-n) = n by ring] at *; simp only [sub_zero, smul_eq_mul] at h1 ⊢
  rw [h1, AddCircle.fourierCoeffOn_eq_integral]
  have hsub := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2 * Real.pi)
    (f := fun θ : ℝ ↦
      AddCircle.fourier (-n) (θ : AddCircle (2 * Real.pi - 0)) * ψ (circleMap 0 r θ))
    (2 * Real.pi)
  simp only [sub_self, sub_zero, real_smul, smul_eq_mul] at hsub ⊢
  rw [← hsub]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hint : (∫ θ in 0..2 * Real.pi, (r : ℂ) ^ n *
        (circleMap 0 r⁻¹ θ ^ n * ψ (circleMap 0 r⁻¹ θ)⁻¹)) =
      ∫ θ in 0..2 * Real.pi,
        AddCircle.fourier (-n) ((2 * Real.pi - θ : ℝ) : AddCircle (2 * Real.pi - 0)) *
          ψ (circleMap 0 r (2 * Real.pi - θ)) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hcmap : (circleMap 0 r⁻¹ θ)⁻¹ = circleMap 0 r (2 * Real.pi - θ) := by
      simp only [circleMap, zero_add, ofReal_inv, mul_inv, inv_inv]
      rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_comm (r : ℂ),
        sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, one_div]; ring
    have hfour : AddCircle.fourier (-n) ((2 * Real.pi - θ : ℝ) : AddCircle (2 * Real.pi - 0)) =
        Complex.exp ((n : ℂ) * θ * I) := by
      rw [AddCircle.fourier_coe_apply]
      rw [show 2 * Real.pi * I * (-n : ℤ) * ((2 * Real.pi - θ : ℝ) : ℂ) /
          ((2 * Real.pi - 0 : ℝ) : ℂ) =
          ((-n : ℤ) : ℂ) * (2 * Real.pi * I) + (n : ℂ) * θ * I by
          push_cast; field_simp [hpi]; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
    have hpow : (r : ℂ) ^ n * circleMap 0 r⁻¹ θ ^ n = Complex.exp ((n : ℂ) * θ * I) := by
      simp only [circleMap, zero_add, ofReal_inv, mul_zpow, inv_zpow, ← Complex.exp_intCast_mul]
      rw [← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero n hrC), one_mul]; congr 1; ring
    rw [hcmap, hfour, ← mul_assoc, hpow]
  rw [intervalIntegral.integral_const_mul] at hint
  have hmul_rhs : (r : ℂ) ^ n * ((2 * Real.pi * I : ℂ)⁻¹ * (I * ∫ θ in (0 : ℝ)..2 * Real.pi,
      circleMap 0 r⁻¹ θ ^ n * ψ (circleMap 0 r⁻¹ θ)⁻¹)) =
      ((2 * Real.pi * I : ℂ)⁻¹ * I) * ((r : ℂ) ^ n * ∫ θ in (0 : ℝ)..2 * Real.pi,
        circleMap 0 r⁻¹ θ ^ n * ψ (circleMap 0 r⁻¹ θ)⁻¹) := by ring
  rw [hmul_rhs, hint]
  rw [show ((1 / (2 * Real.pi) : ℝ) : ℂ) = (2 * Real.pi * I : ℂ)⁻¹ * I by
    push_cast; field_simp [hpi, I_ne_zero]]

private lemma exterior_circle_curve_props {φ : ℂ → ℂ}
    (hφd : DifferentiableOn ℂ φ {z : ℂ | 1 < ‖z‖}) {r : ℝ} (hr : 1 < r) :
    let γ : ℝ → ℂ := fun θ ↦ φ (circleMap 0 r θ)
    AbsolutelyContinuousOnInterval γ 0 (2 * Real.pi) ∧ γ 0 = γ (2 * Real.pi) ∧
      (∀ θ : ℝ, HasDerivAt γ ((circleMap 0 r θ * I) • deriv φ (circleMap 0 r θ)) θ) ∧
      MemLp (fun θ : ℝ ↦ (circleMap 0 r θ * I) • deriv φ (circleMap 0 r θ)) 2
        (volume.restrict (Ioc 0 (2 * Real.pi))) := by
  intro γ
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hopen : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hmem : ∀ θ : ℝ, circleMap 0 r θ ∈ {z : ℂ | 1 < ‖z‖} := fun θ ↦ by
    simp [norm_circleMap_zero, abs_of_pos hr0, hr]
  have hcont_γ' : Continuous (fun θ ↦ (circleMap 0 r θ * I) • deriv φ (circleMap 0 r θ)) :=
    Continuous.smul ((continuous_circleMap 0 r).mul continuous_const)
      ((hφd.deriv hopen).continuousOn.comp_continuous (continuous_circleMap 0 r) hmem)
  refine ⟨(TauCeti.absolutelyContinuousOnInterval_circleMap 0 r 0 (2 * Real.pi)).comp_of_contDiffAt
      fun _ ⟨θ, _, hθ⟩ ↦ ((hφd.contDiffOn hopen).contDiffAt
        (hopen.mem_nhds (hθ ▸ hmem θ))).restrict_scalars ℝ, ?_,
    fun θ ↦ ((hφd.differentiableAt (hopen.mem_nhds (hmem θ))).hasDerivAt).scomp θ
      (hasDerivAt_circleMap 0 r θ),
    (hcont_γ'.continuousOn.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self).mono_exponent le_top⟩
  change φ (circleMap 0 r 0) = φ (circleMap 0 r (2 * Real.pi))
  rw [show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, (periodic_circleMap 0 r) 0]

private lemma signedArea_circleMap_of_hasLaurentSeries {ψ : ℂ → ℂ} {a : ℤ → ℂ}
    (hL : TauCeti.HasLaurentSeriesOnAnnulus (fun w ↦ ψ w⁻¹) a 0 0 1) {N : ℕ}
    (hvan : ∀ n : ℕ, N < n → a (-n) = 0) {r : ℝ} (hr : 1 < r) :
    HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ‖a (k + 1)‖ ^ 2 * r ^ (-(2 * (k + 1 : ℤ))))
      ((∑ n ∈ Finset.range (N + 1), (n : ℝ) * ‖a (-n)‖ ^ 2 * r ^ (2 * n)) -
        TauCeti.signedArea (fun θ ↦ ψ (circleMap 0 r θ)) 0 (2 * Real.pi) / Real.pi) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hψ_diff : DifferentiableOn ℂ ψ {z : ℂ | 1 < ‖z‖} := fun ζ hζ ↦ by
    have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hζ)
    have hinv_mem : ∀ {z : ℂ}, 1 < ‖z‖ → z⁻¹ ∈ Metric.eball (0 : ℂ) 1 \ Metric.closedBall 0 0 :=
      fun hz ↦ ⟨by
        rw [mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_one,
          ENNReal.ofReal_lt_ofReal_iff one_pos, norm_inv]
        exact inv_lt_one_of_one_lt₀ hz, by simp [norm_pos_iff.mp (zero_lt_one.trans hz)]⟩
    exact ((hL.differentiableOn ζ⁻¹ (hinv_mem hζ)).comp ζ
      (differentiableWithinAt_inv hζ0 {z : ℂ | 1 < ‖z‖}) fun _ hz ↦ hinv_mem hz).congr
      (fun _ _ ↦ by simp) (by simp)
  obtain ⟨hAC, hclosed, hderiv, hL2⟩ := exterior_circle_curve_props hψ_diff hr
  let γ : ℝ → ℂ := fun θ ↦ ψ (circleMap 0 r θ)
  have harea := TauCeti.hasSum_mul_sq_fourierCoeffOn_signedArea Real.two_pi_pos hAC
    (Eventually.of_forall fun θ _ ↦ hderiv θ) hclosed hL2
  have hcoeff := fun n : ℤ ↦ fourierCoeffOn_circleMap_of_hasLaurentSeries hL hr n
  have hpos : HasSum (fun n : ℕ ↦ Real.pi * ((n : ℤ) : ℝ) *
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos γ (n : ℤ)‖ ^ 2)
      (Real.pi * ∑ n ∈ Finset.range (N + 1), (n : ℝ) * ‖a (-n)‖ ^ 2 * r ^ (2 * n)) := by
    have hfin : HasSum (fun n : ℕ ↦ Real.pi * ((n : ℤ) : ℝ) *
        ‖AddCircle.fourierCoeffOn Real.two_pi_pos γ (n : ℤ)‖ ^ 2)
        (∑ n ∈ Finset.range (N + 1), Real.pi * ((n : ℤ) : ℝ) *
          ‖AddCircle.fourierCoeffOn Real.two_pi_pos γ (n : ℤ)‖ ^ 2) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by
        rw [hcoeff (n : ℤ), hvan n (Nat.lt_succ_iff.mp (by simpa [Finset.mem_range] using hn))]
        simp
    have hval : (∑ n ∈ Finset.range (N + 1), Real.pi * ((n : ℤ) : ℝ) *
        ‖AddCircle.fourierCoeffOn Real.two_pi_pos γ (n : ℤ)‖ ^ 2) =
        Real.pi * ∑ n ∈ Finset.range (N + 1), (n : ℝ) * ‖a (-n)‖ ^ 2 * r ^ (2 * n) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hcoeff (n : ℤ), norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        mul_pow, zpow_natCast, ← pow_mul, mul_comm n 2]; simp; ring
    rwa [hval] at hfin
  have hneg_sum : Summable (fun k : ℕ ↦ Real.pi * ((-((k : ℤ) + 1) : ℤ) : ℝ) *
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos γ (-((k : ℤ) + 1))‖ ^ 2) :=
    harea.summable.comp_injective fun _ _ h ↦ by omega
  have hneg := hneg_sum.hasSum
  have heq := harea.unique (HasSum.of_nat_of_neg_add_one
    (f := fun n : ℤ ↦ Real.pi *
        (n : ℝ) * ‖AddCircle.fourierCoeffOn Real.two_pi_pos γ n‖ ^ 2) hpos hneg)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hrhs : -Real.pi⁻¹ * (∑' k : ℕ, Real.pi * ((-((k : ℤ) + 1) : ℤ) : ℝ) *
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos γ (-((k : ℤ) + 1))‖ ^ 2) =
      (∑ n ∈ Finset.range (N + 1), (n : ℝ) * ‖a (-n)‖ ^ 2 * r ^ (2 * n)) -
        TauCeti.signedArea γ 0 (2 * Real.pi) / Real.pi := by
    have hts : (∑' k : ℕ, Real.pi * ((-((k : ℤ) + 1) : ℤ) : ℝ) *
        ‖AddCircle.fourierCoeffOn Real.two_pi_pos γ (-((k : ℤ) + 1))‖ ^ 2) =
        TauCeti.signedArea γ 0 (2 * Real.pi) -
          Real.pi * ∑ n ∈ Finset.range (N + 1), (n : ℝ) * ‖a (-n)‖ ^ 2 * r ^ (2 * n) := by linarith
    rw [hts]; field_simp [hpi]; ring
  refine (hrhs ▸ hneg.mul_left (-Real.pi⁻¹)).congr_fun fun k ↦ ?_
  rw [hcoeff (-((k : ℤ) + 1))]
  simp only [neg_neg, norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hr0.le, mul_pow,
    Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one]
  rw [show (r ^ (-((k : ℤ) + 1))) ^ 2 = r ^ (-(2 * (k + 1 : ℤ))) by
    rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring]
  field_simp [hpi]; push_cast; ring

private lemma green_signedArea_poly_nonneg {f : ℂ → ℂ} {b₀ : ℂ} {b : ℕ → ℂ}
    (hg : HasExteriorSchlichtExpansion (fun ζ ↦ (f ζ⁻¹)⁻¹) b₀ b)
    (P : Polynomial ℂ) {r : ℝ} (hr : 1 < r) :
    0 ≤ TauCeti.signedArea (fun θ ↦ P.eval (f (circleMap 0 r θ)⁻¹)⁻¹) 0 (2 * Real.pi) := by
  let g : ℂ → ℂ := fun ζ ↦ (f ζ⁻¹)⁻¹
  let η : ℝ → ℂ := fun θ ↦ g (circleMap 0 r θ)
  let Φ : ℂ → ℂ := fun w ↦ P.eval w
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hg_diff := (hasExteriorSchlichtExpansion_iff.mp hg).1
  have hg_inj := (hasExteriorSchlichtExpansion_iff.mp hg).2.1
  obtain ⟨hAC, hclosed, hηd, _⟩ := exterior_circle_curve_props hg_diff hr
  have hinj : InjOn η (Ico 0 (2 * Real.pi)) := fun θ₁ hθ₁ θ₂ hθ₂ heq ↦
    injOn_circleMap_of_abs_sub_le' hr0.ne' (by linarith) hθ₁ hθ₂
      (hg_inj (by simp [norm_circleMap_zero, abs_of_pos hr0, hr])
        (by simp [norm_circleMap_zero, abs_of_pos hr0, hr]) heq)
  let c : ℕ → ℂ := fun n ↦ if n = 0 then b₀ else b n
  have hLg : TauCeti.HasLaurentSeriesOnAnnulus (fun w ↦ g w⁻¹)
      (LaurentSeries.simplePoleLaurent c).coeff 0 0 1 := by
    dsimp only [g, c]
    simpa only [Polynomial.eval_X, Polynomial.eval₂_X] using
      hasLaurentSeriesOnAnnulus_eval_simplePole hg Polynomial.X
  have hArea_sum := signedArea_circleMap_of_hasLaurentSeries hLg (N := 1) (fun n hn ↦
    LaurentSeries.coeff_simplePoleLaurent_of_lt_neg_one c (by omega)) hr
  have hsum_le : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * ‖(LaurentSeries.simplePoleLaurent c).coeff
      (k + 1 : ℤ)‖ ^ 2 * r ^ (-(2 * (k + 1 : ℤ)))) ≤ 1 := by
    refine (hArea_sum.summable.tsum_le_tsum (fun k ↦ ?_)
      (summable_mul_norm_sq_of_hasExteriorSchlichtExpansion hg)).trans
      (tsum_mul_norm_sq_le_one_of_hasExteriorSchlichtExpansion hg)
    rw [show (k + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl,
      LaurentSeries.coeff_simplePoleLaurent_natCast]
    simp only [c, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    exact mul_le_of_le_one_right (by positivity) (zpow_le_one_of_nonpos₀ hr.le (by omega))
  have hArea_pos : 0 < TauCeti.signedArea η 0 (2 * Real.pi) := by
    have hts := hArea_sum.tsum_eq
    have hfin : ∑ n ∈ Finset.range 2, (n : ℝ) * ‖(LaurentSeries.simplePoleLaurent c).coeff
        (-n)‖ ^ 2 * r ^ (2 * n) = r ^ 2 := by
      simp [Finset.sum_range_succ, LaurentSeries.coeff_simplePoleLaurent_neg_one]
    rw [hfin] at hts
    have hr2 : 1 < r ^ 2 := one_lt_pow₀ hr two_ne_zero
    exact (div_pos_iff_of_pos_right Real.pi_pos).mp (by linarith)
  have hjs := hAC.signedArea_eq_jordanSign_mul_volume_real Real.two_pi_pos hclosed hinj
  have hjs1 : TauCeti.Contour.jordanSign η 0 (2 * Real.pi) = 1 := by
    rcases hAC.jordanSign_eq_one_or_neg_one Real.two_pi_pos hclosed hinj with h1 | hneg
    · exact h1
    · exfalso
      have hvol : (0 : ℝ) ≤ volume.real
          (TauCeti.filledHull (η '' uIcc 0 (2 * Real.pi)) \ η '' uIcc 0 (2 * Real.pi)) :=
        measureReal_nonneg
      change TauCeti.signedArea η 0 (2 * Real.pi) =
        ↑(TauCeti.Contour.jordanSign η 0 (2 * Real.pi)) * volume.real
          (TauCeti.filledHull (η '' uIcc 0 (2 * Real.pi)) \ η '' uIcc 0 (2 * Real.pi)) at hjs
      rw [hneg, Int.cast_neg, Int.cast_one] at hjs
      linarith
  have hw_eq : TauCeti.Green.windingWeight η 0 (2 * Real.pi) =
      (TauCeti.filledHull (η '' uIcc 0 (2 * Real.pi)) \ (η '' uIcc 0 (2 * Real.pi))).indicator
        (fun _ ↦ (1 : ℝ)) := by
    simpa only [Int.cast_one] using
      hAC.windingWeight_eq_indicator_of_index hclosed (1 : ℤ) fun z hz ↦ by
        rw [hAC.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff Real.two_pi_pos hclosed hinj hz,
          hjs1]
  let Z : ℂ → ℂ := fun w ↦ star (Φ w) * deriv Φ w
  let Pv : ℂ → ℝ := fun w ↦ (1 / 2 : ℝ) * (Z w).im
  let Qv : ℂ → ℝ := fun w ↦ (1 / 2 : ℝ) * (Z w).re
  have hΦ_diff : Differentiable ℂ Φ := by
    have heq : Φ = fun w : ℂ ↦ ∑ i ∈ P.support, P.coeff i * w ^ i := by
      ext w; simp [Φ, Polynomial.eval_eq_sum, Polynomial.sum_def]
    rw [heq]; fun_prop
  have hΦ_cd : ContDiff ℂ (⊤ : ℕ∞) Φ := hΦ_diff.contDiff
  have hdΦ_diff : Differentiable ℂ (deriv Φ) :=
    (hΦ_cd.iterate_deriv 1).differentiable (by simp)
  have hZ_cd : ContDiff ℝ 1 Z :=
    ((Complex.conjCLE.contDiff.comp (hΦ_cd.restrict_scalars ℝ)).mul
      ((hdΦ_diff.contDiff : ContDiff ℂ (⊤ : ℕ∞) (deriv Φ)).restrict_scalars ℝ)).of_le
        (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  have hP_cd : ContDiff ℝ 1 Pv := contDiff_const.mul (Complex.imCLM.contDiff.comp hZ_cd)
  have hQ_cd : ContDiff ℝ 1 Qv := contDiff_const.mul (Complex.reCLM.contDiff.comp hZ_cd)
  obtain ⟨_, _, hgreen⟩ := TauCeti.Green.green_ac Real.two_pi_pos hAC hclosed hP_cd hQ_cd
  have hcurl : ∀ w : ℂ, TauCeti.Green.curl Pv Qv w = ‖deriv Φ w‖ ^ 2 := fun w ↦ by
    rw [TauCeti.Green.curl_eq_deriv_slices ((hP_cd.differentiable one_ne_zero) w)
      ((hQ_cd.differentiable one_ne_zero) w)]
    have hxd : HasDerivAt (fun x : ℝ ↦ (⟨x, w.im⟩ : ℂ)) 1 w.re :=
      (((Complex.ofRealCLM.hasDerivAt (x := w.re)).add_const ((w.im : ℂ) * I)).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by apply Complex.ext <;> simp)).congr_deriv (by simp)
    have hyd : HasDerivAt (fun y : ℝ ↦ (⟨w.re, y⟩ : ℂ)) I w.im :=
      ((((Complex.ofRealCLM.hasDerivAt (x := w.im)).mul_const I).const_add
        (w.re : ℂ)).congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ by apply Complex.ext <;> simp)).congr_deriv (by simp)
    have hQx := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt w.re
      ((Complex.conjCLE.hasFDerivAt.comp_hasDerivAt w.re
        (((hΦ_diff w).hasDerivAt).scomp w.re hxd)).fun_mul
        (((hdΦ_diff w).hasDerivAt).scomp w.re hxd))).const_mul (1 / 2 : ℝ)
    have hPy := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt w.im
      ((Complex.conjCLE.hasFDerivAt.comp_hasDerivAt w.im
        (((hΦ_diff w).hasDerivAt).scomp w.im hyd)).fun_mul
        (((hdΦ_diff w).hasDerivAt).scomp w.im hyd))).const_mul (1 / 2 : ℝ)
    have hQx_d : deriv (fun x : ℝ ↦ Qv ⟨x, w.im⟩) w.re = _ := hQx.deriv
    have hPy_d : deriv (fun y : ℝ ↦ Pv ⟨w.re, y⟩) w.im = _ := hPy.deriv
    rw [hQx_d, hPy_d, Complex.sq_norm, Complex.normSq_apply]
    change _ = (deriv Φ w).re * (deriv Φ w).re + (deriv Φ w).im * (deriv Φ w).im
    simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]; ring
  have hcirc : TauCeti.signedArea (Φ ∘ η) 0 (2 * Real.pi) =
      ∫ θ in (0 : ℝ)..2 * Real.pi, TauCeti.Green.circulationFun Pv Qv η θ := by
    rw [TauCeti.signedArea_eq_of_ae_hasDerivAt (γ' := fun θ ↦ deriv Φ (η θ) *
        ((circleMap 0 r θ * I) • deriv g (circleMap 0 r θ))) (Eventually.of_forall fun θ _ ↦
          ((hΦ_diff (η θ)).hasDerivAt.scomp θ (hηd θ)).congr_deriv
            (by dsimp [g]; ring)),
      ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [TauCeti.Green.circulationFun, (hηd θ).deriv]
    simp only [Pv, Qv, Z, Function.comp_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]; ring
  rw [show (fun θ ↦ P.eval (f (circleMap 0 r θ)⁻¹)⁻¹) = Φ ∘ η from rfl, hcirc, hgreen, hw_eq]
  refine integral_nonneg fun w ↦ mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) w) ?_
  rw [hcurl w]; positivity

private lemma finite_grunsky_core {f : ℂ → ℂ} (hf : IsSchlicht f) (N : ℕ) (x : ℕ → ℂ) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) *
      ‖∑ n ∈ Finset.range N, grunskyMatrixCoeff f (n + 1) (k + 1) * x (n + 1)‖ ^ 2) ∧
      (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) *
        ‖∑ n ∈ Finset.range N, grunskyMatrixCoeff f (n + 1) (k + 1) * x (n + 1)‖ ^ 2) ≤
        ∑ n ∈ Finset.range N, ‖x (n + 1)‖ ^ 2 / ((n + 1 : ℕ) : ℝ) := by
  obtain ⟨b, hg⟩ := hasExteriorSchlichtExpansion_inv_of_isSchlicht hf
  let c : ℕ → ℂ := fun n ↦ if n = 0 then -iteratedDeriv 2 f 0 / 2 else b n
  let P : Polynomial ℂ := ∑ n ∈ Finset.range N,
    Polynomial.C (x (n + 1) / ((n + 1 : ℕ) : ℂ)) * Polynomial.faberPoly c (n + 1)
  let a : ℤ → ℂ := (P.eval₂ HahnSeries.C (LaurentSeries.simplePoleLaurent c)).coeff
  have hLP := hasLaurentSeriesOnAnnulus_eval_simplePole hg P
  have ha_eq : ∀ j : ℤ, a j = ∑ n ∈ Finset.range N, (x (n + 1) / ((n + 1 : ℕ) : ℂ)) *
      ((Polynomial.faberPoly c (n + 1)).eval₂ HahnSeries.C
        (LaurentSeries.simplePoleLaurent c)).coeff j := fun j ↦ by
    have heval_sum : ∀ s : Finset ℕ,
        (∑ n ∈ s, Polynomial.C (x (n + 1) / ((n + 1 : ℕ) : ℂ)) *
          Polynomial.faberPoly c (n + 1)).eval₂ HahnSeries.C (LaurentSeries.simplePoleLaurent c) =
        ∑ n ∈ s, (Polynomial.C (x (n + 1) / ((n + 1 : ℕ) : ℂ)) *
          Polynomial.faberPoly c (n + 1)).eval₂ HahnSeries.C
            (LaurentSeries.simplePoleLaurent c) := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons m s _ ih => rw [Finset.sum_cons, Polynomial.eval₂_add, ih, Finset.sum_cons]
    dsimp only [a, P]; rw [heval_sum]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, HahnSeries.coeff_sum,
      HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  have hvan : ∀ n : ℕ, N < n → a (-n) = 0 := fun n hn ↦ by
    rw [ha_eq]; refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    rw [Polynomial.coeff_eval₂_faberPoly_simplePoleLaurent_of_nonpos c (m + 1) (by omega),
      ite_eq_right (by omega), mul_zero]
  have ha_neg : ∀ n : ℕ, a (-((n + 1 : ℕ) : ℤ)) =
      if n < N then x (n + 1) / ((n + 1 : ℕ) : ℂ) else 0 := fun n ↦ by
    rw [ha_eq]; by_cases hn : n < N
    · rw [ite_eq_left hn, Finset.sum_eq_single n]
      · rw [Polynomial.coeff_eval₂_faberPoly_simplePoleLaurent_of_nonpos c (n + 1) (by omega),
          ite_eq_left rfl, mul_one]
      · intro m _ hmn
        rw [Polynomial.coeff_eval₂_faberPoly_simplePoleLaurent_of_nonpos c (m + 1) (by omega),
          ite_eq_right (by omega), mul_zero]
      · exact fun h ↦ absurd (Finset.mem_range.mpr hn) h
    · rw [ite_eq_right hn]; refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      rw [Polynomial.coeff_eval₂_faberPoly_simplePoleLaurent_of_nonpos c (m + 1) (by omega),
        ite_eq_right (by omega), mul_zero]
  have ha_pos : ∀ k : ℕ, ‖a ((k + 1 : ℕ) : ℤ)‖ =
      ‖∑ n ∈ Finset.range N, grunskyMatrixCoeff f (n + 1) (k + 1) * x (n + 1)‖ := fun k ↦ by
    rw [ha_eq, ← norm_neg, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hbr := grunskyCoeff_eq_neg_mul_grunskyMatrixCoeff hf hg (by omega : 1 ≤ n + 1) (k + 1)
    rw [Polynomial.grunskyCoeff_def] at hbr; rw [hbr]
    have hn0 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp [hn0]
  have hfin_le : ∀ M : ℕ,
      (∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) *
        ‖∑ n ∈ Finset.range N, grunskyMatrixCoeff f (n + 1) (k + 1) * x (n + 1)‖ ^ 2) ≤
        ∑ n ∈ Finset.range N, ‖x (n + 1)‖ ^ 2 / ((n + 1 : ℕ) : ℝ) := fun M ↦ by
    have hcL : ContinuousAt (fun r : ℝ ↦ ∑ k ∈ Finset.range M,
        ((k + 1 : ℕ) : ℝ) * ‖a ((k + 1 : ℕ) : ℤ)‖ ^ 2 * r ^ (-(2 * (k + 1 : ℤ)))) 1 :=
      (continuousOn_finsetSum _ fun k _ ↦ continuousOn_const.mul
        (continuousOn_zpow₀ _)).continuousAt (isOpen_ne.mem_nhds one_ne_zero)
    have hlimL : Tendsto (fun r : ℝ ↦ ∑ k ∈ Finset.range M,
        ((k + 1 : ℕ) : ℝ) * ‖a ((k + 1 : ℕ) : ℤ)‖ ^ 2 * r ^ (-(2 * (k + 1 : ℤ)))) (𝓝[>] 1)
        (𝓝 (∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) *
          ‖∑ n ∈ Finset.range N, grunskyMatrixCoeff f (n + 1) (k + 1) * x (n + 1)‖ ^ 2)) := by
      have hsum_pos : (∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) * ‖a ((k + 1 : ℕ) : ℤ)‖ ^ 2) =
          ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) *
            ‖∑ n ∈ Finset.range N, grunskyMatrixCoeff f (n + 1) (k + 1) * x (n + 1)‖ ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ by rw [ha_pos k]
      rw [← hsum_pos]
      simpa only [one_zpow, mul_one] using
        hcL.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    have hlimR : Tendsto (fun r : ℝ ↦ ∑ n ∈ Finset.range N,
        (‖x (n + 1)‖ ^ 2 / ((n + 1 : ℕ) : ℝ)) * r ^ (2 * (n + 1))) (𝓝[>] 1)
        (𝓝 (∑ n ∈ Finset.range N, ‖x (n + 1)‖ ^ 2 / ((n + 1 : ℕ) : ℝ))) := by
      simpa using ((continuous_finsetSum _ fun n _ ↦ continuous_const.mul
        (continuous_pow (2 * (n + 1)))).continuousAt (x := (1 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto hlimL hlimR ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr1 : 1 < r := hr
    let ψ : ℂ → ℂ := fun ζ ↦ P.eval (f ζ⁻¹)⁻¹
    have hSA := signedArea_circleMap_of_hasLaurentSeries (ψ := ψ) hLP hvan hr1
    have hArea0 := green_signedArea_poly_nonneg hg P hr1
    have hle1 := (hSA.summable.sum_le_tsum (Finset.range M) fun _ _ ↦ by positivity).trans_eq
      hSA.tsum_eq
    have hle2 : (∑ n ∈ Finset.range (N + 1), (n : ℝ) * ‖a (-n)‖ ^ 2 * r ^ (2 * n)) ≤
        ∑ n ∈ Finset.range N, (‖x (n + 1)‖ ^ 2 / ((n + 1 : ℕ) : ℝ)) * r ^ (2 * (n + 1)) := by
      rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, neg_zero, zero_mul, add_zero]
      refine le_of_eq (Finset.sum_congr rfl fun n hn ↦ ?_)
      rw [ha_neg n, ite_eq_left (Finset.mem_range.mp hn), norm_div, Complex.norm_natCast, div_pow]
      have hn_pos : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      field_simp [hn_pos]
    have hpi : 0 ≤ TauCeti.signedArea (fun θ ↦ P.eval (f (circleMap 0 r θ)⁻¹)⁻¹) 0
        (2 * Real.pi) / Real.pi := div_nonneg hArea0 Real.pi_pos.le
    have hle_sum : (∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) * ‖a (k + 1)‖ ^ 2 *
        r ^ (-(2 * (k + 1 : ℤ)))) ≤ ∑ n ∈ Finset.range N,
        (‖x (n + 1)‖ ^ 2 / ((n + 1 : ℕ) : ℝ)) * r ^ (2 * (n + 1)) := by linarith
    simpa only [Nat.cast_add, Nat.cast_one] using hle_sum
  have hsummable := summable_of_sum_range_le (fun _ ↦ by positivity) hfin_le
  exact ⟨hsummable, hsummable.tsum_le_of_sum_range_le hfin_le⟩

/-- **Finite Grunsky Inequality (summability):** for $f \in \mathcal{S}$, $N \in \mathbb{N}$, and
$x : \mathbb{N} \to \mathbb{C}$, the weighted $\ell^2$ row image is summable. -/
theorem summable_mul_norm_sq_sum_grunskyMatrixCoeff {f : ℂ → ℂ} (hf : IsSchlicht f)
    (N : ℕ) (x : ℕ → ℂ) :
    Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) *
      ‖∑ n ∈ Finset.range N, grunskyMatrixCoeff f (n + 1) (k + 1) * x (n + 1)‖ ^ 2 :=
  (finite_grunsky_core hf N x).1

/-- **Finite Grunsky Inequality:** for $f \in \mathcal{S}$, $N \in \mathbb{N}$, and
$x : \mathbb{N} \to \mathbb{C}$, $\sum_{k=0}^\infty (k + 1) \bigl|\sum_{n=0}^{N-1}
\gamma_{n+1, k+1}(f) x(n + 1)\bigr|^2 \le \sum_{n=0}^{N-1} |x(n + 1)|^2 / (n + 1)$. -/
theorem tsum_mul_norm_sq_sum_grunskyMatrixCoeff_le {f : ℂ → ℂ} (hf : IsSchlicht f)
    (N : ℕ) (x : ℕ → ℂ) :
    (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) *
      ‖∑ n ∈ Finset.range N, grunskyMatrixCoeff f (n + 1) (k + 1) * x (n + 1)‖ ^ 2) ≤
      ∑ n ∈ Finset.range N, ‖x (n + 1)‖ ^ 2 / ((n + 1 : ℕ) : ℝ) :=
  (finite_grunsky_core hf N x).2

/-- Rowwise $\ell^2$-summability: for $f \in \mathcal{S}$ and $\sum_n |x(n+1)|^2 / (n+1) < \infty$,
$\sum_{n=0}^\infty \gamma_{n+1, k+1}(f) x(n + 1)$ is summable for every $k \in \mathbb{N}$. -/
theorem summable_grunskyMatrixCoeff_mul {f : ℂ → ℂ} (hf : IsSchlicht f)
    {x : ℕ → ℂ} (hx : Summable fun n : ℕ ↦ ‖x (n + 1)‖ ^ 2 / ((n + 1 : ℕ) : ℝ)) (k : ℕ) :
    Summable fun n : ℕ ↦ grunskyMatrixCoeff f (n + 1) (k + 1) * x (n + 1) := by
  let u : ℕ → ℂ := fun m ↦ if grunskyMatrixCoeff f m (k + 1) = 0 then 0 else
    (starRingEnd ℂ (grunskyMatrixCoeff f m (k + 1)) /
      (‖grunskyMatrixCoeff f m (k + 1)‖ : ℂ)) * (‖x m‖ : ℂ)
  have hu_le : ∀ m : ℕ, ‖u m‖ ≤ ‖x m‖ := fun m ↦ by
    by_cases hγ : grunskyMatrixCoeff f m (k + 1) = 0
    · simp [u, hγ]
    · have hn : ‖grunskyMatrixCoeff f m (k + 1)‖ ≠ 0 := norm_ne_zero_iff.mpr hγ
      simp only [u, ite_eq_right hγ, norm_mul, norm_div, RCLike.norm_conj, Complex.norm_real,
        norm_norm, div_self hn, one_mul, le_rfl]
  have hu_mul : ∀ n : ℕ, grunskyMatrixCoeff f (n + 1) (k + 1) * u (n + 1) =
      ((‖grunskyMatrixCoeff f (n + 1) (k + 1) * x (n + 1)‖ : ℝ) : ℂ) := fun n ↦ by
    by_cases hγ : grunskyMatrixCoeff f (n + 1) (k + 1) = 0
    · simp [u, hγ]
    · have hn : (‖grunskyMatrixCoeff f (n + 1) (k + 1)‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hγ)
      simp only [u, ite_eq_right hγ, norm_mul]
      rw [show grunskyMatrixCoeff f (n + 1) (k + 1) *
          (starRingEnd ℂ (grunskyMatrixCoeff f (n + 1) (k + 1)) /
            (‖grunskyMatrixCoeff f (n + 1) (k + 1)‖ : ℂ) * (‖x (n + 1)‖ : ℂ)) =
          (grunskyMatrixCoeff f (n + 1) (k + 1) *
            starRingEnd ℂ (grunskyMatrixCoeff f (n + 1) (k + 1))) /
            (‖grunskyMatrixCoeff f (n + 1) (k + 1)‖ : ℂ) * (‖x (n + 1)‖ : ℂ) by ring,
        Complex.mul_conj']
      push_cast; field_simp [hn]
  have hfin : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, ‖grunskyMatrixCoeff f (n + 1) (k + 1) * x (n + 1)‖ ≤
        Real.sqrt (∑' n : ℕ, ‖x (n + 1)‖ ^ 2 / ((n + 1 : ℕ) : ℝ)) := fun N ↦ by
    have hk_term := ((summable_mul_norm_sq_sum_grunskyMatrixCoeff hf N u).le_tsum k
      (fun _ _ ↦ by positivity)).trans (tsum_mul_norm_sq_sum_grunskyMatrixCoeff_le hf N u)
    have hsum_u : ∑ n ∈ Finset.range N, grunskyMatrixCoeff f (n + 1) (k + 1) * u (n + 1) =
        ((∑ n ∈ Finset.range N, ‖grunskyMatrixCoeff f (n + 1) (k + 1) * x (n + 1)‖ : ℝ) : ℂ) := by
      simp_rw [hu_mul, Complex.ofReal_sum]
    rw [hsum_u, Complex.norm_real, Real.norm_of_nonneg
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at hk_term
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hsq1 : (∑ n ∈ Finset.range N, ‖grunskyMatrixCoeff f (n + 1) (k + 1) * x (n + 1)‖) ^ 2 ≤
        ((k + 1 : ℕ) : ℝ) *
          (∑ n ∈ Finset.range N, ‖grunskyMatrixCoeff f (n + 1) (k + 1) * x (n + 1)‖) ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hk1
    have hux : ∑ n ∈ Finset.range N, ‖u (n + 1)‖ ^ 2 / ((n + 1 : ℕ) : ℝ) ≤
        ∑' n : ℕ, ‖x (n + 1)‖ ^ 2 / ((n + 1 : ℕ) : ℝ) :=
      (Finset.sum_le_sum fun n _ ↦ div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hu_le (n + 1)) 2) (by positivity)).trans
        (hx.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity)
    exact Real.le_sqrt_of_sq_le (hsq1.trans (hk_term.trans hux))
  exact (summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hfin).of_norm

private lemma infinite_grunsky_core {f : ℂ → ℂ} (hf : IsSchlicht f)
    {x : ℕ → ℂ} (hx : Summable fun n : ℕ ↦ ‖x (n + 1)‖ ^ 2 / ((n + 1 : ℕ) : ℝ)) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) *
      ‖∑' n : ℕ, grunskyMatrixCoeff f (n + 1) (k + 1) * x (n + 1)‖ ^ 2) ∧
      (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) *
        ‖∑' n : ℕ, grunskyMatrixCoeff f (n + 1) (k + 1) * x (n + 1)‖ ^ 2) ≤
        ∑' n : ℕ, ‖x (n + 1)‖ ^ 2 / ((n + 1 : ℕ) : ℝ) := by
  have hfin_le : ∀ M : ℕ,
      ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) *
        ‖∑' n : ℕ, grunskyMatrixCoeff f (n + 1) (k + 1) * x (n + 1)‖ ^ 2 ≤
        ∑' n : ℕ, ‖x (n + 1)‖ ^ 2 / ((n + 1 : ℕ) : ℝ) := fun M ↦ by
    have htend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) *
        ‖∑ n ∈ Finset.range N, grunskyMatrixCoeff f (n + 1) (k + 1) * x (n + 1)‖ ^ 2) atTop
        (𝓝 (∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) *
          ‖∑' n : ℕ, grunskyMatrixCoeff f (n + 1) (k + 1) * x (n + 1)‖ ^ 2)) :=
      tendsto_finsetSum _ fun k _ ↦ tendsto_const_nhds.mul
        (((summable_grunskyMatrixCoeff_mul hf hx k).hasSum.tendsto_sum_nat.norm).pow 2)
    refine le_of_tendsto htend (Eventually.of_forall fun N ↦ ?_)
    have hM := ((summable_mul_norm_sq_sum_grunskyMatrixCoeff hf N x).sum_le_tsum (Finset.range M)
      fun _ _ ↦ by positivity).trans (tsum_mul_norm_sq_sum_grunskyMatrixCoeff_le hf N x)
    exact hM.trans (hx.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity)
  have hsummable := summable_of_sum_range_le (fun _ ↦ by positivity) hfin_le
  exact ⟨hsummable, hsummable.tsum_le_of_sum_range_le hfin_le⟩

/-- **Infinite Grunsky Inequality (summability):** for $f \in \mathcal{S}$ and
$\sum_n |x(n+1)|^2 / (n+1) < \infty$, the weighted $\ell^2$ output series is summable. -/
theorem summable_mul_norm_sq_tsum_grunskyMatrixCoeff {f : ℂ → ℂ} (hf : IsSchlicht f)
    {x : ℕ → ℂ} (hx : Summable fun n : ℕ ↦ ‖x (n + 1)‖ ^ 2 / ((n + 1 : ℕ) : ℝ)) :
    Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) *
      ‖∑' n : ℕ, grunskyMatrixCoeff f (n + 1) (k + 1) * x (n + 1)‖ ^ 2 :=
  (infinite_grunsky_core hf hx).1

/-- **Infinite Grunsky Inequality:** for $f \in \mathcal{S}$ and
$\sum_n |x(n+1)|^2 / (n+1) < \infty$,
$\sum_{k=0}^\infty (k + 1) \bigl|\sum_{n=0}^\infty \gamma_{n+1, k+1}(f) x(n + 1)\bigr|^2
\le \sum_{n=0}^\infty |x(n + 1)|^2 / (n + 1)$. -/
theorem tsum_mul_norm_sq_tsum_grunskyMatrixCoeff_le {f : ℂ → ℂ} (hf : IsSchlicht f)
    {x : ℕ → ℂ} (hx : Summable fun n : ℕ ↦ ‖x (n + 1)‖ ^ 2 / ((n + 1 : ℕ) : ℝ)) :
    (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) *
      ‖∑' n : ℕ, grunskyMatrixCoeff f (n + 1) (k + 1) * x (n + 1)‖ ^ 2) ≤
      ∑' n : ℕ, ‖x (n + 1)‖ ^ 2 / ((n + 1 : ℕ) : ℝ) :=
  (infinite_grunsky_core hf hx).2

private lemma tsum_grunskyMatrixCoeff_mul_right {f : ℂ → ℂ} (hf : IsSchlicht f)
    {x : ℕ → ℂ} (hx : Summable fun k : ℕ ↦ ‖x (k + 1)‖ ^ 2 / ((k + 1 : ℕ) : ℝ))
    (y : ℕ → ℂ) (n : ℕ) :
    (∑' k : ℕ, grunskyMatrixCoeff f (k + 1) (n + 1) * x (k + 1)) * y (n + 1) =
      ∑' k : ℕ, grunskyMatrixCoeff f (n + 1) (k + 1) * x (k + 1) * y (n + 1) := by
  have hs_n : Summable fun k : ℕ ↦ grunskyMatrixCoeff f (n + 1) (k + 1) * x (k + 1) :=
    (summable_grunskyMatrixCoeff_mul hf hx n).congr fun k ↦ by rw [grunskyMatrixCoeff_comm hf]
  have hlhs : (∑' k : ℕ, grunskyMatrixCoeff f (k + 1) (n + 1) * x (k + 1)) =
      ∑' k : ℕ, grunskyMatrixCoeff f (n + 1) (k + 1) * x (k + 1) :=
    tsum_congr fun k ↦ by rw [grunskyMatrixCoeff_comm hf]
  rw [hlhs, ← hs_n.tsum_mul_right (y (n + 1))]

/-- Outer summability of the bilinear Grunsky pairing for $f \in \mathcal{S}$ on weighted $\ell^2$
sequences $x, y$. -/
theorem summable_tsum_grunskyMatrixCoeff_mul {f : ℂ → ℂ} (hf : IsSchlicht f)
    {x y : ℕ → ℂ}
    (hx : Summable fun k : ℕ ↦ ‖x (k + 1)‖ ^ 2 / ((k + 1 : ℕ) : ℝ))
    (hy : Summable fun n : ℕ ↦ ‖y (n + 1)‖ ^ 2 / ((n + 1 : ℕ) : ℝ)) :
    Summable fun n : ℕ ↦
      ∑' k : ℕ, grunskyMatrixCoeff f (n + 1) (k + 1) * x (k + 1) * y (n + 1) := by
  let A : ℕ → ℂ := fun n ↦ ∑' k : ℕ, grunskyMatrixCoeff f (k + 1) (n + 1) * x (k + 1)
  have hbound : Summable fun n : ℕ ↦ (1 / 2 : ℝ) *
      (((n + 1 : ℕ) : ℝ) * ‖A n‖ ^ 2 + ‖y (n + 1)‖ ^ 2 / ((n + 1 : ℕ) : ℝ)) :=
    ((summable_mul_norm_sq_tsum_grunskyMatrixCoeff hf hx).add hy).mul_left (1 / 2 : ℝ)
  have hAy : Summable fun n : ℕ ↦ A n * y (n + 1) := by
    refine hbound.of_norm_bounded fun n ↦ ?_
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hsq := two_mul_le_add_sq (Real.sqrt ((n + 1 : ℕ) : ℝ) * ‖A n‖)
      (‖y (n + 1)‖ / Real.sqrt ((n + 1 : ℕ) : ℝ))
    have hmul : (Real.sqrt ((n + 1 : ℕ) : ℝ) * ‖A n‖) *
        (‖y (n + 1)‖ / Real.sqrt ((n + 1 : ℕ) : ℝ)) = ‖A n * y (n + 1)‖ := by
      rw [norm_mul]; field_simp [Real.sqrt_ne_zero'.mpr hn_pos]
    have hsq1 : (Real.sqrt ((n + 1 : ℕ) : ℝ) * ‖A n‖) ^ 2 = ((n + 1 : ℕ) : ℝ) * ‖A n‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
    have hsq2 : (‖y (n + 1)‖ / Real.sqrt ((n + 1 : ℕ) : ℝ)) ^ 2 =
        ‖y (n + 1)‖ ^ 2 / ((n + 1 : ℕ) : ℝ) := by rw [div_pow, Real.sq_sqrt hn_pos.le]
    linarith
  exact hAy.congr fun n ↦ tsum_grunskyMatrixCoeff_mul_right hf hx y n

/-- **Bilinear Grunsky Inequality:** for $f \in \mathcal{S}$ and weighted $\ell^2$ sequences
$x, y$, $\bigl|\sum_{n=0}^\infty \sum_{k=0}^\infty \gamma_{n+1, k+1}(f) x(k+1) y(n+1)\bigr|^2 \le
\bigl(\sum_{k=0}^\infty |x(k+1)|^2 / (k+1)\bigr)
\bigl(\sum_{n=0}^\infty |y(n+1)|^2 / (n+1)\bigr)$. -/
theorem norm_tsum_grunskyMatrixCoeff_sq_le {f : ℂ → ℂ} (hf : IsSchlicht f)
    {x y : ℕ → ℂ}
    (hx : Summable fun k : ℕ ↦ ‖x (k + 1)‖ ^ 2 / ((k + 1 : ℕ) : ℝ))
    (hy : Summable fun n : ℕ ↦ ‖y (n + 1)‖ ^ 2 / ((n + 1 : ℕ) : ℝ)) :
    ‖∑' n : ℕ, ∑' k : ℕ, grunskyMatrixCoeff f (n + 1) (k + 1) * x (k + 1) * y (n + 1)‖ ^ 2 ≤
      (∑' k : ℕ, ‖x (k + 1)‖ ^ 2 / ((k + 1 : ℕ) : ℝ)) *
        (∑' n : ℕ, ‖y (n + 1)‖ ^ 2 / ((n + 1 : ℕ) : ℝ)) := by
  let A : ℕ → ℂ := fun n ↦ ∑' k : ℕ, grunskyMatrixCoeff f (k + 1) (n + 1) * x (k + 1)
  have hsum := summable_tsum_grunskyMatrixCoeff_mul hf hx hy
  have hA_sum := summable_mul_norm_sq_tsum_grunskyMatrixCoeff hf hx
  have hA_le := tsum_mul_norm_sq_tsum_grunskyMatrixCoeff_le hf hx
  have htend : Tendsto (fun N : ℕ ↦
      ‖∑ n ∈ Finset.range N, ∑' k : ℕ,
        grunskyMatrixCoeff f (n + 1) (k + 1) * x (k + 1) * y (n + 1)‖ ^ 2) atTop
      (𝓝 (‖∑' n : ℕ, ∑' k : ℕ,
        grunskyMatrixCoeff f (n + 1) (k + 1) * x (k + 1) * y (n + 1)‖ ^ 2)) :=
    (hsum.hasSum.tendsto_sum_nat.norm).pow 2
  refine le_of_tendsto htend (Eventually.of_forall fun N ↦ ?_)
  have hS_eq : ∑ n ∈ Finset.range N, ∑' k : ℕ,
      grunskyMatrixCoeff f (n + 1) (k + 1) * x (k + 1) * y (n + 1) =
      ∑ n ∈ Finset.range N, A n * y (n + 1) :=
    Finset.sum_congr rfl fun n _ ↦ (tsum_grunskyMatrixCoeff_mul_right hf hx y n).symm
  rw [hS_eq]
  have htri : ‖∑ n ∈ Finset.range N, A n * y (n + 1)‖ ≤
      ∑ n ∈ Finset.range N, (Real.sqrt ((n + 1 : ℕ) : ℝ) * ‖A n‖) *
        (‖y (n + 1)‖ / Real.sqrt ((n + 1 : ℕ) : ℝ)) :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun n _ ↦ by
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [norm_mul]; field_simp [Real.sqrt_ne_zero'.mpr hn_pos]))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
    (fun n ↦ Real.sqrt ((n + 1 : ℕ) : ℝ) * ‖A n‖)
    (fun n ↦ ‖y (n + 1)‖ / Real.sqrt ((n + 1 : ℕ) : ℝ))
  have h1 : (∑ n ∈ Finset.range N, (Real.sqrt ((n + 1 : ℕ) : ℝ) * ‖A n‖) ^ 2) ≤
      ∑' k : ℕ, ‖x (k + 1)‖ ^ 2 / ((k + 1 : ℕ) : ℝ) := by
    have hsq : ∑ n ∈ Finset.range N, (Real.sqrt ((n + 1 : ℕ) : ℝ) * ‖A n‖) ^ 2 =
        ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * ‖A n‖ ^ 2 :=
      Finset.sum_congr rfl fun n _ ↦ by rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hsq ▸ (hA_sum.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity).trans hA_le
  have h2 : (∑ n ∈ Finset.range N, (‖y (n + 1)‖ / Real.sqrt ((n + 1 : ℕ) : ℝ)) ^ 2) ≤
      ∑' n : ℕ, ‖y (n + 1)‖ ^ 2 / ((n + 1 : ℕ) : ℝ) := by
    have hsq : ∑ n ∈ Finset.range N, (‖y (n + 1)‖ / Real.sqrt ((n + 1 : ℕ) : ℝ)) ^ 2 =
        ∑ n ∈ Finset.range N, ‖y (n + 1)‖ ^ 2 / ((n + 1 : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun n _ ↦ by rw [div_pow, Real.sq_sqrt (by positivity)]
    exact hsq ▸ hy.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
    (hcs.trans (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (tsum_nonneg fun _ ↦ by positivity)))


end Complex
