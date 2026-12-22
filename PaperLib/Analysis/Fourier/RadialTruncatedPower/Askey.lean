/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.RadialTruncatedPower.EuclidHat
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.PositiveDefinite.AddGroup

import PaperLib.Analysis.Fourier.RadialTruncatedPower.ScaleMixture
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Fourier.Continuous

/-!
# Askey's Positive-Definiteness Theorem and Sharpness for Radial Truncated Powers

This module proves Askey's theorem (1973) that the radial truncated power kernel
`(1 - ‖ξ‖)_+^ℓ` is positive-definite on `ℝ^d` whenever `d / 2 + 1 ≤ ℓ`, derives the
existence of a continuous nonnegative `L^1(ℝ^d) ∩ L^2(ℝ^d)` inverse Fourier density whose
Fourier transform equals `(1 - ‖ξ‖)_+^ℓ`, and establishes the base case `(d = 1, ℓ = 1)`
together with the explicit three-dimensional sharpness counterexample `(d = 3, ℓ = 1)`.

## Main declarations

* `FourierAnalysis.isPositiveDefiniteSub_radialTruncatedPower_odd`: positive-definiteness of
  `ξ ↦ (1 - ‖ξ‖)_+^{m + 1}` on `ℝ^{2m+1}` via Riemann sum approximation of Askey's scale mixture.
* `FourierAnalysis.isPositiveDefiniteSub_radialTruncatedPower`: Askey's theorem on `ℝ^d` for
  `d ≥ 1` and `d / 2 + 1 ≤ ℓ`.
* `FourierAnalysis.exists_nonneg_integrable_fourier_eq_radialTruncatedPower`: continuous
  nonnegative `ϑ ∈ L^1(ℝ^d) ∩ L^2(ℝ^d)` with `𝓕 ϑ = (1 - ‖·‖)_+^ℓ` when `d / 2 + 1 ≤ ℓ`.
* `FourierAnalysis.isPositiveDefiniteSub_tent_fin_one`,
  `FourierAnalysis.fourierInv_radialTruncatedPower_one_fin_three_apply`,
  `FourierAnalysis.fourierInv_re_neg_radialTruncatedPower_one_fin_three`,
  `FourierAnalysis.not_isPositiveDefiniteSub_radialTruncatedPower_one_fin_three`: base case
  at `d = 1, ℓ = 1` and sharpness counterexample at `d = 3, ℓ = 1`.

## References

* R. Askey, *"Radial characteristic functions"*, Technical Summary Report MRC-1262, Mathematics
  Research Center, University of Wisconsin–Madison (1973).
* H. Wendland, *Scattered Data Approximation*, Cambridge University Press (2005), Section 6.2,
  Theorem 6.20.
* Hartmut Führ, Max Getter, *Energy Propagation in Scattering Convolution Networks Can Be
  Arbitrarily Slow*, arXiv:2406.05121 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ComplexOrder FourierTransform Topology

namespace FourierAnalysis

/-! ### 1. Riemann-Sum Limit and Askey's Positive-Definiteness Theorem -/

private lemma tendsto_riemannSum_Icc_zero_one {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (1 / (N : ℝ)) * f (((j + 1 : ℕ) : ℝ) / (N : ℝ)))
      atTop (𝓝 (∫ u in (0 : ℝ)..1, f u)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  filter_upwards [Filter.Ici_mem_atTop (max 1 N₀)] with N hN
  rw [mem_Ici] at hN
  have hN1 : 1 ≤ N := (le_max_left 1 N₀).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hinv_lt : (1 : ℝ) / (N : ℝ) < δ := by
    have hgt : 1 / δ < (N : ℝ) :=
      lt_of_lt_of_le hN₀ (Nat.cast_le.mpr ((le_max_right 1 N₀).trans hN))
    rw [div_lt_iff₀ hδ] at hgt; rw [div_lt_iff₀ hN_pos, mul_comm]; exact hgt
  let a : ℕ → ℝ := fun j ↦ (j : ℝ) / (N : ℝ)
  have hint_adj : ∀ k < N, IntervalIntegrable f volume (a k) (a (k + 1)) := fun k hk ↦
    (hf.mono (Icc_subset_Icc (by positivity)
      ((div_le_one hN_pos).mpr (by exact_mod_cast hk)))).intervalIntegrable_of_Icc
        (div_le_div_of_nonneg_right (by exact_mod_cast k.le_succ) hN_pos.le)
  have hadj := intervalIntegral.sum_integral_adjacent_intervals hint_adj
  rw [show a 0 = 0 by simp [a], show a N = 1 from div_self hN_pos.ne'] at hadj
  rw [← hadj, Real.dist_eq, ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ Finset.range N,
      |(1 / (N : ℝ)) * f (((j + 1 : ℕ) : ℝ) / (N : ℝ)) - ∫ u in a j..a (j + 1), f u| ≤
        (1 / (N : ℝ)) * (ε / 2) := fun j hj ↦ by
    have hjN : j + 1 ≤ N := Finset.mem_range.mp hj
    have hle : a j ≤ a (j + 1) :=
      div_le_div_of_nonneg_right (by exact_mod_cast j.le_succ) hN_pos.le
    have hconst : (1 / (N : ℝ)) * f (((j + 1 : ℕ) : ℝ) / (N : ℝ)) =
        ∫ _u in a j..a (j + 1), f (a (j + 1)) := by
      simp only [intervalIntegral.integral_const, smul_eq_mul, a, Nat.cast_add, Nat.cast_one]
      congr 1; field_simp; ring
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hint_adj j hjN)]
    have hbd : ∀ u ∈ Ioc (a j) (a (j + 1)), ‖f (a (j + 1)) - f u‖ ≤ ε / 2 := fun u hu ↦ by
      have ha_Icc : a (j + 1) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hjN)⟩
      have hu_Icc : u ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by positivity) hu.1.le, hu.2.trans ha_Icc.2⟩
      have hd : dist (a (j + 1)) u < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.2)]
        have hlen : a (j + 1) - a j = 1 / (N : ℝ) := by dsimp [a]; push_cast; field_simp; ring
        linarith [hu.1]
      exact (hdist (a (j + 1)) ha_Icc u hu_Icc hd).le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a j) (b := a (j + 1))
      (C := ε / 2) fun u hu ↦ hbd u (by rwa [uIoc_of_le hle] at hu)
    have hlen : |a (j + 1) - a j| = 1 / (N : ℝ) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]; dsimp [a]; push_cast; field_simp; ring
    rwa [Real.norm_eq_abs, hlen, mul_comm] at hnorm
  calc |∑ j ∈ Finset.range N,
          ((1 / (N : ℝ)) * f (((j + 1 : ℕ) : ℝ) / (N : ℝ)) - ∫ u in a j..a (j + 1), f u)|
      ≤ ∑ _j ∈ Finset.range N, (1 / (N : ℝ)) * (ε / 2) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    _ = ε / 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
    _ < ε := half_lt_self hε

/-- On `ℝ^{2m+1}`, the radial truncated power `ξ ↦ (1 - ‖ξ‖)_+^{m+1}` is positive-definite for
every `m : ℕ`. -/
theorem isPositiveDefiniteSub_radialTruncatedPower_odd (m : ℕ) :
    TauCeti.IsPositiveDefiniteSub
      (fun ξ : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦
        (radialTruncatedPower
          (EuclideanSpace ℝ (Fin (2 * m + 1))) ((m + 1 : ℕ) : ℝ) ξ : ℂ)) := by
  rcases m with _ | m
  · convert isPositiveDefiniteSub_euclidHatIntegral 0 using 1
    ext ξ; congr 1
    simp only [Nat.zero_add, Nat.cast_one]
    by_cases h : ‖ξ‖ ≤ 1
    · rw [radialTruncatedPower_of_norm_le_one _ h, Real.rpow_one,
        euclidHatIntegral_of_le h, max_eq_right (norm_nonneg ξ)]
      simp
    · rw [radialTruncatedPower_of_one_le_norm zero_lt_one (not_le.mp h).le,
        euclidHatIntegral_of_gt (not_le.mp h)]
  · set m' : ℕ := m + 1
    have hm' : 1 ≤ m' := Nat.succ_pos m
    have hrad_all : ∀ ξ : EuclideanSpace ℝ (Fin (2 * m' + 1)),
        radialTruncatedPower (EuclideanSpace ℝ (Fin (2 * m' + 1))) ((m' + 1 : ℕ) : ℝ) ξ =
          ((m' + 1 : ℝ) / 2 ^ m') * euclidHatIntegral m' ‖ξ‖ +
            ∫ u in (0 : ℝ)..1, askeyScaleWeight m' u * euclidHatIntegral m' (‖ξ‖ / u) :=
      fun ξ ↦ by
      by_cases hle : ‖ξ‖ ≤ 1
      · rw [radialTruncatedPower_of_norm_le_one _ hle, Real.rpow_natCast]
        exact radialTruncatedPower_eq_scaleMixture_euclidHatIntegral m' hm' (norm_nonneg ξ) hle
      · have hgt : 1 < ‖ξ‖ := not_le.mp hle
        rw [radialTruncatedPower_of_one_le_norm (by positivity) hgt.le,
          euclidHatIntegral_of_gt hgt, mul_zero, zero_add]
        symm
        exact (intervalIntegral.integral_congr fun u hu ↦ by
          rw [uIcc_of_le zero_le_one] at hu; rcases hu.1.eq_or_lt with rfl | hu_pos
          · simp
          · rw [euclidHatIntegral_of_gt ((one_lt_div hu_pos).mpr (lt_of_le_of_lt hu.2 hgt)),
              mul_zero]).trans intervalIntegral.integral_zero
    let S : ℕ → EuclideanSpace ℝ (Fin (2 * m' + 1)) → ℂ := fun N ξ ↦
      ((((m' + 1 : ℝ) / 2 ^ m') * euclidHatIntegral m' ‖ξ‖ +
        ∑ j ∈ Finset.range N,
          ((1 / (N : ℝ)) * askeyScaleWeight m' (((j + 1 : ℕ) : ℝ) / (N : ℝ))) *
            euclidHatIntegral m' (‖((((j + 1 : ℕ) : ℝ) / (N : ℝ))⁻¹) • ξ‖) : ℝ) : ℂ)
    have hS_pd : ∀ᶠ N : ℕ in atTop, TauCeti.IsPositiveDefiniteSub (S N) := by
      filter_upwards [Filter.Ici_mem_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (mem_Ici.mp hN)
      have hterm0 : TauCeti.IsPositiveDefiniteSub
          (fun ξ : EuclideanSpace ℝ (Fin (2 * m' + 1)) ↦
            ((((m' + 1 : ℝ) / 2 ^ m') * euclidHatIntegral m' ‖ξ‖ : ℝ) : ℂ)) := by
        simpa [Complex.real_smul] using
          (isPositiveDefiniteSub_euclidHatIntegral m').real_smul
            (by positivity : 0 ≤ (m' + 1 : ℝ) / 2 ^ m')
      have hterms : ∀ j ∈ Finset.range N, TauCeti.IsPositiveDefiniteSub
          (fun ξ : EuclideanSpace ℝ (Fin (2 * m' + 1)) ↦
            ((((1 / (N : ℝ)) * askeyScaleWeight m' (((j + 1 : ℕ) : ℝ) / (N : ℝ))) *
              euclidHatIntegral m' (‖((((j + 1 : ℕ) : ℝ) / (N : ℝ))⁻¹) • ξ‖) : ℝ) : ℂ)) := by
        intro j hj
        let u : ℝ := ((j + 1 : ℕ) : ℝ) / (N : ℝ)
        have hu1 : u ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast Finset.mem_range.mp hj)
        have hw_nn : 0 ≤ (1 / (N : ℝ)) * askeyScaleWeight m' u :=
          mul_nonneg (by positivity) (askeyScaleWeight_nonneg m' hm' (by positivity) hu1)
        simpa [u, Complex.real_smul] using
          ((isPositiveDefiniteSub_euclidHatIntegral m').comp_smul u⁻¹).real_smul hw_nn
      convert hterm0.add (TauCeti.IsPositiveDefiniteSub.sum hterms) using 1
      ext ξ; simp [S, Complex.ofReal_add, Complex.ofReal_sum]
    refine TauCeti.IsPositiveDefiniteSub.of_tendsto hS_pd fun ξ ↦ ?_
    rw [hrad_all ξ]
    refine Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.add ?_)
    refine (tendsto_riemannSum_Icc_zero_one
      (continuousOn_scaleMixture_integrand m' (norm_nonneg ξ))).congr' ?_
    filter_upwards [Filter.Ici_mem_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (mem_Ici.mp hN)
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hu_pos : 0 < ((j + 1 : ℕ) : ℝ) / (N : ℝ) := div_pos (by positivity) hN_pos
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), mul_comm _ ‖ξ‖,
      ← div_eq_mul_inv, mul_assoc]

/-- **Askey's Theorem (1973)**: For every dimension `d ≥ 1` and integer exponent
`ℓ ≥ d / 2 + 1`, the radial truncated power `ξ ↦ (1 - ‖ξ‖)_+^ℓ` is positive-definite on `ℝ^d`. -/
theorem isPositiveDefiniteSub_radialTruncatedPower (d ℓ : ℕ) [_hd : NeZero d]
    (hℓ : d / 2 + 1 ≤ ℓ) :
    TauCeti.IsPositiveDefiniteSub
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (radialTruncatedPower (EuclideanSpace ℝ (Fin d)) (ℓ : ℝ) ξ : ℂ)) := by
  let m : ℕ := ℓ - 1
  have hℓ_eq : ℓ = m + 1 := by omega
  have hd_le : d ≤ 2 * m + 1 := by omega
  let pad : EuclideanSpace ℝ (Fin d) →+ EuclideanSpace ℝ (Fin (2 * m + 1)) :=
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin (2 * m + 1) ↦
        if h : (i : ℕ) < d then x ⟨i, h⟩ else 0
      map_zero' := by ext i; simp
      map_add' := fun x y ↦ by
        ext i; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> simp }
  have hpad_norm : ∀ x : EuclideanSpace ℝ (Fin d), ‖pad x‖ = ‖x‖ := fun x ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_subset (Finset.subset_univ
        ((Finset.univ : Finset (Fin d)).image (Fin.castLE hd_le)))]
    · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hd_le hab]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [pad]
    · intro i _ hnot
      simp [pad, show ¬((i : ℕ) < d) from fun hlt ↦
        hnot (Finset.mem_image.mpr ⟨⟨i, hlt⟩, Finset.mem_univ _, rfl⟩)]
  convert (isPositiveDefiniteSub_radialTruncatedPower_odd m).comp_addMonoidHom pad using 1
  ext ξ; simp [radialTruncatedPower_apply, hpad_norm ξ, hℓ_eq]

/-! ### 2. Nonnegative `L^1 ∩ L^2` Inverse Fourier Representation -/

/-- When `d / 2 + 1 ≤ ℓ`, there exists a continuous, everywhere nonnegative function
`ϑ : ℝ^d → ℝ` in `L^1(ℝ^d) ∩ L^2(ℝ^d)` whose Fourier transform equals `(1 - ‖ξ‖)_+^ℓ`
everywhere on `ℝ^d`. -/
theorem exists_nonneg_integrable_fourier_eq_radialTruncatedPower (d ℓ : ℕ) [NeZero d]
    (hℓ : d / 2 + 1 ≤ ℓ) :
    ∃ ϑ : EuclideanSpace ℝ (Fin d) → ℝ,
      Continuous ϑ ∧ (∀ x, 0 ≤ ϑ x) ∧ Integrable ϑ volume ∧ MemLp ϑ 2 volume ∧
      ∀ ξ : EuclideanSpace ℝ (Fin d),
        𝓕 (fun x ↦ (ϑ x : ℂ)) ξ =
          (radialTruncatedPower (EuclideanSpace ℝ (Fin d)) (ℓ : ℝ) ξ : ℂ) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  let F : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun ξ ↦ (radialTruncatedPower (EuclideanSpace ℝ (Fin d)) (ℓ : ℝ) ξ : ℂ)
  have hF_cont : Continuous F :=
    Complex.continuous_ofReal.comp (continuous_radialTruncatedPower hℓ_pos)
  have hF_int : Integrable F volume :=
    Complex.ofRealCLM.integrable_comp (integrable_radialTruncatedPower hℓ_pos volume)
  have hK : Matrix.PosSemidef fun a b : EuclideanSpace ℝ (Fin d) ↦ F (a - b) :=
    (isPositiveDefiniteSub_radialTruncatedPower d ℓ hℓ).posSemidef
  let ϑ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (𝓕⁻ F x).re
  have hϑ_cont : Continuous ϑ := Complex.continuous_re.comp hF_int.continuous_fourierInv
  have hϑ_nonneg : ∀ x, 0 ≤ ϑ x :=
    fun x ↦ TauCeti.fourierInv_re_nonneg_of_posSemidef F hK hF_cont x
  have hϑ_int : Integrable ϑ volume :=
    Complex.reCLM.integrable_comp
      (TauCeti.integrable_fourierInv_of_posSemidef F hK hF_int hF_cont)
  have hϑ_bdd : ∀ x, ‖ϑ x‖ ≤ ∫ ξ, ‖F ξ‖ := fun x ↦ by
    rw [Real.norm_of_nonneg (hϑ_nonneg x)]
    refine (Complex.re_le_norm (𝓕⁻ F x)).trans ?_; rw [Real.fourierInv_eq]
    exact (norm_integral_le_integral_norm _).trans
      (le_of_eq (integral_congr_ae (ae_of_all _ fun _ ↦ by simp [Circle.smul_def])))
  have hϑ_L2 : MemLp ϑ 2 volume := by
    rw [memLp_two_iff_integrable_sq hϑ_cont.aestronglyMeasurable]
    simpa only [sq] using hϑ_int.bdd_mul hϑ_cont.aestronglyMeasurable (ae_of_all _ hϑ_bdd)
  have hϑ_eq_FInv : (fun x ↦ (ϑ x : ℂ)) = 𝓕⁻ F :=
    funext fun x ↦ (TauCeti.fourierInv_eq_re_of_posSemidef F hK x).symm
  refine ⟨ϑ, hϑ_cont, hϑ_nonneg, hϑ_int, hϑ_L2, fun ξ ↦ ?_⟩
  rw [hϑ_eq_FInv]
  exact congr_fun (hF_cont.fourier_fourierInv_eq hF_int
    (TauCeti.integrable_fourier_of_posSemidef F hK hF_int hF_cont)) ξ

/-! ### 3. Base Case (`d = 1, ℓ = 1`) and Three-Dimensional Sharpness (`d = 3, ℓ = 1`) -/

/-- Base-case witness (`d = 1, ℓ = 1`): `1 / 2 + 1 = 1`, so the tent function `(1 - ‖ξ‖)_+` is
positive-definite on `ℝ^1`. -/
theorem isPositiveDefiniteSub_tent_fin_one :
    TauCeti.IsPositiveDefiniteSub
      (fun ξ : EuclideanSpace ℝ (Fin 1) ↦
        (radialTruncatedPower (EuclideanSpace ℝ (Fin 1)) 1 ξ : ℂ)) := by
  simpa using isPositiveDefiniteSub_radialTruncatedPower 1 1 (by decide)

private def splitFinThreeEquiv : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × (ℝ × ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow)

private lemma measurePreserving_splitFinThreeEquiv :
    MeasurePreserving splitFinThreeEquiv volume volume :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)).trans
    ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ))

private lemma inner_radial_polar_slice {t : ℝ} (ht0 : t ≠ 0) (ht1 : |t| ≤ 1) :
    ∫ p : ℝ × ℝ, max (0 : ℝ) (1 - √(t ^ 2 + p.1 ^ 2 + p.2 ^ 2)) =
      2 * Real.pi * (1 / 6 - t ^ 2 / 2 + |t| ^ 3 / 3) := by
  have hpol := (integral_comp_polarCoord_symm
    (fun p : ℝ × ℝ ↦ max (0 : ℝ) (1 - √(t ^ 2 + p.1 ^ 2 + p.2 ^ 2)))).symm
  rw [hpol, polarCoord_target]
  have hcongr : EqOn
      (fun q : ℝ × ℝ ↦
        q.1 • max (0 : ℝ)
          (1 - √(t ^ 2 + (polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2)))
      (fun q : ℝ × ℝ ↦ (q.1 * max (0 : ℝ) (1 - √(t ^ 2 + q.1 ^ 2))) * (1 : ℝ))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := fun q _ ↦ by
    simp only [polarCoord_symm_apply, smul_eq_mul, mul_one]
    have hcs : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
      calc (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2
          = q.1 ^ 2 * (Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2) := by ring
        _ = q.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    rw [add_assoc, hcs]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr,
    Measure.volume_eq_prod,
    setIntegral_prod_mul (f := fun ρ : ℝ ↦ ρ * max 0 (1 - √(t ^ 2 + ρ ^ 2)))
      (g := fun _ : ℝ ↦ (1 : ℝ))]
  have htheta : ∫ _θ : ℝ in Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), smul_eq_mul]; ring
  rw [htheta]
  let R : ℝ := √(1 - t ^ 2)
  have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [abs_le.mp ht1]
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hrho : ∫ ρ : ℝ in Ioi 0, ρ * max (0 : ℝ) (1 - √(t ^ 2 + ρ ^ 2)) =
      1 / 6 - t ^ 2 / 2 + |t| ^ 3 / 3 := by
    have hsupp : ∫ ρ : ℝ in Ioi 0, ρ * max (0 : ℝ) (1 - √(t ^ 2 + ρ ^ 2)) =
        ∫ ρ : ℝ in Ioc 0 R, ρ * max (0 : ℝ) (1 - √(t ^ 2 + ρ ^ 2)) := by
      have hint_Ioc : IntegrableOn
          (fun ρ : ℝ ↦ ρ * max (0 : ℝ) (1 - √(t ^ 2 + ρ ^ 2))) (Ioc 0 R) volume :=
        ((by fun_prop : Continuous fun ρ : ℝ ↦
          ρ * max (0 : ℝ) (1 - √(t ^ 2 + ρ ^ 2))).integrableOn_Icc).mono_set Ioc_subset_Icc_self
      have hzero_Ioi : ∀ ρ ∈ Ioi R, ρ * max (0 : ℝ) (1 - √(t ^ 2 + ρ ^ 2)) = 0 := fun ρ hρ ↦ by
        rw [mem_Ioi] at hρ
        have hsq : R ^ 2 < ρ ^ 2 := pow_lt_pow_left₀ hρ hR_nn two_ne_zero
        rw [Real.sq_sqrt h1t] at hsq
        simp [max_eq_left (sub_nonpos.mpr
          (Real.le_sqrt_of_sq_le (by linarith : (1 : ℝ) ^ 2 ≤ t ^ 2 + ρ ^ 2)))]
      have hint_Ioi : IntegrableOn
          (fun ρ : ℝ ↦ ρ * max (0 : ℝ) (1 - √(t ^ 2 + ρ ^ 2))) (Ioi R) volume :=
        (integrableOn_zero (s := Ioi R) (μ := volume)).congr_fun
          (fun ρ hρ ↦ (hzero_Ioi ρ hρ).symm) measurableSet_Ioi
      rw [(Ioc_union_Ioi_eq_Ioi hR_nn).symm,
        setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint_Ioc hint_Ioi,
        setIntegral_congr_fun measurableSet_Ioi hzero_Ioi, integral_zero, add_zero]
    rw [hsupp, ← intervalIntegral.integral_of_le hR_nn]
    have hmax : ∫ ρ in (0 : ℝ)..R, ρ * max (0 : ℝ) (1 - √(t ^ 2 + ρ ^ 2)) =
        ∫ ρ in (0 : ℝ)..R, ρ * (1 - √(t ^ 2 + ρ ^ 2)) :=
      intervalIntegral.integral_congr fun ρ hρ ↦ by
        rw [uIcc_of_le hR_nn] at hρ
        have hsq : ρ ^ 2 ≤ R ^ 2 := by nlinarith [hρ.1, hρ.2]
        rw [Real.sq_sqrt h1t] at hsq
        rw [max_eq_right (sub_nonneg.mpr (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩))]
    rw [hmax]
    let Φ : ℝ → ℝ := fun ρ ↦ ρ ^ 2 / 2 - (t ^ 2 + ρ ^ 2) ^ (3 / 2 : ℝ) / 3
    have hΦ : ∀ ρ ∈ uIcc 0 R, HasDerivAt Φ (ρ * (1 - √(t ^ 2 + ρ ^ 2))) ρ := fun ρ _ ↦ by
      have ht_pos : 0 < t ^ 2 + ρ ^ 2 :=
        add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ht0) (sq_nonneg ρ)
      have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) ρ ρ :=
        ((hasDerivAt_pow 2 ρ).div_const 2).congr_deriv (by ring)
      have hinner : HasDerivAt (fun y : ℝ ↦ t ^ 2 + y ^ 2) (2 * ρ) ρ := by
        simpa [two_mul] using (hasDerivAt_pow 2 ρ).const_add (t ^ 2)
      have hd2 : HasDerivAt (fun y : ℝ ↦ (t ^ 2 + y ^ 2) ^ (3 / 2 : ℝ) / 3)
          (ρ * √(t ^ 2 + ρ ^ 2)) ρ := by
        have hrpow := (Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ))
          (Or.inl ht_pos.ne')).comp ρ hinner
        refine (hrpow.div_const 3).congr_deriv ?_
        rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
        ring
      exact (hd1.sub hd2).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ
      ((by fun_prop : Continuous fun ρ : ℝ ↦ ρ * (1 - √(t ^ 2 + ρ ^ 2))).intervalIntegrable 0 R)]
    have hΦR : Φ R = 1 / 6 - t ^ 2 / 2 := by
      dsimp only [Φ]; rw [Real.sq_sqrt h1t, show t ^ 2 + (1 - t ^ 2) = 1 by ring, Real.one_rpow]
      ring
    have hΦ0 : Φ 0 = -(|t| ^ 3 / 3) := by
      dsimp only [Φ]
      have htabs : (t ^ 2) ^ (3 / 2 : ℝ) = |t| ^ 3 := by
        rw [← sq_abs t, ← Real.rpow_natCast |t| 2, ← Real.rpow_mul (abs_nonneg t),
          show (2 : ℕ) * (3 / 2 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      simp [htabs]
    rw [hΦR, hΦ0]; ring
  rw [hrho, mul_comm]

/-- Explicit inverse Fourier evaluation for `(1 - ‖ξ‖)_+` on `ℝ^3` at `x₀ = (5 / 4) e_0`, giving
`4 * π * (2 - 5 * π / 2) / (5 * π / 2) ^ 4`. -/
theorem fourierInv_radialTruncatedPower_one_fin_three_apply :
    (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      (radialTruncatedPower (EuclideanSpace ℝ (Fin 3)) 1 ξ : ℂ))
      ((5 / 4 : ℝ) • EuclideanSpace.single (0 : Fin 3) 1)).re =
      4 * Real.pi * (2 - 5 * Real.pi / 2) / (5 * Real.pi / 2) ^ 4 := by
  let f : EuclideanSpace ℝ (Fin 3) → ℂ :=
    fun ξ ↦ (radialTruncatedPower (EuclideanSpace ℝ (Fin 3)) 1 ξ : ℂ)
  let x₀ : EuclideanSpace ℝ (Fin 3) := (5 / 4 : ℝ) • EuclideanSpace.single (0 : Fin 3) 1
  let A : ℝ := 5 * Real.pi / 2
  have hf_int : Integrable f volume :=
    Complex.ofRealCLM.integrable_comp (integrable_radialTruncatedPower zero_lt_one volume)
  have hint_exp : Integrable
      (fun v : EuclideanSpace ℝ (Fin 3) ↦
        Complex.exp (↑(2 * Real.pi * inner ℝ v x₀) * Complex.I) • f v) volume := by
    have hinner_cont : Continuous fun v : EuclideanSpace ℝ (Fin 3) ↦ inner ℝ v x₀ :=
      continuous_inner.comp (continuous_id.prodMk continuous_const)
    have hexp_cont : Continuous fun v : EuclideanSpace ℝ (Fin 3) ↦
        Complex.exp (↑(2 * Real.pi * inner ℝ v x₀) * Complex.I) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul hinner_cont)).mul continuous_const)
    simpa only [smul_eq_mul, mul_comm] using
      hf_int.bdd_mul hexp_cont.aestronglyMeasurable
        (ae_of_all _ fun _ ↦ le_of_eq (Complex.norm_exp_ofReal_mul_I _))
  rw [Real.fourierInv_eq']
  have hre : (∫ v : EuclideanSpace ℝ (Fin 3),
      Complex.exp (↑(2 * Real.pi * inner ℝ v x₀) * Complex.I) • f v).re =
      ∫ v : EuclideanSpace ℝ (Fin 3),
        Real.cos (A * v 0) * radialTruncatedPower (EuclideanSpace ℝ (Fin 3)) 1 v := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_exp]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    have hinner : 2 * Real.pi * inner ℝ v x₀ = A * v 0 := by
      simp only [x₀, A, inner_smul_right, EuclideanSpace.inner_single_right, one_mul,
        RCLike.conj_to_real]; ring
    simp only [Complex.reCLM_apply, smul_eq_mul, f, hinner,
      Complex.exp_ofReal_mul_I_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
  rw [hre]
  let g3 : ℝ × (ℝ × ℝ) → ℝ := fun q ↦
    Real.cos (A * q.1) * max 0 (1 - √(q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2))
  have hg3_comp : ∀ q : ℝ × (ℝ × ℝ),
      Real.cos (A * (splitFinThreeEquiv.symm q) 0) *
        radialTruncatedPower (EuclideanSpace ℝ (Fin 3)) 1 (splitFinThreeEquiv.symm q) = g3 q := by
    intro q
    have h0 : (splitFinThreeEquiv.symm q) 0 = q.1 := by
      simp [splitFinThreeEquiv, MeasurableEquiv.prodCongr, MeasurableEquiv.finTwoArrow]
    have hnorm : ‖splitFinThreeEquiv.symm q‖ = √(q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [splitFinThreeEquiv, MeasurableEquiv.prodCongr, MeasurableEquiv.finTwoArrow]
    simp [g3, radialTruncatedPower_apply, h0, hnorm]
  have hmp := measurePreserving_splitFinThreeEquiv.symm
  rw [← hmp.integral_comp', integral_congr_ae (ae_of_all _ hg3_comp)]
  have hg3_int : Integrable g3 volume := by
    rw [← measurePreserving_splitFinThreeEquiv.integrable_comp_emb
      splitFinThreeEquiv.measurableEmbedding]
    have hrad_int := integrable_radialTruncatedPower (E := EuclideanSpace ℝ (Fin 3))
      zero_lt_one volume
    have hcos_cont : Continuous fun v : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (A * v 0) :=
      Real.continuous_cos.comp
        (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0))
    have hcomp_eq : g3 ∘ splitFinThreeEquiv = fun v ↦
        Real.cos (A * v 0) * radialTruncatedPower (EuclideanSpace ℝ (Fin 3)) 1 v := by
      ext v
      have hv := (hg3_comp (splitFinThreeEquiv v)).symm
      simpa only [Function.comp_apply, MeasurableEquiv.symm_apply_apply] using hv
    rw [hcomp_eq]
    exact hrad_int.bdd_mul hcos_cont.aestronglyMeasurable
      (ae_of_all _ fun v ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (A * v 0))
  rw [Measure.volume_eq_prod, integral_prod g3 hg3_int]
  have h1d : (∫ t : ℝ, ∫ p : ℝ × ℝ, g3 (t, p)) =
      ∫ t : ℝ in Icc (-1) 1,
        Real.cos (A * t) * (2 * Real.pi * (1 / 6 - t ^ 2 / 2 + |t| ^ 3 / 3)) := by
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with s hs0
    by_cases hs : s ∈ Icc (-1 : ℝ) 1
    · rw [indicator_of_mem hs]; dsimp only [g3]
      rw [integral_const_mul, inner_radial_polar_slice hs0 (abs_le.mpr hs)]
    · rw [indicator_of_notMem hs]
      have hgt : 1 < |s| := not_le.mp (abs_le.not.mpr hs)
      have hz : (fun p : ℝ × ℝ ↦ g3 (s, p)) = fun _ ↦ 0 := funext fun p ↦ by
        dsimp only [g3]
        have hgt' : 1 < s ^ 2 := by rw [← sq_abs]; nlinarith [hgt]
        simp [max_eq_left (sub_nonpos.mpr
          (Real.le_sqrt_of_sq_le
            (by linarith [sq_nonneg p.1, sq_nonneg p.2] :
              (1 : ℝ) ^ 2 ≤ s ^ 2 + p.1 ^ 2 + p.2 ^ 2)))]
      rw [hz, integral_zero]
  rw [h1d, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  let hfun : ℝ → ℝ := fun t ↦ Real.cos (A * t) * (2 * Real.pi * (1 / 6 - t ^ 2 / 2 + |t| ^ 3 / 3))
  have hh_cont : Continuous hfun := by unfold hfun; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hh_cont.intervalIntegrable (-1) 0) (hh_cont.intervalIntegrable 0 1)]
  have heven : ∫ t in (-1 : ℝ)..0, hfun t = ∫ t in (0 : ℝ)..1, hfun t := by
    have hneg := intervalIntegral.integral_comp_neg hfun (a := 0) (b := 1)
    simp only [neg_zero] at hneg; rw [← hneg]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      simp only [hfun, mul_neg, Real.cos_neg, neg_sq, abs_neg]
  rw [heven, ← two_mul]
  have hpos_int : ∫ t in (0 : ℝ)..1, hfun t =
      2 * Real.pi * ∫ t in (0 : ℝ)..1, Real.cos (A * t) * (1 / 6 - t ^ 2 / 2 + t ^ 3 / 3) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht; simp only [hfun, abs_of_nonneg ht.1]; ring
  rw [hpos_int]
  have hA_ne : A ≠ 0 := by dsimp [A]; positivity
  let prim : ℝ → ℝ := fun t ↦
    (Real.sin (A * t) / A) * (1 / 6 - t ^ 2 / 2 + t ^ 3 / 3) +
      (Real.cos (A * t) / A ^ 2) * (-t + t ^ 2) -
      (Real.sin (A * t) / A ^ 3) * (-1 + 2 * t) - 2 * Real.cos (A * t) / A ^ 4
  have hprim : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt prim (Real.cos (A * t) * (1 / 6 - t ^ 2 / 2 + t ^ 3 / 3)) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ A * y) A t := by simpa using (hasDerivAt_id t).const_mul A
    have hsin := (Real.hasDerivAt_sin (A * t)).comp t hlin
    have hcos := (Real.hasDerivAt_cos (A * t)).comp t hlin
    dsimp only [Function.comp_def] at hsin hcos
    have hp1 : HasDerivAt (fun y : ℝ ↦ 1 / 6 - y ^ 2 / 2 + y ^ 3 / 3) (-t + t ^ 2) t :=
      ((((hasDerivAt_pow 2 t).div_const 2).const_sub (1 / 6 : ℝ)).add
        ((hasDerivAt_pow 3 t).div_const 3)).congr_deriv (by ring)
    have hp2 : HasDerivAt (fun y : ℝ ↦ -y + y ^ 2) (-1 + 2 * t) t :=
      ((hasDerivAt_id t).neg.add (hasDerivAt_pow 2 t)).congr_deriv (by ring)
    have hp3 : HasDerivAt (fun y : ℝ ↦ -1 + 2 * y) 2 t :=
      (((hasDerivAt_id t).const_mul 2).const_add (-1 : ℝ)).congr_deriv (by ring)
    exact ((((hsin.div_const A).mul hp1).add ((hcos.div_const (A ^ 2)).mul hp2)).sub
      ((hsin.div_const (A ^ 3)).mul hp3) |>.sub
        ((hcos.const_mul 2).div_const (A ^ 4))).congr_deriv
      (by field_simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
    ((by fun_prop : Continuous fun t : ℝ ↦
      Real.cos (A * t) * (1 / 6 - t ^ 2 / 2 + t ^ 3 / 3)).intervalIntegrable 0 1)]
  have hsinA : Real.sin (A * 1) = 1 := by
    rw [mul_one, show A = Real.pi / 2 + 2 * Real.pi by dsimp [A]; ring,
      Real.sin_add_two_pi, Real.sin_pi_div_two]
  have hcosA : Real.cos (A * 1) = 0 := by
    rw [mul_one, show A = Real.pi / 2 + 2 * Real.pi by dsimp [A]; ring,
      Real.cos_add_two_pi, Real.cos_pi_div_two]
  rw [show prim 1 = -(1 / A ^ 3) by dsimp only [prim]; rw [hsinA, hcosA]; ring,
    show prim 0 = -(2 / A ^ 4) by dsimp only [prim]; simp]
  dsimp only [A]; field_simp; ring

/-- Sharpness witness (`d = 3, ℓ = 1`): at `x₀ = (5 / 4) e_0 ∈ ℝ^3`, the real part of the inverse
Fourier transform of `(1 - ‖ξ‖)_+` is strictly negative. -/
theorem fourierInv_re_neg_radialTruncatedPower_one_fin_three :
    (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      (radialTruncatedPower (EuclideanSpace ℝ (Fin 3)) 1 ξ : ℂ))
      ((5 / 4 : ℝ) • EuclideanSpace.single (0 : Fin 3) 1)).re < 0 := by
  rw [fourierInv_radialTruncatedPower_one_fin_three_apply]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by positivity) (by linarith)) (by positivity)

/-- Sharpness of Askey's exponent bound in dimension `d = 3`: the radial tent function
`ξ ↦ (1 - ‖ξ‖)_+` (`ℓ = 1 < 3 / 2 + 1 = 2`) is **not** positive-definite on `ℝ^3`. -/
theorem not_isPositiveDefiniteSub_radialTruncatedPower_one_fin_three :
    ¬ TauCeti.IsPositiveDefiniteSub
      (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
        (radialTruncatedPower (EuclideanSpace ℝ (Fin 3)) 1 ξ : ℂ)) := by
  intro hpd
  have hcont : Continuous
      (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
        (radialTruncatedPower (EuclideanSpace ℝ (Fin 3)) 1 ξ : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_radialTruncatedPower zero_lt_one)
  exact not_lt_of_ge
    (TauCeti.fourierInv_re_nonneg_of_posSemidef _ hpd.posSemidef hcont
      ((5 / 4 : ℝ) • EuclideanSpace.single (0 : Fin 3) 1))
    fourierInv_re_neg_radialTruncatedPower_one_fin_three

end FourierAnalysis
