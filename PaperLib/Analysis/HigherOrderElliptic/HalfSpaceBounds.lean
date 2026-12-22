/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HigherOrderElliptic.HalfSpaceSlice

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Uniform Half-Space `L^p` Derivative Estimates for the Poisson Boundary Corrector

This module combines the tangential slice bounds from `HalfSpaceSlice` with the Hardy–Hilbert
integral inequality from `HalfSpaceHardy` and Minkowski's integral inequality to prove the
scale-invariant global `L^p(ℝ^{d+1}_+)` derivative estimate for the half-space Poisson boundary
corrector `poissonCorrector hm hc μ v` (`1 < p < ∞`), uniformly in `μ > 0` and all `d ≥ 0`.

All proofs use standard Lean axioms.

## Main declarations

* `HigherOrderElliptic.exists_const_eLpNorm_coordMultiDeriv_poissonCorrector_le`:
  for every `1 < p < ∞`, there exists `C > 0` independent of `μ > 0`, `|α| ≤ 2m`, and
  `v ∈ 𝓢(ℝ^{d+1}, ℂ)` such that `μ^{2m - |α|} ‖∂^α (K_μ v)‖_{L^p(ℝ^{d+1}_+)}` is bounded by
  `C ∑_{|γ| ≤ 2m} μ^{2m - |γ|} ‖∂^γ v‖_{L^p(ℝ^{d+1}_+)}`.

## References

* Jakub Siemianowski, *Brezis--Kato Type Regularity Results for Higher Order Elliptic
  Operators*, arXiv:2202.11408 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace HigherOrderElliptic

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal FourierTransform NNReal Real SchwartzMap Topology

private lemma continuous_fourier_sliceSchwartz_joint {d : ℕ}
    (w : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) :
    Continuous (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ 𝓕 (sliceSchwartz d q.2 w) q.1) := by
  obtain ⟨B, _, hBw⟩ := exists_slice_schwartz_bound w
  refine (continuous_of_dominated
    (F := fun (q : EuclideanSpace ℝ (Fin d) × ℝ) (x' : EuclideanSpace ℝ (Fin d)) ↦
      Real.fourierChar (-inner ℝ x' q.1) • w (appendCoord x' q.2))
    (bound := fun x' ↦ B * (1 + ‖x'‖) ^ (-(d + 1 : ℤ))) ?_ ?_
    ((integrable_inv_one_add_norm_pow d).const_mul B) ?_).congr fun q ↦ by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq]
      congr 1; funext x'; rw [sliceSchwartz_apply]
  · intro q
    have hfn : (fun x' : EuclideanSpace ℝ (Fin d) ↦
        Real.fourierChar (-inner ℝ x' q.1) • w (appendCoord x' q.2)) =
        fun x' ↦ Real.fourierChar (-inner ℝ x' q.1) • sliceSchwartz d q.2 w x' :=
      funext fun x' ↦ by rw [sliceSchwartz_apply]
    rw [hfn]
    exact ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg).smul
      (sliceSchwartz d q.2 w).continuous).aestronglyMeasurable
  · intro q; exact Eventually.of_forall fun x' ↦ by rw [Circle.norm_smul]; exact hBw q.2 x'
  · refine Eventually.of_forall fun x' ↦ ?_
    have hfn : (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
        Real.fourierChar (-inner ℝ x' q.1) • w (appendCoord x' q.2)) =
        fun q ↦ Real.fourierChar (-inner ℝ x' q.1) • w (appendCoordCLE d (x', q.2)) :=
      funext fun q ↦ by rw [appendCoordCLE_apply]
    rw [hfn]
    exact (Real.continuous_fourierChar.comp (continuous_const.inner continuous_fst).neg).smul
      (w.continuous.comp ((appendCoordCLE d).continuous.comp
        (continuous_const.prodMk continuous_snd)))

private lemma continuous_freqScale_bounds {d : ℕ} (μ : ℝ) :
    Continuous (fun ξ' : EuclideanSpace ℝ (Fin d) ↦ freqScale ξ' μ) := by
  have heq : (fun ξ' : EuclideanSpace ℝ (Fin d) ↦ freqScale ξ' μ) =
      fun ξ' ↦ Real.sqrt (‖(2 * Real.pi : ℝ) • ξ'‖ ^ 2 + μ ^ 2) :=
    funext fun ξ' ↦ freqScale_def ξ' μ
  rw [heq]
  have h1 : Continuous (fun ξ' : EuclideanSpace ℝ (Fin d) ↦ (2 * Real.pi : ℝ) • ξ') :=
    ((2 * Real.pi : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).continuous
  exact Real.continuous_sqrt.comp ((h1.norm.pow 2).add continuous_const)

private lemma exists_dom_poissonTrace_integrand {d m : ℕ} (hm : 1 ≤ m)
    {c : MultiIndex (d + 1) → ℂ} (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    {μ t : ℝ} (hμ : 0 < μ) (ht : 0 < t) {α : MultiIndex (d + 1)}
    (hα : MultiIndex.degree α ≤ 2 * m) (j : Fin m)
    (v : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) :
    ∃ C_dom : ℝ, 0 ≤ C_dom ∧ ∀ (y' ξ' : EuclideanSpace ℝ (Fin d)) {s : ℝ}, 0 < s →
      ‖Real.fourierChar (inner ℝ ξ' y') •
        (poissonTraceMultiplier hm c hc μ α j t s ξ' *
          𝓕 (traceSourceSchwartz d m μ j v s) ξ')‖ ≤
        (C_dom * (1 + ‖ξ'‖) ^ (-(d + 1 : ℤ))) * Real.exp (-μ * s) := by
  let vj := coordMultiDerivSchwartz (Pi.single (Fin.last d) j.val) v
  let vj1 := coordMultiDerivSchwartz (Pi.single (Fin.last d) (j.val + 1)) v
  obtain ⟨C₀, c₁, hC₀, hc₁, hker⟩ :=
    norm_iteratedDeriv_poissonKernelSymbol_le hm hc (α (Fin.last d))
  obtain ⟨M₁, hM₁, hB₁⟩ := norm_fourier_sliceSchwartz_le vj
  obtain ⟨M₂, hM₂, hB₂⟩ := norm_fourier_sliceSchwartz_le vj1
  let N : ℕ := d + 1 + 2 * m + 1
  let c₂ : ℝ := c₁ * t
  have hc₂ : 0 < c₂ := mul_pos hc₁ ht
  let D_exp : ℝ := (N.factorial : ℝ) / c₂ ^ N
  let K_μ : ℝ := (1 + 1 / μ) ^ N
  let C_dom : ℝ :=
    μ ^ (2 * m - MultiIndex.degree α) * C₀ * ((M₁ + M₂ / μ) * μ⁻¹ ^ j.val) * D_exp * K_μ
  refine ⟨C_dom, by positivity, fun y' ξ' {s} hs ↦ ?_⟩
  have hρ_pos : 0 < freqScale ξ' μ := freqScale_pos_of_pos ξ' hμ
  have hρ_ge_μ : μ ≤ freqScale ξ' μ := le_freqScale_of_nonneg ξ' hμ.le
  have hρ_ge_n : ‖ξ'‖ ≤ freqScale ξ' μ := norm_le_freqScale ξ' μ
  have hnorm_Φ : ‖Real.fourierChar (inner ℝ ξ' y') •
        (poissonTraceMultiplier hm c hc μ α j t s ξ' *
          𝓕 (traceSourceSchwartz d m μ j v s) ξ')‖ ≤
      μ ^ (2 * m - MultiIndex.degree α) *
        (freqScale ξ' μ) ^ (∑ i : Fin d, α i.castSucc) *
        (C₀ * (freqScale ξ' μ) ^ ((α (Fin.last d) : ℤ) - (j.val : ℤ)) *
          Real.exp (-c₁ * t * freqScale ξ' μ)) *
        ((freqScale ξ' μ) ^ (-(2 * (m : ℝ) - (j.val : ℕ) - 1)) * Real.exp (-s * freqScale ξ' μ)) *
        ((freqScale ξ' μ) ^ (2 * m - j.val) * M₁ +
            (freqScale ξ' μ) ^ (2 * m - j.val - 1) * M₂) := by
    simp only [Circle.norm_smul, norm_mul, poissonTraceMultiplier_def,
      fourier_traceSourceSchwartz_apply hμ j v s ξ']
    have h1 : ‖(μ : ℂ) ^ (2 * m - MultiIndex.degree α) *
          (2 * Real.pi * Complex.I) ^ (∑ i : Fin d, α i.castSucc) *
          (∏ i : Fin d, (ξ' i : ℂ) ^ (α i.castSucc))‖ ≤
        μ ^ (2 * m - MultiIndex.degree α) * (freqScale ξ' μ) ^ (∑ i : Fin d, α i.castSucc) := by
      simp only [norm_mul, norm_pow, Complex.norm_I, mul_one, Complex.norm_real,
        Complex.norm_ofNat, Real.norm_of_nonneg hμ.le, Real.norm_of_nonneg Real.pi_pos.le,
        norm_prod]
      have hprod : ∏ i : Fin d, ‖ξ' i‖ ^ (α i.castSucc) ≤
          ‖ξ'‖ ^ (∑ i : Fin d, α i.castSucc) := by
        calc ∏ i : Fin d, ‖ξ' i‖ ^ (α i.castSucc)
            ≤ ∏ i : Fin d, ‖ξ'‖ ^ (α i.castSucc) := by
              gcongr with i _; exact PiLp.norm_apply_le ξ' i
          _ = ‖ξ'‖ ^ (∑ i : Fin d, α i.castSucc) := by rw [Finset.prod_pow_eq_pow_sum]
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc (2 * Real.pi) ^ (∑ i : Fin d, α i.castSucc) *
              ∏ i : Fin d, ‖ξ' i‖ ^ (α i.castSucc)
          ≤ (2 * Real.pi) ^ (∑ i : Fin d, α i.castSucc) * ‖ξ'‖ ^ (∑ i : Fin d, α i.castSucc) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = (2 * Real.pi * ‖ξ'‖) ^ (∑ i : Fin d, α i.castSucc) := (mul_pow _ _ _).symm
        _ ≤ (freqScale ξ' μ) ^ (∑ i : Fin d, α i.castSucc) :=
            pow_le_pow_left₀ (by positivity) (two_pi_mul_norm_le_freqScale ξ' μ) _
    have h2 : ‖(((freqScale ξ' μ) ^ (-(2 * (m : ℝ) - (j.val : ℕ) - 1)) *
          Real.exp (-s * freqScale ξ' μ) : ℝ) : ℂ)‖ =
        (freqScale ξ' μ) ^ (-(2 * (m : ℝ) - (j.val : ℕ) - 1)) * Real.exp (-s * freqScale ξ' μ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h3 : ‖((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * m - j.val) * 𝓕 (sliceSchwartz d s vj) ξ' -
          ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * m - j.val - 1) * 𝓕 (sliceSchwartz d s vj1) ξ'‖ ≤
        (freqScale ξ' μ) ^ (2 * m - j.val) * M₁ + (freqScale ξ' μ) ^ (2 * m - j.val - 1) * M₂ := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
        exact mul_le_mul_of_nonneg_left (hB₁ s ξ') (by positivity)
      · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
        exact mul_le_mul_of_nonneg_left (hB₂ s ξ') (by positivity)
    have hP := hker ξ' hμ j ht.le
    rw [h2]
    have hstep : ‖(μ : ℂ) ^ (2 * m - MultiIndex.degree α) *
            (2 * Real.pi * Complex.I) ^ (∑ i : Fin d, α i.castSucc) *
            (∏ i : Fin d, (ξ' i : ℂ) ^ (α i.castSucc))‖ *
          ‖iteratedDeriv (α (Fin.last d)) (poissonKernelSymbol hm c hc ξ' μ j) t‖ *
          ((freqScale ξ' μ) ^ (-(2 * (m : ℝ) - (j.val : ℕ) - 1)) * Real.exp (-s * freqScale ξ' μ)) *
          ‖((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * m - j.val) * 𝓕 (sliceSchwartz d s vj) ξ' -
            ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * m - j.val - 1) * 𝓕 (sliceSchwartz d s vj1) ξ'‖ ≤
        μ ^ (2 * m - MultiIndex.degree α) *
          (freqScale ξ' μ) ^ (∑ i : Fin d, α i.castSucc) *
          (C₀ * (freqScale ξ' μ) ^ ((α (Fin.last d) : ℤ) - (j.val : ℤ)) *
            Real.exp (-c₁ * t * freqScale ξ' μ)) *
          ((freqScale ξ' μ) ^ (-(2 * (m : ℝ) - (j.val : ℕ) - 1)) * Real.exp (-s * freqScale ξ' μ)) *
          ((freqScale ξ' μ) ^ (2 * m - j.val) * M₁ +
            (freqScale ξ' μ) ^ (2 * m - j.val - 1) * M₂) := by gcongr
    simpa only [norm_mul, vj, vj1] using hstep
  refine hnorm_Φ.trans ?_
  have hexp_s : Real.exp (-s * freqScale ξ' μ) ≤ Real.exp (-μ * s) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hpow_comb : (freqScale ξ' μ) ^ (∑ i : Fin d, α i.castSucc) *
      (freqScale ξ' μ) ^ ((α (Fin.last d) : ℤ) - (j.val : ℤ)) *
      (freqScale ξ' μ) ^ (-(2 * (m : ℝ) - (j.val : ℕ) - 1)) *
      ((freqScale ξ' μ) ^ (2 * m - j.val) * M₁ + (freqScale ξ' μ) ^ (2 * m - j.val - 1) * M₂) ≤
      ((M₁ + M₂ / μ) * μ⁻¹ ^ j.val) * (freqScale ξ' μ) ^ (MultiIndex.degree α + 1) := by
    have hM : (freqScale ξ' μ) ^ (2 * m - j.val) * M₁ +
        (freqScale ξ' μ) ^ (2 * m - j.val - 1) * M₂ ≤
        (M₁ + M₂ / μ) * (freqScale ξ' μ) ^ (2 * m - j.val) := by
      have hsub : (freqScale ξ' μ) ^ (2 * m - j.val - 1) ≤
          μ⁻¹ * (freqScale ξ' μ) ^ (2 * m - j.val) := by
        have h1 : 1 ≤ μ⁻¹ * freqScale ξ' μ := by rw [inv_mul_eq_div, one_le_div hμ]; exact hρ_ge_μ
        have hpow_eq : (freqScale ξ' μ) ^ (2 * m - j.val) =
            (freqScale ξ' μ) ^ (2 * m - j.val - 1) * freqScale ξ' μ := by
          rw [← pow_succ, show 2 * m - j.val - 1 + 1 = 2 * m - j.val by omega]
        calc (freqScale ξ' μ) ^ (2 * m - j.val - 1)
            = (freqScale ξ' μ) ^ (2 * m - j.val - 1) * 1 := (mul_one _).symm
          _ ≤ (freqScale ξ' μ) ^ (2 * m - j.val - 1) * (μ⁻¹ * freqScale ξ' μ) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = μ⁻¹ * (freqScale ξ' μ) ^ (2 * m - j.val) := by rw [hpow_eq]; ring
      rw [add_mul, div_eq_mul_inv]
      nlinarith [hM₂]
    have hdeg_split : (∑ i : Fin d, α i.castSucc) + α (Fin.last d) = MultiIndex.degree α := by
      rw [MultiIndex.degree_def, Fin.sum_univ_castSucc]
    have hrp : (freqScale ξ' μ) ^ (∑ i : Fin d, α i.castSucc) *
        (freqScale ξ' μ) ^ ((α (Fin.last d) : ℤ) - (j.val : ℤ)) *
        (freqScale ξ' μ) ^ (-(2 * (m : ℝ) - (j.val : ℕ) - 1)) *
        (freqScale ξ' μ) ^ (2 * m - j.val) =
        (freqScale ξ' μ)⁻¹ ^ j.val * (freqScale ξ' μ) ^ (MultiIndex.degree α + 1) := by
      rw [inv_pow, ← Real.rpow_natCast (freqScale ξ' μ), ← Real.rpow_intCast (freqScale ξ' μ),
        ← Real.rpow_natCast (freqScale ξ' μ), ← Real.rpow_natCast (freqScale ξ' μ),
        ← Real.rpow_natCast (freqScale ξ' μ), ← Real.rpow_neg hρ_pos.le,
        ← Real.rpow_add hρ_pos, ← Real.rpow_add hρ_pos, ← Real.rpow_add hρ_pos,
        ← Real.rpow_add hρ_pos]
      congr 1
      rw [Nat.cast_sub (by omega), ← hdeg_split]; push_cast; ring
    have hinv_le : (freqScale ξ' μ)⁻¹ ^ j.val ≤ μ⁻¹ ^ j.val :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ hμ hρ_ge_μ) j.val
    calc _ ≤ (freqScale ξ' μ) ^ (∑ i : Fin d, α i.castSucc) *
            (freqScale ξ' μ) ^ ((α (Fin.last d) : ℤ) - (j.val : ℤ)) *
            (freqScale ξ' μ) ^ (-(2 * (m : ℝ) - (j.val : ℕ) - 1)) *
            ((M₁ + M₂ / μ) * (freqScale ξ' μ) ^ (2 * m - j.val)) := by gcongr
      _ = (M₁ + M₂ / μ) * ((freqScale ξ' μ) ^ (∑ i : Fin d, α i.castSucc) *
            (freqScale ξ' μ) ^ ((α (Fin.last d) : ℤ) - (j.val : ℤ)) *
            (freqScale ξ' μ) ^ (-(2 * (m : ℝ) - (j.val : ℕ) - 1)) *
            (freqScale ξ' μ) ^ (2 * m - j.val)) := by ring
      _ = (M₁ + M₂ / μ) * ((freqScale ξ' μ)⁻¹ ^ j.val *
            (freqScale ξ' μ) ^ (MultiIndex.degree α + 1)) := by rw [hrp]
      _ ≤ (M₁ + M₂ / μ) * (μ⁻¹ ^ j.val * (freqScale ξ' μ) ^ (MultiIndex.degree α + 1)) := by gcongr
      _ = ((M₁ + M₂ / μ) * μ⁻¹ ^ j.val) * (freqScale ξ' μ) ^ (MultiIndex.degree α + 1) := by ring
  have hdecay : (freqScale ξ' μ) ^ (MultiIndex.degree α + 1) *
      Real.exp (-c₁ * t * freqScale ξ' μ) ≤
      D_exp * K_μ * (1 + ‖ξ'‖) ^ (-(d + 1 : ℤ)) := by
    have hfac_e : (c₂ * freqScale ξ' μ) ^ N / (N.factorial : ℝ) ≤
        Real.exp (c₂ * freqScale ξ' μ) :=
      Real.pow_div_factorial_le_exp (c₂ * freqScale ξ' μ) (by positivity) N
    have hexp_b : (freqScale ξ' μ) ^ N * Real.exp (-c₁ * t * freqScale ξ' μ) ≤ D_exp := by
      rw [show -c₁ * t * freqScale ξ' μ = -(c₂ * freqScale ξ' μ) by dsimp only [c₂]; ring,
        Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have h1 : (freqScale ξ' μ) ^ N =
          D_exp * ((c₂ * freqScale ξ' μ) ^ N / (N.factorial : ℝ)) := by
        dsimp only [D_exp]; rw [mul_pow]
        have hc2 : c₂ ^ N ≠ 0 := (pow_pos hc₂ N).ne'
        have hNf : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N)
        field_simp; rw [mul_pow]; dsimp only [c₂]; rw [mul_pow]; ring
      exact h1.le.trans (mul_le_mul_of_nonneg_left hfac_e (by positivity))
    have h1_le_ρ : 1 ≤ (1 / μ) * freqScale ξ' μ := by
      rw [one_div_mul_eq_div, one_le_div hμ]; exact hρ_ge_μ
    have h1ρ : 1 + ‖ξ'‖ ≤ (1 + 1 / μ) * freqScale ξ' μ := by nlinarith
    have h1_le_mul : 1 ≤ (1 + 1 / μ) * freqScale ξ' μ := by linarith [norm_nonneg ξ']
    have h1_le_K : (1 : ℝ) ≤ 1 + 1 / μ := by linarith [show (0 : ℝ) < 1 / μ by positivity]
    let r : ℕ := 2 * m - MultiIndex.degree α
    have hr_sum : d + 1 + (MultiIndex.degree α + 1) + r = N := by dsimp only [N, r]; omega
    have hr_le : d + 1 + r ≤ N := by dsimp only [N, r]; omega
    have h1_le : (1 + ‖ξ'‖) ^ (d + 1) * (freqScale ξ' μ) ^ (MultiIndex.degree α + 1) ≤
        K_μ * (freqScale ξ' μ) ^ N := by
      have hpow_r : (1 : ℝ) ≤ ((1 + 1 / μ) * freqScale ξ' μ) ^ r := one_le_pow₀ h1_le_mul
      calc (1 + ‖ξ'‖) ^ (d + 1) * (freqScale ξ' μ) ^ (MultiIndex.degree α + 1)
          = (1 + ‖ξ'‖) ^ (d + 1) * (freqScale ξ' μ) ^ (MultiIndex.degree α + 1) * 1 :=
            (mul_one _).symm
        _ ≤ ((1 + 1 / μ) * freqScale ξ' μ) ^ (d + 1) *
              (freqScale ξ' μ) ^ (MultiIndex.degree α + 1) *
              ((1 + 1 / μ) * freqScale ξ' μ) ^ r := by gcongr
        _ = (1 + 1 / μ) ^ (d + 1 + r) *
              (freqScale ξ' μ) ^ (d + 1 + (MultiIndex.degree α + 1) + r) := by
            rw [mul_pow, mul_pow, pow_add, pow_add, pow_add]; ring
        _ ≤ K_μ * (freqScale ξ' μ) ^ N := by
            rw [hr_sum]; dsimp only [K_μ]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1_le_K hr_le) (by positivity)
    rw [show -(d + 1 : ℤ) = -((d + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc (freqScale ξ' μ) ^ (MultiIndex.degree α + 1) * Real.exp (-c₁ * t * freqScale ξ' μ) *
            (1 + ‖ξ'‖) ^ (d + 1)
        = (1 + ‖ξ'‖) ^ (d + 1) * (freqScale ξ' μ) ^ (MultiIndex.degree α + 1) *
            Real.exp (-c₁ * t * freqScale ξ' μ) := by ring
      _ ≤ K_μ * (freqScale ξ' μ) ^ N * Real.exp (-c₁ * t * freqScale ξ' μ) := by gcongr
      _ = K_μ * ((freqScale ξ' μ) ^ N * Real.exp (-c₁ * t * freqScale ξ' μ)) := by ring
      _ ≤ K_μ * D_exp := by gcongr
      _ = D_exp * K_μ := mul_comm _ _
  calc μ ^ (2 * m - MultiIndex.degree α) *
          (freqScale ξ' μ) ^ (∑ i : Fin d, α i.castSucc) *
          (C₀ * (freqScale ξ' μ) ^ ((α (Fin.last d) : ℤ) - (j.val : ℤ)) *
            Real.exp (-c₁ * t * freqScale ξ' μ)) *
          ((freqScale ξ' μ) ^ (-(2 * (m : ℝ) - (j.val : ℕ) - 1)) * Real.exp (-s * freqScale ξ' μ)) *
          ((freqScale ξ' μ) ^ (2 * m - j.val) * M₁ + (freqScale ξ' μ) ^ (2 * m - j.val - 1) * M₂)
      = μ ^ (2 * m - MultiIndex.degree α) * C₀ *
          ((freqScale ξ' μ) ^ (∑ i : Fin d, α i.castSucc) *
            (freqScale ξ' μ) ^ ((α (Fin.last d) : ℤ) - (j.val : ℤ)) *
            (freqScale ξ' μ) ^ (-(2 * (m : ℝ) - (j.val : ℕ) - 1)) *
            ((freqScale ξ' μ) ^ (2 * m - j.val) * M₁ +
                (freqScale ξ' μ) ^ (2 * m - j.val - 1) * M₂)) *
          Real.exp (-c₁ * t * freqScale ξ' μ) * Real.exp (-s * freqScale ξ' μ) := by ring
    _ ≤ μ ^ (2 * m - MultiIndex.degree α) * C₀ *
          (((M₁ + M₂ / μ) * μ⁻¹ ^ j.val) * (freqScale ξ' μ) ^ (MultiIndex.degree α + 1)) *
          Real.exp (-c₁ * t * freqScale ξ' μ) * Real.exp (-μ * s) := by gcongr
    _ = μ ^ (2 * m - MultiIndex.degree α) * C₀ * ((M₁ + M₂ / μ) * μ⁻¹ ^ j.val) *
          ((freqScale ξ' μ) ^ (MultiIndex.degree α + 1) * Real.exp (-c₁ * t * freqScale ξ' μ)) *
          Real.exp (-μ * s) := by ring
    _ ≤ μ ^ (2 * m - MultiIndex.degree α) * C₀ * ((M₁ + M₂ / μ) * μ⁻¹ ^ j.val) *
          (D_exp * K_μ * (1 + ‖ξ'‖) ^ (-(d + 1 : ℤ))) * Real.exp (-μ * s) := by gcongr
    _ = (C_dom * (1 + ‖ξ'‖) ^ (-(d + 1 : ℤ))) * Real.exp (-μ * s) := by dsimp only [C_dom]; ring

private lemma continuous_poissonTrace_integrand_triple {d m : ℕ} (hm : 1 ≤ m)
    {c : MultiIndex (d + 1) → ℂ} (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    {μ : ℝ} (hμ : 0 < μ) (t : ℝ) (α : MultiIndex (d + 1)) (j : Fin m)
    (v : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) :
    Continuous (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
      Real.fourierChar (inner ℝ q.2 q.1.1) •
        (poissonTraceMultiplier hm c hc μ α j t q.1.2 q.2 *
          𝓕 (traceSourceSchwartz d m μ j v q.1.2) q.2)) := by
  let vj := coordMultiDerivSchwartz (Pi.single (Fin.last d) j.val) v
  let vj1 := coordMultiDerivSchwartz (Pi.single (Fin.last d) (j.val + 1)) v
  have hρ_cont := continuous_freqScale_bounds (d := d) μ
  have hmap : Continuous (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
      (q.2, q.1.2)) := continuous_snd.prodMk (continuous_snd.comp continuous_fst)
  have hf1 := (continuous_fourier_sliceSchwartz_joint vj).comp hmap
  dsimp only [Function.comp_def] at hf1
  have hf2 := (continuous_fourier_sliceSchwartz_joint vj1).comp hmap
  dsimp only [Function.comp_def] at hf2
  have heq : (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
      Real.fourierChar (inner ℝ q.2 q.1.1) •
        (poissonTraceMultiplier hm c hc μ α j t q.1.2 q.2 *
          𝓕 (traceSourceSchwartz d m μ j v q.1.2) q.2)) =
      fun q ↦ Real.fourierChar (inner ℝ q.2 q.1.1) •
        (((μ : ℂ) ^ (2 * m - MultiIndex.degree α) *
          (2 * Real.pi * Complex.I) ^ (∑ i : Fin d, α i.castSucc) *
          (∏ i : Fin d, (q.2 i : ℂ) ^ (α i.castSucc)) *
          iteratedDeriv (α (Fin.last d)) (poissonKernelSymbol hm c hc q.2 μ j) t *
          ((((freqScale q.2 μ) ^ (-(2 * (m : ℝ) - (j.val : ℕ) - 1)) *
            Real.exp (-q.1.2 * freqScale q.2 μ) : ℝ) : ℂ))) *
        (((freqScale q.2 μ : ℝ) : ℂ) ^ (2 * m - j.val) * 𝓕 (sliceSchwartz d q.1.2 vj) q.2 -
          ((freqScale q.2 μ : ℝ) : ℂ) ^ (2 * m - j.val - 1) * 𝓕 (sliceSchwartz d q.1.2 vj1) q.2)) :=
    funext fun ⟨⟨y', s⟩, ξ'⟩ ↦ by
      simp only [poissonTraceMultiplier_def, fourier_traceSourceSchwartz_apply hμ j v s ξ',
        vj, vj1]
  rw [heq]
  have hprod_cont : ∀ s : Finset (Fin d), Continuous
      (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
        ∏ i ∈ s, (q.2 i : ℂ) ^ (α i.castSucc)) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      have hfn : (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
          ∏ i ∈ insert a s, (q.2 i : ℂ) ^ (α i.castSucc)) =
          fun q ↦ (q.2 a : ℂ) ^ (α a.castSucc) * ∏ i ∈ s, (q.2 i : ℂ) ^ (α i.castSucc) :=
        funext fun q ↦ Finset.prod_insert ha
      rw [hfn]
      exact ((Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp
        continuous_snd)).pow _).mul ih
  refine (Real.continuous_fourierChar.comp
    (continuous_snd.inner (continuous_fst.comp continuous_fst))).smul ?_
  refine Continuous.mul ?_ ?_
  · refine Continuous.mul ?_ ?_
    · refine Continuous.mul ?_ ?_
      · exact continuous_const.mul (hprod_cont Finset.univ)
      · exact (continuous_iteratedDeriv_poissonKernelSymbol_joint hm hc hμ j _).comp
          (continuous_snd.prodMk continuous_const)
    · exact Complex.continuous_ofReal.comp
        (((hρ_cont.comp continuous_snd).rpow continuous_const
          (fun q ↦ Or.inl (freqScale_pos_of_pos q.2 hμ).ne')).mul
          (Real.continuous_exp.comp
            ((continuous_snd.comp continuous_fst).neg.mul (hρ_cont.comp continuous_snd))))
  · exact (((Complex.continuous_ofReal.comp (hρ_cont.comp continuous_snd)).pow _).mul hf1).sub
      (((Complex.continuous_ofReal.comp (hρ_cont.comp continuous_snd)).pow _).mul hf2)

private lemma continuousOn_poissonTraceMultiplier_traceSource {d m : ℕ} (hm : 1 ≤ m)
    {c : MultiIndex (d + 1) → ℂ} (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    {μ t : ℝ} (hμ : 0 < μ) (ht : 0 < t) {α : MultiIndex (d + 1)}
    (hα : MultiIndex.degree α ≤ 2 * m) (j : Fin m)
    (v : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) :
    ContinuousOn (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      SchwartzMap.fourierMultiplierCLM ℂ (poissonTraceMultiplier hm c hc μ α j t q.2)
        (traceSourceSchwartz d m μ j v q.2) q.1) (Set.univ ×ˢ Ioi (0 : ℝ)) := by
  obtain ⟨C_dom, _, hdom⟩ := exists_dom_poissonTrace_integrand hm hc hμ ht hα j v
  have hcont_triple := continuous_poissonTrace_integrand_triple hm hc hμ t α j v
  have hcont_int : ContinuousOn (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ∫ ξ' : EuclideanSpace ℝ (Fin d),
        Real.fourierChar (inner ℝ ξ' q.1) •
          (poissonTraceMultiplier hm c hc μ α j t q.2 ξ' *
            𝓕 (traceSourceSchwartz d m μ j v q.2) ξ')) (Set.univ ×ˢ Ioi (0 : ℝ)) := by
    refine continuousOn_of_dominated
      (bound := fun ξ' ↦ C_dom * (1 + ‖ξ'‖) ^ (-(d + 1 : ℤ))) ?_ ?_
      ((integrable_inv_one_add_norm_pow d).const_mul C_dom) ?_
    · intro q _
      have hq_map : Continuous (fun ξ' : EuclideanSpace ℝ (Fin d) ↦ (q, ξ')) :=
        continuous_const.prodMk continuous_id
      have hc_q := hcont_triple.comp hq_map
      dsimp only [Function.comp_def] at hc_q
      exact hc_q.aestronglyMeasurable
    · intro q hq
      filter_upwards with ξ'
      have hs : 0 < q.2 := hq.2
      have hexp : Real.exp (-μ * q.2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      calc ‖Real.fourierChar (inner ℝ ξ' q.1) •
              (poissonTraceMultiplier hm c hc μ α j t q.2 ξ' *
                𝓕 (traceSourceSchwartz d m μ j v q.2) ξ')‖
          ≤ (C_dom * (1 + ‖ξ'‖) ^ (-(d + 1 : ℤ))) * Real.exp (-μ * q.2) := hdom q.1 ξ' hs
        _ ≤ (C_dom * (1 + ‖ξ'‖) ^ (-(d + 1 : ℤ))) * 1 :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = C_dom * (1 + ‖ξ'‖) ^ (-(d + 1 : ℤ)) := mul_one _
    · filter_upwards with ξ'
      have hξ_map : Continuous (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ (q, ξ')) :=
        continuous_id.prodMk continuous_const
      have hc_ξ := hcont_triple.comp hξ_map
      dsimp only [Function.comp_def] at hc_ξ
      exact hc_ξ.continuousOn
  refine hcont_int.congr fun ⟨y', s⟩ hq ↦ ?_
  have hs : 0 < s := hq.2
  rw [SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  refine integral_congr_ae (Eventually.of_forall fun ξ' ↦ ?_)
  dsimp only
  rw [SchwartzMap.smulLeftCLM_apply_apply
    (hasTemperateGrowth_poissonTraceMultiplier hm hc hα j hμ ht hs), smul_eq_mul]

private lemma coordMultiDeriv_poissonCorrector_eq_integral_trace {d m : ℕ} (hm : 1 ≤ m)
    {c : MultiIndex (d + 1) → ℂ} (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    {μ : ℝ} (hμ : 0 < μ) {α : MultiIndex (d + 1)} (hα : MultiIndex.degree α ≤ 2 * m)
    (v : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) (y' : EuclideanSpace ℝ (Fin d))
    {t : ℝ} (ht : 0 < t) :
    (μ : ℂ) ^ (2 * m - MultiIndex.degree α) *
        coordMultiDeriv α (poissonCorrector hm hc μ v) (appendCoord y' t) =
      ∑ j : Fin m, ∫ s in Ioi (0 : ℝ),
        SchwartzMap.fourierMultiplierCLM ℂ (poissonTraceMultiplier hm c hc μ α j t s)
          (traceSourceSchwartz d m μ j v s) y' := by
  have hmem : appendCoord y' t ∈ (halfSpaceOpen d : Set _) := by
    simp [mem_halfSpaceOpen_iff, appendCoord_last, ht]
  rw [coordMultiDeriv_poissonCorrector_eq hm hc hμ v α hmem, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let vj := coordMultiDerivSchwartz (Pi.single (Fin.last d) j.val) v
  let vj1 := coordMultiDerivSchwartz (Pi.single (Fin.last d) (j.val + 1)) v
  have hvj1_eq : coordMultiDerivSchwartz (Pi.single (Fin.last d) 1) vj = vj1 := by
    dsimp only [vj, vj1]
    rw [← coordMultiDerivSchwartz_add]
    have hidx : (Pi.single (Fin.last d) 1 : MultiIndex (d + 1)) +
        Pi.single (Fin.last d) j.val = Pi.single (Fin.last d) (j.val + 1) := by
      ext k; by_cases hk : k = Fin.last d <;> simp [hk, add_comm]
    rw [hidx]
  have htg_α : Function.HasTemperateGrowth (fun ξ' : EuclideanSpace ℝ (Fin d) ↦
      (2 * Real.pi * Complex.I) ^ (∑ i : Fin d, α i.castSucc) *
        ∏ i : Fin d, (ξ' i : ℂ) ^ (α i.castSucc)) := by
    refine (Function.HasTemperateGrowth.const _).mul ?_
    have hprod : ∀ s : Finset (Fin d), Function.HasTemperateGrowth
        (fun ξ' : EuclideanSpace ℝ (Fin d) ↦ ∏ i ∈ s, (ξ' i : ℂ) ^ (α i.castSucc)) := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp [Function.HasTemperateGrowth.const]
      | @insert i s hi ihs =>
        have heq : (fun ξ' : EuclideanSpace ℝ (Fin d) ↦
            ∏ k ∈ insert i s, (ξ' k : ℂ) ^ (α k.castSucc)) =
            fun ξ' ↦ (ξ' i : ℂ) ^ (α i.castSucc) * ∏ k ∈ s, (ξ' k : ℂ) ^ (α k.castSucc) :=
          funext fun ξ' ↦ Finset.prod_insert hi
        rw [heq]
        exact ((Complex.ofRealCLM.comp (EuclideanSpace.proj i)).hasTemperateGrowth.pow _).mul ihs
    exact hprod Finset.univ
  let Φ : EuclideanSpace ℝ (Fin d) → ℝ → ℂ := fun ξ' s ↦
    Real.fourierChar (inner ℝ ξ' y') •
      (poissonTraceMultiplier hm c hc μ α j t s ξ' *
        𝓕 (traceSourceSchwartz d m μ j v s) ξ')
  have hΦ_inner_s : ∀ s : ℝ, 0 < s →
      SchwartzMap.fourierMultiplierCLM ℂ (poissonTraceMultiplier hm c hc μ α j t s)
        (traceSourceSchwartz d m μ j v s) y' =
      ∫ ξ' : EuclideanSpace ℝ (Fin d), Φ ξ' s := fun s hs ↦ by
    rw [SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    refine integral_congr_ae (Eventually.of_forall fun ξ' ↦ ?_)
    dsimp only [Φ]
    rw [SchwartzMap.smulLeftCLM_apply_apply
      (hasTemperateGrowth_poissonTraceMultiplier hm hc hα j hμ ht hs), smul_eq_mul]
  have hΦ_inner_ξ : ∀ ξ' : EuclideanSpace ℝ (Fin d),
      (μ : ℂ) ^ (2 * m - MultiIndex.degree α) *
        (Real.fourierChar (inner ℝ ξ' y') •
          (iteratedDeriv (α (Fin.last d)) (poissonKernelSymbol hm c hc ξ' μ j) t *
            ((2 * Real.pi * Complex.I) ^ (∑ i : Fin d, α i.castSucc) *
              (∏ i : Fin d, (ξ' i : ℂ) ^ (α i.castSucc)) * 𝓕 (sliceSchwartz d 0 vj) ξ'))) =
      ∫ s in Ioi (0 : ℝ), Φ ξ' s := fun ξ' ↦ by
    rw [fourier_sliceSchwartz_zero_eq_integral vj hμ ξ', hvj1_eq]
    have hρ_pos : 0 < freqScale ξ' μ := freqScale_pos_of_pos ξ' hμ
    have hfactor : ∀ s : ℝ, Φ ξ' s =
        ((μ : ℂ) ^ (2 * m - MultiIndex.degree α) *
          (Real.fourierChar (inner ℝ ξ' y') : ℂ) *
          iteratedDeriv (α (Fin.last d)) (poissonKernelSymbol hm c hc ξ' μ j) t *
          ((2 * Real.pi * Complex.I) ^ (∑ i : Fin d, α i.castSucc) *
            (∏ i : Fin d, (ξ' i : ℂ) ^ (α i.castSucc)))) *
        ((Real.exp (-s * freqScale ξ' μ) : ℂ) *
          ((freqScale ξ' μ : ℂ) * 𝓕 (sliceSchwartz d s vj) ξ' -
            𝓕 (sliceSchwartz d s vj1) ξ')) := fun s ↦ by
      simp only [Φ, Circle.smul_def, poissonTraceMultiplier_def,
        fourier_traceSourceSchwartz_apply hμ j v s ξ', Complex.ofReal_mul]
      have hpow_cancel1 : (((freqScale ξ' μ) ^ (-(2 * (m : ℝ) - (j.val : ℕ) - 1)) : ℝ) : ℂ) *
          ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * m - j.val) = (freqScale ξ' μ : ℂ) := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Real.rpow_natCast,
          ← Real.rpow_add hρ_pos]
        have hexp : -(2 * (m : ℝ) - (j.val : ℕ) - 1) + ((2 * m - j.val : ℕ) : ℝ) = 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hexp, Real.rpow_one]
      have hpow_cancel2 : (((freqScale ξ' μ) ^ (-(2 * (m : ℝ) - (j.val : ℕ) - 1)) : ℝ) : ℂ) *
          ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * m - j.val - 1) = 1 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Real.rpow_natCast,
          ← Real.rpow_add hρ_pos]
        have hexp : -(2 * (m : ℝ) - (j.val : ℕ) - 1) + ((2 * m - j.val - 1 : ℕ) : ℝ) = 0 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        rw [hexp, Real.rpow_zero, Complex.ofReal_one]
      calc (Real.fourierChar (inner ℝ ξ' y') : ℂ) *
              ((μ : ℂ) ^ (2 * m - MultiIndex.degree α) *
                (2 * Real.pi * Complex.I) ^ (∑ i : Fin d, α i.castSucc) *
                (∏ i : Fin d, (ξ' i : ℂ) ^ (α i.castSucc)) *
                iteratedDeriv (α (Fin.last d)) (poissonKernelSymbol hm c hc ξ' μ j) t *
                ((((freqScale ξ' μ) ^ (-(2 * (m : ℝ) - (j.val : ℕ) - 1)) : ℝ) : ℂ) *
                  (Real.exp (-s * freqScale ξ' μ) : ℂ)) *
                (((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * m - j.val) * 𝓕 (sliceSchwartz d s vj) ξ' -
                  ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * m - j.val - 1) * 𝓕 (sliceSchwartz d s vj1) ξ'))
          = ((μ : ℂ) ^ (2 * m - MultiIndex.degree α) * (Real.fourierChar (inner ℝ ξ' y') : ℂ) *
              iteratedDeriv (α (Fin.last d)) (poissonKernelSymbol hm c hc ξ' μ j) t *
              ((2 * Real.pi * Complex.I) ^ (∑ i : Fin d, α i.castSucc) *
                (∏ i : Fin d, (ξ' i : ℂ) ^ (α i.castSucc)))) *
            ((Real.exp (-s * freqScale ξ' μ) : ℂ) *
              ((((freqScale ξ' μ) ^ (-(2 * (m : ℝ) - (j.val : ℕ) - 1)) : ℝ) : ℂ) *
                  ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * m - j.val) * 𝓕 (sliceSchwartz d s vj) ξ' -
                (((freqScale ξ' μ) ^ (-(2 * (m : ℝ) - (j.val : ℕ) - 1)) : ℝ) : ℂ) *
                  ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * m - j.val - 1) * 𝓕 (sliceSchwartz d s vj1) ξ'))
            := by ring
        _ = _ := by rw [hpow_cancel1, hpow_cancel2, one_mul]
    simp_rw [hfactor, integral_const_mul, Circle.smul_def]; ring
  have hΦ_int : Integrable (Function.uncurry Φ)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    obtain ⟨C_dom, _, hdom⟩ := exists_dom_poissonTrace_integrand hm hc hμ ht hα j v
    have hmap_Φ : Continuous (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ ((y', q.2), q.1)) :=
      (continuous_const.prodMk continuous_snd).prodMk continuous_fst
    have hcont_Φ0 := (continuous_poissonTrace_integrand_triple hm hc hμ t α j v).comp hmap_Φ
    dsimp only [Function.comp_def] at hcont_Φ0
    have hcont_Φ : Continuous (Function.uncurry Φ) := by
      have heq_Φ : Function.uncurry Φ = fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
          Real.fourierChar (inner ℝ q.1 y') •
            (poissonTraceMultiplier hm c hc μ α j t q.2 q.1 *
              𝓕 (traceSourceSchwartz d m μ j v q.2) q.1) :=
        funext fun ⟨_, _⟩ ↦ rfl
      rw [heq_Φ]; exact hcont_Φ0
    have hdom_prod : Integrable
        (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
          (C_dom * (1 + ‖q.1‖) ^ (-(d + 1 : ℤ))) * Real.exp (-μ * q.2))
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      ((integrable_inv_one_add_norm_pow d).const_mul C_dom).mul_prod
        (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hμ) 0)
    refine hdom_prod.mono' hcont_Φ.aestronglyMeasurable ?_
    have hae_s : ∀ᵐ q ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
        (volume.restrict (Ioi (0 : ℝ)))), 0 < q.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hae_s] with ⟨ξ', s⟩ (hs : 0 < s)
    exact hdom y' ξ' hs
  rw [setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ hΦ_inner_s s hs,
    ← integral_integral_swap hΦ_int]
  have hpi : poissonIntegral hm hc μ j (α (Fin.last d))
        (SchwartzMap.smulLeftCLM ℂ
          (fun ξ' : EuclideanSpace ℝ (Fin d) ↦
            (2 * Real.pi * Complex.I) ^ (∑ i : Fin d, α i.castSucc) *
              ∏ i : Fin d, (ξ' i : ℂ) ^ (α i.castSucc))
          (𝓕 (sliceSchwartz d 0 vj))) (appendCoord y' t) =
      ∫ ξ' : EuclideanSpace ℝ (Fin d),
        Real.fourierChar (inner ℝ ξ' y') •
          (iteratedDeriv (α (Fin.last d)) (poissonKernelSymbol hm c hc ξ' μ j) t *
            (SchwartzMap.smulLeftCLM ℂ
              (fun ξ' : EuclideanSpace ℝ (Fin d) ↦
                (2 * Real.pi * Complex.I) ^ (∑ i : Fin d, α i.castSucc) *
                  ∏ i : Fin d, (ξ' i : ℂ) ^ (α i.castSucc))
              (𝓕 (sliceSchwartz d 0 vj)) ξ')) := by
    rw [poissonIntegral_def, appendCoord_last,
      show ((appendCoordCLE d).symm (appendCoord y' t)).1 = y' by
        rw [← appendCoordCLE_apply (y', t), (appendCoordCLE d).symm_apply_apply]]
  rw [hpi, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ' ↦ ?_)
  dsimp only
  rw [SchwartzMap.smulLeftCLM_apply_apply htg_α, smul_eq_mul]
  exact hΦ_inner_ξ ξ'

private lemma aemeasurable_eLpNorm_sliceSchwartz {d : ℕ} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p ≠ ⊤) (w : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) :
    AEMeasurable (fun s : ℝ ↦ eLpNorm (sliceSchwartz d s w) p volume)
      (volume.restrict (Ioi (0 : ℝ))) := by
  have hmeas_g : Measurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ‖w (appendCoord q.1 q.2)‖ₑ ^ p.toReal) := by
    have hfn : (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖w (appendCoord q.1 q.2)‖ₑ ^ p.toReal) =
        fun q ↦ ‖w (appendCoordCLE d q)‖ₑ ^ p.toReal :=
      funext fun q ↦ by rw [appendCoordCLE_apply]
    rw [hfn]
    exact ((continuous_eNorm.comp
      (w.continuous.comp (appendCoordCLE d).continuous)).measurable.pow_const p.toReal)
  have heq : (fun s : ℝ ↦ eLpNorm (sliceSchwartz d s w) p volume) =
      fun s ↦ (∫⁻ y' : EuclideanSpace ℝ (Fin d),
        ‖w (appendCoord y' s)‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
    funext s
    rw [eLpNorm_eq_eLpNorm' hp0 hp_top (sliceSchwartz d s w).continuous.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm]
    congr 1; exact lintegral_congr fun y' ↦ by rw [sliceSchwartz_apply]
  rw [heq]
  exact ((Measurable.lintegral_prod_left' hmeas_g).pow_const (1 / p.toReal)).aemeasurable

/-- Uniform half-space `L^p` estimate for the Poisson boundary corrector `K_μ v`:
for every `1 < p < ∞`, there exists `C > 0` independent of `μ > 0`, `|α| ≤ 2m`, and `v` such that
`μ^{2m - |α|} ‖∂^α (K_μ v)‖_{L^p(ℝ^{d+1}_+)} ≤ C ∑_{|γ| ≤
  2m} μ^{2m - |γ|} ‖∂^γ v‖_{L^p(ℝ^{d+1}_+)}`. -/
theorem exists_const_eLpNorm_coordMultiDeriv_poissonCorrector_le {d m : ℕ} (hm : 1 ≤ m)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    {c : MultiIndex (d + 1) → ℂ} (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : ℝ}, 0 < μ → ∀ (α : MultiIndex (d + 1)), MultiIndex.degree α ≤ 2 * m →
      ∀ (v : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)),
        ENNReal.ofReal (μ ^ (2 * m - MultiIndex.degree α)) *
          eLpNorm (coordMultiDeriv α (poissonCorrector hm hc μ v)) p
            (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))) ≤
          ENNReal.ofReal C *
            ∑ γ ∈ multiIndicesLe (d + 1) (2 * m),
              ENNReal.ofReal (μ ^ (2 * m - MultiIndex.degree γ)) *
                eLpNorm (coordMultiDeriv γ v) p
                  (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp_gt : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp1
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt
  choose C_src hC_src_pos hC_src using fun j : Fin m ↦
    exists_const_eLpNorm_traceSourceSchwartz_le (d := d) (m := m) hp1 hp_top j
  choose! C_P hC_P_pos hC_P using fun (α : MultiIndex (d + 1)) (hα : MultiIndex.degree α ≤ 2 * m)
    (j : Fin m) ↦ exists_const_eLpNorm_poissonTraceMultiplier_apply_le hm hp1 hp_top hc hα j
  let C_max : ℝ := ∑ α ∈ multiIndicesLe (d + 1) (2 * m), ∑ j : Fin m, C_P α j * C_src j
  let C_tot : ℝ := (m : ℝ) * hardyHilbertConst p * (C_max + 1)
  have hCH : 0 < hardyHilbertConst p := hardyHilbertConst_pos hp1 hp_top
  have hC_max_nn : 0 ≤ C_max := Finset.sum_nonneg fun α hα ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hC_P_pos α (mem_multiIndicesLe.1 hα) j).le (hC_src_pos j).le
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  refine ⟨C_tot, by positivity, fun {μ} hμ α hα v ↦ ?_⟩
  let Ω := halfSpaceOpen d
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))
  let S_fun : ℝ → ℝ≥0∞ := fun s ↦
    ∑ γ ∈ multiIndicesLe (d + 1) (2 * m),
      ENNReal.ofReal (μ ^ (2 * m - MultiIndex.degree γ)) *
        eLpNorm (sliceSchwartz d s (coordMultiDerivSchwartz γ v)) p volume
  have hS_meas : AEMeasurable S_fun (volume.restrict (Ioi (0 : ℝ))) :=
    Finset.aemeasurable_fun_sum _ fun γ _ ↦
      (aemeasurable_eLpNorm_sliceSchwartz hp0 hp_top (coordMultiDerivSchwartz γ v)).const_mul _
  have hcont_α : ContinuousOn (coordMultiDeriv α (poissonCorrector hm hc μ v)) (Ω : Set _) := by
    have heq_on : EqOn (coordMultiDeriv α (poissonCorrector hm hc μ v))
        (fun y ↦ ∑ j : Fin m, poissonIntegral hm hc μ j (α (Fin.last d))
          (SchwartzMap.smulLeftCLM ℂ _
            (𝓕 (sliceSchwartz d 0 (coordMultiDerivSchwartz (Pi.single (Fin.last d) j.val) v)))) y)
        (Ω : Set _) := fun y hy ↦ coordMultiDeriv_poissonCorrector_eq hm hc hμ v α hy
    have hsum_cont : ∀ (s : Finset (Fin m)) (F : Fin m → EuclideanSpace ℝ (Fin (d + 1)) → ℂ),
        (∀ j ∈ s, ContinuousOn (F j) (Ω : Set _)) →
        ContinuousOn (fun y ↦ ∑ j ∈ s, F j y) (Ω : Set _) := by
      intro s F hF; classical
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert a s ha ih =>
        have hfn : (fun y ↦ ∑ j ∈ insert a s, F j y) = fun y ↦ F a y + ∑ j ∈ s, F j y :=
          funext fun y ↦ Finset.sum_insert ha
        rw [hfn]
        exact (hF a (Finset.mem_insert_self a s)).add
          (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))
    exact (hsum_cont Finset.univ _ fun j _ ↦
      (continuousOn_poissonIntegral_nonneg hm hc hμ j (α (Fin.last d)) _).mono fun y hy ↦
        (mem_halfSpaceOpen_iff.1 hy).le).congr heq_on
  have hmeas_lhs : AEStronglyMeasurable (coordMultiDeriv α (poissonCorrector hm hc μ v)) ν :=
    hcont_α.aestronglyMeasurable Ω.isOpen.measurableSet
  have hprod_eq :
      (volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume.restrict (Ioi (0 : ℝ))) =
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume).restrict
          (Set.univ ×ˢ Ioi (0 : ℝ)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hslice_t : ∀ t : ℝ, 0 < t →
      (∫⁻ y' : EuclideanSpace ℝ (Fin d),
          ‖(μ : ℂ) ^ (2 * m - MultiIndex.degree α) *
            coordMultiDeriv α (poissonCorrector hm hc μ v) (appendCoord y' t)‖ₑ ^ p.toReal) ^
          (1 / p.toReal) ≤
        ENNReal.ofReal ((m : ℝ) * (C_max + 1)) *
          ∫⁻ s in Ioi (0 : ℝ), S_fun s / ENNReal.ofReal (t + s) := fun t ht ↦ by
    have hG_meas_all : ∀ j : Fin m, AEMeasurable
        (Function.uncurry fun (y' : EuclideanSpace ℝ (Fin d)) (s : ℝ) ↦
          ‖SchwartzMap.fourierMultiplierCLM ℂ (poissonTraceMultiplier hm c hc μ α j t s)
            (traceSourceSchwartz d m μ j v s) y'‖ₑ)
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      intro j
      rw [hprod_eq]
      exact (continuous_eNorm.comp_continuousOn
        (continuousOn_poissonTraceMultiplier_traceSource hm hc hμ ht hα j v)).aemeasurable
        (MeasurableSet.univ.prod measurableSet_Ioi)
    have hpt_sum : ∀ y' : EuclideanSpace ℝ (Fin d),
        ‖(μ : ℂ) ^ (2 * m - MultiIndex.degree α) *
          coordMultiDeriv α (poissonCorrector hm hc μ v) (appendCoord y' t)‖ₑ ≤
        ∑ j : Fin m, ∫⁻ s in Ioi (0 : ℝ),
          ‖SchwartzMap.fourierMultiplierCLM ℂ (poissonTraceMultiplier hm c hc μ α j t s)
            (traceSourceSchwartz d m μ j v s) y'‖ₑ := fun y' ↦ by
      rw [coordMultiDeriv_poissonCorrector_eq_integral_trace hm hc hμ hα v y' ht]
      exact (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
        eNorm_integral_le_lintegral_eNorm _)
    have hterm_j : ∀ j : Fin m,
        (∫⁻ y' : EuclideanSpace ℝ (Fin d),
            (∫⁻ s in Ioi (0 : ℝ),
              ‖SchwartzMap.fourierMultiplierCLM ℂ (poissonTraceMultiplier hm c hc μ α j t s)
                (traceSourceSchwartz d m μ j v s) y'‖ₑ) ^ p.toReal) ^ (1 / p.toReal) ≤
          ENNReal.ofReal (C_max + 1) * ∫⁻ s in Ioi (0 : ℝ), S_fun s / ENNReal.ofReal (t + s) :=
      fun j ↦ by
      let G : EuclideanSpace ℝ (Fin d) → ℝ → ℝ≥0∞ := fun y' s ↦
        ‖SchwartzMap.fourierMultiplierCLM ℂ (poissonTraceMultiplier hm c hc μ α j t s)
          (traceSourceSchwartz d m μ j v s) y'‖ₑ
      refine (TauCeti.lintegral_Lp_lintegral_le (μ := volume)
        (ν := volume.restrict (Ioi (0 : ℝ))) (hG_meas_all j) hp_gt.le).trans ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun s hs ↦ ?_)
      have hs0 : 0 < s := hs
      have hCP_pos : 0 < C_P α j := hC_P_pos α hα j
      have hlp_s : (∫⁻ y' : EuclideanSpace ℝ (Fin d), G y' s ^ p.toReal) ^ (1 / p.toReal) =
          eLpNorm (SchwartzMap.fourierMultiplierCLM ℂ
            (poissonTraceMultiplier hm c hc μ α j t s) (traceSourceSchwartz d m μ j v s))
            p volume := by
        rw [eLpNorm_eq_eLpNorm' hp0 hp_top
          (SchwartzMap.fourierMultiplierCLM ℂ _ _).continuous.aestronglyMeasurable,
          eLpNorm'_eq_lintegral_eNorm]
      rw [hlp_s]
      have h1 := hC_P α hα j hμ ht hs0 (traceSourceSchwartz d m μ j v s)
      have h2 := hC_src j hμ v s
      have hle_C : C_P α j * C_src j ≤ C_max + 1 := by
        have h1' : C_P α j * C_src j ≤ ∑ j' : Fin m, C_P α j' * C_src j' :=
          Finset.single_le_sum (fun j' _ ↦ mul_nonneg (hC_P_pos α hα j').le (hC_src_pos j').le)
            (Finset.mem_univ j)
        have h2' : ∑ j' : Fin m, C_P α j' * C_src j' ≤ C_max :=
          Finset.single_le_sum (fun α' hα' ↦ Finset.sum_nonneg fun j' _ ↦
            mul_nonneg (hC_P_pos α' (mem_multiIndicesLe.1 hα') j').le (hC_src_pos j').le)
            (mem_multiIndicesLe.2 hα)
        linarith
      calc _ ≤ ENNReal.ofReal (C_P α j / (t + s)) * (ENNReal.ofReal (C_src j) * S_fun s) :=
            h1.trans (mul_le_mul_right h2 _)
        _ = ENNReal.ofReal (C_P α j * C_src j) * (S_fun s / ENNReal.ofReal (t + s)) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), div_mul_eq_mul_div,
              ENNReal.ofReal_div_of_pos (by linarith), div_eq_mul_inv, div_eq_mul_inv,
              mul_right_comm, mul_assoc]
        _ ≤ ENNReal.ofReal (C_max + 1) * (S_fun s / ENNReal.ofReal (t + s)) := by gcongr
    have hsum_Lp : ∀ F : Fin m → EuclideanSpace ℝ (Fin d) → ℝ≥0∞,
        (∀ j, AEMeasurable (F j) volume) →
        (∫⁻ y', (∑ j : Fin m, F j y') ^ p.toReal) ^ (1 / p.toReal) ≤
          ∑ j : Fin m, (∫⁻ y', F j y' ^ p.toReal) ^ (1 / p.toReal) := by
      intro F hFm
      have hinv_pos : 0 < 1 / p.toReal := one_div_pos.2 hp_pos
      have hind_s : ∀ s : Finset (Fin m),
          (∫⁻ y', (∑ j ∈ s, F j y') ^ p.toReal) ^ (1 / p.toReal) ≤
            ∑ j ∈ s, (∫⁻ y', F j y' ^ p.toReal) ^ (1 / p.toReal) := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty, ENNReal.zero_rpow_of_pos hp_pos, lintegral_zero,
            ENNReal.zero_rpow_of_pos hinv_pos, le_refl]
        | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          refine (ENNReal.lintegral_Lp_add_le (hFm a)
            (Finset.aemeasurable_fun_sum s fun j _ ↦ hFm j) hp_gt.le).trans (add_le_add le_rfl ih)
      exact hind_s Finset.univ
    have hFm : ∀ j : Fin m, AEMeasurable (fun y' : EuclideanSpace ℝ (Fin d) ↦
        ∫⁻ s in Ioi (0 : ℝ),
          ‖SchwartzMap.fourierMultiplierCLM ℂ (poissonTraceMultiplier hm c hc μ α j t s)
            (traceSourceSchwartz d m μ j v s) y'‖ₑ) volume := fun j ↦
      (hG_meas_all j).lintegral_prod_right'
    calc (∫⁻ y', ‖(μ : ℂ) ^ (2 * m - MultiIndex.degree α) *
            coordMultiDeriv α (poissonCorrector hm hc μ v) (appendCoord y' t)‖ₑ ^ p.toReal) ^
          (1 / p.toReal)
        ≤ (∫⁻ y', (∑ j : Fin m, ∫⁻ s in Ioi (0 : ℝ),
            ‖SchwartzMap.fourierMultiplierCLM ℂ (poissonTraceMultiplier hm c hc μ α j t s)
              (traceSourceSchwartz d m μ j v s) y'‖ₑ) ^ p.toReal) ^ (1 / p.toReal) := by
          gcongr with y'; exact hpt_sum y'
      _ ≤ ∑ j : Fin m, (∫⁻ y', (∫⁻ s in Ioi (0 : ℝ),
            ‖SchwartzMap.fourierMultiplierCLM ℂ (poissonTraceMultiplier hm c hc μ α j t s)
              (traceSourceSchwartz d m μ j v s) y'‖ₑ) ^ p.toReal) ^ (1 / p.toReal) :=
          hsum_Lp _ hFm
      _ ≤ ∑ _j : Fin m, ENNReal.ofReal (C_max + 1) *
            ∫⁻ s in Ioi (0 : ℝ), S_fun s / ENNReal.ofReal (t + s) :=
          Finset.sum_le_sum fun j _ ↦ hterm_j j
      _ = ENNReal.ofReal ((m : ℝ) * (C_max + 1)) *
            ∫⁻ s in Ioi (0 : ℝ), S_fun s / ENNReal.ofReal (t + s) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast]
  have hlhs_eq : ENNReal.ofReal (μ ^ (2 * m - MultiIndex.degree α)) *
        eLpNorm (coordMultiDeriv α (poissonCorrector hm hc μ v)) p ν =
      (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y' : EuclideanSpace ℝ (Fin d),
        ‖(μ : ℂ) ^ (2 * m - MultiIndex.degree α) *
          coordMultiDeriv α (poissonCorrector hm hc μ v) (appendCoord y' t)‖ₑ ^ p.toReal) ^
        (1 / p.toReal) := by
    rw [eLpNorm_eq_eLpNorm' hp0 hp_top hmeas_lhs, eLpNorm'_eq_lintegral_eNorm,
      lintegral_halfSpaceOpen_eq _ (hmeas_lhs.eNorm.pow_const p.toReal)]
    have hswap := lintegral_lintegral_swap (μ := volume) (ν := volume.restrict (Ioi (0 : ℝ)))
      (f := fun y' t ↦
        ‖coordMultiDeriv α (poissonCorrector hm hc μ v) (appendCoord y' t)‖ₑ ^ p.toReal)
      (by
        have hcont_g : ContinuousOn (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
            ‖coordMultiDeriv α (poissonCorrector hm hc μ v) (appendCoord q.1 q.2)‖ₑ)
            (Set.univ ×ˢ Ioi (0 : ℝ)) := by
          have hfn : (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
              ‖coordMultiDeriv α (poissonCorrector hm hc μ v) (appendCoord q.1 q.2)‖ₑ) =
              fun q ↦ ‖coordMultiDeriv α (poissonCorrector hm hc μ v) (appendCoordCLE d q)‖ₑ :=
            funext fun q ↦ by rw [appendCoordCLE_apply]
          rw [hfn]
          exact continuous_eNorm.comp_continuousOn
            (hcont_α.comp (appendCoordCLE d).continuous.continuousOn
              (fun q (hq : q ∈ Set.univ ×ˢ Ioi (0 : ℝ)) ↦ by
                simpa [Ω, mem_halfSpaceOpen_iff, appendCoordCLE_apply, appendCoord_last]
                  using hq.2))
        rw [hprod_eq]
        exact (hcont_g.aemeasurable (MeasurableSet.univ.prod measurableSet_Ioi)).pow_const p.toReal)
    rw [hswap]
    have hconst_in : ENNReal.ofReal (μ ^ (2 * m - MultiIndex.degree α)) =
        (ENNReal.ofReal (μ ^ (2 * m - MultiIndex.degree α)) ^ p.toReal) ^ (1 / p.toReal) := by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
    rw [hconst_in, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top)]
    congr 1; refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top)]
    refine lintegral_congr fun y' ↦ ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, eNorm_mul]
    congr 1; congr 1
    rw [← ofReal_norm, norm_pow, Complex.norm_real, Real.norm_of_nonneg hμ.le]
  rw [hlhs_eq]
  have hstep_t : (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y' : EuclideanSpace ℝ (Fin d),
        ‖(μ : ℂ) ^ (2 * m - MultiIndex.degree α) *
          coordMultiDeriv α (poissonCorrector hm hc μ v) (appendCoord y' t)‖ₑ ^ p.toReal) ^
        (1 / p.toReal) ≤
      ENNReal.ofReal ((m : ℝ) * (C_max + 1)) *
        (∫⁻ t in Ioi (0 : ℝ), (∫⁻ s in Ioi (0 : ℝ), S_fun s / ENNReal.ofReal (t + s)) ^ p.toReal) ^
          (1 / p.toReal) := by
    have hpt_t : ∀ t : ℝ, 0 < t →
        ∫⁻ y' : EuclideanSpace ℝ (Fin d),
          ‖(μ : ℂ) ^ (2 * m - MultiIndex.degree α) *
            coordMultiDeriv α (poissonCorrector hm hc μ v) (appendCoord y' t)‖ₑ ^ p.toReal ≤
        ENNReal.ofReal ((m : ℝ) * (C_max + 1)) ^ p.toReal *
          (∫⁻ s in Ioi (0 : ℝ), S_fun s / ENNReal.ofReal (t + s)) ^ p.toReal := fun t ht ↦ by
      have hrp := ENNReal.rpow_le_rpow (hslice_t t ht) hp_pos.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le] at hrp
      exact hrp
    calc _ ≤ (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((m : ℝ) * (C_max + 1)) ^ p.toReal *
              (∫⁻ s in Ioi (0 : ℝ), S_fun s / ENNReal.ofReal (t +
                s)) ^ p.toReal) ^ (1 / p.toReal) :=
            ENNReal.rpow_le_rpow (setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ hpt_t))
              (by positivity)
      _ = ENNReal.ofReal ((m : ℝ) * (C_max + 1)) *
            (∫⁻ t in Ioi (0 : ℝ),
              (∫⁻ s in Ioi (0 : ℝ), S_fun s / ENNReal.ofReal (t + s)) ^ p.toReal) ^
              (1 / p.toReal) := by
            rw [lintegral_const_mul' _ _
                (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top),
              ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
  refine hstep_t.trans ?_
  calc _ ≤ ENNReal.ofReal ((m : ℝ) * (C_max + 1)) *
            (ENNReal.ofReal (hardyHilbertConst p) *
              (∫⁻ s in Ioi (0 : ℝ), S_fun s ^ p.toReal) ^ (1 / p.toReal)) :=
        mul_le_mul_right (eLpNorm_hardyHilbert_lintegral_le hp1 hp_top hS_meas) _
    _ = ENNReal.ofReal C_tot * (∫⁻ s in Ioi (0 : ℝ), S_fun s ^ p.toReal) ^ (1 / p.toReal) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; dsimp only [C_tot]; ring
    _ ≤ ENNReal.ofReal C_tot * ∑ γ ∈ multiIndicesLe (d + 1) (2 * m),
          ENNReal.ofReal (μ ^ (2 * m -
            MultiIndex.degree γ)) * eLpNorm (coordMultiDeriv γ v) p ν := by
        refine mul_le_mul_right ?_ _
        have hinv_pos : 0 < 1 / p.toReal := one_div_pos.2 hp_pos
        have hsum_Lp_s : ∀ t : Finset (MultiIndex (d + 1)),
            (∫⁻ s in Ioi (0 : ℝ), (∑ γ ∈ t, ENNReal.ofReal (μ ^ (2 * m - MultiIndex.degree γ)) *
              eLpNorm (sliceSchwartz d s (coordMultiDerivSchwartz γ v)) p volume) ^ p.toReal) ^
              (1 / p.toReal) ≤
            ∑ γ ∈ t, ENNReal.ofReal (μ ^ (2 * m - MultiIndex.degree γ)) *
              eLpNorm (coordMultiDeriv γ v) p ν := by
          intro t; classical
          induction t using Finset.induction_on with
          | empty =>
            simp only [Finset.sum_empty, ENNReal.zero_rpow_of_pos hp_pos, lintegral_zero,
              ENNReal.zero_rpow_of_pos hinv_pos, le_refl]
          | @insert γ t hγ ih =>
            have hm_γ := (aemeasurable_eLpNorm_sliceSchwartz hp0 hp_top
              (coordMultiDerivSchwartz γ v)).const_mul
              (ENNReal.ofReal (μ ^ (2 * m - MultiIndex.degree γ)))
            have hm_t := Finset.aemeasurable_fun_sum t fun γ' _ ↦
              (aemeasurable_eLpNorm_sliceSchwartz hp0 hp_top
                (coordMultiDerivSchwartz γ' v)).const_mul
                (ENNReal.ofReal (μ ^ (2 * m - MultiIndex.degree γ')))
            simp_rw [Finset.sum_insert hγ]
            refine (ENNReal.lintegral_Lp_add_le hm_γ hm_t hp_gt.le).trans (add_le_add ?_ ih)
            have hγ_eq : (∫⁻ s in Ioi (0 : ℝ),
                (ENNReal.ofReal (μ ^ (2 * m - MultiIndex.degree γ)) *
                  eLpNorm (sliceSchwartz d s (coordMultiDerivSchwartz γ v)) p volume) ^ p.toReal) ^
                (1 / p.toReal) =
              ENNReal.ofReal (μ ^ (2 * m - MultiIndex.degree γ)) *
                eLpNorm (coordMultiDeriv γ v) p ν := by
              have h1 : ∀ s : ℝ, (ENNReal.ofReal (μ ^ (2 * m - MultiIndex.degree γ)) *
                    eLpNorm (sliceSchwartz d s (coordMultiDerivSchwartz γ v)) p volume) ^ p.toReal =
                  ENNReal.ofReal (μ ^ (2 * m - MultiIndex.degree γ)) ^ p.toReal *
                    ∫⁻ y' : EuclideanSpace ℝ (Fin d),
                      ‖coordMultiDeriv γ (v : _ → ℂ) (appendCoord y' s)‖ₑ ^ p.toReal := fun s ↦ by
                rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
                  eLpNorm_eq_eLpNorm' hp0 hp_top
                    (sliceSchwartz d s _).continuous.aestronglyMeasurable,
                  eLpNorm'_eq_lintegral_eNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne',
                  ENNReal.rpow_one]
                congr 1; exact lintegral_congr fun y' ↦ by
                  rw [sliceSchwartz_apply, coordMultiDerivSchwartz_apply]
              simp_rw [h1]
              rw [lintegral_const_mul' _ _
                  (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top),
                ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
                mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
              congr 1
              have hmeas_γ : AEStronglyMeasurable (coordMultiDeriv γ (v : _ → ℂ)) ν := by
                have : coordMultiDeriv γ (v : _ → ℂ) = (coordMultiDerivSchwartz γ v : _ → ℂ) :=
                  funext fun x ↦ (coordMultiDerivSchwartz_apply γ v x).symm
                rw [this]; exact (coordMultiDerivSchwartz γ v).continuous.aestronglyMeasurable
              rw [eLpNorm_eq_eLpNorm' hp0 hp_top hmeas_γ, eLpNorm'_eq_lintegral_eNorm,
                lintegral_halfSpaceOpen_eq _ (hmeas_γ.eNorm.pow_const p.toReal)]
              congr 1
              exact lintegral_lintegral_swap (μ := volume.restrict (Ioi (0 : ℝ))) (ν := volume)
                (f := fun s y' ↦ ‖coordMultiDeriv γ (v : _ → ℂ) (appendCoord y' s)‖ₑ ^ p.toReal)
                (by
                  have hmeas_g : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
                      ‖coordMultiDerivSchwartz γ v (appendCoordCLE d (q.2, q.1))‖ₑ ^ p.toReal) :=
                    (continuous_eNorm.comp ((coordMultiDerivSchwartz γ v).continuous.comp
                      ((appendCoordCLE d).continuous.comp continuous_swap))).measurable.pow_const
                      p.toReal
                  have heq : (Function.uncurry fun (s : ℝ) (y' : EuclideanSpace ℝ (Fin d)) ↦
                        ‖coordMultiDeriv γ (v : _ → ℂ) (appendCoord y' s)‖ₑ ^ p.toReal) =
                      fun q ↦ ‖coordMultiDerivSchwartz γ v (appendCoordCLE d (q.2, q.1))‖ₑ ^
                        p.toReal :=
                    funext fun ⟨_, _⟩ ↦ by
                      simp only [Function.uncurry_apply_pair, appendCoordCLE_apply,
                        coordMultiDerivSchwartz_apply]
                  rw [heq]; exact hmeas_g.aemeasurable)
            exact hγ_eq.le
        exact hsum_Lp_s (multiIndicesLe (d + 1) (2 * m))

end HigherOrderElliptic

end
