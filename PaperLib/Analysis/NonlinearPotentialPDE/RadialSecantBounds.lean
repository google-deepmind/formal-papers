/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.RadialExcessEstimate

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Regularity.HigherIntegrability
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.W1p.Extension

/-!
# Secant Ellipticity, Meyers Higher Integrability, and Flux Linearization

This module develops the secant-matrix estimates and second-order flux linearization needed for the
Case B excess decay iteration for regularized radial elliptic equations `-div (w.flux (∇ hcl)) = 0`:

1. **Secant diffusion matrix** (`RadialEllipticWeight.avgFluxMatrix`): averaging `w.diffMatrix`
   along the segment `[ξ₀, ξ]` represents the flux difference `w.flux ξ - w.flux ξ₀` as a linear
   elliptic operator on `ξ - ξ₀`, with scale-invariant ellipticity constants proportional to
   `w.μ (M²)` whenever `c₀ M ≤ ‖ξ₀‖ ≤ M` and `‖ξ‖ ≤ M`.
2. **Meyers higher integrability** (`exists_meyers_grad_sub_const`): applying Meyers' theorem to
   `u₀(x) = hcl(x) - ⟪ξ₀, x⟫` yields a scale-invariant reverse Hölder estimate for `‖∇ hcl - ξ₀‖`
   on `B_{r/2}` in terms of its `L²` excess on `B_r`.
3. **Second-order flux linearization** (`RadialEllipticWeight.norm_flux_sub_linear_le`): under
   `s² |μ''(s)| ≤ C₂ μ(s)`, the linearization remainder satisfies
   `‖w.flux ξ - w.flux ξ₀ - w.fluxDeriv ξ₀ (ξ - ξ₀)‖ ≤ C (μ(M²) / M) ‖ξ - ξ₀‖²`.

## References

* P. Tolksdorf, *J. Differential Equations* 51 (1984), 126--150.
* E. DiBenedetto, *Nonlinear Anal.* 7 (1983), 827--850.
* J. Manfredi, *Proc. Amer. Math. Soc.* 103 (1988), 473--479.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal

namespace TauCeti.PDE

/-! ### 1. Secant-Averaged Flux Matrix and Universal Ellipticity -/

section AvgFluxMatrix

variable {n : ℕ}

/-- Secant-averaged diffusion matrix along the line segment from `ξ₀` to `ξ`. -/
@[expose] def RadialEllipticWeight.avgFluxMatrix (w : RadialEllipticWeight)
    (ξ₀ ξ : EuclideanSpace ℝ (Fin (n + 1))) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ ∫ t in (0 : ℝ)..1, w.diffMatrix (ξ₀ + t • (ξ - ξ₀)) i j

private lemma continuous_diffMatrix_entry (w : RadialEllipticWeight) (i j : Fin (n + 1)) :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦ w.diffMatrix ξ i j) :=
  ((continuous_apply j).comp ((continuous_apply i).comp w.continuous_diffMatrix))

private lemma continuous_segment_diffMatrix_entry (w : RadialEllipticWeight)
    (ξ₀ ξ : EuclideanSpace ℝ (Fin (n + 1))) (i j : Fin (n + 1)) :
    Continuous (fun t : ℝ ↦ w.diffMatrix (ξ₀ + t • (ξ - ξ₀)) i j) :=
  (continuous_diffMatrix_entry w i j).comp
    (continuous_const.add (continuous_id.smul continuous_const))

/-- The bilinear form of `w.avgFluxMatrix ξ₀ ξ` is the segment average of `w.fluxDeriv`. -/
theorem RadialEllipticWeight.matrixBilinearForm_avgFluxMatrix (w : RadialEllipticWeight)
    (ξ₀ ξ η ζ : EuclideanSpace ℝ (Fin (n + 1))) :
    matrixBilinearForm (w.avgFluxMatrix ξ₀ ξ) η ζ =
      ∫ t in (0 : ℝ)..1, ⟪η, w.fluxDeriv (ξ₀ + t • (ξ - ξ₀)) ζ⟫_ℝ := by
  have hint : ∀ i j : Fin (n + 1),
      IntervalIntegrable (fun t : ℝ ↦ η.ofLp i * (w.diffMatrix (ξ₀ + t • (ξ - ξ₀)) i j * ζ.ofLp j))
        volume 0 1 := fun i j ↦
    ((continuous_const.mul ((continuous_segment_diffMatrix_entry w ξ₀ ξ i j).mul
      continuous_const)).intervalIntegrable 0 1)
  have hint_sum : ∀ i : Fin (n + 1),
      IntervalIntegrable (fun t : ℝ ↦
        ∑ j : Fin (n + 1), η.ofLp i * (w.diffMatrix (ξ₀ + t • (ξ - ξ₀)) i j * ζ.ofLp j))
        volume 0 1 := fun i ↦
    (continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul ((continuous_segment_diffMatrix_entry w ξ₀ ξ i j).mul
        continuous_const)).intervalIntegrable 0 1
  rw [matrixBilinearForm_apply, dotProduct]
  simp_rw [Matrix.mulVec, dotProduct, RadialEllipticWeight.avgFluxMatrix, Matrix.of_apply,
    Finset.mul_sum]
  have hterm : ∀ i j : Fin (n + 1),
      η.ofLp i * ((∫ t in (0 : ℝ)..1, w.diffMatrix (ξ₀ + t • (ξ - ξ₀)) i j) * ζ.ofLp j) =
        ∫ t in (0 : ℝ)..1, η.ofLp i * (w.diffMatrix (ξ₀ + t • (ξ - ξ₀)) i j * ζ.ofLp j) := by
    intro i j
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
  simp_rw [hterm]
  have hinner : ∀ i : Fin (n + 1),
      ∑ j : Fin (n + 1),
          ∫ t in (0 : ℝ)..1, η.ofLp i * (w.diffMatrix (ξ₀ + t • (ξ - ξ₀)) i j * ζ.ofLp j) =
        ∫ t in (0 : ℝ)..1,
          ∑ j : Fin (n + 1), η.ofLp i * (w.diffMatrix (ξ₀ + t • (ξ - ξ₀)) i j * ζ.ofLp j) :=
    fun i ↦ (intervalIntegral.integral_finsetSum fun j _ ↦ hint i j).symm
  simp_rw [hinner]
  rw [← intervalIntegral.integral_finsetSum fun i _ ↦ hint_sum i]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [← w.matrixBilinearForm_diffMatrix, matrixBilinearForm_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]

/-- Secant identity: `avgFluxMatrix ξ₀ ξ` maps `ξ - ξ₀` to `w.flux ξ - w.flux ξ₀`. -/
theorem RadialEllipticWeight.matrixBilinearForm_avgFluxMatrix_sub (w : RadialEllipticWeight)
    (ξ₀ ξ η : EuclideanSpace ℝ (Fin (n + 1))) :
    matrixBilinearForm (w.avgFluxMatrix ξ₀ ξ) η (ξ - ξ₀) = ⟪η, w.flux ξ - w.flux ξ₀⟫_ℝ := by
  rw [w.matrixBilinearForm_avgFluxMatrix]
  let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun t ↦ ξ₀ + t • (ξ - ξ₀)
  have hγ : ∀ t : ℝ, HasDerivAt γ (ξ - ξ₀) t := fun t ↦ by
    simpa only [γ, one_smul] using ((hasDerivAt_id' t).smul_const (ξ - ξ₀)).const_add ξ₀
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun s ↦ ⟪η, w.flux (γ s)⟫_ℝ) ⟪η, w.fluxDeriv (γ t) (ξ - ξ₀)⟫_ℝ t := fun t ↦ by
    have hf : HasDerivAt (fun s ↦ w.flux (γ s)) (w.fluxDeriv (γ t) (ξ - ξ₀)) t :=
      (w.hasFDerivAt_flux (γ t)).comp_hasDerivAt t (hγ t)
    simpa only [Function.comp_def, innerSL_apply_apply] using
      (innerSL ℝ η).hasFDerivAt.comp_hasDerivAt t hf
  have hcont : Continuous (fun t : ℝ ↦ ⟪η, w.fluxDeriv (γ t) (ξ - ξ₀)⟫_ℝ) := by
    have hγc : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hmat : Continuous (fun t : ℝ ↦ matrixBilinearForm (w.diffMatrix (γ t)) η (ξ - ξ₀)) := by
      have hcd := w.contDiff_matrixBilinearForm_diffMatrix.continuous.comp hγc
      exact (hcd.clm_apply continuous_const).clm_apply continuous_const
    simpa only [w.matrixBilinearForm_diffMatrix] using hmat
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
    (hcont.intervalIntegrable 0 1)
  have h1 : γ 1 = ξ := by simp [γ]
  have h0 : γ 0 = ξ₀ := by simp [γ]
  rw [hftc, h1, h0, inner_sub_right]

/-- `ξ ↦ w.avgFluxMatrix ξ₀ ξ` is continuous on `ℝ^{n+1}`. -/
theorem RadialEllipticWeight.continuous_avgFluxMatrix (w : RadialEllipticWeight)
    (ξ₀ : EuclideanSpace ℝ (Fin (n + 1))) :
    Continuous (fun ξ ↦ w.avgFluxMatrix ξ₀ ξ) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hjoint : Continuous (Function.uncurry fun (ξ : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) ↦
      w.diffMatrix (ξ₀ + t • (ξ - ξ₀)) i j) :=
    (continuous_diffMatrix_entry w i j).comp
      (continuous_const.add (continuous_snd.smul (continuous_fst.sub continuous_const)))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 1

private lemma μ_le_ratio_rpow {θLo : ℝ} (_hθLo0 : 0 ≤ θLo) (w : RadialEllipticWeight)
    (hwLo : w.θLo ≤ θLo) {s M : ℝ} (hs : 0 < s) (hsM : s ≤ M) :
    w.μ (s ^ 2) ≤ (M / s) ^ θLo * w.μ (M ^ 2) := by
  have hM : 0 < M := hs.trans_le hsM
  have hsq : s ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hs.le hsM 2
  have hrat := (w.μ_ratio_bounds (sq_pos_of_pos hs) hsq).1
  have hpow_eq : (s ^ 2 / M ^ 2) ^ (w.θLo / 2) = ((M / s) ^ w.θLo)⁻¹ := by
    rw [← div_pow, ← Real.rpow_natCast (s / M) 2, ← Real.rpow_mul (div_nonneg hs.le hM.le),
      Nat.cast_ofNat, show (2 : ℝ) * (w.θLo / 2) = w.θLo by ring, ← inv_div M s,
      Real.inv_rpow (div_nonneg hM.le hs.le)]
  rw [hpow_eq] at hrat
  have hpos : 0 < (M / s) ^ w.θLo := Real.rpow_pos_of_pos (div_pos hM hs) _
  have h1 : w.μ (s ^ 2) ≤ (M / s) ^ w.θLo * w.μ (M ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hrat hpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
  have hge1 : 1 ≤ M / s := (one_le_div hs).mpr hsM
  have hexp : (M / s) ^ w.θLo ≤ (M / s) ^ θLo := Real.rpow_le_rpow_of_exponent_le hge1 hwLo
  exact h1.trans (mul_le_mul_of_nonneg_right hexp (w.μ_nonneg (sq_nonneg M)))

private lemma μ_ge_ratio_rpow {θHi : ℝ} (w : RadialEllipticWeight) (hwHi : w.θHi ≤ θHi)
    {s M : ℝ} (hs : 0 < s) (hsM : s ≤ M) :
    (s / M) ^ θHi * w.μ (M ^ 2) ≤ w.μ (s ^ 2) := by
  have hM : 0 < M := hs.trans_le hsM
  have hsq : s ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hs.le hsM 2
  have hrat := (w.μ_ratio_bounds (sq_pos_of_pos hs) hsq).2
  have hpow_eq : (M ^ 2 / s ^ 2) ^ (w.θHi / 2) = (M / s) ^ w.θHi := by
    rw [← div_pow, ← Real.rpow_natCast (M / s) 2, ← Real.rpow_mul (div_nonneg hM.le hs.le),
      Nat.cast_ofNat, show (2 : ℝ) * (w.θHi / 2) = w.θHi by ring]
  rw [hpow_eq] at hrat
  have hge1 : 1 ≤ M / s := (one_le_div hs).mpr hsM
  have hexp : (M / s) ^ w.θHi ≤ (M / s) ^ θHi := Real.rpow_le_rpow_of_exponent_le hge1 hwHi
  have h1 : w.μ (M ^ 2) ≤ (M / s) ^ θHi * w.μ (s ^ 2) :=
    hrat.trans (mul_le_mul_of_nonneg_right hexp (w.μ_nonneg (sq_nonneg s)))
  have hpos : 0 < (s / M) ^ θHi := Real.rpow_pos_of_pos (div_pos hs hM) _
  have hmul := mul_le_mul_of_nonneg_left h1 hpos.le
  have hinv : (s / M) ^ θHi * (M / s) ^ θHi = 1 := by
    rw [← Real.mul_rpow (div_nonneg hs.le hM.le) (div_nonneg hM.le hs.le)]
    have hprod : (s / M) * (M / s) = 1 := by field_simp [hs.ne', hM.ne']
    rw [hprod, Real.one_rpow]
  rwa [← mul_assoc, hinv, one_mul] at hmul

private lemma integral_rpow_neg_left {t₁ a θLo : ℝ} (hθLo : θLo < 1) (ha0 : 0 ≤ a)
    (hat₁ : a < t₁) (ht₁ : t₁ ≤ 1) :
    ∫ t in (0 : ℝ)..a, (t₁ - t) ^ (-θLo) ≤ 1 / (1 - θLo) := by
  have hlam : 0 < 1 - θLo := sub_pos.mpr hθLo
  have hpos : ∀ t ∈ uIcc (0 : ℝ) a, 0 < t₁ - t := fun t ht ↦ by
    rw [uIcc_of_le ha0] at ht; linarith only [ht.2, hat₁]
  have hd : ∀ t ∈ uIcc (0 : ℝ) a,
      HasDerivAt (fun s : ℝ ↦ -(1 / (1 - θLo)) * (t₁ - s) ^ (1 - θLo))
        ((t₁ - t) ^ (-θLo)) t := fun t ht ↦ by
    have htp : 0 < t₁ - t := hpos t ht
    have hsub : HasDerivAt (fun s : ℝ ↦ t₁ - s) (-1) t := (hasDerivAt_id' t).const_sub t₁
    have hrp := (hsub.rpow_const (p := 1 - θLo) (Or.inl htp.ne')).const_mul (-(1 / (1 - θLo)))
    convert hrp using 1
    rw [show 1 - θLo - 1 = -θLo by ring]
    field_simp [hlam.ne']
  have hcont : ContinuousOn (fun t : ℝ ↦ (t₁ - t) ^ (-θLo)) (uIcc 0 a) :=
    (continuous_const.sub continuous_id).continuousOn.rpow_const fun t ht ↦
      Or.inl (hpos t ht).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable)]
  simp only [sub_zero, neg_mul, sub_neg_eq_add]
  have hnonneg : 0 ≤ (1 / (1 - θLo)) * (t₁ - a) ^ (1 - θLo) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith only [hat₁]) _)
  have ht₁_le : t₁ ^ (1 - θLo) ≤ 1 :=
    Real.rpow_le_one (by linarith only [ha0, hat₁]) ht₁ hlam.le
  have h1 : (1 / (1 - θLo)) * t₁ ^ (1 - θLo) ≤ 1 / (1 - θLo) := by
    calc (1 / (1 - θLo)) * t₁ ^ (1 - θLo)
        ≤ (1 / (1 - θLo)) * 1 := mul_le_mul_of_nonneg_left ht₁_le (by positivity)
      _ = 1 / (1 - θLo) := mul_one _
  linarith only [hnonneg, h1]

private lemma integral_rpow_neg_right {t₁ b θLo : ℝ} (hθLo : θLo < 1) (ht₁0 : 0 ≤ t₁)
    (ht₁b : t₁ < b) (hb1 : b ≤ 1) :
    ∫ t in b..1, (t - t₁) ^ (-θLo) ≤ 1 / (1 - θLo) := by
  have hlam : 0 < 1 - θLo := sub_pos.mpr hθLo
  have hpos : ∀ t ∈ uIcc b 1, 0 < t - t₁ := fun t ht ↦ by
    rw [uIcc_of_le hb1] at ht; linarith only [ht.1, ht₁b]
  have hd : ∀ t ∈ uIcc b 1,
      HasDerivAt (fun s : ℝ ↦ (1 / (1 - θLo)) * (s - t₁) ^ (1 - θLo))
        ((t - t₁) ^ (-θLo)) t := fun t ht ↦ by
    have htp : 0 < t - t₁ := hpos t ht
    have hsub : HasDerivAt (fun s : ℝ ↦ s - t₁) 1 t := (hasDerivAt_id' t).sub_const t₁
    have hrp := (hsub.rpow_const (p := 1 - θLo) (Or.inl htp.ne')).const_mul (1 / (1 - θLo))
    convert hrp using 1
    rw [show 1 - θLo - 1 = -θLo by ring]
    field_simp [hlam.ne']
  have hcont : ContinuousOn (fun t : ℝ ↦ (t - t₁) ^ (-θLo)) (uIcc b 1) :=
    (continuous_id.sub continuous_const).continuousOn.rpow_const fun t ht ↦
      Or.inl (hpos t ht).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable)]
  have hnonneg : 0 ≤ (1 / (1 - θLo)) * (b - t₁) ^ (1 - θLo) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith only [ht₁b]) _)
  have h1_le : (1 - t₁) ^ (1 - θLo) ≤ 1 :=
    Real.rpow_le_one (by linarith only [ht₁b, hb1]) (by linarith only [ht₁0]) hlam.le
  have h1 : (1 / (1 - θLo)) * (1 - t₁) ^ (1 - θLo) ≤ 1 / (1 - θLo) := by
    calc (1 / (1 - θLo)) * (1 - t₁) ^ (1 - θLo)
        ≤ (1 / (1 - θLo)) * 1 := mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ = 1 / (1 - θLo) := mul_one _
  linarith only [hnonneg, h1]

private lemma integral_μ_segment_le {θLo c₀ : ℝ} (hθLo0 : 0 ≤ θLo) (hθLo : θLo < 1)
    (hc₀ : 0 < c₀) (_hc₀_le : c₀ ≤ 1) (w : RadialEllipticWeight) (hwLo : w.θLo ≤ θLo)
    {M : ℝ} (hM : 0 < M) {ξ₀ ξ : EuclideanSpace ℝ (Fin (n + 1))}
    (hξ₀_ge : c₀ * M ≤ ‖ξ₀‖) (hξ₀_le : ‖ξ₀‖ ≤ M) (hξ_le : ‖ξ‖ ≤ M) :
    ∫ t in (0 : ℝ)..1, w.μ (‖ξ₀ + t • (ξ - ξ₀)‖ ^ 2) ≤
      (2 / c₀) ^ θLo * (2 / (1 - θLo)) * w.μ (M ^ 2) := by
  let d : EuclideanSpace ℝ (Fin (n + 1)) := ξ - ξ₀
  let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun t ↦ ξ₀ + t • d
  have hlam : 0 < 1 - θLo := sub_pos.mpr hθLo
  have hγ_cont : Continuous (fun t : ℝ ↦ w.μ (‖γ t‖ ^ 2)) :=
    w.contDiff_μ_norm_sq.continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hγ_le_M : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ M := fun t ht ↦ by
    have heq : γ t = (1 - t) • ξ₀ + t • ξ := by dsimp only [γ, d]; module
    rw [heq]
    calc ‖(1 - t) • ξ₀ + t • ξ‖
        ≤ ‖(1 - t) • ξ₀‖ + ‖t • ξ‖ := norm_add_le _ _
      _ = (1 - t) * ‖ξ₀‖ + t * ‖ξ‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith only [ht.2]),
            Real.norm_of_nonneg ht.1]
      _ ≤ (1 - t) * M + t * M := by
          gcongr
          · linarith only [ht.2]
          · exact ht.1
      _ = M := by ring
  by_cases hnear : ‖d‖ ≤ c₀ * M / 2
  · have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
        w.μ (‖γ t‖ ^ 2) ≤ (2 / c₀) ^ θLo * (2 / (1 - θLo)) * w.μ (M ^ 2) := fun t ht ↦ by
      have hge : c₀ * M / 2 ≤ ‖γ t‖ := by
        have htri := norm_sub_norm_le ξ₀ (-(t • d))
        rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_of_nonneg ht.1] at htri
        have htd : t * ‖d‖ ≤ c₀ * M / 2 := by
          calc t * ‖d‖ ≤ 1 * (c₀ * M / 2) := mul_le_mul ht.2 hnear (norm_nonneg d) zero_le_one
            _ = c₀ * M / 2 := one_mul _
        linarith only [htri, hξ₀_ge, htd]
      have hpos : 0 < ‖γ t‖ := lt_of_lt_of_le (by positivity) hge
      have hμ1 := μ_le_ratio_rpow hθLo0 w hwLo hpos (hγ_le_M t ht)
      have hdiv : M / ‖γ t‖ ≤ 2 / c₀ := by
        rw [div_le_div_iff₀ hpos hc₀]
        linarith only [hge]
      have hpow : (M / ‖γ t‖) ^ θLo ≤ (2 / c₀) ^ θLo :=
        Real.rpow_le_rpow (div_nonneg hM.le hpos.le) hdiv hθLo0
      have hge1 : 1 ≤ 2 / (1 - θLo) := (one_le_div hlam).mpr (by linarith only [hθLo0])
      calc w.μ (‖γ t‖ ^ 2)
          ≤ (M / ‖γ t‖) ^ θLo * w.μ (M ^ 2) := hμ1
        _ ≤ (2 / c₀) ^ θLo * w.μ (M ^ 2) :=
            mul_le_mul_of_nonneg_right hpow (w.μ_nonneg (sq_nonneg M))
        _ ≤ (2 / c₀) ^ θLo * (2 / (1 - θLo)) * w.μ (M ^ 2) := by
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact le_mul_of_one_le_left (w.μ_nonneg (sq_nonneg M)) hge1
    calc ∫ t in (0 : ℝ)..1, w.μ (‖γ t‖ ^ 2)
        ≤ ∫ _ in (0 : ℝ)..1, (2 / c₀) ^ θLo * (2 / (1 - θLo)) * w.μ (M ^ 2) :=
          intervalIntegral.integral_mono_on zero_le_one (hγ_cont.intervalIntegrable 0 1)
            intervalIntegrable_const hpt
      _ = (2 / c₀) ^ θLo * (2 / (1 - θLo)) * w.μ (M ^ 2) := by
          rw [intervalIntegral.integral_const]; simp
  · push Not at hnear
    have hd_pos : 0 < ‖d‖ := lt_trans (by positivity) hnear
    let t₀ : ℝ := -⟪ξ₀, d⟫_ℝ / ‖d‖ ^ 2
    let t₁ : ℝ := max 0 (min 1 t₀)
    have ht₁0 : 0 ≤ t₁ := le_max_left _ _
    have ht₁1 : t₁ ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hpyth : ∀ t : ℝ, |t - t₀| * (c₀ * M / 2) ≤ ‖γ t‖ := fun t ↦ by
      let v₀ : EuclideanSpace ℝ (Fin (n + 1)) := ξ₀ + t₀ • d
      have horth : ⟪v₀, d⟫_ℝ = 0 := by
        dsimp only [v₀, t₀]
        rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        field_simp [hd_pos.ne']
        ring
      have hdecomp : γ t = v₀ + (t - t₀) • d := by dsimp only [γ, v₀]; module
      have hsq : ‖γ t‖ ^ 2 = ‖v₀‖ ^ 2 + (t - t₀) ^ 2 * ‖d‖ ^ 2 := by
        rw [hdecomp, norm_add_sq_real, real_inner_smul_right, horth, mul_zero, mul_zero, add_zero,
          norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hge1 : (|t - t₀| * (c₀ * M / 2)) ^ 2 ≤ ‖γ t‖ ^ 2 := by
        rw [mul_pow, sq_abs, hsq]
        have h1 : (c₀ * M / 2) ^ 2 ≤ ‖d‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hnear.le 2
        have h2 : (t - t₀) ^ 2 * (c₀ * M / 2) ^ 2 ≤ (t - t₀) ^ 2 * ‖d‖ ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        linarith only [sq_nonneg ‖v₀‖, h2]
      exact le_of_sq_le_sq hge1 (norm_nonneg _)
    have hclamp : ∀ t ∈ Icc (0 : ℝ) 1, |t - t₁| ≤ |t - t₀| := fun t ht ↦ by
      by_cases hlt0 : t₀ < 0
      · have ht₁eq : t₁ = 0 := by
          dsimp only [t₁]
          rw [min_eq_right (by linarith only [hlt0]), max_eq_left hlt0.le]
        rw [ht₁eq, sub_zero, abs_of_nonneg ht.1, abs_of_nonneg (by linarith only [ht.1, hlt0])]
        linarith only [hlt0]
      · push Not at hlt0
        by_cases hgt1 : 1 < t₀
        · have ht₁eq : t₁ = 1 := by
            dsimp only [t₁]
            rw [min_eq_left hgt1.le, max_eq_right zero_le_one]
          rw [ht₁eq, abs_of_nonpos (by linarith only [ht.2]),
            abs_of_nonpos (by linarith only [ht.2, hgt1])]
          linarith only [hgt1]
        · push Not at hgt1
          have ht₁eq : t₁ = t₀ := by
            dsimp only [t₁]
            rw [min_eq_right hgt1, max_eq_right hlt0]
          rw [ht₁eq]
    have hpt_ne : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ t₁ →
        w.μ (‖γ t‖ ^ 2) ≤ (2 / c₀) ^ θLo * w.μ (M ^ 2) * |t - t₁| ^ (-θLo) := fun t ht hne ↦ by
      have habs_pos : 0 < |t - t₁| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hge : |t - t₁| * (c₀ * M / 2) ≤ ‖γ t‖ :=
        (mul_le_mul_of_nonneg_right (hclamp t ht) (by positivity)).trans (hpyth t)
      have hpos : 0 < ‖γ t‖ := lt_of_lt_of_le (by positivity) hge
      have hμ1 := μ_le_ratio_rpow hθLo0 w hwLo hpos (hγ_le_M t ht)
      have hdiv : M / ‖γ t‖ ≤ (2 / c₀) * |t - t₁|⁻¹ := by
        rw [div_le_iff₀ hpos]
        calc M = (2 / c₀) * |t - t₁|⁻¹ * (|t - t₁| * (c₀ * M / 2)) := by
              field_simp [hc₀.ne', habs_pos.ne']
          _ ≤ (2 / c₀) * |t - t₁|⁻¹ * ‖γ t‖ := mul_le_mul_of_nonneg_left hge (by positivity)
      have hpow : (M / ‖γ t‖) ^ θLo ≤ (2 / c₀) ^ θLo * |t - t₁| ^ (-θLo) := by
        calc (M / ‖γ t‖) ^ θLo
            ≤ ((2 / c₀) * |t - t₁|⁻¹) ^ θLo :=
              Real.rpow_le_rpow (div_nonneg hM.le hpos.le) hdiv hθLo0
          _ = (2 / c₀) ^ θLo * (|t - t₁|⁻¹) ^ θLo :=
              Real.mul_rpow (by positivity) (inv_nonneg.mpr habs_pos.le)
          _ = (2 / c₀) ^ θLo * |t - t₁| ^ (-θLo) := by
              rw [Real.inv_rpow habs_pos.le, Real.rpow_neg habs_pos.le]
      calc w.μ (‖γ t‖ ^ 2)
          ≤ (M / ‖γ t‖) ^ θLo * w.μ (M ^ 2) := hμ1
        _ ≤ ((2 / c₀) ^ θLo * |t - t₁| ^ (-θLo)) * w.μ (M ^ 2) :=
            mul_le_mul_of_nonneg_right hpow (w.μ_nonneg (sq_nonneg M))
        _ = (2 / c₀) ^ θLo * w.μ (M ^ 2) * |t - t₁| ^ (-θLo) := by ring
    refine le_of_forall_pos_le_add fun ε' hε' ↦ ?_
    let ε : ℝ := ε' / (2 * w.cHi)
    have hε : 0 < ε := div_pos hε' (mul_pos two_pos w.c_hi_pos)
    let a : ℝ := max 0 (t₁ - ε)
    let b : ℝ := min 1 (t₁ + ε)
    have ha0 : 0 ≤ a := le_max_left _ _
    have hat₁ : a ≤ t₁ := max_le ht₁0 (by linarith only [hε])
    have ht₁b : t₁ ≤ b := le_min ht₁1 (by linarith only [hε])
    have hb1 : b ≤ 1 := min_le_left _ _
    have hab : a ≤ b := hat₁.trans ht₁b
    have hba : b - a ≤ 2 * ε := by
      have h1 : b ≤ t₁ + ε := min_le_right _ _
      have h2 : t₁ - ε ≤ a := le_max_right _ _
      linarith only [h1, h2]
    have hsplit : ∫ t in (0 : ℝ)..1, w.μ (‖γ t‖ ^ 2) =
        (∫ t in (0 : ℝ)..a, w.μ (‖γ t‖ ^ 2)) +
          (∫ t in a..b, w.μ (‖γ t‖ ^ 2)) +
          ∫ t in b..1, w.μ (‖γ t‖ ^ 2) := by
      rw [intervalIntegral.integral_add_adjacent_intervals
          (hγ_cont.intervalIntegrable 0 a) (hγ_cont.intervalIntegrable a b),
        intervalIntegral.integral_add_adjacent_intervals
          (hγ_cont.intervalIntegrable 0 b) (hγ_cont.intervalIntegrable b 1)]
    have hmid : ∫ t in a..b, w.μ (‖γ t‖ ^ 2) ≤ ε' := by
      calc ∫ t in a..b, w.μ (‖γ t‖ ^ 2)
          ≤ ∫ _ in a..b, w.cHi :=
            intervalIntegral.integral_mono_on hab (hγ_cont.intervalIntegrable a b)
              intervalIntegrable_const fun t _ ↦ (w.hμ_bounds _ (sq_nonneg _)).2
        _ = (b - a) * w.cHi := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ (2 * ε) * w.cHi := mul_le_mul_of_nonneg_right hba w.c_hi_pos.le
        _ = ε' := by dsimp only [ε]; field_simp [w.c_hi_pos.ne']
    have hleft : ∫ t in (0 : ℝ)..a, w.μ (‖γ t‖ ^ 2) ≤
        (2 / c₀) ^ θLo * (1 / (1 - θLo)) * w.μ (M ^ 2) := by
      by_cases ha_eq : a = 0
      · rw [ha_eq, intervalIntegral.integral_same]
        exact mul_nonneg (by positivity) (w.μ_nonneg (sq_nonneg M))
      · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_eq)
        have ha_lt : a < t₁ := by
          have : a = t₁ - ε := max_eq_right (by
            by_contra hlt; push Not at hlt
            have : a = 0 := max_eq_left hlt.le
            exact ha_eq this)
          linarith only [this, hε]
        have hcontL : ContinuousOn (fun t : ℝ ↦
            (2 / c₀) ^ θLo * w.μ (M ^ 2) * (t₁ - t) ^ (-θLo)) (uIcc 0 a) :=
          continuousOn_const.mul
            ((continuous_const.sub continuous_id).continuousOn.rpow_const fun t ht ↦ by
              rw [uIcc_of_le ha0] at ht
              exact Or.inl (by dsimp only [Pi.sub_apply, id_eq]; linarith only [ht.2, ha_lt]))
        calc ∫ t in (0 : ℝ)..a, w.μ (‖γ t‖ ^ 2)
            ≤ ∫ t in (0 : ℝ)..a, (2 / c₀) ^ θLo * w.μ (M ^ 2) * (t₁ - t) ^ (-θLo) := by
              refine intervalIntegral.integral_mono_on ha0 (hγ_cont.intervalIntegrable 0 a)
                hcontL.intervalIntegrable fun t ht ↦ ?_
              have hne : t ≠ t₁ := by linarith only [ht.2, ha_lt]
              have habs : |t - t₁| = t₁ - t := by
                rw [abs_of_neg (by linarith only [ht.2, ha_lt])]; ring
              rw [← habs]
              exact hpt_ne t ⟨ht.1, ht.2.trans (hat₁.trans ht₁1)⟩ hne
          _ = (2 / c₀) ^ θLo * w.μ (M ^ 2) * ∫ t in (0 : ℝ)..a, (t₁ - t) ^ (-θLo) :=
              intervalIntegral.integral_const_mul _ _
          _ ≤ (2 / c₀) ^ θLo * w.μ (M ^ 2) * (1 / (1 - θLo)) :=
              mul_le_mul_of_nonneg_left (integral_rpow_neg_left hθLo ha0 ha_lt ht₁1)
                (mul_nonneg (by positivity) (w.μ_nonneg (sq_nonneg M)))
          _ = (2 / c₀) ^ θLo * (1 / (1 - θLo)) * w.μ (M ^ 2) := by ring
    have hright : ∫ t in b..1, w.μ (‖γ t‖ ^ 2) ≤
        (2 / c₀) ^ θLo * (1 / (1 - θLo)) * w.μ (M ^ 2) := by
      by_cases hb_eq : b = 1
      · rw [hb_eq, intervalIntegral.integral_same]
        exact mul_nonneg (by positivity) (w.μ_nonneg (sq_nonneg M))
      · have hb_lt : b < 1 := lt_of_le_of_ne hb1 hb_eq
        have ht₁_lt : t₁ < b := by
          have : b = t₁ + ε := min_eq_right (by
            by_contra hlt; push Not at hlt
            have : b = 1 := min_eq_left hlt.le
            exact hb_eq this)
          linarith only [this, hε]
        have hcontR : ContinuousOn (fun t : ℝ ↦
            (2 / c₀) ^ θLo * w.μ (M ^ 2) * (t - t₁) ^ (-θLo)) (uIcc b 1) :=
          continuousOn_const.mul
            ((continuous_id.sub continuous_const).continuousOn.rpow_const fun t ht ↦ by
              rw [uIcc_of_le hb1] at ht
              exact Or.inl (by dsimp only [Pi.sub_apply, id_eq]; linarith only [ht.1, ht₁_lt]))
        calc ∫ t in b..1, w.μ (‖γ t‖ ^ 2)
            ≤ ∫ t in b..1, (2 / c₀) ^ θLo * w.μ (M ^ 2) * (t - t₁) ^ (-θLo) := by
              refine intervalIntegral.integral_mono_on hb1 (hγ_cont.intervalIntegrable b 1)
                hcontR.intervalIntegrable fun t ht ↦ ?_
              have hne : t ≠ t₁ := by linarith only [ht.1, ht₁_lt]
              have habs : |t - t₁| = t - t₁ := abs_of_pos (by linarith only [ht.1, ht₁_lt])
              rw [← habs]
              exact hpt_ne t ⟨(ht₁0.trans ht₁b).trans ht.1, ht.2⟩ hne
          _ = (2 / c₀) ^ θLo * w.μ (M ^ 2) * ∫ t in b..1, (t - t₁) ^ (-θLo) :=
              intervalIntegral.integral_const_mul _ _
          _ ≤ (2 / c₀) ^ θLo * w.μ (M ^ 2) * (1 / (1 - θLo)) :=
              mul_le_mul_of_nonneg_left (integral_rpow_neg_right hθLo ht₁0 ht₁_lt hb1)
                (mul_nonneg (by positivity) (w.μ_nonneg (sq_nonneg M)))
          _ = (2 / c₀) ^ θLo * (1 / (1 - θLo)) * w.μ (M ^ 2) := by ring
    have hsum_eq : (2 / c₀) ^ θLo * (1 / (1 - θLo)) * w.μ (M ^ 2) +
        (2 / c₀) ^ θLo * (1 / (1 - θLo)) * w.μ (M ^ 2) =
        (2 / c₀) ^ θLo * (2 / (1 - θLo)) * w.μ (M ^ 2) := by ring
    linarith only [hsplit, hleft, hmid, hright, hsum_eq]

/-- Scale-invariant uniform ellipticity of `x ↦ w.avgFluxMatrix ξ₀ (g x)` on a set where
`‖g x‖ ≤ M` and `c₀ M ≤ ‖ξ₀‖ ≤ M`. -/
theorem RadialEllipticWeight.uniformlyEllipticOn_avgFluxMatrix
    {θLo θHi c₀ : ℝ} (hθLo0 : 0 ≤ θLo) (hθLo : θLo < 1) (hθHi : 0 ≤ θHi)
    (hc₀ : 0 < c₀) (hc₀_le : c₀ ≤ 1)
    (w : RadialEllipticWeight) (hwLo : w.θLo ≤ θLo) (hwHi : w.θHi ≤ θHi)
    {M : ℝ} (hM : 0 < M) {ξ₀ : EuclideanSpace ℝ (Fin (n + 1))}
    (hξ₀_ge : c₀ * M ≤ ‖ξ₀‖) (hξ₀_le : ‖ξ₀‖ ≤ M)
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg : ∀ x ∈ S, ‖g x‖ ≤ M) :
    UniformlyEllipticOn S (fun x ↦ w.avgFluxMatrix ξ₀ (g x))
      (((1 - θLo) * (c₀ / 4) * (c₀ / 2) ^ θHi) * w.μ (M ^ 2))
      (((1 + θHi) * (2 / c₀) ^ θLo * (2 / (1 - θLo))) * w.μ (M ^ 2)) := by
  have hlam : 0 < 1 - θLo := sub_pos.mpr hθLo
  have hμM : 0 < w.μ (M ^ 2) := w.μ_pos (sq_nonneg M)
  have hlo_pos : 0 < ((1 - θLo) * (c₀ / 4) * (c₀ / 2) ^ θHi) * w.μ (M ^ 2) := by positivity
  have hle_hi : ((1 - θLo) * (c₀ / 4) * (c₀ / 2) ^ θHi) * w.μ (M ^ 2) ≤
      ((1 + θHi) * (2 / c₀) ^ θLo * (2 / (1 - θLo))) * w.μ (M ^ 2) := by
    have h1 : (1 - θLo) ≤ 1 + θHi := by linarith only [hθLo0, hθHi]
    have h2 : c₀ / 4 ≤ 1 := by linarith only [hc₀_le]
    have h3 : (c₀ / 2) ^ θHi ≤ 1 :=
      Real.rpow_le_one (by positivity) (by linarith only [hc₀_le]) hθHi
    have h4 : 1 ≤ (2 / c₀) ^ θLo :=
      Real.one_le_rpow ((one_le_div hc₀).mpr (by linarith only [hc₀_le])) hθLo0
    have h5 : 1 ≤ 2 / (1 - θLo) := (one_le_div hlam).mpr (by linarith only [hθLo0])
    have hL : (1 - θLo) * (c₀ / 4) * (c₀ / 2) ^ θHi ≤ 1 + θHi := by
      calc (1 - θLo) * (c₀ / 4) * (c₀ / 2) ^ θHi
          ≤ (1 + θHi) * 1 * 1 := by gcongr
        _ = 1 + θHi := by ring
    have hR : 1 + θHi ≤ (1 + θHi) * (2 / c₀) ^ θLo * (2 / (1 - θLo)) := by
      calc 1 + θHi = (1 + θHi) * 1 * 1 := by ring
        _ ≤ (1 + θHi) * (2 / c₀) ^ θLo * (2 / (1 - θLo)) := by gcongr
    exact mul_le_mul_of_nonneg_right (hL.trans hR) hμM.le
  refine uniformlyEllipticOn_iff.mpr ⟨hlo_pos, hle_hi, fun x hxS ↦ ⟨fun η ↦ ?_, fun η ζ ↦ ?_⟩⟩
  · rw [← matrixBilinearForm_self, w.matrixBilinearForm_avgFluxMatrix]
    let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun t ↦ ξ₀ + t • (g x - ξ₀)
    have hγc : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hcont : Continuous (fun t : ℝ ↦ ⟪η, w.fluxDeriv (γ t) η⟫_ℝ) := by
      have hcd := w.contDiff_matrixBilinearForm_diffMatrix.continuous.comp hγc
      have hmat : Continuous (fun t : ℝ ↦ matrixBilinearForm (w.diffMatrix (γ t)) η η) :=
        (hcd.clm_apply continuous_const).clm_apply continuous_const
      simpa only [w.matrixBilinearForm_diffMatrix] using hmat
    have hc4_0 : 0 ≤ c₀ / 4 := by positivity
    have hc4_1 : c₀ / 4 ≤ 1 := by linarith only [hc₀_le]
    have hsplit : ∫ t in (0 : ℝ)..1, ⟪η, w.fluxDeriv (γ t) η⟫_ℝ =
        (∫ t in (0 : ℝ)..(c₀ / 4), ⟪η, w.fluxDeriv (γ t) η⟫_ℝ) +
          ∫ t in (c₀ / 4)..1, ⟪η, w.fluxDeriv (γ t) η⟫_ℝ :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 (c₀ / 4)) (hcont.intervalIntegrable (c₀ / 4) 1)).symm
    have htail_nn : 0 ≤ ∫ t in (c₀ / 4)..1, ⟪η, w.fluxDeriv (γ t) η⟫_ℝ := by
      refine intervalIntegral.integral_nonneg hc4_1 fun t _ ↦ ?_
      exact (mul_nonneg (mul_nonneg w.one_sub_θ_lo_pos.le (w.μ_nonneg (sq_nonneg _)))
        (sq_nonneg _)).trans (w.inner_fluxDeriv_bounds (γ t) η).1
    have hhead : ((1 - θLo) * (c₀ / 4) * (c₀ / 2) ^ θHi) * w.μ (M ^ 2) * ‖η‖ ^ 2 ≤
        ∫ t in (0 : ℝ)..(c₀ / 4), ⟪η, w.fluxDeriv (γ t) η⟫_ℝ := by
      have hpt : ∀ t ∈ Icc (0 : ℝ) (c₀ / 4),
          (1 - θLo) * (c₀ / 2) ^ θHi * w.μ (M ^ 2) * ‖η‖ ^ 2 ≤
            ⟪η, w.fluxDeriv (γ t) η⟫_ℝ := fun t ht ↦ by
        have hdiff : ‖g x - ξ₀‖ ≤ 2 * M := by
          calc ‖g x - ξ₀‖ ≤ ‖g x‖ + ‖ξ₀‖ := norm_sub_le _ _
            _ ≤ M + M := add_le_add (hg x hxS) hξ₀_le
            _ = 2 * M := by ring
        have hge : (c₀ / 2) * M ≤ ‖γ t‖ := by
          have htri := norm_sub_norm_le ξ₀ (-(t • (g x - ξ₀)))
          rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_of_nonneg ht.1] at htri
          have htd : t * ‖g x - ξ₀‖ ≤ (c₀ / 4) * (2 * M) :=
            mul_le_mul ht.2 hdiff (norm_nonneg _) hc4_0
          linarith only [htri, hξ₀_ge, htd]
        have hle : ‖γ t‖ ≤ M := by
          have heq : γ t = (1 - t) • ξ₀ + t • g x := by dsimp only [γ]; module
          rw [heq]
          calc ‖(1 - t) • ξ₀ + t • g x‖
              ≤ ‖(1 - t) • ξ₀‖ + ‖t • g x‖ := norm_add_le _ _
            _ = (1 - t) * ‖ξ₀‖ + t * ‖g x‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith only [ht.2, hc4_1]),
                  Real.norm_of_nonneg ht.1]
            _ ≤ (1 - t) * M + t * M := by
                gcongr
                · linarith only [ht.2, hc4_1]
                · exact ht.1
                · exact hg x hxS
            _ = M := by ring
        have hpos : 0 < ‖γ t‖ := lt_of_lt_of_le (by positivity) hge
        have hμ_ge1 := μ_ge_ratio_rpow w hwHi hpos hle
        have hdiv : c₀ / 2 ≤ ‖γ t‖ / M := (le_div_iff₀ hM).mpr hge
        have hpow : (c₀ / 2) ^ θHi ≤ (‖γ t‖ / M) ^ θHi :=
          Real.rpow_le_rpow (by positivity) hdiv hθHi
        have hμ_ge : (c₀ / 2) ^ θHi * w.μ (M ^ 2) ≤ w.μ (‖γ t‖ ^ 2) :=
          (mul_le_mul_of_nonneg_right hpow hμM.le).trans hμ_ge1
        calc (1 - θLo) * (c₀ / 2) ^ θHi * w.μ (M ^ 2) * ‖η‖ ^ 2
            = (1 - θLo) * ((c₀ / 2) ^ θHi * w.μ (M ^ 2)) * ‖η‖ ^ 2 := by ring
          _ ≤ (1 - w.θLo) * w.μ (‖γ t‖ ^ 2) * ‖η‖ ^ 2 := by
              gcongr
              exact w.one_sub_θ_lo_pos.le
          _ ≤ ⟪η, w.fluxDeriv (γ t) η⟫_ℝ := (w.inner_fluxDeriv_bounds (γ t) η).1
      calc ((1 - θLo) * (c₀ / 4) * (c₀ / 2) ^ θHi) * w.μ (M ^ 2) * ‖η‖ ^ 2
          = (c₀ / 4) * ((1 - θLo) * (c₀ / 2) ^ θHi * w.μ (M ^ 2) * ‖η‖ ^ 2) := by ring
        _ = ∫ _ in (0 : ℝ)..(c₀ / 4), (1 - θLo) * (c₀ / 2) ^ θHi * w.μ (M ^ 2) * ‖η‖ ^ 2 := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        _ ≤ ∫ t in (0 : ℝ)..(c₀ / 4), ⟪η, w.fluxDeriv (γ t) η⟫_ℝ :=
            intervalIntegral.integral_mono_on hc4_0 intervalIntegrable_const
              (hcont.intervalIntegrable 0 (c₀ / 4)) hpt
    linarith only [hsplit, hhead, htail_nn]
  · rw [← matrixBilinearForm_apply, w.matrixBilinearForm_avgFluxMatrix]
    let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun t ↦ ξ₀ + t • (g x - ξ₀)
    have hγc : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hcont : Continuous (fun t : ℝ ↦ ⟪η, w.fluxDeriv (γ t) ζ⟫_ℝ) := by
      have hcd := w.contDiff_matrixBilinearForm_diffMatrix.continuous.comp hγc
      have hmat : Continuous (fun t : ℝ ↦ matrixBilinearForm (w.diffMatrix (γ t)) η ζ) :=
        (hcd.clm_apply continuous_const).clm_apply continuous_const
      simpa only [w.matrixBilinearForm_diffMatrix] using hmat
    have hμc : Continuous (fun t : ℝ ↦ w.μ (‖γ t‖ ^ 2)) :=
      w.contDiff_μ_norm_sq.continuous.comp hγc
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
        |⟪η, w.fluxDeriv (γ t) ζ⟫_ℝ| ≤ (1 + θHi) * (‖η‖ * ‖ζ‖) * w.μ (‖γ t‖ ^ 2) := fun t _ ↦ by
      calc |⟪η, w.fluxDeriv (γ t) ζ⟫_ℝ|
          ≤ (1 + w.θHi) * w.μ (‖γ t‖ ^ 2) * (‖η‖ * ‖ζ‖) := by
            simpa only [mul_assoc] using w.abs_inner_fluxDeriv_le (γ t) η ζ
        _ ≤ (1 + θHi) * w.μ (‖γ t‖ ^ 2) * (‖η‖ * ‖ζ‖) := by
            gcongr; exact w.μ_nonneg (sq_nonneg _)
        _ = (1 + θHi) * (‖η‖ * ‖ζ‖) * w.μ (‖γ t‖ ^ 2) := by ring
    calc |∫ t in (0 : ℝ)..1, ⟪η, w.fluxDeriv (γ t) ζ⟫_ℝ|
        ≤ ∫ t in (0 : ℝ)..1, |⟪η, w.fluxDeriv (γ t) ζ⟫_ℝ| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, (1 + θHi) * (‖η‖ * ‖ζ‖) * w.μ (‖γ t‖ ^ 2) :=
          intervalIntegral.integral_mono_on zero_le_one (hcont.abs.intervalIntegrable 0 1)
            ((continuous_const.mul hμc).intervalIntegrable 0 1) hpt
      _ = (1 + θHi) * (‖η‖ * ‖ζ‖) * ∫ t in (0 : ℝ)..1, w.μ (‖γ t‖ ^ 2) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (1 + θHi) * (‖η‖ * ‖ζ‖) * ((2 / c₀) ^ θLo * (2 / (1 - θLo)) * w.μ (M ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (integral_μ_segment_le hθLo0 hθLo hc₀ hc₀_le w hwLo hM hξ₀_ge hξ₀_le (hg x hxS))
            (by positivity)
      _ = ((1 + θHi) * (2 / c₀) ^ θLo * (2 / (1 - θLo))) * w.μ (M ^ 2) * ‖η‖ * ‖ζ‖ := by ring

end AvgFluxMatrix

/-! ### 2. Meyers Higher Integrability for `∇ hcl - ξ₀` -/

section MeyersGradSubConst

variable {n : ℕ}

private lemma contDiffOn_gradient_of_contDiffOn_two
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {hcl : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hhcl : ContDiffOn ℝ 2 hcl (Ω : Set _)) :
    ContDiffOn ℝ 1 (∇ hcl) (Ω : Set _) :=
  ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).symm.contDiff
    (n := (1 : ℕ∞ω))).comp_contDiffOn (hhcl.fderiv_of_isOpen Ω.isOpen (by norm_num))

private lemma memLp_energyIntegrand_of_uniformlyElliptic_zero
    {V : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {lam Lam : ℝ} (huell : UniformlyEllipticOn (V : Set _) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict (V : Set _))) :
    MemLp (fun x ↦ energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x)
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x)) ⊤ (volume.restrict (V : Set _)) :=
  memLp_energyIntegrand_of_bounds (mu := volume) (Omega := V) (a := a) (b := 0) (c := 0)
    (beta := 0) (gamma := 0) huell.upper_nonneg ha aestronglyMeasurable_const
    aestronglyMeasurable_const (fun _ hx η ξ ↦ huell.upper_bound hx η ξ)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

private lemma gradient_sub_inner_const {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {hcl : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hhcl : ContDiffOn ℝ 2 hcl (Ω : Set _)) (ξ₀ : EuclideanSpace ℝ (Fin (n + 1)))
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ (Ω : Set _)) :
    ∇ (fun z ↦ hcl z - ⟪ξ₀, z⟫_ℝ) x = ∇ hcl x - ξ₀ := by
  have hd1 : HasFDerivAt hcl (InnerProductSpace.toDual ℝ _ (∇ hcl x)) x := by
    have hd := (hhcl.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by norm_num)
    simpa only [_root_.gradient, LinearIsometryEquiv.apply_symm_apply] using hd.hasFDerivAt
  have hd2 : HasFDerivAt (fun z ↦ ⟪ξ₀, z⟫_ℝ) (InnerProductSpace.toDual ℝ _ ξ₀) x :=
    (innerSL ℝ ξ₀).hasFDerivAt
  have hsub : HasFDerivAt (fun z ↦ hcl z - ⟪ξ₀, z⟫_ℝ)
      (InnerProductSpace.toDual ℝ _ (∇ hcl x - ξ₀)) x := by
    rw [map_sub]; exact hd1.sub hd2
  rw [_root_.gradient, hsub.fderiv, LinearIsometryEquiv.symm_apply_apply]

private lemma setLAverage_enorm_rpow_eq_ofReal_setAverage
    {y : EuclideanSpace ℝ (Fin (n + 1))} {r q : ℝ} (hr : 0 < r) (hq : 0 < q)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hf : ContinuousOn f (closedBall y r)) :
    ⨍⁻ x in ball y r, ‖f x‖ₑ ^ q ∂volume =
      ENNReal.ofReal (⨍ x in ball y r, ‖f x‖ ^ q) := by
  have hpos : volume (ball y r) ≠ 0 :=
    (isOpen_ball.measure_pos volume ⟨y, mem_ball_self hr⟩).ne'
  have htop : volume (ball y r) ≠ ⊤ := measure_ball_lt_top.ne
  have hint : IntegrableOn (fun x ↦ ‖f x‖ ^ q) (ball y r) volume :=
    ((hf.norm.rpow_const fun _ _ ↦ Or.inr hq.le).integrableOn_compact (μ := volume)
      (isCompact_closedBall y r)).mono_set ball_subset_closedBall
  have hL : ∫⁻ x in ball y r, ‖f x‖ₑ ^ q = ENNReal.ofReal (∫ x in ball y r, ‖f x‖ ^ q) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
  rw [laverage_eq, Measure.restrict_apply_univ, hL, setAverage_eq, smul_eq_mul, Measure.real_def,
    ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
    ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hpos htop),
    ENNReal.ofReal_toReal htop, ENNReal.div_eq_inv_mul]

/-- Scale-invariant Meyers higher integrability for `∇ hcl - ξ₀` on `ball y (r / 2)` from its
`L²` excess on `ball y r`, with exponent `ε₀` and constant `C` depending only on
`(n, θLo, θHi, c₀)`. -/
theorem exists_meyers_grad_sub_const {θLo θHi c₀ : ℝ}
    (hθLo0 : 0 ≤ θLo) (hθLo : θLo < 1) (hθHi : 0 ≤ θHi)
    (hc₀ : 0 < c₀) (hc₀_le : c₀ ≤ 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ C : ℝ, 0 < C ∧
      ∀ (w : RadialEllipticWeight), w.θLo ≤ θLo → w.θHi ≤ θHi →
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {hcl : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
        {y : EuclideanSpace ℝ (Fin (n + 1))} {r M : ℝ}
        {ξ₀ : EuclideanSpace ℝ (Fin (n + 1))},
        ContDiffOn ℝ 2 hcl (Ω : Set _) →
        (∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set _), ⟪w.flux (∇ hcl x), ∇ (φ : _ → ℝ) x⟫_ℝ = 0) →
        0 < r → closedBall y r ⊆ (Ω : Set _) →
        0 < M → (∀ x ∈ ball y r, ‖∇ hcl x‖ ≤ M) →
        c₀ * M ≤ ‖ξ₀‖ → ‖ξ₀‖ ≤ M →
        ⨍ x in ball y (r / 2), ‖∇ hcl x - ξ₀‖ ^ (2 + ε) ≤
          C * (⨍ x in ball y r, ‖∇ hcl x - ξ₀‖ ^ 2) ^ ((2 + ε) / 2) := by
  have hlam : 0 < 1 - θLo := sub_pos.mpr hθLo
  let lam0 : ℝ := (1 - θLo) * (c₀ / 4) * (c₀ / 2) ^ θHi
  let Lam0 : ℝ := (1 + θHi) * (2 / c₀) ^ θLo * (2 / (1 - θLo))
  have hlam0_pos : 0 < lam0 := by positivity
  let K : ℝ := Lam0 / lam0
  obtain ⟨A, hA⟩ := exists_setLAverage_enorm_gradient_rpow_le_divergence
    (mu := volume) (ι := Fin (n + 1))
  let ε₀ : ℝ := meyersGain (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    ((A : ℝ) * (1 + K ^ 2))
  have hε₀ : 0 < ε₀ := by
    dsimp only [ε₀]
    exact meyersGain_pos Module.finrank_pos ((by norm_num : (-1 : ℝ) < 0).trans_le (by positivity))
  refine ⟨ε₀, hε₀, fun ε hε hεle ↦ ?_⟩
  obtain ⟨CM, hCM⟩ := hA K ε hε hεle
  refine ⟨(CM : ℝ) + 1, by positivity,
    fun w hwLo hwHi {Ω hcl y r M ξ₀} hhcl hh hr hrΩ hM hMbound hξ₀_ge hξ₀_le ↦ ?_⟩
  let V : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball y r, isOpen_ball⟩
  have hclV_sub : closure (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ closedBall y r :=
    closure_minimal ball_subset_closedBall isClosed_closedBall
  have hVΩ : closure (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ (Ω : Set _) :=
    hclV_sub.trans hrΩ
  have hV_sub_Ω : (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ (Ω : Set _) :=
    subset_closure.trans hVΩ
  have hVc : IsCompact (closure (V : Set _)) :=
    (isCompact_closedBall y r).of_isClosed_subset isClosed_closure hclV_sub
  have hu₀_c1 : ContDiffOn ℝ 1 (fun z ↦ hcl z - ⟪ξ₀, z⟫_ℝ) (Ω : Set _) :=
    (hhcl.of_le (by norm_num)).sub ((innerSL ℝ ξ₀).contDiff.contDiffOn)
  refine Exists.elim (W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := V) (p := 2) Ω.isOpen hu₀_c1 hVc subset_closure hVΩ) fun u₀ hu₀ ↦ ?_
  have hu₀_grad0 := hu₀.2
  have hu₀_grad :
      (W1p.gradient u₀ : _ → EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[volume.restrict (V : Set _)]
        (fun x ↦ ∇ hcl x - ξ₀) := by
    filter_upwards [hu₀_grad0, ae_restrict_mem V.isOpen.measurableSet] with x hx hxV
    rw [hx, gradient_sub_inner_const hhcl ξ₀ (hV_sub_Ω hxV)]
  have hgrad_c1 : ContDiffOn ℝ 1 (∇ hcl) (Ω : Set _) := contDiffOn_gradient_of_contDiffOn_two hhcl
  let a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun x ↦ w.avgFluxMatrix ξ₀ (∇ hcl x)
  have huell : UniformlyEllipticOn (V : Set _) a (lam0 * w.μ (M ^ 2)) (Lam0 * w.μ (M ^ 2)) :=
    w.uniformlyEllipticOn_avgFluxMatrix hθLo0 hθLo hθHi hc₀ hc₀_le hwLo hwHi
      hM hξ₀_ge hξ₀_le hMbound
  have hK_eq : Lam0 * w.μ (M ^ 2) ≤ K * (lam0 * w.μ (M ^ 2)) := by
    dsimp only [K]
    rw [← mul_assoc, div_mul_cancel₀ _ hlam0_pos.ne']
  have ha_meas : AEStronglyMeasurable a (volume.restrict (V : Set _)) :=
    (w.continuous_avgFluxMatrix ξ₀).comp_aestronglyMeasurable
      ((hgrad_c1.continuousOn.mono hV_sub_Ω).aestronglyMeasurable V.isOpen.measurableSet)
  have hcoeff := memLp_energyIntegrand_of_uniformlyElliptic_zero huell ha_meas
  have hzero_int : ∀ g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      ∫ x in (V : Set _), (0 : Lp ℝ 2 (volume.restrict (V : Set _))) x * g x = 0 := fun g ↦ by
    refine (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_).trans (integral_zero _ _)
    filter_upwards
      [Lp.coeFn_zero ℝ 2 (volume.restrict (V : Set (EuclideanSpace ℝ (Fin (n + 1)))))]
      with x hx
    rw [hx, Pi.zero_apply, zero_mul]
  have hweak_all : ∀ v : W1p0 volume V 2,
      energyFormH1 a 0 0 u₀ (v : W1p volume V 2) =
        -∫ x in (V : Set _), ⟪(0 : EuclideanSpace ℝ (Fin (n + 1))),
          W1p.gradient (v : W1p volume V 2) x⟫_ℝ := by
    have hmain := (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff 0 u₀).mpr
      (fun φ ↦ by
        rw [hzero_int, energyFormH1_zero_zero_eq_setIntegral]
        have h1 : ∫ x in (V : Set _),
              matrixBilinearForm (a x)
                (W1p.gradient (W1p.ofTestFunctionₗ volume V 2 φ) x) (W1p.gradient u₀ x) =
            ∫ x in (V : Set _),
              ⟪∇ (φ : _ → ℝ) x, w.flux (∇ hcl x) - w.flux ξ₀⟫_ℝ := by
          refine integral_congr_ae ?_
          rw [W1p.gradient_ofTestFunctionₗ]
          filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := V) 2 φ,
            hu₀_grad] with x hφx hux
          rw [hφx, hux]
          exact w.matrixBilinearForm_avgFluxMatrix_sub ξ₀ (∇ hcl x) (∇ (φ : _ → ℝ) x)
        rw [h1]
        have hgrad_φ_cont : Continuous (∇ (φ : _ → ℝ)) :=
          (φ.contDiff.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).continuous_gradient
            (by simp : (1 : WithTop ℕ∞) ≠ 0)
        have hflux_cont : ContinuousOn (fun x ↦ w.flux (∇ hcl x)) (closedBall y r) :=
          w.contDiff_flux.continuous.comp_continuousOn (hgrad_c1.continuousOn.mono hrΩ)
        have hint1 : IntegrableOn (fun x ↦ ⟪∇ (φ : _ → ℝ) x, w.flux (∇ hcl x)⟫_ℝ)
            (V : Set _) volume :=
          ((hgrad_φ_cont.continuousOn.inner hflux_cont).integrableOn_compact (μ := volume)
            (isCompact_closedBall y r)).mono_set ball_subset_closedBall
        have hint2 : IntegrableOn (fun x ↦ ⟪∇ (φ : _ → ℝ) x, w.flux ξ₀⟫_ℝ) (V : Set _) volume :=
          ((hgrad_φ_cont.continuousOn.inner continuousOn_const).integrableOn_compact (μ := volume)
            (isCompact_closedBall y r)).mono_set ball_subset_closedBall
        have hsub : ∫ x in (V : Set _), ⟪∇ (φ : _ → ℝ) x, w.flux (∇ hcl x) - w.flux ξ₀⟫_ℝ =
            (∫ x in (V : Set _), ⟪∇ (φ : _ → ℝ) x, w.flux (∇ hcl x)⟫_ℝ) -
              ∫ x in (V : Set _), ⟪∇ (φ : _ → ℝ) x, w.flux ξ₀⟫_ℝ := by
          simp_rw [inner_sub_right]
          exact integral_sub hint1 hint2
        rw [hsub]
        have hI1 : ∫ x in (V : Set _), ⟪∇ (φ : _ → ℝ) x, w.flux (∇ hcl x)⟫_ℝ = 0 := by
          let φΩ : 𝓓(Ω, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hV_sub_Ω⟩
          have hφΩ_coe : (φΩ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) = (φ : _ → ℝ) := rfl
          have hzero := hh φΩ
          rw [hφΩ_coe] at hzero
          have hsupp : ∀ x ∈ (Ω : Set _) \ (V : Set _),
              ⟪w.flux (∇ hcl x), ∇ (φ : _ → ℝ) x⟫_ℝ = 0 := fun x hx ↦ by
            have hnot : x ∉ tsupport (φ : _ → ℝ) := fun hmem ↦ hx.2 (φ.tsupport_subset hmem)
            have h0 : (φ : _ → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
            have hfd : fderiv ℝ (φ : _ → ℝ) x = 0 := by
              rw [h0.fderiv_eq]; exact fderiv_const_apply 0
            have hgr : ∇ (φ : _ → ℝ) x = 0 := by rw [_root_.gradient, hfd, map_zero]
            rw [hgr, inner_zero_right]
          have heq := setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (μ := volume)
            Ω.isOpen.nullMeasurableSet hV_sub_Ω (Eventually.of_forall hsupp)
          rw [show (fun x ↦ ⟪∇ (φ : _ → ℝ) x, w.flux (∇ hcl x)⟫_ℝ) =
              fun x ↦ ⟪w.flux (∇ hcl x), ∇ (φ : _ → ℝ) x⟫_ℝ from
              funext fun x ↦ real_inner_comm _ _, ← heq, hzero]
        have hI2 : ∫ x in (V : Set _), ⟪∇ (φ : _ → ℝ) x, w.flux ξ₀⟫_ℝ = 0 := by
          let vφ : W1p0 volume V 2 :=
            ⟨W1p.ofTestFunctionₗ volume V 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
          have hz := W1p0.setIntegral_inner_gradient_eq_zero (mu := volume) (Omega := V) (p := 2)
            isBounded_ball vφ (w.flux ξ₀)
          have hcongr : ∫ x in (V : Set _), ⟪∇ (φ : _ → ℝ) x, w.flux ξ₀⟫_ℝ =
              ∫ x in (V : Set _),
                ⟪W1p.gradient (vφ : W1p volume V 2) x, w.flux ξ₀⟫_ℝ := by
            refine integral_congr_ae ?_
            simp only [vφ, W1p.gradient_ofTestFunctionₗ]
            filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := V) 2 φ]
              with x hφx
            rw [hφx]
          rw [hcongr, hz]
        rw [hI1, hI2, sub_zero])
    intro v
    have h0 : ∫ x in (V : Set _), ⟪(0 : EuclideanSpace ℝ (Fin (n + 1))),
        W1p.gradient (v : W1p volume V 2) x⟫_ℝ = 0 := by
      simp only [inner_zero_left, integral_zero]
    rw [h0, neg_zero, hmain v, hzero_int]
  have hmeyers := hCM (Omega := V) (a := a) (lam := lam0 * w.μ (M ^ 2))
    (Lam := Lam0 * w.μ (M ^ 2)) (F := 0) (u := u₀) (x₀ := y) (R := r)
    huell hK_eq ha_meas (MemLp.zero (p := 2)) hweak_all subset_rfl
  simp only [Pi.zero_apply, eNorm_zero, ENNReal.zero_div,
    ENNReal.zero_rpow_of_pos (by linarith only [hε] : 0 < 2 + ε), laverage_zero,
    add_zero] at hmeyers
  have hsub_half : ball y (r / 2) ⊆ (V : Set _) := ball_subset_ball (by linarith only [hr])
  have hL_congr : ⨍⁻ x in ball y (r / 2), ‖W1p.gradient u₀ x‖ₑ ^ (2 + ε) ∂volume =
      ⨍⁻ x in ball y (r / 2), ‖∇ hcl x - ξ₀‖ₑ ^ (2 + ε) ∂volume := by
    refine laverage_congr ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_half hu₀_grad] with x hx
    rw [hx]
  have hR_congr : ⨍⁻ x in ball y r, ‖W1p.gradient u₀ x‖ₑ ^ (2 : ℝ) ∂volume =
      ⨍⁻ x in ball y r, ‖∇ hcl x - ξ₀‖ₑ ^ (2 : ℝ) ∂volume := by
    refine laverage_congr ?_
    filter_upwards [hu₀_grad] with x hx
    rw [hx]
  rw [hL_congr, hR_congr] at hmeyers
  have hf_cont_r : ContinuousOn (fun x ↦ ∇ hcl x - ξ₀) (closedBall y r) :=
    (hgrad_c1.continuousOn.mono hrΩ).sub continuousOn_const
  have hf_cont_half : ContinuousOn (fun x ↦ ∇ hcl x - ξ₀) (closedBall y (r / 2)) :=
    hf_cont_r.mono (closedBall_subset_closedBall (by linarith only [hr]))
  rw [setLAverage_enorm_rpow_eq_ofReal_setAverage (half_pos hr) (by linarith only [hε])
      hf_cont_half,
    setLAverage_enorm_rpow_eq_ofReal_setAverage hr two_pos hf_cont_r] at hmeyers
  have havg_nn : 0 ≤ ⨍ x in ball y r, ‖∇ hcl x - ξ₀‖ ^ (2 : ℝ) := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  rw [ENNReal.ofReal_rpow_of_nonneg havg_nn (by positivity),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg CM)] at hmeyers
  have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg CM)
    (Real.rpow_nonneg havg_nn _))).mp hmeyers
  simp only [Real.rpow_two] at hreal
  have havg_sq_nn : 0 ≤ (⨍ x in ball y r, ‖∇ hcl x - ξ₀‖ ^ 2) ^ ((2 + ε) / 2) := by
    refine Real.rpow_nonneg ?_ _
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg fun _ ↦ sq_nonneg _)
  exact hreal.trans (mul_le_mul_of_nonneg_right (by linarith) havg_sq_nn)

end MeyersGradSubConst

/-! ### 3. Second-Order Flux Linearization Remainder -/

section FluxLinearization

variable {n : ℕ}

private lemma hasDerivAt_deriv_μ (w : RadialEllipticWeight) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (deriv w.μ) (deriv (deriv w.μ) s) s := by
  have hdμ : ContDiffOn ℝ ∞ (deriv w.μ) (Ioi (-w.dom)) :=
    w.hμ_smooth.deriv_of_isOpen isOpen_Ioi (m := ∞) (by simp)
  have hmem : s ∈ Ioi (-w.dom) := mem_Ioi.mpr (by linarith only [w.hdom, hs])
  exact ((hdμ.contDiffAt (isOpen_Ioi.mem_nhds hmem)).differentiableAt (by simp)).hasDerivAt

private lemma continuousOn_deriv_deriv_μ (w : RadialEllipticWeight) :
    ContinuousOn (deriv (deriv w.μ)) (Ici 0) := by
  have hdμ : ContDiffOn ℝ ∞ (deriv w.μ) (Ioi (-w.dom)) :=
    w.hμ_smooth.deriv_of_isOpen isOpen_Ioi (m := ∞) (by simp)
  have hd2μ : ContDiffOn ℝ ∞ (deriv (deriv w.μ)) (Ioi (-w.dom)) :=
    hdμ.deriv_of_isOpen isOpen_Ioi (m := ∞) (by simp)
  exact hd2μ.continuousOn.mono fun s hs ↦ mem_Ioi.mpr (by
    have hs0 : 0 ≤ s := hs; linarith only [w.hdom, hs0])

private lemma norm_le_of_forall_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} {B : ℝ} (hB : 0 ≤ B) (h : ∀ η : E, |⟪η, v⟫_ℝ| ≤ B * ‖η‖) : ‖v‖ ≤ B := by
  by_cases hv : v = 0
  · rw [hv, norm_zero]; exact hB
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have h1 := h v
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖v‖), sq] at h1
    exact le_of_mul_le_mul_right h1 hv_pos

/-- Universal second-order flux linearization estimate: under `s² |μ''(s)| ≤ C₂ μ(s)`, for
`c₀ M ≤ ‖ξ₀‖ ≤ M` and `‖ξ‖ ≤ M`,
`‖w.flux ξ - w.flux ξ₀ - w.fluxDeriv ξ₀ (ξ - ξ₀)‖ ≤ C * (μ(M²) / M) * ‖ξ - ξ₀‖²`. -/
theorem RadialEllipticWeight.norm_flux_sub_linear_le
    {θLo θHi c₀ C₂ : ℝ} (hθLo0 : 0 ≤ θLo) (hθLo : θLo < 1) (hθHi : 0 ≤ θHi)
    (hc₀ : 0 < c₀) (hc₀_le : c₀ ≤ 1) (hC₂ : 0 ≤ C₂)
    (w : RadialEllipticWeight) (hwLo : w.θLo ≤ θLo) (hwHi : w.θHi ≤ θHi)
    (hμ₂ : ∀ s : ℝ, 0 ≤ s → s ^ 2 * |deriv (deriv w.μ) s| ≤ C₂ * w.μ s)
    {M : ℝ} (hM : 0 < M) {ξ₀ ξ : EuclideanSpace ℝ (Fin (n + 1))}
    (hξ₀_ge : c₀ * M ≤ ‖ξ₀‖) (hξ₀_le : ‖ξ₀‖ ≤ M) (hξ_le : ‖ξ‖ ≤ M) :
    ‖w.flux ξ - w.flux ξ₀ - w.fluxDeriv ξ₀ (ξ - ξ₀)‖ ≤
      ((2 / c₀) * (2 / c₀) ^ θLo * ((1 + θHi) * (2 / (1 - θLo) + 4) + 4 * C₂)) *
        (w.μ (M ^ 2) / M) * ‖ξ - ξ₀‖ ^ 2 := by
  have hlam : 0 < 1 - θLo := sub_pos.mpr hθLo
  have hμM : 0 < w.μ (M ^ 2) := w.μ_pos (sq_nonneg M)
  let d : EuclideanSpace ℝ (Fin (n + 1)) := ξ - ξ₀
  let R : EuclideanSpace ℝ (Fin (n + 1)) := w.flux ξ - w.flux ξ₀ - w.fluxDeriv ξ₀ d
  let Ctot : ℝ := (2 / c₀) * (2 / c₀) ^ θLo * ((1 + θHi) * (2 / (1 - θLo) + 4) + 4 * C₂)
  have hCtot_nn : 0 ≤ Ctot := by positivity
  by_cases hnear : ‖d‖ ≤ c₀ * M / 2
  · refine norm_le_of_forall_inner_le (by positivity) fun η ↦ ?_
    let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun s ↦ ξ₀ + s • d
    let f : ℝ → ℝ := fun s ↦ ⟪η, w.fluxDeriv (γ s) d⟫_ℝ
    have hγ_bounds : ∀ s ∈ Icc (0 : ℝ) 1, (c₀ / 2) * M ≤ ‖γ s‖ ∧ ‖γ s‖ ≤ M := fun s hs ↦ by
      constructor
      · have htri := norm_sub_norm_le ξ₀ (-(s • d))
        rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_of_nonneg hs.1] at htri
        have hsd : s * ‖d‖ ≤ 1 * (c₀ * M / 2) :=
          mul_le_mul hs.2 hnear (norm_nonneg d) zero_le_one
        linarith only [htri, hξ₀_ge, hsd]
      · have heq : γ s = (1 - s) • ξ₀ + s • ξ := by dsimp only [γ, d]; module
        rw [heq]
        calc ‖(1 - s) • ξ₀ + s • ξ‖
            ≤ ‖(1 - s) • ξ₀‖ + ‖s • ξ‖ := norm_add_le _ _
          _ = (1 - s) * ‖ξ₀‖ + s * ‖ξ‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith only [hs.2]),
                Real.norm_of_nonneg hs.1]
          _ ≤ (1 - s) * M + s * M := by
              gcongr
              · linarith only [hs.2]
              · exact hs.1
          _ = M := by ring
    let f' : ℝ → ℝ := fun s ↦
      4 * deriv w.μ (‖γ s‖ ^ 2) * ⟪γ s, d⟫_ℝ * ⟪η, d⟫_ℝ +
        4 * deriv (deriv w.μ) (‖γ s‖ ^ 2) * ⟪γ s, d⟫_ℝ ^ 2 * ⟪η, γ s⟫_ℝ +
        2 * deriv w.μ (‖γ s‖ ^ 2) * ‖d‖ ^ 2 * ⟪η, γ s⟫_ℝ
    have hγ_d : ∀ s : ℝ, HasDerivAt γ d s := fun s ↦ by
      simpa only [γ, one_smul] using ((hasDerivAt_id' s).smul_const d).const_add ξ₀
    have hnsq_d : ∀ s : ℝ, HasDerivAt (fun t ↦ ‖γ t‖ ^ 2) (2 * ⟪γ s, d⟫_ℝ) s := fun s ↦ by
      have h1 := (hasStrictFDerivAt_norm_sq (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ_d s)
      simpa only [Function.comp_def, smul_apply, innerSL_apply_apply, nsmul_eq_mul,
        Nat.cast_ofNat] using h1
    have hf_deriv : ∀ s : ℝ, HasDerivAt f (f' s) s := fun s ↦ by
      have hfeq : f = fun t ↦ w.μ (‖γ t‖ ^ 2) * ⟪η, d⟫_ℝ +
          (2 * deriv w.μ (‖γ t‖ ^ 2) * ⟪γ t, d⟫_ℝ) * ⟪η, γ t⟫_ℝ := by
        ext t; dsimp only [f]
        rw [w.fluxDeriv_apply, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      rw [hfeq]
      have hdμ : HasDerivAt (fun t ↦ w.μ (‖γ t‖ ^ 2))
          (deriv w.μ (‖γ s‖ ^ 2) * (2 * ⟪γ s, d⟫_ℝ)) s :=
        (w.hasDerivAt_μ (sq_nonneg ‖γ s‖)).comp s (hnsq_d s)
      have hddμ : HasDerivAt (fun t ↦ deriv w.μ (‖γ t‖ ^ 2))
          (deriv (deriv w.μ) (‖γ s‖ ^ 2) * (2 * ⟪γ s, d⟫_ℝ)) s := by
        simpa only [Function.comp_def] using
          (hasDerivAt_deriv_μ w (sq_nonneg ‖γ s‖)).comp s (hnsq_d s)
      have hd_g : HasDerivAt (fun t ↦ ⟪γ t, d⟫_ℝ) (‖d‖ ^ 2) s := by
        have h1 : HasDerivAt (fun t ↦ ⟪d, γ t⟫_ℝ) ⟪d, d⟫_ℝ s := by
          simpa only [Function.comp_def, innerSL_apply_apply] using
            (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt s (hγ_d s)
        simpa only [real_inner_comm d, real_inner_self_eq_norm_sq] using h1
      have hd_η : HasDerivAt (fun t ↦ ⟪η, γ t⟫_ℝ) ⟪η, d⟫_ℝ s := by
        simpa only [Function.comp_def, innerSL_apply_apply] using
          (innerSL ℝ η).hasFDerivAt.comp_hasDerivAt s (hγ_d s)
      have hterm1 := hdμ.mul_const ⟪η, d⟫_ℝ
      have hterm2 := ((hddμ.const_mul 2).fun_mul hd_g).fun_mul hd_η
      convert hterm1.fun_add hterm2 using 1
      dsimp only [f']; ring
    have hf'_cont : Continuous f' := by
      have hγc : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
      have hnsq_c : Continuous (fun s ↦ ‖γ s‖ ^ 2) := (hγc.norm).pow 2
      have hdμ_c : Continuous (fun s ↦ deriv w.μ (‖γ s‖ ^ 2)) :=
        w.continuousOn_deriv_μ_Ici.comp_continuous hnsq_c fun _ ↦ sq_nonneg _
      have hd2μ_c : Continuous (fun s ↦ deriv (deriv w.μ) (‖γ s‖ ^ 2)) :=
        (continuousOn_deriv_deriv_μ w).comp_continuous hnsq_c fun _ ↦ sq_nonneg _
      have hgd_c : Continuous (fun s ↦ ⟪γ s, d⟫_ℝ) := hγc.inner continuous_const
      have hηg_c : Continuous (fun s ↦ ⟪η, γ s⟫_ℝ) := continuous_const.inner hγc
      exact (((continuous_const.mul hdμ_c).mul hgd_c).mul continuous_const).add
        ((((continuous_const.mul hd2μ_c).mul (hgd_c.pow 2)).mul hηg_c))
        |>.add (((continuous_const.mul hdμ_c).mul continuous_const).mul hηg_c)
    have hf'_bound : ∀ s ∈ Icc (0 : ℝ) 1,
        |f' s| ≤ Ctot * (w.μ (M ^ 2) / M) * ‖d‖ ^ 2 * ‖η‖ := fun s hs ↦ by
      have hρ_lo : (c₀ / 2) * M ≤ ‖γ s‖ := (hγ_bounds s hs).1
      have hρ_hi : ‖γ s‖ ≤ M := (hγ_bounds s hs).2
      have hρ_pos : 0 < ‖γ s‖ := lt_of_lt_of_le (by positivity) hρ_lo
      have hμ_ρ := w.μ_nonneg (sq_nonneg ‖γ s‖)
      have hd1 : 2 * ‖γ s‖ ^ 2 * |deriv w.μ (‖γ s‖ ^ 2)| ≤ (1 + θHi) * w.μ (‖γ s‖ ^ 2) := by
        have hhd := w.hμ_deriv (‖γ s‖ ^ 2) (sq_nonneg _)
        have hlo1 : -((1 + θHi) * w.μ (‖γ s‖ ^ 2)) ≤ 2 * ‖γ s‖ ^ 2 * deriv w.μ (‖γ s‖ ^ 2) := by
          have : -((1 + θHi) * w.μ (‖γ s‖ ^ 2)) ≤ -w.θLo * w.μ (‖γ s‖ ^ 2) := by
            have : w.θLo ≤ 1 + θHi := by linarith only [hwLo, hθLo, hθHi]
            nlinarith only [this, hμ_ρ]
          exact this.trans hhd.1
        have hhi1 : 2 * ‖γ s‖ ^ 2 * deriv w.μ (‖γ s‖ ^ 2) ≤ (1 + θHi) * w.μ (‖γ s‖ ^ 2) :=
          hhd.2.trans (mul_le_mul_of_nonneg_right (by linarith only [hwHi]) hμ_ρ)
        rw [← abs_of_nonneg (by positivity : 0 ≤ 2 * ‖γ s‖ ^ 2), ← abs_mul]
        exact abs_le.mpr ⟨hlo1, hhi1⟩
      have hd1' : 2 * |deriv w.μ (‖γ s‖ ^ 2)| ≤ (1 + θHi) * w.μ (‖γ s‖ ^ 2) / ‖γ s‖ ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hρ_pos)]
        linarith only [hd1]
      have hd2' : 4 * |deriv (deriv w.μ) (‖γ s‖ ^ 2)| ≤
          4 * C₂ * w.μ (‖γ s‖ ^ 2) / ‖γ s‖ ^ 4 := by
        have h2 := hμ₂ (‖γ s‖ ^ 2) (sq_nonneg _)
        rw [le_div_iff₀ (pow_pos hρ_pos 4)]
        have hp4 : (‖γ s‖ ^ 2) ^ 2 = ‖γ s‖ ^ 4 := by ring
        rw [hp4] at h2
        linarith only [h2]
      have hgd : |⟪γ s, d⟫_ℝ| ≤ ‖γ s‖ * ‖d‖ := abs_real_inner_le_norm _ _
      have hηd : |⟪η, d⟫_ℝ| ≤ ‖η‖ * ‖d‖ := abs_real_inner_le_norm _ _
      have hηg : |⟪η, γ s⟫_ℝ| ≤ ‖η‖ * ‖γ s‖ := abs_real_inner_le_norm _ _
      have ht1 : |4 * deriv w.μ (‖γ s‖ ^ 2) * ⟪γ s, d⟫_ℝ * ⟪η, d⟫_ℝ| ≤
          2 * (1 + θHi) * (w.μ (‖γ s‖ ^ 2) / ‖γ s‖) * ‖d‖ ^ 2 * ‖η‖ := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        calc 4 * |deriv w.μ (‖γ s‖ ^ 2)| * |⟪γ s, d⟫_ℝ| * |⟪η, d⟫_ℝ|
            = 2 * (2 * |deriv w.μ (‖γ s‖ ^ 2)|) * |⟪γ s, d⟫_ℝ| * |⟪η, d⟫_ℝ| := by ring
          _ ≤ 2 * ((1 + θHi) * w.μ (‖γ s‖ ^ 2) / ‖γ s‖ ^ 2) * (‖γ s‖ * ‖d‖) * (‖η‖ * ‖d‖) := by
              gcongr
          _ = 2 * (1 + θHi) * (w.μ (‖γ s‖ ^ 2) / ‖γ s‖) * ‖d‖ ^ 2 * ‖η‖ := by
              field_simp [hρ_pos.ne']
      have ht2 : |4 * deriv (deriv w.μ) (‖γ s‖ ^ 2) * ⟪γ s, d⟫_ℝ ^ 2 * ⟪η, γ s⟫_ℝ| ≤
          4 * C₂ * (w.μ (‖γ s‖ ^ 2) / ‖γ s‖) * ‖d‖ ^ 2 * ‖η‖ := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow]
        have hgd2 : |⟪γ s, d⟫_ℝ| ^ 2 ≤ (‖γ s‖ * ‖d‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hgd 2
        calc 4 * |deriv (deriv w.μ) (‖γ s‖ ^ 2)| * |⟪γ s, d⟫_ℝ| ^ 2 * |⟪η, γ s⟫_ℝ|
            ≤ (4 * C₂ * w.μ (‖γ s‖ ^ 2) / ‖γ s‖ ^ 4) * (‖γ s‖ * ‖d‖) ^ 2 * (‖η‖ * ‖γ s‖) := by
              gcongr
          _ = 4 * C₂ * (w.μ (‖γ s‖ ^ 2) / ‖γ s‖) * ‖d‖ ^ 2 * ‖η‖ := by
              field_simp [hρ_pos.ne']
      have ht3 : |2 * deriv w.μ (‖γ s‖ ^ 2) * ‖d‖ ^ 2 * ⟪η, γ s⟫_ℝ| ≤
          (1 + θHi) * (w.μ (‖γ s‖ ^ 2) / ‖γ s‖) * ‖d‖ ^ 2 * ‖η‖ := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (sq_nonneg ‖d‖)]
        calc 2 * |deriv w.μ (‖γ s‖ ^ 2)| * ‖d‖ ^ 2 * |⟪η, γ s⟫_ℝ|
            ≤ ((1 + θHi) * w.μ (‖γ s‖ ^ 2) / ‖γ s‖ ^ 2) * ‖d‖ ^ 2 * (‖η‖ * ‖γ s‖) := by
              gcongr
          _ = (1 + θHi) * (w.μ (‖γ s‖ ^ 2) / ‖γ s‖) * ‖d‖ ^ 2 * ‖η‖ := by
              field_simp [hρ_pos.ne']
      have hsum : |f' s| ≤
          (3 * (1 + θHi) + 4 * C₂) * (w.μ (‖γ s‖ ^ 2) / ‖γ s‖) * ‖d‖ ^ 2 * ‖η‖ := by
        have htri : |f' s| ≤
            |4 * deriv w.μ (‖γ s‖ ^ 2) * ⟪γ s, d⟫_ℝ * ⟪η, d⟫_ℝ| +
            |4 * deriv (deriv w.μ) (‖γ s‖ ^ 2) * ⟪γ s, d⟫_ℝ ^ 2 * ⟪η, γ s⟫_ℝ| +
            |2 * deriv w.μ (‖γ s‖ ^ 2) * ‖d‖ ^ 2 * ⟪η, γ s⟫_ℝ| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        linarith only [htri, ht1, ht2, ht3]
      have hμ_ratio : w.μ (‖γ s‖ ^ 2) / ‖γ s‖ ≤ (2 / c₀) * (2 / c₀) ^ θLo * (w.μ (M ^ 2) / M) := by
        have h1 := μ_le_ratio_rpow hθLo0 w hwLo hρ_pos hρ_hi
        have hdivM : M / ‖γ s‖ ≤ 2 / c₀ := by
          rw [div_le_div_iff₀ hρ_pos hc₀]; linarith only [hρ_lo]
        have hpow : (M / ‖γ s‖) ^ θLo ≤ (2 / c₀) ^ θLo :=
          Real.rpow_le_rpow (div_nonneg hM.le hρ_pos.le) hdivM hθLo0
        have hμ_le : w.μ (‖γ s‖ ^ 2) ≤ (2 / c₀) ^ θLo * w.μ (M ^ 2) :=
          h1.trans (mul_le_mul_of_nonneg_right hpow hμM.le)
        have hinv : 1 / ‖γ s‖ ≤ (2 / c₀) / M := by
          rw [div_le_div_iff₀ hρ_pos hM, one_mul, div_mul_eq_mul_div, le_div_iff₀ hc₀]
          nlinarith only [hρ_lo]
        calc w.μ (‖γ s‖ ^ 2) / ‖γ s‖
            = w.μ (‖γ s‖ ^ 2) * (1 / ‖γ s‖) := by ring
          _ ≤ ((2 / c₀) ^ θLo * w.μ (M ^ 2)) * ((2 / c₀) / M) :=
              mul_le_mul hμ_le hinv (by positivity) (by positivity)
          _ = (2 / c₀) * (2 / c₀) ^ θLo * (w.μ (M ^ 2) / M) := by ring
      have hcoeff_le : 3 * (1 + θHi) + 4 * C₂ ≤ (1 + θHi) * (2 / (1 - θLo) + 4) + 4 * C₂ := by
        have hpos2 : 0 ≤ 2 / (1 - θLo) := by positivity
        nlinarith only [hpos2, hθHi]
      calc |f' s|
          ≤ (3 * (1 + θHi) + 4 * C₂) * (w.μ (‖γ s‖ ^ 2) / ‖γ s‖) * ‖d‖ ^ 2 * ‖η‖ := hsum
        _ ≤ ((1 + θHi) * (2 / (1 - θLo) + 4) + 4 * C₂) *
              ((2 / c₀) * (2 / c₀) ^ θLo * (w.μ (M ^ 2) / M)) * ‖d‖ ^ 2 * ‖η‖ := by
            gcongr
        _ = Ctot * (w.μ (M ^ 2) / M) * ‖d‖ ^ 2 * ‖η‖ := by dsimp only [Ctot]; ring
    have hftc_sub : ∀ t ∈ Icc (0 : ℝ) 1,
        |f t - f 0| ≤ Ctot * (w.μ (M ^ 2) / M) * ‖d‖ ^ 2 * ‖η‖ := fun t ht ↦ by
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hf_deriv s)
        (hf'_cont.intervalIntegrable 0 t)]
      calc |∫ s in (0 : ℝ)..t, f' s|
          ≤ ∫ s in (0 : ℝ)..t, |f' s| := intervalIntegral.abs_integral_le_integral_abs ht.1
        _ ≤ ∫ _ in (0 : ℝ)..t, Ctot * (w.μ (M ^ 2) / M) * ‖d‖ ^ 2 * ‖η‖ :=
            intervalIntegral.integral_mono_on ht.1 (hf'_cont.abs.intervalIntegrable 0 t)
              intervalIntegrable_const fun s hs ↦ hf'_bound s ⟨hs.1, hs.2.trans ht.2⟩
        _ = t * (Ctot * (w.μ (M ^ 2) / M) * ‖d‖ ^ 2 * ‖η‖) := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        _ ≤ 1 * (Ctot * (w.μ (M ^ 2) / M) * ‖d‖ ^ 2 * ‖η‖) :=
            mul_le_mul_of_nonneg_right ht.2 (by positivity)
        _ = Ctot * (w.μ (M ^ 2) / M) * ‖d‖ ^ 2 * ‖η‖ := one_mul _
    have hf_cont : Continuous f := by
      have hγc : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
      have hcd := w.contDiff_matrixBilinearForm_diffMatrix.continuous.comp hγc
      have hmat : Continuous (fun s : ℝ ↦ matrixBilinearForm (w.diffMatrix (γ s)) η d) :=
        (hcd.clm_apply continuous_const).clm_apply continuous_const
      simpa only [f, w.matrixBilinearForm_diffMatrix] using hmat
    have hinner_eq : ⟪η, R⟫_ℝ = ∫ t in (0 : ℝ)..1, (f t - f 0) := by
      have h0 : f 0 = ⟪η, w.fluxDeriv ξ₀ d⟫_ℝ := by simp [f, γ]
      rw [intervalIntegral.integral_sub (hf_cont.intervalIntegrable 0 1) intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, one_smul, h0,
        ← w.matrixBilinearForm_avgFluxMatrix, w.matrixBilinearForm_avgFluxMatrix_sub,
        inner_sub_right]
    rw [hinner_eq]
    calc |∫ t in (0 : ℝ)..1, (f t - f 0)|
        ≤ ∫ t in (0 : ℝ)..1, |f t - f 0| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ _ in (0 : ℝ)..1, Ctot * (w.μ (M ^ 2) / M) * ‖d‖ ^ 2 * ‖η‖ :=
          intervalIntegral.integral_mono_on zero_le_one
            ((hf_cont.sub continuous_const).abs.intervalIntegrable 0 1)
            intervalIntegrable_const hftc_sub
      _ = Ctot * (w.μ (M ^ 2) / M) * ‖d‖ ^ 2 * ‖η‖ := by
          rw [intervalIntegral.integral_const]; simp
  · push Not at hnear
    have h1 : ‖w.flux ξ - w.flux ξ₀‖ ≤
        ((1 + θHi) * (2 / c₀) ^ θLo * (2 / (1 - θLo))) * w.μ (M ^ 2) * ‖d‖ := by
      refine norm_le_of_forall_inner_le (by positivity) fun η ↦ ?_
      have huell := w.uniformlyEllipticOn_avgFluxMatrix hθLo0 hθLo hθHi hc₀ hc₀_le hwLo hwHi
        hM hξ₀_ge hξ₀_le (S := {ξ}) (g := id) fun x hx ↦ by
          rw [mem_singleton_iff.mp hx]; exact hξ_le
      have hup := huell.upper_bound (mem_singleton ξ) η d
      rw [← matrixBilinearForm_apply, id_eq, w.matrixBilinearForm_avgFluxMatrix_sub] at hup
      simpa only [mul_assoc, mul_left_comm ‖η‖, mul_comm ‖η‖] using hup
    have h2 : ‖w.fluxDeriv ξ₀ d‖ ≤ (1 + θHi) * (2 / c₀) ^ θLo * w.μ (M ^ 2) * ‖d‖ := by
      have hop := (w.fluxDeriv ξ₀).le_opNorm d
      have hle1 := w.opNorm_fluxDeriv_le ξ₀
      have hξ₀_pos : 0 < ‖ξ₀‖ := lt_of_lt_of_le (mul_pos hc₀ hM) hξ₀_ge
      have hμ_le := μ_le_ratio_rpow hθLo0 w hwLo hξ₀_pos hξ₀_le
      have hdiv : M / ‖ξ₀‖ ≤ 2 / c₀ := by
        rw [div_le_div_iff₀ hξ₀_pos hc₀]
        nlinarith only [hξ₀_ge, hc₀, hM]
      have hpow : (M / ‖ξ₀‖) ^ θLo ≤ (2 / c₀) ^ θLo :=
        Real.rpow_le_rpow (div_nonneg hM.le hξ₀_pos.le) hdiv hθLo0
      have hμ_le' : w.μ (‖ξ₀‖ ^ 2) ≤ (2 / c₀) ^ θLo * w.μ (M ^ 2) :=
        hμ_le.trans (mul_le_mul_of_nonneg_right hpow hμM.le)
      calc ‖w.fluxDeriv ξ₀ d‖
          ≤ ‖w.fluxDeriv ξ₀‖ * ‖d‖ := hop
        _ ≤ ((1 + w.θHi) * w.μ (‖ξ₀‖ ^ 2)) * ‖d‖ :=
            mul_le_mul_of_nonneg_right hle1 (norm_nonneg d)
        _ ≤ ((1 + θHi) * ((2 / c₀) ^ θLo * w.μ (M ^ 2))) * ‖d‖ := by
            gcongr; exact w.μ_nonneg (sq_nonneg _)
        _ = (1 + θHi) * (2 / c₀) ^ θLo * w.μ (M ^ 2) * ‖d‖ := by ring
    have hR_le : ‖R‖ ≤ (1 + θHi) * (2 / c₀) ^ θLo * (2 / (1 - θLo) + 1) * w.μ (M ^ 2) * ‖d‖ := by
      calc ‖R‖ ≤ ‖w.flux ξ - w.flux ξ₀‖ + ‖w.fluxDeriv ξ₀ d‖ := norm_sub_le _ _
        _ ≤ ((1 + θHi) * (2 / c₀) ^ θLo * (2 / (1 - θLo))) * w.μ (M ^ 2) * ‖d‖ +
              (1 + θHi) * (2 / c₀) ^ θLo * w.μ (M ^ 2) * ‖d‖ := add_le_add h1 h2
        _ = (1 + θHi) * (2 / c₀) ^ θLo * (2 / (1 - θLo) + 1) * w.μ (M ^ 2) * ‖d‖ := by ring
    have hscale : 1 ≤ (2 / c₀) * (‖d‖ / M) := by
      rw [div_mul_div_comm, one_le_div (mul_pos hc₀ hM)]
      linarith only [hnear]
    have hcoeff_le : (1 + θHi) * (2 / (1 - θLo) + 1) ≤
        (1 + θHi) * (2 / (1 - θLo) + 4) + 4 * C₂ := by nlinarith only [hθHi, hC₂]
    calc ‖R‖
        ≤ (1 + θHi) * (2 / c₀) ^ θLo * (2 / (1 - θLo) + 1) * w.μ (M ^ 2) * ‖d‖ := hR_le
      _ ≤ (1 + θHi) * (2 / c₀) ^ θLo * (2 / (1 - θLo) + 1) * w.μ (M ^ 2) * ‖d‖ *
            ((2 / c₀) * (‖d‖ / M)) := le_mul_of_one_le_right (by positivity) hscale
      _ = (2 / c₀) * (2 / c₀) ^ θLo * ((1 + θHi) * (2 / (1 - θLo) + 1)) *
            (w.μ (M ^ 2) / M) * ‖d‖ ^ 2 := by ring
      _ ≤ Ctot * (w.μ (M ^ 2) / M) * ‖d‖ ^ 2 := by dsimp only [Ctot]; gcongr

end FluxLinearization

end TauCeti.PDE

end
