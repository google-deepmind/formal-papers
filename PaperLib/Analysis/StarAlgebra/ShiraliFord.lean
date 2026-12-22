/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StarAlgebra.AutomaticInvolution

import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Shirali–Ford Theorem, Spectral Order, and Pták `C⋆`-Seminorm

This module develops the unconditional spectral and order theory of unital complex Hermitian
Banach `⋆`-algebras **without** assuming continuity of the involution (`[ContinuousStar A]`):

1. **Shirali–Ford theorem and Pták `C⋆`-seminorm**
   (`StarAlgebra.IsHermitianStarAlgebra.toIsSymmetricStarAlgebra`,
   `StarAlgebra.IsHermitianStarAlgebra.add_mem_spectralNonnegCone`,
   `StarAlgebra.IsHermitianStarAlgebra.star_mul_self_mem_spectralNonnegCone`,
   `StarAlgebra.IsHermitianStarAlgebra.ptakRadius_mul_le`,
   `StarAlgebra.IsHermitianStarAlgebra.ptakRadius_add_le`,
   `StarAlgebra.IsHermitianStarAlgebra.ptakCStarSeminorm`): via the self-adjoint product spectral
   radius inequality `ρ(a * b) ≤ ρ(a) * ρ(b)`, Cayley transform sum invertibility, and Shirali–Ford
   polynomial spectral domination, every unital Hermitian Banach `⋆`-algebra is symmetric without
   continuity of `star`.
2. **Strictly positive cone and spectral partial order**
   (`StarAlgebra.spectralPosCone`, `StarAlgebra.spectralLe`, `StarAlgebra.spectralLt`,
   `StarAlgebra.star_mul_conjugate_mem_spectralNonnegCone`,
   `StarAlgebra.gelfandRadius_le_of_spectralLe`, `StarAlgebra.spectralRadius_le_of_spectralLe`):
   strict positivity, congruence invariance of `spectralNonnegCone A`, and spectral order
   monotonicity.

## References

* Rudi Brits, Muhammad Hassen, Cheick Toure, *The Multiplicative Kowalski-Slodkowski Theorem for
  Hermitian Algebras*, arXiv:2509.03663 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped ENNReal NNReal

namespace StarAlgebra

namespace IsHermitianStarAlgebra

section UnconditionalPtakAndShiraliFord

variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  [StarModule ℂ A] [IsHermitianStarAlgebra A]

private lemma spectralRadius_sq_le_star_mul_self (x : A) :
    spectralRadius ℂ x ^ 2 ≤ spectralRadius ℂ (star x * x) := by
  rw [← ennreal_ofReal_sq_ptakRadius, ENNReal.ofReal_pow (ptakRadius_nonneg x) 2]
  exact pow_le_pow_left (spectralRadius_le_ofReal_ptakRadius x) 2

omit [StarRing A] [CompleteSpace A] [StarModule ℂ A] [IsHermitianStarAlgebra A] in
private lemma spectralRadius_mul_comm (u v : A) :
    spectralRadius ℂ (u * v) = spectralRadius ℂ (v * u) := by
  simp only [spectralRadius, quasispectrum.mul_comm u v]

private lemma gelfandRadius_mul_le_of_isSelfAdjoint {a b : A} (ha : IsSelfAdjoint a)
    (hb : IsSelfAdjoint b) : gelfandRadius (a * b) ≤ gelfandRadius a * gelfandRadius b := by
  have hpow : ∀ n : ℕ,
      spectralRadius ℂ (a * b) ^ (2 ^ n) ≤ spectralRadius ℂ (a ^ (2 ^ n) * b ^ (2 ^ n)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have ha_pow : IsSelfAdjoint (a ^ (2 ^ n)) := ha.pow (2 ^ n)
      have hb_pow : IsSelfAdjoint (b ^ (2 ^ n)) := hb.pow (2 ^ n)
      have hsq : spectralRadius ℂ (a ^ (2 ^ n) * b ^ (2 ^ n)) ^ 2 ≤
          spectralRadius ℂ (a ^ (2 ^ (n + 1)) * b ^ (2 ^ (n + 1))) := by
        calc spectralRadius ℂ (a ^ (2 ^ n) * b ^ (2 ^ n)) ^ 2
            ≤ spectralRadius ℂ (star (a ^ (2 ^ n) * b ^ (2 ^ n)) *
                (a ^ (2 ^ n) * b ^ (2 ^ n))) := spectralRadius_sq_le_star_mul_self _
          _ = spectralRadius ℂ (b ^ (2 ^ n) * (a ^ (2 ^ n) * (a ^ (2 ^ n) * b ^ (2 ^ n)))) := by
                rw [star_mul, ha_pow.star_eq, hb_pow.star_eq, mul_assoc (b ^ (2 ^ n))]
          _ = spectralRadius ℂ (a ^ (2 ^ n) * (a ^ (2 ^ n) * b ^ (2 ^ n)) * b ^ (2 ^ n)) := by
                rw [spectralRadius_mul_comm (b ^ (2 ^ n))]
          _ = spectralRadius ℂ (a ^ (2 ^ (n + 1)) * b ^ (2 ^ (n + 1))) := by
                have hid : a ^ (2 ^ n) * (a ^ (2 ^ n) * b ^ (2 ^ n)) * b ^ (2 ^ n) =
                    a ^ (2 ^ (n + 1)) * b ^ (2 ^ (n + 1)) := by
                  calc a ^ (2 ^ n) * (a ^ (2 ^ n) * b ^ (2 ^ n)) * b ^ (2 ^ n)
                      = (a ^ (2 ^ n) * a ^ (2 ^ n)) * (b ^ (2 ^ n) * b ^ (2 ^ n)) := by
                          simp only [mul_assoc]
                    _ = a ^ (2 ^ (n + 1)) * b ^ (2 ^ (n + 1)) := by
                          rw [← sq, ← sq, ← pow_mul, ← pow_mul, mul_comm (2 ^ n) 2, ← pow_succ']
                rw [hid]
      rw [pow_succ, pow_mul]
      exact (pow_le_pow_left ih 2).trans hsq
  have hbound : ∀ n : ℕ,
      gelfandRadius (a * b) ≤
        ‖a ^ (2 ^ n)‖ ^ (((2 ^ n : ℕ) : ℝ)⁻¹) * ‖b ^ (2 ^ n)‖ ^ (((2 ^ n : ℕ) : ℝ)⁻¹) := by
    intro n
    set m : ℕ := 2 ^ n
    have hm_pos : (0 : ℝ) < ((m : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos two_pos n)
    have hr : spectralRadius ℂ (a ^ m * b ^ m) ≤ ENNReal.ofReal (‖a ^ m‖ * ‖b ^ m‖) :=
      (spectralRadius_le_eNorm (𝕜 := ℂ) (a ^ m * b ^ m)).trans <| by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (norm_mul_le _ _)
    have hle_m : gelfandRadius (a * b) ^ m ≤ ‖a ^ m‖ * ‖b ^ m‖ := by
      have h1 := (hpow n).trans hr
      rw [spectrum.spectralRadius_eq_gelfandRadius,
        ← ENNReal.ofReal_pow (gelfandRadius_nonneg (a * b)) m,
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at h1
      exact h1
    calc gelfandRadius (a * b)
        = (gelfandRadius (a * b) ^ m) ^ (((m : ℕ) : ℝ)⁻¹) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (gelfandRadius_nonneg _),
              mul_inv_cancel₀ hm_pos.ne', Real.rpow_one]
      _ ≤ (‖a ^ m‖ * ‖b ^ m‖) ^ (((m : ℕ) : ℝ)⁻¹) :=
            Real.rpow_le_rpow (pow_nonneg (gelfandRadius_nonneg _) m) hle_m
              (inv_nonneg.mpr hm_pos.le)
      _ = ‖a ^ m‖ ^ (((m : ℕ) : ℝ)⁻¹) * ‖b ^ m‖ ^ (((m : ℕ) : ℝ)⁻¹) :=
            Real.mul_rpow (norm_nonneg _) (norm_nonneg _)
  have h2n : Tendsto (fun n : ℕ ↦ (2 ^ n : ℕ)) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hta : Tendsto (fun n : ℕ ↦ ‖a ^ (2 ^ n)‖ ^ (((2 ^ n : ℕ) : ℝ)⁻¹)) atTop
      (𝓝 (gelfandRadius a)) := by
    have hcomp := (tendsto_gelfandRadius a).comp h2n
    simpa only [Function.comp_def, one_div] using hcomp
  have htb : Tendsto (fun n : ℕ ↦ ‖b ^ (2 ^ n)‖ ^ (((2 ^ n : ℕ) : ℝ)⁻¹)) atTop
      (𝓝 (gelfandRadius b)) := by
    have hcomp := (tendsto_gelfandRadius b).comp h2n
    simpa only [Function.comp_def, one_div] using hcomp
  exact le_of_tendsto_of_tendsto tendsto_const_nhds (hta.mul htb) (.of_forall hbound)

/-- **Self-adjoint product spectral radius inequality**: for any two self-adjoint elements `a, b` of
a unital Hermitian complex Banach `⋆`-algebra, `spectralRadius ℂ (a * b) ≤
spectralRadius ℂ a * spectralRadius ℂ b`. -/
theorem spectralRadius_mul_le_of_isSelfAdjoint {a b : A} (ha : IsSelfAdjoint a)
    (hb : IsSelfAdjoint b) :
    spectralRadius ℂ (a * b) ≤ spectralRadius ℂ a * spectralRadius ℂ b := by
  simp only [spectrum.spectralRadius_eq_gelfandRadius,
    ← ENNReal.ofReal_mul (gelfandRadius_nonneg a)]
  exact ENNReal.ofReal_le_ofReal (gelfandRadius_mul_le_of_isSelfAdjoint ha hb)

omit [StarModule ℂ A] [IsHermitianStarAlgebra A] in
private lemma cayley_isUnit_and_spectralRadius_lt_one {h : A} (hh : IsSelfAdjoint h)
    (hpos : ∀ z ∈ spectrum ℂ h, z.im = 0 ∧ 0 < z.re) :
    ∃ v : Aˣ, (v : A) = h + 1 ∧ IsSelfAdjoint ((h - 1) * (↑v⁻¹ : A)) ∧
      spectralRadius ℂ ((h - 1) * (↑v⁻¹ : A)) < 1 := by
  have hneg1 : (-1 : ℂ) ∉ spectrum ℂ h := fun hm ↦ by
    have hre := (hpos (-1) hm).2
    simp only [Complex.neg_re, Complex.one_re, Left.neg_pos_iff] at hre
    linarith
  rw [spectrum.mem_iff, not_not, map_neg, map_one] at hneg1
  have hunit_add : IsUnit (h + 1) := by
    have heq : h + 1 = -(-1 - h) := by abel
    exact heq ▸ hneg1.neg
  obtain ⟨v, hv⟩ := hunit_add
  have hv_inv_sa : IsSelfAdjoint (↑v⁻¹ : A) := by
    rw [← Ring.inverse_unit]
    exact (hv.symm ▸ hh.add (.one A)).ringInverse
  have hcomm : Commute (h - 1) (↑v⁻¹ : A) := by
    refine Commute.units_inv_right ?_
    rw [hv]
    exact (Commute.refl h).sub_left (Commute.one_left h) |>.add_right
      ((Commute.one_right h).sub_left (Commute.refl 1))
  set u : A := (h - 1) * (↑v⁻¹ : A)
  have hu_sa : IsSelfAdjoint u := by
    change star ((h - 1) * (↑v⁻¹ : A)) = (h - 1) * (↑v⁻¹ : A)
    rw [star_mul, (hh.sub (.one A)).star_eq, hv_inv_sa.star_eq, hcomm.symm.eq]
  refine ⟨v, hv, hu_sa, ?_⟩
  by_cases hnt : Nontrivial A
  · refine spectrum.spectralRadius_lt_of_forall_lt u fun μ hμ ↦ ?_
    have hμ_ne_one : μ ≠ 1 := by
      rintro rfl
      rw [spectrum.mem_iff, map_one] at hμ
      have hid : (1 : A) - u = (2 : ℂ) • (↑v⁻¹ : A) := by
        have h21 : (v : A) - (h - 1) = (2 : ℂ) • (1 : A) := by
          rw [hv, show (2 : ℂ) = 1 + 1 from one_add_one_eq_two.symm, add_smul, one_smul]; abel
        calc (1 : A) - (h - 1) * (↑v⁻¹ : A)
            = (v : A) * (↑v⁻¹ : A) - (h - 1) * (↑v⁻¹ : A) := by rw [Units.mul_inv]
          _ = ((v : A) - (h - 1)) * (↑v⁻¹ : A) := by rw [← sub_mul]
          _ = (2 : ℂ) • (↑v⁻¹ : A) := by rw [h21, smul_mul_assoc, one_mul]
      exact hμ (hid ▸ (v⁻¹.isUnit.smul (Units.mk0 (2 : ℂ) two_ne_zero)))
    have hμ1_ne : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ_ne_one
    set w : ℂ := -(μ + 1) / (μ - 1)
    have hw_mem : w ∈ spectrum ℂ h := by
      rw [spectrum.mem_iff]
      intro hhw
      rw [spectrum.mem_iff] at hμ
      have h1mμ_ne : 1 - μ ≠ 0 := sub_ne_zero.mpr hμ_ne_one.symm
      have hid : algebraMap ℂ A μ - u =
          ((1 - μ) • (algebraMap ℂ A w - h)) * (↑v⁻¹ : A) := by
        have hmw : (1 - μ) * w = μ + 1 := by
          calc (1 - μ) * (-(μ + 1) / (μ - 1))
              = -((μ - 1) * (-(μ + 1) / (μ - 1))) := by ring
            _ = -(-(μ + 1)) := by rw [mul_div_cancel₀ _ hμ1_ne]
            _ = μ + 1 := neg_neg _
        have h1 : (algebraMap ℂ A μ - u) * (v : A) = (1 - μ) • (algebraMap ℂ A w - h) := by
          change (algebraMap ℂ A μ - (h - 1) * (↑v⁻¹ : A)) * (v : A) =
            (1 - μ) • (algebraMap ℂ A w - h)
          rw [sub_mul, mul_assoc (h - 1), Units.inv_mul, mul_one, hv,
            Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
          simp only [Algebra.algebraMap_eq_smul_one, smul_add, smul_sub, smul_smul, hmw]
          rw [← one_smul ℂ (1 : A)]
          module
        calc algebraMap ℂ A μ - u
            = ((algebraMap ℂ A μ - u) * (v : A)) * (↑v⁻¹ : A) := by
                rw [mul_assoc, Units.mul_inv, mul_one]
          _ = ((1 - μ) • (algebraMap ℂ A w - h)) * (↑v⁻¹ : A) := by rw [h1]
      exact hμ (hid ▸ ((hhw.smul (Units.mk0 (1 - μ) h1mμ_ne)).mul v⁻¹.isUnit))
    obtain ⟨hw_im, hw_pos⟩ := hpos w hw_mem
    set t : ℝ := w.re
    have hw_eq : w = (t : ℂ) := Complex.ext rfl (by simpa using hw_im)
    have hμ_eq : μ = (((t - 1) / (t + 1) : ℝ) : ℂ) := by
      have h1 : w * (μ - 1) = -(μ + 1) := div_mul_cancel₀ _ hμ1_ne
      have h2 : (w + 1) * μ = w - 1 := by
        calc (w + 1) * μ = w * (μ - 1) + μ + w := by ring
          _ = -(μ + 1) + μ + w := by rw [h1]
          _ = w - 1 := by ring
      rw [hw_eq, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_sub] at h2
      have hdiv : μ = ((t - 1 : ℝ) : ℂ) / ((t + 1 : ℝ) : ℂ) :=
        eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr (by linarith))
          (by simpa only [mul_comm] using h2)
      rwa [Complex.ofReal_div]
    rw [eNorm_lt_coe, ← NNReal.coe_lt_coe, NNReal.coe_one, coe_nnNorm, hμ_eq, Complex.norm_real,
      Real.norm_eq_abs, abs_div, div_lt_one (abs_pos.mpr (by linarith)),
      abs_of_pos (by linarith : 0 < t + 1), abs_lt]
    exact ⟨by linarith, by linarith⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    rw [Subsingleton.elim ((h - 1) * (↑v⁻¹ : A)) 0, spectralRadius_zero]
    norm_num

/-- **Cayley transform sum invertibility**: if `h₁, h₂` are self-adjoint elements of a unital
Hermitian complex Banach `⋆`-algebra whose spectra lie in `(0, ∞)`, then `h₁ + h₂` is a unit. -/
theorem isUnit_add_of_isSelfAdjoint_of_spectrum_pos {h₁ h₂ : A} (hh₁ : IsSelfAdjoint h₁)
    (hpos₁ : ∀ z ∈ spectrum ℂ h₁, z.im = 0 ∧ 0 < z.re) (hh₂ : IsSelfAdjoint h₂)
    (hpos₂ : ∀ z ∈ spectrum ℂ h₂, z.im = 0 ∧ 0 < z.re) : IsUnit (h₁ + h₂) := by
  obtain ⟨v₁, hv₁, hu₁_sa, hu₁_rad⟩ := cayley_isUnit_and_spectralRadius_lt_one hh₁ hpos₁
  obtain ⟨v₂, hv₂, hu₂_sa, hu₂_rad⟩ := cayley_isUnit_and_spectralRadius_lt_one hh₂ hpos₂
  set u₁ : A := (h₁ - 1) * (↑v₁⁻¹ : A)
  set u₂ : A := (h₂ - 1) * (↑v₂⁻¹ : A)
  have hrad_prod : spectralRadius ℂ (u₁ * u₂) < 1 := by
    refine (spectralRadius_mul_le_of_isSelfAdjoint hu₁_sa hu₂_sa).trans_lt ?_
    simpa only [mul_one] using ENNReal.mul_lt_mul hu₁_rad hu₂_rad
  have hunit_mid : IsUnit (1 - u₁ * u₂) := by
    simpa using isUnit_one_sub_smul_of_lt_inv_spectralRadius (𝕜 := ℂ) (a := u₁ * u₂) (z := 1)
      (by simpa)
  have hid : (↑v₁⁻¹ : A) * (h₁ + h₂) * (↑v₂⁻¹ : A) = (2⁻¹ : ℂ) • (1 - u₁ * u₂) := by
    have h2_eq : (2 : ℂ) = 1 + 1 := one_add_one_eq_two.symm
    have h1m_u₁ : 1 - u₁ = (2 : ℂ) • (↑v₁⁻¹ : A) := by
      have h21 : (v₁ : A) - (h₁ - 1) = (2 : ℂ) • (1 : A) := by
        rw [hv₁, h2_eq, add_smul, one_smul]; abel
      calc (1 : A) - (h₁ - 1) * (↑v₁⁻¹ : A)
          = (v₁ : A) * (↑v₁⁻¹ : A) - (h₁ - 1) * (↑v₁⁻¹ : A) := by rw [Units.mul_inv]
        _ = ((v₁ : A) - (h₁ - 1)) * (↑v₁⁻¹ : A) := by rw [← sub_mul]
        _ = (2 : ℂ) • (↑v₁⁻¹ : A) := by rw [h21, smul_mul_assoc, one_mul]
    have h1p_u₁ : 1 + u₁ = (2 : ℂ) • ((↑v₁⁻¹ : A) * h₁) := by
      have hcomm1 : Commute h₁ (↑v₁⁻¹ : A) := by
        refine Commute.units_inv_right ?_
        rw [hv₁]
        exact Commute.add_right (Commute.refl h₁) (Commute.one_right h₁)
      have h21 : (v₁ : A) + (h₁ - 1) = (2 : ℂ) • h₁ := by
        rw [hv₁, h2_eq, add_smul, one_smul]; abel
      calc (1 : A) + (h₁ - 1) * (↑v₁⁻¹ : A)
          = (v₁ : A) * (↑v₁⁻¹ : A) + (h₁ - 1) * (↑v₁⁻¹ : A) := by rw [Units.mul_inv]
        _ = ((v₁ : A) + (h₁ - 1)) * (↑v₁⁻¹ : A) := by rw [← add_mul]
        _ = ((2 : ℂ) • h₁) * (↑v₁⁻¹ : A) := by rw [h21]
        _ = (2 : ℂ) • ((↑v₁⁻¹ : A) * h₁) := by rw [smul_mul_assoc, hcomm1.eq]
    have h1m_u₂ : 1 - u₂ = (2 : ℂ) • (↑v₂⁻¹ : A) := by
      have h21 : (v₂ : A) - (h₂ - 1) = (2 : ℂ) • (1 : A) := by
        rw [hv₂, h2_eq, add_smul, one_smul]; abel
      calc (1 : A) - (h₂ - 1) * (↑v₂⁻¹ : A)
          = (v₂ : A) * (↑v₂⁻¹ : A) - (h₂ - 1) * (↑v₂⁻¹ : A) := by rw [Units.mul_inv]
        _ = ((v₂ : A) - (h₂ - 1)) * (↑v₂⁻¹ : A) := by rw [← sub_mul]
        _ = (2 : ℂ) • (↑v₂⁻¹ : A) := by rw [h21, smul_mul_assoc, one_mul]
    have h1p_u₂ : 1 + u₂ = (2 : ℂ) • (h₂ * (↑v₂⁻¹ : A)) := by
      have h21 : (v₂ : A) + (h₂ - 1) = (2 : ℂ) • h₂ := by
        rw [hv₂, h2_eq, add_smul, one_smul]; abel
      calc (1 : A) + (h₂ - 1) * (↑v₂⁻¹ : A)
          = (v₂ : A) * (↑v₂⁻¹ : A) + (h₂ - 1) * (↑v₂⁻¹ : A) := by rw [Units.mul_inv]
        _ = ((v₂ : A) + (h₂ - 1)) * (↑v₂⁻¹ : A) := by rw [← add_mul]
        _ = ((2 : ℂ) • h₂) * (↑v₂⁻¹ : A) := by rw [h21]
        _ = (2 : ℂ) • (h₂ * (↑v₂⁻¹ : A)) := by rw [smul_mul_assoc]
    have hcombine : (1 + u₁) * (1 - u₂) + (1 - u₁) * (1 + u₂) = (2 : ℂ) • (1 - u₁ * u₂) := by
      rw [Algebra.smul_def, map_ofNat]
      noncomm_ring
    have hprod_expand : (1 + u₁) * (1 - u₂) + (1 - u₁) * (1 + u₂) =
        (4 : ℂ) • ((↑v₁⁻¹ : A) * (h₁ + h₂) * (↑v₂⁻¹ : A)) := by
      rw [h1p_u₁, h1m_u₂, h1m_u₁, h1p_u₂, smul_mul_smul_comm, smul_mul_smul_comm,
        show (2 : ℂ) * 2 = 4 by norm_num, ← smul_add, mul_add, add_mul]
      simp only [mul_assoc]
    rw [hprod_expand] at hcombine
    have h4 : (4⁻¹ : ℂ) • ((4 : ℂ) • ((↑v₁⁻¹ : A) * (h₁ + h₂) * (↑v₂⁻¹ : A))) =
        (4⁻¹ : ℂ) • ((2 : ℂ) • (1 - u₁ * u₂)) := congrArg ((4⁻¹ : ℂ) • ·) hcombine
    rw [smul_smul, smul_smul] at h4
    simpa only [show (4⁻¹ : ℂ) * 4 = 1 by norm_num, one_smul,
      show (4⁻¹ : ℂ) * 2 = 2⁻¹ by norm_num] using h4
  have hunit_conj : IsUnit ((↑v₁⁻¹ : A) * (h₁ + h₂) * (↑v₂⁻¹ : A)) :=
    hid ▸ hunit_mid.smul (Units.mk0 (2⁻¹ : ℂ) (inv_ne_zero two_ne_zero))
  have hmul : (v₁ : A) * ((↑v₁⁻¹ : A) * (h₁ + h₂) * (↑v₂⁻¹ : A)) * (v₂ : A) = h₁ + h₂ := by
    calc (v₁ : A) * ((↑v₁⁻¹ : A) * (h₁ + h₂) * (↑v₂⁻¹ : A)) * (v₂ : A)
        = ((v₁ : A) * (↑v₁⁻¹ : A)) * (h₁ + h₂) * ((↑v₂⁻¹ : A) * (v₂ : A)) := by
            simp only [mul_assoc]
      _ = h₁ + h₂ := by rw [Units.mul_inv, Units.inv_mul, one_mul, mul_one]
  exact hmul ▸ (v₁.isUnit.mul hunit_conj).mul v₂.isUnit

/-- **Additivity of the nonnegative-spectrum cone (without `ContinuousStar A`)**. -/
theorem add_mem_spectralNonnegCone {h k : A} (hh : h ∈ spectralNonnegCone A)
    (hk : k ∈ spectralNonnegCone A) : h + k ∈ spectralNonnegCone A := by
  have hsa : IsSelfAdjoint (h + k) := hh.1.add hk.1
  refine ⟨hsa, fun z hz ↦ ?_⟩
  have him := IsHermitianStarAlgebra.im_eq_zero_of_isSelfAdjoint hsa z hz
  refine ⟨him, ?_⟩
  by_contra hlt; push Not at hlt
  set r : ℝ := -z.re
  have hr : 0 < r := neg_pos.mpr hlt
  have hshift {x : A} (hx : x ∈ spectralNonnegCone A) :
      IsSelfAdjoint ((r / 2) • (1 : A) + x) ∧
        ∀ μ ∈ spectrum ℂ ((r / 2) • (1 : A) + x), μ.im = 0 ∧ 0 < μ.re := by
    refine ⟨(IsSelfAdjoint.smul (star_trivial (r / 2)) (.one A)).add hx.1, fun μ hμ ↦ ?_⟩
    obtain ⟨hw_im, hw_re⟩ := hx.2 (μ - ((r / 2 : ℝ) : ℂ)) <|
      (spectrum.add_mem_add_iff (a := x) (r := μ - ((r / 2 : ℝ) : ℂ))
        (s := ((r / 2 : ℝ) : ℂ))).mp <| by
        simpa only [sub_add_cancel, Algebra.algebraMap_eq_smul_one, Complex.coe_smul] using hμ
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero,
      Complex.sub_re, Complex.ofReal_re] at hw_im hw_re
    exact ⟨hw_im, by linarith⟩
  have hu := isUnit_add_of_isSelfAdjoint_of_spectrum_pos
    (hshift hh).1 (hshift hh).2 (hshift hk).1 (hshift hk).2
  have hsum_eq : ((r / 2) • (1 : A) + h) + ((r / 2) • (1 : A) + k) = r • (1 : A) + (h + k) := by
    have hr2 : (r / 2 + r / 2) • (1 : A) = r • (1 : A) := by ring_nf
    rw [← hr2, add_smul]; abel
  rw [hsum_eq] at hu
  have hz_eq : z = -((r : ℝ) : ℂ) := by apply Complex.ext <;> simp [r, him]
  rw [spectrum.mem_iff, hz_eq, map_neg, Algebra.algebraMap_eq_smul_one, Complex.coe_smul] at hz
  have hneg : -(r • (1 : A)) - (h + k) = -(r • (1 : A) + (h + k)) := by abel
  exact hz (hneg ▸ hu.neg)

private lemma star_mul_self_add_mul_star_self_mem {B : Type*} [NormedRing B] [StarRing B]
    [NormedAlgebra ℂ B] [CompleteSpace B] [StarModule ℂ B] [IsHermitianStarAlgebra B] (z : B) :
    star z * z + z * star z ∈ spectralNonnegCone B := by
  set a : B := (2⁻¹ : ℂ) • (z + star z)
  set b : B := (-(2⁻¹ : ℂ) * Complex.I) • (z - star z)
  have ha : IsSelfAdjoint a := by
    change star a = a
    simp only [a, star_smul, star_add, star_star, add_comm]
    rw [Complex.star_def, Complex.conj_inv, map_ofNat]
  have hb : IsSelfAdjoint b := by
    change star b = b
    rw [star_smul, star_sub, star_star, Complex.star_def, map_mul, map_neg, Complex.conj_inv,
      map_ofNat, Complex.conj_I, mul_neg, neg_smul, ← smul_neg, neg_sub]
  have hz_eq : z = a + Complex.I • b := by
    change z = (2⁻¹ : ℂ) • (z + star z) + Complex.I • ((-(2⁻¹ : ℂ) * Complex.I) • (z - star z))
    rw [smul_smul, mul_left_comm, Complex.I_mul_I, mul_neg_one, neg_neg, ← smul_add]
    have hsum : (z + star z) + (z - star z) = (2 : ℂ) • z := by rw [two_smul]; abel
    rw [hsum, smul_smul]
    norm_num
  have hstar_z : star z = a - Complex.I • b := by
    calc star z = star (a + Complex.I • b) := congrArg star hz_eq
      _ = star a + star (Complex.I • b) := star_add _ _
      _ = a - Complex.I • b := by
            rw [ha.star_eq, star_smul, hb.star_eq, Complex.star_def, Complex.conj_I,
              neg_smul, sub_eq_add_neg]
  have hid : star z * z + z * star z = (2 : ℝ) • (a * a) + (2 : ℝ) • (b * b) := by
    have hII : (Complex.I • b) * (Complex.I • b) = -(b * b) := by
      rw [smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul]
    have haIb : a * (Complex.I • b) = Complex.I • (a * b) := mul_smul_comm _ _ _
    have hIba : (Complex.I • b) * a = Complex.I • (b * a) := smul_mul_assoc _ _ _
    have h2a : (2 : ℝ) • (a * a) = (2 : ℂ) • (a * a) := (Complex.coe_smul 2 (a * a)).symm
    have h2b : (2 : ℝ) • (b * b) = (2 : ℂ) • (b * b) := (Complex.coe_smul 2 (b * b)).symm
    rw [hstar_z, hz_eq, h2a, h2b, two_smul ℂ (a * a), two_smul ℂ (b * b), sub_mul, mul_add,
      mul_add, add_mul, mul_sub, mul_sub, hII, haIb, hIba]
    abel
  have hsq_mem {x : B} (hx : IsSelfAdjoint x) : x * x ∈ spectralNonnegCone B := by
    refine ⟨by rw [IsSelfAdjoint, star_mul, hx.star_eq], fun μ hμ ↦ ?_⟩
    obtain ⟨s, rfl⟩ := IsAlgClosed.isSquare μ
    have hprod :
        (algebraMap ℂ B s - x) * (algebraMap ℂ B s + x) = algebraMap ℂ B (s * s) - x * x := by
      have hcomm : Commute (algebraMap ℂ B s) x := Algebra.commutes s x
      calc (algebraMap ℂ B s - x) * (algebraMap ℂ B s + x)
          = algebraMap ℂ B s * algebraMap ℂ B s + algebraMap ℂ B s * x -
              x * algebraMap ℂ B s - x * x := by noncomm_ring
        _ = algebraMap ℂ B (s * s) - x * x := by rw [← map_mul, hcomm.eq]; abel
    rw [spectrum.mem_iff] at hμ
    have hnot : ¬(IsUnit (algebraMap ℂ B s - x) ∧ IsUnit (algebraMap ℂ B s + x)) := by
      rintro ⟨hu1, hu2⟩
      exact hμ (hprod ▸ hu1.mul hu2)
    have hs_mem : s ∈ spectrum ℂ x ∨ -s ∈ spectrum ℂ x := by
      rw [or_iff_not_imp_left, spectrum.mem_iff, not_not, spectrum.mem_iff, map_neg]
      intro hu1 hu2
      have hneg : -(algebraMap ℂ B s) - x = -(algebraMap ℂ B s + x) := by abel
      exact hnot ⟨hu1, (neg_neg (algebraMap ℂ B s + x)) ▸ (hneg ▸ hu2).neg⟩
    have hs_im : s.im = 0 := by
      rcases hs_mem with h1 | h2
      · exact IsHermitianStarAlgebra.im_eq_zero_of_isSelfAdjoint hx s h1
      · simpa using IsHermitianStarAlgebra.im_eq_zero_of_isSelfAdjoint hx (-s) h2
    set r : ℝ := s.re
    have hs_eq : s = (r : ℂ) := Complex.ext rfl (by simpa using hs_im)
    rw [hs_eq, ← Complex.ofReal_mul]
    exact ⟨Complex.ofReal_im _, mul_self_nonneg r⟩
  rw [hid]
  exact add_mem_spectralNonnegCone
    (smul_mem_spectralNonnegCone (by positivity) (hsq_mem ha))
    (smul_mem_spectralNonnegCone (by positivity) (hsq_mem hb))

/-- **Shirali–Ford Theorem**: every unital Hermitian complex Banach `⋆`-algebra `A` is symmetric
(`-1 ∉ spectrum ℂ (star a * a)` for all `a : A`), without assuming continuity of `star`.

Kept as an explicit `theorem` rather than a global `@[instance]` to avoid a typeclass synthesis
cycle with `StarAlgebra.IsSymmetricStarAlgebra.toIsHermitianStarAlgebra`. -/
theorem toIsSymmetricStarAlgebra : IsSymmetricStarAlgebra A := by
  refine ⟨fun y hy ↦ ?_⟩
  by_cases hnt : Nontrivial A
  · set h : A := star y * y
    set k : A := y * star y
    have hh_sa : IsSelfAdjoint h := .star_mul_self y
    have hk_sa : IsSelfAdjoint k := .mul_star_self y
    set M : ℝ := ‖h‖ + 1
    have hM_pos : 0 < M := by positivity
    have hbase : 1 < 1 + M⁻¹ := lt_add_of_pos_right 1 (inv_pos.mpr hM_pos)
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt M hbase
    set p : Polynomial ℂ :=
      Polynomial.X * (1 - Polynomial.C ((M⁻¹ : ℝ) : ℂ) * Polynomial.X) ^ (2 * N)
    set f : A := 1 - M⁻¹ • h
    set g : A := 1 - M⁻¹ • k
    have hf_sa : IsSelfAdjoint f :=
      (IsSelfAdjoint.one A).sub (IsSelfAdjoint.smul (star_trivial M⁻¹) hh_sa)
    have hg_sa : IsSelfAdjoint g :=
      (IsSelfAdjoint.one A).sub (IsSelfAdjoint.smul (star_trivial M⁻¹) hk_sa)
    have hy_inter : y * f = g * y := by
      simp only [f, g, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
      congr 1; congr 1
      simp only [h, k, mul_assoc]
    have hy_inter_pow : ∀ m : ℕ, y * f ^ m = g ^ m * y := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        calc y * f ^ (m + 1) = (y * f ^ m) * f := by rw [pow_succ, ← mul_assoc]
          _ = g ^ m * (y * f) := by rw [ih, mul_assoc]
          _ = g ^ (m + 1) * y := by rw [hy_inter, ← mul_assoc, ← pow_succ]
    set z : A := y * f ^ N
    have hstar_z_mul_z : star z * z = h * f ^ (2 * N) := by
      calc star (y * f ^ N) * (y * f ^ N)
          = star (f ^ N) * (star y * y) * f ^ N := by rw [star_mul]; simp only [mul_assoc]
        _ = f ^ N * h * f ^ N := by rw [(hf_sa.pow N).star_eq]
        _ = h * (f ^ N * f ^ N) := by
              have hfh : Commute h f := (Commute.one_right h).sub_right
                ((Commute.refl h).smul_right M⁻¹)
              have hfhN : Commute (f ^ N) h := hfh.symm.pow_left N
              rw [hfhN.eq, mul_assoc]
        _ = h * f ^ (2 * N) := by rw [← pow_add, two_mul]
    have hz_mul_star_z : z * star z = k * g ^ (2 * N) := by
      calc (y * f ^ N) * star (y * f ^ N)
          = (y * f ^ N) * (star (f ^ N) * star y) := by rw [star_mul]
        _ = (y * f ^ N) * (f ^ N * star y) := by rw [(hf_sa.pow N).star_eq]
        _ = (y * (f ^ N * f ^ N)) * star y := by simp only [mul_assoc]
        _ = (y * f ^ (2 * N)) * star y := by rw [← pow_add, two_mul]
        _ = (g ^ (2 * N) * y) * star y := by rw [hy_inter_pow (2 * N)]
        _ = g ^ (2 * N) * k := by simp only [k, mul_assoc]
        _ = k * g ^ (2 * N) := by
              have hgk : Commute g k := (Commute.one_left k).sub_left
                ((Commute.refl k).smul_left M⁻¹)
              exact hgk.pow_left (2 * N)
    have hpaeval_h : h * f ^ (2 * N) = Polynomial.aeval h p := by
      simp [p, f, ← Complex.coe_smul, ← Algebra.smul_def]
    have hpaeval_k : k * g ^ (2 * N) = Polynomial.aeval k p := by
      simp [p, g, ← Complex.coe_smul, ← Algebra.smul_def]
    have hk_bound : M • (1 : A) - z * star z ∈ spectralNonnegCone A := by
      have hsa_sub : IsSelfAdjoint (M • (1 : A) - z * star z) :=
        (IsSelfAdjoint.smul (star_trivial M) (.one A)).sub (.mul_star_self z)
      refine ⟨hsa_sub, fun μ hμ ↦ ?_⟩
      rw [← Complex.coe_smul, ← Algebra.algebraMap_eq_smul_one, ← spectrum.singleton_sub_eq] at hμ
      obtain ⟨_, rfl, w, hw, rfl⟩ := hμ
      rw [hz_mul_star_z, hpaeval_k, spectrum.map_polynomial_aeval] at hw
      obtain ⟨t, ht_k, rfl⟩ := hw
      have ht_im := IsHermitianStarAlgebra.im_eq_zero_of_isSelfAdjoint hk_sa t ht_k
      set u : ℝ := t.re
      have ht_eq : t = (u : ℂ) := Complex.ext rfl (by simpa using ht_im)
      have ht_le_M : u ≤ M := by
        have ht_q : t ∈ quasispectrum ℂ h := by
          rw [← quasispectrum.mul_comm y (star y)]
          exact spectrum_subset_quasispectrum ℂ k ht_k
        have hnt_q := quasispectrum.norm_le_norm_of_mem ht_q
        rw [ht_eq, Complex.norm_real, Real.norm_eq_abs] at hnt_q
        linarith [le_abs_self u]
      have hpeval : Polynomial.eval t p =
          ((u * (1 - M⁻¹ * u) ^ (2 * N) : ℝ) : ℂ) := by
        rw [ht_eq]; simp [p]
      have hsub_eq : (M : ℂ) - Polynomial.eval t p =
          ((M - u * (1 - M⁻¹ * u) ^ (2 * N) : ℝ) : ℂ) := by
        rw [hpeval, ← Complex.ofReal_sub]
      change ((M : ℂ) - Polynomial.eval t p).im = 0 ∧ 0 ≤ ((M : ℂ) - Polynomial.eval t p).re
      rw [hsub_eq, Complex.ofReal_im, Complex.ofReal_re, sub_nonneg]
      refine ⟨rfl, ?_⟩
      rcases le_or_gt u 0 with ht0 | ht_pos
      · exact (mul_nonpos_of_nonpos_of_nonneg ht0 (pow_nonneg (sq_nonneg _) N |>.trans_eq
          (by rw [← pow_mul, mul_comm 2 N]))).trans hM_pos.le
      · have h1m_nonneg : 0 ≤ 1 - M⁻¹ * u := by
          have hmul : M⁻¹ * u ≤ M⁻¹ * M :=
            mul_le_mul_of_nonneg_left ht_le_M (inv_nonneg.mpr hM_pos.le)
          rw [inv_mul_cancel₀ hM_pos.ne'] at hmul
          linarith
        have h1m_le : 1 - M⁻¹ * u ≤ 1 := by
          have hpos_m : 0 < M⁻¹ * u := mul_pos (inv_pos.mpr hM_pos) ht_pos
          linarith
        have hpow_le : (1 - M⁻¹ * u) ^ (2 * N) ≤ 1 := pow_le_one₀ h1m_nonneg h1m_le
        exact (mul_le_of_le_one_right ht_pos.le hpow_le).trans ht_le_M
    have htot : M • (1 : A) + star z * z ∈ spectralNonnegCone A := by
      have hid : M • (1 : A) + star z * z =
          (star z * z + z * star z) + (M • (1 : A) - z * star z) := by abel
      exact hid ▸ add_mem_spectralNonnegCone (star_mul_self_add_mul_star_self_mem z) hk_bound
    have hmem_neg : -(((1 + M⁻¹) ^ (2 * N) : ℝ) : ℂ) ∈ spectrum ℂ (star z * z) := by
      rw [hstar_z_mul_z, hpaeval_h, spectrum.map_polynomial_aeval]
      refine ⟨-1, hy, ?_⟩
      simp only [p, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C]
      push_cast
      ring
    have hmem_shift : ((M - (1 + M⁻¹) ^ (2 * N) : ℝ) : ℂ) ∈
        spectrum ℂ (M • (1 : A) + star z * z) := by
      have hadd := (spectrum.add_mem_add_iff (a := star z * z)
        (r := -(((1 + M⁻¹) ^ (2 * N) : ℝ) : ℂ)) (s := (M : ℂ))).mpr hmem_neg
      have hval : -(((1 + M⁻¹) ^ (2 * N) : ℝ) : ℂ) + (M : ℂ) =
          ((M - (1 + M⁻¹) ^ (2 * N) : ℝ) : ℂ) := by push_cast; ring
      have hel : algebraMap ℂ A (M : ℂ) + star z * z = M • (1 : A) + star z * z := by
        rw [Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
      rwa [hval, hel] at hadd
    have hge0 := (htot.2 _ hmem_shift).2
    rw [Complex.ofReal_re] at hge0
    have hpow_le : (1 + M⁻¹) ^ N ≤ (1 + M⁻¹) ^ (2 * N) := by
      rw [two_mul, pow_add]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hbase.le)
    linarith
  · rw [not_nontrivial_iff_subsingleton] at hnt
    rw [spectrum.of_subsingleton, Set.mem_empty_iff_false] at hy
    exact hy

private lemma of_isSymmetric_helper {R : Type*} [NormedRing R] [StarRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] [StarModule ℂ R] (hSym : IsSymmetricStarAlgebra R) :
    (∀ a : R, star a * a ∈ spectralNonnegCone R) ∧
    (∀ a b : R, ptakRadius (a * b) ≤ ptakRadius a * ptakRadius b) ∧
    (∀ a b : R, ptakRadius (a + b) ≤ ptakRadius a + ptakRadius b) := by
  let _ : IsSymmetricStarAlgebra R := hSym
  let _ : IsSymmetricStarAlgebra (JacobsonQuotient R) :=
    ⟨fun x hx ↦ by
      obtain ⟨a, rfl⟩ := JacobsonQuotient.mkStarAlgHom_surjective (A := R) x
      rw [← map_star, ← map_mul, JacobsonQuotient.coe_mkStarAlgHom,
        JacobsonQuotient.spectrum_mkRingHom_eq] at hx
      exact IsSymmetricStarAlgebra.neg_one_notMem_spectrum_star_mul_self a hx⟩
  refine ⟨star_mul_self_mem_spectralNonnegCone, fun a b ↦ ?_, fun a b ↦ ?_⟩
  · have ha : ptakRadius (JacobsonQuotient.mkStarAlgHom a) = ptakRadius a :=
      JacobsonQuotient.ptakRadius_mkStarAlgHom a
    have hb : ptakRadius (JacobsonQuotient.mkStarAlgHom b) = ptakRadius b :=
      JacobsonQuotient.ptakRadius_mkStarAlgHom b
    have hab : ptakRadius (JacobsonQuotient.mkStarAlgHom (a * b)) = ptakRadius (a * b) :=
      JacobsonQuotient.ptakRadius_mkStarAlgHom (a * b)
    rw [← hab, ← ha, ← hb, map_mul]
    exact StarAlgebra.ptakRadius_mul_le _ _
  · have ha : ptakRadius (JacobsonQuotient.mkStarAlgHom a) = ptakRadius a :=
      JacobsonQuotient.ptakRadius_mkStarAlgHom a
    have hb : ptakRadius (JacobsonQuotient.mkStarAlgHom b) = ptakRadius b :=
      JacobsonQuotient.ptakRadius_mkStarAlgHom b
    have hab : ptakRadius (JacobsonQuotient.mkStarAlgHom (a + b)) = ptakRadius (a + b) :=
      JacobsonQuotient.ptakRadius_mkStarAlgHom (a + b)
    rw [← hab, ← ha, ← hb, map_add]
    exact StarAlgebra.ptakRadius_add_le _ _

/-- Every algebraic square `star a * a` in a unital Hermitian Banach `⋆`-algebra lies in
`spectralNonnegCone A` (without `[ContinuousStar A]`). -/
theorem star_mul_self_mem_spectralNonnegCone (a : A) :
    star a * a ∈ spectralNonnegCone A :=
  (of_isSymmetric_helper (toIsSymmetricStarAlgebra (A := A))).1 a

/-- Submultiplicativity `ptakRadius (a * b) ≤ ptakRadius a * ptakRadius b` without
`[ContinuousStar A]`. -/
theorem ptakRadius_mul_le (a b : A) :
    ptakRadius (a * b) ≤ ptakRadius a * ptakRadius b :=
  (of_isSymmetric_helper (toIsSymmetricStarAlgebra (A := A))).2.1 a b

/-- Subadditivity `ptakRadius (a + b) ≤ ptakRadius a + ptakRadius b` without
`[ContinuousStar A]`. -/
theorem ptakRadius_add_le (a b : A) :
    ptakRadius (a + b) ≤ ptakRadius a + ptakRadius b :=
  (of_isSymmetric_helper (toIsSymmetricStarAlgebra (A := A))).2.2 a b

end UnconditionalPtakAndShiraliFord

/-- `ptakRadius` bundled as a `CStarSeminorm A` without `[ContinuousStar A]`. -/
noncomputable def ptakCStarSeminorm (A : Type*) [NormedRing A] [StarRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] [StarModule ℂ A] [IsHermitianStarAlgebra A] : CStarSeminorm A where
  toSeminorm := Seminorm.ofSMulLE ptakRadius ptakRadius_zero ptakRadius_add_le
    fun c a ↦ (ptakRadius_smul c a).le
  mul_le' := ptakRadius_mul_le
  cstar_eq' a := by
    change ptakRadius (star a * a) = ptakRadius a * ptakRadius a
    rw [ptakRadius_eq_of_isSelfAdjoint (.star_mul_self a), ← sq_ptakRadius, sq]

@[simp, grind =] theorem ptakCStarSeminorm_apply {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] [StarModule ℂ A] [IsHermitianStarAlgebra A] (a : A) :
    ptakCStarSeminorm A a = ptakRadius a := rfl

end IsHermitianStarAlgebra

/-! ### Strictly positive cone and spectral partial order -/

/-- The strictly positive cone `A_{> 0}^{\mathrm{sp}}` of self-adjoint elements whose complex
spectrum is real and strictly positive (`z.im = 0 ∧ 0 < z.re`). -/
def spectralPosCone (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] : Set A :=
  {h : A | IsSelfAdjoint h ∧ ∀ z ∈ spectrum ℂ h, z.im = 0 ∧ 0 < z.re}

theorem spectralPosCone_def {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] :
    spectralPosCone A = {h : A | IsSelfAdjoint h ∧ ∀ z ∈ spectrum ℂ h, z.im = 0 ∧ 0 < z.re} :=
  rfl

@[simp, grind =] theorem mem_spectralPosCone_iff {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {h : A} :
    h ∈ spectralPosCone A ↔ IsSelfAdjoint h ∧ ∀ z ∈ spectrum ℂ h, z.im = 0 ∧ 0 < z.re :=
  Iff.rfl

theorem spectralPosCone_subset_spectralNonnegCone {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] :
    spectralPosCone A ⊆ spectralNonnegCone A :=
  fun _ hh ↦ ⟨hh.1, fun z hz ↦ ⟨(hh.2 z hz).1, (hh.2 z hz).2.le⟩⟩

theorem one_mem_spectralPosCone {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] :
    (1 : A) ∈ spectralPosCone A := by
  refine ⟨.one A, fun z hz ↦ ?_⟩
  by_cases hnt : Nontrivial A
  · rw [spectrum.one_eq, Set.mem_singleton_iff] at hz; subst hz; simp
  · rw [not_nontrivial_iff_subsingleton] at hnt
    rw [spectrum.of_subsingleton, Set.mem_empty_iff_false] at hz; exact hz.elim

theorem smul_mem_spectralPosCone {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {c : ℝ} (hc : 0 < c) {h : A} (hh : h ∈ spectralPosCone A) :
    c • h ∈ spectralPosCone A := by
  refine ⟨IsSelfAdjoint.smul (star_trivial c) hh.1, fun z hz ↦ ?_⟩
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hmem : (c : ℂ)⁻¹ * z ∈ spectrum ℂ h :=
    (spectrum.smul_mem_smul_iff (a := h) (r := Units.mk0 (c : ℂ) hc_ne)
      (s := (c : ℂ)⁻¹ * z)).mp <| by
      simpa only [Units.smul_def, Units.val_mk0, smul_eq_mul, mul_inv_cancel_left₀ hc_ne,
        Complex.coe_smul] using hz
  obtain ⟨hw_im, hw_re⟩ := hh.2 _ hmem
  have hinv_eq :
      (c : ℂ)⁻¹ * z = ((c⁻¹ * z.re : ℝ) : ℂ) + ((c⁻¹ * z.im : ℝ) : ℂ) * Complex.I := by
    rw [← Complex.ofReal_inv]; nth_rw 1 [(Complex.re_add_im z).symm]; push_cast; ring
  have him_eq : ((c : ℂ)⁻¹ * z).im = c⁻¹ * z.im := by simp [hinv_eq]
  have hre_eq : ((c : ℂ)⁻¹ * z).re = c⁻¹ * z.re := by simp [hinv_eq]
  exact ⟨(mul_eq_zero.mp (him_eq ▸ hw_im)).resolve_left (inv_ne_zero hc.ne'),
    pos_of_mul_pos_right (hre_eq ▸ hw_re) (inv_nonneg.mpr hc.le)⟩

theorem isUnit_of_mem_spectralPosCone {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {h : A} (hh : h ∈ spectralPosCone A) : IsUnit h := by
  have h0 : (0 : ℂ) ∉ spectrum ℂ h := fun hm ↦ lt_irrefl 0 (hh.2 0 hm).2
  rw [spectrum.mem_iff, not_not, map_zero, zero_sub] at h0
  exact neg_neg h ▸ h0.neg

/-- Adding a strictly positive scalar multiple `c • 1` (`c > 0`) to any element of
`spectralNonnegCone A` yields an element of `spectralPosCone A`. -/
theorem add_smul_one_mem_spectralPosCone {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] {h : A} (hh : h ∈ spectralNonnegCone A) {c : ℝ} (hc : 0 < c) :
    h + c • (1 : A) ∈ spectralPosCone A := by
  refine ⟨hh.1.add (IsSelfAdjoint.smul (star_trivial c) (.one A)), fun z hz ↦ ?_⟩
  have hmem : z - (c : ℂ) ∈ spectrum ℂ h :=
    (spectrum.add_mem_add_iff (a := h) (r := z - (c : ℂ)) (s := (c : ℂ))).mp <| by
      simpa only [sub_add_cancel, Algebra.algebraMap_eq_smul_one, Complex.coe_smul,
        add_comm (c • (1 : A))] using hz
  obtain ⟨him, hre⟩ := hh.2 _ hmem
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.sub_re,
    Complex.ofReal_re] at him hre
  exact ⟨him, by linarith⟩

/-- In a unital Hermitian complex Banach `⋆`-algebra, the sum of a nonnegative element and a
strictly positive element is strictly positive. -/
theorem add_spectralPos_mem_spectralPosCone {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] [StarModule ℂ A] [IsHermitianStarAlgebra A]
    {h k : A} (hh : h ∈ spectralNonnegCone A) (hk : k ∈ spectralPosCone A) :
    h + k ∈ spectralPosCone A := by
  have hsum_nn := IsHermitianStarAlgebra.add_mem_spectralNonnegCone hh
    (spectralPosCone_subset_spectralNonnegCone hk)
  refine ⟨hsum_nn.1, fun z hz ↦ ?_⟩
  obtain ⟨him, hre_nn⟩ := hsum_nn.2 z hz
  refine ⟨him, lt_of_le_of_ne hre_nn fun hre0 ↦ ?_⟩
  have hz0 : z = 0 := Complex.ext hre0.symm him
  have hz_unit : ¬IsUnit (h + k) := by
    rw [hz0, spectrum.mem_iff, map_zero, zero_sub] at hz
    exact fun hu ↦ hz hu.neg
  by_cases hnt : Nontrivial A
  · obtain ⟨z_min, hz_min_mem, hz_min⟩ :=
      (spectrum.isCompact (𝕜 := ℂ) k).exists_isMinOn (spectrum.nonempty k)
        Complex.continuous_re.continuousOn
    set c : ℝ := z_min.re / 2
    have hc_eq : c = z_min.re / 2 := rfl
    have hc_pos : 0 < c := half_pos (hk.2 z_min hz_min_mem).2
    have hk_sub : k - c • (1 : A) ∈ spectralNonnegCone A := by
      refine ⟨hk.1.sub (IsSelfAdjoint.smul (star_trivial c) (.one A)), fun w hw ↦ ?_⟩
      have hw' : w + (c : ℂ) ∈ spectrum ℂ k := by
        have hid : k - c • (1 : A) = (-(c : ℂ)) • (1 : A) + k := by
          rw [← Complex.coe_smul, neg_smul, sub_eq_add_neg, add_comm]
        rw [hid] at hw
        exact (spectrum.add_mem_add_iff (a := k) (r := w + (c : ℂ))
          (s := -(c : ℂ))).mp <| by
          simpa only [add_neg_cancel_right, Algebra.algebraMap_eq_smul_one] using hw
      obtain ⟨wim, wre⟩ := hk.2 _ hw'
      have hmin := isMinOn_iff.mp hz_min _ hw'
      simp only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.add_re,
        Complex.ofReal_re] at wim wre hmin
      exact ⟨wim, by linarith [hc_eq]⟩
    have hsplit : h + k = (h + (k - c • (1 : A))) + c • (1 : A) := by abel
    have hpos := add_smul_one_mem_spectralPosCone
      (IsHermitianStarAlgebra.add_mem_spectralNonnegCone hh hk_sub) hc_pos
    rw [← hsplit] at hpos
    exact hz_unit (isUnit_of_mem_spectralPosCone hpos)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact hz_unit (Subsingleton.elim (h + k) 1 ▸ isUnit_one)

/-- Non-strict spectral order `a ≤ b` on a unital `⋆`-algebra (`b - a ∈ spectralNonnegCone A`). -/
def spectralLe {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] (a b : A) : Prop :=
  b - a ∈ spectralNonnegCone A

/-- Strict spectral order `a < b` on a unital `⋆`-algebra (`b - a ∈ spectralPosCone A`). -/
def spectralLt {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] (a b : A) : Prop :=
  b - a ∈ spectralPosCone A

@[simp, grind =] theorem spectralLe_iff {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {a b : A} : spectralLe a b ↔ b - a ∈ spectralNonnegCone A := Iff.rfl

@[simp, grind =] theorem spectralLt_iff {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {a b : A} : spectralLt a b ↔ b - a ∈ spectralPosCone A := Iff.rfl

theorem spectralLe_of_spectralLt {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {a b : A} (h : spectralLt a b) : spectralLe a b :=
  spectralPosCone_subset_spectralNonnegCone h

theorem spectralLe_refl {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] (a : A) :
    spectralLe a a := by
  rw [spectralLe_iff, sub_self]
  exact zero_mem_spectralNonnegCone

theorem spectralLe_trans {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] [StarModule ℂ A] [IsHermitianStarAlgebra A] {a b c : A}
    (hab : spectralLe a b) (hbc : spectralLe b c) : spectralLe a c := by
  rw [spectralLe_iff, show c - a = (c - b) + (b - a) by abel]
  exact IsHermitianStarAlgebra.add_mem_spectralNonnegCone hbc hab

theorem spectralLt_of_spectralLe_of_spectralLt {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] [StarModule ℂ A] [IsHermitianStarAlgebra A]
    {a b c : A} (hab : spectralLe a b) (hbc : spectralLt b c) : spectralLt a c := by
  rw [spectralLt_iff, show c - a = (b - a) + (c - b) by abel]
  exact add_spectralPos_mem_spectralPosCone hab hbc

theorem spectralLt_of_spectralLt_of_spectralLe {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] [StarModule ℂ A] [IsHermitianStarAlgebra A]
    {a b c : A} (hab : spectralLt a b) (hbc : spectralLe b c) : spectralLt a c := by
  rw [spectralLt_iff, show c - a = (c - b) + (b - a) by abel]
  exact add_spectralPos_mem_spectralPosCone hbc hab

/-- **Congruence invariance of `spectralNonnegCone A`**: if `h ∈ spectralNonnegCone A` and `v : A`,
then `star v * h * v ∈ spectralNonnegCone A`. -/
theorem star_mul_conjugate_mem_spectralNonnegCone {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] [StarModule ℂ A] [IsHermitianStarAlgebra A]
    {h : A} (hh : h ∈ spectralNonnegCone A) (v : A) :
    star v * h * v ∈ spectralNonnegCone A := by
  have hsa : IsSelfAdjoint (star v * h * v) := by
    rw [IsSelfAdjoint, star_mul, star_mul, star_star, hh.1.star_eq, mul_assoc]
  refine ⟨hsa, fun z hz ↦ ?_⟩
  have him := IsHermitianStarAlgebra.im_eq_zero_of_isSelfAdjoint hsa z hz
  refine ⟨him, ?_⟩
  by_contra hlt; push Not at hlt
  set B := JacobsonQuotient A
  set π := JacobsonQuotient.mkStarAlgHom (A := A)
  have hπh : π h ∈ spectralNonnegCone B :=
    (JacobsonQuotient.mem_spectralNonnegCone_mkStarAlgHom_iff hh.1).mpr hh
  set M : ℝ := ptakRadius (π v) ^ 2 + 1
  have hM_pos : 0 < M := by positivity
  set ε : ℝ := (-z.re) / (2 * M)
  have hε_pos : 0 < ε := div_pos (neg_pos.mpr hlt) (by positivity)
  have hshift := add_smul_one_mem_spectralPosCone hπh hε_pos
  obtain ⟨w, hw_sa, -, hw_sq, -, -⟩ :=
    exists_isUnit_isSelfAdjoint_sq_eq_of_spectrum_pos hshift.1 hshift.2
  have hconj_pos : star (π v) * (π h + ε • (1 : B)) * π v ∈ spectralNonnegCone B := by
    have hid : star (π v) * (π h + ε • (1 : B)) * π v = star (w * π v) * (w * π v) := by
      calc star (π v) * (π h + ε • (1 : B)) * π v
          = star (π v) * (w * w) * π v := by rw [hw_sq]
        _ = (star (π v) * star w) * (w * π v) := by rw [hw_sa.star_eq]; simp only [mul_assoc]
        _ = star (w * π v) * (w * π v) := by rw [star_mul]
    exact hid ▸ IsHermitianStarAlgebra.star_mul_self_mem_spectralNonnegCone (w * π v)
  have hvv_bound : M • (1 : B) - star (π v) * π v ∈ spectralNonnegCone B := by
    have hsa_v : IsSelfAdjoint (M • (1 : B) - star (π v) * π v) :=
      (IsSelfAdjoint.smul (star_trivial M) (.one B)).sub (.star_mul_self (π v))
    refine ⟨hsa_v, fun μ hμ ↦ ?_⟩
    rw [← Complex.coe_smul, ← Algebra.algebraMap_eq_smul_one, ← spectrum.singleton_sub_eq] at hμ
    obtain ⟨_, rfl, q, hq, rfl⟩ := hμ
    have hq_im := IsHermitianStarAlgebra.im_eq_zero_of_isSelfAdjoint (.star_mul_self (π v)) q hq
    set r : ℝ := q.re
    have hq_eq : q = (r : ℂ) := Complex.ext rfl (by simpa using hq_im)
    have hnorm_le : ‖q‖ ≤ ptakRadius (π v) ^ 2 := by
      rw [sq_ptakRadius]
      exact le_csSup (bddAbove_norm_image_quasispectrum _)
        ⟨q, spectrum_subset_quasispectrum ℂ _ hq, rfl⟩
    rw [hq_eq, Complex.norm_real, Real.norm_eq_abs] at hnorm_le
    have hsub_eq : (M : ℂ) - q = ((M - r : ℝ) : ℂ) := by
      rw [hq_eq, ← Complex.ofReal_sub]
    change ((M : ℂ) - q).im = 0 ∧ 0 ≤ ((M : ℂ) - q).re
    rw [hsub_eq, Complex.ofReal_im, Complex.ofReal_re, sub_nonneg]
    exact ⟨rfl, by linarith [le_abs_self r]⟩
  have hsum_cone : (ε * M) • (1 : B) + star (π v) * π h * π v ∈ spectralNonnegCone B := by
    have hid : (star (π v) * (π h + ε • (1 : B)) * π v) +
        ε • (M • (1 : B) - star (π v) * π v) =
        (ε * M) • (1 : B) + star (π v) * π h * π v := by
      simp only [← Complex.coe_smul, mul_add, add_mul, Algebra.mul_smul_comm,
        Algebra.smul_mul_assoc, smul_sub, smul_smul, ← Complex.ofReal_mul]
      rw [mul_one]
      abel
    exact hid ▸ IsHermitianStarAlgebra.add_mem_spectralNonnegCone hconj_pos
      (smul_mem_spectralNonnegCone hε_pos.le hvv_bound)
  have hz_B : z ∈ spectrum ℂ (star (π v) * π h * π v) := by
    rw [← map_star, ← map_mul, ← map_mul, JacobsonQuotient.coe_mkStarAlgHom,
      JacobsonQuotient.spectrum_mkRingHom_eq]
    exact hz
  have hz_shift : z + ((ε * M : ℝ) : ℂ) ∈
      spectrum ℂ ((ε * M) • (1 : B) + star (π v) * π h * π v) := by
    have hadd := (spectrum.add_mem_add_iff (a := star (π v) * π h * π v)
      (r := z) (s := ((ε * M : ℝ) : ℂ))).mpr hz_B
    have hel : algebraMap ℂ B ((ε * M : ℝ) : ℂ) + star (π v) * π h * π v =
        (ε * M) • (1 : B) + star (π v) * π h * π v := by
      rw [Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
    rw [hel] at hadd
    exact hadd
  have hre_ge := (hsum_cone.2 _ hz_shift).2
  simp only [Complex.add_re, Complex.ofReal_re] at hre_ge
  have hεM : ε * M = (-z.re) / 2 := by
    simp only [ε]; field_simp [hM_pos.ne']
  linarith [hεM]

/-- Monotonicity of `spectralLe` under `star v * · * v` conjugation. -/
theorem star_mul_conjugate_spectralLe {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] [StarModule ℂ A] [IsHermitianStarAlgebra A]
    {a b : A} (hab : spectralLe a b) (v : A) :
    spectralLe (star v * a * v) (star v * b * v) := by
  rw [spectralLe_iff, show star v * b * v - star v * a * v = star v * (b - a) * v by noncomm_ring]
  exact star_mul_conjugate_mem_spectralNonnegCone hab v

/-- Every element `a ∈ spectralNonnegCone A` satisfies `a ≤ gelfandRadius a • 1`. -/
theorem spectralLe_gelfandRadius_smul_one {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] [StarModule ℂ A]
    {a : A} (ha : a ∈ spectralNonnegCone A) :
    spectralLe a (gelfandRadius a • (1 : A)) := by
  rw [spectralLe_iff]
  refine ⟨(IsSelfAdjoint.smul (star_trivial _) (.one A)).sub ha.1, fun μ hμ ↦ ?_⟩
  rw [← Complex.coe_smul, ← Algebra.algebraMap_eq_smul_one, ← spectrum.singleton_sub_eq] at hμ
  obtain ⟨_, rfl, z, hz, rfl⟩ := hμ
  obtain ⟨him, hre⟩ := ha.2 z hz
  set x : ℝ := z.re
  have hz_eq : z = (x : ℂ) := Complex.ext rfl (by simpa using him)
  have hle : ‖z‖ ≤ gelfandRadius a := by
    have h1 : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ a :=
      le_iSup_of_le z (le_iSup_of_le (spectrum_subset_quasispectrum ℂ a hz) le_rfl)
    rw [spectrum.spectralRadius_eq_gelfandRadius, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
      ENNReal.ofReal_le_ofReal_iff (gelfandRadius_nonneg a)] at h1
    exact h1
  rw [hz_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre] at hle
  have hsub_eq : (gelfandRadius a : ℂ) - z = ((gelfandRadius a - x : ℝ) : ℂ) := by
    rw [hz_eq, ← Complex.ofReal_sub]
  change ((gelfandRadius a : ℂ) - z).im = 0 ∧ 0 ≤ ((gelfandRadius a : ℂ) - z).re
  rw [hsub_eq, Complex.ofReal_im, Complex.ofReal_re, sub_nonneg]
  exact ⟨rfl, hle⟩

/-- Monotonicity of `gelfandRadius` and `spectralRadius` on `0 ≤ a ≤ b`. -/
theorem gelfandRadius_le_of_spectralLe {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] [StarModule ℂ A] [IsHermitianStarAlgebra A]
    {a b : A} (ha : a ∈ spectralNonnegCone A) (hab : spectralLe a b) :
    gelfandRadius a ≤ gelfandRadius b := by
  have hb : b ∈ spectralNonnegCone A := by
    have hid : b = a + (b - a) := by abel
    exact hid ▸ IsHermitianStarAlgebra.add_mem_spectralNonnegCone ha hab
  have htop : spectralLe a (gelfandRadius b • (1 : A)) :=
    spectralLe_trans hab (spectralLe_gelfandRadius_smul_one hb)
  have hrad : spectralRadius ℂ a ≤ ENNReal.ofReal (gelfandRadius b) := by
    refine iSup_le fun z ↦ iSup_le fun hz ↦ ?_
    rw [quasispectrum_eq_spectrum_union_zero] at hz
    have hnorm : ‖z‖ ≤ gelfandRadius b := by
      rcases hz with hz | rfl
      · obtain ⟨him, hre⟩ := ha.2 z hz
        set x : ℝ := z.re
        have hz_eq : z = (x : ℂ) := Complex.ext rfl (by simpa using him)
        have hmem_sub : ((gelfandRadius b - x : ℝ) : ℂ) ∈
            spectrum ℂ (gelfandRadius b • (1 : A) - a) := by
          rw [spectrum.mem_iff, ← Complex.coe_smul, ← Algebra.algebraMap_eq_smul_one,
            Complex.ofReal_sub, map_sub]
          intro hu
          have heq : algebraMap ℂ A (gelfandRadius b : ℂ) - algebraMap ℂ A (x : ℂ) -
              (algebraMap ℂ A (gelfandRadius b : ℂ) - a) = -(algebraMap ℂ A z - a) := by
            rw [hz_eq]; abel
          rw [heq] at hu
          exact (spectrum.mem_iff.mp hz) ((neg_neg (algebraMap ℂ A z - a)) ▸ hu.neg)
        have hge0 := (htop.2 _ hmem_sub).2
        simp only [Complex.ofReal_re, sub_nonneg] at hge0
        rw [hz_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre]
        exact hge0
      · simpa only [norm_zero] using gelfandRadius_nonneg b
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hnorm
  rw [spectrum.spectralRadius_eq_gelfandRadius,
    ENNReal.ofReal_le_ofReal_iff (gelfandRadius_nonneg b)] at hrad
  exact hrad

theorem spectralRadius_le_of_spectralLe {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] [StarModule ℂ A] [IsHermitianStarAlgebra A]
    {a b : A} (ha : a ∈ spectralNonnegCone A) (hab : spectralLe a b) :
    spectralRadius ℂ a ≤ spectralRadius ℂ b := by
  simp only [spectrum.spectralRadius_eq_gelfandRadius]
  exact ENNReal.ofReal_le_ofReal (gelfandRadius_le_of_spectralLe ha hab)

end StarAlgebra
end
