module

public import PaperLib.Analysis.InnerProductSpace.RankOneUnitaryGenerator.Defs
public import PaperLib.Analysis.InnerProductSpace.RankOneUnitaryGenerator.SpectralProjectors
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.Exponential

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Closed-Form Singly-Generated Unitary Exponentials

Derives the closed-form operator exponentials for `NormedSpace.exp (s • unitaryGenerator a b)`
in both the non-collinear regime `H(a, b) ≠ 0` (including Rodrigues' rotation formula when
`ω(a, b) = 0`) and the collinear regime `H(a, b) = 0, unitaryGenerator a b ≠ 0`, proves
unconditional unitarity `H ≃ₗᵢ[ℂ] H` for every real multiple `s • unitaryGenerator a b` without
requiring completeness of `H` (`unitary (H →L[ℂ] H)` membership when `[CompleteSpace H]`),
and provides concrete non-degeneracy witnesses.

## Main declarations

- `InnerProductSpace.exp_smul_unitaryGenerator_closed_form`: closed-form operator exponential in
  the non-collinear regime `H(a, b) ≠ 0`.
- `InnerProductSpace.exp_smul_unitaryGenerator_rodrigues`: Rodrigues' rotation formula when
  `H(a, b) ≠ 0` and `ω(a, b) = 0`.
- `InnerProductSpace.exp_edge_smul_unitaryGenerator_closed_form`: closed-form operator exponential
  in the collinear regime `H(a, b) = 0, unitaryGenerator a b ≠ 0`.
- `InnerProductSpace.expUnitaryEquiv`, `InnerProductSpace.exp_smul_unitaryGenerator_mem_unitary`:
  unconditional linear isometric equivalence `H ≃ₗᵢ[ℂ] H` and unitary group membership.
- `InnerProductSpace.exists_unitaryGenerator_ne_zero`, `InnerProductSpace.exists_bigInner_ne_zero`:
  non-degeneracy witnesses.

## Formalization notes

None.

## References

* Peter T. J. Bradshaw, Marcus Gouveia, Jonte R. Hance, *How to unitarily map between any two
  pure states with a single closed-form exponential*, arXiv:2604.16285 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace InnerProductSpace

open scoped ComplexConjugate Nat

section ClosedFormExponentialsAndUnitarity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma smul_real_eq_ofReal_exp (r : ℝ) (T : H →L[ℂ] H) : r • T = (r : ℂ) • T := by
  rw [← algebraMap_smul ℂ r T, Complex.coe_algebraMap]

private lemma pow_smul_of_three_proj {T P₀ P₁ P₂ : H →L[ℂ] H} {c μ₁ μ₂ : ℂ}
    (hsum : P₀ + P₁ + P₂ = ContinuousLinearMap.id ℂ H)
    (h0 : T.comp P₀ = 0) (h1 : T.comp P₁ = μ₁ • P₁) (h2 : T.comp P₂ = μ₂ • P₂) (n : ℕ) :
    (c • T) ^ n = (if n = 0 then P₀ else 0) + (c * μ₁) ^ n • P₁ + (c * μ₂) ^ n • P₂ := by
  induction n with
  | zero => simp [pow_zero, ContinuousLinearMap.one_def, hsum]
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ih]
    have h0' : (c • T).comp (if n = 0 then P₀ else 0) = 0 := by
      split_ifs <;> simp [ContinuousLinearMap.smul_comp, h0]
    simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, h0', h1, h2, zero_add, Nat.succ_ne_zero, ↓reduceIte,
      smul_smul]
    rw [← pow_succ, ← pow_succ]

private lemma exp_smul_of_three_proj {T P₀ P₁ P₂ : H →L[ℂ] H} (c μ₁ μ₂ : ℂ)
    (hsum : P₀ + P₁ + P₂ = ContinuousLinearMap.id ℂ H)
    (h0 : T.comp P₀ = 0) (h1 : T.comp P₁ = μ₁ • P₁) (h2 : T.comp P₂ = μ₂ • P₂) :
    NormedSpace.exp (c • T) = P₀ + Complex.exp (c * μ₁) • P₁ + Complex.exp (c * μ₂) • P₂ := by
  have hterm : ∀ n : ℕ,
      (n !⁻¹ : ℂ) • (c • T) ^ n =
        (if n = 0 then P₀ else 0) + ((n !⁻¹ : ℂ) * (c * μ₁) ^ n) • P₁ +
          ((n !⁻¹ : ℂ) * (c * μ₂) ^ n) • P₂ := by
    intro n
    rw [pow_smul_of_three_proj hsum h0 h1 h2 n, smul_add, smul_add, smul_smul, smul_smul]
    congr 2; split_ifs with hn <;> simp [hn]
  have hs0 : HasSum (fun n : ℕ ↦ if n = 0 then P₀ else (0 : H →L[ℂ] H)) P₀ :=
    hasSum_ite_eq 0 P₀
  have hs1 : HasSum (fun n : ℕ ↦ ((n !⁻¹ : ℂ) * (c * μ₁) ^ n) • P₁)
      (Complex.exp (c * μ₁) • P₁) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c * μ₁)).smul_const P₁
  have hs2 : HasSum (fun n : ℕ ↦ ((n !⁻¹ : ℂ) * (c * μ₂) ^ n) • P₂)
      (Complex.exp (c * μ₂) • P₂) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c * μ₂)).smul_const P₂
  rw [NormedSpace.exp_eq_tsum ℂ]
  exact (by simpa only [← hterm] using (hs0.add hs1).add hs2 :
    HasSum (fun n : ℕ ↦ (n !⁻¹ : ℂ) • (c • T) ^ n)
      (P₀ + Complex.exp (c * μ₁) • P₁ + Complex.exp (c * μ₂) • P₂)).tsum_eq

private lemma exp_smul_unitaryGenerator_eq_proj {a b : H} (hH : bigInner a b ≠ 0) (θ : ℝ) :
    NormedSpace.exp ((θ / bigMetric a b) • unitaryGenerator a b) =
      projZero a b +
        Complex.exp
          (-(Complex.I * (symplecticForm a b : ℂ) * (θ : ℂ) / (bigMetric a b : ℂ)) -
            Complex.I * (θ : ℂ)) • projOne a b +
        Complex.exp
          (-(Complex.I * (symplecticForm a b : ℂ) * (θ : ℂ) / (bigMetric a b : ℂ)) +
            Complex.I * (θ : ℂ)) • projTwo a b := by
  have hGne : (bigMetric a b : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (bigMetric_pos_of_bigInner_ne_zero hH).ne'
  rw [smul_real_eq_ofReal_exp,
    exp_smul_of_three_proj (((θ / bigMetric a b : ℝ) : ℂ)) (eigOne a b) (eigTwo a b)
      (projZero_add_projOne_add_projTwo hH) unitaryGenerator_comp_projZero
      unitaryGenerator_comp_projOne unitaryGenerator_comp_projTwo]
  have he1 : ((θ / bigMetric a b : ℝ) : ℂ) * eigOne a b =
      -(Complex.I * (symplecticForm a b : ℂ) * (θ : ℂ) / (bigMetric a b : ℂ)) -
        Complex.I * (θ : ℂ) := by
    rw [eigOne_def, Complex.ofReal_div]; field_simp [hGne]; ring
  have he2 : ((θ / bigMetric a b : ℝ) : ℂ) * eigTwo a b =
      -(Complex.I * (symplecticForm a b : ℂ) * (θ : ℂ) / (bigMetric a b : ℂ)) +
        Complex.I * (θ : ℂ) := by
    rw [eigTwo_def, Complex.ofReal_div]; field_simp [hGne]; ring
  rw [he1, he2]

/-- Closed-form exponential formula for `NormedSpace.exp ((θ / G) • unitaryGenerator a b)` in the
non-collinear regime `H(a, b) ≠ 0`. -/
theorem exp_smul_unitaryGenerator_closed_form {a b : H} (hH : bigInner a b ≠ 0) (θ : ℝ) :
    NormedSpace.exp ((θ / bigMetric a b) • unitaryGenerator a b) =
      ContinuousLinearMap.id ℂ H +
        ((bigInnerSq a b : ℂ)⁻¹ *
          (2 * Complex.I * (symplecticForm a b : ℂ) +
            Complex.exp (-(Complex.I * (symplecticForm a b : ℂ) * (θ : ℂ) /
              (bigMetric a b : ℂ))) *
              (((bigMetric a b : ℂ) + (symplecticForm a b : ℂ) ^ 2 / (bigMetric a b : ℂ)) *
                (Real.sin θ : ℂ) -
                2 * Complex.I * (symplecticForm a b : ℂ) * (Real.cos θ : ℂ)))) •
          unitaryGenerator a b +
        ((bigInnerSq a b : ℂ)⁻¹ *
          (1 - Complex.exp (-(Complex.I * (symplecticForm a b : ℂ) * (θ : ℂ) /
              (bigMetric a b : ℂ))) *
            ((Real.cos θ : ℂ) +
              Complex.I * (symplecticForm a b : ℂ) / (bigMetric a b : ℂ) *
                (Real.sin θ : ℂ)))) •
          ((unitaryGenerator a b).comp (unitaryGenerator a b)) := by
  let T := unitaryGenerator a b; let T2 := T.comp T; let Iop := ContinuousLinearMap.id ℂ H
  let G : ℂ := (bigMetric a b : ℂ); let ω : ℂ := (symplecticForm a b : ℂ)
  let H2 : ℂ := (bigInnerSq a b : ℂ)
  let E := Complex.exp (-(Complex.I * ω * (θ : ℂ) / G))
  have hGne : G ≠ 0 := Complex.ofReal_ne_zero.mpr (bigMetric_pos_of_bigInner_ne_zero hH).ne'
  have hH2ne : H2 ≠ 0 := Complex.ofReal_ne_zero.mpr (by rw [← bigInner_sq]; exact pow_ne_zero 2 hH)
  have hG2 : G ^ 2 = H2 + ω ^ 2 := by
    have h := bigMetric_sq a b; rw [bigMetricSq_def] at h; dsimp [G, H2, ω]; exact_mod_cast h
  have hH2eq : H2 = (G + ω) * (G - ω) := by linear_combination -hG2
  have hGpω : G + ω ≠ 0 := right_ne_zero_of_mul (by
    dsimp [G, ω]; rw [← eigOne_def]; exact eigOne_ne_zero hH)
  have hGmω : G - ω ≠ 0 := right_ne_zero_of_mul (by
    dsimp [G, ω]; rw [← eigTwo_def]; exact eigTwo_ne_zero hH)
  have hp0 : projZero a b = Iop + (H2⁻¹ * (2 * Complex.I * ω)) • T + H2⁻¹ • T2 := by
    have hquad : (T - eigOne a b • Iop).comp (T - eigTwo a b • Iop) =
        T2 + (2 * Complex.I * ω) • T + H2 • Iop := by
      ext c
      simp only [ContinuousLinearMap.comp_apply, sub_apply, add_apply, smul_apply,
        ContinuousLinearMap.id_apply, map_sub, map_smul, T, T2, Iop]
      have hsum : -(eigOne a b + eigTwo a b) = 2 * Complex.I * ω := by
        rw [eigOne_add_eigTwo]; ring
      have hmul : eigOne a b * eigTwo a b = H2 := eigOne_mul_eigTwo a b
      rw [← hsum, ← hmul]; module
    rw [projZero_def, hquad, eigOne_mul_eigTwo]
    dsimp [H2]
    rw [smul_add, smul_add, smul_smul, smul_real_eq_ofReal_exp (bigInnerSq a b) Iop, smul_smul,
      inv_mul_cancel₀ hH2ne, one_smul]
    module
  have hp1 : projOne a b =
      (-(G - ω) / (2 * G * H2) * (-Complex.I * (G - ω))) • T +
        (-(G - ω) / (2 * G * H2)) • T2 := by
    have hinv : (eigOne a b * (eigOne a b - eigTwo a b))⁻¹ = -(G - ω) / (2 * G * H2) := by
      have hden : eigOne a b * (eigOne a b - eigTwo a b) = -2 * G * (G + ω) := by
        rw [eigOne_sub_eigTwo, eigOne_def]
        linear_combination (2 * G * (G + ω)) * Complex.I_sq
      rw [hden, hH2eq]; field_simp [hGne, hGpω, hGmω]
    have hcomp : T.comp (T - eigTwo a b • Iop) = T2 + (-Complex.I * (G - ω)) • T := by
      ext c
      simp only [ContinuousLinearMap.comp_apply, sub_apply, add_apply, smul_apply,
        ContinuousLinearMap.id_apply, map_sub, map_smul, eigTwo_def, T, T2, Iop, G, ω]
      module
    rw [projOne_def, hcomp, hinv, smul_add, smul_smul, add_comm]
  have hp2 : projTwo a b =
      (-(G + ω) / (2 * G * H2) * (Complex.I * (G + ω))) • T +
        (-(G + ω) / (2 * G * H2)) • T2 := by
    have hinv : (eigTwo a b * (eigTwo a b - eigOne a b))⁻¹ = -(G + ω) / (2 * G * H2) := by
      have hden : eigTwo a b * (eigTwo a b - eigOne a b) = -2 * G * (G - ω) := by
        have hsub : eigTwo a b - eigOne a b = 2 * Complex.I * G := by
          linear_combination -(eigOne_sub_eigTwo a b)
        rw [hsub, eigTwo_def]; linear_combination (2 * G * (G - ω)) * Complex.I_sq
      rw [hden, hH2eq]; field_simp [hGne, hGpω, hGmω]
    have hcomp : T.comp (T - eigOne a b • Iop) = T2 + (Complex.I * (G + ω)) • T := by
      ext c
      simp only [ContinuousLinearMap.comp_apply, sub_apply, add_apply, smul_apply,
        ContinuousLinearMap.id_apply, map_sub, map_smul, eigOne_def, T, T2, Iop, G, ω]
      module
    rw [projTwo_def, hcomp, hinv, smul_add, smul_smul, add_comm]
  have hexp_sub : Complex.exp (-(Complex.I * ω * (θ : ℂ) / G) - Complex.I * (θ : ℂ)) =
      E * ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ)) := by
    rw [sub_eq_add_neg, Complex.exp_add,
      show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp [E, sub_eq_add_neg, mul_comm]
  have hexp_add : Complex.exp (-(Complex.I * ω * (θ : ℂ) / G) + Complex.I * (θ : ℂ)) =
      E * ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) := by
    rw [Complex.exp_add, show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
      Complex.exp_mul_I]
    simp [E, mul_comm]
  rw [exp_smul_unitaryGenerator_eq_proj hH θ, hexp_sub, hexp_add]
  change projZero a b +
      (E * ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ))) • projOne a b +
      (E * ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ))) • projTwo a b =
    Iop + (H2⁻¹ * (2 * Complex.I * ω +
        E * ((G + ω ^ 2 / G) * (Real.sin θ : ℂ) - 2 * Complex.I * ω * (Real.cos θ : ℂ)))) • T +
      (H2⁻¹ * (1 - E * ((Real.cos θ : ℂ) + Complex.I * ω / G * (Real.sin θ : ℂ)))) • T2
  rw [hp0, hp1, hp2]
  have hcT :
      H2⁻¹ * (2 * Complex.I * ω) +
        (E * ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ))) *
          (-(G - ω) / (2 * G * H2) * (-Complex.I * (G - ω))) +
        (E * ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ))) *
          (-(G + ω) / (2 * G * H2) * (Complex.I * (G + ω))) =
      H2⁻¹ * (2 * Complex.I * ω +
        E * ((G + ω ^ 2 / G) * (Real.sin θ : ℂ) - 2 * Complex.I * ω * (Real.cos θ : ℂ))) := by
    field_simp [hGne, hH2ne]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hcT2 :
      H2⁻¹ + (E * ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ))) * (-(G - ω) / (2 * G * H2)) +
        (E * ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ))) * (-(G + ω) / (2 * G * H2)) =
      H2⁻¹ * (1 - E * ((Real.cos θ : ℂ) + Complex.I * ω / G * (Real.sin θ : ℂ))) := by
    field_simp [hGne, hH2ne]
    ring
  calc
    Iop + (H2⁻¹ * (2 * Complex.I * ω)) • T + H2⁻¹ • T2 +
        (E * ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ))) •
          ((-(G - ω) / (2 * G * H2) * (-Complex.I * (G - ω))) • T +
            (-(G - ω) / (2 * G * H2)) • T2) +
        (E * ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ))) •
          ((-(G + ω) / (2 * G * H2) * (Complex.I * (G + ω))) • T +
            (-(G + ω) / (2 * G * H2)) • T2)
        = Iop +
            (H2⁻¹ * (2 * Complex.I * ω) +
              (E * ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ))) *
                (-(G - ω) / (2 * G * H2) * (-Complex.I * (G - ω))) +
              (E * ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ))) *
                (-(G + ω) / (2 * G * H2) * (Complex.I * (G + ω)))) • T +
            (H2⁻¹ +
              (E * ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ))) *
                (-(G - ω) / (2 * G * H2)) +
              (E * ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ))) *
                (-(G + ω) / (2 * G * H2))) • T2 := by module
    _ = _ := by rw [hcT, hcT2]

/-- Rodrigues' rotation formula for `unitaryGenerator a b` when `H(a, b) ≠ 0` and
`ω(a, b) = 0`. -/
theorem exp_smul_unitaryGenerator_rodrigues {a b : H}
    (hH : bigInner a b ≠ 0) (hω : symplecticForm a b = 0) (θ : ℝ) :
    NormedSpace.exp ((θ / bigMetric a b) • unitaryGenerator a b) =
      ContinuousLinearMap.id ℂ H +
        ((Real.sin θ / bigMetric a b : ℝ) : ℂ) • unitaryGenerator a b +
        (((1 - Real.cos θ) / bigMetric a b ^ 2 : ℝ) : ℂ) •
          ((unitaryGenerator a b).comp (unitaryGenerator a b)) := by
  have hGne : (bigMetric a b : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (bigMetric_pos_of_bigInner_ne_zero hH).ne'
  have hH2 : (bigInnerSq a b : ℂ) = (bigMetric a b : ℂ) ^ 2 := by
    have h := bigMetric_sq a b; rw [bigMetricSq_def, hω, zero_pow two_ne_zero, add_zero] at h
    exact_mod_cast h.symm
  rw [exp_smul_unitaryGenerator_closed_form hH θ, hω, hH2]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_div, neg_zero, Complex.exp_zero,
    one_mul, zero_add, sub_zero, zero_pow two_ne_zero, add_zero, Complex.ofReal_div,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
  congr 2
  · field_simp [hGne]
  · field_simp [hGne]

private lemma exp_edge_smul_unitaryGenerator_eq_proj {a b : H}
    (hH : bigInner a b = 0) (ht : unitaryGenerator a b ≠ 0) (θ : ℝ) :
    NormedSpace.exp ((θ / symplecticForm a b) • unitaryGenerator a b) =
      edgeProjZero a b + Complex.exp (-2 * Complex.I * (θ : ℂ)) • edgeProjOne a b := by
  have hωc : (symplecticForm a b : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (symplecticForm_ne_zero_of_bigInner_eq_zero hH ht)
  rw [smul_real_eq_ofReal_exp]
  have h3 := exp_smul_of_three_proj (P₂ := 0) (((θ / symplecticForm a b : ℝ) : ℂ))
    (-2 * Complex.I * (symplecticForm a b : ℂ)) 0
    (by simpa using edgeProjZero_add_edgeProjOne hH ht)
    (unitaryGenerator_comp_edgeProjZero hH) (unitaryGenerator_comp_edgeProjOne hH) (by simp)
  have hmul : ((θ / symplecticForm a b : ℝ) : ℂ) * (-2 * Complex.I * (symplecticForm a b : ℂ)) =
      -2 * Complex.I * (θ : ℂ) := by
    rw [Complex.ofReal_div]; field_simp [hωc]
  rw [hmul, smul_zero, add_zero] at h3
  exact h3

/-- Closed-form exponential formula in the collinear regime `H(a, b) = 0`,
`unitaryGenerator a b ≠ 0`. -/
theorem exp_edge_smul_unitaryGenerator_closed_form {a b : H}
    (hH : bigInner a b = 0) (ht : unitaryGenerator a b ≠ 0) (θ : ℝ) :
    NormedSpace.exp ((θ / symplecticForm a b) • unitaryGenerator a b) =
      ContinuousLinearMap.id ℂ H +
        (Complex.exp (-Complex.I * (θ : ℂ)) * (Real.sin θ : ℂ) /
          (symplecticForm a b : ℂ)) • unitaryGenerator a b := by
  have hωc : (symplecticForm a b : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (symplecticForm_ne_zero_of_bigInner_eq_zero hH ht)
  have h2Iω : (2 * Complex.I * (symplecticForm a b : ℂ)) ≠ 0 := by simp [Complex.I_ne_zero, hωc]
  have hp0 : edgeProjZero a b = ContinuousLinearMap.id ℂ H +
      (2 * Complex.I * (symplecticForm a b : ℂ))⁻¹ • unitaryGenerator a b := by
    rw [edgeProjZero_def, smul_add, smul_smul, inv_mul_cancel₀ h2Iω, one_smul, add_comm]
  have hp1 : edgeProjOne a b =
      (-(2 * Complex.I * (symplecticForm a b : ℂ))⁻¹) • unitaryGenerator a b := by
    rw [edgeProjOne_def]; congr 1; field_simp [hωc, Complex.I_ne_zero]
  have htrig : 1 - Complex.exp (-2 * Complex.I * (θ : ℂ)) =
      Complex.exp (-Complex.I * (θ : ℂ)) * (2 * Complex.I * (Real.sin θ : ℂ)) := by
    have hdiff : Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-Complex.I * (θ : ℂ)) =
        2 * Complex.I * (Real.sin θ : ℂ) := by
      rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
        show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I]
      simp [sub_eq_add_neg]; ring
    rw [← hdiff, mul_sub, ← Complex.exp_add, ← Complex.exp_add,
      show -Complex.I * (θ : ℂ) + Complex.I * (θ : ℂ) = 0 by ring, Complex.exp_zero]
    ring_nf
  rw [exp_edge_smul_unitaryGenerator_eq_proj hH ht θ, hp0, hp1, add_assoc, smul_smul, ← add_smul]
  congr 2
  rw [show (2 * Complex.I * (symplecticForm a b : ℂ))⁻¹ + Complex.exp (-2 * Complex.I * (θ : ℂ)) *
      (-(2 * Complex.I * (symplecticForm a b : ℂ))⁻¹) =
      (2 * Complex.I * (symplecticForm a b : ℂ))⁻¹ *
        (1 - Complex.exp (-2 * Complex.I * (θ : ℂ))) by ring, htrig]
  field_simp [hωc, Complex.I_ne_zero]

private lemma spectral_mul_neg {P₀ P₁ P₂ : H →L[ℂ] H} {z₁ w₁ z₂ w₂ : ℂ}
    (hsum : P₀ + P₁ + P₂ = ContinuousLinearMap.id ℂ H)
    (h00 : P₀.comp P₀ = P₀) (h01 : P₀.comp P₁ = 0) (h02 : P₀.comp P₂ = 0)
    (h10 : P₁.comp P₀ = 0) (h11 : P₁.comp P₁ = P₁) (h12 : P₁.comp P₂ = 0)
    (h20 : P₂.comp P₀ = 0) (h21 : P₂.comp P₁ = 0) (h22 : P₂.comp P₂ = P₂)
    (hz1 : z₁ * w₁ = 1) (hz2 : z₂ * w₂ = 1) :
    (P₀ + z₁ • P₁ + z₂ • P₂) * (P₀ + w₁ • P₁ + w₂ • P₂) = 1 := by
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def]
  simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, h00, h01, h02, h10, h11, h12,
    h20, h21, h22, smul_zero, zero_add, add_zero, smul_smul]
  rw [mul_comm w₁ z₁, mul_comm w₂ z₂, hz1, hz2, one_smul, one_smul]
  exact hsum

private lemma spectral_inner_preserving {P₀ P₁ P₂ : H →L[ℂ] H} {z₀ z₁ z₂ : ℂ}
    (hsum : P₀ + P₁ + P₂ = ContinuousLinearMap.id ℂ H)
    (h00 : P₀.comp P₀ = P₀) (h01 : P₀.comp P₁ = 0) (h02 : P₀.comp P₂ = 0)
    (h10 : P₁.comp P₀ = 0) (h11 : P₁.comp P₁ = P₁) (h12 : P₁.comp P₂ = 0)
    (h20 : P₂.comp P₀ = 0) (h21 : P₂.comp P₁ = 0) (h22 : P₂.comp P₂ = P₂)
    (hH0 : ∀ u v : H, ⟪P₀ u, v⟫_ℂ = ⟪u, P₀ v⟫_ℂ)
    (hH1 : ∀ u v : H, ⟪P₁ u, v⟫_ℂ = ⟪u, P₁ v⟫_ℂ)
    (hH2 : ∀ u v : H, ⟪P₂ u, v⟫_ℂ = ⟪u, P₂ v⟫_ℂ)
    (hz0 : starRingEnd ℂ z₀ * z₀ = 1) (hz1 : starRingEnd ℂ z₁ * z₁ = 1)
    (hz2 : starRingEnd ℂ z₂ * z₂ = 1) (x y : H) :
    ⟪(z₀ • P₀ + z₁ • P₁ + z₂ • P₂) x, (z₀ • P₀ + z₁ • P₁ + z₂ • P₂) y⟫_ℂ = ⟪x, y⟫_ℂ := by
  have hflip : ∀ (P Q : H →L[ℂ] H), (∀ u v : H, ⟪P u, v⟫_ℂ = ⟪u, P v⟫_ℂ) →
      ⟪P x, Q y⟫_ℂ = ⟪x, (P.comp Q) y⟫_ℂ := fun P Q hP ↦ by
    simpa [ContinuousLinearMap.comp_apply] using hP x (Q y)
  simp only [add_apply, smul_apply, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right]
  rw [hflip P₀ P₀ hH0, hflip P₀ P₁ hH0, hflip P₀ P₂ hH0,
    hflip P₁ P₀ hH1, hflip P₁ P₁ hH1, hflip P₁ P₂ hH1,
    hflip P₂ P₀ hH2, hflip P₂ P₁ hH2, hflip P₂ P₂ hH2,
    h00, h01, h02, h10, h11, h12, h20, h21, h22]
  simp only [zero_apply, inner_zero_right, mul_zero, add_zero, zero_add]
  have h0' : z₀ * (starRingEnd ℂ z₀ * ⟪x, P₀ y⟫_ℂ) = ⟪x, P₀ y⟫_ℂ := by
    rw [← mul_assoc, mul_comm z₀, hz0, one_mul]
  have h1' : z₁ * (starRingEnd ℂ z₁ * ⟪x, P₁ y⟫_ℂ) = ⟪x, P₁ y⟫_ℂ := by
    rw [← mul_assoc, mul_comm z₁, hz1, one_mul]
  have h2' : z₂ * (starRingEnd ℂ z₂ * ⟪x, P₂ y⟫_ℂ) = ⟪x, P₂ y⟫_ℂ := by
    rw [← mul_assoc, mul_comm z₂, hz2, one_mul]
  rw [h0', h1', h2', ← inner_add_right, ← inner_add_right, ← add_apply,
    ← add_apply, hsum, ContinuousLinearMap.id_apply]

private lemma exp_I_mul_real_conj_mul (r : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * (r : ℂ))) *
      Complex.exp (Complex.I * (r : ℂ)) = 1 := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]; simp

private lemma exp_smul_unitaryGenerator_mul_neg (a b : H) (s : ℝ) :
    NormedSpace.exp (s • unitaryGenerator a b) *
      NormedSpace.exp ((-s) • unitaryGenerator a b) = 1 := by
  by_cases ht : unitaryGenerator a b = 0
  · simp [ht]
  · by_cases hH : bigInner a b = 0
    · have hω := symplecticForm_ne_zero_of_bigInner_eq_zero hH ht
      let θ : ℝ := s * symplecticForm a b
      have hs : θ / symplecticForm a b = s := mul_div_cancel_right₀ s hω
      have hns : (-θ) / symplecticForm a b = -s := by rw [neg_div, hs]
      rw [show s • unitaryGenerator a b =
            (θ / symplecticForm a b) • unitaryGenerator a b by rw [hs],
        show (-s) • unitaryGenerator a b =
            ((-θ) / symplecticForm a b) • unitaryGenerator a b by rw [hns],
        exp_edge_smul_unitaryGenerator_eq_proj hH ht θ,
        exp_edge_smul_unitaryGenerator_eq_proj hH ht (-θ)]
      rcases (edgeProjZero_edgeProjOne_rel_hermitian hH ht).1 with
        ⟨h00, h01, h10, h11⟩
      simpa using spectral_mul_neg (P₂ := (0 : H →L[ℂ] H)) (z₂ := (1 : ℂ)) (w₂ := (1 : ℂ))
        (by simpa using edgeProjZero_add_edgeProjOne hH ht) h00 h01 (by simp) h10 h11 (by simp)
        (by simp) (by simp) (by simp) (by rw [← Complex.exp_add]; simp) (mul_one 1)
    · have hG := (bigMetric_pos_of_bigInner_ne_zero hH).ne'
      let θ : ℝ := s * bigMetric a b
      have hs : θ / bigMetric a b = s := mul_div_cancel_right₀ s hG
      have hns : (-θ) / bigMetric a b = -s := by rw [neg_div, hs]
      rw [show s • unitaryGenerator a b = (θ / bigMetric a b) • unitaryGenerator a b by rw [hs],
        show (-s) • unitaryGenerator a b =
          ((-θ) / bigMetric a b) • unitaryGenerator a b by rw [hns],
        exp_smul_unitaryGenerator_eq_proj hH θ, exp_smul_unitaryGenerator_eq_proj hH (-θ)]
      rcases projZero_projOne_projTwo_rel hH with
        ⟨⟨h00, h01, h02⟩, ⟨h10, h11, h12⟩, ⟨h20, h21, h22⟩⟩
      refine spectral_mul_neg (projZero_add_projOne_add_projTwo hH)
        h00 h01 h02 h10 h11 h12 h20 h21 h22 ?_ ?_
      · rw [← Complex.exp_add, show -(Complex.I * (symplecticForm a b : ℂ) * (θ : ℂ) /
            (bigMetric a b : ℂ)) - Complex.I * (θ : ℂ) +
            (-(Complex.I * (symplecticForm a b : ℂ) * ((-θ : ℝ) : ℂ) / (bigMetric a b : ℂ)) -
              Complex.I * ((-θ : ℝ) : ℂ)) = 0 by push_cast; ring, Complex.exp_zero]
      · rw [← Complex.exp_add, show -(Complex.I * (symplecticForm a b : ℂ) * (θ : ℂ) /
            (bigMetric a b : ℂ)) + Complex.I * (θ : ℂ) +
            (-(Complex.I * (symplecticForm a b : ℂ) * ((-θ : ℝ) : ℂ) / (bigMetric a b : ℂ)) +
              Complex.I * ((-θ : ℝ) : ℂ)) = 0 by push_cast; ring, Complex.exp_zero]

private lemma exp_smul_unitaryGenerator_inner_preserving (a b : H) (s : ℝ) (x y : H) :
    ⟪NormedSpace.exp (s • unitaryGenerator a b) x,
      NormedSpace.exp (s • unitaryGenerator a b) y⟫_ℂ = ⟪x, y⟫_ℂ := by
  by_cases ht : unitaryGenerator a b = 0
  · simp [ht]
  · by_cases hH : bigInner a b = 0
    · have hω := symplecticForm_ne_zero_of_bigInner_eq_zero hH ht
      let θ : ℝ := s * symplecticForm a b
      rw [← mul_div_cancel_right₀ s hω, show (s * symplecticForm a b) / symplecticForm a b =
          θ / symplecticForm a b from rfl, exp_edge_smul_unitaryGenerator_eq_proj hH ht θ]
      have h1 : edgeProjZero a b +
          Complex.exp (-2 * Complex.I * (θ : ℂ)) • edgeProjOne a b =
          (1 : ℂ) • edgeProjZero a b +
            Complex.exp (Complex.I * ((-2 * θ : ℝ) : ℂ)) • edgeProjOne a b +
            (1 : ℂ) • (0 : H →L[ℂ] H) := by
        have hex : -2 * Complex.I * (θ : ℂ) = Complex.I * ((-2 * θ : ℝ) : ℂ) := by
          push_cast; ring
        rw [hex]
        simp
      rcases edgeProjZero_edgeProjOne_rel_hermitian hH ht with
        ⟨⟨h00, h01, h10, h11⟩, hh0, hh1⟩
      rw [h1]
      exact spectral_inner_preserving (by simpa using edgeProjZero_add_edgeProjOne hH ht)
        h00 h01 (by simp) h10 h11 (by simp) (by simp) (by simp) (by simp)
        hh0 hh1 (fun _ _ ↦ by simp) (by simp) (exp_I_mul_real_conj_mul (-2 * θ)) (by simp) x y
    · have hG := (bigMetric_pos_of_bigInner_ne_zero hH).ne'
      let θ : ℝ := s * bigMetric a b
      rw [← mul_div_cancel_right₀ s hG, show (s * bigMetric a b) / bigMetric a b =
          θ / bigMetric a b from rfl, exp_smul_unitaryGenerator_eq_proj hH θ]
      have hz1 : -(Complex.I * (symplecticForm a b : ℂ) * (θ : ℂ) / (bigMetric a b : ℂ)) -
          Complex.I * (θ : ℂ) =
          Complex.I * ((-(symplecticForm a b * θ / bigMetric a b + θ) : ℝ) : ℂ) := by
        push_cast; ring
      have hz2 : -(Complex.I * (symplecticForm a b : ℂ) * (θ : ℂ) / (bigMetric a b : ℂ)) +
          Complex.I * (θ : ℂ) =
          Complex.I * ((-(symplecticForm a b * θ / bigMetric a b) + θ : ℝ) : ℂ) := by
        push_cast; ring
      rcases projZero_projOne_projTwo_rel hH with
        ⟨⟨h00, h01, h02⟩, ⟨h10, h11, h12⟩, ⟨h20, h21, h22⟩⟩
      rcases projZero_projOne_projTwo_hermitian (a := a) (b := b) with ⟨hh0, hh1, hh2⟩
      rw [hz1, hz2, ← one_smul ℂ (projZero a b)]
      exact spectral_inner_preserving (projZero_add_projOne_add_projTwo hH)
        h00 h01 h02 h10 h11 h12 h20 h21 h22 hh0 hh1 hh2
        (by simp) (exp_I_mul_real_conj_mul _) (exp_I_mul_real_conj_mul _) x y

private noncomputable def expLinearEquiv (a b : H) (s : ℝ) : H ≃ₗ[ℂ] H where
  toFun := ⇑(NormedSpace.exp (s • unitaryGenerator a b) : H →L[ℂ] H)
  invFun := ⇑(NormedSpace.exp ((-s) • unitaryGenerator a b) : H →L[ℂ] H)
  map_add' x y := map_add _ x y
  map_smul' c x := map_smul _ c x
  left_inv x := by
    have h := congrArg (fun T : H →L[ℂ] H ↦ T x) (exp_smul_unitaryGenerator_mul_neg a b (-s))
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, neg_neg] at h
    exact h
  right_inv x := by
    have h := congrArg (fun T : H →L[ℂ] H ↦ T x) (exp_smul_unitaryGenerator_mul_neg a b s)
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] at h
    exact h

/-- The unitary linear isometric equivalence `H ≃ₗᵢ[ℂ] H` induced by
`NormedSpace.exp (s • unitaryGenerator a b)` without requiring completeness of `H`. -/
noncomputable def expUnitaryEquiv (a b : H) (s : ℝ) : H ≃ₗᵢ[ℂ] H :=
  (expLinearEquiv a b s).isometryOfInner fun x y ↦ by
    simpa [expLinearEquiv] using exp_smul_unitaryGenerator_inner_preserving a b s x y

/-- Action of `expUnitaryEquiv a b s` on `x`. -/
@[simp]
theorem expUnitaryEquiv_apply (a b : H) (s : ℝ) (x : H) :
    expUnitaryEquiv a b s x = NormedSpace.exp (s • unitaryGenerator a b) x := by
  simp [expUnitaryEquiv, expLinearEquiv]

/-- Underlying continuous linear map of `expUnitaryEquiv a b s`. -/
@[simp]
theorem expUnitaryEquiv_toContinuousLinearMap (a b : H) (s : ℝ) :
    (expUnitaryEquiv a b s).toLinearIsometry.toContinuousLinearMap =
      NormedSpace.exp (s • unitaryGenerator a b) := by
  ext x; simp

/-- On a complete space, `NormedSpace.exp (s • unitaryGenerator a b)` lies in
`unitary (H →L[ℂ] H)`. -/
theorem exp_smul_unitaryGenerator_mem_unitary [CompleteSpace H] (a b : H) (s : ℝ) :
    NormedSpace.exp (s • unitaryGenerator a b) ∈ unitary (H →L[ℂ] H) := by
  have hstar : star (NormedSpace.exp (s • unitaryGenerator a b)) =
      NormedSpace.exp ((-s) • unitaryGenerator a b) := by
    rw [smul_real_eq_ofReal_exp, NormedSpace.star_exp, star_smul,
      ContinuousLinearMap.star_eq_adjoint, unitaryGenerator_adjoint, Complex.star_def,
      Complex.conj_ofReal, smul_neg, ← neg_smul, ← Complex.ofReal_neg,
      ← smul_real_eq_ofReal_exp]
  rw [Unitary.mem_iff, hstar]
  exact ⟨by simpa [neg_neg] using exp_smul_unitaryGenerator_mul_neg a b (-s),
    exp_smul_unitaryGenerator_mul_neg a b s⟩

end ClosedFormExponentialsAndUnitarity

section NondegeneracyWitnesses

/-- On any nontrivial complex inner product space, there exist `a, b : H` with
`unitaryGenerator a b ≠ 0`. -/
theorem exists_unitaryGenerator_ne_zero (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Nontrivial H] :
    ∃ a b : H, unitaryGenerator a b ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_ne (0 : H)
  refine ⟨a, Complex.I • a, fun h0 ↦ ?_⟩
  have h1 := congrArg (fun T : H →L[ℂ] H ↦ T a) h0
  simp only [unitaryGenerator_apply, inner_smul_left, Complex.conj_I, smul_smul,
    zero_apply] at h1
  have h2 : (2 * Complex.I * ⟪a, a⟫_ℂ) • a = 0 := by
    calc (2 * Complex.I * ⟪a, a⟫_ℂ) • a
        = (⟪a, a⟫_ℂ * Complex.I) • a - (-Complex.I * ⟪a, a⟫_ℂ) • a := by
          rw [← sub_smul]; congr 1; ring
      _ = 0 := h1
  rcases smul_eq_zero.mp h2 with hcoeff | ha0
  · exact mul_ne_zero (by norm_num [Complex.I_ne_zero]) (inner_self_ne_zero.mpr ha) hcoeff
  · exact ha ha0

/-- On `EuclideanSpace ℂ (Fin 2)`, the standard orthonormal vectors witness `bigInner a b ≠ 0`. -/
theorem exists_bigInner_ne_zero :
    ∃ a b : EuclideanSpace ℂ (Fin 2), bigInner a b ≠ 0 := by
  let a : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let b : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have ho := orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2))
  have ha1 : ‖a‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).norm_eq_one 0
  have hb1 : ‖b‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).norm_eq_one 1
  have hab : ⟪a, b⟫_ℂ = 0 := by simpa [a, b] using ho 0 1
  refine ⟨a, b, ?_⟩
  rw [bigInner_def, bigInnerSq_def, ha1, hb1, hab]
  norm_num

end NondegeneracyWitnesses

end InnerProductSpace
