module

public import PaperLib.Analysis.InnerProductSpace.RankOneUnitaryGenerator.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Annihilating Polynomials and Spectral Projectors for Rank-One Unitary Generators

Establishes the universal cubic annihilating polynomial `annihilatingPoly a b` in the
non-collinear regime `H(a, b) ≠ 0` and quadratic annihilating polynomial `edgeAnnihilatingPoly a b`
in the collinear regime `H(a, b) = 0`, together with the complete algebraic spectral projector
calculus (`projZero`, `projOne`, `projTwo` and `edgeProjZero`, `edgeProjOne`: identity resolution,
pairwise orthogonality, idempotence, eigenvalue relations, and Hermiticity).

## Main declarations

- `InnerProductSpace.aeval_annihilatingPoly`, `InnerProductSpace.aeval_edgeAnnihilatingPoly`:
  annihilating polynomial identities for `unitaryGenerator a b`.
- `InnerProductSpace.projZero_add_projOne_add_projTwo`,
  `InnerProductSpace.edgeProjZero_add_edgeProjOne`: spectral resolutions of the identity.
- `InnerProductSpace.unitaryGenerator_comp_projZero`,
  `InnerProductSpace.unitaryGenerator_comp_projOne`,
  `InnerProductSpace.unitaryGenerator_comp_projTwo`,
  `InnerProductSpace.unitaryGenerator_comp_edgeProjZero`,
  `InnerProductSpace.unitaryGenerator_comp_edgeProjOne`: spectral eigenvalue relations.
- `InnerProductSpace.projZero_hermitian`, `InnerProductSpace.projOne_hermitian`,
  `InnerProductSpace.projTwo_hermitian`, `InnerProductSpace.edgeProjZero_hermitian`,
  `InnerProductSpace.edgeProjOne_hermitian`: self-adjointness of all spectral projectors.

## Formalization notes

None.

## References

* Peter T. J. Bradshaw, Marcus Gouveia, Jonte R. Hance, *How to unitarily map between any two
  pure states with a single closed-form exponential*, arXiv:2604.16285 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace InnerProductSpace

open Polynomial
open scoped ComplexConjugate

section SpectralProjectorTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma inner_self_eq_norm_sq_complex (x : H) :
    ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by simp

private lemma bigInnerSq_eq_inner_aux (a b : H) :
    (bigInnerSq a b : ℂ) = ⟪a, a⟫_ℂ * ⟪b, b⟫_ℂ - ⟪a, b⟫_ℂ * ⟪b, a⟫_ℂ := by
  have ha : ⟪a, a⟫_ℂ = ((‖a‖ ^ 2 : ℝ) : ℂ) := by simp
  have hb : ⟪b, b⟫_ℂ = ((‖b‖ ^ 2 : ℝ) : ℂ) := by simp
  rw [bigInnerSq_def, ha, hb, ← inner_conj_symm b a, Complex.mul_conj', norm_inner_symm]
  push_cast; ring

private lemma symplecticForm_eq_div_two_I_aux (a b : H) :
    (symplecticForm a b : ℂ) = (⟪b, a⟫_ℂ - ⟪a, b⟫_ℂ) / (2 * Complex.I) := by
  have hre : (⟪b, a⟫_ℂ).re = (⟪a, b⟫_ℂ).re := by simpa using inner_re_symm (𝕜 := ℂ) b a
  have him : (⟪a, b⟫_ℂ).im = -(⟪b, a⟫_ℂ).im := by simpa using inner_im_symm (𝕜 := ℂ) a b
  apply Complex.ext
  · simp [symplecticForm_def, Complex.div_re, him]; ring
  · simp [Complex.div_im, hre]

private lemma inner_eq_metricG_sub_I_mul_symplecticForm_aux (a b : H) :
    ⟪a, b⟫_ℂ = (metricG a b : ℂ) - Complex.I * (symplecticForm a b : ℂ) := by
  have him : (⟪a, b⟫_ℂ).im = -(⟪b, a⟫_ℂ).im := by simpa using inner_im_symm (𝕜 := ℂ) a b
  apply Complex.ext <;> simp [metricG_def, symplecticForm_def, him]

private lemma inner_eq_metricG_add_I_mul_symplecticForm_aux (a b : H) :
    ⟪b, a⟫_ℂ = (metricG a b : ℂ) + Complex.I * (symplecticForm a b : ℂ) := by
  have hre : (⟪b, a⟫_ℂ).re = (⟪a, b⟫_ℂ).re := by simpa using inner_re_symm (𝕜 := ℂ) b a
  apply Complex.ext <;> simp [metricG_def, symplecticForm_def, hre]

private lemma aeval_C_mul (T : H →L[ℂ] H) (z : ℂ) (p : ℂ[X]) :
    Polynomial.aeval T (C z * p) = z • Polynomial.aeval T p := by
  rw [map_mul, aeval_C, Algebra.smul_def]

private lemma aeval_comm (T : H →L[ℂ] H) (p q : ℂ[X]) :
    (Polynomial.aeval T p).comp (Polynomial.aeval T q) =
      (Polynomial.aeval T q).comp (Polynomial.aeval T p) := by
  rw [← ContinuousLinearMap.mul_def, ← map_mul, mul_comm, map_mul, ContinuousLinearMap.mul_def]

private lemma aeval_comp_eq_zero_of_dvd {T : H →L[ℂ] H} {m p q : ℂ[X]}
    (hm : Polynomial.aeval T m = 0) (hdvd : m ∣ p * q) :
    (Polynomial.aeval T p).comp (Polynomial.aeval T q) = 0 := by
  rcases hdvd with ⟨r, hr⟩
  rw [← ContinuousLinearMap.mul_def, ← map_mul, hr, map_mul, hm, zero_mul]

private lemma aeval_quadFactorPoly_apply (a b c : H) :
    (Polynomial.aeval (unitaryGenerator a b) (quadFactorPoly a b)) c =
      unitaryGenerator a b (unitaryGenerator a b c) +
        (2 * Complex.I * (symplecticForm a b : ℂ)) • unitaryGenerator a b c +
        (bigInnerSq a b : ℂ) • c := by
  rw [quadFactorPoly_def, map_add, map_add, aeval_C_mul, map_pow, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, add_apply, add_apply, smul_apply, smul_apply,
    one_apply_eq_self, sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

private lemma quadFactorPoly_aeval_apply_mem_span {a b c : H}
    (hc : c ∈ Submodule.span ℂ ({a, b} : Set H)) :
    (Polynomial.aeval (unitaryGenerator a b) (quadFactorPoly a b)) c = 0 := by
  induction hc using Submodule.span_induction with
  | mem x hx =>
    rw [aeval_quadFactorPoly_apply]
    have hω : 2 * Complex.I * (symplecticForm a b : ℂ) = ⟪b, a⟫_ℂ - ⟪a, b⟫_ℂ := by
      rw [symplecticForm_eq_div_two_I_aux]
      have h2I : (2 * Complex.I : ℂ) ≠ 0 := by norm_num [Complex.I_ne_zero]
      field_simp [h2I]
    rw [hω, bigInnerSq_eq_inner_aux]
    rcases (Set.mem_insert_iff.mp hx) with rfl | hx'
    · simp only [unitaryGenerator_apply, map_sub, map_smul, smul_sub, smul_smul, sub_smul]; module
    · rcases Set.mem_singleton_iff.mp hx' with rfl
      simp only [unitaryGenerator_apply, map_sub, map_smul, smul_sub, smul_smul, sub_smul]; module
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul r x _ hx => simp [hx]

/-- Universal cubic annihilating identity for `unitaryGenerator a b`. -/
theorem aeval_annihilatingPoly (a b : H) :
    Polynomial.aeval (unitaryGenerator a b) (annihilatingPoly a b) = 0 := by
  rw [annihilatingPoly_def, mul_comm, map_mul, aeval_X, ContinuousLinearMap.mul_def]
  ext c
  have hmem : unitaryGenerator a b c ∈ Submodule.span ℂ ({a, b} : Set H) := by
    rw [unitaryGenerator_apply]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  simpa only [ContinuousLinearMap.comp_apply, zero_apply] using
    quadFactorPoly_aeval_apply_mem_span hmem

/-- Sum of the two nonzero characteristic roots `eigOne a b + eigTwo a b = -2i ω(a, b)`. -/
theorem eigOne_add_eigTwo (a b : H) :
    eigOne a b + eigTwo a b = -2 * Complex.I * (symplecticForm a b : ℂ) := by
  rw [eigOne_def, eigTwo_def]; ring

/-- Product of the two nonzero characteristic roots `eigOne a b * eigTwo a b = H(a, b)²`. -/
theorem eigOne_mul_eigTwo (a b : H) :
    eigOne a b * eigTwo a b = (bigInnerSq a b : ℂ) := by
  rw [eigOne_def, eigTwo_def]
  have hG : (bigMetric a b : ℂ) ^ 2 = (bigInnerSq a b : ℂ) + (symplecticForm a b : ℂ) ^ 2 := by
    have h := bigMetric_sq a b; rw [bigMetricSq_def] at h; exact_mod_cast h
  linear_combination (-(bigMetric a b : ℂ) ^ 2 + (symplecticForm a b : ℂ) ^ 2) *
    Complex.I_sq + hG

/-- Difference of the two nonzero characteristic roots `eigOne a b - eigTwo a b = -2i G(a, b)`. -/
theorem eigOne_sub_eigTwo (a b : H) :
    eigOne a b - eigTwo a b = -2 * Complex.I * (bigMetric a b : ℂ) := by
  rw [eigOne_def, eigTwo_def]; ring

/-- Strict positivity of `bigMetric a b` when `bigInner a b ≠ 0`. -/
theorem bigMetric_pos_of_bigInner_ne_zero {a b : H} (hH : bigInner a b ≠ 0) :
    0 < bigMetric a b := by
  rw [bigMetric_def, Real.sqrt_pos, bigMetricSq_def, ← bigInner_sq]
  exact add_pos_of_pos_of_nonneg (sq_pos_iff.mpr hH) (sq_nonneg _)

/-- Nonvanishing of `eigOne a b` when `bigInner a b ≠ 0`. -/
theorem eigOne_ne_zero {a b : H} (hH : bigInner a b ≠ 0) : eigOne a b ≠ 0 := by
  intro h
  have hmul := eigOne_mul_eigTwo a b
  rw [h, zero_mul, ← bigInner_sq] at hmul
  exact hH (by exact_mod_cast sq_eq_zero_iff.mp (by exact_mod_cast hmul.symm))

/-- Nonvanishing of `eigTwo a b` when `bigInner a b ≠ 0`. -/
theorem eigTwo_ne_zero {a b : H} (hH : bigInner a b ≠ 0) : eigTwo a b ≠ 0 := by
  intro h
  have hmul := eigOne_mul_eigTwo a b
  rw [h, mul_zero, ← bigInner_sq] at hmul
  exact hH (by exact_mod_cast sq_eq_zero_iff.mp (by exact_mod_cast hmul.symm))

/-- Distinctness `eigOne a b ≠ eigTwo a b` when `bigInner a b ≠ 0`. -/
theorem eigOne_ne_eigTwo {a b : H} (hH : bigInner a b ≠ 0) : eigOne a b ≠ eigTwo a b := by
  intro h
  have hsub := eigOne_sub_eigTwo a b; rw [h, sub_self] at hsub
  have h2I : (-2 * Complex.I : ℂ) ≠ 0 := by norm_num [Complex.I_ne_zero]
  have hG : (bigMetric a b : ℂ) = 0 := mul_left_cancel₀ h2I (by simpa using hsub.symm)
  exact (bigMetric_pos_of_bigInner_ne_zero hH).ne' (by exact_mod_cast hG)

/-- Linear factorization `quadFactorPoly a b = (X - C (eigOne a b)) * (X - C (eigTwo a b))`. -/
theorem quadFactorPoly_eq_factor (a b : H) :
    quadFactorPoly a b = (X - C (eigOne a b)) * (X - C (eigTwo a b)) := by
  rw [quadFactorPoly_def,
    show (2 * Complex.I * (symplecticForm a b : ℂ)) = -(eigOne a b + eigTwo a b) by
      rw [eigOne_add_eigTwo]; ring,
    ← eigOne_mul_eigTwo]
  simp only [map_neg, map_add, map_mul]; ring

/-- Linear factorization
`annihilatingPoly a b = X * (X - C (eigOne a b)) * (X - C (eigTwo a b))`. -/
theorem annihilatingPoly_eq_factor (a b : H) :
    annihilatingPoly a b = X * (X - C (eigOne a b)) * (X - C (eigTwo a b)) := by
  rw [annihilatingPoly_def, quadFactorPoly_eq_factor, mul_assoc]

private lemma eq_smul_of_bigInnerSq_eq_zero_aux {a b : H} (ha : a ≠ 0)
    (hH : bigInnerSq a b = 0) :
    b = (⟪a, b⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a := by
  have ha_sq : ((‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  let α : ℂ := ⟪a, b⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ)
  have hstar : star α = ⟪b, a⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [← starRingEnd_apply]; simp only [α, map_div₀, Complex.conj_ofReal, inner_conj_symm]
  have hinner : ⟪b - α • a, b - α • a⟫_ℂ = 0 := by
    have hH' : (bigInnerSq a b : ℂ) = 0 := by exact_mod_cast hH
    rw [bigInnerSq_eq_inner_aux, inner_self_eq_norm_sq_complex,
      inner_self_eq_norm_sq_complex] at hH'
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, hstar, inner_self_eq_norm_sq_complex]
    dsimp [α]; field_simp [ha_sq]; linear_combination hH'
  have hnorm : ‖b - α • a‖ ^ 2 = 0 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hinner]; simp
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

private lemma bigInnerSq_eq_zero_of_bigInner_eq_zero_aux {a b : H} (hH : bigInner a b = 0) :
    bigInnerSq a b = 0 := by
  rw [← bigInner_sq, hH, sq, mul_zero]

private lemma left_ne_zero_of_unitaryGenerator_ne_zero_aux {a b : H}
    (ht : unitaryGenerator a b ≠ 0) : a ≠ 0 := by
  rintro rfl; exact ht (unitaryGenerator_zero_left b)

/-- Nonvanishing of `symplecticForm a b` in the collinear non-degenerate regime
`H(a, b) = 0, unitaryGenerator a b ≠ 0`. -/
theorem symplecticForm_ne_zero_of_bigInner_eq_zero {a b : H}
    (hH : bigInner a b = 0) (ht : unitaryGenerator a b ≠ 0) : symplecticForm a b ≠ 0 := by
  intro hω
  have ha := left_ne_zero_of_unitaryGenerator_ne_zero_aux ht
  have hb : b = ((metricG a b : ℂ) / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a := by
    have h := eq_smul_of_bigInnerSq_eq_zero_aux ha
      (bigInnerSq_eq_zero_of_bigInner_eq_zero_aux hH)
    rwa [inner_eq_metricG_sub_I_mul_symplecticForm_aux, hω, Complex.ofReal_zero, mul_zero,
      sub_zero] at h
  apply ht; ext c
  rw [unitaryGenerator_apply, hb]
  simp [inner_smul_left, smul_smul, mul_comm]

private lemma unitaryGenerator_apply_left_of_bigInner_eq_zero_aux {a b : H}
    (hH : bigInner a b = 0) :
    unitaryGenerator a b a = (-2 * Complex.I * (symplecticForm a b : ℂ)) • a := by
  by_cases ha : a = 0
  · subst ha; simp
  · have ha_sq : ((‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
    have hb := eq_smul_of_bigInnerSq_eq_zero_aux ha
      (bigInnerSq_eq_zero_of_bigInner_eq_zero_aux hH)
    have hω : ⟪a, b⟫_ℂ - ⟪b, a⟫_ℂ = -2 * Complex.I * (symplecticForm a b : ℂ) := by
      rw [inner_eq_metricG_sub_I_mul_symplecticForm_aux,
        inner_eq_metricG_add_I_mul_symplecticForm_aux]
      ring
    rw [unitaryGenerator_apply, inner_self_eq_norm_sq_complex]
    nth_rw 1 [hb]
    rw [smul_smul, mul_div_cancel₀ _ ha_sq, ← sub_smul, hω]

/-- Quadratic annihilating identity in the collinear regime `H(a, b) = 0`. -/
theorem aeval_edgeAnnihilatingPoly {a b : H} (hH : bigInner a b = 0) :
    Polynomial.aeval (unitaryGenerator a b) (edgeAnnihilatingPoly a b) = 0 := by
  rw [edgeAnnihilatingPoly_def, edgeLinearPoly_def, map_mul, map_add, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def]
  by_cases ha : a = 0
  · subst ha; simp
  · have hb := eq_smul_of_bigInnerSq_eq_zero_aux ha
      (bigInnerSq_eq_zero_of_bigInner_eq_zero_aux hH)
    have hta := unitaryGenerator_apply_left_of_bigInner_eq_zero_aux hH
    ext c
    have htc : unitaryGenerator a b c =
        (⟪a, c⟫_ℂ * (⟪a, b⟫_ℂ / ((‖a‖ ^ 2 : ℝ) : ℂ)) - ⟪b, c⟫_ℂ) • a := by
      rw [unitaryGenerator_apply]; nth_rw 1 [hb]; rw [smul_smul, mul_comm ⟪a, c⟫_ℂ, sub_smul]
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      smul_apply, ContinuousLinearMap.id_apply,
      zero_apply, map_add, map_smul, htc, hta, smul_smul, ← add_smul]
    exact Eq.trans (congrArg (· • a) (by ring)) (zero_smul ℂ a)

private noncomputable def lagrangeZeroPoly (a b : H) : ℂ[X] :=
  C (eigOne a b * eigTwo a b)⁻¹ * ((X - C (eigOne a b)) * (X - C (eigTwo a b)))

private noncomputable def lagrangeOnePoly (a b : H) : ℂ[X] :=
  C (eigOne a b * (eigOne a b - eigTwo a b))⁻¹ * (X * (X - C (eigTwo a b)))

private noncomputable def lagrangeTwoPoly (a b : H) : ℂ[X] :=
  C (eigTwo a b * (eigTwo a b - eigOne a b))⁻¹ * (X * (X - C (eigOne a b)))

private lemma aeval_lagrangeZero (a b : H) :
    Polynomial.aeval (unitaryGenerator a b) (lagrangeZeroPoly a b) = projZero a b := by
  rw [lagrangeZeroPoly, aeval_C_mul, projZero_def]; congr 1
  simp only [map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def]

private lemma aeval_lagrangeOne (a b : H) :
    Polynomial.aeval (unitaryGenerator a b) (lagrangeOnePoly a b) = projOne a b := by
  rw [lagrangeOnePoly, aeval_C_mul, projOne_def]; congr 1
  simp only [map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def]

private lemma aeval_lagrangeTwo (a b : H) :
    Polynomial.aeval (unitaryGenerator a b) (lagrangeTwoPoly a b) = projTwo a b := by
  rw [lagrangeTwoPoly, aeval_C_mul, projTwo_def]; congr 1
  simp only [map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def]

/-- Resolution of the identity `projZero + projOne + projTwo = id` in the non-collinear regime
`H(a, b) ≠ 0`. -/
theorem projZero_add_projOne_add_projTwo {a b : H} (hH : bigInner a b ≠ 0) :
    projZero a b + projOne a b + projTwo a b = ContinuousLinearMap.id ℂ H := by
  have h1 := eigOne_ne_zero hH; have h2 := eigTwo_ne_zero hH
  have h12 := sub_ne_zero.mpr (eigOne_ne_eigTwo hH)
  have h21 := sub_ne_zero.mpr (eigOne_ne_eigTwo hH).symm
  let c0 : ℂ := (eigOne a b * eigTwo a b)⁻¹
  let c1 : ℂ := (eigOne a b * (eigOne a b - eigTwo a b))⁻¹
  let c2 : ℂ := (eigTwo a b * (eigTwo a b - eigOne a b))⁻¹
  have hc2 : c0 + c1 + c2 = 0 := by dsimp [c0, c1, c2]; field_simp [h1, h2, h12, h21]; ring
  have hc1 : -(c0 * (eigOne a b + eigTwo a b)) - c1 * eigTwo a b - c2 * eigOne a b = 0 := by
    dsimp [c0, c1, c2]; field_simp [h1, h2, h12, h21]; ring
  have hc0 : c0 * (eigOne a b * eigTwo a b) = 1 := by dsimp [c0]; field_simp [h1, h2]
  have hpoly : lagrangeZeroPoly a b + lagrangeOnePoly a b + lagrangeTwoPoly a b = 1 := by
    calc lagrangeZeroPoly a b + lagrangeOnePoly a b + lagrangeTwoPoly a b
        = C (c0 + c1 + c2) * X ^ 2 +
            C (-(c0 * (eigOne a b + eigTwo a b)) - c1 * eigTwo a b - c2 * eigOne a b) * X +
            C (c0 * (eigOne a b * eigTwo a b)) := by
          dsimp [lagrangeZeroPoly, lagrangeOnePoly, lagrangeTwoPoly, c0, c1, c2]
          simp only [map_add, map_sub, map_mul, map_neg]; ring
      _ = 1 := by rw [hc2, hc1, hc0]; simp
  have h := congrArg (Polynomial.aeval (unitaryGenerator a b)) hpoly
  simp only [map_add, map_one, aeval_lagrangeZero, aeval_lagrangeOne, aeval_lagrangeTwo] at h
  simpa [ContinuousLinearMap.one_def] using h

private noncomputable def edgeLagrangeZeroPoly (a b : H) : ℂ[X] :=
  C (2 * Complex.I * (symplecticForm a b : ℂ))⁻¹ *
    (X + C (2 * Complex.I * (symplecticForm a b : ℂ)))

private noncomputable def edgeLagrangeOnePoly (a b : H) : ℂ[X] :=
  C (-2 * Complex.I * (symplecticForm a b : ℂ))⁻¹ * X

private lemma aeval_edgeLagrangeZero (a b : H) :
    Polynomial.aeval (unitaryGenerator a b) (edgeLagrangeZeroPoly a b) = edgeProjZero a b := by
  rw [edgeLagrangeZeroPoly, aeval_C_mul, edgeProjZero_def]
  congr 1
  rw [map_add, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def]

private lemma aeval_edgeLagrangeOne (a b : H) :
    Polynomial.aeval (unitaryGenerator a b) (edgeLagrangeOnePoly a b) = edgeProjOne a b := by
  rw [edgeLagrangeOnePoly, aeval_C_mul, edgeProjOne_def]; congr 1; simp

/-- Resolution of the identity `edgeProjZero + edgeProjOne = id` in the collinear regime
`H(a, b) = 0, unitaryGenerator a b ≠ 0`. -/
theorem edgeProjZero_add_edgeProjOne {a b : H}
    (hH : bigInner a b = 0) (ht : unitaryGenerator a b ≠ 0) :
    edgeProjZero a b + edgeProjOne a b = ContinuousLinearMap.id ℂ H := by
  have hω := symplecticForm_ne_zero_of_bigInner_eq_zero hH ht
  have hα : (2 * Complex.I * (symplecticForm a b : ℂ)) ≠ 0 := by
    simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hω]
  have h1 : (2 * Complex.I * (symplecticForm a b : ℂ))⁻¹ +
      (-2 * Complex.I * (symplecticForm a b : ℂ))⁻¹ = 0 := by field_simp [hα]; ring
  have hpoly : edgeLagrangeZeroPoly a b + edgeLagrangeOnePoly a b = 1 := by
    calc edgeLagrangeZeroPoly a b + edgeLagrangeOnePoly a b
        = C ((2 * Complex.I * (symplecticForm a b : ℂ))⁻¹ +
            (-2 * Complex.I * (symplecticForm a b : ℂ))⁻¹) * X +
          C ((2 * Complex.I * (symplecticForm a b : ℂ))⁻¹ *
            (2 * Complex.I * (symplecticForm a b : ℂ))) := by
          dsimp [edgeLagrangeZeroPoly, edgeLagrangeOnePoly]; simp only [map_add, map_mul]; ring
      _ = 1 := by rw [h1, inv_mul_cancel₀ hα]; simp
  have h := congrArg (Polynomial.aeval (unitaryGenerator a b)) hpoly
  simp only [map_add, map_one, aeval_edgeLagrangeZero, aeval_edgeLagrangeOne] at h
  simpa [ContinuousLinearMap.one_def] using h

/-- Eigenvalue action `unitaryGenerator a b ∘ projZero a b = 0`. -/
theorem unitaryGenerator_comp_projZero {a b : H} :
    (unitaryGenerator a b).comp (projZero a b) = 0 := by
  rw [← aeval_X (R := ℂ) (unitaryGenerator a b), ← aeval_lagrangeZero]
  refine aeval_comp_eq_zero_of_dvd (aeval_annihilatingPoly a b)
    ⟨C (eigOne a b * eigTwo a b)⁻¹, ?_⟩
  rw [lagrangeZeroPoly, annihilatingPoly_eq_factor]; ring

/-- Eigenvalue action `unitaryGenerator a b ∘ projOne a b = eigOne a b • projOne a b`. -/
theorem unitaryGenerator_comp_projOne {a b : H} :
    (unitaryGenerator a b).comp (projOne a b) = eigOne a b • projOne a b := by
  have hz : (unitaryGenerator a b - eigOne a b • ContinuousLinearMap.id ℂ H).comp
      (projOne a b) = 0 := by
    have heq : unitaryGenerator a b - eigOne a b • ContinuousLinearMap.id ℂ H =
        Polynomial.aeval (unitaryGenerator a b) (X - C (eigOne a b)) := by
      simp [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def]
    rw [heq, ← aeval_lagrangeOne]
    refine aeval_comp_eq_zero_of_dvd (aeval_annihilatingPoly a b)
      ⟨C (eigOne a b * (eigOne a b - eigTwo a b))⁻¹, ?_⟩
    rw [lagrangeOnePoly, annihilatingPoly_eq_factor]; ring
  rwa [ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.id_comp, sub_eq_zero] at hz

/-- Eigenvalue action `unitaryGenerator a b ∘ projTwo a b = eigTwo a b • projTwo a b`. -/
theorem unitaryGenerator_comp_projTwo {a b : H} :
    (unitaryGenerator a b).comp (projTwo a b) = eigTwo a b • projTwo a b := by
  have hz : (unitaryGenerator a b - eigTwo a b • ContinuousLinearMap.id ℂ H).comp
      (projTwo a b) = 0 := by
    have heq : unitaryGenerator a b - eigTwo a b • ContinuousLinearMap.id ℂ H =
        Polynomial.aeval (unitaryGenerator a b) (X - C (eigTwo a b)) := by
      simp [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def]
    rw [heq, ← aeval_lagrangeTwo]
    refine aeval_comp_eq_zero_of_dvd (aeval_annihilatingPoly a b)
      ⟨C (eigTwo a b * (eigTwo a b - eigOne a b))⁻¹, ?_⟩
    rw [lagrangeTwoPoly, annihilatingPoly_eq_factor]; ring
  rwa [ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.id_comp, sub_eq_zero] at hz

/-- Eigenvalue action `unitaryGenerator a b ∘ edgeProjZero a b = 0` when `H(a, b) = 0`. -/
theorem unitaryGenerator_comp_edgeProjZero {a b : H} (hH : bigInner a b = 0) :
    (unitaryGenerator a b).comp (edgeProjZero a b) = 0 := by
  rw [← aeval_X (R := ℂ) (unitaryGenerator a b), ← aeval_edgeLagrangeZero]
  refine aeval_comp_eq_zero_of_dvd (aeval_edgeAnnihilatingPoly hH)
    ⟨C (2 * Complex.I * (symplecticForm a b : ℂ))⁻¹, ?_⟩
  rw [edgeLagrangeZeroPoly, edgeAnnihilatingPoly_def, edgeLinearPoly_def]; simp; ring

/-- Eigenvalue action `unitaryGenerator a b ∘ edgeProjOne a b = -2i ω • edgeProjOne a b` when
`H(a, b) = 0`. -/
theorem unitaryGenerator_comp_edgeProjOne {a b : H} (hH : bigInner a b = 0) :
    (unitaryGenerator a b).comp (edgeProjOne a b) =
      (-2 * Complex.I * (symplecticForm a b : ℂ)) • edgeProjOne a b := by
  have hz : (unitaryGenerator a b + (2 * Complex.I * (symplecticForm a b : ℂ)) •
      ContinuousLinearMap.id ℂ H).comp (edgeProjOne a b) = 0 := by
    have heq : unitaryGenerator a b + (2 * Complex.I * (symplecticForm a b : ℂ)) •
        ContinuousLinearMap.id ℂ H =
        Polynomial.aeval (unitaryGenerator a b)
          (X + C (2 * Complex.I * (symplecticForm a b : ℂ))) := by
      rw [map_add, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def]
    rw [heq, ← aeval_edgeLagrangeOne]
    refine aeval_comp_eq_zero_of_dvd (aeval_edgeAnnihilatingPoly hH)
      ⟨C (-2 * Complex.I * (symplecticForm a b : ℂ))⁻¹, ?_⟩
    rw [edgeLagrangeOnePoly, edgeAnnihilatingPoly_def, edgeLinearPoly_def]; simp; ring
  rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp,
    add_eq_zero_iff_eq_neg] at hz
  rw [hz, ← neg_smul]; ring_nf

/-- Pairwise orthogonality and idempotence of `projZero`, `projOne`, and `projTwo` when
`H(a, b) ≠ 0`. -/
theorem projZero_projOne_projTwo_rel {a b : H} (hH : bigInner a b ≠ 0) :
    ((projZero a b).comp (projZero a b) = projZero a b ∧
      (projZero a b).comp (projOne a b) = 0 ∧ (projZero a b).comp (projTwo a b) = 0) ∧
    ((projOne a b).comp (projZero a b) = 0 ∧
      (projOne a b).comp (projOne a b) = projOne a b ∧ (projOne a b).comp (projTwo a b) = 0) ∧
    ((projTwo a b).comp (projZero a b) = 0 ∧
      (projTwo a b).comp (projOne a b) = 0 ∧ (projTwo a b).comp (projTwo a b) = projTwo a b) := by
  have h01 : (projZero a b).comp (projOne a b) = 0 := by
    rw [← aeval_lagrangeZero, ← aeval_lagrangeOne]
    refine aeval_comp_eq_zero_of_dvd (aeval_annihilatingPoly a b)
      ⟨C ((eigOne a b * eigTwo a b)⁻¹ * (eigOne a b * (eigOne a b - eigTwo a b))⁻¹) *
        (X - C (eigTwo a b)), ?_⟩
    rw [lagrangeZeroPoly, lagrangeOnePoly, annihilatingPoly_eq_factor]; simp only [map_mul]; ring
  have h02 : (projZero a b).comp (projTwo a b) = 0 := by
    rw [← aeval_lagrangeZero, ← aeval_lagrangeTwo]
    refine aeval_comp_eq_zero_of_dvd (aeval_annihilatingPoly a b)
      ⟨C ((eigOne a b * eigTwo a b)⁻¹ * (eigTwo a b * (eigTwo a b - eigOne a b))⁻¹) *
        (X - C (eigOne a b)), ?_⟩
    rw [lagrangeZeroPoly, lagrangeTwoPoly, annihilatingPoly_eq_factor]; simp only [map_mul]; ring
  have h12 : (projOne a b).comp (projTwo a b) = 0 := by
    rw [← aeval_lagrangeOne, ← aeval_lagrangeTwo]
    refine aeval_comp_eq_zero_of_dvd (aeval_annihilatingPoly a b)
      ⟨C ((eigOne a b * (eigOne a b - eigTwo a b))⁻¹ *
        (eigTwo a b * (eigTwo a b - eigOne a b))⁻¹) * X, ?_⟩
    rw [lagrangeOnePoly, lagrangeTwoPoly, annihilatingPoly_eq_factor]; simp only [map_mul]; ring
  have h10 : (projOne a b).comp (projZero a b) = 0 := by
    rw [← aeval_lagrangeOne, ← aeval_lagrangeZero, aeval_comm, aeval_lagrangeZero,
      aeval_lagrangeOne, h01]
  have h20 : (projTwo a b).comp (projZero a b) = 0 := by
    rw [← aeval_lagrangeTwo, ← aeval_lagrangeZero, aeval_comm, aeval_lagrangeZero,
      aeval_lagrangeTwo, h02]
  have h21 : (projTwo a b).comp (projOne a b) = 0 := by
    rw [← aeval_lagrangeTwo, ← aeval_lagrangeOne, aeval_comm, aeval_lagrangeOne,
      aeval_lagrangeTwo, h12]
  have h00 : (projZero a b).comp (projZero a b) = projZero a b := by
    have h := congrArg ((projZero a b).comp ·) (projZero_add_projOne_add_projTwo hH)
    simpa [ContinuousLinearMap.comp_add, h01, h02] using h
  have h11 : (projOne a b).comp (projOne a b) = projOne a b := by
    have h := congrArg ((projOne a b).comp ·) (projZero_add_projOne_add_projTwo hH)
    simpa [ContinuousLinearMap.comp_add, h10, h12] using h
  have h22 : (projTwo a b).comp (projTwo a b) = projTwo a b := by
    have h := congrArg ((projTwo a b).comp ·) (projZero_add_projOne_add_projTwo hH)
    simpa [ContinuousLinearMap.comp_add, h20, h21] using h
  exact ⟨⟨h00, h01, h02⟩, ⟨h10, h11, h12⟩, ⟨h20, h21, h22⟩⟩

private lemma isHermitian_quad {T : H →L[ℂ] H} (hT : IsAntiHermitian T)
    {α β γ : ℂ} (hα : α.im = 0) (hβ : β.re = 0) (hγ : γ.im = 0) (x y : H) :
    ⟪(α • (T.comp T + β • T + γ • ContinuousLinearMap.id ℂ H)) x, y⟫_ℂ =
      ⟪x, (α • (T.comp T + β • T + γ • ContinuousLinearMap.id ℂ H)) y⟫_ℂ := by
  have hαc : conj α = α := Complex.conj_eq_iff_im.mpr hα
  have hβc : conj β = -β := Complex.ext (by simp [hβ]) (by simp)
  have hγc : conj γ = γ := Complex.conj_eq_iff_im.mpr hγ
  rw [isAntiHermitian_def] at hT
  simp only [smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, inner_smul_left,
    inner_smul_right, inner_add_left, inner_add_right, hαc, hβc, hγc]
  rw [hT (T x) y, hT x (T y), hT x y]; ring

private lemma isHermitian_lin {T : H →L[ℂ] H} (hT : IsAntiHermitian T)
    {β γ : ℂ} (hβ : β.re = 0) (hγ : γ.im = 0) (x y : H) :
    ⟪(β • T + γ • ContinuousLinearMap.id ℂ H) x, y⟫_ℂ =
      ⟪x, (β • T + γ • ContinuousLinearMap.id ℂ H) y⟫_ℂ := by
  have hβc : conj β = -β := Complex.ext (by simp [hβ]) (by simp)
  have hγc : conj γ = γ := Complex.conj_eq_iff_im.mpr hγ
  rw [isAntiHermitian_def] at hT
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.id_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, hβc, hγc]
  rw [hT x y]; ring

/-- Self-adjointness (Hermiticity) of `projZero`, `projOne`, and `projTwo`. -/
theorem projZero_projOne_projTwo_hermitian {a b : H} :
    (∀ x y : H, ⟪projZero a b x, y⟫_ℂ = ⟪x, projZero a b y⟫_ℂ) ∧
    (∀ x y : H, ⟪projOne a b x, y⟫_ℂ = ⟪x, projOne a b y⟫_ℂ) ∧
    (∀ x y : H, ⟪projTwo a b x, y⟫_ℂ = ⟪x, projTwo a b y⟫_ℂ) := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · have hop : projZero a b = (eigOne a b * eigTwo a b)⁻¹ •
        ((unitaryGenerator a b).comp (unitaryGenerator a b) +
          (2 * Complex.I * (symplecticForm a b : ℂ)) • unitaryGenerator a b +
          (bigInnerSq a b : ℂ) • ContinuousLinearMap.id ℂ H) := by
      rw [← aeval_lagrangeZero, lagrangeZeroPoly, ← quadFactorPoly_eq_factor, aeval_C_mul]
      congr 1; ext c; exact aeval_quadFactorPoly_apply a b c
    rw [hop]
    exact isHermitian_quad (unitaryGenerator_isAntiHermitian a b)
      (by rw [eigOne_mul_eigTwo]; simp) (by simp) (by simp) x y
  · have hop : projOne a b = (eigOne a b * (eigOne a b - eigTwo a b))⁻¹ •
        ((unitaryGenerator a b).comp (unitaryGenerator a b) +
          (-eigTwo a b) • unitaryGenerator a b + (0 : ℂ) • ContinuousLinearMap.id ℂ H) := by
      rw [projOne_def]; congr 1; ext z; simp [ContinuousLinearMap.comp_apply, sub_eq_add_neg]
    have hprod : eigOne a b * (eigOne a b - eigTwo a b) =
        ((-2 * bigMetric a b * (bigMetric a b + symplecticForm a b) : ℝ) : ℂ) := by
      rw [eigOne_sub_eigTwo, eigOne_def]; push_cast
      rw [show (-Complex.I * ((bigMetric a b : ℂ) + (symplecticForm a b : ℂ))) *
          (-2 * Complex.I * (bigMetric a b : ℂ)) = 2 * Complex.I ^ 2 * (bigMetric a b : ℂ) *
            ((bigMetric a b : ℂ) + (symplecticForm a b : ℂ)) by ring, Complex.I_sq]
      ring
    rw [hop]
    exact isHermitian_quad (unitaryGenerator_isAntiHermitian a b)
      (by rw [hprod, ← Complex.ofReal_inv, Complex.ofReal_im]) (by rw [eigTwo_def]; simp)
      (by simp) x y
  · have hop : projTwo a b = (eigTwo a b * (eigTwo a b - eigOne a b))⁻¹ •
        ((unitaryGenerator a b).comp (unitaryGenerator a b) +
          (-eigOne a b) • unitaryGenerator a b + (0 : ℂ) • ContinuousLinearMap.id ℂ H) := by
      rw [projTwo_def]; congr 1; ext z; simp [ContinuousLinearMap.comp_apply, sub_eq_add_neg]
    have hprod : eigTwo a b * (eigTwo a b - eigOne a b) =
        ((-2 * bigMetric a b * (bigMetric a b - symplecticForm a b) : ℝ) : ℂ) := by
      have hsub : eigTwo a b - eigOne a b = 2 * Complex.I * (bigMetric a b : ℂ) := by
        linear_combination -(eigOne_sub_eigTwo a b)
      rw [hsub, eigTwo_def]; push_cast
      rw [show (Complex.I * ((bigMetric a b : ℂ) - (symplecticForm a b : ℂ))) *
          (2 * Complex.I * (bigMetric a b : ℂ)) = 2 * Complex.I ^ 2 * (bigMetric a b : ℂ) *
            ((bigMetric a b : ℂ) - (symplecticForm a b : ℂ)) by ring, Complex.I_sq]
      ring
    rw [hop]
    exact isHermitian_quad (unitaryGenerator_isAntiHermitian a b)
      (by rw [hprod, ← Complex.ofReal_inv, Complex.ofReal_im]) (by rw [eigOne_def]; simp)
      (by simp) x y

/-- Pairwise orthogonality, idempotence, and Hermiticity of `edgeProjZero` and `edgeProjOne` when
`H(a, b) = 0, unitaryGenerator a b ≠ 0`. -/
theorem edgeProjZero_edgeProjOne_rel_hermitian {a b : H}
    (hH : bigInner a b = 0) (ht : unitaryGenerator a b ≠ 0) :
    ((edgeProjZero a b).comp (edgeProjZero a b) = edgeProjZero a b ∧
      (edgeProjZero a b).comp (edgeProjOne a b) = 0 ∧
      (edgeProjOne a b).comp (edgeProjZero a b) = 0 ∧
      (edgeProjOne a b).comp (edgeProjOne a b) = edgeProjOne a b) ∧
    (∀ x y : H, ⟪edgeProjZero a b x, y⟫_ℂ = ⟪x, edgeProjZero a b y⟫_ℂ) ∧
    (∀ x y : H, ⟪edgeProjOne a b x, y⟫_ℂ = ⟪x, edgeProjOne a b y⟫_ℂ) := by
  have hω := symplecticForm_ne_zero_of_bigInner_eq_zero hH ht
  have hωc : (symplecticForm a b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have h01 : (edgeProjZero a b).comp (edgeProjOne a b) = 0 := by
    rw [← aeval_edgeLagrangeZero, ← aeval_edgeLagrangeOne]
    refine aeval_comp_eq_zero_of_dvd (aeval_edgeAnnihilatingPoly hH)
      ⟨C ((2 * Complex.I * (symplecticForm a b : ℂ))⁻¹ *
        (-2 * Complex.I * (symplecticForm a b : ℂ))⁻¹), ?_⟩
    rw [edgeLagrangeZeroPoly, edgeLagrangeOnePoly, edgeAnnihilatingPoly_def, edgeLinearPoly_def]
    simp; ring
  have h10 : (edgeProjOne a b).comp (edgeProjZero a b) = 0 := by
    rw [← aeval_edgeLagrangeOne, ← aeval_edgeLagrangeZero, aeval_comm, aeval_edgeLagrangeZero,
      aeval_edgeLagrangeOne, h01]
  have h00 : (edgeProjZero a b).comp (edgeProjZero a b) = edgeProjZero a b := by
    have h := congrArg ((edgeProjZero a b).comp ·) (edgeProjZero_add_edgeProjOne hH ht)
    simpa [ContinuousLinearMap.comp_add, h01] using h
  have h11 : (edgeProjOne a b).comp (edgeProjOne a b) = edgeProjOne a b := by
    have h := congrArg ((edgeProjOne a b).comp ·) (edgeProjZero_add_edgeProjOne hH ht)
    simpa [ContinuousLinearMap.comp_add, h10] using h
  refine ⟨⟨h00, h01, h10, h11⟩, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · have hα : (2 * Complex.I * (symplecticForm a b : ℂ)) ≠ 0 := by simp [Complex.I_ne_zero, hωc]
    have hop : edgeProjZero a b = (2 * Complex.I * (symplecticForm a b : ℂ))⁻¹ •
        unitaryGenerator a b + (1 : ℂ) • ContinuousLinearMap.id ℂ H := by
      rw [edgeProjZero_def, smul_add, smul_smul, inv_mul_cancel₀ hα]
    have hinv : (2 * Complex.I * (symplecticForm a b : ℂ))⁻¹ =
        (-((2 * symplecticForm a b)⁻¹ : ℝ) : ℂ) * Complex.I := by
      push_cast; field_simp [Complex.I_ne_zero, hωc]; rw [Complex.I_sq]; ring
    rw [hop]
    exact isHermitian_lin (unitaryGenerator_isAntiHermitian a b) (by rw [hinv]; simp) (by simp) x y
  · have hop : edgeProjOne a b = (-2 * Complex.I * (symplecticForm a b : ℂ))⁻¹ •
        unitaryGenerator a b + (0 : ℂ) • ContinuousLinearMap.id ℂ H := by
      rw [edgeProjOne_def, zero_smul, add_zero]
    have hinv : (-2 * Complex.I * (symplecticForm a b : ℂ))⁻¹ =
        (((2 * symplecticForm a b)⁻¹ : ℝ) : ℂ) * Complex.I := by
      push_cast; field_simp [Complex.I_ne_zero, hωc]; rw [Complex.I_sq]
    rw [hop]
    exact isHermitian_lin (unitaryGenerator_isAntiHermitian a b) (by rw [hinv]; simp) (by simp) x y

end SpectralProjectorTheory

end InnerProductSpace
