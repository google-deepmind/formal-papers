/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Buzano's Inequality, Lupu--Schwarz Determinant Bound, and Imaginary-Part Product Bounds

This module proves Buzano's sharpening of the Cauchy--Schwarz inequality (generalizing
`InnerProductSpace.norm_inner_mul_inner_le` in
`PaperLib.Analysis.InnerProductSpace.NumericalRange` from `[NormedAddCommGroup E]` to
`[SeminormedAddCommGroup E]`), the Lupu--Schwarz three-vector Gram determinant inequality, general
`n`-vector Cauchy--Schwarz inner-product bounds, the `1 / 4` imaginary-part product inequality for
four vectors in a complex inner product space, and explicit equality witnesses on
`EuclideanSpace ℂ (Fin 2)`.

## Main declarations

* `InnerProductSpace.buzano_inequality`: Buzano's refinement (seminormed generalization of
  `InnerProductSpace.norm_inner_mul_inner_le`)
  `‖⟪ψ₁, ψ₃⟫_𝕜 * ⟪ψ₃, ψ₂⟫_𝕜‖ ≤ (1 / 2 : ℝ) * (‖ψ₁‖ * ‖ψ₂‖ + ‖⟪ψ₁, ψ₂⟫_𝕜‖) * ‖ψ₃‖ ^ 2`.
* `InnerProductSpace.weak_buzano_inequality`: weakened form bounded by `‖ψ₁‖ * ‖ψ₂‖ * ‖ψ₃‖ ^ 2`.
* `InnerProductSpace.lupu_schwarz_inequality`: Lupu--Schwarz three-vector bound
  `∑_cyc ‖ψ₁‖ ^ 2 * ‖⟪ψ₂, ψ₃⟫_𝕜‖ ^ 2 ≤ ‖ψ₁‖ ^ 2 * ‖ψ₂‖ ^ 2 * ‖ψ₃‖ ^ 2 + 2 * ‖∏_cyc ⟪ψᵢ, ψⱼ⟫_𝕜‖`.
* `InnerProductSpace.weak_lupu_schwarz_inequality`: weakened Lupu--Schwarz bound with factor `3`.
* `InnerProductSpace.prod_norm_inner_le_pow`, `InnerProductSpace.prod_norm_inner_three_le`,
  `InnerProductSpace.prod_norm_inner_four_le`: pairwise inner-product norm products over `Fin n`,
  `3`, and `4` vectors.
* `InnerProductSpace.prod_im_inner_four_le`: complex four-vector imaginary-part product bound
  `|∏_{i < j} Im ⟪ψᵢ, ψⱼ⟫_ℂ| ≤ (1 / 4 : ℝ) * ∏ i, ‖ψᵢ‖ ^ 3`.
* `InnerProductSpace.exists_buzano_eq_finTwo`,
  `InnerProductSpace.exists_lupu_schwarz_eq_finTwo`,
  `InnerProductSpace.exists_prod_im_inner_four_eq_finTwo`: non-degenerate equality witnesses on
  `EuclideanSpace ℂ (Fin 2)`.

## References

* Krzysztof Urbanowski, *Notes on some inequalities, resulting uncertainty relations and
  correlations*, arXiv:2604.12410 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix

namespace InnerProductSpace

section RCLikeInequalities

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **Buzano's inequality**: for any vectors `ψ₁, ψ₂, ψ₃` in a real or complex inner product
space over `𝕜`,
`‖⟪ψ₁, ψ₃⟫_𝕜 * ⟪ψ₃, ψ₂⟫_𝕜‖ ≤ (1 / 2 : ℝ) * (‖ψ₁‖ * ‖ψ₂‖ + ‖⟪ψ₁, ψ₂⟫_𝕜‖) * ‖ψ₃‖ ^ 2`. -/
theorem buzano_inequality (ψ₁ ψ₂ ψ₃ : E) :
    ‖⟪ψ₁, ψ₃⟫_𝕜 * ⟪ψ₃, ψ₂⟫_𝕜‖ ≤
      (1 / 2 : ℝ) * (‖ψ₁‖ * ‖ψ₂‖ + ‖⟪ψ₁, ψ₂⟫_𝕜‖) * ‖ψ₃‖ ^ 2 := by
  by_cases h3 : ‖ψ₃‖ = 0
  · have h13 : ‖⟪ψ₁, ψ₃⟫_𝕜‖ = 0 := by
      have hle := norm_inner_le_norm (𝕜 := 𝕜) ψ₁ ψ₃
      rw [h3, mul_zero] at hle
      exact le_antisymm hle (norm_nonneg _)
    simp [h3, h13]
  · have h3_pos : 0 < ‖ψ₃‖ := (norm_nonneg ψ₃).lt_of_ne' h3
    have h3_sq_pos : 0 < ‖ψ₃‖ ^ 2 := sq_pos_of_pos h3_pos
    let c : 𝕜 := ((2 : ℝ) : 𝕜) * ⟪ψ₃, ψ₁⟫_𝕜 / ((‖ψ₃‖ ^ 2 : ℝ) : 𝕜)
    let u : E := c • ψ₃ - ψ₁
    have hconj_c : conj c = ((2 : ℝ) : 𝕜) * ⟪ψ₁, ψ₃⟫_𝕜 / ((‖ψ₃‖ ^ 2 : ℝ) : 𝕜) := by
      simp only [c, map_div₀, map_mul, RCLike.conj_ofReal, inner_conj_symm]
    have hnorm_c_sq : ‖c‖ ^ 2 = 4 * ‖⟪ψ₃, ψ₁⟫_𝕜‖ ^ 2 / (‖ψ₃‖ ^ 2) ^ 2 := by
      have hdiv : ‖c‖ = 2 * ‖⟪ψ₃, ψ₁⟫_𝕜‖ / ‖ψ₃‖ ^ 2 := by
        rw [show c = ((2 : ℝ) : 𝕜) * ⟪ψ₃, ψ₁⟫_𝕜 / ((‖ψ₃‖ ^ 2 : ℝ) : 𝕜) from rfl,
          norm_div, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_pos two_pos,
          abs_of_pos h3_sq_pos]
      rw [hdiv]
      ring
    have hre_inner : RCLike.re ⟪c • ψ₃, ψ₁⟫_𝕜 = 2 * ‖⟪ψ₃, ψ₁⟫_𝕜‖ ^ 2 / ‖ψ₃‖ ^ 2 := by
      have hcinner : ⟪c • ψ₃, ψ₁⟫_𝕜 = ((2 * ‖⟪ψ₃, ψ₁⟫_𝕜‖ ^ 2 / ‖ψ₃‖ ^ 2 : ℝ) : 𝕜) := by
        rw [inner_smul_left, hconj_c]
        have hmul : ⟪ψ₁, ψ₃⟫_𝕜 * ⟪ψ₃, ψ₁⟫_𝕜 = ((‖⟪ψ₃, ψ₁⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
          rw [← inner_conj_symm ψ₁ ψ₃, RCLike.conj_mul]
          norm_cast
        calc
          (((2 : ℝ) : 𝕜) * ⟪ψ₁, ψ₃⟫_𝕜 / ((‖ψ₃‖ ^ 2 : ℝ) : 𝕜)) * ⟪ψ₃, ψ₁⟫_𝕜
              = ((2 : ℝ) : 𝕜) * (⟪ψ₁, ψ₃⟫_𝕜 * ⟪ψ₃, ψ₁⟫_𝕜) / ((‖ψ₃‖ ^ 2 : ℝ) : 𝕜) := by ring
          _ = ((2 : ℝ) : 𝕜) * ((‖⟪ψ₃, ψ₁⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) / ((‖ψ₃‖ ^ 2 : ℝ) : 𝕜) := by
              rw [hmul]
          _ = ((2 * ‖⟪ψ₃, ψ₁⟫_𝕜‖ ^ 2 / ‖ψ₃‖ ^ 2 : ℝ) : 𝕜) := by push_cast; ring
      rw [hcinner, RCLike.ofReal_re]
    have hu_sq : ‖u‖ ^ 2 = ‖ψ₁‖ ^ 2 := by
      rw [show u = c • ψ₃ - ψ₁ from rfl, norm_sub_sq (𝕜 := 𝕜), norm_smul, mul_pow,
        hnorm_c_sq, hre_inner]
      field_simp [h3_sq_pos.ne']
      ring
    have hu_norm : ‖u‖ = ‖ψ₁‖ := by
      nlinarith [norm_nonneg u, norm_nonneg ψ₁]
    have hcs : ‖⟪u, ψ₂⟫_𝕜‖ ≤ ‖ψ₁‖ * ‖ψ₂‖ := by
      simpa [hu_norm] using norm_inner_le_norm (𝕜 := 𝕜) u ψ₂
    have hu_inner :
        ⟪u, ψ₂⟫_𝕜 + ⟪ψ₁, ψ₂⟫_𝕜 =
          ((2 / ‖ψ₃‖ ^ 2 : ℝ) : 𝕜) * (⟪ψ₁, ψ₃⟫_𝕜 * ⟪ψ₃, ψ₂⟫_𝕜) := by
      simp only [u, inner_sub_left, inner_smul_left, hconj_c]
      push_cast
      ring
    have htri :
        ‖((2 / ‖ψ₃‖ ^ 2 : ℝ) : 𝕜) * (⟪ψ₁, ψ₃⟫_𝕜 * ⟪ψ₃, ψ₂⟫_𝕜)‖ ≤
          ‖ψ₁‖ * ‖ψ₂‖ + ‖⟪ψ₁, ψ₂⟫_𝕜‖ := by
      rw [← hu_inner]
      exact (norm_add_le _ _).trans (add_le_add_left hcs _)
    have hscale :
        ‖((2 / ‖ψ₃‖ ^ 2 : ℝ) : 𝕜) * (⟪ψ₁, ψ₃⟫_𝕜 * ⟪ψ₃, ψ₂⟫_𝕜)‖ =
          (2 / ‖ψ₃‖ ^ 2) * ‖⟪ψ₁, ψ₃⟫_𝕜 * ⟪ψ₃, ψ₂⟫_𝕜‖ := by
      rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (div_pos two_pos h3_sq_pos)]
    rw [hscale] at htri
    have hmul :=
      mul_le_mul_of_nonneg_left htri (div_nonneg h3_sq_pos.le (by norm_num : (0 : ℝ) ≤ 2))
    calc
      ‖⟪ψ₁, ψ₃⟫_𝕜 * ⟪ψ₃, ψ₂⟫_𝕜‖
          = (‖ψ₃‖ ^ 2 / 2) * ((2 / ‖ψ₃‖ ^ 2) * ‖⟪ψ₁, ψ₃⟫_𝕜 * ⟪ψ₃, ψ₂⟫_𝕜‖) := by
            field_simp [h3_sq_pos.ne']
      _ ≤ (‖ψ₃‖ ^ 2 / 2) * (‖ψ₁‖ * ‖ψ₂‖ + ‖⟪ψ₁, ψ₂⟫_𝕜‖) := hmul
      _ = (1 / 2 : ℝ) * (‖ψ₁‖ * ‖ψ₂‖ + ‖⟪ψ₁, ψ₂⟫_𝕜‖) * ‖ψ₃‖ ^ 2 := by ring

/-- Weakened form of Buzano's inequality:
`‖⟪ψ₁, ψ₃⟫_𝕜 * ⟪ψ₃, ψ₂⟫_𝕜‖ ≤ ‖ψ₁‖ * ‖ψ₂‖ * ‖ψ₃‖ ^ 2`. -/
theorem weak_buzano_inequality (ψ₁ ψ₂ ψ₃ : E) :
    ‖⟪ψ₁, ψ₃⟫_𝕜 * ⟪ψ₃, ψ₂⟫_𝕜‖ ≤ ‖ψ₁‖ * ‖ψ₂‖ * ‖ψ₃‖ ^ 2 := by
  have hb := buzano_inequality (𝕜 := 𝕜) ψ₁ ψ₂ ψ₃
  have hcs : ‖⟪ψ₁, ψ₂⟫_𝕜‖ ≤ ‖ψ₁‖ * ‖ψ₂‖ := norm_inner_le_norm (𝕜 := 𝕜) ψ₁ ψ₂
  have hsq : 0 ≤ ‖ψ₃‖ ^ 2 := sq_nonneg ‖ψ₃‖
  calc
    ‖⟪ψ₁, ψ₃⟫_𝕜 * ⟪ψ₃, ψ₂⟫_𝕜‖
        ≤ (1 / 2 : ℝ) * (‖ψ₁‖ * ‖ψ₂‖ + ‖⟪ψ₁, ψ₂⟫_𝕜‖) * ‖ψ₃‖ ^ 2 := hb
    _ ≤ (1 / 2 : ℝ) * (‖ψ₁‖ * ‖ψ₂‖ + ‖ψ₁‖ * ‖ψ₂‖) * ‖ψ₃‖ ^ 2 := by gcongr
    _ = ‖ψ₁‖ * ‖ψ₂‖ * ‖ψ₃‖ ^ 2 := by ring

/-- **Lupu--Schwarz inequality**: for any three vectors `ψ₁, ψ₂, ψ₃` in an inner product space
over `𝕜`,
`‖ψ₁‖ ^ 2 * ‖⟪ψ₂, ψ₃⟫_𝕜‖ ^ 2 + ‖ψ₂‖ ^ 2 * ‖⟪ψ₃, ψ₁⟫_𝕜‖ ^ 2 + ‖ψ₃‖ ^ 2 * ‖⟪ψ₁, ψ₂⟫_𝕜‖ ^ 2 ≤`
`‖ψ₁‖ ^ 2 * ‖ψ₂‖ ^ 2 * ‖ψ₃‖ ^ 2 + 2 * ‖⟪ψ₁, ψ₂⟫_𝕜 * ⟪ψ₂, ψ₃⟫_𝕜 * ⟪ψ₃, ψ₁⟫_𝕜‖`. -/
theorem lupu_schwarz_inequality (ψ₁ ψ₂ ψ₃ : E) :
    ‖ψ₁‖ ^ 2 * ‖⟪ψ₂, ψ₃⟫_𝕜‖ ^ 2 + ‖ψ₂‖ ^ 2 * ‖⟪ψ₃, ψ₁⟫_𝕜‖ ^ 2 +
        ‖ψ₃‖ ^ 2 * ‖⟪ψ₁, ψ₂⟫_𝕜‖ ^ 2 ≤
      ‖ψ₁‖ ^ 2 * ‖ψ₂‖ ^ 2 * ‖ψ₃‖ ^ 2 +
        2 * ‖⟪ψ₁, ψ₂⟫_𝕜 * ⟪ψ₂, ψ₃⟫_𝕜 * ⟪ψ₃, ψ₁⟫_𝕜‖ := by
  let G : Matrix (Fin 3) (Fin 3) 𝕜 := Matrix.gram 𝕜 ![ψ₁, ψ₂, ψ₃]
  have hdet_nonneg : 0 ≤ RCLike.re G.det :=
    (RCLike.nonneg_iff.mp (Matrix.posSemidef_gram 𝕜 ![ψ₁, ψ₂, ψ₃]).det_nonneg).1
  have hdet_eq :
      G.det =
        ((‖ψ₁‖ ^ 2 * ‖ψ₂‖ ^ 2 * ‖ψ₃‖ ^ 2 - ‖ψ₁‖ ^ 2 * ‖⟪ψ₂, ψ₃⟫_𝕜‖ ^ 2 -
            ‖ψ₃‖ ^ 2 * ‖⟪ψ₁, ψ₂⟫_𝕜‖ ^ 2 - ‖ψ₂‖ ^ 2 * ‖⟪ψ₃, ψ₁⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) +
          (⟪ψ₁, ψ₂⟫_𝕜 * ⟪ψ₂, ψ₃⟫_𝕜 * ⟪ψ₃, ψ₁⟫_𝕜 +
            conj (⟪ψ₁, ψ₂⟫_𝕜 * ⟪ψ₂, ψ₃⟫_𝕜 * ⟪ψ₃, ψ₁⟫_𝕜)) := by
    rw [Matrix.det_fin_three]
    have h00 : G 0 0 = ((‖ψ₁‖ ^ 2 : ℝ) : 𝕜) := by
      simp [G, Matrix.gram_apply, inner_self_eq_norm_sq_to_K]
    have h11 : G 1 1 = ((‖ψ₂‖ ^ 2 : ℝ) : 𝕜) := by
      simp [G, Matrix.gram_apply, inner_self_eq_norm_sq_to_K]
    have h22 : G 2 2 = ((‖ψ₃‖ ^ 2 : ℝ) : 𝕜) := by
      simp [G, Matrix.gram_apply, inner_self_eq_norm_sq_to_K]
    have h01 : G 0 1 = ⟪ψ₁, ψ₂⟫_𝕜 := rfl
    have h10 : G 1 0 = conj ⟪ψ₁, ψ₂⟫_𝕜 := by
      simp [G, Matrix.gram_apply, inner_conj_symm]
    have h12 : G 1 2 = ⟪ψ₂, ψ₃⟫_𝕜 := rfl
    have h21 : G 2 1 = conj ⟪ψ₂, ψ₃⟫_𝕜 := by
      simp [G, Matrix.gram_apply, inner_conj_symm]
    have h20 : G 2 0 = ⟪ψ₃, ψ₁⟫_𝕜 := rfl
    have h02 : G 0 2 = conj ⟪ψ₃, ψ₁⟫_𝕜 := by
      simp [G, Matrix.gram_apply, inner_conj_symm]
    rw [h00, h11, h22, h01, h10, h12, h21, h20, h02]
    have hn12 : ⟪ψ₁, ψ₂⟫_𝕜 * conj ⟪ψ₁, ψ₂⟫_𝕜 = ((‖⟪ψ₁, ψ₂⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
      rw [RCLike.mul_conj]; norm_cast
    have hn23 : ⟪ψ₂, ψ₃⟫_𝕜 * conj ⟪ψ₂, ψ₃⟫_𝕜 = ((‖⟪ψ₂, ψ₃⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
      rw [RCLike.mul_conj]; norm_cast
    have hn31 : conj ⟪ψ₃, ψ₁⟫_𝕜 * ⟪ψ₃, ψ₁⟫_𝕜 = ((‖⟪ψ₃, ψ₁⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
      rw [RCLike.conj_mul]; norm_cast
    push_cast
    calc
      ((‖ψ₁‖ : 𝕜) ^ 2 * (‖ψ₂‖ : 𝕜) ^ 2 * (‖ψ₃‖ : 𝕜) ^ 2 -
          (‖ψ₁‖ : 𝕜) ^ 2 * ⟪ψ₂, ψ₃⟫_𝕜 * conj ⟪ψ₂, ψ₃⟫_𝕜 -
          ⟪ψ₁, ψ₂⟫_𝕜 * conj ⟪ψ₁, ψ₂⟫_𝕜 * (‖ψ₃‖ : 𝕜) ^ 2 +
          ⟪ψ₁, ψ₂⟫_𝕜 * ⟪ψ₂, ψ₃⟫_𝕜 * ⟪ψ₃, ψ₁⟫_𝕜 +
          conj ⟪ψ₃, ψ₁⟫_𝕜 * conj ⟪ψ₁, ψ₂⟫_𝕜 * conj ⟪ψ₂, ψ₃⟫_𝕜 -
          conj ⟪ψ₃, ψ₁⟫_𝕜 * (‖ψ₂‖ : 𝕜) ^ 2 * ⟪ψ₃, ψ₁⟫_𝕜)
          = (‖ψ₁‖ : 𝕜) ^ 2 * (‖ψ₂‖ : 𝕜) ^ 2 * (‖ψ₃‖ : 𝕜) ^ 2 -
              (‖ψ₁‖ : 𝕜) ^ 2 * (⟪ψ₂, ψ₃⟫_𝕜 * conj ⟪ψ₂, ψ₃⟫_𝕜) -
              (‖ψ₃‖ : 𝕜) ^ 2 * (⟪ψ₁, ψ₂⟫_𝕜 * conj ⟪ψ₁, ψ₂⟫_𝕜) -
              (‖ψ₂‖ : 𝕜) ^ 2 * (conj ⟪ψ₃, ψ₁⟫_𝕜 * ⟪ψ₃, ψ₁⟫_𝕜) +
              (⟪ψ₁, ψ₂⟫_𝕜 * ⟪ψ₂, ψ₃⟫_𝕜 * ⟪ψ₃, ψ₁⟫_𝕜 +
                conj (⟪ψ₁, ψ₂⟫_𝕜 * ⟪ψ₂, ψ₃⟫_𝕜 * ⟪ψ₃, ψ₁⟫_𝕜)) := by
              simp only [map_mul]
              ring
      _ = _ := by rw [hn12, hn23, hn31]; push_cast; ring
  have hre :
      RCLike.re G.det =
        ‖ψ₁‖ ^ 2 * ‖ψ₂‖ ^ 2 * ‖ψ₃‖ ^ 2 - ‖ψ₁‖ ^ 2 * ‖⟪ψ₂, ψ₃⟫_𝕜‖ ^ 2 -
          ‖ψ₃‖ ^ 2 * ‖⟪ψ₁, ψ₂⟫_𝕜‖ ^ 2 - ‖ψ₂‖ ^ 2 * ‖⟪ψ₃, ψ₁⟫_𝕜‖ ^ 2 +
          2 * RCLike.re (⟪ψ₁, ψ₂⟫_𝕜 * ⟪ψ₂, ψ₃⟫_𝕜 * ⟪ψ₃, ψ₁⟫_𝕜) := by
    rw [hdet_eq, map_add, RCLike.ofReal_re, map_add, RCLike.conj_re]
    ring
  rw [hre] at hdet_nonneg
  have hre_le := RCLike.re_le_norm (⟪ψ₁, ψ₂⟫_𝕜 * ⟪ψ₂, ψ₃⟫_𝕜 * ⟪ψ₃, ψ₁⟫_𝕜)
  linarith

/-- Weakened form of the Lupu--Schwarz inequality:
`‖ψ₁‖ ^ 2 * ‖⟪ψ₂, ψ₃⟫_𝕜‖ ^ 2 + ‖ψ₂‖ ^ 2 * ‖⟪ψ₃, ψ₁⟫_𝕜‖ ^ 2 + ‖ψ₃‖ ^ 2 * ‖⟪ψ₁, ψ₂⟫_𝕜‖ ^ 2 ≤`
`3 * ‖ψ₁‖ ^ 2 * ‖ψ₂‖ ^ 2 * ‖ψ₃‖ ^ 2`. -/
theorem weak_lupu_schwarz_inequality (ψ₁ ψ₂ ψ₃ : E) :
    ‖ψ₁‖ ^ 2 * ‖⟪ψ₂, ψ₃⟫_𝕜‖ ^ 2 + ‖ψ₂‖ ^ 2 * ‖⟪ψ₃, ψ₁⟫_𝕜‖ ^ 2 +
        ‖ψ₃‖ ^ 2 * ‖⟪ψ₁, ψ₂⟫_𝕜‖ ^ 2 ≤
      3 * ‖ψ₁‖ ^ 2 * ‖ψ₂‖ ^ 2 * ‖ψ₃‖ ^ 2 := by
  have hls := lupu_schwarz_inequality (𝕜 := 𝕜) ψ₁ ψ₂ ψ₃
  have hprod :
      ‖⟪ψ₁, ψ₂⟫_𝕜 * ⟪ψ₂, ψ₃⟫_𝕜 * ⟪ψ₃, ψ₁⟫_𝕜‖ ≤ ‖ψ₁‖ ^ 2 * ‖ψ₂‖ ^ 2 * ‖ψ₃‖ ^ 2 := by
    rw [norm_mul, norm_mul]
    have h12 := norm_inner_le_norm (𝕜 := 𝕜) ψ₁ ψ₂
    have h23 := norm_inner_le_norm (𝕜 := 𝕜) ψ₂ ψ₃
    have h31 := norm_inner_le_norm (𝕜 := 𝕜) ψ₃ ψ₁
    have hmul :
        ‖⟪ψ₁, ψ₂⟫_𝕜‖ * ‖⟪ψ₂, ψ₃⟫_𝕜‖ * ‖⟪ψ₃, ψ₁⟫_𝕜‖ ≤
          (‖ψ₁‖ * ‖ψ₂‖) * (‖ψ₂‖ * ‖ψ₃‖) * (‖ψ₃‖ * ‖ψ₁‖) := by
      gcongr
    linarith [show (‖ψ₁‖ * ‖ψ₂‖) * (‖ψ₂‖ * ‖ψ₃‖) * (‖ψ₃‖ * ‖ψ₁‖) =
      ‖ψ₁‖ ^ 2 * ‖ψ₂‖ ^ 2 * ‖ψ₃‖ ^ 2 by ring]
  linarith

private lemma prod_Ioi_mul_eq_prod_pow {α : Type*} [CommMonoid α] :
    ∀ {n : ℕ} (a : Fin n → α),
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (a i * a j)) = ∏ i : Fin n, a i ^ (n - 1)
  | 0, _ => by simp
  | n + 1, a => by
    rw [Fin.prod_univ_succ]
    have hIoi0 :
        Finset.Ioi (0 : Fin (n + 1)) = Finset.univ.map ⟨Fin.succ, Fin.succ_injective n⟩ := by
      ext j
      simp only [Finset.mem_Ioi, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
        true_and]
      constructor
      · intro hj
        obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_of_gt hj)
        exact ⟨k, rfl⟩
      · rintro ⟨k, rfl⟩
        exact Fin.succ_pos k
    have hhead : (∏ j ∈ Finset.Ioi (0 : Fin (n + 1)), (a 0 * a j)) =
        a 0 ^ n * ∏ j : Fin n, a j.succ := by
      rw [hIoi0, Finset.prod_map, Finset.prod_mul_distrib]
      simp
    have hIoi_succ (i : Fin n) :
        Finset.Ioi i.succ = (Finset.Ioi i).map ⟨Fin.succ, Fin.succ_injective n⟩ := by
      ext j
      simp only [Finset.mem_Ioi, Finset.mem_map, Function.Embedding.coeFn_mk]
      cases j using Fin.cases with
      | zero => simp
      | succ k => simp [Fin.succ_lt_succ_iff]
    have htail :
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i.succ, (a i.succ * a j)) =
          ∏ i : Fin n, a i.succ ^ (n - 1) := by
      calc
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i.succ, (a i.succ * a j))
            = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (a i.succ * a j.succ) := by
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [hIoi_succ, Finset.prod_map]
              rfl
        _ = ∏ i : Fin n, a i.succ ^ (n - 1) := prod_Ioi_mul_eq_prod_pow (fun i ↦ a i.succ)
    rw [hhead, htail, mul_assoc, ← Finset.prod_mul_distrib]
    cases n with
    | zero => simp
    | succ m =>
      have hpow :
          (∏ x : Fin (m + 1), a x.succ * a x.succ ^ m) =
            ∏ x : Fin (m + 1), a x.succ ^ (m + 1) := by
        refine Finset.prod_congr rfl fun x _ ↦ ?_
        rw [← pow_succ']
      rw [show (m + 1 - 1 : ℕ) = m from rfl]
      rw [hpow, show (m + 1 + 1 - 1 : ℕ) = m + 1 from rfl]
      rw [Fin.prod_univ_succ (fun i : Fin (m + 2) ↦ a i ^ (m + 1))]

/-- Product of pairwise inner-product norms over all `i < j` in `Fin n` is at most
`∏ i, ‖ψ i‖ ^ (n - 1)`. -/
theorem prod_norm_inner_le_pow {n : ℕ} (ψ : Fin n → E) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖⟪ψ i, ψ j⟫_𝕜‖) ≤
      ∏ i : Fin n, ‖ψ i‖ ^ (n - 1) := by
  calc
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖⟪ψ i, ψ j⟫_𝕜‖)
        ≤ ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (‖ψ i‖ * ‖ψ j‖) := by
          refine Finset.prod_le_prod₀
            (fun i _ ↦ Finset.prod_nonneg fun j _ ↦ norm_nonneg _) ?_
          intro i _
          exact Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _)
            (fun j _ ↦ norm_inner_le_norm (𝕜 := 𝕜) (ψ i) (ψ j))
    _ = ∏ i : Fin n, ‖ψ i‖ ^ (n - 1) := prod_Ioi_mul_eq_prod_pow (fun i ↦ ‖ψ i‖)

/-- Three-vector pairwise inner-product norm bound:
`‖⟪ψ₁, ψ₂⟫_𝕜‖ * ‖⟪ψ₂, ψ₃⟫_𝕜‖ * ‖⟪ψ₁, ψ₃⟫_𝕜‖ ≤ ‖ψ₁‖ ^ 2 * ‖ψ₂‖ ^ 2 * ‖ψ₃‖ ^ 2`. -/
theorem prod_norm_inner_three_le (ψ₁ ψ₂ ψ₃ : E) :
    ‖⟪ψ₁, ψ₂⟫_𝕜‖ * ‖⟪ψ₂, ψ₃⟫_𝕜‖ * ‖⟪ψ₁, ψ₃⟫_𝕜‖ ≤
      ‖ψ₁‖ ^ 2 * ‖ψ₂‖ ^ 2 * ‖ψ₃‖ ^ 2 := by
  have h := prod_norm_inner_le_pow (𝕜 := 𝕜) ![ψ₁, ψ₂, ψ₃]
  have hI0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
  have hI1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
  have hI2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
  rw [Fin.prod_univ_three, Fin.prod_univ_three] at h
  simp only [hI0, hI1, hI2, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.prod_singleton, Finset.prod_empty, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h
  norm_num at h
  linarith

/-- Four-vector pairwise inner-product norm bound:
`∏_{i < j} ‖⟪ψᵢ, ψⱼ⟫_𝕜‖ ≤ ‖ψ₁‖ ^ 3 * ‖ψ₂‖ ^ 3 * ‖ψ₃‖ ^ 3 * ‖ψ₄‖ ^ 3`. -/
theorem prod_norm_inner_four_le (ψ₁ ψ₂ ψ₃ ψ₄ : E) :
    ‖⟪ψ₁, ψ₂⟫_𝕜‖ * ‖⟪ψ₁, ψ₃⟫_𝕜‖ * ‖⟪ψ₁, ψ₄⟫_𝕜‖ *
        ‖⟪ψ₂, ψ₃⟫_𝕜‖ * ‖⟪ψ₂, ψ₄⟫_𝕜‖ * ‖⟪ψ₃, ψ₄⟫_𝕜‖ ≤
      ‖ψ₁‖ ^ 3 * ‖ψ₂‖ ^ 3 * ‖ψ₃‖ ^ 3 * ‖ψ₄‖ ^ 3 := by
  have h := prod_norm_inner_le_pow (𝕜 := 𝕜) ![ψ₁, ψ₂, ψ₃, ψ₄]
  have hI0 : Finset.Ioi (0 : Fin 4) = {1, 2, 3} := by decide
  have hI1 : Finset.Ioi (1 : Fin 4) = {2, 3} := by decide
  have hI2 : Finset.Ioi (2 : Fin 4) = {3} := by decide
  have hI3 : Finset.Ioi (3 : Fin 4) = ∅ := by decide
  rw [Fin.prod_univ_four, Fin.prod_univ_four] at h
  simp only [hI0, hI1, hI2, hI3] at h
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
    not_false_eq_true, Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons] at h
  norm_num at h
  linarith

end RCLikeInequalities

section ComplexFourVector

private lemma trace_conjStarAlgAut {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (D : Matrix n n ℂ) :
    (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U D).trace = D.trace := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]

private lemma sum_eigenvectorBasis_dotProduct_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (A : Matrix n n ℂ) :
    (∑ k : n, star ⇑(hH.eigenvectorBasis k) ⬝ᵥ (A *ᵥ ⇑(hH.eigenvectorBasis k))) = A.trace := by
  let U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have hterm :
      ∀ k : n, star ⇑(hH.eigenvectorBasis k) ⬝ᵥ (A *ᵥ ⇑(hH.eigenvectorBasis k)) =
        ((star U) * A * U) k k := by
    intro k
    simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, U, Matrix.star_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hterm]
  change ((star U) * A * U).trace = A.trace
  rw [Matrix.trace_mul_cycle]
  dsimp only [U]
  rw [← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.one_mul]

private lemma skew_det_fin_four (S : Matrix (Fin 4) (Fin 4) ℝ)
    (hdiag : ∀ i, S i i = 0) (hskew : ∀ i j, S j i = -S i j) :
    S.det = (S 0 1 * S 2 3 - S 0 2 * S 1 3 + S 0 3 * S 1 2) ^ 2 := by
  rw [Matrix.det_succ_row_zero]
  have h0 : (0 : Fin 4).succAbove = ![1, 2, 3] := by decide
  have h1 : (1 : Fin 4).succAbove = ![0, 2, 3] := by decide
  have h2 : (2 : Fin 4).succAbove = ![0, 1, 3] := by decide
  have h3 : (3 : Fin 4).succAbove = ![0, 1, 2] := by decide
  have hs0 : (Fin.succ 0 : Fin 4) = 1 := rfl
  have hs1 : (Fin.succ 1 : Fin 4) = 2 := rfl
  have hs2 : (Fin.succ 2 : Fin 4) = 3 := rfl
  rw [Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, h0, h1, h2, h3, hs0, hs1, hs2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl]
  have h10 : S 1 0 = -S 0 1 := hskew 0 1
  have h20 : S 2 0 = -S 0 2 := hskew 0 2
  have h30 : S 3 0 = -S 0 3 := hskew 0 3
  have h21 : S 2 1 = -S 1 2 := hskew 1 2
  have h31 : S 3 1 = -S 1 3 := hskew 1 3
  have h32 : S 3 2 = -S 2 3 := hskew 2 3
  have h00 : S 0 0 = 0 := hdiag 0
  have h11 : S 1 1 = 0 := hdiag 1
  have h22 : S 2 2 = 0 := hdiag 2
  have h33 : S 3 3 = 0 := hdiag 3
  rw [h00, h11, h22, h33, h10, h20, h30, h21, h31, h32]
  ring

private lemma four_roots_sum_zero_cube_zero (x₀ x₁ x₂ x₃ : ℝ)
    (hsum : x₀ + x₁ + x₂ + x₃ = 0) (hcube : x₀ ^ 3 + x₁ ^ 3 + x₂ ^ 3 + x₃ ^ 3 = 0) :
    ∃ a b : ℝ,
      |x₀| + |x₁| + |x₂| + |x₃| = 2 * (|a| + |b|) ∧
      x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 2 * (a ^ 2 + b ^ 2) ∧
      x₀ * x₁ * x₂ * x₃ = a ^ 2 * b ^ 2 := by
  have hx3 : x₃ = -(x₀ + x₁ + x₂) := by linarith
  have hfac : (x₀ + x₁) * (x₁ + x₂) * (x₂ + x₀) = 0 := by
    have hid :
        (x₀ + x₁ + x₂) ^ 3 - (x₀ ^ 3 + x₁ ^ 3 + x₂ ^ 3) =
          3 * ((x₀ + x₁) * (x₁ + x₂) * (x₂ + x₀)) := by ring
    rw [hx3] at hcube
    linarith
  rcases mul_eq_zero.mp hfac with h01_or_12 | h20
  · rcases mul_eq_zero.mp h01_or_12 with h01 | h12
    · refine ⟨x₀, x₂, ?_, ?_, ?_⟩
      · have hx1 : x₁ = -x₀ := by linarith
        have hx3' : x₃ = -x₂ := by linarith
        rw [hx1, hx3', abs_neg, abs_neg]
        ring
      · have hx1 : x₁ = -x₀ := by linarith
        have hx3' : x₃ = -x₂ := by linarith
        rw [hx1, hx3']
        ring
      · have hx1 : x₁ = -x₀ := by linarith
        have hx3' : x₃ = -x₂ := by linarith
        rw [hx1, hx3']
        ring
    · refine ⟨x₁, x₀, ?_, ?_, ?_⟩
      · have hx2 : x₂ = -x₁ := by linarith
        have hx3' : x₃ = -x₀ := by linarith
        rw [hx2, hx3', abs_neg, abs_neg]
        ring
      · have hx2 : x₂ = -x₁ := by linarith
        have hx3' : x₃ = -x₀ := by linarith
        rw [hx2, hx3']
        ring
      · have hx2 : x₂ = -x₁ := by linarith
        have hx3' : x₃ = -x₀ := by linarith
        rw [hx2, hx3']
        ring
  · refine ⟨x₂, x₁, ?_, ?_, ?_⟩
    · have hx0 : x₀ = -x₂ := by linarith
      have hx3' : x₃ = -x₁ := by linarith
      rw [hx0, hx3', abs_neg, abs_neg]
      ring
    · have hx0 : x₀ = -x₂ := by linarith
      have hx3' : x₃ = -x₁ := by linarith
      rw [hx0, hx3']
      ring
    · have hx0 : x₀ = -x₂ := by linarith
      have hx3' : x₃ = -x₁ := by linarith
      rw [hx0, hx3']
      ring

private lemma abs_mul_three_le_quarter_of_sum_abs_add_le_two {x y z : ℝ}
    (h : |x| + |y| + |z| + |x + y + z| ≤ 2) :
    |x * y * z| ≤ 1 / 4 := by
  have am_gm_pair : ∀ {a b c : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b ≤ 1 → c ≤ 1 →
      a * b * c ≤ 1 / 4 := by
    intro a b c ha hb hc hab hc1
    have h4ab : 4 * (a * b) ≤ 1 := by nlinarith [sq_nonneg (a - b)]
    nlinarith
  rw [abs_mul, abs_mul]
  rcases le_total 0 x with hx | hx <;>
    rcases le_total 0 y with hy | hy <;>
    rcases le_total 0 z with hz | hz
  · have hsum : x + y + z ≤ 1 := by
      have : |x| = x := abs_of_nonneg hx
      have : |y| = y := abs_of_nonneg hy
      have : |z| = z := abs_of_nonneg hz
      have : |x + y + z| = x + y + z := abs_of_nonneg (by linarith)
      linarith
    rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg hz]
    exact am_gm_pair hx hy hz (by linarith) (by linarith)
  · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonpos hz]
    rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonpos hz] at h
    rcases le_total 0 (x + y + z) with hxyz | hxyz
    · rw [abs_of_nonneg hxyz] at h
      exact am_gm_pair hx hy (neg_nonneg.mpr hz) (by linarith) (by linarith)
    · rw [abs_of_nonpos hxyz] at h
      exact am_gm_pair hx hy (neg_nonneg.mpr hz) (by linarith) (by linarith)
  · rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonneg hz]
    rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonneg hz] at h
    rcases le_total 0 (x + y + z) with hxyz | hxyz
    · rw [abs_of_nonneg hxyz] at h
      have h1 : x * (-y) * z = x * z * (-y) := by ring
      rw [h1]
      exact am_gm_pair hx hz (neg_nonneg.mpr hy) (by linarith) (by linarith)
    · rw [abs_of_nonpos hxyz] at h
      have h1 : x * (-y) * z = x * z * (-y) := by ring
      rw [h1]
      exact am_gm_pair hx hz (neg_nonneg.mpr hy) (by linarith) (by linarith)
  · rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonpos hz]
    rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonpos hz] at h
    rcases le_total 0 (x + y + z) with hxyz | hxyz
    · rw [abs_of_nonneg hxyz] at h
      have h1 : x * (-y) * (-z) = (-y) * (-z) * x := by ring
      rw [h1]
      exact am_gm_pair (neg_nonneg.mpr hy) (neg_nonneg.mpr hz) hx (by linarith) (by linarith)
    · rw [abs_of_nonpos hxyz] at h
      have h1 : x * (-y) * (-z) = (-y) * (-z) * x := by ring
      rw [h1]
      exact am_gm_pair (neg_nonneg.mpr hy) (neg_nonneg.mpr hz) hx (by linarith) (by linarith)
  · rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonneg hz]
    rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonneg hz] at h
    rcases le_total 0 (x + y + z) with hxyz | hxyz
    · rw [abs_of_nonneg hxyz] at h
      have h1 : (-x) * y * z = y * z * (-x) := by ring
      rw [h1]
      exact am_gm_pair hy hz (neg_nonneg.mpr hx) (by linarith) (by linarith)
    · rw [abs_of_nonpos hxyz] at h
      have h1 : (-x) * y * z = y * z * (-x) := by ring
      rw [h1]
      exact am_gm_pair hy hz (neg_nonneg.mpr hx) (by linarith) (by linarith)
  · rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonpos hz]
    rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonpos hz] at h
    rcases le_total 0 (x + y + z) with hxyz | hxyz
    · rw [abs_of_nonneg hxyz] at h
      have h1 : (-x) * y * (-z) = (-x) * (-z) * y := by ring
      rw [h1]
      exact am_gm_pair (neg_nonneg.mpr hx) (neg_nonneg.mpr hz) hy (by linarith) (by linarith)
    · rw [abs_of_nonpos hxyz] at h
      have h1 : (-x) * y * (-z) = (-x) * (-z) * y := by ring
      rw [h1]
      exact am_gm_pair (neg_nonneg.mpr hx) (neg_nonneg.mpr hz) hy (by linarith) (by linarith)
  · rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonneg hz]
    rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonneg hz] at h
    rcases le_total 0 (x + y + z) with hxyz | hxyz
    · rw [abs_of_nonneg hxyz] at h
      exact am_gm_pair (neg_nonneg.mpr hx) (neg_nonneg.mpr hy) hz (by linarith) (by linarith)
    · rw [abs_of_nonpos hxyz] at h
      exact am_gm_pair (neg_nonneg.mpr hx) (neg_nonneg.mpr hy) hz (by linarith) (by linarith)
  · have hsum : (-x) + (-y) + (-z) ≤ 1 := by
      rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonpos hz,
        abs_of_nonpos (by linarith)] at h
      linarith
    rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonpos hz]
    exact am_gm_pair (neg_nonneg.mpr hx) (neg_nonneg.mpr hy) (neg_nonneg.mpr hz)
      (by linarith) (by linarith)

private lemma prod_im_inner_four_unit_le {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℂ E] (u : Fin 4 → E) (hu : ∀ i, ‖u i‖ = 1) :
    |(⟪u 0, u 1⟫_ℂ).im * (⟪u 0, u 2⟫_ℂ).im * (⟪u 0, u 3⟫_ℂ).im *
        (⟪u 1, u 2⟫_ℂ).im * (⟪u 1, u 3⟫_ℂ).im * (⟪u 2, u 3⟫_ℂ).im| ≤ 1 / 4 := by
  let G : Matrix (Fin 4) (Fin 4) ℂ := Matrix.gram ℂ u
  let Gc : Matrix (Fin 4) (Fin 4) ℂ := G.map (starRingEnd ℂ)
  let S : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ (G i j).im
  let H : Matrix (Fin 4) (Fin 4) ℂ := Complex.I • S.map Complex.ofReal
  have hSdiag : ∀ i, S i i = 0 := fun i ↦ by
    simpa [S, G, Matrix.gram_apply] using inner_self_im (𝕜 := ℂ) (u i)
  have hSskew : ∀ i j, S j i = -S i j := fun i j ↦ by
    rw [show S j i = (⟪u j, u i⟫_ℂ).im from rfl,
      show S i j = (⟪u i, u j⟫_ℂ).im from rfl, ← inner_conj_symm (u i) (u j), Complex.conj_im]
    ring
  have hG_psd : G.PosSemidef := Matrix.posSemidef_gram ℂ u
  have hGc_herm : Gc.IsHermitian := by
    ext i j
    simp [Gc, Matrix.conjTranspose_apply, G, Matrix.gram_apply, inner_conj_symm]
  have hGc_psd : Gc.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hGc_herm fun x ↦ ?_
    have hxy : star x ⬝ᵥ (Gc *ᵥ x) = starRingEnd ℂ (star (star x) ⬝ᵥ (G *ᵥ star x)) := by
      simp only [dotProduct, Matrix.mulVec, Gc, Matrix.map_apply, map_sum, map_mul,
        Pi.star_apply, Complex.star_def, starRingEnd_self_apply, Finset.mul_sum]
    rw [hxy]
    have hnonneg := hG_psd.dotProduct_mulVec_nonneg (star x)
    rw [RCLike.nonneg_iff] at hnonneg ⊢
    have hre := hnonneg.1
    have him := hnonneg.2
    simp only [RCLike.re_to_complex, RCLike.im_to_complex] at hre him ⊢
    rw [star_star] at him
    exact ⟨by simpa using hre, by simp [him]⟩
  have hH : H.IsHermitian := by
    ext i j
    simp [H, Matrix.conjTranspose_apply, hSskew i j]
  have hG_diff : (2 : ℂ) • H = G - Gc := by
    ext i j
    simp [H, Gc, S, Complex.ext_iff]
    ring
  have hG_diag : ∀ i : Fin 4, G i i = 1 := fun i ↦ by
    rw [show G i i = ⟪u i, u i⟫_ℂ from rfl, inner_self_eq_norm_sq_to_K, hu i]
    norm_num
  have hGc_diag : ∀ i : Fin 4, Gc i i = 1 := fun i ↦ by
    rw [show Gc i i = starRingEnd ℂ (G i i) from rfl, hG_diag i, map_one]
  have hG_trace : G.trace = 4 := by
    simp [Matrix.trace, hG_diag]
  have hGc_trace : Gc.trace = 4 := by
    simp [Matrix.trace, hGc_diag]
  let ev : Fin 4 → ℝ := hH.eigenvalues
  have heig_bound : ∀ k : Fin 4,
      2 * |ev k| ≤
        (star ⇑(hH.eigenvectorBasis k) ⬝ᵥ (G *ᵥ ⇑(hH.eigenvectorBasis k))).re +
        (star ⇑(hH.eigenvectorBasis k) ⬝ᵥ (Gc *ᵥ ⇑(hH.eigenvectorBasis k))).re := by
    intro k
    let v : Fin 4 → ℂ := ⇑(hH.eigenvectorBasis k)
    have hev : ev k = (star v ⬝ᵥ (H *ᵥ v)).re := hH.eigenvalues_eq k
    have h2v :
        (2 : ℂ) * (star v ⬝ᵥ (H *ᵥ v)) = star v ⬝ᵥ (G *ᵥ v) - star v ⬝ᵥ (Gc *ᵥ v) := by
      have hHmv : ((2 : ℂ) • H) *ᵥ v = G *ᵥ v - Gc *ᵥ v := by
        rw [hG_diff, Matrix.sub_mulVec]
      calc
        (2 : ℂ) * (star v ⬝ᵥ (H *ᵥ v)) = star v ⬝ᵥ (((2 : ℂ) • H) *ᵥ v) := by
          simp [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        _ = star v ⬝ᵥ (G *ᵥ v - Gc *ᵥ v) := by rw [hHmv]
        _ = star v ⬝ᵥ (G *ᵥ v) - star v ⬝ᵥ (Gc *ᵥ v) := by rw [dotProduct_sub]
    have hre : 2 * ev k = (star v ⬝ᵥ (G *ᵥ v)).re - (star v ⬝ᵥ (Gc *ᵥ v)).re := by
      rw [hev]
      have hre2 := congr_arg Complex.re h2v
      simpa using hre2
    have ha : 0 ≤ (star v ⬝ᵥ (G *ᵥ v)).re := hG_psd.re_dotProduct_nonneg v
    have hb : 0 ≤ (star v ⬝ᵥ (Gc *ᵥ v)).re := hGc_psd.re_dotProduct_nonneg v
    have habs : |2 * ev k| ≤ (star v ⬝ᵥ (G *ᵥ v)).re + (star v ⬝ᵥ (Gc *ᵥ v)).re := by
      rw [hre, abs_le]
      constructor <;> linarith
    simpa [abs_mul, show |(2 : ℝ)| = 2 by norm_num] using habs
  have hsum_abs_le : ∑ k : Fin 4, |ev k| ≤ 4 := by
    have hsum2 := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ heig_bound k
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum2
    have hGsum :
        (∑ k : Fin 4,
          (star ⇑(hH.eigenvectorBasis k) ⬝ᵥ (G *ᵥ ⇑(hH.eigenvectorBasis k))).re) = 4 := by
      rw [← Complex.re_sum, sum_eigenvectorBasis_dotProduct_mulVec hH G, hG_trace]
      norm_num
    have hGcsum :
        (∑ k : Fin 4,
          (star ⇑(hH.eigenvectorBasis k) ⬝ᵥ (Gc *ᵥ ⇑(hH.eigenvectorBasis k))).re) = 4 := by
      rw [← Complex.re_sum, sum_eigenvectorBasis_dotProduct_mulVec hH Gc, hGc_trace]
      norm_num
    linarith
  have htrace_pow : ∀ p : ℕ, (H ^ p).trace = ∑ k : Fin 4, (ev k : ℂ) ^ p := by
    intro p
    have hsp : H = Unitary.conjStarAlgAut ℂ (Matrix (Fin 4) (Fin 4) ℂ) hH.eigenvectorUnitary
        (Matrix.diagonal (RCLike.ofReal ∘ ev)) := hH.spectral_theorem
    conv_lhs => rw [hsp, ← map_pow, Matrix.diagonal_pow, trace_conjStarAlgAut]
    simp [Matrix.trace_diagonal]
  have hsum_ev : ∑ k : Fin 4, ev k = 0 := by
    have ht1 : H.trace = 0 := by
      simp [Matrix.trace, H, hSdiag]
    have ht1' := htrace_pow 1
    rw [pow_one, ht1] at ht1'
    have hre1 := congr_arg Complex.re ht1'
    simpa using hre1.symm
  have hH_trans : Hᵀ = -H := by
    ext i j
    simp [H, hSskew i j]
  have hsum_ev3 : ∑ k : Fin 4, ev k ^ 3 = 0 := by
    have ht3 : (H ^ 3).trace = 0 := by
      have hneg3 : (-H) ^ 3 = -(H ^ 3) := by
        simp [pow_three]
      have htr : (H ^ 3).trace = -(H ^ 3).trace := by
        calc
          (H ^ 3).trace = ((H ^ 3)ᵀ).trace := (Matrix.trace_transpose _).symm
          _ = ((Hᵀ) ^ 3).trace := by rw [Matrix.transpose_pow]
          _ = ((-H) ^ 3).trace := by rw [hH_trans]
          _ = (-(H ^ 3)).trace := by rw [hneg3]
          _ = -(H ^ 3).trace := Matrix.trace_neg _
      have h2 : 2 * (H ^ 3).trace = 0 := by
        calc
          2 * (H ^ 3).trace = (H ^ 3).trace + (H ^ 3).trace := two_mul _
          _ = 0 := add_eq_zero_iff_eq_neg.mpr htr
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have ht3' := htrace_pow 3
    rw [ht3] at ht3'
    have hre3 := congr_arg Complex.re ht3'
    simp only [← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re] at hre3
    exact hre3.symm
  rw [Fin.sum_univ_four] at hsum_ev hsum_ev3 hsum_abs_le
  obtain ⟨a, b, hab_abs, hab_sq, hab_prod⟩ :=
    four_roots_sum_zero_cube_zero (ev 0) (ev 1) (ev 2) (ev 3) hsum_ev hsum_ev3
  have hab_le_two : |a| + |b| ≤ 2 := by linarith only [hsum_abs_le, hab_abs]
  have hH2_trace :
      2 * (S 0 1 ^ 2 + S 0 2 ^ 2 + S 0 3 ^ 2 + S 1 2 ^ 2 + S 1 3 ^ 2 + S 2 3 ^ 2) =
        2 * (a ^ 2 + b ^ 2) := by
    have ht2 := congr_arg Complex.re (htrace_pow 2)
    have hrhs_c : (∑ k : Fin 4, (ev k : ℂ) ^ 2) = ((2 * (a ^ 2 + b ^ 2) : ℝ) : ℂ) := by
      norm_cast
      rw [Fin.sum_univ_four, hab_sq]
    have hrhs : (∑ k : Fin 4, (ev k : ℂ) ^ 2).re = 2 * (a ^ 2 + b ^ 2) := by
      rw [hrhs_c, Complex.ofReal_re]
    have hlhs : ((H ^ 2).trace).re =
        2 * (S 0 1 ^ 2 + S 0 2 ^ 2 + S 0 3 ^ 2 + S 1 2 ^ 2 + S 1 3 ^ 2 + S 2 3 ^ 2) := by
      simp only [Matrix.trace, Matrix.diag_apply, pow_two, Matrix.mul_apply, H, Matrix.smul_apply,
        Matrix.map_apply, smul_eq_mul, Fin.sum_univ_four]
      simp only [hSdiag, hSskew 0 1, hSskew 0 2, hSskew 0 3, hSskew 1 2, hSskew 1 3, hSskew 2 3]
      have hsq_c : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
      have hexp :
          (Complex.I * ↑(0 : ℝ) * (Complex.I * ↑(0 : ℝ)) +
            Complex.I * ↑(S 0 1) * (Complex.I * ↑(-S 0 1)) +
            Complex.I * ↑(S 0 2) * (Complex.I * ↑(-S 0 2)) +
            Complex.I * ↑(S 0 3) * (Complex.I * ↑(-S 0 3)) +
            (Complex.I * ↑(-S 0 1) * (Complex.I * ↑(S 0 1)) +
              Complex.I * ↑(0 : ℝ) * (Complex.I * ↑(0 : ℝ)) +
              Complex.I * ↑(S 1 2) * (Complex.I * ↑(-S 1 2)) +
              Complex.I * ↑(S 1 3) * (Complex.I * ↑(-S 1 3))) +
            (Complex.I * ↑(-S 0 2) * (Complex.I * ↑(S 0 2)) +
              Complex.I * ↑(-S 1 2) * (Complex.I * ↑(S 1 2)) +
              Complex.I * ↑(0 : ℝ) * (Complex.I * ↑(0 : ℝ)) +
              Complex.I * ↑(S 2 3) * (Complex.I * ↑(-S 2 3))) +
            (Complex.I * ↑(-S 0 3) * (Complex.I * ↑(S 0 3)) +
              Complex.I * ↑(-S 1 3) * (Complex.I * ↑(S 1 3)) +
              Complex.I * ↑(-S 2 3) * (Complex.I * ↑(S 2 3)) +
              Complex.I * ↑(0 : ℝ) * (Complex.I * ↑(0 : ℝ)))) =
            ((2 * (S 0 1 ^ 2 + S 0 2 ^ 2 + S 0 3 ^ 2 +
              S 1 2 ^ 2 + S 1 3 ^ 2 + S 2 3 ^ 2) : ℝ) : ℂ) := by
        push_cast
        linear_combination
          -(2 * (S 0 1 ^ 2 + S 0 2 ^ 2 + S 0 3 ^ 2 + S 1 2 ^ 2 + S 1 3 ^ 2 + S 2 3 ^ 2 : ℂ)) *
            hsq_c
      rw [hexp, Complex.ofReal_re]
      ring
    linarith only [ht2, hrhs, hlhs]
  have hsum_S_sq :
      S 0 1 ^ 2 + S 0 2 ^ 2 + S 0 3 ^ 2 + S 1 2 ^ 2 + S 1 3 ^ 2 + S 2 3 ^ 2 = a ^ 2 + b ^ 2 := by
    linarith only [hH2_trace]
  have hH_det :
      (S 0 1 * S 2 3 - S 0 2 * S 1 3 + S 0 3 * S 1 2) ^ 2 = a ^ 2 * b ^ 2 := by
    have hdet_spec : H.det = ((a ^ 2 * b ^ 2 : ℝ) : ℂ) := by
      rw [hH.det_eq_prod_eigenvalues, Fin.prod_univ_four, show hH.eigenvalues = ev from rfl]
      norm_cast
      simp [hab_prod]
    have hdet_mat :
        H.det = (((S 0 1 * S 2 3 - S 0 2 * S 1 3 + S 0 3 * S 1 2) ^ 2 : ℝ) : ℂ) := by
      have hmap : (S.map Complex.ofReal).det = (S.det : ℂ) :=
        (Complex.ofRealHom.map_det S).symm
      rw [show H = Complex.I • S.map Complex.ofReal from rfl, Matrix.det_smul, Fintype.card_fin,
        show Complex.I ^ 4 = 1 by norm_num [pow_succ], one_mul, hmap,
        skew_det_fin_four S hSdiag hSskew]
    exact Complex.ofReal_injective (hdet_mat.symm.trans hdet_spec)
  have hpf_abs : |S 0 1 * S 2 3 - S 0 2 * S 1 3 + S 0 3 * S 1 2| = |a| * |b| := by
    have hsq : |S 0 1 * S 2 3 - S 0 2 * S 1 3 + S 0 3 * S 1 2| ^ 2 = (|a| * |b|) ^ 2 := by
      rw [sq_abs, hH_det, mul_pow, sq_abs, sq_abs]
    nlinarith [abs_nonneg (S 0 1 * S 2 3 - S 0 2 * S 1 3 + S 0 3 * S 1 2),
      mul_nonneg (abs_nonneg a) (abs_nonneg b)]
  let x : ℝ := S 0 1 * S 2 3
  let y : ℝ := -(S 0 2 * S 1 3)
  let z : ℝ := S 0 3 * S 1 2
  have hx_amgm : 2 * |x| ≤ S 0 1 ^ 2 + S 2 3 ^ 2 := by
    rw [show |x| = |S 0 1| * |S 2 3| from abs_mul _ _]
    nlinarith only [sq_nonneg (|S 0 1| - |S 2 3|), sq_abs (S 0 1), sq_abs (S 2 3)]
  have hy_amgm : 2 * |y| ≤ S 0 2 ^ 2 + S 1 3 ^ 2 := by
    rw [show |y| = |S 0 2| * |S 1 3| from by rw [abs_neg]; exact abs_mul _ _]
    nlinarith only [sq_nonneg (|S 0 2| - |S 1 3|), sq_abs (S 0 2), sq_abs (S 1 3)]
  have hz_amgm : 2 * |z| ≤ S 0 3 ^ 2 + S 1 2 ^ 2 := by
    rw [show |z| = |S 0 3| * |S 1 2| from abs_mul _ _]
    nlinarith only [sq_nonneg (|S 0 3| - |S 1 2|), sq_abs (S 0 3), sq_abs (S 1 2)]
  have hxyz_sum : |x| + |y| + |z| + |x + y + z| ≤ 2 := by
    have hpf_eq : x + y + z = S 0 1 * S 2 3 - S 0 2 * S 1 3 + S 0 3 * S 1 2 := by
      dsimp only [x, y, z]; ring
    have hsq_bound : a ^ 2 + b ^ 2 + 2 * (|a| * |b|) ≤ 4 := by
      have hsq1 : (|a| + |b|) ^ 2 ≤ 2 ^ 2 := by
        nlinarith only [hab_le_two, abs_nonneg a, abs_nonneg b]
      nlinarith only [hsq1, sq_abs a, sq_abs b]
    rw [hpf_eq, hpf_abs]
    linarith only [hx_amgm, hy_amgm, hz_amgm, hsum_S_sq, hsq_bound]
  have hprod_bound := abs_mul_three_le_quarter_of_sum_abs_add_le_two hxyz_sum
  have hprod_eq :
      |x * y * z| =
        |(⟪u 0, u 1⟫_ℂ).im * (⟪u 0, u 2⟫_ℂ).im * (⟪u 0, u 3⟫_ℂ).im *
          (⟪u 1, u 2⟫_ℂ).im * (⟪u 1, u 3⟫_ℂ).im * (⟪u 2, u 3⟫_ℂ).im| := by
    have hneg_prod : x * y * z =
        -((⟪u 0, u 1⟫_ℂ).im * (⟪u 0, u 2⟫_ℂ).im * (⟪u 0, u 3⟫_ℂ).im *
          (⟪u 1, u 2⟫_ℂ).im * (⟪u 1, u 3⟫_ℂ).im * (⟪u 2, u 3⟫_ℂ).im) := by
      dsimp only [x, y, z, S, G]
      rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, Matrix.of_apply,
        Matrix.of_apply, Matrix.of_apply]
      simp only [Matrix.gram_apply]
      ring
    rw [hneg_prod, abs_neg]
  linarith only [hprod_bound, hprod_eq]

/-- **Four-vector imaginary-part product inequality**: for any four vectors `ψ₀, ψ₁, ψ₂, ψ₃`
in a complex inner product space `E`,
`|∏_{i < j} Im ⟪ψᵢ, ψⱼ⟫_ℂ| ≤ (1 / 4 : ℝ) * (‖ψ₀‖ ^ 3 * ‖ψ₁‖ ^ 3 * ‖ψ₂‖ ^ 3 * ‖ψ₃‖ ^ 3)`. -/
theorem prod_im_inner_four_le {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℂ E] (ψ₀ ψ₁ ψ₂ ψ₃ : E) :
    |(⟪ψ₀, ψ₁⟫_ℂ).im * (⟪ψ₀, ψ₂⟫_ℂ).im * (⟪ψ₀, ψ₃⟫_ℂ).im *
        (⟪ψ₁, ψ₂⟫_ℂ).im * (⟪ψ₁, ψ₃⟫_ℂ).im * (⟪ψ₂, ψ₃⟫_ℂ).im| ≤
      (1 / 4 : ℝ) * (‖ψ₀‖ ^ 3 * ‖ψ₁‖ ^ 3 * ‖ψ₂‖ ^ 3 * ‖ψ₃‖ ^ 3) := by
  by_cases h0 : ‖ψ₀‖ = 0
  · have him : (⟪ψ₀, ψ₁⟫_ℂ).im = 0 := by
      have h1 := Complex.abs_im_le_norm ⟪ψ₀, ψ₁⟫_ℂ
      have h2 := norm_inner_le_norm (𝕜 := ℂ) ψ₀ ψ₁
      rw [h0, zero_mul] at h2
      exact abs_nonpos_iff.mp (h1.trans h2)
    simp [h0, him]
  by_cases h1 : ‖ψ₁‖ = 0
  · have him : (⟪ψ₀, ψ₁⟫_ℂ).im = 0 := by
      have ha := Complex.abs_im_le_norm ⟪ψ₀, ψ₁⟫_ℂ
      have hb := norm_inner_le_norm (𝕜 := ℂ) ψ₀ ψ₁
      rw [h1, mul_zero] at hb
      exact abs_nonpos_iff.mp (ha.trans hb)
    simp [h1, him]
  by_cases h2 : ‖ψ₂‖ = 0
  · have him : (⟪ψ₀, ψ₂⟫_ℂ).im = 0 := by
      have ha := Complex.abs_im_le_norm ⟪ψ₀, ψ₂⟫_ℂ
      have hb := norm_inner_le_norm (𝕜 := ℂ) ψ₀ ψ₂
      rw [h2, mul_zero] at hb
      exact abs_nonpos_iff.mp (ha.trans hb)
    simp [h2, him]
  by_cases h3 : ‖ψ₃‖ = 0
  · have him : (⟪ψ₀, ψ₃⟫_ℂ).im = 0 := by
      have ha := Complex.abs_im_le_norm ⟪ψ₀, ψ₃⟫_ℂ
      have hb := norm_inner_le_norm (𝕜 := ℂ) ψ₀ ψ₃
      rw [h3, mul_zero] at hb
      exact abs_nonpos_iff.mp (ha.trans hb)
    simp [h3, him]
  have h0p : 0 < ‖ψ₀‖ := (norm_nonneg ψ₀).lt_of_ne' h0
  have h1p : 0 < ‖ψ₁‖ := (norm_nonneg ψ₁).lt_of_ne' h1
  have h2p : 0 < ‖ψ₂‖ := (norm_nonneg ψ₂).lt_of_ne' h2
  have h3p : 0 < ‖ψ₃‖ := (norm_nonneg ψ₃).lt_of_ne' h3
  let ψ : Fin 4 → E := ![ψ₀, ψ₁, ψ₂, ψ₃]
  let u : Fin 4 → E := fun i ↦ ((‖ψ i‖⁻¹ : ℝ) : ℂ) • ψ i
  have hu : ∀ i : Fin 4, ‖u i‖ = 1 := fun i ↦ by
    have hpos : 0 < ‖ψ i‖ := by fin_cases i <;> assumption
    rw [show u i = ((‖ψ i‖⁻¹ : ℝ) : ℂ) • ψ i from rfl, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  have hunit := prod_im_inner_four_unit_le u hu
  have him_scale : ∀ (r s : ℝ) (x y : E),
      (⟪((r : ℂ) • x), ((s : ℂ) • y)⟫_ℂ).im = r * s * (⟪x, y⟫_ℂ).im := by
    intro r s x y
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    have hmul : (r : ℂ) * ((s : ℂ) * ⟪x, y⟫_ℂ) = ((r * s : ℝ) : ℂ) * ⟪x, y⟫_ℂ := by
      push_cast; ring
    rw [hmul, Complex.im_ofReal_mul]
  have hprod_scale :
      |(⟪ψ₀, ψ₁⟫_ℂ).im * (⟪ψ₀, ψ₂⟫_ℂ).im * (⟪ψ₀, ψ₃⟫_ℂ).im *
          (⟪ψ₁, ψ₂⟫_ℂ).im * (⟪ψ₁, ψ₃⟫_ℂ).im * (⟪ψ₂, ψ₃⟫_ℂ).im| =
        (‖ψ₀‖ ^ 3 * ‖ψ₁‖ ^ 3 * ‖ψ₂‖ ^ 3 * ‖ψ₃‖ ^ 3) *
          |(⟪u 0, u 1⟫_ℂ).im * (⟪u 0, u 2⟫_ℂ).im * (⟪u 0, u 3⟫_ℂ).im *
            (⟪u 1, u 2⟫_ℂ).im * (⟪u 1, u 3⟫_ℂ).im * (⟪u 2, u 3⟫_ℂ).im| := by
    have hu0 : u 0 = ((‖ψ₀‖⁻¹ : ℝ) : ℂ) • ψ₀ := rfl
    have hu1 : u 1 = ((‖ψ₁‖⁻¹ : ℝ) : ℂ) • ψ₁ := rfl
    have hu2 : u 2 = ((‖ψ₂‖⁻¹ : ℝ) : ℂ) • ψ₂ := rfl
    have hu3 : u 3 = ((‖ψ₃‖⁻¹ : ℝ) : ℂ) • ψ₃ := rfl
    rw [hu0, hu1, hu2, hu3, him_scale, him_scale, him_scale, him_scale, him_scale, him_scale]
    have hfactor :
        (‖ψ₀‖⁻¹ * ‖ψ₁‖⁻¹ * (⟪ψ₀, ψ₁⟫_ℂ).im) * (‖ψ₀‖⁻¹ * ‖ψ₂‖⁻¹ * (⟪ψ₀, ψ₂⟫_ℂ).im) *
            (‖ψ₀‖⁻¹ * ‖ψ₃‖⁻¹ * (⟪ψ₀, ψ₃⟫_ℂ).im) * (‖ψ₁‖⁻¹ * ‖ψ₂‖⁻¹ * (⟪ψ₁, ψ₂⟫_ℂ).im) *
            (‖ψ₁‖⁻¹ * ‖ψ₃‖⁻¹ * (⟪ψ₁, ψ₃⟫_ℂ).im) * (‖ψ₂‖⁻¹ * ‖ψ₃‖⁻¹ * (⟪ψ₂, ψ₃⟫_ℂ).im) =
          (‖ψ₀‖ ^ 3 * ‖ψ₁‖ ^ 3 * ‖ψ₂‖ ^ 3 * ‖ψ₃‖ ^ 3)⁻¹ *
            ((⟪ψ₀, ψ₁⟫_ℂ).im * (⟪ψ₀, ψ₂⟫_ℂ).im * (⟪ψ₀, ψ₃⟫_ℂ).im *
              (⟪ψ₁, ψ₂⟫_ℂ).im * (⟪ψ₁, ψ₃⟫_ℂ).im * (⟪ψ₂, ψ₃⟫_ℂ).im) := by
      field_simp [h0, h1, h2, h3]
    have hpos3 : 0 < ‖ψ₀‖ ^ 3 * ‖ψ₁‖ ^ 3 * ‖ψ₂‖ ^ 3 * ‖ψ₃‖ ^ 3 := by positivity
    conv_rhs => rw [hfactor, abs_mul, abs_inv, abs_of_pos hpos3]
    field_simp [h0, h1, h2, h3]
  rw [hprod_scale]
  have hnonneg : 0 ≤ ‖ψ₀‖ ^ 3 * ‖ψ₁‖ ^ 3 * ‖ψ₂‖ ^ 3 * ‖ψ₃‖ ^ 3 := by positivity
  calc
    (‖ψ₀‖ ^ 3 * ‖ψ₁‖ ^ 3 * ‖ψ₂‖ ^ 3 * ‖ψ₃‖ ^ 3) *
        |(⟪u 0, u 1⟫_ℂ).im * (⟪u 0, u 2⟫_ℂ).im * (⟪u 0, u 3⟫_ℂ).im *
          (⟪u 1, u 2⟫_ℂ).im * (⟪u 1, u 3⟫_ℂ).im * (⟪u 2, u 3⟫_ℂ).im|
        ≤ (‖ψ₀‖ ^ 3 * ‖ψ₁‖ ^ 3 * ‖ψ₂‖ ^ 3 * ‖ψ₃‖ ^ 3) * (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hunit hnonneg
    _ = (1 / 4 : ℝ) * (‖ψ₀‖ ^ 3 * ‖ψ₁‖ ^ 3 * ‖ψ₂‖ ^ 3 * ‖ψ₃‖ ^ 3) := by ring

end ComplexFourVector

section Witnesses

/-- Equality and strict improvement witness for Buzano's inequality on
`EuclideanSpace ℂ (Fin 2)` using `ψ₁ = e₀`, `ψ₂ = e₁`, and `ψ₃ = e₀ + e₁`. -/
theorem exists_buzano_eq_finTwo :
    ∃ ψ₁ ψ₂ ψ₃ : EuclideanSpace ℂ (Fin 2),
      ψ₁ ≠ 0 ∧ ψ₂ ≠ 0 ∧ ψ₃ ≠ 0 ∧ ⟪ψ₁, ψ₃⟫_ℂ * ⟪ψ₃, ψ₂⟫_ℂ ≠ 0 ∧
        ‖⟪ψ₁, ψ₃⟫_ℂ * ⟪ψ₃, ψ₂⟫_ℂ‖ =
          (1 / 2 : ℝ) * (‖ψ₁‖ * ‖ψ₂‖ + ‖⟪ψ₁, ψ₂⟫_ℂ‖) * ‖ψ₃‖ ^ 2 ∧
        ‖⟪ψ₁, ψ₃⟫_ℂ * ⟪ψ₃, ψ₂⟫_ℂ‖ < ‖ψ₁‖ * ‖ψ₂‖ * ‖ψ₃‖ ^ 2 := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℂ 0
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℂ 1
  have h1 : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.1 0
  have h2 : ‖e₁‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.1 1
  have h12 : ⟪e₀, e₁⟫_ℂ = 0 :=
    (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
  have h00 : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h1]; norm_num
  have h11 : ⟪e₁, e₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h2]; norm_num
  have h13 : ⟪e₀, e₀ + e₁⟫_ℂ = 1 := by rw [inner_add_right, h00, h12, add_zero]
  have h32 : ⟪e₀ + e₁, e₁⟫_ℂ = 1 := by rw [inner_add_left, h12, h11, zero_add]
  have h3sq : ‖e₀ + e₁‖ ^ 2 = 2 := by
    rw [norm_add_sq (𝕜 := ℂ), h1, h2, h12]
    norm_num
  refine ⟨e₀, e₁, e₀ + e₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.ne_zero 0
  · exact (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.ne_zero 1
  · intro h
    have h0 : (e₀ + e₁) 0 = (0 : ℂ) := by rw [h]; rfl
    simp [e₀, e₁, EuclideanSpace.basisFun_apply] at h0
  · rw [h13, h32]
    norm_num
  · rw [h13, h32, h1, h2, h12, h3sq]
    norm_num
  · rw [h13, h32, h1, h2, h3sq]
    norm_num

/-- Non-degenerate equality witness for the Lupu--Schwarz inequality on
`EuclideanSpace ℂ (Fin 2)`. -/
theorem exists_lupu_schwarz_eq_finTwo :
    ∃ ψ₁ ψ₂ ψ₃ : EuclideanSpace ℂ (Fin 2),
      ψ₁ ≠ 0 ∧ ψ₂ ≠ 0 ∧ ψ₃ ≠ 0 ∧
        ⟪ψ₁, ψ₂⟫_ℂ * ⟪ψ₂, ψ₃⟫_ℂ * ⟪ψ₃, ψ₁⟫_ℂ ≠ 0 ∧
        ‖ψ₁‖ ^ 2 * ‖⟪ψ₂, ψ₃⟫_ℂ‖ ^ 2 + ‖ψ₂‖ ^ 2 * ‖⟪ψ₃, ψ₁⟫_ℂ‖ ^ 2 +
            ‖ψ₃‖ ^ 2 * ‖⟪ψ₁, ψ₂⟫_ℂ‖ ^ 2 =
          ‖ψ₁‖ ^ 2 * ‖ψ₂‖ ^ 2 * ‖ψ₃‖ ^ 2 +
            2 * ‖⟪ψ₁, ψ₂⟫_ℂ * ⟪ψ₂, ψ₃⟫_ℂ * ⟪ψ₃, ψ₁⟫_ℂ‖ := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℂ 0
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℂ 1
  let ψ₁ := e₀
  let ψ₂ := e₀ + e₁
  let ψ₃ := (2 : ℂ) • e₀ + e₁
  have h1 : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.1 0
  have h2 : ‖e₁‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.1 1
  have h01 : ⟪e₀, e₁⟫_ℂ = 0 :=
    (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
  have h10 : ⟪e₁, e₀⟫_ℂ = 0 := by rw [← inner_conj_symm, h01, map_zero]
  have h00 : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h1]; norm_num
  have h11 : ⟪e₁, e₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h2]; norm_num
  have h12 : ⟪ψ₁, ψ₂⟫_ℂ = 1 := by
    rw [show ψ₁ = e₀ from rfl, show ψ₂ = e₀ + e₁ from rfl, inner_add_right, h00, h01, add_zero]
  have h23 : ⟪ψ₂, ψ₃⟫_ℂ = 3 := by
    simp only [ψ₂, ψ₃, inner_add_left, inner_add_right, inner_smul_right, h00, h01, h10, h11]
    norm_num
  have h31 : ⟪ψ₃, ψ₁⟫_ℂ = 2 := by
    simp only [ψ₁, ψ₃, inner_add_left, inner_smul_left, h00, h10, map_ofNat]
    norm_num
  have hn2 : ‖ψ₂‖ ^ 2 = 2 := by
    rw [show ψ₂ = e₀ + e₁ from rfl, norm_add_sq (𝕜 := ℂ), h1, h2, h01]
    norm_num
  have hn3 : ‖ψ₃‖ ^ 2 = 5 := by
    rw [show ψ₃ = (2 : ℂ) • e₀ + e₁ from rfl, norm_add_sq (𝕜 := ℂ), norm_smul, h1, h2,
      inner_smul_left, h01]
    norm_num
  refine ⟨ψ₁, ψ₂, ψ₃, ?_, ?_, ?_, ?_, ?_⟩
  · exact (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.ne_zero 0
  · intro h
    have h0 : ψ₂ 0 = (0 : ℂ) := by rw [h]; rfl
    simp [ψ₂, e₀, e₁, EuclideanSpace.basisFun_apply] at h0
  · intro h
    have h0 : ψ₃ 1 = (0 : ℂ) := by rw [h]; rfl
    simp [ψ₃, e₀, e₁, EuclideanSpace.basisFun_apply] at h0
  · rw [h12, h23, h31]
    norm_num
  · rw [h12, h23, h31, show ‖ψ₁‖ = 1 from h1, hn2, hn3]
    norm_num

/-- Sharpness and equality witness for `prod_im_inner_four_le` on
`EuclideanSpace ℂ (Fin 2)`. -/
theorem exists_prod_im_inner_four_eq_finTwo :
    ∃ ψ₀ ψ₁ ψ₂ ψ₃ : EuclideanSpace ℂ (Fin 2),
      ψ₀ ≠ 0 ∧ ψ₁ ≠ 0 ∧ ψ₂ ≠ 0 ∧ ψ₃ ≠ 0 ∧
        (⟪ψ₀, ψ₁⟫_ℂ).im * (⟪ψ₀, ψ₂⟫_ℂ).im * (⟪ψ₀, ψ₃⟫_ℂ).im *
            (⟪ψ₁, ψ₂⟫_ℂ).im * (⟪ψ₁, ψ₃⟫_ℂ).im * (⟪ψ₂, ψ₃⟫_ℂ).im ≠ 0 ∧
        |(⟪ψ₀, ψ₁⟫_ℂ).im * (⟪ψ₀, ψ₂⟫_ℂ).im * (⟪ψ₀, ψ₃⟫_ℂ).im *
            (⟪ψ₁, ψ₂⟫_ℂ).im * (⟪ψ₁, ψ₃⟫_ℂ).im * (⟪ψ₂, ψ₃⟫_ℂ).im| =
          (1 / 4 : ℝ) * (‖ψ₀‖ ^ 3 * ‖ψ₁‖ ^ 3 * ‖ψ₂‖ ^ 3 * ‖ψ₃‖ ^ 3) := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℂ 0
  let ψ₀ := e₀
  let ψ₁ := (1 + Complex.I) • e₀
  let ψ₂ := (-1 + Complex.I) • e₀
  let ψ₃ := Complex.I • e₀
  have h0norm : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.1 0
  have h00 : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h0norm]; norm_num
  have h0ne : e₀ ≠ 0 := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.ne_zero 0
  have hsmul : ∀ (a b : ℂ), ⟪a • e₀, b • e₀⟫_ℂ = starRingEnd ℂ a * b := fun a b ↦ by
    rw [inner_smul_left, inner_smul_right, h00, mul_one]
  have h01 : ⟪ψ₀, ψ₁⟫_ℂ = 1 + Complex.I := by
    rw [show ψ₀ = e₀ from rfl, show ψ₁ = (1 + Complex.I) • e₀ from rfl,
      inner_smul_right, h00, mul_one]
  have h02 : ⟪ψ₀, ψ₂⟫_ℂ = -1 + Complex.I := by
    rw [show ψ₀ = e₀ from rfl, show ψ₂ = (-1 + Complex.I) • e₀ from rfl,
      inner_smul_right, h00, mul_one]
  have h03 : ⟪ψ₀, ψ₃⟫_ℂ = Complex.I := by
    rw [show ψ₀ = e₀ from rfl, show ψ₃ = Complex.I • e₀ from rfl,
      inner_smul_right, h00, mul_one]
  have h12 : ⟪ψ₁, ψ₂⟫_ℂ = 2 * Complex.I := by
    rw [show ψ₁ = (1 + Complex.I) • e₀ from rfl, show ψ₂ = (-1 + Complex.I) • e₀ from rfl, hsmul]
    apply Complex.ext
    · simp
    · simp; ring
  have h13 : ⟪ψ₁, ψ₃⟫_ℂ = 1 + Complex.I := by
    rw [show ψ₁ = (1 + Complex.I) • e₀ from rfl, show ψ₃ = Complex.I • e₀ from rfl, hsmul]
    apply Complex.ext <;> simp
  have h23 : ⟪ψ₂, ψ₃⟫_ℂ = 1 - Complex.I := by
    rw [show ψ₂ = (-1 + Complex.I) • e₀ from rfl, show ψ₃ = Complex.I • e₀ from rfl, hsmul]
    apply Complex.ext <;> simp
  refine ⟨ψ₀, ψ₁, ψ₂, ψ₃, h0ne, ?_, ?_, ?_, ?_, ?_⟩
  · exact smul_ne_zero (by norm_num [Complex.ext_iff]) h0ne
  · exact smul_ne_zero (by norm_num [Complex.ext_iff]) h0ne
  · exact smul_ne_zero Complex.I_ne_zero h0ne
  · rw [h01, h02, h03, h12, h13, h23]
    norm_num
  · have hn0 : ‖ψ₀‖ = 1 := h0norm
    have hn3 : ‖ψ₃‖ = 1 := by simp [ψ₃, norm_smul, h0norm]
    have hn1_sq : ‖ψ₁‖ ^ 2 = 2 := by
      rw [show ψ₁ = (1 + Complex.I) • e₀ from rfl, norm_smul, h0norm, mul_one,
        Complex.sq_norm, Complex.normSq_apply]
      norm_num
    have hn2_sq : ‖ψ₂‖ ^ 2 = 2 := by
      rw [show ψ₂ = (-1 + Complex.I) • e₀ from rfl, norm_smul, h0norm, mul_one,
        Complex.sq_norm, Complex.normSq_apply]
      norm_num
    have hn12 : ‖ψ₁‖ ^ 3 * ‖ψ₂‖ ^ 3 = 8 := by
      have hprod_sq : (‖ψ₁‖ * ‖ψ₂‖) ^ 2 = 4 := by
        rw [mul_pow, hn1_sq, hn2_sq]
        norm_num
      have hprod : ‖ψ₁‖ * ‖ψ₂‖ = 2 := by
        nlinarith [mul_nonneg (norm_nonneg ψ₁) (norm_nonneg ψ₂)]
      calc
        ‖ψ₁‖ ^ 3 * ‖ψ₂‖ ^ 3 = (‖ψ₁‖ * ‖ψ₂‖) ^ 3 := by ring
        _ = 8 := by rw [hprod]; norm_num
    rw [h01, h02, h03, h12, h13, h23, hn0, hn3]
    calc
      |(1 + Complex.I).im * (-1 + Complex.I).im * Complex.I.im * (2 * Complex.I).im *
          (1 + Complex.I).im * (1 - Complex.I).im| = 2 := by norm_num
      _ = (1 / 4 : ℝ) * (1 ^ 3 * (‖ψ₁‖ ^ 3 * ‖ψ₂‖ ^ 3) * 1 ^ 3) := by rw [hn12]; norm_num
      _ = (1 / 4 : ℝ) * (1 ^ 3 * ‖ψ₁‖ ^ 3 * ‖ψ₂‖ ^ 3 * 1 ^ 3) := by ring

end Witnesses

end InnerProductSpace
