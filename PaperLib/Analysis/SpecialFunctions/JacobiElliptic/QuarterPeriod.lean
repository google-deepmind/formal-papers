module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Addition.Basic
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Symmetric Sum-Difference Identities and Quarter-Period Shifts for Jacobi Elliptic Functions

For a real elliptic modulus `k : ℝ` with `k ^ 2 < 1`, `TauCeti.Real` defines `jacobiSn k u`,
`jacobiCn k u`, `jacobiDn k u`, and their addition theorems. This module establishes:

* the six rationalized symmetric sum and difference identities for `sn(y ± δ, k)`,
  `cn(y ± δ, k)`, and `dn(y ± δ, k)` over the common denominator
  `1 + jacobiShiftParam k δ * cn(y, k) ^ 2`;
* the four hyperbolic sum and difference identities for `tanh(y ± δ)` and `(cosh(y ± δ))⁻¹`
  over `sinh δ ^ 2 + cosh y ^ 2`;
* the quarter-period translation identities for `sn(u + K(k), k)`, `cn(u + K(k), k)`, and
  `dn(u + K(k), k)` and the exact half-quarter-period values at `K(k) / 2`.

## Main declarations

* `Real.jacobiShiftParam`, `Real.jacobiShiftParam_def`, `Real.jacobiShiftParam_nonneg`,
  `Real.one_add_jacobiShiftParam_mul_jacobiCn_sq_pos`: the elliptic shift parameter
  `B(k, δ) = k ^ 2 * sn(δ, k) ^ 2 / dn(δ, k) ^ 2` and denominator positivity.
* `Real.jacobiSn_add_jacobiSn_sub`, `Real.jacobiSn_sub_jacobiSn_sub`,
  `Real.jacobiCn_add_jacobiCn_sub`, `Real.jacobiCn_sub_sub_jacobiCn_add`,
  `Real.jacobiDn_add_jacobiDn_sub`, `Real.jacobiDn_sub_sub_jacobiDn_add`:
  rationalized sum and difference formulas for `sn`, `cn`, and `dn`.
* `Real.sinh_sq_add_cosh_sq_pos`, `Real.tanh_add_add_tanh_sub`, `Real.tanh_add_sub_tanh_sub`,
  `Real.inv_cosh_add_add_inv_cosh_sub`, `Real.inv_cosh_sub_sub_inv_cosh_add`:
  hyperbolic sum and difference formulas for `tanh` and `cosh⁻¹`.
* `Real.jacobiSn_add_legendreK`, `Real.jacobiCn_add_legendreK`, `Real.jacobiDn_add_legendreK`:
  quarter-period shift identities by `legendreK k`.
* `Real.jacobiDn_legendreK_div_two`, `Real.jacobiSn_legendreK_div_two_sq`,
  `Real.jacobiCn_legendreK_div_two_sq`, `Real.jacobiSn_legendreK_div_two`,
  `Real.jacobiCn_legendreK_div_two`: exact values at `legendreK k / 2`.

## References

* Avinash Khare, Avadh Saxena, *Nonlocal Superposed Solutions II: Coupled Nonlinear Equations*,
  arXiv:2209.06976 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Real

open TauCeti.Real

/-! ### Symmetric sum and difference identities for Jacobi elliptic functions -/

/-- The elliptic shift ratio `B(k, δ) = k ^ 2 * sn(δ, k) ^ 2 / dn(δ, k) ^ 2` governing rationalized
sums and differences of translated Jacobi elliptic functions. -/
@[expose] noncomputable def jacobiShiftParam (k δ : ℝ) : ℝ :=
  k ^ 2 * jacobiSn k δ ^ 2 / jacobiDn k δ ^ 2

/-- Unfolding formula for `Real.jacobiShiftParam`. -/
theorem jacobiShiftParam_def (k δ : ℝ) :
    jacobiShiftParam k δ = k ^ 2 * jacobiSn k δ ^ 2 / jacobiDn k δ ^ 2 :=
  rfl

/-- Nonnegativity of `Real.jacobiShiftParam` for all `k δ : ℝ`. -/
theorem jacobiShiftParam_nonneg (k δ : ℝ) : 0 ≤ jacobiShiftParam k δ := by
  rw [jacobiShiftParam_def]
  positivity

private lemma dn_sq_mul_one_add_shift_cn_sq {k : ℝ} (hk : k ^ 2 < 1) (y δ : ℝ) :
    jacobiDn k δ ^ 2 * (1 + jacobiShiftParam k δ * jacobiCn k y ^ 2) =
      1 - k ^ 2 * jacobiSn k y ^ 2 * jacobiSn k δ ^ 2 := by
  have hdn : jacobiDn k δ ≠ 0 := (jacobiDn_pos hk δ).ne'
  have hdn_sq : jacobiDn k δ ^ 2 = 1 - k ^ 2 * jacobiSn k δ ^ 2 := jacobiDn_sq hk.le δ
  have hsn_sq : jacobiSn k y ^ 2 = 1 - jacobiCn k y ^ 2 := by
    linarith [jacobiSn_sq_add_jacobiCn_sq k y]
  rw [jacobiShiftParam_def]
  field_simp [hdn]
  linear_combination hdn_sq + k ^ 2 * jacobiSn k δ ^ 2 * hsn_sq

/-- Strict positivity of the common denominator `1 + B(k, δ) * cn(y, k) ^ 2` when `k ^ 2 < 1`. -/
theorem one_add_jacobiShiftParam_mul_jacobiCn_sq_pos {k : ℝ} (hk : k ^ 2 < 1) (y δ : ℝ) :
    0 < 1 + jacobiShiftParam k δ * jacobiCn k y ^ 2 := by
  have hprod : 0 < jacobiDn k δ ^ 2 * (1 + jacobiShiftParam k δ * jacobiCn k y ^ 2) := by
    rw [dn_sq_mul_one_add_shift_cn_sq hk y δ]
    exact one_sub_sq_mul_jacobiSn_sq_mul_jacobiSn_sq_pos hk y δ
  exact pos_of_mul_pos_right hprod (sq_nonneg _)

private lemma div_jacobiAddDenom_eq_div_dn_mul_shift {k : ℝ} (hk : k ^ 2 < 1) (y δ a b : ℝ)
    (hab : a = b * jacobiDn k δ) :
    a / (1 - k ^ 2 * jacobiSn k y ^ 2 * jacobiSn k δ ^ 2) =
      b / (jacobiDn k δ * (1 + jacobiShiftParam k δ * jacobiCn k y ^ 2)) := by
  have hD : 1 - k ^ 2 * jacobiSn k y ^ 2 * jacobiSn k δ ^ 2 ≠ 0 :=
    (one_sub_sq_mul_jacobiSn_sq_mul_jacobiSn_sq_pos hk y δ).ne'
  have hdn : jacobiDn k δ ≠ 0 := (jacobiDn_pos hk δ).ne'
  have hden : 1 + jacobiShiftParam k δ * jacobiCn k y ^ 2 ≠ 0 :=
    (one_add_jacobiShiftParam_mul_jacobiCn_sq_pos hk y δ).ne'
  have hrel := dn_sq_mul_one_add_shift_cn_sq hk y δ
  rw [div_eq_div_iff hD (mul_ne_zero hdn hden)]
  linear_combination hab * (jacobiDn k δ * (1 + jacobiShiftParam k δ * jacobiCn k y ^ 2)) +
    b * hrel

/-- Symmetric sum identity for `jacobiSn`:
`sn(y + δ, k) + sn(y - δ, k) = 2 sn(y, k) cn(δ, k) / (dn(δ, k) (1 + B cn(y, k)²))`. -/
theorem jacobiSn_add_jacobiSn_sub {k : ℝ} (hk : k ^ 2 < 1) (y δ : ℝ) :
    jacobiSn k (y + δ) + jacobiSn k (y - δ) =
      2 * jacobiSn k y * jacobiCn k δ /
        (jacobiDn k δ * (1 + jacobiShiftParam k δ * jacobiCn k y ^ 2)) := by
  have hsub : y - δ = y + (-δ) := sub_eq_add_neg y δ
  rw [hsub, jacobiSn_add hk y δ, jacobiSn_add hk y (-δ),
    jacobiSn_neg, jacobiCn_neg, jacobiDn_neg, neg_sq, ← add_div]
  exact div_jacobiAddDenom_eq_div_dn_mul_shift hk y δ _ _ (by ring)

/-- Symmetric difference identity for `jacobiSn`:
`sn(y + δ, k) - sn(y - δ, k) = 2 cn(y, k) dn(y, k) sn(δ, k) / (dn(δ, k)² (1 + B cn(y, k)²))`. -/
theorem jacobiSn_sub_jacobiSn_sub {k : ℝ} (hk : k ^ 2 < 1) (y δ : ℝ) :
    jacobiSn k (y + δ) - jacobiSn k (y - δ) =
      2 * jacobiCn k y * jacobiDn k y * jacobiSn k δ /
        (jacobiDn k δ ^ 2 * (1 + jacobiShiftParam k δ * jacobiCn k y ^ 2)) := by
  have hsub : y - δ = y + (-δ) := sub_eq_add_neg y δ
  rw [hsub, jacobiSn_add hk y δ, jacobiSn_add hk y (-δ),
    jacobiSn_neg, jacobiCn_neg, jacobiDn_neg, neg_sq, ← sub_div,
    dn_sq_mul_one_add_shift_cn_sq hk y δ]
  ring_nf

/-- Symmetric sum identity for `jacobiCn`:
`cn(y + δ, k) + cn(y - δ, k) = 2 cn(y, k) cn(δ, k) / (dn(δ, k)² (1 + B cn(y, k)²))`. -/
theorem jacobiCn_add_jacobiCn_sub {k : ℝ} (hk : k ^ 2 < 1) (y δ : ℝ) :
    jacobiCn k (y + δ) + jacobiCn k (y - δ) =
      2 * jacobiCn k y * jacobiCn k δ /
        (jacobiDn k δ ^ 2 * (1 + jacobiShiftParam k δ * jacobiCn k y ^ 2)) := by
  have hsub : y - δ = y + (-δ) := sub_eq_add_neg y δ
  rw [hsub, jacobiCn_add hk y δ, jacobiCn_add hk y (-δ),
    jacobiSn_neg, jacobiCn_neg, jacobiDn_neg, neg_sq, ← add_div,
    dn_sq_mul_one_add_shift_cn_sq hk y δ]
  ring_nf

/-- Symmetric difference identity for `jacobiCn`:
`cn(y - δ, k) - cn(y + δ, k) = 2 sn(y, k) dn(y, k) sn(δ, k) / (dn(δ, k) (1 + B cn(y, k)²))`. -/
theorem jacobiCn_sub_sub_jacobiCn_add {k : ℝ} (hk : k ^ 2 < 1) (y δ : ℝ) :
    jacobiCn k (y - δ) - jacobiCn k (y + δ) =
      2 * jacobiSn k y * jacobiDn k y * jacobiSn k δ /
        (jacobiDn k δ * (1 + jacobiShiftParam k δ * jacobiCn k y ^ 2)) := by
  have hsub : y - δ = y + (-δ) := sub_eq_add_neg y δ
  rw [hsub, jacobiCn_add hk y (-δ), jacobiCn_add hk y δ,
    jacobiSn_neg, jacobiCn_neg, jacobiDn_neg, neg_sq, ← sub_div]
  exact div_jacobiAddDenom_eq_div_dn_mul_shift hk y δ _ _ (by ring)

/-- Symmetric sum identity for `jacobiDn`:
`dn(y + δ, k) + dn(y - δ, k) = 2 dn(y, k) / (dn(δ, k) (1 + B cn(y, k)²))`. -/
theorem jacobiDn_add_jacobiDn_sub {k : ℝ} (hk : k ^ 2 < 1) (y δ : ℝ) :
    jacobiDn k (y + δ) + jacobiDn k (y - δ) =
      2 * jacobiDn k y /
        (jacobiDn k δ * (1 + jacobiShiftParam k δ * jacobiCn k y ^ 2)) := by
  have hsub : y - δ = y + (-δ) := sub_eq_add_neg y δ
  rw [hsub, jacobiDn_add hk y δ, jacobiDn_add hk y (-δ),
    jacobiSn_neg, jacobiCn_neg, jacobiDn_neg, neg_sq, ← add_div]
  exact div_jacobiAddDenom_eq_div_dn_mul_shift hk y δ _ _ (by ring)

/-- Symmetric difference identity for `jacobiDn`:
`dn(y - δ, k) - dn(y + δ, k) =
  2 k² sn(y, k) cn(y, k) sn(δ, k) cn(δ, k) / (dn(δ, k)² (1 + B cn(y, k)²))`. -/
theorem jacobiDn_sub_sub_jacobiDn_add {k : ℝ} (hk : k ^ 2 < 1) (y δ : ℝ) :
    jacobiDn k (y - δ) - jacobiDn k (y + δ) =
      2 * k ^ 2 * jacobiSn k y * jacobiCn k y * jacobiSn k δ * jacobiCn k δ /
        (jacobiDn k δ ^ 2 * (1 + jacobiShiftParam k δ * jacobiCn k y ^ 2)) := by
  have hsub : y - δ = y + (-δ) := sub_eq_add_neg y δ
  rw [hsub, jacobiDn_add hk y (-δ), jacobiDn_add hk y δ,
    jacobiSn_neg, jacobiCn_neg, jacobiDn_neg, neg_sq, ← sub_div,
    dn_sq_mul_one_add_shift_cn_sq hk y δ]
  ring_nf

/-! ### Hyperbolic sum and difference identities -/

/-- Strict positivity of `sinh δ ^ 2 + cosh y ^ 2` for all real `y δ : ℝ`. -/
theorem sinh_sq_add_cosh_sq_pos (y δ : ℝ) : 0 < sinh δ ^ 2 + cosh y ^ 2 := by
  have hc : 0 < cosh y := cosh_pos y
  positivity

private lemma cosh_add_mul_cosh_sub (y δ : ℝ) :
    cosh (y + δ) * cosh (y - δ) = sinh δ ^ 2 + cosh y ^ 2 := by
  rw [cosh_add, cosh_sub]
  linear_combination cosh y ^ 2 * cosh_sq_sub_sinh_sq δ + sinh δ ^ 2 * cosh_sq_sub_sinh_sq y

/-- Hyperbolic kink sum identity:
`tanh(y + δ) + tanh(y - δ) = 2 sinh y cosh y / (sinh² δ + cosh² y)`. -/
theorem tanh_add_add_tanh_sub (y δ : ℝ) :
    tanh (y + δ) + tanh (y - δ) = 2 * sinh y * cosh y / (sinh δ ^ 2 + cosh y ^ 2) := by
  have hp : cosh (y + δ) ≠ 0 := (cosh_pos (y + δ)).ne'
  have hm : cosh (y - δ) ≠ 0 := (cosh_pos (y - δ)).ne'
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, div_add_div _ _ hp hm,
    cosh_add_mul_cosh_sub y δ]
  congr 1
  rw [sinh_add, sinh_sub, cosh_add, cosh_sub]
  linear_combination 2 * sinh y * cosh y * cosh_sq_sub_sinh_sq δ

/-- Hyperbolic kink-antikink difference identity:
`tanh(y + δ) - tanh(y - δ) = sinh(2 δ) / (sinh² δ + cosh² y)`. -/
theorem tanh_add_sub_tanh_sub (y δ : ℝ) :
    tanh (y + δ) - tanh (y - δ) = sinh (2 * δ) / (sinh δ ^ 2 + cosh y ^ 2) := by
  have hp : cosh (y + δ) ≠ 0 := (cosh_pos (y + δ)).ne'
  have hm : cosh (y - δ) ≠ 0 := (cosh_pos (y - δ)).ne'
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, div_sub_div _ _ hp hm,
    cosh_add_mul_cosh_sub y δ, sinh_two_mul]
  congr 1
  rw [sinh_add, sinh_sub, cosh_add, cosh_sub]
  linear_combination 2 * sinh δ * cosh δ * cosh_sq_sub_sinh_sq y

/-- Hyperbolic pulse sum identity:
`(cosh(y + δ))⁻¹ + (cosh(y - δ))⁻¹ = 2 cosh y cosh δ / (sinh² δ + cosh² y)`. -/
theorem inv_cosh_add_add_inv_cosh_sub (y δ : ℝ) :
    (cosh (y + δ))⁻¹ + (cosh (y - δ))⁻¹ =
      2 * cosh y * cosh δ / (sinh δ ^ 2 + cosh y ^ 2) := by
  have hp : cosh (y + δ) ≠ 0 := (cosh_pos (y + δ)).ne'
  have hm : cosh (y - δ) ≠ 0 := (cosh_pos (y - δ)).ne'
  rw [inv_eq_one_div, inv_eq_one_div, div_add_div _ _ hp hm, cosh_add_mul_cosh_sub y δ]
  congr 1
  rw [cosh_add, cosh_sub]
  ring

/-- Hyperbolic pulse difference identity:
`(cosh(y - δ))⁻¹ - (cosh(y + δ))⁻¹ = 2 sinh y sinh δ / (sinh² δ + cosh² y)`. -/
theorem inv_cosh_sub_sub_inv_cosh_add (y δ : ℝ) :
    (cosh (y - δ))⁻¹ - (cosh (y + δ))⁻¹ =
      2 * sinh y * sinh δ / (sinh δ ^ 2 + cosh y ^ 2) := by
  have hp : cosh (y + δ) ≠ 0 := (cosh_pos (y + δ)).ne'
  have hm : cosh (y - δ) ≠ 0 := (cosh_pos (y - δ)).ne'
  rw [inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ hm hp,
    mul_comm (cosh (y - δ)) (cosh (y + δ)), cosh_add_mul_cosh_sub y δ]
  congr 1
  rw [cosh_add, cosh_sub]
  ring

/-! ### Quarter-period shifts and exact values at `K(k) / 2` -/

/-- Quarter-period shift formula for `jacobiSn`:
`sn(u + K(k), k) = cn(u, k) / dn(u, k)`. -/
private theorem jacobiSn_add_legendreK {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiSn k (u + legendreK k) = jacobiCn k u / jacobiDn k u := by
  have hdn : jacobiDn k u ≠ 0 := (jacobiDn_pos hk u).ne'
  have hdn_sq : 1 - k ^ 2 * jacobiSn k u ^ 2 = jacobiDn k u ^ 2 := (jacobiDn_sq hk.le u).symm
  rw [jacobiSn_add hk u (legendreK k), jacobiSn_legendreK hk, jacobiCn_legendreK hk]
  have hden : 1 - k ^ 2 * jacobiSn k u ^ 2 * 1 ^ 2 = jacobiDn k u ^ 2 := by
    simpa using hdn_sq
  rw [hden]
  field_simp [hdn]
  ring

/-- Quarter-period shift formula for `jacobiCn`:
`cn(u + K(k), k) = -√(1 - k²) * sn(u, k) / dn(u, k)`. -/
private theorem jacobiCn_add_legendreK {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiCn k (u + legendreK k) = -√(1 - k ^ 2) * jacobiSn k u / jacobiDn k u := by
  have hdn : jacobiDn k u ≠ 0 := (jacobiDn_pos hk u).ne'
  have hdn_sq : 1 - k ^ 2 * jacobiSn k u ^ 2 = jacobiDn k u ^ 2 := (jacobiDn_sq hk.le u).symm
  rw [jacobiCn_add hk u (legendreK k), jacobiSn_legendreK hk, jacobiCn_legendreK hk,
    jacobiDn_legendreK hk]
  have hden : 1 - k ^ 2 * jacobiSn k u ^ 2 * 1 ^ 2 = jacobiDn k u ^ 2 := by
    simpa using hdn_sq
  rw [hden]
  field_simp [hdn]
  ring

/-- Quarter-period shift formula for `jacobiDn`:
`dn(u + K(k), k) = √(1 - k²) / dn(u, k)`. -/
theorem jacobiDn_add_legendreK' {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiDn k (u + legendreK k) = √(1 - k ^ 2) / jacobiDn k u := by
  have hdn : jacobiDn k u ≠ 0 := (jacobiDn_pos hk u).ne'
  have hdn_sq : 1 - k ^ 2 * jacobiSn k u ^ 2 = jacobiDn k u ^ 2 := (jacobiDn_sq hk.le u).symm
  rw [jacobiDn_add hk u (legendreK k), jacobiSn_legendreK hk, jacobiCn_legendreK hk,
    jacobiDn_legendreK hk]
  have hden : 1 - k ^ 2 * jacobiSn k u ^ 2 * 1 ^ 2 = jacobiDn k u ^ 2 := by
    simpa using hdn_sq
  rw [hden]
  field_simp [hdn]
  ring

/-- Exact value of `jacobiDn` at the half-quarter period `K(k) / 2`:
`dn(K(k) / 2, k) = √(√(1 - k²))`. -/
theorem jacobiDn_legendreK_div_two {k : ℝ} (hk : k ^ 2 < 1) :
    jacobiDn k (legendreK k / 2) = √(√(1 - k ^ 2)) := by
  have hpos : 0 < jacobiDn k (legendreK k / 2) := jacobiDn_pos hk (legendreK k / 2)
  have hshift := jacobiDn_add_legendreK' hk (-legendreK k / 2)
  have harg : -legendreK k / 2 + legendreK k = legendreK k / 2 := by ring
  have hneg : jacobiDn k (-legendreK k / 2) = jacobiDn k (legendreK k / 2) := by
    rw [neg_div, jacobiDn_neg]
  rw [harg, hneg] at hshift
  have h1 := (eq_div_iff hpos.ne').mp hshift
  have hsq : jacobiDn k (legendreK k / 2) ^ 2 = √(1 - k ^ 2) := by
    linear_combination h1
  rw [← sqrt_sq hpos.le, hsq]

/-- Squared value of `jacobiSn` at `K(k) / 2`:
`sn(K(k) / 2, k)² = 1 / (1 + √(1 - k²))`. -/
theorem jacobiSn_legendreK_div_two_sq {k : ℝ} (hk : k ^ 2 < 1) :
    jacobiSn k (legendreK k / 2) ^ 2 = 1 / (1 + √(1 - k ^ 2)) := by
  have hk' : 0 < √(1 - k ^ 2) := sqrt_pos.mpr (sub_pos.mpr hk)
  have hdn_pos : 0 < jacobiDn k (legendreK k / 2) := jacobiDn_pos hk (legendreK k / 2)
  have hshift := jacobiSn_add_legendreK hk (-legendreK k / 2)
  have harg : -legendreK k / 2 + legendreK k = legendreK k / 2 := by ring
  have hcn_neg : jacobiCn k (-legendreK k / 2) = jacobiCn k (legendreK k / 2) := by
    rw [neg_div, jacobiCn_neg]
  have hdn_neg : jacobiDn k (-legendreK k / 2) = jacobiDn k (legendreK k / 2) := by
    rw [neg_div, jacobiDn_neg]
  rw [harg, hcn_neg, hdn_neg] at hshift
  have hcn_eq : jacobiCn k (legendreK k / 2) =
      jacobiSn k (legendreK k / 2) * jacobiDn k (legendreK k / 2) :=
    ((eq_div_iff hdn_pos.ne').mp hshift).symm
  have hdn_sq : jacobiDn k (legendreK k / 2) ^ 2 = √(1 - k ^ 2) := by
    rw [jacobiDn_legendreK_div_two hk, sq_sqrt hk'.le]
  have hpyth := jacobiSn_sq_add_jacobiCn_sq k (legendreK k / 2)
  rw [hcn_eq, mul_pow, hdn_sq] at hpyth
  have h1k : 1 + √(1 - k ^ 2) ≠ 0 := by positivity
  exact (eq_div_iff h1k).mpr (by linear_combination hpyth)

/-- Squared value of `jacobiCn` at `K(k) / 2`:
`cn(K(k) / 2, k)² = √(1 - k²) / (1 + √(1 - k²))`. -/
theorem jacobiCn_legendreK_div_two_sq {k : ℝ} (hk : k ^ 2 < 1) :
    jacobiCn k (legendreK k / 2) ^ 2 = √(1 - k ^ 2) / (1 + √(1 - k ^ 2)) := by
  have hk' : 0 < √(1 - k ^ 2) := sqrt_pos.mpr (sub_pos.mpr hk)
  have h1k : 1 + √(1 - k ^ 2) ≠ 0 := by positivity
  have hpyth := jacobiSn_sq_add_jacobiCn_sq k (legendreK k / 2)
  rw [jacobiSn_legendreK_div_two_sq hk] at hpyth
  field_simp [h1k] at hpyth ⊢
  linarith

/-- Exact positive value of `jacobiSn` at `K(k) / 2`:
`sn(K(k) / 2, k) = 1 / √(1 + √(1 - k²))`. -/
theorem jacobiSn_legendreK_div_two {k : ℝ} (hk : k ^ 2 < 1) :
    jacobiSn k (legendreK k / 2) = 1 / √(1 + √(1 - k ^ 2)) := by
  have hK : 0 < legendreK k := legendreK_pos hk
  have ham0 : 0 < jacobiAm k (legendreK k / 2) := by
    simpa [jacobiAm_zero] using strictMono_jacobiAm k (half_pos hK)
  have hamK : jacobiAm k (legendreK k / 2) < π / 2 := by
    simpa [jacobiAm_legendreK hk] using strictMono_jacobiAm k (half_lt_self hK)
  have hsn_pos : 0 < jacobiSn k (legendreK k / 2) := by
    rw [jacobiSn_def]
    exact sin_pos_of_pos_of_lt_pi ham0 (by linarith [pi_pos])
  rw [← sqrt_sq hsn_pos.le, jacobiSn_legendreK_div_two_sq hk, sqrt_div zero_le_one, sqrt_one]

/-- Exact positive value of `jacobiCn` at `K(k) / 2`:
`cn(K(k) / 2, k) = √(√(1 - k²) / (1 + √(1 - k²)))`. -/
theorem jacobiCn_legendreK_div_two {k : ℝ} (hk : k ^ 2 < 1) :
    jacobiCn k (legendreK k / 2) = √(√(1 - k ^ 2) / (1 + √(1 - k ^ 2))) := by
  have hK : 0 < legendreK k := legendreK_pos hk
  have ham0 : 0 < jacobiAm k (legendreK k / 2) := by
    simpa [jacobiAm_zero] using strictMono_jacobiAm k (half_pos hK)
  have hamK : jacobiAm k (legendreK k / 2) < π / 2 := by
    simpa [jacobiAm_legendreK hk] using strictMono_jacobiAm k (half_lt_self hK)
  have hcn_pos : 0 < jacobiCn k (legendreK k / 2) := by
    rw [jacobiCn_def]
    exact cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hamK⟩
  rw [← sqrt_sq hcn_pos.le, jacobiCn_legendreK_div_two_sq hk]

end Real
