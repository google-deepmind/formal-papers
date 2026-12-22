module

public import PaperLib.Algebra.ContinuedFractions.QuadraticPeriodic
public import PaperLib.Algebra.GeneralisedGaussKuzmin.GaussMap
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# The Farey Interval Map, Inverse Branches, and Quadratic Irrationality of Periodic Orbits

Develops the classical Farey interval map $F : [0, 1] \to [0, 1]$, defined by
$F(x) = x / (1 - x)$ for $x < 1 / 2$ and $F(x) = (1 - x) / x$ for $x \ge 1 / 2$, together with
its two inverse M\"obius branches $L(x) = x / (x + 1)$ (`Dynamics.fareyLeft`) and
$R(x) = 1 / (x + 1)$ (`Dynamics.fareyRight`):

1. **Ordered-field API**: piecewise evaluation, $[0, 1]$-invariance, right-inverse identities
   $F(L(x)) = x$ and $F(R(x)) = x$ on $[0, 1]$, strict monotonicity of $L$ and strict
   antitonicity of $R$ on $[0, \infty)$, and agreement with `GenContFract.gaussMap` on
   $(1 / 2, 1]$.
2. **Fixed points, $2$-cycles, and contraction of $R$ over $\mathbb{R}$**:
   $\varphi^{-1} = (\sqrt{5} - 1) / 2$ is a fixed point of $F$ and $R$, $\{1/\sqrt{2}, \sqrt{2}-1\}$
   is a minimal period-$2$ orbit of $F$, $|R'(x)| = (1 + x)^{-2} < 1$ on $(0, 1]$, and
   $R^{[s]}(x) \to \varphi^{-1}$ for every $x \ge 0$.
3. **Quadratic irrationality of periodic orbits**: by rational denominator descent under $F$ on
   $(0, 1]$ and M\"obius word encoding in $\{L, R\}$, every periodic point $x \in (0, 1]$ of $F$
   is a real quadratic irrational (`Real.IsQuadraticIrrational x`), whereas $0$ is a rational fixed
   point and $1$ is strictly preperiodic ($F^{[k]}(1) = 0$ for all $k \ge 1$).

## Main declarations

- `Dynamics.fareyLeft`, `Dynamics.fareyRight`, `Dynamics.fareyMap`: the Farey inverse branches
  and Farey interval map over any strict ordered field.
- `Dynamics.fareyMap_fareyLeft`, `Dynamics.fareyMap_fareyRight`, `Dynamics.mapsTo_fareyMap_Icc`,
  `Dynamics.fareyMap_eq_gaussMap_of_half_lt`: interval invariance, branch inversion, and Gauss map
  identification on $(1/2, 1]$.
- `Dynamics.fareyMap_goldenRatio_inv`, `Dynamics.fareyRight_goldenRatio_inv`,
  `Dynamics.minimalPeriod_fareyMap_inv_sqrt_two`, `Dynamics.hasDerivAt_fareyRight`,
  `Dynamics.abs_deriv_fareyRight_lt_one`, `Dynamics.tendsto_iterate_fareyRight`: golden-ratio
  fixed point, period-$2$ cycle, derivative contraction, and global attraction of $R$ on
  $[0, \infty)$.
- `Dynamics.not_isPeriodicPt_fareyMap_of_rat`, `Dynamics.irrational_of_isPeriodicPt_fareyMap`,
  `Dynamics.isQuadraticIrrational_of_isPeriodicPt_fareyMap`: denominator-descent irrationality and
  quadratic irrationality of every periodic point of `fareyMap` in $(0, 1]$.
- `Dynamics.not_irrational_zero_isFixedPt_fareyMap`, `Dynamics.not_isPeriodicPt_one_fareyMap`,
  `Dynamics.fareyMap_half_ne_gaussMap_half`: boundary and sharpness lemmas.

## References

* Conor Snedeker, *Limit Cycles of AdaBoost*, arXiv:2209.06928 (2022) (source licensed under CC0
  1.0).
-/

public section

namespace Dynamics

open Filter Function Set Topology

/-! ### Ordered-Field Definitions and Branch Identities -/

section FieldOps

variable {K : Type*} [Field K]

/-- The left inverse branch `L(x) = x / (x + 1)` of the Farey interval map. -/
def fareyLeft (x : K) : K :=
  x / (x + 1)

/-- Definitional unfolding of `Dynamics.fareyLeft`. -/
theorem fareyLeft_def (x : K) : fareyLeft x = x / (x + 1) := by
  rfl

/-- Evaluating `fareyLeft` at `0` yields `0`. -/
@[simp, grind =]
theorem fareyLeft_zero : fareyLeft (0 : K) = 0 := by
  simp [fareyLeft_def]

/-- The right inverse branch `R(x) = 1 / (x + 1)` of the Farey interval map. -/
def fareyRight (x : K) : K :=
  1 / (x + 1)

/-- Definitional unfolding of `Dynamics.fareyRight`. -/
theorem fareyRight_def (x : K) : fareyRight x = 1 / (x + 1) := by
  rfl

/-- Evaluating `fareyRight` at `0` yields `1`. -/
@[simp, grind =]
theorem fareyRight_zero : fareyRight (0 : K) = 1 := by
  simp [fareyRight_def]

/-- Connection between `fareyRight` and `GenContFract.gaussBranch 1`. -/
theorem fareyRight_eq_gaussBranch_one (x : K) :
    fareyRight x = GenContFract.gaussBranch 1 x := by
  rw [fareyRight_def, GenContFract.gaussBranch_eq_inv, one_div, add_comm]

end FieldOps

section LinearOrderedFieldOps

variable {K : Type*} [Field K] [LinearOrder K]

/-- The Farey interval map `F(x) = x / (1 - x)` for `x < 1 / 2` and `(1 - x) / x` for
`1 / 2 ≤ x`. -/
def fareyMap (x : K) : K :=
  if x < 1 / 2 then x / (1 - x) else (1 - x) / x

/-- Definitional unfolding of `Dynamics.fareyMap`. -/
theorem fareyMap_def (x : K) :
    fareyMap x = if x < 1 / 2 then x / (1 - x) else (1 - x) / x := by
  rfl

/-- Evaluation of `fareyMap` on the left branch `x < 1 / 2`. -/
theorem fareyMap_of_lt_half {x : K} (hx : x < 1 / 2) : fareyMap x = x / (1 - x) := by
  rw [fareyMap_def]
  split_ifs
  rfl

/-- Evaluation of `fareyMap` on the right branch `1 / 2 ≤ x`. -/
theorem fareyMap_of_half_le {x : K} (hx : 1 / 2 ≤ x) : fareyMap x = (1 - x) / x := by
  rw [fareyMap_def]
  split_ifs
  · exact absurd ‹_› (not_lt.mpr hx)
  · rfl

end LinearOrderedFieldOps

section StrictOrderedField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Evaluating `fareyLeft` at `1` yields `1 / 2`. -/
@[simp, grind =]
theorem fareyLeft_one : fareyLeft (1 : K) = 1 / 2 := by
  rw [fareyLeft_def]
  norm_num

/-- Evaluating `fareyRight` at `1` yields `1 / 2`. -/
@[simp, grind =]
theorem fareyRight_one : fareyRight (1 : K) = 1 / 2 := by
  rw [fareyRight_def]
  norm_num

/-- Evaluating `fareyMap` at `0` yields `0`. -/
@[simp, grind =]
theorem fareyMap_zero : fareyMap (0 : K) = 0 := by
  rw [fareyMap_of_lt_half (by norm_num)]
  simp

/-- Evaluating `fareyMap` at `1` yields `0`. -/
@[simp, grind =]
theorem fareyMap_one : fareyMap (1 : K) = 0 := by
  rw [fareyMap_of_half_le (by norm_num)]
  simp

/-- Evaluating `fareyMap` at `1 / 2` yields `1`. -/
theorem fareyMap_half : fareyMap ((1 : K) / 2) = 1 := by
  rw [fareyMap_of_half_le le_rfl]
  have h2 : (2 : K) ≠ 0 := by positivity
  field_simp [h2]
  norm_num

/-- `fareyLeft` maps `[0, 1]` into `[0, 1 / 2]`. -/
theorem fareyLeft_mem_Icc_half {x : K} (hx : x ∈ Icc (0 : K) 1) :
    fareyLeft x ∈ Icc (0 : K) (1 / 2) := by
  rw [fareyLeft_def]
  have hx1 : 0 < x + 1 := by linarith [hx.1]
  refine ⟨div_nonneg hx.1 hx1.le, ?_⟩
  rw [div_le_div_iff₀ hx1 (by positivity : (0 : K) < 2)]
  linarith [hx.2]

/-- `fareyLeft` maps `[0, 1)` into `[0, 1 / 2)`. -/
theorem fareyLeft_mem_Ico_half {x : K} (hx : x ∈ Ico (0 : K) 1) :
    fareyLeft x ∈ Ico (0 : K) (1 / 2) := by
  rw [fareyLeft_def]
  have hx1 : 0 < x + 1 := by linarith [hx.1]
  refine ⟨div_nonneg hx.1 hx1.le, ?_⟩
  rw [div_lt_div_iff₀ hx1 (by positivity : (0 : K) < 2)]
  linarith [hx.2]

/-- `fareyRight` maps `[0, 1]` into `[1 / 2, 1]`. -/
theorem fareyRight_mem_Icc_half {x : K} (hx : x ∈ Icc (0 : K) 1) :
    fareyRight x ∈ Icc ((1 : K) / 2) 1 := by
  rw [fareyRight_def]
  have hx1 : 0 < x + 1 := by linarith [hx.1]
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity : (0 : K) < 2) hx1]
    linarith [hx.2]
  · rw [div_le_one hx1]
    linarith [hx.1]

/-- `fareyMap` maps `[0, 1]` into `[0, 1]`. -/
theorem mapsTo_fareyMap_Icc : MapsTo (fareyMap : K → K) (Icc 0 1) (Icc 0 1) := by
  intro x hx
  rcases lt_or_ge x (1 / 2) with hlt | hle
  · rw [fareyMap_of_lt_half hlt]
    have h1x : 0 < 1 - x := by linarith
    exact ⟨div_nonneg hx.1 h1x.le, (div_le_one h1x).mpr (by linarith)⟩
  · rw [fareyMap_of_half_le hle]
    have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hle
    exact ⟨div_nonneg (sub_nonneg.mpr hx.2) hxpos.le, (div_le_one hxpos).mpr (by linarith)⟩

/-- `fareyLeft` is a right inverse to `fareyMap` on `[0, 1]`. -/
theorem fareyMap_fareyLeft {x : K} (hx : x ∈ Icc (0 : K) 1) :
    fareyMap (fareyLeft x) = x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · rw [fareyLeft_one, fareyMap_half]
  · have hmem := fareyLeft_mem_Ico_half ⟨hx.1, hlt⟩
    rw [fareyMap_of_lt_half hmem.2, fareyLeft_def]
    have hx1 : x + 1 ≠ 0 := by linarith [hx.1]
    field_simp [hx1]
    ring

/-- `fareyRight` is a right inverse to `fareyMap` on `[0, 1]`. -/
theorem fareyMap_fareyRight {x : K} (hx : x ∈ Icc (0 : K) 1) :
    fareyMap (fareyRight x) = x := by
  have hmem := fareyRight_mem_Icc_half hx
  rw [fareyMap_of_half_le hmem.1, fareyRight_def]
  have hx1 : x + 1 ≠ 0 := by linarith [hx.1]
  field_simp [hx1]
  ring

/-- `fareyLeft` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_fareyLeft : StrictMonoOn (fareyLeft : K → K) (Ici 0) := by
  intro x hx y hy hxy
  rw [fareyLeft_def, fareyLeft_def]
  have hx1 : 0 < x + 1 := by linarith [mem_Ici.mp hx]
  have hy1 : 0 < y + 1 := by linarith [mem_Ici.mp hy]
  rw [div_lt_div_iff₀ hx1 hy1]
  linarith

/-- `fareyRight` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_fareyRight : StrictAntiOn (fareyRight : K → K) (Ici 0) := by
  intro x hx y hy hxy
  rw [fareyRight_def, fareyRight_def]
  have hx1 : 0 < x + 1 := by linarith [mem_Ici.mp hx]
  have hy1 : 0 < y + 1 := by linarith [mem_Ici.mp hy]
  rw [div_lt_div_iff₀ hy1 hx1]
  linarith

/-- If `x ∈ [0, 1]` and `y ∈ [0, 1]`, then `fareyMap y = x` if and only if
`y = fareyLeft x ∨ y = fareyRight x`. -/
theorem fareyMap_eq_iff_eq_fareyLeft_or_fareyRight {x y : K}
    (hx : x ∈ Icc (0 : K) 1) (hy : y ∈ Icc (0 : K) 1) :
    fareyMap y = x ↔ y = fareyLeft x ∨ y = fareyRight x := by
  constructor
  · intro h
    rcases lt_or_ge y (1 / 2) with hlt | hle
    · left
      rw [fareyMap_of_lt_half hlt] at h
      have h1y : 1 - y ≠ 0 := by linarith
      have hx1 : x + 1 ≠ 0 := by linarith [hx.1]
      rw [fareyLeft_def]
      field_simp [h1y, hx1] at h ⊢
      linarith
    · right
      rw [fareyMap_of_half_le hle] at h
      have hy0 : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) hle)
      have hx1 : x + 1 ≠ 0 := by linarith [hx.1]
      rw [fareyRight_def]
      field_simp [hy0, hx1] at h ⊢
      linarith
  · rintro (rfl | rfl)
    · exact fareyMap_fareyLeft hx
    · exact fareyMap_fareyRight hx

end StrictOrderedField

section FloorField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

/-- On `(1 / 2, 1]`, `fareyMap` agrees identically with `GenContFract.gaussMap`. -/
theorem fareyMap_eq_gaussMap_of_half_lt {x : K} (hx : x ∈ Ioc ((1 : K) / 2) 1) :
    fareyMap x = GenContFract.gaussMap x := by
  rw [fareyMap_of_half_le hx.1.le, GenContFract.gaussMap_eq_fract_inv, Int.fract]
  have hxpos : 0 < x := lt_trans (by positivity) hx.1
  have h1 : (1 : ℤ) ≤ ⌊x⁻¹⌋ := by
    rw [Int.le_floor, Int.cast_one, one_le_inv₀ hxpos]
    exact hx.2
  have h2 : ⌊x⁻¹⌋ < (2 : ℤ) := by
    rw [Int.floor_lt, Int.cast_ofNat]
    exact inv_lt_of_inv_lt₀ (by positivity) (by simpa [one_div] using hx.1)
  have hfl : ⌊x⁻¹⌋ = 1 := by omega
  rw [hfl, Int.cast_one]
  field_simp [hxpos.ne']

/-- At `x = 1 / 2`, `fareyMap (1 / 2) = 1 ≠ 0 = GenContFract.gaussMap (1 / 2)`. -/
theorem fareyMap_half_ne_gaussMap_half :
    fareyMap ((1 : K) / 2) ≠ GenContFract.gaussMap ((1 : K) / 2) := by
  rw [fareyMap_half, GenContFract.gaussMap_eq_fract_inv]
  have hinv : ((1 : K) / 2)⁻¹ = (2 : K) := by norm_num
  rw [hinv]
  have h2 : Int.fract (2 : K) = 0 := by
    simp
  rw [h2]
  exact one_ne_zero

end FloorField

/-! ### Real Dynamics: Golden Ratio, Contraction, and Two-Cycle -/

section RealDynamics

private lemma goldenRatio_inv_eq_sub_div :
    Real.goldenRatio⁻¹ = (√5 - 1) / 2 := by
  rw [Real.inv_goldenRatio, Real.goldenConj]
  ring

private lemma goldenRatio_inv_pos : 0 < Real.goldenRatio⁻¹ :=
  inv_pos.mpr Real.goldenRatio_pos

private lemma goldenRatio_inv_lt_one : Real.goldenRatio⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio

/-- The golden-ratio reciprocal `Real.goldenRatio⁻¹ = (√5 - 1) / 2` is a fixed point of
`fareyRight`. -/
theorem fareyRight_goldenRatio_inv :
    fareyRight Real.goldenRatio⁻¹ = Real.goldenRatio⁻¹ := by
  rw [fareyRight_def]
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hne : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  have hpos : Real.goldenRatio⁻¹ + 1 ≠ 0 := by positivity [goldenRatio_inv_pos]
  rw [div_eq_iff hpos]
  have hmul : Real.goldenRatio⁻¹ * Real.goldenRatio = 1 := inv_mul_cancel₀ hne
  have hmul2 : Real.goldenRatio⁻¹ * (Real.goldenRatio⁻¹ + 1) =
      Real.goldenRatio⁻¹ ^ 2 + Real.goldenRatio⁻¹ := by ring
  have hquad : Real.goldenRatio⁻¹ ^ 2 + Real.goldenRatio⁻¹ = 1 := by
    have h1 : (Real.goldenRatio⁻¹ ^ 2 + Real.goldenRatio⁻¹) * Real.goldenRatio ^ 2 =
        1 + Real.goldenRatio := by
      calc
        (Real.goldenRatio⁻¹ ^ 2 + Real.goldenRatio⁻¹) * Real.goldenRatio ^ 2
            = (Real.goldenRatio⁻¹ * Real.goldenRatio) ^ 2 +
              (Real.goldenRatio⁻¹ * Real.goldenRatio) * Real.goldenRatio := by ring
        _ = 1 + Real.goldenRatio := by rw [hmul]; ring
    have h2 : Real.goldenRatio ^ 2 ≠ 0 := pow_ne_zero 2 hne
    apply mul_right_cancel₀ h2
    rw [h1, one_mul, hsq]
    ring
  linarith [hmul2, hquad]

/-- Explicit `1 / (φ⁻¹ + 1) = φ⁻¹` identity for `(√5 - 1) / 2`. -/
theorem fareyRight_sub_one_div_two :
    fareyRight ((√5 - 1) / 2) = (√5 - 1) / 2 := by
  rw [← goldenRatio_inv_eq_sub_div]
  exact fareyRight_goldenRatio_inv

/-- The golden-ratio reciprocal `Real.goldenRatio⁻¹ = (√5 - 1) / 2` is a fixed point of
`fareyMap`. -/
theorem fareyMap_goldenRatio_inv :
    fareyMap Real.goldenRatio⁻¹ = Real.goldenRatio⁻¹ := by
  have hmem : Real.goldenRatio⁻¹ ∈ Icc (0 : ℝ) 1 :=
    ⟨goldenRatio_inv_pos.le, goldenRatio_inv_lt_one.le⟩
  calc
    fareyMap Real.goldenRatio⁻¹ = fareyMap (fareyRight Real.goldenRatio⁻¹) := by
      rw [fareyRight_goldenRatio_inv]
    _ = Real.goldenRatio⁻¹ := fareyMap_fareyRight hmem

/-- Evaluating `fareyMap` at `1 / √2` yields `√2 - 1`. -/
theorem fareyMap_inv_sqrt_two : fareyMap (1 / √2) = √2 - 1 := by
  have hsqrt2_pos : 0 < √2 := by positivity
  have hsqrt2_lt2 : √2 < 2 := by
    have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc
      √2 < √4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 2 := h4
  have hge : (1 : ℝ) / 2 ≤ 1 / √2 :=
    one_div_le_one_div_of_le hsqrt2_pos hsqrt2_lt2.le
  rw [fareyMap_of_half_le hge]
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp [hsqrt2_pos.ne']

/-- Evaluating `fareyMap` at `√2 - 1` yields `1 / √2`. -/
theorem fareyMap_sqrt_two_sub_one : fareyMap (√2 - 1) = 1 / √2 := by
  have hsqrt2_pos : 0 < √2 := by positivity
  have hsqrt2_lt : √2 < 3 / 2 := by
    have h1 : (2 : ℝ) < (3 / 2 : ℝ) ^ 2 := by norm_num
    have h2 : √2 < √((3 / 2 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) h1
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)] at h2
  have hlt : √2 - 1 < 1 / 2 := by linarith
  rw [fareyMap_of_lt_half hlt]
  have h1m : 1 - (√2 - 1) ≠ 0 := by linarith
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp [hsqrt2_pos.ne', h1m]
  nlinarith [hsq]

/-- `{1 / √2, √2 - 1}` forms a minimal period-`2` cycle of `fareyMap`. -/
theorem minimalPeriod_fareyMap_inv_sqrt_two :
    Function.IsPeriodicPt fareyMap 2 (1 / √2) ∧
      Function.minimalPeriod fareyMap (1 / √2) = 2 := by
  have h1 : fareyMap (1 / √2) = √2 - 1 := fareyMap_inv_sqrt_two
  have h2 : fareyMap (√2 - 1) = 1 / √2 := fareyMap_sqrt_two_sub_one
  have hper : Function.IsPeriodicPt fareyMap 2 (1 / √2) := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply',
      Function.iterate_one, h1, h2]
  have hne : fareyMap (1 / √2) ≠ 1 / √2 := by
    rw [h1]
    intro heq
    have hsqrt2_pos : 0 < √2 := by positivity
    have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have : (√2 - 1) * √2 = 1 := by
      rw [heq]; field_simp [hsqrt2_pos.ne']
    nlinarith [hsq]
  refine ⟨hper, ?_⟩
  have hpos : 0 < Function.minimalPeriod fareyMap (1 / √2) :=
    hper.minimalPeriod_pos (by decide)
  have hle : Function.minimalPeriod fareyMap (1 / √2) ≤ 2 :=
    hper.minimalPeriod_le (by decide)
  have hne1 : Function.minimalPeriod fareyMap (1 / √2) ≠ 1 := by
    intro hper1
    rw [Function.minimalPeriod_eq_one_iff_isFixedPt] at hper1
    exact hne hper1
  omega

/-- Derivative of `fareyRight` at any `x ≠ -1`: `deriv fareyRight x = -((x + 1) ^ 2)⁻¹`. -/
theorem hasDerivAt_fareyRight {x : ℝ} (hx : x + 1 ≠ 0) :
    HasDerivAt fareyRight (-((x + 1) ^ 2)⁻¹) x := by
  have heq : fareyRight = fun y : ℝ ↦ (y + 1)⁻¹ := by
    funext y
    rw [fareyRight_def, one_div]
  rw [heq]
  have hid : HasDerivAt (fun y : ℝ ↦ y + 1) 1 x := (hasDerivAt_id x).add_const 1
  exact (hid.inv hx).congr_deriv (by ring)

/-- For every `x > 0`, `|deriv fareyRight x| = (1 + x) ^ (-2 : ℝ) < 1`. -/
theorem abs_deriv_fareyRight_lt_one {x : ℝ} (hx : 0 < x) :
    |deriv fareyRight x| < 1 := by
  have hx1 : x + 1 ≠ 0 := by linarith
  rw [(hasDerivAt_fareyRight hx1).deriv, abs_neg, abs_inv, abs_of_pos (by positivity)]
  rw [inv_lt_one_iff₀]
  right
  nlinarith

/-- One-step contraction bound for `fareyRight` toward `Real.goldenRatio⁻¹` on `[0, ∞)`. -/
theorem abs_fareyRight_sub_goldenRatio_inv_le {x : ℝ} (hx : 0 ≤ x) :
    |fareyRight x - Real.goldenRatio⁻¹| ≤
      Real.goldenRatio⁻¹ * |x - Real.goldenRatio⁻¹| := by
  have hfix : fareyRight Real.goldenRatio⁻¹ = Real.goldenRatio⁻¹ :=
    fareyRight_goldenRatio_inv
  have hx1 : 0 < x + 1 := by linarith
  have hphi1 : 0 < Real.goldenRatio⁻¹ + 1 := by positivity [goldenRatio_inv_pos]
  have hprod : 1 / (Real.goldenRatio⁻¹ + 1) = Real.goldenRatio⁻¹ := by
    simpa [fareyRight_def] using hfix
  have hdiff : fareyRight x - Real.goldenRatio⁻¹ =
      -(Real.goldenRatio⁻¹ / (x + 1)) * (x - Real.goldenRatio⁻¹) := by
    conv_lhs => rw [← hfix]
    rw [fareyRight_def, fareyRight_def]
    calc
      1 / (x + 1) - 1 / (Real.goldenRatio⁻¹ + 1)
          = -((1 / (Real.goldenRatio⁻¹ + 1)) / (x + 1)) * (x - Real.goldenRatio⁻¹) := by
        field_simp [hx1.ne', hphi1.ne']
        ring
      _ = -(Real.goldenRatio⁻¹ / (x + 1)) * (x - Real.goldenRatio⁻¹) := by rw [hprod]
  rw [hdiff, abs_mul, abs_neg, abs_of_pos (div_pos goldenRatio_inv_pos hx1)]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  exact div_le_self goldenRatio_inv_pos.le (by linarith)

/-- For every `x ≥ 0` (in particular for `x ∈ [0, 1]`), iterates `fareyRight^[s] x` converge to
`Real.goldenRatio⁻¹ = (√5 - 1) / 2`. -/
theorem tendsto_iterate_fareyRight {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun s ↦ fareyRight^[s] x) atTop (𝓝 Real.goldenRatio⁻¹) := by
  have hnonneg : ∀ s : ℕ, 0 ≤ fareyRight^[s] x := by
    intro s
    induction s with
    | zero => exact hx
    | succ s ih =>
      rw [Function.iterate_succ_apply', fareyRight_def]
      positivity
  have hbound : ∀ s : ℕ,
      |fareyRight^[s] x - Real.goldenRatio⁻¹| ≤
        Real.goldenRatio⁻¹ ^ s * |x - Real.goldenRatio⁻¹| := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Function.iterate_succ_apply']
      calc
        |fareyRight (fareyRight^[s] x) - Real.goldenRatio⁻¹|
            ≤ Real.goldenRatio⁻¹ * |fareyRight^[s] x - Real.goldenRatio⁻¹| :=
          abs_fareyRight_sub_goldenRatio_inv_le (hnonneg s)
        _ ≤ Real.goldenRatio⁻¹ * (Real.goldenRatio⁻¹ ^ s * |x - Real.goldenRatio⁻¹|) :=
          mul_le_mul_of_nonneg_left ih goldenRatio_inv_pos.le
        _ = Real.goldenRatio⁻¹ ^ (s + 1) * |x - Real.goldenRatio⁻¹| := by ring
  have h0 : Tendsto (fun s ↦ Real.goldenRatio⁻¹ ^ s * |x - Real.goldenRatio⁻¹|)
      atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one goldenRatio_inv_pos.le
        goldenRatio_inv_lt_one).mul_const |x - Real.goldenRatio⁻¹|
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun s ↦ norm_nonneg _) (fun s ↦ ?_) h0
  simpa [Real.norm_eq_abs] using hbound s

/-! ### Quadratic Irrationality of Periodic Points -/

private def ratFarey (q : ℚ) : ℚ :=
  if q < 1 / 2 then q / (1 - q) else (1 - q) / q

private lemma ratFarey_of_lt_half {q : ℚ} (hq : q < 1 / 2) :
    ratFarey q = q / (1 - q) := by
  rw [ratFarey]
  split_ifs
  rfl

private lemma ratFarey_of_half_le {q : ℚ} (hq : 1 / 2 ≤ q) :
    ratFarey q = (1 - q) / q := by
  rw [ratFarey]
  split_ifs
  · exact absurd ‹_› (not_lt.mpr hq)
  · rfl

private lemma fareyMap_ratCast (q : ℚ) : fareyMap (q : ℝ) = (ratFarey q : ℝ) := by
  by_cases h : q < 1 / 2
  · have hR : (q : ℝ) < (1 / 2 : ℝ) := by
      simpa using (Rat.cast_lt (K := ℝ)).mpr h
    rw [fareyMap_of_lt_half hR, ratFarey_of_lt_half h]
    push_cast
    rfl
  · have hq : 1 / 2 ≤ q := not_lt.mp h
    have hR : (1 / 2 : ℝ) ≤ (q : ℝ) := by
      simpa using (Rat.cast_le (K := ℝ)).mpr hq
    rw [fareyMap_of_half_le hR, ratFarey_of_half_le hq]
    push_cast
    rfl

private lemma iterate_fareyMap_ratCast (q : ℚ) (n : ℕ) :
    fareyMap^[n] (q : ℝ) = (ratFarey^[n] q : ℝ) := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, fareyMap_ratCast, ih]

private def ratFareyWeight (q : ℚ) : ℕ :=
  if 0 < q then q.den else 0

private lemma ratFareyWeight_of_pos {q : ℚ} (hq : 0 < q) : ratFareyWeight q = q.den := by
  rw [ratFareyWeight]
  split_ifs
  rfl

private lemma ratFarey_mem_Icc_and_weight {q : ℚ} (hq : q ∈ Icc (0 : ℚ) 1) :
    ratFarey q ∈ Icc (0 : ℚ) 1 ∧
      (0 < q → ratFareyWeight (ratFarey q) < ratFareyWeight q) := by
  rcases eq_or_lt_of_le hq.1 with rfl | hq_pos
  · simp [ratFarey]
  rcases eq_or_lt_of_le hq.2 with rfl | hq_lt1
  · simp [ratFarey, ratFareyWeight]
  have hden_pos : 0 < q.den := q.pos
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hnum_lt_den : q.num < (q.den : ℤ) := by
    have hlt1 : (q.num : ℚ) / (q.den : ℚ) < 1 := hq_eq ▸ hq_lt1
    have hden_q : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast hden_pos
    exact_mod_cast (div_lt_one hden_q).mp hlt1
  rcases lt_or_ge q (1 / 2) with hlt | hle
  · have hmem : ratFarey q ∈ Ioc (0 : ℚ) 1 := by
      rw [ratFarey_of_lt_half hlt]
      refine ⟨div_pos hq_pos (sub_pos.mpr hq_lt1), ?_⟩
      exact (div_le_one (sub_pos.mpr hq_lt1)).mpr (by linarith)
    refine ⟨⟨hmem.1.le, hmem.2⟩, fun _ ↦ ?_⟩
    rw [ratFareyWeight_of_pos hmem.1, ratFareyWeight_of_pos hq_pos]
    have hsub_pos : 0 < (q.den : ℤ) - q.num := by omega
    have heq : ratFarey q = Rat.divInt q.num ((q.den : ℤ) - q.num) := by
      rw [ratFarey_of_lt_half hlt]
      conv_lhs => rw [hq_eq]
      have hden_q : (q.den : ℚ) ≠ 0 := by exact_mod_cast hden_pos.ne'
      have hsub_q : ((q.den : ℤ) - q.num : ℚ) ≠ 0 := by exact_mod_cast hsub_pos.ne'
      rw [Rat.divInt_eq_div]
      push_cast
      field_simp [hden_q, hsub_q]
    have hdvd_z : ((ratFarey q).den : ℤ) ∣ (q.den : ℤ) - q.num := by
      rw [heq]
      exact Rat.den_dvd q.num ((q.den : ℤ) - q.num)
    have hle_den : (ratFarey q).den ≤ ((q.den : ℤ) - q.num).natAbs :=
      Nat.le_of_dvd (by omega) (Int.natCast_dvd.mp hdvd_z)
    omega
  · have hmem : ratFarey q ∈ Ioc (0 : ℚ) 1 := by
      rw [ratFarey_of_half_le hle]
      refine ⟨div_pos (sub_pos.mpr hq_lt1) hq_pos, ?_⟩
      exact (div_le_one hq_pos).mpr (by linarith)
    refine ⟨⟨hmem.1.le, hmem.2⟩, fun _ ↦ ?_⟩
    rw [ratFareyWeight_of_pos hmem.1, ratFareyWeight_of_pos hq_pos]
    have heq : ratFarey q = Rat.divInt ((q.den : ℤ) - q.num) q.num := by
      rw [ratFarey_of_half_le hle]
      conv_lhs => rw [hq_eq]
      have hden_q : (q.den : ℚ) ≠ 0 := by exact_mod_cast hden_pos.ne'
      have hnum_q : (q.num : ℚ) ≠ 0 := by exact_mod_cast hnum_pos.ne'
      rw [Rat.divInt_eq_div]
      push_cast
      field_simp [hden_q, hnum_q]
    have hdvd_z : ((ratFarey q).den : ℤ) ∣ q.num := by
      rw [heq]
      exact Rat.den_dvd ((q.den : ℤ) - q.num) q.num
    have hle_den : (ratFarey q).den ≤ q.num.natAbs :=
      Nat.le_of_dvd (by omega) (Int.natCast_dvd.mp hdvd_z)
    omega

private lemma ratFarey_iterate_mem_and_weight_le {q : ℚ} (hq : q ∈ Icc (0 : ℚ) 1) (n : ℕ) :
    ratFarey^[n] q ∈ Icc (0 : ℚ) 1 ∧ ratFareyWeight (ratFarey^[n] q) ≤ ratFareyWeight q := by
  induction n with
  | zero => exact ⟨hq, le_rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hstep := ratFarey_mem_Icc_and_weight ih.1
    refine ⟨hstep.1, ?_⟩
    by_cases hpos : 0 < ratFarey^[n] q
    · exact (hstep.2 hpos).le.trans ih.2
    · have h0 : ratFarey^[n] q = 0 := le_antisymm (not_lt.mp hpos) ih.1.1
      rw [h0]
      simp [ratFarey, ratFareyWeight]

/-- No rational number in `(0, 1]` is a periodic point of `fareyMap` of positive period. -/
theorem not_isPeriodicPt_fareyMap_of_rat {q : ℚ} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) ≤ 1)
    {k : ℕ} (hk : 0 < k) : ¬ Function.IsPeriodicPt fareyMap k (q : ℝ) := by
  intro hper
  have hq0' : (0 : ℚ) < q := by exact_mod_cast hq0
  have hq1' : q ≤ 1 := by exact_mod_cast hq1
  have hq_mem : q ∈ Icc (0 : ℚ) 1 := ⟨hq0'.le, hq1'⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have heq : ratFarey^[m + 1] q = q := by
    have := hper.eq
    rw [iterate_fareyMap_ratCast] at this
    exact_mod_cast this
  have hstep1 := ratFarey_mem_Icc_and_weight hq_mem
  have hstep2 := ratFarey_iterate_mem_and_weight_le hstep1.1 m
  have hw_lt : ratFareyWeight (ratFarey^[m + 1] q) < ratFareyWeight q := by
    rw [Function.iterate_succ_apply]
    exact lt_of_le_of_lt hstep2.2 (hstep1.2 hq0')
  rw [heq] at hw_lt
  exact lt_irrefl _ hw_lt

/-- Every periodic point of `fareyMap` in `(0, 1]` of positive period is irrational. -/
theorem irrational_of_isPeriodicPt_fareyMap {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    {k : ℕ} (hk : 0 < k) (hper : Function.IsPeriodicPt fareyMap k x) : Irrational x := by
  rintro ⟨q, rfl⟩
  exact not_isPeriodicPt_fareyMap_of_rat hx0 hx1 hk hper

private noncomputable def fareyWord : List Bool → ℝ → ℝ
  | [], y => y
  | false :: w, y => fareyLeft (fareyWord w y)
  | true :: w, y => fareyRight (fareyWord w y)

private def fareyWordCoeffs : List Bool → ℕ × ℕ × ℕ × ℕ
  | [] => (1, 0, 0, 1)
  | false :: w =>
      let (a, b, c, d) := fareyWordCoeffs w
      (a, b, a + c, b + d)
  | true :: w =>
      let (a, b, c, d) := fareyWordCoeffs w
      (c, d, a + c, b + d)

private lemma fareyWordCoeffs_pos (w : List Bool) :
    1 ≤ (fareyWordCoeffs w).1 + (fareyWordCoeffs w).2.2.1 ∧
      1 ≤ (fareyWordCoeffs w).2.2.2 ∧
      (w ≠ [] → 1 ≤ (fareyWordCoeffs w).2.2.1) := by
  induction w with
  | nil => simp [fareyWordCoeffs]
  | cons b w ih =>
    rcases h : fareyWordCoeffs w with ⟨a, b₀, c, d⟩
    rw [h] at ih
    dsimp only at ih
    cases b <;> simp only [fareyWordCoeffs, h] <;> refine ⟨?_, ?_, ?_⟩ <;> omega

private lemma fareyWord_eq_div (w : List Bool) {y : ℝ} (hy : 0 ≤ y) :
    let (a, b, c, d) := fareyWordCoeffs w
    fareyWord w y = ((a : ℝ) * y + b) / ((c : ℝ) * y + d) ∧
      0 ≤ fareyWord w y := by
  induction w with
  | nil =>
    simp [fareyWord, fareyWordCoeffs, hy]
  | cons hd w ih =>
    rcases h : fareyWordCoeffs w with ⟨a, b₀, c, d⟩
    rw [h] at ih
    dsimp only at ih
    obtain ⟨heq, hnn⟩ := ih
    have hpos := fareyWordCoeffs_pos w
    rw [h] at hpos
    dsimp only at hpos
    have hcd_pos : 0 < (c : ℝ) * y + d := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hpos.2.1
      have : 0 ≤ (c : ℝ) * y := by positivity
      linarith
    cases hd
    · simp only [fareyWord, fareyWordCoeffs, h]
      rw [fareyLeft_def, heq]
      refine ⟨?_, div_nonneg (div_nonneg (by positivity) hcd_pos.le) (by positivity)⟩
      push_cast
      rw [div_add_one hcd_pos.ne', div_div_div_cancel_right₀ hcd_pos.ne']
      ring_nf
    · simp only [fareyWord, fareyWordCoeffs, h]
      rw [fareyRight_def, heq]
      refine ⟨?_, div_nonneg zero_le_one (by positivity)⟩
      push_cast
      rw [div_add_one hcd_pos.ne', one_div_div]
      ring_nf

private lemma exists_fareyWord_eq_of_iterate {x : ℝ} {k : ℕ}
    (hx : ∀ m < k, fareyMap^[m] x ∈ Icc (0 : ℝ) 1) (hxk : fareyMap^[k] x ∈ Icc (0 : ℝ) 1) :
    ∃ w : List Bool, w.length = k ∧ fareyWord w (fareyMap^[k] x) = x := by
  induction k generalizing x with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ k ih =>
    have hx0 : x ∈ Icc (0 : ℝ) 1 := hx 0 (Nat.zero_lt_succ k)
    have hx_step : ∀ m < k, fareyMap^[m] (fareyMap x) ∈ Icc (0 : ℝ) 1 := by
      intro m hm
      rw [← Function.iterate_succ_apply]
      exact hx (m + 1) (Nat.succ_lt_succ hm)
    have hxk_step : fareyMap^[k] (fareyMap x) ∈ Icc (0 : ℝ) 1 := by
      rwa [← Function.iterate_succ_apply]
    obtain ⟨w, hw_len, hw_eq⟩ := ih hx_step hxk_step
    have hfx : fareyMap x ∈ Icc (0 : ℝ) 1 := mapsTo_fareyMap_Icc hx0
    have heq : fareyMap x = fareyMap x := rfl
    have hbranch := (fareyMap_eq_iff_eq_fareyLeft_or_fareyRight hfx hx0).mp heq
    rcases hbranch with hL | hR
    · refine ⟨false :: w, by simp [hw_len], ?_⟩
      change fareyLeft (fareyWord w (fareyMap^[k + 1] x)) = x
      rw [Function.iterate_succ_apply, hw_eq, ← hL]
    · refine ⟨true :: w, by simp [hw_len], ?_⟩
      change fareyRight (fareyWord w (fareyMap^[k + 1] x)) = x
      rw [Function.iterate_succ_apply, hw_eq, ← hR]

/-- Every periodic point of `fareyMap` in `(0, 1]` of positive period is a real quadratic
irrational. -/
theorem isQuadraticIrrational_of_isPeriodicPt_fareyMap {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    {k : ℕ} (hk : 0 < k) (hper : Function.IsPeriodicPt fareyMap k x) :
    Real.IsQuadraticIrrational x := by
  have hirr : Irrational x := irrational_of_isPeriodicPt_fareyMap hx0 hx1 hk hper
  have hx_orbit : ∀ m : ℕ, fareyMap^[m] x ∈ Icc (0 : ℝ) 1 := by
    intro m
    induction m with
    | zero => exact ⟨hx0.le, hx1⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact mapsTo_fareyMap_Icc ih
  obtain ⟨w, hw_len, hw_eq⟩ :=
    exists_fareyWord_eq_of_iterate (fun m _ ↦ hx_orbit m) (hx_orbit k)
  rw [hper.eq] at hw_eq
  rcases hmat : fareyWordCoeffs w with ⟨a, b, c, d⟩
  have hpos := fareyWordCoeffs_pos w
  rw [hmat] at hpos
  dsimp only at hpos
  have hw_ne : w ≠ [] := by
    intro hnil
    rw [hnil] at hw_len
    simp at hw_len
    omega
  have hc_ge : 1 ≤ c := hpos.2.2 hw_ne
  have hd_ge : 1 ≤ d := hpos.2.1
  have hdiv := fareyWord_eq_div w hx0.le
  rw [hmat] at hdiv
  dsimp only at hdiv
  have hden_pos : 0 < (c : ℝ) * x + d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd_ge
    have : 0 ≤ (c : ℝ) * x := by positivity
    linarith
  have hx_frac : x = ((a : ℝ) * x + b) / ((c : ℝ) * x + d) := by
    conv_lhs => rw [← hw_eq, hdiv.1]
  refine ⟨hirr, (c : ℤ), (d : ℤ) - (a : ℤ), -(b : ℤ), by exact_mod_cast (by omega : c ≠ 0), ?_⟩
  have hmul := (eq_div_iff hden_pos.ne').mp hx_frac
  push_cast
  linarith

/-! ### Boundary and Sharpness Witnesses -/

/-- `0` is a rational fixed point of `fareyMap`, showing that `0 < x` is necessary in
`isQuadraticIrrational_of_isPeriodicPt_fareyMap`. -/
theorem not_irrational_zero_isFixedPt_fareyMap :
    Function.IsFixedPt (fareyMap : ℝ → ℝ) 0 ∧ ¬ Irrational (0 : ℝ) :=
  ⟨fareyMap_zero, fun h ↦ h ⟨0, by norm_num⟩⟩

/-- `1` is strictly preperiodic under `fareyMap` (`fareyMap^[k] 1 = 0` for all `k ≥ 1`), so `1` is
not a periodic point of positive period. -/
theorem not_isPeriodicPt_one_fareyMap {k : ℕ} (hk : 0 < k) :
    fareyMap^[k] (1 : ℝ) = 0 ∧ ¬ Function.IsPeriodicPt (fareyMap : ℝ → ℝ) k 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h0 : fareyMap^[m + 1] (1 : ℝ) = 0 := by
    rw [Function.iterate_succ_apply, fareyMap_one]
    clear hk
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, fareyMap_zero]
  refine ⟨h0, ?_⟩
  intro hper
  have := hper.eq
  rw [h0] at this
  exact zero_ne_one this

end RealDynamics

end Dynamics
