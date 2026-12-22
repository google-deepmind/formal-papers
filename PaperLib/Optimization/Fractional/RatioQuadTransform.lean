module

public import PaperLib.Optimization.Fractional.LagrangianDualTransform
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Prod
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shen–Yu Quadratic Transform for Fractional Programming

Reusable optimization infrastructure for the Shen–Yu quadratic transform across
ratio-minimization, finite-sum ratio-minimization, ratio-maximization (factored onto
`PaperLib.Optimization.quadTransformTerm` and `PaperLib.Optimization.quadTransformObj`), and
logarithmic signal-to-interference-plus-noise ratio (SINR) fractional programs:

1. **Scalar Minimization Quadratic Transform**: `Optimization.quadMinSurrogate` and
   `Optimization.quadMinAux`, with upper-bounding (`Optimization.div_le_quadMinSurrogate`,
   `Optimization.inv_le_quadMinSurrogate`), strict gap off `quadMinAux`
   (`Optimization.div_lt_quadMinSurrogate`), attainment
   (`Optimization.quadMinSurrogate_quadMinAux`), `(0, ∞)` optimality characterization
   (`Optimization.isMinOn_Ioi_quadMinSurrogate_iff`), and exact infimum identity
   (`Optimization.sInf_quadMinSurrogate_eq_div`).
2. **Finite-Sum Ratio-Minimization Equivalence**: `Optimization.sumQuadMinSurrogate`, sum bound
   (`Optimization.sum_div_le_sumQuadMinSurrogate`), exact recovery
   (`Optimization.sumQuadMinSurrogate_eq_sum_div`), and joint minimization equivalence over
   `C ×ˢ {t | ∀ i ∈ s, 0 < t i}`
   (`Optimization.isMinOn_sum_div_iff_exists_isMinOn_sumQuadMinSurrogate`).
3. **Ratio-Maximization and Logarithmic SINR Quadratic Transform**: `Optimization.quadMaxSurrogate`,
   `Optimization.quadMaxAux`, minorization (`Optimization.quadMaxSurrogate_le_div`), strict gap
   (`Optimization.quadMaxSurrogate_lt_div`), global maximization characterization
   (`Optimization.isMax_quadMaxSurrogate_iff`), supremum identity
   (`Optimization.sSup_quadMaxSurrogate_eq_div`), logarithmic SINR surrogate
   `Optimization.logSinrSurrogate` (`Optimization.one_add_quadMaxSurrogate_quadMaxAux_pos`,
   `Optimization.logSinrSurrogate_quadMaxAux`, `Optimization.logSinrSurrogate_le`,
   `Optimization.logSinrSurrogate_lt`), and finite-sum maximization surrogates
   (`Optimization.sumQuadMaxSurrogate`, `Optimization.sumLogSinrSurrogate`).

## Main declarations

- `Optimization.quadMinSurrogate`, `Optimization.quadMinSurrogate_def`, `Optimization.quadMinAux`,
  `Optimization.quadMinAux_def`, `Optimization.quadMinAux_pos`,
  `Optimization.quadMinSurrogate_quadMinAux`, `Optimization.div_le_quadMinSurrogate`,
  `Optimization.inv_le_quadMinSurrogate`, `Optimization.div_lt_quadMinSurrogate`,
  `Optimization.isMinOn_Ioi_quadMinSurrogate_iff`,
  `Optimization.mem_Ioi_and_isMinOn_quadMinSurrogate_iff`,
  `Optimization.sInf_quadMinSurrogate_eq_div`.
- `Optimization.sumQuadMinSurrogate`, `Optimization.sumQuadMinSurrogate_def`,
  `Optimization.sumQuadMinSurrogate_apply`, `Optimization.sum_div_le_sumQuadMinSurrogate`,
  `Optimization.sumQuadMinSurrogate_eq_sum_div`,
  `Optimization.eq_quadMinAux_of_isMinOn_sumQuadMinSurrogate`,
  `Optimization.isMinOn_sum_div_iff_exists_isMinOn_sumQuadMinSurrogate`.
- `Optimization.quadMaxSurrogate`, `Optimization.quadMaxSurrogate_def`, `Optimization.quadMaxAux`,
  `Optimization.quadMaxAux_def`, `Optimization.quadMaxAux_nonneg`,
  `Optimization.quadMaxSurrogate_quadMaxAux`, `Optimization.quadMaxSurrogate_le_div`,
  `Optimization.quadMaxSurrogate_lt_div`, `Optimization.isMax_quadMaxSurrogate_iff`,
  `Optimization.sSup_quadMaxSurrogate_eq_div`.
- `Optimization.logSinrSurrogate`, `Optimization.logSinrSurrogate_def`,
  `Optimization.one_add_quadMaxSurrogate_quadMaxAux_pos`,
  `Optimization.logSinrSurrogate_quadMaxAux`, `Optimization.logSinrSurrogate_le`,
  `Optimization.logSinrSurrogate_lt`.
- `Optimization.sumQuadMaxSurrogate`, `Optimization.sumQuadMaxSurrogate_def`,
  `Optimization.sumQuadMaxSurrogate_apply`, `Optimization.sumQuadMaxSurrogate_le_sum_div`,
  `Optimization.sumQuadMaxSurrogate_eq_sum_div`,
  `Optimization.isMaxOn_sum_div_iff_exists_isMaxOn_sumQuadMaxSurrogate`,
  `Optimization.sumLogSinrSurrogate`, `Optimization.sumLogSinrSurrogate_def`,
  `Optimization.sumLogSinrSurrogate_apply`, `Optimization.sumLogSinrSurrogate_le`,
  `Optimization.sumLogSinrSurrogate_eq`,
  `Optimization.isMaxOn_sum_log_sinr_iff_exists_isMaxOn_sumLogSinrSurrogate`.

## References

* Sheyda Zarandi, Hina Tabassum, *Delay Minimization in Sliced Multi-Cell Mobile Edge Computing
  (MEC) Systems*, arXiv:2101.03405 (2021) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped BigOperators

namespace Optimization

/-! ### 1. Scalar Minimization Quadratic Transform -/

section QuadMinScalar

/-- Shen–Yu quadratic transform surrogate `t * b ^ 2 + 1 / (4 * t * a ^ 2)` decoupling the
numerator `b` and denominator `a` of `b / a` via an auxiliary variable `t > 0`. -/
@[expose]
noncomputable def quadMinSurrogate (b a t : ℝ) : ℝ := t * b ^ 2 + 1 / (4 * t * a ^ 2)

/-- Definitional unfolding of `Optimization.quadMinSurrogate`. -/
theorem quadMinSurrogate_def (b a t : ℝ) :
    quadMinSurrogate b a t = t * b ^ 2 + 1 / (4 * t * a ^ 2) := rfl

/-- Closed-form optimal auxiliary variable `1 / (2 * b * a)` minimizing `quadMinSurrogate b a t`
over `t > 0` for `b > 0` and `a > 0`. -/
@[expose]
noncomputable def quadMinAux (b a : ℝ) : ℝ := 1 / (2 * b * a)

/-- Definitional unfolding of `Optimization.quadMinAux`. -/
theorem quadMinAux_def (b a : ℝ) : quadMinAux b a = 1 / (2 * b * a) := rfl

/-- Strict positivity of `Optimization.quadMinAux b a` when `0 < b` and `0 < a`. -/
theorem quadMinAux_pos {b a : ℝ} (hb : 0 < b) (ha : 0 < a) : 0 < quadMinAux b a := by
  rw [quadMinAux_def]; positivity

/-- Exact attainment of `b / a` by `Optimization.quadMinSurrogate b a` at
`t = Optimization.quadMinAux b a` when `0 < b` and `0 < a`. -/
@[simp, grind =]
theorem quadMinSurrogate_quadMinAux {b a : ℝ} (hb : 0 < b) (ha : 0 < a) :
    quadMinSurrogate b a (quadMinAux b a) = b / a := by
  rw [quadMinSurrogate_def, quadMinAux_def]; field_simp [hb.ne', ha.ne']; ring

private lemma quadMinSurrogate_sub_div {b a t : ℝ} (ha : a ≠ 0) (ht : t ≠ 0) :
    quadMinSurrogate b a t - b / a = (2 * t * a * b - 1) ^ 2 / (4 * t * a ^ 2) := by
  rw [quadMinSurrogate_def]; field_simp; ring

/-- Pointwise upper-bounding property of the minimization quadratic transform:
`b / a ≤ quadMinSurrogate b a t` for all `0 ≤ b`, `a ≠ 0`, and `0 < t`. -/
theorem div_le_quadMinSurrogate {b a t : ℝ} (hb : 0 ≤ b) (ha : a ≠ 0) (ht : 0 < t) :
    b / a ≤ quadMinSurrogate b a t := by
  rcases hb.eq_or_lt with rfl | _
  · rw [zero_div, quadMinSurrogate_def]; positivity
  · rw [← sub_nonneg, quadMinSurrogate_sub_div ha ht.ne']; positivity

/-- Reciprocal specialization (`b = 1`) of `Optimization.div_le_quadMinSurrogate`:
`a⁻¹ ≤ quadMinSurrogate 1 a t` for all `a ≠ 0` and `0 < t`. -/
theorem inv_le_quadMinSurrogate {a t : ℝ} (ha : a ≠ 0) (ht : 0 < t) :
    a⁻¹ ≤ quadMinSurrogate 1 a t := by
  simpa only [one_div] using div_le_quadMinSurrogate zero_le_one ha ht

/-- Strict gap of the minimization quadratic transform off `Optimization.quadMinAux b a`:
`b / a < quadMinSurrogate b a t` whenever `0 < b`, `0 < a`, `0 < t`, and
`t ≠ quadMinAux b a`. -/
theorem div_lt_quadMinSurrogate {b a t : ℝ} (hb : 0 < b) (ha : 0 < a) (ht : 0 < t)
    (hne : t ≠ quadMinAux b a) : b / a < quadMinSurrogate b a t := by
  have hsub : 2 * t * a * b - 1 ≠ 0 := fun h0 ↦
    hne (by rw [quadMinAux_def]; field_simp [hb.ne', ha.ne']; linarith)
  rw [← sub_pos, quadMinSurrogate_sub_div ha.ne' ht.ne']; positivity

/-- Characterization of the unique positive minimizer of `Optimization.quadMinSurrogate b a` on
`Set.Ioi 0`: for `0 < b`, `0 < a`, and `0 < t`, `IsMinOn (quadMinSurrogate b a) (Set.Ioi 0) t`
holds if and only if `t = quadMinAux b a`. -/
theorem isMinOn_Ioi_quadMinSurrogate_iff {b a t : ℝ} (hb : 0 < b) (ha : 0 < a) (ht : 0 < t) :
    IsMinOn (quadMinSurrogate b a) (Set.Ioi 0) t ↔ t = quadMinAux b a := by
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · by_contra hne
    have hlt := div_lt_quadMinSurrogate hb ha ht hne
    have hle := hmin (quadMinAux_pos hb ha)
    change quadMinSurrogate b a t ≤ quadMinSurrogate b a (quadMinAux b a) at hle
    rw [quadMinSurrogate_quadMinAux hb ha] at hle; linarith
  · rintro rfl u hu
    change quadMinSurrogate b a (quadMinAux b a) ≤ quadMinSurrogate b a u
    rw [quadMinSurrogate_quadMinAux hb ha]
    exact div_le_quadMinSurrogate hb.le ha.ne' hu

/-- Membership-and-minimality characterization on `Set.Ioi 0` without a prior positivity
hypothesis on `t`: `(t ∈ Set.Ioi 0 ∧ IsMinOn (quadMinSurrogate b a) (Set.Ioi 0) t) ↔
t = quadMinAux b a`. -/
theorem mem_Ioi_and_isMinOn_quadMinSurrogate_iff {b a t : ℝ} (hb : 0 < b) (ha : 0 < a) :
    (t ∈ Set.Ioi 0 ∧ IsMinOn (quadMinSurrogate b a) (Set.Ioi 0) t) ↔ t = quadMinAux b a :=
  ⟨fun ⟨ht, hmin⟩ ↦ (isMinOn_Ioi_quadMinSurrogate_iff hb ha ht).mp hmin,
    fun h ↦ ⟨h ▸ quadMinAux_pos hb ha,
      (isMinOn_Ioi_quadMinSurrogate_iff hb ha (h ▸ quadMinAux_pos hb ha)).mpr h⟩⟩

/-- Exact infimum identity over `(0, ∞)` for `Optimization.quadMinSurrogate b a` when
`0 < b` and `0 < a`. -/
theorem sInf_quadMinSurrogate_eq_div {b a : ℝ} (hb : 0 < b) (ha : 0 < a) :
    sInf (quadMinSurrogate b a '' Set.Ioi 0) = b / a := by
  refine IsLeast.csInf_eq
    ⟨⟨quadMinAux b a, quadMinAux_pos hb ha, quadMinSurrogate_quadMinAux hb ha⟩, ?_⟩
  rintro y ⟨t, ht, rfl⟩; exact div_le_quadMinSurrogate hb.le ha.ne' ht

end QuadMinScalar

/-! ### 2. Finite-Sum Ratio-Minimization Equivalence -/

section QuadMinSum

variable {ι α : Type*}

/-- Separable quadratic-transform surrogate `∑ i ∈ s, quadMinSurrogate (B i x) (A i x) (t i)`
for a finite sum of ratios `∑ i ∈ s, B i x / A i x`. -/
@[expose]
noncomputable def sumQuadMinSurrogate (B A : ι → α → ℝ) (s : Finset ι) (x : α)
    (t : ι → ℝ) : ℝ :=
  ∑ i ∈ s, quadMinSurrogate (B i x) (A i x) (t i)

/-- Functional definitional unfolding of `Optimization.sumQuadMinSurrogate`. -/
theorem sumQuadMinSurrogate_def (B A : ι → α → ℝ) (s : Finset ι) (x : α) :
    sumQuadMinSurrogate B A s x = fun t ↦ ∑ i ∈ s, quadMinSurrogate (B i x) (A i x) (t i) := rfl

/-- Pointwise evaluation of `Optimization.sumQuadMinSurrogate`. -/
@[simp, grind =]
theorem sumQuadMinSurrogate_apply (B A : ι → α → ℝ) (s : Finset ι) (x : α) (t : ι → ℝ) :
    sumQuadMinSurrogate B A s x t = ∑ i ∈ s, quadMinSurrogate (B i x) (A i x) (t i) := rfl

/-- Pointwise sum-of-ratios upper bound by `Optimization.sumQuadMinSurrogate`. -/
theorem sum_div_le_sumQuadMinSurrogate {B A : ι → α → ℝ} {s : Finset ι} {x : α} {t : ι → ℝ}
    (hB : ∀ i ∈ s, 0 ≤ B i x) (hA : ∀ i ∈ s, A i x ≠ 0) (ht : ∀ i ∈ s, 0 < t i) :
    ∑ i ∈ s, B i x / A i x ≤ sumQuadMinSurrogate B A s x t := by
  rw [sumQuadMinSurrogate_apply]
  exact Finset.sum_le_sum fun i hi ↦ div_le_quadMinSurrogate (hB i hi) (hA i hi) (ht i hi)

/-- Exact recovery of `∑ i ∈ s, B i x / A i x` by `Optimization.sumQuadMinSurrogate` at the
coordinatewise auxiliary choice `fun i ↦ quadMinAux (B i x) (A i x)`. -/
theorem sumQuadMinSurrogate_eq_sum_div {B A : ι → α → ℝ} {s : Finset ι} {x : α}
    (hB : ∀ i ∈ s, 0 < B i x) (hA : ∀ i ∈ s, 0 < A i x) :
    sumQuadMinSurrogate B A s x (fun i ↦ quadMinAux (B i x) (A i x)) =
      ∑ i ∈ s, B i x / A i x := by
  rw [sumQuadMinSurrogate_apply]
  exact Finset.sum_congr rfl fun i hi ↦ quadMinSurrogate_quadMinAux (hB i hi) (hA i hi)

/-- Any joint minimizer `(xStar, tStar)` of `Optimization.sumQuadMinSurrogate B A s` over
`C ×ˢ {t | ∀ i ∈ s, 0 < t i}` satisfies `tStar i = quadMinAux (B i xStar) (A i xStar)` for
every `i ∈ s`. -/
theorem eq_quadMinAux_of_isMinOn_sumQuadMinSurrogate {B A : ι → α → ℝ} {s : Finset ι}
    {C : Set α} {xStar : α} {tStar : ι → ℝ}
    (hB : ∀ x ∈ C, ∀ i ∈ s, 0 < B i x) (hA : ∀ x ∈ C, ∀ i ∈ s, 0 < A i x)
    (hxStar : xStar ∈ C) (htStar : ∀ i ∈ s, 0 < tStar i)
    (hmin : IsMinOn (fun p : α × (ι → ℝ) ↦ sumQuadMinSurrogate B A s p.1 p.2)
      (C ×ˢ {t : ι → ℝ | ∀ i ∈ s, 0 < t i}) (xStar, tStar)) :
    ∀ i ∈ s, tStar i = quadMinAux (B i xStar) (A i xStar) := by
  intro i₀ hi₀; by_contra hne
  let tOpt : ι → ℝ := fun i ↦ quadMinAux (B i xStar) (A i xStar)
  have htOpt_mem : tOpt ∈ {t : ι → ℝ | ∀ i ∈ s, 0 < t i} :=
    fun i hi ↦ quadMinAux_pos (hB xStar hxStar i hi) (hA xStar hxStar i hi)
  have hle := hmin (mk_mem_prod hxStar htOpt_mem)
  change sumQuadMinSurrogate B A s xStar tStar ≤ sumQuadMinSurrogate B A s xStar tOpt at hle
  rw [sumQuadMinSurrogate_eq_sum_div (hB xStar hxStar) (hA xStar hxStar),
    sumQuadMinSurrogate_apply] at hle
  have hlt := Finset.sum_lt_sum
    (fun i hi ↦ div_le_quadMinSurrogate (hB xStar hxStar i hi).le (hA xStar hxStar i hi).ne'
      (htStar i hi))
    ⟨i₀, hi₀, div_lt_quadMinSurrogate (hB xStar hxStar i₀ hi₀) (hA xStar hxStar i₀ hi₀)
      (htStar i₀ hi₀) hne⟩
  linarith

/-- Joint minimization equivalence for finite sums of positive ratios: `xStar ∈ C` minimizes
`∑ i ∈ s, B i x / A i x` over `C` if and only if there exists `tStar` positive on `s` such that
`(xStar, tStar)` jointly minimizes `Optimization.sumQuadMinSurrogate B A s` over
`C ×ˢ {t | ∀ i ∈ s, 0 < t i}`. -/
theorem isMinOn_sum_div_iff_exists_isMinOn_sumQuadMinSurrogate {B A : ι → α → ℝ}
    {s : Finset ι} {C : Set α} {xStar : α}
    (hB : ∀ x ∈ C, ∀ i ∈ s, 0 < B i x) (hA : ∀ x ∈ C, ∀ i ∈ s, 0 < A i x)
    (hxStar : xStar ∈ C) :
    IsMinOn (fun x ↦ ∑ i ∈ s, B i x / A i x) C xStar ↔
      ∃ tStar : ι → ℝ, (∀ i ∈ s, 0 < tStar i) ∧
        IsMinOn (fun p : α × (ι → ℝ) ↦ sumQuadMinSurrogate B A s p.1 p.2)
          (C ×ˢ {t : ι → ℝ | ∀ i ∈ s, 0 < t i}) (xStar, tStar) := by
  constructor
  · intro hmin
    refine ⟨fun i ↦ quadMinAux (B i xStar) (A i xStar),
      fun i hi ↦ quadMinAux_pos (hB xStar hxStar i hi) (hA xStar hxStar i hi), ?_⟩
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    change sumQuadMinSurrogate B A s xStar (fun i ↦ quadMinAux (B i xStar) (A i xStar)) ≤
      sumQuadMinSurrogate B A s x t
    rw [sumQuadMinSurrogate_eq_sum_div (hB xStar hxStar) (hA xStar hxStar)]
    exact (hmin hx).trans (sum_div_le_sumQuadMinSurrogate
      (fun i hi ↦ (hB x hx i hi).le) (fun i hi ↦ (hA x hx i hi).ne') ht)
  · rintro ⟨tStar, htStar, hmin⟩ x hx
    have haux := eq_quadMinAux_of_isMinOn_sumQuadMinSurrogate hB hA hxStar htStar hmin
    have hstar_eq : sumQuadMinSurrogate B A s xStar tStar = ∑ i ∈ s, B i xStar / A i xStar := by
      rw [sumQuadMinSurrogate_apply]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [haux i hi, quadMinSurrogate_quadMinAux (hB xStar hxStar i hi) (hA xStar hxStar i hi)]
    let tX : ι → ℝ := fun i ↦ quadMinAux (B i x) (A i x)
    have hle := hmin (mk_mem_prod hx
      (fun i hi ↦ quadMinAux_pos (hB x hx i hi) (hA x hx i hi)))
    change sumQuadMinSurrogate B A s xStar tStar ≤ sumQuadMinSurrogate B A s x tX at hle
    rwa [hstar_eq, sumQuadMinSurrogate_eq_sum_div (hB x hx) (hA x hx)] at hle

end QuadMinSum

/-! ### 3. Ratio-Maximization and Logarithmic SINR Quadratic Transform -/

section QuadMaxAndLogSinr

/-- Shen–Yu concave quadratic-transform surrogate `2 * z * √s - z ^ 2 * d` minorizing the
signal-to-interference ratio `s / d` for `s ≥ 0` and `d > 0`. -/
@[expose]
noncomputable def quadMaxSurrogate (s d z : ℝ) : ℝ :=
  PaperLib.Optimization.quadTransformTerm s d z

/-- Definitional unfolding of `Optimization.quadMaxSurrogate`. -/
theorem quadMaxSurrogate_def (s d z : ℝ) :
    quadMaxSurrogate s d z = 2 * z * Real.sqrt s - z ^ 2 * d := rfl

/-- Closed-form optimal auxiliary variable `√s / d` maximizing `quadMaxSurrogate s d z` over
`z : ℝ` for `s ≥ 0` and `d > 0`. -/
@[expose]
noncomputable def quadMaxAux (s d : ℝ) : ℝ := Real.sqrt s / d

/-- Definitional unfolding of `Optimization.quadMaxAux`. -/
theorem quadMaxAux_def (s d : ℝ) : quadMaxAux s d = Real.sqrt s / d := rfl

/-- Nonnegativity of `Optimization.quadMaxAux s d` for `0 ≤ s` and `0 < d`. -/
theorem quadMaxAux_nonneg {s d : ℝ} (hs : 0 ≤ s) (hd : 0 < d) : 0 ≤ quadMaxAux s d := by
  rcases hs.eq_or_lt with rfl | _
  · rw [quadMaxAux_def, Real.sqrt_zero, zero_div]
  · rw [quadMaxAux_def]; positivity

/-- Exact attainment of `s / d` by `Optimization.quadMaxSurrogate s d` at
`z = Optimization.quadMaxAux s d` for `0 ≤ s` and `0 < d`. -/
@[simp, grind =]
theorem quadMaxSurrogate_quadMaxAux {s d : ℝ} (hs : 0 ≤ s) (hd : 0 < d) :
    quadMaxSurrogate s d (quadMaxAux s d) = s / d :=
  (PaperLib.Optimization.quadTransformTerm_eq_div_iff hs hd _).mpr rfl

/-- Global minorization property of `Optimization.quadMaxSurrogate`:
`quadMaxSurrogate s d z ≤ s / d` for all `0 ≤ s`, `0 < d`, and `z : ℝ`. -/
theorem quadMaxSurrogate_le_div {s d z : ℝ} (hs : 0 ≤ s) (hd : 0 < d) :
    quadMaxSurrogate s d z ≤ s / d :=
  PaperLib.Optimization.quadTransformTerm_le_div hs hd z

/-- Strict gap of `Optimization.quadMaxSurrogate` off `Optimization.quadMaxAux s d`:
`quadMaxSurrogate s d z < s / d` whenever `0 ≤ s`, `0 < d`, and `z ≠ quadMaxAux s d`. -/
theorem quadMaxSurrogate_lt_div {s d z : ℝ} (hs : 0 ≤ s) (hd : 0 < d)
    (hne : z ≠ quadMaxAux s d) : quadMaxSurrogate s d z < s / d :=
  lt_of_le_of_ne (quadMaxSurrogate_le_div hs hd) fun h ↦
    hne ((PaperLib.Optimization.quadTransformTerm_eq_div_iff hs hd z).mp h)

/-- Global unconstrained maximization characterization for `Optimization.quadMaxSurrogate`:
for `0 ≤ s` and `0 < d`, `IsMaxOn (quadMaxSurrogate s d) Set.univ z` holds if and only if
`z = quadMaxAux s d`. -/
theorem isMax_quadMaxSurrogate_iff {s d z : ℝ} (hs : 0 ≤ s) (hd : 0 < d) :
    IsMaxOn (quadMaxSurrogate s d) Set.univ z ↔ z = quadMaxAux s d := by
  refine ⟨fun hmax ↦ ?_, ?_⟩
  · by_contra hne
    have hlt := quadMaxSurrogate_lt_div hs hd hne
    have hle := hmax (mem_univ (quadMaxAux s d))
    change quadMaxSurrogate s d (quadMaxAux s d) ≤ quadMaxSurrogate s d z at hle
    rw [quadMaxSurrogate_quadMaxAux hs hd] at hle; linarith
  · rintro rfl w _
    change quadMaxSurrogate s d w ≤ quadMaxSurrogate s d (quadMaxAux s d)
    rw [quadMaxSurrogate_quadMaxAux hs hd]; exact quadMaxSurrogate_le_div hs hd

/-- Exact global supremum identity for `Optimization.quadMaxSurrogate s d` when `0 ≤ s` and
`0 < d`. -/
theorem sSup_quadMaxSurrogate_eq_div {s d : ℝ} (hs : 0 ≤ s) (hd : 0 < d) :
    sSup (Set.range (quadMaxSurrogate s d)) = s / d := by
  refine IsGreatest.csSup_eq ⟨⟨quadMaxAux s d, quadMaxSurrogate_quadMaxAux hs hd⟩, ?_⟩
  rintro y ⟨z, rfl⟩; exact quadMaxSurrogate_le_div hs hd

/-- Logarithmic SINR quadratic-transform surrogate
`B * Real.logb 2 (1 + quadMaxSurrogate s d z)` for bandwidth/weight `B`, signal power `s`,
interference-plus-noise power `d`, and auxiliary variable `z`. -/
@[expose]
noncomputable def logSinrSurrogate (B s d z : ℝ) : ℝ :=
  B * Real.logb 2 (1 + quadMaxSurrogate s d z)

/-- Definitional unfolding of `Optimization.logSinrSurrogate`. -/
theorem logSinrSurrogate_def (B s d z : ℝ) :
    logSinrSurrogate B s d z = B * Real.logb 2 (1 + quadMaxSurrogate s d z) := rfl

/-- Strict positivity of `1 + quadMaxSurrogate s d (quadMaxAux s d)` when `0 ≤ s` and `0 < d`. -/
theorem one_add_quadMaxSurrogate_quadMaxAux_pos {s d : ℝ} (hs : 0 ≤ s) (hd : 0 < d) :
    0 < 1 + quadMaxSurrogate s d (quadMaxAux s d) := by
  rw [quadMaxSurrogate_quadMaxAux hs hd]; positivity

/-- Exact attainment of `B * Real.logb 2 (1 + s / d)` by `Optimization.logSinrSurrogate` at
`z = Optimization.quadMaxAux s d` when `0 ≤ s` and `0 < d`. -/
@[simp, grind =]
theorem logSinrSurrogate_quadMaxAux {B s d : ℝ} (hs : 0 ≤ s) (hd : 0 < d) :
    logSinrSurrogate B s d (quadMaxAux s d) = B * Real.logb 2 (1 + s / d) := by
  rw [logSinrSurrogate_def, quadMaxSurrogate_quadMaxAux hs hd]

/-- Minorization inequality for the logarithmic SINR quadratic transform:
`logSinrSurrogate B s d z ≤ B * Real.logb 2 (1 + s / d)` whenever `0 ≤ B`, `0 ≤ s`, `0 < d`,
and `0 < 1 + quadMaxSurrogate s d z`. -/
theorem logSinrSurrogate_le {B s d z : ℝ} (hB : 0 ≤ B) (hs : 0 ≤ s) (hd : 0 < d)
    (hpos : 0 < 1 + quadMaxSurrogate s d z) :
    logSinrSurrogate B s d z ≤ B * Real.logb 2 (1 + s / d) := by
  rw [logSinrSurrogate_def]
  exact mul_le_mul_of_nonneg_left
    (Real.logb_le_logb_of_le one_lt_two hpos (add_le_add_right (quadMaxSurrogate_le_div hs hd) 1))
    hB

/-- Strict gap of `Optimization.logSinrSurrogate` off `Optimization.quadMaxAux s d` for
strictly positive bandwidth/weight `0 < B` and positive surrogate SINR argument
`0 < 1 + quadMaxSurrogate s d z`. -/
theorem logSinrSurrogate_lt {B s d z : ℝ} (hB : 0 < B) (hs : 0 ≤ s) (hd : 0 < d)
    (hpos : 0 < 1 + quadMaxSurrogate s d z) (hne : z ≠ quadMaxAux s d) :
    logSinrSurrogate B s d z < B * Real.logb 2 (1 + s / d) := by
  rw [logSinrSurrogate_def]
  exact mul_lt_mul_of_pos_left
    (Real.logb_lt_logb one_lt_two hpos (add_lt_add_right (quadMaxSurrogate_lt_div hs hd hne) 1)) hB

section FiniteSumMax

variable {ι α : Type*}

/-- Separable maximization quadratic-transform surrogate
`∑ i ∈ s, quadMaxSurrogate (S i x) (D i x) (z i)` over a finite index set `s : Finset ι`. -/
@[expose]
noncomputable def sumQuadMaxSurrogate (S D : ι → α → ℝ) (s : Finset ι) (x : α)
    (z : ι → ℝ) : ℝ :=
  PaperLib.Optimization.quadTransformObj s S D x z

/-- Functional definitional unfolding of `Optimization.sumQuadMaxSurrogate`. -/
theorem sumQuadMaxSurrogate_def (S D : ι → α → ℝ) (s : Finset ι) (x : α) :
    sumQuadMaxSurrogate S D s x = fun z ↦ ∑ i ∈ s, quadMaxSurrogate (S i x) (D i x) (z i) := rfl

/-- Pointwise evaluation of `Optimization.sumQuadMaxSurrogate`. -/
@[simp, grind =]
theorem sumQuadMaxSurrogate_apply (S D : ι → α → ℝ) (s : Finset ι) (x : α) (z : ι → ℝ) :
    sumQuadMaxSurrogate S D s x z = ∑ i ∈ s, quadMaxSurrogate (S i x) (D i x) (z i) := rfl

/-- Pointwise sum-of-ratios minorization by `Optimization.sumQuadMaxSurrogate`. -/
theorem sumQuadMaxSurrogate_le_sum_div {S D : ι → α → ℝ} {s : Finset ι} {x : α} {z : ι → ℝ}
    (hS : ∀ i ∈ s, 0 ≤ S i x) (hD : ∀ i ∈ s, 0 < D i x) :
    sumQuadMaxSurrogate S D s x z ≤ ∑ i ∈ s, S i x / D i x := by
  rw [sumQuadMaxSurrogate]
  simpa only [PaperLib.Optimization.multiRatioObj_apply] using
    PaperLib.Optimization.quadTransformObj_le_multiRatioObj hS hD z

/-- Exact recovery of `∑ i ∈ s, S i x / D i x` by `Optimization.sumQuadMaxSurrogate` at
`fun i ↦ quadMaxAux (S i x) (D i x)`. -/
theorem sumQuadMaxSurrogate_eq_sum_div {S D : ι → α → ℝ} {s : Finset ι} {x : α}
    (hS : ∀ i ∈ s, 0 ≤ S i x) (hD : ∀ i ∈ s, 0 < D i x) :
    sumQuadMaxSurrogate S D s x (fun i ↦ quadMaxAux (S i x) (D i x)) =
      ∑ i ∈ s, S i x / D i x := by
  rw [← PaperLib.Optimization.multiRatioObj_apply]
  exact (PaperLib.Optimization.quadTransformObj_eq_multiRatioObj_iff hS hD _).mpr fun _ _ ↦ rfl

/-- Joint maximization equivalence for finite sums of nonnegative-numerator ratios: `xStar ∈ C`
maximizes `∑ i ∈ s, S i x / D i x` over `C` if and only if there exists `zStar : ι → ℝ` such
that `(xStar, zStar)` jointly maximizes `Optimization.sumQuadMaxSurrogate S D s` over
`C ×ˢ Set.univ`. -/
theorem isMaxOn_sum_div_iff_exists_isMaxOn_sumQuadMaxSurrogate {S D : ι → α → ℝ}
    {s : Finset ι} {C : Set α} {xStar : α}
    (hS : ∀ x ∈ C, ∀ i ∈ s, 0 ≤ S i x) (hD : ∀ x ∈ C, ∀ i ∈ s, 0 < D i x)
    (hxStar : xStar ∈ C) :
    IsMaxOn (fun x ↦ ∑ i ∈ s, S i x / D i x) C xStar ↔
      ∃ zStar : ι → ℝ, IsMaxOn (fun p : α × (ι → ℝ) ↦ sumQuadMaxSurrogate S D s p.1 p.2)
        (C ×ˢ (Set.univ : Set (ι → ℝ))) (xStar, zStar) := by
  rw [← PaperLib.Optimization.multiRatioObj_def]
  constructor
  · intro hmax
    refine ⟨fun i ↦ quadMaxAux (S i xStar) (D i xStar), ?_⟩
    exact ((PaperLib.Optimization.isMaxOn_quadTransformObj_iff hS hD
      (xStar, fun i ↦ quadMaxAux (S i xStar) (D i xStar))).2
      ⟨hxStar, hmax, fun _ _ ↦ rfl⟩).2
  · rintro ⟨zStar, hmax⟩
    exact ((PaperLib.Optimization.isMaxOn_quadTransformObj_iff hS hD
      (xStar, zStar)).1 ⟨mk_mem_prod hxStar (mem_univ zStar), hmax⟩).2.1

/-- Weighted finite-sum logarithmic SINR quadratic-transform surrogate
`∑ i ∈ s, logSinrSurrogate (W i) (S i x) (D i x) (z i)`. -/
@[expose]
noncomputable def sumLogSinrSurrogate (W : ι → ℝ) (S D : ι → α → ℝ) (s : Finset ι) (x : α)
    (z : ι → ℝ) : ℝ :=
  ∑ i ∈ s, logSinrSurrogate (W i) (S i x) (D i x) (z i)

/-- Functional definitional unfolding of `Optimization.sumLogSinrSurrogate`. -/
theorem sumLogSinrSurrogate_def (W : ι → ℝ) (S D : ι → α → ℝ) (s : Finset ι) (x : α) :
    sumLogSinrSurrogate W S D s x =
      fun z ↦ ∑ i ∈ s, logSinrSurrogate (W i) (S i x) (D i x) (z i) := rfl

/-- Pointwise evaluation of `Optimization.sumLogSinrSurrogate`. -/
@[simp, grind =]
theorem sumLogSinrSurrogate_apply (W : ι → ℝ) (S D : ι → α → ℝ) (s : Finset ι) (x : α)
    (z : ι → ℝ) :
    sumLogSinrSurrogate W S D s x z =
      ∑ i ∈ s, logSinrSurrogate (W i) (S i x) (D i x) (z i) := rfl

/-- Pointwise weighted sum-rate minorization by `Optimization.sumLogSinrSurrogate`. -/
theorem sumLogSinrSurrogate_le {W : ι → ℝ} {S D : ι → α → ℝ} {s : Finset ι} {x : α}
    {z : ι → ℝ} (hW : ∀ i ∈ s, 0 ≤ W i) (hS : ∀ i ∈ s, 0 ≤ S i x)
    (hD : ∀ i ∈ s, 0 < D i x) (hpos : ∀ i ∈ s, 0 < 1 + quadMaxSurrogate (S i x) (D i x) (z i)) :
    sumLogSinrSurrogate W S D s x z ≤ ∑ i ∈ s, W i * Real.logb 2 (1 + S i x / D i x) := by
  rw [sumLogSinrSurrogate_apply]
  exact Finset.sum_le_sum fun i hi ↦
    logSinrSurrogate_le (hW i hi) (hS i hi) (hD i hi) (hpos i hi)

/-- Exact recovery of `∑ i ∈ s, W i * Real.logb 2 (1 + S i x / D i x)` at
`fun i ↦ quadMaxAux (S i x) (D i x)`. -/
theorem sumLogSinrSurrogate_eq {W : ι → ℝ} {S D : ι → α → ℝ} {s : Finset ι} {x : α}
    (hS : ∀ i ∈ s, 0 ≤ S i x) (hD : ∀ i ∈ s, 0 < D i x) :
    sumLogSinrSurrogate W S D s x (fun i ↦ quadMaxAux (S i x) (D i x)) =
      ∑ i ∈ s, W i * Real.logb 2 (1 + S i x / D i x) := by
  rw [sumLogSinrSurrogate_apply]
  exact Finset.sum_congr rfl fun i hi ↦ logSinrSurrogate_quadMaxAux (hS i hi) (hD i hi)

/-- Joint maximization equivalence for weighted logarithmic SINR sums over the positive-argument
domain `{p : α × (ι → ℝ) | p.1 ∈ C ∧ ∀ i ∈ s, 0 < 1 + quadMaxSurrogate (S i p.1) (D i p.1)
(p.2 i)}`. -/
theorem isMaxOn_sum_log_sinr_iff_exists_isMaxOn_sumLogSinrSurrogate {W : ι → ℝ}
    {S D : ι → α → ℝ} {s : Finset ι} {C : Set α} {xStar : α}
    (hW : ∀ i ∈ s, 0 ≤ W i) (hS : ∀ x ∈ C, ∀ i ∈ s, 0 ≤ S i x)
    (hD : ∀ x ∈ C, ∀ i ∈ s, 0 < D i x) (hxStar : xStar ∈ C) :
    IsMaxOn (fun x ↦ ∑ i ∈ s, W i * Real.logb 2 (1 + S i x / D i x)) C xStar ↔
      ∃ zStar : ι → ℝ,
        (∀ i ∈ s, 0 < 1 + quadMaxSurrogate (S i xStar) (D i xStar) (zStar i)) ∧
        IsMaxOn (fun p : α × (ι → ℝ) ↦ sumLogSinrSurrogate W S D s p.1 p.2)
          {p : α × (ι → ℝ) | p.1 ∈ C ∧
            ∀ i ∈ s, 0 < 1 + quadMaxSurrogate (S i p.1) (D i p.1) (p.2 i)}
          (xStar, zStar) := by
  constructor
  · intro hmax
    refine ⟨fun i ↦ quadMaxAux (S i xStar) (D i xStar),
      fun i hi ↦ one_add_quadMaxSurrogate_quadMaxAux_pos (hS xStar hxStar i hi)
        (hD xStar hxStar i hi), ?_⟩
    rintro ⟨x, z⟩ ⟨hx, hpos⟩
    change sumLogSinrSurrogate W S D s x z ≤
      sumLogSinrSurrogate W S D s xStar (fun i ↦ quadMaxAux (S i xStar) (D i xStar))
    rw [sumLogSinrSurrogate_eq (hS xStar hxStar) (hD xStar hxStar)]
    exact (sumLogSinrSurrogate_le hW (hS x hx) (hD x hx) hpos).trans (hmax hx)
  · rintro ⟨zStar, hposStar, hmax⟩ x hx
    let zX : ι → ℝ := fun i ↦ quadMaxAux (S i x) (D i x)
    have hle := hmax (⟨hx, fun i hi ↦ one_add_quadMaxSurrogate_quadMaxAux_pos
      (hS x hx i hi) (hD x hx i hi)⟩ : (x, zX) ∈ {p : α × (ι → ℝ) | p.1 ∈ C ∧
        ∀ i ∈ s, 0 < 1 + quadMaxSurrogate (S i p.1) (D i p.1) (p.2 i)})
    change sumLogSinrSurrogate W S D s x zX ≤ sumLogSinrSurrogate W S D s xStar zStar at hle
    rw [sumLogSinrSurrogate_eq (hS x hx) (hD x hx)] at hle
    exact hle.trans (sumLogSinrSurrogate_le hW (hS xStar hxStar) (hD xStar hxStar) hposStar)

end FiniteSumMax

end QuadMaxAndLogSinr

/-! ### 4. Concrete `Fin 2` Witnesses and Sharpness Checks -/

section Witnesses

/-- Concrete `Fin 2` sum-of-ratios minimization witness: minimizing `1 / x 0 + 4 / x 1` over
`C = {x : Fin 2 → ℝ | (∀ i, 0 < x i) ∧ x 0 + x 1 ≤ 3}` attains optimal value `3` at
`xStar = ![1, 2]` with auxiliary variables `tStar = ![1 / 2, 1 / 16]`, jointly minimizing
`sumQuadMinSurrogate B A Finset.univ` on `C ×ˢ {t | ∀ i, 0 < t i}`. -/
private theorem exists_sumQuadMinSurrogate_witness_fin2 :
    ∃ (B A : Fin 2 → (Fin 2 → ℝ) → ℝ) (C : Set (Fin 2 → ℝ)) (xStar tStar : Fin 2 → ℝ),
      (∀ x ∈ C, ∀ i : Fin 2, 0 < B i x) ∧
      (∀ x ∈ C, ∀ i : Fin 2, 0 < A i x) ∧
      xStar ∈ C ∧
      (∀ i : Fin 2, 0 < tStar i) ∧
      (∀ i : Fin 2, tStar i = quadMinAux (B i xStar) (A i xStar)) ∧
      sumQuadMinSurrogate B A Finset.univ xStar tStar = 3 ∧
      IsMinOn (fun x ↦ ∑ i : Fin 2, B i x / A i x) C xStar ∧
      IsMinOn (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
          sumQuadMinSurrogate B A Finset.univ p.1 p.2)
        (C ×ˢ {t : Fin 2 → ℝ | ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 < t i})
        (xStar, tStar) := by
  let B : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i _ ↦ if i = 0 then 1 else 4
  let A : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i x ↦ x i
  let C : Set (Fin 2 → ℝ) := {x : Fin 2 → ℝ | (∀ i : Fin 2, 0 < x i) ∧ x 0 + x 1 ≤ 3}
  let xStar : Fin 2 → ℝ := ![1, 2]
  let tStar : Fin 2 → ℝ := fun i ↦ quadMinAux (B i xStar) (A i xStar)
  have hB : ∀ x ∈ C, ∀ i : Fin 2, 0 < B i x := fun _ _ i ↦ by fin_cases i <;> norm_num [B]
  have hA : ∀ x ∈ C, ∀ i : Fin 2, 0 < A i x := fun _ hx i ↦ hx.1 i
  have hxStar : xStar ∈ C := ⟨fun i ↦ by fin_cases i <;> norm_num [xStar], by norm_num [xStar]⟩
  have htStar : ∀ i : Fin 2, 0 < tStar i :=
    fun i ↦ quadMinAux_pos (hB xStar hxStar i) (hA xStar hxStar i)
  have hmin_div : IsMinOn (fun x ↦ ∑ i : Fin 2, B i x / A i x) C xStar := by
    intro x hx
    change ∑ i : Fin 2, B i xStar / A i xStar ≤ ∑ i : Fin 2, B i x / A i x
    have h0 : (0 : ℝ) < x 0 := hx.1 0
    have h1 : (0 : ℝ) < x 1 := hx.1 1
    have hsub : 0 ≤ 3 - x 0 - x 1 := by linarith [hx.2]
    have h_ident : 3 * (1 / x 0 + 4 / x 1) - 9 =
        (3 - x 0 - x 1) * (1 / x 0 + 4 / x 1) + (x 1 - 2 * x 0) ^ 2 / (x 0 * x 1) := by
      field_simp [h0.ne', h1.ne']; ring
    have h_nonneg : 0 ≤ (3 - x 0 - x 1) * (1 / x 0 + 4 / x 1) +
        (x 1 - 2 * x 0) ^ 2 / (x 0 * x 1) := by positivity
    simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq, B, A, xStar,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  have hstar_val : ∑ i : Fin 2, B i xStar / A i xStar = 3 := by
    simp [Fin.sum_univ_two, B, A, xStar]; norm_num
  have hval : sumQuadMinSurrogate B A Finset.univ xStar tStar = 3 := by
    rw [sumQuadMinSurrogate_eq_sum_div (fun i _ ↦ hB xStar hxStar i)
      (fun i _ ↦ hA xStar hxStar i), hstar_val]
  have hmin_joint : IsMinOn (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      sumQuadMinSurrogate B A Finset.univ p.1 p.2)
      (C ×ˢ {t : Fin 2 → ℝ | ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 < t i})
      (xStar, tStar) := by
    rintro p ⟨hx, ht⟩
    change sumQuadMinSurrogate B A Finset.univ xStar tStar ≤
      sumQuadMinSurrogate B A Finset.univ p.1 p.2
    have hle := sum_div_le_sumQuadMinSurrogate (fun i _ ↦ (hB p.1 hx i).le)
      (fun i _ ↦ (hA p.1 hx i).ne') ht
    have hmin_x := hmin_div hx
    change ∑ i : Fin 2, B i xStar / A i xStar ≤ ∑ i : Fin 2, B i p.1 / A i p.1 at hmin_x
    linarith
  exact ⟨B, A, C, xStar, tStar, hB, hA, hxStar, htStar, fun _ ↦ rfl, hval, hmin_div, hmin_joint⟩

/-- Strict-gap witness for `Optimization.quadMinSurrogate` on `Fin 2` vectors: for
`b = ![2, 1]`, `a = ![3, 2]`, and `t = ![1, 1]`, every coordinate satisfies `t i ≠ quadMinAux
(b i) (a i)`, yielding strict gap `b i / a i < quadMinSurrogate (b i) (a i) (t i)` and failure
of `IsMinOn (quadMinSurrogate (b i) (a i)) (Set.Ioi 0) (t i)`. -/
private theorem exists_div_lt_quadMinSurrogate_witness_fin2 :
    ∃ b a t : Fin 2 → ℝ,
      (∀ i : Fin 2, 0 < b i) ∧ (∀ i : Fin 2, 0 < a i) ∧ (∀ i : Fin 2, 0 < t i) ∧
      (∀ i : Fin 2, t i ≠ quadMinAux (b i) (a i)) ∧
      (∀ i : Fin 2, b i / a i < quadMinSurrogate (b i) (a i) (t i)) ∧
      (∀ i : Fin 2, ¬ IsMinOn (quadMinSurrogate (b i) (a i)) (Set.Ioi 0) (t i)) := by
  let b : Fin 2 → ℝ := ![2, 1]
  let a : Fin 2 → ℝ := ![3, 2]
  let t : Fin 2 → ℝ := ![1, 1]
  have hb : ∀ i : Fin 2, 0 < b i := fun i ↦ by fin_cases i <;> norm_num [b]
  have ha : ∀ i : Fin 2, 0 < a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have ht : ∀ i : Fin 2, 0 < t i := fun i ↦ by fin_cases i <;> norm_num [t]
  have hne : ∀ i : Fin 2, t i ≠ quadMinAux (b i) (a i) :=
    fun i ↦ by fin_cases i <;> norm_num [quadMinAux_def, b, a, t]
  exact ⟨b, a, t, hb, ha, ht, hne,
    fun i ↦ div_lt_quadMinSurrogate (hb i) (ha i) (ht i) (hne i),
    fun i hmin ↦ hne i ((isMinOn_Ioi_quadMinSurrogate_iff (hb i) (ha i) (ht i)).mp hmin)⟩

/-- Boundary sharpness witness for `Optimization.isMinOn_Ioi_quadMinSurrogate_iff`: at
`b = 1`, `a = 1`, `t = 0`, `IsMinOn (quadMinSurrogate 1 1) (Set.Ioi 0) 0` holds without
`0 ∈ Set.Ioi 0`, while `0 ≠ quadMinAux 1 1`. -/
private theorem not_pos_isMinOn_Ioi_quadMinSurrogate_zero_witness :
    ¬ (0 < (0 : ℝ)) ∧ (0 : ℝ) ≠ quadMinAux 1 1 ∧
      IsMinOn (quadMinSurrogate 1 1) (Set.Ioi 0) 0 := by
  refine ⟨lt_irrefl 0, by norm_num [quadMinAux_def], fun t ht ↦ ?_⟩
  change quadMinSurrogate 1 1 0 ≤ quadMinSurrogate 1 1 t
  have h0 : quadMinSurrogate 1 1 0 = 0 := by norm_num [quadMinSurrogate_def]
  have h1 := div_le_quadMinSurrogate zero_le_one one_ne_zero ht
  norm_num at h1; linarith

/-- Concrete `Fin 2` ratio-maximization and logarithmic SINR witness: for signals `s = ![4, 9]`,
interference-plus-noise `d = ![1, 4]`, weights `B = ![1, 2]`, optimal auxiliary variables
`z = ![2, 3 / 4]`, and perturbed auxiliary variables `z' = ![1, 1]`, `z` attains exact equality
for both `quadMaxSurrogate` and `logSinrSurrogate` while `z'` exhibits strict gap on both
coordinates. -/
private theorem exists_quadMax_and_logSinr_witness_fin2 :
    ∃ s d B z z' : Fin 2 → ℝ,
      (∀ i : Fin 2, 0 ≤ s i) ∧ (∀ i : Fin 2, 0 < d i) ∧ (∀ i : Fin 2, 0 < B i) ∧
      (∀ i : Fin 2, z i = quadMaxAux (s i) (d i)) ∧
      (∀ i : Fin 2, quadMaxSurrogate (s i) (d i) (z i) = s i / d i) ∧
      (∀ i : Fin 2, logSinrSurrogate (B i) (s i) (d i) (z i) =
        B i * Real.logb 2 (1 + s i / d i)) ∧
      (∀ i : Fin 2, z' i ≠ quadMaxAux (s i) (d i)) ∧
      (∀ i : Fin 2, quadMaxSurrogate (s i) (d i) (z' i) < s i / d i) ∧
      (∀ i : Fin 2, 0 < 1 + quadMaxSurrogate (s i) (d i) (z' i)) ∧
      (∀ i : Fin 2, logSinrSurrogate (B i) (s i) (d i) (z' i) <
        B i * Real.logb 2 (1 + s i / d i)) := by
  let s : Fin 2 → ℝ := ![4, 9]
  let d : Fin 2 → ℝ := ![1, 4]
  let B : Fin 2 → ℝ := ![1, 2]
  let z : Fin 2 → ℝ := ![2, 3 / 4]
  let z' : Fin 2 → ℝ := ![1, 1]
  have hs : ∀ i : Fin 2, 0 ≤ s i := fun i ↦ by fin_cases i <;> norm_num [s]
  have hd : ∀ i : Fin 2, 0 < d i := fun i ↦ by fin_cases i <;> norm_num [d]
  have hB : ∀ i : Fin 2, 0 < B i := fun i ↦ by fin_cases i <;> norm_num [B]
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hz : ∀ i : Fin 2, z i = quadMaxAux (s i) (d i) := fun i ↦ by
    fin_cases i <;> simp [quadMaxAux_def, z, s, d, hs4, hs9]
  have hne : ∀ i : Fin 2, z' i ≠ quadMaxAux (s i) (d i) := fun i h ↦ by
    have hzi := (hz i).trans h.symm
    fin_cases i <;> norm_num [z, z'] at hzi
  have hpos : ∀ i : Fin 2, 0 < 1 + quadMaxSurrogate (s i) (d i) (z' i) := fun i ↦ by
    fin_cases i <;> simp [quadMaxSurrogate_def, s, d, z', hs4, hs9]
    norm_num
  exact ⟨s, d, B, z, z', hs, hd, hB, hz,
    fun i ↦ by rw [hz i, quadMaxSurrogate_quadMaxAux (hs i) (hd i)],
    fun i ↦ by rw [hz i, logSinrSurrogate_quadMaxAux (hs i) (hd i)],
    hne, fun i ↦ quadMaxSurrogate_lt_div (hs i) (hd i) (hne i), hpos,
    fun i ↦ logSinrSurrogate_lt (hB i) (hs i) (hd i) (hpos i) (hne i)⟩

/-- Domain-positivity sharpness witness for `Optimization.logSinrSurrogate_le`: at
`B = 1`, `s = 1`, `d = 2`, `z = 3`, we have `1 + quadMaxSurrogate 1 2 3 = -11 ≤ 0` and
`1 * Real.logb 2 (1 + 1 / 2) < logSinrSurrogate 1 1 2 3`, showing that
`0 < 1 + quadMaxSurrogate s d z` cannot be omitted under Mathlib's even extension of
`Real.logb`. -/
private theorem exists_not_logSinrSurrogate_le_without_pos_witness :
    ∃ B s d z : ℝ, 0 ≤ B ∧ 0 ≤ s ∧ 0 < d ∧ 1 + quadMaxSurrogate s d z ≤ 0 ∧
      B * Real.logb 2 (1 + s / d) < logSinrSurrogate B s d z := by
  refine ⟨1, 1, 2, 3, zero_le_one, zero_le_one, by norm_num,
    by norm_num [quadMaxSurrogate_def], ?_⟩
  rw [logSinrSurrogate_def, one_mul, one_mul,
    show (1 : ℝ) + quadMaxSurrogate 1 2 3 = -11 by norm_num [quadMaxSurrogate_def],
    Real.logb_neg_eq_logb]
  exact Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)

end Witnesses

end Optimization
