module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.VectorMeasure.Operations

import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Exponentially Damped Alexiewicz and Discrepancy Norms on Finite Impulse Distributions

This module develops truncation-toward-zero rounding on `ℝ`, the exponentially damped causal kernel
`PaperLib.MeasureTheory.dampedKernel α d` (for damping parameter `α : ℝ≥0∞`, including the undamped
limit `α = 0` and the instantaneous limit `α = ⊤`), exponentially damped partial sums, the
exponentially damped Alexiewicz norm `PaperLib.MeasureTheory.alexiewiczNorm`, the normed real vector
space `PaperLib.MeasureTheory.AlexiewiczSpace α`, the two-sided exponentially damped discrepancy
norm `PaperLib.MeasureTheory.discrepancyNorm`, and the canonical signed-measure embedding
`PaperLib.MeasureTheory.finsuppDiracSignedMeasure` on finite impulse distributions `η : ℝ →₀ ℝ`.

## Main definitions

* `PaperLib.Real.truncZero`: rounding toward zero `x ↦ ⌊x⌋` for `x ≥ 0` and `-⌊-x⌋` for `x < 0`.
* `PaperLib.MeasureTheory.dampedKernel`: the causal exponential kernel `exp (-α d)` for `α ≠ ⊤`
  and `1_{d=0}` for `α = ⊤`.
* `PaperLib.MeasureTheory.dampedPartialSum`: the causal damped partial sum
  `∑ s ∈ η.support.filter (· ≤ t), η s * dampedKernel α (t - s)`.
* `PaperLib.MeasureTheory.maxAmp`, `PaperLib.MeasureTheory.alexiewiczNorm`,
  `PaperLib.MeasureTheory.AlexiewiczSpace`, `PaperLib.MeasureTheory.discrepancyNorm`:
  maximum impulse amplitude, exponentially damped Alexiewicz norm and normed space, and
  two-sided interval discrepancy norm on `ℝ →₀ ℝ`.
* `PaperLib.MeasureTheory.finsuppDiracSignedMeasure`: linear embedding into
  `MeasureTheory.SignedMeasure ℝ`.

## Main results

* `PaperLib.MeasureTheory.abs_dampedPartialSum_le_alexiewiczNorm`,
  `PaperLib.MeasureTheory.alexiewiczNorm_eq_sup_finset`,
  `PaperLib.MeasureTheory.alexiewiczNorm_mapDomain_add_sub_le`: global bound, finite-grid
  characterization, and time-lag estimate.
* `PaperLib.MeasureTheory.alexiewiczNorm_le_discrepancyNorm`,
  `PaperLib.MeasureTheory.discrepancyNorm_le_two_mul_alexiewiczNorm`: universal equivalence
  `‖η‖_{A,α} ≤ ‖η‖_{D,α} ≤ 2 ‖η‖_{A,α}` for all `α : ℝ≥0∞`.
* `PaperLib.MeasureTheory.finsuppDiracSignedMeasure_Iic`,
  `PaperLib.MeasureTheory.finsuppDiracSignedMeasure_injective`: injectivity and identification of
  `Iic t` evaluation with `dampedPartialSum 0 η t`.

## References

* Russell A. Gordon, *The Integrals of Lebesgue, Denjoy, Perron, and Henstock*,
  Graduate Studies in Mathematics, vol. 4, American Mathematical Society, 1994,
  DOI: 10.1090/gsm/004.
* Erik Talvila, *The regulated primitive integral*, Illinois Journal of Mathematics 53 (2009),
  no. 4, 1187–1219, DOI: 10.1215/ijm/1290435346.
* Bernhard A. Moser, Michael Lunglmayr, *Spiking Neural Networks in the Alexiewicz Topology: A
  New Perspective on Analysis and Error Bounds*, arXiv:2305.05772 (2023) (source licensed under
  CC BY 4.0).
-/

public section

open Finset Function Set
open scoped ENNReal NNReal

namespace PaperLib.Real

/-! ### Truncation toward zero on the real line -/

/-- Rounding toward zero on `ℝ`: `⌊x⌋` for `0 ≤ x` and `-⌊-x⌋` for `x < 0`. -/
noncomputable def truncZero (x : ℝ) : ℤ :=
  if 0 ≤ x then ⌊x⌋ else -⌊-x⌋

/-- Definitional unfolding of `PaperLib.Real.truncZero`. -/
theorem truncZero_def (x : ℝ) :
    truncZero x = if 0 ≤ x then ⌊x⌋ else -⌊-x⌋ := by rfl

/-- On nonnegative inputs, `PaperLib.Real.truncZero x` equals `⌊x⌋`. -/
theorem truncZero_of_nonneg {x : ℝ} (hx : 0 ≤ x) : truncZero x = ⌊x⌋ := by
  rw [truncZero_def, ite_eq_left hx]

/-- On nonpositive inputs, `PaperLib.Real.truncZero x` equals `-⌊-x⌋`. -/
theorem truncZero_of_nonpos {x : ℝ} (hx : x ≤ 0) : truncZero x = -⌊-x⌋ := by
  rcases eq_or_lt_of_le hx with rfl | hneg
  · simp [truncZero_of_nonneg le_rfl]
  · rw [truncZero_def, ite_eq_right (not_le.mpr hneg)]

/-- On negative inputs, `PaperLib.Real.truncZero x` equals `-⌊-x⌋`. -/
theorem truncZero_of_neg {x : ℝ} (hx : x < 0) : truncZero x = -⌊-x⌋ :=
  truncZero_of_nonpos hx.le

@[simp, grind =]
theorem truncZero_zero : truncZero 0 = 0 := by
  rw [truncZero_of_nonneg le_rfl, Int.floor_zero]

@[simp, grind =]
theorem truncZero_neg (x : ℝ) : truncZero (-x) = -truncZero x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [truncZero_of_neg hx, truncZero_of_nonneg (neg_nonneg.mpr hx.le), neg_neg]
  · simp
  · rw [truncZero_of_nonneg hx.le, truncZero_of_neg (neg_lt_zero.mpr hx), neg_neg]

@[simp, norm_cast, grind =]
theorem truncZero_intCast (n : ℤ) : truncZero (n : ℝ) = n := by
  rcases le_total 0 n with hn | hn
  · rw [truncZero_of_nonneg (by exact_mod_cast hn), Int.floor_intCast]
  · rw [truncZero_of_nonpos (by exact_mod_cast hn), ← Int.cast_neg, Int.floor_intCast, neg_neg]

@[simp, norm_cast, grind =]
theorem truncZero_natCast (n : ℕ) : truncZero (n : ℝ) = n := by
  rw [← Int.cast_natCast, truncZero_intCast]

/-- Sign factorization `truncZero x = (SignType.sign x : ℤ) * ⌊|x|⌋`. -/
theorem truncZero_eq_sign_mul_floor_abs (x : ℝ) :
    truncZero x = (SignType.sign x : ℤ) * ⌊|x|⌋ := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [truncZero_of_neg hx, sign_neg hx, abs_of_neg hx]; simp
  · simp
  · rw [truncZero_of_nonneg hx.le, sign_pos hx, abs_of_pos hx]; simp

/-- `PaperLib.Real.truncZero` is monotone on `ℝ`. -/
theorem monotone_truncZero : Monotone truncZero := by
  intro a b hab
  rcases le_total 0 a with ha | ha
  · rw [truncZero_of_nonneg ha, truncZero_of_nonneg (ha.trans hab)]
    exact Int.floor_mono hab
  · rcases le_total 0 b with hb | hb
    · rw [truncZero_of_nonpos ha, truncZero_of_nonneg hb]
      have h1 : 0 ≤ ⌊-a⌋ := Int.floor_nonneg.mpr (neg_nonneg.mpr ha)
      have h2 : 0 ≤ ⌊b⌋ := Int.floor_nonneg.mpr hb
      omega
    · rw [truncZero_of_nonpos ha, truncZero_of_nonpos hb]
      exact Int.neg_le_neg (Int.floor_mono (neg_le_neg hab))

/-- The remainder `x - (truncZero x : ℝ)` has absolute value strictly less than `1`. -/
theorem abs_sub_truncZero_lt_one (x : ℝ) : |x - (truncZero x : ℝ)| < 1 := by
  rcases le_total 0 x with hx | hx
  · rw [truncZero_of_nonneg hx, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
    linarith [Int.lt_floor_add_one x]
  · rw [truncZero_of_nonpos hx, Int.cast_neg, sub_neg_eq_add]
    have h1 : (⌊-x⌋ : ℝ) ≤ -x := Int.floor_le (-x)
    have h2 : -x < (⌊-x⌋ : ℝ) + 1 := Int.lt_floor_add_one (-x)
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- For nonnegative `x`, `x - (truncZero x : ℝ)` is nonnegative. -/
theorem sub_truncZero_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x - (truncZero x : ℝ) := by
  rw [truncZero_of_nonneg hx, sub_nonneg]
  exact Int.floor_le x

/-- For nonpositive `x`, `x - (truncZero x : ℝ)` is nonpositive. -/
theorem sub_truncZero_nonpos_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    x - (truncZero x : ℝ) ≤ 0 := by
  rw [truncZero_of_nonpos hx, Int.cast_neg, sub_neg_eq_add]
  linarith [Int.floor_le (-x)]

private lemma truncZero_add_one_le (a : ℝ) : truncZero (a + 1) ≤ truncZero a + 1 := by
  rcases lt_or_ge a 0 with ha | ha
  · rcases le_total 0 (a + 1) with ha1 | ha1
    · rw [truncZero_of_nonneg ha1, truncZero_of_neg ha]
      have h0 : 0 ≤ ⌊a + 1⌋ := Int.floor_nonneg.mpr ha1
      have h1 : ⌊a + 1⌋ < 1 := Int.floor_lt.mpr (by norm_num; linarith)
      have h2 : ⌊-a⌋ ≤ 1 := by
        rcases eq_or_lt_of_le (show -a ≤ 1 by linarith) with heq | hlt
        · rw [heq]; norm_num
        · exact (Int.floor_lt.mpr (by norm_num; exact hlt)).le
      omega
    · rw [truncZero_of_nonpos ha1, truncZero_of_neg ha,
        show -(a + 1) = -a - (1 : ℤ) by ring, Int.floor_sub_intCast]
      omega
  · rw [truncZero_of_nonneg ha, truncZero_of_nonneg (by linarith),
      ← Int.cast_one, Int.floor_add_intCast]

/-- Perturbing a real number by at most `1` changes `PaperLib.Real.truncZero` by at most `1`. -/
theorem abs_truncZero_add_sub_truncZero_le_one {a b : ℝ} (hb : |b| ≤ 1) :
    |truncZero (a + b) - truncZero a| ≤ 1 := by
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  have hup : truncZero (a + b) ≤ truncZero a + 1 :=
    (monotone_truncZero (by linarith)).trans (truncZero_add_one_le a)
  have hdn : truncZero a - 1 ≤ truncZero (a + b) := by
    have h := truncZero_add_one_le (-a)
    rw [truncZero_neg, show -a + 1 = -(a - 1) by ring, truncZero_neg] at h
    exact (by omega : truncZero a - 1 ≤ truncZero (a - 1)).trans (monotone_truncZero (by linarith))
  exact abs_le.mpr ⟨by omega, by omega⟩

/-- Clamping characterization `p + truncZero (x - p) = min ⌈x⌉ (max ⌊x⌋ p)`. -/
theorem int_add_truncZero_sub_eq_clamp (p : ℤ) (x : ℝ) :
    p + truncZero (x - p) = min ⌈x⌉ (max ⌊x⌋ p) := by
  rcases le_total (p : ℝ) x with hpx | hxp
  · rw [truncZero_of_nonneg (sub_nonneg.mpr hpx), Int.floor_sub_intCast]
    have hpf : p ≤ ⌊x⌋ := Int.le_floor.mpr hpx
    have hfc : ⌊x⌋ ≤ ⌈x⌉ := Int.floor_le_ceil x
    omega
  · rw [truncZero_of_nonpos (sub_nonpos.mpr hxp), neg_sub,
      show (p : ℝ) - x = -(x - (p : ℤ)) by ring, Int.floor_neg, neg_neg, Int.ceil_sub_intCast]
    have hfp : ⌊x⌋ ≤ p := by
      rcases eq_or_lt_of_le hxp with rfl | hlt
      · simp
      · exact (Int.floor_lt.mpr hlt).le
    have hcp : ⌈x⌉ ≤ p := Int.ceil_le.mpr hxp
    omega

/-- Remainder bound for quantization step `ϑ > 0` using `PaperLib.Real.truncZero`. -/
theorem abs_sub_truncZero_div_mul_lt {x ϑ : ℝ} (hϑ : 0 < ϑ) :
    |x - (truncZero (x / ϑ) : ℝ) * ϑ| < ϑ := by
  have hmul : x - (truncZero (x / ϑ) : ℝ) * ϑ = (x / ϑ - (truncZero (x / ϑ) : ℝ)) * ϑ := by
    field_simp [hϑ.ne']
  rw [hmul, abs_mul, abs_of_pos hϑ]
  simpa using mul_lt_mul_of_pos_right (abs_sub_truncZero_lt_one (x / ϑ)) hϑ

end PaperLib.Real

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

/-! ### Exponentially damped causal kernel -/

/-- Exponentially damped causal kernel `exp (-α.toReal * d)` for finite `α : ℝ≥0∞` and `1_{d=0}`
at `α = ⊤`. -/
noncomputable def dampedKernel (α : ℝ≥0∞) (d : ℝ) : ℝ :=
  if α = ⊤ then (if d = 0 then 1 else 0) else Real.exp (-(α.toReal * d))

/-- Definitional unfolding of `PaperLib.MeasureTheory.dampedKernel`. -/
theorem dampedKernel_def (α : ℝ≥0∞) (d : ℝ) :
    dampedKernel α d =
      if α = ⊤ then (if d = 0 then 1 else 0) else Real.exp (-(α.toReal * d)) := by rfl

@[simp, grind =]
theorem dampedKernel_zero_param (d : ℝ) : dampedKernel 0 d = 1 := by
  rw [dampedKernel_def, ite_eq_right ENNReal.zero_ne_top]
  simp

@[simp, grind =]
theorem dampedKernel_top (d : ℝ) : dampedKernel ⊤ d = if d = 0 then 1 else 0 := by
  rw [dampedKernel_def, ite_eq_left rfl]

/-- For finite damping parameter `α ≠ ⊤`, `dampedKernel α d = Real.exp (-(α.toReal * d))`. -/
theorem dampedKernel_of_ne_top {α : ℝ≥0∞} (hα : α ≠ ⊤) (d : ℝ) :
    dampedKernel α d = Real.exp (-(α.toReal * d)) := by
  rw [dampedKernel_def, ite_eq_right hα]

@[simp, grind =]
theorem dampedKernel_zero (α : ℝ≥0∞) : dampedKernel α 0 = 1 := by
  by_cases hα : α = ⊤
  · subst hα; simp
  · rw [dampedKernel_of_ne_top hα, mul_zero, neg_zero, Real.exp_zero]

/-- `PaperLib.MeasureTheory.dampedKernel` is everywhere nonnegative. -/
theorem dampedKernel_nonneg (α : ℝ≥0∞) (d : ℝ) : 0 ≤ dampedKernel α d := by
  by_cases hα : α = ⊤
  · subst hα; rw [dampedKernel_top]; split_ifs <;> norm_num
  · rw [dampedKernel_of_ne_top hα]; positivity

/-- For nonnegative lags `0 ≤ d`, `PaperLib.MeasureTheory.dampedKernel α d ≤ 1`. -/
theorem dampedKernel_le_one {α : ℝ≥0∞} {d : ℝ} (hd : 0 ≤ d) :
    dampedKernel α d ≤ 1 := by
  by_cases hα : α = ⊤
  · subst hα; rw [dampedKernel_top]; split_ifs <;> norm_num
  · rw [dampedKernel_of_ne_top hα, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg ENNReal.toReal_nonneg hd)

/-- Semigroup property of `PaperLib.MeasureTheory.dampedKernel` on nonnegative lags. -/
theorem dampedKernel_add (α : ℝ≥0∞) {d₁ d₂ : ℝ} (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) :
    dampedKernel α (d₁ + d₂) = dampedKernel α d₁ * dampedKernel α d₂ := by
  by_cases hα : α = ⊤
  · subst hα
    have hiff : d₁ + d₂ = 0 ↔ d₁ = 0 ∧ d₂ = 0 := add_eq_zero_iff_of_nonneg h₁ h₂
    by_cases h10 : d₁ = 0 <;> by_cases h20 : d₂ = 0 <;>
      simp [dampedKernel_top, hiff, h10, h20]
  · rw [dampedKernel_of_ne_top hα, dampedKernel_of_ne_top hα, dampedKernel_of_ne_top hα,
      ← Real.exp_add]
    congr 1; ring

/-- Time-scaling invariance of `PaperLib.MeasureTheory.dampedKernel` for finite parameters. -/
theorem dampedKernel_mul_of_ne_top {α β : ℝ≥0∞} (hα : α ≠ ⊤) (hβ : β ≠ ⊤) {c : ℝ}
    (hαβ : β.toReal * c = α.toReal) (d : ℝ) :
    dampedKernel β (c * d) = dampedKernel α d := by
  rw [dampedKernel_of_ne_top hβ, dampedKernel_of_ne_top hα, ← hαβ]
  congr 1; ring

/-- Time-scaling invariance of `PaperLib.MeasureTheory.dampedKernel` under positive scaling
`0 < c` and matched finiteness (`α = ⊤ ↔ β = ⊤`). -/
theorem dampedKernel_mul_pos {α β : ℝ≥0∞} {c : ℝ} (hc : 0 < c) (h_top : α = ⊤ ↔ β = ⊤)
    (hαβ : β.toReal * c = α.toReal) (d : ℝ) :
    dampedKernel β (c * d) = dampedKernel α d := by
  by_cases hα : α = ⊤
  · have hβ : β = ⊤ := h_top.mp hα
    subst hα hβ
    simp [dampedKernel_top, mul_eq_zero, hc.ne']
  · exact dampedKernel_mul_of_ne_top hα (mt h_top.mpr hα) hαβ d

/-! ### Exponentially damped partial sums -/

private lemma sum_filter_finsupp_eq_of_subset {M : Type*} [AddCommMonoid M]
    (η : ℝ →₀ ℝ) {S : Finset ℝ} (hS : η.support ⊆ S) (p : ℝ → Prop) [DecidablePred p]
    (g : ℝ → ℝ → M) (hg : ∀ u, g u 0 = 0) :
    ∑ u ∈ η.support.filter p, g u (η u) = ∑ u ∈ S.filter p, g u (η u) := by
  refine Finset.sum_subset (Finset.filter_subset_filter p hS) fun u hu hnu ↦ ?_
  have hnot : u ∉ η.support := fun hmem ↦
    hnu (Finset.mem_filter.mpr ⟨hmem, (Finset.mem_filter.mp hu).2⟩)
  rw [Finsupp.notMem_support_iff.mp hnot, hg u]

/-- Causal exponentially damped partial sum of `η : ℝ →₀ ℝ` at time `t : ℝ`. -/
noncomputable def dampedPartialSum (α : ℝ≥0∞) (η : ℝ →₀ ℝ) (t : ℝ) : ℝ :=
  ∑ s ∈ η.support.filter (· ≤ t), η s * dampedKernel α (t - s)

/-- Definitional unfolding of `PaperLib.MeasureTheory.dampedPartialSum`. -/
theorem dampedPartialSum_def (α : ℝ≥0∞) (η : ℝ →₀ ℝ) (t : ℝ) :
    dampedPartialSum α η t = ∑ s ∈ η.support.filter (· ≤ t), η s * dampedKernel α (t - s) := by
  rfl

@[simp, grind =]
theorem dampedPartialSum_zero (α : ℝ≥0∞) (t : ℝ) : dampedPartialSum α 0 t = 0 := by
  simp [dampedPartialSum]

/-- `PaperLib.MeasureTheory.dampedPartialSum` can be summed over any finite superset
`S ⊇ η.support`. -/
theorem dampedPartialSum_eq_sum_finset (α : ℝ≥0∞) {η : ℝ →₀ ℝ} {S : Finset ℝ}
    (hS : η.support ⊆ S) (t : ℝ) :
    dampedPartialSum α η t = ∑ s ∈ S.filter (· ≤ t), η s * dampedKernel α (t - s) :=
  sum_filter_finsupp_eq_of_subset η hS (· ≤ t) (fun s a ↦ a * dampedKernel α (t - s))
    (fun _ ↦ zero_mul _)

/-- Additivity of `PaperLib.MeasureTheory.dampedPartialSum` in the distribution. -/
theorem dampedPartialSum_add (α : ℝ≥0∞) (η₁ η₂ : ℝ →₀ ℝ) (t : ℝ) :
    dampedPartialSum α (η₁ + η₂) t = dampedPartialSum α η₁ t + dampedPartialSum α η₂ t := by
  rw [dampedPartialSum_eq_sum_finset α (Finsupp.support_add) t,
    dampedPartialSum_eq_sum_finset α Finset.subset_union_left t,
    dampedPartialSum_eq_sum_finset α Finset.subset_union_right t, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [add_apply, add_mul]

/-- Negation of `PaperLib.MeasureTheory.dampedPartialSum` in the distribution. -/
theorem dampedPartialSum_neg (α : ℝ≥0∞) (η : ℝ →₀ ℝ) (t : ℝ) :
    dampedPartialSum α (-η) t = -dampedPartialSum α η t := by
  rw [dampedPartialSum_eq_sum_finset α (Finsupp.support_neg _).subset t, dampedPartialSum_def,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [neg_apply, neg_mul]

/-- Subtraction of `PaperLib.MeasureTheory.dampedPartialSum` in the distribution. -/
theorem dampedPartialSum_sub (α : ℝ≥0∞) (η₁ η₂ : ℝ →₀ ℝ) (t : ℝ) :
    dampedPartialSum α (η₁ - η₂) t = dampedPartialSum α η₁ t - dampedPartialSum α η₂ t := by
  rw [sub_eq_add_neg, dampedPartialSum_add, dampedPartialSum_neg, sub_eq_add_neg]

/-- Real scalar homogeneity of `PaperLib.MeasureTheory.dampedPartialSum`. -/
theorem dampedPartialSum_smul (α : ℝ≥0∞) (c : ℝ) (η : ℝ →₀ ℝ) (t : ℝ) :
    dampedPartialSum α (c • η) t = c * dampedPartialSum α η t := by
  rw [dampedPartialSum_eq_sum_finset α Finsupp.support_smul t, dampedPartialSum_def,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [smul_apply, smul_eq_mul, mul_assoc]

@[simp, grind =]
theorem dampedPartialSum_single (α : ℝ≥0∞) (s a t : ℝ) :
    dampedPartialSum α (Finsupp.single s a) t =
      if s ≤ t then a * dampedKernel α (t - s) else 0 := by
  rw [dampedPartialSum_eq_sum_finset α Finsupp.support_single_subset t]
  split_ifs with hst <;> simp [Finset.filter_singleton, hst]

/-- At `α = 0`, `PaperLib.MeasureTheory.dampedPartialSum` reduces to the unweighted
cumulative sum. -/
theorem dampedPartialSum_zero_param (η : ℝ →₀ ℝ) (t : ℝ) :
    dampedPartialSum 0 η t = ∑ s ∈ η.support.filter (· ≤ t), η s := by
  rw [dampedPartialSum_def]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [dampedKernel_zero_param, mul_one]

@[simp, grind =]
theorem dampedPartialSum_top_param (η : ℝ →₀ ℝ) (t : ℝ) :
    dampedPartialSum ⊤ η t = η t := by
  rw [dampedPartialSum_def]
  by_cases ht : t ∈ η.support
  · have hsingle :
        ∑ s ∈ η.support.filter (· ≤ t), η s * dampedKernel ⊤ (t - s) =
          η t * dampedKernel ⊤ (t - t) :=
      Finset.sum_eq_single t
        (fun s _ hne ↦ by rw [dampedKernel_top, ite_eq_right (sub_ne_zero.mpr hne.symm), mul_zero])
        (fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr ⟨ht, le_rfl⟩)))
    rw [hsingle, sub_self, dampedKernel_zero, mul_one]
  · have hzero : ∑ s ∈ η.support.filter (· ≤ t), η s * dampedKernel ⊤ (t - s) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by
        have hne : t - s ≠ 0 := sub_ne_zero.mpr fun h ↦ ht (h ▸ (Finset.mem_filter.mp hs).1)
        rw [dampedKernel_top, ite_eq_right hne, mul_zero]
    rw [hzero, Finsupp.notMem_support_iff.mp ht]

/-- General causal recurrence for `PaperLib.MeasureTheory.dampedPartialSum` between `s ≤ t`. -/
theorem dampedPartialSum_rec (α : ℝ≥0∞) (η : ℝ →₀ ℝ) {s t : ℝ} (hst : s ≤ t) :
    dampedPartialSum α η t =
      dampedKernel α (t - s) * dampedPartialSum α η s +
        ∑ u ∈ η.support.filter (fun u ↦ s < u ∧ u ≤ t), η u * dampedKernel α (t - u) := by
  classical
  have hpart :
      η.support.filter (· ≤ t) =
        η.support.filter (· ≤ s) ∪ η.support.filter (fun u ↦ s < u ∧ u ≤ t) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_union]
    exact ⟨fun ⟨hu, hut⟩ ↦ (le_or_gt u s).elim (fun h ↦ Or.inl ⟨hu, h⟩)
      (fun h ↦ Or.inr ⟨hu, h, hut⟩),
      fun h ↦ h.elim (fun ⟨hu, hus⟩ ↦ ⟨hu, hus.trans hst⟩) (fun ⟨hu, _, hut⟩ ↦ ⟨hu, hut⟩)⟩
  have hdisj :
      Disjoint (η.support.filter (· ≤ s)) (η.support.filter (fun u ↦ s < u ∧ u ≤ t)) :=
    Finset.disjoint_left.mpr fun u hu1 hu2 ↦
      not_lt_of_ge (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hu2).2.1
  rw [dampedPartialSum_def, hpart, Finset.sum_union hdisj, dampedPartialSum_def, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hus : u ≤ s := (Finset.mem_filter.mp hu).2
  rw [show t - u = (t - s) + (s - u) by ring,
    dampedKernel_add α (sub_nonneg.mpr hst) (sub_nonneg.mpr hus)]
  ring

/-- Decay formula on intervals `(s, t]` free of support points of `η`. -/
theorem dampedPartialSum_eq_mul_of_disjoint (α : ℝ≥0∞) (η : ℝ →₀ ℝ) {s t : ℝ} (hst : s ≤ t)
    (hdisj : ∀ u ∈ η.support, u ≤ s ∨ t < u) :
    dampedPartialSum α η t = dampedKernel α (t - s) * dampedPartialSum α η s := by
  rw [dampedPartialSum_rec α η hst]
  have hempty : η.support.filter (fun u ↦ s < u ∧ u ≤ t) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun u hu h ↦
      (hdisj u hu).elim (fun h1 ↦ not_lt_of_ge h1 h.1) (fun h2 ↦ not_le_of_gt h2 h.2)
  rw [hempty, Finset.sum_empty, add_zero]

/-- One-step recurrence between `s < t` with no support points strictly between `s` and `t`. -/
theorem dampedPartialSum_step (α : ℝ≥0∞) (η : ℝ →₀ ℝ) {s t : ℝ} (hst : s < t)
    (hno : ∀ u ∈ η.support, u ≤ s ∨ t ≤ u) :
    dampedPartialSum α η t = dampedKernel α (t - s) * dampedPartialSum α η s + η t := by
  rw [dampedPartialSum_rec α η hst.le]
  congr 1
  by_cases ht : t ∈ η.support
  · have hfilt : η.support.filter (fun u ↦ s < u ∧ u ≤ t) = {t} := by
      ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hu, hsu, hut⟩ ↦ (hno u hu).elim (fun h ↦ False.elim (not_lt_of_ge h hsu))
        (le_antisymm hut), fun h ↦ ⟨h ▸ ht, h ▸ hst, h.le⟩⟩
    rw [hfilt, Finset.sum_singleton, sub_self, dampedKernel_zero, mul_one]
  · have hfilt : η.support.filter (fun u ↦ s < u ∧ u ≤ t) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun u hu ⟨hsu, hut⟩ ↦
        (hno u hu).elim (fun h ↦ not_lt_of_ge h hsu) (fun h ↦ ht (le_antisymm hut h ▸ hu))
    rw [hfilt, Finset.sum_empty, Finsupp.notMem_support_iff.mp ht]

/-- One-step recurrence between consecutive sorted points of any finite superset `S ⊇ η.support`. -/
theorem dampedPartialSum_orderEmbOfFin_succ (α : ℝ≥0∞) {η : ℝ →₀ ℝ} {S : Finset ℝ}
    (hS : η.support ⊆ S) {n : ℕ} (hn : S.card = n) {i : ℕ} (hi : i + 1 < n) :
    dampedPartialSum α η (S.orderEmbOfFin hn ⟨i + 1, hi⟩) =
      dampedKernel α
          (S.orderEmbOfFin hn ⟨i + 1, hi⟩ - S.orderEmbOfFin hn ⟨i, Nat.lt_of_succ_lt hi⟩) *
        dampedPartialSum α η (S.orderEmbOfFin hn ⟨i, Nat.lt_of_succ_lt hi⟩) +
        η (S.orderEmbOfFin hn ⟨i + 1, hi⟩) := by
  let e := S.orderEmbOfFin hn
  have hi0 : i < n := Nat.lt_of_succ_lt hi
  refine dampedPartialSum_step α η (e.strictMono (Nat.lt_succ_self i)) fun u hu ↦ ?_
  have huS : u ∈ (S : Set ℝ) := hS hu
  rw [← Finset.range_orderEmbOfFin S hn] at huS
  obtain ⟨j, rfl⟩ := huS
  exact (le_or_gt j.val i).imp (fun h ↦ e.monotone h) (fun h ↦ e.monotone (Nat.succ_le_of_lt h))

/-- Translation invariance of `PaperLib.MeasureTheory.dampedPartialSum`. -/
theorem dampedPartialSum_mapDomain_add (α : ℝ≥0∞) (η : ℝ →₀ ℝ) (Δt t : ℝ) :
    dampedPartialSum α (η.mapDomain (· + Δt)) (t + Δt) = dampedPartialSum α η t := by
  have hinj : Function.Injective (fun s : ℝ ↦ s + Δt) := add_left_injective Δt
  rw [dampedPartialSum_def, dampedPartialSum_def, Finsupp.mapDomain_support_of_injective hinj]
  refine Finset.sum_bij (fun u _ ↦ u - Δt)
    (fun u hu ↦ by
      rcases Finset.mem_filter.mp hu with ⟨hu_img, hut⟩
      rcases Finset.mem_image.mp hu_img with ⟨s, hs, rfl⟩
      exact Finset.mem_filter.mpr ⟨by simpa using hs, by linarith⟩)
    (fun _ _ _ _ h ↦ by linarith)
    (fun s hs ↦ by
      rcases Finset.mem_filter.mp hs with ⟨hs_mem, hst⟩
      exact ⟨s + Δt, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hs_mem, by linarith⟩,
        by ring⟩)
    (fun u hu ↦ by
      rcases Finset.mem_filter.mp hu with ⟨hu_img, _⟩
      rcases Finset.mem_image.mp hu_img with ⟨s, _, rfl⟩
      rw [add_sub_cancel_right, Finsupp.mapDomain_apply_of_injective hinj,
        add_sub_add_right_eq_sub])

/-- Positive time-scaling identity for `PaperLib.MeasureTheory.dampedPartialSum`. -/
theorem dampedPartialSum_mapDomain_mul {α β : ℝ≥0∞} {c : ℝ} (hc : 0 < c)
    (h_top : α = ⊤ ↔ β = ⊤) (hαβ : β.toReal * c = α.toReal) (η : ℝ →₀ ℝ) (t : ℝ) :
    dampedPartialSum β (η.mapDomain (c * ·)) (c * t) = dampedPartialSum α η t := by
  have hinj : Function.Injective (fun s : ℝ ↦ c * s) := mul_right_injective₀ hc.ne'
  rw [dampedPartialSum_def, dampedPartialSum_def, Finsupp.mapDomain_support_of_injective hinj]
  refine Finset.sum_bij (fun u _ ↦ u / c)
    (fun u hu ↦ by
      rcases Finset.mem_filter.mp hu with ⟨hu_img, hut⟩
      rcases Finset.mem_image.mp hu_img with ⟨s, hs, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨by simpa [hc.ne'] using hs, by simpa [hc.ne'] using (mul_le_mul_iff_right₀ hc).mp hut⟩)
    (fun _ _ _ _ h ↦ (div_left_inj₀ hc.ne').mp h)
    (fun s hs ↦ by
      rcases Finset.mem_filter.mp hs with ⟨hs_mem, hst⟩
      exact ⟨c * s, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hs_mem,
        (mul_le_mul_iff_right₀ hc).mpr hst⟩, by field_simp [hc.ne']⟩)
    (fun u hu ↦ by
      rcases Finset.mem_filter.mp hu with ⟨hu_img, _⟩
      rcases Finset.mem_image.mp hu_img with ⟨s, _, rfl⟩
      rw [show c * s / c = s by field_simp [hc.ne'], Finsupp.mapDomain_apply_of_injective hinj,
        ← mul_sub, dampedKernel_mul_pos hc h_top hαβ])

/-! ### Maximum amplitude and exponentially damped Alexiewicz norm -/

private lemma norm_smul_eq_of_le {f : (ℝ →₀ ℝ) → ℝ} (h0 : f 0 = 0)
    (hle : ∀ c η, f (c • η) ≤ |c| * f η) (c : ℝ) (η : ℝ →₀ ℝ) :
    f (c • η) = |c| * f η := by
  by_cases hc : c = 0
  · subst hc; simp [h0]
  · refine le_antisymm (hle c η) ?_
    have hinv := hle c⁻¹ (c • η)
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at hinv
    have hmul := mul_le_mul_of_nonneg_left hinv (abs_nonneg c)
    rw [← mul_assoc, ← abs_mul, mul_inv_cancel₀ hc, abs_one, one_mul] at hmul
    exact hmul

/-- Maximum impulse amplitude `max_{t ∈ η.support} |η t|` (or `0` when `η = 0`). -/
noncomputable def maxAmp (η : ℝ →₀ ℝ) : ℝ :=
  if h : η.support.Nonempty then
    (η.support.image fun t ↦ |η t|).max' (h.image _)
  else 0

/-- Definitional unfolding of `PaperLib.MeasureTheory.maxAmp`. -/
theorem maxAmp_def (η : ℝ →₀ ℝ) :
    maxAmp η =
      if h : η.support.Nonempty then
        (η.support.image fun t ↦ |η t|).max' (h.image _)
      else 0 := by rfl

@[simp, grind =]
theorem maxAmp_zero : maxAmp 0 = 0 := by
  simp [maxAmp]

@[simp, grind =]
theorem maxAmp_single (t a : ℝ) : maxAmp (Finsupp.single t a) = |a| := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hsupp : (Finsupp.single t a).support = {t} := Finsupp.support_single t ha
    rw [maxAmp_def]
    split_ifs with hne
    · simp [hsupp]
    · exact False.elim (hne ⟨t, hsupp ▸ Finset.mem_singleton_self t⟩)

/-- `PaperLib.MeasureTheory.maxAmp` is nonnegative. -/
theorem maxAmp_nonneg (η : ℝ →₀ ℝ) : 0 ≤ maxAmp η := by
  rw [maxAmp_def]
  split_ifs with h
  · obtain ⟨t, ht⟩ := h
    exact (abs_nonneg (η t)).trans (Finset.le_max' _ _ (Finset.mem_image_of_mem (fun s ↦ |η s|) ht))
  · exact le_rfl

/-- Pointwise absolute values are bounded by `PaperLib.MeasureTheory.maxAmp`. -/
theorem abs_apply_le_maxAmp (η : ℝ →₀ ℝ) (t : ℝ) : |η t| ≤ maxAmp η := by
  by_cases ht : t ∈ η.support
  · rw [maxAmp_def]
    split_ifs with hne
    · exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun s ↦ |η s|) ht)
    · exact False.elim (hne ⟨t, ht⟩)
  · rw [Finsupp.notMem_support_iff.mp ht, abs_zero]
    exact maxAmp_nonneg η

/-- Characterization of `maxAmp η ≤ r`. -/
theorem maxAmp_le_iff {η : ℝ →₀ ℝ} {r : ℝ} :
    maxAmp η ≤ r ↔ ∀ t : ℝ, |η t| ≤ r := by
  refine ⟨fun h t ↦ (abs_apply_le_maxAmp η t).trans h, fun h ↦ ?_⟩
  rw [maxAmp_def]
  split_ifs with hne
  · rw [Finset.max'_le_iff]
    rintro y hy; rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩; exact h t
  · exact (abs_nonneg (η 0)).trans (h 0)

@[simp, grind =]
theorem maxAmp_eq_zero {η : ℝ →₀ ℝ} : maxAmp η = 0 ↔ η = 0 :=
  ⟨fun h ↦ Finsupp.ext fun t ↦ abs_nonpos_iff.mp ((abs_apply_le_maxAmp η t).trans h.le),
    fun h ↦ h ▸ maxAmp_zero⟩

@[simp, grind =]
theorem maxAmp_neg (η : ℝ →₀ ℝ) : maxAmp (-η) = maxAmp η :=
  le_antisymm (maxAmp_le_iff.mpr fun t ↦ by simpa [neg_apply] using abs_apply_le_maxAmp η t)
    (maxAmp_le_iff.mpr fun t ↦ by simpa [neg_apply] using abs_apply_le_maxAmp (-η) t)

/-- Scalar homogeneity of `PaperLib.MeasureTheory.maxAmp`. -/
theorem maxAmp_smul (c : ℝ) (η : ℝ →₀ ℝ) : maxAmp (c • η) = |c| * maxAmp η :=
  norm_smul_eq_of_le maxAmp_zero
    (fun k μ ↦ maxAmp_le_iff.mpr fun t ↦ by
      rw [smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_apply_le_maxAmp μ t) (abs_nonneg k))
    c η

/-- Subadditivity of `PaperLib.MeasureTheory.maxAmp`. -/
theorem maxAmp_add_le (η₁ η₂ : ℝ →₀ ℝ) : maxAmp (η₁ + η₂) ≤ maxAmp η₁ + maxAmp η₂ :=
  maxAmp_le_iff.mpr fun t ↦ by
    rw [add_apply]
    exact (abs_add_le _ _).trans (add_le_add (abs_apply_le_maxAmp η₁ t) (abs_apply_le_maxAmp η₂ t))

/-- Exponentially damped Alexiewicz norm of `η : ℝ →₀ ℝ` with damping parameter `α : ℝ≥0∞`,
defined as `max_{t ∈ η.support} |dampedPartialSum α η t|` (or `0` when `η = 0`). -/
noncomputable def alexiewiczNorm (α : ℝ≥0∞) (η : ℝ →₀ ℝ) : ℝ :=
  if h : η.support.Nonempty then
    (η.support.image fun t ↦ |dampedPartialSum α η t|).max' (h.image _)
  else 0

/-- Definitional unfolding of `PaperLib.MeasureTheory.alexiewiczNorm`. -/
theorem alexiewiczNorm_def (α : ℝ≥0∞) (η : ℝ →₀ ℝ) :
    alexiewiczNorm α η =
      if h : η.support.Nonempty then
        (η.support.image fun t ↦ |dampedPartialSum α η t|).max' (h.image _)
      else 0 := by rfl

@[simp, grind =]
theorem alexiewiczNorm_zero (α : ℝ≥0∞) : alexiewiczNorm α 0 = 0 := by
  simp [alexiewiczNorm]

@[simp, grind =]
theorem alexiewiczNorm_single (α : ℝ≥0∞) (t a : ℝ) :
    alexiewiczNorm α (Finsupp.single t a) = |a| := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hsupp : (Finsupp.single t a).support = {t} := Finsupp.support_single t ha
    rw [alexiewiczNorm_def]
    split_ifs with hne
    · simp [hsupp]
    · exact False.elim (hne ⟨t, hsupp ▸ Finset.mem_singleton_self t⟩)

/-- `PaperLib.MeasureTheory.alexiewiczNorm` is nonnegative. -/
theorem alexiewiczNorm_nonneg (α : ℝ≥0∞) (η : ℝ →₀ ℝ) : 0 ≤ alexiewiczNorm α η := by
  rw [alexiewiczNorm_def]
  split_ifs with h
  · obtain ⟨t, ht⟩ := h
    exact (abs_nonneg _).trans
      (Finset.le_max' _ _ (Finset.mem_image_of_mem (fun s ↦ |dampedPartialSum α η s|) ht))
  · exact le_rfl

/-- Global pointwise bound `|dampedPartialSum α η t| ≤ alexiewiczNorm α η` valid for all `t : ℝ`,
including points outside `η.support`. -/
theorem abs_dampedPartialSum_le_alexiewiczNorm (α : ℝ≥0∞) (η : ℝ →₀ ℝ) (t : ℝ) :
    |dampedPartialSum α η t| ≤ alexiewiczNorm α η := by
  by_cases hfilt : (η.support.filter (· ≤ t)).Nonempty
  · let s₀ := (η.support.filter (· ≤ t)).max' hfilt
    have hs₀_mem : s₀ ∈ η.support.filter (· ≤ t) := Finset.max'_mem _ hfilt
    have hs₀_supp : s₀ ∈ η.support := (Finset.mem_filter.mp hs₀_mem).1
    have hs₀_le : s₀ ≤ t := (Finset.mem_filter.mp hs₀_mem).2
    have hdisj : ∀ u ∈ η.support, u ≤ s₀ ∨ t < u := fun u hu ↦
      (le_or_gt u t).imp (fun hut ↦ Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hu, hut⟩)) id
    rw [dampedPartialSum_eq_mul_of_disjoint α η hs₀_le hdisj, abs_mul,
      abs_of_nonneg (dampedKernel_nonneg α (t - s₀))]
    have hs₀_norm : |dampedPartialSum α η s₀| ≤ alexiewiczNorm α η := by
      rw [alexiewiczNorm_def]
      split_ifs with hne
      · exact Finset.le_max' _ _
          (Finset.mem_image_of_mem (fun s ↦ |dampedPartialSum α η s|) hs₀_supp)
      · exact False.elim (hne ⟨s₀, hs₀_supp⟩)
    calc
      dampedKernel α (t - s₀) * |dampedPartialSum α η s₀|
        ≤ 1 * |dampedPartialSum α η s₀| :=
          mul_le_mul_of_nonneg_right (dampedKernel_le_one (sub_nonneg.mpr hs₀_le)) (abs_nonneg _)
      _ = |dampedPartialSum α η s₀| := one_mul _
      _ ≤ alexiewiczNorm α η := hs₀_norm
  · have hempty : η.support.filter (· ≤ t) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hfilt
    rw [dampedPartialSum_def, hempty, Finset.sum_empty, abs_zero]
    exact alexiewiczNorm_nonneg α η

/-- Upper-bound characterization of `PaperLib.MeasureTheory.alexiewiczNorm`. -/
theorem alexiewiczNorm_le_iff {α : ℝ≥0∞} {η : ℝ →₀ ℝ} {r : ℝ} :
    alexiewiczNorm α η ≤ r ↔ ∀ t : ℝ, |dampedPartialSum α η t| ≤ r := by
  refine ⟨fun h t ↦ (abs_dampedPartialSum_le_alexiewiczNorm α η t).trans h, fun h ↦ ?_⟩
  rw [alexiewiczNorm_def]
  split_ifs with hne
  · rw [Finset.max'_le_iff]
    rintro y hy; rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩; exact h t
  · exact (abs_nonneg _).trans (h 0)

/-- Strict upper-bound characterization of `PaperLib.MeasureTheory.alexiewiczNorm`. -/
theorem alexiewiczNorm_lt_iff {α : ℝ≥0∞} {η : ℝ →₀ ℝ} {r : ℝ} :
    alexiewiczNorm α η < r ↔ ∀ t : ℝ, |dampedPartialSum α η t| < r := by
  refine ⟨fun h t ↦ (abs_dampedPartialSum_le_alexiewiczNorm α η t).trans_lt h, fun h ↦ ?_⟩
  rw [alexiewiczNorm_def]
  split_ifs with hne
  · rw [Finset.max'_lt_iff]
    rintro y hy; rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩; exact h t
  · exact (abs_nonneg _).trans_lt (h 0)

/-- `PaperLib.MeasureTheory.alexiewiczNorm` equals the maximum over any nonempty finite superset
`S ⊇ η.support`. -/
theorem alexiewiczNorm_eq_sup_finset (α : ℝ≥0∞) {η : ℝ →₀ ℝ} {S : Finset ℝ}
    (hS : η.support ⊆ S) (hSne : S.Nonempty) :
    alexiewiczNorm α η = (S.image fun t ↦ |dampedPartialSum α η t|).max' (hSne.image _) := by
  refine le_antisymm ?_ ?_
  · rw [alexiewiczNorm_def]
    split_ifs with hne
    · rw [Finset.max'_le_iff]
      rintro y hy; rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
      exact Finset.le_max' _ _
        (Finset.mem_image_of_mem (fun s ↦ |dampedPartialSum α η s|) (hS ht))
    · obtain ⟨t, ht⟩ := hSne
      exact (abs_nonneg _).trans
        (Finset.le_max' _ _ (Finset.mem_image_of_mem (fun s ↦ |dampedPartialSum α η s|) ht))
  · rw [Finset.max'_le_iff]
    rintro y hy; rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
    exact abs_dampedPartialSum_le_alexiewiczNorm α η t

/-- Supremum characterization `alexiewiczNorm α η = ⨆ t : ℝ, |dampedPartialSum α η t|`. -/
theorem alexiewiczNorm_eq_iSup (α : ℝ≥0∞) (η : ℝ →₀ ℝ) :
    alexiewiczNorm α η = ⨆ t : ℝ, |dampedPartialSum α η t| := by
  have hbdd : BddAbove (Set.range fun t : ℝ ↦ |dampedPartialSum α η t|) :=
    ⟨alexiewiczNorm α η, by rintro _ ⟨t, rfl⟩; exact abs_dampedPartialSum_le_alexiewiczNorm α η t⟩
  refine le_antisymm ?_ (ciSup_le fun t ↦ abs_dampedPartialSum_le_alexiewiczNorm α η t)
  rw [alexiewiczNorm_def]
  split_ifs with hne
  · rw [Finset.max'_le_iff]
    rintro y hy; rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩; exact le_ciSup hbdd t
  · exact (abs_nonneg _).trans (le_ciSup hbdd 0)

@[simp, grind =]
theorem alexiewiczNorm_eq_zero {α : ℝ≥0∞} {η : ℝ →₀ ℝ} :
    alexiewiczNorm α η = 0 ↔ η = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ alexiewiczNorm_zero α⟩
  by_contra hne
  have hsupp : η.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  let t₀ := η.support.min' hsupp
  have ht₀_mem : t₀ ∈ η.support := η.support.min'_mem hsupp
  have hfilt : η.support.filter (· ≤ t₀) = {t₀} := by
    ext s; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hs, hst⟩ ↦ le_antisymm hst (η.support.min'_le s hs), fun hs ↦ ⟨hs ▸ ht₀_mem, hs.le⟩⟩
  have hval : dampedPartialSum α η t₀ = η t₀ := by
    rw [dampedPartialSum_def, hfilt, Finset.sum_singleton, sub_self, dampedKernel_zero, mul_one]
  have hzero : |dampedPartialSum α η t₀| ≤ 0 :=
    (abs_dampedPartialSum_le_alexiewiczNorm α η t₀).trans h.le
  rw [hval, abs_nonpos_iff] at hzero
  exact (Finsupp.mem_support_iff.mp ht₀_mem) hzero

@[simp, grind =]
theorem alexiewiczNorm_neg (α : ℝ≥0∞) (η : ℝ →₀ ℝ) :
    alexiewiczNorm α (-η) = alexiewiczNorm α η :=
  le_antisymm
    (alexiewiczNorm_le_iff.mpr fun t ↦ by
      rw [dampedPartialSum_neg, abs_neg]; exact abs_dampedPartialSum_le_alexiewiczNorm α η t)
    (alexiewiczNorm_le_iff.mpr fun t ↦ by
      rw [← abs_neg, ← dampedPartialSum_neg]; exact abs_dampedPartialSum_le_alexiewiczNorm α (-η) t)

/-- Scalar homogeneity of `PaperLib.MeasureTheory.alexiewiczNorm`. -/
theorem alexiewiczNorm_smul (α : ℝ≥0∞) (c : ℝ) (η : ℝ →₀ ℝ) :
    alexiewiczNorm α (c • η) = |c| * alexiewiczNorm α η :=
  norm_smul_eq_of_le (alexiewiczNorm_zero α)
    (fun k μ ↦ alexiewiczNorm_le_iff.mpr fun t ↦ by
      rw [dampedPartialSum_smul, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_dampedPartialSum_le_alexiewiczNorm α μ t) (abs_nonneg k))
    c η

/-- Triangle inequality for `PaperLib.MeasureTheory.alexiewiczNorm`. -/
theorem alexiewiczNorm_add_le (α : ℝ≥0∞) (η₁ η₂ : ℝ →₀ ℝ) :
    alexiewiczNorm α (η₁ + η₂) ≤ alexiewiczNorm α η₁ + alexiewiczNorm α η₂ :=
  alexiewiczNorm_le_iff.mpr fun t ↦ by
    rw [dampedPartialSum_add]
    exact (abs_add_le _ _).trans
      (add_le_add (abs_dampedPartialSum_le_alexiewiczNorm α η₁ t)
        (abs_dampedPartialSum_le_alexiewiczNorm α η₂ t))

/-- Symmetry of the `PaperLib.MeasureTheory.alexiewiczNorm` distance. -/
theorem alexiewiczNorm_sub_comm (α : ℝ≥0∞) (η₁ η₂ : ℝ →₀ ℝ) :
    alexiewiczNorm α (η₁ - η₂) = alexiewiczNorm α (η₂ - η₁) := by
  rw [← neg_sub η₁ η₂, alexiewiczNorm_neg]

/-- Translation invariance of `PaperLib.MeasureTheory.alexiewiczNorm`. -/
theorem alexiewiczNorm_mapDomain_add (α : ℝ≥0∞) (η : ℝ →₀ ℝ) (Δt : ℝ) :
    alexiewiczNorm α (η.mapDomain (· + Δt)) = alexiewiczNorm α η := by
  refine le_antisymm (alexiewiczNorm_le_iff.mpr fun t ↦ ?_) (alexiewiczNorm_le_iff.mpr fun t ↦ ?_)
  · rw [show t = (t - Δt) + Δt by ring, dampedPartialSum_mapDomain_add]
    exact abs_dampedPartialSum_le_alexiewiczNorm α η (t - Δt)
  · rw [← dampedPartialSum_mapDomain_add α η Δt t]
    exact abs_dampedPartialSum_le_alexiewiczNorm α (η.mapDomain (· + Δt)) (t + Δt)

/-- Positive time-scaling invariance of `PaperLib.MeasureTheory.alexiewiczNorm` for finite damping
parameters. -/
theorem alexiewiczNorm_mapDomain_mul {α β : ℝ≥0∞} (hα : α ≠ ⊤) (hβ : β ≠ ⊤) {c : ℝ}
    (hc : 0 < c) (hαβ : β.toReal * c = α.toReal) (η : ℝ →₀ ℝ) :
    alexiewiczNorm β (η.mapDomain (c * ·)) = alexiewiczNorm α η := by
  have htop : α = ⊤ ↔ β = ⊤ := iff_of_false hα hβ
  refine le_antisymm (alexiewiczNorm_le_iff.mpr fun t ↦ ?_) (alexiewiczNorm_le_iff.mpr fun t ↦ ?_)
  · rw [show t = c * (t / c) by field_simp [hc.ne'], dampedPartialSum_mapDomain_mul hc htop hαβ]
    exact abs_dampedPartialSum_le_alexiewiczNorm α η (t / c)
  · rw [← dampedPartialSum_mapDomain_mul hc htop hαβ η t]
    exact abs_dampedPartialSum_le_alexiewiczNorm β (η.mapDomain (c * ·)) (c * t)

/-- Time-lag stability estimate in `PaperLib.MeasureTheory.alexiewiczNorm` when the lag `Δt`
is smaller than the minimum inter-impulse spacing of `η`. -/
theorem alexiewiczNorm_mapDomain_add_sub_le {α : ℝ≥0∞} (hα : α ≠ ⊤) {η : ℝ →₀ ℝ} {Δt : ℝ}
    (hΔt : 0 ≤ Δt) (hgap : ∀ s ∈ η.support, ∀ t ∈ η.support, s < t → Δt < t - s) :
    alexiewiczNorm α (η.mapDomain (· + Δt) - η) ≤
      maxAmp η + (Real.exp (α.toReal * Δt) - 1) * (alexiewiczNorm α η + maxAmp η) := by
  refine alexiewiczNorm_le_iff.mpr fun t ↦ ?_
  have hdiff :
      dampedPartialSum α (η.mapDomain (· + Δt) - η) t =
        dampedPartialSum α η (t - Δt) - dampedPartialSum α η t := by
    rw [dampedPartialSum_sub]
    nth_rw 1 [show t = (t - Δt) + Δt by ring, dampedPartialSum_mapDomain_add]
  have hrec := dampedPartialSum_rec α η (s := t - Δt) (t := t) (by linarith)
  rw [sub_sub_cancel] at hrec
  let A := η.support.filter (fun u ↦ t - Δt < u ∧ u ≤ t)
  let R := ∑ u ∈ A, η u * dampedKernel α (t - u)
  have hR : |R| ≤ maxAmp η := by
    by_cases hA : A.Nonempty
    · obtain ⟨u₀, hu₀⟩ := hA
      have huniq : ∀ u ∈ A, u = u₀ := fun u hu ↦ by
        rcases lt_trichotomy u u₀ with hlt | heq | hgt
        · exfalso
          have h1 := hgap u (Finset.mem_filter.mp hu).1 u₀ (Finset.mem_filter.mp hu₀).1 hlt
          linarith [(Finset.mem_filter.mp hu).2.1, (Finset.mem_filter.mp hu₀).2.2]
        · exact heq
        · exfalso
          have h1 := hgap u₀ (Finset.mem_filter.mp hu₀).1 u (Finset.mem_filter.mp hu).1 hgt
          linarith [(Finset.mem_filter.mp hu₀).2.1, (Finset.mem_filter.mp hu).2.2]
      have hsing : A = {u₀} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hu₀, huniq⟩
      have htu₀ : 0 ≤ t - u₀ := sub_nonneg.mpr (Finset.mem_filter.mp hu₀).2.2
      dsimp only [R]
      rw [hsing, Finset.sum_singleton, abs_mul, abs_of_nonneg (dampedKernel_nonneg α (t - u₀))]
      calc
        |η u₀| * dampedKernel α (t - u₀) ≤ maxAmp η * 1 :=
          mul_le_mul (abs_apply_le_maxAmp η u₀) (dampedKernel_le_one htu₀)
            (dampedKernel_nonneg α _) (maxAmp_nonneg η)
        _ = maxAmp η := mul_one _
    · dsimp only [R]
      rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.sum_empty, abs_zero]
      exact maxAmp_nonneg η
  have hrew :
      dampedPartialSum α η (t - Δt) - dampedPartialSum α η t =
        (1 - dampedKernel α Δt) * dampedPartialSum α η (t - Δt) - R := by
    change dampedPartialSum α η t = dampedKernel α Δt * dampedPartialSum α η (t - Δt) + R at hrec
    linarith
  have hx_nn : 0 ≤ α.toReal * Δt := mul_nonneg ENNReal.toReal_nonneg hΔt
  have hexp_nn : 0 ≤ Real.exp (α.toReal * Δt) - 1 := sub_nonneg.mpr (Real.one_le_exp hx_nn)
  have hexp_le : 1 - dampedKernel α Δt ≤ Real.exp (α.toReal * Δt) - 1 := by
    rw [dampedKernel_of_ne_top hα, show 1 - Real.exp (-(α.toReal * Δt)) =
      Real.exp (-(α.toReal * Δt)) * (Real.exp (α.toReal * Δt) - 1) by
        rw [mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]]
    have hle1 : Real.exp (-(α.toReal * Δt)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx_nn)
    simpa using mul_le_mul_of_nonneg_right hle1 hexp_nn
  have h1d_nn : 0 ≤ 1 - dampedKernel α Δt := sub_nonneg.mpr (dampedKernel_le_one hΔt)
  rw [hdiff, hrew]
  calc
    |(1 - dampedKernel α Δt) * dampedPartialSum α η (t - Δt) - R|
      ≤ |(1 - dampedKernel α Δt) * dampedPartialSum α η (t - Δt)| + |R| := abs_sub _ _
    _ = (1 - dampedKernel α Δt) * |dampedPartialSum α η (t - Δt)| + |R| := by
        rw [abs_mul, abs_of_nonneg h1d_nn]
    _ ≤ (Real.exp (α.toReal * Δt) - 1) * alexiewiczNorm α η + maxAmp η :=
        add_le_add (mul_le_mul hexp_le (abs_dampedPartialSum_le_alexiewiczNorm α η (t - Δt))
          (abs_nonneg _) hexp_nn) hR
    _ ≤ maxAmp η + (Real.exp (α.toReal * Δt) - 1) * (alexiewiczNorm α η + maxAmp η) := by
        have hle : alexiewiczNorm α η ≤ alexiewiczNorm α η + maxAmp η :=
          le_add_of_nonneg_right (maxAmp_nonneg η)
        have hmul := mul_le_mul_of_nonneg_left hle hexp_nn
        linarith

/-! ### The normed Alexiewicz space -/

/-- The space of finite real impulse distributions `ℝ →₀ ℝ` equipped with the exponentially damped
Alexiewicz norm `PaperLib.MeasureTheory.alexiewiczNorm α`. -/
@[ext]
structure AlexiewiczSpace (α : ℝ≥0∞) where
  /-- The underlying finitely supported real impulse distribution. -/
  toFinsupp : ℝ →₀ ℝ

namespace AlexiewiczSpace

section Algebra

variable {α : ℝ≥0∞}

noncomputable instance instInhabited : Inhabited (AlexiewiczSpace α) := ⟨⟨0⟩⟩

noncomputable instance instAddCommGroup : AddCommGroup (AlexiewiczSpace α) where
  zero := ⟨0⟩
  add x y := ⟨x.toFinsupp + y.toFinsupp⟩
  neg x := ⟨-x.toFinsupp⟩
  sub x y := ⟨x.toFinsupp - y.toFinsupp⟩
  nsmul n x := ⟨n • x.toFinsupp⟩
  zsmul z x := ⟨z • x.toFinsupp⟩
  add_assoc _ _ _ := by ext1; exact add_assoc _ _ _
  zero_add _ := by ext1; exact zero_add _
  add_zero _ := by ext1; exact add_zero _
  nsmul_zero _ := by ext1; exact zero_nsmul _
  nsmul_succ _ _ := by ext1; exact succ_nsmul _ _
  neg_add_cancel _ := by ext1; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext1; exact sub_eq_add_neg _ _
  zsmul_zero' _ := by ext1; exact zero_zsmul _
  zsmul_succ' n x := by ext1; exact SubNegMonoid.zsmul_succ' n x.toFinsupp
  zsmul_neg' n x := by ext1; exact SubNegMonoid.zsmul_neg' n x.toFinsupp
  add_comm _ _ := by ext1; exact add_comm _ _

noncomputable instance instModule : Module ℝ (AlexiewiczSpace α) where
  smul c x := ⟨c • x.toFinsupp⟩
  one_smul _ := by ext1; exact one_smul ℝ _
  mul_smul _ _ _ := by ext1; exact mul_smul _ _ _
  smul_zero _ := by ext1; exact smul_zero _
  smul_add _ _ _ := by ext1; exact smul_add _ _ _
  add_smul _ _ _ := by ext1; exact add_smul _ _ _
  zero_smul _ := by ext1; exact zero_smul ℝ _

@[simp] theorem toFinsupp_zero : (0 : AlexiewiczSpace α).toFinsupp = 0 := rfl

@[simp] theorem toFinsupp_add (x y : AlexiewiczSpace α) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl

@[simp] theorem toFinsupp_neg (x : AlexiewiczSpace α) : (-x).toFinsupp = -x.toFinsupp := rfl

@[simp] theorem toFinsupp_sub (x y : AlexiewiczSpace α) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := rfl

@[simp] theorem toFinsupp_smul (c : ℝ) (x : AlexiewiczSpace α) :
    (c • x).toFinsupp = c • x.toFinsupp := rfl

@[simp] theorem mk_toFinsupp (x : AlexiewiczSpace α) :
    (⟨x.toFinsupp⟩ : AlexiewiczSpace α) = x := rfl

/-- Injectivity of `AlexiewiczSpace.toFinsupp`. -/
theorem toFinsupp_injective : Function.Injective (toFinsupp : AlexiewiczSpace α → ℝ →₀ ℝ) :=
  fun _ _ h ↦ by ext a; exact congrArg (· a) h

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (AlexiewiczSpace α) where
  norm x := alexiewiczNorm α x.toFinsupp
  dist x y := alexiewiczNorm α (x - y).toFinsupp
  dist_self x := by simp
  dist_comm x y := by
    simp only [toFinsupp_sub]
    exact alexiewiczNorm_sub_comm α x.toFinsupp y.toFinsupp
  dist_triangle x y z := by
    simp only [toFinsupp_sub]
    have h :
        x.toFinsupp - z.toFinsupp = (x.toFinsupp - y.toFinsupp) + (y.toFinsupp - z.toFinsupp) := by
      abel
    rw [h]
    exact alexiewiczNorm_add_le α _ _
  eq_of_dist_eq_zero := fun {x y} h ↦ by
    have h0 : (x - y).toFinsupp = 0 := alexiewiczNorm_eq_zero.mp h
    exact sub_eq_zero.mp (toFinsupp_injective h0)
  dist_eq x y := by
    simp only [toFinsupp_sub, toFinsupp_add, toFinsupp_neg]
    rw [show x.toFinsupp - y.toFinsupp = -(-x.toFinsupp + y.toFinsupp) by abel, alexiewiczNorm_neg]

noncomputable instance instNormedSpace : NormedSpace ℝ (AlexiewiczSpace α) where
  norm_smul_le c x := by
    have h : ‖c • x‖ = alexiewiczNorm α (c • x).toFinsupp := rfl
    have hx : ‖x‖ = alexiewiczNorm α x.toFinsupp := rfl
    rw [h, hx, toFinsupp_smul, alexiewiczNorm_smul, Real.norm_eq_abs]

/-- Definitional formula for the norm on `PaperLib.MeasureTheory.AlexiewiczSpace`. -/
theorem norm_def (x : AlexiewiczSpace α) : ‖x‖ = alexiewiczNorm α x.toFinsupp := rfl

/-- Definitional formula for the distance on `PaperLib.MeasureTheory.AlexiewiczSpace`. -/
theorem dist_def (x y : AlexiewiczSpace α) :
    dist x y = alexiewiczNorm α (x - y).toFinsupp := rfl

/-- The distance on `PaperLib.MeasureTheory.AlexiewiczSpace` is definitionally `‖x - y‖`. -/
theorem dist_eq_norm_sub (x y : AlexiewiczSpace α) : dist x y = ‖x - y‖ := rfl

end Algebra

/-- Linear isomorphism identifying `PaperLib.MeasureTheory.AlexiewiczSpace α` with `ℝ →₀ ℝ`. -/
def toFinsuppLinearEquiv (α : ℝ≥0∞) : AlexiewiczSpace α ≃ₗ[ℝ] (ℝ →₀ ℝ) where
  toFun := toFinsupp
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem toFinsuppLinearEquiv_apply (α : ℝ≥0∞) (x : AlexiewiczSpace α) :
    toFinsuppLinearEquiv α x = x.toFinsupp := by rfl

@[simp]
theorem toFinsuppLinearEquiv_symm_apply (α : ℝ≥0∞) (η : ℝ →₀ ℝ) :
    (toFinsuppLinearEquiv α).symm η = ⟨η⟩ := by rfl

end AlexiewiczSpace

/-! ### Discrepancy norm and equivalence with the Alexiewicz norm -/

/-- Nonemptiness of the ordered pair set `{(s, t) ∈ η.support ×ˢ η.support | s ≤ t}` when
`η.support` is nonempty. -/
theorem discrepancyPairs_nonempty {η : ℝ →₀ ℝ} (h : η.support.Nonempty) :
    ((η.support ×ˢ η.support).filter fun p : ℝ × ℝ ↦ p.1 ≤ p.2).Nonempty :=
  ⟨(η.support.min' h, η.support.min' h), Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨η.support.min'_mem h, η.support.min'_mem h⟩, le_rfl⟩⟩

/-- Two-sided exponentially damped discrepancy norm on `ℝ →₀ ℝ`: the maximum of
`|∑ u ∈ η.support.filter (fun u ↦ s ≤ u ∧ u ≤ t), η u * dampedKernel α (t - u)|` over pairs
`s ≤ t` in `η.support` (or `0` when `η = 0`). -/
noncomputable def discrepancyNorm (α : ℝ≥0∞) (η : ℝ →₀ ℝ) : ℝ :=
  if h : η.support.Nonempty then
    (((η.support ×ˢ η.support).filter fun p : ℝ × ℝ ↦ p.1 ≤ p.2).image fun p ↦
      |∑ u ∈ η.support.filter (fun u ↦ p.1 ≤ u ∧ u ≤ p.2),
        η u * dampedKernel α (p.2 - u)|).max' ((discrepancyPairs_nonempty h).image _)
  else 0

/-- Definitional unfolding of `PaperLib.MeasureTheory.discrepancyNorm`. -/
theorem discrepancyNorm_def (α : ℝ≥0∞) (η : ℝ →₀ ℝ) :
    discrepancyNorm α η =
      if h : η.support.Nonempty then
        (((η.support ×ˢ η.support).filter fun p : ℝ × ℝ ↦ p.1 ≤ p.2).image fun p ↦
          |∑ u ∈ η.support.filter (fun u ↦ p.1 ≤ u ∧ u ≤ p.2),
            η u * dampedKernel α (p.2 - u)|).max' ((discrepancyPairs_nonempty h).image _)
      else 0 := by rfl

@[simp, grind =]
theorem discrepancyNorm_zero (α : ℝ≥0∞) : discrepancyNorm α 0 = 0 := by
  simp [discrepancyNorm]

@[simp, grind =]
theorem discrepancyNorm_single (α : ℝ≥0∞) (t a : ℝ) :
    discrepancyNorm α (Finsupp.single t a) = |a| := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hsupp : (Finsupp.single t a).support = {t} := Finsupp.support_single t ha
    have hpair :
        ((Finsupp.single t a).support ×ˢ (Finsupp.single t a).support).filter
            (fun p : ℝ × ℝ ↦ p.1 ≤ p.2) = {(t, t)} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_product, hsupp, Finset.mem_singleton,
        Prod.ext_iff]
      exact ⟨fun ⟨h, _⟩ ↦ h, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, by rw [h1, h2]⟩⟩
    have hfilt : (Finsupp.single t a).support.filter (fun u ↦ t ≤ u ∧ u ≤ t) = {t} := by
      simp [hsupp]
    rw [discrepancyNorm_def]
    split_ifs with hne
    · simp only [hpair, Finset.image_singleton, Finset.max'_singleton]
      rw [hfilt, Finset.sum_singleton, sub_self, dampedKernel_zero, mul_one, Finsupp.single_eq_same]
    · exact False.elim (hne ⟨t, hsupp ▸ Finset.mem_singleton_self t⟩)

/-- `PaperLib.MeasureTheory.discrepancyNorm` is nonnegative. -/
theorem discrepancyNorm_nonneg (α : ℝ≥0∞) (η : ℝ →₀ ℝ) : 0 ≤ discrepancyNorm α η := by
  rw [discrepancyNorm_def]
  split_ifs with h
  · let m := η.support.min' h
    have hm_pair : (m, m) ∈ (η.support ×ˢ η.support).filter (fun p : ℝ × ℝ ↦ p.1 ≤ p.2) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨η.support.min'_mem h, η.support.min'_mem h⟩, le_rfl⟩
    exact (abs_nonneg _).trans (Finset.le_max' _ _ (Finset.mem_image_of_mem
      (fun p : ℝ × ℝ ↦
        |∑ u ∈ η.support.filter (fun u ↦ p.1 ≤ u ∧ u ≤ p.2), η u * dampedKernel α (p.2 - u)|)
      hm_pair))
  · exact le_rfl

/-- Interval damped sums over arbitrary `[s, t]` are bounded by
`PaperLib.MeasureTheory.discrepancyNorm`. -/
theorem abs_sum_filter_le_discrepancyNorm (α : ℝ≥0∞) (η : ℝ →₀ ℝ) (s t : ℝ) :
    |∑ u ∈ η.support.filter (fun u ↦ s ≤ u ∧ u ≤ t), η u * dampedKernel α (t - u)| ≤
      discrepancyNorm α η := by
  by_cases hA : (η.support.filter (fun u ↦ s ≤ u ∧ u ≤ t)).Nonempty
  · let A := η.support.filter (fun u ↦ s ≤ u ∧ u ≤ t)
    let s₀ := A.min' hA
    let t₀ := A.max' hA
    have hs₀_mem : s₀ ∈ A := A.min'_mem hA
    have ht₀_mem : t₀ ∈ A := A.max'_mem hA
    have hs₀_supp : s₀ ∈ η.support := (Finset.mem_filter.mp hs₀_mem).1
    have ht₀_supp : t₀ ∈ η.support := (Finset.mem_filter.mp ht₀_mem).1
    have ht₀_le_t : t₀ ≤ t := (Finset.mem_filter.mp ht₀_mem).2.2
    have hA_eq : A = η.support.filter (fun u ↦ s₀ ≤ u ∧ u ≤ t₀) := by
      ext u; simp only [A, Finset.mem_filter]
      exact ⟨fun ⟨hu, hsu, hut⟩ ↦ ⟨hu, A.min'_le u (Finset.mem_filter.mpr ⟨hu, hsu, hut⟩),
          A.le_max' u (Finset.mem_filter.mpr ⟨hu, hsu, hut⟩)⟩,
        fun ⟨hu, hs₀u, hut₀⟩ ↦
          ⟨hu, (Finset.mem_filter.mp hs₀_mem).2.1.trans hs₀u, hut₀.trans ht₀_le_t⟩⟩
    have hsum :
        ∑ u ∈ A, η u * dampedKernel α (t - u) =
          dampedKernel α (t - t₀) *
            ∑ u ∈ η.support.filter (fun u ↦ s₀ ≤ u ∧ u ≤ t₀), η u * dampedKernel α (t₀ - u) := by
      rw [← hA_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [show t - u = (t - t₀) + (t₀ - u) by ring,
        dampedKernel_add α (sub_nonneg.mpr ht₀_le_t) (sub_nonneg.mpr (A.le_max' u hu))]
      ring
    have hpair_mem :
        (s₀, t₀) ∈ (η.support ×ˢ η.support).filter (fun p : ℝ × ℝ ↦ p.1 ≤ p.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs₀_supp, ht₀_supp⟩, A.min'_le t₀ ht₀_mem⟩
    have hpair_le :
        |∑ u ∈ η.support.filter (fun u ↦ s₀ ≤ u ∧ u ≤ t₀), η u * dampedKernel α (t₀ - u)| ≤
          discrepancyNorm α η := by
      rw [discrepancyNorm_def]
      split_ifs with hne
      · exact Finset.le_max' _ _ (Finset.mem_image_of_mem
          (fun p : ℝ × ℝ ↦
            |∑ u ∈ η.support.filter (fun u ↦ p.1 ≤ u ∧ u ≤ p.2), η u * dampedKernel α (p.2 - u)|)
          hpair_mem)
      · exact False.elim (hne ⟨s₀, hs₀_supp⟩)
    change |∑ u ∈ A, η u * dampedKernel α (t - u)| ≤ discrepancyNorm α η
    rw [hsum, abs_mul, abs_of_nonneg (dampedKernel_nonneg α (t - t₀))]
    calc
      dampedKernel α (t - t₀) *
          |∑ u ∈ η.support.filter (fun u ↦ s₀ ≤ u ∧ u ≤ t₀), η u * dampedKernel α (t₀ - u)|
        ≤ 1 * discrepancyNorm α η :=
          mul_le_mul (dampedKernel_le_one (sub_nonneg.mpr ht₀_le_t)) hpair_le (abs_nonneg _)
            zero_le_one
      _ = discrepancyNorm α η := one_mul _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.sum_empty, abs_zero]
    exact discrepancyNorm_nonneg α η

/-- Upper-bound characterization of `PaperLib.MeasureTheory.discrepancyNorm`. -/
theorem discrepancyNorm_le_iff {α : ℝ≥0∞} {η : ℝ →₀ ℝ} {r : ℝ} :
    discrepancyNorm α η ≤ r ↔
      ∀ s t : ℝ, s ≤ t →
        |∑ u ∈ η.support.filter (fun u ↦ s ≤ u ∧ u ≤ t), η u * dampedKernel α (t - u)| ≤ r := by
  refine ⟨fun h s t _hst ↦ (abs_sum_filter_le_discrepancyNorm α η s t).trans h, fun h ↦ ?_⟩
  rw [discrepancyNorm_def]
  split_ifs with hne
  · rw [Finset.max'_le_iff]
    rintro y hy; rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
    exact h p.1 p.2 (Finset.mem_filter.mp hp).2
  · exact (abs_nonneg _).trans (h 0 0 le_rfl)

/-- Lower bound `PaperLib.MeasureTheory.maxAmp η ≤ MeasureTheory.discrepancyNorm α η`. -/
theorem maxAmp_le_discrepancyNorm (α : ℝ≥0∞) (η : ℝ →₀ ℝ) :
    maxAmp η ≤ discrepancyNorm α η := by
  refine maxAmp_le_iff.mpr fun t ↦ ?_
  by_cases ht : t ∈ η.support
  · have hfilt : η.support.filter (fun u ↦ t ≤ u ∧ u ≤ t) = {t} := by
      ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨_, h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h ▸ ht, h.ge, h.le⟩⟩
    have hsum := abs_sum_filter_le_discrepancyNorm α η t t
    rwa [hfilt, Finset.sum_singleton, sub_self, dampedKernel_zero, mul_one] at hsum
  · rw [Finsupp.notMem_support_iff.mp ht, abs_zero]
    exact discrepancyNorm_nonneg α η

/-- Scalar homogeneity of `PaperLib.MeasureTheory.discrepancyNorm`. -/
theorem discrepancyNorm_smul (α : ℝ≥0∞) (c : ℝ) (η : ℝ →₀ ℝ) :
    discrepancyNorm α (c • η) = |c| * discrepancyNorm α η :=
  norm_smul_eq_of_le (discrepancyNorm_zero α)
    (fun k μ ↦ discrepancyNorm_le_iff.mpr fun s t _hst ↦ by
      rw [sum_filter_finsupp_eq_of_subset (k • μ) Finsupp.support_smul (fun u ↦ s ≤ u ∧ u ≤ t)
        (fun u a ↦ a * dampedKernel α (t - u)) (fun _ ↦ zero_mul _),
        (by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ ↦ by
            rw [smul_apply, smul_eq_mul, mul_assoc] :
          ∑ u ∈ μ.support.filter (fun u ↦ s ≤ u ∧ u ≤ t),
              (k • μ) u * dampedKernel α (t - u) =
            k * ∑ u ∈ μ.support.filter (fun u ↦ s ≤ u ∧ u ≤ t), μ u * dampedKernel α (t - u)),
        abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_sum_filter_le_discrepancyNorm α μ s t) (abs_nonneg k))
    c η

@[simp, grind =]
theorem discrepancyNorm_neg (α : ℝ≥0∞) (η : ℝ →₀ ℝ) :
    discrepancyNorm α (-η) = discrepancyNorm α η := by
  simpa [neg_one_smul] using discrepancyNorm_smul α (-1) η

/-- Triangle inequality for `PaperLib.MeasureTheory.discrepancyNorm`. -/
theorem discrepancyNorm_add_le (α : ℝ≥0∞) (η₁ η₂ : ℝ →₀ ℝ) :
    discrepancyNorm α (η₁ + η₂) ≤ discrepancyNorm α η₁ + discrepancyNorm α η₂ := by
  refine discrepancyNorm_le_iff.mpr fun s t _hst ↦ ?_
  have hsum :
      ∑ u ∈ (η₁ + η₂).support.filter (fun u ↦ s ≤ u ∧ u ≤ t),
          (η₁ + η₂) u * dampedKernel α (t - u) =
        ∑ u ∈ η₁.support.filter (fun u ↦ s ≤ u ∧ u ≤ t), η₁ u * dampedKernel α (t - u) +
          ∑ u ∈ η₂.support.filter (fun u ↦ s ≤ u ∧ u ≤ t), η₂ u * dampedKernel α (t - u) := by
    rw [sum_filter_finsupp_eq_of_subset (η₁ + η₂) Finsupp.support_add (fun u ↦ s ≤ u ∧ u ≤ t)
        (fun u a ↦ a * dampedKernel α (t - u)) (fun _ ↦ zero_mul _),
      sum_filter_finsupp_eq_of_subset η₁ Finset.subset_union_left (fun u ↦ s ≤ u ∧ u ≤ t)
        (fun u a ↦ a * dampedKernel α (t - u)) (fun _ ↦ zero_mul _),
      sum_filter_finsupp_eq_of_subset η₂ Finset.subset_union_right (fun u ↦ s ≤ u ∧ u ≤ t)
        (fun u a ↦ a * dampedKernel α (t - u)) (fun _ ↦ zero_mul _), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [add_apply, add_mul]
  rw [hsum]
  exact (abs_add_le _ _).trans
    (add_le_add (abs_sum_filter_le_discrepancyNorm α η₁ s t)
      (abs_sum_filter_le_discrepancyNorm α η₂ s t))

/-- Lower bound `alexiewiczNorm α η ≤ discrepancyNorm α η` for all `α : ℝ≥0∞`. -/
theorem alexiewiczNorm_le_discrepancyNorm (α : ℝ≥0∞) (η : ℝ →₀ ℝ) :
    alexiewiczNorm α η ≤ discrepancyNorm α η := by
  by_cases hne : η.support.Nonempty
  · let s₀ := η.support.min' hne
    refine alexiewiczNorm_le_iff.mpr fun t ↦ ?_
    have hfilt : η.support.filter (· ≤ t) = η.support.filter (fun u ↦ s₀ ≤ u ∧ u ≤ t) := by
      ext u; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hu, hut⟩ ↦ ⟨hu, η.support.min'_le u hu, hut⟩, fun ⟨hu, _, hut⟩ ↦ ⟨hu, hut⟩⟩
    rw [dampedPartialSum_def, hfilt]
    exact abs_sum_filter_le_discrepancyNorm α η s₀ t
  · rw [Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hne)]
    simp

/-- Upper bound `discrepancyNorm α η ≤ 2 * alexiewiczNorm α η` for all `α : ℝ≥0∞`. -/
theorem discrepancyNorm_le_two_mul_alexiewiczNorm (α : ℝ≥0∞) (η : ℝ →₀ ℝ) :
    discrepancyNorm α η ≤ 2 * alexiewiczNorm α η := by
  classical
  refine discrepancyNorm_le_iff.mpr fun s t hst ↦ ?_
  have hpart :
      η.support.filter (· ≤ t) =
        η.support.filter (· < s) ∪ η.support.filter (fun u ↦ s ≤ u ∧ u ≤ t) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_union]
    exact ⟨fun ⟨hu, hut⟩ ↦ (lt_or_ge u s).elim (fun h ↦ Or.inl ⟨hu, h⟩)
      (fun h ↦ Or.inr ⟨hu, h, hut⟩),
      fun h ↦ h.elim (fun ⟨hu, hus⟩ ↦ ⟨hu, hus.le.trans hst⟩) (fun ⟨hu, _, hut⟩ ↦ ⟨hu, hut⟩)⟩
  have hdisj : Disjoint (η.support.filter (· < s)) (η.support.filter (fun u ↦ s ≤ u ∧ u ≤ t)) :=
    Finset.disjoint_left.mpr fun u hu1 hu2 ↦
      (not_le_of_gt (Finset.mem_filter.mp hu1).2) (Finset.mem_filter.mp hu2).2.1
  have hsplit_sum :
      dampedPartialSum α η t =
        ∑ u ∈ η.support.filter (· < s), η u * dampedKernel α (t - u) +
          ∑ u ∈ η.support.filter (fun u ↦ s ≤ u ∧ u ≤ t), η u * dampedKernel α (t - u) := by
    rw [dampedPartialSum_def, hpart, Finset.sum_union hdisj]
  by_cases hlt : (η.support.filter (· < s)).Nonempty
  · let s' := (η.support.filter (· < s)).max' hlt
    have hs'_lt : s' < s := (Finset.mem_filter.mp (Finset.max'_mem _ hlt)).2
    have hs'_le_t : s' ≤ t := hs'_lt.le.trans hst
    have hlt_eq : η.support.filter (· < s) = η.support.filter (· ≤ s') := by
      ext u; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hu, hus⟩ ↦ ⟨hu, Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hu, hus⟩)⟩,
        fun ⟨hu, hus'⟩ ↦ ⟨hu, hus'.trans_lt hs'_lt⟩⟩
    have htail :
        ∑ u ∈ η.support.filter (· < s), η u * dampedKernel α (t - u) =
          dampedKernel α (t - s') * dampedPartialSum α η s' := by
      rw [hlt_eq, dampedPartialSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [show t - u = (t - s') + (s' - u) by ring,
        dampedKernel_add α (sub_nonneg.mpr hs'_le_t) (sub_nonneg.mpr (Finset.mem_filter.mp hu).2)]
      ring
    have heq :
        ∑ u ∈ η.support.filter (fun u ↦ s ≤ u ∧ u ≤ t), η u * dampedKernel α (t - u) =
          dampedPartialSum α η t - dampedKernel α (t - s') * dampedPartialSum α η s' := by
      linarith [hsplit_sum, htail]
    rw [heq]
    calc
      |dampedPartialSum α η t - dampedKernel α (t - s') * dampedPartialSum α η s'|
        ≤ |dampedPartialSum α η t| + |dampedKernel α (t - s') * dampedPartialSum α η s'| :=
          abs_sub _ _
      _ = |dampedPartialSum α η t| + dampedKernel α (t - s') * |dampedPartialSum α η s'| := by
          rw [abs_mul, abs_of_nonneg (dampedKernel_nonneg α (t - s'))]
      _ ≤ alexiewiczNorm α η + 1 * alexiewiczNorm α η :=
          add_le_add (abs_dampedPartialSum_le_alexiewiczNorm α η t)
            (mul_le_mul (dampedKernel_le_one (sub_nonneg.mpr hs'_le_t))
              (abs_dampedPartialSum_le_alexiewiczNorm α η s') (abs_nonneg _) zero_le_one)
      _ = 2 * alexiewiczNorm α η := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hlt, Finset.sum_empty, zero_add] at hsplit_sum
    rw [← hsplit_sum]
    calc
      |dampedPartialSum α η t| ≤ alexiewiczNorm α η := abs_dampedPartialSum_le_alexiewiczNorm α η t
      _ ≤ 2 * alexiewiczNorm α η := by linarith [alexiewiczNorm_nonneg α η]

@[simp, grind =]
theorem discrepancyNorm_eq_zero {α : ℝ≥0∞} {η : ℝ →₀ ℝ} :
    discrepancyNorm α η = 0 ↔ η = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ discrepancyNorm_zero α⟩
  have h0 : alexiewiczNorm α η ≤ 0 := (alexiewiczNorm_le_discrepancyNorm α η).trans h.le
  exact alexiewiczNorm_eq_zero.mp (le_antisymm h0 (alexiewiczNorm_nonneg α η))

/-! ### Signed-measure embedding of finite impulse distributions -/

private lemma sum_finsupp_eq_of_subset {M : Type*} [AddCommMonoid M]
    (η : ℝ →₀ ℝ) {S : Finset ℝ} (hS : η.support ⊆ S) (g : ℝ → ℝ → M) (hg : ∀ t, g t 0 = 0) :
    ∑ t ∈ η.support, g t (η t) = ∑ t ∈ S, g t (η t) :=
  Finset.sum_subset hS fun t _ hnt ↦ by rw [Finsupp.notMem_support_iff.mp hnt, hg t]

/-- Canonical linear embedding of finite real impulse distributions `ℝ →₀ ℝ` into Borel signed
measures `MeasureTheory.SignedMeasure ℝ`, mapping `η` to
`∑ t ∈ η.support, η t • (Measure.dirac t).toSignedMeasure`. -/
noncomputable def finsuppDiracSignedMeasure : (ℝ →₀ ℝ) →ₗ[ℝ] SignedMeasure ℝ where
  toFun η := ∑ t ∈ η.support, η t • (Measure.dirac t).toSignedMeasure
  map_add' η₁ η₂ := by
    rw [sum_finsupp_eq_of_subset (η₁ + η₂) Finsupp.support_add
        (fun t a ↦ a • (Measure.dirac t).toSignedMeasure) (fun _ ↦ zero_smul ℝ _),
      sum_finsupp_eq_of_subset η₁ Finset.subset_union_left
        (fun t a ↦ a • (Measure.dirac t).toSignedMeasure) (fun _ ↦ zero_smul ℝ _),
      sum_finsupp_eq_of_subset η₂ Finset.subset_union_right
        (fun t a ↦ a • (Measure.dirac t).toSignedMeasure) (fun _ ↦ zero_smul ℝ _),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [add_apply, add_smul]
  map_smul' c η := by
    simp only [RingHom.id_apply]
    rw [sum_finsupp_eq_of_subset (c • η) Finsupp.support_smul
        (fun t a ↦ a • (Measure.dirac t).toSignedMeasure) (fun _ ↦ zero_smul ℝ _),
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [smul_apply, smul_eq_mul, mul_smul]

/-- Evaluation formula for `PaperLib.MeasureTheory.finsuppDiracSignedMeasure`. -/
theorem finsuppDiracSignedMeasure_apply (η : ℝ →₀ ℝ) :
    finsuppDiracSignedMeasure η = ∑ t ∈ η.support, η t • (Measure.dirac t).toSignedMeasure := by
  rfl

@[simp, grind =]
theorem finsuppDiracSignedMeasure_single (t a : ℝ) :
    finsuppDiracSignedMeasure (Finsupp.single t a) = a • (Measure.dirac t).toSignedMeasure := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [finsuppDiracSignedMeasure_apply, Finsupp.support_single t ha,
      Finset.sum_singleton, Finsupp.single_eq_same]

/-- Evaluation of `PaperLib.MeasureTheory.finsuppDiracSignedMeasure η` on a measurable set `s`. -/
theorem finsuppDiracSignedMeasure_eval (η : ℝ →₀ ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    finsuppDiracSignedMeasure η s = ∑ t ∈ η.support, η t * s.indicator 1 t := by
  rw [finsuppDiracSignedMeasure_apply, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [smul_apply, Measure.toSignedMeasure_apply_measurable hs, Measure.dirac_real_apply,
    smul_eq_mul]

/-- Evaluation of `PaperLib.MeasureTheory.finsuppDiracSignedMeasure η` on `Set.Iic t` equals
`PaperLib.MeasureTheory.dampedPartialSum 0 η t`. -/
theorem finsuppDiracSignedMeasure_Iic (η : ℝ →₀ ℝ) (t : ℝ) :
    finsuppDiracSignedMeasure η (Set.Iic t) = dampedPartialSum 0 η t := by
  rw [finsuppDiracSignedMeasure_eval η measurableSet_Iic, dampedPartialSum_zero_param,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : u ≤ t <;> simp [hu]

/-- Evaluation of `PaperLib.MeasureTheory.finsuppDiracSignedMeasure η` on `{t}` recovers `η t`. -/
theorem finsuppDiracSignedMeasure_singleton (η : ℝ →₀ ℝ) (t : ℝ) :
    finsuppDiracSignedMeasure η {t} = η t := by
  rw [finsuppDiracSignedMeasure_eval η (measurableSet_singleton t)]
  by_cases ht : t ∈ η.support
  · calc
      ∑ u ∈ η.support, η u * ({t} : Set ℝ).indicator 1 u
        = η t * ({t} : Set ℝ).indicator 1 t :=
          Finset.sum_eq_single t
            (fun u _ hu ↦ by simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hu)])
            (fun hnot ↦ (hnot ht).elim)
      _ = η t := by simp
  · rw [Finset.sum_eq_zero]
    · exact (Finsupp.notMem_support_iff.mp ht).symm
    · intro u hu
      have hne : u ≠ t := fun h ↦ ht (h ▸ hu)
      simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne)]

/-- Injectivity of `PaperLib.MeasureTheory.finsuppDiracSignedMeasure`. -/
theorem finsuppDiracSignedMeasure_injective :
    Function.Injective finsuppDiracSignedMeasure := by
  intro η₁ η₂ h
  ext t
  rw [← finsuppDiracSignedMeasure_singleton η₁ t, ← finsuppDiracSignedMeasure_singleton η₂ t, h]

/-! ### Non-vacuity and sharpness witnesses -/

-- Benchmark witness on the signed two-impulse distribution `δ₀ - 2 δ₁` demonstrating
-- `‖η‖_{A,0} = 1 < 2 = ‖η‖_{D,0} = 2 ‖η‖_{A,0}`, showing sharpness of
-- `PaperLib.MeasureTheory.discrepancyNorm_le_two_mul_alexiewiczNorm`.
example :
    let η : ℝ →₀ ℝ := Finsupp.single 0 1 - Finsupp.single 1 2
    alexiewiczNorm 0 η = 1 ∧ discrepancyNorm 0 η = 2 := by
  intro η
  have hsupp : η.support = {0, 1} := by
    ext x
    simp only [η, Finsupp.mem_support_iff, sub_apply, Finsupp.single_apply,
      Finset.mem_insert, Finset.mem_singleton]
    rcases eq_or_ne x 0 with rfl | hx0
    · norm_num
    · rcases eq_or_ne x 1 with rfl | hx1
      · norm_num
      · rw [ite_eq_right hx0, ite_eq_right hx1, sub_self]
        exact ⟨fun h ↦ (h rfl).elim, fun h ↦ (h.elim hx0 hx1).elim⟩
  have h0 : η 0 = 1 := by simp [η]
  have h1 : η 1 = -2 := by norm_num [η]
  have hps0 : dampedPartialSum 0 η 0 = 1 := by
    rw [dampedPartialSum_zero_param, hsupp]
    have hfilt : ({0, 1} : Finset ℝ).filter (· ≤ 0) = {0} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h, hx⟩ ↦ h.elim id (fun h1 ↦ by subst h1; norm_num at hx),
        fun h ↦ ⟨Or.inl h, h.le⟩⟩
    rw [hfilt, Finset.sum_singleton, h0]
  have hps1 : dampedPartialSum 0 η 1 = -1 := by
    rw [dampedPartialSum_zero_param, hsupp]
    have hfilt : ({0, 1} : Finset ℝ).filter (· ≤ 1) = {0, 1} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨And.left, fun h ↦ ⟨h, h.elim (fun h0 ↦ by subst h0; norm_num) (fun h1 ↦ h1.le)⟩⟩
    rw [hfilt, Finset.sum_pair (by norm_num), h0, h1]; norm_num
  have hA : alexiewiczNorm 0 η = 1 := by
    refine le_antisymm ?_ ?_
    · rw [alexiewiczNorm_eq_sup_finset 0 (subset_of_eq hsupp) ⟨0, by simp⟩, Finset.max'_le_iff]
      rintro y hy
      rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
      rcases Finset.mem_insert.mp ht with rfl | ht1
      · simp [hps0]
      · rw [Finset.mem_singleton.mp ht1]; simp [hps1]
    · calc
        (1 : ℝ) = |dampedPartialSum 0 η 0| := by rw [hps0, abs_one]
        _ ≤ alexiewiczNorm 0 η := abs_dampedPartialSum_le_alexiewiczNorm 0 η 0
  have hD : discrepancyNorm 0 η = 2 := by
    refine le_antisymm ?_ ?_
    · calc
        discrepancyNorm 0 η ≤ 2 * alexiewiczNorm 0 η :=
          discrepancyNorm_le_two_mul_alexiewiczNorm 0 η
        _ = 2 := by rw [hA]; norm_num
    · have h2 : 2 ≤ maxAmp η := by simpa [h1] using abs_apply_le_maxAmp η 1
      exact h2.trans (maxAmp_le_discrepancyNorm 0 η)
  exact ⟨hA, hD⟩

end PaperLib.MeasureTheory
