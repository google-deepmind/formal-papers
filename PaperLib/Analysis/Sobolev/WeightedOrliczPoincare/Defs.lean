module

public import PaperLib.MeasureTheory.Function.OrliczMinkowski
public import Mathlib.MeasureTheory.Function.EssSup

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# One-Dimensional Weighted Orlicz–Poincaré Kernels and Muckenhoupt–Hardy Constants

This module defines the fundamental kernels, constants, and structural comparisons for
one-dimensional weighted Orlicz–Poincaré inequalities on bounded intervals `[a, b] ⊂ ℝ` equipped
with Borel measures `μ`, `ν` and weight density `w : ℝ → ℝ≥0∞`:

1. **One-dimensional Poincaré kernel**: `MeasureTheory.oneDimPoincareKernel ν a b x y`, matching
   `ν[a, x] χ_{[x, b]}(y) - ν[x, b] χ_{[a, x]}(y)`.
2. **$p = 1$ Orlicz–Poincaré constants**: both the essential-supremum constant
   `MeasureTheory.poincareConstOneEss` (sharp for general measurable weights `w`) and the
   pointwise-supremum constant `MeasureTheory.poincareConstOne`.
3. **$p > 1$ Muckenhoupt–Hardy sufficiency and necessity constants**: `MeasureTheory.poincareConst`
   ($K_{p, \Phi}$, using $\Phi^{-1}(\mu[\cdot]^{-1/2})^{-2}$) and `MeasureTheory.poincareTildeConst`
   ($\widetilde{K}_{p, \Phi}$, using $\Phi^{-1}(\mu[\cdot]^{-1})^{-1}$), together with the auxiliary
   factor `MeasureTheory.poincareC0` ($C_0(\Phi) = 2 [\Phi^{-1}(1/2)]^{-1}$).
4. **Structural comparisons and reflection symmetry**:
   * `MeasureTheory.poincareTildeConst_le_poincareConst` when `Φ` is invertible and
     submultiplicative;
   * `MeasureTheory.poincareConst_powerYoung_eq_poincareTildeConst` for `Φ = powerYoung q`;
   * `MeasureTheory.poincareConst_half_powerYoung_two_lt_tilde` demonstrating strict reversal
     `K_{2, Φ} < \widetilde{K}_{2, Φ}` when submultiplicativity fails (`Φ(t) = (1/2) t^2`);
   * exact reflection identities swapping left and right constants under `t ↦ a + b - t`.

## Main declarations

* `MeasureTheory.oneDimPoincareKernel`, `MeasureTheory.poincareConstOneEss`,
  `MeasureTheory.poincareConstOne`, `MeasureTheory.poincareLeftConst`,
  `MeasureTheory.poincareRightConst`, `MeasureTheory.poincareConst`,
  `MeasureTheory.poincareTildeLeftConst`, `MeasureTheory.poincareTildeRightConst`,
  `MeasureTheory.poincareTildeConst`, `MeasureTheory.poincareC0`.
* `MeasureTheory.poincareConstOneEss_le_poincareConstOne`,
  `MeasureTheory.poincareTildeConst_le_poincareConst`,
  `MeasureTheory.poincareConst_powerYoung_eq_poincareTildeConst`,
  `MeasureTheory.poincareConst_half_powerYoung_two_lt_tilde`.
* `MeasureTheory.oneDimPoincareKernel_reflect`, `MeasureTheory.poincareRightConst_reflect`,
  `MeasureTheory.poincareTildeRightConst_reflect`.

## References

* Lucas Yong, *Weighted Orlicz-Poincaré inequalities in product spaces*, arXiv:2409.19102 (2025)
  (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

section Kernel

/-- The **one-dimensional weighted Poincaré kernel** at cut point `x` on `[a, b]`:
`ν[a, x] χ_{[x, b]}(y) - ν[x, b] χ_{[a, x]}(y)`. -/
def oneDimPoincareKernel (ν : Measure ℝ) (a b x y : ℝ) : ℝ :=
  (Icc x b).indicator (fun _ ↦ ν.real (Icc a x)) y -
    (Icc a x).indicator (fun _ ↦ ν.real (Icc x b)) y

/-- Definitional unfolding of `MeasureTheory.oneDimPoincareKernel`. -/
theorem oneDimPoincareKernel_def (ν : Measure ℝ) (a b : ℝ) :
    oneDimPoincareKernel ν a b = fun x y ↦
      (Icc x b).indicator (fun _ ↦ ν.real (Icc a x)) y -
        (Icc a x).indicator (fun _ ↦ ν.real (Icc x b)) y := (rfl)

/-- Pointwise evaluation of `MeasureTheory.oneDimPoincareKernel`. -/
@[simp, grind =]
theorem oneDimPoincareKernel_apply (ν : Measure ℝ) (a b x y : ℝ) :
    oneDimPoincareKernel ν a b x y =
      (Icc x b).indicator (fun _ ↦ ν.real (Icc a x)) y -
        (Icc a x).indicator (fun _ ↦ ν.real (Icc x b)) y := (rfl)

/-- On `[a, x)`, `oneDimPoincareKernel ν a b x y = -ν.real (Icc x b)`. -/
theorem oneDimPoincareKernel_of_lt {ν : Measure ℝ} {a b x y : ℝ}
    (hay : a ≤ y) (hyx : y < x) :
    oneDimPoincareKernel ν a b x y = -ν.real (Icc x b) := by
  have hy1 : y ∉ Icc x b := fun h ↦ hyx.not_ge h.1
  have hy2 : y ∈ Icc a x := ⟨hay, hyx.le⟩
  rw [oneDimPoincareKernel_apply, indicator_of_notMem hy1, indicator_of_mem hy2, zero_sub]

/-- On `(x, b]`, `oneDimPoincareKernel ν a b x y = ν.real (Icc a x)`. -/
theorem oneDimPoincareKernel_of_gt {ν : Measure ℝ} {a b x y : ℝ}
    (hxy : x < y) (hyb : y ≤ b) :
    oneDimPoincareKernel ν a b x y = ν.real (Icc a x) := by
  have hy1 : y ∈ Icc x b := ⟨hxy.le, hyb⟩
  have hy2 : y ∉ Icc a x := fun h ↦ hxy.not_ge h.2
  rw [oneDimPoincareKernel_apply, indicator_of_mem hy1, indicator_of_notMem hy2, sub_zero]

/-- Outside `[a, b]`, when `x ∈ [a, b]`, `oneDimPoincareKernel ν a b x y = 0`. -/
theorem oneDimPoincareKernel_of_notMem {ν : Measure ℝ} {a b x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∉ Icc a b) :
    oneDimPoincareKernel ν a b x y = 0 := by
  have hy1 : y ∉ Icc x b := fun h ↦ hy ⟨hx.1.trans h.1, h.2⟩
  have hy2 : y ∉ Icc a x := fun h ↦ hy ⟨h.1, h.2.trans hx.2⟩
  simp [oneDimPoincareKernel_apply, indicator_of_notMem hy1, indicator_of_notMem hy2]

/-- Measurability of `oneDimPoincareKernel ν a b x` in the evaluation variable `y`. -/
@[fun_prop]
theorem measurable_oneDimPoincareKernel (ν : Measure ℝ) (a b x : ℝ) :
    Measurable (oneDimPoincareKernel ν a b x) :=
  (measurable_const.indicator measurableSet_Icc).sub
    (measurable_const.indicator measurableSet_Icc)

/-- Strong measurability of `oneDimPoincareKernel ν a b x` with respect to any measure `μ`. -/
theorem aestronglyMeasurable_oneDimPoincareKernel (ν : Measure ℝ) (a b x : ℝ) (μ : Measure ℝ) :
    AEStronglyMeasurable (oneDimPoincareKernel ν a b x) μ :=
  (measurable_oneDimPoincareKernel ν a b x).aestronglyMeasurable

private lemma measurable_measure_Icc_right (ν : Measure ℝ) (a : ℝ) :
    Measurable (fun x : ℝ ↦ ν (Icc a x)) :=
  Monotone.measurable fun _ _ hxy ↦ measure_mono (Icc_subset_Icc_right hxy)

private lemma measurable_measure_Icc_left (ν : Measure ℝ) (b : ℝ) :
    Measurable (fun x : ℝ ↦ ν (Icc x b)) :=
  Antitone.measurable fun _ _ hxy ↦ measure_mono (Icc_subset_Icc_left hxy)

/-- Joint measurability of `(y, x) ↦ oneDimPoincareKernel ν a b x y` on `ℝ × ℝ`. -/
theorem measurable_oneDimPoincareKernel_uncurry (ν : Measure ℝ) (a b : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ oneDimPoincareKernel ν a b p.2 p.1) := by
  have h1 : Measurable (fun x : ℝ ↦ ν.real (Icc a x)) :=
    ENNReal.measurable_toReal.comp (measurable_measure_Icc_right ν a)
  have h2 : Measurable (fun x : ℝ ↦ ν.real (Icc x b)) :=
    ENNReal.measurable_toReal.comp (measurable_measure_Icc_left ν b)
  have hm1 : Measurable
      (fun p : ℝ × ℝ ↦ (Icc p.2 b).indicator (fun _ ↦ ν.real (Icc a p.2)) p.1) := by
    have heq : (fun p : ℝ × ℝ ↦ (Icc p.2 b).indicator (fun _ ↦ ν.real (Icc a p.2)) p.1) =
        {p : ℝ × ℝ | p.2 ≤ p.1 ∧ p.1 ≤ b}.indicator (fun p : ℝ × ℝ ↦ ν.real (Icc a p.2)) := by
      ext p
      by_cases h : p.2 ≤ p.1 ∧ p.1 ≤ b <;> simp [h]
    rw [heq]
    exact (h1.comp measurable_snd).indicator
      ((measurableSet_le measurable_snd measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const))
  have hm2 : Measurable
      (fun p : ℝ × ℝ ↦ (Icc a p.2).indicator (fun _ ↦ ν.real (Icc p.2 b)) p.1) := by
    have heq : (fun p : ℝ × ℝ ↦ (Icc a p.2).indicator (fun _ ↦ ν.real (Icc p.2 b)) p.1) =
        {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ p.2}.indicator (fun p : ℝ × ℝ ↦ ν.real (Icc p.2 b)) := by
      ext p
      by_cases h : a ≤ p.1 ∧ p.1 ≤ p.2 <;> simp [h]
    rw [heq]
    exact (h2.comp measurable_snd).indicator
      ((measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst measurable_snd))
  exact hm1.sub hm2

/-- Pointwise extended-norm bound on `oneDimPoincareKernel ν a b x y` when `ν (Icc a b) ≠ ∞`. -/
theorem enorm_oneDimPoincareKernel_le {ν : Measure ℝ} {a b x y : ℝ} (hx : x ∈ Icc a b)
    (hν : ν (Icc a b) ≠ ∞) :
    ‖oneDimPoincareKernel ν a b x y‖ₑ ≤ ν (Icc a x) + ν (Icc x b) := by
  have hfin1 : ν (Icc a x) ≠ ∞ :=
    ne_top_of_le_ne_top hν (measure_mono (Icc_subset_Icc_right hx.2))
  have hfin2 : ν (Icc x b) ≠ ∞ :=
    ne_top_of_le_ne_top hν (measure_mono (Icc_subset_Icc_left hx.1))
  have hle1 : ‖(Icc x b).indicator (fun _ ↦ ν.real (Icc a x)) y‖ₑ ≤ ν (Icc a x) := by
    by_cases hy : y ∈ Icc x b
    · rw [indicator_of_mem hy, measureReal_def, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hfin1]
    · simp [indicator_of_notMem hy]
  have hle2 : ‖(Icc a x).indicator (fun _ ↦ ν.real (Icc x b)) y‖ₑ ≤ ν (Icc x b) := by
    by_cases hy : y ∈ Icc a x
    · rw [indicator_of_mem hy, measureReal_def, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hfin2]
    · simp [indicator_of_notMem hy]
  rw [oneDimPoincareKernel_apply]
  exact (eNorm_sub_le).trans (add_le_add hle1 hle2)

end Kernel

section Constants

/-- The **essential-supremum $p = 1$ weighted Orlicz–Poincaré constant**
`(ν [a, b])⁻¹ * essSup_{x ∈ (a, b)} (‖oneDimPoincareKernel ν a b x‖_{L^Φ(μ|[a,b])} / w x)`. -/
def poincareConstOneEss (Φ : ℝ≥0 → ℝ≥0∞) (μ ν : Measure ℝ) (w : ℝ → ℝ≥0∞)
    (a b : ℝ) : ℝ≥0∞ :=
  (ν (Icc a b))⁻¹ *
    essSup (fun x ↦ eLuxemburgNorm Φ (oneDimPoincareKernel ν a b x)
      (μ.restrict (Icc a b)) / w x) (volume.restrict (Ioo a b))

/-- Definitional unfolding of `MeasureTheory.poincareConstOneEss`. -/
theorem poincareConstOneEss_def (Φ : ℝ≥0 → ℝ≥0∞) (μ ν : Measure ℝ) (w : ℝ → ℝ≥0∞)
    (a b : ℝ) :
    poincareConstOneEss Φ μ ν w a b =
      (ν (Icc a b))⁻¹ *
        essSup (fun x ↦ eLuxemburgNorm Φ (oneDimPoincareKernel ν a b x)
          (μ.restrict (Icc a b)) / w x) (volume.restrict (Ioo a b)) := (rfl)

/-- The **pointwise-supremum $p = 1$ weighted Orlicz–Poincaré constant**
`(ν [a, b])⁻¹ * ⨆ x ∈ (a, b), (‖oneDimPoincareKernel ν a b x‖_{L^Φ(μ|[a,b])} / w x)`. -/
def poincareConstOne (Φ : ℝ≥0 → ℝ≥0∞) (μ ν : Measure ℝ) (w : ℝ → ℝ≥0∞)
    (a b : ℝ) : ℝ≥0∞ :=
  (ν (Icc a b))⁻¹ *
    ⨆ x ∈ Ioo a b, eLuxemburgNorm Φ (oneDimPoincareKernel ν a b x)
      (μ.restrict (Icc a b)) / w x

/-- Definitional unfolding of `MeasureTheory.poincareConstOne`. -/
theorem poincareConstOne_def (Φ : ℝ≥0 → ℝ≥0∞) (μ ν : Measure ℝ) (w : ℝ → ℝ≥0∞)
    (a b : ℝ) :
    poincareConstOne Φ μ ν w a b =
      (ν (Icc a b))⁻¹ *
        ⨆ x ∈ Ioo a b, eLuxemburgNorm Φ (oneDimPoincareKernel ν a b x)
          (μ.restrict (Icc a b)) / w x := (rfl)

/-- The essential-supremum $p = 1$ constant is always bounded above by the pointwise-supremum
constant `poincareConstOne`. -/
theorem poincareConstOneEss_le_poincareConstOne (Φ : ℝ≥0 → ℝ≥0∞) (μ ν : Measure ℝ)
    (w : ℝ → ℝ≥0∞) (a b : ℝ) :
    poincareConstOneEss Φ μ ν w a b ≤ poincareConstOne Φ μ ν w a b := by
  rw [poincareConstOneEss_def, poincareConstOne_def]
  refine mul_le_mul_of_nonneg_left (essSup_le_of_ae_le _ ?_) zero_le
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_
  exact le_iSup₂ (f := fun x _ ↦
    eLuxemburgNorm Φ (oneDimPoincareKernel ν a b x) (μ.restrict (Icc a b)) / w x) x hx

/-- The **left Muckenhoupt–Hardy sufficiency constant** for `1 < p`:
`(ν [a, b])⁻¹ * ⨆ x ∈ (a, b), [Φ⁻¹(μ[x, b]^{-1/2})]^{-2} *`
`(∫_a^x ν[a, t]^{p'} w(t)^{1 - p'} dt)^{1/p'}` where `p' = p / (p - 1)`. -/
def poincareLeftConst (Φ : ℝ≥0 → ℝ≥0∞) (μ ν : Measure ℝ) (w : ℝ → ℝ≥0∞)
    (p a b : ℝ) : ℝ≥0∞ :=
  (ν (Icc a b))⁻¹ * ⨆ x ∈ Ioo a b,
    (youngInvENN Φ ((μ (Icc x b)) ^ (1 / 2 : ℝ))⁻¹)⁻¹ ^ 2 *
      (∫⁻ t in Ioo a x, ν (Icc a t) ^ (p / (p - 1)) * w t ^ (1 - p / (p - 1))) ^
        (1 / (p / (p - 1)))

/-- Definitional unfolding of `MeasureTheory.poincareLeftConst`. -/
theorem poincareLeftConst_def (Φ : ℝ≥0 → ℝ≥0∞) (μ ν : Measure ℝ) (w : ℝ → ℝ≥0∞)
    (p a b : ℝ) :
    poincareLeftConst Φ μ ν w p a b =
      (ν (Icc a b))⁻¹ * ⨆ x ∈ Ioo a b,
        (youngInvENN Φ ((μ (Icc x b)) ^ (1 / 2 : ℝ))⁻¹)⁻¹ ^ 2 *
          (∫⁻ t in Ioo a x, ν (Icc a t) ^ (p / (p - 1)) * w t ^ (1 - p / (p - 1))) ^
            (1 / (p / (p - 1))) := (rfl)

/-- The **right Muckenhoupt–Hardy sufficiency constant** for `1 < p`:
`(ν [a, b])⁻¹ * ⨆ x ∈ (a, b), [Φ⁻¹(μ[a, x]^{-1/2})]^{-2} *`
`(∫_x^b ν[t, b]^{p'} w(t)^{1 - p'} dt)^{1/p'}` where `p' = p / (p - 1)`. -/
def poincareRightConst (Φ : ℝ≥0 → ℝ≥0∞) (μ ν : Measure ℝ) (w : ℝ → ℝ≥0∞)
    (p a b : ℝ) : ℝ≥0∞ :=
  (ν (Icc a b))⁻¹ * ⨆ x ∈ Ioo a b,
    (youngInvENN Φ ((μ (Icc a x)) ^ (1 / 2 : ℝ))⁻¹)⁻¹ ^ 2 *
      (∫⁻ t in Ioo x b, ν (Icc t b) ^ (p / (p - 1)) * w t ^ (1 - p / (p - 1))) ^
        (1 / (p / (p - 1)))

/-- Definitional unfolding of `MeasureTheory.poincareRightConst`. -/
theorem poincareRightConst_def (Φ : ℝ≥0 → ℝ≥0∞) (μ ν : Measure ℝ) (w : ℝ → ℝ≥0∞)
    (p a b : ℝ) :
    poincareRightConst Φ μ ν w p a b =
      (ν (Icc a b))⁻¹ * ⨆ x ∈ Ioo a b,
        (youngInvENN Φ ((μ (Icc a x)) ^ (1 / 2 : ℝ))⁻¹)⁻¹ ^ 2 *
          (∫⁻ t in Ioo x b, ν (Icc t b) ^ (p / (p - 1)) * w t ^ (1 - p / (p - 1))) ^
            (1 / (p / (p - 1))) := (rfl)

/-- The **unified weighted Orlicz–Poincaré sufficiency constant** `K_{p, Φ}(μ, ν, w)` on `[a, b]`,
equal to `poincareConstOne` for `p ≤ 1` and `poincareLeftConst + poincareRightConst` for `1 < p`.
-/
def poincareConst (Φ : ℝ≥0 → ℝ≥0∞) (μ ν : Measure ℝ) (w : ℝ → ℝ≥0∞)
    (p a b : ℝ) : ℝ≥0∞ :=
  if p ≤ 1 then poincareConstOne Φ μ ν w a b
  else poincareLeftConst Φ μ ν w p a b + poincareRightConst Φ μ ν w p a b

/-- Definitional unfolding of `MeasureTheory.poincareConst`. -/
theorem poincareConst_def (Φ : ℝ≥0 → ℝ≥0∞) (μ ν : Measure ℝ) (w : ℝ → ℝ≥0∞)
    (p a b : ℝ) :
    poincareConst Φ μ ν w p a b =
      if p ≤ 1 then poincareConstOne Φ μ ν w a b
      else poincareLeftConst Φ μ ν w p a b + poincareRightConst Φ μ ν w p a b := (rfl)

/-- At `p = 1`, `poincareConst` simplifies to `poincareConstOne`. -/
@[simp, grind =]
theorem poincareConst_one (Φ : ℝ≥0 → ℝ≥0∞) (μ ν : Measure ℝ) (w : ℝ → ℝ≥0∞)
    (a b : ℝ) :
    poincareConst Φ μ ν w 1 a b = poincareConstOne Φ μ ν w a b := by
  rw [poincareConst_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]

/-- For `1 < p`, `poincareConst` equals `poincareLeftConst + poincareRightConst`. -/
theorem poincareConst_of_one_lt {Φ : ℝ≥0 → ℝ≥0∞} {μ ν : Measure ℝ} {w : ℝ → ℝ≥0∞}
    {p a b : ℝ} (hp : 1 < p) :
    poincareConst Φ μ ν w p a b =
      poincareLeftConst Φ μ ν w p a b + poincareRightConst Φ μ ν w p a b := by
  rw [poincareConst_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp.not_ge]

/-- The **left Muckenhoupt–Hardy necessity constant** for `1 < p`:
`(ν [a, b])⁻¹ * ⨆ x ∈ (a, b), [Φ⁻¹(μ[x, b]^{-1})]^{-1} *`
`(∫_a^x ν[a, t]^{p'} w(t)^{1 - p'} dt)^{1/p'}`. -/
def poincareTildeLeftConst (Φ : ℝ≥0 → ℝ≥0∞) (μ ν : Measure ℝ) (w : ℝ → ℝ≥0∞)
    (p a b : ℝ) : ℝ≥0∞ :=
  (ν (Icc a b))⁻¹ * ⨆ x ∈ Ioo a b,
    (youngInvENN Φ (μ (Icc x b))⁻¹)⁻¹ *
      (∫⁻ t in Ioo a x, ν (Icc a t) ^ (p / (p - 1)) * w t ^ (1 - p / (p - 1))) ^
        (1 / (p / (p - 1)))

/-- Definitional unfolding of `MeasureTheory.poincareTildeLeftConst`. -/
theorem poincareTildeLeftConst_def (Φ : ℝ≥0 → ℝ≥0∞) (μ ν : Measure ℝ) (w : ℝ → ℝ≥0∞)
    (p a b : ℝ) :
    poincareTildeLeftConst Φ μ ν w p a b =
      (ν (Icc a b))⁻¹ * ⨆ x ∈ Ioo a b,
        (youngInvENN Φ (μ (Icc x b))⁻¹)⁻¹ *
          (∫⁻ t in Ioo a x, ν (Icc a t) ^ (p / (p - 1)) * w t ^ (1 - p / (p - 1))) ^
            (1 / (p / (p - 1))) := (rfl)

/-- The **right Muckenhoupt–Hardy necessity constant** for `1 < p`:
`(ν [a, b])⁻¹ * ⨆ x ∈ (a, b), [Φ⁻¹(μ[a, x]^{-1})]^{-1} *`
`(∫_x^b ν[t, b]^{p'} w(t)^{1 - p'} dt)^{1/p'}`. -/
def poincareTildeRightConst (Φ : ℝ≥0 → ℝ≥0∞) (μ ν : Measure ℝ) (w : ℝ → ℝ≥0∞)
    (p a b : ℝ) : ℝ≥0∞ :=
  (ν (Icc a b))⁻¹ * ⨆ x ∈ Ioo a b,
    (youngInvENN Φ (μ (Icc a x))⁻¹)⁻¹ *
      (∫⁻ t in Ioo x b, ν (Icc t b) ^ (p / (p - 1)) * w t ^ (1 - p / (p - 1))) ^
        (1 / (p / (p - 1)))

/-- Definitional unfolding of `MeasureTheory.poincareTildeRightConst`. -/
theorem poincareTildeRightConst_def (Φ : ℝ≥0 → ℝ≥0∞) (μ ν : Measure ℝ) (w : ℝ → ℝ≥0∞)
    (p a b : ℝ) :
    poincareTildeRightConst Φ μ ν w p a b =
      (ν (Icc a b))⁻¹ * ⨆ x ∈ Ioo a b,
        (youngInvENN Φ (μ (Icc a x))⁻¹)⁻¹ *
          (∫⁻ t in Ioo x b, ν (Icc t b) ^ (p / (p - 1)) * w t ^ (1 - p / (p - 1))) ^
            (1 / (p / (p - 1))) := (rfl)

/-- The **unified weighted Orlicz–Poincaré necessity constant** `\widetilde{K}_{p, Φ}(μ, ν, w)`,
equal to `poincareConstOne` for `p ≤ 1` and `poincareTildeLeftConst + poincareTildeRightConst` for
`1 < p`. -/
def poincareTildeConst (Φ : ℝ≥0 → ℝ≥0∞) (μ ν : Measure ℝ) (w : ℝ → ℝ≥0∞)
    (p a b : ℝ) : ℝ≥0∞ :=
  if p ≤ 1 then poincareConstOne Φ μ ν w a b
  else poincareTildeLeftConst Φ μ ν w p a b + poincareTildeRightConst Φ μ ν w p a b

/-- Definitional unfolding of `MeasureTheory.poincareTildeConst`. -/
theorem poincareTildeConst_def (Φ : ℝ≥0 → ℝ≥0∞) (μ ν : Measure ℝ) (w : ℝ → ℝ≥0∞)
    (p a b : ℝ) :
    poincareTildeConst Φ μ ν w p a b =
      if p ≤ 1 then poincareConstOne Φ μ ν w a b
      else poincareTildeLeftConst Φ μ ν w p a b + poincareTildeRightConst Φ μ ν w p a b := (rfl)

/-- At `p = 1`, `poincareTildeConst` simplifies to `poincareConstOne`. -/
@[simp, grind =]
theorem poincareTildeConst_one (Φ : ℝ≥0 → ℝ≥0∞) (μ ν : Measure ℝ) (w : ℝ → ℝ≥0∞)
    (a b : ℝ) :
    poincareTildeConst Φ μ ν w 1 a b = poincareConstOne Φ μ ν w a b := by
  rw [poincareTildeConst_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]

/-- For `1 < p`, `poincareTildeConst` equals `poincareTildeLeftConst + poincareTildeRightConst`. -/
theorem poincareTildeConst_of_one_lt {Φ : ℝ≥0 → ℝ≥0∞} {μ ν : Measure ℝ} {w : ℝ → ℝ≥0∞}
    {p a b : ℝ} (hp : 1 < p) :
    poincareTildeConst Φ μ ν w p a b =
      poincareTildeLeftConst Φ μ ν w p a b + poincareTildeRightConst Φ μ ν w p a b := by
  rw [poincareTildeConst_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp.not_ge]

/-- The auxiliary constant `C_0(Φ) = 2 [Φ⁻¹(1/2)]⁻¹` appearing in $p > 1$ Orlicz–Poincaré
sufficiency. -/
def poincareC0 (Φ : ℝ≥0 → ℝ≥0∞) : ℝ≥0∞ :=
  2 * (youngInvENN Φ (1 / 2))⁻¹

/-- Definitional unfolding of `MeasureTheory.poincareC0`. -/
theorem poincareC0_def (Φ : ℝ≥0 → ℝ≥0∞) :
    poincareC0 Φ = 2 * (youngInvENN Φ (1 / 2))⁻¹ := (rfl)

/-- For an invertible Young function `Φ`, `0 < poincareC0 Φ`. -/
theorem poincareC0_pos {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ) : 0 < poincareC0 Φ := by
  rw [poincareC0_def]
  have hlt : youngInvENN Φ (1 / 2) < ⊤ :=
    hΦ.youngInvENN_lt_top (ENNReal.div_lt_top ENNReal.one_ne_top (by norm_num))
  exact ENNReal.mul_pos (by norm_num) (ENNReal.inv_ne_zero.2 hlt.ne)

/-- For an invertible Young function `Φ`, `poincareC0 Φ < ∞`. -/
theorem poincareC0_lt_top {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ) : poincareC0 Φ < ⊤ := by
  rw [poincareC0_def]
  have hpos : 0 < youngInvENN Φ (1 / 2) :=
    hΦ.youngInvENN_pos (ENNReal.div_pos one_ne_zero (by norm_num))
  exact ENNReal.mul_lt_top (by norm_num) (ENNReal.inv_lt_top.2 hpos)

end Constants

section Comparisons

private lemma inv_youngInvENN_le_inv_sq_half {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ)
    (hsub : IsSubmultiplicativeYoung Φ) (m : ℝ≥0∞) :
    (youngInvENN Φ m⁻¹)⁻¹ ≤ (youngInvENN Φ (m ^ (1 / 2 : ℝ))⁻¹)⁻¹ ^ 2 := by
  have hsq : ((m ^ (1 / 2 : ℝ))⁻¹) ^ 2 = m⁻¹ := by
    rw [← ENNReal.inv_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hle : (youngInvENN Φ (m ^ (1 / 2 : ℝ))⁻¹) ^ 2 ≤ youngInvENN Φ m⁻¹ := by
    simpa only [hsq] using
      hΦ.youngInvENN_sq_le_youngInvENN_sq_arg hsub ((m ^ (1 / 2 : ℝ))⁻¹)
  rw [← ENNReal.inv_pow]
  exact ENNReal.inv_le_inv.2 hle

/-- Left necessity constant is bounded above by the left sufficiency constant for an invertible
submultiplicative Young function. -/
theorem poincareTildeLeftConst_le_poincareLeftConst {Φ : ℝ≥0 → ℝ≥0∞}
    (hΦ : IsInvertibleYoung Φ) (hsub : IsSubmultiplicativeYoung Φ)
    (μ ν : Measure ℝ) (w : ℝ → ℝ≥0∞) (p a b : ℝ) :
    poincareTildeLeftConst Φ μ ν w p a b ≤ poincareLeftConst Φ μ ν w p a b := by
  rw [poincareTildeLeftConst_def, poincareLeftConst_def]
  refine mul_le_mul_of_nonneg_left (iSup₂_mono fun x _ ↦ ?_) zero_le
  exact mul_le_mul_of_nonneg_right (inv_youngInvENN_le_inv_sq_half hΦ hsub (μ (Icc x b))) zero_le

/-- Right necessity constant is bounded above by the right sufficiency constant for an invertible
submultiplicative Young function. -/
theorem poincareTildeRightConst_le_poincareRightConst {Φ : ℝ≥0 → ℝ≥0∞}
    (hΦ : IsInvertibleYoung Φ) (hsub : IsSubmultiplicativeYoung Φ)
    (μ ν : Measure ℝ) (w : ℝ → ℝ≥0∞) (p a b : ℝ) :
    poincareTildeRightConst Φ μ ν w p a b ≤ poincareRightConst Φ μ ν w p a b := by
  rw [poincareTildeRightConst_def, poincareRightConst_def]
  refine mul_le_mul_of_nonneg_left (iSup₂_mono fun x _ ↦ ?_) zero_le
  exact mul_le_mul_of_nonneg_right (inv_youngInvENN_le_inv_sq_half hΦ hsub (μ (Icc a x))) zero_le

/-- For every invertible submultiplicative Young function `Φ`, `\widetilde{K}_{p, Φ} ≤ K_{p, Φ}`.
-/
theorem poincareTildeConst_le_poincareConst {Φ : ℝ≥0 → ℝ≥0∞}
    (hΦ : IsInvertibleYoung Φ) (hsub : IsSubmultiplicativeYoung Φ)
    (μ ν : Measure ℝ) (w : ℝ → ℝ≥0∞) (p a b : ℝ) :
    poincareTildeConst Φ μ ν w p a b ≤ poincareConst Φ μ ν w p a b := by
  by_cases hp : p ≤ 1
  · simp [poincareTildeConst_def, poincareConst_def, hp]
  · rw [poincareTildeConst_def, poincareConst_def]
    split_ifs
    exact add_le_add (poincareTildeLeftConst_le_poincareLeftConst hΦ hsub μ ν w p a b)
      (poincareTildeRightConst_le_poincareRightConst hΦ hsub μ ν w p a b)

private lemma inv_youngInvENN_powerYoung_eq {q : ℝ} (hq : 1 ≤ q) (m : ℝ≥0∞) :
    (youngInvENN (powerYoung q) (m ^ (1 / 2 : ℝ))⁻¹)⁻¹ ^ 2 =
      (youngInvENN (powerYoung q) m⁻¹)⁻¹ := by
  rw [youngInvENN_powerYoung hq, youngInvENN_powerYoung hq,
    ENNReal.inv_rpow, inv_inv, ENNReal.inv_rpow, inv_inv,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  congr 1; push_cast; ring

/-- When `Φ = powerYoung q` (`1 ≤ q`), `poincareConst` equals `poincareTildeConst` identically. -/
theorem poincareConst_powerYoung_eq_poincareTildeConst {q : ℝ} (hq : 1 ≤ q)
    (μ ν : Measure ℝ) (w : ℝ → ℝ≥0∞) (p a b : ℝ) :
    poincareConst (powerYoung q) μ ν w p a b = poincareTildeConst (powerYoung q) μ ν w p a b := by
  by_cases hp : p ≤ 1
  · simp [poincareConst_def, poincareTildeConst_def, hp]
  · rw [poincareConst_def, poincareTildeConst_def]
    split_ifs
    rw [poincareLeftConst_def, poincareRightConst_def,
      poincareTildeLeftConst_def, poincareTildeRightConst_def]
    simp_rw [inv_youngInvENN_powerYoung_eq hq]

private def halfPowerTwo : ℝ≥0 → ℝ≥0∞ :=
  fun t ↦ ((1 / 2 : ℝ≥0) : ℝ≥0∞) * powerYoung 2 t

private lemma isInvertibleYoung_halfPowerTwo : IsInvertibleYoung halfPowerTwo := by
  have h2 := isInvertibleYoung_powerYoung (p := 2) (by norm_num)
  refine isInvertibleYoung_iff.2 ⟨isYoungFunction_iff.2 ⟨?_, ?_, ?_, ⟨⟨1, zero_lt_one, ?_⟩,
      ⟨2, ?_⟩⟩⟩, ?_, ?_⟩
  · simp [halfPowerTwo]
  · intro a b t₁ t₂ ht
    have hc := h2.isYoungFunction.convex_le (a := a) (b := b) ht
    simp only [halfPowerTwo]
    calc ((1 / 2 : ℝ≥0) : ℝ≥0∞) * powerYoung 2 (t₁ * a + t₂ * b)
        ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) * ((t₁ : ℝ≥0∞) * powerYoung 2 a +
            (t₂ : ℝ≥0∞) * powerYoung 2 b) :=
          mul_le_mul_of_nonneg_left hc zero_le
      _ = (t₁ : ℝ≥0∞) * (((1 / 2 : ℝ≥0) : ℝ≥0∞) * powerYoung 2 a) +
            (t₂ : ℝ≥0∞) * (((1 / 2 : ℝ≥0) : ℝ≥0∞) * powerYoung 2 b) := by ring
  · intro x
    exact ENNReal.Tendsto.const_mul (h2.isYoungFunction.continuousWithinAt_Iic x)
      (Or.inr ENNReal.coe_ne_top)
  · simp [halfPowerTwo]
  · simp only [halfPowerTwo, powerYoung_apply]
    exact ENNReal.mul_pos (by norm_num) (by norm_num)
  · intro t; exact ENNReal.mul_lt_top ENNReal.coe_lt_top (h2.lt_top t)
  · intro t ht; exact ENNReal.mul_pos (by norm_num) (h2.pos_of_pos ht).ne'

private lemma youngInvENN_halfPowerTwo (y : ℝ≥0∞) :
    youngInvENN halfPowerTwo y = (2 * y) ^ (1 / 2 : ℝ) := by
  have hinv := isInvertibleYoung_halfPowerTwo
  have hext : extendYoung halfPowerTwo ((2 * y) ^ (1 / 2 : ℝ)) = y := by
    cases y with
    | top =>
      rw [ENNReal.mul_top (by norm_num : (2 : ℝ≥0∞) ≠ 0),
        ENNReal.top_rpow_of_pos (by norm_num), extendYoung_top]
    | coe r =>
      have hr : (2 * (r : ℝ≥0∞)) ^ (1 / 2 : ℝ) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
          ENNReal.coe_ne_top)
      lift (2 * (r : ℝ≥0∞)) ^ (1 / 2 : ℝ) to ℝ≥0 using hr with s hs
      rw [extendYoung_coe, halfPowerTwo, powerYoung_apply, hs, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
        ← ENNReal.coe_ofNat (n := 2), ← mul_assoc, ← ENNReal.coe_mul,
        show (1 / 2 : ℝ≥0) * 2 = 1 by norm_num, ENNReal.coe_one, one_mul]
  calc youngInvENN halfPowerTwo y
      = youngInvENN halfPowerTwo (extendYoung halfPowerTwo ((2 * y) ^ (1 / 2 : ℝ))) := by
        rw [hext]
    _ = (2 * y) ^ (1 / 2 : ℝ) := hinv.youngInvENN_extendYoung _

/-- **Sharpness of submultiplicativity in `poincareTildeConst_le_poincareConst`**: for the
invertible (non-submultiplicative) Young function `Φ(t) = (1/2) t^2` on `[0, 1]` with unit
Lebesgue weights and `p = 2`, the inequality reverses strictly:
`0 < K_{2, Φ} < \widetilde{K}_{2, Φ} < ∞`. -/
theorem poincareConst_half_powerYoung_two_lt_tilde :
    let Φ : ℝ≥0 → ℝ≥0∞ := fun t ↦ ((1 / 2 : ℝ≥0) : ℝ≥0∞) * powerYoung 2 t
    let μ : Measure ℝ := volume.restrict (Icc 0 1)
    let w : ℝ → ℝ≥0∞ := fun _ ↦ 1
    0 < poincareConst Φ μ μ w 2 0 1 ∧
      poincareConst Φ μ μ w 2 0 1 < poincareTildeConst Φ μ μ w 2 0 1 ∧
      poincareTildeConst Φ μ μ w 2 0 1 < ⊤ := by
  intro Φ μ w
  have hc : Φ = halfPowerTwo := rfl
  rw [hc]
  have h2half_ne0 : (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
  have h2half_netop : (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofNat_ne_top
  have hscale (m : ℝ≥0∞) :
      (youngInvENN halfPowerTwo ((m ^ (1 / 2 : ℝ))⁻¹))⁻¹ ^ 2 =
        ((2 : ℝ≥0∞) ^ (1 / 2 : ℝ))⁻¹ * (youngInvENN halfPowerTwo m⁻¹)⁻¹ := by
    rw [youngInvENN_halfPowerTwo, youngInvENN_halfPowerTwo,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.mul_inv (Or.inl h2half_ne0) (Or.inl h2half_netop),
      ENNReal.mul_inv (Or.inl h2half_ne0) (Or.inl h2half_netop),
      mul_pow]
    have hm_pow : (((m ^ (1 / 2 : ℝ))⁻¹ ^ (1 / 2 : ℝ))⁻¹) ^ 2 = (m⁻¹ ^ (1 / 2 : ℝ))⁻¹ := by
      rw [← ENNReal.inv_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        ENNReal.inv_rpow, ENNReal.inv_rpow]
      norm_num
    rw [hm_pow, sq, mul_assoc]
  have hconst_eq : poincareConst halfPowerTwo μ μ w 2 0 1 =
      ((2 : ℝ≥0∞) ^ (1 / 2 : ℝ))⁻¹ * poincareTildeConst halfPowerTwo μ μ w 2 0 1 := by
    rw [poincareConst_of_one_lt (by norm_num), poincareTildeConst_of_one_lt (by norm_num),
      poincareLeftConst_def, poincareRightConst_def,
      poincareTildeLeftConst_def, poincareTildeRightConst_def]
    simp_rw [hscale, mul_assoc]
    have hpull : ∀ f : ℝ → ℝ≥0∞,
        ⨆ x ∈ Ioo (0 : ℝ) 1, ((2 : ℝ≥0∞) ^ (1 / 2 : ℝ))⁻¹ * f x =
          ((2 : ℝ≥0∞) ^ (1 / 2 : ℝ))⁻¹ * ⨆ x ∈ Ioo (0 : ℝ) 1, f x := fun f ↦ by
      simp_rw [← ENNReal.mul_iSup]
    rw [hpull, hpull, mul_left_comm _ ((2 : ℝ≥0∞) ^ (1 / 2 : ℝ))⁻¹,
      mul_left_comm _ ((2 : ℝ≥0∞) ^ (1 / 2 : ℝ))⁻¹, mul_add]
  have hμ_univ : μ (Icc 0 1) = 1 := by
    rw [Measure.restrict_apply measurableSet_Icc, inter_self, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one]
  have hpos_tilde : 0 < poincareTildeConst halfPowerTwo μ μ w 2 0 1 := by
    rw [poincareTildeConst_of_one_lt (by norm_num)]
    refine lt_of_lt_of_le ?_ le_self_add
    rw [poincareTildeLeftConst_def, hμ_univ, inv_one, one_mul]
    have hhalf_mem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    refine lt_of_lt_of_le ?_ (le_iSup₂ (1 / 2 : ℝ) hhalf_mem)
    have hμ_half : μ (Icc (1 / 2 : ℝ) 1) = (1 / 2 : ℝ≥0∞) := by
      have hinter : Icc (1 / 2 : ℝ) 1 ∩ Icc 0 1 = Icc (1 / 2) 1 :=
        inter_eq_left.2 (Icc_subset_Icc_left (by norm_num))
      rw [Measure.restrict_apply measurableSet_Icc, hinter, Real.volume_Icc,
        show (1 - 1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.ofReal_ofNat, one_div]
    have hfac1 : 0 < (youngInvENN halfPowerTwo (μ (Icc (1 / 2 : ℝ) 1))⁻¹)⁻¹ := by
      rw [hμ_half, youngInvENN_halfPowerTwo]
      norm_num
    have hfac2 : 0 < (∫⁻ t in Ioo (0 : ℝ) (1 / 2),
        μ (Icc 0 t) ^ (2 / (2 - 1 : ℝ)) * w t ^ (1 - 2 / (2 - 1 : ℝ))) ^
          (1 / (2 / (2 - 1 : ℝ))) := by
      rw [show (2 / (2 - 1 : ℝ)) = 2 by norm_num, show (1 - (2 : ℝ)) = -1 by norm_num]
      refine ENNReal.rpow_pos ?_ ?_
      · have hsub : Ioo (1 / 4 : ℝ) (1 / 2) ⊆ Ioo (0 : ℝ) (1 / 2) :=
          Ioo_subset_Ioo_left (by norm_num)
        have hmono : ∫⁻ _ in Ioo (1 / 4 : ℝ) (1 / 2), (1 / 16 : ℝ≥0∞) ≤
            ∫⁻ t in Ioo (0 : ℝ) (1 / 2), μ (Icc 0 t) ^ (2 : ℝ) * w t ^ (-1 : ℝ) := by
          refine (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_).trans
            (lintegral_mono_set hsub)
          have hinter : Icc 0 t ∩ Icc 0 1 = Icc 0 t :=
            inter_eq_left.2 (Icc_subset_Icc_right (by linarith [ht.2]))
          rw [Measure.restrict_apply measurableSet_Icc, hinter, Real.volume_Icc, sub_zero]
          simp only [w, ENNReal.one_rpow, mul_one]
          calc (1 / 16 : ℝ≥0∞) = ENNReal.ofReal ((1 / 4 : ℝ) ^ (2 : ℝ)) := by
                rw [show (1 / 4 : ℝ) ^ (2 : ℝ) = 1 / 16 by norm_num,
                  ENNReal.ofReal_div_of_pos (by norm_num)]
                norm_num
            _ = (ENNReal.ofReal (1 / 4)) ^ (2 : ℝ) :=
                (ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)).symm
            _ ≤ (ENNReal.ofReal t) ^ (2 : ℝ) :=
              ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ht.1.le) (by norm_num)
        refine lt_of_lt_of_le ?_ hmono
        rw [setLIntegral_const, Real.volume_Ioo]
        exact ENNReal.mul_pos (by norm_num)
          (ENNReal.ofReal_pos.2 (by norm_num)).ne'
      · refine ne_of_lt (lt_of_le_of_lt
          (setLIntegral_mono' (g := fun _ ↦ (1 : ℝ≥0∞)) measurableSet_Ioo fun t ht ↦ ?_) ?_)
        · have hinter : Icc 0 t ∩ Icc 0 1 = Icc 0 t :=
            inter_eq_left.2 (Icc_subset_Icc_right (ht.2.le.trans (by norm_num)))
          rw [Measure.restrict_apply measurableSet_Icc, hinter, Real.volume_Icc, sub_zero]
          simp only [w, ENNReal.one_rpow, mul_one]
          exact ENNReal.rpow_le_one
            (ENNReal.ofReal_le_one.2 (ht.2.le.trans (by norm_num))) (by norm_num)
        · rw [setLIntegral_const, Real.volume_Ioo]; norm_num
    exact ENNReal.mul_pos hfac1.ne' hfac2.ne'
  have hfin_tilde : poincareTildeConst halfPowerTwo μ μ w 2 0 1 < ⊤ := by
    have hbound : ∀ x ∈ Ioo (0 : ℝ) 1,
        (youngInvENN halfPowerTwo (μ (Icc x 1))⁻¹)⁻¹ *
          (∫⁻ t in Ioo 0 x, μ (Icc 0 t) ^ (2 / (2 - 1 : ℝ)) * w t ^ (1 - 2 / (2 - 1 : ℝ))) ^
            (1 / (2 / (2 - 1 : ℝ))) ≤ 1 := fun x hx ↦ by
      have hμ_le1 : μ (Icc x 1) ≤ 1 := by
        rw [Measure.restrict_apply measurableSet_Icc]
        exact (measure_mono inter_subset_right).trans_eq
          (by rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one])
      have hInv_le : (youngInvENN halfPowerTwo (μ (Icc x 1))⁻¹)⁻¹ ≤ 1 := by
        have h1 : (youngInvENN halfPowerTwo 1⁻¹)⁻¹ ≤ 1 := by
          rw [inv_one, youngInvENN_halfPowerTwo, mul_one]
          exact ENNReal.inv_le_one.2 (ENNReal.one_le_rpow (by norm_num) (by norm_num))
        exact le_trans (ENNReal.inv_le_inv.2
          (monotone_youngInvENN _ (ENNReal.inv_le_inv.2 hμ_le1))) h1
      have hint_le : (∫⁻ t in Ioo 0 x, μ (Icc 0 t) ^ (2 / (2 - 1 : ℝ)) *
          w t ^ (1 - 2 / (2 - 1 : ℝ))) ^ (1 / (2 / (2 - 1 : ℝ))) ≤ 1 := by
        rw [show (2 / (2 - 1 : ℝ)) = 2 by norm_num, show (1 - (2 : ℝ)) = -1 by norm_num]
        refine ENNReal.rpow_le_one ?_ (by norm_num)
        have hpt : ∀ t ∈ Ioo 0 x, μ (Icc 0 t) ^ (2 : ℝ) * w t ^ (-1 : ℝ) ≤ 1 := fun t _ ↦ by
          have hmt : μ (Icc 0 t) ≤ 1 := by
            rw [Measure.restrict_apply measurableSet_Icc]
            exact (measure_mono inter_subset_right).trans_eq
              (by rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one])
          simp only [w, ENNReal.one_rpow, mul_one]
          exact ENNReal.rpow_le_one hmt (by norm_num)
        refine (setLIntegral_mono' measurableSet_Ioo hpt).trans ?_
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero, one_mul]
        exact ENNReal.ofReal_le_one.2 hx.2.le
      simpa using mul_le_mul' hInv_le hint_le
    have hboundR : ∀ x ∈ Ioo (0 : ℝ) 1,
        (youngInvENN halfPowerTwo (μ (Icc 0 x))⁻¹)⁻¹ *
          (∫⁻ t in Ioo x 1, μ (Icc t 1) ^ (2 / (2 - 1 : ℝ)) * w t ^ (1 - 2 / (2 - 1 : ℝ))) ^
            (1 / (2 / (2 - 1 : ℝ))) ≤ 1 := fun x hx ↦ by
      have hμ_le1 : μ (Icc 0 x) ≤ 1 := by
        rw [Measure.restrict_apply measurableSet_Icc]
        exact (measure_mono inter_subset_right).trans_eq
          (by rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one])
      have hInv_le : (youngInvENN halfPowerTwo (μ (Icc 0 x))⁻¹)⁻¹ ≤ 1 := by
        have h1 : (youngInvENN halfPowerTwo 1⁻¹)⁻¹ ≤ 1 := by
          rw [inv_one, youngInvENN_halfPowerTwo, mul_one]
          exact ENNReal.inv_le_one.2 (ENNReal.one_le_rpow (by norm_num) (by norm_num))
        exact le_trans (ENNReal.inv_le_inv.2
          (monotone_youngInvENN _ (ENNReal.inv_le_inv.2 hμ_le1))) h1
      have hint_le : (∫⁻ t in Ioo x 1, μ (Icc t 1) ^ (2 / (2 - 1 : ℝ)) *
          w t ^ (1 - 2 / (2 - 1 : ℝ))) ^ (1 / (2 / (2 - 1 : ℝ))) ≤ 1 := by
        rw [show (2 / (2 - 1 : ℝ)) = 2 by norm_num, show (1 - (2 : ℝ)) = -1 by norm_num]
        refine ENNReal.rpow_le_one ?_ (by norm_num)
        have hpt : ∀ t ∈ Ioo x 1, μ (Icc t 1) ^ (2 : ℝ) * w t ^ (-1 : ℝ) ≤ 1 := fun t _ ↦ by
          have hmt : μ (Icc t 1) ≤ 1 := by
            rw [Measure.restrict_apply measurableSet_Icc]
            exact (measure_mono inter_subset_right).trans_eq
              (by rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one])
          simp only [w, ENNReal.one_rpow, mul_one]
          exact ENNReal.rpow_le_one hmt (by norm_num)
        refine (setLIntegral_mono' measurableSet_Ioo hpt).trans ?_
        rw [setLIntegral_const, Real.volume_Ioo, one_mul, ENNReal.ofReal_le_one]
        linarith [hx.1]
      simpa using mul_le_mul' hInv_le hint_le
    rw [poincareTildeConst_of_one_lt (by norm_num), poincareTildeLeftConst_def,
      poincareTildeRightConst_def]
    simp_rw [hμ_univ, inv_one, one_mul]
    refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
    · exact lt_of_le_of_lt (iSup₂_le hbound) (by norm_num)
    · exact lt_of_le_of_lt (iSup₂_le hboundR) (by norm_num)
  have hlt_one : ((2 : ℝ≥0∞) ^ (1 / 2 : ℝ))⁻¹ < 1 := by
    rw [ENNReal.inv_lt_one]
    exact ENNReal.one_lt_rpow (by norm_num) (by norm_num)
  have hpos_const : 0 < poincareConst halfPowerTwo μ μ w 2 0 1 := by
    rw [hconst_eq]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.2 h2half_netop) hpos_tilde.ne'
  refine ⟨hpos_const, ?_, hfin_tilde⟩
  rw [hconst_eq]
  simpa only [one_mul] using ENNReal.mul_lt_mul_left hpos_tilde.ne' hfin_tilde.ne hlt_one

end Comparisons

section ReflectionSymmetry

private def reflectMeasEquiv (a b : ℝ) : ℝ ≃ᵐ ℝ where
  toFun t := a + b - t
  invFun t := a + b - t
  left_inv t := sub_sub_cancel (a + b) t
  right_inv t := sub_sub_cancel (a + b) t
  measurable_toFun := measurable_const.sub measurable_id
  measurable_invFun := measurable_const.sub measurable_id

private lemma measurePreserving_reflectMeasEquiv (a b : ℝ) :
    MeasurePreserving (reflectMeasEquiv a b) volume volume :=
  (volume : Measure ℝ).measurePreserving_sub_left (a + b)

private lemma preimage_reflect_Icc_right (a b x : ℝ) :
    (fun t : ℝ ↦ a + b - t) ⁻¹' Icc x b = Icc a (a + b - x) := by
  ext t; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith

private lemma preimage_reflect_Icc_left (a b x : ℝ) :
    (fun t : ℝ ↦ a + b - t) ⁻¹' Icc a x = Icc (a + b - x) b := by
  ext t; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith

private lemma preimage_reflect_Ioo_right (a b x : ℝ) :
    (fun t : ℝ ↦ a + b - t) ⁻¹' Ioo x b = Ioo a (a + b - x) := by
  ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith

/-- Exact reflection identity for `oneDimPoincareKernel` under `t ↦ a + b - t`. -/
theorem oneDimPoincareKernel_reflect (ν : Measure ℝ) (a b x y : ℝ) :
    oneDimPoincareKernel ν a b (a + b - x) (a + b - y) =
      -oneDimPoincareKernel (ν.map (fun t ↦ a + b - t)) a b x y := by
  have hm : Measurable (fun t : ℝ ↦ a + b - t) := measurable_const.sub measurable_id
  have h1 : (ν.map (fun t ↦ a + b - t)).real (Icc a x) = ν.real (Icc (a + b - x) b) := by
    rw [measureReal_def, Measure.map_apply hm measurableSet_Icc,
      preimage_reflect_Icc_left, measureReal_def]
  have h2 : (ν.map (fun t ↦ a + b - t)).real (Icc x b) = ν.real (Icc a (a + b - x)) := by
    rw [measureReal_def, Measure.map_apply hm measurableSet_Icc,
      preimage_reflect_Icc_right, measureReal_def]
  have hi1 : (Icc (a + b - x) b).indicator (fun _ ↦ ν.real (Icc a (a + b - x))) (a + b - y) =
      (Icc a x).indicator (fun _ ↦ (ν.map (fun t ↦ a + b - t)).real (Icc x b)) y := by
    by_cases hy : y ∈ Icc a x
    · have hy' : a + b - y ∈ Icc (a + b - x) b := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      rw [indicator_of_mem hy', indicator_of_mem hy, h2]
    · have hy' : a + b - y ∉ Icc (a + b - x) b := fun h ↦
        hy ⟨by linarith [h.2], by linarith [h.1]⟩
      rw [indicator_of_notMem hy', indicator_of_notMem hy]
  have hi2 : (Icc a (a + b - x)).indicator (fun _ ↦ ν.real (Icc (a + b - x) b)) (a + b - y) =
      (Icc x b).indicator (fun _ ↦ (ν.map (fun t ↦ a + b - t)).real (Icc a x)) y := by
    by_cases hy : y ∈ Icc x b
    · have hy' : a + b - y ∈ Icc a (a + b - x) := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      rw [indicator_of_mem hy', indicator_of_mem hy, h1]
    · have hy' : a + b - y ∉ Icc a (a + b - x) := fun h ↦
        hy ⟨by linarith [h.2], by linarith [h.1]⟩
      rw [indicator_of_notMem hy', indicator_of_notMem hy]
  rw [oneDimPoincareKernel_apply, oneDimPoincareKernel_apply, hi1, hi2]
  ring

private lemma map_reflect_Icc (ν : Measure ℝ) (a b : ℝ) :
    (ν.map (fun t : ℝ ↦ a + b - t)) (Icc a b) = ν (Icc a b) := by
  have hm : Measurable (fun t : ℝ ↦ a + b - t) := measurable_const.sub measurable_id
  rw [Measure.map_apply hm measurableSet_Icc, preimage_reflect_Icc_right,
    show a + b - a = b by ring]

private lemma lintegral_reflect_right (ν : Measure ℝ) (w : ℝ → ℝ≥0∞) (q a b x : ℝ) :
    (∫⁻ t in Ioo x b, ν (Icc t b) ^ q * w t ^ (1 - q)) =
      ∫⁻ s in Ioo a (a + b - x),
        (ν.map (fun u ↦ a + b - u)) (Icc a s) ^ q * w (a + b - s) ^ (1 - q) := by
  have hm : Measurable (fun t : ℝ ↦ a + b - t) := measurable_const.sub measurable_id
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  rw [(measurePreserving_reflectMeasEquiv a b).lintegral_map_equiv
    ((Ioo x b).indicator (fun t ↦ ν (Icc t b) ^ q * w t ^ (1 - q))) (reflectMeasEquiv a b)]
  refine lintegral_congr fun s ↦ ?_
  change (Ioo x b).indicator (fun t ↦ ν (Icc t b) ^ q * w t ^ (1 - q)) (a + b - s) =
    (Ioo a (a + b - x)).indicator
      (fun s ↦ (ν.map (fun u ↦ a + b - u)) (Icc a s) ^ q * w (a + b - s) ^ (1 - q)) s
  by_cases hs : s ∈ Ioo a (a + b - x)
  · have hs' : a + b - s ∈ Ioo x b := by
      change s ∈ (fun t : ℝ ↦ a + b - t) ⁻¹' Ioo x b
      rw [preimage_reflect_Ioo_right]; exact hs
    rw [indicator_of_mem hs', indicator_of_mem hs, Measure.map_apply hm measurableSet_Icc,
      preimage_reflect_Icc_left]
  · have hs' : a + b - s ∉ Ioo x b := by
      change s ∉ (fun t : ℝ ↦ a + b - t) ⁻¹' Ioo x b
      rw [preimage_reflect_Ioo_right]; exact hs
    rw [indicator_of_notMem hs', indicator_of_notMem hs]

/-- Exact reflection identity identifying `poincareRightConst` on `(μ, ν, w)` with
`poincareLeftConst` on the reflected data `(μ.map σ, ν.map σ, w ∘ σ)` where `σ t = a + b - t`. -/
theorem poincareRightConst_reflect (Φ : ℝ≥0 → ℝ≥0∞) (μ ν : Measure ℝ) (w : ℝ → ℝ≥0∞)
    (p a b : ℝ) :
    poincareRightConst Φ μ ν w p a b =
      poincareLeftConst Φ (μ.map (fun t ↦ a + b - t)) (ν.map (fun t ↦ a + b - t))
        (fun t ↦ w (a + b - t)) p a b := by
  have hm : Measurable (fun t : ℝ ↦ a + b - t) := measurable_const.sub measurable_id
  rw [poincareRightConst_def, poincareLeftConst_def, map_reflect_Icc]
  congr 1
  refine le_antisymm (iSup₂_le fun x hx ↦ ?_) (iSup₂_le fun u hu ↦ ?_)
  · have hx' : a + b - x ∈ Ioo a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    refine le_iSup₂_of_le (a + b - x) hx' ?_
    rw [Measure.map_apply hm measurableSet_Icc, preimage_reflect_Icc_right, sub_sub_cancel,
      lintegral_reflect_right ν w (p / (p - 1)) a b x]
  · have hu' : a + b - u ∈ Ioo a b := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    refine le_iSup₂_of_le (a + b - u) hu' ?_
    rw [Measure.map_apply hm measurableSet_Icc, preimage_reflect_Icc_right,
      lintegral_reflect_right ν w (p / (p - 1)) a b (a + b - u), sub_sub_cancel]

/-- Exact reflection identity identifying `poincareTildeRightConst` on `(μ, ν, w)` with
`poincareTildeLeftConst` on the reflected data `(μ.map σ, ν.map σ, w ∘ σ)`. -/
theorem poincareTildeRightConst_reflect (Φ : ℝ≥0 → ℝ≥0∞) (μ ν : Measure ℝ) (w : ℝ → ℝ≥0∞)
    (p a b : ℝ) :
    poincareTildeRightConst Φ μ ν w p a b =
      poincareTildeLeftConst Φ (μ.map (fun t ↦ a + b - t)) (ν.map (fun t ↦ a + b - t))
        (fun t ↦ w (a + b - t)) p a b := by
  have hm : Measurable (fun t : ℝ ↦ a + b - t) := measurable_const.sub measurable_id
  rw [poincareTildeRightConst_def, poincareTildeLeftConst_def, map_reflect_Icc]
  congr 1
  refine le_antisymm (iSup₂_le fun x hx ↦ ?_) (iSup₂_le fun u hu ↦ ?_)
  · have hx' : a + b - x ∈ Ioo a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    refine le_iSup₂_of_le (a + b - x) hx' ?_
    rw [Measure.map_apply hm measurableSet_Icc, preimage_reflect_Icc_right, sub_sub_cancel,
      lintegral_reflect_right ν w (p / (p - 1)) a b x]
  · have hu' : a + b - u ∈ Ioo a b := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    refine le_iSup₂_of_le (a + b - u) hu' ?_
    rw [Measure.map_apply hm measurableSet_Icc, preimage_reflect_Icc_right,
      lintegral_reflect_right ν w (p / (p - 1)) a b (a + b - u), sub_sub_cancel]

end ReflectionSymmetry

end MeasureTheory
