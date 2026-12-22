module

public import PaperLib.MeasureTheory.Function.Equimeasurable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.MeasureTheory.Function.SchwarzRearrangement

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# One-Dimensional Two-Point Polarization and Real Schwarz Rearrangement

Given an axis $b \in \mathbb{R}$, reflection across $b$ is the involutive isometry
$\sigma_b(x) = 2b - x$ (`MeasureTheory.reflectAt`). Two-point polarization rearranges the values of
a function $f : \mathbb{R} \to \alpha$ across each reflection pair $\{x, \sigma_b(x)\}$ so that the
larger value lies on a chosen half-line (`MeasureTheory.polarizeLeft`,
`MeasureTheory.polarizeRight`), and `MeasureTheory.polarizeZero` polarizes toward the origin for
every nonzero axis $b \ne 0$ (acting as the identity at $b = 0$).

This module develops the algebraic, order-theoretic, measure-theoretic, and metric theory of
one-dimensional two-point polarization alongside the real-valued Schwarz symmetric decreasing
rearrangement `MeasureTheory.realSchwarzRearr` on $(\mathbb{R}, \mathrm{volume})$:

1. **Reflection across an axis** (`MeasureTheory.reflectAt`): involution, fixed point, order
   reversal, isometry, Lebesgue measure preservation, and measurable embedding structure.
2. **Half-line and origin-directed polarizations** (`MeasureTheory.polarizeLeft`,
   `MeasureTheory.polarizeRight`, `MeasureTheory.polarizeZero`): piecewise evaluation, reflection
   duality, pairwise sum/extrema conservation, commutation with monotone maps (including
   `ENNReal.ofReal`), and explicit piecewise formulas for indicators supported on $[-R, R]$.
3. **Measurability, pushforward invariance, and equimeasurability**: Borel, a.e., and a.e.-strong
   measurability, a.e. congruence, Lebesgue preimage-measure invariance on arbitrary Borel linear
   orders, equimeasurability (`Equimeasurable` and `EquimeasurableENorm`), and preservation of
   decreasing rearrangements, Schwarz rearrangements, lower integrals, $L^p$ seminorms,
   integrability, and Bochner integrals.
4. **Real-valued Schwarz rearrangement on $\mathbb{R}$** (`MeasureTheory.realSchwarzRearr`):
   finiteness away from the origin for $L^1$ functions, guarded radial monotonicity, a.e. recovery
   under `ENNReal.ofReal`, integral preservation, polarization invariance, and $L^1$ contraction.
5. **$L^1$ contraction, Lipschitz preservation, and symmetric-decreasing fixed points**:
   Crandall–Tartar $L^1$ contraction and Lipschitz constant preservation under polarization, fixed
   points on even radially nonincreasing profiles, invariance of Schwarz rearrangements, and an
   explicit step-function non-vacuity benchmark (`MeasureTheory.exists_polarizeZero_ne_ae`).

## Main declarations

* Reflection: `MeasureTheory.reflectAt`, `MeasureTheory.reflectAt_def`,
  `MeasureTheory.reflectAt_apply`, `MeasureTheory.reflectAt_involutive`,
  `MeasureTheory.reflectAt_self`, `MeasureTheory.reflectAt_lt_iff`,
  `MeasureTheory.lt_reflectAt_iff`, `MeasureTheory.isometry_reflectAt`,
  `MeasureTheory.measurePreserving_reflectAt`, `MeasureTheory.measurableEmbedding_reflectAt`.
* Half-line polarizations: `MeasureTheory.polarizeLeft`, `MeasureTheory.polarizeRight`,
  `MeasureTheory.polarizeZero`, `MeasureTheory.polarizeRight_eq_polarizeLeft_neg`,
  `MeasureTheory.polarizeZero_neg`, `MeasureTheory.polarizeLeft_add_reflectAt`,
  `MeasureTheory.polarizeRight_add_reflectAt`, `MeasureTheory.polarizeZero_add_reflectAt`,
  `MeasureTheory.Monotone.comp_polarizeLeft`, `MeasureTheory.Monotone.comp_polarizeRight`,
  `MeasureTheory.Monotone.comp_polarizeZero`, `MeasureTheory.ENNReal.ofReal_polarizeLeft`,
  `MeasureTheory.ENNReal.ofReal_polarizeRight`, `MeasureTheory.ENNReal.ofReal_polarizeZero`, and
  `[-R, R]` indicator formulas.
* Equimeasurability and integral invariance: `MeasureTheory.Measurable.polarizeLeft`,
  `MeasureTheory.volume_preimage_polarizeLeft`, `MeasureTheory.volume_preimage_polarizeRight`,
  `MeasureTheory.volume_preimage_polarizeZero`, `MeasureTheory.equimeasurable_polarizeLeft`,
  `MeasureTheory.equimeasurable_polarizeRight`, `MeasureTheory.equimeasurable_polarizeZero`,
  `MeasureTheory.decreasingRearrangement_polarizeZero`,
  `MeasureTheory.schwarzRearrangement_polarizeZero`, `MeasureTheory.lintegral_polarizeZero`,
  `MeasureTheory.eLpNorm_polarizeZero`, `MeasureTheory.Integrable.polarizeZero`,
  `MeasureTheory.integral_polarizeZero`.
* Real Schwarz rearrangement and contraction / fixed-point properties:
  `MeasureTheory.realSchwarzRearr`, `MeasureTheory.schwarzRearrangement_ofReal_ne_top_of_ne_zero`,
  `MeasureTheory.realSchwarzRearr_le_of_abs_le`, `MeasureTheory.Integrable.realSchwarzRearr`,
  `MeasureTheory.ENNReal.ofReal_realSchwarzRearr_ae`, `MeasureTheory.integral_realSchwarzRearr_eq`,
  `MeasureTheory.integral_abs_realSchwarzRearr_sub_le`,
  `MeasureTheory.integral_abs_polarizeZero_sub_le`, `MeasureTheory.LipschitzWith.polarizeZero`,
  `MeasureTheory.polarizeZero_eq_self_of_even_antitoneOn`,
  `MeasureTheory.polarizeZero_schwarzRearrangement`,
  `MeasureTheory.polarizeZero_realSchwarzRearr_ae`, `MeasureTheory.exists_polarizeZero_ne_ae`.

## References

* Christos Papadimitriou, *Integral means of solutions of the one-dimensional Poisson equation
  with Robin boundary conditions*, arXiv:2312.12535 (2023) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Reflection Across a Point on the Real Line -/

section Reflection

/-- Reflection of `x : ℝ` across the point `b : ℝ`, given by `x ↦ 2 * b - x`. -/
def reflectAt (b x : ℝ) : ℝ := 2 * b - x

/-- Definitional unfolding of `MeasureTheory.reflectAt`. -/
theorem reflectAt_def (b x : ℝ) : reflectAt b x = 2 * b - x := (rfl)

/-- Evaluation formula for `MeasureTheory.reflectAt`. -/
@[grind =]
theorem reflectAt_apply (b x : ℝ) : reflectAt b x = 2 * b - x := (rfl)

/-- Reflection across `b` is an involution. -/
@[simp, grind =]
theorem reflectAt_involutive (b x : ℝ) : reflectAt b (reflectAt b x) = x := by
  rw [reflectAt_def, reflectAt_def]; ring

/-- `Function.Involutive` wrapper for `MeasureTheory.reflectAt`. -/
theorem involutive_reflectAt (b : ℝ) : Function.Involutive (reflectAt b) :=
  reflectAt_involutive b

/-- The reflection center `b` is fixed by `reflectAt b`. -/
@[simp, grind =]
theorem reflectAt_self (b : ℝ) : reflectAt b b = b := by
  rw [reflectAt_def]; ring

/-- Strict inequality characterization with `reflectAt b` on the left. -/
theorem reflectAt_lt_iff {b x y : ℝ} : reflectAt b x < y ↔ reflectAt b y < x := by
  rw [reflectAt_def, reflectAt_def]; constructor <;> intro h <;> linarith

/-- Strict inequality characterization with `reflectAt b` on the right. -/
theorem lt_reflectAt_iff {b x y : ℝ} : x < reflectAt b y ↔ y < reflectAt b x := by
  rw [reflectAt_def, reflectAt_def]; constructor <;> intro h <;> linarith

/-- Non-strict inequality characterization with `reflectAt b` on the left. -/
theorem reflectAt_le_iff {b x y : ℝ} : reflectAt b x ≤ y ↔ reflectAt b y ≤ x := by
  rw [reflectAt_def, reflectAt_def]; constructor <;> intro h <;> linarith

/-- Non-strict inequality characterization with `reflectAt b` on the right. -/
theorem le_reflectAt_iff {b x y : ℝ} : x ≤ reflectAt b y ↔ y ≤ reflectAt b x := by
  rw [reflectAt_def, reflectAt_def]; constructor <;> intro h <;> linarith

@[simp]
theorem reflectAt_lt_self_iff {b x : ℝ} : reflectAt b x < b ↔ b < x := by
  rw [reflectAt_lt_iff, reflectAt_self]

@[simp]
theorem self_lt_reflectAt_iff {b x : ℝ} : b < reflectAt b x ↔ x < b := by
  rw [lt_reflectAt_iff, reflectAt_self]

@[simp]
theorem reflectAt_le_self_iff {b x : ℝ} : reflectAt b x ≤ b ↔ b ≤ x := by
  rw [reflectAt_le_iff, reflectAt_self]

@[simp]
theorem self_le_reflectAt_iff {b x : ℝ} : b ≤ reflectAt b x ↔ x ≤ b := by
  rw [le_reflectAt_iff, reflectAt_self]

/-- Reflection across `b` is continuous. -/
@[fun_prop]
theorem continuous_reflectAt (b : ℝ) : Continuous (reflectAt b) :=
  continuous_const.sub continuous_id

/-- Reflection across `b` is Borel measurable. -/
@[fun_prop]
theorem measurable_reflectAt (b : ℝ) : Measurable (reflectAt b) :=
  (continuous_reflectAt b).measurable

/-- Reflection across `b` is an Euclidean isometry of `ℝ`. -/
theorem isometry_reflectAt (b : ℝ) : Isometry (reflectAt b) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  simp only [reflectAt_def, Real.dist_eq]
  rw [show (2 * b - x) - (2 * b - y) = -(x - y) by ring, abs_neg]

/-- Reflection across `b` preserves Lebesgue measure on `ℝ`. -/
theorem measurePreserving_reflectAt (b : ℝ) : MeasurePreserving (reflectAt b) volume volume :=
  Measure.measurePreserving_sub_left (volume : Measure ℝ) (2 * b)

/-- Reflection across `b` is a measurable embedding of `ℝ` into itself. -/
theorem measurableEmbedding_reflectAt (b : ℝ) : MeasurableEmbedding (reflectAt b) :=
  (MeasurableEquiv.ofInvolutive (reflectAt b) (involutive_reflectAt b)
    (measurable_reflectAt b)).measurableEmbedding

end Reflection

/-! ### Half-Line and Origin-Directed Polarizations -/

section Algebraic

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- Left half-line polarization across `b : ℝ`: places `max (f x) (f (reflectAt b x))` on `(-∞, b]`
and `min (f x) (f (reflectAt b x))` on `(b, ∞)`. -/
def polarizeLeft (b : ℝ) (f : ℝ → α) (x : ℝ) : α :=
  if x ≤ b then max (f x) (f (reflectAt b x)) else min (f x) (f (reflectAt b x))

/-- Right half-line polarization across `b : ℝ`: places `max (f x) (f (reflectAt b x))` on `[b, ∞)`
and `min (f x) (f (reflectAt b x))` on `(-∞, b)`. -/
def polarizeRight (b : ℝ) (f : ℝ → α) (x : ℝ) : α :=
  if b ≤ x then max (f x) (f (reflectAt b x)) else min (f x) (f (reflectAt b x))

/-- Origin-directed two-point polarization across `b : ℝ`: polarizes toward `(-∞, b]` when `0 < b`,
toward `[b, ∞)` when `b < 0`, and acts as the identity when `b = 0`. -/
def polarizeZero (b : ℝ) (f : ℝ → α) (x : ℝ) : α :=
  if 0 < b then polarizeLeft b f x else if b < 0 then polarizeRight b f x else f x

/-- Definitional unfolding of `MeasureTheory.polarizeLeft`. -/
theorem polarizeLeft_def (b : ℝ) (f : ℝ → α) (x : ℝ) :
    polarizeLeft b f x =
      if x ≤ b then max (f x) (f (reflectAt b x)) else min (f x) (f (reflectAt b x)) := (rfl)

/-- Definitional unfolding of `MeasureTheory.polarizeRight`. -/
theorem polarizeRight_def (b : ℝ) (f : ℝ → α) (x : ℝ) :
    polarizeRight b f x =
      if b ≤ x then max (f x) (f (reflectAt b x)) else min (f x) (f (reflectAt b x)) := (rfl)

/-- Definitional unfolding of `MeasureTheory.polarizeZero`. -/
theorem polarizeZero_def (b : ℝ) (f : ℝ → α) (x : ℝ) :
    polarizeZero b f x =
      if 0 < b then polarizeLeft b f x else if b < 0 then polarizeRight b f x else f x := (rfl)

@[grind =]
theorem polarizeLeft_of_le {b x : ℝ} (f : ℝ → α) (hx : x ≤ b) :
    polarizeLeft b f x = max (f x) (f (reflectAt b x)) := by
  simp [polarizeLeft_def, hx]

@[simp, grind =]
theorem polarizeLeft_of_lt {b x : ℝ} (f : ℝ → α) (hx : x < b) :
    polarizeLeft b f x = max (f x) (f (reflectAt b x)) :=
  polarizeLeft_of_le f hx.le

@[simp, grind =]
theorem polarizeLeft_of_gt {b x : ℝ} (f : ℝ → α) (hx : b < x) :
    polarizeLeft b f x = min (f x) (f (reflectAt b x)) := by
  simp [polarizeLeft_def, hx.not_ge]

@[simp, grind =]
theorem polarizeLeft_self (b : ℝ) (f : ℝ → α) : polarizeLeft b f b = f b := by
  simp [polarizeLeft_def]

theorem polarizeLeft_of_ge {b x : ℝ} (f : ℝ → α) (hx : b ≤ x) :
    polarizeLeft b f x = min (f x) (f (reflectAt b x)) := by
  rcases hx.eq_or_lt with rfl | hlt
  · rw [polarizeLeft_self, reflectAt_self, min_self]
  · exact polarizeLeft_of_gt f hlt

@[grind =]
theorem polarizeRight_of_ge {b x : ℝ} (f : ℝ → α) (hx : b ≤ x) :
    polarizeRight b f x = max (f x) (f (reflectAt b x)) := by
  simp [polarizeRight_def, hx]

@[simp, grind =]
theorem polarizeRight_of_gt {b x : ℝ} (f : ℝ → α) (hx : b < x) :
    polarizeRight b f x = max (f x) (f (reflectAt b x)) :=
  polarizeRight_of_ge f hx.le

@[simp, grind =]
theorem polarizeRight_of_lt {b x : ℝ} (f : ℝ → α) (hx : x < b) :
    polarizeRight b f x = min (f x) (f (reflectAt b x)) := by
  simp [polarizeRight_def, hx.not_ge]

@[simp, grind =]
theorem polarizeRight_self (b : ℝ) (f : ℝ → α) : polarizeRight b f b = f b := by
  simp [polarizeRight_def]

theorem polarizeRight_of_le {b x : ℝ} (f : ℝ → α) (hx : x ≤ b) :
    polarizeRight b f x = min (f x) (f (reflectAt b x)) := by
  rcases hx.eq_or_lt with rfl | hlt
  · rw [polarizeRight_self, reflectAt_self, min_self]
  · exact polarizeRight_of_lt f hlt

@[simp, grind =]
theorem polarizeZero_of_pos {b : ℝ} (hb : 0 < b) (f : ℝ → α) (x : ℝ) :
    polarizeZero b f x = polarizeLeft b f x := by
  simp [polarizeZero_def, hb]

@[simp, grind =]
theorem polarizeZero_of_neg {b : ℝ} (hb : b < 0) (f : ℝ → α) (x : ℝ) :
    polarizeZero b f x = polarizeRight b f x := by
  simp [polarizeZero_def, hb, hb.not_gt]

@[simp, grind =]
theorem polarizeZero_zero (f : ℝ → α) (x : ℝ) : polarizeZero 0 f x = f x := by
  simp [polarizeZero_def]

private lemma polarizeZero_eq_of_pos {b : ℝ} (hb : 0 < b) (f : ℝ → α) :
    polarizeZero b f = polarizeLeft b f := by
  ext x; exact polarizeZero_of_pos hb f x

private lemma polarizeZero_eq_of_neg {b : ℝ} (hb : b < 0) (f : ℝ → α) :
    polarizeZero b f = polarizeRight b f := by
  ext x; exact polarizeZero_of_neg hb f x

private lemma polarizeZero_zero_fn (f : ℝ → α) : polarizeZero 0 f = f := by
  ext x; exact polarizeZero_zero f x

@[simp]
theorem polarizeZero_self (b : ℝ) (f : ℝ → α) : polarizeZero b f b = f b := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · simp [hb]
  · simp
  · simp [hb]

/-- Spatial negation exchanges right polarization across `b` with left polarization across `-b`. -/
theorem polarizeRight_eq_polarizeLeft_neg (b : ℝ) (f : ℝ → α) (x : ℝ) :
    polarizeRight b f x = polarizeLeft (-b) (fun y ↦ f (-y)) (-x) := by
  have href : -(reflectAt (-b) (-x)) = reflectAt b x := by
    rw [reflectAt_def, reflectAt_def]; ring
  by_cases hx : b ≤ x
  · have hnx : -x ≤ -b := neg_le_neg hx
    rw [polarizeRight_of_ge f hx, polarizeLeft_of_le _ hnx, neg_neg, href]
  · have hnx : -b < -x := neg_lt_neg (lt_of_not_ge hx)
    rw [polarizeRight_of_lt f (lt_of_not_ge hx), polarizeLeft_of_gt _ hnx, neg_neg, href]

/-- Spatial negation commutes with origin-directed polarization by negating the axis `b`. -/
theorem polarizeZero_neg (b : ℝ) (f : ℝ → α) (x : ℝ) :
    polarizeZero (-b) (fun y ↦ f (-y)) (-x) = polarizeZero b f x := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [polarizeZero_of_pos (neg_pos.2 hb), polarizeZero_of_neg hb,
      polarizeRight_eq_polarizeLeft_neg]
  · simp
  · have h := polarizeRight_eq_polarizeLeft_neg (-b) (fun y ↦ f (-y)) (-x)
    simp only [neg_neg] at h
    rw [polarizeZero_of_neg (neg_lt_zero.2 hb), polarizeZero_of_pos hb, h]

private lemma max_add_min_comm {γ : Type*} [LinearOrder γ] [AddCommMonoid γ] (u v : γ) :
    max u v + min u v = u + v := by
  rcases le_total u v with h | h
  · rw [max_eq_right h, min_eq_left h, add_comm]
  · rw [max_eq_left h, min_eq_right h]

/-- Left polarization conserves pairwise sums across every reflection pair `{x, reflectAt b x}`. -/
theorem polarizeLeft_add_reflectAt {γ : Type*} [LinearOrder γ] [AddCommMonoid γ]
    (b : ℝ) (f : ℝ → γ) (x : ℝ) :
    polarizeLeft b f x + polarizeLeft b f (reflectAt b x) = f x + f (reflectAt b x) := by
  rcases le_or_gt x b with hx | hx
  · rw [polarizeLeft_of_le f hx, polarizeLeft_of_ge f (self_le_reflectAt_iff.2 hx),
      reflectAt_involutive, min_comm, max_add_min_comm]
  · rw [polarizeLeft_of_gt f hx, polarizeLeft_of_lt f (reflectAt_lt_self_iff.2 hx),
      reflectAt_involutive, add_comm, max_comm, max_add_min_comm]

/-- Right polarization conserves pairwise sums across every reflection pair `{x, reflectAt b x}`. -/
theorem polarizeRight_add_reflectAt {γ : Type*} [LinearOrder γ] [AddCommMonoid γ]
    (b : ℝ) (f : ℝ → γ) (x : ℝ) :
    polarizeRight b f x + polarizeRight b f (reflectAt b x) = f x + f (reflectAt b x) := by
  have href : -(reflectAt b x) = reflectAt (-b) (-x) := by rw [reflectAt_def, reflectAt_def]; ring
  rw [polarizeRight_eq_polarizeLeft_neg, polarizeRight_eq_polarizeLeft_neg, href]
  simpa [href.symm] using polarizeLeft_add_reflectAt (-b) (fun y ↦ f (-y)) (-x)

/-- Origin-directed polarization conserves pairwise sums across `{x, reflectAt b x}`. -/
theorem polarizeZero_add_reflectAt {γ : Type*} [LinearOrder γ] [AddCommMonoid γ]
    (b : ℝ) (f : ℝ → γ) (x : ℝ) :
    polarizeZero b f x + polarizeZero b f (reflectAt b x) = f x + f (reflectAt b x) := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · simp [hb, polarizeRight_add_reflectAt]
  · simp
  · simp [hb, polarizeLeft_add_reflectAt]

/-- Post-composition with a monotone map commutes with `polarizeLeft`. -/
theorem Monotone.comp_polarizeLeft {Φ : α → β} (hΦ : Monotone Φ) (b : ℝ) (f : ℝ → α) (x : ℝ) :
    Φ (polarizeLeft b f x) = polarizeLeft b (Φ ∘ f) x := by
  by_cases hx : x ≤ b <;>
    simp [polarizeLeft_def, hx, hΦ.map_max, hΦ.map_min, Function.comp_apply]

/-- Post-composition with a monotone map commutes with `polarizeRight`. -/
theorem Monotone.comp_polarizeRight {Φ : α → β} (hΦ : Monotone Φ) (b : ℝ) (f : ℝ → α) (x : ℝ) :
    Φ (polarizeRight b f x) = polarizeRight b (Φ ∘ f) x := by
  by_cases hx : b ≤ x <;>
    simp [polarizeRight_def, hx, hΦ.map_max, hΦ.map_min, Function.comp_apply]

/-- Post-composition with a monotone map commutes with `polarizeZero`. -/
theorem Monotone.comp_polarizeZero {Φ : α → β} (hΦ : Monotone Φ) (b : ℝ) (f : ℝ → α) (x : ℝ) :
    Φ (polarizeZero b f x) = polarizeZero b (Φ ∘ f) x := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · simp [hb, Monotone.comp_polarizeRight hΦ]
  · simp
  · simp [hb, Monotone.comp_polarizeLeft hΦ]

/-- `ENNReal.ofReal` commutes with `polarizeLeft`. -/
theorem ENNReal.ofReal_polarizeLeft (b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    ENNReal.ofReal (polarizeLeft b f x) = polarizeLeft b (fun y ↦ ENNReal.ofReal (f y)) x :=
  Monotone.comp_polarizeLeft (fun _ _ h ↦ ENNReal.ofReal_le_ofReal h) b f x

/-- `ENNReal.ofReal` commutes with `polarizeRight`. -/
theorem ENNReal.ofReal_polarizeRight (b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    ENNReal.ofReal (polarizeRight b f x) = polarizeRight b (fun y ↦ ENNReal.ofReal (f y)) x :=
  Monotone.comp_polarizeRight (fun _ _ h ↦ ENNReal.ofReal_le_ofReal h) b f x

/-- `ENNReal.ofReal` commutes with `polarizeZero`. -/
theorem ENNReal.ofReal_polarizeZero (b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    ENNReal.ofReal (polarizeZero b f x) = polarizeZero b (fun y ↦ ENNReal.ofReal (f y)) x :=
  Monotone.comp_polarizeZero (fun _ _ h ↦ ENNReal.ofReal_le_ofReal h) b f x

/-- Nonnegativity is preserved under `polarizeLeft`. -/
theorem polarizeLeft_nonneg [Zero α] {f : ℝ → α} (hf : ∀ x, 0 ≤ f x) (b x : ℝ) :
    0 ≤ polarizeLeft b f x := by
  by_cases hx : x ≤ b <;> simp [polarizeLeft_def, hx, hf x, hf (reflectAt b x)]

/-- Nonnegativity is preserved under `polarizeRight`. -/
theorem polarizeRight_nonneg [Zero α] {f : ℝ → α} (hf : ∀ x, 0 ≤ f x) (b x : ℝ) :
    0 ≤ polarizeRight b f x := by
  by_cases hx : b ≤ x <;> simp [polarizeRight_def, hx, hf x, hf (reflectAt b x)]

/-- Nonnegativity is preserved under `polarizeZero`. -/
theorem polarizeZero_nonneg [Zero α] {f : ℝ → α} (hf : ∀ x, 0 ≤ f x) (b x : ℝ) :
    0 ≤ polarizeZero b f x := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · simpa [hb] using polarizeRight_nonneg hf b x
  · simpa using hf x
  · simpa [hb] using polarizeLeft_nonneg hf b x

/-- Polarizing a nonnegative function supported on `[-R, R]` with respect to `b ∈ [-R, R]`
preserves vanishing outside `[-R, R]`. -/
theorem polarizeZero_indicator_Icc_eq_zero_of_notMem [Zero α] {R b x : ℝ} (hb : b ∈ Icc (-R) R)
    {f : ℝ → α} (hf : ∀ y, 0 ≤ f y) (hx : x ∉ Icc (-R) R) :
    polarizeZero b ((Icc (-R) R).indicator f) x = 0 := by
  have hg_nn : ∀ y, 0 ≤ (Icc (-R) R).indicator f y := fun y ↦ indicator_nonneg (fun z _ ↦ hf z) y
  have hgx : (Icc (-R) R).indicator f x = 0 := indicator_of_notMem hx _
  rcases lt_trichotomy b 0 with hb0 | rfl | hb0
  · rw [polarizeZero_of_neg hb0]
    rcases lt_or_ge x (-R) with hxR | hxR
    · rw [polarizeRight_of_lt _ (hxR.trans_le hb.1), hgx, min_eq_left (hg_nn _)]
    · have hRx : R < x := lt_of_not_ge fun hle ↦ hx ⟨hxR, hle⟩
      have href_out : reflectAt b x ∉ Icc (-R) R := fun hm ↦ by
        rw [reflectAt_def] at hm; linarith [hm.1]
      rw [polarizeRight_of_ge _ (hb.2.trans hRx.le), hgx, indicator_of_notMem href_out, max_self]
  · simpa using hgx
  · rw [polarizeZero_of_pos hb0]
    rcases lt_or_ge x (-R) with hxR | hxR
    · have href_out : reflectAt b x ∉ Icc (-R) R := fun hm ↦ by
        rw [reflectAt_def] at hm; linarith [hm.2]
      rw [polarizeLeft_of_le _ (hxR.le.trans (by linarith [hb.1])), hgx,
        indicator_of_notMem href_out, max_self]
    · have hRx : R < x := lt_of_not_ge fun hle ↦ hx ⟨hxR, hle⟩
      rw [polarizeLeft_of_gt _ (hb.2.trans_lt hRx), hgx, min_eq_left (hg_nn _)]

/-- On `[-R, 2b - R)`, polarizing `(Icc (-R) R).indicator f` with `0 < b < R` leaves `f`
unchanged because the reflected point lies to the right of `R`. -/
theorem polarizeZero_indicator_Icc_of_pos_mem_Ico [Zero α] {R b x : ℝ} (hb : b ∈ Ioo 0 R)
    {f : ℝ → α} (hf : ∀ y, 0 ≤ f y) (hx : x ∈ Ico (-R) (2 * b - R)) :
    polarizeZero b ((Icc (-R) R).indicator f) x = f x := by
  have hx_mem : x ∈ Icc (-R) R := ⟨hx.1, by linarith [hx.2, hb.2]⟩
  have href_out : reflectAt b x ∉ Icc (-R) R := fun hm ↦ by
    rw [reflectAt_def] at hm; linarith [hx.2, hm.2]
  rw [polarizeZero_of_pos hb.1, polarizeLeft_of_le _ (by linarith [hx.2, hb.2]),
    indicator_of_mem hx_mem, indicator_of_notMem href_out, max_eq_left (hf x)]

/-- On `[2b - R, b]`, polarizing `(Icc (-R) R).indicator f` with `0 < b < R` evaluates to
`max (f x) (f (2 * b - x))`. -/
theorem polarizeZero_indicator_Icc_of_pos_mem_Icc_left [Zero α] {R b x : ℝ} (hb : b ∈ Ioo 0 R)
    {f : ℝ → α} (hx : x ∈ Icc (2 * b - R) b) :
    polarizeZero b ((Icc (-R) R).indicator f) x = max (f x) (f (2 * b - x)) := by
  have hx_mem : x ∈ Icc (-R) R := ⟨by linarith [hx.1, hb.1], hx.2.trans hb.2.le⟩
  have href_mem : reflectAt b x ∈ Icc (-R) R := by
    rw [reflectAt_def]; exact ⟨by linarith [hx.2, hb.1, hb.2], by linarith [hx.1]⟩
  rw [polarizeZero_of_pos hb.1, polarizeLeft_of_le _ hx.2, indicator_of_mem hx_mem,
    indicator_of_mem href_mem, reflectAt_def]

/-- On `[b, R]`, polarizing `(Icc (-R) R).indicator f` with `0 < b < R` evaluates to
`min (f x) (f (2 * b - x))`. -/
theorem polarizeZero_indicator_Icc_of_pos_mem_Icc_right [Zero α] {R b x : ℝ} (hb : b ∈ Ioo 0 R)
    {f : ℝ → α} (hx : x ∈ Icc b R) :
    polarizeZero b ((Icc (-R) R).indicator f) x = min (f x) (f (2 * b - x)) := by
  have hx_mem : x ∈ Icc (-R) R := ⟨by linarith [hx.1, hb.1, hb.2], hx.2⟩
  have href_mem : reflectAt b x ∈ Icc (-R) R := by
    rw [reflectAt_def]; exact ⟨by linarith [hx.2, hb.1], by linarith [hx.1, hb.2]⟩
  rw [polarizeZero_of_pos hb.1, polarizeLeft_of_ge _ hx.1, indicator_of_mem hx_mem,
    indicator_of_mem href_mem, reflectAt_def]

/-- On `[-R, b]`, polarizing `(Icc (-R) R).indicator f` with `-R < b < 0` evaluates to
`min (f x) (f (2 * b - x))`. -/
theorem polarizeZero_indicator_Icc_of_neg_mem_Icc_left [Zero α] {R b x : ℝ} (hb : b ∈ Ioo (-R) 0)
    {f : ℝ → α} (hx : x ∈ Icc (-R) b) :
    polarizeZero b ((Icc (-R) R).indicator f) x = min (f x) (f (2 * b - x)) := by
  have hx_mem : x ∈ Icc (-R) R := ⟨hx.1, by linarith [hx.2, hb.1, hb.2]⟩
  have href_mem : reflectAt b x ∈ Icc (-R) R := by
    rw [reflectAt_def]; exact ⟨by linarith [hx.2, hb.1], by linarith [hx.1, hb.2]⟩
  rw [polarizeZero_of_neg hb.2, polarizeRight_of_le _ hx.2, indicator_of_mem hx_mem,
    indicator_of_mem href_mem, reflectAt_def]

/-- On `[b, 2b + R]`, polarizing `(Icc (-R) R).indicator f` with `-R < b < 0` evaluates to
`max (f x) (f (2 * b - x))`. -/
theorem polarizeZero_indicator_Icc_of_neg_mem_Icc_right [Zero α] {R b x : ℝ} (hb : b ∈ Ioo (-R) 0)
    {f : ℝ → α} (hx : x ∈ Icc b (2 * b + R)) :
    polarizeZero b ((Icc (-R) R).indicator f) x = max (f x) (f (2 * b - x)) := by
  have hx_mem : x ∈ Icc (-R) R := ⟨hb.1.le.trans hx.1, by linarith [hx.2, hb.2]⟩
  have href_mem : reflectAt b x ∈ Icc (-R) R := by
    rw [reflectAt_def]; exact ⟨by linarith [hx.2], by linarith [hx.1, hb.1, hb.2]⟩
  rw [polarizeZero_of_neg hb.2, polarizeRight_of_ge _ hx.1, indicator_of_mem hx_mem,
    indicator_of_mem href_mem, reflectAt_def]

/-- On `(2b + R, R]`, polarizing `(Icc (-R) R).indicator f` with `-R < b < 0` leaves `f`
unchanged because the reflected point lies to the left of `-R`. -/
theorem polarizeZero_indicator_Icc_of_neg_mem_Ioc [Zero α] {R b x : ℝ} (hb : b ∈ Ioo (-R) 0)
    {f : ℝ → α} (hf : ∀ y, 0 ≤ f y) (hx : x ∈ Ioc (2 * b + R) R) :
    polarizeZero b ((Icc (-R) R).indicator f) x = f x := by
  have hx_mem : x ∈ Icc (-R) R := ⟨by linarith [hx.1, hb.1], hx.2⟩
  have href_out : reflectAt b x ∉ Icc (-R) R := fun hm ↦ by
    rw [reflectAt_def] at hm; linarith [hx.1, hm.1]
  rw [polarizeZero_of_neg hb.2, polarizeRight_of_ge _ (by linarith [hx.1, hb.1]),
    indicator_of_mem hx_mem, indicator_of_notMem href_out, max_eq_left (hf x)]

end Algebraic

/-! ### Measurability, Equimeasurability, and Rearrangement Invariance -/

section MeasurabilityAndEquimeasurable

private lemma polarizeLeft_eq_piecewise {α : Type*} [LinearOrder α] (b : ℝ) (f : ℝ → α) :
    polarizeLeft b f =
      (Iic b).piecewise (fun x ↦ max (f x) (f (reflectAt b x)))
        (fun x ↦ min (f x) (f (reflectAt b x))) := by
  ext x; simp [polarizeLeft_def, piecewise]

private lemma polarizeRight_eq_piecewise {α : Type*} [LinearOrder α] (b : ℝ) (f : ℝ → α) :
    polarizeRight b f =
      (Ici b).piecewise (fun x ↦ max (f x) (f (reflectAt b x)))
        (fun x ↦ min (f x) (f (reflectAt b x))) := by
  ext x; simp [polarizeRight_def, piecewise]

/-- Almost-everywhere congruence of `polarizeLeft` on `(ℝ, volume)`. -/
theorem polarizeLeft_congr_ae {α : Type*} [LinearOrder α] (b : ℝ) {f g : ℝ → α}
    (h : f =ᵐ[volume] g) : polarizeLeft b f =ᵐ[volume] polarizeLeft b g := by
  filter_upwards [h, (measurePreserving_reflectAt b).quasiMeasurePreserving.ae_eq_comp h]
    with x hx hrx
  simp only [Function.comp_apply] at hrx
  rw [polarizeLeft_def, polarizeLeft_def, hx, hrx]

/-- Almost-everywhere congruence of `polarizeRight` on `(ℝ, volume)`. -/
theorem polarizeRight_congr_ae {α : Type*} [LinearOrder α] (b : ℝ) {f g : ℝ → α}
    (h : f =ᵐ[volume] g) : polarizeRight b f =ᵐ[volume] polarizeRight b g := by
  filter_upwards [h, (measurePreserving_reflectAt b).quasiMeasurePreserving.ae_eq_comp h]
    with x hx hrx
  simp only [Function.comp_apply] at hrx
  rw [polarizeRight_def, polarizeRight_def, hx, hrx]

/-- Almost-everywhere congruence of `polarizeZero` on `(ℝ, volume)`. -/
theorem polarizeZero_congr_ae {α : Type*} [LinearOrder α] (b : ℝ) {f g : ℝ → α}
    (h : f =ᵐ[volume] g) : polarizeZero b f =ᵐ[volume] polarizeZero b g := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [polarizeZero_eq_of_neg hb, polarizeZero_eq_of_neg hb]; exact polarizeRight_congr_ae b h
  · rw [polarizeZero_zero_fn, polarizeZero_zero_fn]; exact h
  · rw [polarizeZero_eq_of_pos hb, polarizeZero_eq_of_pos hb]; exact polarizeLeft_congr_ae b h

section BorelLinearOrder

variable {α : Type*} [TopologicalSpace α] [LinearOrder α] [OrderClosedTopology α]
  [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]

/-- `polarizeLeft` preserves Borel measurability. -/
@[fun_prop]
theorem Measurable.polarizeLeft {f : ℝ → α} (hf : Measurable f) (b : ℝ) :
    Measurable (MeasureTheory.polarizeLeft b f) := by
  rw [polarizeLeft_eq_piecewise]
  exact Measurable.piecewise measurableSet_Iic (hf.max (hf.comp (measurable_reflectAt b)))
    (hf.min (hf.comp (measurable_reflectAt b)))

/-- `polarizeRight` preserves Borel measurability. -/
@[fun_prop]
theorem Measurable.polarizeRight {f : ℝ → α} (hf : Measurable f) (b : ℝ) :
    Measurable (MeasureTheory.polarizeRight b f) := by
  rw [polarizeRight_eq_piecewise]
  exact Measurable.piecewise measurableSet_Ici (hf.max (hf.comp (measurable_reflectAt b)))
    (hf.min (hf.comp (measurable_reflectAt b)))

/-- `polarizeZero` preserves Borel measurability. -/
@[fun_prop]
theorem Measurable.polarizeZero {f : ℝ → α} (hf : Measurable f) (b : ℝ) :
    Measurable (MeasureTheory.polarizeZero b f) := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [polarizeZero_eq_of_neg hb]; exact Measurable.polarizeRight hf b
  · rw [polarizeZero_zero_fn]; exact hf
  · rw [polarizeZero_eq_of_pos hb]; exact Measurable.polarizeLeft hf b

/-- `polarizeLeft` preserves Lebesgue a.e. measurability. -/
@[fun_prop]
theorem AEMeasurable.polarizeLeft {f : ℝ → α} (hf : AEMeasurable f volume) (b : ℝ) :
    AEMeasurable (MeasureTheory.polarizeLeft b f) volume :=
  ⟨MeasureTheory.polarizeLeft b (hf.mk f), Measurable.polarizeLeft hf.measurable_mk b,
    polarizeLeft_congr_ae b hf.ae_eq_mk⟩

/-- `polarizeRight` preserves Lebesgue a.e. measurability. -/
@[fun_prop]
theorem AEMeasurable.polarizeRight {f : ℝ → α} (hf : AEMeasurable f volume) (b : ℝ) :
    AEMeasurable (MeasureTheory.polarizeRight b f) volume :=
  ⟨MeasureTheory.polarizeRight b (hf.mk f), Measurable.polarizeRight hf.measurable_mk b,
    polarizeRight_congr_ae b hf.ae_eq_mk⟩

/-- `polarizeZero` preserves Lebesgue a.e. measurability. -/
@[fun_prop]
theorem AEMeasurable.polarizeZero {f : ℝ → α} (hf : AEMeasurable f volume) (b : ℝ) :
    AEMeasurable (MeasureTheory.polarizeZero b f) volume := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [polarizeZero_eq_of_neg hb]; exact AEMeasurable.polarizeRight hf b
  · rw [polarizeZero_zero_fn]; exact hf
  · rw [polarizeZero_eq_of_pos hb]; exact AEMeasurable.polarizeLeft hf b

end BorelLinearOrder

section StronglyMeasurable

variable {α : Type*} [TopologicalSpace α] [LinearOrder α] [OrderClosedTopology α]

/-- `polarizeLeft` preserves Lebesgue a.e. strong measurability. -/
@[fun_prop]
theorem AEStronglyMeasurable.polarizeLeft {f : ℝ → α} (hf : AEStronglyMeasurable f volume)
    (b : ℝ) : AEStronglyMeasurable (MeasureTheory.polarizeLeft b f) volume := by
  have href : AEStronglyMeasurable (fun x ↦ f (reflectAt b x)) volume :=
    hf.comp_quasiMeasurePreserving (measurePreserving_reflectAt b).quasiMeasurePreserving
  rw [polarizeLeft_eq_piecewise]
  exact AEStronglyMeasurable.piecewise measurableSet_Iic.nullMeasurableSet
    (continuous_max.comp_aestronglyMeasurable₂ hf href).restrict
    (continuous_min.comp_aestronglyMeasurable₂ hf href).restrict

/-- `polarizeRight` preserves Lebesgue a.e. strong measurability. -/
@[fun_prop]
theorem AEStronglyMeasurable.polarizeRight {f : ℝ → α} (hf : AEStronglyMeasurable f volume)
    (b : ℝ) : AEStronglyMeasurable (MeasureTheory.polarizeRight b f) volume := by
  have href : AEStronglyMeasurable (fun x ↦ f (reflectAt b x)) volume :=
    hf.comp_quasiMeasurePreserving (measurePreserving_reflectAt b).quasiMeasurePreserving
  rw [polarizeRight_eq_piecewise]
  exact AEStronglyMeasurable.piecewise measurableSet_Ici.nullMeasurableSet
    (continuous_max.comp_aestronglyMeasurable₂ hf href).restrict
    (continuous_min.comp_aestronglyMeasurable₂ hf href).restrict

/-- `polarizeZero` preserves Lebesgue a.e. strong measurability. -/
@[fun_prop]
theorem AEStronglyMeasurable.polarizeZero {f : ℝ → α} (hf : AEStronglyMeasurable f volume)
    (b : ℝ) : AEStronglyMeasurable (MeasureTheory.polarizeZero b f) volume := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [polarizeZero_eq_of_neg hb]; exact AEStronglyMeasurable.polarizeRight hf b
  · rw [polarizeZero_zero_fn]; exact hf
  · rw [polarizeZero_eq_of_pos hb]; exact AEStronglyMeasurable.polarizeLeft hf b

end StronglyMeasurable

private lemma volume_eq_inter_Iio_add_inter_Ioi (b : ℝ) (s : Set ℝ) :
    volume s = volume (s ∩ Iio b) + volume (s ∩ Ioi b) := by
  have hsdiff : volume (s \ Iio b) = volume (s ∩ Ioi b) := by
    refine measure_congr ?_
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ b := by rw [ae_iff]; simp
    filter_upwards [hne] with x hx
    exact ⟨fun h ↦ ⟨h.1, lt_of_le_of_ne (not_lt.1 h.2) hx.symm⟩,
      fun h ↦ ⟨h.1, h.2.not_gt⟩⟩
  rw [← hsdiff, measure_inter_add_sdiff₀ s measurableSet_Iio.nullMeasurableSet]

/-- Lebesgue preimage-measure invariance of `polarizeLeft` on second-countable Borel linear
orders. -/
theorem volume_preimage_polarizeLeft {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderClosedTopology α] [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
    (b : ℝ) {f : ℝ → α} (hf : AEMeasurable f volume) {T : Set α} (hT : MeasurableSet T) :
    volume (polarizeLeft b f ⁻¹' T) = volume (f ⁻¹' T) := by
  set S : Set ℝ := f ⁻¹' T
  set R : Set ℝ := reflectAt b ⁻¹' S
  set P : Set ℝ := polarizeLeft b f ⁻¹' T
  set E₁ : Set ℝ := {x ∈ Iio b | max (f x) (f (reflectAt b x)) ∈ T}
  set E₂ : Set ℝ := {x ∈ Iio b | min (f x) (f (reflectAt b x)) ∈ T}
  have href : AEMeasurable (fun x ↦ f (reflectAt b x)) volume :=
    hf.comp_quasiMeasurePreserving (measurePreserving_reflectAt b).quasiMeasurePreserving
  have hS : NullMeasurableSet S volume := hf.nullMeasurable hT
  have hE₂ : NullMeasurableSet E₂ volume :=
    measurableSet_Iio.nullMeasurableSet.inter ((hf.min href).nullMeasurable hT)
  have hPIio : P ∩ Iio b = E₁ := by
    ext x; simp only [P, E₁, mem_inter_iff, mem_preimage, mem_Iio, mem_ofPred_eq]
    exact ⟨fun ⟨hxP, hxb⟩ ↦ ⟨hxb, by rwa [polarizeLeft_of_lt f hxb] at hxP⟩,
      fun ⟨hxb, hxT⟩ ↦ ⟨by rwa [polarizeLeft_of_lt f hxb], hxb⟩⟩
  have hPIoi_pre : reflectAt b ⁻¹' (P ∩ Ioi b) = E₂ := by
    ext x
    simp only [P, E₂, mem_preimage, mem_inter_iff, mem_Ioi, self_lt_reflectAt_iff, mem_ofPred_eq,
      mem_Iio]
    refine ⟨fun ⟨hxP, hxb⟩ ↦ ⟨hxb, ?_⟩, fun ⟨hxb, hxT⟩ ↦ ⟨?_, hxb⟩⟩
    · rw [polarizeLeft_of_gt f (self_lt_reflectAt_iff.2 hxb), reflectAt_involutive, min_comm] at hxP
      exact hxP
    · rw [polarizeLeft_of_gt f (self_lt_reflectAt_iff.2 hxb), reflectAt_involutive, min_comm]
      exact hxT
  have hPIoi_meas : NullMeasurableSet (P ∩ Ioi b) volume :=
    ((AEMeasurable.polarizeLeft hf b).nullMeasurable hT).inter measurableSet_Ioi.nullMeasurableSet
  have hvol_E₂ : volume E₂ = volume (P ∩ Ioi b) := by
    rw [← hPIoi_pre, (measurePreserving_reflectAt b).measure_preimage hPIoi_meas]
  have hunion : E₁ ∪ E₂ = (S ∩ Iio b) ∪ (R ∩ Iio b) := by
    ext x
    simp only [E₁, E₂, S, R, mem_union, mem_inter_iff, mem_Iio, mem_preimage, mem_ofPred_eq]
    rcases le_total (f x) (f (reflectAt b x)) with hle | hle
    · rw [max_eq_right hle, min_eq_left hle]; tauto
    · rw [max_eq_left hle, min_eq_right hle]; tauto
  have hinter : E₁ ∩ E₂ = (S ∩ Iio b) ∩ (R ∩ Iio b) := by
    ext x
    simp only [E₁, E₂, S, R, mem_inter_iff, mem_Iio, mem_preimage, mem_ofPred_eq]
    rcases le_total (f x) (f (reflectAt b x)) with hle | hle
    · rw [max_eq_right hle, min_eq_left hle]; tauto
    · rw [max_eq_left hle, min_eq_right hle]; tauto
  have hRIio : R ∩ Iio b = reflectAt b ⁻¹' (S ∩ Ioi b) := by ext x; simp [R]
  have hvol_RIio : volume (R ∩ Iio b) = volume (S ∩ Ioi b) := by
    rw [hRIio, (measurePreserving_reflectAt b).measure_preimage
      (hS.inter measurableSet_Ioi.nullMeasurableSet)]
  calc
    volume P = volume E₁ + volume E₂ := by
      rw [volume_eq_inter_Iio_add_inter_Ioi b P, hPIio, hvol_E₂]
    _ = volume (E₁ ∪ E₂) + volume (E₁ ∩ E₂) := (measure_union_add_inter₀ E₁ hE₂).symm
    _ = volume ((S ∩ Iio b) ∪ (R ∩ Iio b)) + volume ((S ∩ Iio b) ∩ (R ∩ Iio b)) := by
      rw [hunion, hinter]
    _ = volume (S ∩ Iio b) + volume (R ∩ Iio b) :=
      measure_union_add_inter₀ (S ∩ Iio b)
        ((href.nullMeasurable hT).inter measurableSet_Iio.nullMeasurableSet)
    _ = volume S := by rw [hvol_RIio, ← volume_eq_inter_Iio_add_inter_Ioi b S]

/-- Lebesgue preimage-measure invariance of `polarizeRight` on second-countable Borel linear
orders. -/
theorem volume_preimage_polarizeRight {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderClosedTopology α] [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
    (b : ℝ) {f : ℝ → α} (hf : AEMeasurable f volume) {T : Set α} (hT : MeasurableSet T) :
    volume (polarizeRight b f ⁻¹' T) = volume (f ⁻¹' T) := by
  have hneg : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
    Measure.measurePreserving_neg (volume : Measure ℝ)
  have hf_neg : AEMeasurable (fun y ↦ f (-y)) volume :=
    hf.comp_quasiMeasurePreserving hneg.quasiMeasurePreserving
  have hpre : polarizeRight b f ⁻¹' T = Neg.neg ⁻¹' (polarizeLeft (-b) (fun y ↦ f (-y)) ⁻¹' T) := by
    ext x; simp [polarizeRight_eq_polarizeLeft_neg]
  rw [hpre, hneg.measure_preimage ((AEMeasurable.polarizeLeft hf_neg (-b)).nullMeasurable hT),
    volume_preimage_polarizeLeft (-b) hf_neg hT]
  exact hneg.measure_preimage (hf.nullMeasurable hT)

/-- Lebesgue preimage-measure invariance of `polarizeZero` on second-countable Borel linear
orders. -/
theorem volume_preimage_polarizeZero {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderClosedTopology α] [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
    (b : ℝ) {f : ℝ → α} (hf : AEMeasurable f volume) {T : Set α} (hT : MeasurableSet T) :
    volume (polarizeZero b f ⁻¹' T) = volume (f ⁻¹' T) := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [polarizeZero_eq_of_neg hb]; exact volume_preimage_polarizeRight b hf hT
  · rw [polarizeZero_zero_fn]
  · rw [polarizeZero_eq_of_pos hb]; exact volume_preimage_polarizeLeft b hf hT

/-- `polarizeLeft b f` is equimeasurable with `f` on `(ℝ, volume)`. -/
theorem equimeasurable_polarizeLeft (b : ℝ) {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume) :
    Equimeasurable (polarizeLeft b f) volume f volume :=
  equimeasurable_iff.2 fun c ↦ volume_preimage_polarizeLeft b hf (T := Ioi c) measurableSet_Ioi

/-- `polarizeRight b f` is equimeasurable with `f` on `(ℝ, volume)`. -/
theorem equimeasurable_polarizeRight (b : ℝ) {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume) :
    Equimeasurable (polarizeRight b f) volume f volume :=
  equimeasurable_iff.2 fun c ↦ volume_preimage_polarizeRight b hf (T := Ioi c) measurableSet_Ioi

/-- `polarizeZero b f` is equimeasurable with `f` on `(ℝ, volume)`. -/
theorem equimeasurable_polarizeZero (b : ℝ) {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume) :
    Equimeasurable (polarizeZero b f) volume f volume := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [polarizeZero_eq_of_neg hb]; exact equimeasurable_polarizeRight b hf
  · rw [polarizeZero_zero_fn]; exact Equimeasurable.refl f volume
  · rw [polarizeZero_eq_of_pos hb]; exact equimeasurable_polarizeLeft b hf

/-- `polarizeLeft b f` is norm-equimeasurable with `f` on `(ℝ, volume)`. -/
theorem equimeasurableENorm_polarizeLeft {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderClosedTopology α] [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [ContinuousENorm α] (b : ℝ) {f : ℝ → α} (hf : AEMeasurable f volume) :
    EquimeasurableENorm (polarizeLeft b f) volume f volume :=
  equimeasurableENorm_iff.2 fun c ↦ volume_preimage_polarizeLeft b hf (T := {u : α | c < ‖u‖ₑ})
    (isOpen_lt continuous_const continuous_eNorm).measurableSet

/-- `polarizeRight b f` is norm-equimeasurable with `f` on `(ℝ, volume)`. -/
theorem equimeasurableENorm_polarizeRight {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderClosedTopology α] [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [ContinuousENorm α] (b : ℝ) {f : ℝ → α} (hf : AEMeasurable f volume) :
    EquimeasurableENorm (polarizeRight b f) volume f volume :=
  equimeasurableENorm_iff.2 fun c ↦ volume_preimage_polarizeRight b hf (T := {u : α | c < ‖u‖ₑ})
    (isOpen_lt continuous_const continuous_eNorm).measurableSet

/-- `polarizeZero b f` is norm-equimeasurable with `f` on `(ℝ, volume)`. -/
theorem equimeasurableENorm_polarizeZero {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderClosedTopology α] [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [ContinuousENorm α] (b : ℝ) {f : ℝ → α} (hf : AEMeasurable f volume) :
    EquimeasurableENorm (polarizeZero b f) volume f volume := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [polarizeZero_eq_of_neg hb]; exact equimeasurableENorm_polarizeRight b hf
  · rw [polarizeZero_zero_fn]; exact EquimeasurableENorm.refl f volume
  · rw [polarizeZero_eq_of_pos hb]; exact equimeasurableENorm_polarizeLeft b hf

/-- Decreasing rearrangement invariance of `polarizeLeft`. -/
theorem decreasingRearrangement_polarizeLeft (b : ℝ) {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume) :
    (volume : Measure ℝ).decreasingRearrangement (polarizeLeft b f) =
      (volume : Measure ℝ).decreasingRearrangement f :=
  (equimeasurable_polarizeLeft b hf).decreasingRearrangement_eq

/-- Decreasing rearrangement invariance of `polarizeRight`. -/
theorem decreasingRearrangement_polarizeRight (b : ℝ) {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume) :
    (volume : Measure ℝ).decreasingRearrangement (polarizeRight b f) =
      (volume : Measure ℝ).decreasingRearrangement f :=
  (equimeasurable_polarizeRight b hf).decreasingRearrangement_eq

/-- Decreasing rearrangement invariance of `polarizeZero`. -/
theorem decreasingRearrangement_polarizeZero (b : ℝ) {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume) :
    (volume : Measure ℝ).decreasingRearrangement (polarizeZero b f) =
      (volume : Measure ℝ).decreasingRearrangement f :=
  (equimeasurable_polarizeZero b hf).decreasingRearrangement_eq

/-- Schwarz rearrangement invariance of `polarizeLeft`. -/
theorem schwarzRearrangement_polarizeLeft (b : ℝ) {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume) :
    TauCeti.schwarzRearrangement volume (polarizeLeft b f) =
      TauCeti.schwarzRearrangement volume f := by
  ext x
  simp only [TauCeti.schwarzRearrangement_def,
    (equimeasurable_polarizeLeft b hf).measure_setOf_lt_eq]

/-- Schwarz rearrangement invariance of `polarizeRight`. -/
theorem schwarzRearrangement_polarizeRight (b : ℝ) {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume) :
    TauCeti.schwarzRearrangement volume (polarizeRight b f) =
      TauCeti.schwarzRearrangement volume f := by
  ext x
  simp only [TauCeti.schwarzRearrangement_def,
    (equimeasurable_polarizeRight b hf).measure_setOf_lt_eq]

/-- Schwarz rearrangement invariance of `polarizeZero`. -/
theorem schwarzRearrangement_polarizeZero (b : ℝ) {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume) :
    TauCeti.schwarzRearrangement volume (polarizeZero b f) =
      TauCeti.schwarzRearrangement volume f := by
  ext x
  simp only [TauCeti.schwarzRearrangement_def,
    (equimeasurable_polarizeZero b hf).measure_setOf_lt_eq]

/-- Lower Lebesgue integral invariance of `polarizeLeft`. -/
theorem lintegral_polarizeLeft (b : ℝ) {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume) :
    ∫⁻ x, polarizeLeft b f x = ∫⁻ x, f x :=
  (equimeasurable_polarizeLeft b hf).lintegral_eq (AEMeasurable.polarizeLeft hf b) hf

/-- Lower Lebesgue integral invariance of `polarizeRight`. -/
theorem lintegral_polarizeRight (b : ℝ) {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume) :
    ∫⁻ x, polarizeRight b f x = ∫⁻ x, f x :=
  (equimeasurable_polarizeRight b hf).lintegral_eq (AEMeasurable.polarizeRight hf b) hf

/-- Lower Lebesgue integral invariance of `polarizeZero`. -/
theorem lintegral_polarizeZero (b : ℝ) {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume) :
    ∫⁻ x, polarizeZero b f x = ∫⁻ x, f x :=
  (equimeasurable_polarizeZero b hf).lintegral_eq (AEMeasurable.polarizeZero hf b) hf

/-- `Lᵖ` seminorm invariance of `polarizeLeft` for all `p ∈ [0, ∞]`. -/
theorem eLpNorm_polarizeLeft {α : Type*} [TopologicalSpace α]
    [TopologicalSpace.PseudoMetrizableSpace α] [LinearOrder α] [OrderClosedTopology α]
    [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] [ContinuousENorm α] (b : ℝ)
    {f : ℝ → α} (hf : AEStronglyMeasurable f volume) (p : ℝ≥0∞) :
    eLpNorm (polarizeLeft b f) p volume = eLpNorm f p volume :=
  (equimeasurableENorm_polarizeLeft b hf.aemeasurable).eLpNorm_eq
    (AEStronglyMeasurable.polarizeLeft hf b) hf p

/-- `Lᵖ` seminorm invariance of `polarizeRight` for all `p ∈ [0, ∞]`. -/
theorem eLpNorm_polarizeRight {α : Type*} [TopologicalSpace α]
    [TopologicalSpace.PseudoMetrizableSpace α] [LinearOrder α] [OrderClosedTopology α]
    [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] [ContinuousENorm α] (b : ℝ)
    {f : ℝ → α} (hf : AEStronglyMeasurable f volume) (p : ℝ≥0∞) :
    eLpNorm (polarizeRight b f) p volume = eLpNorm f p volume :=
  (equimeasurableENorm_polarizeRight b hf.aemeasurable).eLpNorm_eq
    (AEStronglyMeasurable.polarizeRight hf b) hf p

/-- `Lᵖ` seminorm invariance of `polarizeZero` for all `p ∈ [0, ∞]`. -/
theorem eLpNorm_polarizeZero {α : Type*} [TopologicalSpace α]
    [TopologicalSpace.PseudoMetrizableSpace α] [LinearOrder α] [OrderClosedTopology α]
    [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] [ContinuousENorm α] (b : ℝ)
    {f : ℝ → α} (hf : AEStronglyMeasurable f volume) (p : ℝ≥0∞) :
    eLpNorm (polarizeZero b f) p volume = eLpNorm f p volume :=
  (equimeasurableENorm_polarizeZero b hf.aemeasurable).eLpNorm_eq
    (AEStronglyMeasurable.polarizeZero hf b) hf p

/-- Lebesgue integrability is preserved under `polarizeLeft`. -/
theorem Integrable.polarizeLeft {f : ℝ → ℝ} (hf : Integrable f volume) (b : ℝ) :
    Integrable (MeasureTheory.polarizeLeft b f) volume := by
  have hmeas : AEStronglyMeasurable f volume := hf.aestronglyMeasurable
  rw [← memLp_one_iff_integrable] at hf ⊢
  exact ((equimeasurableENorm_polarizeLeft b hmeas.aemeasurable).memLp_iff
    (AEStronglyMeasurable.polarizeLeft hmeas b) hmeas).2 hf

/-- Lebesgue integrability is preserved under `polarizeRight`. -/
theorem Integrable.polarizeRight {f : ℝ → ℝ} (hf : Integrable f volume) (b : ℝ) :
    Integrable (MeasureTheory.polarizeRight b f) volume := by
  have hmeas : AEStronglyMeasurable f volume := hf.aestronglyMeasurable
  rw [← memLp_one_iff_integrable] at hf ⊢
  exact ((equimeasurableENorm_polarizeRight b hmeas.aemeasurable).memLp_iff
    (AEStronglyMeasurable.polarizeRight hmeas b) hmeas).2 hf

/-- Lebesgue integrability is preserved under `polarizeZero`. -/
theorem Integrable.polarizeZero {f : ℝ → ℝ} (hf : Integrable f volume) (b : ℝ) :
    Integrable (MeasureTheory.polarizeZero b f) volume := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [polarizeZero_eq_of_neg hb]; exact Integrable.polarizeRight hf b
  · rw [polarizeZero_zero_fn]; exact hf
  · rw [polarizeZero_eq_of_pos hb]; exact Integrable.polarizeLeft hf b

private lemma integrable_comp_reflectAt (b : ℝ) {g : ℝ → ℝ} (hg : Integrable g volume) :
    Integrable (fun x ↦ g (reflectAt b x)) volume :=
  ((measurePreserving_reflectAt b).integrable_comp_emb (measurableEmbedding_reflectAt b)).2 hg

/-- Bochner integral invariance of `polarizeLeft` for integrable real-valued functions. -/
theorem integral_polarizeLeft (b : ℝ) {f : ℝ → ℝ} (hf : Integrable f volume) :
    ∫ x, polarizeLeft b f x = ∫ x, f x := by
  have hg : Integrable (polarizeLeft b f) volume := Integrable.polarizeLeft hf b
  have hg_ref : Integrable (fun x ↦ polarizeLeft b f (reflectAt b x)) volume :=
    integrable_comp_reflectAt b hg
  have hf_ref : Integrable (fun x ↦ f (reflectAt b x)) volume :=
    integrable_comp_reflectAt b hf
  have hsum : ∫ x, (polarizeLeft b f x + polarizeLeft b f (reflectAt b x)) =
      ∫ x, (f x + f (reflectAt b x)) :=
    integral_congr_ae (Eventually.of_forall fun x ↦ polarizeLeft_add_reflectAt b f x)
  rw [integral_add hg hg_ref, integral_add hf hf_ref,
    (measurePreserving_reflectAt b).integral_comp (measurableEmbedding_reflectAt b),
    (measurePreserving_reflectAt b).integral_comp (measurableEmbedding_reflectAt b)] at hsum
  linarith

/-- Bochner integral invariance of `polarizeRight` for integrable real-valued functions. -/
theorem integral_polarizeRight (b : ℝ) {f : ℝ → ℝ} (hf : Integrable f volume) :
    ∫ x, polarizeRight b f x = ∫ x, f x := by
  have hg : Integrable (polarizeRight b f) volume := Integrable.polarizeRight hf b
  have hg_ref : Integrable (fun x ↦ polarizeRight b f (reflectAt b x)) volume :=
    integrable_comp_reflectAt b hg
  have hf_ref : Integrable (fun x ↦ f (reflectAt b x)) volume :=
    integrable_comp_reflectAt b hf
  have hsum : ∫ x, (polarizeRight b f x + polarizeRight b f (reflectAt b x)) =
      ∫ x, (f x + f (reflectAt b x)) :=
    integral_congr_ae (Eventually.of_forall fun x ↦ polarizeRight_add_reflectAt b f x)
  rw [integral_add hg hg_ref, integral_add hf hf_ref,
    (measurePreserving_reflectAt b).integral_comp (measurableEmbedding_reflectAt b),
    (measurePreserving_reflectAt b).integral_comp (measurableEmbedding_reflectAt b)] at hsum
  linarith

/-- Bochner integral invariance of `polarizeZero` for integrable real-valued functions. -/
theorem integral_polarizeZero (b : ℝ) {f : ℝ → ℝ} (hf : Integrable f volume) :
    ∫ x, polarizeZero b f x = ∫ x, f x := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [polarizeZero_eq_of_neg hb]; exact integral_polarizeRight b hf
  · simp
  · rw [polarizeZero_eq_of_pos hb]; exact integral_polarizeLeft b hf

end MeasurabilityAndEquimeasurable

/-! ### Real-Valued Schwarz Rearrangement on the Real Line -/

section RealSchwarzRearr

/-- Real-valued Schwarz symmetric decreasing rearrangement of the positive part of `f : ℝ → ℝ` on
`(ℝ, volume)`. -/
def realSchwarzRearr (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (f y)) x).toReal

/-- Definitional unfolding of `MeasureTheory.realSchwarzRearr`. -/
theorem realSchwarzRearr_def (f : ℝ → ℝ) (x : ℝ) :
    realSchwarzRearr f x =
      (TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (f y)) x).toReal := (rfl)

/-- Pointwise evaluation formula for `MeasureTheory.realSchwarzRearr`. -/
@[grind =]
theorem realSchwarzRearr_apply (f : ℝ → ℝ) (x : ℝ) :
    realSchwarzRearr f x =
      (TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (f y)) x).toReal := (rfl)

/-- `realSchwarzRearr` is everywhere nonnegative. -/
@[simp]
theorem realSchwarzRearr_nonneg (f : ℝ → ℝ) (x : ℝ) : 0 ≤ realSchwarzRearr f x :=
  ENNReal.toReal_nonneg

/-- `realSchwarzRearr` is an even function on `ℝ`. -/
@[simp]
theorem realSchwarzRearr_even (f : ℝ → ℝ) (x : ℝ) :
    realSchwarzRearr f (-x) = realSchwarzRearr f x := by
  rw [realSchwarzRearr_def, realSchwarzRearr_def,
    TauCeti.schwarzRearrangement_eq_of_norm_eq volume _ (norm_neg x)]

/-- `realSchwarzRearr` is Borel measurable for any input `f : ℝ → ℝ`. -/
@[fun_prop]
theorem measurable_realSchwarzRearr (f : ℝ → ℝ) : Measurable (realSchwarzRearr f) :=
  (TauCeti.measurable_schwarzRearrangement volume _).ennreal_toReal

/-- For an integrable function `f : ℝ → ℝ`, the extended Schwarz rearrangement of `f⁺` is finite at
every nonzero point `x ≠ 0`. -/
theorem schwarzRearrangement_ofReal_ne_top_of_ne_zero {f : ℝ → ℝ} (hf : Integrable f volume)
    {x : ℝ} (hx : x ≠ 0) :
    TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (f y)) x ≠ ∞ := by
  intro htop
  have hpos : 0 < volume (ball (0 : ℝ) ‖x‖) := measure_ball_pos volume 0 (norm_pos_iff.2 hx)
  have hle : ∞ ≤ ∫⁻ z, TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (f y)) z :=
    calc
      ∞ = ∞ * volume (ball (0 : ℝ) ‖x‖) := (ENNReal.top_mul hpos.ne').symm
      _ = ∫⁻ _ in ball (0 : ℝ) ‖x‖, ∞ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ z in ball (0 : ℝ) ‖x‖,
            TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (f y)) z := by
        refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_
        rw [← htop]
        exact TauCeti.schwarzRearrangement_le_of_norm_le volume _
          ((mem_ball_zero_iff.1 hz).le)
      _ ≤ ∫⁻ z, TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (f y)) z :=
        setLIntegral_le_lintegral _ _
  exact hf.lintegral_schwarzRearrangement_ofReal_ne_top (top_le_iff.1 hle)

/-- Radial monotonicity of `realSchwarzRearr` for integrable `f`: holds whenever `0 < |x|` or the
extended Schwarz rearrangement is finite at `0` (guarding against `∞.toReal = 0` at `x = 0`). -/
theorem realSchwarzRearr_le_of_abs_le {f : ℝ → ℝ} (hf : Integrable f volume) {x y : ℝ}
    (hx : 0 < |x| ∨ TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (f z)) 0 ≠ ∞)
    (hxy : |x| ≤ |y|) :
    realSchwarzRearr f y ≤ realSchwarzRearr f x := by
  have hfin : TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (f z)) x ≠ ∞ := by
    rcases hx with hxpos | h0
    · exact schwarzRearrangement_ofReal_ne_top_of_ne_zero hf (abs_pos.1 hxpos)
    · exact ne_top_of_le_ne_top h0
        (TauCeti.schwarzRearrangement_le_of_norm_le volume _ (by simp))
  exact ENNReal.toReal_mono hfin
    (TauCeti.schwarzRearrangement_le_of_norm_le volume _
      (by simpa only [Real.norm_eq_abs] using hxy))

/-- Integrability of `realSchwarzRearr f` for integrable `f : ℝ → ℝ`. -/
theorem Integrable.realSchwarzRearr {f : ℝ → ℝ} (hf : Integrable f volume) :
    Integrable (MeasureTheory.realSchwarzRearr f) volume :=
  hf.toReal_schwarzRearrangement

/-- For integrable `f : ℝ → ℝ`, `ENNReal.ofReal (realSchwarzRearr f x)` recovers the extended
Schwarz rearrangement of `f⁺` almost everywhere. -/
theorem ENNReal.ofReal_realSchwarzRearr_ae {f : ℝ → ℝ} (hf : Integrable f volume) :
    ∀ᵐ x ∂volume, ENNReal.ofReal (realSchwarzRearr f x) =
      TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (f y)) x :=
  hf.ae_schwarzRearrangement_ofReal_ne_top.mono fun _ hx ↦ ENNReal.ofReal_toReal hx

/-- Bochner integral preservation of `realSchwarzRearr` for a.e.-nonnegative integrable `f`. -/
theorem integral_realSchwarzRearr_eq {f : ℝ → ℝ} (hf_nn : 0 ≤ᵐ[volume] f)
    (hf : Integrable f volume) :
    ∫ x, realSchwarzRearr f x = ∫ x, f x := by
  have hmeas : AEMeasurable
      (TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (f y))) volume :=
    (TauCeti.measurable_schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (f y))).aemeasurable
  rw [show (∫ x, realSchwarzRearr f x) =
      ∫ x, (TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (f y)) x).toReal from rfl,
    integral_toReal hmeas (hf.ae_schwarzRearrangement_ofReal_ne_top.mono fun _ hx ↦ hx.lt_top),
    TauCeti.lintegral_schwarzRearrangement volume hf.aemeasurable.ennreal_ofReal,
    integral_eq_lintegral_of_nonneg_ae hf_nn hf.aestronglyMeasurable]

/-- `realSchwarzRearr` depends only on the Lebesgue a.e. equivalence class of `f`. -/
theorem realSchwarzRearr_congr_ae {f g : ℝ → ℝ} (h : f =ᵐ[volume] g) :
    realSchwarzRearr f = realSchwarzRearr g := by
  have h_of : (fun y ↦ ENNReal.ofReal (f y)) =ᵐ[volume] fun y ↦ ENNReal.ofReal (g y) :=
    h.mono fun y hy ↦ congr_arg ENNReal.ofReal hy
  ext x
  rw [realSchwarzRearr_def, realSchwarzRearr_def, TauCeti.schwarzRearrangement_congr_ae volume h_of]

/-- `realSchwarzRearr` is invariant under `polarizeLeft`. -/
theorem realSchwarzRearr_polarizeLeft (b : ℝ) {f : ℝ → ℝ} (hf : AEMeasurable f volume) :
    realSchwarzRearr (polarizeLeft b f) = realSchwarzRearr f := by
  ext x
  simp only [realSchwarzRearr_def, ENNReal.ofReal_polarizeLeft]
  rw [schwarzRearrangement_polarizeLeft b hf.ennreal_ofReal]

/-- `realSchwarzRearr` is invariant under `polarizeRight`. -/
theorem realSchwarzRearr_polarizeRight (b : ℝ) {f : ℝ → ℝ} (hf : AEMeasurable f volume) :
    realSchwarzRearr (polarizeRight b f) = realSchwarzRearr f := by
  ext x
  simp only [realSchwarzRearr_def, ENNReal.ofReal_polarizeRight]
  rw [schwarzRearrangement_polarizeRight b hf.ennreal_ofReal]

/-- `realSchwarzRearr` is invariant under `polarizeZero`. -/
theorem realSchwarzRearr_polarizeZero (b : ℝ) {f : ℝ → ℝ} (hf : AEMeasurable f volume) :
    realSchwarzRearr (polarizeZero b f) = realSchwarzRearr f := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [polarizeZero_eq_of_neg hb]; exact realSchwarzRearr_polarizeRight b hf
  · rw [polarizeZero_zero_fn]
  · rw [polarizeZero_eq_of_pos hb]; exact realSchwarzRearr_polarizeLeft b hf

private lemma edist_ofReal_eq_ofReal_abs_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    edist (ENNReal.ofReal a) (ENNReal.ofReal b) = ENNReal.ofReal |a - b| := by
  rw [ENNReal.edist_eq_max, ← ENNReal.ofReal_sub a hb, ← ENNReal.ofReal_sub b ha,
    ← (show Monotone ENNReal.ofReal from fun _ _ h ↦ ENNReal.ofReal_le_ofReal h).map_max,
    abs_eq_max_neg, neg_sub]

/-- **`L¹` contraction of `realSchwarzRearr`**: for a.e.-nonnegative integrable functions
`f, g : ℝ → ℝ`, Schwarz rearrangement does not increase `∫ |f - g|`. -/
theorem integral_abs_realSchwarzRearr_sub_le {f g : ℝ → ℝ} (hf_nn : 0 ≤ᵐ[volume] f)
    (hg_nn : 0 ≤ᵐ[volume] g) (hf : Integrable f volume) (hg : Integrable g volume) :
    ∫ x, |realSchwarzRearr f x - realSchwarzRearr g x| ≤ ∫ x, |f x - g x| := by
  have hL_int : Integrable (fun x ↦ |realSchwarzRearr f x - realSchwarzRearr g x|) volume :=
    ((Integrable.realSchwarzRearr hf).sub (Integrable.realSchwarzRearr hg)).abs
  have hR_int : Integrable (fun x ↦ |f x - g x|) volume := (hf.sub hg).abs
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
      hL_int.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
      hR_int.aestronglyMeasurable]
  refine ENNReal.toReal_mono hR_int.lintegral_lt_top.ne ?_
  have hL_eq : (fun x ↦ ENNReal.ofReal |realSchwarzRearr f x - realSchwarzRearr g x|) =ᵐ[volume]
      fun x ↦ edist (TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (f y)) x)
        (TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (g y)) x) := by
    filter_upwards [ENNReal.ofReal_realSchwarzRearr_ae hf,
      ENNReal.ofReal_realSchwarzRearr_ae hg] with x hfx hgx
    rw [← hfx, ← hgx, edist_ofReal_eq_ofReal_abs_sub (realSchwarzRearr_nonneg f x)
      (realSchwarzRearr_nonneg g x)]
  have hR_eq : (fun x ↦ ENNReal.ofReal |f x - g x|) =ᵐ[volume]
      fun x ↦ edist (ENNReal.ofReal (f x)) (ENNReal.ofReal (g x)) := by
    filter_upwards [hf_nn, hg_nn] with x hfx hgx
    exact (edist_ofReal_eq_ofReal_abs_sub hfx hgx).symm
  rw [lintegral_congr_ae hL_eq, lintegral_congr_ae hR_eq]
  simpa only [ENNReal.rpow_one] using
    TauCeti.lintegral_edist_rpow_schwarzRearrangement_le volume
      hf.aemeasurable.ennreal_ofReal hg.aemeasurable.ennreal_ofReal le_rfl

end RealSchwarzRearr

/-! ### `L¹` Contraction, Lipschitz Preservation, and Symmetric-Decreasing Fixed Points -/

section ContractionLipschitzFixed

private lemma abs_max_sub_max_add_abs_min_sub_min_le (u₁ u₂ v₁ v₂ : ℝ) :
    |max u₁ u₂ - max v₁ v₂| + |min u₁ u₂ - min v₁ v₂| ≤ |u₁ - v₁| + |u₂ - v₂| := by
  rcases le_total u₁ u₂ with hu | hu <;> rcases le_total v₁ v₂ with hv | hv <;>
    simp only [max_eq_right, max_eq_left, min_eq_left, min_eq_right, hu, hv] <;>
    rcases abs_cases (u₁ - v₁) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases abs_cases (u₂ - v₂) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases abs_cases (u₂ - v₁) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases abs_cases (u₁ - v₂) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

private lemma abs_polarizeLeft_sub_add_reflectAt_le (b : ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    |polarizeLeft b f x - polarizeLeft b g x| +
        |polarizeLeft b f (reflectAt b x) - polarizeLeft b g (reflectAt b x)| ≤
      |f x - g x| + |f (reflectAt b x) - g (reflectAt b x)| := by
  rcases le_or_gt x b with hx | hx
  · rw [polarizeLeft_of_le f hx, polarizeLeft_of_le g hx,
      polarizeLeft_of_ge f (self_le_reflectAt_iff.2 hx),
      polarizeLeft_of_ge g (self_le_reflectAt_iff.2 hx),
      reflectAt_involutive, min_comm (f _), min_comm (g _)]
    exact abs_max_sub_max_add_abs_min_sub_min_le _ _ _ _
  · rw [polarizeLeft_of_gt f hx, polarizeLeft_of_gt g hx,
      polarizeLeft_of_lt f (reflectAt_lt_self_iff.2 hx),
      polarizeLeft_of_lt g (reflectAt_lt_self_iff.2 hx),
      reflectAt_involutive, add_comm |min _ _ - _|, max_comm (f _), max_comm (g _)]
    exact abs_max_sub_max_add_abs_min_sub_min_le _ _ _ _

/-- **`L¹` contraction of `polarizeLeft`**: two-point left polarization is non-expansive in `L¹`
for arbitrary integrable real-valued functions `f, g : ℝ → ℝ`. -/
theorem integral_abs_polarizeLeft_sub_le (b : ℝ) {f g : ℝ → ℝ} (hf : Integrable f volume)
    (hg : Integrable g volume) :
    ∫ x, |polarizeLeft b f x - polarizeLeft b g x| ≤ ∫ x, |f x - g x| := by
  have hL : Integrable (fun x ↦ |polarizeLeft b f x - polarizeLeft b g x|) volume :=
    ((Integrable.polarizeLeft hf b).sub (Integrable.polarizeLeft hg b)).abs
  have hL_ref : Integrable
      (fun x ↦ |polarizeLeft b f (reflectAt b x) - polarizeLeft b g (reflectAt b x)|) volume :=
    integrable_comp_reflectAt b hL
  have hR : Integrable (fun x ↦ |f x - g x|) volume := (hf.sub hg).abs
  have hR_ref : Integrable (fun x ↦ |f (reflectAt b x) - g (reflectAt b x)|) volume :=
    integrable_comp_reflectAt b hR
  have hmono : ∫ x, (|polarizeLeft b f x - polarizeLeft b g x| +
        |polarizeLeft b f (reflectAt b x) - polarizeLeft b g (reflectAt b x)|) ≤
      ∫ x, (|f x - g x| + |f (reflectAt b x) - g (reflectAt b x)|) :=
    integral_mono (hL.add hL_ref) (hR.add hR_ref) (abs_polarizeLeft_sub_add_reflectAt_le b f g)
  rw [integral_add hL hL_ref, integral_add hR hR_ref,
    (measurePreserving_reflectAt b).integral_comp (measurableEmbedding_reflectAt b)
      (g := fun x ↦ |polarizeLeft b f x - polarizeLeft b g x|),
    (measurePreserving_reflectAt b).integral_comp (measurableEmbedding_reflectAt b)
      (g := fun x ↦ |f x - g x|)] at hmono
  linarith

/-- **`L¹` contraction of `polarizeRight`** for integrable `f, g : ℝ → ℝ`. -/
theorem integral_abs_polarizeRight_sub_le (b : ℝ) {f g : ℝ → ℝ} (hf : Integrable f volume)
    (hg : Integrable g volume) :
    ∫ x, |polarizeRight b f x - polarizeRight b g x| ≤ ∫ x, |f x - g x| := by
  have hneg : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
    Measure.measurePreserving_neg (volume : Measure ℝ)
  have hemb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (Homeomorph.neg ℝ).measurableEmbedding
  simp only [polarizeRight_eq_polarizeLeft_neg]
  rw [hneg.integral_comp hemb
    (g := fun y ↦ |polarizeLeft (-b) (fun z ↦ f (-z)) y - polarizeLeft (-b) (fun z ↦ g (-z)) y|),
    ← hneg.integral_comp hemb (g := fun y ↦ |f y - g y|)]
  exact integral_abs_polarizeLeft_sub_le (-b) ((hneg.integrable_comp_emb hemb).2 hf)
    ((hneg.integrable_comp_emb hemb).2 hg)

/-- **`L¹` contraction of `polarizeZero`** for integrable `f, g : ℝ → ℝ`. -/
theorem integral_abs_polarizeZero_sub_le (b : ℝ) {f g : ℝ → ℝ} (hf : Integrable f volume)
    (hg : Integrable g volume) :
    ∫ x, |polarizeZero b f x - polarizeZero b g x| ≤ ∫ x, |f x - g x| := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [polarizeZero_eq_of_neg hb, polarizeZero_eq_of_neg hb]
    exact integral_abs_polarizeRight_sub_le b hf hg
  · simp
  · rw [polarizeZero_eq_of_pos hb, polarizeZero_eq_of_pos hb]
    exact integral_abs_polarizeLeft_sub_le b hf hg

/-- `polarizeLeft` preserves the `K`-Lipschitz constant of any function `f : ℝ → ℝ`. -/
theorem LipschitzWith.polarizeLeft {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith K f) (b : ℝ) :
    LipschitzWith K (MeasureTheory.polarizeLeft b f) := by
  have href : LipschitzWith K (f ∘ reflectAt b) := by
    simpa only [mul_one] using hf.comp (isometry_reflectAt b).lipschitzWith
  have hmax : LipschitzWith K (fun x ↦ max (f x) (f (reflectAt b x))) := by
    simpa only [max_self, Function.comp_apply] using hf.max href
  have hmin : LipschitzWith K (fun x ↦ min (f x) (f (reflectAt b x))) := by
    simpa only [max_self, Function.comp_apply] using hf.min href
  have hordered : ∀ {x y : ℝ}, x ≤ y →
      dist (MeasureTheory.polarizeLeft b f x) (MeasureTheory.polarizeLeft b f y) ≤
        K * dist x y := by
    intro x y hxy
    rcases le_total y b with hyb | hby
    · rw [polarizeLeft_of_le f (hxy.trans hyb), polarizeLeft_of_le f hyb]
      exact hmax.dist_le_mul x y
    · rcases le_total b x with hbx | hxb
      · rw [polarizeLeft_of_ge f hbx, polarizeLeft_of_ge f hby]
        exact hmin.dist_le_mul x y
      · have h1 : dist (MeasureTheory.polarizeLeft b f x) (MeasureTheory.polarizeLeft b f b) ≤
            K * dist x b := by
          rw [polarizeLeft_of_le f hxb, polarizeLeft_of_le f le_rfl]; exact hmax.dist_le_mul x b
        have h2 : dist (MeasureTheory.polarizeLeft b f b) (MeasureTheory.polarizeLeft b f y) ≤
            K * dist b y := by
          rw [polarizeLeft_of_ge f le_rfl, polarizeLeft_of_ge f hby]; exact hmin.dist_le_mul b y
        calc
          dist (MeasureTheory.polarizeLeft b f x) (MeasureTheory.polarizeLeft b f y) ≤
              dist (MeasureTheory.polarizeLeft b f x) (MeasureTheory.polarizeLeft b f b) +
                dist (MeasureTheory.polarizeLeft b f b) (MeasureTheory.polarizeLeft b f y) :=
            dist_triangle _ _ _
          _ ≤ K * dist x b + K * dist b y := add_le_add h1 h2
          _ = K * dist x y := by
            simp only [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hxb),
              abs_of_nonpos (sub_nonpos.2 hby), abs_of_nonpos (sub_nonpos.2 hxy)]; ring
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rcases le_total x y with hxy | hyx
  · exact hordered hxy
  · rw [dist_comm, dist_comm x y]; exact hordered hyx

/-- `polarizeRight` preserves the `K`-Lipschitz constant of any function `f : ℝ → ℝ`. -/
theorem LipschitzWith.polarizeRight {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith K f) (b : ℝ) :
    LipschitzWith K (MeasureTheory.polarizeRight b f) := by
  have hneg : Isometry (Neg.neg : ℝ → ℝ) := Isometry.of_dist_eq fun x y ↦ by simp [Real.dist_eq]
  have hf_neg : LipschitzWith K (f ∘ Neg.neg) := by
    simpa only [mul_one] using hf.comp hneg.lipschitzWith
  have hcomp : LipschitzWith K ((MeasureTheory.polarizeLeft (-b) (f ∘ Neg.neg)) ∘ Neg.neg) := by
    simpa only [mul_one] using (LipschitzWith.polarizeLeft hf_neg (-b)).comp hneg.lipschitzWith
  have heq : MeasureTheory.polarizeRight b f =
      (MeasureTheory.polarizeLeft (-b) (f ∘ Neg.neg)) ∘ Neg.neg := by
    ext x; exact polarizeRight_eq_polarizeLeft_neg b f x
  rwa [heq]

/-- `polarizeZero` preserves the `K`-Lipschitz constant of any function `f : ℝ → ℝ`. -/
theorem LipschitzWith.polarizeZero {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith K f) (b : ℝ) :
    LipschitzWith K (MeasureTheory.polarizeZero b f) := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [polarizeZero_eq_of_neg hb]; exact LipschitzWith.polarizeRight hf b
  · rw [polarizeZero_zero_fn]; exact hf
  · rw [polarizeZero_eq_of_pos hb]; exact LipschitzWith.polarizeLeft hf b

/-- Every even function `f : ℝ → α` that is antitone on `[0, ∞)` is a fixed point of
`polarizeZero b` for every axis `b : ℝ`. -/
theorem polarizeZero_eq_self_of_even_antitoneOn {α : Type*} [LinearOrder α] {f : ℝ → α}
    (heven : ∀ x, f (-x) = f x) (hanti : AntitoneOn f (Ici 0)) (b : ℝ) :
    polarizeZero b f = f := by
  have habs : ∀ x, f |x| = f x := fun x ↦ by
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg hx, heven]
  have hpos : ∀ {c : ℝ}, 0 < c → ∀ x, polarizeLeft c f x = f x := by
    intro c hc x
    rcases le_or_gt x c with hxc | hcx
    · have hle : |x| ≤ |reflectAt c x| := by
        rw [← sq_le_sq, reflectAt_def]
        nlinarith
      have hfle : f (reflectAt c x) ≤ f x := by
        rw [← habs (reflectAt c x), ← habs x]
        exact hanti (abs_nonneg x) (abs_nonneg _) hle
      rw [polarizeLeft_of_le f hxc, max_eq_left hfle]
    · have hle : |reflectAt c x| ≤ |x| := by
        rw [← sq_le_sq, reflectAt_def]
        nlinarith
      have hfle : f x ≤ f (reflectAt c x) := by
        rw [← habs x, ← habs (reflectAt c x)]
        exact hanti (abs_nonneg _) (abs_nonneg x) hle
      rw [polarizeLeft_of_gt f hcx, min_eq_left hfle]
  ext x
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [polarizeZero_of_neg hb, polarizeRight_eq_polarizeLeft_neg]
    have hfun : (fun y ↦ f (-y)) = f := funext heven
    rw [hfun, hpos (neg_pos.2 hb), heven]
  · simp
  · rw [polarizeZero_of_pos hb, hpos hb]

/-- The extended Schwarz rearrangement `TauCeti.schwarzRearrangement volume g` is invariant under
`polarizeZero b` for every `b : ℝ`. -/
@[simp]
theorem polarizeZero_schwarzRearrangement (b : ℝ) (g : ℝ → ℝ≥0∞) :
    polarizeZero b (TauCeti.schwarzRearrangement volume g) =
      TauCeti.schwarzRearrangement volume g :=
  polarizeZero_eq_self_of_even_antitoneOn
    (fun x ↦ TauCeti.schwarzRearrangement_eq_of_norm_eq volume g (norm_neg x))
    (fun x hx y hy hxy ↦ TauCeti.schwarzRearrangement_le_of_norm_le volume g
      (by simpa [Real.norm_eq_abs, abs_of_nonneg (mem_Ici.1 hx),
        abs_of_nonneg (mem_Ici.1 hy)] using hxy))
    b

/-- For integrable `f : ℝ → ℝ`, `realSchwarzRearr f` is a.e. invariant under `polarizeZero b`. -/
theorem polarizeZero_realSchwarzRearr_ae (b : ℝ) {f : ℝ → ℝ} (hf : Integrable f volume) :
    polarizeZero b (realSchwarzRearr f) =ᵐ[volume] realSchwarzRearr f := by
  have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  have hne_ref : ∀ᵐ x : ℝ ∂volume, reflectAt b x ≠ 0 :=
    (measurePreserving_reflectAt b).quasiMeasurePreserving.ae hne0
  filter_upwards [hne0, hne_ref] with x hx0 hxref
  let F := TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (f y))
  have hfx : F x ≠ ∞ := schwarzRearrangement_ofReal_ne_top_of_ne_zero hf hx0
  have hfr : F (reflectAt b x) ≠ ∞ := schwarzRearrangement_ofReal_ne_top_of_ne_zero hf hxref
  have hmax : max (F x).toReal (F (reflectAt b x)).toReal =
      (max (F x) (F (reflectAt b x))).toReal := by
    rcases le_total (F x) (F (reflectAt b x)) with h | h
    · rw [max_eq_right h, max_eq_right (ENNReal.toReal_mono hfr h)]
    · rw [max_eq_left h, max_eq_left (ENNReal.toReal_mono hfx h)]
  have hmin : min (F x).toReal (F (reflectAt b x)).toReal =
      (min (F x) (F (reflectAt b x))).toReal := by
    rcases le_total (F x) (F (reflectAt b x)) with h | h
    · rw [min_eq_left h, min_eq_left (ENNReal.toReal_mono hfr h)]
    · rw [min_eq_right h, min_eq_right (ENNReal.toReal_mono hfx h)]
  have hEq : polarizeZero b F x = F x :=
    congr_fun (polarizeZero_schwarzRearrangement b (fun y ↦ ENNReal.ofReal (f y))) x
  have hval : ∀ z, realSchwarzRearr f z = (F z).toReal := fun z ↦ realSchwarzRearr_def f z
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [polarizeZero_of_neg hb] at hEq ⊢
    rcases le_or_gt b x with hbx | hxb
    · rw [polarizeRight_of_ge _ hbx, hval, hval, hmax, ← polarizeRight_of_ge F hbx, hEq]
    · rw [polarizeRight_of_lt _ hxb, hval, hval, hmin, ← polarizeRight_of_lt F hxb, hEq]
  · simp
  · rw [polarizeZero_of_pos hb] at hEq ⊢
    rcases le_or_gt x b with hxb | hbx
    · rw [polarizeLeft_of_le _ hxb, hval, hval, hmax, ← polarizeLeft_of_le F hxb, hEq]
    · rw [polarizeLeft_of_gt _ hbx, hval, hval, hmin, ← polarizeLeft_of_gt F hbx, hEq]

/-! ### Non-Vacuity Benchmark -/

/-- Explicit step-function benchmark `f = (Icc 1 2).indicator 1` and `b = 1 / 2` witnessing that
`polarizeZero b f` genuinely shifts support toward the origin (`¬ (polarizeZero b f =ᵐ[volume] f)`)
while preserving integrability and total integral `∫ polarizeZero b f = ∫ f = 1`. -/
theorem exists_polarizeZero_ne_ae :
    ∃ (b : ℝ) (f : ℝ → ℝ), Integrable f volume ∧ (∀ x, 0 ≤ f x) ∧
      ¬ (polarizeZero b f =ᵐ[volume] f) ∧
      (∫ x, polarizeZero b f x) = ∫ x, f x ∧ (∫ x, f x) = 1 := by
  have hf_int : Integrable ((Icc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ))) volume :=
    (integrableOn_const (hs := by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc
  have hf_nn : ∀ x, 0 ≤ (Icc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) x :=
    fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hf_int_val : (∫ x, (Icc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) x) = 1 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    norm_num
  have hnot_ae : ¬ (polarizeZero (1 / 2 : ℝ) ((Icc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)))
      =ᵐ[volume] (Icc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ))) := by
    intro hae
    have hsub : Ioo (-1 : ℝ) 0 ⊆
        {x | polarizeZero (1 / 2 : ℝ) ((Icc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ))) x ≠
          (Icc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) x} := by
      intro x hx
      have hx_not : x ∉ Icc (1 : ℝ) 2 := fun hm ↦ by linarith [hx.2, hm.1]
      have href_mem : reflectAt (1 / 2 : ℝ) x ∈ Icc (1 : ℝ) 2 := by
        rw [reflectAt_def]; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rw [mem_ofPred_eq, polarizeZero_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        polarizeLeft_of_lt _ (by linarith [hx.2]),
        indicator_of_notMem hx_not, indicator_of_mem href_mem]
      norm_num
    have hpos : 0 < volume (Ioo (-1 : ℝ) 0) := by simp [Real.volume_Ioo]
    exact hpos.ne' (measure_mono_null hsub (ae_iff.1 hae))
  exact ⟨1 / 2, (Icc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)), hf_int, hf_nn, hnot_ae,
    integral_polarizeZero (1 / 2) hf_int, hf_int_val⟩

end ContractionLipschitzFixed

end MeasureTheory
