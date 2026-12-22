module

public import PaperLib.Analysis.Complex.StarlikeRadius.CaratheodoryOrder
public import PaperLib.Analysis.UnivalentFunctions.Subordination
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.CDF
import TauCeti.Analysis.Complex.Herglotz.Basic
import TauCeti.Analysis.Complex.Herglotz.WeakConvergence
import TauCeti.MeasureTheory.Group.Circle
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Carathéodory Class of Order $\rho$ and the Pinchuk–Padmanabhan Class $\mathcal{P}_k(\rho)$
Develops $\mathcal{P}(\rho)$ ($\rho < 1$, factored onto the canonical predicate
`PaperLib.Complex.IsCaratheodoryOrder` from
`PaperLib.Analysis.Complex.StarlikeRadius.CaratheodoryOrder`) and the Pinchuk–Padmanabhan class
$\mathcal{P}_k(\rho)$ ($k \ge 2$, $\rho < 1$) on `Metric.ball (0 : ℂ) 1` and
`Metric.ball (0 : ℂ) R`: affine reduction to $\mathcal{P}$, convexity, kernel
$p_\rho(z) = (1 + (1 - 2\rho)z)/(1 - z)$, Pinchuk's two-Carathéodory decomposition,
$\mathcal{P}_2(\rho) = \mathcal{P}(\rho)$, separation on
$\mathcal{P}_4(0) \setminus \mathcal{P}_2(0)$, and the Padmanabhan–Parvatham Lebesgue–Stieltjes
representation, all under standard Lean axioms.

## Main declarations
- `Complex.IsCaratheodoryOfOrder`, `Complex.IsCaratheodoryOfOrderOnBall`,
  `Complex.caratheodoryKernelOfOrder`, `Complex.isCaratheodoryOfOrder_iff_isNormalizedCaratheodory`.
- `Complex.IsPinchukPadmanabhan`, `Complex.IsPinchukPadmanabhanOnBall`,
  `Complex.isPinchukPadmanabhan_iff_exists_isCaratheodoryOfOrder`,
  `Complex.isPinchukPadmanabhan_two_iff`, `Complex.pinchukExtremalFour`,
  `Complex.exists_stieltjes_rep_of_isPinchukPadmanabhan`.

## References

* Om Ahuja, Asena Çetinkaya, Naveen Kumar Jain, *Mittag-Leffler Operator Connected with Certain
  Subclasses of Bazilevič functions*, arXiv:2109.13509 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Complex

private lemma mapsTo_ball_mul {R : ℝ} (hR : 0 < R) :
    MapsTo (fun z : ℂ ↦ (R : ℂ) * z) (Metric.ball 0 1) (Metric.ball 0 R) ∧
      MapsTo (fun w : ℂ ↦ (R : ℂ)⁻¹ * w) (Metric.ball 0 R) (Metric.ball 0 1) :=
  ⟨fun _ hz ↦ by rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hR.le]
                 exact mul_lt_of_lt_one_right hR (mem_ball_zero_iff.mp hz),
   fun _ hw ↦ by rw [mem_ball_zero_iff, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hR.le,
                   inv_mul_lt_iff₀ hR, mul_one]; exact mem_ball_zero_iff.mp hw⟩

private lemma affineNorm_diff_zero {ρ : ℝ} (hρ : ρ < 1) {p : ℂ → ℂ} :
    (DifferentiableOn ℂ p (Metric.ball 0 1) ↔
        DifferentiableOn ℂ (fun z ↦ (p z - (ρ : ℂ)) / ((1 - ρ : ℝ) : ℂ)) (Metric.ball 0 1)) ∧
      (p 0 = 1 ↔ (p 0 - (ρ : ℂ)) / ((1 - ρ : ℝ) : ℂ) = 1) := by
  have hne : ((1 - ρ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sub_pos.mpr hρ).ne'
  refine ⟨⟨fun hd ↦ (hd.sub_const _).div_const _, fun hd ↦ ((hd.mul_const _).add_const _).congr
    fun z _ ↦ by rw [div_mul_cancel₀ _ hne, sub_add_cancel]⟩,
    ⟨fun h0 ↦ by
      rw [h0, (by push_cast; ring : (1 : ℂ) - (ρ : ℂ) = ((1 - ρ : ℝ) : ℂ)), div_self hne],
     fun h0 ↦ ?_⟩⟩
  have hmul := congrArg (fun w : ℂ ↦ w * ((1 - ρ : ℝ) : ℂ) + (ρ : ℂ)) h0
  rw [div_mul_cancel₀ _ hne, sub_add_cancel] at hmul
  linear_combination hmul + (by push_cast; ring : ((1 - ρ : ℝ) : ℂ) + (ρ : ℂ) = 1)

/-- The Carathéodory class $\mathcal{P}(\rho)$ of order $\rho$ on `Metric.ball (0 : ℂ) 1`,
factored onto the canonical predicate `PaperLib.Complex.IsCaratheodoryOrder`. -/
@[expose]
def IsCaratheodoryOfOrder (ρ : ℝ) (p : ℂ → ℂ) : Prop :=
  PaperLib.Complex.IsCaratheodoryOrder ρ p

/-- Strict real-part characterization of `IsCaratheodoryOfOrder`. -/
theorem isCaratheodoryOfOrder_def {ρ : ℝ} {p : ℂ → ℂ} : IsCaratheodoryOfOrder ρ p ↔
    DifferentiableOn ℂ p (Metric.ball 0 1) ∧ p 0 = 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, ρ < (p z).re :=
  ⟨fun hp ↦
    ⟨PaperLib.Complex.IsCaratheodoryOrder.differentiableOn hp,
      PaperLib.Complex.IsCaratheodoryOrder.map_zero hp,
      fun _ hz ↦ PaperLib.Complex.IsCaratheodoryOrder.lt_re hp hz⟩,
   fun ⟨hd, h0, hre⟩ ↦ PaperLib.Complex.isCaratheodoryOrder_iff.mpr
    ⟨by simpa [h0] using hre 0 (mem_ball_self one_pos), hd, h0, fun z hz ↦ (hre z hz).le⟩⟩

/-- Characterization of `IsCaratheodoryOfOrder`. -/
@[simp, grind =] theorem isCaratheodoryOfOrder_iff {ρ : ℝ} {p : ℂ → ℂ} :
    IsCaratheodoryOfOrder ρ p ↔ DifferentiableOn ℂ p (Metric.ball 0 1) ∧ p 0 = 1 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ρ < (p z).re := isCaratheodoryOfOrder_def

/-- The Carathéodory class of order $\rho$ on `Metric.ball (0 : ℂ) R`. -/
def IsCaratheodoryOfOrderOnBall (ρ R : ℝ) (p : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ p (Metric.ball 0 R) ∧ p 0 = 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) R, ρ < (p z).re

/-- Definitional unfolding of `IsCaratheodoryOfOrderOnBall`. -/
theorem isCaratheodoryOfOrderOnBall_def {ρ R : ℝ} {p : ℂ → ℂ} : IsCaratheodoryOfOrderOnBall ρ R p ↔
    DifferentiableOn ℂ p (Metric.ball 0 R) ∧ p 0 = 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) R, ρ < (p z).re :=
  by rw [IsCaratheodoryOfOrderOnBall]

/-- Characterization of `IsCaratheodoryOfOrderOnBall`. -/
@[simp, grind =] theorem isCaratheodoryOfOrderOnBall_iff {ρ R : ℝ} {p : ℂ → ℂ} :
    IsCaratheodoryOfOrderOnBall ρ R p ↔ DifferentiableOn ℂ p (Metric.ball 0 R) ∧ p 0 = 1 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R, ρ < (p z).re := isCaratheodoryOfOrderOnBall_def

/-- On radius `R = 1`, `IsCaratheodoryOfOrderOnBall` coincides with `IsCaratheodoryOfOrder`. -/
theorem isCaratheodoryOfOrderOnBall_one_iff {ρ : ℝ} {p : ℂ → ℂ} :
    IsCaratheodoryOfOrderOnBall ρ 1 p ↔ IsCaratheodoryOfOrder ρ p := by simp

/-- Holomorphy projection for `IsCaratheodoryOfOrder`. -/
theorem IsCaratheodoryOfOrder.differentiableOn {ρ : ℝ} {p : ℂ → ℂ}
    (hp : IsCaratheodoryOfOrder ρ p) : DifferentiableOn ℂ p (Metric.ball 0 1) :=
  PaperLib.Complex.IsCaratheodoryOrder.differentiableOn hp

/-- Normalization `p 0 = 1` for `IsCaratheodoryOfOrder`. -/
theorem IsCaratheodoryOfOrder.map_zero {ρ : ℝ} {p : ℂ → ℂ} (hp : IsCaratheodoryOfOrder ρ p) :
    p 0 = 1 :=
  PaperLib.Complex.IsCaratheodoryOrder.map_zero hp

/-- Lower bound `ρ < (p z).re` on `Metric.ball (0 : ℂ) 1` for `IsCaratheodoryOfOrder`. -/
theorem IsCaratheodoryOfOrder.re_gt {ρ : ℝ} {p : ℂ → ℂ} (hp : IsCaratheodoryOfOrder ρ p) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ρ < (p z).re :=
  PaperLib.Complex.IsCaratheodoryOrder.lt_re hp hz

/-- Existence of a function in `IsCaratheodoryOfOrder ρ` forces `ρ < 1`. -/
theorem IsCaratheodoryOfOrder.lt_one {ρ : ℝ} {p : ℂ → ℂ} (hp : IsCaratheodoryOfOrder ρ p) :
    ρ < 1 :=
  PaperLib.Complex.IsCaratheodoryOrder.lt_one hp

/-- `IsCaratheodoryOfOrder ρ` depends only on values on `Metric.ball (0 : ℂ) 1`. -/
theorem IsCaratheodoryOfOrder.congr {ρ : ℝ} {p₁ p₂ : ℂ → ℂ} (hp : IsCaratheodoryOfOrder ρ p₁)
    (heq : Set.EqOn p₁ p₂ (Metric.ball 0 1)) : IsCaratheodoryOfOrder ρ p₂ :=
  PaperLib.Complex.IsCaratheodoryOrder.congr hp heq

/-- Order monotonicity for `IsCaratheodoryOfOrder`: `ρ₁ ≤ ρ₂` enlarges $\mathcal{P}(\rho)$. -/
theorem IsCaratheodoryOfOrder.mono {ρ₁ ρ₂ : ℝ} {p : ℂ → ℂ} (hρ : ρ₁ ≤ ρ₂)
    (hp : IsCaratheodoryOfOrder ρ₂ p) : IsCaratheodoryOfOrder ρ₁ p :=
  PaperLib.Complex.isCaratheodoryOrder_iff.mpr
    ⟨hρ.trans_lt hp.lt_one, hp.differentiableOn, hp.map_zero,
      fun _ hz ↦ hρ.trans (PaperLib.Complex.IsCaratheodoryOrder.le_re hp hz)⟩

/-- Rescaling characterization of `IsCaratheodoryOfOrderOnBall` for `0 < R`. -/
theorem isCaratheodoryOfOrderOnBall_iff_comp_mul {ρ R : ℝ} (hR : 0 < R) {p : ℂ → ℂ} :
    IsCaratheodoryOfOrderOnBall ρ R p ↔ IsCaratheodoryOfOrder ρ (fun z ↦ p ((R : ℂ) * z)) := by
  have hR_ne : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
  obtain ⟨hmul, hinv⟩ := mapsTo_ball_mul hR
  rw [isCaratheodoryOfOrderOnBall_iff, isCaratheodoryOfOrder_iff]
  refine ⟨fun ⟨hd, h0, hre⟩ ↦ ⟨hd.comp ((differentiableOn_const _).mul differentiableOn_id) hmul,
    by simpa using h0, fun z hz ↦ hre _ (hmul hz)⟩, fun ⟨hd, h0, hre⟩ ↦ ⟨?_, by simpa using h0,
    fun w hw ↦ ?_⟩⟩
  · refine (hd.comp ((differentiableOn_const _).mul differentiableOn_id) hinv).congr fun w _ ↦ ?_
    simp only [Function.comp_apply, Pi.mul_apply, id_eq, ← mul_assoc, mul_inv_cancel₀ hR_ne,
      one_mul]
  · simpa only [← mul_assoc, mul_inv_cancel₀ hR_ne, one_mul] using hre ((R : ℂ)⁻¹ * w) (hinv hw)

/-- At order `ρ = 0`, `IsCaratheodoryOfOrder 0` coincides with `IsNormalizedCaratheodory`. -/
theorem isCaratheodoryOfOrder_zero_iff {p : ℂ → ℂ} :
    IsCaratheodoryOfOrder 0 p ↔ IsNormalizedCaratheodory p :=
  PaperLib.Complex.isCaratheodoryOrder_zero_iff_isNormalizedCaratheodory

/-- For `ρ < 1`, `p ∈ IsCaratheodoryOfOrder ρ` iff `z ↦ (p z - ρ) / (1 - ρ)` belongs to
`IsNormalizedCaratheodory`. -/
theorem isCaratheodoryOfOrder_iff_isNormalizedCaratheodory {ρ : ℝ} (hρ : ρ < 1) {p : ℂ → ℂ} :
    IsCaratheodoryOfOrder ρ p ↔
      IsNormalizedCaratheodory (fun z ↦ (p z - (ρ : ℂ)) / ((1 - ρ : ℝ) : ℂ)) := by
  rw [IsCaratheodoryOfOrder, PaperLib.Complex.isCaratheodoryOrder_iff_isNormalizedCaratheodory]
  exact and_iff_right hρ

/-- The Carathéodory class `IsCaratheodoryOfOrder ρ` is convex over `ℝ`. -/
theorem convex_setOf_isCaratheodoryOfOrder (ρ : ℝ) :
    Convex ℝ {p : ℂ → ℂ | IsCaratheodoryOfOrder ρ p} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  refine PaperLib.Complex.isCaratheodoryOrder_iff.mpr
    ⟨hp₁.lt_one, (hp₁.differentiableOn.const_smul a).add (hp₂.differentiableOn.const_smul b),
      ?_, fun z hz ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, hp₁.map_zero, hp₂.map_zero, real_smul, mul_one]
    exact_mod_cast hab
  · simp only [Pi.add_apply, Pi.smul_apply, real_smul, add_re, mul_re, ofReal_re, ofReal_im,
      zero_mul, sub_zero]
    linarith [mul_le_mul_of_nonneg_left (PaperLib.Complex.IsCaratheodoryOrder.le_re hp₁ hz) ha,
      mul_le_mul_of_nonneg_left (PaperLib.Complex.IsCaratheodoryOrder.le_re hp₂ hz) hb,
      (by linear_combination ρ * hab : a * ρ + b * ρ = ρ)]

/-- Extremal Carathéodory kernel of order `ρ`: `(1 + (1 - 2 * ρ) * z) / (1 - z)`. -/
noncomputable def caratheodoryKernelOfOrder (ρ : ℝ) (z : ℂ) : ℂ :=
  (1 + ((1 - 2 * ρ : ℝ) : ℂ) * z) / (1 - z)

/-- Function-level unfolding of `caratheodoryKernelOfOrder`. -/
theorem caratheodoryKernelOfOrder_def (ρ : ℝ) :
    caratheodoryKernelOfOrder ρ = fun z ↦ (1 + ((1 - 2 * ρ : ℝ) : ℂ) * z) / (1 - z) := by rfl

/-- Pointwise evaluation of `caratheodoryKernelOfOrder`. -/
@[simp, grind =] theorem caratheodoryKernelOfOrder_apply (ρ : ℝ) (z : ℂ) :
    caratheodoryKernelOfOrder ρ z = (1 + ((1 - 2 * ρ : ℝ) : ℂ) * z) / (1 - z) := by rfl

/-- Normalization `caratheodoryKernelOfOrder ρ 0 = 1`. -/
theorem caratheodoryKernelOfOrder_zero (ρ : ℝ) : caratheodoryKernelOfOrder ρ 0 = 1 := by simp

/-- Away from `z = 1`, `caratheodoryKernelOfOrder ρ` is an affine image of
`cayleyCaratheodoryKernel`. -/
theorem caratheodoryKernelOfOrder_eq_affine (ρ : ℝ) {z : ℂ} (hz : z ≠ 1) :
    caratheodoryKernelOfOrder ρ z = (ρ : ℂ) + ((1 - ρ : ℝ) : ℂ) * cayleyCaratheodoryKernel z := by
  have hne : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  rw [caratheodoryKernelOfOrder_apply, cayleyCaratheodoryKernel_apply]
  field_simp [hne]; push_cast; ring

/-- For `ρ < 1`, `caratheodoryKernelOfOrder ρ` belongs to `IsCaratheodoryOfOrder ρ`. -/
theorem isCaratheodoryOfOrder_caratheodoryKernelOfOrder {ρ : ℝ} (hρ : ρ < 1) :
    IsCaratheodoryOfOrder ρ (caratheodoryKernelOfOrder ρ) := by
  rw [isCaratheodoryOfOrder_iff_isNormalizedCaratheodory hρ, ← isCaratheodoryOfOrder_zero_iff]
  have hne : ((1 - ρ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sub_pos.mpr hρ).ne'
  refine (isCaratheodoryOfOrder_zero_iff.mpr isNormalizedCaratheodory_cayleyCaratheodoryKernel
    ).congr fun z hz ↦ ?_
  rw [caratheodoryKernelOfOrder_eq_affine ρ (fun h1 ↦ by simp [h1] at hz)]; field_simp [hne]; ring

/-- The Pinchuk–Padmanabhan class $\mathcal{P}_k(\rho)$ on `Metric.ball (0 : ℂ) 1`. -/
def IsPinchukPadmanabhan (k ρ : ℝ) (p : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ p (Metric.ball 0 1) ∧ p 0 = 1 ∧ ∀ r ∈ Set.Ioo (0 : ℝ) 1,
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      |((p ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re - ρ) / (1 - ρ)|) ≤ k * Real.pi

/-- Definitional unfolding of `IsPinchukPadmanabhan`. -/
theorem isPinchukPadmanabhan_def {k ρ : ℝ} {p : ℂ → ℂ} :
    IsPinchukPadmanabhan k ρ p ↔ DifferentiableOn ℂ p (Metric.ball 0 1) ∧ p 0 = 1 ∧
      ∀ r ∈ Set.Ioo (0 : ℝ) 1, (∫ θ in (0 : ℝ)..(2 * Real.pi),
        |((p ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re - ρ) / (1 - ρ)|) ≤ k * Real.pi := by
  rw [IsPinchukPadmanabhan]

/-- Characterization of `IsPinchukPadmanabhan`. -/
@[simp, grind =] theorem isPinchukPadmanabhan_iff {k ρ : ℝ} {p : ℂ → ℂ} :
    IsPinchukPadmanabhan k ρ p ↔ DifferentiableOn ℂ p (Metric.ball 0 1) ∧ p 0 = 1 ∧
      ∀ r ∈ Set.Ioo (0 : ℝ) 1, (∫ θ in (0 : ℝ)..(2 * Real.pi),
        |((p ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re - ρ) / (1 - ρ)|) ≤ k * Real.pi :=
  isPinchukPadmanabhan_def

/-- The Pinchuk–Padmanabhan class $\mathcal{P}_k(\rho)$ on `Metric.ball (0 : ℂ) R`. -/
def IsPinchukPadmanabhanOnBall (k ρ R : ℝ) (p : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ p (Metric.ball 0 R) ∧ p 0 = 1 ∧ ∀ r ∈ Set.Ioo (0 : ℝ) R,
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      |((p ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re - ρ) / (1 - ρ)|) ≤ k * Real.pi

/-- Definitional unfolding of `IsPinchukPadmanabhanOnBall`. -/
theorem isPinchukPadmanabhanOnBall_def {k ρ R : ℝ} {p : ℂ → ℂ} :
    IsPinchukPadmanabhanOnBall k ρ R p ↔ DifferentiableOn ℂ p (Metric.ball 0 R) ∧ p 0 = 1 ∧
      ∀ r ∈ Set.Ioo (0 : ℝ) R, (∫ θ in (0 : ℝ)..(2 * Real.pi),
        |((p ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re - ρ) / (1 - ρ)|) ≤ k * Real.pi := by
  rw [IsPinchukPadmanabhanOnBall]

/-- Characterization of `IsPinchukPadmanabhanOnBall`. -/
@[simp, grind =] theorem isPinchukPadmanabhanOnBall_iff {k ρ R : ℝ} {p : ℂ → ℂ} :
    IsPinchukPadmanabhanOnBall k ρ R p ↔ DifferentiableOn ℂ p (Metric.ball 0 R) ∧ p 0 = 1 ∧
      ∀ r ∈ Set.Ioo (0 : ℝ) R, (∫ θ in (0 : ℝ)..(2 * Real.pi),
        |((p ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re - ρ) / (1 - ρ)|) ≤ k * Real.pi :=
  isPinchukPadmanabhanOnBall_def

/-- On radius `R = 1`, `IsPinchukPadmanabhanOnBall` coincides with `IsPinchukPadmanabhan`. -/
theorem isPinchukPadmanabhanOnBall_one_iff {k ρ : ℝ} {p : ℂ → ℂ} :
    IsPinchukPadmanabhanOnBall k ρ 1 p ↔ IsPinchukPadmanabhan k ρ p := by simp

/-- Holomorphy projection for `IsPinchukPadmanabhan`. -/
theorem IsPinchukPadmanabhan.differentiableOn {k ρ : ℝ} {p : ℂ → ℂ}
    (hp : IsPinchukPadmanabhan k ρ p) : DifferentiableOn ℂ p (Metric.ball 0 1) := hp.1

/-- Normalization `p 0 = 1` for `IsPinchukPadmanabhan`. -/
theorem IsPinchukPadmanabhan.map_zero {k ρ : ℝ} {p : ℂ → ℂ} (hp : IsPinchukPadmanabhan k ρ p) :
    p 0 = 1 := hp.2.1

/-- `IsPinchukPadmanabhan k ρ` depends only on values on `Metric.ball (0 : ℂ) 1`. -/
theorem IsPinchukPadmanabhan.congr {k ρ : ℝ} {p₁ p₂ : ℂ → ℂ}
    (hp : IsPinchukPadmanabhan k ρ p₁) (heq : Set.EqOn p₁ p₂ (Metric.ball 0 1)) :
    IsPinchukPadmanabhan k ρ p₂ := by
  refine ⟨hp.1.congr heq.symm, (heq (mem_ball_self one_pos)).symm.trans hp.2.1, fun r hr ↦ ?_⟩
  have hcongr : ∀ θ : ℝ, p₂ ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) =
      p₁ ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) := fun θ ↦ (heq (by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr.1.le,
      norm_exp_ofReal_mul_I, mul_one]; exact hr.2)).symm
  simpa only [hcongr] using hp.2.2 r hr

/-- Restriction to a smaller concentric disc preserves `IsPinchukPadmanabhanOnBall`. -/
theorem IsPinchukPadmanabhanOnBall.mono_radius {k ρ R₁ R₂ : ℝ} {p : ℂ → ℂ} (hR : R₁ ≤ R₂)
    (hp : IsPinchukPadmanabhanOnBall k ρ R₂ p) : IsPinchukPadmanabhanOnBall k ρ R₁ p :=
  ⟨hp.1.mono (Metric.ball_subset_ball hR), hp.2.1, fun r hr ↦ hp.2.2 r ⟨hr.1, hr.2.trans_le hR⟩⟩

/-- Rescaling characterization of `IsPinchukPadmanabhanOnBall` for `0 < R`. -/
theorem isPinchukPadmanabhanOnBall_iff_comp_mul {k ρ R : ℝ} (hR : 0 < R) {p : ℂ → ℂ} :
    IsPinchukPadmanabhanOnBall k ρ R p ↔
      IsPinchukPadmanabhan k ρ (fun z ↦ p ((R : ℂ) * z)) := by
  have hR_ne : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
  obtain ⟨hmul, hinv⟩ := mapsTo_ball_mul hR
  refine ⟨fun ⟨hd, h0, hint⟩ ↦ ⟨hd.comp ((differentiableOn_const _).mul differentiableOn_id) hmul,
    by simpa using h0, fun s hs ↦ by
      simpa only [← mul_assoc, ← ofReal_mul] using
        hint (R * s) ⟨mul_pos hR hs.1, mul_lt_of_lt_one_right hR hs.2⟩⟩,
    fun ⟨hd, h0, hint⟩ ↦ ⟨?_, by simpa using h0, fun r hr ↦ by
      simpa only [← mul_assoc, ← ofReal_mul, mul_div_cancel₀ r hR.ne'] using
        hint (r / R) ⟨div_pos hr.1 hR, (div_lt_one hR).mpr hr.2⟩⟩⟩
  refine (hd.comp ((differentiableOn_const _).mul differentiableOn_id) hinv).congr fun w _ ↦ ?_
  simp only [Function.comp_apply, Pi.mul_apply, id_eq, ← mul_assoc, mul_inv_cancel₀ hR_ne, one_mul]

/-- For `ρ < 1`, `p ∈ IsPinchukPadmanabhan k ρ` iff `z ↦ (p z - ρ) / (1 - ρ)` belongs to
`IsPinchukPadmanabhan k 0`. -/
theorem isPinchukPadmanabhan_iff_zero {k ρ : ℝ} (hρ : ρ < 1) {p : ℂ → ℂ} :
    IsPinchukPadmanabhan k ρ p ↔
      IsPinchukPadmanabhan k 0 (fun z ↦ (p z - (ρ : ℂ)) / ((1 - ρ : ℝ) : ℂ)) := by
  obtain ⟨hdiff, hzero⟩ := affineNorm_diff_zero hρ (p := p)
  have hpt : ∀ w : ℂ,
      ((((w - (ρ : ℂ)) / ((1 - ρ : ℝ) : ℂ)).re - 0) / (1 - 0)) = (w.re - ρ) / (1 - ρ) := fun w ↦ by
    simp only [sub_zero, div_one, div_ofReal_re, sub_re, ofReal_re]
  exact ⟨fun ⟨hd, h0, hint⟩ ↦
      ⟨hdiff.mp hd, hzero.mp h0, fun r hr ↦ by simpa only [hpt] using hint r hr⟩,
    fun ⟨hd, h0, hint⟩ ↦
      ⟨hdiff.mpr hd, hzero.mpr h0, fun r hr ↦ by simpa only [hpt] using hint r hr⟩⟩

private lemma diffContOnCl_comp_mul {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (Metric.ball 0 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    DiffContOnCl ℂ (fun z ↦ q ((r : ℂ) * z)) (Metric.ball 0 1) :=
  DifferentiableOn.diffContOnCl (by
    rw [closure_ball 0 one_ne_zero]
    exact hq.comp ((differentiableOn_const _).mul differentiableOn_id) fun z hz ↦ by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0]
      nlinarith [mem_closedBall_zero_iff.mp hz, norm_nonneg z])

private lemma continuous_re_comp_mul_exp {q : ℂ → ℂ}
    (hq : DifferentiableOn ℂ q (Metric.ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (fun θ : ℝ ↦ (q ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re) :=
  continuous_re.comp (hq.continuousOn.comp_continuous (by fun_prop) fun θ ↦ by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0,
      norm_exp_ofReal_mul_I, mul_one]; exact hr1)

private lemma integral_re_comp_mul_exp_eq_two_pi {q : ℂ → ℂ}
    (hq : DifferentiableOn ℂ q (Metric.ball 0 1)) (hq0 : q 0 = 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), (q ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re) =
      2 * Real.pi := by
  have h := (diffContOnCl_comp_mul hq hr0 hr1).circleAverage_herglotzRieszKernel_smul_re_add
    (mem_ball_self one_pos)
  simp only [mul_zero, hq0, one_im, ofReal_zero, zero_mul, add_zero, Real.circleAverage_def] at h
  have hker : ∀ θ : ℝ,
      herglotzRieszKernel 0 0 (circleMap 0 1 θ) • ((q ((r : ℂ) * circleMap 0 1 θ)).re : ℂ) =
        ((q ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re : ℂ) := fun θ ↦ by
    rw [herglotzRieszKernel_def]; simp [circleMap, Complex.exp_ne_zero]
  simp only [hker, real_smul, intervalIntegral.integral_ofReal, ← ofReal_mul] at h
  have hre := congrArg re h; simp only [ofReal_re, one_re] at hre
  simpa using (inv_mul_eq_iff_eq_mul₀ Real.two_pi_pos.ne').mp hre

/-- Every function in `IsPinchukPadmanabhan k ρ` (`ρ < 1`) forces `2 ≤ k`. -/
theorem IsPinchukPadmanabhan.two_le {k ρ : ℝ} (hρ : ρ < 1) {p : ℂ → ℂ}
    (hp : IsPinchukPadmanabhan k ρ p) : 2 ≤ k := by
  obtain ⟨hd, h0, hint⟩ := (isPinchukPadmanabhan_iff_zero hρ).mp hp
  have hbound := hint (1 / 2) (by constructor <;> norm_num); simp only [sub_zero, div_one] at hbound
  have hcont := continuous_re_comp_mul_exp hd (r := 1 / 2) (by norm_num) (by norm_num)
  have hle := intervalIntegral.integral_mono_on Real.two_pi_pos.le
    (hcont.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    (hcont.abs.intervalIntegrable (μ := volume) 0 (2 * Real.pi)) fun _ _ ↦ le_abs_self _
  have heq := integral_re_comp_mul_exp_eq_two_pi hd h0 (r := 1 / 2) (by norm_num) (by norm_num)
  exact le_of_mul_le_mul_right (heq.symm.trans_le (hle.trans hbound)) Real.pi_pos

private noncomputable def signedCircleDensity (u : ℂ → ℝ) (s c : ℝ) (ζ : ℂ) : ℝ :=
  (|u ζ| + s * u ζ) / 2 + c

private lemma herglotz_circleDensity_pair {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (Metric.ball 0 1))
    (hq0 : q 0 = 1) {k r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hint : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      |(q ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re|) ≤ k * Real.pi) :
    ∃ μ₁ μ₂ : Measure Circle, IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧
      μ₁.real Set.univ = k / 4 + 1 / 2 ∧ μ₂.real Set.univ = k / 4 - 1 / 2 ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1,
        q ((r : ℂ) * w) = μ₁.herglotzTransform w - μ₂.herglotzTransform w := by
  let u : ℂ → ℝ := fun ζ ↦ (q ((r : ℂ) * ζ)).re
  have hu_cont : ContinuousOn u (sphere 0 1) := continuous_re.comp_continuousOn
    (hq.continuousOn.comp ((continuous_const.mul continuous_id).continuousOn) fun z hz ↦ by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0.le,
        mem_sphere_zero_iff_norm.mp hz, mul_one]; exact hr1)
  have hu_θ : Continuous (fun θ : ℝ ↦ u (circleMap 0 1 θ)) := by
    simpa only [u, circleMap, zero_add, ofReal_one, one_mul] using
      continuous_re_comp_mul_exp hq hr0.le hr1
  have hu_int : (∫ θ in (0 : ℝ)..(2 * Real.pi), u (circleMap 0 1 θ)) = 2 * Real.pi := by
    simpa only [u, circleMap, zero_add, ofReal_one, one_mul] using
      integral_re_comp_mul_exp_eq_two_pi hq hq0 hr0.le hr1
  let c : ℝ := k / 4 - ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), |u (circleMap 0 1 θ)|) / 2
  have hc_nonneg : 0 ≤ c := by
    have hint' : (∫ θ in (0 : ℝ)..(2 * Real.pi), |u (circleMap 0 1 θ)|) ≤ k * Real.pi := by
      simpa only [u, circleMap, zero_add, ofReal_one, one_mul] using hint
    have hIr : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), |u (circleMap 0 1 θ)| ≤ k / 2 := by
      rw [inv_mul_le_iff₀ Real.two_pi_pos]; linarith
    dsimp only [c]; linarith
  have hpart : ∀ s : ℝ, s = 1 ∨ s = -1 →
      ContinuousOn (signedCircleDensity u s c) (sphere 0 1) ∧
      IsFiniteMeasure (TauCeti.circleDensityMeasure (signedCircleDensity u s c)) ∧
      (TauCeti.circleDensityMeasure (signedCircleDensity u s c)).real Set.univ = k / 4 + s / 2 ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1,
        (TauCeti.circleDensityMeasure (signedCircleDensity u s c)).herglotzTransform w =
          Real.circleAverage
            (fun ζ ↦ signedCircleDensity u s c ζ • ((ζ + w) / (ζ - w))) 0 1 := fun s hs ↦ by
    have hφ_cont : ContinuousOn (signedCircleDensity u s c) (sphere 0 1) :=
      (((continuous_abs.comp_continuousOn hu_cont).add
        (continuousOn_const.mul hu_cont)).div_const 2).add continuousOn_const
    have hφ_nn : ∀ z ∈ sphere (0 : ℂ) 1, 0 ≤ signedCircleDensity u s c z := fun z _ ↦ by
      dsimp only [signedCircleDensity]
      rcases hs with rfl | rfl <;> linarith [neg_abs_le (u z), le_abs_self (u z), hc_nonneg]
    have hci := hφ_cont.circleIntegrable zero_le_one
    refine ⟨hφ_cont, TauCeti.isFiniteMeasure_circleDensityMeasure hci, ?_, fun w _ ↦ by
      rw [Measure.herglotzTransform_def, TauCeti.integral_circleDensityMeasure
        hci.1.aestronglyMeasurable hφ_nn (fun ζ ↦ (ζ + w) / (ζ - w))]⟩
    have h0 := TauCeti.integral_circleDensityMeasure (E := ℝ) hci.1.aestronglyMeasurable
      hφ_nn (fun _ ↦ (1 : ℝ))
    simp only [integral_const, smul_eq_mul, mul_one, Real.circleAverage_def,
      signedCircleDensity] at h0
    have hi_abs := hu_θ.abs.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    have hi_su := (hu_θ.const_mul s).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    rw [h0, intervalIntegral.integral_add ((hi_abs.add hi_su).div_const 2)
        (continuous_const.intervalIntegrable (μ := volume) 0 (2 * Real.pi)),
      intervalIntegral.integral_div, intervalIntegral.integral_add hi_abs hi_su,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, hu_int]; dsimp only [c]
    have h2pi_ne : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'; field_simp [h2pi_ne]; ring
  obtain ⟨hφ₁_cont, hfin₁, hmass₁, hh₁⟩ := hpart 1 (Or.inl rfl)
  obtain ⟨hφ₂_cont, hfin₂, hmass₂, hh₂⟩ := hpart (-1) (Or.inr rfl)
  refine ⟨_, _, hfin₁, hfin₂, hmass₁, by simpa only [sub_eq_add_neg, neg_div] using hmass₂,
    fun w hw ↦ ?_⟩
  have h := (diffContOnCl_comp_mul hq hr0.le hr1).circleAverage_herglotzRieszKernel_smul_re_add hw
  simp only [mul_zero, hq0, one_im, ofReal_zero, zero_mul, add_zero] at h
  have hker_cont : ContinuousOn (fun ζ : ℂ ↦ (ζ + w) / (ζ - w)) (sphere 0 1) :=
    (Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
      fun ζ hζ ↦ sub_ne_zero.mpr fun hzw ↦ lt_irrefl (1 : ℝ) (by
        rw [← hzw, mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hζ] at hw; exact hw)
  have hci₁ : CircleIntegrable (fun ζ ↦ signedCircleDensity u 1 c ζ • ((ζ + w) / (ζ - w))) 0 1 :=
    (hφ₁_cont.smul hker_cont).circleIntegrable zero_le_one
  have hci₂ : CircleIntegrable (fun ζ ↦ signedCircleDensity u (-1) c ζ • ((ζ + w) / (ζ - w))) 0 1 :=
    (hφ₂_cont.smul hker_cont).circleIntegrable zero_le_one
  rw [← h, hh₁ w hw, hh₂ w hw, ← Real.circleAverage_sub hci₁ hci₂]
  refine Real.circleAverage_congr_sphere fun ζ _ ↦ ?_
  simp only [Pi.sub_apply, herglotzRieszKernel_def, sub_zero, real_smul, smul_eq_mul,
    signedCircleDensity]
  rw [← sub_mul, ← ofReal_sub,
    (by ring : ((|u ζ| + 1 * u ζ) / 2 + c) - ((|u ζ| + -1 * u ζ) / 2 + c) = u ζ)]
  dsimp only [u]; ring

private lemma subseq_herglotz_limit (μ : ℕ → Measure Circle) (hfin : ∀ n, IsFiniteMeasure (μ n))
    {c : ℝ} (hc : 0 ≤ c) (hmass : ∀ n, (μ n).real Set.univ = c) :
    ∃ (q : ℂ → ℂ) (φ : ℕ → ℕ), IsNormalizedCaratheodory q ∧ StrictMono φ ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1,
        Tendsto (fun m ↦ (μ (φ m)).herglotzTransform w) atTop (𝓝 ((c : ℂ) * q w)) := by
  let C : ℝ≥0 := ⟨c, hc⟩
  have hbound : ∀ n, μ n Set.univ ≤ (C : ℝ≥0∞) := fun n ↦ by
    rw [← ofReal_measureReal (measure_ne_top _ _), hmass n, ENNReal.ofReal_eq_coe_nnreal hc]
    exact le_rfl
  obtain ⟨ν, φ, hν_fin, hφ_mono, -, -, hlim⟩ :=
    TauCeti.exists_subseq_tendsto_integral_of_isTightMeasureSet μ (S := Set.range μ) C
      (by rintro _ ⟨n, rfl⟩; exact hbound n) IsTightMeasureSet.of_compactSpace
      (Filter.Frequently.of_forall Set.mem_range_self)
  let μf : ℕ → FiniteMeasure Circle := fun m ↦ ⟨μ (φ m), hfin (φ m)⟩
  let νf : FiniteMeasure Circle := ⟨ν, hν_fin⟩
  have hweak : Tendsto μf atTop (𝓝 νf) := FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 hlim
  have hherg : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      Tendsto (fun m ↦ (μ (φ m)).herglotzTransform w) atTop (𝓝 (ν.herglotzTransform w)) := by
    intro w hw
    have hcont : Continuous (fun z : Circle ↦ ((z : ℂ) + w) / ((z : ℂ) - w)) :=
      (by fun_prop : Continuous fun z : Circle ↦ (z : ℂ) + w).div (by fun_prop) fun z ↦
        sub_ne_zero.mpr fun hzw ↦ by
          have hz1 : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
          rw [← hzw, mem_ball_zero_iff, hz1] at hw; exact lt_irrefl 1 hw
    have hconv := (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 hweak
      (.mkOfCompact ⟨_, hcont⟩)
    simp only [Measure.herglotzTransform_def]; exact hconv
  have hν_mass : ν.real Set.univ = c := by
    have hc0 := hherg 0 (mem_ball_self one_pos)
    simp only [Measure.herglotzTransform_zero, hmass] at hc0
    exact ofReal_injective (tendsto_nhds_unique tendsto_const_nhds hc0).symm
  rcases hc.eq_or_lt with rfl | hc_pos
  · have hν0 : ν = 0 := by
      rw [← Measure.measure_univ_eq_zero, ← ofReal_measureReal (measure_ne_top _ _), hν_mass]; simp
    exact ⟨cayleyCaratheodoryKernel, φ, isNormalizedCaratheodory_cayleyCaratheodoryKernel,
      hφ_mono, fun w hw ↦ by simpa [hν0, Measure.herglotzTransform_def] using hherg w hw⟩
  · let π : Measure Circle := (ENNReal.ofReal c⁻¹) • ν
    have hπ_prob : IsProbabilityMeasure π := ⟨by
      rw [smul_apply, smul_eq_mul, ← ofReal_measureReal (measure_ne_top _ _), hν_mass,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le), inv_mul_cancel₀ hc_pos.ne',
        ENNReal.ofReal_one]⟩
    refine ⟨π.herglotzTransform, φ, isNormalizedCaratheodory_herglotzTransform π, hφ_mono,
      fun w hw ↦ ?_⟩
    have heq : ν.herglotzTransform w = (c : ℂ) * π.herglotzTransform w := by
      rw [Measure.herglotzTransform_def, Measure.herglotzTransform_def]; dsimp only [π]
      rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hc_pos.le), real_smul,
        ← mul_assoc, (by push_cast; exact mul_inv_cancel₀ (ofReal_ne_zero.mpr hc_pos.ne') :
          (c : ℂ) * ((c⁻¹ : ℝ) : ℂ) = 1), one_mul]
    simpa only [heq] using hherg w hw

private lemma isPinchukPadmanabhan_zero_iff_exists_isNormalizedCaratheodory {k : ℝ}
    (hk : 2 ≤ k) {q : ℂ → ℂ} :
    IsPinchukPadmanabhan k 0 q ↔
      ∃ q₁ q₂ : ℂ → ℂ, IsNormalizedCaratheodory q₁ ∧ IsNormalizedCaratheodory q₂ ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          q z = ((k / 4 + 1 / 2 : ℝ) : ℂ) * q₁ z - ((k / 4 - 1 / 2 : ℝ) : ℂ) * q₂ z := by
  have hc₁_nn : 0 ≤ k / 4 + 1 / 2 := by linarith
  have hc₂_nn : 0 ≤ k / 4 - 1 / 2 := by linarith
  refine ⟨fun ⟨hq_diff, hq0, hint⟩ ↦ ?_, fun ⟨q₁, q₂, hq₁, hq₂, hrep⟩ ↦ ?_⟩
  · let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    have hr_mem : ∀ n, r n ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦
      ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith [n.cast_nonneg (α := ℝ)])),
        sub_lt_self 1 (div_pos one_pos (by positivity))⟩
    have hr_lim : Tendsto r atTop (𝓝 1) := by
      have h' : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
          fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
      simpa only [r, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h'
    choose μ₁ μ₂ hfin₁ hfin₂ hmass₁ hmass₂ hrep_n using fun n ↦
      herglotz_circleDensity_pair hq_diff hq0 (hr_mem n).1 (hr_mem n).2
        (by simpa only [sub_zero, div_one] using hint (r n) (hr_mem n))
    obtain ⟨q₁, φ₁, hq₁, hφ₁, hlim₁⟩ := subseq_herglotz_limit μ₁ hfin₁ hc₁_nn hmass₁
    obtain ⟨q₂, φ₂, hq₂, hφ₂, hlim₂⟩ := subseq_herglotz_limit (fun m ↦ μ₂ (φ₁ m))
      (fun m ↦ hfin₂ (φ₁ m)) hc₂_nn (fun m ↦ hmass₂ (φ₁ m))
    refine ⟨q₁, q₂, hq₁, hq₂, fun w hw ↦ ?_⟩
    have h : Tendsto (fun m ↦ (r (φ₁ (φ₂ m)) : ℂ) * w) atTop (𝓝 w) := by
      simpa using ((continuous_ofReal.tendsto 1).comp
        (hr_lim.comp (hφ₁.comp hφ₂).tendsto_atTop)).mul_const w
    have hqlim := (hq_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hw)).tendsto.comp h
    exact tendsto_nhds_unique hqlim ((((hlim₁ w hw).comp hφ₂.tendsto_atTop).sub (hlim₂ w hw)).congr
      fun m ↦ (hrep_n (φ₁ (φ₂ m)) w hw).symm)
  · have hq₁' := isCaratheodoryOfOrder_zero_iff.mpr hq₁
    have hq₂' := isCaratheodoryOfOrder_zero_iff.mpr hq₂
    have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
      ((hq₁'.differentiableOn.const_mul _).sub (hq₂'.differentiableOn.const_mul _)).congr hrep
    refine ⟨hq_diff, by
        rw [hrep 0 (mem_ball_self one_pos), hq₁'.map_zero, hq₂'.map_zero]; push_cast; ring,
      fun r hr ↦ ?_⟩
    simp only [sub_zero, div_one]
    have hcont₁ := continuous_re_comp_mul_exp hq₁'.differentiableOn hr.1.le hr.2
    have hcont₂ := continuous_re_comp_mul_exp hq₂'.differentiableOn hr.1.le hr.2
    have hcont_q := continuous_re_comp_mul_exp hq_diff hr.1.le hr.2
    have hmono := intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (hcont_q.abs.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      (((hcont₁.const_mul _).add (hcont₂.const_mul _)).intervalIntegrable (μ := volume)
        0 (2 * Real.pi)) fun θ _ ↦ by
      have hz : (r : ℂ) * Complex.exp ((θ : ℂ) * I) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr.1.le,
          norm_exp_ofReal_mul_I, mul_one]; exact hr.2
      dsimp only [Pi.add_apply]; rw [hrep _ hz]
      simp only [sub_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg (mul_nonneg hc₁_nn (hq₁'.re_gt hz).le),
          abs_of_nonneg (mul_nonneg hc₂_nn (hq₂'.re_gt hz).le)])
    dsimp only [Pi.add_apply] at hmono
    rw [intervalIntegral.integral_add
        ((hcont₁.const_mul _).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
        ((hcont₂.const_mul _).intervalIntegrable (μ := volume) 0 (2 * Real.pi)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_re_comp_mul_exp_eq_two_pi hq₁'.differentiableOn hq₁'.map_zero hr.1.le hr.2,
      integral_re_comp_mul_exp_eq_two_pi hq₂'.differentiableOn hq₂'.map_zero hr.1.le hr.2] at hmono
    linarith

/-- **Pinchuk two-Carathéodory decomposition.** For `2 ≤ k` and `ρ < 1`, `p` belongs to
`IsPinchukPadmanabhan k ρ` if and only if on `Metric.ball (0 : ℂ) 1` it equals
`(k / 4 + 1 / 2) * p₁ - (k / 4 - 1 / 2) * p₂` for some `p₁, p₂` in `IsCaratheodoryOfOrder ρ`. -/
theorem isPinchukPadmanabhan_iff_exists_isCaratheodoryOfOrder {k ρ : ℝ}
    (hk : 2 ≤ k) (hρ : ρ < 1) {p : ℂ → ℂ} :
    IsPinchukPadmanabhan k ρ p ↔
      ∃ p₁ p₂ : ℂ → ℂ, IsCaratheodoryOfOrder ρ p₁ ∧ IsCaratheodoryOfOrder ρ p₂ ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          p z = ((k / 4 + 1 / 2 : ℝ) : ℂ) * p₁ z - ((k / 4 - 1 / 2 : ℝ) : ℂ) * p₂ z := by
  have hne : ((1 - ρ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sub_pos.mpr hρ).ne'
  have haff : ∀ {q}, IsNormalizedCaratheodory q →
      IsCaratheodoryOfOrder ρ (fun z ↦ (ρ : ℂ) + ((1 - ρ : ℝ) : ℂ) * q z) := fun hq ↦
    (isCaratheodoryOfOrder_iff_isNormalizedCaratheodory hρ).mpr (isCaratheodoryOfOrder_zero_iff.mp
      ((isCaratheodoryOfOrder_zero_iff.mpr hq).congr fun z _ ↦ by field_simp [hne]; ring))
  rw [isPinchukPadmanabhan_iff_zero hρ,
    isPinchukPadmanabhan_zero_iff_exists_isNormalizedCaratheodory hk]
  refine ⟨fun ⟨q₁, q₂, hq₁, hq₂, hrep⟩ ↦ ⟨_, _, haff hq₁, haff hq₂, fun z hz ↦ ?_⟩,
    fun ⟨p₁, p₂, hp₁, hp₂, hrep⟩ ↦ ⟨_, _,
      (isCaratheodoryOfOrder_iff_isNormalizedCaratheodory hρ).mp hp₁,
      (isCaratheodoryOfOrder_iff_isNormalizedCaratheodory hρ).mp hp₂,
      fun z hz ↦ by rw [hrep z hz]; field_simp [hne]; push_cast; ring⟩⟩
  have hz' := congrArg (fun w : ℂ ↦ (ρ : ℂ) + ((1 - ρ : ℝ) : ℂ) * w) (hrep z hz)
  rw [mul_div_cancel₀ _ hne, add_sub_cancel] at hz'
  linear_combination hz' + (by push_cast; ring :
    (ρ : ℂ) * (1 - (((k / 4 + 1 / 2 : ℝ) : ℂ) - ((k / 4 - 1 / 2 : ℝ) : ℂ))) = 0)

/-- Concentric-disc form of Pinchuk's two-Carathéodory decomposition (`2 ≤ k`, `ρ < 1`, `0 < R`). -/
theorem isPinchukPadmanabhanOnBall_iff_exists_isCaratheodoryOfOrderOnBall {k ρ R : ℝ}
    (hk : 2 ≤ k) (hρ : ρ < 1) (hR : 0 < R) {p : ℂ → ℂ} :
    IsPinchukPadmanabhanOnBall k ρ R p ↔
      ∃ p₁ p₂ : ℂ → ℂ, IsCaratheodoryOfOrderOnBall ρ R p₁ ∧
        IsCaratheodoryOfOrderOnBall ρ R p₂ ∧ ∀ z ∈ Metric.ball (0 : ℂ) R,
          p z = ((k / 4 + 1 / 2 : ℝ) : ℂ) * p₁ z - ((k / 4 - 1 / 2 : ℝ) : ℂ) * p₂ z := by
  have hR_ne : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
  obtain ⟨hmul, hinv⟩ := mapsTo_ball_mul hR
  rw [isPinchukPadmanabhanOnBall_iff_comp_mul hR,
    isPinchukPadmanabhan_iff_exists_isCaratheodoryOfOrder hk hρ]
  refine ⟨fun ⟨q₁, q₂, hq₁, hq₂, hrep⟩ ↦ ⟨fun w ↦ q₁ ((R : ℂ)⁻¹ * w), fun w ↦ q₂ ((R : ℂ)⁻¹ * w),
    (isCaratheodoryOfOrderOnBall_iff_comp_mul hR).mpr
      (hq₁.congr fun z _ ↦ by rw [← mul_assoc, inv_mul_cancel₀ hR_ne, one_mul]),
    (isCaratheodoryOfOrderOnBall_iff_comp_mul hR).mpr
      (hq₂.congr fun z _ ↦ by rw [← mul_assoc, inv_mul_cancel₀ hR_ne, one_mul]),
    fun w hw ↦ by
      simpa only [← mul_assoc, mul_inv_cancel₀ hR_ne, one_mul] using
        hrep ((R : ℂ)⁻¹ * w) (hinv hw)⟩,
    fun ⟨p₁, p₂, hp₁, hp₂, hrep⟩ ↦ ⟨fun z ↦ p₁ ((R : ℂ) * z), fun z ↦ p₂ ((R : ℂ) * z),
      (isCaratheodoryOfOrderOnBall_iff_comp_mul hR).mp hp₁,
      (isCaratheodoryOfOrderOnBall_iff_comp_mul hR).mp hp₂, fun z hz ↦ hrep _ (hmul hz)⟩⟩

/-- At `k = 2` and `ρ < 1`, `IsPinchukPadmanabhan 2 ρ` coincides with `IsCaratheodoryOfOrder ρ`. -/
theorem isPinchukPadmanabhan_two_iff {ρ : ℝ} (hρ : ρ < 1) {p : ℂ → ℂ} :
    IsPinchukPadmanabhan 2 ρ p ↔ IsCaratheodoryOfOrder ρ p := by
  rw [isPinchukPadmanabhan_iff_exists_isCaratheodoryOfOrder (le_refl 2) hρ]
  exact ⟨fun ⟨p₁, _, hp₁, _, hrep⟩ ↦ hp₁.congr fun z hz ↦ by rw [hrep z hz]; norm_num,
    fun hp ↦ ⟨p, p, hp, hp, fun _ _ ↦ by norm_num⟩⟩

/-- At `k = 2` and `ρ = 0`, `IsPinchukPadmanabhan 2 0` coincides with `IsNormalizedCaratheodory`. -/
theorem isPinchukPadmanabhan_two_zero_iff {p : ℂ → ℂ} :
    IsPinchukPadmanabhan 2 0 p ↔ IsNormalizedCaratheodory p :=
  (isPinchukPadmanabhan_two_iff zero_lt_one).trans isCaratheodoryOfOrder_zero_iff

/-- Joint parameter monotonicity for `IsPinchukPadmanabhan`: increasing `k ≥ 2` and decreasing
`ρ < 1` enlarges $\mathcal{P}_k(\rho)$. -/
theorem IsPinchukPadmanabhan.mono {k₁ k₂ ρ₁ ρ₂ : ℝ} {p : ℂ → ℂ}
    (hk₁ : 2 ≤ k₁) (hk : k₁ ≤ k₂) (hρ : ρ₁ ≤ ρ₂) (hρ₂ : ρ₂ < 1)
    (hp : IsPinchukPadmanabhan k₁ ρ₂ p) : IsPinchukPadmanabhan k₂ ρ₁ p := by
  obtain ⟨p₁, p₂, hp₁, hp₂, hrep⟩ :=
    (isPinchukPadmanabhan_iff_exists_isCaratheodoryOfOrder hk₁ hρ₂).mp hp
  have hp' : IsPinchukPadmanabhan k₁ ρ₁ p :=
    (isPinchukPadmanabhan_iff_exists_isCaratheodoryOfOrder hk₁ (hρ.trans_lt hρ₂)).mpr
      ⟨p₁, p₂, hp₁.mono hρ, hp₂.mono hρ, hrep⟩
  exact ⟨hp'.1, hp'.2.1, fun r hr ↦
    (hp'.2.2 r hr).trans (mul_le_mul_of_nonneg_right hk Real.pi_pos.le)⟩

/-- For `ρ < 1`, `IsPinchukPadmanabhan k ρ` is convex over `ℝ`. -/
theorem convex_setOf_isPinchukPadmanabhan {k ρ : ℝ} (hρ : ρ < 1) :
    Convex ℝ {p : ℂ → ℂ | IsPinchukPadmanabhan k ρ p} := by
  intro f hf g hg a b ha hb hab
  have hk : 2 ≤ k := hf.two_le hρ
  rw [Set.mem_ofPred_eq, isPinchukPadmanabhan_iff_exists_isCaratheodoryOfOrder hk hρ] at hf hg ⊢
  obtain ⟨f₁, f₂, hf₁, hf₂, hf_rep⟩ := hf; obtain ⟨g₁, g₂, hg₁, hg₂, hg_rep⟩ := hg
  refine ⟨a • f₁ + b • g₁, a • f₂ + b • g₂,
    convex_setOf_isCaratheodoryOfOrder ρ hf₁ hg₁ ha hb hab,
    convex_setOf_isCaratheodoryOfOrder ρ hf₂ hg₂ ha hb hab, fun z hz ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, real_smul, hf_rep z hz, hg_rep z hz]; ring

/-- For `ρ < 1`, `IsPinchukPadmanabhanOnBall k ρ R` is convex over `ℝ`. -/
theorem convex_setOf_isPinchukPadmanabhanOnBall {k ρ R : ℝ} (hρ : ρ < 1) :
    Convex ℝ {p : ℂ → ℂ | IsPinchukPadmanabhanOnBall k ρ R p} := by
  rcases le_or_gt R 0 with hR | hR
  · intro f hf g hg a b _ _ hab
    refine ⟨(hf.1.const_smul a).add (hg.1.const_smul b), ?_,
      fun r hr ↦ False.elim (not_lt.mpr (hR.trans hr.1.le) hr.2)⟩
    simp only [Pi.add_apply, Pi.smul_apply, hf.2.1, hg.2.1, real_smul, mul_one]; exact_mod_cast hab
  · intro f hf g hg a b ha hb hab
    rw [Set.mem_ofPred_eq, isPinchukPadmanabhanOnBall_iff_comp_mul hR] at hf hg ⊢
    exact convex_setOf_isPinchukPadmanabhan hρ hf hg ha hb hab

/-- Pinchuk's extremal function separating $\mathcal{P}_4(0)$ from $\mathcal{P}_2(0)$:
`pinchukExtremalFour z = (3 / 2) * ((1 + z) / (1 - z)) - (1 / 2) * ((1 - z) / (1 + z))`. -/
noncomputable def pinchukExtremalFour (z : ℂ) : ℂ :=
  (3 / 2 : ℂ) * ((1 + z) / (1 - z)) - (1 / 2 : ℂ) * ((1 - z) / (1 + z))

/-- Function-level unfolding of `pinchukExtremalFour`. -/
theorem pinchukExtremalFour_def : pinchukExtremalFour =
    fun z ↦ (3 / 2 : ℂ) * ((1 + z) / (1 - z)) - (1 / 2 : ℂ) * ((1 - z) / (1 + z)) := by rfl

/-- Pointwise evaluation of `pinchukExtremalFour`. -/
@[simp, grind =] theorem pinchukExtremalFour_apply (z : ℂ) : pinchukExtremalFour z =
    (3 / 2 : ℂ) * ((1 + z) / (1 - z)) - (1 / 2 : ℂ) * ((1 - z) / (1 + z)) := by rfl

/-- Normalization `pinchukExtremalFour 0 = 1`. -/
theorem pinchukExtremalFour_zero : pinchukExtremalFour 0 = 1 := by
  norm_num [pinchukExtremalFour_apply]

/-- At `z = -1/2`, `pinchukExtremalFour` takes the negative real value `-1`. -/
theorem pinchukExtremalFour_neg_half : pinchukExtremalFour (-(1 / 2 : ℂ)) = -1 := by
  norm_num [pinchukExtremalFour_apply]

/-- `pinchukExtremalFour` belongs to `IsPinchukPadmanabhan 4 0`. -/
theorem isPinchukPadmanabhan_four_zero_pinchukExtremalFour :
    IsPinchukPadmanabhan 4 0 pinchukExtremalFour := by
  rw [isPinchukPadmanabhan_iff_exists_isCaratheodoryOfOrder (by norm_num) zero_lt_one]
  have h₁ : IsCaratheodoryOfOrder 0 cayleyCaratheodoryKernel :=
    isCaratheodoryOfOrder_zero_iff.mpr isNormalizedCaratheodory_cayleyCaratheodoryKernel
  refine ⟨cayleyCaratheodoryKernel, fun z ↦ cayleyCaratheodoryKernel (-z), h₁,
    isCaratheodoryOfOrder_iff.mpr
      ⟨h₁.differentiableOn.comp differentiableOn_id.neg fun _ hz ↦ by simpa using hz,
        by simp, fun z hz ↦ h₁.re_gt (by simpa using hz)⟩, fun z _ ↦ ?_⟩
  dsimp only
  rw [pinchukExtremalFour_apply, cayleyCaratheodoryKernel_apply, cayleyCaratheodoryKernel_apply,
    sub_neg_eq_add, ← sub_eq_add_neg]; norm_num

/-- `pinchukExtremalFour` does not belong to `IsPinchukPadmanabhan 2 0`. -/
theorem not_isPinchukPadmanabhan_two_zero_pinchukExtremalFour :
    ¬ IsPinchukPadmanabhan 2 0 pinchukExtremalFour := by
  intro hp
  have hpos := (isPinchukPadmanabhan_two_zero_iff.mp hp).re_pos
    (by rw [mem_ball_zero_iff, norm_neg]; norm_num : -(1 / 2 : ℂ) ∈ Metric.ball 0 1)
  rw [pinchukExtremalFour_neg_half] at hpos; norm_num at hpos

private lemma exists_stieltjes_of_isCaratheodoryOfOrder {ρ : ℝ} (hρ : ρ < 1) {p : ℂ → ℂ}
    (hp : IsCaratheodoryOfOrder ρ p) :
    ∃ F : StieltjesFunction ℝ, F 0 = 0 ∧ F (2 * Real.pi) = 1 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, p z = ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        (1 + ((1 - 2 * ρ : ℝ) : ℂ) * z * Complex.exp (-((θ : ℂ) * I))) /
          (1 - z * Complex.exp (-((θ : ℂ) * I))) ∂F.measure := by
  obtain ⟨ν, hν_prob, hν_rep⟩ := exists_isProbabilityMeasure_herglotzTransform_eq
    ((isCaratheodoryOfOrder_iff_isNormalizedCaratheodory hρ).mp hp)
  have hfact : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let mIoc := AddCircle.measurableEquivIoc (2 * Real.pi) 0
  let e : Circle ≃ᵐ Set.Ioc (0 : ℝ) (0 + 2 * Real.pi) :=
    AddCircle.homeomorphCircle'.symm.toMeasurableEquiv.trans mIoc
  let φ : Circle → ℝ := Subtype.val ∘ e
  have hφ_meas : Measurable φ := measurable_subtypeVal.comp e.measurable
  let lam : Measure ℝ := ν.map φ
  have hlam_prob : IsProbabilityMeasure lam :=
    ⟨by rw [Measure.map_apply hφ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hφ_mem : ∀ ζ : Circle, φ ζ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) := fun ζ ↦ by
    dsimp only [φ, Function.comp_apply]; simpa only [zero_add] using (e ζ).property
  have hlam_Iic_zero : lam (Set.Iic 0) = 0 := by
    rw [Measure.map_apply hφ_meas measurableSet_Iic, show φ ⁻¹' Set.Iic 0 = ∅ from
      Set.eq_empty_of_forall_notMem fun ζ hζ ↦ not_le.mpr (hφ_mem ζ).1 hζ, measure_empty]
  have hlam_Iic_two_pi : lam (Set.Iic (2 * Real.pi)) = 1 := by
    rw [Measure.map_apply hφ_meas measurableSet_Iic, show φ ⁻¹' Set.Iic (2 * Real.pi) = Set.univ
      from Set.eq_univ_of_forall fun ζ ↦ (hφ_mem ζ).2, measure_univ]
  have hlam_restrict : lam.restrict (Set.Ioc 0 (2 * Real.pi)) = lam :=
    Measure.restrict_eq_self_of_ae_mem
      ((ae_map_iff hφ_meas.aemeasurable measurableSet_Ioc).mpr (Filter.Eventually.of_forall hφ_mem))
  have hlam_map_exp : lam.map Circle.exp = ν := by
    rw [Measure.map_map Circle.exp.continuous.measurable hφ_meas]
    have hexp_φ : Circle.exp ∘ φ = id := funext fun ζ ↦ by
      change Circle.exp (e ζ : ℝ) = ζ
      rw [← AddCircle.homeomorphCircle'_apply_mk (e ζ : ℝ),
        ← (MeasurableEquiv.symm_apply_eq mIoc).2 (AddCircle.equivIoc_coe_eq (e ζ).property).symm]
      change AddCircle.homeomorphCircle' (mIoc.symm (mIoc (AddCircle.homeomorphCircle'.symm ζ))) = ζ
      rw [MeasurableEquiv.symm_apply_apply, Homeomorph.apply_symm_apply]
    rw [hexp_φ, Measure.map_id]
  refine ⟨ProbabilityTheory.cdf lam,
    by rw [ProbabilityTheory.cdf_eq_real, Measure.real, hlam_Iic_zero, ENNReal.toReal_zero],
    by rw [ProbabilityTheory.cdf_eq_real, Measure.real, hlam_Iic_two_pi, ENNReal.toReal_one],
    fun z hz ↦ ?_⟩
  have hne : ((1 - ρ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sub_pos.mpr hρ).ne'
  have hpz : p z = (ρ : ℂ) + ((1 - ρ : ℝ) : ℂ) * ν.herglotzTransform z := by
    have h := congrArg (fun w : ℂ ↦ (ρ : ℂ) + ((1 - ρ : ℝ) : ℂ) * w) (hν_rep z hz)
    rwa [mul_div_cancel₀ _ hne, add_sub_cancel] at h
  have hlam_restrict0 : lam.restrict (Set.Ioc 0 (0 + 2 * Real.pi)) = lam := by
    simpa only [zero_add] using hlam_restrict
  rw [ProbabilityTheory.measure_cdf lam, hlam_restrict]
  let K : Circle → ℂ := fun ζ ↦ caratheodoryKernelOfOrder ρ (z * starRingEnd ℂ (ζ : ℂ))
  have hK_exp : ∀ θ : ℝ, K (Circle.exp θ) =
      (1 + ((1 - 2 * ρ : ℝ) : ℂ) * z * Complex.exp (-((θ : ℂ) * I))) /
        (1 - z * Complex.exp (-((θ : ℂ) * I))) := fun θ ↦ by
    have hconj : starRingEnd ℂ (Circle.exp θ : ℂ) = Complex.exp (-((θ : ℂ) * I)) := by
      rw [Circle.coe_exp, ← exp_conj]; congr 1; simp [conj_ofReal]
    simp only [K, caratheodoryKernelOfOrder_apply, hconj, mul_assoc]
  simp_rw [← hK_exp]
  rw [← TauCeti.integral_map_circleExp_of_restrict_Ioc hlam_restrict0 K, hlam_map_exp]
  have hw_ne : ∀ ζ : Circle, z * starRingEnd ℂ (ζ : ℂ) ≠ 1 := fun ζ h1 ↦ by
    have hn : ‖z * starRingEnd ℂ (ζ : ℂ)‖ = 1 := by rw [h1, norm_one]
    rw [norm_mul, RingHomIsometric.norm_map, Circle.norm_coe, mul_one] at hn
    exact lt_irrefl (1 : ℝ) (by rwa [mem_ball_zero_iff, hn] at hz)
  have hK_aff : ∀ ζ : Circle, K ζ = (ρ : ℂ) + ((1 - ρ : ℝ) : ℂ) *
      ((1 + z * starRingEnd ℂ (ζ : ℂ)) / (1 - z * starRingEnd ℂ (ζ : ℂ))) := fun ζ ↦ by
    simpa only [K, cayleyCaratheodoryKernel_apply] using
      caratheodoryKernelOfOrder_eq_affine ρ (hw_ne ζ)
  simp_rw [hK_aff]
  have hcont_ker : Continuous (fun ζ : Circle ↦
      (1 + z * starRingEnd ℂ (ζ : ℂ)) / (1 - z * starRingEnd ℂ (ζ : ℂ))) :=
    (by fun_prop : Continuous fun ζ : Circle ↦ 1 + z * starRingEnd ℂ (ζ : ℂ)).div (by fun_prop)
      fun ζ ↦ sub_ne_zero.mpr (hw_ne ζ).symm
  have hint_ker : Integrable _ ν :=
    hcont_ker.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add (integrable_const _) (hint_ker.const_mul _), integral_const,
    probReal_univ, one_smul, integral_const_mul, ← herglotzTransform_eq_integral_conj, hpz]

/-- **Padmanabhan–Parvatham Lebesgue–Stieltjes representation.** Every `p` in
`IsPinchukPadmanabhan k ρ` (`2 ≤ k`, `ρ < 1`) admits a representation on `Metric.ball (0 : ℂ) 1`
against the Stieltjes measures of two monotone right-continuous functions
`μ₁, μ₂ : StieltjesFunction ℝ` whose difference has total variation at most `k * π` on
`[0, 2 * π]` and net increment `2 * π`. -/
theorem exists_stieltjes_rep_of_isPinchukPadmanabhan {k ρ : ℝ} (hk : 2 ≤ k) (hρ : ρ < 1)
    {p : ℂ → ℂ} (hp : IsPinchukPadmanabhan k ρ p) :
    ∃ μ₁ μ₂ : StieltjesFunction ℝ,
      BoundedVariationOn (fun θ ↦ μ₁ θ - μ₂ θ) (Set.Icc 0 (2 * Real.pi)) ∧
      (μ₁ (2 * Real.pi) - μ₁ 0) - (μ₂ (2 * Real.pi) - μ₂ 0) = 2 * Real.pi ∧
      (μ₁ (2 * Real.pi) - μ₁ 0) + (μ₂ (2 * Real.pi) - μ₂ 0) ≤ k * Real.pi ∧
      eVariationOn (fun θ ↦ μ₁ θ - μ₂ θ) (Set.Icc 0 (2 * Real.pi)) ≤
        ENNReal.ofReal (k * Real.pi) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, p z = ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ((∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            (1 + ((1 - 2 * ρ : ℝ) : ℂ) * z * Complex.exp (-((θ : ℂ) * I))) /
              (1 - z * Complex.exp (-((θ : ℂ) * I))) ∂μ₁.measure) -
          (∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            (1 + ((1 - 2 * ρ : ℝ) : ℂ) * z * Complex.exp (-((θ : ℂ) * I))) /
              (1 - z * Complex.exp (-((θ : ℂ) * I))) ∂μ₂.measure)) := by
  obtain ⟨p₁, p₂, hp₁, hp₂, hrep⟩ :=
    (isPinchukPadmanabhan_iff_exists_isCaratheodoryOfOrder hk hρ).mp hp
  obtain ⟨F₁, hF₁0, hF₁2pi, hF₁_rep⟩ := exists_stieltjes_of_isCaratheodoryOfOrder hρ hp₁
  obtain ⟨F₂, hF₂0, hF₂2pi, hF₂_rep⟩ := exists_stieltjes_of_isCaratheodoryOfOrder hρ hp₂
  let c₁ : ℝ≥0 := ⟨2 * Real.pi * (k / 4 + 1 / 2), mul_nonneg Real.two_pi_pos.le (by linarith)⟩
  let c₂ : ℝ≥0 := ⟨2 * Real.pi * (k / 4 - 1 / 2), mul_nonneg Real.two_pi_pos.le (by linarith)⟩
  let μ₁ : StieltjesFunction ℝ := c₁ • F₁; let μ₂ : StieltjesFunction ℝ := c₂ • F₂
  have hinc : ∀ (c : ℝ≥0) (F : StieltjesFunction ℝ), F 0 = 0 → F (2 * Real.pi) = 1 →
      (c • F) (2 * Real.pi) - (c • F) 0 = (c : ℝ) := fun c F h0 h1 ↦ by
    change (c : ℝ) * F (2 * Real.pi) - (c : ℝ) * F 0 = (c : ℝ); rw [h0, h1]; ring
  have hdiff_inc : (μ₁ (2 * Real.pi) - μ₁ 0) - (μ₂ (2 * Real.pi) - μ₂ 0) = 2 * Real.pi := by
    rw [hinc c₁ F₁ hF₁0 hF₁2pi, hinc c₂ F₂ hF₂0 hF₂2pi]
    change 2 * Real.pi * (k / 4 + 1 / 2) - 2 * Real.pi * (k / 4 - 1 / 2) = _; ring
  have hsum_inc : (μ₁ (2 * Real.pi) - μ₁ 0) + (μ₂ (2 * Real.pi) - μ₂ 0) = k * Real.pi := by
    rw [hinc c₁ F₁ hF₁0 hF₁2pi, hinc c₂ F₂ hF₂0 hF₂2pi]
    change 2 * Real.pi * (k / 4 + 1 / 2) + 2 * Real.pi * (k / 4 - 1 / 2) = _; ring
  have hev : ∀ μ : StieltjesFunction ℝ, eVariationOn μ (Set.Icc 0 (2 * Real.pi)) =
      ENNReal.ofReal (μ (2 * Real.pi) - μ 0) := fun μ ↦ by
    simpa only [Set.inter_self] using (μ.mono.monotoneOn (Set.Icc 0 (2 * Real.pi))).eVariationOn_eq
      ⟨le_rfl, Real.two_pi_pos.le⟩ ⟨Real.two_pi_pos.le, le_rfl⟩
  have hevar : eVariationOn (fun θ ↦ μ₁ θ - μ₂ θ) (Set.Icc 0 (2 * Real.pi)) ≤
      ENNReal.ofReal (k * Real.pi) :=
    eVariationOn.sub_le.trans_eq (by
      rw [hev μ₁, hev μ₂, ← ENNReal.ofReal_add (sub_nonneg.mpr (μ₁.mono Real.two_pi_pos.le))
        (sub_nonneg.mpr (μ₂.mono Real.two_pi_pos.le)), hsum_inc])
  refine ⟨μ₁, μ₂, (hevar.trans_lt ENNReal.ofReal_lt_top).ne, hdiff_inc, hsum_inc.le, hevar,
    fun z hz ↦ ?_⟩
  have hm : ∀ (c : ℝ≥0) (F : StieltjesFunction ℝ), (c • F).measure.restrict
      (Set.Ioc 0 (2 * Real.pi)) = c • F.measure.restrict (Set.Ioc 0 (2 * Real.pi)) := fun c F ↦ by
    rw [StieltjesFunction.measure_smul, Measure.restrict_smul]
  rw [hm c₁ F₁, hm c₂ F₂, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    ← hF₁_rep z hz, ← hF₂_rep z hz, hrep z hz, NNReal.smul_def c₁ (p₁ z), NNReal.smul_def c₂ (p₂ z),
    real_smul, real_smul, show ((c₁ : ℝ) : ℂ) = ((2 * Real.pi * (k / 4 + 1 / 2) : ℝ) : ℂ) from rfl,
    show ((c₂ : ℝ) : ℂ) = ((2 * Real.pi * (k / 4 - 1 / 2) : ℝ) : ℂ) from rfl]
  have h2pi_c : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.two_pi_pos.ne'
  push_cast at h2pi_c ⊢; field_simp [h2pi_c]
end Complex
