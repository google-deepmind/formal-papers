/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ModularSpace.Basic
public import PaperLib.Analysis.ModularSpace.Instances
public import Mathlib.Analysis.Convex.Uniform.Function
public import Mathlib.Analysis.Convex.Uniform.Space
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.LiminfLimsup

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Convex.Uniform.Rpow
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Uniform Convexity of Type `(UUC1)` and Dehaish–Kozlowski's Lemma

This module defines the Dehaish–Kozlowski / Khamsi–Kozlowski modular uniform convexity property
`(UUC1)` (`FunctionModular.IsUUC1`) and its strong scale-uniform variant
(`FunctionModular.IsUUC1Strong`), defines the canonical Lebesgue–Bochner `Lᵖ(μ)` modular
`FunctionModular.lpModular`, proves `(UUC1Strong)` for `powerNormModular` on uniformly convex
normed spaces, `normModular ℝ ℝ` on `(ℝ, |·|)`, and `lpModular` (`1 < p < ∞`), exhibits the
failure of `(UUC1)` on `L¹([0, 1])`, proves Dehaish–Kozlowski's convergence lemma
(`FunctionModular.IsUUC1.tendsto_sub_zero_of_limsup_le`) together with `EReal` and guarded real
`toReal` variants, and proves sharpness when the limit hypothesis is weakened to `limsup`.

## Main declarations

* `FunctionModular.IsUUC1`, `FunctionModular.IsUUC1Strong`,
  `FunctionModular.IsUUC1Strong.toIsUUC1`: uniform convexity properties `(UUC1)` and strong
  `(UUC1)` for function modulars.
* `FunctionModular.lpModular`, `FunctionModular.lpModular_def`, `FunctionModular.lpModular_apply`,
  `FunctionModular.lpModular_apply_eq_integral`, `FunctionModular.instIsConvexLpModular`: the
  convex `Lᵖ(μ)` modular `f ↦ ENNReal.ofReal (‖f‖ ^ p.toReal)` on `MeasureTheory.Lp E p μ`.
* `FunctionModular.isUUC1Strong_powerNormModular`, `FunctionModular.isUUC1_powerNormModular`:
  power modulars `x ↦ ‖x‖ ^ p` (`1 < p`) on uniformly convex real normed spaces satisfy
  `(UUC1Strong)` and `(UUC1)`.
* `FunctionModular.isUUC1Strong_normModular_real`, `FunctionModular.isUUC1_normModular_real`:
  `(ℝ, |·|)` satisfies `(UUC1Strong)` and `(UUC1)`.
* `FunctionModular.isUUC1Strong_lpModular`, `FunctionModular.isUUC1_lpModular`:
  `Lᵖ(μ)` modulars (`1 < p < ∞`) with values in a uniformly convex normed space satisfy
  `(UUC1Strong)` and `(UUC1)`.
* `FunctionModular.not_isUUC1_lpModular_one_Icc`: negative witness showing `L¹([0, 1])` fails
  `(UUC1)`.
* `FunctionModular.IsUUC1.tendsto_sub_zero_of_limsup_le`,
  `FunctionModular.IsUUC1.tendsto_sub_zero_of_limsup_ereal_le`,
  `FunctionModular.IsUUC1.tendsto_sub_zero_of_limsup_toReal_le`:
  Dehaish–Kozlowski's convergence lemma in `ℝ≥0∞`, `EReal`, and guarded finite `ℝ` forms.
* `FunctionModular.tendsto_lpModular_sub_zero_of_limsup_le`,
  `FunctionModular.not_tendsto_sub_zero_of_limsup_eq_lpModular_two_Icc`: `Lᵖ(μ)` specialization
  and sharpness counterexample on `L²([0, 1])`.

## References

* R. I. Bot, C. Zalinescu, *On a variant of Schu's lemma*, arXiv:2406.16378 (2024) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace FunctionModular

section Definitions

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- A modular `ρ : FunctionModular ℝ X` satisfies property `(UUC1)` (Dehaish–Kozlowski /
Khamsi–Kozlowski) if for every `s > 0` and `ε > 0`, there is `η ∈ (0, 1]` such that for all
`r > s` and `x, y ∈ X` with `ρ x ≤ r`, `ρ y ≤ r`, and `ρ (x - y) ≥ r * ε`, we have
`ρ ((2 : ℝ)⁻¹ • (x + y)) ≤ (1 - η) * r`. -/
def IsUUC1 (ρ : FunctionModular ℝ X) : Prop :=
  ∀ ⦃s : ℝ⦄, 0 < s → ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ η ∈ Set.Ioc (0 : ℝ) 1,
    ∀ ⦃r : ℝ⦄, s < r → ∀ ⦃x y : X⦄, ρ x ≤ ENNReal.ofReal r → ρ y ≤ ENNReal.ofReal r →
      ENNReal.ofReal (r * ε) ≤ ρ (x - y) →
      ρ ((2 : ℝ)⁻¹ • (x + y)) ≤ ENNReal.ofReal ((1 - η) * r)

/-- Definitional unfolding of `FunctionModular.IsUUC1`. -/
theorem isUUC1_def (ρ : FunctionModular ℝ X) :
    ρ.IsUUC1 =
      (∀ ⦃s : ℝ⦄, 0 < s → ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ η ∈ Set.Ioc (0 : ℝ) 1,
        ∀ ⦃r : ℝ⦄, s < r → ∀ ⦃x y : X⦄, ρ x ≤ ENNReal.ofReal r → ρ y ≤ ENNReal.ofReal r →
          ENNReal.ofReal (r * ε) ≤ ρ (x - y) →
          ρ ((2 : ℝ)⁻¹ • (x + y)) ≤ ENNReal.ofReal ((1 - η) * r)) := by
  rw [IsUUC1]

/-- Simp/grind characterization of `FunctionModular.IsUUC1`. -/
@[simp, grind =]
theorem isUUC1_iff (ρ : FunctionModular ℝ X) :
    ρ.IsUUC1 ↔
      ∀ ⦃s : ℝ⦄, 0 < s → ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ η ∈ Set.Ioc (0 : ℝ) 1,
        ∀ ⦃r : ℝ⦄, s < r → ∀ ⦃x y : X⦄, ρ x ≤ ENNReal.ofReal r → ρ y ≤ ENNReal.ofReal r →
          ENNReal.ofReal (r * ε) ≤ ρ (x - y) →
          ρ ((2 : ℝ)⁻¹ • (x + y)) ≤ ENNReal.ofReal ((1 - η) * r) := by
  rw [IsUUC1]

/-- A modular `ρ : FunctionModular ℝ X` satisfies strong `(UUC1)` if the `(UUC1)` condition
holds down to `s ≥ 0`, i.e. uniformly over all scales `r > 0`. -/
def IsUUC1Strong (ρ : FunctionModular ℝ X) : Prop :=
  ∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ η ∈ Set.Ioc (0 : ℝ) 1,
    ∀ ⦃r : ℝ⦄, s < r → ∀ ⦃x y : X⦄, ρ x ≤ ENNReal.ofReal r → ρ y ≤ ENNReal.ofReal r →
      ENNReal.ofReal (r * ε) ≤ ρ (x - y) →
      ρ ((2 : ℝ)⁻¹ • (x + y)) ≤ ENNReal.ofReal ((1 - η) * r)

/-- Definitional unfolding of `FunctionModular.IsUUC1Strong`. -/
theorem isUUC1Strong_def (ρ : FunctionModular ℝ X) :
    ρ.IsUUC1Strong =
      (∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ η ∈ Set.Ioc (0 : ℝ) 1,
        ∀ ⦃r : ℝ⦄, s < r → ∀ ⦃x y : X⦄, ρ x ≤ ENNReal.ofReal r → ρ y ≤ ENNReal.ofReal r →
          ENNReal.ofReal (r * ε) ≤ ρ (x - y) →
          ρ ((2 : ℝ)⁻¹ • (x + y)) ≤ ENNReal.ofReal ((1 - η) * r)) := by
  rw [IsUUC1Strong]

/-- Simp/grind characterization of `FunctionModular.IsUUC1Strong`. -/
@[simp, grind =]
theorem isUUC1Strong_iff (ρ : FunctionModular ℝ X) :
    ρ.IsUUC1Strong ↔
      ∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ η ∈ Set.Ioc (0 : ℝ) 1,
        ∀ ⦃r : ℝ⦄, s < r → ∀ ⦃x y : X⦄, ρ x ≤ ENNReal.ofReal r → ρ y ≤ ENNReal.ofReal r →
          ENNReal.ofReal (r * ε) ≤ ρ (x - y) →
          ρ ((2 : ℝ)⁻¹ • (x + y)) ≤ ENNReal.ofReal ((1 - η) * r) := by
  rw [IsUUC1Strong]

/-- Strong `(UUC1)` implies `(UUC1)`. -/
theorem IsUUC1Strong.toIsUUC1 {ρ : FunctionModular ℝ X} (hρ : ρ.IsUUC1Strong) : ρ.IsUUC1 :=
  fun _ hs ↦ hρ hs.le

end Definitions

/-! ### Canonical Lebesgue–Bochner `Lp` Modular -/

section LpModular

/-- The canonical convex `Lᵖ(μ)` modular `f ↦ ENNReal.ofReal (‖f‖ ^ p.toReal)` on
`MeasureTheory.Lp E p μ` for `1 ≤ p < ∞`. -/
def lpModular (α E : Type*) [MeasurableSpace α] (μ : Measure α)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    FunctionModular ℝ (MeasureTheory.Lp E p μ) :=
  powerNormModular p.toReal (by simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p))

/-- Definitional unfolding of `FunctionModular.lpModular`. -/
theorem lpModular_def (α E : Type*) [MeasurableSpace α] (μ : Measure α)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (f : MeasureTheory.Lp E p μ) :
    lpModular α E μ p hp_top f = ENNReal.ofReal (‖f‖ ^ p.toReal) := by
  rw [lpModular]
  exact powerNormModular_apply _ f

/-- Simp/grind evaluation of `FunctionModular.lpModular`. -/
@[simp, grind =]
theorem lpModular_apply (α E : Type*) [MeasurableSpace α] (μ : Measure α)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (f : MeasureTheory.Lp E p μ) :
    lpModular α E μ p hp_top f = ENNReal.ofReal (‖f‖ ^ p.toReal) :=
  lpModular_def α E μ p hp_top f

/-- Integral representation `∫ a, ‖f a‖ ^ p.toReal ∂μ` of `FunctionModular.lpModular`. -/
theorem lpModular_apply_eq_integral (α E : Type*) [MeasurableSpace α] (μ : Measure α)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (f : MeasureTheory.Lp E p μ) :
    lpModular α E μ p hp_top f = ENNReal.ofReal (∫ a, ‖f a‖ ^ p.toReal ∂μ) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rw [lpModular_apply, MeasureTheory.Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top f]

/-- `lpModular` is a convex function modular. -/
instance instIsConvexLpModular (α E : Type*) [MeasurableSpace α] (μ : Measure α)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    (lpModular α E μ p hp_top).IsConvex := by
  rw [lpModular]
  exact instIsConvexPowerNormModular _

end LpModular

/-! ### Canonical `(UUC1)` and `(UUC1Strong)` Models -/

section Models

/-- Power modulars `x ↦ ‖x‖ ^ p` (`1 < p`) on uniformly convex real normed spaces satisfy
strong `(UUC1)`. -/
theorem isUUC1Strong_powerNormModular (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [UniformConvexSpace E] {p : ℝ} (hp : 1 < p) :
    (powerNormModular (𝕜 := ℝ) (E := E) p hp.le).IsUUC1Strong := by
  rw [isUUC1Strong_iff]
  intro s hs ε hε
  obtain ⟨δ, hδ, hUC⟩ := TauCeti.exists_forall_norm_add_rpow_le (E := E) hp (half_pos hε)
  set η : ℝ := min δ 1
  have hη0 : 0 < η := lt_min hδ zero_lt_one
  have hη1 : η ≤ 1 := min_le_right δ 1
  refine ⟨η, ⟨hη0, hη1⟩, fun r hr x y hx hy hxy ↦ ?_⟩
  have hr0 : 0 < r := hs.trans_lt hr
  simp only [powerNormModular_apply] at hx hy hxy ⊢
  have hpx : ‖x‖ ^ p ≤ r := (ENNReal.ofReal_le_ofReal_iff hr0.le).1 hx
  have hpy : ‖y‖ ^ p ≤ r := (ENNReal.ofReal_le_ofReal_iff hr0.le).1 hy
  have hpxy : r * ε ≤ ‖x - y‖ ^ p :=
    (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (norm_nonneg _) _)).1 hxy
  have hsep : (ε / 2) * (‖x‖ ^ p + ‖y‖ ^ p) ≤ ‖x - y‖ ^ p := by nlinarith
  have hadd := hUC x y hsep
  have hsum_nonneg : 0 ≤ ‖x‖ ^ p + ‖y‖ ^ p := by positivity
  have h1η : 0 ≤ 1 - η := sub_nonneg.2 hη1
  have hp1 : 0 ≤ (2 : ℝ) ^ (p - 1) := by positivity
  have hstep : ‖x + y‖ ^ p ≤ (1 - η) * 2 ^ (p - 1) * (2 * r) := by
    calc ‖x + y‖ ^ p
        ≤ (1 - δ) * 2 ^ (p - 1) * (‖x‖ ^ p + ‖y‖ ^ p) := hadd
      _ ≤ (1 - η) * 2 ^ (p - 1) * (‖x‖ ^ p + ‖y‖ ^ p) := by
          have hδη : 1 - δ ≤ 1 - η := sub_le_sub_left (min_le_left δ 1) 1
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hδη hp1) hsum_nonneg
      _ ≤ (1 - η) * 2 ^ (p - 1) * (2 * r) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg h1η hp1)
  have hpow2 : (2 : ℝ) ^ (p - 1) * 2 = 2 ^ p := by
    rw [Real.rpow_sub_one two_ne_zero]
    ring
  have hnorm_half : ‖(2 : ℝ)⁻¹ • (x + y)‖ ^ p = (2 ^ p)⁻¹ * ‖x + y‖ ^ p := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      Real.mul_rpow (by positivity) (norm_nonneg _), Real.inv_rpow zero_le_two]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hnorm_half]
  calc (2 ^ p)⁻¹ * ‖x + y‖ ^ p
      ≤ (2 ^ p)⁻¹ * ((1 - η) * 2 ^ (p - 1) * (2 * r)) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = (1 - η) * r := by
        have h2p : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos two_pos p).ne'
        rw [show (1 - η) * 2 ^ (p - 1) * (2 * r) = 2 ^ p * ((1 - η) * r) by
          rw [← hpow2]; ring]
        rw [← mul_assoc, inv_mul_cancel₀ h2p, one_mul]

/-- Power modulars `x ↦ ‖x‖ ^ p` (`1 < p`) on uniformly convex real normed spaces satisfy
`(UUC1)`. -/
theorem isUUC1_powerNormModular (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [UniformConvexSpace E] {p : ℝ} (hp : 1 < p) :
    (powerNormModular (𝕜 := ℝ) (E := E) p hp.le).IsUUC1 :=
  (isUUC1Strong_powerNormModular E hp).toIsUUC1

/-- On `(ℝ, |·|)`, the norm modular `normModular ℝ ℝ` satisfies strong `(UUC1)`. -/
theorem isUUC1Strong_normModular_real : (normModular ℝ ℝ).IsUUC1Strong := by
  rw [isUUC1Strong_iff]
  intro s hs ε hε
  set η : ℝ := min (ε / 2) 1
  refine ⟨η, ⟨lt_min (half_pos hε) zero_lt_one, min_le_right _ _⟩, fun r hr x y hx hy hxy ↦ ?_⟩
  have hr0 : 0 < r := hs.trans_lt hr
  simp only [normModular_apply, Real.norm_eq_abs] at hx hy hxy ⊢
  have hax : |x| ≤ r := (ENNReal.ofReal_le_ofReal_iff hr0.le).1 hx
  have hay : |y| ≤ r := (ENNReal.ofReal_le_ofReal_iff hr0.le).1 hy
  have haxy : r * ε ≤ |x - y| := (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).1 hxy
  have hε2 : ε ≤ 2 := by
    have htri : |x - y| ≤ |x| + |y| := abs_sub x y
    nlinarith
  have hη_eq : η = ε / 2 := min_eq_left (by linarith)
  have hsum_abs : |x + y| + |x - y| ≤ 2 * r := by
    rcases abs_cases (x + y) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases (x - y) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
      rcases abs_le.1 hax with ⟨_, _⟩ <;>
      rcases abs_le.1 hay with ⟨_, _⟩ <;>
      · rw [h1, h2]; linarith
  refine ENNReal.ofReal_le_ofReal ?_
  rw [smul_eq_mul, abs_mul, abs_of_pos (by positivity), hη_eq]
  linarith

/-- On `(ℝ, |·|)`, the norm modular `normModular ℝ ℝ` satisfies `(UUC1)`. -/
theorem isUUC1_normModular_real : (normModular ℝ ℝ).IsUUC1 :=
  isUUC1Strong_normModular_real.toIsUUC1

/-- The `Lᵖ(μ)` modular (`1 < p < ∞`) with values in a uniformly convex real normed space
satisfies strong `(UUC1)`. -/
theorem isUUC1Strong_lpModular (α E : Type*) [MeasurableSpace α] (μ : Measure α)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    (lpModular α E μ p hp_top).IsUUC1Strong := by
  have hp_toReal : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  let instUC : UniformConvexSpace (MeasureTheory.Lp E p μ) :=
    MeasureTheory.Lp.uniformConvexSpace (E := E) (μ := μ) hp hp_top
  simpa only [isUUC1Strong_iff, lpModular_apply, powerNormModular_apply] using
    @isUUC1Strong_powerNormModular (MeasureTheory.Lp E p μ) _ _ instUC p.toReal hp_toReal

/-- The `Lᵖ(μ)` modular (`1 < p < ∞`) with values in a uniformly convex real normed space
satisfies `(UUC1)`. -/
theorem isUUC1_lpModular (α E : Type*) [MeasurableSpace α] (μ : Measure α)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    (lpModular α E μ p hp_top).IsUUC1 :=
  (isUUC1Strong_lpModular α E μ hp hp_top).toIsUUC1

/-- Negative witness: on `L¹([0, 1])`, the `L¹` modular fails `(UUC1)`. -/
theorem not_isUUC1_lpModular_one_Icc :
    ¬ (lpModular ℝ ℝ (volume.restrict (Icc (0 : ℝ) 1)) 1 (by norm_num)).IsUUC1 := by
  intro hUUC
  set μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 (by simp)
  set A : Set ℝ := Icc (0 : ℝ) (2 : ℝ)⁻¹
  set B : Set ℝ := Ioc (2 : ℝ)⁻¹ 1
  have hA_sub : A ⊆ Icc (0 : ℝ) 1 := fun _ hx ↦ ⟨hx.1, hx.2.trans (by norm_num)⟩
  have hB_sub : B ⊆ Icc (0 : ℝ) 1 := fun _ hx ↦ ⟨le_trans (by norm_num) hx.1.le, hx.2⟩
  have hdisj : Disjoint A B := Set.disjoint_left.2 fun _ hxA hxB ↦ not_lt_of_ge hxA.2 hxB.1
  set f0 : ℝ → ℝ := A.indicator (fun _ ↦ (2 : ℝ))
  set g0 : ℝ → ℝ := B.indicator (fun _ ↦ (2 : ℝ))
  have hf_mem : MemLp f0 1 μ :=
    (memLp_const (2 : ℝ)).indicator (measurableSet_Icc (α := ℝ)).nullMeasurableSet
  have hg_mem : MemLp g0 1 μ :=
    (memLp_const (2 : ℝ)).indicator (measurableSet_Ioc (α := ℝ)).nullMeasurableSet
  set f : MeasureTheory.Lp ℝ 1 μ := hf_mem.toLp f0
  set g : MeasureTheory.Lp ℝ 1 μ := hg_mem.toLp g0
  have hf_int : ∫ x, f0 x ∂μ = 1 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      measureReal_restrict_apply measurableSet_Icc, inter_eq_left.2 hA_sub, Real.volume_real_Icc]
    norm_num
  have hg_int : ∫ x, g0 x ∂μ = 1 := by
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
      measureReal_restrict_apply measurableSet_Ioc, inter_eq_left.2 hB_sub, Real.volume_real_Ioc]
    norm_num
  have hf0_nonneg : ∀ x, 0 ≤ f0 x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_two) x
  have hg0_nonneg : ∀ x, 0 ≤ g0 x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_two) x
  have hmod_f : lpModular ℝ ℝ μ 1 (by norm_num) f = 1 := by
    rw [lpModular_apply_eq_integral, ENNReal.toReal_one]
    have hcongr : ∫ a, ‖f a‖ ^ (1 : ℝ) ∂μ = ∫ a, f0 a ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hf_mem.coeFn_toLp] with x (hx : f x = f0 x)
      rw [hx, Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (hf0_nonneg x)]
    rw [hcongr, hf_int, ENNReal.ofReal_one]
  have hmod_g : lpModular ℝ ℝ μ 1 (by norm_num) g = 1 := by
    rw [lpModular_apply_eq_integral, ENNReal.toReal_one]
    have hcongr : ∫ a, ‖g a‖ ^ (1 : ℝ) ∂μ = ∫ a, g0 a ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hg_mem.coeFn_toLp] with x (hx : g x = g0 x)
      rw [hx, Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (hg0_nonneg x)]
    rw [hcongr, hg_int, ENNReal.ofReal_one]
  have hf_intble : Integrable f0 μ := hf_mem.integrable le_rfl
  have hg_intble : Integrable g0 μ := hg_mem.integrable le_rfl
  have hmod_sub : lpModular ℝ ℝ μ 1 (by norm_num) (f - g) = 2 := by
    rw [lpModular_apply_eq_integral, ENNReal.toReal_one]
    have hcongr : ∫ a, ‖(f - g) a‖ ^ (1 : ℝ) ∂μ = ∫ a, f0 a + g0 a ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub f g, hf_mem.coeFn_toLp, hg_mem.coeFn_toLp] with
        x hsub (hfx : f x = f0 x) (hgx : g x = g0 x)
      rw [hsub, Pi.sub_apply, hfx, hgx, Real.rpow_one, Real.norm_eq_abs]
      by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B
      · exact (hdisj.notMem_of_mem_left hxA hxB).elim
      · simp [f0, g0, hxA, hxB]
      · simp [f0, g0, hxA, hxB]
      · simp [f0, g0, hxA, hxB]
    rw [hcongr, integral_add hf_intble hg_intble, hf_int, hg_int]
    norm_num
  have hmod_mid : lpModular ℝ ℝ μ 1 (by norm_num) ((2 : ℝ)⁻¹ • (f + g)) = 1 := by
    rw [lpModular_apply_eq_integral, ENNReal.toReal_one]
    have hcongr : ∫ a, ‖((2 : ℝ)⁻¹ • (f + g)) a‖ ^ (1 : ℝ) ∂μ =
        ∫ a, (2 : ℝ)⁻¹ * (f0 a + g0 a) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul (2 : ℝ)⁻¹ (f + g), Lp.coeFn_add f g,
        hf_mem.coeFn_toLp, hg_mem.coeFn_toLp] with
        x hsmul hadd (hfx : f x = f0 x) (hgx : g x = g0 x)
      rw [hsmul, Pi.smul_apply, hadd, Pi.add_apply, hfx, hgx, smul_eq_mul, Real.rpow_one,
        Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
          (add_nonneg (hf0_nonneg x) (hg0_nonneg x)))]
    rw [hcongr, integral_const_mul, integral_add hf_intble hg_intble, hf_int, hg_int]
    norm_num
  obtain ⟨η, hη, hstep⟩ := hUUC (s := (2 : ℝ)⁻¹) (by positivity) (ε := 1) zero_lt_one
  have hle := hstep (r := 1) (by norm_num)
    (by rw [hmod_f, ENNReal.ofReal_one]) (by rw [hmod_g, ENNReal.ofReal_one])
    (by rw [hmod_sub, mul_one, ENNReal.ofReal_one]; norm_num)
  rw [hmod_mid, mul_one, ← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 hη.2)] at hle
  linarith [hη.1]

end Models

/-! ### Dehaish–Kozlowski's Lemma and Sharpness -/

section DehaishKozlowski

private lemma ofReal_convex_comb_le {t η κ r : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h1η : 0 ≤ 1 - η) (hκ : κ ≤ t * η) (hr : 0 ≤ r) :
    ENNReal.ofReal t * ENNReal.ofReal ((1 - η) * r) +
        ENNReal.ofReal (1 - t) * ENNReal.ofReal r ≤
      ENNReal.ofReal ((1 - κ) * r) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht1
  rw [← ENNReal.ofReal_mul ht0, ← ENNReal.ofReal_mul h1t,
    ← ENNReal.ofReal_add (mul_nonneg ht0 (mul_nonneg h1η hr)) (mul_nonneg h1t hr)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc t * ((1 - η) * r) + (1 - t) * r
      = (1 - t * η) * r := by ring
    _ ≤ (1 - κ) * r := mul_le_mul_of_nonneg_right (sub_le_sub_left hκ 1) hr

/-- **Dehaish–Kozlowski's lemma** (`[DehKoz12, Lemma 3.2]` / `[KhaKoz15, Lemma 4.2]`):
if a convex modular `ρ` satisfies `(UUC1)`, `0 < b ≤ c < 1`, `R > 0`, `t n ∈ [b, c]` for all `n`,
`limsup ρ(f n) ≤ R`, `limsup ρ(g n) ≤ R`, and `ρ(t n • f n + (1 - t n) • g n) → R`, then
`ρ(f n - g n) → 0`. -/
theorem IsUUC1.tendsto_sub_zero_of_limsup_le {X : Type*} [AddCommGroup X] [Module ℝ X]
    {ρ : FunctionModular ℝ X} [ρ.IsConvex] (hρ : ρ.IsUUC1) {b c R : ℝ} (hb : 0 < b)
    (hbc : b ≤ c) (hc : c < 1) (hR : 0 < R) {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Icc b c)
    {f g : ℕ → X}
    (hf : Filter.limsup (fun n ↦ ρ (f n)) atTop ≤ ENNReal.ofReal R)
    (hg : Filter.limsup (fun n ↦ ρ (g n)) atTop ≤ ENNReal.ofReal R)
    (hfg : Filter.Tendsto (fun n ↦ ρ (t n • f n + (1 - t n) • g n)) atTop
      (𝓝 (ENNReal.ofReal R))) :
    Filter.Tendsto (fun n ↦ ρ (f n - g n)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro a ha
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  set a₀ : ℝ≥0∞ := min a 1
  have ha₀_pos : 0 < a₀ := lt_min ha zero_lt_one
  have ha₀_top : a₀ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right a 1)
  set ε₀ : ℝ := a₀.toReal / R
  have hε₀ : 0 < ε₀ := div_pos (ENNReal.toReal_pos ha₀_pos.ne' ha₀_top) hR
  have hRε₀_le : ENNReal.ofReal (R * ε₀) ≤ a := by
    rw [show R * ε₀ = a₀.toReal by exact mul_div_cancel₀ _ hR.ne',
      ENNReal.ofReal_toReal ha₀_top]
    exact min_le_left a 1
  have hfreq_sub : ∃ᶠ n in atTop, ENNReal.ofReal (R * ε₀) ≤ ρ (f n - g n) :=
    hnot.mono fun n hn ↦ hRε₀_le.trans (not_le.1 hn).le
  obtain ⟨η, hη, hUUC⟩ := hρ (half_pos hR) (half_pos hε₀)
  set δ₀ : ℝ := min b (1 - c)
  have hδ₀_pos : 0 < δ₀ := lt_min hb (sub_pos.2 hc)
  have h2δ₀_le : 2 * δ₀ ≤ 1 := by
    have h1 : δ₀ ≤ b := min_le_left _ _
    have h2 : δ₀ ≤ 1 - c := min_le_right _ _
    linarith
  set κ : ℝ := 2 * δ₀ * η
  have hκ_pos : 0 < κ := mul_pos (mul_pos two_pos hδ₀_pos) hη.1
  have hκ_le : κ ≤ 1 := by
    calc κ = (2 * δ₀) * η := rfl
      _ ≤ 1 * 1 := mul_le_mul h2δ₀_le hη.2 hη.1.le zero_le_one
      _ = 1 := one_mul 1
  set δ : ℝ := min R (κ * R / 2)
  have hδ_pos : 0 < δ := lt_min hR (half_pos (mul_pos hκ_pos hR))
  set r : ℝ := R + δ
  have hs_lt_r : R / 2 < r := by linarith
  have hr_le_2R : r ≤ 2 * R := by linarith [min_le_left R (κ * R / 2)]
  have hr_pos : 0 < r := (half_pos hR).trans hs_lt_r
  have hRr : ENNReal.ofReal R < ENNReal.ofReal r :=
    (ENNReal.ofReal_lt_ofReal_iff hr_pos).2 (by linarith)
  have hev_f : ∀ᶠ n in atTop, ρ (f n) ≤ ENNReal.ofReal r :=
    (eventually_lt_of_limsup_lt (hf.trans_lt hRr)).mono fun _ h ↦ h.le
  have hev_g : ∀ᶠ n in atTop, ρ (g n) ≤ ENNReal.ofReal r :=
    (eventually_lt_of_limsup_lt (hg.trans_lt hRr)).mono fun _ h ↦ h.le
  have hlow_lt : ENNReal.ofReal ((1 - κ / 4) * R) < ENNReal.ofReal R := by
    refine (ENNReal.ofReal_lt_ofReal_iff hR).2 ?_
    nlinarith
  have hev_mid :
      ∀ᶠ n in atTop, ENNReal.ofReal ((1 - κ / 4) * R) < ρ (t n • f n + (1 - t n) • g n) :=
    hfg.eventually (Ioi_mem_nhds hlow_lt)
  have hcomb : ∃ᶠ n in atTop,
      ρ (f n) ≤ ENNReal.ofReal r ∧ ρ (g n) ≤ ENNReal.ofReal r ∧
      ENNReal.ofReal ((1 - κ / 4) * R) < ρ (t n • f n + (1 - t n) • g n) ∧
      ENNReal.ofReal (R * ε₀) ≤ ρ (f n - g n) :=
    (hfreq_sub.and_eventually ((hev_f.and hev_g).and hev_mid)).mono
      fun _ ⟨hsub, ⟨hfn, hgn⟩, hmid⟩ ↦ ⟨hfn, hgn, hmid, hsub⟩
  obtain ⟨n, hfn, hgn, hmid, hsub⟩ := hcomb.exists
  have hsub' : ENNReal.ofReal (r * (ε₀ / 2)) ≤ ρ (f n - g n) := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hsub
    nlinarith
  have hhalf_le : ρ ((2 : ℝ)⁻¹ • (f n + g n)) ≤ ENNReal.ofReal ((1 - η) * r) :=
    hUUC hs_lt_r hfn hgn hsub'
  have h1η : 0 ≤ 1 - η := sub_nonneg.2 hη.2
  have hmid_le : ρ (t n • f n + (1 - t n) • g n) ≤ ENNReal.ofReal ((1 - κ) * r) := by
    rcases le_or_gt (t n) (2 : ℝ)⁻¹ with htn | htn
    · set l : ℝ := 2 * t n
      have hl0 : 0 ≤ l := by linarith [(ht n).1]
      have hl1 : l ≤ 1 := by linarith
      have hl_ge : 2 * δ₀ ≤ l := by linarith [(ht n).1, min_le_left b (1 - c)]
      have hκ_le_lη : κ ≤ l * η := mul_le_mul_of_nonneg_right hl_ge hη.1.le
      have hdecomp : t n • f n + (1 - t n) • g n =
          l • ((2 : ℝ)⁻¹ • (f n + g n)) + (1 - l) • g n := by
        rw [smul_add, smul_add, smul_smul, smul_smul]
        have h1 : l * (2 : ℝ)⁻¹ = t n := by dsimp [l]; ring
        have h2 : t n + (1 - l) = 1 - t n := by dsimp [l]; ring
        rw [h1, add_assoc, ← add_smul, h2]
      rw [hdecomp]
      calc ρ (l • ((2 : ℝ)⁻¹ • (f n + g n)) + (1 - l) • g n)
          ≤ ENNReal.ofReal l * ρ ((2 : ℝ)⁻¹ • (f n + g n)) +
              ENNReal.ofReal (1 - l) * ρ (g n) :=
            ρ.map_real_smul_add_le_convex hl0 (sub_nonneg.2 hl1) (add_sub_cancel l 1) _ _
        _ ≤ ENNReal.ofReal l * ENNReal.ofReal ((1 - η) * r) +
              ENNReal.ofReal (1 - l) * ENNReal.ofReal r :=
            add_le_add (mul_le_mul_right hhalf_le _) (mul_le_mul_right hgn _)
        _ ≤ ENNReal.ofReal ((1 - κ) * r) :=
            ofReal_convex_comb_le hl0 hl1 h1η hκ_le_lη hr_pos.le
    · set l : ℝ := 2 * (1 - t n)
      have hl0 : 0 ≤ l := by linarith [(ht n).2]
      have hl1 : l ≤ 1 := by linarith
      have hl_ge : 2 * δ₀ ≤ l := by linarith [(ht n).2, min_le_right b (1 - c)]
      have hκ_le_lη : κ ≤ l * η := mul_le_mul_of_nonneg_right hl_ge hη.1.le
      have hdecomp : t n • f n + (1 - t n) • g n =
          l • ((2 : ℝ)⁻¹ • (f n + g n)) + (1 - l) • f n := by
        rw [smul_add, smul_add, smul_smul, smul_smul]
        have h1 : l * (2 : ℝ)⁻¹ = 1 - t n := by dsimp [l]; ring
        have h2 : 1 - t n + (1 - l) = t n := by dsimp [l]; ring
        rw [h1, add_right_comm ((1 - t n) • f n), ← add_smul, h2, add_comm]
      rw [hdecomp]
      calc ρ (l • ((2 : ℝ)⁻¹ • (f n + g n)) + (1 - l) • f n)
          ≤ ENNReal.ofReal l * ρ ((2 : ℝ)⁻¹ • (f n + g n)) +
              ENNReal.ofReal (1 - l) * ρ (f n) :=
            ρ.map_real_smul_add_le_convex hl0 (sub_nonneg.2 hl1) (add_sub_cancel l 1) _ _
        _ ≤ ENNReal.ofReal l * ENNReal.ofReal ((1 - η) * r) +
              ENNReal.ofReal (1 - l) * ENNReal.ofReal r :=
            add_le_add (mul_le_mul_right hhalf_le _) (mul_le_mul_right hfn _)
        _ ≤ ENNReal.ofReal ((1 - κ) * r) :=
            ofReal_convex_comb_le hl0 hl1 h1η hκ_le_lη hr_pos.le
  have hcontra : ENNReal.ofReal ((1 - κ / 4) * R) < ENNReal.ofReal ((1 - κ) * r) :=
    hmid.trans_le hmid_le
  have hδ_le : δ ≤ κ * R / 2 := min_le_right R (κ * R / 2)
  have h1κ : 0 ≤ 1 - κ := sub_nonneg.2 hκ_le
  have hpos_rhs : 0 < (1 - κ) * r := ENNReal.ofReal_pos.1 (bot_le.trans_lt hcontra)
  have hreal_contra : (1 - κ / 4) * R < (1 - κ) * r :=
    (ENNReal.ofReal_lt_ofReal_iff hpos_rhs).1 hcontra
  nlinarith [mul_le_mul_of_nonneg_left hδ_le h1κ]

/-- Extended-real (`EReal`) version of Dehaish–Kozlowski's lemma. -/
theorem IsUUC1.tendsto_sub_zero_of_limsup_ereal_le {X : Type*} [AddCommGroup X] [Module ℝ X]
    {ρ : FunctionModular ℝ X} [ρ.IsConvex] (hρ : ρ.IsUUC1) {b c R : ℝ} (hb : 0 < b)
    (hbc : b ≤ c) (hc : c < 1) (hR : 0 < R) {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Icc b c)
    {f g : ℕ → X}
    (hf : Filter.limsup (fun n ↦ (ρ (f n) : EReal)) atTop ≤ (R : EReal))
    (hg : Filter.limsup (fun n ↦ (ρ (g n) : EReal)) atTop ≤ (R : EReal))
    (hfg : Filter.Tendsto (fun n ↦ (ρ (t n • f n + (1 - t n) • g n) : EReal)) atTop
      (𝓝 (R : EReal))) :
    Filter.Tendsto (fun n ↦ ρ (f n - g n)) atTop (𝓝 0) := by
  have hR_coe : ((ENNReal.ofReal R : ℝ≥0∞) : EReal) = (R : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hR.le]
  have hf' : Filter.limsup (fun n ↦ ρ (f n)) atTop ≤ ENNReal.ofReal R := by
    rw [Filter.limsup_le_iff']
    intro y hy
    have hy' : Filter.limsup (fun n ↦ (ρ (f n) : EReal)) atTop < (y : EReal) := by
      refine hf.trans_lt ?_
      rw [← hR_coe, EReal.coe_ennreal_lt_coe_ennreal_iff]
      exact hy
    exact (eventually_lt_of_limsup_lt hy').mono fun _ hn ↦
      (EReal.coe_ennreal_lt_coe_ennreal_iff.1 hn).le
  have hg' : Filter.limsup (fun n ↦ ρ (g n)) atTop ≤ ENNReal.ofReal R := by
    rw [Filter.limsup_le_iff']
    intro y hy
    have hy' : Filter.limsup (fun n ↦ (ρ (g n) : EReal)) atTop < (y : EReal) := by
      refine hg.trans_lt ?_
      rw [← hR_coe, EReal.coe_ennreal_lt_coe_ennreal_iff]
      exact hy
    exact (eventually_lt_of_limsup_lt hy').mono fun _ hn ↦
      (EReal.coe_ennreal_lt_coe_ennreal_iff.1 hn).le
  have hfg' :
      Filter.Tendsto (fun n ↦ ρ (t n • f n + (1 - t n) • g n)) atTop (𝓝 (ENNReal.ofReal R)) :=
    EReal.tendsto_coe_ennreal.1 (by simpa only [hR_coe] using hfg)
  exact hρ.tendsto_sub_zero_of_limsup_le hb hbc hc hR ht hf' hg' hfg'

/-- Guarded real-valued (`toReal`) version of Dehaish–Kozlowski's lemma. -/
theorem IsUUC1.tendsto_sub_zero_of_limsup_toReal_le {X : Type*} [AddCommGroup X] [Module ℝ X]
    {ρ : FunctionModular ℝ X} [ρ.IsConvex] (hρ : ρ.IsUUC1) {b c R : ℝ} (hb : 0 < b)
    (hbc : b ≤ c) (hc : c < 1) (hR : 0 < R) {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Icc b c)
    {f g : ℕ → X}
    (hf_bdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ (ρ (f n)).toReal))
    (hg_bdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ (ρ (g n)).toReal))
    (hf_top : ∀ᶠ n in atTop, ρ (f n) ≠ ∞) (hg_top : ∀ᶠ n in atTop, ρ (g n) ≠ ∞)
    (hf : Filter.limsup (fun n ↦ (ρ (f n)).toReal) atTop ≤ R)
    (hg : Filter.limsup (fun n ↦ (ρ (g n)).toReal) atTop ≤ R)
    (hfg : Filter.Tendsto (fun n ↦ (ρ (t n • f n + (1 - t n) • g n)).toReal) atTop (𝓝 R)) :
    Filter.Tendsto (fun n ↦ (ρ (f n - g n)).toReal) atTop (𝓝 0) := by
  have hf' : Filter.limsup (fun n ↦ ρ (f n)) atTop ≤ ENNReal.ofReal R := by
    rw [Filter.limsup_le_iff']
    intro y hy
    rcases eq_or_ne y ∞ with rfl | hy_top
    · exact Eventually.of_forall fun _ ↦ le_top
    · have hRy : R < y.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hR.le hy_top).1 hy
      have hev_real : ∀ᶠ n in atTop, (ρ (f n)).toReal < y.toReal :=
        eventually_lt_of_limsup_lt (hf.trans_lt hRy) hf_bdd
      filter_upwards [hev_real, hf_top] with n hn hntop
      rw [← ENNReal.ofReal_toReal hntop, ← ENNReal.ofReal_toReal hy_top]
      exact ENNReal.ofReal_le_ofReal hn.le
  have hg' : Filter.limsup (fun n ↦ ρ (g n)) atTop ≤ ENNReal.ofReal R := by
    rw [Filter.limsup_le_iff']
    intro y hy
    rcases eq_or_ne y ∞ with rfl | hy_top
    · exact Eventually.of_forall fun _ ↦ le_top
    · have hRy : R < y.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hR.le hy_top).1 hy
      have hev_real : ∀ᶠ n in atTop, (ρ (g n)).toReal < y.toReal :=
        eventually_lt_of_limsup_lt (hg.trans_lt hRy) hg_bdd
      filter_upwards [hev_real, hg_top] with n hn hntop
      rw [← ENNReal.ofReal_toReal hntop, ← ENNReal.ofReal_toReal hy_top]
      exact ENNReal.ofReal_le_ofReal hn.le
  have hfg' :
      Filter.Tendsto (fun n ↦ ρ (t n • f n + (1 - t n) • g n)) atTop (𝓝 (ENNReal.ofReal R)) := by
    have hpos : ∀ᶠ n in atTop, 0 < (ρ (t n • f n + (1 - t n) • g n)).toReal :=
      hfg.eventually (Ioi_mem_nhds hR)
    have hev_eq :
        (fun n ↦ ENNReal.ofReal (ρ (t n • f n + (1 - t n) • g n)).toReal) =ᶠ[atTop]
          fun n ↦ ρ (t n • f n + (1 - t n) • g n) := by
      filter_upwards [hpos] with n hn
      have hntop : ρ (t n • f n + (1 - t n) • g n) ≠ ∞ := by
        intro htop
        rw [htop, ENNReal.toReal_top] at hn
        exact lt_irrefl 0 hn
      exact ENNReal.ofReal_toReal hntop
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hfg).congr' hev_eq
  have hsub := hρ.tendsto_sub_zero_of_limsup_le hb hbc hc hR ht hf' hg' hfg'
  have hcomp :
      Filter.Tendsto (ENNReal.toReal ∘ fun n ↦ ρ (f n - g n)) atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hsub
  simpa only [Function.comp_def, ENNReal.toReal_zero] using hcomp

/-- Specialization of Dehaish–Kozlowski's lemma to `FunctionModular.lpModular` on `Lp E p μ` for
`1 < p < ∞`. -/
theorem tendsto_lpModular_sub_zero_of_limsup_le {α E : Type*} [MeasurableSpace α] (μ : Measure α)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) {b c R : ℝ} (hb : 0 < b) (hbc : b ≤ c) (hc : c < 1)
    (hR : 0 < R) {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Icc b c) {f g : ℕ → MeasureTheory.Lp E p μ}
    (hf : Filter.limsup (fun n ↦ lpModular α E μ p hp_top (f n)) atTop ≤ ENNReal.ofReal R)
    (hg : Filter.limsup (fun n ↦ lpModular α E μ p hp_top (g n)) atTop ≤ ENNReal.ofReal R)
    (hfg : Filter.Tendsto (fun n ↦ lpModular α E μ p hp_top (t n • f n + (1 - t n) • g n)) atTop
      (𝓝 (ENNReal.ofReal R))) :
    Filter.Tendsto (fun n ↦ lpModular α E μ p hp_top (f n - g n)) atTop (𝓝 0) :=
  (isUUC1_lpModular α E μ hp hp_top).tendsto_sub_zero_of_limsup_le hb hbc hc hR ht hf hg hfg

/-- Sharpness counterexample on `L²([0, 1])`: weakening `Tendsto ... (𝓝 (ENNReal.ofReal R))`
to `Filter.limsup ... atTop = ENNReal.ofReal R` in Dehaish–Kozlowski's lemma breaks the
conclusion `ρ (f n - g n) → 0`. -/
theorem not_tendsto_sub_zero_of_limsup_eq_lpModular_two_Icc :
    ∃ (b c R : ℝ) (t : ℕ → ℝ)
      (f g : ℕ → MeasureTheory.Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))),
      0 < b ∧ b ≤ c ∧ c < 1 ∧ 0 < R ∧ (∀ n, t n ∈ Icc b c) ∧
      Filter.limsup (fun n ↦
        lpModular ℝ ℝ (volume.restrict (Icc (0 : ℝ) 1)) 2 (by norm_num) (f n)) atTop ≤
          ENNReal.ofReal R ∧
      Filter.limsup (fun n ↦
        lpModular ℝ ℝ (volume.restrict (Icc (0 : ℝ) 1)) 2 (by norm_num) (g n)) atTop ≤
          ENNReal.ofReal R ∧
      Filter.limsup (fun n ↦
        lpModular ℝ ℝ (volume.restrict (Icc (0 : ℝ) 1)) 2 (by norm_num)
          (t n • f n + (1 - t n) • g n)) atTop = ENNReal.ofReal R ∧
      ¬ Filter.Tendsto (fun n ↦
        lpModular ℝ ℝ (volume.restrict (Icc (0 : ℝ) 1)) 2 (by norm_num) (f n - g n)) atTop
          (𝓝 0) := by
  classical
  set μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 (by simp)
  have hmem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 μ := memLp_const 1
  set u : MeasureTheory.Lp ℝ 2 μ := hmem.toLp (fun _ : ℝ ↦ (1 : ℝ))
  have hu_mod : lpModular ℝ ℝ μ 2 (by norm_num) u = 1 := by
    rw [lpModular_apply_eq_integral, ENNReal.toReal_ofNat]
    have hcongr : ∫ a, ‖u a‖ ^ (2 : ℝ) ∂μ = ∫ _ : ℝ, (1 : ℝ) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hmem.coeFn_toLp] with x (hx : u x = 1)
      simp [hx]
    rw [hcongr, integral_const, measureReal_restrict_apply_univ, Real.volume_real_Icc,
      sub_zero, max_eq_left zero_le_one, smul_eq_mul, mul_one, ENNReal.ofReal_one]
  have hu_neg_mod : lpModular ℝ ℝ μ 2 (by norm_num) (-u) = 1 := by
    rw [map_neg, hu_mod]
  have hu_norm : ‖u‖ = 1 := by
    rw [lpModular_apply, ENNReal.toReal_ofNat] at hu_mod
    have hpow : ‖u‖ ^ (2 : ℝ) = 1 :=
      (ENNReal.ofReal_eq_one.1 hu_mod)
    have hsq : ‖u‖ ^ 2 = 1 := by simpa only [Real.rpow_two] using hpow
    exact (sq_eq_one_iff.1 hsq).resolve_right (by linarith [norm_nonneg u])
  have hu2_mod : lpModular ℝ ℝ μ 2 (by norm_num) ((2 : ℝ) • u) = 4 := by
    rw [lpModular_apply, ENNReal.toReal_ofNat, norm_smul, Real.norm_of_nonneg zero_le_two, hu_norm,
      mul_one]
    norm_num
  set f : ℕ → MeasureTheory.Lp ℝ 2 μ := fun _ ↦ u
  set g : ℕ → MeasureTheory.Lp ℝ 2 μ := fun n ↦ if Even n then u else -u
  refine ⟨(2 : ℝ)⁻¹, (2 : ℝ)⁻¹, 1, fun _ ↦ (2 : ℝ)⁻¹, f, g, by positivity, le_rfl,
    by norm_num, zero_lt_one, fun _ ↦ ⟨le_rfl, le_rfl⟩, ?_, ?_, ?_, ?_⟩
  · simp only [f, hu_mod, limsup_const, ENNReal.ofReal_one, le_rfl]
  · have hg_const : (fun n ↦ lpModular ℝ ℝ μ 2 (by norm_num) (g n)) = fun _ ↦ 1 := by
      ext n
      change lpModular ℝ ℝ μ 2 (by norm_num) (if Even n then u else -u) = 1
      split_ifs
      · exact hu_mod
      · exact hu_neg_mod
    rw [hg_const, limsup_const, ENNReal.ofReal_one]
  · set m : ℕ → ℝ≥0∞ := fun n ↦
      lpModular ℝ ℝ μ 2 (by norm_num) ((2 : ℝ)⁻¹ • f n + (1 - (2 : ℝ)⁻¹) • g n)
    have hm_even : ∀ n, Even n → m n = 1 := by
      intro n hn
      change lpModular ℝ ℝ μ 2 (by norm_num) ((2 : ℝ)⁻¹ • u + (1 - (2 : ℝ)⁻¹) • g n) = 1
      have hgn : g n = u := ite_eq_left hn
      rw [hgn, ← add_smul, show (2 : ℝ)⁻¹ + (1 - (2 : ℝ)⁻¹) = 1 by norm_num, one_smul]
      exact hu_mod
    have hm_odd : ∀ n, ¬ Even n → m n ≤ 1 := by
      intro n hn
      change lpModular ℝ ℝ μ 2 (by norm_num) ((2 : ℝ)⁻¹ • u + (1 - (2 : ℝ)⁻¹) • g n) ≤ 1
      have hgn : g n = -u := ite_eq_right hn
      rw [hgn, smul_neg, show (1 - (2 : ℝ)⁻¹) • u = (2 : ℝ)⁻¹ • u by
        congr 1; norm_num, add_neg_cancel, map_zero]
      exact zero_le_one
    have hm_le : ∀ n, m n ≤ 1 := fun n ↦ by
      by_cases hn : Even n
      · exact (hm_even n hn).le
      · exact hm_odd n hn
    have hm_freq : ∃ᶠ n in atTop, 1 ≤ m n := by
      rw [Filter.frequently_atTop]
      intro N
      refine ⟨2 * N, Nat.le_mul_of_pos_left N two_pos, ?_⟩
      exact (hm_even (2 * N) (even_two_mul N)).ge
    rw [ENNReal.ofReal_one]
    exact le_antisymm (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hm_le))
      (le_limsup_of_frequently_le hm_freq)
  · intro htend
    have hev : ∀ᶠ n in atTop,
        lpModular ℝ ℝ μ 2 (by norm_num) (f n - g n) < 1 :=
      (ENNReal.tendsto_nhds_zero.1 htend (1 / 2) (by norm_num)).mono fun n hn ↦
        hn.trans_lt (by norm_num)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    have hlt := hN (2 * N + 1) (by omega)
    have hodd : ¬ Even (2 * N + 1) := Nat.not_even_two_mul_add_one N
    have hval : lpModular ℝ ℝ μ 2 (by norm_num) (f (2 * N + 1) - g (2 * N + 1)) = 4 := by
      have hgn : g (2 * N + 1) = -u := ite_eq_right hodd
      have hu2_eq : u + u = (2 : ℝ) • u := (two_smul ℝ u).symm
      change lpModular ℝ ℝ μ 2 (by norm_num) (u - g (2 * N + 1)) = 4
      rw [hgn, sub_neg_eq_add, hu2_eq]
      exact hu2_mod
    rw [hval] at hlt
    norm_num at hlt

end DehaishKozlowski

end FunctionModular
