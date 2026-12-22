/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SemigroupMultiplier.PolyDoubling
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Multidimensional Bessel Space, Measures, Ball Volumes, and Doubling Geometry

Canonical Euclidean carriers `PosHalfLine = (0, ∞)` and `PosOrthant N = (0, ∞)^N`, 1D and
`N`-dimensional Bessel measures `dν_α(x) = ∏_{j=1}^N x_j^{α_j} dx_j` (`∀ j, -1 < α j`), exact 1D
ball volumes and two-sided comparability with `∏_j r (y_j + r)^{α_j}`, global polynomial doubling
`(D)` (`IsPolyDoublingMeasure`) with optimal homogeneous dimension
`besselDim α = ∑ j, max 1 (α j + 1)`, bridge to `IsDoublingMeasureWith` / `IsDoublingMeasure`, and
optimality counterexample for any `d' < besselDim α`.

## Main declarations

* `MeasureTheory.PosHalfLine`, `MeasureTheory.PosOrthant`, `MeasureTheory.posOrthantHomeomorph`,
  `MeasureTheory.posOrthantMeasurableEquiv`.
* `MeasureTheory.besselMeasure1D`, `MeasureTheory.besselMeasure1DSub`,
  `MeasureTheory.besselMeasure`, `MeasureTheory.besselMeasure1D_ball_eq`,
  `MeasureTheory.besselMeasure_box`.
* `MeasureTheory.besselMeasure1D_ball_volume_bounds`,
  `MeasureTheory.besselMeasure_ball_volume_bounds`.
* `MeasureTheory.besselDim`, `MeasureTheory.besselMeasure_ball_mul_le`,
  `MeasureTheory.isPolyDoublingMeasure_besselMeasure`,
  `MeasureTheory.besselMeasure_isDoublingMeasureWith`,
  `MeasureTheory.besselMeasure_isDoublingMeasure`,
  `MeasureTheory.not_besselMeasure_ball_mul_le_of_lt_besselDim`,
  `MeasureTheory.not_isPolyDoublingMeasure_besselMeasure_of_lt_besselDim`.
-/

@[expose] public section

noncomputable section

open Filter Metric MeasureTheory Set Topology
open scoped ENNReal NNReal Nat Real

namespace MeasureTheory

/-! ### 1. Positive Half-Line and Positive Orthant Carriers -/

/-- The positive half-line `(0, ∞)` as a subtype of `ℝ`. -/
abbrev PosHalfLine : Type := Set.Ioi (0 : ℝ)

/-- The positive orthant `(0, ∞)^N` as a subtype of `EuclideanSpace ℝ (Fin N)`. -/
abbrev PosOrthant (N : ℕ) : Type := {x : EuclideanSpace ℝ (Fin N) // ∀ j, 0 < x j}

/-- Canonical homeomorphism `(Fin N → PosHalfLine) ≃ₜ PosOrthant N`. -/
def posOrthantHomeomorph (N : ℕ) : (Fin N → PosHalfLine) ≃ₜ PosOrthant N where
  toFun f := ⟨(WithLp.equiv 2 (Fin N → ℝ)).symm fun j ↦ (f j).val, fun j ↦ (f j).prop⟩
  invFun x j := ⟨x.val j, x.prop j⟩
  left_inv _ := by ext j; rfl
  right_inv _ := by ext j; rfl
  continuous_toFun := ((EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp
    (continuous_pi fun j ↦ continuous_subtypeVal.comp (continuous_apply j))).subtype_mk _
  continuous_invFun := continuous_pi fun j ↦
    ((EuclideanSpace.proj j).continuous.comp continuous_subtypeVal).subtype_mk _

@[simp] theorem posOrthantHomeomorph_apply_val {N : ℕ} (f : Fin N → PosHalfLine) (j : Fin N) :
    (posOrthantHomeomorph N f).val j = (f j).val := rfl

@[simp] theorem posOrthantHomeomorph_symm_apply_val {N : ℕ} (x : PosOrthant N) (j : Fin N) :
    ((posOrthantHomeomorph N).symm x j).val = x.val j := rfl

/-- Canonical measurable equivalence `(Fin N → PosHalfLine) ≃ᵐ PosOrthant N`. -/
def posOrthantMeasurableEquiv (N : ℕ) : (Fin N → PosHalfLine) ≃ᵐ PosOrthant N :=
  (posOrthantHomeomorph N).toMeasurableEquiv

@[simp] theorem posOrthantMeasurableEquiv_apply_val {N : ℕ} (f : Fin N → PosHalfLine) (j : Fin N) :
    (posOrthantMeasurableEquiv N f).val j = (f j).val := rfl

@[simp] theorem posOrthantMeasurableEquiv_symm_apply_val {N : ℕ} (x : PosOrthant N) (j : Fin N) :
    ((posOrthantMeasurableEquiv N).symm x j).val = x.val j := rfl

/-! ### 2. One-Dimensional and Multidimensional Bessel Measures -/

private theorem measurable_besselDensity1D (α : ℝ) :
    Measurable fun x : ℝ ↦ if 0 < x then ENNReal.ofReal (x ^ α) else 0 :=
  Measurable.ite measurableSet_Ioi
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const α)) measurable_const

/-- One-dimensional Bessel measure `dν_α(x) = x ^ α dx` on `ℝ`, supported on `(0, ∞)`. -/
def besselMeasure1D (α : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ if 0 < x then ENNReal.ofReal (x ^ α) else 0

/-- Definitional unfolding of `besselMeasure1D`. -/
theorem besselMeasure1D_def (α : ℝ) :
    besselMeasure1D α =
      volume.withDensity fun x ↦ if 0 < x then ENNReal.ofReal (x ^ α) else 0 := rfl

/-- `besselMeasure1D α` assigns zero mass to `(-∞, 0]`. -/
@[simp] theorem besselMeasure1D_Iic_zero (α : ℝ) : besselMeasure1D α (Set.Iic 0) = 0 := by
  rw [besselMeasure1D_def, withDensity_apply _ measurableSet_Iic]
  exact setLIntegral_eq_zero measurableSet_Iic fun x hx ↦ by simp [not_lt.mpr (mem_Iic.mp hx)]

/-- `besselMeasure1D α` restricted to `Set.Ioi 0` equals `besselMeasure1D α`. -/
theorem besselMeasure1D_restrict_Ioi (α : ℝ) :
    (besselMeasure1D α).restrict (Set.Ioi 0) = besselMeasure1D α := by
  refine Measure.restrict_eq_self_of_ae_mem ?_
  change besselMeasure1D α (Set.Ioi (0 : ℝ))ᶜ = 0
  rw [compl_Ioi]; exact besselMeasure1D_Iic_zero α

/-- Lebesgue integral against `besselMeasure1D α` as a set integral on `(0, ∞)`. -/
theorem lintegral_besselMeasure1D_eq_setLIntegral (α : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(besselMeasure1D α) =
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (x ^ α) * f x := by
  rw [besselMeasure1D_def,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_besselDensity1D α) hf,
    ← lintegral_add_compl (s := Set.Ioi (0 : ℝ)) _ measurableSet_Ioi]
  have h1 : ∫⁻ x in Set.Ioi (0 : ℝ),
      ((fun x ↦ if 0 < x then ENNReal.ofReal (x ^ α) else 0) * f) x =
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (x ^ α) * f x :=
    setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by simp [Pi.mul_apply, mem_Ioi.mp hx]
  have h2 : ∫⁻ x in (Set.Ioi (0 : ℝ))ᶜ,
      ((fun x ↦ if 0 < x then ENNReal.ofReal (x ^ α) else 0) * f) x = 0 :=
    setLIntegral_eq_zero measurableSet_Ioi.compl fun x hx ↦ by
      simp [Pi.mul_apply, not_lt.mpr (mem_Iic.mp (by simpa [compl_Ioi] using hx))]
  rw [h1, h2, add_zero]

/-- Bochner integral against `besselMeasure1D α` as a set integral on `(0, ∞)`. -/
theorem integral_besselMeasure1D_eq_setIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (α : ℝ) (f : ℝ → E) :
    ∫ x, f x ∂(besselMeasure1D α) = ∫ x in Set.Ioi (0 : ℝ), (x ^ α) • f x := by
  rw [besselMeasure1D_def,
    integral_withDensity_eq_integral_toReal_smul (measurable_besselDensity1D α)
      (ae_of_all _ fun x ↦ by split_ifs <;> simp [ENNReal.ofReal_lt_top]),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi (0 : ℝ)) fun x hx ↦ by
      simp [not_lt.mpr (by simpa using hx)]]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx0 : 0 < x := mem_Ioi.mp hx
  simp [hx0, ENNReal.toReal_ofReal (Real.rpow_nonneg hx0.le α)]

/-- Exact measure of `(a, b)` under `besselMeasure1D α` for `0 ≤ a ≤ b` and `-1 < α`. -/
theorem besselMeasure1D_Ioo {α a b : ℝ} (hα : -1 < α) (ha : 0 ≤ a) (hab : a ≤ b) :
    besselMeasure1D α (Set.Ioo a b) = ENNReal.ofReal ((b ^ (α + 1) - a ^ (α + 1)) / (α + 1)) := by
  rw [besselMeasure1D_def, withDensity_apply _ measurableSet_Ioo]
  have hc : ∫⁻ x in Set.Ioo a b, (if 0 < x then ENNReal.ofReal (x ^ α) else 0) =
      ∫⁻ x in Set.Ioo a b, ENNReal.ofReal (x ^ α) :=
    setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by simp [lt_of_le_of_lt ha hx.1]
  rw [hc, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal (intervalIntegral.intervalIntegrable_rpow' hα).1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ hx ↦
        Real.rpow_nonneg (ha.trans hx.1.le) α),
    ← intervalIntegral.integral_of_le hab, integral_rpow (Or.inl hα)]

/-- Exact formula for `besselMeasure1D α (Metric.ball y r)` for `-1 < α`, `0 < y`, `0 < r`. -/
theorem besselMeasure1D_ball_eq {α y r : ℝ} (hα : -1 < α) (hy : 0 < y) (hr : 0 < r) :
    besselMeasure1D α (Metric.ball y r) =
      ENNReal.ofReal (((y + r) ^ (α + 1) - (max 0 (y - r)) ^ (α + 1)) / (α + 1)) := by
  have hsplit : Metric.ball y r ∩ Set.Ioi (0 : ℝ) = Set.Ioo (max 0 (y - r)) (y + r) := by
    ext x; simp only [Real.ball_eq_Ioo, mem_inter_iff, mem_Ioo, mem_Ioi, max_lt_iff]; tauto
  calc besselMeasure1D α (Metric.ball y r)
      = besselMeasure1D α (Metric.ball y r ∩ Set.Ioi (0 : ℝ)) := by
        conv_lhs => rw [← besselMeasure1D_restrict_Ioi α]
        rw [Measure.restrict_apply measurableSet_ball]
    _ = _ := by
        rw [hsplit]
        exact besselMeasure1D_Ioo hα (le_max_left _ _) (max_le (by linarith) (by linarith))

/-- One-dimensional Bessel measure on the subtype `PosHalfLine = (0, ∞)`. -/
def besselMeasure1DSub (α : ℝ) : Measure PosHalfLine := (besselMeasure1D α).comap Subtype.val

/-- Definitional unfolding of `besselMeasure1DSub`. -/
theorem besselMeasure1DSub_def (α : ℝ) :
    besselMeasure1DSub α = (besselMeasure1D α).comap Subtype.val := rfl

/-- Pushing forward `besselMeasure1DSub α` along `Subtype.val` recovers `besselMeasure1D α`. -/
@[simp] theorem map_coe_besselMeasure1DSub (α : ℝ) :
    (besselMeasure1DSub α).map Subtype.val = besselMeasure1D α := by
  rw [besselMeasure1DSub_def, map_comap_subtypeVal measurableSet_Ioi, besselMeasure1D_restrict_Ioi]

/-- Evaluation of `besselMeasure1DSub α` on a measurable set via image under `Subtype.val`. -/
theorem besselMeasure1DSub_apply (α : ℝ) {s : Set PosHalfLine} (hs : MeasurableSet s) :
    besselMeasure1DSub α s = besselMeasure1D α (Subtype.val '' s) :=
  Measure.comap_apply _ Subtype.val_injective
    (fun _ ht ↦ (MeasurableEmbedding.subtypeVal measurableSet_Ioi).measurableSet_image.mpr ht)
    _ hs

/-- Evaluation of `besselMeasure1DSub α` on a metric ball equals `besselMeasure1D α` on the
corresponding Euclidean ball in `ℝ`. -/
theorem besselMeasure1DSub_ball_eq (α : ℝ) (y : PosHalfLine) (r : ℝ) :
    besselMeasure1DSub α (Metric.ball y r) = besselMeasure1D α (Metric.ball y.val r) := by
  have him : Subtype.val '' Metric.ball y r = Metric.ball y.val r ∩ Set.Ioi (0 : ℝ) := by
    ext x; simp only [mem_image, Metric.mem_ball, Subtype.dist_eq, mem_inter_iff, mem_Ioi]
    exact ⟨by rintro ⟨⟨z, hz⟩, hzd, rfl⟩; exact ⟨hzd, hz⟩,
      by rintro ⟨hxd, hx⟩; exact ⟨⟨x, hx⟩, hxd, rfl⟩⟩
  rw [besselMeasure1DSub_apply α measurableSet_ball, him]
  conv_rhs => rw [← besselMeasure1D_restrict_Ioi α]
  rw [Measure.restrict_apply measurableSet_ball]

/-- Lebesgue integral against `besselMeasure1DSub α` as a set integral on `(0, ∞)`. -/
theorem lintegral_besselMeasure1DSub_eq_setLIntegral (α : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : PosHalfLine, f x.val ∂(besselMeasure1DSub α) =
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (x ^ α) * f x := by
  rw [← lintegral_besselMeasure1D_eq_setLIntegral α hf, ← map_coe_besselMeasure1DSub α,
    lintegral_map hf continuous_subtypeVal.measurable]

/-- Bochner integral against `besselMeasure1DSub α` as a set integral on `(0, ∞)`. -/
theorem integral_besselMeasure1DSub_eq_setIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (α : ℝ) (f : ℝ → E) :
    ∫ x : PosHalfLine, f x.val ∂(besselMeasure1DSub α) =
      ∫ x in Set.Ioi (0 : ℝ), (x ^ α) • f x := by
  rw [← integral_besselMeasure1D_eq_setIntegral α f, ← map_coe_besselMeasure1DSub α]
  exact ((MeasurableEmbedding.subtypeVal measurableSet_Ioi).integral_map f).symm

/-- `besselMeasure1D α` is locally finite on `ℝ` for `-1 < α`. -/
theorem isLocallyFiniteMeasure_besselMeasure1D {α : ℝ} (hα : -1 < α) :
    IsLocallyFiniteMeasure (besselMeasure1D α) :=
  ⟨fun x ↦ ⟨Set.Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), by
    calc besselMeasure1D α (Set.Ioo (x - 1) (x + 1))
        = besselMeasure1D α (Set.Ioo (x - 1) (x + 1) ∩ Set.Ioi 0) := by
          conv_lhs => rw [← besselMeasure1D_restrict_Ioi α]
          rw [Measure.restrict_apply measurableSet_Ioo]
      _ ≤ besselMeasure1D α (Set.Ioo 0 (max 0 (x + 1))) :=
          measure_mono fun _ hy ↦ ⟨hy.2, lt_of_lt_of_le hy.1.2 (le_max_right _ _)⟩
      _ < ⊤ := by
          rw [besselMeasure1D_Ioo hα le_rfl (le_max_left _ _)]; exact ENNReal.ofReal_lt_top⟩⟩

/-- `besselMeasure1D α` is `σ`-finite for `-1 < α`. -/
theorem sigmaFinite_besselMeasure1D {α : ℝ} (hα : -1 < α) : SigmaFinite (besselMeasure1D α) :=
  have := isLocallyFiniteMeasure_besselMeasure1D hα; inferInstance

/-- `besselMeasure1DSub α` is locally finite on `PosHalfLine` for `-1 < α`. -/
theorem isLocallyFiniteMeasure_besselMeasure1DSub {α : ℝ} (hα : -1 < α) :
    IsLocallyFiniteMeasure (besselMeasure1DSub α) :=
  ⟨fun y ↦ ⟨Metric.ball y 1, Metric.ball_mem_nhds y zero_lt_one, by
    rw [besselMeasure1DSub_ball_eq, besselMeasure1D_ball_eq hα (mem_Ioi.mp y.prop) zero_lt_one]
    exact ENNReal.ofReal_lt_top⟩⟩

/-- `besselMeasure1DSub α` is `σ`-finite for `-1 < α`. -/
theorem sigmaFinite_besselMeasure1DSub {α : ℝ} (hα : -1 < α) :
    SigmaFinite (besselMeasure1DSub α) :=
  have := isLocallyFiniteMeasure_besselMeasure1DSub hα; inferInstance

/-- `besselMeasure1DSub α` assigns positive mass to every nonempty open set for `-1 < α`. -/
theorem isOpenPosMeasure_besselMeasure1DSub {α : ℝ} (hα : -1 < α) :
    Measure.IsOpenPosMeasure (besselMeasure1DSub α) := by
  refine ⟨fun U hU ⟨y, hy⟩ h0 ↦ ?_⟩
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU y hy
  have hball0 : besselMeasure1DSub α (Metric.ball y r) = 0 :=
    nonpos_iff_eq_zero.mp ((measure_mono hsub).trans h0.le)
  rw [besselMeasure1DSub_ball_eq, besselMeasure1D_ball_eq hα (mem_Ioi.mp y.prop) hr] at hball0
  exact (ENNReal.ofReal_pos.mpr (div_pos (sub_pos.mpr (Real.rpow_lt_rpow (le_max_left _ _)
    (max_lt (by linarith [mem_Ioi.mp y.prop]) (by linarith)) (by linarith)))
    (by linarith))).ne' hball0

/-- Multidimensional Bessel measure `dν_α(x) = ∏_{j=1}^N x_j^{α_j} dx_j` on `PosOrthant N`. -/
def besselMeasure {N : ℕ} (α : Fin N → ℝ) : Measure (PosOrthant N) :=
  (Measure.pi fun j ↦ besselMeasure1DSub (α j)).map (posOrthantMeasurableEquiv N)

/-- Definitional unfolding of `besselMeasure`. -/
theorem besselMeasure_def {N : ℕ} (α : Fin N → ℝ) :
    besselMeasure α =
      (Measure.pi fun j ↦ besselMeasure1DSub (α j)).map (posOrthantMeasurableEquiv N) := rfl

/-- Measure of a coordinate box under `besselMeasure α`. -/
theorem besselMeasure_box {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, -1 < α j)
    (s : Fin N → Set PosHalfLine) :
    besselMeasure α ((posOrthantMeasurableEquiv N) '' Set.univ.pi s) =
      ∏ j, besselMeasure1DSub (α j) (s j) := by
  have : ∀ j, SigmaFinite (besselMeasure1DSub (α j)) := fun j ↦
    sigmaFinite_besselMeasure1DSub (hα j)
  rw [besselMeasure_def, (posOrthantMeasurableEquiv N).map_apply _,
    Set.preimage_image_eq _ (posOrthantMeasurableEquiv N).injective, Measure.pi_pi]

/-- `besselMeasure α` is `σ`-finite when `∀ j, -1 < α j`. -/
theorem sigmaFinite_besselMeasure {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, -1 < α j) :
    SigmaFinite (besselMeasure α) := by
  have : ∀ j, SigmaFinite (besselMeasure1DSub (α j)) := fun j ↦
    sigmaFinite_besselMeasure1DSub (hα j)
  rw [besselMeasure_def]
  exact (posOrthantMeasurableEquiv N).measurableEmbedding.sigmaFinite_map

/-! ### 3. Ball Volume Comparability in 1D and `N` Dimensions -/

/-- Exact finiteness of 1D Bessel ball volumes for `-1 < α`, `0 < y`, `0 < r`. -/
theorem besselMeasure1D_ball_ne_top {α y r : ℝ} (hα : -1 < α) (hy : 0 < y) (hr : 0 < r) :
    besselMeasure1D α (Metric.ball y r) ≠ ⊤ := by
  rw [besselMeasure1D_ball_eq hα hy hr]; exact ENNReal.ofReal_ne_top

/-- Strict positivity of 1D Bessel ball volumes for `-1 < α`, `0 < y`, `0 < r`. -/
theorem besselMeasure1D_ball_pos {α y r : ℝ} (hα : -1 < α) (hy : 0 < y) (hr : 0 < r) :
    0 < besselMeasure1D α (Metric.ball y r) := by
  rw [besselMeasure1D_ball_eq hα hy hr, ENNReal.ofReal_pos]
  exact div_pos (sub_pos.mpr (Real.rpow_lt_rpow (le_max_left _ _)
    (max_lt (by linarith) (by linarith)) (by linarith))) (by linarith)

private theorem div_rpow_two (b α : ℝ) (hb : 0 < b) : (b / 2) ^ α = (2 : ℝ) ^ (-α) * b ^ α := by
  rw [div_eq_mul_inv, Real.mul_rpow hb.le (by positivity), Real.inv_rpow (by positivity),
    ← Real.rpow_neg (by positivity), mul_comm]

private theorem besselMeasure1D_ball_lower {α y r : ℝ} (hα : -1 < α) (hy : 0 < y) (hr : 0 < r) :
    min 1 ((2 : ℝ) ^ (-(α + 1))) * r * (y + r) ^ α ≤
      (besselMeasure1D α (Metric.ball y r)).toReal := by
  set a : ℝ := max 0 (y - r); set b : ℝ := y + r
  have ha0 : 0 ≤ a := le_max_left _ _; have hb0 : 0 < b := by positivity
  have hab : a ≤ b := max_le (by linarith) (by linarith)
  have hlen : r ≤ b - a := by rcases le_total 0 (y - r) with h | h <;> simp [a, b, h] <;> linarith
  have hexact : (besselMeasure1D α (Metric.ball y r)).toReal = ∫ x in a..b, x ^ α := by
    rw [besselMeasure1D_ball_eq hα hy hr, integral_rpow (Or.inl hα),
      ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr
        (Real.rpow_le_rpow ha0 hab (by linarith))) (by linarith))]
  rw [hexact]
  by_cases hα0 : α ≤ 0
  · have hle : ∫ x in Set.Ioo a b, b ^ α ≤ ∫ x in Set.Ioo a b, x ^ α :=
      setIntegral_mono_on (integrableOn_const (by simp))
        ((intervalIntegral.intervalIntegrable_rpow' hα).1.mono_set Ioo_subset_Ioc_self)
        measurableSet_Ioo fun x hx ↦
          Real.rpow_le_rpow_of_nonpos (ha0.trans_lt hx.1) hx.2.le hα0
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_const, smul_eq_mul] at hle
    exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le).trans
      (by simpa using hlen)) (by positivity)).trans hle
  · push Not at hα0; set m : ℝ := (a + b) / 2
    have h1 : 0 ≤ ∫ x in a..m, x ^ α := intervalIntegral.integral_nonneg (by dsimp [m]; linarith)
      fun _ hx ↦ Real.rpow_nonneg (ha0.trans hx.1) α
    have h2 : (b - m) * (b / 2) ^ α ≤ ∫ x in m..b, x ^ α := by
      simpa [intervalIntegral.integral_const] using intervalIntegral.integral_mono_on
        (by dsimp [m]; linarith) intervalIntegrable_const
        (intervalIntegral.intervalIntegrable_rpow' hα) fun _ hx ↦
          Real.rpow_le_rpow (by positivity) (by dsimp [m] at hx; linarith [hx.1]) hα0.le
    have hpow2 : (2 : ℝ) ^ (-(α + 1)) = (2 : ℝ)⁻¹ * (2 : ℝ) ^ (-α) := by
      rw [show -(α + 1) = (-1 : ℝ) + (-α) by ring, Real.rpow_add two_pos, Real.rpow_neg_one]
    calc min 1 ((2 : ℝ) ^ (-(α + 1))) * r * b ^ α
        ≤ (2 : ℝ) ^ (-(α + 1)) * r * b ^ α := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le) (by positivity)
      _ = (r / 2) * (b / 2) ^ α := by rw [hpow2, div_rpow_two b α hb0]; ring
      _ ≤ (b - m) * (b / 2) ^ α :=
          mul_le_mul_of_nonneg_right (by dsimp [m]; linarith) (by positivity)
      _ ≤ (∫ x in a..m, x ^ α) + ∫ x in m..b, x ^ α := h2.trans (le_add_of_nonneg_left h1)
      _ = ∫ x in a..b, x ^ α := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegral.intervalIntegrable_rpow' hα)
          (intervalIntegral.intervalIntegrable_rpow' hα)

private theorem besselMeasure1D_ball_upper {α y r : ℝ} (hα : -1 < α) (hy : 0 < y) (hr : 0 < r) :
    (besselMeasure1D α (Metric.ball y r)).toReal ≤ (4 / min 1 (α + 1)) * r * (y + r) ^ α := by
  set a : ℝ := max 0 (y - r); set b : ℝ := y + r
  have ha0 : 0 ≤ a := le_max_left _ _; have hb0 : 0 < b := by positivity
  have hab : a ≤ b := max_le (by linarith) (by linarith)
  have hlen : b - a ≤ 2 * r := by have := le_max_right (0 : ℝ) (y - r); dsimp [a, b]; linarith
  rw [besselMeasure1D_ball_eq hα hy hr, ENNReal.toReal_ofReal
    (div_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ha0 hab (by linarith))) (by linarith))]
  by_cases hα0 : 0 ≤ α
  · have hle : (b ^ (α + 1) - a ^ (α + 1)) / (α + 1) ≤ (b - a) * b ^ α := by
      simpa [intervalIntegral.integral_const, integral_rpow (Or.inl hα)] using
        intervalIntegral.integral_mono_on hab (intervalIntegral.intervalIntegrable_rpow' hα)
          intervalIntegrable_const fun _ hx ↦ Real.rpow_le_rpow (ha0.trans hx.1) hx.2 hα0
    calc _ ≤ (2 * r) * b ^ α := hle.trans (mul_le_mul_of_nonneg_right hlen (by positivity))
      _ ≤ (4 / min 1 (α + 1)) * r * b ^ α := by
          rw [min_eq_left (by linarith)]; nlinarith [Real.rpow_nonneg hb0.le α]
  · push Not at hα0; rw [min_eq_right (by linarith : α + 1 ≤ 1)]
    by_cases hy3 : y ≤ 3 * r
    · have hb_pow : b ^ (α + 1) = b * b ^ α := by rw [Real.rpow_add hb0, Real.rpow_one, mul_comm]
      calc (b ^ (α + 1) - a ^ (α + 1)) / (α + 1) ≤ (b / (α + 1)) * b ^ α := by
            rw [show (b / (α + 1)) * b ^ α = b ^ (α + 1) / (α + 1) by rw [hb_pow]; ring]
            exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg ha0 _)) (by linarith)
        _ ≤ (4 / (α + 1)) * r * b ^ α := by
            rw [show (4 / (α + 1)) * r = 4 * r / (α + 1) by ring]
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (by dsimp [b]; linarith) (by linarith)) (by positivity)
    · push Not at hy3
      have ha_gt : b / 2 < a := by have := le_max_right (0 : ℝ) (y - r); dsimp [a, b]; linarith
      have hle : (b ^ (α + 1) - a ^ (α + 1)) / (α + 1) ≤ (b - a) * (b / 2) ^ α := by
        simpa [intervalIntegral.integral_const, integral_rpow (Or.inl hα)] using
          intervalIntegral.integral_mono_on hab (intervalIntegral.intervalIntegrable_rpow' hα)
            intervalIntegrable_const fun _ hx ↦
              Real.rpow_le_rpow_of_nonpos (by positivity) (ha_gt.le.trans hx.1) hα0.le
      have h2le : (2 : ℝ) ^ (-α) ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by linarith : -α ≤ 1)
      have h4le : (4 : ℝ) ≤ 4 / (α + 1) := by rw [le_div_iff₀ (by linarith)]; linarith
      calc _ ≤ (2 * r) * (2 * b ^ α) := hle.trans (mul_le_mul hlen
            (by rw [div_rpow_two b α hb0]; exact mul_le_mul_of_nonneg_right h2le (by positivity))
            (by positivity) (by positivity))
        _ = 4 * r * b ^ α := by ring
        _ ≤ (4 / (α + 1)) * r * b ^ α := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h4le hr.le) (by positivity)

/-- **Two-sided 1D Bessel ball volume comparability** (`-1 < α`). -/
theorem besselMeasure1D_ball_volume_bounds {α : ℝ} (hα : -1 < α) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {y r : ℝ}, 0 < y → 0 < r →
        c₁ * r * (y + r) ^ α ≤ (besselMeasure1D α (Metric.ball y r)).toReal ∧
        (besselMeasure1D α (Metric.ball y r)).toReal ≤ c₂ * r * (y + r) ^ α :=
  ⟨min 1 ((2 : ℝ) ^ (-(α + 1))), 4 / min 1 (α + 1),
    lt_min zero_lt_one (Real.rpow_pos_of_pos two_pos _),
    div_pos (by norm_num) (lt_min zero_lt_one (by linarith)),
    fun hy hr ↦ ⟨besselMeasure1D_ball_lower hα hy hr, besselMeasure1D_ball_upper hα hy hr⟩⟩

private theorem ball_subset_box {N : ℕ} (y : PosOrthant N) (r : ℝ) :
    Metric.ball y r ⊆ (posOrthantMeasurableEquiv N) ''
      Set.univ.pi fun j ↦ Metric.ball ((posOrthantMeasurableEquiv N).symm y j) r := fun x hx ↦
  ⟨(posOrthantMeasurableEquiv N).symm x, fun j _ ↦ by
    rw [Metric.mem_ball, Subtype.dist_eq]
    exact ((Real.dist_eq _ _).trans_le (PiLp.norm_apply_le (x.val - y.val) j)).trans_lt
      ((dist_eq_norm x.val y.val) ▸ Metric.mem_ball.mp hx),
    (posOrthantMeasurableEquiv N).apply_symm_apply x⟩

private theorem box_subset_ball {N : ℕ} (hN : 0 < N) (y : PosOrthant N) {r : ℝ} (hr : 0 < r) :
    (posOrthantMeasurableEquiv N) ''
      Set.univ.pi (fun j ↦ Metric.ball ((posOrthantMeasurableEquiv N).symm y j) (r / Real.sqrt N))
        ⊆ Metric.ball y r := by
  rintro _ ⟨f, hf, rfl⟩
  rw [Metric.mem_ball]; change dist (posOrthantMeasurableEquiv N f).val y.val < r
  rw [EuclideanSpace.dist_eq]
  have hlt : ∑ j : Fin N, dist ((f j).val) (y.val j) ^ 2 < r ^ 2 :=
    (Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
      fun j _ ↦ pow_lt_pow_left₀
        (by simpa [Metric.mem_ball, Subtype.dist_eq] using hf j (mem_univ j))
        dist_nonneg (by norm_num)).trans_eq <| by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
        Real.sq_sqrt (Nat.cast_nonneg N)]; field_simp [Nat.cast_ne_zero.mpr hN.ne']
  simpa [Real.sqrt_sq hr.le] using Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hlt

/-- Every Euclidean ball in `PosOrthant N` has finite `besselMeasure α` volume. -/
theorem besselMeasure_ball_ne_top {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, -1 < α j)
    (y : PosOrthant N) {r : ℝ} (hr : 0 < r) : besselMeasure α (Metric.ball y r) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (measure_mono (ball_subset_box y r))
  rw [besselMeasure_box hα]
  exact ENNReal.prod_ne_top fun j _ ↦ by
    rw [besselMeasure1DSub_ball_eq]; exact besselMeasure1D_ball_ne_top (hα j) (y.prop j) hr

private theorem ball_zero_dim (y : PosOrthant 0) {r : ℝ} (hr : 0 < r) :
    Metric.ball y r = (posOrthantMeasurableEquiv 0) '' Set.univ.pi (fun _ ↦ Set.univ) := by
  ext x; exact ⟨fun _ ↦ ⟨(posOrthantMeasurableEquiv 0).symm x, by simp,
    (posOrthantMeasurableEquiv 0).apply_symm_apply x⟩,
    fun _ ↦ by simp [Metric.mem_ball, Subsingleton.elim x y, hr]⟩

/-- Every Euclidean ball of positive radius in `PosOrthant N` has strictly positive
`besselMeasure α` volume. -/
theorem besselMeasure_ball_pos {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, -1 < α j)
    (y : PosOrthant N) {r : ℝ} (hr : 0 < r) : 0 < besselMeasure α (Metric.ball y r) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [ball_zero_dim y hr, besselMeasure_box hα]; simp
  · refine lt_of_lt_of_le ?_ (measure_mono (box_subset_ball hN y hr))
    rw [besselMeasure_box hα, pos_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
      rw [besselMeasure1DSub_ball_eq]
      exact (besselMeasure1D_ball_pos (hα j) (y.prop j)
        (div_pos hr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)))).ne'

/-- `besselMeasure α` is locally finite on `PosOrthant N` when `∀ j, -1 < α j`. -/
theorem isLocallyFiniteMeasure_besselMeasure {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, -1 < α j) :
    IsLocallyFiniteMeasure (besselMeasure α) :=
  ⟨fun y ↦ ⟨Metric.ball y 1, Metric.ball_mem_nhds y zero_lt_one,
    (besselMeasure_ball_ne_top hα y zero_lt_one).lt_top⟩⟩

/-- `besselMeasure α` is open-positive on `PosOrthant N` when `∀ j, -1 < α j`. -/
theorem isOpenPosMeasure_besselMeasure {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, -1 < α j) :
    Measure.IsOpenPosMeasure (besselMeasure α) :=
  ⟨fun _ hU ⟨y, hy⟩ h0 ↦ let ⟨_, hr, hsub⟩ := Metric.isOpen_iff.mp hU y hy
    (besselMeasure_ball_pos hα y hr).ne' (nonpos_iff_eq_zero.mp ((measure_mono hsub).trans h0.le))⟩

/-- Product monotonicity on `Finset` for nonnegative real-valued functions. -/
theorem finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun _ hi ↦ hf _ (Finset.mem_insert_of_mem hi))
        (fun _ hi ↦ hfg _ (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun _ hi ↦ hf _ (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- **Two-sided `N`-dimensional Bessel ball volume comparability** (`∀ j, -1 < α j`). -/
theorem besselMeasure_ball_volume_bounds {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, -1 < α j) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (y : PosOrthant N) {r : ℝ}, 0 < r →
        c₁ * (∏ j, r * (y.val j + r) ^ (α j)) ≤ (besselMeasure α (Metric.ball y r)).toReal ∧
        (besselMeasure α (Metric.ball y r)).toReal ≤ c₂ * (∏ j, r * (y.val j + r) ^ (α j)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun y r hr ↦ by
      rw [ball_zero_dim y hr, besselMeasure_box hα]; simp⟩
  · set s : ℝ := Real.sqrt (N : ℝ)
    have hs1 : 1 ≤ s := by simpa [s] using Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hN : (1 : ℝ) ≤ N)
    have hs0 : 0 < s := zero_lt_one.trans_le hs1
    let cLow (j : Fin N) : ℝ := min 1 ((2 : ℝ) ^ (-(α j + 1))) * s⁻¹ * s ^ (-max 0 (α j))
    let cHigh (j : Fin N) : ℝ := 4 / min 1 (α j + 1)
    have hcL (j : Fin N) : 0 < cLow j :=
      mul_pos (mul_pos (lt_min zero_lt_one (Real.rpow_pos_of_pos two_pos _)) (inv_pos.mpr hs0))
        (Real.rpow_pos_of_pos hs0 _)
    have hcH (j : Fin N) : 0 < cHigh j :=
      div_pos (by norm_num) (lt_min zero_lt_one (by linarith [hα j]))
    refine ⟨∏ j, cLow j, ∏ j, cHigh j, Finset.prod_pos fun j _ ↦ hcL j,
      Finset.prod_pos fun j _ ↦ hcH j, fun y r hr ↦ ⟨?_, ?_⟩⟩
    · have htoReal := ENNReal.toReal_mono (besselMeasure_ball_ne_top hα y hr)
        (measure_mono (μ := besselMeasure α) (box_subset_ball hN y hr))
      rw [besselMeasure_box hα, ENNReal.toReal_prod] at htoReal
      refine le_trans ?_ htoReal; rw [← Finset.prod_mul_distrib]
      refine finset_prod_le_prod_of_nonneg Finset.univ
        (fun j _ ↦ mul_nonneg (hcL j).le
          (mul_nonneg hr.le (Real.rpow_nonneg (add_pos (y.prop j) hr).le _))) fun j _ ↦ ?_
      rw [besselMeasure1DSub_ball_eq]
      have hyr0 : 0 < y.val j + r := add_pos (y.prop j) hr
      have hpow_cmp : s ^ (-max 0 (α j)) * (y.val j + r) ^ (α j) ≤ (y.val j + r / s) ^ (α j) := by
        by_cases hαj : 0 ≤ α j
        · rw [max_eq_right hαj]
          calc s ^ (-α j) * (y.val j + r) ^ (α j) = ((y.val j + r) / s) ^ (α j) := by
                rw [div_eq_mul_inv, Real.mul_rpow hyr0.le (by positivity),
                  Real.inv_rpow hs0.le, ← Real.rpow_neg hs0.le, mul_comm]
            _ ≤ (y.val j + r / s) ^ (α j) := Real.rpow_le_rpow (by positivity)
                (by rw [add_div]; linarith [div_le_self (y.prop j).le hs1]) hαj
        · push Not at hαj; rw [max_eq_left hαj.le, neg_zero, Real.rpow_zero, one_mul]
          exact Real.rpow_le_rpow_of_nonpos (add_pos (y.prop j) (div_pos hr hs0))
            (by linarith [div_le_self hr.le hs1]) hαj.le
      calc cLow j * (r * (y.val j + r) ^ (α j))
          = min 1 ((2 : ℝ) ^ (-(α j + 1))) * (r / s) *
              (s ^ (-max 0 (α j)) * (y.val j + r) ^ (α j)) := by dsimp [cLow]; ring
        _ ≤ min 1 ((2 : ℝ) ^ (-(α j + 1))) * (r / s) * (y.val j + r / s) ^ (α j) :=
            mul_le_mul_of_nonneg_left hpow_cmp (mul_nonneg
              (le_min zero_le_one (Real.rpow_nonneg two_pos.le _)) (by positivity))
        _ ≤ _ := besselMeasure1D_ball_lower (hα j) (y.prop j) (div_pos hr hs0)
    · have hbox_fin : besselMeasure α ((posOrthantMeasurableEquiv N) ''
          Set.univ.pi fun j ↦ Metric.ball ((posOrthantMeasurableEquiv N).symm y j) r) ≠ ⊤ := by
        rw [besselMeasure_box hα]
        exact ENNReal.prod_ne_top fun j _ ↦ by
          rw [besselMeasure1DSub_ball_eq]; exact besselMeasure1D_ball_ne_top (hα j) (y.prop j) hr
      have htoReal := ENNReal.toReal_mono hbox_fin
        (measure_mono (μ := besselMeasure α) (ball_subset_box y r))
      rw [besselMeasure_box hα, ENNReal.toReal_prod] at htoReal
      refine htoReal.trans ?_; rw [← Finset.prod_mul_distrib]
      exact finset_prod_le_prod_of_nonneg Finset.univ (fun _ _ ↦ ENNReal.toReal_nonneg) fun j _ ↦ by
        rw [besselMeasure1DSub_ball_eq]
        simpa [cHigh, mul_assoc] using besselMeasure1D_ball_upper (hα j) (y.prop j) hr

/-! ### 4. Homogeneous Dimension, Polynomial Doubling `(D)`, and Optimality -/

/-- Sharp homogeneous dimension `d(α) = ∑ j, max 1 (α j + 1)`. -/
def besselDim {N : ℕ} (α : Fin N → ℝ) : ℝ := ∑ j : Fin N, max 1 (α j + 1)

/-- Definitional unfolding of `besselDim`. -/
theorem besselDim_def {N : ℕ} (α : Fin N → ℝ) :
    besselDim α = ∑ j : Fin N, max 1 (α j + 1) := rfl

/-- `besselDim α` is nonnegative. -/
theorem besselDim_nonneg {N : ℕ} (α : Fin N → ℝ) : 0 ≤ besselDim α :=
  Finset.sum_nonneg fun _ _ ↦ zero_le_one.trans (le_max_left _ _)

/-- `(N : ℝ) ≤ besselDim α`. -/
theorem natCast_le_besselDim {N : ℕ} (α : Fin N → ℝ) : (N : ℝ) ≤ besselDim α := by
  rw [besselDim_def]
  exact (show (N : ℝ) = ∑ _j : Fin N, (1 : ℝ) by simp).trans_le
    (Finset.sum_le_sum fun _ _ ↦ le_max_left _ _)

/-- `0 < besselDim α` whenever `0 < N`. -/
theorem besselDim_pos {N : ℕ} (hN : 0 < N) (α : Fin N → ℝ) : 0 < besselDim α :=
  (Nat.cast_pos.mpr hN).trans_le (natCast_le_besselDim α)

@[simp] theorem besselDim_zero {N : ℕ} : besselDim (fun _ : Fin N ↦ (0 : ℝ)) = (N : ℝ) := by
  simp [besselDim_def]

/-- **Polynomial doubling `(D)` with optimal exponent `besselDim α`**. -/
theorem besselMeasure_ball_mul_le {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, -1 < α j) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : PosOrthant N) {r lam : ℝ}, 0 < r → 1 ≤ lam →
      besselMeasure α (Metric.ball y (lam * r)) ≤
        ENNReal.ofReal (C * lam ^ besselDim α) * besselMeasure α (Metric.ball y r) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hcmp⟩ := besselMeasure_ball_volume_bounds hα
  refine ⟨c₂ / c₁, div_pos hc₂ hc₁, fun y r lam hr hlam ↦ ?_⟩
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam
  have hprod : ∏ j : Fin N, (lam * r) * (y.val j + lam * r) ^ (α j) ≤
      lam ^ besselDim α * ∏ j : Fin N, r * (y.val j + r) ^ (α j) := by
    rw [besselDim_def, Real.rpow_sum_of_pos hlam0, ← Finset.prod_mul_distrib]
    refine finset_prod_le_prod_of_nonneg Finset.univ (fun j _ ↦ mul_nonneg (mul_pos hlam0 hr).le
      (Real.rpow_nonneg (add_pos (y.prop j) (mul_pos hlam0 hr)).le _)) fun j _ ↦ ?_
    by_cases hαj : 0 ≤ α j
    · rw [max_eq_right (by linarith : (1 : ℝ) ≤ α j + 1), Real.rpow_add hlam0, Real.rpow_one]
      calc (lam * r) * (y.val j + lam * r) ^ (α j)
          ≤ (lam * r) * (lam * (y.val j + r)) ^ (α j) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (add_pos (y.prop j) (mul_pos hlam0 hr)).le
              (by nlinarith [y.prop j]) hαj) (by positivity)
        _ = (lam ^ (α j) * lam) * (r * (y.val j + r) ^ (α j)) := by
            rw [Real.mul_rpow hlam0.le (add_pos (y.prop j) hr).le]; ring
    · push Not at hαj; rw [max_eq_left (by linarith : α j + 1 ≤ 1), Real.rpow_one, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (add_pos (y.prop j) hr)
        (by nlinarith) hαj.le) (mul_pos hlam0 hr).le
  have hreal : (besselMeasure α (Metric.ball y (lam * r))).toReal ≤
      (c₂ / c₁ * lam ^ besselDim α) * (besselMeasure α (Metric.ball y r)).toReal :=
    calc _ ≤ c₂ * (lam ^ besselDim α * ∏ j, r * (y.val j + r) ^ (α j)) :=
          (hcmp y (mul_pos hlam0 hr)).2.trans (mul_le_mul_of_nonneg_left hprod hc₂.le)
      _ = (c₂ / c₁ * lam ^ besselDim α) * (c₁ * ∏ j, r * (y.val j + r) ^ (α j)) := by
          field_simp [hc₁.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (hcmp y hr).1 (by positivity)
  rw [← ENNReal.ofReal_toReal (besselMeasure_ball_ne_top hα y (mul_pos hlam0 hr)),
    ← ENNReal.ofReal_toReal (besselMeasure_ball_ne_top hα y hr),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Bridge to `MeasureTheory.IsDoublingMeasureWith`. -/
theorem besselMeasure_isDoublingMeasureWith {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, -1 < α j) :
    ∃ K : ℝ≥0, IsDoublingMeasureWith K (besselMeasure α) := by
  obtain ⟨C, hC, hdoub⟩ := besselMeasure_ball_mul_le hα
  let K : ℝ≥0 := ⟨C * (2 : ℝ) ^ besselDim α, by positivity⟩
  exact ⟨K ^ 2, isDoublingMeasureWith_of_ball_two_mul_le fun y r hr ↦ by
    have h := hdoub y hr (by norm_num : (1 : ℝ) ≤ 2)
    rwa [ENNReal.ofReal_eq_coe_nnreal (by positivity)] at h⟩

/-- `besselMeasure α` is globally doubling (`MeasureTheory.IsDoublingMeasure`). -/
theorem besselMeasure_isDoublingMeasure {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, -1 < α j) :
    IsDoublingMeasure (besselMeasure α) :=
  let ⟨_, hK⟩ := besselMeasure_isDoublingMeasureWith hα; hK.isDoublingMeasure

/-- **Optimality of `besselDim α`**: for `∀ j, -1 < α j` and any `d' < besselDim α`,
polynomial doubling with exponent `d'` fails for every constant `C > 0`. -/
theorem not_besselMeasure_ball_mul_le_of_lt_besselDim {N : ℕ} {α : Fin N → ℝ}
    (hα : ∀ j, -1 < α j) {d' : ℝ} (hd' : d' < besselDim α) {C : ℝ} (hC : 0 < C) :
    ¬ (∀ (y : PosOrthant N) {r lam : ℝ}, 0 < r → 1 ≤ lam →
        besselMeasure α (Metric.ball y (lam * r)) ≤
          ENNReal.ofReal (C * lam ^ d') * besselMeasure α (Metric.ball y r)) := by
  intro hbad
  obtain ⟨c₁, c₂, hc₁, hc₂, hcmp⟩ := besselMeasure_ball_volume_bounds hα
  let c0 : ℝ := (c₁ / c₂) * ∏ j : Fin N, (2 : ℝ) ^ (-|α j|)
  have hc0 : 0 < c0 := mul_pos (div_pos hc₁ hc₂)
    (Finset.prod_pos fun _ _ ↦ Real.rpow_pos_of_pos two_pos _)
  obtain ⟨lam, hgt, hlam_ge⟩ := ((tendsto_rpow_atTop (sub_pos.mpr hd')).eventually
    (eventually_gt_atTop (C / c0)) |>.and (eventually_ge_atTop (1 : ℝ))).exists
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam_ge
  let y : PosOrthant N := posOrthantMeasurableEquiv N fun j ↦
    ⟨if 0 ≤ α j then 1 else lam, by
      change 0 < (if 0 ≤ α j then 1 else lam); split_ifs
      · exact zero_lt_one
      · exact hlam0⟩
  have htoReal : (besselMeasure α (Metric.ball y lam)).toReal ≤
      (C * lam ^ d') * (besselMeasure α (Metric.ball y 1)).toReal := by
    have hstep := hbad y zero_lt_one hlam_ge; rw [mul_one] at hstep
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (besselMeasure_ball_ne_top hα y zero_lt_one)) hstep
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
  have hratio : (∏ j : Fin N, (2 : ℝ) ^ (-|α j|)) * lam ^ besselDim α *
      (∏ j : Fin N, (y.val j + 1) ^ (α j)) ≤ ∏ j : Fin N, lam * (y.val j + lam) ^ (α j) := by
    rw [besselDim_def, Real.rpow_sum_of_pos hlam0, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine finset_prod_le_prod_of_nonneg Finset.univ (fun j _ ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg two_pos.le _) (Real.rpow_nonneg hlam0.le _))
        (Real.rpow_nonneg (add_pos (y.prop j) zero_lt_one).le _)) fun j _ ↦ ?_
    have hyval : y.val j = if 0 ≤ α j then 1 else lam := rfl
    by_cases hαj : 0 ≤ α j
    · rw [hyval, ite_eq_left hαj, abs_of_nonneg hαj,
        max_eq_right (by linarith : (1 : ℝ) ≤ α j + 1),
        show (1 + 1 : ℝ) = 2 by norm_num, Real.rpow_add hlam0, Real.rpow_one]
      have h2 : (2 : ℝ) ^ (-α j) * (2 : ℝ) ^ (α j) = 1 := by
        rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
      calc (2 : ℝ) ^ (-α j) * (lam ^ (α j) * lam) * (2 : ℝ) ^ (α j)
          = lam * lam ^ (α j) := by linear_combination lam * lam ^ (α j) * h2
        _ ≤ lam * (1 + lam) ^ (α j) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlam0.le (by linarith) hαj) hlam0.le
    · push Not at hαj
      rw [hyval, ite_eq_right (not_le.mpr hαj), abs_of_neg hαj, neg_neg,
        max_eq_left (by linarith : α j + 1 ≤ 1), Real.rpow_one]
      have hpow : (2 : ℝ) ^ (α j) * (lam + 1) ^ (α j) ≤ (lam + lam) ^ (α j) := by
        rw [← Real.mul_rpow two_pos.le (by positivity)]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hαj.le
      nlinarith [mul_le_mul_of_nonneg_left hpow hlam0.le]
  have hPpos : 0 < ∏ j : Fin N, (y.val j + 1) ^ (α j) :=
    Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (add_pos (y.prop j) zero_lt_one) _
  have hineq : c0 * lam ^ besselDim α ≤ C * lam ^ d' := by
    refine le_of_mul_le_mul_right ?_ (mul_pos hc₂ hPpos)
    calc c0 * lam ^ besselDim α * (c₂ * ∏ j : Fin N, (y.val j + 1) ^ (α j))
        = c₁ * ((∏ j : Fin N, (2 : ℝ) ^ (-|α j|)) * lam ^ besselDim α *
            ∏ j : Fin N, (y.val j + 1) ^ (α j)) := by dsimp [c0]; field_simp [hc₂.ne']
      _ ≤ c₁ * ∏ j : Fin N, lam * (y.val j + lam) ^ (α j) := mul_le_mul_of_nonneg_left hratio hc₁.le
      _ ≤ (C * lam ^ d') * (besselMeasure α (Metric.ball y 1)).toReal :=
          (hcmp y hlam0).1.trans htoReal
      _ ≤ (C * lam ^ d') * (c₂ * ∏ j : Fin N, (y.val j + 1) ^ (α j)) := by
          simpa using mul_le_mul_of_nonneg_left (hcmp y zero_lt_one).2 (by positivity)
  have hpow_div : lam ^ (besselDim α - d') ≤ C / c0 := by
    rw [le_div_iff₀ hc0, Real.rpow_sub hlam0, div_mul_eq_mul_div,
      div_le_iff₀ (Real.rpow_pos_of_pos hlam0 d')]; linarith
  exact absurd hpow_div (not_le.mpr hgt)

/-- **Polynomial volume doubling `(D)`** in canonical `IsPolyDoublingMeasure` form for
`besselMeasure α` (`0 < N`, `∀ j, -1 < α j`) with optimal homogeneous dimension `besselDim α`. -/
theorem isPolyDoublingMeasure_besselMeasure {N : ℕ} (hN : 0 < N) {α : Fin N → ℝ}
    (hα : ∀ j, -1 < α j) :
    ∃ C : ℝ, IsPolyDoublingMeasure (besselMeasure α) (besselDim α) C := by
  obtain ⟨C, hC, hdoub⟩ := besselMeasure_ball_mul_le hα
  exact ⟨C, besselDim_pos hN α, hC, fun y r hr γ hγ ↦ hdoub y hr hγ⟩

/-- **Sharpness of `besselDim α` for `IsPolyDoublingMeasure`**: for `∀ j, -1 < α j` and any
`d' < besselDim α`, `besselMeasure α` does not satisfy `IsPolyDoublingMeasure _ d' C`. -/
theorem not_isPolyDoublingMeasure_besselMeasure_of_lt_besselDim {N : ℕ} {α : Fin N → ℝ}
    (hα : ∀ j, -1 < α j) {d' C : ℝ} (hd' : d' < besselDim α) :
    ¬ IsPolyDoublingMeasure (besselMeasure α) d' C := fun h ↦
  not_besselMeasure_ball_mul_le_of_lt_besselDim hα hd' h.const_pos
    fun y _ _ hr hγ ↦ h.measure_ball_mul_le y hr hγ

end MeasureTheory
