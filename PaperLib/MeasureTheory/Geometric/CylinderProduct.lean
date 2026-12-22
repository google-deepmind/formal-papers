/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Euclidean.Volume.Measure

import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Function.Coarea.Eilenberg

/-!
# Cylinder Product Hausdorff Measure Lower Bounds and Planar 1D Hausdorff Formulas

This file develops two foundational geometric measure theory tools for Hausdorff measures:

1. **Cylinder product lower bounds via Eilenberg's inequality**: for any extended metric Borel space
   `X`, any real exponent `s`, any subset `E ⊆ X` (with no measurability hypothesis on `E`), and any
   Lebesgue null-measurable set `T ⊆ ℝ`, applying Eilenberg's inequality
   (`LipschitzOnWith.exists_measurable_hausdorffMeasure_inter_preimage_le`) to the 1-Lipschitz
   second coordinate projection on `WithLp 2 (X × ℝ)` yields
   `volume T * μH[s] E ≤ 2 * μH[s + 1] (WithLp.toLp 2 '' (E ×ˢ T))`,
   with specializations to intervals `Icc a b`, `Ioo a b`, `[-1, 1]`, `(-1, 1)`,
   Euclidean-normalized Hausdorff measures `μHE[d]`, and Euclidean cylinders in
   `EuclideanSpace ℝ (Fin (n + 1))` via `MeasureTheory.euclideanSnocEquiv`.
2. **One-dimensional Hausdorff measure of circles and axis-aligned segments in `ℝ²`**: combining
   `TauCeti.euclideanHausdorffMeasure_sphere` with `Measure.euclideanHausdorffMeasure_one` gives
   `μH[1] (Metric.sphere c r) = ENNReal.ofReal (2 * Real.pi * r)` in `EuclideanSpace ℝ (Fin 2)`,
   and isometric parametrization of vertical and horizontal lines yields `μH[1]` of arbitrary
   subsets and open/closed axis-aligned segments.

## Main declarations

* `MeasureTheory.isometry_toLp_pair_left`: fixing the second coordinate `t` embeds `X` isometrically
  into `WithLp 2 (X × Y)`.
* `MeasureTheory.lipschitzWith_one_ofLp_snd`: the second projection from `WithLp 2 (X × Y)` to `Y`
  is `1`-Lipschitz.
* `MeasureTheory.volume_mul_hausdorffMeasure_le_two_mul_hausdorffMeasure_prod`: general scaled
  cylinder lower bound `volume T * μH[s] E ≤ 2 * μH[s + 1] (WithLp.toLp 2 '' (E ×ˢ T))`.
* `MeasureTheory.volume_div_two_mul_hausdorffMeasure_le_hausdorffMeasure_prod`: divided form
  `(volume T / 2) * μH[s] E ≤ μH[s + 1] (WithLp.toLp 2 '' (E ×ˢ T))`.
* `MeasureTheory.ofReal_sub_mul_hausdorffMeasure_le_two_mul_hausdorffMeasure_prod_Icc`,
  `MeasureTheory.ofReal_sub_mul_hausdorffMeasure_le_two_mul_hausdorffMeasure_prod_Ioo`,
  `MeasureTheory.ofReal_sub_div_two_mul_hausdorffMeasure_le_hausdorffMeasure_prod_Icc`,
  `MeasureTheory.ofReal_sub_div_two_mul_hausdorffMeasure_le_hausdorffMeasure_prod_Ioo`:
  interval cylinder product lower bounds.
* `MeasureTheory.hausdorffMeasure_le_hausdorffMeasure_prod_Icc_neg_one_one`,
  `MeasureTheory.hausdorffMeasure_le_hausdorffMeasure_prod_Ioo_neg_one_one`: unit-half-height
  cylinder bounds `μH[s] E ≤ μH[s + 1] (WithLp.toLp 2 '' (E ×ˢ I))` for `I = [-1, 1]` or `(-1, 1)`.
* `MeasureTheory.volume_ball_mul_volume_mul_euclideanHausdorffMeasure_le_prod`: normalized
  Euclidean Hausdorff measure (`μHE[d]`) cylinder product lower bound.
* `MeasureTheory.euclideanSnocEquiv`: canonical linear isometry equivalence
  `WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))`.
* `MeasureTheory.hausdorffMeasure_le_hausdorffMeasure_cylinder_snoc`: Euclidean coordinate-snoc
  cylinder lower bound `μH[s] E ≤ μH[s + 1] {p | init p ∈ E ∧ p (last n) ∈ [-1, 1]}`.
* `MeasureTheory.hausdorffMeasure_one_sphere_euclideanTwo`: 1D Hausdorff measure of circles in
  `EuclideanSpace ℝ (Fin 2)`.
* `MeasureTheory.hausdorffMeasure_one_verticalLine_set`,
  `MeasureTheory.hausdorffMeasure_one_horizontalLine_set`,
  `MeasureTheory.hausdorffMeasure_one_verticalSegment_Ioo`,
  `MeasureTheory.hausdorffMeasure_one_verticalSegment_Icc`,
  `MeasureTheory.hausdorffMeasure_one_horizontalSegment_Ioo`,
  `MeasureTheory.hausdorffMeasure_one_horizontalSegment_Icc`: 1D Hausdorff measure of vertical and
  horizontal subsets and segments in `EuclideanSpace ℝ (Fin 2)`.

## References

* Shaghayegh Fazliani, *Hausdorff measure bound for the nodal sets of Neumann Laplace
  eigenfunctions*, arXiv:2311.09686 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Metric Set Module
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Metric Geometry of `L²` Product Slices and Projections -/

section ProductMetric

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- Fixing the second coordinate `t` yields an isometric embedding of `X` into
`WithLp 2 (X × Y)`. -/
theorem isometry_toLp_pair_left (t : Y) :
    Isometry (fun x : X ↦ WithLp.toLp 2 (x, t)) := by
  intro x₁ x₂
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [WithLp.prod_edist_eq_add h2]
  change (edist x₁ x₂ ^ (2 : ℝ≥0∞).toReal + edist t t ^ (2 : ℝ≥0∞).toReal) ^
      (1 / (2 : ℝ≥0∞).toReal) = edist x₁ x₂
  simp only [edist_self, ENNReal.toReal_ofNat,
    ENNReal.zero_rpow_of_pos (show (0 : ℝ) < 2 by norm_num), add_zero]
  rw [← ENNReal.rpow_mul]
  norm_num

/-- The second coordinate projection `WithLp 2 (X × Y) → Y` is `1`-Lipschitz. -/
theorem lipschitzWith_one_ofLp_snd :
    LipschitzWith 1 (fun p : WithLp 2 (X × Y) ↦ (WithLp.ofLp p).2) := by
  intro p q
  change edist p.snd q.snd ≤ (1 : ℝ≥0) * edist p q
  simpa only [ENNReal.coe_one, one_mul] using WithLp.edist_snd_le p q

end ProductMetric

/-! ### General Cylinder Product Hausdorff Measure Lower Bounds -/

section CylinderProduct

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Any isometry preserves `μH[s]` of every subset for all real exponents `s`
(including `s < 0`). -/
private lemma hausdorffMeasure_image_of_isometry {Y : Type*} [EMetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {f : X → Y} (hf : Isometry f) (s : ℝ) (E : Set X) :
    μH[s] (f '' E) = μH[s] E := by
  rcases le_or_gt 0 s with hs | hs
  · exact hf.hausdorffMeasure_image (Or.inl hs) E
  · rcases E.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hE0 : μH[0] E ≠ 0 := by
        have hpos : (0 : ℝ≥0∞) < μH[0] E :=
          zero_lt_one.trans_le <| (Measure.hausdorffMeasure_zero_singleton x).symm.le.trans <|
            measure_mono (singleton_subset_iff.2 hx)
        exact hpos.ne'
      have hfE0 : μH[0] (f '' E) ≠ 0 := by
        have hpos : (0 : ℝ≥0∞) < μH[0] (f '' E) :=
          zero_lt_one.trans_le <|
            (Measure.hausdorffMeasure_zero_singleton (f x)).symm.le.trans <|
            measure_mono (singleton_subset_iff.2 ⟨x, hx, rfl⟩)
        exact hpos.ne'
      have hEtop : μH[s] E = ∞ := (Measure.hausdorffMeasure_zero_or_top hs E).resolve_left hE0
      have hfEtop : μH[s] (f '' E) = ∞ :=
        (Measure.hausdorffMeasure_zero_or_top hs (f '' E)).resolve_left hfE0
      rw [hEtop, hfEtop]

/-- **General cylinder product Hausdorff measure lower bound.** For any extended metric Borel space
`X`, any real exponent `s`, any subset `E ⊆ X` (not assumed measurable), and any Lebesgue
null-measurable set `T ⊆ ℝ`, Eilenberg's inequality gives
`volume T * μH[s] E ≤ 2 * μH[s + 1] (WithLp.toLp 2 '' (E ×ˢ T))`. -/
theorem volume_mul_hausdorffMeasure_le_two_mul_hausdorffMeasure_prod
    (s : ℝ) (E : Set X) {T : Set ℝ} (hT : NullMeasurableSet T volume) :
    volume T * μH[s] E ≤ 2 * μH[s + 1] (WithLp.toLp 2 '' (E ×ˢ T)) := by
  set A : Set (WithLp 2 (X × ℝ)) := WithLp.toLp 2 '' (E ×ˢ T)
  set π : WithLp 2 (X × ℝ) → ℝ := fun p ↦ (WithLp.ofLp p).2
  have hπ : LipschitzOnWith 1 π A := lipschitzWith_one_ofLp_snd.lipschitzOnWith
  obtain ⟨G, hGm, hle, hint⟩ :=
    hπ.exists_measurable_hausdorffMeasure_inter_preimage_le (t := s) volume
  have hball : volume (ball (0 : ℝ) 1) = 2 := by
    rw [Real.ball_eq_Ioo, Real.volume_Ioo]
    norm_num
  have hint' : ∫⁻ t, G t ∂volume ≤ 2 * μH[s + 1] A := by
    simpa [Module.finrank_self, hball, add_comm] using hint
  have hslice : ∀ t ∈ T, μH[s] E ≤ G t := by
    intro t ht
    have hEq : A ∩ π ⁻¹' {t} = (fun x : X ↦ WithLp.toLp 2 (x, t)) '' E := by
      ext p
      constructor
      · rintro ⟨⟨⟨x, u⟩, ⟨hxE, _⟩, rfl⟩, hpt⟩
        have hut : u = t := by simpa [π] using hpt
        exact ⟨x, hxE, by rw [hut]⟩
      · rintro ⟨x, hxE, rfl⟩
        exact ⟨⟨(x, t), ⟨hxE, ht⟩, rfl⟩, by simp [π]⟩
    calc
      μH[s] E = μH[s] ((fun x : X ↦ WithLp.toLp 2 (x, t)) '' E) :=
        (hausdorffMeasure_image_of_isometry (isometry_toLp_pair_left t) s E).symm
      _ = μH[s] (A ∩ π ⁻¹' {t}) := by rw [hEq]
      _ ≤ G t := hle t
  have hind : ∀ t : ℝ, T.indicator (fun _ ↦ μH[s] E) t ≤ G t := by
    intro t
    by_cases ht : t ∈ T
    · simp only [indicator_of_mem ht]
      exact hslice t ht
    · simp [indicator_of_notMem ht]
  calc
    volume T * μH[s] E = μH[s] E * volume T := mul_comm _ _
    _ = ∫⁻ t, T.indicator (fun _ ↦ μH[s] E) t ∂volume := by
      rw [lintegral_indicator_const₀ hT]
    _ ≤ ∫⁻ t, G t ∂volume := lintegral_mono hind
    _ ≤ 2 * μH[s + 1] A := hint'

/-- Divided form of the general cylinder product Hausdorff measure lower bound:
`(volume T / 2) * μH[s] E ≤ μH[s + 1] (WithLp.toLp 2 '' (E ×ˢ T))`. -/
theorem volume_div_two_mul_hausdorffMeasure_le_hausdorffMeasure_prod
    (s : ℝ) (E : Set X) {T : Set ℝ} (hT : NullMeasurableSet T volume) :
    (volume T / 2) * μH[s] E ≤ μH[s + 1] (WithLp.toLp 2 '' (E ×ˢ T)) := by
  rw [ENNReal.div_eq_inv_mul, mul_assoc, ENNReal.inv_mul_le_iff (by norm_num) (by norm_num)]
  exact volume_mul_hausdorffMeasure_le_two_mul_hausdorffMeasure_prod s E hT

/-- Scaled closed-interval cylinder product Hausdorff measure lower bound. -/
theorem ofReal_sub_mul_hausdorffMeasure_le_two_mul_hausdorffMeasure_prod_Icc
    (s : ℝ) (E : Set X) (a b : ℝ) :
    ENNReal.ofReal (b - a) * μH[s] E ≤ 2 * μH[s + 1] (WithLp.toLp 2 '' (E ×ˢ Set.Icc a b)) := by
  simpa only [Real.volume_Icc] using
    volume_mul_hausdorffMeasure_le_two_mul_hausdorffMeasure_prod s E
      measurableSet_Icc.nullMeasurableSet

/-- Scaled open-interval cylinder product Hausdorff measure lower bound. -/
theorem ofReal_sub_mul_hausdorffMeasure_le_two_mul_hausdorffMeasure_prod_Ioo
    (s : ℝ) (E : Set X) (a b : ℝ) :
    ENNReal.ofReal (b - a) * μH[s] E ≤ 2 * μH[s + 1] (WithLp.toLp 2 '' (E ×ˢ Set.Ioo a b)) := by
  simpa only [Real.volume_Ioo] using
    volume_mul_hausdorffMeasure_le_two_mul_hausdorffMeasure_prod s E
      measurableSet_Ioo.nullMeasurableSet

/-- Divided closed-interval cylinder product Hausdorff measure lower bound. -/
theorem ofReal_sub_div_two_mul_hausdorffMeasure_le_hausdorffMeasure_prod_Icc
    (s : ℝ) (E : Set X) (a b : ℝ) :
    (ENNReal.ofReal (b - a) / 2) * μH[s] E ≤ μH[s + 1] (WithLp.toLp 2 '' (E ×ˢ Set.Icc a b)) := by
  simpa only [Real.volume_Icc] using
    volume_div_two_mul_hausdorffMeasure_le_hausdorffMeasure_prod s E
      measurableSet_Icc.nullMeasurableSet

/-- Divided open-interval cylinder product Hausdorff measure lower bound. -/
theorem ofReal_sub_div_two_mul_hausdorffMeasure_le_hausdorffMeasure_prod_Ioo
    (s : ℝ) (E : Set X) (a b : ℝ) :
    (ENNReal.ofReal (b - a) / 2) * μH[s] E ≤ μH[s + 1] (WithLp.toLp 2 '' (E ×ˢ Set.Ioo a b)) := by
  simpa only [Real.volume_Ioo] using
    volume_div_two_mul_hausdorffMeasure_le_hausdorffMeasure_prod s E
      measurableSet_Ioo.nullMeasurableSet

/-- Unit-half-height closed cylinder lower bound:
`μH[s] E ≤ μH[s + 1] (WithLp.toLp 2 '' (E ×ˢ Set.Icc (-1) 1))`. -/
theorem hausdorffMeasure_le_hausdorffMeasure_prod_Icc_neg_one_one (s : ℝ) (E : Set X) :
    μH[s] E ≤ μH[s + 1] (WithLp.toLp 2 '' (E ×ˢ Set.Icc (-1 : ℝ) 1)) := by
  have h := ofReal_sub_div_two_mul_hausdorffMeasure_le_hausdorffMeasure_prod_Icc s E (-1) 1
  have h2 : ENNReal.ofReal ((1 : ℝ) - (-1)) / 2 = 1 := by
    rw [show (1 : ℝ) - (-1) = 2 by norm_num, ENNReal.ofReal_ofNat]
    exact ENNReal.div_self (by norm_num) (by norm_num)
  simpa only [h2, one_mul] using h

/-- Unit-half-height open cylinder lower bound:
`μH[s] E ≤ μH[s + 1] (WithLp.toLp 2 '' (E ×ˢ Set.Ioo (-1) 1))`. -/
theorem hausdorffMeasure_le_hausdorffMeasure_prod_Ioo_neg_one_one (s : ℝ) (E : Set X) :
    μH[s] E ≤ μH[s + 1] (WithLp.toLp 2 '' (E ×ˢ Set.Ioo (-1 : ℝ) 1)) := by
  have h := ofReal_sub_div_two_mul_hausdorffMeasure_le_hausdorffMeasure_prod_Ioo s E (-1) 1
  have h2 : ENNReal.ofReal ((1 : ℝ) - (-1)) / 2 = 1 := by
    rw [show (1 : ℝ) - (-1) = 2 by norm_num, ENNReal.ofReal_ofNat]
    exact ENNReal.div_self (by norm_num) (by norm_num)
  simpa only [h2, one_mul] using h

/-- Cylinder product lower bound for normalized Euclidean Hausdorff measures `μHE[d]`:
`ω_{d+1} * volume T * μHE[d] E ≤ 4 * ω_d * μHE[d + 1] (WithLp.toLp 2 '' (E ×ˢ T))`, where `ω_k` is
the volume of the unit ball in `EuclideanSpace ℝ (Fin k)`. -/
theorem volume_ball_mul_volume_mul_euclideanHausdorffMeasure_le_prod
    (d : ℕ) (E : Set X) {T : Set ℝ} (hT : NullMeasurableSet T volume) :
    volume (ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) * volume T * μHE[d] E ≤
      4 * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        μHE[d + 1] (WithLp.toLp 2 '' (E ×ˢ T)) := by
  rw [TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure d,
    TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure (d + 1),
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  set ωd := volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  set ωd1 := volume (ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
  set A := WithLp.toLp 2 '' (E ×ˢ T)
  have hraw : volume T * μH[(d : ℝ)] E ≤ 2 * μH[(d + 1 : ℕ)] A := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      volume_mul_hausdorffMeasure_le_two_mul_hausdorffMeasure_prod (d : ℝ) E hT
  have h4 : (4 : ℝ≥0∞) * (ωd1 / (2 : ℝ≥0∞) ^ (d + 1)) =
      ωd1 * (2 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ d := by
    rw [pow_succ, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ENNReal.div_eq_inv_mul]
    calc
      2 * 2 * (((2 : ℝ≥0∞) ^ d)⁻¹ * (2 : ℝ≥0∞)⁻¹ * ωd1)
          = ((2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹) * (2 * ((2 : ℝ≥0∞) ^ d)⁻¹ * ωd1) := by ring
      _ = 1 * (2 * ((2 : ℝ≥0∞) ^ d)⁻¹ * ωd1) := by
          rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
      _ = ((2 : ℝ≥0∞) ^ d)⁻¹ * (ωd1 * 2) := by ring
  calc
    ωd1 * volume T * (ωd / 2 ^ d * μH[d] E)
        = ωd1 * (ωd / 2 ^ d) * (volume T * μH[(d : ℝ)] E) := by ring
    _ ≤ ωd1 * (ωd / 2 ^ d) * (2 * μH[(d + 1 : ℕ)] A) := by gcongr
    _ = ωd * (ωd1 * 2 / 2 ^ d) * μH[(d + 1 : ℕ)] A := by
        simp only [ENNReal.div_eq_inv_mul]
        ring
    _ = ωd * (4 * (ωd1 / 2 ^ (d + 1))) * μH[(d + 1 : ℕ)] A := by rw [← h4]
    _ = 4 * ωd * (ωd1 / 2 ^ (d + 1) * μH[(d + 1 : ℕ)] A) := by ring

end CylinderProduct

/-! ### Euclidean Snoc Isometry Equivalence and Cylinder Bounds -/

section EuclideanSnoc

/-- The canonical linear isometry equivalence identifying `WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)`
with `EuclideanSpace ℝ (Fin (n + 1))` by appending the real coordinate via `Fin.snoc`. -/
def euclideanSnocEquiv (n : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun q := WithLp.toLp 2 (Fin.snoc (WithLp.ofLp q).1.ofLp (WithLp.ofLp q).2)
  invFun p := WithLp.toLp 2 (WithLp.toLp 2 (Fin.init p.ofLp), p (Fin.last n))
  map_add' q₁ q₂ := by
    ext i
    refine Fin.lastCases ?_ ?_ i <;> simp
  map_smul' c q := by
    ext i
    refine Fin.lastCases ?_ ?_ i <;> simp
  left_inv q := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · ext i
      simp [Fin.init_def]
    · simp
  right_inv p := by
    ext i
    refine Fin.lastCases ?_ ?_ i <;> simp [Fin.init_def]
  norm_map' q := by
    let v : EuclideanSpace ℝ (Fin (n + 1)) :=
      WithLp.toLp 2 (Fin.snoc (WithLp.ofLp q).1.ofLp (WithLp.ofLp q).2)
    have hsq : ‖v‖ ^ 2 = ‖q‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, WithLp.prod_norm_sq_eq_of_L2,
        EuclideanSpace.norm_sq_eq]
      simp [v, Real.norm_eq_abs]
    change ‖v‖ = ‖q‖
    nlinarith [norm_nonneg v, norm_nonneg q]

@[simp]
theorem euclideanSnocEquiv_apply (n : ℕ) (q : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :
    euclideanSnocEquiv n q = WithLp.toLp 2 (Fin.snoc (WithLp.ofLp q).1.ofLp (WithLp.ofLp q).2) :=
  rfl

@[simp]
theorem euclideanSnocEquiv_symm_apply (n : ℕ) (p : EuclideanSpace ℝ (Fin (n + 1))) :
    (euclideanSnocEquiv n).symm p =
      WithLp.toLp 2 (WithLp.toLp 2 (Fin.init p.ofLp), p (Fin.last n)) :=
  rfl

/-- Coordinate evaluation of `euclideanSnocEquiv` on the initial `n` coordinates. -/
theorem euclideanSnocEquiv_apply_castSucc (n : ℕ)
    (q : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) (i : Fin n) :
    euclideanSnocEquiv n q i.castSucc = (WithLp.ofLp q).1 i := by
  simp

/-- Coordinate evaluation of `euclideanSnocEquiv` on the last coordinate. -/
theorem euclideanSnocEquiv_apply_last (n : ℕ)
    (q : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :
    euclideanSnocEquiv n q (Fin.last n) = (WithLp.ofLp q).2 := by
  simp

/-- Taking `Fin.init` of `euclideanSnocEquiv n q` recovers the initial `Fin n` coordinates. -/
theorem init_ofLp_euclideanSnocEquiv (n : ℕ)
    (q : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :
    Fin.init (euclideanSnocEquiv n q).ofLp = (WithLp.ofLp q).1.ofLp := by
  ext i
  simp [Fin.init_def]

/-- The image of a product cylinder `E ×ˢ T` under `euclideanSnocEquiv` is the coordinate cylinder
`{p | init p ∈ E ∧ p (last n) ∈ T}` in `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem euclideanSnocEquiv_image_prod (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) (T : Set ℝ) :
    euclideanSnocEquiv n '' (WithLp.toLp 2 '' (E ×ˢ T)) =
      {p : EuclideanSpace ℝ (Fin (n + 1)) |
        WithLp.toLp 2 (Fin.init p.ofLp) ∈ E ∧ p (Fin.last n) ∈ T} := by
  ext p
  constructor
  · rintro ⟨q, ⟨⟨x, t⟩, ⟨hxE, htT⟩, rfl⟩, rfl⟩
    refine ⟨?_, by simp [htT]⟩
    simpa only [init_ofLp_euclideanSnocEquiv, WithLp.ofLp_toLp, WithLp.toLp_ofLp] using hxE
  · rintro ⟨hinit, hlast⟩
    refine ⟨(euclideanSnocEquiv n).symm p, ⟨⟨WithLp.toLp 2 (Fin.init p.ofLp), p (Fin.last n)⟩,
      ⟨hinit, hlast⟩, rfl⟩, (euclideanSnocEquiv n).apply_symm_apply p⟩

/-- General scaled Euclidean coordinate-snoc cylinder lower bound for `μH[s]`. -/
theorem volume_mul_hausdorffMeasure_le_two_mul_hausdorffMeasure_cylinder_snoc
    (n : ℕ) (s : ℝ) (E : Set (EuclideanSpace ℝ (Fin n)))
    {T : Set ℝ} (hT : NullMeasurableSet T volume) :
    volume T * μH[s] E ≤
      2 * μH[s + 1] {p : EuclideanSpace ℝ (Fin (n + 1)) |
        WithLp.toLp 2 (Fin.init p.ofLp) ∈ E ∧ p (Fin.last n) ∈ T} := by
  rw [← euclideanSnocEquiv_image_prod n E T,
    (euclideanSnocEquiv n).isometry.hausdorffMeasure_image
      (Or.inr (euclideanSnocEquiv n).surjective)]
  exact volume_mul_hausdorffMeasure_le_two_mul_hausdorffMeasure_prod s E hT

/-- Scaled closed-interval Euclidean coordinate-snoc cylinder lower bound. -/
theorem ofReal_sub_mul_hausdorffMeasure_le_cylinder_snoc_Icc
    (n : ℕ) (s : ℝ) (E : Set (EuclideanSpace ℝ (Fin n))) (a b : ℝ) :
    ENNReal.ofReal (b - a) * μH[s] E ≤
      2 * μH[s + 1] {p : EuclideanSpace ℝ (Fin (n + 1)) |
        WithLp.toLp 2 (Fin.init p.ofLp) ∈ E ∧ p (Fin.last n) ∈ Set.Icc a b} := by
  simpa only [Real.volume_Icc] using
    volume_mul_hausdorffMeasure_le_two_mul_hausdorffMeasure_cylinder_snoc n s E
      measurableSet_Icc.nullMeasurableSet

/-- Scaled open-interval Euclidean coordinate-snoc cylinder lower bound. -/
theorem ofReal_sub_mul_hausdorffMeasure_le_cylinder_snoc_Ioo
    (n : ℕ) (s : ℝ) (E : Set (EuclideanSpace ℝ (Fin n))) (a b : ℝ) :
    ENNReal.ofReal (b - a) * μH[s] E ≤
      2 * μH[s + 1] {p : EuclideanSpace ℝ (Fin (n + 1)) |
        WithLp.toLp 2 (Fin.init p.ofLp) ∈ E ∧ p (Fin.last n) ∈ Set.Ioo a b} := by
  simpa only [Real.volume_Ioo] using
    volume_mul_hausdorffMeasure_le_two_mul_hausdorffMeasure_cylinder_snoc n s E
      measurableSet_Ioo.nullMeasurableSet

/-- Divided closed-interval Euclidean coordinate-snoc cylinder lower bound. -/
theorem ofReal_sub_div_two_mul_hausdorffMeasure_le_cylinder_snoc_Icc
    (n : ℕ) (s : ℝ) (E : Set (EuclideanSpace ℝ (Fin n))) (a b : ℝ) :
    (ENNReal.ofReal (b - a) / 2) * μH[s] E ≤
      μH[s + 1] {p : EuclideanSpace ℝ (Fin (n + 1)) |
        WithLp.toLp 2 (Fin.init p.ofLp) ∈ E ∧ p (Fin.last n) ∈ Set.Icc a b} := by
  rw [← euclideanSnocEquiv_image_prod n E (Set.Icc a b),
    (euclideanSnocEquiv n).isometry.hausdorffMeasure_image
      (Or.inr (euclideanSnocEquiv n).surjective)]
  exact ofReal_sub_div_two_mul_hausdorffMeasure_le_hausdorffMeasure_prod_Icc s E a b

/-- Divided open-interval Euclidean coordinate-snoc cylinder lower bound. -/
theorem ofReal_sub_div_two_mul_hausdorffMeasure_le_cylinder_snoc_Ioo
    (n : ℕ) (s : ℝ) (E : Set (EuclideanSpace ℝ (Fin n))) (a b : ℝ) :
    (ENNReal.ofReal (b - a) / 2) * μH[s] E ≤
      μH[s + 1] {p : EuclideanSpace ℝ (Fin (n + 1)) |
        WithLp.toLp 2 (Fin.init p.ofLp) ∈ E ∧ p (Fin.last n) ∈ Set.Ioo a b} := by
  rw [← euclideanSnocEquiv_image_prod n E (Set.Ioo a b),
    (euclideanSnocEquiv n).isometry.hausdorffMeasure_image
      (Or.inr (euclideanSnocEquiv n).surjective)]
  exact ofReal_sub_div_two_mul_hausdorffMeasure_le_hausdorffMeasure_prod_Ioo s E a b

/-- Unit-half-height closed Euclidean coordinate-snoc cylinder lower bound:
`μH[s] E ≤ μH[s + 1] {p | init p ∈ E ∧ p (last n) ∈ [-1, 1]}`. -/
theorem hausdorffMeasure_le_hausdorffMeasure_cylinder_snoc
    (n : ℕ) (s : ℝ) (E : Set (EuclideanSpace ℝ (Fin n))) :
    μH[s] E ≤
      μH[s + 1] {p : EuclideanSpace ℝ (Fin (n + 1)) |
        WithLp.toLp 2 (Fin.init p.ofLp) ∈ E ∧ p (Fin.last n) ∈ Set.Icc (-1 : ℝ) 1} := by
  rw [← euclideanSnocEquiv_image_prod n E (Set.Icc (-1 : ℝ) 1),
    (euclideanSnocEquiv n).isometry.hausdorffMeasure_image
      (Or.inr (euclideanSnocEquiv n).surjective)]
  exact hausdorffMeasure_le_hausdorffMeasure_prod_Icc_neg_one_one s E

/-- Unit-half-height open Euclidean coordinate-snoc cylinder lower bound:
`μH[s] E ≤ μH[s + 1] {p | init p ∈ E ∧ p (last n) ∈ (-1, 1)}`. -/
theorem hausdorffMeasure_le_hausdorffMeasure_cylinder_snoc_Ioo
    (n : ℕ) (s : ℝ) (E : Set (EuclideanSpace ℝ (Fin n))) :
    μH[s] E ≤
      μH[s + 1] {p : EuclideanSpace ℝ (Fin (n + 1)) |
        WithLp.toLp 2 (Fin.init p.ofLp) ∈ E ∧ p (Fin.last n) ∈ Set.Ioo (-1 : ℝ) 1} := by
  rw [← euclideanSnocEquiv_image_prod n E (Set.Ioo (-1 : ℝ) 1),
    (euclideanSnocEquiv n).isometry.hausdorffMeasure_image
      (Or.inr (euclideanSnocEquiv n).surjective)]
  exact hausdorffMeasure_le_hausdorffMeasure_prod_Ioo_neg_one_one s E

/-- Normalized Euclidean Hausdorff measure (`μHE[d]`) cylinder lower bound in
`EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem volume_ball_mul_volume_mul_euclideanHausdorffMeasure_le_cylinder_snoc
    (n d : ℕ) (E : Set (EuclideanSpace ℝ (Fin n)))
    {T : Set ℝ} (hT : NullMeasurableSet T volume) :
    volume (ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) * volume T * μHE[d] E ≤
      4 * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        μHE[d + 1] {p : EuclideanSpace ℝ (Fin (n + 1)) |
          WithLp.toLp 2 (Fin.init p.ofLp) ∈ E ∧ p (Fin.last n) ∈ T} := by
  rw [← euclideanSnocEquiv_image_prod n E T,
    (euclideanSnocEquiv n).isometry.euclideanHausdorffMeasure_image]
  exact volume_ball_mul_volume_mul_euclideanHausdorffMeasure_le_prod d E hT

/-- Scaled closed-interval normalized Euclidean Hausdorff measure (`μHE[d]`) cylinder lower bound
in `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem volume_ball_mul_euclideanHausdorffMeasure_le_cylinder_snoc_Icc
    (n d : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) (a b : ℝ) :
    volume (ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) * ENNReal.ofReal (b - a) * μHE[d] E ≤
      4 * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        μHE[d + 1] {p : EuclideanSpace ℝ (Fin (n + 1)) |
          WithLp.toLp 2 (Fin.init p.ofLp) ∈ E ∧ p (Fin.last n) ∈ Set.Icc a b} := by
  simpa only [Real.volume_Icc] using
    volume_ball_mul_volume_mul_euclideanHausdorffMeasure_le_cylinder_snoc n d E
      measurableSet_Icc.nullMeasurableSet

/-- Scaled open-interval normalized Euclidean Hausdorff measure (`μHE[d]`) cylinder lower bound
in `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem volume_ball_mul_euclideanHausdorffMeasure_le_cylinder_snoc_Ioo
    (n d : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) (a b : ℝ) :
    volume (ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) * ENNReal.ofReal (b - a) * μHE[d] E ≤
      4 * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        μHE[d + 1] {p : EuclideanSpace ℝ (Fin (n + 1)) |
          WithLp.toLp 2 (Fin.init p.ofLp) ∈ E ∧ p (Fin.last n) ∈ Set.Ioo a b} := by
  simpa only [Real.volume_Ioo] using
    volume_ball_mul_volume_mul_euclideanHausdorffMeasure_le_cylinder_snoc n d E
      measurableSet_Ioo.nullMeasurableSet

end EuclideanSnoc

/-! ### 1D Hausdorff Measure of Circles and Axis-Aligned Segments in `EuclideanSpace ℝ (Fin 2)` -/

section PlanarHausdorffOne

/-- The 1-dimensional Hausdorff measure of a circle of radius `r` in `EuclideanSpace ℝ (Fin 2)`
is `ENNReal.ofReal (2 * Real.pi * r)` (vanishing for `r ≤ 0`). -/
theorem hausdorffMeasure_one_sphere_euclideanTwo (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    μH[1] (sphere c r) = ENNReal.ofReal (2 * Real.pi * r) := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hemp : sphere c r = ∅ := by
      ext p
      simp only [mem_sphere, mem_empty_iff_false, iff_false]
      exact (dist_nonneg.trans_lt' hr).ne'
    have hneg : 2 * Real.pi * r ≤ 0 := by nlinarith [Real.pi_pos]
    rw [hemp, measure_empty, ENNReal.ofReal_of_nonpos hneg]
  · have : NullSingletonClass (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))) :=
      Measure.nullSingletonClass_hausdorff _ zero_lt_one
    rw [sphere_zero, measure_singleton, mul_zero, ENNReal.ofReal_zero]
  · rw [← Measure.euclideanHausdorffMeasure_one]
    have h := TauCeti.euclideanHausdorffMeasure_sphere c hr
    simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat, EuclideanSpace.volume_ball_fin_two,
      ENNReal.ofReal_one, one_pow, one_mul] at h
    rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one] at h
    rw [h, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]

private lemma isometry_verticalLine (x₀ : ℝ) :
    Isometry (fun t : ℝ ↦ WithLp.toLp 2 (![x₀, t] : Fin 2 → ℝ)) := by
  intro t₁ t₂
  rw [edist_dist, edist_dist]
  congr 1
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, Real.sqrt_sq_eq_abs]

private lemma isometry_horizontalLine (y₀ : ℝ) :
    Isometry (fun t : ℝ ↦ WithLp.toLp 2 (![t, y₀] : Fin 2 → ℝ)) := by
  intro t₁ t₂
  rw [edist_dist, edist_dist]
  congr 1
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, Real.sqrt_sq_eq_abs]

/-- The 1-dimensional Hausdorff measure of any subset `T` embedded along the vertical line
`p 0 = x₀` in `EuclideanSpace ℝ (Fin 2)` equals `volume T`. -/
theorem hausdorffMeasure_one_verticalLine_set (x₀ : ℝ) (T : Set ℝ) :
    μH[1] {p : EuclideanSpace ℝ (Fin 2) | p 0 = x₀ ∧ p 1 ∈ T} = volume T := by
  have himg : (fun t : ℝ ↦ WithLp.toLp 2 (![x₀, t] : Fin 2 → ℝ)) '' T =
      {p : EuclideanSpace ℝ (Fin 2) | p 0 = x₀ ∧ p 1 ∈ T} := by
    ext p
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨rfl, ht⟩
    · rintro ⟨hp0, hp1⟩
      refine ⟨p 1, hp1, ?_⟩
      ext i
      fin_cases i
      · simpa using hp0.symm
      · rfl
  rw [← himg, (isometry_verticalLine x₀).hausdorffMeasure_image (Or.inl zero_le_one),
    hausdorffMeasure_real]

/-- The 1-dimensional Hausdorff measure of any subset `T` embedded along the horizontal line
`p 1 = y₀` in `EuclideanSpace ℝ (Fin 2)` equals `volume T`. -/
theorem hausdorffMeasure_one_horizontalLine_set (y₀ : ℝ) (T : Set ℝ) :
    μH[1] {p : EuclideanSpace ℝ (Fin 2) | p 1 = y₀ ∧ p 0 ∈ T} = volume T := by
  have himg : (fun t : ℝ ↦ WithLp.toLp 2 (![t, y₀] : Fin 2 → ℝ)) '' T =
      {p : EuclideanSpace ℝ (Fin 2) | p 1 = y₀ ∧ p 0 ∈ T} := by
    ext p
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨rfl, ht⟩
    · rintro ⟨hp1, hp0⟩
      refine ⟨p 0, hp0, ?_⟩
      ext i
      fin_cases i
      · rfl
      · simpa using hp1.symm
  rw [← himg, (isometry_horizontalLine y₀).hausdorffMeasure_image (Or.inl zero_le_one),
    hausdorffMeasure_real]

/-- The 1-dimensional Hausdorff measure of an open vertical segment `{p | p 0 = x₀ ∧ p 1 ∈ (a, b)}`
in `EuclideanSpace ℝ (Fin 2)` is `ENNReal.ofReal (b - a)`. -/
theorem hausdorffMeasure_one_verticalSegment_Ioo (x₀ a b : ℝ) :
    μH[1] {p : EuclideanSpace ℝ (Fin 2) | p 0 = x₀ ∧ p 1 ∈ Set.Ioo a b} =
      ENNReal.ofReal (b - a) := by
  rw [hausdorffMeasure_one_verticalLine_set, Real.volume_Ioo]

/-- The 1-dimensional Hausdorff measure of a closed vertical segment
`{p | p 0 = x₀ ∧ p 1 ∈ [a, b]}` in `EuclideanSpace ℝ (Fin 2)` is `ENNReal.ofReal (b - a)`. -/
theorem hausdorffMeasure_one_verticalSegment_Icc (x₀ a b : ℝ) :
    μH[1] {p : EuclideanSpace ℝ (Fin 2) | p 0 = x₀ ∧ p 1 ∈ Set.Icc a b} =
      ENNReal.ofReal (b - a) := by
  rw [hausdorffMeasure_one_verticalLine_set, Real.volume_Icc]

/-- The 1-dimensional Hausdorff measure of an open horizontal segment
`{p | p 1 = y₀ ∧ p 0 ∈ (a, b)}` in `EuclideanSpace ℝ (Fin 2)` is `ENNReal.ofReal (b - a)`. -/
theorem hausdorffMeasure_one_horizontalSegment_Ioo (y₀ a b : ℝ) :
    μH[1] {p : EuclideanSpace ℝ (Fin 2) | p 1 = y₀ ∧ p 0 ∈ Set.Ioo a b} =
      ENNReal.ofReal (b - a) := by
  rw [hausdorffMeasure_one_horizontalLine_set, Real.volume_Ioo]

/-- The 1-dimensional Hausdorff measure of a closed horizontal segment
`{p | p 1 = y₀ ∧ p 0 ∈ [a, b]}` in `EuclideanSpace ℝ (Fin 2)` is `ENNReal.ofReal (b - a)`. -/
theorem hausdorffMeasure_one_horizontalSegment_Icc (y₀ a b : ℝ) :
    μH[1] {p : EuclideanSpace ℝ (Fin 2) | p 1 = y₀ ∧ p 0 ∈ Set.Icc a b} =
      ENNReal.ofReal (b - a) := by
  rw [hausdorffMeasure_one_horizontalLine_set, Real.volume_Icc]

end PlanarHausdorffOne

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness for the Euclidean cylinder lower bound: for `E = {0}` in
`EuclideanSpace ℝ (Fin 1)`, `μH[0] E = 1` and the unit-half-height cylinder in
`EuclideanSpace ℝ (Fin 2)` has exact 1-dimensional Hausdorff measure `2 ≥ 1`. -/
theorem hausdorffMeasure_cylinder_singleton_zero_witness :
    μH[0] ({0} : Set (EuclideanSpace ℝ (Fin 1))) = 1 ∧
      μH[1] {p : EuclideanSpace ℝ (Fin 2) |
        WithLp.toLp 2 (Fin.init p.ofLp) ∈ ({0} : Set (EuclideanSpace ℝ (Fin 1))) ∧
        p (Fin.last 1) ∈ Set.Icc (-1 : ℝ) 1} = 2 := by
  refine ⟨Measure.hausdorffMeasure_zero_singleton (0 : EuclideanSpace ℝ (Fin 1)), ?_⟩
  have hset : {p : EuclideanSpace ℝ (Fin 2) |
      WithLp.toLp 2 (Fin.init p.ofLp) ∈ ({0} : Set (EuclideanSpace ℝ (Fin 1))) ∧
      p (Fin.last 1) ∈ Set.Icc (-1 : ℝ) 1} =
      {p : EuclideanSpace ℝ (Fin 2) | p 0 = 0 ∧ p 1 ∈ Set.Icc (-1 : ℝ) 1} := by
    ext p
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨h0, h1⟩
      have hp0 : p 0 = 0 := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
        simpa [Fin.init_def] using this
      exact ⟨hp0, h1⟩
    · rintro ⟨hp0, h1⟩
      refine ⟨?_, h1⟩
      ext i
      fin_cases i
      simpa [Fin.init_def] using hp0
  rw [hset, hausdorffMeasure_one_verticalSegment_Icc]
  norm_num

/-- Non-vacuity witness for circles in `EuclideanSpace ℝ (Fin 2)`: the unit circle has positive
1-dimensional Hausdorff measure `ENNReal.ofReal (2 * Real.pi)`. -/
theorem hausdorffMeasure_one_unitCircle_euclideanTwo_witness :
    μH[1] (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) = ENNReal.ofReal (2 * Real.pi) ∧
      0 < μH[1] (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have h : μH[1] (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) = ENNReal.ofReal (2 * Real.pi) := by
    simpa only [mul_one] using
      hausdorffMeasure_one_sphere_euclideanTwo (0 : EuclideanSpace ℝ (Fin 2)) 1
  exact ⟨h, h ▸ ENNReal.ofReal_pos.2 (by positivity)⟩

end Witnesses

end MeasureTheory
