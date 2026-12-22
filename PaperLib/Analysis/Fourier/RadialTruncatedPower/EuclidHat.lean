/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.PositiveDefinite.AddGroup

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Radial Truncated Power Kernel and Euclid's Hat

This module defines the radial truncated power kernel `(1 - ‖ξ‖)_+^ℓ` (`radialTruncatedPower`)
on a seminormed additive commutative group, establishes its continuity, compact-support,
integrability, and `L^p` membership properties for `0 < ℓ`, and develops Euclid's hat
(`euclidHat`) in odd dimension `2 * m + 1` together with its radial slice integral
(`euclidHatIntegral`), normalized radial profile (`euclidHatProfile`), explicit slice evaluation,
and positive-definiteness.

## Main declarations

* `FourierAnalysis.radialTruncatedPower`: `(max 0 (1 - ‖ξ‖)) ^ ℓ` on a seminormed additive
  commutative group, with `radialTruncatedPower_def`, `radialTruncatedPower_apply`, continuity,
  compact-support, integrability, and `MemLp` lemmas for `0 < ℓ`.
* `FourierAnalysis.euclidHatIntegral`, `FourierAnalysis.euclidHatProfile`,
  `FourierAnalysis.euclidHat`: Euclid's hat on `ℝ^{2m+1}`, its radial slice integral, and its
  normalized radial profile, with `_def`, `_of_le`, `_of_gt`, continuity, and `[0, 1]` bounds.
* `FourierAnalysis.isPositiveDefiniteSub_euclidHat`,
  `FourierAnalysis.euclidHat_eq_const_mul_euclidHatIntegral`,
  `FourierAnalysis.isPositiveDefiniteSub_euclidHatIntegral`,
  `FourierAnalysis.isPositiveDefiniteSub_euclidHatProfile`: positive-definiteness and explicit
  slice formula for Euclid's hat on `ℝ^{2m+1}`.

## References

* R. Askey, *"Radial characteristic functions"*, Technical Summary Report MRC-1262, Mathematics
  Research Center, University of Wisconsin–Madison (1973).
* H. Wendland, *Scattered Data Approximation*, Cambridge University Press (2005), Section 6.2.
* Hartmut Führ, Max Getter, *Energy Propagation in Scattering Convolution Networks Can Be
  Arbitrarily Slow*, arXiv:2406.05121 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ComplexConjugate Filter MeasureTheory Metric Set
open scoped ComplexOrder ENNReal Topology

namespace FourierAnalysis

/-! ### 1. Radial Truncated Power Carrier -/

/-- The radial truncated power function `(1 - ‖ξ‖)_+^ℓ = (max 0 (1 - ‖ξ‖)) ^ ℓ` on a seminormed
additive commutative group `E`. -/
def radialTruncatedPower (E : Type*) [SeminormedAddCommGroup E] (ℓ : ℝ) (ξ : E) : ℝ :=
  (max 0 (1 - ‖ξ‖)) ^ ℓ

/-- Definitional unfolding of `radialTruncatedPower` as a function. -/
theorem radialTruncatedPower_def (E : Type*) [SeminormedAddCommGroup E] (ℓ : ℝ) :
    radialTruncatedPower E ℓ = fun ξ ↦ (max 0 (1 - ‖ξ‖)) ^ ℓ := by rfl

/-- Definitional unfolding of `radialTruncatedPower` at a point `ξ`. -/
@[simp, grind =]
theorem radialTruncatedPower_apply (E : Type*) [SeminormedAddCommGroup E] (ℓ : ℝ) (ξ : E) :
    radialTruncatedPower E ℓ ξ = (max 0 (1 - ‖ξ‖)) ^ ℓ := by rfl

/-- At the origin, the radial truncated power evaluates to `1`. -/
theorem radialTruncatedPower_zero_apply (E : Type*) [SeminormedAddCommGroup E] (ℓ : ℝ) :
    radialTruncatedPower E ℓ 0 = 1 := by simp

/-- Inside the closed unit ball `‖ξ‖ ≤ 1`, `radialTruncatedPower E ℓ ξ = (1 - ‖ξ‖) ^ ℓ`. -/
theorem radialTruncatedPower_of_norm_le_one {E : Type*} [SeminormedAddCommGroup E] (ℓ : ℝ)
    {ξ : E} (hξ : ‖ξ‖ ≤ 1) : radialTruncatedPower E ℓ ξ = (1 - ‖ξ‖) ^ ℓ := by
  rw [radialTruncatedPower_apply, max_eq_right (sub_nonneg.mpr hξ)]

/-- Outside the open unit ball (`1 ≤ ‖ξ‖`), `radialTruncatedPower E ℓ ξ = 0` for `0 < ℓ`. -/
theorem radialTruncatedPower_of_one_le_norm {E : Type*} [SeminormedAddCommGroup E] {ℓ : ℝ}
    (hℓ : 0 < ℓ) {ξ : E} (hξ : 1 ≤ ‖ξ‖) : radialTruncatedPower E ℓ ξ = 0 := by
  rw [radialTruncatedPower_apply, max_eq_left (sub_nonpos.mpr hξ), Real.zero_rpow hℓ.ne']

/-- The radial truncated power is everywhere nonnegative. -/
theorem radialTruncatedPower_nonneg (E : Type*) [SeminormedAddCommGroup E] (ℓ : ℝ) (ξ : E) :
    0 ≤ radialTruncatedPower E ℓ ξ :=
  Real.rpow_nonneg (le_max_left 0 _) ℓ

/-- For `0 ≤ ℓ`, the radial truncated power is bounded above by `1`. -/
theorem radialTruncatedPower_le_one {E : Type*} [SeminormedAddCommGroup E] {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (ξ : E) : radialTruncatedPower E ℓ ξ ≤ 1 :=
  Real.rpow_le_one (le_max_left 0 _) (max_le zero_le_one (sub_le_self 1 (norm_nonneg ξ))) hℓ

/-- The radial truncated power is radially symmetric under negation. -/
theorem radialTruncatedPower_neg (E : Type*) [SeminormedAddCommGroup E] (ℓ : ℝ) (ξ : E) :
    radialTruncatedPower E ℓ (-ξ) = radialTruncatedPower E ℓ ξ := by
  simp [radialTruncatedPower_apply]

/-- For `0 < ℓ`, `radialTruncatedPower E ℓ` is continuous on `E`. -/
theorem continuous_radialTruncatedPower {E : Type*} [SeminormedAddCommGroup E] {ℓ : ℝ}
    (hℓ : 0 < ℓ) : Continuous (radialTruncatedPower E ℓ) :=
  (Real.continuous_rpow_const hℓ.le).comp
    (continuous_const.max (continuous_const.sub continuous_norm))

/-- On a proper seminormed additive group, `radialTruncatedPower E ℓ` has compact support for
`0 < ℓ` (supported inside the closed unit ball). -/
theorem hasCompactSupport_radialTruncatedPower {E : Type*} [SeminormedAddCommGroup E]
    [ProperSpace E] {ℓ : ℝ} (hℓ : 0 < ℓ) : HasCompactSupport (radialTruncatedPower E ℓ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) 1) ?_
  intro ξ hξ; rw [Function.mem_support] at hξ; rw [mem_closedBall_zero_iff]
  by_contra hlt; exact hξ (radialTruncatedPower_of_one_le_norm hℓ (not_le.mp hlt).le)

/-- On a proper seminormed space equipped with a measure finite on compact sets,
`radialTruncatedPower E ℓ` is integrable for `0 < ℓ`. -/
theorem integrable_radialTruncatedPower {E : Type*} [SeminormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {ℓ : ℝ} (hℓ : 0 < ℓ)
    (μ : Measure E := by volume_tac) [IsFiniteMeasureOnCompacts μ] :
    Integrable (radialTruncatedPower E ℓ) μ :=
  (continuous_radialTruncatedPower hℓ).integrable_of_hasCompactSupport
    (hasCompactSupport_radialTruncatedPower hℓ)

/-- On a proper seminormed space equipped with a measure finite on compact sets,
`radialTruncatedPower E ℓ` belongs to `L^p(μ)` for every `p : ℝ≥0∞` when `0 < ℓ`. -/
theorem memLp_radialTruncatedPower {E : Type*} [SeminormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {ℓ : ℝ} (hℓ : 0 < ℓ) (p : ℝ≥0∞)
    (μ : Measure E := by volume_tac) [IsFiniteMeasureOnCompacts μ] :
    MemLp (radialTruncatedPower E ℓ) p μ :=
  (continuous_radialTruncatedPower hℓ).memLp_of_hasCompactSupport
    (hasCompactSupport_radialTruncatedPower hℓ)

/-! ### 2. Euclid's Hat in Odd Dimension `2 * m + 1` -/

/-- The unnormalized radial slice integral `∫_{max 0 r}^1 (1 - s^2)^m ds` (for `r ≤ 1`, and `0`
for `r > 1`) proportional to Euclid's hat in dimension `2 * m + 1`. -/
def euclidHatIntegral (m : ℕ) (r : ℝ) : ℝ :=
  if r ≤ 1 then ∫ s in max 0 r..1, (1 - s ^ 2) ^ m else 0

/-- Definitional unfolding of `euclidHatIntegral`. -/
theorem euclidHatIntegral_def (m : ℕ) (r : ℝ) :
    euclidHatIntegral m r =
      if r ≤ 1 then ∫ s in max 0 r..1, (1 - s ^ 2) ^ m else 0 := by rfl

/-- On `r ≤ 1`, `euclidHatIntegral m r` equals `∫ s in max 0 r..1, (1 - s ^ 2) ^ m`. -/
theorem euclidHatIntegral_of_le {m : ℕ} {r : ℝ} (hr : r ≤ 1) :
    euclidHatIntegral m r = ∫ s in max 0 r..1, (1 - s ^ 2) ^ m := by
  rw [euclidHatIntegral_def, ite_eq_left_iff.mpr fun h ↦ absurd hr h]

/-- For `1 < r`, `euclidHatIntegral m r` vanishes. -/
theorem euclidHatIntegral_of_gt {m : ℕ} {r : ℝ} (hr : 1 < r) :
    euclidHatIntegral m r = 0 := by
  rw [euclidHatIntegral_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hr)]

/-- At `r = 1`, `euclidHatIntegral m 1 = 0`. -/
@[simp, grind =]
theorem euclidHatIntegral_one (m : ℕ) : euclidHatIntegral m 1 = 0 := by
  rw [euclidHatIntegral_of_le le_rfl, max_eq_right zero_le_one, intervalIntegral.integral_same]

/-- Continuity of the radial slice integral `euclidHatIntegral m : ℝ → ℝ`. -/
theorem continuous_euclidHatIntegral (m : ℕ) : Continuous (euclidHatIntegral m) := by
  have hcont_poly : Continuous fun s : ℝ ↦ (1 - s ^ 2) ^ m := by fun_prop
  have hprim : ∀ x : ℝ,
      HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..y, (1 - s ^ 2) ^ m) ((1 - x ^ 2) ^ m) x :=
    fun x ↦ intervalIntegral.integral_hasDerivAt_right
      (hcont_poly.intervalIntegrable (μ := volume) 0 x)
      (hcont_poly.stronglyMeasurableAtFilter volume (𝓝 x)) hcont_poly.continuousAt
  have hF_cont : Continuous fun y : ℝ ↦ ∫ s in (0 : ℝ)..y, (1 - s ^ 2) ^ m :=
    Differentiable.continuous fun x ↦ (hprim x).differentiableAt
  have heq : euclidHatIntegral m =
      fun y ↦ (∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ m) -
        ∫ s in (0 : ℝ)..min 1 (max 0 y), (1 - s ^ 2) ^ m := by
    ext y; rw [euclidHatIntegral_def]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont_poly.intervalIntegrable (μ := volume) 0 (min 1 (max 0 y)))
      (hcont_poly.intervalIntegrable (μ := volume) (min 1 (max 0 y)) 1)
    split_ifs with hy
    · rw [min_eq_right (max_le zero_le_one hy)] at hsplit ⊢; linarith
    · rw [min_eq_left ((not_le.mp hy).le.trans (le_max_right 0 y)), sub_self]
  rw [heq]
  exact continuous_const.sub
    (hF_cont.comp (continuous_const.min (continuous_const.max continuous_id)))

/-- For every `y : ℝ`, `euclidHatIntegral m y` lies in `[0, 1]`. -/
theorem euclidHatIntegral_mem_Icc (m : ℕ) (y : ℝ) :
    euclidHatIntegral m y ∈ Icc (0 : ℝ) 1 := by
  rw [euclidHatIntegral_def]; split_ifs with hy
  · have hle : max 0 y ≤ 1 := max_le zero_le_one hy
    refine ⟨intervalIntegral.integral_nonneg hle fun s hs ↦
      pow_nonneg (by nlinarith [le_max_left 0 y, hs.1, hs.2]) m, ?_⟩
    calc ∫ s in max 0 y..1, (1 - s ^ 2) ^ m
        ≤ ∫ _s in max 0 y..1, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hle
            ((by fun_prop : Continuous fun s : ℝ ↦ (1 - s ^ 2) ^ m).intervalIntegrable _ _)
            intervalIntegrable_const fun s hs ↦
              pow_le_one₀ (by nlinarith [le_max_left 0 y, hs.1, hs.2]) (by nlinarith)
      _ ≤ 1 := by simp [sub_le_self 1 (le_max_left 0 y)]
  · exact ⟨le_rfl, zero_le_one⟩

/-- The normalized radial profile of Euclid's hat in odd dimension `2 * m + 1`, taking value `1`
at `r = 0` and vanishing for `r ≥ 1`. -/
def euclidHatProfile (m : ℕ) (r : ℝ) : ℝ :=
  euclidHatIntegral m r / ∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ m

/-- Definitional unfolding of `euclidHatProfile`. -/
theorem euclidHatProfile_def (m : ℕ) (r : ℝ) :
    euclidHatProfile m r =
      euclidHatIntegral m r / ∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ m := by rfl

/-- Euclid's hat on `ℝ^{2m+1}`: the self-correlation of the indicator of the closed ball of radius
`1 / 2` centered at the origin. -/
def euclidHat (m : ℕ) (ξ : EuclideanSpace ℝ (Fin (2 * m + 1))) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin (2 * m + 1)),
    (closedBall (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) (1 / 2)).indicator
        (fun _ ↦ (1 : ℝ)) y *
      (closedBall (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) (1 / 2)).indicator
        (fun _ ↦ (1 : ℝ)) (y - ξ)

/-- Definitional unfolding of `euclidHat`. -/
theorem euclidHat_def (m : ℕ) (ξ : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    euclidHat m ξ = ∫ y : EuclideanSpace ℝ (Fin (2 * m + 1)),
      (closedBall (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) (1 / 2)).indicator
          (fun _ ↦ (1 : ℝ)) y *
        (closedBall (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) (1 / 2)).indicator
          (fun _ ↦ (1 : ℝ)) (y - ξ) := by rfl

private lemma integrable_closedBall_shift_mul (m : ℕ)
    (v₁ v₂ : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    Integrable (fun z : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦
      (closedBall 0 (1 / 2)).indicator (fun _ ↦ (1 : ℂ)) (z + v₁) *
        (closedBall 0 (1 / 2)).indicator (fun _ ↦ (1 : ℂ)) (z + v₂)) volume := by
  let B : Set (EuclideanSpace ℝ (Fin (2 * m + 1))) := closedBall 0 (1 / 2)
  have h1 : Integrable (fun z ↦ B.indicator (fun _ ↦ (1 : ℂ)) (z + v₁)) volume :=
    ((integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)).comp_add_right v₁
  have hmeas2 : AEStronglyMeasurable (fun z ↦ B.indicator (fun _ ↦ (1 : ℂ)) (z + v₂)) volume :=
    ((stronglyMeasurable_const.indicator measurableSet_closedBall).comp_measurable
      (measurable_id.add_const v₂)).aestronglyMeasurable
  have hbdd2 : ∀ z, ‖B.indicator (fun _ ↦ (1 : ℂ)) (z + v₂)‖ ≤ (1 : ℝ) := fun z ↦ by
    by_cases hz : z + v₂ ∈ B <;> simp [hz]
  simpa only [mul_comm] using h1.bdd_mul (c := 1) hmeas2 (ae_of_all _ hbdd2)

/-- Euclid's hat is positive-definite on `ℝ^{2m+1}` as the self-correlation of a real
indicator. -/
theorem isPositiveDefiniteSub_euclidHat (m : ℕ) :
    TauCeti.IsPositiveDefiniteSub (fun ξ ↦ (euclidHat m ξ : ℂ)) := by
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
  intro n c v
  let B : Set (EuclideanSpace ℝ (Fin (2 * m + 1))) := closedBall 0 (1 / 2)
  let χ : EuclideanSpace ℝ (Fin (2 * m + 1)) → ℂ := B.indicator (fun _ ↦ (1 : ℂ))
  have hshift : ∀ i j : Fin n,
      (euclidHat m (v i - v j) : ℂ) = ∫ z, χ (z + v i) * χ (z + v j) := fun i j ↦ by
    have htrans := integral_add_right_eq_self (μ := volume)
      (fun y : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦
        B.indicator (fun _ ↦ (1 : ℝ)) y * B.indicator (fun _ ↦ (1 : ℝ)) (y - (v i - v j)))
      (v i)
    rw [euclidHat_def, ← htrans]
    refine integral_ofReal.symm.trans (integral_congr_ae (ae_of_all _ fun z ↦ ?_))
    dsimp only; rw [show z + v i - (v i - v j) = z + v j by abel]
    by_cases hi : z + v i ∈ B <;> by_cases hj : z + v j ∈ B <;> simp [χ, hi, hj]
  have hsum_int : ∀ i : Fin n,
      Integrable (fun z ↦ ∑ j : Fin n, c i * conj (c j) * (χ (z + v i) * χ (z + v j)))
        volume :=
    fun i ↦ integrable_finsetSum _ fun j _ ↦
      (integrable_closedBall_shift_mul m (v i) (v j)).const_mul (c i * conj (c j))
  calc (0 : ℂ)
      ≤ ((∫ z, ‖∑ i : Fin n, c i * χ (z + v i)‖ ^ 2 : ℝ) : ℂ) := by
        simpa using integral_nonneg fun _ ↦ sq_nonneg _
    _ = ∫ z, ((‖∑ i : Fin n, c i * χ (z + v i)‖ ^ 2 : ℝ) : ℂ) := integral_ofReal.symm
    _ = ∫ z, ∑ i : Fin n, ∑ j : Fin n, c i * conj (c j) * (χ (z + v i) * χ (z + v j)) := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        have hconj : ∀ w, conj (χ w) = χ w := fun w ↦ by by_cases hw : w ∈ B <;> simp [χ, hw]
        rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, hconj (z + v j)]; ring
    _ = ∑ i : Fin n, ∑ j : Fin n, c i * conj (c j) * (euclidHat m (v i - v j) : ℂ) := by
        rw [integral_finsetSum _ fun i _ ↦ hsum_int i]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum _ fun j _ ↦
          (integrable_closedBall_shift_mul m (v i) (v j)).const_mul _]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, hshift i j]

private def splitFirstMeasurableEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin n) :=
  ((MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin n → ℝ)))

private lemma measurePreserving_splitFirstMeasurableEquiv (n : ℕ) :
    MeasurePreserving (splitFirstMeasurableEquiv n) volume volume :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1))).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0)).trans
    ((MeasurePreserving.id volume).prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm)

private lemma norm_sq_splitFirstMeasurableEquiv_symm (n : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    ‖(splitFirstMeasurableEquiv n).symm p‖ ^ 2 = p.1 ^ 2 + ‖p.2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [splitFirstMeasurableEquiv, MeasurableEquiv.prodCongr]

private lemma norm_sq_splitFirstMeasurableEquiv_symm_sub_single (n : ℕ) (r : ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    ‖(splitFirstMeasurableEquiv n).symm p - r • EuclideanSpace.single 0 1‖ ^ 2 =
      (p.1 - r) ^ 2 + ‖p.2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [splitFirstMeasurableEquiv, MeasurableEquiv.prodCongr]

private lemma volume_closedBall_even_dim (m : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume (closedBall (0 : EuclideanSpace ℝ (Fin (2 * m))) ρ) =
      ENNReal.ofReal (ρ ^ (2 * m) * (Real.pi ^ m / (m.factorial : ℝ))) := by
  rcases m with _ | m
  · rw [Nat.mul_zero]
    have huniv : closedBall (0 : EuclideanSpace ℝ (Fin 0)) ρ = univ := by
      ext z; simp [Subsingleton.elim z 0, hρ]
    rw [huniv, volume_euclideanSpace_eq_dirac]; simp
  · have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * (m + 1)))) = 2 * (m + 1) := by simp
    have : Nontrivial (EuclideanSpace ℝ (Fin (2 * (m + 1)))) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    rw [InnerProductSpace.volume_closedBall_of_dim_even hdim, hdim,
      ← ENNReal.ofReal_pow hρ, ← ENNReal.ofReal_mul (pow_nonneg hρ _)]

private lemma volume_inter_closedBall_eq_single (m : ℕ) (ξ : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    volume (closedBall (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) (1 / 2) ∩ closedBall ξ (1 / 2)) =
      volume (closedBall (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) (1 / 2) ∩
        closedBall (‖ξ‖ • EuclideanSpace.single 0 1) (1 / 2)) := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  · have hnorm : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
    let u₀ : EuclideanSpace ℝ (Fin (2 * m + 1)) := ‖ξ‖⁻¹ • ξ
    have hu₀ : ‖u₀‖ = 1 := by simp [u₀, norm_smul, inv_mul_cancel₀ hnorm]
    let s : Set (Fin (2 * m + 1)) := {0}
    have horth : Orthonormal ℝ (s.domRestrict fun _ ↦ u₀) := by
      rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩
      have hij : i = j := by rw [mem_singleton_iff.mp hi, mem_singleton_iff.mp hj]
      subst hij; simp [hu₀]
    obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by simp)
    have hUξ : b.repr.symm (‖ξ‖ • EuclideanSpace.single 0 1) = ξ := by
      rw [map_smul, OrthonormalBasis.repr_symm_single, hb 0 (mem_singleton 0), smul_smul,
        mul_inv_cancel₀ hnorm, one_smul]
    rw [← b.measurePreserving_repr_symm.measure_preimage
      (measurableSet_closedBall.inter measurableSet_closedBall).nullMeasurableSet]
    congr 1; ext w; simp only [mem_preimage, mem_inter_iff, mem_closedBall, dist_zero_right]
    rw [LinearIsometryEquiv.norm_map]; nth_rw 1 [← hUξ]; rw [b.repr.symm.dist_map]

private lemma volume_inter_closedBall_single_toReal (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (volume (closedBall (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) (1 / 2) ∩
      closedBall (r • EuclideanSpace.single 0 1) (1 / 2))).toReal =
      (Real.pi ^ m / (4 ^ m * (m.factorial : ℝ))) * ∫ s in r..1, (1 - s ^ 2) ^ m := by
  rw [← (measurePreserving_splitFirstMeasurableEquiv (2 * m)).symm.measure_preimage
    (measurableSet_closedBall.inter measurableSet_closedBall).nullMeasurableSet]
  let S : Set (ℝ × EuclideanSpace ℝ (Fin (2 * m))) :=
    (splitFirstMeasurableEquiv (2 * m)).symm ⁻¹'
      (closedBall 0 (1 / 2) ∩ closedBall (r • EuclideanSpace.single 0 1) (1 / 2))
  have hS_meas : MeasurableSet S :=
    (measurableSet_closedBall.inter measurableSet_closedBall).preimage
      (splitFirstMeasurableEquiv (2 * m)).symm.measurable
  let g : ℝ → ℝ := fun u ↦
    (1 / 4 - max (u ^ 2) ((u - r) ^ 2)) ^ m * (Real.pi ^ m / (m.factorial : ℝ))
  have hslice : ∀ t : ℝ, volume (Prod.mk t ⁻¹' S) =
      ENNReal.ofReal ((Icc (r - 1 / 2) (1 / 2)).indicator g t) := fun t ↦ by
    have hset : Prod.mk t ⁻¹' S =
        {z : EuclideanSpace ℝ (Fin (2 * m)) | ‖z‖ ^ 2 ≤ 1 / 4 - max (t ^ 2) ((t - r) ^ 2)} := by
      ext z; simp only [S, mem_preimage, mem_inter_iff, mem_closedBall, dist_eq_norm, sub_zero,
        mem_ofPred_eq]
      have h1 : ‖(splitFirstMeasurableEquiv (2 * m)).symm (t, z)‖ ≤ 1 / 2 ↔
          t ^ 2 + ‖z‖ ^ 2 ≤ 1 / 4 := by
        rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), norm_sq_splitFirstMeasurableEquiv_symm]
        norm_num
      have h2 : ‖(splitFirstMeasurableEquiv (2 * m)).symm (t, z) -
          r • EuclideanSpace.single 0 1‖ ≤ 1 / 2 ↔ (t - r) ^ 2 + ‖z‖ ^ 2 ≤ 1 / 4 := by
        rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num),
          norm_sq_splitFirstMeasurableEquiv_symm_sub_single]; norm_num
      rw [h1, h2, le_sub_iff_add_le', ← max_add_add_right, max_le_iff]
    rw [hset]
    by_cases ht : t ∈ Icc (r - 1 / 2) (1 / 2)
    · have hα : 0 ≤ 1 / 4 - max (t ^ 2) ((t - r) ^ 2) := by
        rw [sub_nonneg, max_le_iff]; exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
      have hball : {z : EuclideanSpace ℝ (Fin (2 * m)) |
          ‖z‖ ^ 2 ≤ 1 / 4 - max (t ^ 2) ((t - r) ^ 2)} =
          closedBall 0 √(1 / 4 - max (t ^ 2) ((t - r) ^ 2)) := by
        ext z; rw [mem_ofPred_eq, mem_closedBall_zero_iff,
          ← sq_le_sq₀ (norm_nonneg z) (Real.sqrt_nonneg _), Real.sq_sqrt hα]
      rw [hball, volume_closedBall_even_dim m (Real.sqrt_nonneg _), indicator_of_mem ht]
      congr 2; rw [pow_mul, Real.sq_sqrt hα]
    · have hα : 1 / 4 - max (t ^ 2) ((t - r) ^ 2) < 0 := by
        rw [sub_neg, lt_max_iff]; rw [mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with ht | ht <;> [exact Or.inr (by nlinarith); exact Or.inl (by nlinarith)]
      have hemp : {z : EuclideanSpace ℝ (Fin (2 * m)) |
          ‖z‖ ^ 2 ≤ 1 / 4 - max (t ^ 2) ((t - r) ^ 2)} = ∅ := by
        ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; linarith [sq_nonneg ‖z‖]
      rw [hemp, measure_empty, indicator_of_notMem ht, ENNReal.ofReal_zero]
  have hg_cont : Continuous g := by fun_prop
  have hg_int : Integrable ((Icc (r - 1 / 2) (1 / 2)).indicator g) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hg_cont.integrableOn_Icc
  have hg_nonneg : 0 ≤ᵐ[volume] (Icc (r - 1 / 2) (1 / 2)).indicator g := ae_of_all _ fun t ↦ by
    dsimp only [Pi.zero_apply]
    by_cases ht : t ∈ Icc (r - 1 / 2) (1 / 2)
    · rw [indicator_of_mem ht]
      have hα : 0 ≤ 1 / 4 - max (t ^ 2) ((t - r) ^ 2) := by
        rw [sub_nonneg, max_le_iff]; exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
      exact mul_nonneg (pow_nonneg hα m) (by positivity)
    · rw [indicator_of_notMem ht]
  have hvol : volume S = ENNReal.ofReal (∫ t, (Icc (r - 1 / 2) (1 / 2)).indicator g t) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hS_meas,
      ofReal_integral_eq_lintegral_ofReal hg_int hg_nonneg]
    exact lintegral_congr hslice
  rw [hvol, ENNReal.toReal_ofReal (integral_nonneg_of_ae hg_nonneg),
    integral_indicator measurableSet_Icc, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by linarith : r - 1 / 2 ≤ 1 / 2),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (r - 1 / 2) (r / 2))
      (hg_cont.intervalIntegrable (r / 2) (1 / 2))]
  have hright : (∫ t in (r / 2)..(1 / 2), g t) =
      ∫ t in (r / 2)..(1 / 2), (1 / 4 - t ^ 2) ^ m * (Real.pi ^ m / (m.factorial : ℝ)) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le (by linarith)] at ht
      have hm : max (t ^ 2) ((t - r) ^ 2) = t ^ 2 := max_eq_left (by nlinarith [ht.1, hr0])
      simp only [g, hm]
  have hleft : (∫ t in (r - 1 / 2)..(r / 2), g t) = ∫ t in (r / 2)..(1 / 2), g t := by
    rw [hright]
    have h1 : (∫ t in (r - 1 / 2)..(r / 2), g t) =
        ∫ t in (r - 1 / 2)..(r / 2),
          (1 / 4 - (r - t) ^ 2) ^ m * (Real.pi ^ m / (m.factorial : ℝ)) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le (by linarith)] at ht
        have hm : max (t ^ 2) ((t - r) ^ 2) = (r - t) ^ 2 := by
          rw [max_eq_right (by nlinarith [ht.2, hr0])]; ring
        simp only [g, hm]
    rw [h1]
    convert intervalIntegral.integral_comp_sub_left
      (fun u ↦ (1 / 4 - u ^ 2) ^ m * (Real.pi ^ m / (m.factorial : ℝ))) r
      (a := r - 1 / 2) (b := r / 2) using 2 <;> ring
  rw [hleft, ← two_mul, hright]
  have hscale := intervalIntegral.integral_comp_mul_left
    (fun t ↦ (1 / 4 - t ^ 2) ^ m * (Real.pi ^ m / (m.factorial : ℝ))) (a := r) (b := 1)
    (by norm_num : (1 / 2 : ℝ) ≠ 0)
  rw [show (1 / 2 : ℝ) * r = r / 2 by ring, show (1 / 2 : ℝ) * 1 = 1 / 2 by ring, smul_eq_mul,
    show ((1 / 2 : ℝ)⁻¹) = 2 by norm_num] at hscale
  have hmul : (∫ s in r..1,
      (1 / 4 - (1 / 2 * s) ^ 2) ^ m * (Real.pi ^ m / (m.factorial : ℝ))) =
      (Real.pi ^ m / (4 ^ m * (m.factorial : ℝ))) * ∫ s in r..1, (1 - s ^ 2) ^ m := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [show (1 / 4 - (1 / 2 * s) ^ 2) ^ m = (1 - s ^ 2) ^ m / 4 ^ m by
      rw [← div_pow]; congr 1; ring]; ring
  linarith [hscale, hmul]

/-- Explicit slice evaluation of Euclid's hat in odd dimension `2 * m + 1`:
`euclidHat m ξ = (π ^ m / (4 ^ m * m!)) * euclidHatIntegral m ‖ξ‖`. -/
theorem euclidHat_eq_const_mul_euclidHatIntegral (m : ℕ)
    (ξ : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    euclidHat m ξ = (Real.pi ^ m / (4 ^ m * (m.factorial : ℝ))) * euclidHatIntegral m ‖ξ‖ := by
  let B : Set (EuclideanSpace ℝ (Fin (2 * m + 1))) := closedBall 0 (1 / 2)
  have hind : euclidHat m ξ = (volume (B ∩ closedBall ξ (1 / 2))).toReal := by
    rw [euclidHat_def, ← Measure.real_def,
      ← integral_indicator_one (measurableSet_closedBall.inter measurableSet_closedBall)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have hmem : y - ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) (1 / 2) ↔
        y ∈ closedBall ξ (1 / 2) := by
      simp [mem_closedBall, dist_eq_norm]
    by_cases hy0 : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) (1 / 2) <;>
      by_cases hyξ : y ∈ closedBall ξ (1 / 2)
    · rw [indicator_of_mem hy0, indicator_of_mem (hmem.mpr hyξ),
        indicator_of_mem (s := B ∩ closedBall ξ (1 / 2)) ⟨hy0, hyξ⟩, Pi.one_apply, mul_one]
    · rw [indicator_of_mem hy0, indicator_of_notMem (mt hmem.mp hyξ),
        indicator_of_notMem (s := B ∩ closedBall ξ (1 / 2)) (fun h ↦ hyξ h.2), mul_zero]
    · rw [indicator_of_notMem hy0, zero_mul,
        indicator_of_notMem (s := B ∩ closedBall ξ (1 / 2)) fun h ↦ hy0 h.1]
    · rw [indicator_of_notMem hy0, zero_mul,
        indicator_of_notMem (s := B ∩ closedBall ξ (1 / 2)) fun h ↦ hy0 h.1]
  rw [hind, euclidHatIntegral_def]
  split_ifs with hle
  · rw [volume_inter_closedBall_eq_single m ξ,
      volume_inter_closedBall_single_toReal m (norm_nonneg ξ) hle, max_eq_right (norm_nonneg ξ)]
  · have hemp : B ∩ closedBall ξ (1 / 2) = ∅ := by
      ext y; simp only [B, mem_inter_iff, mem_closedBall, dist_zero_right, mem_empty_iff_false,
        iff_false]; rintro ⟨hy0, hyξ⟩
      have htri : ‖ξ‖ ≤ ‖y‖ + dist y ξ := by
        simpa [dist_eq_norm] using dist_triangle (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) y ξ
      linarith [not_le.mp hle]
    rw [hemp, measure_empty, ENNReal.toReal_zero, mul_zero]

/-- The unnormalized slice integral `ξ ↦ euclidHatIntegral m ‖ξ‖` is positive-definite on
`ℝ^{2m+1}`. -/
theorem isPositiveDefiniteSub_euclidHatIntegral (m : ℕ) :
    TauCeti.IsPositiveDefiniteSub
      (fun ξ : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦ (euclidHatIntegral m ‖ξ‖ : ℂ)) := by
  let c : ℝ := 4 ^ m * (m.factorial : ℝ) / Real.pi ^ m
  convert (isPositiveDefiniteSub_euclidHat m).real_smul (by positivity : 0 ≤ c) using 1
  ext ξ; rw [Complex.real_smul, euclidHat_eq_const_mul_euclidHatIntegral, ← Complex.ofReal_mul]
  congr 1
  have : Real.pi ^ m ≠ 0 := pow_ne_zero m Real.pi_ne_zero
  have : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have : (4 : ℝ) ^ m ≠ 0 := by positivity
  dsimp [c]; field_simp

/-- The normalized radial profile `ξ ↦ euclidHatProfile m ‖ξ‖` is positive-definite on
`ℝ^{2m+1}`. -/
theorem isPositiveDefiniteSub_euclidHatProfile (m : ℕ) :
    TauCeti.IsPositiveDefiniteSub
      (fun ξ : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦ (euclidHatProfile m ‖ξ‖ : ℂ)) := by
  have hint_nn : 0 ≤ (∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ m)⁻¹ :=
    inv_nonneg.mpr (intervalIntegral.integral_nonneg zero_le_one fun s hs ↦
      pow_nonneg (by nlinarith [hs.1, hs.2]) m)
  convert (isPositiveDefiniteSub_euclidHatIntegral m).real_smul hint_nn using 1
  ext ξ; simp [euclidHatProfile_def, Complex.real_smul, div_eq_inv_mul]

end FourierAnalysis
