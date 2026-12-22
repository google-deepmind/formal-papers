/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.MeasureTheory.Integral.SphereSlice
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Codimension-`m` Sphere Slice Integration and Coordinate Marginals

This module develops codimension-`m` (`m ≥ 1`, `k ≥ 1`) orthogonal slice integration on
Euclidean unit spheres `S^{m+k-1} ⊂ ℝ^{m+k}` (`EuclideanSpace ℝ (Fin (m + k))`), both against
Mathlib's polar surface measure `volume.toSphere` and against TauCeti's normalized uniform
probability measure `TauCeti.Probability.uniformSphereMeasure`, together with unit-ball and
sphere-area normalization ratios and first-coordinate, first-two-coordinate, and planar
polar-coordinate marginals.

## Main declarations

- `MeasureTheory.volume_real_unitBall_eq_pi_rpow_div_Gamma`,
  `MeasureTheory.mul_volume_real_unitBall_eq_roundSphereVolume`,
  `MeasureTheory.roundSphereVolume_div_roundSphereVolume_add`,
  `MeasureTheory.roundSphereVolume_sub_two_div_sub_one`,
  `MeasureTheory.roundSphereVolume_div_add_two`: unit ball volume `π ^ (d / 2) / Γ(d / 2 + 1)` and
  sphere-to-ball normalization ratios including codimension-`1` and codimension-`2` (`k / (2 * π)`).
- `MeasureTheory.euclideanSplitAddEquiv`, `MeasureTheory.euclideanCodimSlice`,
  `MeasureTheory.euclideanCodimSlice_mem_sphere`: linear isometric block splitting
  `ℝ^{m+k} ≃ₗᵢ[ℝ] ℝ^m ×₂ ℝ^k` and codimension-`m` slice parametrization
  `(x, ζ) ↦ (x, √(1 - ‖x‖^2) • ζ)`.
- `MeasureTheory.lintegral_toSphere_fin_add`, `MeasureTheory.integral_toSphere_fin_add`,
  `MeasureTheory.integral_toSphere_fin_add_real`,
  `MeasureTheory.integral_uniformSphereMeasure_fin_add`,
  `MeasureTheory.integral_uniformSphereMeasure_fin_add_fst`: codimension-`m` slice integration and
  block marginals on `S^{m+k-1}`.
- `MeasureTheory.integral_uniformSphereMeasure_coord0`,
  `MeasureTheory.setIntegral_ball_fin_two_polar`,
  `MeasureTheory.setIntegral_ball_fin_two_polar_swap`,
  `MeasureTheory.integral_uniformSphereMeasure_coord01`,
  `MeasureTheory.integral_uniformSphereMeasure_coord01_polar`,
  `MeasureTheory.integral_uniformSphereMeasure_coord01_polar_swap`: first-coordinate,
  first-two-coordinate disc, and planar polar marginals on `S^{n-1}`.
- `MeasureTheory.uniformSphereMeasure_coord01_polar_const_one_fin_three`,
  `MeasureTheory.uniformSphereMeasure_coord0_sq_fin_three`,
  `MeasureTheory.uniformSphereMeasure_coord01_polar_sq_fin_three`,
  `MeasureTheory.toSphere_fin_add_ne_zero_right`: explicit `n = 3` (`k = 1`) moment evaluations
  and the `k = 0` boundary case.

## References

* Adel Khalfallah, Fathi Haggui, Miodrag Mateljević, *Khavinson conjecture for hyperbolic
  harmonic functions on the unit ball*, arXiv:2103.00638 (2021) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Metric Set
open scoped ENNReal RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### Section 1: Unit ball volumes and sphere-to-ball normalization ratios -/

section UnitBallAndSphereRatios

/-- The real Lebesgue volume of the unit ball `B(0, 1)` in `EuclideanSpace ℝ (Fin d)` equals
`π ^ (d / 2) / Γ(d / 2 + 1)` in every dimension `d : ℕ` (including `d = 0`). -/
theorem volume_real_unitBall_eq_pi_rpow_div_Gamma (d : ℕ) :
    (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal =
      Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) := by
  simpa only [Measure.real, finrank_euclideanSpace_fin] using
    (TauCeti.volume_real_unitBall (V := EuclideanSpace ℝ (Fin d)))

/-- Total real mass of `volume.toSphere` on `EuclideanSpace ℝ (Fin k)` (`1 ≤ k`) equals
`TauCeti.roundSphereVolume (k - 1)`. -/
theorem toSphere_real_univ_eq_roundSphereVolume_pred {k : ℕ} (hk : 1 ≤ k) :
    (volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere.real univ =
      TauCeti.roundSphereVolume (k - 1) := by
  have hk_add : ((k - 1 : ℕ) : ℝ) + 1 = k := by exact_mod_cast Nat.sub_add_cancel hk
  rw [Measure.real, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin, ← hk_add,
    ← TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma,
    ENNReal.toReal_ofReal (TauCeti.roundSphereVolume_pos (k - 1)).le]

/-- Sphere-to-ball identity `k * vol(B_k(0, 1)) = |S^{k-1}|` for every `1 ≤ k`. -/
theorem mul_volume_real_unitBall_eq_roundSphereVolume {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin k)) 1) =
      TauCeti.roundSphereVolume (k - 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) / 2 := div_pos (Nat.cast_pos.mpr (by omega)) two_pos
  have hk_add : ((k - 1 : ℕ) : ℝ) + 1 = k := by exact_mod_cast Nat.sub_add_cancel hk
  rw [Measure.real, volume_real_unitBall_eq_pi_rpow_div_Gamma,
    TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma, hk_add, Real.Gamma_add_one hk_pos.ne']
  field_simp [(Real.Gamma_pos_of_pos hk_pos).ne']

/-- Ratio of round sphere areas `|S^{k-1}| / |S^{m+k-1}| = Γ((m + k) / 2) / (π^(m / 2) * Γ(k / 2))`
for `1 ≤ k` and any `m : ℕ`. -/
theorem roundSphereVolume_div_roundSphereVolume_add (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.roundSphereVolume (k - 1) / TauCeti.roundSphereVolume (m + k - 1) =
      Real.Gamma (((m : ℝ) + k) / 2) / (Real.pi ^ ((m : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2)) := by
  have hk_add : ((k - 1 : ℕ) : ℝ) + 1 = k := by exact_mod_cast Nat.sub_add_cancel hk
  have hmk_add : ((m + k - 1 : ℕ) : ℝ) + 1 = (m : ℝ) + k := by
    exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ m + k)
  have hk_pos : (0 : ℝ) < (k : ℝ) / 2 := div_pos (Nat.cast_pos.mpr (by omega)) two_pos
  have hmk_pos : (0 : ℝ) < (m : ℝ) / 2 + (k : ℝ) / 2 :=
    add_pos_of_nonneg_of_pos (div_nonneg (Nat.cast_nonneg m) two_pos.le) hk_pos
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma,
    TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma, hk_add, hmk_add,
    show ((m : ℝ) + k) / 2 = (m : ℝ) / 2 + (k : ℝ) / 2 by ring, Real.rpow_add Real.pi_pos]
  field_simp [(Real.rpow_pos_of_pos Real.pi_pos ((m : ℝ) / 2)).ne',
    (Real.rpow_pos_of_pos Real.pi_pos ((k : ℝ) / 2)).ne',
    (Real.Gamma_pos_of_pos hk_pos).ne', (Real.Gamma_pos_of_pos hmk_pos).ne']

/-- Ratio of round sphere areas via unit ball volumes (`1 ≤ k`). -/
theorem roundSphereVolume_div_eq_mul_volume_real_unitBall_div (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.roundSphereVolume (k - 1) / TauCeti.roundSphereVolume (m + k - 1) =
      ((k : ℝ) / ((m : ℝ) + k)) *
        (volume.real (ball (0 : EuclideanSpace ℝ (Fin k)) 1) /
          volume.real (ball (0 : EuclideanSpace ℝ (Fin (m + k))) 1)) := by
  have hv_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin (m + k))) 1) := by
    rw [Measure.real, volume_real_unitBall_eq_pi_rpow_div_Gamma]; positivity
  have hmk_pos : (0 : ℝ) < (m : ℝ) + k :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg m) (Nat.cast_pos.mpr (by omega))
  rw [← mul_volume_real_unitBall_eq_roundSphereVolume hk,
    ← mul_volume_real_unitBall_eq_roundSphereVolume (by omega : 1 ≤ m + k), Nat.cast_add]
  field_simp [hv_pos.ne', hmk_pos.ne']

/-- Codimension-`1` sphere-to-ball normalization ratio for `2 ≤ n`:
`|S^{n-2}| / |S^{n-1}| = ((n - 1) / n) * vol(B_{n-1}(0, 1)) / vol(B_n(0, 1))`. -/
theorem roundSphereVolume_sub_two_div_sub_one {n : ℕ} (hn : 2 ≤ n) :
    TauCeti.roundSphereVolume (n - 2) / TauCeti.roundSphereVolume (n - 1) =
      (((n : ℝ) - 1) / n) * volume.real (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) /
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub (by omega : 1 ≤ n)
  have hv_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [Measure.real, volume_real_unitBall_eq_pi_rpow_div_Gamma]; positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [← mul_volume_real_unitBall_eq_roundSphereVolume (by omega : 1 ≤ n),
    show n - 2 = (n - 1) - 1 by omega,
    ← mul_volume_real_unitBall_eq_roundSphereVolume (by omega : 1 ≤ n - 1), hn_cast]
  field_simp [hv_pos.ne', hn_pos.ne']

/-- Codimension-`1` Gamma formula for `2 ≤ n`:
`|S^{n-2}| / |S^{n-1}| = Γ(n / 2) / (√π * Γ((n - 1) / 2))`. -/
theorem roundSphereVolume_sub_two_div_sub_one_eq_gamma {n : ℕ} (hn : 2 ≤ n) :
    TauCeti.roundSphereVolume (n - 2) / TauCeti.roundSphereVolume (n - 1) =
      Real.Gamma ((n : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((n : ℝ) - 1) / 2)) := by
  have h := roundSphereVolume_div_roundSphereVolume_add 1 (k := n - 1) (by omega)
  have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub (by omega : 1 ≤ n)
  rw [show 1 + (n - 1) - 1 = n - 1 by omega, show n - 1 - 1 = n - 2 by omega,
    hn_cast, Nat.cast_one, ← Real.sqrt_eq_rpow] at h
  convert h using 2; ring_nf

/-- In ambient dimension `n = 2`, `|S^0| / |S^1| = 1 / π`. -/
theorem roundSphereVolume_zero_div_one :
    TauCeti.roundSphereVolume 0 / TauCeti.roundSphereVolume 1 = 1 / Real.pi := by
  rw [TauCeti.roundSphereVolume_zero, TauCeti.roundSphereVolume_one, div_mul_eq_div_div,
    div_self two_ne_zero]

/-- In ambient dimension `n = 3`, `|S^1| / |S^2| = 1 / 2`. -/
theorem roundSphereVolume_one_div_two :
    TauCeti.roundSphereVolume 1 / TauCeti.roundSphereVolume 2 = 1 / 2 := by
  have h := roundSphereVolume_sub_two_div_sub_one_eq_gamma (n := 3) (by omega)
  norm_num only [Nat.cast_ofNat] at h
  rw [h, show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  norm_num [Real.Gamma_one]; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- **Codimension-`2` Gamma cancellation**: for every `d : ℕ`,
`|S^d| / |S^{d+2}| = (d + 1) / (2 * π)`. -/
theorem roundSphereVolume_div_add_two (d : ℕ) :
    TauCeti.roundSphereVolume d / TauCeti.roundSphereVolume (d + 2) =
      ((d : ℝ) + 1) / (2 * Real.pi) := by
  set s : ℝ := ((d : ℝ) + 1) / 2
  have hs_pos : 0 < s := by positivity
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma,
    TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma,
    show (((d + 2 : ℕ) : ℝ) + 1) / 2 = s + 1 by dsimp [s]; push_cast; ring,
    Real.rpow_add_one Real.pi_pos.ne', Real.Gamma_add_one hs_pos.ne']
  field_simp [(Real.rpow_pos_of_pos Real.pi_pos s).ne', (Real.Gamma_pos_of_pos hs_pos).ne',
    Real.pi_ne_zero]
  dsimp [s]; ring

/-- Codimension-`2` sphere-area ratio for `1 ≤ k`: `|S^{k-1}| / |S^{2+k-1}| = k / (2 * π)`. -/
theorem roundSphereVolume_pred_div_two_add_pred {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.roundSphereVolume (k - 1) / TauCeti.roundSphereVolume (2 + k - 1) =
      (k : ℝ) / (2 * Real.pi) := by
  have hk_add : ((k - 1 : ℕ) : ℝ) + 1 = k := by exact_mod_cast Nat.sub_add_cancel hk
  rw [show 2 + k - 1 = (k - 1) + 2 by omega, roundSphereVolume_div_add_two, hk_add]

/-- Codimension-`2` unit-ball ratio for `3 ≤ n`:
`((n - 2) / n) * vol(B_{n-2}(0, 1)) / vol(B_n(0, 1)) = (n - 2) / (2 * π)`. -/
theorem mul_volume_real_unitBall_sub_two_div {n : ℕ} (hn : 3 ≤ n) :
    (((n : ℝ) - 2) / n) * volume.real (ball (0 : EuclideanSpace ℝ (Fin (n - 2))) 1) /
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
      ((n : ℝ) - 2) / (2 * Real.pi) := by
  have hn_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by simpa using Nat.cast_sub (by omega : 2 ≤ n)
  have hv_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [Measure.real, volume_real_unitBall_eq_pi_rpow_div_Gamma]; positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [show (((n : ℝ) - 2) / n) * volume.real (ball (0 : EuclideanSpace ℝ (Fin (n - 2))) 1) /
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
      TauCeti.roundSphereVolume (n - 2 - 1) / TauCeti.roundSphereVolume (2 + (n - 2) - 1) by
    rw [show 2 + (n - 2) - 1 = n - 1 by omega,
      ← mul_volume_real_unitBall_eq_roundSphereVolume (by omega : 1 ≤ n),
      ← mul_volume_real_unitBall_eq_roundSphereVolume (by omega : 1 ≤ n - 2), hn_cast]
    field_simp [hv_pos.ne', hn_pos.ne'],
    roundSphereVolume_pred_div_two_add_pred (by omega), hn_cast]

end UnitBallAndSphereRatios

/-! ### Section 2: Euclidean block splitting and codimension-`m` slice map -/

section SplittingAndCodimSlice

/-- Canonical linear isometric equivalence splitting `EuclideanSpace ℝ (Fin (m + k))` into its
first `m` coordinates in `EuclideanSpace ℝ (Fin m)` and its last `k` coordinates in
`EuclideanSpace ℝ (Fin k)`, equipped with the `L²` product norm. -/
@[expose] def euclideanSplitAddEquiv (m k : ℕ) :
    EuclideanSpace ℝ (Fin (m + k)) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) where
  toFun z := WithLp.toLp 2
    (WithLp.toLp 2 (fun i : Fin m ↦ z (Fin.castAdd k i)),
     WithLp.toLp 2 (fun j : Fin k ↦ z (Fin.natAdd m j)))
  invFun p := WithLp.toLp 2 (Fin.append p.fst.ofLp p.snd.ofLp)
  map_add' _ _ := by apply WithLp.ofLp_injective 2; ext i : 2 <;> rfl
  map_smul' _ _ := by apply WithLp.ofLp_injective 2; ext i : 2 <;> rfl
  left_inv z := by
    ext i; refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · change Fin.append _ _ (Fin.castAdd k i₁) = _; rw [Fin.append_left]; rfl
    · change Fin.append _ _ (Fin.natAdd m i₂) = _; rw [Fin.append_right]; rfl
  right_inv p := by
    apply WithLp.ofLp_injective 2; ext i : 2
    · exact Fin.append_left p.fst.ofLp p.snd.ofLp i
    · exact Fin.append_right p.fst.ofLp p.snd.ofLp i
  norm_map' z := by
    change ‖WithLp.toLp 2
      (WithLp.toLp 2 (fun i : Fin m ↦ z (Fin.castAdd k i)),
       WithLp.toLp 2 (fun j : Fin k ↦ z (Fin.natAdd m j)))‖ = ‖z‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_add]
    rfl

/-- Definitional unfolding of `MeasureTheory.euclideanSplitAddEquiv`. -/
theorem euclideanSplitAddEquiv_def (m k : ℕ) (z : EuclideanSpace ℝ (Fin (m + k))) :
    euclideanSplitAddEquiv m k z = WithLp.toLp 2
      (WithLp.toLp 2 (fun i : Fin m ↦ z (Fin.castAdd k i)),
       WithLp.toLp 2 (fun j : Fin k ↦ z (Fin.natAdd m j))) := rfl

@[simp, grind =]
theorem euclideanSplitAddEquiv_apply_fst_apply (m k : ℕ)
    (z : EuclideanSpace ℝ (Fin (m + k))) (i : Fin m) :
    (euclideanSplitAddEquiv m k z).fst i = z (Fin.castAdd k i) := rfl

@[simp, grind =]
theorem euclideanSplitAddEquiv_apply_snd_apply (m k : ℕ)
    (z : EuclideanSpace ℝ (Fin (m + k))) (j : Fin k) :
    (euclideanSplitAddEquiv m k z).snd j = z (Fin.natAdd m j) := rfl

/-- Definitional unfolding of `(euclideanSplitAddEquiv m k).symm`. -/
theorem euclideanSplitAddEquiv_symm_def (m k : ℕ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))) :
    (euclideanSplitAddEquiv m k).symm p = WithLp.toLp 2 (Fin.append p.fst.ofLp p.snd.ofLp) := rfl

@[simp, grind =]
theorem euclideanSplitAddEquiv_symm_apply_castAdd (m k : ℕ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))) (i : Fin m) :
    (euclideanSplitAddEquiv m k).symm p (Fin.castAdd k i) = p.fst i :=
  Fin.append_left p.fst.ofLp p.snd.ofLp i

@[simp, grind =]
theorem euclideanSplitAddEquiv_symm_apply_natAdd (m k : ℕ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))) (j : Fin k) :
    (euclideanSplitAddEquiv m k).symm p (Fin.natAdd m j) = p.snd j :=
  Fin.append_right p.fst.ofLp p.snd.ofLp j

/-- `euclideanSplitAddEquiv m k` preserves Lebesgue volume. -/
theorem measurePreserving_euclideanSplitAddEquiv (m k : ℕ) :
    MeasurePreserving (euclideanSplitAddEquiv m k) volume volume :=
  (euclideanSplitAddEquiv m k).measurePreserving

/-- `(euclideanSplitAddEquiv m k).symm` preserves Lebesgue volume. -/
theorem measurePreserving_euclideanSplitAddEquiv_symm (m k : ℕ) :
    MeasurePreserving (euclideanSplitAddEquiv m k).symm volume volume :=
  (euclideanSplitAddEquiv m k).symm.measurePreserving

/-- Codimension-`m` orthogonal slice vector in `EuclideanSpace ℝ (Fin (m + k))`, mapping
`x ∈ ℝ^m` and `ζ ∈ S^{k-1}` to `(x, √(1 - ‖x‖ ^ 2) • ζ)`. -/
@[expose] def euclideanCodimSlice (m k : ℕ) (x : EuclideanSpace ℝ (Fin m))
    (ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) : EuclideanSpace ℝ (Fin (m + k)) :=
  (euclideanSplitAddEquiv m k).symm
    (WithLp.toLp 2 (x, Real.sqrt (1 - ‖x‖ ^ 2) • (ζ : EuclideanSpace ℝ (Fin k))))

/-- Definitional unfolding of `MeasureTheory.euclideanCodimSlice`. -/
theorem euclideanCodimSlice_def (m k : ℕ) (x : EuclideanSpace ℝ (Fin m))
    (ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    euclideanCodimSlice m k x ζ = (euclideanSplitAddEquiv m k).symm
      (WithLp.toLp 2 (x, Real.sqrt (1 - ‖x‖ ^ 2) • (ζ : EuclideanSpace ℝ (Fin k)))) := rfl

@[simp, grind =]
theorem euclideanCodimSlice_castAdd (m k : ℕ) (x : EuclideanSpace ℝ (Fin m))
    (ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (i : Fin m) :
    euclideanCodimSlice m k x ζ (Fin.castAdd k i) = x i := by
  rw [euclideanCodimSlice_def, euclideanSplitAddEquiv_symm_apply_castAdd]; rfl

@[simp, grind =]
theorem euclideanCodimSlice_natAdd (m k : ℕ) (x : EuclideanSpace ℝ (Fin m))
    (ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (j : Fin k) :
    euclideanCodimSlice m k x ζ (Fin.natAdd m j) =
      Real.sqrt (1 - ‖x‖ ^ 2) * (ζ : EuclideanSpace ℝ (Fin k)) j := by
  rw [euclideanCodimSlice_def, euclideanSplitAddEquiv_symm_apply_natAdd]; rfl

@[simp, grind =]
theorem euclideanSplitAddEquiv_euclideanCodimSlice_fst (m k : ℕ) (x : EuclideanSpace ℝ (Fin m))
    (ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    (euclideanSplitAddEquiv m k (euclideanCodimSlice m k x ζ)).fst = x := by
  rw [euclideanCodimSlice_def, LinearIsometryEquiv.apply_symm_apply]; rfl

@[simp, grind =]
theorem euclideanSplitAddEquiv_euclideanCodimSlice_snd (m k : ℕ) (x : EuclideanSpace ℝ (Fin m))
    (ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    (euclideanSplitAddEquiv m k (euclideanCodimSlice m k x ζ)).snd =
      Real.sqrt (1 - ‖x‖ ^ 2) • (ζ : EuclideanSpace ℝ (Fin k)) := by
  rw [euclideanCodimSlice_def, LinearIsometryEquiv.apply_symm_apply]; rfl

/-- Joint continuity of `euclideanCodimSlice m k`. -/
@[fun_prop]
theorem continuous_euclideanCodimSlice (m k : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin m) × sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
      euclideanCodimSlice m k p.1 p.2) := by
  refine (euclideanSplitAddEquiv m k).symm.continuous.comp
    ((WithLp.prod_continuous_toLp 2 _ _).comp (continuous_fst.prodMk ?_))
  exact (Real.continuous_sqrt.comp (continuous_const.sub
    ((continuous_norm.pow 2).comp continuous_fst))).smul
    (continuous_subtypeVal.comp continuous_snd)

/-- Joint Borel measurability of `euclideanCodimSlice m k`. -/
@[fun_prop]
theorem measurable_euclideanCodimSlice (m k : ℕ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin m) × sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
      euclideanCodimSlice m k p.1 p.2) :=
  (continuous_euclideanCodimSlice m k).measurable

/-- Whenever `x ∈ closedBall 0 1` in `ℝ^m` and `ζ ∈ S^{k-1}`, the slice vector
`euclideanCodimSlice m k x ζ` lies on the unit sphere `S^{m+k-1}`. -/
theorem euclideanCodimSlice_mem_sphere {m k : ℕ} {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)
    (ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    euclideanCodimSlice m k x ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin (m + k))) 1 := by
  have hx_norm : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
  have h1 : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  rw [mem_sphere_zero_iff_norm, euclideanCodimSlice_def, LinearIsometryEquiv.norm_map,
    ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, WithLp.prod_norm_sq_eq_of_L2]
  change ‖x‖ ^ 2 + ‖Real.sqrt (1 - ‖x‖ ^ 2) • (ζ : EuclideanSpace ℝ (Fin k))‖ ^ 2 = 1
  rw [norm_smul, norm_eq_of_mem_sphere ζ, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt h1]
  ring

end SplittingAndCodimSlice

/-! ### Section 3: Codimension-`m` sphere slice integration -/

section CodimSphereSliceIntegration

private def sliceSphere (m k : ℕ) (x : EuclideanSpace ℝ (Fin m))
    (ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin (m + k))) 1 :=
  ⟨euclideanCodimSlice m k ((max 1 ‖x‖)⁻¹ • x) ζ,
    euclideanCodimSlice_mem_sphere (by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_le_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖x‖)), mul_one]
      exact le_max_right 1 ‖x‖) ζ⟩

private lemma coe_sliceSphere_of_mem_ball {m k : ℕ}
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1)
    (ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    (sliceSphere m k x ζ : EuclideanSpace ℝ (Fin (m + k))) = euclideanCodimSlice m k x ζ := by
  change euclideanCodimSlice m k ((max 1 ‖x‖)⁻¹ • x) ζ = _
  rw [max_eq_left (mem_ball_zero_iff.mp hx).le, inv_one, one_smul]

private lemma measurable_sliceSphere (m k : ℕ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin m) × sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
      sliceSphere m k p.1 p.2) := by
  have hclamp : Continuous (fun p : EuclideanSpace ℝ (Fin m) ×
      sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦ ((max 1 ‖p.1‖)⁻¹ • p.1, p.2)) :=
    ((Continuous.inv₀ (continuous_const.max (continuous_norm.comp continuous_fst)) fun p ↦
      (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖p.1‖)).ne').smul continuous_fst).prodMk
      continuous_snd
  exact (Continuous.subtype_mk ((continuous_euclideanCodimSlice m k).comp hclamp) _).measurable

private def codimBallMeasure (m k : ℕ) : Measure (EuclideanSpace ℝ (Fin m)) :=
  (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin m)) 1)).withDensity
    (fun x ↦ ENNReal.ofReal ((1 - ‖x‖ ^ 2) ^ (((k : ℝ) - 2) / 2)))

private lemma measurable_codimBallWeight (m k : ℕ) :
    Measurable (fun x : EuclideanSpace ℝ (Fin m) ↦ (1 - ‖x‖ ^ 2) ^ (((k : ℝ) - 2) / 2)) :=
  (measurable_const.sub (continuous_norm.pow 2).measurable).pow_const _

private def euclideanFinCongr {a b : ℕ} (h : a = b) :
    EuclideanSpace ℝ (Fin a) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin b) where
  toFun z := WithLp.toLp 2 (z.ofLp ∘ finCongr h.symm)
  invFun z := WithLp.toLp 2 (z.ofLp ∘ finCongr h)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := by ext i; simp
  right_inv z := by ext i; simp
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv (finCongr h.symm) _ _ fun _ ↦ rfl

private lemma euclideanFinCongr_apply {a b : ℕ} (h : a = b)
    (z : EuclideanSpace ℝ (Fin a)) (i : Fin b) :
    euclideanFinCongr h z i = z (finCongr h.symm i) := rfl

private def finOneLinearIsometry : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 (fun _ ↦ t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by ext i; rw [Subsingleton.elim i 0]
  right_inv _ := rfl
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    rfl

private lemma preimage_finOneLinearIsometry_Ioo :
    finOneLinearIsometry ⁻¹' Ioo (-1 : ℝ) 1 = ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
  ext x
  rw [mem_preimage, mem_Ioo, ← abs_lt, ← Real.norm_eq_abs,
    LinearIsometryEquiv.norm_map, mem_ball_zero_iff]

private lemma setLIntegral_unitBall_fin_one (Φ : ℝ → ℝ≥0∞) :
    ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin 1)) 1, Φ (finOneLinearIsometry x) =
      ∫⁻ t in Ioo (-1 : ℝ) 1, Φ t := by
  rw [← preimage_finOneLinearIsometry_Ioo]
  exact finOneLinearIsometry.measurePreserving.setLIntegral_comp_preimage_emb
    finOneLinearIsometry.toMeasurableEquiv.measurableEmbedding Φ (Ioo (-1 : ℝ) 1)

private lemma image_sin_Ioo_neg_pi_div_two :
    Real.sin '' Ioo (-Real.pi / 2) (Real.pi / 2) = Ioo (-1 : ℝ) 1 := by
  ext t; simp only [mem_image, mem_Ioo]
  constructor
  · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
    have h1 := Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ⟨by linarith [hs1], hs2.le⟩ hs1
    have h2 := Real.strictMonoOn_sin
      ⟨by linarith [hs1], hs2.le⟩ ⟨by linarith [Real.pi_pos], le_refl (Real.pi / 2)⟩ hs2
    rw [neg_div, Real.sin_neg, Real.sin_pi_div_two] at h1; rw [Real.sin_pi_div_two] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨ht1, ht2⟩
    have ha1 := Real.neg_pi_div_two_lt_arcsin.mpr ht1
    exact ⟨Real.arcsin t, ⟨by linarith, Real.arcsin_lt_pi_div_two.mpr ht2⟩,
      Real.sin_arcsin ht1.le ht2.le⟩

private lemma lintegral_toSphere_one_add {k : ℕ} (hk : 1 ≤ k)
    {G : EuclideanSpace ℝ (Fin (1 + k)) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω : sphere (0 : EuclideanSpace ℝ (Fin (1 + k))) 1, G ω
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (1 + k)))).toSphere =
      ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
        ENNReal.ofReal ((1 - ‖x‖ ^ 2) ^ (((k : ℝ) - 2) / 2)) *
          ∫⁻ ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1, G (euclideanCodimSlice 1 k x ζ)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere := by
  have : Nontrivial (EuclideanSpace ℝ (Fin k)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  let swap1 : WithLp 2 (EuclideanSpace ℝ (Fin k) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (1 + k)) :=
    { toFun := fun p ↦ (euclideanSplitAddEquiv 1 k).symm
        (WithLp.toLp 2 (finOneLinearIsometry.symm p.snd, p.fst))
      invFun := fun z ↦
        let s := euclideanSplitAddEquiv 1 k z
        WithLp.toLp 2 (s.snd, finOneLinearIsometry s.fst)
      map_add' := fun _ _ ↦ by
        apply (euclideanSplitAddEquiv 1 k).injective
        simp only [LinearIsometryEquiv.apply_symm_apply, map_add]
        apply WithLp.ofLp_injective 2; ext <;> rfl
      map_smul' := fun _ _ ↦ by
        apply (euclideanSplitAddEquiv 1 k).injective
        simp only [LinearIsometryEquiv.apply_symm_apply, map_smul]
        apply WithLp.ofLp_injective 2; ext <;> rfl
      left_inv := fun _ ↦ by
        simp only [LinearIsometryEquiv.apply_symm_apply]; apply WithLp.ofLp_injective 2; ext <;> rfl
      right_inv := fun z ↦ by
        ext i; refine Fin.addCases (fun i₁ ↦ ?_) (fun j ↦ ?_) i
        · rw [Subsingleton.elim i₁ 0, euclideanSplitAddEquiv_symm_apply_castAdd]; rfl
        · rw [euclideanSplitAddEquiv_symm_apply_natAdd]; rfl
      norm_map' := fun p ↦ by
        change ‖(euclideanSplitAddEquiv 1 k).symm
          (WithLp.toLp 2 (finOneLinearIsometry.symm p.snd, p.fst))‖ = ‖p‖
        rw [LinearIsometryEquiv.norm_map, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
        change ‖finOneLinearIsometry.symm p.snd‖ ^ 2 + ‖p.fst‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2
        rw [LinearIsometryEquiv.norm_map, add_comm] }
  have hmap_sph :
      ((volume : Measure (WithLp 2 (EuclideanSpace ℝ (Fin k) × ℝ))).toSphere).map
        (Subtype.map swap1 fun _ hx ↦ by simpa using hx) =
      (volume : Measure (EuclideanSpace ℝ (Fin (1 + k)))).toSphere := by
    rw [LinearIsometryEquiv.map_toSphere, swap1.measurePreserving.map_eq]
  rw [← hmap_sph,
    lintegral_map (f := fun ω : sphere (0 : EuclideanSpace ℝ (Fin (1 + k))) 1 ↦ G ω)
      (hG.comp measurable_subtypeVal) (swap1.continuous.measurable.subtype_map _)]
  change ∫⁻ ω : sphere (0 : WithLp 2 (EuclideanSpace ℝ (Fin k) × ℝ)) 1,
      (G ∘ swap1 ∘ Subtype.val) ω ∂(volume : Measure _).toSphere = _
  rw [lintegral_toSphere_withLp_prod (E' := EuclideanSpace ℝ (Fin k))
      (hG.comp (swap1.continuous.measurable.comp measurable_subtypeVal)),
    finrank_euclideanSpace_fin]
  let Φ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal ((1 - t ^ 2) ^ (((k : ℝ) - 2) / 2)) *
    ∫⁻ ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
      G (euclideanCodimSlice 1 k (finOneLinearIsometry.symm t) ζ)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere
  have htrans_t :
      ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
          ENNReal.ofReal ((1 - ‖x‖ ^ 2) ^ (((k : ℝ) - 2) / 2)) *
            ∫⁻ ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1, G (euclideanCodimSlice 1 k x ζ)
              ∂(volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere =
        ∫⁻ t in Ioo (-1 : ℝ) 1, Φ t := by
    rw [← setLIntegral_unitBall_fin_one Φ]
    refine setLIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_; dsimp only [Φ]
    rw [LinearIsometryEquiv.symm_apply_apply,
      show (finOneLinearIsometry x) ^ 2 = ‖x‖ ^ 2 by
        rw [← LinearIsometryEquiv.norm_map finOneLinearIsometry x, Real.norm_eq_abs, sq_abs]]
  have hinj_sin : InjOn Real.sin (Ioo (-Real.pi / 2) (Real.pi / 2)) :=
    Real.injOn_sin.mono fun s hs ↦ mem_Icc.mpr ⟨by linarith [hs.1], hs.2.le⟩
  rw [htrans_t, ← image_sin_Ioo_neg_pi_div_two,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun s _ ↦ (Real.hasDerivAt_sin s).hasDerivWithinAt) hinj_sin]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hcos_pos : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], hs.2⟩
  dsimp only [Φ, Function.comp_apply]
  have hslice_eq (ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
      swap1 (sphereSliceProd ζ s : _) =
      euclideanCodimSlice 1 k (finOneLinearIsometry.symm (Real.sin s)) ζ := by
    dsimp [swap1]; rw [euclideanCodimSlice_def]; congr 1
    apply WithLp.ofLp_injective 2; ext : 1; · rfl
    change Real.cos s • (ζ : EuclideanSpace ℝ (Fin k)) = _
    rw [LinearIsometryEquiv.norm_map, Real.norm_eq_abs, sq_abs, (Real.cos_sq' s).symm,
      Real.sqrt_sq hcos_pos.le]
  simp_rw [hslice_eq]
  rw [← mul_assoc, abs_of_pos hcos_pos, (Real.cos_sq' s).symm,
    ← Real.rpow_natCast (Real.cos s) 2, ← Real.rpow_mul hcos_pos.le,
    show (2 : ℕ) * (((k : ℝ) - 2) / 2) = (k : ℝ) - 2 by push_cast; ring,
    ← ENNReal.ofReal_mul hcos_pos.le]
  congr 2
  rw [← Real.rpow_natCast, Nat.cast_sub hk, Nat.cast_one,
    show (k : ℝ) - 1 = 1 + ((k : ℝ) - 2) by ring, Real.rpow_add hcos_pos, Real.rpow_one]

private lemma image_inv_mul_Ioo {R : ℝ} (hR : 0 < R) :
    (fun t : ℝ ↦ R⁻¹ * t) '' Ioo (-R) R = Ioo (-1 : ℝ) 1 := by
  ext s; simp only [mem_image, mem_Ioo]
  exact ⟨fun ⟨t, ⟨ht1, ht2⟩, h⟩ ↦ h ▸ ⟨(lt_inv_mul_iff₀ hR).mpr (by linarith),
      (inv_mul_lt_iff₀ hR).mpr (by linarith)⟩,
    fun ⟨hs1, hs2⟩ ↦ ⟨R * s, ⟨by nlinarith, by nlinarith⟩, by field_simp [hR.ne']⟩⟩

private lemma lintegral_toSphere_succ_fiber {m k : ℕ} (hk : 1 ≤ k)
    {G : EuclideanSpace ℝ (Fin ((m + 1) + k)) → ℝ≥0∞} (hG : Measurable G)
    (x' : EuclideanSpace ℝ (Fin m)) (hx' : x' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1) :
    ENNReal.ofReal ((1 - ‖x'‖ ^ 2) ^ ((((1 + k : ℕ) : ℝ) - 2) / 2)) *
      (∫⁻ η : sphere (0 : EuclideanSpace ℝ (Fin (1 + k))) 1,
        (G ∘ euclideanFinCongr (Nat.add_assoc m 1 k).symm)
          (euclideanCodimSlice m (1 + k) x' η)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (1 + k)))).toSphere) =
    ∫⁻ t : ℝ in Ioo (-Real.sqrt (1 - ‖x'‖ ^ 2)) (Real.sqrt (1 - ‖x'‖ ^ 2)),
      ENNReal.ofReal ((1 - (‖x'‖ ^ 2 + t ^ 2)) ^ (((k : ℝ) - 2) / 2)) *
        ∫⁻ ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
          G (euclideanCodimSlice (m + 1) k
            ((euclideanSpaceSuccEquiv m).symm (WithLp.toLp 2 (x', t))) ζ)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere := by
  have hx'_lt : ‖x'‖ < 1 := mem_ball_zero_iff.mp hx'
  have ha_pos : 0 < 1 - ‖x'‖ ^ 2 := by nlinarith [norm_nonneg x']
  set a : ℝ := 1 - ‖x'‖ ^ 2
  set R : ℝ := Real.sqrt a
  have hR_pos : 0 < R := Real.sqrt_pos.mpr ha_pos
  let assocEquiv := euclideanFinCongr (Nat.add_assoc m 1 k).symm
  let G₁ : EuclideanSpace ℝ (Fin (1 + k)) → ℝ≥0∞ := fun y ↦
    G (assocEquiv ((euclideanSplitAddEquiv m (1 + k)).symm (WithLp.toLp 2 (x', R • y))))
  have hG₁_meas : Measurable G₁ :=
    hG.comp (assocEquiv.continuous.measurable.comp
      ((euclideanSplitAddEquiv m (1 + k)).symm.continuous.measurable.comp
        ((WithLp.prod_continuous_toLp 2 _ _).measurable.comp
          (measurable_const.prodMk (measurable_id.const_smul R)))))
  change ENNReal.ofReal (a ^ ((((1 + k : ℕ) : ℝ) - 2) / 2)) *
    (∫⁻ η : sphere (0 : EuclideanSpace ℝ (Fin (1 + k))) 1, G₁ η
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (1 + k)))).toSphere) = _
  rw [lintegral_toSphere_one_add hk hG₁_meas]
  let Ψ : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal ((1 - s ^ 2) ^ (((k : ℝ) - 2) / 2)) *
    ∫⁻ ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
      G₁ (euclideanCodimSlice 1 k (finOneLinearIsometry.symm s) ζ)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere
  have hΨ_meas : Measurable Ψ := by
    refine ((measurable_const.sub (measurable_id.pow_const 2)).pow_const _).ennreal_ofReal.mul ?_
    exact (hG₁_meas.comp ((measurable_euclideanCodimSlice 1 k).comp
      ((finOneLinearIsometry.symm.continuous.measurable.comp measurable_fst).prodMk
        measurable_snd))).lintegral_prod_right'
  have htrans_s :
      ∫⁻ u in ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
          ENNReal.ofReal ((1 - ‖u‖ ^ 2) ^ (((k : ℝ) - 2) / 2)) *
            ∫⁻ ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1, G₁ (euclideanCodimSlice 1 k u ζ)
              ∂(volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere =
        ∫⁻ s in Ioo (-1 : ℝ) 1, Ψ s := by
    rw [← setLIntegral_unitBall_fin_one Ψ]
    refine setLIntegral_congr_fun measurableSet_ball fun u _ ↦ ?_; dsimp only [Ψ]
    rw [LinearIsometryEquiv.symm_apply_apply, show (finOneLinearIsometry u) ^ 2 = ‖u‖ ^ 2 by
      rw [← LinearIsometryEquiv.norm_map finOneLinearIsometry u, Real.norm_eq_abs, sq_abs]]
  have hΨ_lin : Measurable (fun t : ℝ ↦ ENNReal.ofReal |R⁻¹| * Ψ (R⁻¹ * t)) :=
    (hΨ_meas.comp (measurable_const.mul measurable_id')).const_mul _
  rw [htrans_s, ← image_inv_mul_Ioo hR_pos,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun t _ ↦ ((hasDerivAt_id' t).const_mul R⁻¹).hasDerivWithinAt.congr_deriv (mul_one _))
      ((mul_right_injective₀ (inv_ne_zero hR_pos.ne')).injOn),
    ← lintegral_const_mul _ hΨ_lin]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have ht_sq : t ^ 2 < a := by
    have hsq := sq_lt_sq.mpr ((abs_lt.mpr ht).trans_eq (abs_of_pos hR_pos).symm)
    rwa [Real.sq_sqrt ha_pos.le] at hsq
  have hb_pos : 0 < a - t ^ 2 := sub_pos.mpr ht_sq
  have h1s : 1 - (R⁻¹ * t) ^ 2 = (a - t ^ 2) / a := by
    rw [mul_pow, inv_pow, Real.sq_sqrt ha_pos.le]; field_simp [ha_pos.ne']
  dsimp only [Ψ]
  have hvec (ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
      assocEquiv ((euclideanSplitAddEquiv m (1 + k)).symm
        (WithLp.toLp 2 (x', R • euclideanCodimSlice 1 k (finOneLinearIsometry.symm (R⁻¹ * t)) ζ))) =
      euclideanCodimSlice (m + 1) k
        ((euclideanSpaceSuccEquiv m).symm (WithLp.toLp 2 (x', t))) ζ := by
    ext idx; rw [euclideanFinCongr_apply]
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · rw [euclideanCodimSlice_castAdd]
      refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
      · rw [euclideanSpaceSuccEquiv_symm_apply_last]
        have hidx : finCongr (Nat.add_assoc m 1 k).symm.symm (Fin.castAdd k (Fin.last m)) =
            Fin.natAdd m (Fin.castAdd k (0 : Fin 1)) := by ext; simp
        rw [hidx, euclideanSplitAddEquiv_symm_apply_natAdd]
        change R * euclideanCodimSlice 1 k (finOneLinearIsometry.symm (R⁻¹ * t)) ζ
          (Fin.castAdd k (0 : Fin 1)) = t
        rw [euclideanCodimSlice_castAdd]; change R * (R⁻¹ * t) = t; field_simp [hR_pos.ne']
      · rw [euclideanSpaceSuccEquiv_symm_apply_castSucc]
        have hidx : finCongr (Nat.add_assoc m 1 k).symm.symm (Fin.castAdd k i₀.castSucc) =
            Fin.castAdd (1 + k) i₀ := by ext; simp [Fin.val_castSucc]
        rw [hidx, euclideanSplitAddEquiv_symm_apply_castAdd]; rfl
    · rw [euclideanCodimSlice_natAdd]
      have hidx : finCongr (Nat.add_assoc m 1 k).symm.symm (Fin.natAdd (m + 1) j) =
          Fin.natAdd m (Fin.natAdd 1 j) := by ext; simp [Nat.add_assoc]
      rw [hidx, euclideanSplitAddEquiv_symm_apply_natAdd]
      change R * euclideanCodimSlice 1 k (finOneLinearIsometry.symm (R⁻¹ * t)) ζ
        (Fin.natAdd 1 j) = _
      rw [euclideanCodimSlice_natAdd]
      have hnorm_u : ‖finOneLinearIsometry.symm (R⁻¹ * t)‖ ^ 2 = (R⁻¹ * t) ^ 2 := by
        rw [LinearIsometryEquiv.norm_map, Real.norm_eq_abs, sq_abs]
      have hnorm_xt :
          1 - ‖(euclideanSpaceSuccEquiv m).symm (WithLp.toLp 2 (x', t))‖ ^ 2 = a - t ^ 2 := by
        rw [LinearIsometryEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2]
        change 1 - (‖x'‖ ^ 2 + ‖t‖ ^ 2) = (1 - ‖x'‖ ^ 2) - t ^ 2
        rw [Real.norm_eq_abs, sq_abs]; ring
      rw [hnorm_u, h1s, hnorm_xt, Real.sqrt_div hb_pos.le, ← mul_assoc,
        mul_div_cancel₀ _ hR_pos.ne']
  dsimp only [G₁]; simp_rw [hvec]
  rw [abs_of_pos (inv_pos.mpr hR_pos), h1s, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ha_pos.le _),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg ha_pos.le _) (inv_nonneg.mpr hR_pos.le))]
  congr 2
  have hR_inv : R⁻¹ = a ^ (-(1 : ℝ) / 2) := by
    dsimp [R]; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ha_pos.le, neg_div]
  rw [hR_inv, Real.div_rpow hb_pos.le ha_pos.le, ← Real.rpow_add ha_pos,
    show (((1 + k : ℕ) : ℝ) - 2) / 2 + -(1 : ℝ) / 2 = ((k : ℝ) - 2) / 2 by push_cast; ring,
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos ha_pos _).ne']
  congr 1; dsimp [a]; ring

/-- **Codimension-`m` nonnegative sphere slice integration (`ℝ≥0∞`)**. -/
theorem lintegral_toSphere_fin_add {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {G : EuclideanSpace ℝ (Fin (m + k)) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω : sphere (0 : EuclideanSpace ℝ (Fin (m + k))) 1, G ω
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + k)))).toSphere =
      ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin m)) 1,
        ENNReal.ofReal ((1 - ‖x‖ ^ 2) ^ (((k : ℝ) - 2) / 2)) *
          ∫⁻ ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1, G (euclideanCodimSlice m k x ζ)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere := by
  induction m, hm using Nat.le_induction generalizing k with
  | base => exact lintegral_toSphere_one_add hk hG
  | succ m _ ih =>
    let assocEquiv := euclideanFinCongr (Nat.add_assoc m 1 k).symm
    have hmap_assoc : ((volume : Measure (EuclideanSpace ℝ (Fin (m + (1 + k))))).toSphere).map
        (Subtype.map assocEquiv fun _ hx ↦ by simpa using hx) =
        (volume : Measure (EuclideanSpace ℝ (Fin ((m + 1) + k)))).toSphere := by
      rw [LinearIsometryEquiv.map_toSphere, assocEquiv.measurePreserving.map_eq]
    rw [← hmap_assoc,
      lintegral_map (f := fun ω : sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + k))) 1 ↦ G ω)
        (hG.comp measurable_subtypeVal) (assocEquiv.continuous.measurable.subtype_map _)]
    change ∫⁻ ω : sphere (0 : EuclideanSpace ℝ (Fin (m + (1 + k)))) 1,
        (G ∘ assocEquiv) ω ∂(volume : Measure _).toSphere = _
    rw [ih (by omega : 1 ≤ 1 + k) (hG.comp assocEquiv.continuous.measurable),
      setLIntegral_congr_fun measurableSet_ball (lintegral_toSphere_succ_fiber hk hG)]
    let Ψ₂ : EuclideanSpace ℝ (Fin m) × ℝ → ℝ≥0∞ := fun p ↦
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1).indicator
        (fun x ↦ ENNReal.ofReal ((1 - ‖x‖ ^ 2) ^ (((k : ℝ) - 2) / 2)) *
          ∫⁻ ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1, G (euclideanCodimSlice (m + 1) k x ζ)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere)
        ((euclideanSpaceSuccEquiv m).symm (WithLp.toLp 2 p))
    have hsub_meas : Measurable (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦
        (euclideanSpaceSuccEquiv m).symm (WithLp.toLp 2 p)) :=
      (euclideanSpaceSuccEquiv m).symm.continuous.measurable.comp
        (WithLp.prod_continuous_toLp 2 _ _).measurable
    have hΨ₂_meas : Measurable Ψ₂ :=
      Measurable.indicator
        ((((measurable_codimBallWeight (m + 1) k).ennreal_ofReal).comp hsub_meas).mul
          (((hG.comp (measurable_euclideanCodimSlice (m + 1) k)).lintegral_prod_right').comp
            hsub_meas))
        (measurableSet_ball.preimage hsub_meas)
    rw [show ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        ENNReal.ofReal ((1 - ‖x‖ ^ 2) ^ (((k : ℝ) - 2) / 2)) *
          ∫⁻ ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1, G (euclideanCodimSlice (m + 1) k x ζ)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere =
        ∫⁻ p : EuclideanSpace ℝ (Fin m) × ℝ, Ψ₂ p by
      rw [← lintegral_indicator measurableSet_ball,
        ← (measurePreserving_euclideanSpaceSuccEquiv_symm m).lintegral_comp_emb
          (euclideanSpaceSuccEquiv m).symm.toMeasurableEquiv.measurableEmbedding,
        ← (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin m)) ℝ).lintegral_comp_emb
          (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)).measurableEmbedding],
      Measure.volume_eq_prod, lintegral_prod Ψ₂ hΨ₂_meas.aemeasurable,
      ← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun x' ↦ ?_
    by_cases hx' : x' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1
    · rw [indicator_of_mem hx', ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun t ↦ ?_
      have hx'_lt : ‖x'‖ < 1 := mem_ball_zero_iff.mp hx'
      have ha_pos : 0 < 1 - ‖x'‖ ^ 2 := by nlinarith [norm_nonneg x']
      have hnorm_sq : ‖(euclideanSpaceSuccEquiv m).symm (WithLp.toLp 2 (x', t))‖ ^ 2 =
          ‖x'‖ ^ 2 + t ^ 2 := by
        rw [LinearIsometryEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2]
        change ‖x'‖ ^ 2 + ‖t‖ ^ 2 = _; rw [Real.norm_eq_abs, sq_abs]
      have hmem_iff : (euclideanSpaceSuccEquiv m).symm (WithLp.toLp 2 (x', t)) ∈
          ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↔
          t ∈ Ioo (-Real.sqrt (1 - ‖x'‖ ^ 2)) (Real.sqrt (1 - ‖x'‖ ^ 2)) := by
        rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), hnorm_sq, mem_Ioo, ← abs_lt]
        refine ⟨fun hlt ↦ ?_, fun htabs ↦ ?_⟩
        · have htsq : t ^ 2 < (Real.sqrt (1 - ‖x'‖ ^ 2)) ^ 2 := by
            rw [Real.sq_sqrt ha_pos.le]; linarith
          exact (sq_lt_sq.mp htsq).trans_eq (abs_of_pos (Real.sqrt_pos.mpr ha_pos))
        · have htsq := sq_lt_sq.mpr (htabs.trans_eq (abs_of_pos (Real.sqrt_pos.mpr ha_pos)).symm)
          rw [Real.sq_sqrt ha_pos.le] at htsq; linarith
      dsimp only [Ψ₂]
      by_cases ht : t ∈ Ioo (-Real.sqrt (1 - ‖x'‖ ^ 2)) (Real.sqrt (1 - ‖x'‖ ^ 2))
      · rw [indicator_of_mem ht, indicator_of_mem (hmem_iff.mpr ht), hnorm_sq]
      · rw [indicator_of_notMem ht, indicator_of_notMem (mt hmem_iff.mp ht)]
    · rw [indicator_of_notMem hx']
      have hzero : ∀ t : ℝ, Ψ₂ (x', t) = 0 := fun t ↦ by
        refine indicator_of_notMem (fun hmem ↦ hx' ?_) _
        rw [mem_ball_zero_iff] at hmem ⊢
        have hsq : ‖x'‖ ^ 2 + t ^ 2 < 1 := by
          have := (sq_lt_one_iff₀ (norm_nonneg _)).mpr hmem
          rw [LinearIsometryEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2] at this
          simpa [Real.norm_eq_abs, sq_abs] using this
        exact (sq_lt_one_iff₀ (norm_nonneg x')).mp (by nlinarith [sq_nonneg t])
      simp [hzero]

private lemma isFiniteMeasure_codimBallMeasure {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    IsFiniteMeasure (codimBallMeasure m k) := by
  refine ⟨?_⟩
  have h1 := lintegral_toSphere_fin_add hm hk (G := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
  simp only [lintegral_const, one_mul] at h1
  rw [lintegral_mul_const _ ((measurable_codimBallWeight m k).ennreal_ofReal)] at h1
  have hmass_eq : codimBallMeasure m k univ =
      ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin m)) 1,
        ENNReal.ofReal ((1 - ‖x‖ ^ 2) ^ (((k : ℝ) - 2) / 2)) := by
    rw [codimBallMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← hmass_eq] at h1
  have hSk_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere univ := by
    rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin, ENNReal.ofReal_pos]
    have hk_pos : (0 : ℝ) < (k : ℝ) / 2 := div_pos (Nat.cast_pos.mpr (by omega)) two_pos
    positivity
  by_contra htop
  rw [eq_top_iff.mpr (not_lt.mp htop), ENNReal.top_mul hSk_pos.ne'] at h1
  exact (measure_lt_top (volume : Measure (EuclideanSpace ℝ (Fin (m + k)))).toSphere univ).ne h1

private lemma toSphere_fin_add_eq_map {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (volume : Measure (EuclideanSpace ℝ (Fin (m + k)))).toSphere =
      ((codimBallMeasure m k).prod
        (volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere).map
        (fun p ↦ sliceSphere m k p.1 p.2) := by
  have := isFiniteMeasure_codimBallMeasure hm hk
  have hemb := MeasurableEmbedding.subtypeVal
    (isClosed_sphere (x := (0 : EuclideanSpace ℝ (Fin (m + k)))) (ε := 1)).measurableSet
  ext S hS; rw [Measure.map_apply (measurable_sliceSphere m k) hS]
  let G : EuclideanSpace ℝ (Fin (m + k)) → ℝ≥0∞ := (Subtype.val '' S).indicator (fun _ ↦ 1)
  have hG_meas : Measurable G := measurable_const.indicator (hemb.measurableSet_image.mpr hS)
  have hLHS : ∫⁻ ω : sphere (0 : EuclideanSpace ℝ (Fin (m + k))) 1, G ω
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + k)))).toSphere =
      (volume : Measure (EuclideanSpace ℝ (Fin (m + k)))).toSphere S := by
    have hcon : (fun ω : sphere (0 : EuclideanSpace ℝ (Fin (m + k))) 1 ↦ G ω) = S.indicator 1 := by
      ext ω; by_cases hω : ω ∈ S <;> simp [G, hω]
    rw [hcon, lintegral_indicator_one hS]
  rw [← hLHS, lintegral_toSphere_fin_add hm hk hG_meas]
  let H : EuclideanSpace ℝ (Fin m) × sphere (0 : EuclideanSpace ℝ (Fin k)) 1 → ℝ≥0∞ :=
    ((fun p ↦ sliceSphere m k p.1 p.2) ⁻¹' S).indicator 1
  have hH_meas : Measurable H :=
    measurable_const.indicator (hS.preimage (measurable_sliceSphere m k))
  rw [← lintegral_indicator_one (hS.preimage (measurable_sliceSphere m k)),
    lintegral_prod H hH_meas.aemeasurable, codimBallMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_codimBallWeight m k).ennreal_ofReal
      hH_meas.lintegral_prod_right']
  refine setLIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
  congr 1; refine lintegral_congr fun ζ ↦ ?_; dsimp only [G, H]
  have hcoe := coe_sliceSphere_of_mem_ball hx ζ
  by_cases hmem : sliceSphere m k x ζ ∈ S
  · simp [hmem, show euclideanCodimSlice m k x ζ ∈ Subtype.val '' S from
      ⟨sliceSphere m k x ζ, hmem, hcoe⟩]
  · have hnimg : euclideanCodimSlice m k x ζ ∉ Subtype.val '' S := fun ⟨ω, hωS, hωeq⟩ ↦
      hmem (Subtype.ext (hcoe.trans hωeq.symm) ▸ hωS)
    simp [hmem, hnimg]

/-- **Codimension-`m` Bochner sphere slice integration formula**:
for `1 ≤ m`, `1 ≤ k`, and any `g : EuclideanSpace ℝ (Fin (m + k)) → F` whose restriction to
`S^{m+k-1}` is `volume.toSphere`-integrable, integrating `g` over `S^{m+k-1}` equals integrating
`(1 - ‖x‖^2)^((k - 2) / 2) • ∫_{S^{k-1}} g(x, √(1 - ‖x‖^2)ζ) dσ` over `x ∈ B_m(0, 1)`. -/
theorem integral_toSphere_fin_add {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : EuclideanSpace ℝ (Fin (m + k)) → F}
    (hg : Integrable (fun ω : sphere (0 : EuclideanSpace ℝ (Fin (m + k))) 1 ↦ g ω)
      (volume : Measure (EuclideanSpace ℝ (Fin (m + k)))).toSphere) :
    ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin (m + k))) 1, g ω
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + k)))).toSphere =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) 1, (1 - ‖x‖ ^ 2) ^ (((k : ℝ) - 2) / 2) •
        ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1, g (euclideanCodimSlice m k x ζ)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere := by
  have := isFiniteMeasure_codimBallMeasure hm hk
  let g_sph : sphere (0 : EuclideanSpace ℝ (Fin (m + k))) 1 → F := fun ω ↦ g ω
  have hg' : Integrable g_sph (volume : Measure (EuclideanSpace ℝ (Fin (m + k)))).toSphere := hg
  rw [toSphere_fin_add_eq_map hm hk] at hg'
  have hint : Integrable
      (fun x : EuclideanSpace ℝ (Fin m) × sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
        g_sph (sliceSphere m k x.1 x.2))
      ((codimBallMeasure m k).prod (volume : Measure _).toSphere) :=
    (integrable_map_measure hg'.1 (measurable_sliceSphere m k).aemeasurable).mp hg'
  change ∫ ω, g_sph ω ∂(volume : Measure _).toSphere = _
  rw [toSphere_fin_add_eq_map hm hk,
    integral_map (measurable_sliceSphere m k).aemeasurable hg'.1,
    integral_prod _ hint, codimBallMeasure,
    integral_withDensity_eq_integral_toReal_smul (measurable_codimBallWeight m k).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
  have hx_lt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (by nlinarith [norm_nonneg x]) _)]
  congr 1; refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
  dsimp only [g_sph]; rw [coe_sliceSphere_of_mem_ball hx ζ]

/-- **Real-valued codimension-`m` sphere slice integration formula (`volume.toSphere`)**:
for `1 ≤ m`, `1 ≤ k`, and `Integrable (fun ω : sphere 0 1 ↦ g ω) volume.toSphere`, integrating `g`
over `S^{m+k-1}` equals integrating `(1 - ‖x‖^2)^((k - 2) / 2)` times the `S^{k-1}` slice integral
over `x ∈ B_m(0, 1)`. -/
theorem integral_toSphere_fin_add_real {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {g : EuclideanSpace ℝ (Fin (m + k)) → ℝ}
    (hg : Integrable (fun ω : sphere (0 : EuclideanSpace ℝ (Fin (m + k))) 1 ↦ g ω)
      (volume : Measure (EuclideanSpace ℝ (Fin (m + k)))).toSphere) :
    ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin (m + k))) 1, g ω
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + k)))).toSphere =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) 1, (1 - ‖x‖ ^ 2) ^ (((k : ℝ) - 2) / 2) *
        ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1, g (euclideanCodimSlice m k x ζ)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere := by
  simpa only [smul_eq_mul] using integral_toSphere_fin_add hm hk hg

/-- Continuous-on-sphere specialization of `integral_toSphere_fin_add_real`. -/
theorem integral_toSphere_fin_add_of_continuousOn {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {g : EuclideanSpace ℝ (Fin (m + k)) → ℝ}
    (hg : ContinuousOn g (sphere (0 : EuclideanSpace ℝ (Fin (m + k))) 1)) :
    ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin (m + k))) 1, g ω
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + k)))).toSphere =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) 1, (1 - ‖x‖ ^ 2) ^ (((k : ℝ) - 2) / 2) *
        ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1, g (euclideanCodimSlice m k x ζ)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere :=
  integral_toSphere_fin_add_real hm hk hg.integrable_toSphere

private lemma integrable_toSphere_iff_uniformSphereMeasure {d : ℕ} (hd : 1 ≤ d)
    {F : Type*} [NormedAddCommGroup F]
    {g : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → F} :
    Integrable g (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ↔
      Integrable g (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  rw [TauCeti.Probability.uniformSphereMeasure_def,
    integrable_smul_measure (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
      (ENNReal.inv_ne_top.mpr (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)))]

/-- **Normalized codimension-`m` sphere slice integration (`uniformSphereMeasure`)**. -/
theorem integral_uniformSphereMeasure_fin_add {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {g : EuclideanSpace ℝ (Fin (m + k)) → ℝ}
    (hg : Integrable (fun ω : sphere (0 : EuclideanSpace ℝ (Fin (m + k))) 1 ↦ g ω)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + k))))) :
    ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin (m + k))) 1, g ω
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + k))) =
      (TauCeti.roundSphereVolume (k - 1) / TauCeti.roundSphereVolume (m + k - 1)) *
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) 1, (1 - ‖x‖ ^ 2) ^ (((k : ℝ) - 2) / 2) *
          ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1, g (euclideanCodimSlice m k x ζ)
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin k)) := by
  have hg_sph := (integrable_toSphere_iff_uniformSphereMeasure (by omega : 1 ≤ m + k)).mp hg
  have hSk_pos : 0 < TauCeti.roundSphereVolume (k - 1) := TauCeti.roundSphereVolume_pos (k - 1)
  rw [TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
    ← Measure.real, toSphere_real_univ_eq_roundSphereVolume_pred (by omega : 1 ≤ m + k),
    smul_eq_mul, integral_toSphere_fin_add_real hm hk hg_sph]
  have hinner (x : EuclideanSpace ℝ (Fin m)) :
      ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1, g (euclideanCodimSlice m k x ζ)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere =
        TauCeti.roundSphereVolume (k - 1) * ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
          g (euclideanCodimSlice m k x ζ)
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin k)) := by
    rw [TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
      ← Measure.real, toSphere_real_univ_eq_roundSphereVolume_pred hk,
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hSk_pos.ne', one_mul]
  simp_rw [hinner]
  rw [show ∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) 1, (1 - ‖x‖ ^ 2) ^ (((k : ℝ) - 2) / 2) *
      (TauCeti.roundSphereVolume (k - 1) * ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
        g (euclideanCodimSlice m k x ζ)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin k))) =
      TauCeti.roundSphereVolume (k - 1) * ∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) 1,
        (1 - ‖x‖ ^ 2) ^ (((k : ℝ) - 2) / 2) * ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
          g (euclideanCodimSlice m k x ζ)
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin k)) by
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_ball fun _ _ ↦ by ring]
  ring

/-- Continuous-on-sphere specialization of `integral_uniformSphereMeasure_fin_add`. -/
theorem integral_uniformSphereMeasure_fin_add_of_continuousOn {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {g : EuclideanSpace ℝ (Fin (m + k)) → ℝ}
    (hg : ContinuousOn g (sphere (0 : EuclideanSpace ℝ (Fin (m + k))) 1)) :
    ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin (m + k))) 1, g ω
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + k))) =
      (TauCeti.roundSphereVolume (k - 1) / TauCeti.roundSphereVolume (m + k - 1)) *
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) 1, (1 - ‖x‖ ^ 2) ^ (((k : ℝ) - 2) / 2) *
          ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1, g (euclideanCodimSlice m k x ζ)
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin k)) :=
  integral_uniformSphereMeasure_fin_add hm hk
    ((integrable_toSphere_iff_uniformSphereMeasure (by omega)).mpr hg.integrable_toSphere)

/-- Lebesgue integrability of `(1 - ‖x‖^2)^((k - 2) / 2) * f x` on `ball 0 1 ⊆ ℝ^m` from
`uniformSphereMeasure` integrability of `ω ↦ f ((euclideanSplitAddEquiv m k ω).fst)`. -/
theorem integrableOn_unitBall_rpow_mul_of_uniformSphereMeasure {m k : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : Integrable (fun ω : sphere (0 : EuclideanSpace ℝ (Fin (m + k))) 1 ↦
        f (euclideanSplitAddEquiv m k ω).fst)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + k))))) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin m) ↦ (1 - ‖x‖ ^ 2) ^ (((k : ℝ) - 2) / 2) * f x)
      (ball (0 : EuclideanSpace ℝ (Fin m)) 1) volume := by
  have := isFiniteMeasure_codimBallMeasure hm hk
  have hf_sph := (integrable_toSphere_iff_uniformSphereMeasure (by omega : 1 ≤ m + k)).mp hf
  rw [toSphere_fin_add_eq_map hm hk] at hf_sph
  have hint_left :=
    ((integrable_map_measure hf_sph.1 (measurable_sliceSphere m k).aemeasurable).mp
      hf_sph).integral_prod_left
  have hSk_pos : 0 < TauCeti.roundSphereVolume (k - 1) := TauCeti.roundSphereVolume_pos (k - 1)
  have hae_ball : ∀ᵐ x ∂codimBallMeasure m k, x ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1 := by
    rw [codimBallMeasure, ae_withDensity_iff (measurable_codimBallWeight m k).ennreal_ofReal]
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx _ using hx
  have hint_const_mul : Integrable (fun x ↦ TauCeti.roundSphereVolume (k - 1) * f x)
      (codimBallMeasure m k) := by
    refine hint_left.congr ?_; filter_upwards [hae_ball] with x hx
    have hcon : (fun ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
        f (euclideanSplitAddEquiv m k (sliceSphere m k x ζ : _)).fst) = fun _ ↦ f x := by
      ext ζ; rw [coe_sliceSphere_of_mem_ball hx ζ, euclideanSplitAddEquiv_euclideanCodimSlice_fst]
    dsimp only [Function.comp_apply]
    rw [hcon, integral_const, smul_eq_mul, toSphere_real_univ_eq_roundSphereVolume_pred hk]
  have hint_codim : Integrable f (codimBallMeasure m k) := by
    simpa [inv_mul_cancel_left₀ hSk_pos.ne'] using
      hint_const_mul.const_mul (TauCeti.roundSphereVolume (k - 1))⁻¹
  rw [codimBallMeasure, integrable_withDensity_iff_integrable_smul'
    (measurable_codimBallWeight m k).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hint_codim
  refine hint_codim.congr ?_; filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  have hx_lt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (by nlinarith [norm_nonneg x]) _), smul_eq_mul]

/-- **First-`m`-coordinates block marginal on `S^{m+k-1}`**. -/
theorem integral_uniformSphereMeasure_fin_add_fst {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : Integrable (fun ω : sphere (0 : EuclideanSpace ℝ (Fin (m + k))) 1 ↦
        f (euclideanSplitAddEquiv m k ω).fst)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + k))))) :
    ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin (m + k))) 1, f (euclideanSplitAddEquiv m k ω).fst
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + k))) =
      (TauCeti.roundSphereVolume (k - 1) / TauCeti.roundSphereVolume (m + k - 1)) *
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) 1,
          (1 - ‖x‖ ^ 2) ^ (((k : ℝ) - 2) / 2) * f x := by
  have : Nontrivial (EuclideanSpace ℝ (Fin k)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  rw [integral_uniformSphereMeasure_fin_add hm hk
    (g := fun z ↦ f (euclideanSplitAddEquiv m k z).fst) hf]
  congr 1; refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
  simp [euclideanSplitAddEquiv_euclideanCodimSlice_fst, integral_const]

end CodimSphereSliceIntegration

/-! ### Section 4: First-coordinate, two-coordinate, and planar polar marginals -/

section CoordAndPolarMarginals

private lemma pullback_uniformSphereMeasure_finCongr {a b : ℕ} (h : a = b)
    {g : sphere (0 : EuclideanSpace ℝ (Fin b)) 1 → ℝ}
    (hg : Integrable g (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin b)))) :
    let es : sphere (0 : EuclideanSpace ℝ (Fin a)) 1 → sphere (0 : EuclideanSpace ℝ (Fin b)) 1 :=
      Subtype.map (euclideanFinCongr h) fun _ hx ↦ by simpa using hx
    Integrable (fun ω ↦ g (es ω))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin a))) ∧
    ∫ η, g η ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin b)) =
      ∫ ω, g (es ω) ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin a)) := by
  intro es
  have hes_meas : Measurable es := (euclideanFinCongr h).continuous.measurable.subtype_map _
  have hmap : (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin a))).map es =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin b)) :=
    (euclideanFinCongr h).map_uniformSphereMeasure
  have hg' := hg; rw [← hmap] at hg'
  exact ⟨(integrable_map_measure hg'.1 hes_meas.aemeasurable).mp hg',
    by rw [← hmap, integral_map hes_meas.aemeasurable hg'.1]⟩

/-- **First-coordinate marginal on `S^{n-1}` (`2 ≤ n`)**. -/
theorem integral_uniformSphereMeasure_coord0 {n : ℕ} [NeZero n] (hn : 2 ≤ n) {f : ℝ → ℝ}
    (hf : Integrable (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        f ((η : EuclideanSpace ℝ (Fin n)) 0))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))) :
    ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f ((η : EuclideanSpace ℝ (Fin n)) 0)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      (TauCeti.roundSphereVolume (n - 2) / TauCeti.roundSphereVolume (n - 1)) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) * f t := by
  have hadd : 1 + (n - 1) = n := by omega
  obtain ⟨hf_pull', hLHS⟩ := pullback_uniformSphereMeasure_finCongr hadd hf
  have hcoord (ω : sphere (0 : EuclideanSpace ℝ (Fin (1 + (n - 1)))) 1) :
      euclideanFinCongr hadd ω 0 =
        finOneLinearIsometry (euclideanSplitAddEquiv 1 (n - 1) ω).fst := by
    have h0 : finCongr hadd.symm (0 : Fin n) = Fin.castAdd (n - 1) (0 : Fin 1) := by ext; simp
    rw [euclideanFinCongr_apply, h0]; rfl
  have hf_pull := hf_pull'.congr (ae_of_all _ fun ω ↦ congrArg f (hcoord ω))
  rw [hLHS]; refine (integral_congr_ae (ae_of_all _ fun ω ↦ congrArg f (hcoord ω))).trans ?_
  rw [integral_uniformSphereMeasure_fin_add_fst le_rfl (by omega : 1 ≤ n - 1)
    (f := fun x ↦ f (finOneLinearIsometry x)) hf_pull,
    show n - 1 - 1 = n - 2 by omega, show 1 + (n - 1) - 1 = n - 1 by omega,
    show (((n - 1 : ℕ) : ℝ) - 2) / 2 = ((n : ℝ) - 3) / 2 by
      rw [show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by simpa using Nat.cast_sub (by omega : 1 ≤ n)]
      ring]
  congr 1
  simp_rw [show ∀ x : EuclideanSpace ℝ (Fin 1), ‖x‖ ^ 2 = (finOneLinearIsometry x) ^ 2 from
    fun x ↦ by rw [← LinearIsometryEquiv.norm_map finOneLinearIsometry x, Real.norm_eq_abs, sq_abs]]
  rw [← preimage_finOneLinearIsometry_Ioo,
    finOneLinearIsometry.measurePreserving.setIntegral_preimage_emb
      finOneLinearIsometry.toMeasurableEquiv.measurableEmbedding
      (fun t : ℝ ↦ (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) * f t) (Ioo (-1 : ℝ) 1),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

/-- Continuous-on-`[-1, 1]` specialization of `integral_uniformSphereMeasure_coord0`. -/
theorem integral_uniformSphereMeasure_coord0_of_continuousOn {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f ((η : EuclideanSpace ℝ (Fin n)) 0)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      (TauCeti.roundSphereVolume (n - 2) / TauCeti.roundSphereVolume (n - 1)) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) * f t := by
  have hcont : Continuous
      (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ f ((η : EuclideanSpace ℝ (Fin n)) 0)) := by
    refine hf.comp_continuous ((PiLp.continuous_apply 2 _ 0).comp continuous_subtypeVal) fun η ↦ ?_
    have h1 := congrArg (· ^ 2) (norm_eq_of_mem_sphere η)
    rw [EuclideanSpace.norm_sq_eq, one_pow] at h1
    have hsq : ((η : EuclideanSpace ℝ (Fin n)) 0) ^ 2 ≤ 1 := by
      calc ((η : EuclideanSpace ℝ (Fin n)) 0) ^ 2
          = ‖(η : EuclideanSpace ℝ (Fin n)) 0‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
        _ ≤ ∑ i : Fin n, ‖(η : EuclideanSpace ℝ (Fin n)) i‖ ^ 2 :=
          Finset.single_le_sum (f := fun i : Fin n ↦ ‖(η : EuclideanSpace ℝ (Fin n)) i‖ ^ 2)
            (fun i _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin n))
        _ = 1 := h1
    exact abs_le.mp (by simpa using Real.sqrt_le_sqrt hsq)
  exact integral_uniformSphereMeasure_coord0 hn
    ((integrable_toSphere_iff_uniformSphereMeasure (by omega)).mpr hcont.integrable_toSphere)

private def finTwoProdEquiv : WithLp 2 (ℝ × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := WithLp.toLp 2 ![p.fst, p.snd]
  invFun z := WithLp.toLp 2 (z 0, z 1)
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv _ := by apply WithLp.ofLp_injective 2; ext <;> rfl
  right_inv _ := by ext i; fin_cases i <;> rfl
  norm_map' _ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, WithLp.prod_norm_sq_eq_of_L2]
    rfl

private lemma norm_sq_toLp_polar (r θ : ℝ) :
    ‖(WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = r ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  change ‖r * Real.cos θ‖ ^ 2 + ‖r * Real.sin θ‖ ^ 2 = r ^ 2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ

private lemma setIntegral_ball_fin_two_polar_prod {R : ℝ} (hR : 0 < R)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : IntegrableOn g (ball (0 : EuclideanSpace ℝ (Fin 2)) R) volume) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 * g (WithLp.toLp 2 ![p.1 * Real.cos p.2, p.1 * Real.sin p.2]))
      ((volume.restrict (Ioo (0 : ℝ) R)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) ∧
    ∫ z in ball (0 : EuclideanSpace ℝ (Fin 2)) R, g z =
      ∫ p in Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 * g (WithLp.toLp 2 ![p.1 * Real.cos p.2, p.1 * Real.sin p.2]) := by
  let G : ℝ × ℝ → ℝ := fun q ↦
    ((ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator g) (finTwoProdEquiv (WithLp.toLp 2 q))
  have hG_int : Integrable G volume :=
    ((WithLp.volume_preserving_toLp ℝ ℝ).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurableEmbedding).mpr
      ((finTwoProdEquiv.measurePreserving.integrable_comp_emb
        finTwoProdEquiv.toMeasurableEquiv.measurableEmbedding).mpr
        ((integrable_indicator_iff measurableSet_ball).mpr hg))
  have hZ_eq : ∫ z in ball (0 : EuclideanSpace ℝ (Fin 2)) R, g z = ∫ q : ℝ × ℝ, G q := by
    rw [← integral_indicator measurableSet_ball,
      ← finTwoProdEquiv.measurePreserving.integral_comp
        finTwoProdEquiv.toMeasurableEquiv.measurableEmbedding,
      ← (WithLp.volume_preserving_toLp ℝ ℝ).integral_comp
        (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurableEmbedding]
  have hpol_int : IntegrableOn
      (fun p : ℝ × ℝ ↦ |(fderivPolarCoordSymm p).det| • G (polarCoord.symm p))
      polarCoord.target volume :=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      polarCoord.open_target.measurableSet
      (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
      polarCoord.symm.injOn G).mp hG_int.integrableOn
  have hsub : Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target :=
    fun _ hp ↦ ⟨hp.1.1, hp.2⟩
  have hmeas_SR : MeasurableSet (Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hmem_iff {p : ℝ × ℝ} (hp : p ∈ polarCoord.target) :
      finTwoProdEquiv (WithLp.toLp 2 (polarCoord.symm p)) ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) R ↔
        p ∈ Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi := by
    change WithLp.toLp 2 ![p.1 * Real.cos p.2, p.1 * Real.sin p.2] ∈ ball 0 R ↔ _
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) hR.le, norm_sq_toLp_polar,
      sq_lt_sq₀ hp.1.le hR.le]
    exact ⟨fun hr ↦ ⟨⟨hp.1, hr⟩, hp.2⟩, fun h ↦ h.1.2⟩
  let K : ℝ × ℝ → ℝ := fun q ↦ q.1 * g (WithLp.toLp 2 ![q.1 * Real.cos q.2, q.1 * Real.sin q.2])
  have hcon_target : ∀ p ∈ polarCoord.target, p.1 • G (polarCoord.symm p) =
      (Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi).indicator K p := fun p hp ↦ by
    dsimp only [G, K]
    by_cases hmem : finTwoProdEquiv (WithLp.toLp 2 (polarCoord.symm p)) ∈
        ball (0 : EuclideanSpace ℝ (Fin 2)) R
    · rw [indicator_of_mem hmem, indicator_of_mem ((hmem_iff hp).mp hmem), smul_eq_mul]; rfl
    · rw [indicator_of_notMem hmem, indicator_of_notMem (mt (hmem_iff hp).mpr hmem), smul_zero]
  have hint_SR : IntegrableOn K (Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi) volume :=
    (hpol_int.mono_set hsub).congr_fun (fun p hp ↦ by
      have hpt := hsub hp; dsimp only
      rw [det_fderivPolarCoordSymm, abs_of_pos hpt.1, hcon_target p hpt, indicator_of_mem hp])
      hmeas_SR
  refine ⟨by rwa [Measure.prod_restrict, ← Measure.volume_eq_prod], ?_⟩
  rw [hZ_eq, ← integral_comp_polarCoord_symm G,
    setIntegral_congr_fun polarCoord.open_target.measurableSet hcon_target,
    setIntegral_indicator hmeas_SR, inter_eq_self_of_subset_right hsub]

/-- **Planar polar integration on centered discs (`(r, θ)` order)**. -/
theorem setIntegral_ball_fin_two_polar {R : ℝ} (hR : 0 ≤ R) {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : IntegrableOn g (ball (0 : EuclideanSpace ℝ (Fin 2)) R) volume) :
    ∫ z in ball (0 : EuclideanSpace ℝ (Fin 2)) R, g z =
      ∫ r in (0 : ℝ)..R, r *
        ∫ θ in (-Real.pi)..Real.pi, g (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]) := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos; · simp
  obtain ⟨hint, heq⟩ := setIntegral_ball_fin_two_polar_prod hR_pos hg
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [heq, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hint,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r _ ↦ ?_)
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi]

/-- **Planar polar integration on centered discs (Fubini-swapped `(θ, r)` order)**. -/
theorem setIntegral_ball_fin_two_polar_swap {R : ℝ} (hR : 0 ≤ R) {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : IntegrableOn g (ball (0 : EuclideanSpace ℝ (Fin 2)) R) volume) :
    ∫ z in ball (0 : EuclideanSpace ℝ (Fin 2)) R, g z =
      ∫ θ in (-Real.pi)..Real.pi,
        ∫ r in (0 : ℝ)..R, r * g (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]) := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos; · simp
  obtain ⟨hint, heq⟩ := setIntegral_ball_fin_two_polar_prod hR_pos hg
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [heq, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hint,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun θ _ ↦ ?_)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR]

private lemma integrableOn_unitBall_coord01 {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : Integrable (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        f (WithLp.toLp 2 ![(η : EuclideanSpace ℝ (Fin n)) 0, (η : EuclideanSpace ℝ (Fin n)) 1]))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))) :
    IntegrableOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 - ‖z‖ ^ 2) ^ (((n : ℝ) - 4) / 2) * f z)
      (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) volume ∧
    ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f (WithLp.toLp 2 ![(η : EuclideanSpace ℝ (Fin n)) 0, (η : EuclideanSpace ℝ (Fin n)) 1])
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      (((n : ℝ) - 2) / (2 * Real.pi)) * ∫ z in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (1 - ‖z‖ ^ 2) ^ (((n : ℝ) - 4) / 2) * f z := by
  have hadd : 2 + (n - 2) = n := by omega
  obtain ⟨hf_pull', hLHS⟩ := pullback_uniformSphereMeasure_finCongr hadd hf
  have hcoord (ω : sphere (0 : EuclideanSpace ℝ (Fin (2 + (n - 2)))) 1) :
      (WithLp.toLp 2 ![euclideanFinCongr hadd ω 0,
        euclideanFinCongr hadd ω 1] : EuclideanSpace ℝ (Fin 2)) =
      (euclideanSplitAddEquiv 2 (n - 2) ω).fst := by
    ext i; fin_cases i
    · have h0 : finCongr hadd.symm (0 : Fin n) = Fin.castAdd (n - 2) (0 : Fin 2) := by ext; simp
      change euclideanFinCongr hadd ω 0 = _
      rw [euclideanFinCongr_apply, euclideanSplitAddEquiv_apply_fst_apply, h0]; rfl
    · have h1 : finCongr hadd.symm (1 : Fin n) = Fin.castAdd (n - 2) (1 : Fin 2) := by
        ext; change (1 : Fin n).val = 1
        exact (Fin.val_one' _).trans (Nat.mod_eq_of_lt (by omega))
      change euclideanFinCongr hadd ω 1 = _
      rw [euclideanFinCongr_apply, euclideanSplitAddEquiv_apply_fst_apply, h1]; rfl
  have hf_pull : Integrable
      (fun ω : sphere (0 : EuclideanSpace ℝ (Fin (2 + (n - 2)))) 1 ↦
        f (euclideanSplitAddEquiv 2 (n - 2) ω).fst)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (2 + (n - 2))))) :=
    hf_pull'.congr (ae_of_all _ fun ω ↦ congrArg f (hcoord ω))
  have hexp : (((n - 2 : ℕ) : ℝ) - 2) / 2 = ((n : ℝ) - 4) / 2 := by
    have hc : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by simpa using Nat.cast_sub (by omega : 2 ≤ n)
    rw [hc]; ring
  have hint_ball : IntegrableOn
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 - ‖z‖ ^ 2) ^ (((n : ℝ) - 4) / 2) * f z)
      (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) volume := by
    simpa only [hexp] using
      integrableOn_unitBall_rpow_mul_of_uniformSphereMeasure (by omega : 1 ≤ 2)
        (by omega : 1 ≤ n - 2) hf_pull
  refine ⟨hint_ball, ?_⟩
  rw [hLHS]
  refine (integral_congr_ae (ae_of_all _ fun ω ↦ congrArg f (hcoord ω))).trans ?_
  rw [integral_uniformSphereMeasure_fin_add_fst (by omega : 1 ≤ 2) (by omega : 1 ≤ n - 2) hf_pull,
    roundSphereVolume_pred_div_two_add_pred (k := n - 2) (by omega), hexp,
    show ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 by simpa using Nat.cast_sub (by omega : 2 ≤ n)]

/-- **First-two-coordinate disc marginal on `S^{n-1}` (`3 ≤ n`)**. -/
theorem integral_uniformSphereMeasure_coord01 {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : Integrable (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        f (WithLp.toLp 2 ![(η : EuclideanSpace ℝ (Fin n)) 0, (η : EuclideanSpace ℝ (Fin n)) 1]))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))) :
    ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f (WithLp.toLp 2 ![(η : EuclideanSpace ℝ (Fin n)) 0, (η : EuclideanSpace ℝ (Fin n)) 1])
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      (((n : ℝ) - 2) / (2 * Real.pi)) * ∫ z in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (1 - ‖z‖ ^ 2) ^ (((n : ℝ) - 4) / 2) * f z :=
  (integrableOn_unitBall_coord01 hn hf).2

private lemma integrable_coord01_of_continuousOn {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    Integrable (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        f (WithLp.toLp 2 ![(η : EuclideanSpace ℝ (Fin n)) 0, (η : EuclideanSpace ℝ (Fin n)) 1]))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
  have hproj_cont : Continuous (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (WithLp.toLp 2 ![(η : EuclideanSpace ℝ (Fin n)) 0,
        (η : EuclideanSpace ℝ (Fin n)) 1] : EuclideanSpace ℝ (Fin 2))) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_); fin_cases i
    · exact (PiLp.continuous_apply 2 _ 0).comp continuous_subtypeVal
    · exact (PiLp.continuous_apply 2 _ 1).comp continuous_subtypeVal
  have hcont : Continuous (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      f (WithLp.toLp 2 ![(η : EuclideanSpace ℝ (Fin n)) 0, (η : EuclideanSpace ℝ (Fin n)) 1])) := by
    refine hf.comp_continuous hproj_cont fun η ↦ ?_
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h01 : (0 : Fin n) ≠ (1 : Fin n) := fun hEq ↦ by
      have hv := congrArg Fin.val hEq
      have hv1 : (1 : Fin n).val = 1 := (Fin.val_one' _).trans (Nat.mod_eq_of_lt (by omega))
      rw [show (0 : Fin n).val = 0 from rfl, hv1] at hv; exact zero_ne_one hv
    have h1 := congrArg (· ^ 2) (norm_eq_of_mem_sphere η)
    rw [EuclideanSpace.norm_sq_eq, one_pow] at h1
    calc
      ‖(![(η : EuclideanSpace ℝ (Fin n)) 0, (η : EuclideanSpace ℝ (Fin n)) 1] : Fin 2 → ℝ) 0‖ ^ 2 +
        ‖(![(η : EuclideanSpace ℝ (Fin n)) 0, (η : EuclideanSpace ℝ (Fin n)) 1] : Fin 2 → ℝ) 1‖ ^ 2
        = ∑ i ∈ ({0, 1} : Finset (Fin n)), ‖(η : EuclideanSpace ℝ (Fin n)) i‖ ^ 2 := by
            rw [Finset.sum_pair h01]; rfl
      _ ≤ ∑ i : Fin n, ‖(η : EuclideanSpace ℝ (Fin n)) i‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ = 1 := h1
  exact (integrable_toSphere_iff_uniformSphereMeasure (by omega)).mpr hcont.integrable_toSphere

/-- Continuous-on-closed-disc specialization of `integral_uniformSphereMeasure_coord01`. -/
theorem integral_uniformSphereMeasure_coord01_of_continuousOn {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f (WithLp.toLp 2 ![(η : EuclideanSpace ℝ (Fin n)) 0, (η : EuclideanSpace ℝ (Fin n)) 1])
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      (((n : ℝ) - 2) / (2 * Real.pi)) * ∫ z in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (1 - ‖z‖ ^ 2) ^ (((n : ℝ) - 4) / 2) * f z :=
  integral_uniformSphereMeasure_coord01 hn (integrable_coord01_of_continuousOn hn hf)

/-- **Planar polar two-coordinate marginal on `S^{n-1}` (`3 ≤ n`, `(r, θ)` order)**. -/
theorem integral_uniformSphereMeasure_coord01_polar {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : Integrable (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        f (WithLp.toLp 2 ![(η : EuclideanSpace ℝ (Fin n)) 0, (η : EuclideanSpace ℝ (Fin n)) 1]))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))) :
    ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f (WithLp.toLp 2 ![(η : EuclideanSpace ℝ (Fin n)) 0, (η : EuclideanSpace ℝ (Fin n)) 1])
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      (((n : ℝ) - 2) / (2 * Real.pi)) *
        ∫ r in (0 : ℝ)..1, (1 - r ^ 2) ^ (((n : ℝ) - 4) / 2) * r *
          ∫ θ in (-Real.pi)..Real.pi, f (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]) := by
  obtain ⟨hint_ball, hdisc⟩ := integrableOn_unitBall_coord01 hn hf
  rw [hdisc, setIntegral_ball_fin_two_polar zero_le_one hint_ball]
  congr 1; refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r _ ↦ ?_)
  simp_rw [norm_sq_toLp_polar, intervalIntegral.integral_const_mul]; ring

/-- **Planar polar two-coordinate marginal on `S^{n-1}` (`3 ≤ n`, Fubini-swapped order)**. -/
theorem integral_uniformSphereMeasure_coord01_polar_swap {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : Integrable (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        f (WithLp.toLp 2 ![(η : EuclideanSpace ℝ (Fin n)) 0, (η : EuclideanSpace ℝ (Fin n)) 1]))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))) :
    ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f (WithLp.toLp 2 ![(η : EuclideanSpace ℝ (Fin n)) 0, (η : EuclideanSpace ℝ (Fin n)) 1])
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      (((n : ℝ) - 2) / (2 * Real.pi)) *
        ∫ θ in (-Real.pi)..Real.pi, ∫ r in (0 : ℝ)..1,
          (1 - r ^ 2) ^ (((n : ℝ) - 4) / 2) * r *
            f (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]) := by
  obtain ⟨hint_ball, hdisc⟩ := integrableOn_unitBall_coord01 hn hf
  rw [hdisc, setIntegral_ball_fin_two_polar_swap zero_le_one hint_ball]
  congr 1; refine intervalIntegral.integral_congr_ae (ae_of_all _ fun θ _ ↦ ?_)
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r _ ↦ ?_)
  rw [norm_sq_toLp_polar]; ring

/-- Variant of `integral_uniformSphereMeasure_coord01_polar` with angular integration over
`[0, 2 * π]`. -/
theorem integral_uniformSphereMeasure_coord01_polar_zero_two_pi {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : Integrable (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        f (WithLp.toLp 2 ![(η : EuclideanSpace ℝ (Fin n)) 0, (η : EuclideanSpace ℝ (Fin n)) 1]))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))) :
    ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f (WithLp.toLp 2 ![(η : EuclideanSpace ℝ (Fin n)) 0, (η : EuclideanSpace ℝ (Fin n)) 1])
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      (((n : ℝ) - 2) / (2 * Real.pi)) *
        ∫ r in (0 : ℝ)..1, (1 - r ^ 2) ^ (((n : ℝ) - 4) / 2) * r *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), f (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]) := by
  rw [integral_uniformSphereMeasure_coord01_polar hn hf]
  congr 1; refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r _ ↦ ?_); congr 1
  have hper : Function.Periodic
      (fun θ : ℝ ↦ f (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ])) (2 * Real.pi) := fun θ ↦ by
    dsimp only; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
  rwa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift

/-- Continuous-on-closed-disc specialization of `integral_uniformSphereMeasure_coord01_polar`. -/
theorem integral_uniformSphereMeasure_coord01_polar_of_continuousOn
    {n : ℕ} [NeZero n] (hn : 3 ≤ n) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f (WithLp.toLp 2 ![(η : EuclideanSpace ℝ (Fin n)) 0, (η : EuclideanSpace ℝ (Fin n)) 1])
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      (((n : ℝ) - 2) / (2 * Real.pi)) *
        ∫ r in (0 : ℝ)..1, (1 - r ^ 2) ^ (((n : ℝ) - 4) / 2) * r *
          ∫ θ in (-Real.pi)..Real.pi, f (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]) :=
  integral_uniformSphereMeasure_coord01_polar hn (integrable_coord01_of_continuousOn hn hf)

/-- Continuous-on-closed-disc specialization of
`integral_uniformSphereMeasure_coord01_polar_swap`. -/
theorem integral_uniformSphereMeasure_coord01_polar_swap_of_continuousOn
    {n : ℕ} [NeZero n] (hn : 3 ≤ n) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    ∫ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f (WithLp.toLp 2 ![(η : EuclideanSpace ℝ (Fin n)) 0, (η : EuclideanSpace ℝ (Fin n)) 1])
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      (((n : ℝ) - 2) / (2 * Real.pi)) *
        ∫ θ in (-Real.pi)..Real.pi, ∫ r in (0 : ℝ)..1,
          (1 - r ^ 2) ^ (((n : ℝ) - 4) / 2) * r *
            f (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]) :=
  integral_uniformSphereMeasure_coord01_polar_swap hn (integrable_coord01_of_continuousOn hn hf)

end CoordAndPolarMarginals

/-! ### Section 5: Non-vacuity witnesses (`n = 3, k = 1`) and sharpness contrast -/

section Witnesses

/-- **Non-vacuity witness (`n = 3, m = 2, k = 1`, constant `1`)**:
both sides of `integral_uniformSphereMeasure_coord01_polar` on `S^2 ⊂ ℝ^3` evaluate to `1`. -/
theorem uniformSphereMeasure_coord01_polar_const_one_fin_three :
    (∫ _ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, (1 : ℝ)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = 1) ∧
    ((((3 : ℝ) - 2) / (2 * Real.pi)) *
      ∫ r in (0 : ℝ)..1, (1 - r ^ 2) ^ (((3 : ℝ) - 4) / 2) * r *
        ∫ _ in (-Real.pi)..Real.pi, (1 : ℝ) = 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 3)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  have hlhs : ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, (1 : ℝ)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = 1 := by
    simp [integral_const]
  have hpol := integral_uniformSphereMeasure_coord01_polar_of_continuousOn (n := 3) (by omega)
    (f := fun _ ↦ (1 : ℝ)) continuous_const.continuousOn
  simp only [Nat.cast_ofNat] at hpol; exact ⟨hlhs, hpol.symm.trans hlhs⟩

/-- **Non-vacuity witness (`n = 3`, quadratic moment `η₀ ^ 2` via `coord0`)**:
both sides of `integral_uniformSphereMeasure_coord0` on `S^2 ⊂ ℝ^3` evaluate to `1 / 3`. -/
theorem uniformSphereMeasure_coord0_sq_fin_three :
    (∫ η : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ((η : EuclideanSpace ℝ (Fin 3)) 0) ^ 2
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = 1 / 3) ∧
    ((TauCeti.roundSphereVolume (3 - 2) / TauCeti.roundSphereVolume (3 - 1)) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (((3 : ℝ) - 3) / 2) * t ^ 2 = 1 / 3) := by
  have h0 := integral_uniformSphereMeasure_coord0_of_continuousOn (n := 3) (by omega)
    (f := fun t : ℝ ↦ t ^ 2) (continuous_pow 2).continuousOn
  simp only [Nat.cast_ofNat] at h0
  have hrhs : (TauCeti.roundSphereVolume (3 - 2) / TauCeti.roundSphereVolume (3 - 1)) *
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (((3 : ℝ) - 3) / 2) * t ^ 2 = 1 / 3 := by
    rw [show 3 - 2 = 1 from rfl, show 3 - 1 = 2 from rfl, roundSphereVolume_one_div_two]
    norm_num [integral_pow]
  exact ⟨h0.trans hrhs, hrhs⟩

/-- **Non-vacuity witness (`n = 3, m = 2, k = 1`, `η₀ ^ 2` via planar polar slice)**:
the singular-exponent polar integral for `f(z_0, z_1) = z_0 ^ 2` evaluates to `1 / 3`. -/
theorem uniformSphereMeasure_coord01_polar_sq_fin_three :
    (((3 : ℝ) - 2) / (2 * Real.pi)) *
      ∫ r in (0 : ℝ)..1, (1 - r ^ 2) ^ (((3 : ℝ) - 4) / 2) * r *
        ∫ θ in (-Real.pi)..Real.pi, (r * Real.cos θ) ^ 2 = 1 / 3 := by
  have hpol := integral_uniformSphereMeasure_coord01_polar_of_continuousOn (n := 3) (by omega)
    (f := fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0) ^ 2)
    ((continuous_pow 2).comp (PiLp.continuous_apply 2 _ 0)).continuousOn
  simp only [Nat.cast_ofNat, Matrix.cons_val_zero] at hpol
  exact hpol.symm.trans uniformSphereMeasure_coord0_sq_fin_three.1

/-- **Sharpness contrast (`k = 0` failure)**: at `m = 1, k = 0`, `S^0 ⊂ ℝ^1` has surface mass `2`
while `S^{-1} ⊂ ℝ^0` is empty so the codimension-`1` ball-slice integral vanishes. -/
theorem toSphere_fin_add_ne_zero_right :
    (∫ _ : sphere (0 : EuclideanSpace ℝ (Fin (1 + 0))) 1, (1 : ℝ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (1 + 0)))).toSphere) ≠
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) 1, (1 - ‖x‖ ^ 2) ^ (((0 : ℝ) - 2) / 2) *
        ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin 0)) 1, (1 : ℝ)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 0))).toSphere := by
  have : IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) := isEmpty_sphere_fin_zero
  have hlhs : ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin (1 + 0))) 1, (1 : ℝ)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (1 + 0)))).toSphere = 2 := by
    rw [integral_const, smul_eq_mul, mul_one, Nat.add_zero, toSphere_real_univ_fin_one]
  have hrhs : ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) 1, (1 - ‖x‖ ^ 2) ^ (((0 : ℝ) - 2) / 2) *
      ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin 0)) 1, (1 : ℝ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 0))).toSphere = 0 := by
    simp [integral_of_isEmpty]
  rw [hlhs, hrhs]; norm_num

end Witnesses

end MeasureTheory

end
