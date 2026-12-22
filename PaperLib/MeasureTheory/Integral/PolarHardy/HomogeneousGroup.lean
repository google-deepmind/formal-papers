/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HomogeneousGroup.QuasiNormPolar
public import PaperLib.MeasureTheory.Integral.PolarHardy.Basic

/-!
# Polar Decompositions for Homogeneous Group Quasi-Norms

This module instantiates `MeasureTheory.RadialPolarDecomposition` under standard Lean axioms on
any nontrivial homogeneous group `G` equipped with a continuous homogeneous quasi-norm `N : G → ℝ`
and its bi-invariant Haar measure `HomogeneousGroup.haarMeasure G`, using the spherical surface
measure `HomogeneousGroup.quasiSphereMeasure hN` and dilation parameterization
`(r, y) ↦ HomogeneousGroup.dilation r y`.

## Main definitions

* `MeasureTheory.quasiNormPolarDecomposition`: canonical `RadialPolarDecomposition` of
  `HomogeneousGroup.haarMeasure G` with respect to an arbitrary homogeneous quasi-norm `N`.

## Main results

* `MeasureTheory.quasiNormPolarDecomposition_sphereMeasure`,
  `MeasureTheory.quasiNormPolarDecomposition_jacobian`: `@[simp]` evaluation lemmas for the
  spherical measure family and radial Jacobian.
* `MeasureTheory.quasiNormPolarDecomposition_radialWeight`,
  `MeasureTheory.quasiNormPolarDecomposition_radialWeight_pos`: explicit evaluation and strict
  positivity of the radial Jacobian weight $r^{Q - 1} \sigma_N(\mathfrak{S}_N)$.
* `MeasureTheory.radialHardyOp_quasiNorm_eq`, `MeasureTheory.radialConjHardyOp_quasiNorm_eq`:
  identification of `radialHardyOp` and `radialConjHardyOp` with Haar integrals over closed
  quasi-balls `HomogeneousGroup.closedQuasiBall N (N x)` and their complements.
* `MeasureTheory.heisenberg_koranyi_radialWeight`: evaluation of the radial polar weight on the
  real Heisenberg group `TauCeti.HeisenbergGroup ℝ` with Korányi gauge
  `TauCeti.HeisenbergGroup.koranyiNorm` ($Q = 4$).

## References

* Michael Ruzhansky and Durvudkhan Suragan, *Hardy Inequalities on Homogeneous Groups*,
  Progress in Mathematics, Birkhäuser, Cham, 2019, `doi:10.1007/978-3-030-02895-4`.
* Michael Ruzhansky, Anjali Shriwastawa, Bankteshwar Tiwari, *Hardy inequalities on metric
  measure spaces, IV: The case $p=1$*, arXiv:2212.07236 (2022) (source licensed under CC BY
  4.0).
-/

public section
namespace MeasureTheory

open Set
open scoped ENNReal

section QuasiNormPolar

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G] [Nontrivial G]
  {N : G → ℝ} (hN : HomogeneousGroup.IsHomogQuasiNorm N)

/-- Canonical `RadialPolarDecomposition` of `HomogeneousGroup.haarMeasure G` with respect to an
arbitrary homogeneous quasi-norm `N : G → ℝ` on a nontrivial homogeneous group `G`. -/
@[expose]
noncomputable def quasiNormPolarDecomposition :
    RadialPolarDecomposition (HomogeneousGroup.haarMeasure G) N :=
  RadialPolarDecomposition.ofParam (HomogeneousGroup.haarMeasure G) N
    (HomogeneousGroup.quasiSphereMeasure hN)
    (fun r (y : HomogeneousGroup.unitQuasiSphere N) ↦ HomogeneousGroup.dilation r y.val)
    (fun r (_ : G) ↦ ENNReal.ofReal (r ^ (HomogeneousGroup.homDim G - 1)))
    hN.measurable hN.nonneg
    (fun _ ↦ ((HomogeneousGroup.continuous_dilation _).comp continuous_subtypeVal).measurable)
    (fun hr y ↦ by rw [hN.dilation hr, HomogeneousGroup.mem_unitQuasiSphere.mp y.property, mul_one])
    (fun _ ↦ measurable_const)
    (by
      rw [show {x : G | N x = 0} = {(1 : G)} from Set.ext fun _ ↦ hN.eq_zero_iff]
      exact HomogeneousGroup.haarMeasure_singleton_one_eq_zero)
    (fun {φ} hφ ↦ by
      have hcon :
          (fun r : ℝ ↦
            ∫⁻ y : HomogeneousGroup.unitQuasiSphere N,
              φ (HomogeneousGroup.dilation r y.val) *
                ENNReal.ofReal (r ^ (HomogeneousGroup.homDim G - 1))
              ∂HomogeneousGroup.quasiSphereMeasure hN) =
          fun r : ℝ ↦
            (∫⁻ y : HomogeneousGroup.unitQuasiSphere N,
              φ (HomogeneousGroup.dilation r y.val) ∂HomogeneousGroup.quasiSphereMeasure hN) *
              ENNReal.ofReal (r ^ (HomogeneousGroup.homDim G - 1)) := by
        ext r
        have hcomp :
            Measurable (fun y : HomogeneousGroup.unitQuasiSphere N ↦
              φ (HomogeneousGroup.dilation r y.val)) :=
          hφ.comp ((HomogeneousGroup.continuous_dilation r).comp
            continuous_subtypeVal).measurable
        exact lintegral_mul_const _ hcomp
      rw [hcon]
      exact ((HomogeneousGroup.measurable_lintegral_dilation hN hφ).mul
        (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))).aemeasurable)
    (fun hφ ↦ HomogeneousGroup.lintegral_eq_polar_quasiSphere' hN hφ)
    (fun {R} _ ↦ by
      let φ : G → ℝ≥0∞ := (HomogeneousGroup.closedQuasiBall N R).indicator 1
      have hφ : Measurable φ := measurable_one.indicator (hN.measurableSet_closedQuasiBall R)
      calc
        ∫⁻ r in Ioo (0 : ℝ) R,
            ∫⁻ _ : HomogeneousGroup.unitQuasiSphere N,
              ENNReal.ofReal (r ^ (HomogeneousGroup.homDim G - 1))
              ∂HomogeneousGroup.quasiSphereMeasure hN
          = ∫⁻ r in Ioo (0 : ℝ) R,
              ∫⁻ y : HomogeneousGroup.unitQuasiSphere N,
                φ (HomogeneousGroup.dilation r y.val) *
                  ENNReal.ofReal (r ^ (HomogeneousGroup.homDim G - 1))
                ∂HomogeneousGroup.quasiSphereMeasure hN := by
            refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦
              lintegral_congr fun y ↦ ?_
            have hmem :
                HomogeneousGroup.dilation r y.val ∈ HomogeneousGroup.closedQuasiBall N R := by
              rw [HomogeneousGroup.mem_closedQuasiBall, hN.dilation hr.1,
                HomogeneousGroup.mem_unitQuasiSphere.mp y.property, mul_one]
              exact hr.2.le
            simp [φ, hmem]
        _ ≤ ∫⁻ r in Ioi (0 : ℝ),
              ∫⁻ y : HomogeneousGroup.unitQuasiSphere N,
                φ (HomogeneousGroup.dilation r y.val) *
                  ENNReal.ofReal (r ^ (HomogeneousGroup.homDim G - 1))
                ∂HomogeneousGroup.quasiSphereMeasure hN :=
            lintegral_mono_set Ioo_subset_Ioi_self
        _ = ∫⁻ x, φ x ∂HomogeneousGroup.haarMeasure G :=
            (HomogeneousGroup.lintegral_eq_polar_quasiSphere' hN hφ).symm
        _ = HomogeneousGroup.haarMeasure G (HomogeneousGroup.closedQuasiBall N R) :=
            lintegral_indicator_one (hN.measurableSet_closedQuasiBall R)
        _ < ⊤ := hN.haarMeasure_closedQuasiBall_lt_top R)

/-- Spherical measure of `quasiNormPolarDecomposition hN` at radius `r`. -/
@[simp]
theorem quasiNormPolarDecomposition_sphereMeasure (r : ℝ) :
    (quasiNormPolarDecomposition hN).sphereMeasure r =
      (HomogeneousGroup.quasiSphereMeasure hN).map
        (fun y : HomogeneousGroup.unitQuasiSphere N ↦ HomogeneousGroup.dilation r y.val) :=
  rfl

/-- Radial Jacobian density of `quasiNormPolarDecomposition hN` at radius `r`. -/
@[simp]
theorem quasiNormPolarDecomposition_jacobian (r : ℝ) (x : G) :
    (quasiNormPolarDecomposition hN).jacobian r x =
      ENNReal.ofReal (r ^ (HomogeneousGroup.homDim G - 1)) :=
  rfl

/-- Radial Jacobian weight of `quasiNormPolarDecomposition hN` at radius `r`. -/
theorem quasiNormPolarDecomposition_radialWeight (r : ℝ) :
    (quasiNormPolarDecomposition hN).radialWeight r =
      ENNReal.ofReal (r ^ (HomogeneousGroup.homDim G - 1)) *
        HomogeneousGroup.quasiSphereMeasure hN Set.univ := by
  have hm : Measurable
      (fun y : HomogeneousGroup.unitQuasiSphere N ↦ HomogeneousGroup.dilation r y.val) :=
    ((HomogeneousGroup.continuous_dilation r).comp continuous_subtypeVal).measurable
  rw [RadialPolarDecomposition.radialWeight_def, quasiNormPolarDecomposition_sphereMeasure]
  simp_rw [quasiNormPolarDecomposition_jacobian]
  rw [lintegral_const, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ]

/-- Strict positivity of `(quasiNormPolarDecomposition hN).radialWeight r` for every `r > 0`. -/
theorem quasiNormPolarDecomposition_radialWeight_pos {r : ℝ} (hr : 0 < r) :
    0 < (quasiNormPolarDecomposition hN).radialWeight r := by
  rw [quasiNormPolarDecomposition_radialWeight]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr _)).ne'
    (HomogeneousGroup.quasiSphereMeasure_univ_pos hN).ne'

end QuasiNormPolar

section HardyOperators

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]

/-- Rewrites `radialHardyOp (HomogeneousGroup.haarMeasure G) N` as the Haar integral over the
closed quasi-ball `HomogeneousGroup.closedQuasiBall N (N x)`. -/
theorem radialHardyOp_quasiNorm_eq {N : G → ℝ} {f : G → ℝ≥0∞} {x : G} :
    radialHardyOp (HomogeneousGroup.haarMeasure G) N f x =
      ∫⁻ z in HomogeneousGroup.closedQuasiBall N (N x),
        f z ∂HomogeneousGroup.haarMeasure G := by
  rw [radialHardyOp_def, HomogeneousGroup.closedQuasiBall_def]

/-- Rewrites `radialConjHardyOp (HomogeneousGroup.haarMeasure G) N` as the Haar integral over the
complement of `HomogeneousGroup.closedQuasiBall N (N x)`. -/
theorem radialConjHardyOp_quasiNorm_eq {N : G → ℝ} {f : G → ℝ≥0∞} {x : G} :
    radialConjHardyOp (HomogeneousGroup.haarMeasure G) N f x =
      ∫⁻ z in (HomogeneousGroup.closedQuasiBall N (N x))ᶜ,
        f z ∂HomogeneousGroup.haarMeasure G := by
  rw [radialConjHardyOp_def, HomogeneousGroup.closedQuasiBall_def]
  congr 2
  ext z
  simp [not_le]

end HardyOperators

/-- On the real Heisenberg group `TauCeti.HeisenbergGroup ℝ` ($Q = 4$), the Korányi gauge radial
polar weight at radius `r` evaluates to `ENNReal.ofReal (r ^ 3) * σ_{N_K}(univ)`. -/
theorem heisenberg_koranyi_radialWeight (r : ℝ) :
    (@quasiNormPolarDecomposition (TauCeti.HeisenbergGroup ℝ) _ _ _ _ _ _
      HomogeneousGroup.nontrivial_heisenberg _
      HomogeneousGroup.isQuasiNorm_koranyiNorm).radialWeight r =
      ENNReal.ofReal (r ^ 3) *
        HomogeneousGroup.quasiSphereMeasure HomogeneousGroup.isQuasiNorm_koranyiNorm Set.univ := by
  rw [@quasiNormPolarDecomposition_radialWeight (TauCeti.HeisenbergGroup ℝ) _ _ _ _ _ _
      HomogeneousGroup.nontrivial_heisenberg _ HomogeneousGroup.isQuasiNorm_koranyiNorm,
    HomogeneousGroup.homDim_heisenberg, show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]

end MeasureTheory
