/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.AnisotropicW1p.Basic
public import PaperLib.Analysis.Sobolev.Stampacchia.Lattice
public import TauCeti.Analysis.BoundedVariation.Perimeter

import TauCeti.Analysis.BoundedVariation.Coarea
import TauCeti.Analysis.BoundedVariation.Poincare
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Cube Relative Isoperimetry and DiBenedetto's Weighted Poincaré Inequality

This module establishes the scale-free relative isoperimetric inequality on open cubes in
$\mathbb{R}^N$ (`EuclideanSpace ℝ (Fin N)`) and DiBenedetto's $q$-independent zero-set weighted
Poincaré inequality on $W^{1,q}(Q(y, \rho))$ (`1 ≤ q < ∞`, `N ≥ 2`), together with the null
zero-set counterexample showing why the quotient form requires the positive-measure guard
`|Z| > 0` while the cleared-denominator form holds unconditionally:

1. **Dimensional constants (`Sobolev.cubeIsoperimetricConst`, `Sobolev.cubePoincareConst`)**:
   Explicit positive constants $C_{\mathrm{iso}}(N)$ and $\gamma(N)$ depending only on the
   spatial dimension $N$ (and independent of the exponent $q$, cube center $y$, half-sidelength
   $\rho$, function $u$, and zero set $Z$).
2. **Scale-free cube relative isoperimetric inequality
   (`Sobolev.min_measure_inter_openCube_sdiff_rpow_le_perimeter`)**:
   For $N \ge 2$, $Q = Q(y, \rho)$ ($\rho > 0$), and every set $A$ null-measurable in $Q$,
   $$\min(|A \cap Q|, |Q \setminus A|)^{(N-1)/N} \le C_{\mathrm{iso}}(N) \, P(A; Q),$$
   derived from the localized convex BV Poincaré inequality
   `TauCeti.setLIntegral_enorm_sub_setAverage_le_mul_measure_rpow_mul_totalVariationOn_of_convex`.
3. **DiBenedetto's weighted Poincaré inequality on open cubes
   (`Sobolev.measure_rpow_mul_eLpNorm_value_le_openCube`,
   `Sobolev.eLpNorm_value_le_openCube_of_pos`,
   `Sobolev.measureReal_rpow_mul_norm_value_le_openCube`,
   `Sobolev.norm_value_le_openCube_of_pos`)**:
   Proved without mollifiers by passing to $|u|$ (`TauCeti.W1p.abs`), splitting at the median
   level $m$ via `(u - m)⁺` (`TauCeti.W1p.posPartAbove`), bounding the upper part by the
   $q$-independent convex $W^{1,q}$ Poincaré--Wirtinger inequality
   (`TauCeti.W1p.eLpNorm_value_sub_setAverage_le_of_convex`), and bounding the lower truncation
   $\min(|u|, m)$ via the BV coarea formula (`TauCeti.totalVariationOn_eq_lintegral_perimeter`)
   and the cube relative isoperimetric inequality.
4. **Failure of the unguarded quotient inequality on null zero sets
   (`Sobolev.exists_cube_poincare_null_zero_set_counterexample`)**:
   Exhibits the constant Sobolev function $u \equiv 1 \in W^{1,q}(Q(y, \rho))$, whose zero set $Z$
   is null and whose weak gradient vanishes while $\|u\|_{L^q(Q)} = |Q|^{1/q} > 0$, refuting the
   unguarded quotient inequality for every constant $\gamma \in \mathbb{R}$ while satisfying the
   cleared-denominator inequality as $0 \le 0$.

## Main declarations

* `Sobolev.cubeIsoperimetricConst`, `Sobolev.cubeIsoperimetricConst_def`,
  `Sobolev.cubeIsoperimetricConst_nonneg`, `Sobolev.cubeIsoperimetricConst_pos`.
* `Sobolev.cubePoincareConst`, `Sobolev.cubePoincareConst_def`,
  `Sobolev.cubePoincareConst_nonneg`, `Sobolev.cubePoincareConst_pos`.
* `Sobolev.min_measure_inter_openCube_sdiff_rpow_le_perimeter`.
* `Sobolev.measure_rpow_mul_eLpNorm_value_le_openCube`,
  `Sobolev.eLpNorm_value_le_openCube_of_pos`,
  `Sobolev.measureReal_rpow_mul_norm_value_le_openCube`,
  `Sobolev.norm_value_le_openCube_of_pos`.
* `Sobolev.exists_cube_poincare_null_zero_set_counterexample`.

## References

* Mariia O. Savchenko, Igor I. Skrypnik, Yevgeniia A. Yevgenieva, *On the continuity of
  solutions to the anisotropic $N$-Laplacian with $L^1$ lower order term*, arXiv:2505.03381
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Sobolev

open TauCeti

/-! ### Dimensional Constants -/

section Constants

/-- Dimensional constant
`C_iso(N) = 2 * |B(0, 1)| ^ (1 - 1/N) * N ^ (N / 2)`
in the scale-free relative isoperimetric inequality on open cubes in `ℝ^N`. -/
@[expose] def cubeIsoperimetricConst (N : ℕ) : ℝ :=
  2 * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)) ^ (1 - (N : ℝ)⁻¹) *
    (N : ℝ) ^ ((N : ℝ) / 2)

/-- Definitional formula for `Sobolev.cubeIsoperimetricConst`. -/
theorem cubeIsoperimetricConst_def (N : ℕ) :
    cubeIsoperimetricConst N =
      2 * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)) ^ (1 - (N : ℝ)⁻¹) *
        (N : ℝ) ^ ((N : ℝ) / 2) := rfl

/-- `Sobolev.cubeIsoperimetricConst N` is nonnegative for every `N : ℕ`. -/
@[simp]
theorem cubeIsoperimetricConst_nonneg (N : ℕ) : 0 ≤ cubeIsoperimetricConst N := by
  rw [cubeIsoperimetricConst_def]; positivity

/-- For `1 ≤ N`, the cube relative isoperimetric constant `Sobolev.cubeIsoperimetricConst N` is
strictly positive. -/
theorem cubeIsoperimetricConst_pos {N : ℕ} (hN : 1 ≤ N) : 0 < cubeIsoperimetricConst N := by
  have hω : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [cubeIsoperimetricConst_def]; positivity

/-- Dimensional constant `γ(N)` in DiBenedetto's $q$-independent zero-set weighted Poincaré
inequality on open cubes in `ℝ^N`. -/
@[expose] def cubePoincareConst (N : ℕ) : ℝ :=
  3 * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) * (N : ℝ) ^ (((N : ℝ) + 1) / 2)) +
    2 ^ ((2 * (N : ℝ) - 1) / (N : ℝ)) * cubeIsoperimetricConst N

/-- Definitional formula for `Sobolev.cubePoincareConst`. -/
theorem cubePoincareConst_def (N : ℕ) :
    cubePoincareConst N =
      3 * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) *
          (N : ℝ) ^ (((N : ℝ) + 1) / 2)) +
        2 ^ ((2 * (N : ℝ) - 1) / (N : ℝ)) * cubeIsoperimetricConst N := rfl

/-- `Sobolev.cubePoincareConst N` is nonnegative for every `N : ℕ`. -/
@[simp]
theorem cubePoincareConst_nonneg (N : ℕ) : 0 ≤ cubePoincareConst N := by
  have hci := cubeIsoperimetricConst_nonneg N
  rw [cubePoincareConst_def]; positivity

/-- For `2 ≤ N`, the cube Poincaré constant `Sobolev.cubePoincareConst N` is strictly positive. -/
theorem cubePoincareConst_pos {N : ℕ} (hN : 2 ≤ N) : 0 < cubePoincareConst N := by
  have hω : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hci : 0 < cubeIsoperimetricConst N := cubeIsoperimetricConst_pos (by omega)
  rw [cubePoincareConst_def]; positivity

end Constants

/-! ### Scale-Free Relative Isoperimetric Inequality on Open Cubes -/

section RelativeIsoperimetric

private lemma volume_real_openCube {N : ℕ} (y : Fin N → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    volume.real (MeasureTheory.openCube y ρ : Set (EuclideanSpace ℝ (Fin N))) = (2 * ρ) ^ N := by
  rw [measureReal_def, MeasureTheory.volume_openCube y hρ,
    ENNReal.toReal_ofReal (by positivity)]

private lemma volume_openCube_ne_zero {N : ℕ} (y : Fin N → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    volume (MeasureTheory.openCube y ρ : Set (EuclideanSpace ℝ (Fin N))) ≠ 0 := by
  rw [MeasureTheory.volume_openCube y hρ, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  positivity

private lemma restrict_openCube_ne_zero {N : ℕ} (y : Fin N → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    (volume : Measure (EuclideanSpace ℝ (Fin N))).restrict
      (MeasureTheory.openCube y ρ : Set (EuclideanSpace ℝ (Fin N))) ≠ 0 := fun h ↦
  volume_openCube_ne_zero y hρ
    (by simpa only [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply]
      using congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin N)) ↦ ν Set.univ) h)

private lemma sqrt_natCast_pow_eq_rpow {N : ℕ} (m : ℕ) :
    (Real.sqrt N) ^ m = (N : ℝ) ^ ((m : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
  ring_nf

private lemma measure_inter_openCube_rpow_le_perimeter {N : ℕ} (hN : 2 ≤ N)
    (y : Fin N → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {A t : Set (EuclideanSpace ℝ (Fin N))}
    (hAm : NullMeasurableSet A
      (volume.restrict (MeasureTheory.openCube y ρ : Set (EuclideanSpace ℝ (Fin N)))))
    {b : ℝ}
    (hb : 1 / 2 ≤ |b - ⨍ z in (MeasureTheory.openCube y ρ : Set (EuclideanSpace ℝ (Fin N))),
      A.indicator 1 z ∂volume|)
    (htb : ∀ x ∈ t ∩ (MeasureTheory.openCube y ρ : Set (EuclideanSpace ℝ (Fin N))),
      A.indicator 1 x = b) :
    volume (t ∩ (MeasureTheory.openCube y ρ : Set (EuclideanSpace ℝ (Fin N)))) ^
        (1 - (N : ℝ)⁻¹) ≤
      ENNReal.ofReal (cubeIsoperimetricConst N) *
        perimeter volume (MeasureTheory.openCube y ρ) A := by
  let E := EuclideanSpace ℝ (Fin N)
  set Q := MeasureTheory.openCube y ρ
  set u := A.indicator (1 : E → ℝ)
  set a := ⨍ z in (Q : Set E), u z ∂volume
  have hQtop : volume (Q : Set E) ≠ ⊤ := (MeasureTheory.isBounded_openCube y ρ).measure_lt_top.ne
  have hu : IntegrableOn u (Q : Set E) volume := (integrableOn_const hQtop).indicator₀ hAm
  have hb' : (2 : ℝ≥0∞)⁻¹ ≤ ‖b - a‖ₑ := by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos two_pos,
      ← one_div]
    exact ENNReal.ofReal_le_ofReal hb
  have hlow : 2⁻¹ * volume (t ∩ (Q : Set E)) ≤ ∫⁻ x in t ∩ (Q : Set E), ‖u x - a‖ₑ ∂volume := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono_ae
      ((hu.aestronglyMeasurable.sub aestronglyMeasurable_const).eNorm.mono_measure
        (Measure.restrict_mono inter_subset_right le_rfl)) ?_
    exact Eventually.of_forall fun x hx ↦ by rw [htb x hx]; exact hb'
  have hup := setLIntegral_enorm_sub_setAverage_le_mul_measure_rpow_mul_totalVariationOn_of_convex
    (Ω := Q) (MeasureTheory.convex_openCube y ρ) (MeasureTheory.isBounded_openCube y ρ)
    hu.locallyIntegrableOn subset_rfl (volume_openCube_ne_zero y hρ)
    (inter_subset_right : t ∩ (Q : Set E) ⊆ (Q : Set E))
  rw [finrank_euclideanSpace_fin] at hup
  refine ENNReal.rpow_one_sub_le_of_le_mul_rpow (inv_lt_one_of_one_lt₀ (by exact_mod_cast hN))
    (measure_ne_top_of_subset inter_subset_right hQtop) ?_
  refine ((ENNReal.inv_mul_le_iff two_ne_zero ENNReal.ofNat_ne_top).1 (hlow.trans hup)).trans ?_
  rw [← mul_assoc, ← mul_assoc, mul_right_comm (2 * _)]
  gcongr
  · conv_lhs =>
      rw [show (2 : ℝ≥0∞) * ENNReal.ofReal
          (volume.real (Metric.ball (0 : E) 1) ^ (1 - (N : ℝ)⁻¹) *
            Metric.diam (Q : Set E) ^ N / volume.real (Q : Set E)) =
        ENNReal.ofReal 2 * ENNReal.ofReal
          (volume.real (Metric.ball (0 : E) 1) ^ (1 - (N : ℝ)⁻¹) *
            Metric.diam (Q : Set E) ^ N / volume.real (Q : Set E)) by
          rw [ENNReal.ofReal_ofNat]]
    rw [← ENNReal.ofReal_mul zero_le_two]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [volume_real_openCube y hρ, cubeIsoperimetricConst_def]
    have hdiam : Metric.diam (Q : Set E) ^ N ≤ (2 * ρ) ^ N * (N : ℝ) ^ ((N : ℝ) / 2) := by
      calc Metric.diam (Q : Set E) ^ N
          ≤ (2 * Real.sqrt N * ρ) ^ N :=
            pow_le_pow_left₀ Metric.diam_nonneg (MeasureTheory.diam_openCube_le y hρ.le) N
        _ = (2 * ρ) ^ N * (Real.sqrt N) ^ N := by ring
        _ = (2 * ρ) ^ N * (N : ℝ) ^ ((N : ℝ) / 2) := by rw [sqrt_natCast_pow_eq_rpow]
    have h2ρ : 0 < (2 * ρ) ^ N := by positivity
    calc 2 * (volume.real (Metric.ball (0 : E) 1) ^ (1 - (N : ℝ)⁻¹) *
            Metric.diam (Q : Set E) ^ N / (2 * ρ) ^ N)
        ≤ 2 * (volume.real (Metric.ball (0 : E) 1) ^ (1 - (N : ℝ)⁻¹) *
            ((2 * ρ) ^ N * (N : ℝ) ^ ((N : ℝ) / 2)) / (2 * ρ) ^ N) := by gcongr
      _ = 2 * volume.real (Metric.ball (0 : E) 1) ^ (1 - (N : ℝ)⁻¹) *
            (N : ℝ) ^ ((N : ℝ) / 2) := by
          field_simp [h2ρ.ne']
  · rw [← perimeter_def]

/-- **Scale-Free Relative Isoperimetric Inequality on Open Cubes.**
For `2 ≤ N`, `y : Fin N → ℝ`, `0 < ρ`, and any set `A` null-measurable on
`Q = MeasureTheory.openCube y ρ`,
`min (volume (A ∩ Q)) (volume (Q \ A)) ^ (1 - 1 / N) ≤ C_iso(N) * perimeter volume Q A`,
where `C_iso(N) = Sobolev.cubeIsoperimetricConst N` depends only on `N`. -/
theorem min_measure_inter_openCube_sdiff_rpow_le_perimeter
    {N : ℕ} (hN : 2 ≤ N) (y : Fin N → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {A : Set (EuclideanSpace ℝ (Fin N))}
    (hAm : NullMeasurableSet A
      (volume.restrict (MeasureTheory.openCube y ρ : Set (EuclideanSpace ℝ (Fin N))))) :
    min (volume (A ∩ (MeasureTheory.openCube y ρ : Set (EuclideanSpace ℝ (Fin N)))))
        (volume ((MeasureTheory.openCube y ρ : Set (EuclideanSpace ℝ (Fin N))) \ A)) ^
        (1 - (N : ℝ)⁻¹) ≤
      ENNReal.ofReal (cubeIsoperimetricConst N) *
        perimeter volume (MeasureTheory.openCube y ρ) A := by
  let E := EuclideanSpace ℝ (Fin N)
  set Q := MeasureTheory.openCube y ρ
  have hexp : 0 < 1 - (N : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ (by exact_mod_cast hN))
  set a := ⨍ z in (Q : Set E), A.indicator (1 : E → ℝ) z ∂volume
  rcases le_or_gt (1 / 2) |1 - a| with h1 | h1
  · exact (ENNReal.rpow_le_rpow (min_le_left _ _) hexp.le).trans
      (measure_inter_openCube_rpow_le_perimeter hN y hρ hAm h1 fun x hx ↦ by simp [hx.1])
  · have h0 : 1 / 2 ≤ |0 - a| := by
      rw [zero_sub, abs_neg]; exact le_abs.2 (Or.inl (by linarith [(abs_lt.1 h1).2]))
    refine (ENNReal.rpow_le_rpow (min_le_right _ _) hexp.le).trans ?_
    rw [sdiff_eq_compl_inter]
    exact measure_inter_openCube_rpow_le_perimeter hN y hρ hAm h0 fun x hx ↦
      indicator_of_notMem hx.1 _

end RelativeIsoperimetric

/-! ### DiBenedetto's Weighted Poincaré Inequality on Open Cubes -/

section CubePoincare

private lemma volume_openCube_rpow_inv {N : ℕ} (hN : 1 ≤ N) (y : Fin N → ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) :
    volume (MeasureTheory.openCube y ρ : Set (EuclideanSpace ℝ (Fin N))) ^ (N : ℝ)⁻¹ =
      ENNReal.ofReal (2 * ρ) := by
  have hN0 : N ≠ 0 := by omega
  rw [MeasureTheory.volume_openCube y hρ,
    ENNReal.ofReal_rpow_of_pos (by positivity : 0 < (2 * ρ) ^ N),
    Real.pow_rpow_inv_natCast (by positivity) hN0]

/-- Step 1a: $q$-independent Poincaré--Wirtinger bound on an open cube `Q(y, ρ)`. -/
private lemma eLpNorm_value_sub_setAverage_openCube_le {N : ℕ} (hN : 1 ≤ N) {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (y : Fin N → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (w : W1p (volume : Measure (EuclideanSpace ℝ (Fin N))) (MeasureTheory.openCube y ρ) q) :
    let Q : Set (EuclideanSpace ℝ (Fin N)) := MeasureTheory.openCube y ρ
    eLpNorm (fun x ↦ W1p.value w x - ⨍ z in Q, W1p.value w z ∂volume) q
        (volume.restrict Q) ≤
      ENNReal.ofReal (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) *
          (N : ℝ) ^ (((N : ℝ) + 1) / 2)) *
        volume Q ^ (N : ℝ)⁻¹ *
        eLpNorm (W1p.gradient w) q (volume.restrict Q) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin N)
  let Q := MeasureTheory.openCube y ρ
  have hpw := W1p.eLpNorm_value_sub_setAverage_le_of_convex (Omega := Q) (S := (Q : Set E))
    (MeasureTheory.convex_openCube y ρ) (MeasureTheory.isBounded_openCube y ρ)
    subset_rfl (volume_openCube_ne_zero y hρ) w
  rw [finrank_euclideanSpace_fin, Lp.eNorm_def] at hpw
  refine hpw.trans (mul_le_mul_left ?_ _)
  rw [volume_openCube_rpow_inv hN y hρ, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [volume_real_openCube y hρ]
  have hdiam : Metric.diam (Q : Set E) ^ (N + 1) ≤
      (2 * ρ) ^ N * ((N : ℝ) ^ (((N : ℝ) + 1) / 2) * (2 * ρ)) := by
    calc Metric.diam (Q : Set E) ^ (N + 1)
        ≤ (2 * Real.sqrt N * ρ) ^ (N + 1) :=
          pow_le_pow_left₀ Metric.diam_nonneg (MeasureTheory.diam_openCube_le y hρ.le) (N + 1)
      _ = (2 * ρ) ^ N * ((Real.sqrt N) ^ (N + 1) * (2 * ρ)) := by
          rw [pow_succ]; ring
      _ = (2 * ρ) ^ N * ((N : ℝ) ^ (((N : ℝ) + 1) / 2) * (2 * ρ)) := by
          rw [sqrt_natCast_pow_eq_rpow (N + 1), Nat.cast_add, Nat.cast_one]
  have h2ρ : 0 < (2 * ρ) ^ N := by positivity
  calc volume.real (Metric.ball (0 : E) 1) * Metric.diam (Q : Set E) ^ (N + 1) / (2 * ρ) ^ N
      ≤ volume.real (Metric.ball (0 : E) 1) *
          ((2 * ρ) ^ N * ((N : ℝ) ^ (((N : ℝ) + 1) / 2) * (2 * ρ))) / (2 * ρ) ^ N := by gcongr
    _ = volume.real (Metric.ball (0 : E) 1) * (N : ℝ) ^ (((N : ℝ) + 1) / 2) * (2 * ρ) := by
        field_simp [h2ρ.ne']

/-- Step 1b: $q$-independent $L^q(Q)$ bound for `w ∈ W^{1,q}(Q)` vanishing a.e. on a subset
`S ⊆ Q` of at least half the cube's measure. -/
private lemma eLpNorm_value_openCube_le_of_ae_zero_on_half {N : ℕ} (hN : 1 ≤ N) {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (hq : q ≠ ⊤) (y : Fin N → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (w : W1p (volume : Measure (EuclideanSpace ℝ (Fin N))) (MeasureTheory.openCube y ρ) q)
    {S : Set (EuclideanSpace ℝ (Fin N))}
    (hSQ : S ⊆ (MeasureTheory.openCube y ρ : Set (EuclideanSpace ℝ (Fin N))))
    (hShalf : volume (MeasureTheory.openCube y ρ : Set (EuclideanSpace ℝ (Fin N))) ≤ 2 * volume S)
    (hwS : ∀ᵐ x ∂volume.restrict S, W1p.value w x = 0) :
    let Q : Set (EuclideanSpace ℝ (Fin N)) := MeasureTheory.openCube y ρ
    eLpNorm (W1p.value w) q (volume.restrict Q) ≤
      ENNReal.ofReal (3 * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) *
          (N : ℝ) ^ (((N : ℝ) + 1) / 2))) *
        volume Q ^ (N : ℝ)⁻¹ *
        eLpNorm (W1p.gradient w) q (volume.restrict Q) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin N)
  let Q := MeasureTheory.openCube y ρ
  set c := ⨍ z in (Q : Set E), W1p.value w z ∂volume
  have hq1 : 1 ≤ q := Fact.out
  have hqr1 : 1 ≤ q.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hq hq1
  have hexp0 : 0 ≤ 1 / q.toReal := by positivity
  have hexp1 : 1 / q.toReal ≤ 1 := div_le_one_of_le₀ hqr1 ENNReal.toReal_nonneg
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hQ0 : volume (Q : Set E) ≠ 0 := volume_openCube_ne_zero y hρ
  have hQtop : volume (Q : Set E) ≠ ⊤ := (MeasureTheory.isBounded_openCube y ρ).measure_lt_top.ne
  have hf_meas : AEStronglyMeasurable (fun x ↦ W1p.value w x - c)
      (volume.restrict (Q : Set E)) :=
    (Lp.aestronglyMeasurable (W1p.value w)).sub aestronglyMeasurable_const
  have hcS : ‖c‖ₑ * volume S ≤
      eLpNorm (fun x ↦ W1p.value w x - c) q (volume.restrict (Q : Set E)) *
        volume (Q : Set E) ^ (1 - 1 / q.toReal) := by
    have h1 : ‖c‖ₑ * volume S = ∫⁻ x in S, ‖W1p.value w x - c‖ₑ ∂volume := by
      rw [← setLIntegral_const]
      refine lintegral_congr_ae (hwS.mono fun x hx ↦ ?_)
      dsimp only
      rw [hx, zero_sub, eNorm_neg]
    have h2 : ∫⁻ x in S, ‖W1p.value w x - c‖ₑ ∂volume ≤
        eLpNorm (fun x ↦ W1p.value w x - c) 1 (volume.restrict (Q : Set E)) := by
      rw [eLpNorm_one_eq_lintegral_eNorm hf_meas]
      exact lintegral_mono_set hSQ
    have h3 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (Q : Set E))
      hq1 hf_meas
    rw [ENNReal.toReal_one, div_one, Measure.restrict_apply_univ] at h3
    exact (h1.trans_le h2).trans h3
  have hcQ : ‖c‖ₑ * volume (Q : Set E) ^ (1 / q.toReal) ≤
      2 * eLpNorm (fun x ↦ W1p.value w x - c) q (volume.restrict (Q : Set E)) := by
    have hpow_ne0 : volume (Q : Set E) ^ (1 - 1 / q.toReal) ≠ 0 :=
      (ENNReal.rpow_pos (pos_iff_ne_zero.2 hQ0) hQtop).ne'
    have hpow_netop : volume (Q : Set E) ^ (1 - 1 / q.toReal) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_ne_zero hQ0 hQtop
    refine (ENNReal.mul_le_mul_iff_left hpow_ne0 hpow_netop).1 ?_
    calc ‖c‖ₑ * volume (Q : Set E) ^ (1 / q.toReal) * volume (Q : Set E) ^ (1 - 1 / q.toReal)
        = ‖c‖ₑ * (volume (Q : Set E) ^ (1 / q.toReal) * volume (Q : Set E) ^ (1 - 1 / q.toReal)) :=
          mul_assoc _ _ _
      _ = ‖c‖ₑ * volume (Q : Set E) := by
          rw [ENNReal.rpow_mul_rpow_one_sub _ hexp0 hexp1]
      _ ≤ ‖c‖ₑ * (2 * volume S) := mul_le_mul_right hShalf _
      _ = 2 * (‖c‖ₑ * volume S) := by ring
      _ ≤ 2 * (eLpNorm (fun x ↦ W1p.value w x - c) q (volume.restrict (Q : Set E)) *
            volume (Q : Set E) ^ (1 - 1 / q.toReal)) := mul_le_mul_right hcS 2
      _ = 2 * eLpNorm (fun x ↦ W1p.value w x - c) q (volume.restrict (Q : Set E)) *
            volume (Q : Set E) ^ (1 - 1 / q.toReal) := (mul_assoc _ _ _).symm
  have htri : eLpNorm (W1p.value w) q (volume.restrict (Q : Set E)) ≤
      3 * eLpNorm (fun x ↦ W1p.value w x - c) q (volume.restrict (Q : Set E)) := by
    have hsplit : (W1p.value w : E → ℝ) = (fun x ↦ W1p.value w x - c) + fun _ ↦ c := by
      ext x; simp
    calc eLpNorm (W1p.value w) q (volume.restrict (Q : Set E))
        = eLpNorm ((fun x ↦ W1p.value w x - c) + fun _ ↦ c) q (volume.restrict (Q : Set E)) := by
          rw [← hsplit]
      _ ≤ eLpNorm (fun x ↦ W1p.value w x - c) q (volume.restrict (Q : Set E)) +
            eLpNorm (fun _ : E ↦ c) q (volume.restrict (Q : Set E)) :=
          _root_.MeasureTheory.eLpNorm_add_le hq1
      _ = eLpNorm (fun x ↦ W1p.value w x - c) q (volume.restrict (Q : Set E)) +
            ‖c‖ₑ * volume (Q : Set E) ^ (1 / q.toReal) := by
          rw [eLpNorm_const c hq0 (restrict_openCube_ne_zero y hρ), Measure.restrict_apply_univ]
      _ ≤ eLpNorm (fun x ↦ W1p.value w x - c) q (volume.restrict (Q : Set E)) +
            2 * eLpNorm (fun x ↦ W1p.value w x - c) q (volume.restrict (Q : Set E)) := by gcongr
      _ = 3 * eLpNorm (fun x ↦ W1p.value w x - c) q (volume.restrict (Q : Set E)) := by
          rw [← one_add_mul, show (1 : ℝ≥0∞) + 2 = 3 by norm_num]
  calc eLpNorm (W1p.value w) q (volume.restrict (Q : Set E))
      ≤ 3 * eLpNorm (fun x ↦ W1p.value w x - c) q (volume.restrict (Q : Set E)) := htri
    _ ≤ 3 * (ENNReal.ofReal (volume.real (Metric.ball (0 : E) 1) *
            (N : ℝ) ^ (((N : ℝ) + 1) / 2)) *
          volume (Q : Set E) ^ (N : ℝ)⁻¹ *
          eLpNorm (W1p.gradient w) q (volume.restrict (Q : Set E))) :=
        mul_le_mul_right (eLpNorm_value_sub_setAverage_openCube_le hN y hρ w) 3
    _ = ENNReal.ofReal (3 * (volume.real (Metric.ball (0 : E) 1) *
            (N : ℝ) ^ (((N : ℝ) + 1) / 2))) *
          volume (Q : Set E) ^ (N : ℝ)⁻¹ *
          eLpNorm (W1p.gradient w) q (volume.restrict (Q : Set E)) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat]
        ring

/-- Step 2 helper: existence and properties of the median level `m ≥ 0` on `Q` for a function
`f : E → ℝ` integrable on `Q`. -/
private lemma exists_median_level_openCube {N : ℕ} (y : Fin N → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : IntegrableOn f (MeasureTheory.openCube y ρ : Set (EuclideanSpace ℝ (Fin N))) volume) :
    let Q := (MeasureTheory.openCube y ρ : Set (EuclideanSpace ℝ (Fin N)))
    ∃ m : ℝ, 0 ≤ m ∧
      volume {x ∈ Q | m < f x} ≤ 2⁻¹ * volume Q ∧
      volume Q ≤ 2 * volume {x ∈ Q | f x ≤ m} ∧
      ∀ t ∈ Set.Ioo 0 m, 2⁻¹ * volume Q ≤ volume {x ∈ Q | t < f x} := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin N)
  let Q : Set E := (MeasureTheory.openCube y ρ : Set E)
  have hQ0 : volume Q ≠ 0 := volume_openCube_ne_zero y hρ
  have hQtop : volume Q ≠ ⊤ := (MeasureTheory.isBounded_openCube y ρ).measure_lt_top.ne
  have hQr_pos : 0 < volume.real Q := ENNReal.toReal_pos hQ0 hQtop
  set Mset : Set ℝ := {t : ℝ | 0 ≤ t ∧ volume {x ∈ Q | t < f x} ≤ 2⁻¹ * volume Q}
  have hM_bdd : BddBelow Mset := ⟨0, fun _ ht ↦ ht.1⟩
  have hM_ne : Mset.Nonempty := by
    set I : ℝ≥0∞ := ∫⁻ x in Q, ‖f x‖ₑ ∂volume
    have hItop : I ≠ ⊤ := hf.2.ne
    let t₀ : ℝ := 2 * I.toReal / volume.real Q + 1
    have ht₀_pos : 0 < t₀ := by positivity
    refine ⟨t₀, ht₀_pos.le, ?_⟩
    by_contra! hgt
    have hmarkov : ENNReal.ofReal t₀ * volume {x ∈ Q | t₀ < f x} ≤ I := by
      have hsubQ : {x ∈ Q | t₀ < f x} ⊆ Q := fun _ hx ↦ hx.1
      rw [← setLIntegral_const]
      refine (setLIntegral_mono_ae
        (hf.aestronglyMeasurable.eNorm.mono_measure (Measure.restrict_mono hsubQ le_rfl)) ?_).trans
        (lintegral_mono_set hsubQ)
      exact Eventually.of_forall fun x hx ↦ by
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (hx.2.le.trans (le_abs_self _))
    have hstrict : I < ENNReal.ofReal t₀ * (2⁻¹ * volume Q) := by
      have hreal : I.toReal < t₀ * (volume.real Q / 2) := by
        dsimp only [t₀]
        have : (2 * I.toReal / volume.real Q + 1) * (volume.real Q / 2) =
            I.toReal + volume.real Q / 2 := by field_simp [hQr_pos.ne']
        linarith
      have hofQ : 2⁻¹ * volume Q = ENNReal.ofReal (volume.real Q / 2) := by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul measureReal_nonneg,
          ofReal_measureReal hQtop, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat,
          mul_comm]
      rw [← ENNReal.ofReal_toReal hItop, hofQ, ← ENNReal.ofReal_mul ht₀_pos.le]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hreal
    exact (hstrict.trans_le ((mul_le_mul_right hgt.le _).trans hmarkov)).false
  set m : ℝ := sInf Mset
  have hm0 : 0 ≤ m := le_csInf hM_ne fun _ ht ↦ ht.1
  have hm_up : volume {x ∈ Q | m < f x} ≤ 2⁻¹ * volume Q := by
    let A : ℕ → Set E := fun n ↦ {x ∈ Q | m + ((n : ℝ) + 1)⁻¹ < f x}
    have hA_mono : Monotone A := by
      intro j k hjk x hx
      simp only [mem_ofPred_eq, A] at hx ⊢
      exact ⟨hx.1, lt_of_le_of_lt
        (add_le_add_right (inv_anti₀ (by positivity) (by exact_mod_cast add_le_add_left hjk 1)) m)
        hx.2⟩
    have hA_union : {x ∈ Q | m < f x} = ⋃ n : ℕ, A n := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, A]
      refine ⟨fun ⟨hxQ, hlt⟩ ↦ ?_, fun ⟨n, hxQ, hlt⟩ ↦ ⟨hxQ, lt_of_le_of_lt
        (le_add_of_nonneg_right (by positivity)) hlt⟩⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      exact ⟨n, hxQ, by linarith [one_div ((n : ℝ) + 1) ▸ hn]⟩
    rw [hA_union, hA_mono.measure_iUnion]
    refine iSup_le fun n ↦ ?_
    obtain ⟨s, hsM, hlt⟩ := exists_lt_of_csInf_lt hM_ne
      (lt_add_of_pos_right m (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹))
    refine (measure_mono fun x hx ↦ ?_).trans hsM.2
    simp only [mem_ofPred_eq, A] at hx
    exact ⟨hx.1, hlt.trans hx.2⟩
  have hm_sub : volume Q ≤ 2 * volume {x ∈ Q | f x ≤ m} := by
    have hcov : Q ⊆ {x ∈ Q | f x ≤ m} ∪ {x ∈ Q | m < f x} := fun x hx ↦ by
      rcases le_or_gt (f x) m with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    have hsum : volume Q ≤ volume {x ∈ Q | f x ≤ m} + 2⁻¹ * volume Q :=
      (measure_mono hcov).trans ((measure_union_le _ _).trans (add_le_add_right hm_up _))
    have hmul : 2 * volume Q ≤ 2 * volume {x ∈ Q | f x ≤ m} + volume Q := by
      calc 2 * volume Q ≤ 2 * (volume {x ∈ Q | f x ≤ m} + 2⁻¹ * volume Q) :=
            mul_le_mul_right hsum 2
        _ = 2 * volume {x ∈ Q | f x ≤ m} + (2 * 2⁻¹) * volume Q := by ring
        _ = 2 * volume {x ∈ Q | f x ≤ m} + volume Q := by
            rw [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    exact (ENNReal.add_le_add_iff_right hQtop).1 (by simpa only [two_mul] using hmul)
  have hm_low : ∀ t ∈ Set.Ioo 0 m, 2⁻¹ * volume Q ≤ volume {x ∈ Q | t < f x} := by
    intro t ht
    by_contra! hlt
    exact ht.2.not_ge (csInf_le hM_bdd ⟨ht.1.le, hlt.le⟩)
  exact ⟨m, hm0, hm_up, hm_sub, hm_low⟩

/-- Step 3: Coarea and cube relative isoperimetric bound on `|Z|^((N-1)/N) * m * |Q|^(1/q)` for
a nonnegative Sobolev function `u₀ ∈ W^{1,q}(Q)` at positive median level `m > 0`. -/
private lemma measure_rpow_mul_median_le_openCube {N : ℕ} (hN : 2 ≤ N) {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (hq : q ≠ ⊤) (y : Fin N → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (u₀ : W1p (volume : Measure (EuclideanSpace ℝ (Fin N))) (MeasureTheory.openCube y ρ) q)
    (hu₀_nn : ∀ᵐ x ∂volume.restrict
      (MeasureTheory.openCube y ρ : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ W1p.value u₀ x)
    {m : ℝ} (hm_pos : 0 < m)
    (hm_low : ∀ t ∈ Set.Ioo 0 m,
      2⁻¹ * volume (MeasureTheory.openCube y ρ : Set (EuclideanSpace ℝ (Fin N))) ≤
        volume {x ∈ (MeasureTheory.openCube y ρ : Set (EuclideanSpace ℝ (Fin N))) |
          t < W1p.value u₀ x}) :
    let Q : Set (EuclideanSpace ℝ (Fin N)) := MeasureTheory.openCube y ρ
    let Z₀ := {x ∈ Q | W1p.value u₀ x = 0}
    volume Z₀ ^ (1 - (N : ℝ)⁻¹) *
        (ENNReal.ofReal m * volume Q ^ (1 / q.toReal)) ≤
      ENNReal.ofReal (2 ^ ((2 * (N : ℝ) - 1) / (N : ℝ)) * cubeIsoperimetricConst N) *
        volume Q *
        eLpNorm (W1p.gradient u₀) q (volume.restrict Q) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin N)
  let Q := MeasureTheory.openCube y ρ
  let Z₀ : Set E := {x ∈ (Q : Set E) | W1p.value u₀ x = 0}
  have hq1 : 1 ≤ q := Fact.out
  have hQtop : volume (Q : Set E) ≠ ⊤ := (MeasureTheory.isBounded_openCube y ρ).measure_lt_top.ne
  have hfin : IsFiniteMeasure (volume.restrict (Q : Set E)) :=
    isFiniteMeasure_restrict.2 hQtop
  have hexp : 0 < 1 - (N : ℝ)⁻¹ :=
    sub_pos.2 (inv_lt_one_of_one_lt₀ (by exact_mod_cast hN))
  set w := W1p.posPartAbove hq hm_pos.le u₀
  set v := u₀ - w
  have hv_ae : ∀ᵐ x ∂volume.restrict (Q : Set E),
      W1p.value v x = min (W1p.value u₀ x) m := by
    filter_upwards [W1p.value_sub_ae u₀ w, W1p.value_posPartAbove_ae hq hm_pos.le u₀]
      with x hsub hpos
    rw [hsub, Pi.sub_apply, hpos]
    rcases le_or_gt (W1p.value u₀ x) m with hle | hgt
    · rw [max_eq_right (sub_nonpos.2 hle), sub_zero, min_eq_left hle]
    · rw [max_eq_left (sub_nonneg.2 hgt.le), sub_sub_cancel, min_eq_right hgt.le]
  have hgv_le : ∀ᵐ x ∂volume.restrict (Q : Set E),
      ‖W1p.gradient v x‖ₑ ≤ ‖W1p.gradient u₀ x‖ₑ := by
    filter_upwards [W1p.gradient_sub_ae u₀ w,
      W1p.gradient_posPartAbove_ae hq hm_pos.le u₀] with x hsub hpos
    rw [hsub, Pi.sub_apply, hpos]
    by_cases hx : m < W1p.value u₀ x
    · rw [indicator_of_mem hx, sub_self, eNorm_zero]; exact zero_le
    · rw [indicator_of_notMem hx, sub_zero]
  have hv_loc : LocallyIntegrableOn (W1p.value v) (Q : Set E) volume :=
    (W1p.hasWeakFDerivOn v).locallyIntegrableOn
  have htv : ∫⁻ t, perimeter volume Q {x | t < W1p.value v x} ≤
      ∫⁻ x in (Q : Set E), ‖W1p.gradient u₀ x‖ₑ ∂volume := by
    rw [← totalVariationOn_eq_lintegral_perimeter hv_loc,
      (W1p.hasWeakFDerivOn v).totalVariationOn_eq_setLIntegral_enorm]
    refine lintegral_mono_ae ?_
    filter_upwards [hgv_le] with x hx
    have hiso : ‖innerSL ℝ (W1p.gradient v x)‖ₑ = ‖W1p.gradient v x‖ₑ := by
      simp only [← ofReal_norm, innerSL_apply_norm]
    rw [hiso]
    exact hx
  have hlevel : ∀ t ∈ Set.Ioo 0 m,
      (2⁻¹ * volume Z₀) ^ (1 - (N : ℝ)⁻¹) ≤
        ENNReal.ofReal (cubeIsoperimetricConst N) *
          perimeter volume Q {x | t < W1p.value v x} := by
    intro t ht
    have hAm : NullMeasurableSet {x | t < W1p.value v x} (volume.restrict (Q : Set E)) :=
      _root_.nullMeasurableSet_lt aemeasurable_const
        (Lp.aestronglyMeasurable (W1p.value v)).aemeasurable
    have hae_glob : ∀ᵐ x ∂volume, x ∈ (Q : Set E) →
        W1p.value v x = min (W1p.value u₀ x) m ∧ 0 ≤ W1p.value u₀ x :=
      (ae_restrict_iff' Q.isOpen.measurableSet).1 (hv_ae.and hu₀_nn)
    have hinter_eq : ({x | t < W1p.value v x} ∩ (Q : Set E) : Set E) =ᵐ[volume]
        {x ∈ (Q : Set E) | t < W1p.value u₀ x} := by
      filter_upwards [hae_glob] with x hx
      refine ⟨fun ⟨hvt, hxQ⟩ ↦ ⟨hxQ, ?_⟩, fun ⟨hxQ, hu₀t⟩ ↦ ⟨?_, hxQ⟩⟩
      · change t < W1p.value v x at hvt; rw [(hx hxQ).1] at hvt; exact (lt_min_iff.1 hvt).1
      · change t < W1p.value v x; rw [(hx hxQ).1]; exact lt_min hu₀t ht.2
    have hleft : 2⁻¹ * volume Z₀ ≤ volume ({x | t < W1p.value v x} ∩ (Q : Set E)) := by
      rw [measure_congr hinter_eq]
      exact (mul_le_mul_right (measure_mono (fun _ hx ↦ hx.1 : Z₀ ⊆ (Q : Set E))) _).trans
        (hm_low t ht)
    have hright : 2⁻¹ * volume Z₀ ≤ volume ((Q : Set E) \ {x | t < W1p.value v x}) := by
      let G := {x : E | x ∈ (Q : Set E) →
        W1p.value v x = min (W1p.value u₀ x) m ∧ 0 ≤ W1p.value u₀ x}
      have hGc : volume Gᶜ = 0 := ae_iff.1 hae_glob
      have hsub : Z₀ ⊆ ((Q : Set E) \ {x | t < W1p.value v x}) ∪ Gᶜ := by
        intro x hxZ
        by_cases hxG : x ∈ G
        · refine Or.inl ⟨hxZ.1, fun hvt ↦ ?_⟩
          change t < W1p.value v x at hvt
          have hv0 : W1p.value v x = 0 := by
            rw [(hxG hxZ.1).1, hxZ.2, min_eq_left hm_pos.le]
          exact ht.1.not_ge (hv0 ▸ hvt.le)
        · exact Or.inr hxG
      have hZ_le : volume Z₀ ≤ volume ((Q : Set E) \ {x | t < W1p.value v x}) := by
        calc volume Z₀ ≤ volume (((Q : Set E) \ {x | t < W1p.value v x}) ∪ Gᶜ) :=
              measure_mono hsub
          _ ≤ volume ((Q : Set E) \ {x | t < W1p.value v x}) + volume Gᶜ := measure_union_le _ _
          _ = volume ((Q : Set E) \ {x | t < W1p.value v x}) := by rw [hGc, add_zero]
      calc 2⁻¹ * volume Z₀ ≤ 1 * volume Z₀ :=
            mul_le_mul_left (ENNReal.inv_le_one.2 one_le_two) _
        _ = volume Z₀ := one_mul _
        _ ≤ volume ((Q : Set E) \ {x | t < W1p.value v x}) := hZ_le
    exact (ENNReal.rpow_le_rpow (le_min hleft hright) hexp.le).trans
      (min_measure_inter_openCube_sdiff_rpow_le_perimeter hN y hρ hAm)
  have hint_t : (2⁻¹ * volume Z₀) ^ (1 - (N : ℝ)⁻¹) * ENNReal.ofReal m ≤
      ENNReal.ofReal (cubeIsoperimetricConst N) *
        ∫⁻ x in (Q : Set E), ‖W1p.gradient u₀ x‖ₑ ∂volume := by
    calc (2⁻¹ * volume Z₀) ^ (1 - (N : ℝ)⁻¹) * ENNReal.ofReal m
        = ∫⁻ _ in Set.Ioo (0 : ℝ) m, (2⁻¹ * volume Z₀) ^ (1 - (N : ℝ)⁻¹) ∂volume := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
      _ ≤ ∫⁻ t in Set.Ioo (0 : ℝ) m, ENNReal.ofReal (cubeIsoperimetricConst N) *
            perimeter volume Q {x | t < W1p.value v x} ∂volume :=
          setLIntegral_mono' measurableSet_Ioo fun t ht ↦ hlevel t ht
      _ ≤ ∫⁻ t, ENNReal.ofReal (cubeIsoperimetricConst N) *
            perimeter volume Q {x | t < W1p.value v x} ∂volume := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (cubeIsoperimetricConst N) *
            ∫⁻ t, perimeter volume Q {x | t < W1p.value v x} ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (cubeIsoperimetricConst N) *
            ∫⁻ x in (Q : Set E), ‖W1p.gradient u₀ x‖ₑ ∂volume := mul_le_mul_right htv _
  have hmZ : volume Z₀ ^ (1 - (N : ℝ)⁻¹) * ENNReal.ofReal m ≤
      ENNReal.ofReal (2 ^ ((2 * (N : ℝ) - 1) / (N : ℝ)) * cubeIsoperimetricConst N) *
        ∫⁻ x in (Q : Set E), ‖W1p.gradient u₀ x‖ₑ ∂volume := by
    have h2cancel : (2 : ℝ≥0∞) ^ (1 - (N : ℝ)⁻¹) * ((2 : ℝ≥0∞)⁻¹ * volume Z₀) ^ (1 - (N : ℝ)⁻¹) =
        volume Z₀ ^ (1 - (N : ℝ)⁻¹) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hexp.le, ← mul_assoc,
        ← ENNReal.mul_rpow_of_nonneg _ _ hexp.le,
        ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, ENNReal.one_rpow, one_mul]
    have h2exp : (2 : ℝ) ^ (1 - (N : ℝ)⁻¹) ≤ 2 ^ ((2 * (N : ℝ) - 1) / (N : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have hNr : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
      rw [show (1 : ℝ) - (N : ℝ)⁻¹ = ((N : ℝ) - 1) / (N : ℝ) by field_simp [hNr.ne']]
      exact div_le_div_of_nonneg_right (by linarith) hNr.le
    have h2ofReal : (2 : ℝ≥0∞) ^ (1 - (N : ℝ)⁻¹) =
        ENNReal.ofReal ((2 : ℝ) ^ (1 - (N : ℝ)⁻¹)) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ENNReal.ofReal_rpow_of_pos two_pos]
    calc volume Z₀ ^ (1 - (N : ℝ)⁻¹) * ENNReal.ofReal m
        = (2 : ℝ≥0∞) ^ (1 - (N : ℝ)⁻¹) *
            (((2 : ℝ≥0∞)⁻¹ * volume Z₀) ^ (1 - (N : ℝ)⁻¹) * ENNReal.ofReal m) := by
          rw [← mul_assoc, h2cancel]
      _ ≤ (2 : ℝ≥0∞) ^ (1 - (N : ℝ)⁻¹) *
            (ENNReal.ofReal (cubeIsoperimetricConst N) *
              ∫⁻ x in (Q : Set E), ‖W1p.gradient u₀ x‖ₑ ∂volume) :=
          mul_le_mul_right hint_t _
      _ = ENNReal.ofReal ((2 : ℝ) ^ (1 - (N : ℝ)⁻¹) * cubeIsoperimetricConst N) *
            ∫⁻ x in (Q : Set E), ‖W1p.gradient u₀ x‖ₑ ∂volume := by
          rw [h2ofReal, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (2 ^ ((2 * (N : ℝ) - 1) / (N : ℝ)) * cubeIsoperimetricConst N) *
            ∫⁻ x in (Q : Set E), ‖W1p.gradient u₀ x‖ₑ ∂volume :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right h2exp (cubeIsoperimetricConst_nonneg N))) _
  have hholder : ∫⁻ x in (Q : Set E), ‖W1p.gradient u₀ x‖ₑ ∂volume ≤
      eLpNorm (W1p.gradient u₀) q (volume.restrict (Q : Set E)) *
        volume (Q : Set E) ^ (1 - 1 / q.toReal) := by
    rw [← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (W1p.gradient u₀))]
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (Q : Set E))
      hq1 (Lp.aestronglyMeasurable (W1p.gradient u₀))
    rwa [ENNReal.toReal_one, div_one, Measure.restrict_apply_univ] at h
  have hqr1 : 1 ≤ q.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hq hq1
  have hQ_rpow : volume (Q : Set E) ^ (1 - 1 / q.toReal) * volume (Q : Set E) ^ (1 / q.toReal) =
      volume (Q : Set E) := by
    rw [mul_comm]
    exact ENNReal.rpow_mul_rpow_one_sub _ (by positivity)
      (div_le_one_of_le₀ hqr1 ENNReal.toReal_nonneg)
  calc volume Z₀ ^ (1 - (N : ℝ)⁻¹) * (ENNReal.ofReal m * volume (Q : Set E) ^ (1 / q.toReal))
      = (volume Z₀ ^ (1 - (N : ℝ)⁻¹) * ENNReal.ofReal m) *
          volume (Q : Set E) ^ (1 / q.toReal) := (mul_assoc _ _ _).symm
    _ ≤ (ENNReal.ofReal (2 ^ ((2 * (N : ℝ) - 1) / (N : ℝ)) * cubeIsoperimetricConst N) *
          (eLpNorm (W1p.gradient u₀) q (volume.restrict (Q : Set E)) *
            volume (Q : Set E) ^ (1 - 1 / q.toReal))) *
          volume (Q : Set E) ^ (1 / q.toReal) :=
        mul_le_mul_left (hmZ.trans (mul_le_mul_right hholder _)) _
    _ = ENNReal.ofReal (2 ^ ((2 * (N : ℝ) - 1) / (N : ℝ)) * cubeIsoperimetricConst N) *
          (volume (Q : Set E) ^ (1 - 1 / q.toReal) * volume (Q : Set E) ^ (1 / q.toReal)) *
          eLpNorm (W1p.gradient u₀) q (volume.restrict (Q : Set E)) := by ring
    _ = ENNReal.ofReal (2 ^ ((2 * (N : ℝ) - 1) / (N : ℝ)) * cubeIsoperimetricConst N) *
          volume (Q : Set E) *
          eLpNorm (W1p.gradient u₀) q (volume.restrict (Q : Set E)) := by rw [hQ_rpow]

/-- **DiBenedetto's Weighted Poincaré Inequality on Open Cubes (Cleared-Denominator Form).**
For `2 ≤ N`, `1 ≤ q < ⊤`, `y : Fin N → ℝ`, `0 < ρ`, and any
`u : W1p volume (MeasureTheory.openCube y ρ) q` with zero set
`Z = {x ∈ Q | W1p.value u x = 0}`,
`volume Z ^ (1 - 1/N) * eLpNorm (W1p.value u) q (volume.restrict Q) ≤
  ENNReal.ofReal (cubePoincareConst N) * volume Q *
    eLpNorm (W1p.gradient u) q (volume.restrict Q)`.
The dimensional constant `cubePoincareConst N` is strictly independent of `q`, `y`, `ρ`, `u`, and
`Z`, and no positive-measure hypothesis on `Z` is required. -/
theorem measure_rpow_mul_eLpNorm_value_le_openCube
    {N : ℕ} (hN : 2 ≤ N) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    (y : Fin N → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin N))) (MeasureTheory.openCube y ρ) q) :
    let Q : Set (EuclideanSpace ℝ (Fin N)) := MeasureTheory.openCube y ρ
    volume {x ∈ Q | W1p.value u x = 0} ^ (1 - (N : ℝ)⁻¹) *
        eLpNorm (W1p.value u) q (volume.restrict Q) ≤
      ENNReal.ofReal (cubePoincareConst N) * volume Q *
        eLpNorm (W1p.gradient u) q (volume.restrict Q) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin N)
  let Q := MeasureTheory.openCube y ρ
  have hq1 : 1 ≤ q := Fact.out
  have hN1 : 1 ≤ N := by omega
  have hQtop : volume (Q : Set E) ≠ ⊤ := (MeasureTheory.isBounded_openCube y ρ).measure_lt_top.ne
  have hfin : IsFiniteMeasure (volume.restrict (Q : Set E)) :=
    isFiniteMeasure_restrict.2 hQtop
  set u₀ := W1p.abs hq u
  let Z₀ : Set E := {x ∈ (Q : Set E) | W1p.value u₀ x = 0}
  have hu₀_val : ∀ᵐ x ∂volume.restrict (Q : Set E), W1p.value u₀ x = |W1p.value u x| :=
    W1p.value_abs_ae hq u
  have hu₀_nn : ∀ᵐ x ∂volume.restrict (Q : Set E), 0 ≤ W1p.value u₀ x :=
    hu₀_val.mono fun _ hx ↦ hx ▸ abs_nonneg _
  have hZ_eq : volume Z₀ = volume {x ∈ (Q : Set E) | W1p.value u x = 0} := by
    refine measure_congr ?_
    filter_upwards [(ae_restrict_iff' Q.isOpen.measurableSet).1 hu₀_val] with x hx
    exact ⟨fun ⟨hxQ, h0⟩ ↦ ⟨hxQ, abs_eq_zero.1 ((hx hxQ).symm.trans h0)⟩,
      fun ⟨hxQ, h0⟩ ↦ ⟨hxQ, (hx hxQ).trans (by simp [h0])⟩⟩
  have hval_norm : eLpNorm (W1p.value u₀) q (volume.restrict (Q : Set E)) =
      eLpNorm (W1p.value u) q (volume.restrict (Q : Set E)) :=
    eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
      (hu₀_val.mono fun _ hx ↦ by rw [hx, Real.norm_eq_abs, abs_abs, ← Real.norm_eq_abs])
  have hgrad_norm : eLpNorm (W1p.gradient u₀) q (volume.restrict (Q : Set E)) =
      eLpNorm (W1p.gradient u) q (volume.restrict (Q : Set E)) :=
    eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
      (W1p.norm_gradient_abs_ae hq u)
  rw [← hZ_eq, ← hval_norm, ← hgrad_norm]
  obtain ⟨m, hm0, _, hm_sub, hm_low⟩ :=
    exists_median_level_openCube y hρ ((Lp.memLp (W1p.value u₀)).integrable hq1)
  set w := W1p.posPartAbove hq hm0 u₀
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hsplit_norm : eLpNorm (W1p.value u₀) q (volume.restrict (Q : Set E)) ≤
      eLpNorm (W1p.value w) q (volume.restrict (Q : Set E)) +
        ENNReal.ofReal m * volume (Q : Set E) ^ (1 / q.toReal) := by
    have hpt : ∀ᵐ x ∂volume.restrict (Q : Set E),
        ‖W1p.value u₀ x‖ ≤ ‖W1p.value w x + m‖ := by
      filter_upwards [hu₀_nn, W1p.value_posPartAbove_ae hq hm0 u₀] with x hnn hpos
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn, hpos,
        abs_of_nonneg (add_nonneg (le_max_right _ _) hm0)]
      linarith [le_max_left (W1p.value u₀ x - m) 0]
    calc eLpNorm (W1p.value u₀) q (volume.restrict (Q : Set E))
        ≤ eLpNorm ((fun x ↦ W1p.value w x) + fun _ ↦ m) q (volume.restrict (Q : Set E)) :=
          eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hpt
      _ ≤ eLpNorm (W1p.value w) q (volume.restrict (Q : Set E)) +
            eLpNorm (fun _ : E ↦ m) q (volume.restrict (Q : Set E)) :=
          _root_.MeasureTheory.eLpNorm_add_le hq1
      _ = eLpNorm (W1p.value w) q (volume.restrict (Q : Set E)) +
            ENNReal.ofReal m * volume (Q : Set E) ^ (1 / q.toReal) := by
          rw [eLpNorm_const m hq0 (restrict_openCube_ne_zero y hρ),
            Measure.restrict_apply_univ, Real.eNorm_of_nonneg hm0]
  set C_pw : ℝ := 3 * (volume.real (Metric.ball (0 : E) 1) * (N : ℝ) ^ (((N : ℝ) + 1) / 2))
  have hw_upper : volume Z₀ ^ (1 - (N : ℝ)⁻¹) *
      eLpNorm (W1p.value w) q (volume.restrict (Q : Set E)) ≤
      ENNReal.ofReal C_pw * volume (Q : Set E) *
        eLpNorm (W1p.gradient u₀) q (volume.restrict (Q : Set E)) := by
    let S := {x ∈ (Q : Set E) | W1p.value u₀ x ≤ m}
    have hSQ : S ⊆ (Q : Set E) := fun _ hx ↦ hx.1
    have hwS : ∀ᵐ x ∂volume.restrict S, W1p.value w x = 0 := by
      have hSm : MeasurableSet S := Q.isOpen.measurableSet.inter
        ((Lp.stronglyMeasurable (W1p.value u₀)).measurable measurableSet_Iic)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hSQ
        (W1p.value_posPartAbove_ae hq hm0 u₀), ae_restrict_mem hSm] with x hpos hxS
      rw [hpos, max_eq_right (sub_nonpos.2 hxS.2)]
    have hw_bound := eLpNorm_value_openCube_le_of_ae_zero_on_half hN1 hq y hρ w hSQ hm_sub hwS
    have hgw_le : eLpNorm (W1p.gradient w) q (volume.restrict (Q : Set E)) ≤
        eLpNorm (W1p.gradient u₀) q (volume.restrict (Q : Set E)) := by
      refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
      filter_upwards [W1p.gradient_posPartAbove_ae hq hm0 u₀] with x hx
      rw [hx]
      by_cases hlt : m < W1p.value u₀ x <;> simp [hlt]
    have hZQ : volume Z₀ ^ (1 - (N : ℝ)⁻¹) * volume (Q : Set E) ^ (N : ℝ)⁻¹ ≤
        volume (Q : Set E) := by
      have hexp0 : 0 ≤ (N : ℝ)⁻¹ := by positivity
      have hexp1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN1)
      calc volume Z₀ ^ (1 - (N : ℝ)⁻¹) * volume (Q : Set E) ^ (N : ℝ)⁻¹
          ≤ volume (Q : Set E) ^ (1 - (N : ℝ)⁻¹) * volume (Q : Set E) ^ (N : ℝ)⁻¹ :=
            mul_le_mul_left (ENNReal.rpow_le_rpow
              (measure_mono (fun _ hx ↦ hx.1 : Z₀ ⊆ (Q : Set E))) (sub_nonneg.2 hexp1)) _
        _ = volume (Q : Set E) := by
            rw [mul_comm, ENNReal.rpow_mul_rpow_one_sub _ hexp0 hexp1]
    calc volume Z₀ ^ (1 - (N : ℝ)⁻¹) * eLpNorm (W1p.value w) q (volume.restrict (Q : Set E))
        ≤ volume Z₀ ^ (1 - (N : ℝ)⁻¹) *
            (ENNReal.ofReal C_pw * volume (Q : Set E) ^ (N : ℝ)⁻¹ *
              eLpNorm (W1p.gradient u₀) q (volume.restrict (Q : Set E))) :=
          mul_le_mul_right (hw_bound.trans (mul_le_mul_right hgw_le _)) _
      _ = ENNReal.ofReal C_pw *
            (volume Z₀ ^ (1 - (N : ℝ)⁻¹) * volume (Q : Set E) ^ (N : ℝ)⁻¹) *
            eLpNorm (W1p.gradient u₀) q (volume.restrict (Q : Set E)) := by ring
      _ ≤ ENNReal.ofReal C_pw * volume (Q : Set E) *
            eLpNorm (W1p.gradient u₀) q (volume.restrict (Q : Set E)) := by gcongr
  set C_low : ℝ := 2 ^ ((2 * (N : ℝ) - 1) / (N : ℝ)) * cubeIsoperimetricConst N
  have hm_lower : volume Z₀ ^ (1 - (N : ℝ)⁻¹) *
      (ENNReal.ofReal m * volume (Q : Set E) ^ (1 / q.toReal)) ≤
      ENNReal.ofReal C_low * volume (Q : Set E) *
        eLpNorm (W1p.gradient u₀) q (volume.restrict (Q : Set E)) := by
    rcases hm0.eq_or_lt with rfl | hm_pos
    · simp
    · exact measure_rpow_mul_median_le_openCube hN hq y hρ u₀ hu₀_nn hm_pos hm_low
  calc volume Z₀ ^ (1 - (N : ℝ)⁻¹) * eLpNorm (W1p.value u₀) q (volume.restrict (Q : Set E))
      ≤ volume Z₀ ^ (1 - (N : ℝ)⁻¹) *
          (eLpNorm (W1p.value w) q (volume.restrict (Q : Set E)) +
            ENNReal.ofReal m * volume (Q : Set E) ^ (1 / q.toReal)) :=
        mul_le_mul_right hsplit_norm _
    _ = volume Z₀ ^ (1 - (N : ℝ)⁻¹) * eLpNorm (W1p.value w) q (volume.restrict (Q : Set E)) +
          volume Z₀ ^ (1 - (N : ℝ)⁻¹) *
            (ENNReal.ofReal m * volume (Q : Set E) ^ (1 / q.toReal)) := mul_add _ _ _
    _ ≤ ENNReal.ofReal C_pw * volume (Q : Set E) *
            eLpNorm (W1p.gradient u₀) q (volume.restrict (Q : Set E)) +
          ENNReal.ofReal C_low * volume (Q : Set E) *
            eLpNorm (W1p.gradient u₀) q (volume.restrict (Q : Set E)) :=
        add_le_add hw_upper hm_lower
    _ = (ENNReal.ofReal C_pw + ENNReal.ofReal C_low) * volume (Q : Set E) *
          eLpNorm (W1p.gradient u₀) q (volume.restrict (Q : Set E)) := by ring
    _ = ENNReal.ofReal (cubePoincareConst N) * volume (Q : Set E) *
          eLpNorm (W1p.gradient u₀) q (volume.restrict (Q : Set E)) := by
        have hci := cubeIsoperimetricConst_nonneg N
        rw [← ENNReal.ofReal_add (by positivity : 0 ≤ C_pw) (by positivity : 0 ≤ C_low),
          cubePoincareConst_def]

/-- **DiBenedetto's Weighted Poincaré Inequality on Open Cubes (Guarded Quotient Form).**
For `2 ≤ N`, `1 ≤ q < ⊤`, `y : Fin N → ℝ`, `0 < ρ`, and any
`u : W1p volume (MeasureTheory.openCube y ρ) q` whose zero set
`Z = {x ∈ Q | W1p.value u x = 0}` has strictly positive Lebesgue measure `0 < volume Z`,
`eLpNorm (W1p.value u) q (volume.restrict Q) ≤
  ENNReal.ofReal (cubePoincareConst N) * (volume Q / volume Z ^ (1 - 1/N)) *
    eLpNorm (W1p.gradient u) q (volume.restrict Q)`. -/
theorem eLpNorm_value_le_openCube_of_pos
    {N : ℕ} (hN : 2 ≤ N) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    (y : Fin N → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin N))) (MeasureTheory.openCube y ρ) q)
    (hZ : 0 < volume {x ∈ (MeasureTheory.openCube y ρ : Set (EuclideanSpace ℝ (Fin N))) |
      W1p.value u x = 0}) :
    let Q : Set (EuclideanSpace ℝ (Fin N)) := MeasureTheory.openCube y ρ
    let Z := {x ∈ Q | W1p.value u x = 0}
    eLpNorm (W1p.value u) q (volume.restrict Q) ≤
      ENNReal.ofReal (cubePoincareConst N) * (volume Q / volume Z ^ (1 - (N : ℝ)⁻¹)) *
        eLpNorm (W1p.gradient u) q (volume.restrict Q) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin N)
  let Q := MeasureTheory.openCube y ρ
  let Z : Set E := {x ∈ (Q : Set E) | W1p.value u x = 0}
  have hZtop : volume Z ≠ ⊤ := ne_top_of_le_ne_top
    (MeasureTheory.isBounded_openCube y ρ).measure_lt_top.ne (measure_mono fun _ hx ↦ hx.1)
  have hZpow0 : volume Z ^ (1 - (N : ℝ)⁻¹) ≠ 0 := (ENNReal.rpow_pos hZ hZtop).ne'
  have hZpow_top : volume Z ^ (1 - (N : ℝ)⁻¹) ≠ ⊤ := ENNReal.rpow_ne_top_of_ne_zero hZ.ne' hZtop
  calc eLpNorm (W1p.value u) q (volume.restrict (Q : Set E))
      = (volume Z ^ (1 - (N : ℝ)⁻¹))⁻¹ *
          (volume Z ^ (1 - (N : ℝ)⁻¹) * eLpNorm (W1p.value u) q (volume.restrict (Q : Set E))) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hZpow0 hZpow_top, one_mul]
    _ ≤ (volume Z ^ (1 - (N : ℝ)⁻¹))⁻¹ * (ENNReal.ofReal (cubePoincareConst N) *
          volume (Q : Set E) * eLpNorm (W1p.gradient u) q (volume.restrict (Q : Set E))) :=
        mul_le_mul_right (measure_rpow_mul_eLpNorm_value_le_openCube hN hq y hρ u) _
    _ = ENNReal.ofReal (cubePoincareConst N) * (volume (Q : Set E) / volume Z ^ (1 - (N : ℝ)⁻¹)) *
          eLpNorm (W1p.gradient u) q (volume.restrict (Q : Set E)) := by rw [div_eq_mul_inv]; ring

/-- **Real-Norm Cleared-Denominator Cube Poincaré Inequality.**
For `2 ≤ N`, `1 ≤ q < ⊤`, `y : Fin N → ℝ`, `0 < ρ`, and any
`u : W1p volume (MeasureTheory.openCube y ρ) q`,
`volume.real Z ^ (1 - 1/N) * ‖W1p.value u‖ ≤
  cubePoincareConst N * volume.real Q * ‖W1p.gradient u‖`. -/
theorem measureReal_rpow_mul_norm_value_le_openCube
    {N : ℕ} (hN : 2 ≤ N) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ⊤) (y : Fin N → ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin N)))
      (MeasureTheory.openCube y ρ) q) :
    let Q : Set (EuclideanSpace ℝ (Fin N)) := MeasureTheory.openCube y ρ
    volume.real {x ∈ Q | W1p.value u x = 0} ^ (1 - (N : ℝ)⁻¹) * ‖W1p.value u‖ ≤
      cubePoincareConst N * volume.real Q * ‖W1p.gradient u‖ := by
  dsimp only
  have hQtop : volume (MeasureTheory.openCube y ρ : Set (EuclideanSpace ℝ (Fin N))) ≠ ⊤ :=
    (MeasureTheory.isBounded_openCube y ρ).measure_lt_top.ne
  have hrhs_top : ENNReal.ofReal (cubePoincareConst N) *
      volume (MeasureTheory.openCube y ρ : Set (EuclideanSpace ℝ (Fin N))) *
      eLpNorm (W1p.gradient u) q
        (volume.restrict (MeasureTheory.openCube y ρ : Set (EuclideanSpace ℝ (Fin N)))) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQtop)
      (Lp.eLpNorm_lt_top (W1p.gradient u)).ne
  have h := ENNReal.toReal_mono hrhs_top
    (measure_rpow_mul_eLpNorm_value_le_openCube hN hq y hρ u)
  rw [Lp.norm_def, Lp.norm_def]
  simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (cubePoincareConst_nonneg N), ← measureReal_def] using h

/-- **Real-Norm Guarded Quotient Cube Poincaré Inequality.**
For `2 ≤ N`, `1 ≤ q < ⊤`, `y : Fin N → ℝ`, `0 < ρ`, and any
`u : W1p volume (MeasureTheory.openCube y ρ) q` whose zero set `Z` has `0 < volume Z`,
`‖W1p.value u‖ ≤ cubePoincareConst N * (volume.real Q / volume.real Z ^ (1 - 1/N)) *
  ‖W1p.gradient u‖`. -/
theorem norm_value_le_openCube_of_pos
    {N : ℕ} (hN : 2 ≤ N) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ⊤) (y : Fin N → ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin N)))
      (MeasureTheory.openCube y ρ) q)
    (hZ : 0 < volume {x ∈ (MeasureTheory.openCube y ρ : Set (EuclideanSpace ℝ (Fin N))) |
      W1p.value u x = 0}) :
    let Q : Set (EuclideanSpace ℝ (Fin N)) := MeasureTheory.openCube y ρ
    let Z := {x ∈ Q | W1p.value u x = 0}
    ‖W1p.value u‖ ≤
      cubePoincareConst N * (volume.real Q / volume.real Z ^ (1 - (N : ℝ)⁻¹)) *
        ‖W1p.gradient u‖ := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin N)
  let Q := MeasureTheory.openCube y ρ
  let Z : Set E := {x ∈ (Q : Set E) | W1p.value u x = 0}
  have hZtop : volume Z ≠ ⊤ := ne_top_of_le_ne_top
    (MeasureTheory.isBounded_openCube y ρ).measure_lt_top.ne (measure_mono fun _ hx ↦ hx.1)
  have hZpow_pos : 0 < volume.real Z ^ (1 - (N : ℝ)⁻¹) :=
    Real.rpow_pos_of_pos (ENNReal.toReal_pos hZ.ne' hZtop) _
  have h := measureReal_rpow_mul_norm_value_le_openCube hN hq y hρ u
  calc ‖W1p.value u‖
      = (volume.real Z ^ (1 - (N : ℝ)⁻¹) * ‖W1p.value u‖) / volume.real Z ^ (1 - (N : ℝ)⁻¹) :=
        (mul_div_cancel_left₀ _ hZpow_pos.ne').symm
    _ ≤ (cubePoincareConst N * volume.real (Q : Set E) * ‖W1p.gradient u‖) /
          volume.real Z ^ (1 - (N : ℝ)⁻¹) := div_le_div_of_nonneg_right h hZpow_pos.le
    _ = cubePoincareConst N * (volume.real (Q : Set E) / volume.real Z ^ (1 - (N : ℝ)⁻¹)) *
          ‖W1p.gradient u‖ := by ring

end CubePoincare

/-! ### Failure of the Unguarded Quotient Inequality on Null Zero Sets -/

section Counterexample

/-- **Failure of the Unguarded Cube Poincaré Quotient Inequality on Null Zero Sets.**
For `2 ≤ N`, `1 ≤ q < ⊤`, `y : Fin N → ℝ`, and `0 < ρ`, the constant function
`u = W1p.const 1` on `Q = MeasureTheory.openCube y ρ` satisfies `volume Z = 0` for
`Z = {x ∈ Q | W1p.value u x = 0}`, `eLpNorm (W1p.gradient u) q (volume.restrict Q) = 0`,
`‖W1p.gradient u‖ = 0`, and `eLpNorm (W1p.value u) q (volume.restrict Q) = volume Q ^ (1/q) > 0`:
consequently, the unguarded quotient inequality fails in both `ℝ` and `ℝ≥0∞` for every constant
`γ : ℝ`, whereas the cleared-denominator inequality holds (`0 ≤ 0`). -/
theorem exists_cube_poincare_null_zero_set_counterexample
    {N : ℕ} (hN : 2 ≤ N) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    (y : Fin N → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    let Q := MeasureTheory.openCube y ρ
    let Qs : Set (EuclideanSpace ℝ (Fin N)) := Q
    ∃ u : W1p (volume : Measure (EuclideanSpace ℝ (Fin N))) Q q,
      let Z := {x ∈ Qs | W1p.value u x = 0}
      volume Z = 0 ∧ eLpNorm (W1p.gradient u) q (volume.restrict Qs) = 0 ∧
      ‖W1p.gradient u‖ = 0 ∧
      eLpNorm (W1p.value u) q (volume.restrict Qs) = volume Qs ^ (1 / q.toReal) ∧
      0 < eLpNorm (W1p.value u) q (volume.restrict Qs) ∧ 0 < ‖W1p.value u‖ ∧
      (∀ γ : ℝ, ¬ (‖W1p.value u‖ ≤
        γ * (volume.real Qs / volume.real Z ^ (1 - (N : ℝ)⁻¹)) * ‖W1p.gradient u‖)) ∧
      (∀ γ : ℝ, ¬ (eLpNorm (W1p.value u) q (volume.restrict Qs) ≤
        ENNReal.ofReal γ * (volume Qs / volume Z ^ (1 - (N : ℝ)⁻¹)) *
          eLpNorm (W1p.gradient u) q (volume.restrict Qs))) ∧
      volume Z ^ (1 - (N : ℝ)⁻¹) * eLpNorm (W1p.value u) q (volume.restrict Qs) ≤
        ENNReal.ofReal (cubePoincareConst N) * volume Qs *
          eLpNorm (W1p.gradient u) q (volume.restrict Qs) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin N)
  let Q := MeasureTheory.openCube y ρ
  have hQ0 : volume (Q : Set E) ≠ 0 := volume_openCube_ne_zero y hρ
  have hQtop : volume (Q : Set E) ≠ ⊤ := (MeasureTheory.isBounded_openCube y ρ).measure_lt_top.ne
  have hfin : IsFiniteMeasure (volume.restrict (Q : Set E)) := isFiniteMeasure_restrict.2 hQtop
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  let u : W1p (volume : Measure E) Q q := W1p.const 1
  let Z : Set E := {x ∈ (Q : Set E) | W1p.value u x = 0}
  have hu_ae : ∀ᵐ x ∂volume.restrict (Q : Set E), W1p.value u x = 1 := by
    rw [W1p.value_const]; exact Lp.coeFn_const q (volume.restrict (Q : Set E)) 1
  have hZ0 : volume Z = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_)
      (ae_iff.1 ((ae_restrict_iff' Q.isOpen.measurableSet).1 hu_ae))
    simp only [mem_ofPred_eq]; intro h; exact one_ne_zero ((h hx.1).symm.trans hx.2)
  have hgrad0 : eLpNorm (W1p.gradient u) q (volume.restrict (Q : Set E)) = 0 := by
    rw [← Lp.eNorm_def, W1p.gradient_const, eNorm_zero]
  have hgrad_norm0 : ‖W1p.gradient u‖ = 0 := by rw [W1p.gradient_const, norm_zero]
  have hval_eq : eLpNorm (W1p.value u) q (volume.restrict (Q : Set E)) =
      volume (Q : Set E) ^ (1 / q.toReal) := by
    rw [eLpNorm_congr_ae hu_ae, eLpNorm_const (1 : ℝ) hq0 (restrict_openCube_ne_zero y hρ)]
    simp only [eNorm_one, one_mul, Measure.restrict_apply_univ]; rfl
  have hval_pos : 0 < eLpNorm (W1p.value u) q (volume.restrict (Q : Set E)) := by
    rw [hval_eq]; exact ENNReal.rpow_pos (pos_iff_ne_zero.2 hQ0) hQtop
  have hval_norm_pos : 0 < ‖W1p.value u‖ := by
    rw [Lp.norm_def]; exact ENNReal.toReal_pos hval_pos.ne' (Lp.eLpNorm_lt_top (W1p.value u)).ne
  refine ⟨u, hZ0, hgrad0, hgrad_norm0, hval_eq, hval_pos, hval_norm_pos,
    fun γ hle ↦ ?_, fun γ hle ↦ ?_,
    measure_rpow_mul_eLpNorm_value_le_openCube hN hq y hρ u⟩
  · rw [hgrad_norm0, mul_zero] at hle; exact hval_norm_pos.not_ge hle
  · rw [hgrad0, mul_zero] at hle; exact hval_pos.not_ge hle

end Counterexample

end Sobolev

end
