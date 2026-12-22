module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.BoundedVariation.Perimeter

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Euclidean Unit-Ball Cap Volumes and Dimension-Uniform Asymptotics

Exact slice geometry and dimension-uniform asymptotics of caps cut from the Euclidean unit ball
`Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1` by a half-space `{y | t ≤ ⟪y, v⟫}` (`‖v‖ = 1`):

1. `Metric.unitBallVolume` (`ω_d`), `Metric.unitSphereArea` (`d ω_d`), Lebesgue volume and BV
   perimeter of `ball 0 1`, and Gautschi's inequality `(1 / √(2π)) √d ≤ ω_{d-1}/ω_d ≤ (1/√π) √d`.
2. Orthogonal Fubini slicing for `Metric.unitBallCap` and its strict-inequality variant, yielding
   `Metric.capVolume d t = (ω_{d-1}/ω_d) * ∫ s in t..1, (1 - s^2)^((d - 1)/2)` with boundary values,
   reflection symmetry, monotonicity, positivity, continuity, and derivative.
3. Characteristic step `Metric.capStep`, universal two-sided asymptotics `Metric.capVolume_asymp`,
   and the local disturbance lower bound `Metric.capVolume_disturbance`.

## Main declarations

* `Metric.unitBallVolume`, `Metric.unitBallVolume_def`, `Metric.unitBallVolume_pos`,
  `Metric.unitBallVolume_zero`, `Metric.unitBallVolume_one`, `Metric.unitBallVolume_two`,
  `Metric.volume_real_unitBall_euclideanSpace`, `Metric.unitSphereArea`,
  `Metric.unitSphereArea_def`, `Metric.unitSphereArea_zero`, `Metric.unitSphereArea_pos`,
  `Metric.perimeter_unitBall_euclideanSpace`.
* `Metric.sqrt_sub_half_le_Gamma_add_half_div_Gamma`, `Metric.Gamma_add_half_div_Gamma_le_sqrt`,
  `Metric.unitBallVolume_pred_div_unitBallVolume`, `Metric.unitBallVolume_ratio_bounds`.
* `Metric.unitBallCap`, `Metric.unitBallCap_def`, `Metric.mem_unitBallCap`,
  `Metric.exists_mem_and_notMem_unitBallCap_euclideanFinTwo`, `Metric.capVolume`,
  `Metric.capVolume_def`, `Metric.volume_real_unitBallCap_eq`,
  `Metric.volume_real_unitBallCap_div_eq`, `Metric.volume_real_openUnitBallCap_eq`.
* `Metric.capVolume_nonneg`, `Metric.capVolume_antitoneOn`, `Metric.capVolume_one`,
  `Metric.capVolume_neg_one`, `Metric.capVolume_neg`, `Metric.capVolume_zero`,
  `Metric.capVolume_le_one`, `Metric.capVolume_pos`, `Metric.continuousOn_capVolume`,
  `Metric.hasDerivAt_capVolume`.
* `Metric.capStep`, `Metric.capStep_def`, `Metric.capStep_eq_div_sqrt`, `Metric.capStep_pos`,
  `Metric.capStep_antitoneOn`, `Metric.capVolume_asymp`, `Metric.capVolume_disturbance`.

## References

* Emanuel Carneiro, Julian Weigt, *On the variation and asymptotics of maximal functions*,
  arXiv:2610.18544 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Metric

open MeasureTheory Real Set

/-! ### Unit-Ball Volume, Unit-Sphere Surface Area, and Gautschi Bounds -/

/-- The volume `ω_d = π^(d / 2) / Γ(d / 2 + 1)` of the `d`-dimensional Euclidean unit ball. -/
def unitBallVolume (d : ℕ) : ℝ :=
  Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1)

/-- Definitional unfolding of `Metric.unitBallVolume`. -/
theorem unitBallVolume_def (d : ℕ) :
    unitBallVolume d = Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) := by rfl

/-- The surface area `d * ω_d` of the `(d - 1)`-dimensional Euclidean unit sphere in `ℝ^d`. -/
def unitSphereArea (d : ℕ) : ℝ :=
  (d : ℝ) * unitBallVolume d

/-- Definitional unfolding of `Metric.unitSphereArea`. -/
theorem unitSphereArea_def (d : ℕ) : unitSphereArea d = (d : ℝ) * unitBallVolume d := by rfl

/-- For every dimension `d`, `Metric.unitBallVolume d` is strictly positive. -/
theorem unitBallVolume_pos (d : ℕ) : 0 < unitBallVolume d :=
  div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity))

/-- For every dimension `d`, `Metric.unitBallVolume d` is nonzero. -/
theorem unitBallVolume_ne_zero (d : ℕ) : unitBallVolume d ≠ 0 :=
  (unitBallVolume_pos d).ne'

/-- In dimension `0`, the unit-ball volume equals `1`. -/
@[simp, grind =]
theorem unitBallVolume_zero : unitBallVolume 0 = 1 := by simp [unitBallVolume_def, Real.Gamma_one]

/-- In dimension `1`, the unit-ball volume equals `2`. -/
@[simp, grind =]
theorem unitBallVolume_one : unitBallVolume 1 = 2 := by
  rw [unitBallVolume_def, Nat.cast_one, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
    ← Real.sqrt_eq_rpow]
  field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]

/-- In dimension `2`, the unit-ball volume equals `π`. -/
@[simp, grind =]
theorem unitBallVolume_two : unitBallVolume 2 = Real.pi := by
  rw [unitBallVolume_def, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one,
    show (1 : ℝ) + 1 = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  simp

/-- In dimension `0`, the unit-sphere surface area equals `0`. -/
@[simp, grind =]
theorem unitSphereArea_zero : unitSphereArea 0 = 0 := by simp [unitSphereArea_def]

/-- For every dimension `d`, `Metric.unitSphereArea d` is nonnegative. -/
theorem unitSphereArea_nonneg (d : ℕ) : 0 ≤ unitSphereArea d :=
  mul_nonneg (Nat.cast_nonneg d) (unitBallVolume_pos d).le

/-- For every positive dimension `d ≥ 1`, `Metric.unitSphereArea d` is strictly positive. -/
theorem unitSphereArea_pos {d : ℕ} (hd : 1 ≤ d) : 0 < unitSphereArea d :=
  mul_pos (Nat.cast_pos.mpr hd) (unitBallVolume_pos d)

/-- The real Lebesgue volume of the open unit ball in `EuclideanSpace ℝ (Fin d)` equals
`Metric.unitBallVolume d`. -/
theorem volume_real_unitBall_euclideanSpace (d : ℕ) :
    volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) = unitBallVolume d := by
  rw [TauCeti.volume_real_unitBall, finrank_euclideanSpace_fin, unitBallVolume_def]

/-- For any positive radius `r > 0`, the real Lebesgue volume of `ball 0 r` in
`EuclideanSpace ℝ (Fin d)` equals `unitBallVolume d * r ^ d`. -/
theorem volume_real_ball_euclideanSpace_of_pos (d : ℕ) {r : ℝ} (hr : 0 < r) :
    volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) r) = unitBallVolume d * r ^ d := by
  rw [Measure.real_def, Measure.addHaar_ball_of_pos volume 0 hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le d), ← Measure.real_def,
    volume_real_unitBall_euclideanSpace, mul_comm]

/-- The BV perimeter of the open unit ball in `EuclideanSpace ℝ (Fin d)` equals
`ENNReal.ofReal (Metric.unitSphereArea d)`. -/
theorem perimeter_unitBall_euclideanSpace (d : ℕ) :
    TauCeti.perimeter volume ⊤ (ball (0 : EuclideanSpace ℝ (Fin d)) 1) =
      ENNReal.ofReal (unitSphereArea d) := by
  rw [TauCeti.perimeter_ball one_pos, finrank_euclideanSpace_fin, one_pow, ENNReal.ofReal_one,
    mul_one, ← MeasureTheory.ofReal_measureReal measure_ball_lt_top.ne,
    volume_real_unitBall_euclideanSpace, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg d), unitSphereArea_def]

/-- Lower Gautschi inequality for the Gamma ratio at step `1 / 2`: for every `x > 1 / 2`,
`√(x - 1 / 2) ≤ Γ(x + 1 / 2) / Γ(x)`. -/
theorem sqrt_sub_half_le_Gamma_add_half_div_Gamma {x : ℝ} (hx : 1 / 2 < x) :
    Real.sqrt (x - 1 / 2) ≤ Real.Gamma (x + 1 / 2) / Real.Gamma x := by
  have hx0 : 0 < x := by linarith
  have hxm : 0 < x - 1 / 2 := by linarith
  have hxp : 0 < x + 1 / 2 := by linarith
  have hconv := Real.convexOn_log_Gamma.2 hxm hxp
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • (x - 1 / 2) + (1 / 2 : ℝ) • (x + 1 / 2) = x by
    simp only [smul_eq_mul]; ring] at hconv
  simp only [Function.comp_apply, smul_eq_mul] at hconv
  have hlog_rec : Real.log (Real.Gamma (x + 1 / 2)) =
      Real.log (x - 1 / 2) + Real.log (Real.Gamma (x - 1 / 2)) := by
    rw [show x + 1 / 2 = (x - 1 / 2) + 1 by ring, Real.Gamma_add_one hxm.ne',
      Real.log_mul hxm.ne' (Real.Gamma_pos_of_pos hxm).ne']
  have hexp := Real.exp_le_exp.mpr (show (1 / 2 : ℝ) * Real.log (x - 1 / 2) ≤
      Real.log (Real.Gamma (x + 1 / 2) / Real.Gamma x) by
    rw [Real.log_div (Real.Gamma_pos_of_pos hxp).ne' (Real.Gamma_pos_of_pos hx0).ne']; linarith)
  rw [Real.exp_log (div_pos (Real.Gamma_pos_of_pos hxp) (Real.Gamma_pos_of_pos hx0))] at hexp
  rwa [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hxm, mul_comm]

/-- Upper Gautschi inequality for the Gamma ratio at step `1 / 2`: for every `x > 0`,
`Γ(x + 1 / 2) / Γ(x) ≤ √x`. -/
theorem Gamma_add_half_div_Gamma_le_sqrt {x : ℝ} (hx : 0 < x) :
    Real.Gamma (x + 1 / 2) / Real.Gamma x ≤ Real.sqrt x := by
  have hxp : 0 < x + 1 / 2 := by linarith
  have hconv := Real.convexOn_log_Gamma.2 hx (by linarith : 0 < x + 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (x + 1) = x + 1 / 2 by
    simp only [smul_eq_mul]; ring] at hconv
  simp only [Function.comp_apply, smul_eq_mul] at hconv
  have hlog_rec : Real.log (Real.Gamma (x + 1)) = Real.log x + Real.log (Real.Gamma x) := by
    rw [Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne']
  have hexp := Real.exp_le_exp.mpr (show Real.log (Real.Gamma (x + 1 / 2) / Real.Gamma x) ≤
      (1 / 2 : ℝ) * Real.log x by
    rw [Real.log_div (Real.Gamma_pos_of_pos hxp).ne' (Real.Gamma_pos_of_pos hx).ne']; linarith)
  rw [Real.exp_log (div_pos (Real.Gamma_pos_of_pos hxp) (Real.Gamma_pos_of_pos hx))] at hexp
  rwa [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, mul_comm]

/-- Exact Gamma-function formula for the consecutive unit-ball volume ratio `ω_{d - 1} / ω_d`
for every `d ≥ 1`. -/
theorem unitBallVolume_pred_div_unitBallVolume {d : ℕ} (hd : 1 ≤ d) :
    unitBallVolume (d - 1) / unitBallVolume d =
      Real.Gamma ((d : ℝ) / 2 + 1) / (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) + 1) / 2)) := by
  rw [unitBallVolume_def, unitBallVolume_def, Nat.cast_sub hd, Nat.cast_one,
    show ((d : ℝ) - 1) / 2 + 1 = ((d : ℝ) + 1) / 2 by ring]
  have hpi : Real.pi ^ (((d : ℝ) - 1) / 2) * Real.sqrt Real.pi = Real.pi ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]; congr 1; ring
  have hG1 : Real.Gamma (((d : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG2 : Real.Gamma ((d : ℝ) / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hG1, hG2, (Real.rpow_pos_of_pos Real.pi_pos _).ne',
    (Real.sqrt_pos.mpr Real.pi_pos).ne']
  nlinarith [hpi]

/-- Universal two-sided `√d` bounds on the unit-ball volume ratio `ω_{d - 1} / ω_d` for all
`d ≥ 1`: `(1 / √(2π)) √d ≤ ω_{d - 1} / ω_d ≤ (1 / √π) √d`. -/
theorem unitBallVolume_ratio_bounds {d : ℕ} (hd : 1 ≤ d) :
    (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt d ≤ unitBallVolume (d - 1) / unitBallVolume d ∧
      unitBallVolume (d - 1) / unitBallVolume d ≤ (1 / Real.sqrt Real.pi) * Real.sqrt d := by
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlow := sqrt_sub_half_le_Gamma_add_half_div_Gamma
    (by linarith : (1 / 2 : ℝ) < ((d : ℝ) + 1) / 2)
  have hhigh := Gamma_add_half_div_Gamma_le_sqrt (by linarith : 0 < ((d : ℝ) + 1) / 2)
  rw [show ((d : ℝ) + 1) / 2 + 1 / 2 = (d : ℝ) / 2 + 1 by ring,
    show ((d : ℝ) + 1) / 2 - 1 / 2 = (d : ℝ) / 2 by ring] at hlow
  rw [show ((d : ℝ) + 1) / 2 + 1 / 2 = (d : ℝ) / 2 + 1 by ring] at hhigh
  rw [unitBallVolume_pred_div_unitBallVolume hd,
    show Real.Gamma ((d : ℝ) / 2 + 1) / (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) + 1) / 2)) =
      (1 / Real.sqrt Real.pi) *
        (Real.Gamma ((d : ℝ) / 2 + 1) / Real.Gamma (((d : ℝ) + 1) / 2)) by ring]
  refine ⟨?_, mul_le_mul_of_nonneg_left (hhigh.trans (Real.sqrt_le_sqrt (by linarith)))
    (by positivity)⟩
  calc (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt d
      = (1 / Real.sqrt Real.pi) * Real.sqrt ((d : ℝ) / 2) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div (Nat.cast_nonneg d)]; ring
    _ ≤ (1 / Real.sqrt Real.pi) *
        (Real.Gamma ((d : ℝ) / 2 + 1) / Real.Gamma (((d : ℝ) + 1) / 2)) :=
      mul_le_mul_of_nonneg_left hlow (by positivity)

/-! ### Unit-Ball Caps and Exact Fubini Slice Formulas -/

/-- The unit-ball cap in `EuclideanSpace ℝ (Fin d)` in direction `v` at threshold `t`, consisting
of all points `y` in the open unit ball with `t ≤ ⟪y, v⟫`. -/
def unitBallCap (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 | t ≤ inner ℝ y v}

/-- Definitional unfolding of `Metric.unitBallCap`. -/
theorem unitBallCap_def (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    unitBallCap d v t = {y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 | t ≤ inner ℝ y v} := by rfl

/-- Membership in `Metric.unitBallCap d v t` is `y ∈ ball 0 1 ∧ t ≤ ⟪y, v⟫`. -/
@[simp, grind =]
theorem mem_unitBallCap {d : ℕ} {v y : EuclideanSpace ℝ (Fin d)} {t : ℝ} :
    y ∈ unitBallCap d v t ↔ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∧ t ≤ inner ℝ y v :=
  Iff.rfl

/-- Non-vacuity and non-tautology witness on `EuclideanSpace ℝ (Fin 2)`: the unit-ball cap in
direction `(1, 0)` at threshold `1 / 4` contains `(1 / 2, 0)` and omits `(0, 0)`. -/
theorem exists_mem_and_notMem_unitBallCap_euclideanFinTwo :
    ∃ x y : EuclideanSpace ℝ (Fin 2),
      x ∈ unitBallCap 2 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (1 / 4) ∧
        y ∉ unitBallCap 2 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (1 / 4) := by
  refine ⟨EuclideanSpace.single 0 (1 / 2), 0, ?_, ?_⟩
  · simp only [mem_unitBallCap, mem_ball, dist_zero_right, EuclideanSpace.inner_single_right]
    exact ⟨by rw [PiLp.norm_single]; norm_num, by norm_num⟩
  · simp only [mem_unitBallCap, inner_zero_left]; norm_num

/-- The normalized volume `C_d(t) = (ω_{d - 1} / ω_d) * ∫ s in t..1, (1 - s ^ 2) ^ ((d - 1) / 2)`
of a Euclidean unit-ball cap of height threshold `t`. -/
def capVolume (d : ℕ) (t : ℝ) : ℝ :=
  (unitBallVolume (d - 1) / unitBallVolume d) *
    ∫ s in t..1, (1 - s ^ 2) ^ (((d : ℝ) - 1) / 2)

/-- Definitional unfolding of `Metric.capVolume`. -/
theorem capVolume_def (d : ℕ) (t : ℝ) :
    capVolume d t =
      (unitBallVolume (d - 1) / unitBallVolume d) *
        ∫ s in t..1, (1 - s ^ 2) ^ (((d : ℝ) - 1) / 2) := by rfl

private lemma sqrt_pow_pred_eq_rpow {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt x ^ (d - 1) = x ^ (((d : ℝ) - 1) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx, Nat.cast_sub hd, Nat.cast_one]
  congr 1; ring

private def orthSplitEquiv {d : ℕ} (hd : 1 ≤ d) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := by
  have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (hv ▸ one_ne_zero)
  have hrank : Module.finrank ℝ (ℝ ∙ v)ᗮ = d - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
    rw [finrank_span_singleton hv0, finrank_euclideanSpace_fin] at hadd; omega
  let b : OrthonormalBasis (Fin (d - 1)) ℝ (ℝ ∙ v)ᗮ :=
    (stdOrthonormalBasis ℝ (ℝ ∙ v)ᗮ).reindex (finCongr hrank)
  have horth_b (z : EuclideanSpace ℝ (Fin (d - 1))) :
      inner ℝ (b.repr.symm z : EuclideanSpace ℝ (Fin d)) v = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b.repr.symm z).property
  exact
    { toFun := fun p ↦ p.fst • v + (b.repr.symm p.snd : EuclideanSpace ℝ (Fin d))
      invFun := fun x ↦
        WithLp.toLp 2 (inner ℝ x v, b.repr ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto x))
      map_add' := fun p q ↦ by simp [add_smul, map_add]; abel
      map_smul' := fun r p ↦ by simp [smul_add, smul_smul, map_smul]
      left_inv := fun p ↦ by
        apply WithLp.ofLp_injective 2; ext
        · simp [inner_add_left, real_inner_smul_left, hv, horth_b]
        · have hpv : (ℝ ∙ v)ᗮ.orthogonalProjectionOnto (p.fst • v) = 0 := by
            apply Subtype.ext
            simp only [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_zero]
            refine (Submodule.starProjection_apply_eq_zero_iff (K := (ℝ ∙ v)ᗮ)).mpr ?_
            rw [Submodule.orthogonal_orthogonal]
            exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
          have hpz : (ℝ ∙ v)ᗮ.orthogonalProjectionOnto
              (b.repr.symm p.snd : EuclideanSpace ℝ (Fin d)) = b.repr.symm p.snd := by
            apply Subtype.ext; simp
          simp [map_add, hpv, hpz]
      right_inv := fun x ↦ by
        have h1 : (ℝ ∙ v).starProjection x = inner ℝ x v • v := by
          rw [Submodule.starProjection_unit_singleton ℝ hv, real_inner_comm]
        change inner ℝ x v • v +
            (b.repr.symm (b.repr ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto x)) :
              EuclideanSpace ℝ (Fin d)) = x
        rw [LinearIsometryEquiv.symm_apply_apply]
        change (inner ℝ x v • v) + (ℝ ∙ v)ᗮ.starProjection x = x
        rw [← h1]; exact Submodule.starProjection_add_starProjection_orthogonal x
      norm_map' := fun p ↦ by
        have horth : inner ℝ (p.fst • v) (b.repr.symm p.snd : EuclideanSpace ℝ (Fin d)) = 0 := by
          rw [real_inner_smul_left, real_inner_comm, horth_b, mul_zero]
        have hcoe : ‖(b.repr.symm p.snd : EuclideanSpace ℝ (Fin d))‖ = ‖p.snd‖ :=
          b.repr.symm.norm_map p.snd
        have hsq : ‖p.fst • v + (b.repr.symm p.snd : EuclideanSpace ℝ (Fin d))‖ ^ 2 =
            ‖p‖ ^ 2 := by
          rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, hv, mul_one, hcoe,
            WithLp.prod_norm_sq_eq_of_L2]
        exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg p))
          (le_of_sq_le_sq hsq.ge (norm_nonneg _)) }

private lemma inner_orthSplitEquiv {d : ℕ} (hd : 1 ≤ d) {v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ = 1) (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :
    inner ℝ (orthSplitEquiv hd hv p) v = p.fst :=
  congrArg (fun q ↦ (WithLp.ofLp q).1) ((orthSplitEquiv hd hv).symm_apply_apply p)

private lemma volume_real_ball_slice_helper {d : ℕ} (hd : 1 ≤ d)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) {P : ℝ → Prop}
    (hP_meas : MeasurableSet {s : ℝ | P s})
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (hP_ae : ({s : ℝ | s ∈ Ioo (-1 : ℝ) 1 ∧ P s} : Set ℝ) =ᵐ[volume] Ioc t 1) :
    volume.real {y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 | P (inner ℝ y v)} =
      unitBallVolume (d - 1) * ∫ s in t..1, (1 - s ^ 2) ^ (((d : ℝ) - 1) / 2) := by
  let Φ := orthSplitEquiv hd hv
  let e : ℝ × EuclideanSpace ℝ (Fin (d - 1)) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    (MeasurableEquiv.toLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))).trans
      Φ.toHomeomorph.toMeasurableEquiv
  have he_mp : MeasurePreserving e (volume.prod volume) volume :=
    Φ.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ (EuclideanSpace ℝ (Fin (d - 1))))
  have hinner_e (p : ℝ × EuclideanSpace ℝ (Fin (d - 1))) : inner ℝ (e p) v = p.1 :=
    inner_orthSplitEquiv hd hv (WithLp.toLp 2 p)
  have hmem_ball (p : ℝ × EuclideanSpace ℝ (Fin (d - 1))) :
      e p ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 ↔
        p.1 ∈ Ioo (-1 : ℝ) 1 ∧
          p.2 ∈ ball (0 : EuclideanSpace ℝ (Fin (d - 1))) (Real.sqrt (1 - p.1 ^ 2)) := by
    have hnorm_sq : ‖e p‖ ^ 2 = p.1 ^ 2 + ‖p.2‖ ^ 2 := by
      have h1 : ‖e p‖ ^ 2 = ‖WithLp.toLp 2 p‖ ^ 2 := congrArg (· ^ 2) (Φ.norm_map _)
      rw [h1, WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
    simp only [mem_ball, dist_zero_right, mem_Ioo]
    refine ⟨fun hlt ↦ ?_, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ?_⟩
    · have hsq : p.1 ^ 2 + ‖p.2‖ ^ 2 < 1 := by nlinarith [hnorm_sq, norm_nonneg (e p)]
      have hp1 : |p.1| < 1 := by
        have h1 : p.1 ^ 2 < 1 ^ 2 := by nlinarith [sq_nonneg ‖p.2‖]
        simpa [abs_of_pos one_pos] using sq_lt_sq.mp h1
      exact ⟨abs_lt.mp hp1, (Real.lt_sqrt (norm_nonneg _)).mpr (by linarith)⟩
    · have hp2 : ‖p.2‖ ^ 2 < 1 - p.1 ^ 2 := (Real.lt_sqrt (norm_nonneg _)).mp h3
      have habs := sq_lt_sq.mp (by linarith : ‖e p‖ ^ 2 < 1 ^ 2)
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos one_pos] at habs
  let S : Set (EuclideanSpace ℝ (Fin d)) :=
    {y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 | P (inner ℝ y v)}
  have hS_meas : MeasurableSet S :=
    measurableSet_ball.inter ((continuous_id.inner continuous_const).measurable hP_meas)
  have hS_fin : volume S ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono fun _ hx ↦ hx.1)
  rw [(integral_indicator_one hS_meas).symm,
    ← he_mp.integral_comp' (g := S.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ))]
  have hint_prod : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin (d - 1)) ↦
      S.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) (e p)) (volume.prod volume) := by
    change Integrable (S.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) ∘ e) (volume.prod volume)
    rw [he_mp.integrable_comp_emb e.measurableEmbedding, integrable_indicator_iff hS_meas]
    exact integrableOn_const hS_fin
  rw [MeasureTheory.integral_prod _ hint_prod]
  let A : Set ℝ := {s : ℝ | s ∈ Ioo (-1 : ℝ) 1 ∧ P s}
  have hA_meas : MeasurableSet A := measurableSet_Ioo.inter hP_meas
  have hslice : ∀ s : ℝ,
      ∫ z : EuclideanSpace ℝ (Fin (d - 1)),
          S.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) (e (s, z)) =
        A.indicator (fun s ↦ unitBallVolume (d - 1) * (1 - s ^ 2) ^ (((d : ℝ) - 1) / 2)) s := by
    intro s; by_cases hs : s ∈ A
    · rw [Set.indicator_of_mem hs]
      have hsub_pos : 0 < 1 - s ^ 2 := by nlinarith [hs.1.1, hs.1.2]
      have hind : (fun z : EuclideanSpace ℝ (Fin (d - 1)) ↦
            S.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) (e (s, z))) =
          (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) (Real.sqrt (1 - s ^ 2))).indicator
            (1 : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) := by
        ext z; by_cases hz : z ∈ ball (0 : EuclideanSpace ℝ (Fin (d - 1))) (Real.sqrt (1 - s ^ 2))
        · have heS : e (s, z) ∈ S :=
            ⟨(hmem_ball (s, z)).mpr ⟨hs.1, hz⟩, by rw [hinner_e]; exact hs.2⟩
          rw [Set.indicator_of_mem heS, Set.indicator_of_mem hz]; rfl
        · have heS : e (s, z) ∉ S := fun h ↦ hz ((hmem_ball (s, z)).mp h.1).2
          rw [Set.indicator_of_notMem heS, Set.indicator_of_notMem hz]
      rw [hind, integral_indicator_one measurableSet_ball,
        volume_real_ball_euclideanSpace_of_pos (d - 1) (Real.sqrt_pos.mpr hsub_pos),
        sqrt_pow_pred_eq_rpow hd hsub_pos.le]
    · rw [Set.indicator_of_notMem hs]
      have hzero : ∀ z : EuclideanSpace ℝ (Fin (d - 1)),
          S.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) (e (s, z)) = 0 := fun z ↦
        Set.indicator_of_notMem (fun (h : e (s, z) ∈ S) ↦
          hs ⟨((hmem_ball (s, z)).mp h.1).1, by have := h.2; rwa [hinner_e] at this⟩) _
      simp [hzero]
  simp_rw [hslice]
  rw [integral_indicator hA_meas, MeasureTheory.setIntegral_congr_set hP_ae,
    ← intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_const_mul]

/-- Exact Fubini slice identity for the Lebesgue volume of a unit-ball cap: for `d ≥ 1`,
`‖v‖ = 1`, and `t ∈ [-1, 1]`,
`volume.real (unitBallCap d v t) = unitBallVolume d * capVolume d t`. -/
theorem volume_real_unitBallCap_eq {d : ℕ} (hd : 1 ≤ d)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    volume.real (unitBallCap d v t) = unitBallVolume d * capVolume d t := by
  have hP_ae : ({s : ℝ | s ∈ Ioo (-1 : ℝ) 1 ∧ t ≤ s} : Set ℝ) =ᵐ[volume] Ioc t 1 := by
    rw [MeasureTheory.ae_eq_set]
    constructor
    · refine measure_mono_null (fun s hs ↦ ?_) (measure_singleton t)
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_Ioo, mem_Ioc, Set.mem_singleton_iff] at hs ⊢
      by_contra hne; exact hs.2 ⟨lt_of_le_of_ne hs.1.2 (Ne.symm hne), hs.1.1.2.le⟩
    · refine measure_mono_null (fun s hs ↦ ?_) (measure_singleton (1 : ℝ))
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_Ioo, mem_Ioc, Set.mem_singleton_iff] at hs ⊢
      by_contra hne
      exact hs.2 ⟨⟨lt_of_le_of_lt ht.1 hs.1.1, lt_of_le_of_ne hs.1.2 hne⟩, hs.1.1.le⟩
  have h := volume_real_ball_slice_helper hd hv (P := fun s ↦ t ≤ s) measurableSet_Ici ht hP_ae
  rw [unitBallCap_def, h, capVolume_def]
  field_simp [unitBallVolume_ne_zero d]

/-- Normalized Fubini slice identity: for `d ≥ 1`, `‖v‖ = 1`, and
`t ∈ [-1, 1]`, the ratio of the cap volume to the unit-ball volume equals `Metric.capVolume d t`. -/
theorem volume_real_unitBallCap_div_eq {d : ℕ} (hd : 1 ≤ d)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    volume.real (unitBallCap d v t) / volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) =
      capVolume d t := by
  rw [volume_real_unitBallCap_eq hd hv ht, volume_real_unitBall_euclideanSpace,
    mul_div_cancel_left₀ _ (unitBallVolume_ne_zero d)]

/-- The strict-inequality cap `{y ∈ ball 0 1 | t < ⟪y, v⟫}` has the same real Lebesgue volume as
`Metric.unitBallCap d v t` for every `d ≥ 1`, `‖v‖ = 1`, and `t ∈ [-1, 1]`. -/
theorem volume_real_openUnitBallCap_eq {d : ℕ} (hd : 1 ≤ d)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    volume.real {y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 | t < inner ℝ y v} =
      volume.real (unitBallCap d v t) := by
  have hP_ae : ({s : ℝ | s ∈ Ioo (-1 : ℝ) 1 ∧ t < s} : Set ℝ) =ᵐ[volume] Ioc t 1 := by
    rw [MeasureTheory.ae_eq_set]
    constructor
    · refine measure_mono_null (fun s hs ↦ ?_) measure_empty
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_Ioo, mem_Ioc] at hs
      exact False.elim (hs.2 ⟨hs.1.2, hs.1.1.2.le⟩)
    · refine measure_mono_null (fun s hs ↦ ?_) (measure_singleton (1 : ℝ))
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_Ioo, mem_Ioc, Set.mem_singleton_iff] at hs ⊢
      by_contra hne
      exact hs.2 ⟨⟨lt_of_le_of_lt ht.1 hs.1.1, lt_of_le_of_ne hs.1.2 hne⟩, hs.1.1⟩
  have h := volume_real_ball_slice_helper hd hv (P := fun s ↦ t < s) measurableSet_Ioi ht hP_ae
  rw [h, volume_real_unitBallCap_eq hd hv ht, capVolume_def]
  field_simp [unitBallVolume_ne_zero d]

/-! ### Basic Analytic Properties of `Metric.capVolume` -/

private lemma continuous_capIntegrand {d : ℕ} (hd : 1 ≤ d) :
    Continuous (fun s : ℝ ↦ (1 - s ^ 2) ^ (((d : ℝ) - 1) / 2)) := by
  have hexp : 0 ≤ ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  rcases eq_or_lt_of_le hexp with h0 | hpos
  · simp [← h0, continuous_const]
  · exact (continuous_const.sub (continuous_pow 2)).rpow_const fun _ ↦ Or.inr hpos.le

private lemma capIntegrand_nonneg {d : ℕ} {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    0 ≤ (1 - s ^ 2) ^ (((d : ℝ) - 1) / 2) :=
  Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _

private lemma capVolume_one_dim (t : ℝ) : capVolume 1 t = (1 - t) / 2 := by
  rw [capVolume_def, Nat.sub_self, unitBallVolume_zero, unitBallVolume_one,
    show (((1 : ℕ) : ℝ) - 1) / 2 = 0 by norm_num]
  simp only [Real.rpow_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring

/-- At threshold `1`, the normalized cap volume vanishes: `Metric.capVolume d 1 = 0`. -/
@[simp, grind =]
theorem capVolume_one (d : ℕ) : capVolume d 1 = 0 := by simp [capVolume_def]

/-- At threshold `-1` in dimension `d ≥ 1`, the normalized cap volume equals `1`. -/
theorem capVolume_neg_one {d : ℕ} (hd : 1 ≤ d) : capVolume d (-1) = 1 := by
  let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have hv : ‖v‖ = 1 := by simp [v]
  have hcap : unitBallCap d v (-1) = ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    ext y; simp only [mem_unitBallCap, and_iff_left_iff_imp]; intro hy
    have hny : ‖y‖ < 1 := by simpa [mem_ball, dist_zero_right] using hy
    have habs : |inner ℝ y v| ≤ 1 :=
      (abs_real_inner_le_norm y v).trans (by rw [hv]; linarith)
    exact (abs_le.mp habs).1
  have h := volume_real_unitBallCap_div_eq hd hv (t := -1) (by norm_num)
  rw [hcap, volume_real_unitBall_euclideanSpace, div_self (unitBallVolume_ne_zero d)] at h
  exact h.symm

/-- For every `d` and `t ∈ [-1, 1]`, the normalized cap volume is nonnegative. -/
theorem capVolume_nonneg (d : ℕ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : 0 ≤ capVolume d t := by
  rw [capVolume_def]
  exact mul_nonneg (div_pos (unitBallVolume_pos _) (unitBallVolume_pos _)).le
    (intervalIntegral.integral_nonneg ht.2 fun s hs ↦
      capIntegrand_nonneg ⟨le_trans ht.1 hs.1, hs.2⟩)

/-- For `d ≥ 1`, `Metric.capVolume d` is antitone on `[-1, 1]`. -/
theorem capVolume_antitoneOn {d : ℕ} (hd : 1 ≤ d) : AntitoneOn (capVolume d) (Icc (-1 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ hle
  rw [capVolume_def, capVolume_def]
  refine mul_le_mul_of_nonneg_left ?_ (div_pos (unitBallVolume_pos _) (unitBallVolume_pos _)).le
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((continuous_capIntegrand hd).intervalIntegrable t₁ t₂)
    ((continuous_capIntegrand hd).intervalIntegrable t₂ 1)]
  have hnn : 0 ≤ ∫ s in t₁..t₂, (1 - s ^ 2) ^ (((d : ℝ) - 1) / 2) :=
    intervalIntegral.integral_nonneg hle fun s hs ↦
      capIntegrand_nonneg ⟨le_trans ht₁.1 hs.1, le_trans hs.2 ht₂.2⟩
  linarith

/-- For `d ≥ 1` and `t ∈ [-1, 1]`, the normalized cap volume is at most `1`. -/
theorem capVolume_le_one {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    capVolume d t ≤ 1 := by
  rw [← capVolume_neg_one hd]; exact capVolume_antitoneOn hd (by norm_num) ht ht.1

/-- Reflection symmetry of the normalized cap volume: for `d ≥ 1` and every `t : ℝ`,
`capVolume d (-t) = 1 - capVolume d t`. -/
theorem capVolume_neg {d : ℕ} (hd : 1 ≤ d) (t : ℝ) : capVolume d (-t) = 1 - capVolume d t := by
  have hcomp : ∫ s in (-1 : ℝ)..(-t), (1 - s ^ 2) ^ (((d : ℝ) - 1) / 2) =
      ∫ s in t..1, (1 - s ^ 2) ^ (((d : ℝ) - 1) / 2) := by
    have h := (intervalIntegral.integral_comp_neg
      (f := fun s : ℝ ↦ (1 - s ^ 2) ^ (((d : ℝ) - 1) / 2)) (a := t) (b := 1)).symm
    simp only [neg_sq] at h
    exact h
  have hsum : (∫ s in (-1 : ℝ)..(-t), (1 - s ^ 2) ^ (((d : ℝ) - 1) / 2)) +
      (∫ s in (-t)..1, (1 - s ^ 2) ^ (((d : ℝ) - 1) / 2)) =
      ∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ (((d : ℝ) - 1) / 2) :=
    intervalIntegral.integral_add_adjacent_intervals
      ((continuous_capIntegrand hd).intervalIntegrable (μ := volume) (-1) (-t))
      ((continuous_capIntegrand hd).intervalIntegrable (μ := volume) (-t) 1)
  have hadd : capVolume d t + capVolume d (-t) = 1 := by
    rw [capVolume_def, capVolume_def, ← mul_add, ← hcomp, hsum, ← capVolume_def]
    exact capVolume_neg_one hd
  linarith

/-- At threshold `0` in dimension `d ≥ 1`, the hemisphere cap has normalized volume `1 / 2`. -/
theorem capVolume_zero {d : ℕ} (hd : 1 ≤ d) : capVolume d 0 = 1 / 2 := by
  have h := capVolume_neg hd 0; rw [neg_zero] at h; linarith

/-- For `d ≥ 1` and `t ∈ [-1, 1)`, the normalized cap volume is strictly positive. -/
theorem capVolume_pos {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : t ∈ Ico (-1 : ℝ) 1) :
    0 < capVolume d t := by
  rw [capVolume_def]
  refine mul_pos (div_pos (unitBallVolume_pos _) (unitBallVolume_pos _))
    (intervalIntegral.integral_pos ht.2 (continuous_capIntegrand hd).continuousOn
      (fun s hs ↦ capIntegrand_nonneg ⟨le_trans ht.1 hs.1.le, hs.2⟩) ⟨(t + 1) / 2, ?_, ?_⟩)
  · constructor <;> linarith [ht.2]
  · exact Real.rpow_pos_of_pos (by nlinarith [ht.1, ht.2]) _

/-- For `d ≥ 1`, `Metric.capVolume d` is continuous on `[-1, 1]`. -/
theorem continuousOn_capVolume {d : ℕ} (hd : 1 ≤ d) :
    ContinuousOn (capVolume d) (Icc (-1 : ℝ) 1) := by
  have hint : Continuous (fun t : ℝ ↦ ∫ s in (1 : ℝ)..t, (1 - s ^ 2) ^ (((d : ℝ) - 1) / 2)) :=
    intervalIntegral.continuous_primitive
      (fun a b ↦ (continuous_capIntegrand hd).intervalIntegrable a b) 1
  have hfun : capVolume d = fun t ↦
      -(unitBallVolume (d - 1) / unitBallVolume d) *
        ∫ s in (1 : ℝ)..t, (1 - s ^ 2) ^ (((d : ℝ) - 1) / 2) := by
    ext t; rw [capVolume_def, intervalIntegral.integral_symm 1 t]; ring
  rw [hfun]; exact (continuous_const.mul hint).continuousOn

/-- For `d ≥ 1` and every `t : ℝ`, `Metric.capVolume d` has derivative
`-(ω_{d - 1} / ω_d) * (1 - t ^ 2) ^ ((d - 1) / 2)` at `t`. -/
theorem hasDerivAt_capVolume {d : ℕ} (hd : 1 ≤ d) (t : ℝ) :
    HasDerivAt (capVolume d)
      (-(unitBallVolume (d - 1) / unitBallVolume d) * (1 - t ^ 2) ^ (((d : ℝ) - 1) / 2)) t := by
  have hfun : capVolume d = fun u ↦
      -(unitBallVolume (d - 1) / unitBallVolume d) *
        ∫ s in (1 : ℝ)..u, (1 - s ^ 2) ^ (((d : ℝ) - 1) / 2) := by
    ext u; rw [capVolume_def, intervalIntegral.integral_symm 1 u]; ring
  rw [hfun]
  exact (intervalIntegral.integral_hasDerivAt_right
    ((continuous_capIntegrand hd).intervalIntegrable 1 t)
    ((continuous_capIntegrand hd).stronglyMeasurableAtFilter volume (nhds t))
    (continuous_capIntegrand hd).continuousAt).const_mul _

/-! ### Characteristic Step, Cap-Volume Asymptotics, and Disturbance Bound -/

/-- The characteristic step size `ε(t) = (1 - t ^ 2) / (2 * d * (t + d ^ (-1 / 2)))` controlling
the effective width of the cap-volume integral near height `t`. -/
def capStep (d : ℕ) (t : ℝ) : ℝ :=
  (1 - t ^ 2) / (2 * (d : ℝ) * (t + (d : ℝ) ^ (-(1 / 2 : ℝ))))

/-- Definitional unfolding of `Metric.capStep`. -/
theorem capStep_def (d : ℕ) (t : ℝ) :
    capStep d t = (1 - t ^ 2) / (2 * (d : ℝ) * (t + (d : ℝ) ^ (-(1 / 2 : ℝ)))) := by rfl

/-- Equivalent `√d`-form of `Metric.capStep` for every `d ≥ 1`:
`capStep d t = (1 - t ^ 2) / (2 * √d * (t * √d + 1))`. -/
theorem capStep_eq_div_sqrt {d : ℕ} (hd : 1 ≤ d) (t : ℝ) :
    capStep d t = (1 - t ^ 2) / (2 * Real.sqrt d * (t * Real.sqrt d + 1)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  rw [capStep_def, Real.rpow_neg hd_pos.le, ← Real.sqrt_eq_rpow]
  congr 1; field_simp [hsd_pos.ne']; rw [Real.sq_sqrt hd_pos.le]

/-- For `d ≥ 1` and `t ∈ [0, 1)`, `Metric.capStep d t` is strictly positive. -/
theorem capStep_pos {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : 0 < capStep d t := by
  rw [capStep_eq_div_sqrt hd]
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have ht0 : 0 ≤ t := ht.1
  exact div_pos (by nlinarith [ht.1, ht.2]) (by positivity)

/-- For `d ≥ 1`, `Metric.capStep d` is antitone on `[0, 1]`. -/
theorem capStep_antitoneOn {d : ℕ} (hd : 1 ≤ d) : AntitoneOn (capStep d) (Icc (0 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ hle
  rw [capStep_eq_div_sqrt hd, capStep_eq_div_sqrt hd]
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have ht1 : 0 ≤ t₁ := ht₁.1
  have hden1 : 0 < 2 * Real.sqrt d * (t₁ * Real.sqrt d + 1) := by positivity
  exact (div_le_div_of_nonneg_left (by nlinarith [ht₂.1, ht₂.2]) hden1
    (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))).trans
    (div_le_div_of_nonneg_right (by nlinarith [ht₁.1, ht₂.1]) hden1.le)

/-- For `d ≥ 1` and `t ∈ [0, 1)`, `capStep d t ≤ (√d)⁻¹`. -/
theorem capStep_le_inv_sqrt {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    capStep d t ≤ (Real.sqrt d)⁻¹ := by
  rw [capStep_eq_div_sqrt hd]
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have ht0 : 0 ≤ t := ht.1
  rw [div_le_iff₀ (by positivity),
    show (Real.sqrt d)⁻¹ * (2 * Real.sqrt d * (t * Real.sqrt d + 1)) =
      2 * (t * Real.sqrt d + 1) by field_simp [hsd.ne']]
  nlinarith [ht.1, hsd]

/-- For `d ≥ 1` and `t ∈ [0, 1)`, `capStep d t ≤ (1 - t) / 2`. -/
theorem capStep_le_half_sub {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    capStep d t ≤ (1 - t) / 2 := by
  rw [capStep_eq_div_sqrt hd]
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsd : 1 ≤ Real.sqrt d := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hd_real
  have ht0 : 0 ≤ t := ht.1
  rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
  have hsq : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt (by positivity)
  have h2 : 1 + t ≤ Real.sqrt d * (t * Real.sqrt d + 1) := by nlinarith [ht.1, hsd, hd_real, hsq]
  nlinarith [ht.2]

private lemma one_sub_inv_pow_pred_ge_exp_neg_one {d : ℕ} (hd : 2 ≤ d) :
    Real.exp (-1) ≤ (1 - 1 / (d : ℝ)) ^ (d - 1) := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdm_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hbase_pos : 0 < 1 - 1 / (d : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hinv_le : (1 - 1 / (d : ℝ))⁻¹ ≤ Real.exp (1 / ((d : ℝ) - 1)) := by
    rw [show (1 - 1 / (d : ℝ))⁻¹ = 1 / ((d : ℝ) - 1) + 1 by
      field_simp [(by linarith : (d : ℝ) ≠ 0), hdm_pos.ne']; ring]
    exact Real.add_one_le_exp _
  have hpow : ((1 - 1 / (d : ℝ))⁻¹) ^ (d - 1) ≤ Real.exp 1 :=
    (pow_le_pow_left₀ (inv_nonneg.mpr hbase_pos.le) hinv_le (d - 1)).trans_eq <| by
      rw [← exp_natCast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      congr 1; field_simp [hdm_pos.ne']
  rw [Real.exp_neg]
  have hle := inv_anti₀ (pow_pos (inv_pos.mpr hbase_pos) (d - 1)) hpow
  rwa [inv_pow, inv_inv] at hle

private lemma one_sub_cap_decay_le {d : ℕ} (hd : 2 ≤ d) :
    (1 - 1 / (32 * (d : ℝ))) ^ (d - 1) ≤ 64 / 65 := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hbase_nn : 0 ≤ 1 - 1 / (32 * (d : ℝ)) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have h1 : 1 - 1 / (32 * (d : ℝ)) ≤ Real.exp (-(1 / (32 * (d : ℝ)))) := by
    linarith [Real.add_one_le_exp (-(1 / (32 * (d : ℝ))))]
  have h2 : (1 - 1 / (32 * (d : ℝ))) ^ (d - 1) ≤ Real.exp (-(1 / 64 : ℝ)) :=
    (pow_le_pow_left₀ hbase_nn h1 (d - 1)).trans <| by
      rw [← exp_natCast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      refine Real.exp_le_exp.mpr ?_
      have hhalf : (1 / 2 : ℝ) ≤ ((d : ℝ) - 1) / (d : ℝ) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      linarith [show ((d : ℝ) - 1) * (-(1 / (32 * (d : ℝ)))) =
        -((((d : ℝ) - 1) / (d : ℝ)) / 32) by ring]
  refine h2.trans ?_
  rw [Real.exp_neg]
  have h65 : (65 / 64 : ℝ) ≤ Real.exp (1 / 64 : ℝ) := by linarith [Real.add_one_le_exp (1 / 64 : ℝ)]
  linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 65 / 64) h65,
    show ((65 / 64 : ℝ))⁻¹ = 64 / 65 by norm_num]

private lemma hasDerivAt_sqrt_one_sub_sq {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)) (-s / Real.sqrt (1 - s ^ 2)) s := by
  have hsub : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (0 - (2 : ℕ) * s ^ (2 - 1)) s :=
    (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_pow 2 s)
  convert h1.sqrt hsub.ne' using 1
  norm_num; ring

private lemma sqrt_one_sub_sq_lower_step {d : ℕ} (hd : 2 ≤ d) {t s : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) (hts : t ≤ s) (hs : s ≤ t + capStep d t) :
    (1 - 1 / (d : ℝ)) * Real.sqrt (1 - t ^ 2) ≤ Real.sqrt (1 - s ^ 2) := by
  have hd1 : 1 ≤ d := by omega
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd1)
  have ht0 : 0 ≤ t := ht.1
  have hs_lt : s < 1 := by linarith [ht.2, capStep_le_half_sub hd1 ht]
  rcases eq_or_lt_of_le hts with rfl | hts_lt
  · have : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
    nlinarith [Real.sqrt_nonneg (1 - t ^ 2)]
  · obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2))
      (fun x ↦ -x / Real.sqrt (1 - x ^ 2)) hts_lt
      (continuous_const.sub (continuous_pow 2)).sqrt.continuousOn
      (fun x hx ↦ hasDerivAt_sqrt_one_sub_sq ⟨le_trans ht.1 hx.1.le, lt_trans hx.2 hs_lt⟩)
    have hξ_sub_pos : 0 < 1 - ξ ^ 2 := by nlinarith [ht.1, hξ.1, hξ.2, hs_lt]
    have ht_sub_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hsqrt_ge : Real.sqrt (1 - t ^ 2) / 2 ≤ Real.sqrt (1 - ξ ^ 2) := by
      have h1 : (1 - t) / 2 ≤ 1 - ξ := by linarith [hξ.2, hs, capStep_le_half_sub hd1 ht]
      calc Real.sqrt (1 - t ^ 2) / 2 = Real.sqrt ((1 - t ^ 2) / 4) := by
            rw [Real.sqrt_div ht_sub_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq two_pos.le]
        _ ≤ Real.sqrt (1 - ξ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [ht.1, ht.2, hξ.1])
    have hslope_ge : -(2 * (t + (Real.sqrt d)⁻¹) / Real.sqrt (1 - t ^ 2)) ≤
        -ξ / Real.sqrt (1 - ξ ^ 2) := by
      have h1 : ξ / Real.sqrt (1 - ξ ^ 2) ≤
          (t + (Real.sqrt d)⁻¹) / (Real.sqrt (1 - t ^ 2) / 2) :=
        (div_le_div_of_nonneg_right (by linarith [hξ.2, hs, capStep_le_inv_sqrt hd1 ht])
          (Real.sqrt_pos.mpr hξ_sub_pos).le).trans
          (div_le_div_of_nonneg_left (by positivity)
            (div_pos (Real.sqrt_pos.mpr ht_sub_pos) two_pos) hsqrt_ge)
      linarith [show (t + (Real.sqrt d)⁻¹) / (Real.sqrt (1 - t ^ 2) / 2) =
        2 * (t + (Real.sqrt d)⁻¹) / Real.sqrt (1 - t ^ 2) by ring,
        show -ξ / Real.sqrt (1 - ξ ^ 2) = -(ξ / Real.sqrt (1 - ξ ^ 2)) by ring]
    have hdiff := (eq_div_iff (sub_pos.mpr hts_lt).ne').mp hmv
    have hid : -(2 * (t + (Real.sqrt d)⁻¹) / Real.sqrt (1 - t ^ 2)) * capStep d t =
        -(Real.sqrt (1 - t ^ 2) / (d : ℝ)) := by
      rw [capStep_eq_div_sqrt hd1]
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
      field_simp [hsd.ne', hd_pos.ne', (Real.sqrt_pos.mpr ht_sub_pos).ne',
        (by positivity : t * Real.sqrt d + 1 ≠ 0)]
      nlinarith [Real.sq_sqrt hd_pos.le, Real.sq_sqrt ht_sub_pos.le]
    have hmul := mul_le_mul_of_nonpos_left (by linarith : s - t ≤ capStep d t)
      (neg_nonpos.mpr (by positivity : 0 ≤ 2 * (t + (Real.sqrt d)⁻¹) / Real.sqrt (1 - t ^ 2)))
    have hge := mul_le_mul_of_nonneg_right hslope_ge (sub_pos.mpr hts_lt).le
    linarith [show (1 - 1 / (d : ℝ)) * Real.sqrt (1 - t ^ 2) =
      Real.sqrt (1 - t ^ 2) - Real.sqrt (1 - t ^ 2) / (d : ℝ) by ring]

private lemma capStep_mid_lower_bound {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    (1 / 8 : ℝ) * (t + (Real.sqrt d)⁻¹) ≤ t + capStep d t / 2 := by
  have hd1 : 1 ≤ d := by omega
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have ht0 : 0 ≤ t := ht.1
  have hε_pos : 0 < capStep d t := capStep_pos hd1 ht
  by_cases hcase : (3 * Real.sqrt d)⁻¹ ≤ t
  · have h1 : (Real.sqrt d)⁻¹ ≤ 3 * t := by
      have := mul_le_mul_of_nonneg_left hcase (by positivity : (0 : ℝ) ≤ 3 * Real.sqrt d)
      rw [mul_inv_cancel₀ (by positivity)] at this
      exact (inv_le_iff_one_le_mul₀ hsd).mpr (by linarith)
    linarith
  · push Not at hcase
    have htsq : t ^ 2 ≤ 1 / 16 := by
      have h4 : 4 < 3 * Real.sqrt d := by nlinarith [Real.sq_sqrt hd_pos.le]
      have hlt4 : t < 1 / 4 :=
        hcase.trans ((inv_strictAnti₀ (by norm_num) h4).trans_eq (by norm_num))
      nlinarith
    have htd : t * Real.sqrt d < 1 / 3 := by
      have := mul_lt_mul_of_pos_right hcase hsd
      linarith [show (3 * Real.sqrt d)⁻¹ * Real.sqrt d = 1 / 3 by field_simp [hsd.ne']]
    have hε_ge : (3 * Real.sqrt d)⁻¹ ≤ capStep d t := by
      rw [capStep_eq_div_sqrt hd1, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hsd]
    linarith [show (3 * Real.sqrt d)⁻¹ = (1 / 3 : ℝ) * (Real.sqrt d)⁻¹ by ring]

private lemma sqrt_one_sub_sq_upper_step {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) :
    Real.sqrt (1 - (t + capStep d t) ^ 2) ≤
      (1 - 1 / (32 * (d : ℝ))) * Real.sqrt (1 - t ^ 2) := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have ht0 : 0 ≤ t := ht.1
  have hε_pos : 0 < capStep d t := capStep_pos hd1 ht
  have ht_mid_lt : t + capStep d t < 1 := by linarith [ht.2, capStep_le_half_sub hd1 ht]
  have hab : t + capStep d t / 2 < t + capStep d t := by linarith
  obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2))
    (fun x ↦ -x / Real.sqrt (1 - x ^ 2)) hab
    (continuous_const.sub (continuous_pow 2)).sqrt.continuousOn
    (fun x hx ↦ hasDerivAt_sqrt_one_sub_sq ⟨by linarith [hx.1], lt_trans hx.2 ht_mid_lt⟩)
  have ht_sub_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hξ_sub_pos : 0 < 1 - ξ ^ 2 := by nlinarith [hξ.1, hξ.2, ht_mid_lt]
  have hslope_le : -ξ / Real.sqrt (1 - ξ ^ 2) ≤
      -(1 / 8 : ℝ) * (t + (Real.sqrt d)⁻¹) / Real.sqrt (1 - t ^ 2) := by
    have hdiv : (1 / 8 : ℝ) * (t + (Real.sqrt d)⁻¹) / Real.sqrt (1 - t ^ 2) ≤
        ξ / Real.sqrt (1 - ξ ^ 2) :=
      (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hξ_sub_pos)
        (Real.sqrt_le_sqrt (by nlinarith [hξ.1]))).trans
        (div_le_div_of_nonneg_right (le_trans (capStep_mid_lower_bound hd ht) hξ.1.le)
          (Real.sqrt_pos.mpr hξ_sub_pos).le)
    linarith [show -ξ / Real.sqrt (1 - ξ ^ 2) = -(ξ / Real.sqrt (1 - ξ ^ 2)) by ring,
      show -(1 / 8 : ℝ) * (t + (Real.sqrt d)⁻¹) / Real.sqrt (1 - t ^ 2) =
        -((1 / 8 : ℝ) * (t + (Real.sqrt d)⁻¹) / Real.sqrt (1 - t ^ 2)) by ring]
  have hdiff := (eq_div_iff (sub_pos.mpr hab).ne').mp hmv
  rw [show (t + capStep d t) - (t + capStep d t / 2) = capStep d t / 2 by ring] at hdiff
  have hga_le_gt : Real.sqrt (1 - (t + capStep d t / 2) ^ 2) ≤ Real.sqrt (1 - t ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hid : (-(1 / 8 : ℝ) * (t + (Real.sqrt d)⁻¹) / Real.sqrt (1 - t ^ 2)) * (capStep d t / 2) =
      -(Real.sqrt (1 - t ^ 2) / (32 * (d : ℝ))) := by
    rw [capStep_eq_div_sqrt hd1]
    field_simp [hsd.ne', hd_pos.ne', (Real.sqrt_pos.mpr ht_sub_pos).ne',
      (by positivity : t * Real.sqrt d + 1 ≠ 0)]
    nlinarith [Real.sq_sqrt hd_pos.le, Real.sq_sqrt ht_sub_pos.le]
  have hmul := mul_le_mul_of_nonneg_right hslope_le (by positivity : 0 ≤ capStep d t / 2)
  rw [hid] at hmul
  linarith [show (1 - 1 / (32 * (d : ℝ))) * Real.sqrt (1 - t ^ 2) =
    Real.sqrt (1 - t ^ 2) - Real.sqrt (1 - t ^ 2) / (32 * (d : ℝ)) by ring]

private lemma capIntegral_lower_bound {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    Real.exp (-1) * capStep d t * Real.sqrt (1 - t ^ 2) ^ (d - 1) ≤
      ∫ s in t..1, (1 - s ^ 2) ^ (((d : ℝ) - 1) / 2) := by
  have hd1 : 1 ≤ d := by omega
  have hε_pos : 0 < capStep d t := capStep_pos hd1 ht
  have htε_le : t + capStep d t ≤ 1 := by linarith [ht.2, capStep_le_half_sub hd1 ht]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((continuous_capIntegrand hd1).intervalIntegrable t (t + capStep d t))
    ((continuous_capIntegrand hd1).intervalIntegrable (t + capStep d t) 1)]
  have htail : 0 ≤ ∫ s in (t + capStep d t)..1, (1 - s ^ 2) ^ (((d : ℝ) - 1) / 2) :=
    intervalIntegral.integral_nonneg htε_le fun s hs ↦
      capIntegrand_nonneg ⟨by linarith [ht.1, hs.1], hs.2⟩
  have hmain : Real.exp (-1) * capStep d t * Real.sqrt (1 - t ^ 2) ^ (d - 1) ≤
      ∫ s in t..(t + capStep d t), (1 - s ^ 2) ^ (((d : ℝ) - 1) / 2) := by
    rw [show Real.exp (-1) * capStep d t * Real.sqrt (1 - t ^ 2) ^ (d - 1) =
        ∫ _ in t..(t + capStep d t), Real.exp (-1) * Real.sqrt (1 - t ^ 2) ^ (d - 1) by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      ((continuous_capIntegrand hd1).intervalIntegrable t (t + capStep d t)) fun s hs ↦ ?_
    rw [← sqrt_pow_pred_eq_rpow hd1 (by nlinarith [ht.1, hs.1, hs.2, htε_le])]
    have hbase : 0 ≤ 1 - 1 / (d : ℝ) := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    calc Real.exp (-1) * Real.sqrt (1 - t ^ 2) ^ (d - 1)
        ≤ (1 - 1 / (d : ℝ)) ^ (d - 1) * Real.sqrt (1 - t ^ 2) ^ (d - 1) :=
          mul_le_mul_of_nonneg_right (one_sub_inv_pow_pred_ge_exp_neg_one hd) (by positivity)
      _ = ((1 - 1 / (d : ℝ)) * Real.sqrt (1 - t ^ 2)) ^ (d - 1) := (mul_pow _ _ _).symm
      _ ≤ Real.sqrt (1 - s ^ 2) ^ (d - 1) :=
          pow_le_pow_left₀ (mul_nonneg hbase (Real.sqrt_nonneg _))
            (sqrt_one_sub_sq_lower_step hd ht hs.1 hs.2) (d - 1)
  linarith

private lemma sqrt_one_sub_sq_grid_upper {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) :
    ∀ k : ℕ, t + (k : ℝ) * capStep d t ≤ 1 →
      Real.sqrt (1 - (t + (k : ℝ) * capStep d t) ^ 2) ≤
        (1 - 1 / (32 * (d : ℝ))) ^ k * Real.sqrt (1 - t ^ 2) := by
  have hd1 : 1 ≤ d := by omega
  have hε_pos : 0 < capStep d t := capStep_pos hd1 ht
  intro k; induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hle
    have hsk_le : t + (k : ℝ) * capStep d t < 1 := by push_cast at hle; linarith
    have hsk_mem : t + (k : ℝ) * capStep d t ∈ Ico (0 : ℝ) 1 :=
      ⟨by nlinarith [ht.1, hε_pos], hsk_le⟩
    have hε_mono : capStep d (t + (k : ℝ) * capStep d t) ≤ capStep d t :=
      capStep_antitoneOn hd1 ⟨ht.1, ht.2.le⟩ ⟨hsk_mem.1, hsk_mem.2.le⟩ (by nlinarith [hε_pos])
    have hpt_le : t + (k : ℝ) * capStep d t + capStep d (t + (k : ℝ) * capStep d t) ≤
        t + ((k + 1 : ℕ) : ℝ) * capStep d t := by push_cast; linarith
    have hbase_nn : 0 ≤ 1 - 1 / (32 * (d : ℝ)) := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    calc Real.sqrt (1 - (t + ((k + 1 : ℕ) : ℝ) * capStep d t) ^ 2)
        ≤ Real.sqrt (1 - (t + (k : ℝ) * capStep d t +
            capStep d (t + (k : ℝ) * capStep d t)) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [hsk_mem.1, capStep_pos hd1 hsk_mem])
      _ ≤ (1 - 1 / (32 * (d : ℝ))) * Real.sqrt (1 - (t + (k : ℝ) * capStep d t) ^ 2) :=
          sqrt_one_sub_sq_upper_step hd hsk_mem
      _ ≤ (1 - 1 / (32 * (d : ℝ))) *
            ((1 - 1 / (32 * (d : ℝ))) ^ k * Real.sqrt (1 - t ^ 2)) :=
          mul_le_mul_of_nonneg_left (ih hsk_le.le) hbase_nn
      _ = (1 - 1 / (32 * (d : ℝ))) ^ (k + 1) * Real.sqrt (1 - t ^ 2) := by ring

private lemma capIntegral_upper_bound {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ∫ s in t..1, (1 - s ^ 2) ^ (((d : ℝ) - 1) / 2) ≤
      65 * capStep d t * Real.sqrt (1 - t ^ 2) ^ (d - 1) := by
  have hd1 : 1 ≤ d := by omega
  have hε_pos : 0 < capStep d t := capStep_pos hd1 ht
  let N : ℕ := Nat.floor ((1 - t) / capStep d t)
  let pts : ℕ → ℝ := fun k ↦ min (t + (k : ℝ) * capStep d t) 1
  have hpts_zero : pts 0 = t := by simp [pts, ht.2.le]
  have hpts_end : pts (N + 1) = 1 := min_eq_right <| by
    have hlt := (div_lt_iff₀ hε_pos).mp (Nat.lt_floor_add_one ((1 - t) / capStep d t))
    push_cast; linarith
  have hpts_eq : ∀ k ≤ N, pts k = t + (k : ℝ) * capStep d t := fun k hk ↦ min_eq_left <| by
    have hfloor : (N : ℝ) ≤ (1 - t) / capStep d t :=
      Nat.floor_le (div_nonneg (by linarith [ht.2]) hε_pos.le)
    have := (le_div_iff₀ hε_pos).mp (le_trans (by exact_mod_cast hk : (k : ℝ) ≤ (N : ℝ)) hfloor)
    linarith
  have hsum_eq : ∫ s in t..1, (1 - s ^ 2) ^ (((d : ℝ) - 1) / 2) =
      ∑ k ∈ Finset.range (N + 1),
        ∫ s in pts k..pts (k + 1), (1 - s ^ 2) ^ (((d : ℝ) - 1) / 2) := by
    have h := (intervalIntegral.sum_integral_adjacent_intervals (a := pts) (n := N + 1)
      (f := fun s : ℝ ↦ (1 - s ^ 2) ^ (((d : ℝ) - 1) / 2))
      (fun k _ ↦ (continuous_capIntegrand hd1).intervalIntegrable
        (μ := volume) (pts k) (pts (k + 1)))).symm
    rwa [hpts_zero, hpts_end] at h
  let r : ℝ := (1 - 1 / (32 * (d : ℝ))) ^ (d - 1)
  have hr_nn : 0 ≤ r := pow_nonneg (by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    rw [sub_nonneg, div_le_one (by linarith)]; linarith) _
  have hblock : ∀ k ∈ Finset.range (N + 1),
      ∫ s in pts k..pts (k + 1), (1 - s ^ 2) ^ (((d : ℝ) - 1) / 2) ≤
        capStep d t * Real.sqrt (1 - t ^ 2) ^ (d - 1) * (64 / 65 : ℝ) ^ k := by
    intro k hk
    have hpk := hpts_eq k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hpk_le1 : pts k ≤ 1 := by simp [pts]
    have hwidth : pts (k + 1) - pts k ≤ capStep d t := by
      have hle : pts (k + 1) ≤ t + ((k + 1 : ℕ) : ℝ) * capStep d t := min_le_left _ _
      rw [hpk]; push_cast at hle; linarith
    have hbound : ∫ s in pts k..pts (k + 1), (1 - s ^ 2) ^ (((d : ℝ) - 1) / 2) ≤
        (pts (k + 1) - pts k) * Real.sqrt (1 - (pts k) ^ 2) ^ (d - 1) := by
      rw [show (pts (k + 1) - pts k) * Real.sqrt (1 - (pts k) ^ 2) ^ (d - 1) =
          ∫ _ in pts k..pts (k + 1), Real.sqrt (1 - (pts k) ^ 2) ^ (d - 1) by
        rw [intervalIntegral.integral_const, smul_eq_mul]]
      refine intervalIntegral.integral_mono_on
        (le_min (by rw [hpk]; push_cast; linarith) hpk_le1)
        ((continuous_capIntegrand hd1).intervalIntegrable _ _) intervalIntegrable_const
        fun s hs ↦ ?_
      have hpk0 : 0 ≤ pts k := by rw [hpk]; nlinarith [ht.1, hε_pos]
      have hs1 : s ≤ 1 := le_trans hs.2 (min_le_right _ _)
      rw [← sqrt_pow_pred_eq_rpow hd1 (by nlinarith [hs.1])]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by nlinarith [hs.1])) _
    have hgrid := sqrt_one_sub_sq_grid_upper hd ht k (hpk ▸ hpk_le1)
    rw [← hpk] at hgrid
    have hpow_le : Real.sqrt (1 - (pts k) ^ 2) ^ (d - 1) ≤
        r ^ k * Real.sqrt (1 - t ^ 2) ^ (d - 1) :=
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hgrid (d - 1)).trans_eq
        (by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k (d - 1)])
    calc ∫ s in pts k..pts (k + 1), (1 - s ^ 2) ^ (((d : ℝ) - 1) / 2)
        ≤ capStep d t * Real.sqrt (1 - (pts k) ^ 2) ^ (d - 1) :=
          hbound.trans (mul_le_mul_of_nonneg_right hwidth (by positivity))
      _ ≤ capStep d t * ((64 / 65 : ℝ) ^ k * Real.sqrt (1 - t ^ 2) ^ (d - 1)) :=
          mul_le_mul_of_nonneg_left (hpow_le.trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ hr_nn (one_sub_cap_decay_le hd) k) (by positivity))) hε_pos.le
      _ = capStep d t * Real.sqrt (1 - t ^ 2) ^ (d - 1) * (64 / 65 : ℝ) ^ k := by ring
  have hgeom : ∑ k ∈ Finset.range (N + 1), (64 / 65 : ℝ) ^ k ≤ 65 := by
    rw [geom_sum_eq (by norm_num : (64 / 65 : ℝ) ≠ 1)]
    have hnn : 0 ≤ (64 / 65 : ℝ) ^ (N + 1) := by positivity
    linarith [show ((64 / 65 : ℝ) ^ (N + 1) - 1) / ((64 / 65 : ℝ) - 1) =
      65 * (1 - (64 / 65 : ℝ) ^ (N + 1)) by ring]
  calc ∫ s in t..1, (1 - s ^ 2) ^ (((d : ℝ) - 1) / 2)
      ≤ capStep d t * Real.sqrt (1 - t ^ 2) ^ (d - 1) *
          ∑ k ∈ Finset.range (N + 1), (64 / 65 : ℝ) ^ k := by
        rw [hsum_eq, Finset.mul_sum]; exact Finset.sum_le_sum hblock
    _ ≤ 65 * capStep d t * Real.sqrt (1 - t ^ 2) ^ (d - 1) := by
        linarith [mul_le_mul_of_nonneg_left hgeom (by positivity :
          0 ≤ capStep d t * Real.sqrt (1 - t ^ 2) ^ (d - 1))]

/-- Dimension-uniform two-sided asymptotics for `Metric.capVolume`:
for every `d ≥ 1` and every `t ∈ [0, 1]`,
`capVolume d t` is comparable up to explicit universal positive constants to
`(1 - t ^ 2) ^ ((d + 1) / 2) / (t * √d + 1)`. -/
theorem capVolume_asymp {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (Real.exp (-1) / (2 * Real.sqrt (2 * Real.pi))) *
        ((1 - t ^ 2) ^ (((d : ℝ) + 1) / 2) / (t * Real.sqrt d + 1)) ≤ capVolume d t ∧
      capVolume d t ≤
        (65 / (2 * Real.sqrt Real.pi)) *
          ((1 - t ^ 2) ^ (((d : ℝ) + 1) / 2) / (t * Real.sqrt d + 1)) := by
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · simp [Real.zero_rpow (by positivity : (((d : ℝ) + 1) / 2) ≠ 0)]
  have ht0 : 0 ≤ t := ht.1
  have ht_ico : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, ht_lt⟩
  have hsub_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht_lt]
  by_cases hd1 : d = 1
  · subst hd1
    have htarget1 : (1 - t ^ 2) ^ ((((1 : ℕ) : ℝ) + 1) / 2) / (t * Real.sqrt (1 : ℕ) + 1) =
        1 - t := by
      rw [show ((((1 : ℕ) : ℝ) + 1) / 2) = 1 by norm_num, Real.rpow_one, Nat.cast_one,
        Real.sqrt_one, mul_one]; field_simp [(by linarith : t + 1 ≠ 0)]; ring
    rw [capVolume_one_dim, htarget1]
    have hc1 : Real.exp (-1) / (2 * Real.sqrt (2 * Real.pi)) ≤ 1 / 2 := by
      have hexp : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      have hsq : 1 ≤ Real.sqrt (2 * Real.pi) :=
        Real.sqrt_one ▸ Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
      rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith
    have hc2 : (1 / 2 : ℝ) ≤ 65 / (2 * Real.sqrt Real.pi) := by
      have hsq : Real.sqrt Real.pi ≤ 2 := by
        rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq two_pos.le]]
        exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])
      rw [div_le_div_iff₀ two_pos (by positivity)]; nlinarith
    exact ⟨by nlinarith [ht_lt], by nlinarith [ht_lt]⟩
  · have hd2 : 2 ≤ d := by omega
    have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
    have hrat := unitBallVolume_ratio_bounds hd
    have hprod_id : Real.sqrt d * (capStep d t * Real.sqrt (1 - t ^ 2) ^ (d - 1)) =
        (1 / 2 : ℝ) * ((1 - t ^ 2) ^ (((d : ℝ) + 1) / 2) / (t * Real.sqrt d + 1)) := by
      rw [capStep_eq_div_sqrt hd, sqrt_pow_pred_eq_rpow hd hsub_pos.le]
      have hpow_add : (1 - t ^ 2) * (1 - t ^ 2) ^ (((d : ℝ) - 1) / 2) =
          (1 - t ^ 2) ^ (((d : ℝ) + 1) / 2) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (1 - t ^ 2)]
        rw [← Real.rpow_add hsub_pos]; congr 1; ring
      rw [← hpow_add]; field_simp [hsd.ne', (by positivity : t * Real.sqrt d + 1 ≠ 0)]
    have hε_nn : 0 ≤ capStep d t := (capStep_pos hd ht_ico).le
    rw [capVolume_def]
    constructor
    · calc (Real.exp (-1) / (2 * Real.sqrt (2 * Real.pi))) *
              ((1 - t ^ 2) ^ (((d : ℝ) + 1) / 2) / (t * Real.sqrt d + 1))
          = ((1 / Real.sqrt (2 * Real.pi)) * Real.sqrt d) *
              (Real.exp (-1) * capStep d t * Real.sqrt (1 - t ^ 2) ^ (d - 1)) := by
            rw [show (Real.exp (-1) / (2 * Real.sqrt (2 * Real.pi))) *
                ((1 - t ^ 2) ^ (((d : ℝ) + 1) / 2) / (t * Real.sqrt d + 1)) =
              (Real.exp (-1) / Real.sqrt (2 * Real.pi)) *
                ((1 / 2 : ℝ) * ((1 - t ^ 2) ^ (((d : ℝ) + 1) / 2) / (t * Real.sqrt d + 1)))
              by ring, ← hprod_id]; ring
        _ ≤ (unitBallVolume (d - 1) / unitBallVolume d) *
              ∫ s in t..1, (1 - s ^ 2) ^ (((d : ℝ) - 1) / 2) :=
            mul_le_mul hrat.1 (capIntegral_lower_bound hd2 ht_ico) (by positivity)
              (div_pos (unitBallVolume_pos _) (unitBallVolume_pos _)).le
    · calc (unitBallVolume (d - 1) / unitBallVolume d) *
              ∫ s in t..1, (1 - s ^ 2) ^ (((d : ℝ) - 1) / 2)
          ≤ ((1 / Real.sqrt Real.pi) * Real.sqrt d) *
              (65 * capStep d t * Real.sqrt (1 - t ^ 2) ^ (d - 1)) :=
            mul_le_mul hrat.2 (capIntegral_upper_bound hd2 ht_ico)
              (intervalIntegral.integral_nonneg ht.2 fun s hs ↦
                capIntegrand_nonneg ⟨by linarith [ht.1, hs.1], hs.2⟩) (by positivity)
        _ = (65 / (2 * Real.sqrt Real.pi)) *
              ((1 - t ^ 2) ^ (((d : ℝ) + 1) / 2) / (t * Real.sqrt d + 1)) := by
            rw [show ((1 / Real.sqrt Real.pi) * Real.sqrt d) *
                (65 * capStep d t * Real.sqrt (1 - t ^ 2) ^ (d - 1)) =
              (65 / Real.sqrt Real.pi) *
                (Real.sqrt d * (capStep d t * Real.sqrt (1 - t ^ 2) ^ (d - 1))) by ring,
              hprod_id]; ring

private lemma capStep_adaptive_seq_spec {d : ℕ} (hd : 2 ≤ d) {t s : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) (hts : t < s) (hs : s < 1) :
    ∃ (seq : ℕ → ℝ) (k : ℕ), seq 0 = t ∧ (∀ j, seq (j + 1) = seq j + capStep d (seq j)) ∧
      (∀ j, seq j ∈ Ico (0 : ℝ) 1) ∧ Monotone seq ∧ seq k ≤ s ∧ s < seq (k + 1) ∧
      (1 - 1 / (d : ℝ)) ^ (k + 1) * Real.sqrt (1 - t ^ 2) ≤ Real.sqrt (1 - (seq (k + 1)) ^ 2) := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let seq : ℕ → ℝ := Nat.rec t (fun _ prev ↦ prev + capStep d prev)
  have hmem : ∀ j, seq j ∈ Ico (0 : ℝ) 1 := fun j ↦ by
    induction j with
    | zero => exact ht
    | succ j ih =>
      exact ⟨by linarith [ih.1, capStep_pos hd1 ih], by linarith [ih.2, capStep_le_half_sub hd1 ih]⟩
  have hmono : Monotone seq :=
    monotone_nat_of_le_succ fun j ↦ by linarith [capStep_pos hd1 (hmem j)]
  have hbase1 : 0 ≤ 1 - 1 / (d : ℝ) := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hbase2 : 0 ≤ 1 - 1 / (32 * (d : ℝ)) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hbounds : ∀ j,
      (1 - 1 / (d : ℝ)) ^ j * Real.sqrt (1 - t ^ 2) ≤ Real.sqrt (1 - (seq j) ^ 2) ∧
        Real.sqrt (1 - (seq j) ^ 2) ≤ (1 - 1 / (32 * (d : ℝ))) ^ j * Real.sqrt (1 - t ^ 2) := by
    intro j; induction j with
    | zero => simp [seq]
    | succ j ih =>
      exact ⟨(show (1 - 1 / (d : ℝ)) ^ (j + 1) * Real.sqrt (1 - t ^ 2) =
          (1 - 1 / (d : ℝ)) * ((1 - 1 / (d : ℝ)) ^ j * Real.sqrt (1 - t ^ 2)) by ring).trans_le
          ((mul_le_mul_of_nonneg_left ih.1 hbase1).trans
            (sqrt_one_sub_sq_lower_step hd (hmem j)
              (by linarith [capStep_pos hd1 (hmem j)]) le_rfl)),
        (sqrt_one_sub_sq_upper_step hd (hmem j)).trans
          ((mul_le_mul_of_nonneg_left ih.2 hbase2).trans_eq (by ring))⟩
  have hex_gt : ∃ m : ℕ, s < seq m := by
    have hq_lt : 1 - 1 / (32 * (d : ℝ)) < 1 :=
      sub_lt_self 1 (by positivity : (0 : ℝ) < 1 / (32 * (d : ℝ)))
    have htend : Filter.Tendsto
        (fun m : ℕ ↦ (1 - 1 / (32 * (d : ℝ))) ^ m * Real.sqrt (1 - t ^ 2))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hbase2 hq_lt).mul_const
        (Real.sqrt (1 - t ^ 2))
    have hgs_pos : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr (by nlinarith [ht.1, hts, hs])
    obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds hgs_pos)).exists
    refine ⟨m, ?_⟩; by_contra hle; push Not at hle
    have hanti := Real.sqrt_le_sqrt (by nlinarith [(hmem m).1] : 1 - s ^ 2 ≤ 1 - (seq m) ^ 2)
    linarith [(hbounds m).2]
  let m := @Nat.find (fun n ↦ s < seq n) (Classical.decPred _) hex_gt
  have hm_gt : s < seq m := @Nat.find_spec (fun n ↦ s < seq n) (Classical.decPred _) hex_gt
  have hm_ne : m ≠ 0 := fun h0 ↦ by rw [h0] at hm_gt; exact not_lt_of_ge hts.le hm_gt
  obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  rw [Nat.succ_eq_add_one] at hk_eq
  exact ⟨seq, k, rfl, fun _ ↦ rfl, hmem, hmono,
    not_lt.mp (@Nat.find_min (fun n ↦ s < seq n) (Classical.decPred _) hex_gt _ (by omega)),
    by rwa [← hk_eq], (hbounds (k + 1)).1⟩

/-- Local disturbance lower bound for `Metric.capVolume`:
for every `d ≥ 1` and `0 ≤ t ≤ s < 1` satisfying `s ≤ 2 * t` and `1 - s ^ 2 ≥ (1 - t ^ 2) / 2`,
`(exp (-2) / 260) * exp (-(8 * (s - t) / capStep d t)) * capVolume d t ≤ capVolume d s`. -/
theorem capVolume_disturbance {d : ℕ} (hd : 1 ≤ d) {t s : ℝ}
    (ht : 0 ≤ t) (hts : t ≤ s) (hs : s < 1) (hs2t : s ≤ 2 * t)
    (hsq : (1 - t ^ 2) / 2 ≤ 1 - s ^ 2) :
    (Real.exp (-2) / 260) * Real.exp (-(8 * (s - t) / capStep d t)) * capVolume d t ≤
      capVolume d s := by
  have ht_ico : t ∈ Ico (0 : ℝ) 1 := ⟨ht, lt_of_le_of_lt hts hs⟩
  have hs0 : 0 ≤ s := le_trans ht hts
  have hs_ico : s ∈ Ico (0 : ℝ) 1 := ⟨hs0, hs⟩
  have hεt_pos : 0 < capStep d t := capStep_pos hd ht_ico
  rcases eq_or_lt_of_le hts with rfl | hts_lt
  · simp only [sub_self, mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
    have : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    nlinarith [capVolume_nonneg d ⟨by linarith, ht_ico.2.le⟩]
  by_cases hd1 : d = 1
  · subst hd1; rw [capVolume_one_dim, capVolume_one_dim]
    have h1s : (1 - t) / 4 ≤ 1 - s := by nlinarith [ht, hs]
    have hexp_le : Real.exp (-(8 * (s - t) / capStep 1 t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hexp2 : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hprod_le : (Real.exp (-2) / 260) * Real.exp (-(8 * (s - t) / capStep 1 t)) ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans (by linarith)
    nlinarith [ht_ico.2]
  have hd2 : 2 ≤ d := by omega
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hεs_ge : capStep d t / 4 ≤ capStep d s := by
    rw [capStep_eq_div_sqrt hd, capStep_eq_div_sqrt hd]
    have hden_s : 0 < 2 * Real.sqrt d * (s * Real.sqrt d + 1) := by positivity
    have hden_le : s * Real.sqrt d + 1 ≤ 2 * (t * Real.sqrt d + 1) := by nlinarith [hs2t, hsd]
    have h1 : (1 - t ^ 2) / 2 / (2 * Real.sqrt d * (2 * (t * Real.sqrt d + 1))) ≤
        (1 - s ^ 2) / (2 * Real.sqrt d * (s * Real.sqrt d + 1)) :=
      (div_le_div_of_nonneg_left (by nlinarith [ht, ht_ico.2]) hden_s
        (by nlinarith [hsd, hden_le])).trans (div_le_div_of_nonneg_right hsq hden_s.le)
    have heq : (1 - t ^ 2) / 2 / (2 * Real.sqrt d * (2 * (t * Real.sqrt d + 1))) =
        (1 - t ^ 2) / (2 * Real.sqrt d * (t * Real.sqrt d + 1)) / 4 := by
      field_simp [hsd.ne', (by positivity : t * Real.sqrt d + 1 ≠ 0)]; ring
    linarith
  obtain ⟨seq, k, hseq_zero, hseq_succ, hseq_mem, hseq_mono, hsk_le, hsk1_gt, hlb⟩ :=
    capStep_adaptive_seq_spec hd2 ht_ico hts_lt hs
  have hgs_pow : Real.exp (-1) * Real.exp (-(8 * (s - t) / capStep d t)) *
      Real.sqrt (1 - t ^ 2) ^ (d - 1) ≤ Real.sqrt (1 - s ^ 2) ^ (d - 1) := by
    have hpow_ge : Real.exp (-((k + 1 : ℕ) : ℝ)) * Real.sqrt (1 - t ^ 2) ^ (d - 1) ≤
        Real.sqrt (1 - s ^ 2) ^ (d - 1) := by
      have h1 : (1 - 1 / (d : ℝ)) ^ (k + 1) * Real.sqrt (1 - t ^ 2) ≤ Real.sqrt (1 - s ^ 2) :=
        hlb.trans (Real.sqrt_le_sqrt (by nlinarith [hs0, hsk1_gt]))
      have hbase_nn : 0 ≤ 1 - 1 / (d : ℝ) := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
        rw [sub_nonneg, div_le_one (by linarith)]; linarith
      calc Real.exp (-((k + 1 : ℕ) : ℝ)) * Real.sqrt (1 - t ^ 2) ^ (d - 1)
          = (Real.exp (-1)) ^ (k + 1) * Real.sqrt (1 - t ^ 2) ^ (d - 1) := by
            rw [← exp_natCast_mul]; ring_nf
        _ ≤ ((1 - 1 / (d : ℝ)) ^ (d - 1)) ^ (k + 1) * Real.sqrt (1 - t ^ 2) ^ (d - 1) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (Real.exp_pos _).le (one_sub_inv_pow_pred_ge_exp_neg_one hd2) _)
              (by positivity)
        _ = ((1 - 1 / (d : ℝ)) ^ (k + 1) * Real.sqrt (1 - t ^ 2)) ^ (d - 1) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (d - 1) (k + 1)]
        _ ≤ Real.sqrt (1 - s ^ 2) ^ (d - 1) := pow_le_pow_left₀ (by positivity) h1 (d - 1)
    have hexp_cmp : Real.exp (-1) * Real.exp (-(8 * (s - t) / capStep d t)) ≤
        Real.exp (-((k + 1 : ℕ) : ℝ)) := by
      by_cases hk0 : k = 0
      · subst hk0
        have hexp_le : Real.exp (-(8 * (s - t) / capStep d t)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        rw [show (-((0 + 1 : ℕ) : ℝ)) = -1 by norm_num]
        simpa using mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos (-1)).le
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        have htele : seq k - t = ∑ j ∈ Finset.range k, capStep d (seq j) := by
          rw [← hseq_zero]; simpa [hseq_succ] using (Finset.sum_range_sub seq k).symm
        have hsum_ge : (k : ℝ) * (capStep d t / 4) ≤ seq k - t := by
          rw [htele, show (k : ℝ) * (capStep d t / 4) = ∑ _ ∈ Finset.range k, (capStep d t / 4) by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]]
          exact Finset.sum_le_sum fun j hj ↦ hεs_ge.trans (capStep_antitoneOn hd
            ⟨(hseq_mem j).1, (hseq_mem j).2.le⟩ ⟨hs0, hs.le⟩
            ((hseq_mono (Nat.le_of_lt (Finset.mem_range.mp hj))).trans hsk_le))
        have hk_bound : ((k + 1 : ℕ) : ℝ) ≤ 8 * (s - t) / capStep d t := by
          rw [le_div_iff₀ hεt_pos]
          have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          push_cast; nlinarith [hsum_ge, hsk_le]
        have hle1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        exact (mul_le_mul_of_nonneg_right hle1 (Real.exp_pos _).le).trans
          ((one_mul _).trans_le (Real.exp_le_exp.mpr (by linarith)))
    exact (mul_le_mul_of_nonneg_right hexp_cmp (by positivity)).trans hpow_ge
  have hεs_pos : 0 < capStep d s := capStep_pos hd hs_ico
  have hint_ineq : (Real.exp (-2) / 260) * Real.exp (-(8 * (s - t) / capStep d t)) *
      ∫ u in t..1, (1 - u ^ 2) ^ (((d : ℝ) - 1) / 2) ≤
      ∫ u in s..1, (1 - u ^ 2) ^ (((d : ℝ) - 1) / 2) := by
    have hexp2 : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
    calc (Real.exp (-2) / 260) * Real.exp (-(8 * (s - t) / capStep d t)) *
            ∫ u in t..1, (1 - u ^ 2) ^ (((d : ℝ) - 1) / 2)
        ≤ (Real.exp (-2) / 260) * Real.exp (-(8 * (s - t) / capStep d t)) *
            (65 * capStep d t * Real.sqrt (1 - t ^ 2) ^ (d - 1)) :=
          mul_le_mul_of_nonneg_left (capIntegral_upper_bound hd2 ht_ico) (by positivity)
      _ = Real.exp (-1) * (capStep d t / 4) *
            (Real.exp (-1) * Real.exp (-(8 * (s - t) / capStep d t)) *
              Real.sqrt (1 - t ^ 2) ^ (d - 1)) := by rw [hexp2]; ring
      _ ≤ Real.exp (-1) * capStep d s * Real.sqrt (1 - s ^ 2) ^ (d - 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hεs_ge (Real.exp_pos _).le) hgs_pow
            (by positivity) (by positivity)
      _ ≤ ∫ u in s..1, (1 - u ^ 2) ^ (((d : ℝ) - 1) / 2) := capIntegral_lower_bound hd2 hs_ico
  rw [capVolume_def, capVolume_def, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hint_ineq
    (div_pos (unitBallVolume_pos (d - 1)) (unitBallVolume_pos d)).le

end Metric

end
