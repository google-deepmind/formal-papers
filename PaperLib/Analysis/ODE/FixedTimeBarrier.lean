module

public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Fixed-Time Control Barrier Functions, Sublevel Invariance, and Domain of Attraction Bounds

Reusable fixed-time control barrier function (FxT CBF) comparison theory, settling-time formulas,
and domain-of-attraction (DoA) invariance and reachability results in `ODE`:

1. **Settling-time and DoA bounds (`ODE.fxtSettlingSubcritical`, `ODE.fxtSettlingZeroDrift`,
   `ODE.fxtSettlingSublevel`, `ODE.fxtDoaRadius`, `ODE.fxtDoaBound`, `ODE.fxtBarR`)**:
   positivity, monotonicity, exact zero-drift specialization, the sharp algebraic equivalence
   `ODE.le_fxtBarR_iff_le_fxtDoaRadius`, and the sharpness failure witness
   `ODE.lt_fxtBarR_and_fxtDoaRadius_lt_of_gt`.
2. **Fixed-time barrier right-hand side (`ODE.fxtBarrierRHS`)**:
   the piecewise bi-power and linear-drift barrier threshold
   $-\delta |h| + \alpha \max(0, -h)^{1+1/\mu} + \alpha \max(0, -h)^{1-1/\mu}$, sign
   simplifications, antitonicity in `δ`, and conversion to `-h'`.
3. **Scalar right-derivative comparison on `[a, b]` without global nonnegativity**:
   forward invariance of `{V ≤ 0}` (`ODE.le_zero_of_hasDerivWithinAt_le_mul_on_pos`), sublevel DoA
   invariance in both subcritical (`r_M < 1`) and supercritical (`1 ≤ r_M`) regimes, unified
   sublevel invariance (`ODE.le_fxtDoaBound_of_hasDerivWithinAt_fxt`), finite-time reaching of
   `{V ≤ 0}` with permanent trapping in zero-drift, subcritical, and sublevel regimes, and direct
   scalar barrier-function `h` forms.
4. **Autonomous ODE lift and `EuclideanSpace ℝ (Fin 2)` witnesses**:
   forward invariance and fixed-time set reaching for `ODE.IsLocalForwardODESol` and
   `ODE.IsGlobalForwardODESol`, an active planar witness entering `{h ≥ 0}` from outside, and a
   planar norm-divergent sharpness witness when `v₀ > fxtDoaRadius r_M k μ` (`1 < r_M`).

## Main declarations

* `ODE.fxtSettlingSubcritical`, `ODE.fxtSettlingZeroDrift`, `ODE.fxtSettlingSublevel`,
  `ODE.fxtDoaRadius`, `ODE.fxtDoaBound`, `ODE.fxtBarR`,
  `ODE.le_fxtBarR_iff_le_fxtDoaRadius`, `ODE.lt_fxtBarR_and_fxtDoaRadius_lt_of_gt`
* `ODE.fxtBarrierRHS`, `ODE.fxtBarrierRHS_antitone_delta`, `ODE.neg_deriv_le_of_fxtBarrierRHS_le`
* `ODE.le_zero_of_hasDerivWithinAt_le_mul_on_pos`,
  `ODE.le_bound_of_hasDerivWithinAt_fxt_subcritical`,
  `ODE.le_bound_of_hasDerivWithinAt_fxt_supercritical`, `ODE.le_fxtDoaBound_of_hasDerivWithinAt_fxt`
* `ODE.le_zero_of_hasDerivWithinAt_fxt_zeroDrift`,
  `ODE.le_zero_of_hasDerivWithinAt_fxt_subcritical`,
  `ODE.le_zero_of_hasDerivWithinAt_fxt_sublevel`
* `ODE.nonneg_of_hasDerivWithinAt_fxtBarrierRHS_zero`,
  `ODE.neg_fxtDoaBound_le_of_hasDerivWithinAt_fxtBarrierRHS`,
  `ODE.nonneg_of_hasDerivWithinAt_fxtBarrierRHS_zeroDrift`,
  `ODE.nonneg_of_hasDerivWithinAt_fxtBarrierRHS_subcritical`,
  `ODE.nonneg_of_hasDerivWithinAt_fxtBarrierRHS_sublevel`
* `ODE.nonneg_of_isLocalForwardODESol_fxtBarrier`,
  `ODE.neg_fxtDoaBound_le_of_isLocalForwardODESol_fxtBarrier`,
  `ODE.nonneg_of_isLocalForwardODESol_fxtBarrier_sublevel`,
  `ODE.isForwardInvariantOn_nonneg_of_fxtBarrier`,
  `ODE.isForwardInvariantOn_fxtDoaBound_of_fxtBarrier`,
  `ODE.nonneg_of_isGlobalForwardODESol_fxtBarrier_sublevel`,
  `ODE.exists_fxtBarrier_reach_witness_fin_two`,
  `ODE.exists_fxtBarrier_supercritical_divergence_fin_two`

## References

* Kunal Garg, Ryan K. Cosner, Ugo Rosolia, Aaron D. Ames, Dimitra Panagou, *Multi-rate Control
  Design under Input Constraints via Fixed-Time Barrier Functions*, arXiv:2103.03695 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology

namespace ODE

/-! ## 1. Settling-Time Formulas, DoA Bounds, and Algebraic Equivalence -/

section AlgebraicBounds

/-- Subcritical fixed-time settling bound (`|r| < 1`) for the perturbed bi-power inequality
`V' ≤ -α V^(1 + 1/μ) - α V^(1 - 1/μ) + 2 α r V`. -/
noncomputable def fxtSettlingSubcritical (α r μ : ℝ) : ℝ :=
  (μ / (α * Real.sqrt (1 - r ^ 2))) *
    (Real.pi / 2 - Real.arctan (-r / Real.sqrt (1 - r ^ 2)))

/-- Zero-drift fixed-time settling bound `π μ / (2 α)`. -/
noncomputable def fxtSettlingZeroDrift (α μ : ℝ) : ℝ := Real.pi * μ / (2 * α)

/-- Sublevel fixed-time settling bound `μ k / (α (1 - k))` inside the DoA (`0 < k < 1`). -/
noncomputable def fxtSettlingSublevel (α μ k : ℝ) : ℝ := μ * k / (α * (1 - k))

/-- Supercritical DoA radius `k^μ (r - √(r^2 - 1))^μ`. -/
noncomputable def fxtDoaRadius (r k μ : ℝ) : ℝ := k ^ μ * (r - Real.sqrt (r ^ 2 - 1)) ^ μ

/-- Unified DoA sublevel bound: `k^μ` for `r < 1` and `ODE.fxtDoaRadius r k μ` for `1 ≤ r`. -/
noncomputable def fxtDoaBound (r k μ : ℝ) : ℝ :=
  if r < 1 then k ^ μ else fxtDoaRadius r k μ

/-- Maximum tolerable drift ratio `v^(1/μ) / (2 k) + k / (2 v^(1/μ))` at level `v`. -/
noncomputable def fxtBarR (v k μ : ℝ) : ℝ := v ^ (1 / μ) / (2 * k) + k / (2 * v ^ (1 / μ))

/-- Definitional equality for `ODE.fxtSettlingSubcritical`. -/
theorem fxtSettlingSubcritical_def (α r μ : ℝ) :
    fxtSettlingSubcritical α r μ =
      (μ / (α * Real.sqrt (1 - r ^ 2))) *
        (Real.pi / 2 - Real.arctan (-r / Real.sqrt (1 - r ^ 2))) := rfl

/-- Definitional equality for `ODE.fxtSettlingZeroDrift`. -/
theorem fxtSettlingZeroDrift_def (α μ : ℝ) :
    fxtSettlingZeroDrift α μ = Real.pi * μ / (2 * α) := rfl

/-- Definitional equality for `ODE.fxtSettlingSublevel`. -/
theorem fxtSettlingSublevel_def (α μ k : ℝ) :
    fxtSettlingSublevel α μ k = μ * k / (α * (1 - k)) := rfl

/-- Definitional equality for `ODE.fxtDoaRadius`. -/
theorem fxtDoaRadius_def (r k μ : ℝ) :
    fxtDoaRadius r k μ = k ^ μ * (r - Real.sqrt (r ^ 2 - 1)) ^ μ := rfl

/-- Definitional equality for `ODE.fxtDoaBound`. -/
theorem fxtDoaBound_def (r k μ : ℝ) :
    fxtDoaBound r k μ = if r < 1 then k ^ μ else fxtDoaRadius r k μ := rfl

/-- Definitional equality for `ODE.fxtBarR`. -/
theorem fxtBarR_def (v k μ : ℝ) :
    fxtBarR v k μ = v ^ (1 / μ) / (2 * k) + k / (2 * v ^ (1 / μ)) := rfl

/-- At `r = 0`, `ODE.fxtSettlingSubcritical` reduces to `ODE.fxtSettlingZeroDrift`. -/
@[simp, grind =]
theorem fxtSettlingSubcritical_zero (α μ : ℝ) :
    fxtSettlingSubcritical α 0 μ = fxtSettlingZeroDrift α μ := by
  simp only [fxtSettlingSubcritical_def, fxtSettlingZeroDrift_def, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero, Real.sqrt_one, mul_one, neg_zero, zero_div,
    Real.arctan_zero]
  ring

/-- At `k = 0`, `ODE.fxtSettlingSublevel` vanishes. -/
@[simp, grind =]
theorem fxtSettlingSublevel_zero (α μ : ℝ) : fxtSettlingSublevel α μ 0 = 0 := by
  simp [fxtSettlingSublevel_def]

/-- At `r = 1`, `ODE.fxtDoaRadius 1 k μ` equals `k ^ μ`. -/
@[simp, grind =]
theorem fxtDoaRadius_one (k μ : ℝ) : fxtDoaRadius 1 k μ = k ^ μ := by
  simp [fxtDoaRadius_def]

/-- For `r < 1`, `ODE.fxtDoaBound r k μ = k ^ μ`. -/
theorem fxtDoaBound_of_lt_one {r : ℝ} (hr : r < 1) (k μ : ℝ) :
    fxtDoaBound r k μ = k ^ μ := ite_eq_left hr

/-- For `1 ≤ r`, `ODE.fxtDoaBound r k μ = ODE.fxtDoaRadius r k μ`. -/
theorem fxtDoaBound_of_one_le {r : ℝ} (hr : 1 ≤ r) (k μ : ℝ) :
    fxtDoaBound r k μ = fxtDoaRadius r k μ := ite_eq_right (not_lt.mpr hr)

/-- Positivity of `ODE.fxtSettlingSubcritical α r μ` for `0 < α`, `0 < μ`, and `-1 < r < 1`. -/
theorem fxtSettlingSubcritical_pos {α r μ : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    (hr_lb : -1 < r) (hr_ub : r < 1) : 0 < fxtSettlingSubcritical α r μ := by
  rw [fxtSettlingSubcritical_def]
  have h1r : 0 < 1 - r ^ 2 := by nlinarith
  have hsq : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr h1r
  have harc : 0 < Real.pi / 2 - Real.arctan (-r / Real.sqrt (1 - r ^ 2)) :=
    sub_pos.mpr (Real.arctan_lt_pi_div_two _)
  positivity

/-- Positivity of `ODE.fxtSettlingZeroDrift α μ` for `0 < α` and `0 < μ`. -/
theorem fxtSettlingZeroDrift_pos {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) :
    0 < fxtSettlingZeroDrift α μ := by
  rw [fxtSettlingZeroDrift_def]
  positivity

/-- Positivity of `ODE.fxtSettlingSublevel α μ k` for `0 < α`, `0 < μ`, and `0 < k < 1`. -/
theorem fxtSettlingSublevel_pos {α μ k : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    (hk₀ : 0 < k) (hk₁ : k < 1) : 0 < fxtSettlingSublevel α μ k := by
  rw [fxtSettlingSublevel_def]
  have h1k : 0 < 1 - k := sub_pos.mpr hk₁
  positivity

private lemma sub_sqrt_sq_sub_one_pos {r : ℝ} (hr : 1 ≤ r) :
    0 < r - Real.sqrt (r ^ 2 - 1) := by
  have hr2 : Real.sqrt (r ^ 2 - 1) < r := by
    rw [Real.sqrt_lt' (by linarith)]
    linarith
  linarith

private lemma sub_sqrt_sq_sub_one_mul_add {r : ℝ} (hr : 1 ≤ r) :
    (r - Real.sqrt (r ^ 2 - 1)) * (r + Real.sqrt (r ^ 2 - 1)) = 1 := by
  have hr1 : 0 ≤ r ^ 2 - 1 := by nlinarith
  calc (r - Real.sqrt (r ^ 2 - 1)) * (r + Real.sqrt (r ^ 2 - 1))
      = r ^ 2 - (Real.sqrt (r ^ 2 - 1)) ^ 2 := by ring
    _ = r ^ 2 - (r ^ 2 - 1) := by rw [Real.sq_sqrt hr1]
    _ = 1 := by ring

private lemma sub_sqrt_sq_sub_one_le_one {r : ℝ} (hr : 1 ≤ r) :
    r - Real.sqrt (r ^ 2 - 1) ≤ 1 := by
  have hprod := sub_sqrt_sq_sub_one_mul_add hr
  have hadd : 1 ≤ r + Real.sqrt (r ^ 2 - 1) := by linarith [Real.sqrt_nonneg (r ^ 2 - 1)]
  nlinarith [sub_sqrt_sq_sub_one_pos hr]

private lemma sub_sqrt_sq_sub_one_anti {r₁ r₂ : ℝ} (hr₁ : 1 ≤ r₁) (hle : r₁ ≤ r₂) :
    r₂ - Real.sqrt (r₂ ^ 2 - 1) ≤ r₁ - Real.sqrt (r₁ ^ 2 - 1) := by
  have hr₂ : 1 ≤ r₂ := hr₁.trans hle
  have hadd_pos₁ : 0 < r₁ + Real.sqrt (r₁ ^ 2 - 1) := by
    linarith [Real.sqrt_nonneg (r₁ ^ 2 - 1)]
  have hadd_pos₂ : 0 < r₂ + Real.sqrt (r₂ ^ 2 - 1) := by
    linarith [Real.sqrt_nonneg (r₂ ^ 2 - 1)]
  have hadd_le : r₁ + Real.sqrt (r₁ ^ 2 - 1) ≤ r₂ + Real.sqrt (r₂ ^ 2 - 1) := by
    gcongr
  have heq₁ : r₁ - Real.sqrt (r₁ ^ 2 - 1) = (r₁ + Real.sqrt (r₁ ^ 2 - 1))⁻¹ :=
    eq_inv_of_mul_eq_one_left (sub_sqrt_sq_sub_one_mul_add hr₁)
  have heq₂ : r₂ - Real.sqrt (r₂ ^ 2 - 1) = (r₂ + Real.sqrt (r₂ ^ 2 - 1))⁻¹ :=
    eq_inv_of_mul_eq_one_left (sub_sqrt_sq_sub_one_mul_add hr₂)
  rw [heq₁, heq₂]
  exact inv_anti₀ hadd_pos₁ hadd_le

/-- Positivity of `ODE.fxtDoaRadius r k μ` for `0 < k` and `1 ≤ r`. -/
theorem fxtDoaRadius_pos {r k μ : ℝ} (hk : 0 < k) (hr : 1 ≤ r) :
    0 < fxtDoaRadius r k μ :=
  mul_pos (Real.rpow_pos_of_pos hk μ) (Real.rpow_pos_of_pos (sub_sqrt_sq_sub_one_pos hr) μ)

/-- Positivity of `ODE.fxtDoaBound r k μ` for `0 < k`. -/
theorem fxtDoaBound_pos {r k μ : ℝ} (hk : 0 < k) : 0 < fxtDoaBound r k μ := by
  by_cases hr : r < 1
  · rw [fxtDoaBound_of_lt_one hr]; exact Real.rpow_pos_of_pos hk μ
  · rw [fxtDoaBound_of_one_le (not_lt.mp hr)]; exact fxtDoaRadius_pos hk (not_lt.mp hr)

/-- `r ↦ ODE.fxtDoaRadius r k μ` is antitone on `[1, ∞)` for `0 ≤ k` and `0 ≤ μ`. -/
theorem fxtDoaRadius_antitoneOn {k μ : ℝ} (hk : 0 ≤ k) (hμ : 0 ≤ μ) :
    AntitoneOn (fun r ↦ fxtDoaRadius r k μ) (Ici 1) := fun r₁ hr₁ r₂ _ hle ↦ by
  dsimp only
  rw [fxtDoaRadius_def, fxtDoaRadius_def]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (sub_sqrt_sq_sub_one_pos (hr₁.trans hle)).le
      (sub_sqrt_sq_sub_one_anti hr₁ hle) hμ)
    (Real.rpow_nonneg hk μ)

/-- `r ↦ ODE.fxtDoaBound r k μ` is antitone on `ℝ` for `0 ≤ k` and `0 ≤ μ`. -/
theorem fxtDoaBound_antitone {k μ : ℝ} (hk : 0 ≤ k) (hμ : 0 ≤ μ) :
    Antitone (fun r ↦ fxtDoaBound r k μ) := fun r₁ r₂ hle ↦ by
  dsimp only
  by_cases h1 : r₁ < 1
  · rw [fxtDoaBound_of_lt_one h1]
    by_cases h2 : r₂ < 1
    · rw [fxtDoaBound_of_lt_one h2]
    · rw [fxtDoaBound_of_one_le (not_lt.mp h2), fxtDoaRadius_def]
      calc k ^ μ = k ^ μ * (1 : ℝ) ^ μ := by rw [Real.one_rpow, mul_one]
        _ ≥ k ^ μ * (r₂ - Real.sqrt (r₂ ^ 2 - 1)) ^ μ :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (sub_sqrt_sq_sub_one_pos (not_lt.mp h2)).le
                (sub_sqrt_sq_sub_one_le_one (not_lt.mp h2)) hμ)
              (Real.rpow_nonneg hk μ)
  · have hr₁ : 1 ≤ r₁ := not_lt.mp h1
    have hr₂ : 1 ≤ r₂ := hr₁.trans hle
    rw [fxtDoaBound_of_one_le hr₁, fxtDoaBound_of_one_le hr₂]
    exact fxtDoaRadius_antitoneOn hk hμ hr₁ hr₂ hle

/-- `1 ≤ ODE.fxtBarR v k μ` whenever `0 < v`, `0 < k`, and `1 < μ`. -/
theorem fxtBarR_ge_one {v k μ : ℝ} (hv : 0 < v) (hk : 0 < k) (_ : 1 < μ) :
    1 ≤ fxtBarR v k μ := by
  rw [fxtBarR_def]
  set y : ℝ := v ^ (1 / μ)
  have hy : 0 < y := Real.rpow_pos_of_pos hv _
  have hsq : 0 ≤ (y - k) ^ 2 := sq_nonneg _
  rw [show y / (2 * k) + k / (2 * y) = 1 + (y - k) ^ 2 / (2 * k * y) by
    field_simp [hk.ne', hy.ne']; ring]
  linarith [div_nonneg hsq (by positivity : 0 ≤ 2 * k * y)]

/-- **Sharp algebraic DoA equivalence**: for `0 < v`, `0 < k`, `1 < μ`, `1 ≤ r`, and
`v ≤ k ^ μ`, we have `r ≤ ODE.fxtBarR v k μ ↔ v ≤ ODE.fxtDoaRadius r k μ`. -/
theorem le_fxtBarR_iff_le_fxtDoaRadius {v k μ r : ℝ}
    (hv : 0 < v) (hk : 0 < k) (hμ : 1 < μ) (hr : 1 ≤ r) (hv_le : v ≤ k ^ μ) :
    r ≤ fxtBarR v k μ ↔ v ≤ fxtDoaRadius r k μ := by
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ
  set y : ℝ := v ^ (1 / μ)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hv _
  have hy_pow : y ^ μ = v := by
    dsimp [y]; rw [← Real.rpow_mul hv.le, one_div_mul_cancel hμ_pos.ne', Real.rpow_one]
  have hy_le_k : y ≤ k := by
    rw [← Real.rpow_le_rpow_iff hy_pos.le hk.le hμ_pos, hy_pow]
    exact hv_le
  set t : ℝ := y / k
  have ht_pos : 0 < t := div_pos hy_pos hk
  have ht_le_one : t ≤ 1 := (div_le_one hk).mpr hy_le_k
  set u : ℝ := r - Real.sqrt (r ^ 2 - 1)
  have hu_pos : 0 < u := sub_sqrt_sq_sub_one_pos hr
  have hu_le_one : u ≤ 1 := sub_sqrt_sq_sub_one_le_one hr
  have hu_inv : u⁻¹ = r + Real.sqrt (r ^ 2 - 1) :=
    inv_eq_of_mul_eq_one_right (sub_sqrt_sq_sub_one_mul_add hr)
  have hr_eq : r = (u + u⁻¹) / 2 := by rw [hu_inv]; dsimp [u]; ring
  have hbar_eq : fxtBarR v k μ = (t + t⁻¹) / 2 := by
    rw [fxtBarR_def]; dsimp [t, y]; field_simp [hk.ne', hy_pos.ne']
  have hdiff : fxtBarR v k μ - r = (u - t) * (1 - t * u) / (2 * t * u) := by
    rw [hbar_eq, hr_eq]
    field_simp [ht_pos.ne', hu_pos.ne']
    ring
  have hr_iff_tu : r ≤ fxtBarR v k μ ↔ t ≤ u := by
    rw [← sub_nonneg, hdiff]
    constructor
    · intro hnn
      by_contra hlt
      have hut : u < t := not_le.mp hlt
      have htu_lt_one : t * u < 1 := by nlinarith
      have hnum_neg : (u - t) * (1 - t * u) < 0 :=
        mul_neg_of_neg_of_pos (sub_neg.mpr hut) (sub_pos.mpr htu_lt_one)
      have hden_pos : 0 < 2 * t * u := by positivity
      linarith [div_neg_of_neg_of_pos hnum_neg hden_pos]
    · intro htu
      have htu_le_one : t * u ≤ 1 := by nlinarith
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr htu) (sub_nonneg.mpr htu_le_one))
        (by positivity)
  have hdoa_iff_tu : v ≤ fxtDoaRadius r k μ ↔ t ≤ u := by
    rw [fxtDoaRadius_def, ← Real.mul_rpow hk.le hu_pos.le, ← hy_pow,
      Real.rpow_le_rpow_iff hy_pos.le (mul_nonneg hk.le hu_pos.le) hμ_pos]
    dsimp [t, u]
    rw [div_le_iff₀ hk, mul_comm]
  exact hr_iff_tu.trans hdoa_iff_tu.symm

/-- **Sharpness of `v ≤ k ^ μ` in the algebraic DoA equivalence**: whenever `0 < k`, `1 < μ`,
and `k ^ μ < v`, taking `r := fxtBarR v k μ` gives `1 < r`, `r ≤ fxtBarR v k μ`, and
`fxtDoaRadius r k μ < v`. -/
theorem lt_fxtBarR_and_fxtDoaRadius_lt_of_gt {k μ v : ℝ}
    (hk : 0 < k) (hμ : 1 < μ) (hgt : k ^ μ < v) :
    let r := fxtBarR v k μ
    1 < r ∧ r ≤ fxtBarR v k μ ∧ fxtDoaRadius r k μ < v := by
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ
  have hv_pos : 0 < v := (Real.rpow_pos_of_pos hk μ).trans hgt
  set y : ℝ := v ^ (1 / μ)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hv_pos _
  have hy_pow : y ^ μ = v := by
    dsimp [y]; rw [← Real.rpow_mul hv_pos.le, one_div_mul_cancel hμ_pos.ne', Real.rpow_one]
  have hk_lt_y : k < y := by
    rw [← Real.rpow_lt_rpow_iff hk.le hy_pos.le hμ_pos, hy_pow]
    exact hgt
  set t : ℝ := y / k
  have ht_gt_one : 1 < t := (one_lt_div hk).mpr hk_lt_y
  have hr_eq : fxtBarR v k μ = (t + t⁻¹) / 2 := by
    rw [fxtBarR_def]; dsimp [t, y]; field_simp [hk.ne', hy_pos.ne']
  have hr_gt_one : 1 < fxtBarR v k μ := by
    rw [hr_eq, show (t + t⁻¹) / 2 = 1 + (t - 1) ^ 2 / (2 * t) by
      field_simp [ht_gt_one.ne']; ring]
    have hnum : 0 < (t - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr ht_gt_one)
    have hden : 0 < 2 * t := by positivity
    linarith [div_pos hnum hden]
  refine ⟨hr_gt_one, le_rfl, ?_⟩
  rw [fxtDoaRadius_def]
  have hle_k_pow : k ^ μ * (fxtBarR v k μ - Real.sqrt (fxtBarR v k μ ^ 2 - 1)) ^ μ ≤ k ^ μ := by
    have hr1 : 1 ≤ fxtBarR v k μ := hr_gt_one.le
    calc k ^ μ * (fxtBarR v k μ - Real.sqrt (fxtBarR v k μ ^ 2 - 1)) ^ μ
        ≤ k ^ μ * (1 : ℝ) ^ μ :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (sub_sqrt_sq_sub_one_pos hr1).le
              (sub_sqrt_sq_sub_one_le_one hr1) hμ_pos.le)
            (Real.rpow_nonneg hk.le μ)
      _ = k ^ μ := by rw [Real.one_rpow, mul_one]
  exact hle_k_pow.trans_lt hgt

end AlgebraicBounds

/-! ## 2. Repaired Fixed-Time Barrier Right-Hand Side -/

section BarrierRHS

/-- Fixed-time barrier lower derivative threshold
`-δ * |hVal| + α * max 0 (-hVal) ^ (1 + 1 / μ) + α * max 0 (-hVal) ^ (1 - 1 / μ)`. -/
noncomputable def fxtBarrierRHS (δ α μ hVal : ℝ) : ℝ :=
  -δ * |hVal| + α * (max 0 (-hVal)) ^ (1 + 1 / μ) + α * (max 0 (-hVal)) ^ (1 - 1 / μ)

/-- Definitional equality for `ODE.fxtBarrierRHS`. -/
theorem fxtBarrierRHS_def (δ α μ hVal : ℝ) :
    fxtBarrierRHS δ α μ hVal =
      -δ * |hVal| + α * (max 0 (-hVal)) ^ (1 + 1 / μ) + α * (max 0 (-hVal)) ^ (1 - 1 / μ) :=
  rfl

/-- For `1 < μ`, `ODE.fxtBarrierRHS δ α μ 0 = 0`. -/
@[simp, grind =]
theorem fxtBarrierRHS_zero (δ α : ℝ) {μ : ℝ} (hμ : 1 < μ) :
    fxtBarrierRHS δ α μ 0 = 0 := by
  have hp1 : 1 + 1 / μ ≠ 0 := by positivity
  have hp2 : 1 - 1 / μ ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt ((div_lt_one (zero_lt_one.trans hμ)).mpr hμ))
  rw [fxtBarrierRHS_def, abs_zero, neg_zero, max_self, Real.zero_rpow hp1, Real.zero_rpow hp2]
  ring

/-- For `1 < μ` and `0 < hVal`, `ODE.fxtBarrierRHS δ α μ hVal = -δ * hVal`. -/
@[simp]
theorem fxtBarrierRHS_of_pos (δ α : ℝ) {μ hVal : ℝ} (hμ : 1 < μ) (hh : 0 < hVal) :
    fxtBarrierRHS δ α μ hVal = -δ * hVal := by
  have hp1 : 1 + 1 / μ ≠ 0 := by positivity
  have hp2 : 1 - 1 / μ ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt ((div_lt_one (zero_lt_one.trans hμ)).mpr hμ))
  rw [fxtBarrierRHS_def, abs_of_pos hh, max_eq_left (neg_nonpos.mpr hh.le),
    Real.zero_rpow hp1, Real.zero_rpow hp2]
  ring

/-- For `1 < μ` and `0 ≤ hVal`, `ODE.fxtBarrierRHS δ α μ hVal = -δ * hVal`. -/
theorem fxtBarrierRHS_of_nonneg (δ α : ℝ) {μ hVal : ℝ} (hμ : 1 < μ) (hh : 0 ≤ hVal) :
    fxtBarrierRHS δ α μ hVal = -δ * hVal := by
  rcases hh.eq_or_lt with rfl | hh_pos
  · simp [fxtBarrierRHS_zero δ α hμ]
  · exact fxtBarrierRHS_of_pos δ α hμ hh_pos

/-- For `hVal < 0`, `ODE.fxtBarrierRHS δ α μ hVal` equals
`δ * hVal + α * (-hVal) ^ (1 + 1 / μ) + α * (-hVal) ^ (1 - 1 / μ)`. -/
@[simp]
theorem fxtBarrierRHS_of_neg (δ α μ : ℝ) {hVal : ℝ} (hh : hVal < 0) :
    fxtBarrierRHS δ α μ hVal =
      δ * hVal + α * (-hVal) ^ (1 + 1 / μ) + α * (-hVal) ^ (1 - 1 / μ) := by
  rw [fxtBarrierRHS_def, abs_of_neg hh, max_eq_right (neg_pos.mpr hh).le]
  ring

/-- `δ ↦ ODE.fxtBarrierRHS δ α μ hVal` is antitone on `ℝ`. -/
theorem fxtBarrierRHS_antitone_delta (α μ hVal : ℝ) :
    Antitone (fun δ ↦ fxtBarrierRHS δ α μ hVal) := fun δ₁ δ₂ hδ ↦ by
  dsimp only
  simp only [fxtBarrierRHS_def]
  have hmul : -δ₂ * |hVal| ≤ -δ₁ * |hVal| := by
    nlinarith [abs_nonneg hVal]
  linarith

/-- Conversion of the lower bound `ODE.fxtBarrierRHS δ α μ hVal ≤ h'` at `hVal < 0` with `δ ≤ δ_M`
into the upper Lyapunov differential inequality for `V = -h`. -/
theorem neg_deriv_le_of_fxtBarrierRHS_le {δ δ_M α μ hVal h' : ℝ}
    (hh : hVal < 0) (hδ : δ ≤ δ_M) (hle : fxtBarrierRHS δ α μ hVal ≤ h') :
    -h' ≤ -α * (-hVal) ^ (1 + 1 / μ) - α * (-hVal) ^ (1 - 1 / μ) + δ_M * (-hVal) := by
  have h1 : fxtBarrierRHS δ_M α μ hVal ≤ fxtBarrierRHS δ α μ hVal :=
    fxtBarrierRHS_antitone_delta α μ hVal hδ
  have h2 := h1.trans hle
  rw [fxtBarrierRHS_of_neg δ_M α μ hh] at h2
  linarith

end BarrierRHS

/-! ## 3. Scalar Right-Derivative Comparison Principles on `[a, b]` -/

section ScalarComparison

private lemma exists_last_le_of_continuousOn_Icc {V : ℝ → ℝ} {a b B : ℝ} (hab : a ≤ b)
    (hV : ContinuousOn V (Icc a b)) (hVa : V a ≤ B) (hVb : B < V b) :
    ∃ tstar ∈ Ico a b, V tstar = B ∧ ∀ s ∈ Ioc tstar b, B < V s := by
  let S : Set ℝ := {s ∈ Icc a b | V s ≤ B}
  have hS_closed : IsClosed S := hV.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tstar := sSup S
  have hmem : tstar ∈ S := hS_closed.csSup_mem ⟨a, ⟨le_rfl, hab⟩, hVa⟩ ⟨b, fun _ hs ↦ hs.1.2⟩
  have hlt : tstar < b := lt_of_le_of_ne hmem.1.2 fun h ↦ by linarith [h ▸ hmem.2]
  have hgt : ∀ s ∈ Ioc tstar b, B < V s := fun s hs ↦ by
    by_contra hnot
    exact (not_le_of_gt hs.1)
      (le_csSup ⟨b, fun _ h ↦ h.1.2⟩ ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hnot⟩)
  have hge : B ≤ V tstar := by
    have hcont : ContinuousWithinAt V (Ioc tstar b) tstar :=
      (hV tstar hmem.1).mono fun s hs ↦ ⟨hmem.1.1.trans hs.1.le, hs.2⟩
    have hne : (𝓝[Ioc tstar b] tstar).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT hlt]; infer_instance
    exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ (hgt s hs).le)
  exact ⟨tstar, ⟨hmem.1.1, hlt⟩, le_antisymm hmem.2 hge, hgt⟩

private lemma exists_first_ge_of_continuousOn_Icc {V : ℝ → ℝ} {a b B : ℝ} (hab : a ≤ b)
    (hV : ContinuousOn V (Icc a b)) (hVa : V a < B) (hVb : B ≤ V b) :
    ∃ tstar ∈ Ioc a b, V tstar = B ∧ ∀ s ∈ Ico a tstar, V s < B := by
  let S : Set ℝ := {s ∈ Icc a b | B ≤ V s}
  have hS_closed : IsClosed S := hV.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let tstar := sInf S
  have hmem : tstar ∈ S := hS_closed.csInf_mem ⟨b, ⟨hab, le_rfl⟩, hVb⟩ ⟨a, fun _ hs ↦ hs.1.1⟩
  have hlt : a < tstar := lt_of_le_of_ne hmem.1.1 fun h ↦ by linarith [h ▸ hmem.2]
  have hneg : ∀ s ∈ Ico a tstar, V s < B := fun s hs ↦ by
    by_contra hnot
    exact (not_le_of_gt hs.2)
      (csInf_le ⟨a, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hnot⟩)
  have hle : V tstar ≤ B := by
    have hcont : ContinuousWithinAt V (Ico a tstar) tstar :=
      (hV tstar hmem.1).mono fun s hs ↦ ⟨hs.1, hs.2.le.trans hmem.1.2⟩
    have hne : (𝓝[Ico a tstar] tstar).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT hlt]; infer_instance
    exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ (hneg s hs).le)
  exact ⟨tstar, ⟨hlt, hmem.1.2⟩, le_antisymm hle hmem.2, hneg⟩

private lemma le_mul_exp_from_right_of_Ioo {V V' : ℝ → ℝ} {a t B δ_M : ℝ}
    (hat : a < t) (hV : ContinuousOn V (Icc a t)) (hVa : V a = B)
    (hVd : ∀ s ∈ Ico a t, HasDerivWithinAt V (V' s) (Ici s) s)
    (hle : ∀ s ∈ Ioo a t, V' s ≤ δ_M * V s) :
    V t ≤ B * Real.exp (δ_M * (t - a)) := by
  have hbound : ∀ u ∈ Ioo a t, V t ≤ V u * Real.exp (δ_M * (t - u)) := fun u hu ↦ by
    have hsub : Icc u t ⊆ Icc a t := Icc_subset_Icc_left hu.1.le
    have hsub_ico : Ico u t ⊆ Ico a t := Ico_subset_Ico_left hu.1.le
    have hle' := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := -δ_M)
      (hV.mono hsub) (fun s hs ↦ hVd s (hsub_ico hs))
      (fun s hs ↦ by
        simpa only [neg_mul, neg_neg] using hle s ⟨hu.1.trans_le hs.1, hs.2⟩)
      ⟨hu.2.le, le_rfl⟩
    simpa only [neg_mul, neg_neg] using hle'
  have hcont_V : Tendsto V (𝓝[>] a) (𝓝 B) := by
    have hc : ContinuousWithinAt V (Ioo a t) a := (hV a ⟨le_rfl, hat.le⟩).mono Ioo_subset_Icc_self
    rw [ContinuousWithinAt, hVa, nhdsWithin_Ioo_eq_nhdsGT hat] at hc
    exact hc
  have hcont_exp : Tendsto (fun u ↦ Real.exp (δ_M * (t - u))) (𝓝[>] a)
      (𝓝 (Real.exp (δ_M * (t - a)))) :=
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub continuous_id))).continuousAt.continuousWithinAt.tendsto
  have hne : (𝓝[>] a).NeBot := inferInstance
  exact ge_of_tendsto (hcont_V.mul hcont_exp) (Filter.eventually_of_mem (Ioo_mem_nhdsGT hat) hbound)

/-- **Zero-sublevel forward invariance without global nonnegativity**: if `V` is continuous on
`[a, b]`, `V a ≤ 0`, and `V' s ≤ δ_M * V s` wherever `0 < V s` on `[a, b)`, then `V t ≤ 0` for
all `t ∈ [a, b]`. -/
theorem le_zero_of_hasDerivWithinAt_le_mul_on_pos {V V' : ℝ → ℝ} {a b δ_M : ℝ}
    (hV : ContinuousOn V (Icc a b)) (hVa : V a ≤ 0)
    (hVd : ∀ s ∈ Ico a b, HasDerivWithinAt V (V' s) (Ici s) s)
    (hle : ∀ s ∈ Ico a b, 0 < V s → V' s ≤ δ_M * V s) :
    ∀ t ∈ Icc a b, V t ≤ 0 := fun t ht ↦ by
  by_contra hnot
  have hVt_pos : 0 < V t := not_le.mp hnot
  obtain ⟨tstar, htstar, htstar_eq, hgt⟩ :=
    exists_last_le_of_continuousOn_Icc ht.1 (hV.mono (Icc_subset_Icc_right ht.2)) hVa hVt_pos
  have hle0 := le_mul_exp_from_right_of_Ioo (δ_M := δ_M) htstar.2
    (hV.mono (Icc_subset_Icc htstar.1 ht.2)) htstar_eq
    (fun s hs ↦ hVd s ⟨htstar.1.trans hs.1, hs.2.trans_le ht.2⟩)
    (fun s hs ↦ hle s ⟨htstar.1.trans hs.1.le, hs.2.trans_le ht.2⟩ (hgt s ⟨hs.1, hs.2.le⟩))
  rw [zero_mul] at hle0
  linarith

private lemma rpow_sub_one_mul_bipower_rhs {α μ r v v' : ℝ} (hv : 0 < v)
    (hle : v' ≤ -α * v ^ (1 + 1 / μ) - α * v ^ (1 - 1 / μ) + (2 * α * r) * v) :
    v ^ (1 / μ - 1) * v' ≤ -α * ((v ^ (1 / μ)) ^ 2 - 2 * r * (v ^ (1 / μ)) + 1) := by
  have hrpow_nn : 0 ≤ v ^ (1 / μ - 1) := Real.rpow_nonneg hv.le _
  have h1 : v ^ (1 / μ - 1) * v ^ (1 + 1 / μ) = (v ^ (1 / μ)) ^ 2 := by
    rw [← Real.rpow_add hv, show 1 / μ - 1 + (1 + 1 / μ) = 2 * (1 / μ) by ring, mul_comm 2,
      Real.rpow_mul hv.le, Real.rpow_two]
  have h2 : v ^ (1 / μ - 1) * v ^ (1 - 1 / μ) = 1 := by
    rw [← Real.rpow_add hv, show 1 / μ - 1 + (1 - 1 / μ) = 0 by ring, Real.rpow_zero]
  have h3 : v ^ (1 / μ - 1) * v = v ^ (1 / μ) := by
    conv_rhs => rw [← Real.rpow_one v]
    conv_lhs => rhs; rw [← Real.rpow_one v]
    rw [← Real.rpow_add hv, show 1 / μ - 1 + 1 = 1 / μ by ring, Real.rpow_one]
  calc v ^ (1 / μ - 1) * v'
      ≤ v ^ (1 / μ - 1) *
          (-α * v ^ (1 + 1 / μ) - α * v ^ (1 - 1 / μ) + (2 * α * r) * v) :=
          mul_le_mul_of_nonneg_left hle hrpow_nn
    _ = -α * (v ^ (1 / μ - 1) * v ^ (1 + 1 / μ)) - α * (v ^ (1 / μ - 1) * v ^ (1 - 1 / μ)) +
          (2 * α * r) * (v ^ (1 / μ - 1) * v) := by ring
    _ = -α * ((v ^ (1 / μ)) ^ 2 - 2 * r * (v ^ (1 / μ)) + 1) := by
          rw [h1, h2, h3]; ring

private lemma deriv_nonpos_of_bipower_subcritical {α μ r v v' : ℝ}
    (hα : 0 < α) (hr : r < 1) (hv : 0 < v)
    (hle : v' ≤ -α * v ^ (1 + 1 / μ) - α * v ^ (1 - 1 / μ) + (2 * α * r) * v) :
    v' ≤ 0 := by
  have hy_pos : 0 < v ^ (1 / μ) := Real.rpow_pos_of_pos hv _
  have hpoly : 0 < (v ^ (1 / μ)) ^ 2 - 2 * r * (v ^ (1 / μ)) + 1 := by
    have hsq : 0 ≤ (v ^ (1 / μ) - 1) ^ 2 := sq_nonneg _
    nlinarith
  have hprod := rpow_sub_one_mul_bipower_rhs hv hle
  have hrpow_pos : 0 < v ^ (1 / μ - 1) := Real.rpow_pos_of_pos hv _
  nlinarith

private lemma bipower_poly_factored {r y : ℝ} (hr : 1 ≤ r) :
    y ^ 2 - 2 * r * y + 1 =
      ((r - Real.sqrt (r ^ 2 - 1)) - y) * ((r + Real.sqrt (r ^ 2 - 1)) - y) := by
  have hr1 : 0 ≤ r ^ 2 - 1 := by nlinarith
  calc y ^ 2 - 2 * r * y + 1
      = y ^ 2 - 2 * r * y + (r ^ 2 - (r ^ 2 - 1)) := by ring
    _ = y ^ 2 - 2 * r * y + (r ^ 2 - (Real.sqrt (r ^ 2 - 1)) ^ 2) := by rw [Real.sq_sqrt hr1]
    _ = ((r - Real.sqrt (r ^ 2 - 1)) - y) * ((r + Real.sqrt (r ^ 2 - 1)) - y) := by ring

private lemma deriv_nonpos_of_bipower_supercritical {α μ r v v' : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hr : 1 ≤ r) (hv : 0 < v)
    (hv_lt : v < (r - Real.sqrt (r ^ 2 - 1)) ^ μ)
    (hle : v' ≤ -α * v ^ (1 + 1 / μ) - α * v ^ (1 - 1 / μ) + (2 * α * r) * v) :
    v' ≤ 0 := by
  set y : ℝ := v ^ (1 / μ)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hv _
  have hy_pow : y ^ μ = v := by
    dsimp [y]; rw [← Real.rpow_mul hv.le, one_div_mul_cancel hμ.ne', Real.rpow_one]
  have hr_pos : 0 < r - Real.sqrt (r ^ 2 - 1) := sub_sqrt_sq_sub_one_pos hr
  have hy_lt : y < r - Real.sqrt (r ^ 2 - 1) := by
    rw [← Real.rpow_lt_rpow_iff hy_pos.le hr_pos.le hμ, hy_pow]
    exact hv_lt
  have hy_lt_plus : y < r + Real.sqrt (r ^ 2 - 1) :=
    hy_lt.trans_le (by linarith [Real.sqrt_nonneg (r ^ 2 - 1)])
  have hpoly : 0 < y ^ 2 - 2 * r * y + 1 := by
    rw [bipower_poly_factored hr]
    exact mul_pos (sub_pos.mpr hy_lt) (sub_pos.mpr hy_lt_plus)
  have hprod := rpow_sub_one_mul_bipower_rhs hv hle
  have hrpow_pos : 0 < v ^ (1 / μ - 1) := Real.rpow_pos_of_pos hv _
  nlinarith

/-- **Subcritical sublevel DoA forward invariance**: when `r_M < 1` and `0 ≤ B`, every sublevel
`{V ≤ B}` is forward invariant on `[a, b]` under the bi-power comparison inequality on `0 < V`. -/
theorem le_bound_of_hasDerivWithinAt_fxt_subcritical {V V' : ℝ → ℝ} {a b α μ r_M B : ℝ}
    (hα : 0 < α) (hr : r_M < 1) (hB : 0 ≤ B)
    (hV : ContinuousOn V (Icc a b)) (hVa : V a ≤ B)
    (hVd : ∀ s ∈ Ico a b, HasDerivWithinAt V (V' s) (Ici s) s)
    (hle : ∀ s ∈ Ico a b, 0 < V s →
      V' s ≤ -α * (V s) ^ (1 + 1 / μ) - α * (V s) ^ (1 - 1 / μ) + (2 * α * r_M) * V s) :
    ∀ t ∈ Icc a b, V t ≤ B := fun t ht ↦ by
  by_contra hnot
  have hVt_gt : B < V t := not_le.mp hnot
  obtain ⟨tstar, htstar, htstar_eq, hgt⟩ :=
    exists_last_le_of_continuousOn_Icc ht.1 (hV.mono (Icc_subset_Icc_right ht.2)) hVa hVt_gt
  have hle0 := le_mul_exp_from_right_of_Ioo (δ_M := 0) htstar.2
    (hV.mono (Icc_subset_Icc htstar.1 ht.2)) htstar_eq
    (fun s hs ↦ hVd s ⟨htstar.1.trans hs.1, hs.2.trans_le ht.2⟩)
    (fun s hs ↦ by
      have hs_ico : s ∈ Ico a b := ⟨htstar.1.trans hs.1.le, hs.2.trans_le ht.2⟩
      have hVs_pos : 0 < V s := hB.trans_lt (hgt s ⟨hs.1, hs.2.le⟩)
      simpa only [zero_mul] using
        deriv_nonpos_of_bipower_subcritical hα hr hVs_pos (hle s hs_ico hVs_pos))
  simp only [zero_mul, Real.exp_zero, mul_one] at hle0
  linarith

/-- **Supercritical sublevel DoA forward invariance**: when `1 ≤ r_M` and
`0 ≤ B < (r_M - √(r_M^2 - 1))^μ`, `{V ≤ B}` is forward invariant on `[a, b]`. -/
theorem le_bound_of_hasDerivWithinAt_fxt_supercritical {V V' : ℝ → ℝ} {a b α μ r_M B : ℝ}
    (hα : 0 < α) (hμ : 1 < μ) (hr : 1 ≤ r_M) (hB₀ : 0 ≤ B)
    (hB₁ : B < (r_M - Real.sqrt (r_M ^ 2 - 1)) ^ μ)
    (hV : ContinuousOn V (Icc a b)) (hVa : V a ≤ B)
    (hVd : ∀ s ∈ Ico a b, HasDerivWithinAt V (V' s) (Ici s) s)
    (hle : ∀ s ∈ Ico a b, 0 < V s → V s < (r_M - Real.sqrt (r_M ^ 2 - 1)) ^ μ →
      V' s ≤ -α * (V s) ^ (1 + 1 / μ) - α * (V s) ^ (1 - 1 / μ) + (2 * α * r_M) * V s) :
    ∀ t ∈ Icc a b, V t ≤ B := fun t ht ↦ by
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ
  by_contra hnot
  have hVt_gt : B < V t := not_le.mp hnot
  let rThresh : ℝ := (r_M - Real.sqrt (r_M ^ 2 - 1)) ^ μ
  let B' : ℝ := (B + min (V t) rThresh) / 2
  have hB_lt_min : B < min (V t) rThresh := lt_min hVt_gt hB₁
  have hB_lt_B' : B < B' := by dsimp [B']; linarith
  have hB'_lt_min : B' < min (V t) rThresh := by dsimp [B']; linarith
  have hB'_lt_Vt : B' < V t := hB'_lt_min.trans_le (min_le_left _ _)
  have hB'_lt_thresh : B' < rThresh := hB'_lt_min.trans_le (min_le_right _ _)
  obtain ⟨t₀, ht₀, ht₀_eq, hlt_B'⟩ := exists_first_ge_of_continuousOn_Icc ht.1
    (hV.mono (Icc_subset_Icc_right ht.2)) (hVa.trans_lt hB_lt_B') hB'_lt_Vt.le
  obtain ⟨t₁, ht₁, ht₁_eq, hgt_B⟩ := exists_last_le_of_continuousOn_Icc ht₀.1.le
    (hV.mono (Icc_subset_Icc_right (ht₀.2.trans ht.2))) hVa (ht₀_eq ▸ hB_lt_B')
  have hle0 := le_mul_exp_from_right_of_Ioo (δ_M := 0) ht₁.2
    (hV.mono (Icc_subset_Icc ht₁.1 (ht₀.2.trans ht.2))) ht₁_eq
    (fun s hs ↦ hVd s ⟨ht₁.1.trans hs.1, hs.2.trans_le (ht₀.2.trans ht.2)⟩)
    (fun s hs ↦ by
      have hs_ico : s ∈ Ico a b := ⟨ht₁.1.trans hs.1.le, hs.2.trans_le (ht₀.2.trans ht.2)⟩
      have hVs_pos : 0 < V s := hB₀.trans_lt (hgt_B s ⟨hs.1, hs.2.le⟩)
      have hVs_lt : V s < rThresh :=
        (hlt_B' s ⟨ht₁.1.trans hs.1.le, hs.2⟩).trans hB'_lt_thresh
      simpa only [zero_mul] using
        deriv_nonpos_of_bipower_supercritical hα hμ_pos hr hVs_pos hVs_lt
          (hle s hs_ico hVs_pos hVs_lt))
  simp only [zero_mul, Real.exp_zero, mul_one] at hle0
  linarith

private lemma fxtDoaBound_lt_thresh {r_M k μ : ℝ} (hμ : 0 < μ) (hk₀ : 0 < k) (hk₁ : k < 1)
    (hr : 1 ≤ r_M) :
    fxtDoaBound r_M k μ < (r_M - Real.sqrt (r_M ^ 2 - 1)) ^ μ := by
  rw [fxtDoaBound_of_one_le hr, fxtDoaRadius_def]
  have hkμ : k ^ μ < 1 := by
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow hk₀.le hk₁ hμ
  have hpos : 0 < (r_M - Real.sqrt (r_M ^ 2 - 1)) ^ μ :=
    Real.rpow_pos_of_pos (sub_sqrt_sq_sub_one_pos hr) μ
  nlinarith

/-- **Unified DoA sublevel forward invariance**: for any `r_M : ℝ` and `0 < k < 1`, if
`V a ≤ ODE.fxtDoaBound r_M k μ`, then `V t ≤ ODE.fxtDoaBound r_M k μ` on `[a, b]`. -/
theorem le_fxtDoaBound_of_hasDerivWithinAt_fxt {V V' : ℝ → ℝ} {a b α μ r_M k : ℝ}
    (hα : 0 < α) (hμ : 1 < μ) (hk₀ : 0 < k) (hk₁ : k < 1)
    (hV : ContinuousOn V (Icc a b)) (hVa : V a ≤ fxtDoaBound r_M k μ)
    (hVd : ∀ s ∈ Ico a b, HasDerivWithinAt V (V' s) (Ici s) s)
    (hle : ∀ s ∈ Ico a b, 0 < V s →
      V' s ≤ -α * (V s) ^ (1 + 1 / μ) - α * (V s) ^ (1 - 1 / μ) + (2 * α * r_M) * V s) :
    ∀ t ∈ Icc a b, V t ≤ fxtDoaBound r_M k μ := by
  have hB₀ : 0 ≤ fxtDoaBound r_M k μ := (fxtDoaBound_pos hk₀).le
  by_cases hr : r_M < 1
  · exact le_bound_of_hasDerivWithinAt_fxt_subcritical hα hr hB₀ hV hVa hVd hle
  · have hr1 : 1 ≤ r_M := not_lt.mp hr
    exact le_bound_of_hasDerivWithinAt_fxt_supercritical hα hμ hr1 hB₀
      (fxtDoaBound_lt_thresh (zero_lt_one.trans hμ) hk₀ hk₁ hr1) hV hVa hVd
      (fun s hs hpos _ ↦ hle s hs hpos)

private lemma arctan_shift_hasDerivWithinAt {V V' : ℝ → ℝ} {α μ r_M c s : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hc : 0 < c) (hc_sq : c ^ 2 = 1 - r_M ^ 2)
    (hVs : 0 < V s) (hVd : HasDerivWithinAt V (V' s) (Ici s) s)
    (hle : V' s ≤ -α * (V s) ^ (1 + 1 / μ) - α * (V s) ^ (1 - 1 / μ) + (2 * α * r_M) * V s) :
    ∃ d : ℝ,
      HasDerivWithinAt (fun u ↦ Real.arctan ((V u ^ (1 / μ) - r_M) / c) + (α * c / μ) * u)
        d (Ici s) s ∧ d ≤ 0 := by
  set y : ℝ := V s ^ (1 / μ)
  let θ' : ℝ :=
    (1 / (1 + ((y - r_M) / c) ^ 2)) * (((1 / μ) * V s ^ (1 / μ - 1)) / c) * V' s
  have hθ : HasDerivWithinAt (fun u ↦ Real.arctan ((V u ^ (1 / μ) - r_M) / c)) θ' (Ici s) s :=
    (((((hVd.rpow_const (p := 1 / μ) (Or.inl hVs.ne')).sub_const r_M).div_const
      c).arctan).congr_deriv (by dsimp [θ', y]; ring))
  have hlin : HasDerivWithinAt (fun u ↦ (α * c / μ) * u) (α * c / μ) (Ici s) s :=
    ((hasDerivAt_id' s).hasDerivWithinAt.const_mul (α * c / μ)).congr_deriv (mul_one _)
  refine ⟨θ' + α * c / μ, hθ.add hlin, ?_⟩
  have hpoly : 0 < y ^ 2 - 2 * r_M * y + 1 := by
    have hsq : y ^ 2 - 2 * r_M * y + 1 = (y - r_M) ^ 2 + c ^ 2 := by rw [hc_sq]; ring
    rw [hsq]
    linarith [sq_nonneg (y - r_M), sq_pos_of_pos hc]
  have hden_eq : 1 + ((y - r_M) / c) ^ 2 = (y ^ 2 - 2 * r_M * y + 1) / c ^ 2 := by
    have hsq : c ^ 2 + (y - r_M) ^ 2 = y ^ 2 - 2 * r_M * y + 1 := by rw [hc_sq]; ring
    field_simp [hc.ne']
    linarith
  have hcoeff_nn : 0 ≤ (1 / (1 + ((y - r_M) / c) ^ 2)) * ((1 / μ) / c) := by positivity
  have hprod' := rpow_sub_one_mul_bipower_rhs hVs hle
  have hθ'_le : θ' ≤ -(α * c / μ) := by
    calc θ' = (1 / (1 + ((y - r_M) / c) ^ 2)) * ((1 / μ) / c) * (V s ^ (1 / μ - 1) * V' s) := by
          dsimp [θ']; ring
      _ ≤ (1 / (1 + ((y - r_M) / c) ^ 2)) * ((1 / μ) / c) * (-α * (y ^ 2 - 2 * r_M * y + 1)) :=
          mul_le_mul_of_nonneg_left hprod' hcoeff_nn
      _ = -(α * c / μ) := by
          let D : ℝ := y ^ 2 - 2 * r_M * y + 1
          have hD : D ≠ 0 := hpoly.ne'
          rw [hden_eq]
          change (1 / (D / c ^ 2)) * ((1 / μ) / c) * (-α * D) = -(α * c / μ)
          field_simp [hc.ne', hμ.ne', hD]
  linarith

/-- **Subcritical finite-time reaching and trapping**: when `0 < α`, `1 < μ`, `-1 < r_M < 1`, and
`a + ODE.fxtSettlingSubcritical α r_M μ ≤ b`, `V` enters `{V ≤ 0}` by
`a + ODE.fxtSettlingSubcritical α r_M μ` and stays `≤ 0` on `[a + T_reach, b]`. -/
theorem le_zero_of_hasDerivWithinAt_fxt_subcritical {V V' : ℝ → ℝ} {a b α μ r_M : ℝ}
    (hα : 0 < α) (hμ : 1 < μ) (hr_lb : -1 < r_M) (hr_ub : r_M < 1)
    (hb : a + fxtSettlingSubcritical α r_M μ ≤ b)
    (hV : ContinuousOn V (Icc a b))
    (hVd : ∀ s ∈ Ico a b, HasDerivWithinAt V (V' s) (Ici s) s)
    (hle : ∀ s ∈ Ico a b, 0 < V s →
      V' s ≤ -α * (V s) ^ (1 + 1 / μ) - α * (V s) ^ (1 - 1 / μ) + (2 * α * r_M) * V s) :
    ∀ t ∈ Icc (a + fxtSettlingSubcritical α r_M μ) b, V t ≤ 0 := by
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ
  let T : ℝ := fxtSettlingSubcritical α r_M μ
  have hT_pos : 0 < T := fxtSettlingSubcritical_pos hα hμ_pos hr_lb hr_ub
  have hhit : ∃ t₁ ∈ Icc a (a + T), V t₁ ≤ 0 := by
    by_contra hnot
    push Not at hnot
    let c : ℝ := Real.sqrt (1 - r_M ^ 2)
    have hc_sq : c ^ 2 = 1 - r_M ^ 2 := Real.sq_sqrt (by nlinarith)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by nlinarith)
    let Φ : ℝ → ℝ := fun u ↦ Real.arctan ((V u ^ (1 / μ) - r_M) / c) + (α * c / μ) * u
    have hsub : Icc a (a + T) ⊆ Icc a b := Icc_subset_Icc_right hb
    have hΦ_cont : ContinuousOn Φ (Icc a (a + T)) :=
      (Real.continuous_arctan.comp_continuousOn
        ((((hV.mono hsub).rpow_const fun s hs ↦ Or.inl (hnot s hs).ne').sub
          continuousOn_const).div_const c)).add
        (continuousOn_const.mul continuousOn_id)
    have hΦ_d : ∀ s ∈ Ico a (a + T), ∃ d ≤ (0 : ℝ), HasDerivWithinAt Φ d (Ici s) s := fun s hs ↦ by
      have hs_icc : s ∈ Icc a (a + T) := Ico_subset_Icc_self hs
      have hs_ico : s ∈ Ico a b := ⟨hs.1, hs.2.trans_le hb⟩
      obtain ⟨d, hd, hd0⟩ := arctan_shift_hasDerivWithinAt hα hμ_pos hc_pos hc_sq
        (hnot s hs_icc) (hVd s hs_ico) (hle s hs_ico (hnot s hs_icc))
      exact ⟨d, hd0, hd⟩
    classical
    choose Φ' hΦ' using hΦ_d
    have hΦ_le := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
      (V' := fun s ↦ if hs : s ∈ Ico a (a + T) then Φ' s hs else 0) (lam := 0) hΦ_cont
      (fun s hs ↦ by rw [dite_eq_left hs]; exact (hΦ' s hs).2)
      (fun s hs ↦ by rw [dite_eq_left hs, neg_zero, zero_mul]; exact (hΦ' s hs).1)
      ⟨by linarith [hT_pos], le_rfl⟩
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hΦ_le
    have hT_eq : (α * c / μ) * T = Real.pi / 2 - Real.arctan (-r_M / c) := by
      dsimp [T]; rw [fxtSettlingSubcritical_def]
      have hc_ne : Real.sqrt (1 - r_M ^ 2) ≠ 0 := hc_pos.ne'
      change (α * Real.sqrt (1 - r_M ^ 2) / μ) * _ = _
      field_simp [hα.ne', hμ_pos.ne', hc_ne]
      rfl
    have hVa_lt : Real.arctan ((V a ^ (1 / μ) - r_M) / c) < Real.pi / 2 :=
      Real.arctan_lt_pi_div_two _
    have hVend_gt : Real.arctan (-r_M / c) < Real.arctan ((V (a + T) ^ (1 / μ) - r_M) / c) := by
      rw [Real.arctan_lt_arctan_iff]
      have hy_pos : 0 < V (a + T) ^ (1 / μ) :=
        Real.rpow_pos_of_pos (hnot (a + T) ⟨by linarith [hT_pos], le_rfl⟩) _
      exact div_lt_div_of_pos_right (by linarith) hc_pos
    dsimp only [Φ] at hΦ_le
    linarith
  obtain ⟨t₁, ht₁, hVt₁⟩ := hhit
  intro t ht
  have hsub : Icc t₁ b ⊆ Icc a b := Icc_subset_Icc_left ht₁.1
  refine le_zero_of_hasDerivWithinAt_le_mul_on_pos (δ_M := 2 * α * r_M) (hV.mono hsub) hVt₁
    (fun s hs ↦ hVd s ⟨ht₁.1.trans hs.1, hs.2⟩) (fun s hs hpos ↦ ?_) t
    ⟨ht₁.2.trans ht.1, ht.2⟩
  have h1 := hle s ⟨ht₁.1.trans hs.1, hs.2⟩ hpos
  have h2 : 0 ≤ α * (V s) ^ (1 + 1 / μ) := mul_nonneg hα.le (Real.rpow_nonneg hpos.le _)
  have h3 : 0 ≤ α * (V s) ^ (1 - 1 / μ) := mul_nonneg hα.le (Real.rpow_nonneg hpos.le _)
  linarith

/-- **Zero-drift finite-time reaching and trapping**: when `0 < α`, `1 < μ`, `r_M ≤ 0`, and
`a + ODE.fxtSettlingZeroDrift α μ ≤ b`, `V` enters `{V ≤ 0}` by `a + ODE.fxtSettlingZeroDrift α μ`
and stays `≤ 0` on `[a + T_reach, b]`. -/
theorem le_zero_of_hasDerivWithinAt_fxt_zeroDrift {V V' : ℝ → ℝ} {a b α μ r_M : ℝ}
    (hα : 0 < α) (hμ : 1 < μ) (hr : r_M ≤ 0)
    (hb : a + fxtSettlingZeroDrift α μ ≤ b)
    (hV : ContinuousOn V (Icc a b))
    (hVd : ∀ s ∈ Ico a b, HasDerivWithinAt V (V' s) (Ici s) s)
    (hle : ∀ s ∈ Ico a b, 0 < V s →
      V' s ≤ -α * (V s) ^ (1 + 1 / μ) - α * (V s) ^ (1 - 1 / μ) + (2 * α * r_M) * V s) :
    ∀ t ∈ Icc (a + fxtSettlingZeroDrift α μ) b, V t ≤ 0 := by
  rw [← fxtSettlingSubcritical_zero α μ] at hb ⊢
  refine le_zero_of_hasDerivWithinAt_fxt_subcritical hα hμ (by norm_num) zero_lt_one hb hV hVd
    (fun s hs hpos ↦ (hle s hs hpos).trans ?_)
  have hmul : r_M * V s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hr hpos.le
  linarith [mul_nonneg hα.le (neg_nonneg.mpr hmul)]

private lemma inv_sub_shift_hasDerivWithinAt {V V' : ℝ → ℝ} {α μ r_M r_minus s : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hr_pos : 0 < r_minus) (hr_le : r_minus ≤ 1)
    (hr_poly : ∀ y : ℝ, 0 < y →
      (1 - y / r_minus) * (1 - r_minus ^ 2 * (y / r_minus)) ≤ y ^ 2 - 2 * r_M * y + 1)
    (hVs : 0 < V s) (hw_lt : V s ^ (1 / μ) / r_minus < 1)
    (hVd : HasDerivWithinAt V (V' s) (Ici s) s)
    (hle : V' s ≤ -α * (V s) ^ (1 + 1 / μ) - α * (V s) ^ (1 - 1 / μ) + (2 * α * r_M) * V s) :
    ∃ d : ℝ,
      HasDerivWithinAt (fun u ↦ (1 - V u ^ (1 / μ) / r_minus)⁻¹ + (α / μ) * u) d (Ici s) s ∧
        d ≤ 0 := by
  set y : ℝ := V s ^ (1 / μ)
  set w : ℝ := y / r_minus
  have hw_pos : 0 < w := div_pos (Real.rpow_pos_of_pos hVs _) hr_pos
  have h1w_pos : 0 < 1 - w := sub_pos.mpr hw_lt
  let ψ' : ℝ := ((1 / μ) * V s ^ (1 / μ - 1) / r_minus / (1 - w) ^ 2) * V' s
  have hw_d : HasDerivWithinAt (fun u ↦ V u ^ (1 / μ) / r_minus)
      (((1 / μ) * V s ^ (1 / μ - 1) / r_minus) * V' s) (Ici s) s :=
    (((hVd.rpow_const (p := 1 / μ) (Or.inl hVs.ne')).div_const r_minus).congr_deriv (by ring))
  have hψ : HasDerivWithinAt (fun u ↦ (1 - V u ^ (1 / μ) / r_minus)⁻¹) ψ' (Ici s) s :=
    (((hasDerivWithinAt_const s (Ici s) (1 : ℝ)).sub hw_d).inv h1w_pos.ne').congr_deriv
      (by dsimp [ψ', w, y]; ring)
  have hlin : HasDerivWithinAt (fun u ↦ (α / μ) * u) (α / μ) (Ici s) s :=
    ((hasDerivAt_id' s).hasDerivWithinAt.const_mul (α / μ)).congr_deriv (mul_one _)
  refine ⟨ψ' + α / μ, hψ.add hlin, ?_⟩
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hVs _
  have hprod : V s ^ (1 / μ - 1) * V' s ≤ -α * ((1 - w) * (1 - r_minus ^ 2 * w)) := by
    calc V s ^ (1 / μ - 1) * V' s
        ≤ -α * (y ^ 2 - 2 * r_M * y + 1) := rpow_sub_one_mul_bipower_rhs hVs hle
      _ ≤ -α * ((1 - w) * (1 - r_minus ^ 2 * w)) :=
          mul_le_mul_of_nonpos_left (hr_poly y hy_pos) (neg_nonpos.mpr hα.le)
  have hcoeff_nn : 0 ≤ (1 / μ) / r_minus / (1 - w) ^ 2 := by positivity
  have hratio : r_minus * (1 - w) ≤ 1 - r_minus ^ 2 * w := by
    have hdiff : (1 - r_minus ^ 2 * w) - r_minus * (1 - w) = (1 - r_minus) * (1 + r_minus * w) := by
      ring
    have h1r : 0 ≤ 1 - r_minus := sub_nonneg.mpr hr_le
    have h2r : 0 ≤ 1 + r_minus * w := by positivity
    linarith [mul_nonneg h1r h2r]
  have hψ'_le : ψ' ≤ -(α / μ) := by
    calc ψ' = ((1 / μ) / r_minus / (1 - w) ^ 2) * (V s ^ (1 / μ - 1) * V' s) := by
          dsimp [ψ']; ring
      _ ≤ ((1 / μ) / r_minus / (1 - w) ^ 2) * (-α * ((1 - w) * (1 - r_minus ^ 2 * w))) :=
          mul_le_mul_of_nonneg_left hprod hcoeff_nn
      _ = -(α / μ) * ((1 - r_minus ^ 2 * w) / (r_minus * (1 - w))) := by
          field_simp [hμ.ne', hr_pos.ne', h1w_pos.ne']
      _ ≤ -(α / μ) * 1 := by
          have hden : 0 < r_minus * (1 - w) := mul_pos hr_pos h1w_pos
          have hge1 : 1 ≤ (1 - r_minus ^ 2 * w) / (r_minus * (1 - w)) :=
            (one_le_div hden).mpr hratio
          exact mul_le_mul_of_nonpos_left hge1 (neg_nonpos.mpr (div_nonneg hα.le hμ.le))
      _ = -(α / μ) := mul_one _
  linarith

/-- **Unified sublevel finite-time reaching and trapping**: for any `r_M : ℝ` and `0 < k < 1`, if
`V a ≤ ODE.fxtDoaBound r_M k μ` and `a + ODE.fxtSettlingSublevel α μ k ≤ b`, then `V` enters
`{V ≤ 0}` by `a + ODE.fxtSettlingSublevel α μ k` and stays `≤ 0` on `[a + T_reach, b]`. -/
theorem le_zero_of_hasDerivWithinAt_fxt_sublevel {V V' : ℝ → ℝ} {a b α μ r_M k : ℝ}
    (hα : 0 < α) (hμ : 1 < μ) (hk₀ : 0 < k) (hk₁ : k < 1)
    (hVa : V a ≤ fxtDoaBound r_M k μ) (hb : a + fxtSettlingSublevel α μ k ≤ b)
    (hV : ContinuousOn V (Icc a b))
    (hVd : ∀ s ∈ Ico a b, HasDerivWithinAt V (V' s) (Ici s) s)
    (hle : ∀ s ∈ Ico a b, 0 < V s →
      V' s ≤ -α * (V s) ^ (1 + 1 / μ) - α * (V s) ^ (1 - 1 / μ) + (2 * α * r_M) * V s) :
    ∀ t ∈ Icc (a + fxtSettlingSublevel α μ k) b, V t ≤ 0 := by
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ
  let T : ℝ := fxtSettlingSublevel α μ k
  have hT_pos : 0 < T := fxtSettlingSublevel_pos hα hμ_pos hk₀ hk₁
  have hstay : ∀ s ∈ Icc a b, V s ≤ fxtDoaBound r_M k μ :=
    le_fxtDoaBound_of_hasDerivWithinAt_fxt hα hμ hk₀ hk₁ hV hVa hVd hle
  let r_minus : ℝ := if r_M < 1 then 1 else r_M - Real.sqrt (r_M ^ 2 - 1)
  have hr_pos : 0 < r_minus := by
    by_cases hr : r_M < 1
    · simp [r_minus, hr]
    · simp only [r_minus, hr, ↓reduceIte]; exact sub_sqrt_sq_sub_one_pos (not_lt.mp hr)
  have hr_le : r_minus ≤ 1 := by
    by_cases hr : r_M < 1
    · simp [r_minus, hr]
    · simp only [r_minus, hr, ↓reduceIte]; exact sub_sqrt_sq_sub_one_le_one (not_lt.mp hr)
  have hdoa_eq : fxtDoaBound r_M k μ = (k * r_minus) ^ μ := by
    by_cases hr : r_M < 1
    · simp [r_minus, hr, fxtDoaBound_of_lt_one]
    · simp only [r_minus, hr, ↓reduceIte]
      rw [fxtDoaBound_of_one_le (not_lt.mp hr), fxtDoaRadius_def,
        Real.mul_rpow hk₀.le (sub_sqrt_sq_sub_one_pos (not_lt.mp hr)).le]
  have hr_poly : ∀ y : ℝ, 0 < y →
      (1 - y / r_minus) * (1 - r_minus ^ 2 * (y / r_minus)) ≤ y ^ 2 - 2 * r_M * y + 1 := by
    intro y hy
    by_cases hr : r_M < 1
    · have hrm : r_minus = 1 := ite_eq_left hr
      rw [hrm]
      have hid : (1 - y / 1) * (1 - 1 ^ 2 * (y / 1)) = y ^ 2 - 2 * y + 1 := by ring
      rw [hid]
      nlinarith
    · have hrm : r_minus = r_M - Real.sqrt (r_M ^ 2 - 1) := ite_eq_right hr
      have hr1 : 1 ≤ r_M := not_lt.mp hr
      have hprod : r_minus * (r_M + Real.sqrt (r_M ^ 2 - 1)) = 1 := by
        rw [hrm]; exact sub_sqrt_sq_sub_one_mul_add hr1
      have hplus : r_M + Real.sqrt (r_M ^ 2 - 1) = r_minus⁻¹ :=
        eq_inv_of_mul_eq_one_right hprod
      rw [bipower_poly_factored hr1, ← hrm, hplus]
      field_simp [hr_pos.ne']
      exact le_rfl
  have hw_le_k : ∀ s ∈ Icc a b, 0 < V s → V s ^ (1 / μ) / r_minus ≤ k := fun s hs hVs ↦ by
    have hV_le : V s ≤ (k * r_minus) ^ μ := hdoa_eq ▸ hstay s hs
    have hy_pos : 0 < V s ^ (1 / μ) := Real.rpow_pos_of_pos hVs _
    have hy_pow : (V s ^ (1 / μ)) ^ μ = V s := by
      rw [← Real.rpow_mul hVs.le, one_div_mul_cancel hμ_pos.ne', Real.rpow_one]
    have hy_le : V s ^ (1 / μ) ≤ k * r_minus := by
      rw [← Real.rpow_le_rpow_iff hy_pos.le (mul_nonneg hk₀.le hr_pos.le) hμ_pos, hy_pow]
      exact hV_le
    exact (div_le_iff₀ hr_pos).mpr hy_le
  have hhit : ∃ t₁ ∈ Icc a (a + T), V t₁ ≤ 0 := by
    by_contra hnot
    push Not at hnot
    let Φ : ℝ → ℝ := fun u ↦ (1 - V u ^ (1 / μ) / r_minus)⁻¹ + (α / μ) * u
    have hsub : Icc a (a + T) ⊆ Icc a b := Icc_subset_Icc_right hb
    have h1w_ne : ∀ s ∈ Icc a (a + T), 1 - V s ^ (1 / μ) / r_minus ≠ 0 := fun s hs ↦
      ne_of_gt (sub_pos.mpr ((hw_le_k s (hsub hs) (hnot s hs)).trans_lt hk₁))
    have hΦ_cont : ContinuousOn Φ (Icc a (a + T)) :=
      ((continuousOn_const.sub (((hV.mono hsub).rpow_const fun s hs ↦
        Or.inl (hnot s hs).ne').div_const r_minus)).inv₀ h1w_ne).add
        (continuousOn_const.mul continuousOn_id)
    have hΦ_d : ∀ s ∈ Ico a (a + T), ∃ d ≤ (0 : ℝ), HasDerivWithinAt Φ d (Ici s) s := fun s hs ↦ by
      have hs_icc : s ∈ Icc a (a + T) := Ico_subset_Icc_self hs
      have hs_ico : s ∈ Ico a b := ⟨hs.1, hs.2.trans_le hb⟩
      have hw_lt : V s ^ (1 / μ) / r_minus < 1 :=
        (hw_le_k s (hsub hs_icc) (hnot s hs_icc)).trans_lt hk₁
      obtain ⟨d, hd, hd0⟩ := inv_sub_shift_hasDerivWithinAt hα hμ_pos hr_pos hr_le hr_poly
        (hnot s hs_icc) hw_lt (hVd s hs_ico) (hle s hs_ico (hnot s hs_icc))
      exact ⟨d, hd0, hd⟩
    classical
    choose Φ' hΦ' using hΦ_d
    have hΦ_le := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
      (V' := fun s ↦ if hs : s ∈ Ico a (a + T) then Φ' s hs else 0) (lam := 0) hΦ_cont
      (fun s hs ↦ by rw [dite_eq_left hs]; exact (hΦ' s hs).2)
      (fun s hs ↦ by rw [dite_eq_left hs, neg_zero, zero_mul]; exact (hΦ' s hs).1)
      ⟨by linarith [hT_pos], le_rfl⟩
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hΦ_le
    have hT_eq : (α / μ) * T = k / (1 - k) := by
      dsimp [T]; rw [fxtSettlingSublevel_def]
      field_simp [hα.ne', hμ_pos.ne', (sub_pos.mpr hk₁).ne']
    have hwa_le : (1 - V a ^ (1 / μ) / r_minus)⁻¹ ≤ (1 - k)⁻¹ := by
      have ha_mem : a ∈ Icc a (a + T) := ⟨le_rfl, by linarith [hT_pos]⟩
      have hwa_le_k : V a ^ (1 / μ) / r_minus ≤ k := hw_le_k a (hsub ha_mem) (hnot a ha_mem)
      exact inv_anti₀ (sub_pos.mpr hk₁) (by linarith)
    have hwend_gt : 1 < (1 - V (a + T) ^ (1 / μ) / r_minus)⁻¹ := by
      have hend_mem : a + T ∈ Icc a (a + T) := ⟨by linarith [hT_pos], le_rfl⟩
      have hwend_pos : 0 < V (a + T) ^ (1 / μ) / r_minus :=
        div_pos (Real.rpow_pos_of_pos (hnot (a + T) hend_mem) _) hr_pos
      have hwend_lt1 : V (a + T) ^ (1 / μ) / r_minus < 1 :=
        (hw_le_k (a + T) (hsub hend_mem) (hnot (a + T) hend_mem)).trans_lt hk₁
      exact (one_lt_inv₀ (sub_pos.mpr hwend_lt1)).mpr (by linarith)
    have h1k_id : (1 - k)⁻¹ - k / (1 - k) = 1 := by
      field_simp [(sub_pos.mpr hk₁).ne']
    dsimp only [Φ] at hΦ_le
    linarith
  obtain ⟨t₁, ht₁, hVt₁⟩ := hhit
  intro t ht
  have hsub : Icc t₁ b ⊆ Icc a b := Icc_subset_Icc_left ht₁.1
  refine le_zero_of_hasDerivWithinAt_le_mul_on_pos (δ_M := 2 * α * r_M) (hV.mono hsub) hVt₁
    (fun s hs ↦ hVd s ⟨ht₁.1.trans hs.1, hs.2⟩) (fun s hs hpos ↦ ?_) t
    ⟨ht₁.2.trans ht.1, ht.2⟩
  have h1 := hle s ⟨ht₁.1.trans hs.1, hs.2⟩ hpos
  have h2 : 0 ≤ α * (V s) ^ (1 + 1 / μ) := mul_nonneg hα.le (Real.rpow_nonneg hpos.le _)
  have h3 : 0 ≤ α * (V s) ^ (1 - 1 / μ) := mul_nonneg hα.le (Real.rpow_nonneg hpos.le _)
  linarith

end ScalarComparison

/-! ## 4. Barrier-Function `h` Scalar Forms -/

section ScalarBarrier

variable {E : Type*}

private lemma neg_h_deriv_ineq {h : E → ℝ} {x : ℝ → E} {h' δ : ℝ → ℝ}
    {a b α μ r_M : ℝ}
    (hh_le : ∀ s ∈ Ico a b, fxtBarrierRHS (δ s) α μ (h (x s)) ≤ h' s)
    (hδ : ∀ s ∈ Ico a b, δ s ≤ 2 * α * r_M) :
    ∀ s ∈ Ico a b, 0 < -h (x s) →
      -h' s ≤ -α * (-h (x s)) ^ (1 + 1 / μ) - α * (-h (x s)) ^ (1 - 1 / μ) +
        (2 * α * r_M) * (-h (x s)) :=
  fun s hs hpos ↦ neg_deriv_le_of_fxtBarrierRHS_le (neg_pos.mp hpos) (hδ s hs) (hh_le s hs)

/-- Forward invariance of `{h ≥ 0}` along a curve satisfying the FxT barrier inequality
(`0 ≤ α`). -/
theorem nonneg_of_hasDerivWithinAt_fxtBarrierRHS_zero {h : E → ℝ} {x : ℝ → E} {h' δ : ℝ → ℝ}
    {a b α μ r_M : ℝ} (hα : 0 ≤ α)
    (hh_cont : ContinuousOn (h ∘ x) (Icc a b)) (hha : 0 ≤ h (x a))
    (hh_deriv : ∀ s ∈ Ico a b, HasDerivWithinAt (h ∘ x) (h' s) (Ici s) s)
    (hδ : ∀ s ∈ Ico a b, δ s ≤ 2 * α * r_M)
    (hh_le : ∀ s ∈ Ico a b, fxtBarrierRHS (δ s) α μ (h (x s)) ≤ h' s) :
    ∀ t ∈ Icc a b, 0 ≤ h (x t) := fun t ht ↦ by
  have hle0 := le_zero_of_hasDerivWithinAt_le_mul_on_pos (V := fun s ↦ -h (x s))
    (V' := fun s ↦ -h' s) (δ_M := 2 * α * r_M) hh_cont.neg (neg_nonpos.mpr hha)
    (fun s hs ↦ (hh_deriv s hs).neg) (fun s hs hpos ↦ by
      have h1 := neg_h_deriv_ineq hh_le hδ s hs hpos
      have h2 : 0 ≤ α * (-h (x s)) ^ (1 + 1 / μ) := mul_nonneg hα (Real.rpow_nonneg hpos.le _)
      have h3 : 0 ≤ α * (-h (x s)) ^ (1 - 1 / μ) := mul_nonneg hα (Real.rpow_nonneg hpos.le _)
      linarith) t ht
  linarith

/-- Forward invariance of `{h ≥ -ODE.fxtDoaBound r_M k μ}` along a curve satisfying the FxT
barrier inequality. -/
theorem neg_fxtDoaBound_le_of_hasDerivWithinAt_fxtBarrierRHS {h : E → ℝ} {x : ℝ → E}
    {h' δ : ℝ → ℝ} {a b α μ r_M k : ℝ}
    (hα : 0 < α) (hμ : 1 < μ) (hk₀ : 0 < k) (hk₁ : k < 1)
    (hh_cont : ContinuousOn (h ∘ x) (Icc a b)) (hha : -fxtDoaBound r_M k μ ≤ h (x a))
    (hh_deriv : ∀ s ∈ Ico a b, HasDerivWithinAt (h ∘ x) (h' s) (Ici s) s)
    (hδ : ∀ s ∈ Ico a b, δ s ≤ 2 * α * r_M)
    (hh_le : ∀ s ∈ Ico a b, fxtBarrierRHS (δ s) α μ (h (x s)) ≤ h' s) :
    ∀ t ∈ Icc a b, -fxtDoaBound r_M k μ ≤ h (x t) := fun t ht ↦ by
  have hle := le_fxtDoaBound_of_hasDerivWithinAt_fxt (V := fun s ↦ -h (x s))
    (V' := fun s ↦ -h' s) hα hμ hk₀ hk₁ hh_cont.neg (by linarith)
    (fun s hs ↦ (hh_deriv s hs).neg) (neg_h_deriv_ineq hh_le hδ) t ht
  linarith

/-- Zero-drift fixed-time reaching of `{h ≥ 0}` along a curve (`r_M ≤ 0`). -/
theorem nonneg_of_hasDerivWithinAt_fxtBarrierRHS_zeroDrift {h : E → ℝ} {x : ℝ → E}
    {h' δ : ℝ → ℝ} {a b α μ r_M : ℝ}
    (hα : 0 < α) (hμ : 1 < μ) (hr : r_M ≤ 0) (hb : a + fxtSettlingZeroDrift α μ ≤ b)
    (hh_cont : ContinuousOn (h ∘ x) (Icc a b))
    (hh_deriv : ∀ s ∈ Ico a b, HasDerivWithinAt (h ∘ x) (h' s) (Ici s) s)
    (hδ : ∀ s ∈ Ico a b, δ s ≤ 2 * α * r_M)
    (hh_le : ∀ s ∈ Ico a b, fxtBarrierRHS (δ s) α μ (h (x s)) ≤ h' s) :
    ∀ t ∈ Icc (a + fxtSettlingZeroDrift α μ) b, 0 ≤ h (x t) := fun t ht ↦ by
  have hle0 := le_zero_of_hasDerivWithinAt_fxt_zeroDrift (V := fun s ↦ -h (x s))
    (V' := fun s ↦ -h' s) hα hμ hr hb hh_cont.neg (fun s hs ↦ (hh_deriv s hs).neg)
    (neg_h_deriv_ineq hh_le hδ) t ht
  linarith

/-- Subcritical fixed-time reaching of `{h ≥ 0}` along a curve (`-1 < r_M < 1`). -/
theorem nonneg_of_hasDerivWithinAt_fxtBarrierRHS_subcritical {h : E → ℝ} {x : ℝ → E}
    {h' δ : ℝ → ℝ} {a b α μ r_M : ℝ}
    (hα : 0 < α) (hμ : 1 < μ) (hr_lb : -1 < r_M) (hr_ub : r_M < 1)
    (hb : a + fxtSettlingSubcritical α r_M μ ≤ b)
    (hh_cont : ContinuousOn (h ∘ x) (Icc a b))
    (hh_deriv : ∀ s ∈ Ico a b, HasDerivWithinAt (h ∘ x) (h' s) (Ici s) s)
    (hδ : ∀ s ∈ Ico a b, δ s ≤ 2 * α * r_M)
    (hh_le : ∀ s ∈ Ico a b, fxtBarrierRHS (δ s) α μ (h (x s)) ≤ h' s) :
    ∀ t ∈ Icc (a + fxtSettlingSubcritical α r_M μ) b, 0 ≤ h (x t) := fun t ht ↦ by
  have hle0 := le_zero_of_hasDerivWithinAt_fxt_subcritical (V := fun s ↦ -h (x s))
    (V' := fun s ↦ -h' s) hα hμ hr_lb hr_ub hb hh_cont.neg (fun s hs ↦ (hh_deriv s hs).neg)
    (neg_h_deriv_ineq hh_le hδ) t ht
  linarith

/-- Unified sublevel fixed-time reaching of `{h ≥ 0}` along a curve (`0 < k < 1`). -/
theorem nonneg_of_hasDerivWithinAt_fxtBarrierRHS_sublevel {h : E → ℝ} {x : ℝ → E}
    {h' δ : ℝ → ℝ} {a b α μ r_M k : ℝ}
    (hα : 0 < α) (hμ : 1 < μ) (hk₀ : 0 < k) (hk₁ : k < 1)
    (hha : -fxtDoaBound r_M k μ ≤ h (x a)) (hb : a + fxtSettlingSublevel α μ k ≤ b)
    (hh_cont : ContinuousOn (h ∘ x) (Icc a b))
    (hh_deriv : ∀ s ∈ Ico a b, HasDerivWithinAt (h ∘ x) (h' s) (Ici s) s)
    (hδ : ∀ s ∈ Ico a b, δ s ≤ 2 * α * r_M)
    (hh_le : ∀ s ∈ Ico a b, fxtBarrierRHS (δ s) α μ (h (x s)) ≤ h' s) :
    ∀ t ∈ Icc (a + fxtSettlingSublevel α μ k) b, 0 ≤ h (x t) := fun t ht ↦ by
  have hle0 := le_zero_of_hasDerivWithinAt_fxt_sublevel (V := fun s ↦ -h (x s))
    (V' := fun s ↦ -h' s) hα hμ hk₀ hk₁ (by linarith) hb hh_cont.neg
    (fun s hs ↦ (hh_deriv s hs).neg) (neg_h_deriv_ineq hh_le hδ) t ht
  linarith

end ScalarBarrier

/-! ## 5. Autonomous ODE Lift and `EuclideanSpace ℝ (Fin 2)` Witnesses -/

section AutonomousODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma barrier_comp_continuousOn {v : E → E} {Ω : Set E} {x₀ : E} {T : ℝ} {x : ℝ → E}
    {h : E → ℝ} (hx : IsLocalForwardODESol v Ω x₀ T x) (hh : ∀ z ∈ Ω, DifferentiableAt ℝ h z) :
    ContinuousOn (h ∘ x) (Icc 0 T) := fun t ht ↦
  (hh (x t) (hx.mem_domain ht)).continuousAt.comp_continuousWithinAt (hx.continuousOn t ht)

private lemma barrier_comp_hasDerivWithinAt {v : E → E} {Ω : Set E} {x₀ : E} {T : ℝ}
    {x : ℝ → E} {h : E → ℝ} (hx : IsLocalForwardODESol v Ω x₀ T x)
    (hh : ∀ z ∈ Ω, DifferentiableAt ℝ h z) {s : ℝ} (hs : s ∈ Ico 0 T) :
    HasDerivWithinAt (h ∘ x) (fderiv ℝ h (x s) (v (x s))) (Ici s) s :=
  (hh (x s) (hx.mem_domain (Ico_subset_Icc_self hs))).hasFDerivAt.comp_hasDerivWithinAt s
    (hx.hasDerivWithinAt_Ici hs)

/-- Forward invariance of `{z | 0 ≤ h z}` on `[0, T]` along a local forward ODE solution. -/
theorem nonneg_of_isLocalForwardODESol_fxtBarrier {v : E → E} {Ω : Set E} {x₀ : E} {T : ℝ}
    {x : ℝ → E} {h : E → ℝ} {δ : ℝ → ℝ} {α μ r_M : ℝ} (hα : 0 ≤ α)
    (hx : IsLocalForwardODESol v Ω x₀ T x) (hh : ∀ z ∈ Ω, DifferentiableAt ℝ h z)
    (hhx₀ : 0 ≤ h x₀) (hδ : ∀ s ∈ Ico 0 T, δ s ≤ 2 * α * r_M)
    (hh_le : ∀ s ∈ Ico 0 T, fxtBarrierRHS (δ s) α μ (h (x s)) ≤ fderiv ℝ h (x s) (v (x s))) :
    ∀ t ∈ Icc 0 T, 0 ≤ h (x t) :=
  nonneg_of_hasDerivWithinAt_fxtBarrierRHS_zero hα (barrier_comp_continuousOn hx hh)
    (hx.apply_zero ▸ hhx₀) (fun _ hs ↦ barrier_comp_hasDerivWithinAt hx hh hs) hδ hh_le

/-- Forward invariance of `{z | -ODE.fxtDoaBound r_M k μ ≤ h z}` on `[0, T]` along a local forward
ODE solution. -/
theorem neg_fxtDoaBound_le_of_isLocalForwardODESol_fxtBarrier {v : E → E} {Ω : Set E} {x₀ : E}
    {T : ℝ} {x : ℝ → E} {h : E → ℝ} {δ : ℝ → ℝ} {α μ r_M k : ℝ}
    (hα : 0 < α) (hμ : 1 < μ) (hk₀ : 0 < k) (hk₁ : k < 1)
    (hx : IsLocalForwardODESol v Ω x₀ T x) (hh : ∀ z ∈ Ω, DifferentiableAt ℝ h z)
    (hhx₀ : -fxtDoaBound r_M k μ ≤ h x₀) (hδ : ∀ s ∈ Ico 0 T, δ s ≤ 2 * α * r_M)
    (hh_le : ∀ s ∈ Ico 0 T, fxtBarrierRHS (δ s) α μ (h (x s)) ≤ fderiv ℝ h (x s) (v (x s))) :
    ∀ t ∈ Icc 0 T, -fxtDoaBound r_M k μ ≤ h (x t) :=
  neg_fxtDoaBound_le_of_hasDerivWithinAt_fxtBarrierRHS hα hμ hk₀ hk₁
    (barrier_comp_continuousOn hx hh) (hx.apply_zero ▸ hhx₀)
    (fun _ hs ↦ barrier_comp_hasDerivWithinAt hx hh hs) hδ hh_le

/-- Zero-drift fixed-time reaching of `{z | 0 ≤ h z}` along a local forward ODE solution. -/
theorem nonneg_of_isLocalForwardODESol_fxtBarrier_zeroDrift {v : E → E} {Ω : Set E} {x₀ : E}
    {T : ℝ} {x : ℝ → E} {h : E → ℝ} {δ : ℝ → ℝ} {α μ r_M : ℝ}
    (hα : 0 < α) (hμ : 1 < μ) (hr : r_M ≤ 0) (hT : fxtSettlingZeroDrift α μ ≤ T)
    (hx : IsLocalForwardODESol v Ω x₀ T x) (hh : ∀ z ∈ Ω, DifferentiableAt ℝ h z)
    (hδ : ∀ s ∈ Ico 0 T, δ s ≤ 2 * α * r_M)
    (hh_le : ∀ s ∈ Ico 0 T, fxtBarrierRHS (δ s) α μ (h (x s)) ≤ fderiv ℝ h (x s) (v (x s))) :
    ∀ t ∈ Icc (fxtSettlingZeroDrift α μ) T, 0 ≤ h (x t) := by
  simpa only [zero_add] using
    nonneg_of_hasDerivWithinAt_fxtBarrierRHS_zeroDrift hα hμ hr (by simpa only [zero_add])
      (barrier_comp_continuousOn hx hh) (fun _ hs ↦ barrier_comp_hasDerivWithinAt hx hh hs)
      hδ hh_le

/-- Subcritical fixed-time reaching of `{z | 0 ≤ h z}` along a local forward ODE solution. -/
theorem nonneg_of_isLocalForwardODESol_fxtBarrier_subcritical {v : E → E} {Ω : Set E} {x₀ : E}
    {T : ℝ} {x : ℝ → E} {h : E → ℝ} {δ : ℝ → ℝ} {α μ r_M : ℝ}
    (hα : 0 < α) (hμ : 1 < μ) (hr_lb : -1 < r_M) (hr_ub : r_M < 1)
    (hT : fxtSettlingSubcritical α r_M μ ≤ T)
    (hx : IsLocalForwardODESol v Ω x₀ T x) (hh : ∀ z ∈ Ω, DifferentiableAt ℝ h z)
    (hδ : ∀ s ∈ Ico 0 T, δ s ≤ 2 * α * r_M)
    (hh_le : ∀ s ∈ Ico 0 T, fxtBarrierRHS (δ s) α μ (h (x s)) ≤ fderiv ℝ h (x s) (v (x s))) :
    ∀ t ∈ Icc (fxtSettlingSubcritical α r_M μ) T, 0 ≤ h (x t) := by
  simpa only [zero_add] using
    nonneg_of_hasDerivWithinAt_fxtBarrierRHS_subcritical hα hμ hr_lb hr_ub
      (by simpa only [zero_add]) (barrier_comp_continuousOn hx hh)
      (fun _ hs ↦ barrier_comp_hasDerivWithinAt hx hh hs) hδ hh_le

/-- Unified sublevel fixed-time reaching of `{z | 0 ≤ h z}` along a local forward ODE solution. -/
theorem nonneg_of_isLocalForwardODESol_fxtBarrier_sublevel {v : E → E} {Ω : Set E} {x₀ : E}
    {T : ℝ} {x : ℝ → E} {h : E → ℝ} {δ : ℝ → ℝ} {α μ r_M k : ℝ}
    (hα : 0 < α) (hμ : 1 < μ) (hk₀ : 0 < k) (hk₁ : k < 1)
    (hT : fxtSettlingSublevel α μ k ≤ T)
    (hx : IsLocalForwardODESol v Ω x₀ T x) (hh : ∀ z ∈ Ω, DifferentiableAt ℝ h z)
    (hhx₀ : -fxtDoaBound r_M k μ ≤ h x₀) (hδ : ∀ s ∈ Ico 0 T, δ s ≤ 2 * α * r_M)
    (hh_le : ∀ s ∈ Ico 0 T, fxtBarrierRHS (δ s) α μ (h (x s)) ≤ fderiv ℝ h (x s) (v (x s))) :
    ∀ t ∈ Icc (fxtSettlingSublevel α μ k) T, 0 ≤ h (x t) := by
  simpa only [zero_add] using
    nonneg_of_hasDerivWithinAt_fxtBarrierRHS_sublevel hα hμ hk₀ hk₁ (hx.apply_zero ▸ hhx₀)
      (by simpa only [zero_add]) (barrier_comp_continuousOn hx hh)
      (fun _ hs ↦ barrier_comp_hasDerivWithinAt hx hh hs) hδ hh_le

/-- Global forward invariance of `{z | 0 ≤ h z}` on `Ω` under the FxT barrier condition. -/
theorem isForwardInvariantOn_nonneg_of_fxtBarrier {v : E → E} {Ω : Set E} {h : E → ℝ}
    {δ : E → ℝ} {α μ r_M : ℝ} (hα : 0 ≤ α) (hh : ∀ z ∈ Ω, DifferentiableAt ℝ h z)
    (hδ : ∀ z ∈ Ω, δ z ≤ 2 * α * r_M)
    (hh_le : ∀ z ∈ Ω, fxtBarrierRHS (δ z) α μ (h z) ≤ fderiv ℝ h z (v z)) :
    IsForwardInvariantOn v Ω {z | 0 ≤ h z} := fun _ hx₀ x hx t ht ↦
  nonneg_of_isLocalForwardODESol_fxtBarrier hα (hx.restrict_Icc ht) hh hx₀
    (fun s hs ↦ hδ (x s) ((hx.restrict_Icc ht).mem_domain (Ico_subset_Icc_self hs)))
    (fun s hs ↦ hh_le (x s) ((hx.restrict_Icc ht).mem_domain (Ico_subset_Icc_self hs)))
    t ⟨ht, le_rfl⟩

/-- Global forward invariance of `{z | -ODE.fxtDoaBound r_M k μ ≤ h z}` on `Ω` under the FxT
barrier condition. -/
theorem isForwardInvariantOn_fxtDoaBound_of_fxtBarrier {v : E → E} {Ω : Set E} {h : E → ℝ}
    {δ : E → ℝ} {α μ r_M k : ℝ} (hα : 0 < α) (hμ : 1 < μ) (hk₀ : 0 < k) (hk₁ : k < 1)
    (hh : ∀ z ∈ Ω, DifferentiableAt ℝ h z) (hδ : ∀ z ∈ Ω, δ z ≤ 2 * α * r_M)
    (hh_le : ∀ z ∈ Ω, fxtBarrierRHS (δ z) α μ (h z) ≤ fderiv ℝ h z (v z)) :
    IsForwardInvariantOn v Ω {z | -fxtDoaBound r_M k μ ≤ h z} := fun _ hx₀ x hx t ht ↦
  neg_fxtDoaBound_le_of_isLocalForwardODESol_fxtBarrier hα hμ hk₀ hk₁ (hx.restrict_Icc ht) hh hx₀
    (fun s hs ↦ hδ (x s) ((hx.restrict_Icc ht).mem_domain (Ico_subset_Icc_self hs)))
    (fun s hs ↦ hh_le (x s) ((hx.restrict_Icc ht).mem_domain (Ico_subset_Icc_self hs)))
    t ⟨ht, le_rfl⟩

/-- Global sublevel fixed-time reaching of `{z | 0 ≤ h z}` along a global forward ODE solution. -/
theorem nonneg_of_isGlobalForwardODESol_fxtBarrier_sublevel {v : E → E} {Ω : Set E} {x₀ : E}
    {x : ℝ → E} {h : E → ℝ} {δ : E → ℝ} {α μ r_M k : ℝ}
    (hα : 0 < α) (hμ : 1 < μ) (hk₀ : 0 < k) (hk₁ : k < 1)
    (hx : IsGlobalForwardODESol v Ω x₀ x) (hh : ∀ z ∈ Ω, DifferentiableAt ℝ h z)
    (hhx₀ : -fxtDoaBound r_M k μ ≤ h x₀) (hδ : ∀ z ∈ Ω, δ z ≤ 2 * α * r_M)
    (hh_le : ∀ z ∈ Ω, fxtBarrierRHS (δ z) α μ (h z) ≤ fderiv ℝ h z (v z)) :
    ∀ t ≥ fxtSettlingSublevel α μ k, 0 ≤ h (x t) := fun t ht ↦
  nonneg_of_isLocalForwardODESol_fxtBarrier_sublevel hα hμ hk₀ hk₁ ht
    (hx.restrict_Icc ((fxtSettlingSublevel_pos hα (zero_lt_one.trans hμ) hk₀ hk₁).le.trans ht))
    hh hhx₀ (fun s hs ↦ hδ (x s) (hx.mem_domain hs.1))
    (fun s hs ↦ hh_le (x s) (hx.mem_domain hs.1)) t ⟨ht, le_rfl⟩

end AutonomousODE

section Witnesses

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def e₀2 : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private noncomputable def e₁2 : E2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private noncomputable def proj₀ : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)

private lemma sqrt_five_fourths_sq_sub_one :
    Real.sqrt ((5 / 4 : ℝ) ^ 2 - 1) = 3 / 4 := by
  have h : (5 / 4 : ℝ) ^ 2 - 1 = (3 / 4 : ℝ) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

private lemma fxtDoaBound_witness : fxtDoaBound (5 / 4) (1 / 2) 2 = 1 / 16 := by
  rw [fxtDoaBound_of_one_le (by norm_num), fxtDoaRadius_def, sqrt_five_fourths_sq_sub_one]
  norm_num

private lemma hasDerivAt_quad_ramp (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ if u ≤ 1 / 4 then -((1 / 4 - u) ^ 2) else 0)
      (if t ≤ 1 / 4 then 2 * (1 / 4 - t) else 0) t := by
  have hd_left : ∀ u, HasDerivAt (fun s : ℝ ↦ -((1 / 4 - s) ^ 2)) (2 * (1 / 4 - u)) u :=
    fun u ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) - s) (-1) u :=
        (hasDerivAt_id' u).const_sub (1 / 4 : ℝ)
      have h2 := (h1.pow 2).neg.congr_deriv (by ring : -(2 * (1 / 4 - u) ^ (2 - 1) * -1) =
        2 * (1 / 4 - u))
      exact h2
  rcases lt_trichotomy t (1 / 4 : ℝ) with hlt | rfl | hgt
  · rw [ite_eq_left hlt.le]
    refine (hd_left t).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with u hu
    exact ite_eq_left hu.le
  · rw [ite_eq_left le_rfl]
    have hzero : 2 * (1 / 4 - (1 / 4 : ℝ)) = 0 := by norm_num
    rw [hzero, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (1 / 4 : ℝ))]
    refine HasDerivWithinAt.union ?_ ?_
    · refine ((hd_left (1 / 4)).hasDerivWithinAt.congr ?_
        (by rw [ite_eq_left le_rfl])).congr_deriv hzero
      intro u hu; exact ite_eq_left hu
    · refine (hasDerivWithinAt_const (1 / 4) (Ici (1 / 4)) (0 : ℝ)).congr ?_
        (by rw [ite_eq_left le_rfl]; norm_num)
      intro u hu
      rcases eq_or_lt_of_le hu with rfl | hu'
      · rw [ite_eq_left le_rfl]; norm_num
      · exact ite_eq_right (not_le.mpr hu')
  · rw [ite_eq_right (not_le.mpr hgt)]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with u hu
    exact ite_eq_right (not_le.mpr hu)

/-- **Active `EuclideanSpace ℝ (Fin 2)` FxT barrier witness**: concrete planar vector field
and trajectory starting outside `{0 ≤ h z}` at the supercritical DoA boundary `-1 / 16` that
stays inside the DoA and enters `{0 ≤ h z}` within `ODE.fxtSettlingSublevel 1 2 (1 / 2)`. -/
theorem exists_fxtBarrier_reach_witness_fin_two :
    ∃ (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (h : EuclideanSpace ℝ (Fin 2) → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 2)) (x : ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ z, DifferentiableAt ℝ h z) ∧
      (∀ z, fxtBarrierRHS (5 / 2) 1 2 (h z) ≤ fderiv ℝ h z (v z)) ∧
      IsGlobalForwardODESol v univ x₀ x ∧
      h x₀ < 0 ∧
      -fxtDoaBound (5 / 4) (1 / 2) 2 ≤ h x₀ ∧
      (∀ t, 0 ≤ t → -fxtDoaBound (5 / 4) (1 / 2) 2 ≤ h (x t)) ∧
      ∀ t ≥ fxtSettlingSublevel 1 2 (1 / 2), 0 ≤ h (x t) := by
  let v : E2 → E2 := fun z ↦
    (if z 0 ≤ 0 then max (2 * Real.sqrt (-z 0)) (fxtBarrierRHS (5 / 2) 1 2 (z 0)) else 0) • e₀2
  let h : E2 → ℝ := proj₀
  let φ : ℝ → ℝ := fun u ↦ if u ≤ 1 / 4 then -((1 / 4 - u) ^ 2) else 0
  let x : ℝ → E2 := fun t ↦ φ t • e₀2
  let x₀ : E2 := x 0
  have hfderiv : ∀ z w : E2, fderiv ℝ h z w = w 0 := fun z w ↦ by
    change fderiv ℝ (⇑proj₀) z w = proj₀ w
    rw [proj₀.hasFDerivAt.fderiv]
  have hbar : ∀ z : E2, fxtBarrierRHS (5 / 2) 1 2 (h z) ≤ fderiv ℝ h z (v z) := fun z ↦ by
    rw [hfderiv]
    have hv0 : v z 0 = if z 0 ≤ 0 then
        max (2 * Real.sqrt (-z 0)) (fxtBarrierRHS (5 / 2) 1 2 (z 0)) else 0 := by
      dsimp [v, e₀2]; simp
    rw [hv0]
    by_cases hz : z 0 ≤ 0
    · rw [ite_eq_left hz]; exact le_max_right _ _
    · rw [ite_eq_right hz, show h z = z 0 from rfl,
        fxtBarrierRHS_of_pos (5 / 2) 1 (by norm_num) (not_le.mp hz)]
      linarith [not_le.mp hz]
  have hsol : IsGlobalForwardODESol v univ x₀ x := by
    refine ⟨rfl, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    have hd : HasDerivAt x ((if t ≤ 1 / 4 then 2 * (1 / 4 - t) else 0) • e₀2) t :=
      (hasDerivAt_quad_ramp t).smul_const e₀2
    refine hd.hasDerivWithinAt.congr_deriv ?_
    have hxt0 : x t 0 = φ t := by dsimp [x, e₀2]; simp
    have hx0_le : x t 0 ≤ 0 := by
      rw [hxt0]; dsimp [φ]
      split_ifs <;> nlinarith [sq_nonneg (1 / 4 - t)]
    have hmatch : (if t ≤ 1 / 4 then 2 * (1 / 4 - t) else 0) =
        if x t 0 ≤ 0 then
          max (2 * Real.sqrt (-x t 0)) (fxtBarrierRHS (5 / 2) 1 2 (x t 0))
        else 0 := by
      rw [ite_eq_left hx0_le, hxt0]
      by_cases ht14 : t ≤ 1 / 4
      · rw [ite_eq_left ht14]; dsimp [φ]; rw [ite_eq_left ht14]
        let y : ℝ := 1 / 4 - t
        have hy_nn : 0 ≤ y := sub_nonneg.mpr ht14
        have hy_le : y ≤ 1 / 4 := by dsimp [y]; linarith [mem_Ici.mp ht]
        have hsqrt : Real.sqrt (-(-(y ^ 2))) = y := by
          rw [neg_neg, Real.sqrt_sq hy_nn]
        rw [hsqrt]
        symm
        apply max_eq_left
        rcases hy_nn.eq_or_lt with hy0 | hy_pos
        · have ht_eq : t = 1 / 4 := by dsimp [y] at hy0; linarith
          subst ht_eq
          have hz := fxtBarrierRHS_zero (5 / 2) 1 (by norm_num : (1 : ℝ) < 2)
          norm_num [hz]
        · have hneg : -(y ^ 2) < 0 := by nlinarith
          rw [fxtBarrierRHS_of_neg (5 / 2) 1 2 hneg, neg_neg]
          have hp1 : (y ^ 2) ^ (1 + 1 / (2 : ℝ)) = y ^ 3 := by
            rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hy_nn,
              show ((2 : ℕ) : ℝ) * (1 + 1 / 2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have hp2 : (y ^ 2) ^ (1 - 1 / (2 : ℝ)) = y := by
            rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hy_nn,
              show ((2 : ℕ) : ℝ) * (1 - 1 / 2) = 1 by norm_num, Real.rpow_one]
          rw [hp1, hp2]
          nlinarith
      · rw [ite_eq_right ht14]; dsimp [φ]; rw [ite_eq_right ht14, neg_zero,
          fxtBarrierRHS_zero (5 / 2) 1 (by norm_num)]
        simp
    dsimp [v]; rw [← hmatch]
  have hhx₀_eq : h x₀ = -1 / 16 := by
    dsimp [h, proj₀]; simp [x₀, x, φ, e₀2]; norm_num
  have hhx₀_lt : h x₀ < 0 := by linarith
  have hhx₀_doa : -fxtDoaBound (5 / 4) (1 / 2) 2 ≤ h x₀ := by
    rw [fxtDoaBound_witness, hhx₀_eq]; norm_num
  refine ⟨v, h, x₀, x, fun _ ↦ proj₀.differentiableAt, hbar, hsol, hhx₀_lt, hhx₀_doa,
    fun t ht ↦ isForwardInvariantOn_fxtDoaBound_of_fxtBarrier (δ := fun _ ↦ (5 / 2 : ℝ))
      (α := 1) (μ := 2) (r_M := 5 / 4) (k := 1 / 2) zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) (fun _ _ ↦ proj₀.differentiableAt) (fun _ _ ↦ by norm_num)
      (fun z _ ↦ hbar z) x₀ hhx₀_doa x hsol t ht,
    nonneg_of_isGlobalForwardODESol_fxtBarrier_sublevel (δ := fun _ ↦ (5 / 2 : ℝ))
      (α := 1) (μ := 2) (r_M := 5 / 4) (k := 1 / 2) zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) hsol (fun _ _ ↦ proj₀.differentiableAt) hhx₀_doa
      (fun _ _ ↦ by norm_num) (fun z _ ↦ hbar z)⟩

/-- **Supercritical DoA sharpness witness on `EuclideanSpace ℝ (Fin 2)`**: whenever `0 < α`,
`1 < μ`, `1 < r_M`, and `0 < k ≤ 1`, there exists a global planar ODE trajectory starting at
`h x₀ = -1 < -ODE.fxtDoaRadius r_M k μ` that satisfies the FxT barrier inequality everywhere yet
remains in `{h < 0}` for all `t ≥ 0` and diverges in norm as `t → +∞`. -/
theorem exists_fxtBarrier_supercritical_divergence_fin_two {α μ r_M k : ℝ}
    (hα : 0 < α) (hμ : 1 < μ) (hr : 1 < r_M) (hk₀ : 0 < k) (hk₁ : k ≤ 1) :
    ∃ (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (h : EuclideanSpace ℝ (Fin 2) → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 2)) (x : ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ z, DifferentiableAt ℝ h z) ∧
      (∀ z, fxtBarrierRHS (2 * α * r_M) α μ (h z) ≤ fderiv ℝ h z (v z)) ∧
      IsGlobalForwardODESol v univ x₀ x ∧
      fxtDoaRadius r_M k μ < -h x₀ ∧
      (∀ t, 0 ≤ t → h (x t) < 0) ∧
      Tendsto (fun t ↦ ‖x t‖) atTop atTop := by
  let v : E2 → E2 := fun z ↦
    (max 0 (fxtBarrierRHS (2 * α * r_M) α μ (z 0))) • e₀2 + e₁2
  let h : E2 → ℝ := proj₀
  let x : ℝ → E2 := fun t ↦ (-1 : ℝ) • e₀2 + t • e₁2
  let x₀ : E2 := (-1 : ℝ) • e₀2
  have hfderiv : ∀ z w : E2, fderiv ℝ h z w = w 0 := fun z w ↦ by
    change fderiv ℝ (⇑proj₀) z w = proj₀ w
    rw [proj₀.hasFDerivAt.fderiv]
  have hbar : ∀ z : E2, fxtBarrierRHS (2 * α * r_M) α μ (h z) ≤ fderiv ℝ h z (v z) := fun z ↦ by
    rw [hfderiv]
    have hv0 : v z 0 = max 0 (fxtBarrierRHS (2 * α * r_M) α μ (z 0)) := by
      dsimp [v, e₀2, e₁2]; simp
    rw [hv0]
    exact le_max_right _ _
  have hsol : IsGlobalForwardODESol v univ x₀ x := by
    refine ⟨by simp [x, x₀], fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
    have hd : HasDerivAt x e₁2 t := by
      have hd0 := ((hasDerivAt_id' t).smul_const e₁2).const_add ((-1 : ℝ) • e₀2)
      change HasDerivAt x ((1 : ℝ) • e₁2) t at hd0
      simpa only [one_smul] using hd0
    refine hd.hasDerivWithinAt.congr_deriv ?_
    have hx0_neg : x t 0 = -1 := by dsimp [x, e₀2, e₁2]; simp
    have hrhs_neg : fxtBarrierRHS (2 * α * r_M) α μ (x t 0) ≤ 0 := by
      rw [hx0_neg, fxtBarrierRHS_of_neg (2 * α * r_M) α μ (by norm_num), neg_neg,
        Real.one_rpow, Real.one_rpow]
      nlinarith
    dsimp [v]
    rw [max_eq_left hrhs_neg, zero_smul, zero_add]
  have hhx₀_eq : -h x₀ = 1 := by dsimp [h, proj₀]; simp [x₀, e₀2]
  have hdoa_lt : fxtDoaRadius r_M k μ < 1 := by
    rw [fxtDoaRadius_def]
    have hkμ : k ^ μ ≤ 1 := Real.rpow_le_one hk₀.le hk₁ (zero_lt_one.trans hμ).le
    have hr_lt : r_M - Real.sqrt (r_M ^ 2 - 1) < 1 := by
      have hsq : r_M - 1 < Real.sqrt (r_M ^ 2 - 1) := Real.lt_sqrt_of_sq_lt (by nlinarith)
      linarith
    have hrμ_lt : (r_M - Real.sqrt (r_M ^ 2 - 1)) ^ μ < 1 := by
      simpa only [Real.one_rpow] using
        Real.rpow_lt_rpow (sub_sqrt_sq_sub_one_pos hr.le).le hr_lt (zero_lt_one.trans hμ)
    exact (mul_le_of_le_one_left (Real.rpow_nonneg (sub_sqrt_sq_sub_one_pos hr.le).le μ)
      hkμ).trans_lt hrμ_lt
  have hnorm_ge : ∀ t : ℝ, t ≤ ‖x t‖ := fun t ↦ by
    have h1 : |x t 1| ≤ ‖x t‖ := PiLp.norm_apply_le (x t) (1 : Fin 2)
    have hx1 : x t 1 = t := by dsimp [x, e₀2, e₁2]; simp
    rw [hx1] at h1
    exact (le_abs_self t).trans h1
  refine ⟨v, h, x₀, x, fun _ ↦ proj₀.differentiableAt, hbar, hsol, hhx₀_eq ▸ hdoa_lt,
    fun t _ ↦ by dsimp [h, proj₀]; simp [x, e₀2, e₁2],
    tendsto_atTop_mono hnorm_ge tendsto_id⟩

end Witnesses

end ODE
