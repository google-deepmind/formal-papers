module

public import PaperLib.Probability.LargeDeviations.SequentialSpeed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Data.EReal.Operations

/-!
# Continuous-Parameter Speeds, Local Ball Criteria, Inverse Contraction, and Approximations

This module extends `TauCeti.Probability` (`PaperLib.Probability.LargeDeviations.Basic` and
`PaperLib.Probability.LargeDeviations.SequentialSpeed`) with Dembo–Zeitouni Chapter 4 tools:
real-parameter inverse speed `invSpeedReal` and exact exponential/logarithmic bound conversions,
local open/closed metric-ball criteria for weak and full LDPs, the inverse contraction principle
for continuous injections into Hausdorff Borel spaces, exponentially good approximations
(`IsExpGoodApprox`, `expGoodApproxRate`) with weak and full LDP transfers, a general-speed
Borel–Cantelli FLLN (including `v k / Real.log (k + 2) → +∞`), and positive/sharpness witnesses
on `ℝ` (including escaping Dirac masses pushed forward by `Real.arctan`).

## Main declarations

- `invSpeedReal`, `invSpeedReal_def`, `invSpeedReal_of_nonpos`, `coe_invSpeedReal_of_nonneg`,
  `invSpeedReal_pos`, `invSpeedReal_pos_iff`, `invSpeedReal_eq_invSpeed`,
  `eventually_invSpeedReal_pos`, `tendsto_invSpeedReal_zero`, `invSpeedReal_mul_log_eq_of_pos`,
  `invSpeedReal_mul_log_of_pos_ne_top`, `mul_ennrealLog_le_coe_iff`, `coe_le_mul_ennrealLog_iff`,
  `mul_ennrealLog_eq_coe_real_log`, `limsup_mul_ennrealLog_le_of_eventually_le_exp`,
  `coe_le_liminf_mul_ennrealLog_of_eventually_exp_le`, `hasWeakLDP_invSpeedReal_iff`,
  `hasLDP_invSpeedReal_iff`, `isExponentiallyTight_invSpeedReal_iff_iInf_compacts_eq_bot`
- `hasWeakLDP_of_ball_bounds`, `hasWeakLDP_of_closedBall_bounds`,
  `hasLDP_of_ball_bounds_of_isExponentiallyTight`,
  `isGoodRateFunction_of_ball_bounds_of_isExponentiallyTight`
- `hasWeakLDP_of_continuous_injective_map`, `hasLDP_of_continuous_injective_map`,
  `isGoodRateFunction_comp_of_continuous_injective_map`
- `IsExpGoodApprox`, `isExpGoodApprox_def`, `isExpGoodApprox_iff_forall_lt`,
  `AreExponentiallyEquivalent.isExpGoodApprox`, `expGoodApproxRate`, `expGoodApproxRate_def`,
  `expGoodApproxRate_apply`, `lowerSemicontinuous_expGoodApproxRate`, `expGoodApproxRate_const_eq`,
  `hasWeakLDP_of_isExpGoodApprox`, `hasLDP_of_isExpGoodApprox_of_isExponentiallyTight`,
  `hasLDP_of_isExpGoodApprox_of_isGoodRateFunction`
- `summable_exp_neg_mul_of_tendsto_div_log`, `summable_measureReal_dist_ge_of_hasLDP_invSpeed`,
  `ae_tendsto_of_hasLDP_invSpeed`, `ae_tendsto_of_hasLDP_of_unique_zero_invSpeed`,
  `ae_tendsto_of_hasLDP_of_log_div_speed`
- `hasWeakLDP_dirac_invSpeedReal`, `hasLDP_dirac_invSpeedReal`,
  `hasLDP_dirac_invSpeedReal_via_arctan`, `hasLDP_map_arctan_escaping_dirac_real`,
  `isGoodRateFunction_dirac_pi_div_two`, `isExpGoodApprox_inv_nat_dirac_real`,
  `not_isExpGoodApprox_const_real`
-/

public section

open Filter Topology MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti.Probability

/-! ### Private Algebraic and Limit Helpers -/

private lemma coe_nnreal_mul_bot_of_pos' {e : ℝ≥0} (he : 0 < e) : ((e : ℝ) : EReal) * ⊥ = ⊥ :=
  EReal.mul_bot_of_pos (EReal.coe_pos.2 (NNReal.coe_pos.2 he))

private lemma limsup_mul_bot_of_eventually_pos' {ι : Type*} {l : Filter ι} {ε : ι → ℝ≥0}
    (hε : ∀ᶠ i in l, 0 < ε i) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ⊥) l = ⊥ := by
  rw [limsup_congr (hε.mono fun _ hi ↦ coe_nnreal_mul_bot_of_pos' hi), limsup_const_bot]

private lemma neg_coe_sInf_image_le_iff' {X : Type*} {I : X → ℝ≥0∞} {S : Set X} {a : EReal} :
    -(↑(sInf (I '' S)) : EReal) ≤ a ↔ ∀ x ∈ S, -(I x : EReal) ≤ a := by
  rw [EReal.neg_le, sInf_image, EReal.coe_ennreal_iInf]
  simp_rw [EReal.coe_ennreal_iInf, le_iInf_iff, EReal.neg_le]

private lemma ofReal_neg_lt_of_neg_lt' {r : ℝ} (hr0 : 0 ≤ -r) {b : ℝ≥0∞}
    (h : -(b : EReal) < (r : EReal)) : ENNReal.ofReal (-r) < b := by
  rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hr0,
    EReal.coe_neg]
  simpa using EReal.neg_lt_neg_iff.2 h

private lemma neg_coe_ennreal_le_of_ofReal_neg_le' {z : ℝ} {b : ℝ≥0∞}
    (h : ENNReal.ofReal (-z) ≤ b) : -(b : EReal) ≤ (z : EReal) :=
  EReal.neg_le_of_neg_le
    (EReal.toENNReal_le_iff.1 (by rwa [← EReal.coe_neg, EReal.real_coe_toENNReal]))

private lemma liminf_mul_log_mono_set' {ι X : Type*} [MeasurableSpace X] {l : Filter ι}
    {ε : ι → ℝ≥0} {μ : ι → Measure X} {A B : Set X} (hAB : A ⊆ B) :
    liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i A)) l ≤
      liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i B)) l :=
  liminf_le_liminf (Eventually.of_forall fun i ↦
    mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hAB))
      (EReal.coe_nonneg.2 (ε i).val_nonneg))

private lemma limsup_mul_log_mono_set' {ι X : Type*} [MeasurableSpace X] {l : Filter ι}
    {ε : ι → ℝ≥0} {μ : ι → Measure X} {A B : Set X} (hAB : A ⊆ B) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i A)) l ≤
      limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i B)) l :=
  limsup_le_limsup (Eventually.of_forall fun i ↦
    mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hAB))
      (EReal.coe_nonneg.2 (ε i).val_nonneg))

private lemma limsup_mul_log_le_of_le_add {ι : Type*} {l : Filter ι} {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) {u v w : ι → ℝ≥0∞} (hle : ∀ i, u i ≤ v i + w i) {a : EReal}
    (hv : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (v i)) l ≤ a)
    (hw : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (w i)) l ≤ a) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (u i)) l ≤ a :=
  ((limsup_le_limsup (Eventually.of_forall fun i ↦
    mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hle i))
      (EReal.coe_nonneg.2 (ε i).val_nonneg))).trans_eq (limsup_mul_log_add hε _ _)).trans
          (max_le hv hw)

private lemma le_liminf_mul_log_of_le_add {ι : Type*} {l : Filter ι} {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) {u v w : ι → ℝ≥0∞} (hle : ∀ᶠ i in l, u i ≤ v i + w i) {z : ℝ}
    (hu : (z : EReal) < liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (u i)) l)
    (hw : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (w i)) l < (z : EReal)) :
    (z : EReal) ≤ liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (v i)) l := by
  obtain ⟨z', hz_z', hz'_u⟩ := EReal.exists_between_coe_real hu
  have hc : Tendsto (fun i ↦ (ε i : ℝ) * Real.log 2) l (𝓝 0) := by
    simpa using (NNReal.tendsto_coe.2 hε).mul_const (Real.log 2)
  have hev_c : ∀ᶠ i in l, (ε i : ℝ) * Real.log 2 < (z' - z) / 2 :=
    (tendsto_order.1 hc).2 _ (by linarith [EReal.coe_lt_coe_iff.1 hz_z'])
  refine le_liminf_of_le (h := ?_)
  filter_upwards [hle, eventually_lt_of_lt_liminf hz'_u, hev_c,
    eventually_lt_of_limsup_lt hw] with i hi_le hi_u hi_c hi_w
  set c_i : ℝ := (ε i : ℝ) * Real.log 2
  set dv : EReal := ((ε i : ℝ) : EReal) * ENNReal.log (v i)
  set dw : EReal := ((ε i : ℝ) : EReal) * ENNReal.log (w i)
  have hlt_max : (z' : EReal) < (c_i : EReal) + max dv dw :=
    lt_of_lt_of_le hi_u ((mul_le_mul_of_nonneg_left (ENNReal.log_monotone hi_le)
      (EReal.coe_nonneg.2 (ε i).val_nonneg)).trans (mul_log_add_le_coe_add_max _ _ _))
  have hgood : (c_i : EReal) + (z : EReal) < (z' : EReal) := by
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith [EReal.coe_lt_coe_iff.1 hz_z']
  rcases le_total dv dw with hvw | hwv
  · rw [max_eq_right hvw] at hlt_max
    exact absurd (lt_of_lt_of_le hlt_max (add_le_add le_rfl hi_w.le)) (not_lt_of_ge hgood.le)
  · rw [max_eq_left hwv] at hlt_max
    exact le_of_not_gt fun hcontr ↦
      not_le_of_gt (lt_trans hgood hlt_max) (add_le_add le_rfl hcontr.le)

private lemma map_ball_le_map_closedBall_add {Ω X : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] {P : Measure Ω}
    {Y Z : Ω → X} (hY : Measurable Y) (hZ : Measurable Z) (x : X) (δ : ℝ) :
    (P.map Y) (Metric.ball x δ) ≤
      (P.map Z) (Metric.closedBall x (2 * δ)) + P {ω | δ < dist (Y ω) (Z ω)} := by
  rw [Measure.map_apply hY Metric.isOpen_ball.measurableSet,
    Measure.map_apply hZ Metric.isClosed_closedBall.measurableSet]
  refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  by_cases hd : δ < dist (Y ω) (Z ω)
  · exact Or.inr hd
  · refine Or.inl ?_
    simp only [mem_preimage, Metric.mem_ball, Metric.mem_closedBall] at hω ⊢
    have htri := dist_triangle (Z ω) (Y ω) x
    rw [dist_comm (Z ω) (Y ω)] at htri
    linarith [not_lt.1 hd]

/-! ### Real-Parameter Inverse Speed and Logarithmic Conversions -/

section RealSpeed

variable {ι X : Type*}

/-- Canonical `ℝ≥0`-valued inverse speed `(Real.toNNReal v)⁻¹` for a continuous real parameter
`v : ℝ` (typically `v → +∞`). -/
noncomputable def invSpeedReal (v : ℝ) : ℝ≥0 := (Real.toNNReal v)⁻¹

/-- Definitional expansion of `invSpeedReal`. -/
theorem invSpeedReal_def (v : ℝ) : invSpeedReal v = (Real.toNNReal v)⁻¹ := (rfl)

@[simp]
theorem invSpeedReal_of_nonpos {v : ℝ} (hv : v ≤ 0) : invSpeedReal v = 0 := by
  simp [invSpeedReal, Real.toNNReal_of_nonpos hv]

@[simp]
theorem coe_invSpeedReal_of_nonneg {v : ℝ} (hv : 0 ≤ v) : (invSpeedReal v : ℝ) = v⁻¹ := by
  rw [invSpeedReal, NNReal.coe_inv, Real.coe_toNNReal _ hv]

/-- `invSpeedReal v` is strictly positive whenever `0 < v`. -/
theorem invSpeedReal_pos {v : ℝ} (hv : 0 < v) : 0 < invSpeedReal v :=
  inv_pos.2 (Real.toNNReal_pos.2 hv)

@[simp]
theorem invSpeedReal_pos_iff {v : ℝ} : 0 < invSpeedReal v ↔ 0 < v := by
  simp [invSpeedReal]

/-- Compatibility with sequential `invSpeed`: `invSpeedReal (a n) = invSpeed a n`. -/
theorem invSpeedReal_eq_invSpeed (a : ℕ → ℝ) (n : ℕ) : invSpeedReal (a n) = invSpeed a n := by
  rw [invSpeedReal, invSpeed_def, Real.toNNReal_inv]

/-- `invSpeedReal v` is eventually strictly positive as `v → +∞`. -/
theorem eventually_invSpeedReal_pos : ∀ᶠ v : ℝ in atTop, 0 < invSpeedReal v :=
  (eventually_gt_atTop 0).mono fun _ hv ↦ invSpeedReal_pos hv

/-- `invSpeedReal v → 0` in `ℝ≥0` as `v → +∞`. -/
theorem tendsto_invSpeedReal_zero : Tendsto invSpeedReal atTop (𝓝 0) := by
  have hEq : invSpeedReal = fun v : ℝ ↦ Real.toNNReal v⁻¹ :=
    funext fun v ↦ by rw [invSpeedReal, Real.toNNReal_inv]
  rw [hEq, ← Real.toNNReal_zero]
  exact tendsto_real_toNNReal tendsto_inv_atTop_zero

/-- For `0 < v`, multiplying `ENNReal.log p` by `invSpeedReal v` agrees with `v⁻¹ * log p`. -/
theorem invSpeedReal_mul_log_eq_of_pos {v : ℝ} (hv : 0 < v) (p : ℝ≥0∞) :
    ((invSpeedReal v : ℝ) : EReal) * ENNReal.log p = ((v⁻¹ : ℝ) : EReal) * ENNReal.log p := by
  rw [coe_invSpeedReal_of_nonneg hv.le]

/-- For `0 < v` and finite positive `p : ℝ≥0∞`, `invSpeedReal v * ENNReal.log p` equals
`(v⁻¹ * Real.log p.toReal : EReal)`. -/
theorem invSpeedReal_mul_log_of_pos_ne_top {v : ℝ} (hv : 0 < v) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) :
    ((invSpeedReal v : ℝ) : EReal) * ENNReal.log p = ((v⁻¹ * Real.log p.toReal : ℝ) : EReal) := by
  rw [coe_invSpeedReal_of_nonneg hv.le, ENNReal.log_pos_real hp0 hp_top, ← EReal.coe_mul]

/-- Exact equivalence between an upper bound on `e * ENNReal.log p` (`e > 0`) and an exponential
upper bound on `p : ℝ≥0∞` (valid at `p = 0` and `p = ∞`). -/
theorem mul_ennrealLog_le_coe_iff {e : ℝ≥0} (he : 0 < e) {p : ℝ≥0∞} {r : ℝ} :
    ((e : ℝ) : EReal) * ENNReal.log p ≤ (r : EReal) ↔
      p ≤ ENNReal.ofReal (Real.exp (r / (e : ℝ))) := by
  have heR : (0 : ℝ) < (e : ℝ) := NNReal.coe_pos.2 he
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [coe_nnreal_mul_bot_of_pos' he]
  · rcases eq_or_ne p ∞ with rfl | hptop
    · simp [EReal.mul_top_of_pos (EReal.coe_pos.2 heR)]
    · rw [ENNReal.log_pos_real hp0 hptop, ← EReal.coe_mul, EReal.coe_le_coe_iff,
        ← le_div_iff₀' heR, Real.log_le_iff_le_exp (ENNReal.toReal_pos hp0 hptop),
        ENNReal.le_ofReal_iff_toReal_le hptop (Real.exp_nonneg _)]

/-- Exact equivalence between a lower bound on `e * ENNReal.log p` (`e > 0`) and an exponential
lower bound on `p : ℝ≥0∞` (valid at `p = 0` and `p = ∞`). -/
theorem coe_le_mul_ennrealLog_iff {e : ℝ≥0} (he : 0 < e) {p : ℝ≥0∞} {r : ℝ} :
    (r : EReal) ≤ ((e : ℝ) : EReal) * ENNReal.log p ↔
      ENNReal.ofReal (Real.exp (r / (e : ℝ))) ≤ p := by
  have heR : (0 : ℝ) < (e : ℝ) := NNReal.coe_pos.2 he
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [coe_nnreal_mul_bot_of_pos' he,
      ENNReal.ofReal_eq_zero.not.2 (not_le_of_gt (Real.exp_pos _))]
  · rcases eq_or_ne p ∞ with rfl | hptop
    · simp [EReal.mul_top_of_pos (EReal.coe_pos.2 heR)]
    · rw [ENNReal.log_pos_real hp0 hptop, ← EReal.coe_mul, EReal.coe_le_coe_iff,
        ← div_le_iff₀' heR, Real.le_log_iff_exp_le (ENNReal.toReal_pos hp0 hptop),
        ENNReal.ofReal_le_iff_le_toReal hptop]

/-- For finite positive `p : ℝ≥0∞`, `e * ENNReal.log p` equals `((e : ℝ) * Real.log p.toReal)`. -/
theorem mul_ennrealLog_eq_coe_real_log (e : ℝ≥0) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) :
    ((e : ℝ) : EReal) * ENNReal.log p = (((e : ℝ) * Real.log p.toReal : ℝ) : EReal) := by
  rw [ENNReal.log_pos_real hp0 hp_top, ← EReal.coe_mul]

/-- Eventual exponential upper bounds `p i ≤ exp (r / ε i)` imply `limsup (ε i * log (p i)) ≤ r`. -/
theorem limsup_mul_ennrealLog_le_of_eventually_le_exp {l : Filter ι} {ε : ι → ℝ≥0}
    (hε_pos : ∀ᶠ i in l, 0 < ε i) {p : ι → ℝ≥0∞} {r : ℝ}
    (h : ∀ᶠ i in l, p i ≤ ENNReal.ofReal (Real.exp (r / (ε i : ℝ)))) :
    limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (p i)) l ≤ (r : EReal) :=
  limsup_le_of_le (h := hε_pos.and h |>.mono fun _ ⟨hi, hpi⟩ ↦ (mul_ennrealLog_le_coe_iff hi).2 hpi)

/-- Eventual exponential lower bounds `exp (r / ε i) ≤ p i` imply `r ≤ liminf (ε i * log (p i))`. -/
theorem coe_le_liminf_mul_ennrealLog_of_eventually_exp_le {l : Filter ι} {ε : ι → ℝ≥0}
    (hε_pos : ∀ᶠ i in l, 0 < ε i) {p : ι → ℝ≥0∞} {r : ℝ}
    (h : ∀ᶠ i in l, ENNReal.ofReal (Real.exp (r / (ε i : ℝ))) ≤ p i) :
    (r : EReal) ≤ liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (p i)) l :=
  le_liminf_of_le (h := hε_pos.and h |>.mono fun _ ⟨hi, hpi⟩ ↦ (coe_le_mul_ennrealLog_iff hi).2 hpi)

private lemma liminf_invSpeedReal_eq [MeasurableSpace X] (μ : ℝ → Measure X) (S : Set X) :
    liminf (fun v : ℝ ↦ ((invSpeedReal v : ℝ) : EReal) * ENNReal.log (μ v S)) atTop =
      liminf (fun v : ℝ ↦ ((v⁻¹ : ℝ) : EReal) * ENNReal.log (μ v S)) atTop :=
  liminf_congr ((eventually_gt_atTop 0).mono fun _ hv ↦ invSpeedReal_mul_log_eq_of_pos hv _)

private lemma limsup_invSpeedReal_eq [MeasurableSpace X] (μ : ℝ → Measure X) (S : Set X) :
    limsup (fun v : ℝ ↦ ((invSpeedReal v : ℝ) : EReal) * ENNReal.log (μ v S)) atTop =
      limsup (fun v : ℝ ↦ ((v⁻¹ : ℝ) : EReal) * ENNReal.log (μ v S)) atTop :=
  limsup_congr ((eventually_gt_atTop 0).mono fun _ hv ↦ invSpeedReal_mul_log_eq_of_pos hv _)

/-- Continuous-parameter bridge for `HasWeakLDP` at speed `invSpeedReal` along `atTop`. -/
theorem hasWeakLDP_invSpeedReal_iff [TopologicalSpace X] [MeasurableSpace X]
    {μ : ℝ → Measure X} {I : X → ℝ≥0∞} :
    HasWeakLDP atTop invSpeedReal μ I ↔ LowerSemicontinuous I ∧
      (∀ G : Set X, IsOpen G →
        -(↑(sInf (I '' G)) : EReal) ≤
          liminf (fun v : ℝ ↦ ((v⁻¹ : ℝ) : EReal) * ENNReal.log (μ v G)) atTop) ∧
      (∀ K : Set X, IsCompact K →
        limsup (fun v : ℝ ↦ ((v⁻¹ : ℝ) : EReal) * ENNReal.log (μ v K)) atTop ≤
          -(↑(sInf (I '' K)) : EReal)) := by
  simp_rw [hasWeakLDP_iff, liminf_invSpeedReal_eq, limsup_invSpeedReal_eq]

/-- Continuous-parameter bridge for `HasLDP` at speed `invSpeedReal` along `atTop`. -/
theorem hasLDP_invSpeedReal_iff [TopologicalSpace X] [MeasurableSpace X]
    {μ : ℝ → Measure X} {I : X → ℝ≥0∞} :
    HasLDP atTop invSpeedReal μ I ↔ LowerSemicontinuous I ∧
      (∀ G : Set X, IsOpen G →
        -(↑(sInf (I '' G)) : EReal) ≤
          liminf (fun v : ℝ ↦ ((v⁻¹ : ℝ) : EReal) * ENNReal.log (μ v G)) atTop) ∧
      (∀ F : Set X, IsClosed F →
        limsup (fun v : ℝ ↦ ((v⁻¹ : ℝ) : EReal) * ENNReal.log (μ v F)) atTop ≤
          -(↑(sInf (I '' F)) : EReal)) := by
  simp_rw [hasLDP_iff_sInf_image, liminf_invSpeedReal_eq, limsup_invSpeedReal_eq]

/-- Continuous-parameter characterization of exponential tightness via `invSpeedReal`. -/
theorem isExponentiallyTight_invSpeedReal_iff_iInf_compacts_eq_bot [TopologicalSpace X]
    [MeasurableSpace X] {μ : ℝ → Measure X} :
    IsExponentiallyTight atTop invSpeedReal μ ↔
      (⨅ K : Compacts X,
        limsup (fun v : ℝ ↦ ((v⁻¹ : ℝ) : EReal) * ENNReal.log (μ v (K : Set X)ᶜ)) atTop) = ⊥ := by
  simp_rw [isExponentiallyTight_iff_iInf_compacts_eq_bot, limsup_invSpeedReal_eq]

end RealSpeed

/-! ### Local Ball Criteria for Weak and Full LDPs -/

section LocalBallCriterion

variable {ι X : Type*} [MeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure X}
  {I : X → ℝ≥0∞}

/-- **Local ball criterion for a weak large deviation principle.** On a pseudometric measurable
space `X`, if `ε → 0` and `ε > 0` eventually along `l`, `I : X → ℝ≥0∞` is lower semicontinuous,
and every point `x : X` satisfies the open-ball lower bound and infimal open-ball upper bound, then
`μ` satisfies `HasWeakLDP l ε μ I`. -/
theorem hasWeakLDP_of_ball_bounds [PseudoMetricSpace X]
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i) (hI : LowerSemicontinuous I)
    (hlow : ∀ x : X, ∀ δ : ℝ, 0 < δ →
      -(I x : EReal) ≤
        liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.ball x δ))) l)
    (hub : ∀ x : X,
      (⨅ (δ : ℝ) (_ : 0 < δ),
        limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.ball x δ))) l) ≤
        -(I x : EReal)) :
    HasWeakLDP l ε μ I where
  lowerSemicontinuous := hI
  lower_bound G hG := by
    rw [neg_coe_sInf_image_le_iff']
    intro x hxG
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.1 hG x hxG
    exact (hlow x δ hδ_pos).trans (liminf_mul_log_mono_set' hball)
  upper_bound K hK := by
    classical
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp only [measure_empty, ENNReal.log_zero, limsup_mul_bot_of_eventually_pos' hε_pos]
      exact bot_le
    refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
    have hcover : ∀ x : K, ∃ δ : ℝ, 0 < δ ∧
        limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.ball (x : X) δ))) l ≤
          (z : EReal) := fun x ↦ by
      have hxlt : (⨅ (δ : ℝ) (_ : 0 < δ),
          limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.ball (x : X) δ))) l) <
            (z : EReal) :=
        lt_of_le_of_lt ((hub x).trans (EReal.neg_le_neg_iff.2
          (EReal.coe_ennreal_le_coe_ennreal_iff.2 (sInf_le (mem_image_of_mem I x.property))))) hz
      simp only [iInf_lt_iff, exists_prop] at hxlt
      obtain ⟨δ, hδ_pos, hδ_lt⟩ := hxlt
      exact ⟨δ, hδ_pos, hδ_lt.le⟩
    choose δ hδ_pos hδ_lim using hcover
    obtain ⟨s, hscover⟩ := hK.elim_finite_subcover (fun x : K ↦ Metric.ball (x : X) (δ x))
      (fun _ ↦ Metric.isOpen_ball)
      (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hδ_pos ⟨x, hx⟩)⟩)
    have hsne : s.Nonempty := by
      obtain ⟨x, hx⟩ := hKne; obtain ⟨y, hy⟩ := mem_iUnion₂.1 (hscover hx); exact ⟨y, hy.1⟩
    exact ((limsup_mul_log_mono_set' hscover).trans_eq
      (limsup_mul_log_measure_biUnion_finset_of_nonempty hε μ hsne
        (fun x : K ↦ Metric.ball (x : X) (δ x)))).trans (Finset.sup_le fun x _ ↦ hδ_lim x)

/-- Closed-ball upper-bound variant of `hasWeakLDP_of_ball_bounds`. -/
theorem hasWeakLDP_of_closedBall_bounds [PseudoMetricSpace X]
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i) (hI : LowerSemicontinuous I)
    (hlow : ∀ x : X, ∀ δ : ℝ, 0 < δ →
      -(I x : EReal) ≤
        liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.ball x δ))) l)
    (hub : ∀ x : X,
      (⨅ (δ : ℝ) (_ : 0 < δ),
        limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.closedBall x δ))) l) ≤
        -(I x : EReal)) :
    HasWeakLDP l ε μ I :=
  hasWeakLDP_of_ball_bounds hε hε_pos hI hlow fun x ↦
    (iInf₂_mono fun _ _ ↦ limsup_mul_log_mono_set' Metric.ball_subset_closedBall).trans (hub x)

/-- **Local ball criterion plus exponential tightness implies a full LDP.** -/
theorem hasLDP_of_ball_bounds_of_isExponentiallyTight [PseudoMetricSpace X]
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i) (hI : LowerSemicontinuous I)
    (ht : IsExponentiallyTight l ε μ)
    (hlow : ∀ x : X, ∀ δ : ℝ, 0 < δ →
      -(I x : EReal) ≤
        liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.ball x δ))) l)
    (hub : ∀ x : X,
      (⨅ (δ : ℝ) (_ : 0 < δ),
        limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.ball x δ))) l) ≤
        -(I x : EReal)) :
    HasLDP l ε μ I :=
  (hasWeakLDP_of_ball_bounds hε hε_pos hI hlow hub).hasLDP_of_isExponentiallyTight hε ht

/-- On a metric space along a nontrivial filter, local ball bounds together with exponential
tightness force the rate function `I` to be a good rate function. -/
theorem isGoodRateFunction_of_ball_bounds_of_isExponentiallyTight [MetricSpace X] [l.NeBot]
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    (hI : LowerSemicontinuous I) (ht : IsExponentiallyTight l ε μ)
    (hlow : ∀ x : X, ∀ δ : ℝ, 0 < δ →
      -(I x : EReal) ≤
        liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.ball x δ))) l)
    (hub : ∀ x : X,
      (⨅ (δ : ℝ) (_ : 0 < δ),
        limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (Metric.ball x δ))) l) ≤
        -(I x : EReal)) :
    IsGoodRateFunction I :=
  (hasWeakLDP_of_ball_bounds hε hε_pos hI hlow hub).isGoodRateFunction_of_isExponentiallyTight ht

end LocalBallCriterion

/-! ### Inverse Contraction Principle -/

section InverseContraction

variable {ι X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure X} {f : X → Y} {I' : Y → ℝ≥0∞}

/-- **Weak inverse contraction principle.** If `f : X → Y` is continuous and injective into a
Hausdorff Borel space `Y`, `ε → 0`, `μ` is exponentially tight on `X`, and `(μ i).map f` satisfies
`HasWeakLDP l ε _ I'`, then `μ` satisfies `HasWeakLDP l ε μ (I' ∘ f)`. -/
theorem hasWeakLDP_of_continuous_injective_map (hε : Tendsto ε l (𝓝 0)) (hf : Continuous f)
    (hinj : Function.Injective f) (ht : IsExponentiallyTight l ε μ)
    (hmap : HasWeakLDP l ε (fun i ↦ (μ i).map f) I') :
    HasWeakLDP l ε μ (I' ∘ f) where
  lowerSemicontinuous := hmap.lowerSemicontinuous.comp hf
  lower_bound G hG := by
    rw [neg_coe_sInf_image_le_iff']
    intro x hxG
    rcases eq_top_or_lt_top (I' (f x)) with hx_top | _
    · simp [hx_top]
    refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz ↦ ?_
    obtain ⟨K, hK, hKc⟩ := isExponentiallyTight_iff_forall_real.1 ht (-z)
    set U : Set Y := (f '' (K \ G))ᶜ
    have hU_open : IsOpen U := ((hK.diff hG).image hf).isClosed.isOpen_compl
    have hfxU : f x ∈ U := fun ⟨y, ⟨_, hyG⟩, hyEq⟩ ↦ hyG (hinj hyEq ▸ hxG)
    have hpre_sub : f ⁻¹' U ⊆ G ∪ Kᶜ := fun y hy ↦ by
      by_cases hyG : y ∈ G
      · exact Or.inl hyG
      · exact Or.inr fun hyK ↦ hy ⟨y, ⟨hyK, hyG⟩, rfl⟩
    have hmeas : ∀ i, ((μ i).map f) U ≤ μ i G + μ i Kᶜ := fun i ↦ by
      rw [Measure.map_apply hf.measurable hU_open.measurableSet]
      exact (measure_mono hpre_sub).trans (measure_union_le G Kᶜ)
    have hu : (z : EReal) <
        liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (((μ i).map f) U)) l :=
      lt_of_lt_of_le hz ((EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2
        (sInf_le (mem_image_of_mem I' hfxU)))).trans (hmap.lower_bound U hU_open))
    exact le_liminf_mul_log_of_le_add hε (Eventually.of_forall hmeas) hu (by simpa using hKc)
  upper_bound K hK := by
    have hKf : IsCompact (f '' K) := hK.image hf
    have hmeas : ∀ i, μ i K ≤ ((μ i).map f) (f '' K) := fun i ↦ by
      rw [Measure.map_apply hf.measurable hKf.isClosed.measurableSet]
      exact measure_mono (subset_preimage_image f K)
    have hlim : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i K)) l ≤
        limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (((μ i).map f) (f '' K))) l :=
      limsup_le_limsup (Eventually.of_forall fun i ↦
        mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hmeas i)) (EReal.coe_nonneg.2
            (ε i).val_nonneg))
    exact hlim.trans ((hmap.upper_bound (f '' K) hKf).trans_eq (by rw [image_comp]))

/-- **Inverse contraction principle.** If `f : X → Y` is continuous and injective into a Hausdorff
Borel space `Y`, `ε → 0`, `μ` is exponentially tight on `X`, and `(μ i).map f` satisfies
`HasLDP l ε _ I'`, then `μ` satisfies the full `HasLDP l ε μ (I' ∘ f)`. -/
theorem hasLDP_of_continuous_injective_map (hε : Tendsto ε l (𝓝 0)) (hf : Continuous f)
    (hinj : Function.Injective f) (ht : IsExponentiallyTight l ε μ)
    (hmap : HasLDP l ε (fun i ↦ (μ i).map f) I') :
    HasLDP l ε μ (I' ∘ f) :=
  (hasWeakLDP_of_continuous_injective_map hε hf hinj ht
    hmap.hasWeakLDP).hasLDP_of_isExponentiallyTight hε ht

/-- **Goodness of the pulled-back rate function in the inverse contraction principle.** When `X` is
Hausdorff and `l` is nontrivial, `I' ∘ f` is a good rate function on `X`. -/
theorem isGoodRateFunction_comp_of_continuous_injective_map [T2Space X] [l.NeBot]
    (hε : Tendsto ε l (𝓝 0)) (hf : Continuous f) (hinj : Function.Injective f)
    (ht : IsExponentiallyTight l ε μ) (hmap : HasLDP l ε (fun i ↦ (μ i).map f) I') :
    IsGoodRateFunction (I' ∘ f) :=
  (hasWeakLDP_of_continuous_injective_map hε hf hinj ht
    hmap.hasWeakLDP).isGoodRateFunction_of_isExponentiallyTight ht

end InverseContraction

/-! ### Exponentially Good Approximations -/

section ExpGoodApprox

variable {ι X : Type*}

/-- A sequence `Z : ℕ → ∀ i, Ω i → X` consists of *exponentially good approximations* of
`Y : ∀ i, Ω i → X` along `l` at speed `ε` under `P` if for every `δ > 0`,
`limsup_{i → l} ε i * log (P i {ω | δ < dist (Y i ω) (Z m i ω)}) → ⊥` as `m → ∞`. -/
def IsExpGoodApprox [PseudoMetricSpace X] (l : Filter ι) (ε : ι → ℝ≥0)
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] (P : ∀ i, Measure (Ω i))
    (Y : ∀ i, Ω i → X) (Z : ℕ → ∀ i, Ω i → X) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    Tendsto (fun m : ℕ ↦
      limsup (fun i ↦
        ((ε i : ℝ) : EReal) * ENNReal.log (P i {ω | δ < dist (Y i ω) (Z m i ω)})) l)
      atTop (𝓝 ⊥)

/-- Definitional expansion of `IsExpGoodApprox`. -/
theorem isExpGoodApprox_def [PseudoMetricSpace X] (l : Filter ι) (ε : ι → ℝ≥0)
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] (P : ∀ i, Measure (Ω i))
    (Y : ∀ i, Ω i → X) (Z : ℕ → ∀ i, Ω i → X) :
    IsExpGoodApprox l ε P Y Z ↔
      ∀ δ : ℝ, 0 < δ →
        Tendsto (fun m : ℕ ↦
          limsup (fun i ↦
            ((ε i : ℝ) : EReal) * ENNReal.log (P i {ω | δ < dist (Y i ω) (Z m i ω)})) l)
          atTop (𝓝 ⊥) :=
  Iff.rfl

/-- Threshold characterization of `IsExpGoodApprox`. -/
theorem isExpGoodApprox_iff_forall_lt [PseudoMetricSpace X] {l : Filter ι} {ε : ι → ℝ≥0}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    {Y : ∀ i, Ω i → X} {Z : ℕ → ∀ i, Ω i → X} :
    IsExpGoodApprox l ε P Y Z ↔
      ∀ δ : ℝ, 0 < δ → ∀ z : ℝ, ∀ᶠ m : ℕ in atTop,
        limsup (fun i ↦
          ((ε i : ℝ) : EReal) * ENNReal.log (P i {ω | δ < dist (Y i ω) (Z m i ω)})) l <
          (z : EReal) := by
  refine forall₂_congr fun δ _ ↦ ?_
  rw [tendsto_order]
  refine ⟨fun ⟨_, hgt⟩ z ↦ hgt (z : EReal) (EReal.bot_lt_coe z), fun h ↦
    ⟨fun a ha ↦ absurd ha not_lt_bot, fun a ha ↦ ?_⟩⟩
  obtain ⟨z, _, hza⟩ := EReal.exists_between_coe_real ha
  exact (h z).mono fun _ hm ↦ hm.trans hza

/-- Every exponentially equivalent family `W` forms a constant exponentially good approximation. -/
theorem AreExponentiallyEquivalent.isExpGoodApprox [PseudoMetricSpace X] {l : Filter ι}
    {ε : ι → ℝ≥0} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    {Y W : ∀ i, Ω i → X} (h : AreExponentiallyEquivalent l ε P Y W) :
    IsExpGoodApprox l ε P Y (fun _ ↦ W) := fun δ hδ ↦ by
  simp_rw [(areExponentiallyEquivalent_def l ε P Y W).1 h δ hδ]
  exact tendsto_const_nhds

/-- Limiting rate functional associated to a sequence of rate functions `I : ℕ → X → ℝ≥0∞` on a
pseudometric space: `x ↦ ⨆ δ > 0, liminf_{m → ∞} ⨅ y ∈ ball x δ, I m y`. -/
noncomputable def expGoodApproxRate [PseudoMetricSpace X] (I : ℕ → X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ⨆ (δ : ℝ) (_ : 0 < δ), liminf (fun m : ℕ ↦ ⨅ y ∈ Metric.ball x δ, I m y) atTop

/-- Definitional expansion of `expGoodApproxRate`. -/
theorem expGoodApproxRate_def [PseudoMetricSpace X] (I : ℕ → X → ℝ≥0∞) :
    expGoodApproxRate I =
      fun x ↦ ⨆ (δ : ℝ) (_ : 0 < δ), liminf (fun m : ℕ ↦ ⨅ y ∈ Metric.ball x δ, I m y) atTop :=
  (rfl)

/-- Pointwise evaluation of `expGoodApproxRate`. -/
theorem expGoodApproxRate_apply [PseudoMetricSpace X] (I : ℕ → X → ℝ≥0∞) (x : X) :
    expGoodApproxRate I x =
      ⨆ (δ : ℝ) (_ : 0 < δ), liminf (fun m : ℕ ↦ ⨅ y ∈ Metric.ball x δ, I m y) atTop :=
  (rfl)

/-- `expGoodApproxRate I` is unconditionally lower semicontinuous on any pseudometric space. -/
theorem lowerSemicontinuous_expGoodApproxRate [PseudoMetricSpace X] (I : ℕ → X → ℝ≥0∞) :
    LowerSemicontinuous (expGoodApproxRate I) := by
  intro x a ha
  rw [expGoodApproxRate_apply] at ha
  simp only [lt_iSup_iff, exists_prop] at ha
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := ha
  refine Metric.eventually_nhds_iff.2 ⟨δ / 2, half_pos hδ_pos, fun y hy ↦ ?_⟩
  have hsub : Metric.ball y (δ / 2) ⊆ Metric.ball x δ := fun w hw ↦ by
    simp only [Metric.mem_ball] at hw hy ⊢; linarith [dist_triangle w y x]
  exact hδ_lt.trans_le ((liminf_le_liminf (Eventually.of_forall fun _ ↦
    biInf_mono hsub)).trans (le_iSup₂_of_le (δ / 2) (half_pos hδ_pos) le_rfl))

/-- For a constant sequence of lower semicontinuous functions, `expGoodApproxRate` recovers `I`. -/
theorem expGoodApproxRate_const_eq [PseudoMetricSpace X] {I : X → ℝ≥0∞}
    (hI : LowerSemicontinuous I) :
    expGoodApproxRate (fun _ ↦ I) = I := by
  ext x; rw [expGoodApproxRate_apply]; simp_rw [liminf_const]
  refine le_antisymm (iSup₂_le fun δ hδ ↦ biInf_le I (Metric.mem_ball_self hδ))
    (le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.1 (hI.isOpen_preimage a) x ha
  exact le_iSup₂_of_le δ hδ_pos (le_iInf₂ fun y hy ↦ (hδ_sub hy).le)

variable [MeasurableSpace X] {l : Filter ι} {ε : ι → ℝ≥0} {Ω : ι → Type*}
  [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {Y : ∀ i, Ω i → X} {Z : ℕ → ∀ i, Ω i → X} {I : ℕ → X → ℝ≥0∞}

/-- **Weak LDP from exponentially good approximations.** If `Z m` are exponentially good
approximations of `Y` along `l` at speed `ε` (`ε → 0`, `ε > 0` eventually) and each
`(P i).map (Z m i)` satisfies `HasLDP l ε _ (I m)`, then `(P i).map (Y i)` satisfies `HasWeakLDP`
with rate `expGoodApproxRate I`. -/
theorem hasWeakLDP_of_isExpGoodApprox [PseudoMetricSpace X] [BorelSpace X]
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    (hY : ∀ i, Measurable (Y i)) (hZ : ∀ m i, Measurable (Z m i))
    (hgood : IsExpGoodApprox l ε P Y Z)
    (hLDP : ∀ m, HasLDP l ε (fun i ↦ (P i).map (Z m i)) (I m)) :
    HasWeakLDP l ε (fun i ↦ (P i).map (Y i)) (expGoodApproxRate I) := by
  refine hasWeakLDP_of_ball_bounds hε hε_pos (lowerSemicontinuous_expGoodApproxRate I)
    (fun x δ hδ ↦ ?_) (fun x ↦ ?_)
  · rcases eq_top_or_lt_top (expGoodApproxRate I x) with hx_top | _
    · simp [hx_top]
    refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz ↦ ?_
    have hz_neg : z < 0 := EReal.coe_lt_coe_iff.1 (hz.trans_le (by simp [EReal.coe_ennreal_nonneg]))
    have hlt_ofReal : expGoodApproxRate I x < ENNReal.ofReal (-z) := by
      rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal,
        max_eq_left (by linarith : 0 ≤ -z), EReal.coe_neg]
      exact EReal.neg_lt_neg_iff.1 (by simpa using hz)
    let r : ℝ := δ / 2
    have hr : 0 < r := half_pos hδ
    have hfreq : ∃ᶠ m : ℕ in atTop, (⨅ y ∈ Metric.ball x r, I m y) < ENNReal.ofReal (-z) :=
      frequently_lt_of_liminf_lt (u := fun m : ℕ ↦ ⨅ y ∈ Metric.ball x r, I m y)
        (by isBoundedDefault) (lt_of_le_of_lt (le_iSup₂_of_le r hr le_rfl) hlt_ofReal)
    obtain ⟨m, hm_inf, hm_good⟩ :=
      (hfreq.and_eventually (isExpGoodApprox_iff_forall_lt.1 hgood r hr z)).exists
    have hmeas : ∀ i, ((P i).map (Z m i)) (Metric.ball x r) ≤
        ((P i).map (Y i)) (Metric.ball x δ) + P i {ω | r < dist (Y i ω) (Z m i ω)} := fun i ↦ by
      rw [Measure.map_apply (hZ m i) Metric.isOpen_ball.measurableSet,
        Measure.map_apply (hY i) Metric.isOpen_ball.measurableSet]
      refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
      by_cases hd : r < dist (Y i ω) (Z m i ω)
      · exact Or.inr hd
      · refine Or.inl ?_
        simp only [mem_preimage, Metric.mem_ball] at hω ⊢
        dsimp [r] at hd hω
        linarith [dist_triangle (Y i ω) (Z m i ω) x, not_lt.1 hd]
    have hz_lt_rate : (z : EReal) < -((⨅ y ∈ Metric.ball x r, I m y : ℝ≥0∞) : EReal) := by
      have hc := EReal.coe_ennreal_lt_coe_ennreal_iff.2 hm_inf
      rw [EReal.coe_ennreal_ofReal, max_eq_left (by linarith : 0 ≤ -z), EReal.coe_neg] at hc
      simpa using EReal.neg_lt_neg_iff.2 hc
    exact le_liminf_mul_log_of_le_add hε (Eventually.of_forall hmeas)
      (lt_of_lt_of_le hz_lt_rate ((hLDP m).lower_bound _ Metric.isOpen_ball)) hm_good
  · refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
    rcases lt_or_ge (-z) 0 with hzn | hz0
    · obtain ⟨m, hm⟩ := (isExpGoodApprox_iff_forall_lt.1 hgood 1 zero_lt_one z).exists
      have hup_m :=
        ((hLDP m).upper_bound _ (Metric.isClosed_closedBall (x := x) (ε := 2 * 1))).trans
        ((show -((⨅ y ∈ Metric.closedBall x (2 * 1), I m y : ℝ≥0∞) : EReal) ≤ 0 by
          simp [EReal.coe_ennreal_nonneg]).trans (EReal.coe_pos.2 (neg_neg_iff_pos.1 hzn)).le)
      exact iInf₂_le_of_le 1 zero_lt_one (limsup_mul_log_le_of_le_add hε
        (fun i ↦ map_ball_le_map_closedBall_add (hY i) (hZ m i) x 1) hup_m hm.le)
    · have hrz : ENNReal.ofReal (-z) < expGoodApproxRate I x := ofReal_neg_lt_of_neg_lt' hz0 hz
      rw [expGoodApproxRate_apply] at hrz
      simp only [lt_iSup_iff, exists_prop] at hrz
      obtain ⟨δ₀, hδ₀_pos, hδ₀_lt⟩ := hrz
      let δ : ℝ := δ₀ / 3
      have hδ_pos : 0 < δ := by positivity
      obtain ⟨m, hm1, hm2⟩ := ((eventually_lt_of_lt_liminf hδ₀_lt).and
        (isExpGoodApprox_iff_forall_lt.1 hgood δ hδ_pos z)).exists
      have hm1' : ENNReal.ofReal (-z) ≤ ⨅ y ∈ Metric.closedBall x (2 * δ), I m y :=
        hm1.le.trans (biInf_mono (Metric.closedBall_subset_ball (by dsimp [δ]; linarith)))
      have hup_m :=
        ((hLDP m).upper_bound _ (Metric.isClosed_closedBall (x := x) (ε := 2 * δ))).trans
        (neg_coe_ennreal_le_of_ofReal_neg_le' hm1')
      exact iInf₂_le_of_le δ hδ_pos (limsup_mul_log_le_of_le_add hε
        (fun i ↦ map_ball_le_map_closedBall_add (hY i) (hZ m i) x δ) hup_m hm2.le)

/-- **Full LDP from exponentially good approximations under exponential tightness.** -/
theorem hasLDP_of_isExpGoodApprox_of_isExponentiallyTight [PseudoMetricSpace X] [BorelSpace X]
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    (hY : ∀ i, Measurable (Y i)) (hZ : ∀ m i, Measurable (Z m i))
    (hgood : IsExpGoodApprox l ε P Y Z)
    (hLDP : ∀ m, HasLDP l ε (fun i ↦ (P i).map (Z m i)) (I m))
    (ht : IsExponentiallyTight l ε (fun i ↦ (P i).map (Y i))) :
    HasLDP l ε (fun i ↦ (P i).map (Y i)) (expGoodApproxRate I) :=
  (hasWeakLDP_of_isExpGoodApprox hε hε_pos hY hZ hgood hLDP).hasLDP_of_isExponentiallyTight hε ht

/-- **Full LDP from exponentially good approximations with a good rate function.** If
`expGoodApproxRate I` is a good rate function on a metric Borel space `X` and every closed set `F`
satisfies `⨅ x ∈ F, expGoodApproxRate I x ≤ limsup_{m → ∞} ⨅ x ∈ F, I m x`, then `(P i).map (Y i)`
satisfies the full `HasLDP` with rate `expGoodApproxRate I`. -/
theorem hasLDP_of_isExpGoodApprox_of_isGoodRateFunction [MetricSpace X] [BorelSpace X]
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    (hY : ∀ i, Measurable (Y i)) (hZ : ∀ m i, Measurable (Z m i))
    (hgood : IsExpGoodApprox l ε P Y Z)
    (hLDP : ∀ m, HasLDP l ε (fun i ↦ (P i).map (Z m i)) (I m))
    (hI_good : IsGoodRateFunction (expGoodApproxRate I))
    (hdom : ∀ F : Set X, IsClosed F →
      (⨅ x ∈ F, expGoodApproxRate I x) ≤ limsup (fun m : ℕ ↦ ⨅ x ∈ F, I m x) atTop) :
    HasLDP l ε (fun i ↦ (P i).map (Y i)) (expGoodApproxRate I) := by
  have hw := hasWeakLDP_of_isExpGoodApprox hε hε_pos hY hZ hgood hLDP
  refine ⟨hw.lowerSemicontinuous,
    fun G hG ↦ sInf_image (f := expGoodApproxRate I) (s := G) ▸ hw.lower_bound G hG, fun F hF ↦ ?_⟩
  rcases F.eq_empty_or_nonempty with rfl | _
  · simp only [measure_empty, ENNReal.log_zero, limsup_mul_bot_of_eventually_pos' hε_pos]
    exact bot_le
  have hbound_δ : ∀ δ : ℝ, 0 < δ →
      limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (((P i).map (Y i)) F)) l ≤
        -((⨅ y ∈ Metric.cthickening δ F, expGoodApproxRate I y : ℝ≥0∞) : EReal) := fun δ hδ ↦ by
    have hFδ_closed : IsClosed (Metric.cthickening δ F) := Metric.isClosed_cthickening
    have hmeas : ∀ m i, ((P i).map (Y i)) F ≤
        ((P i).map (Z m i)) (Metric.cthickening δ F) +
          P i {ω | δ < dist (Y i ω) (Z m i ω)} := fun m i ↦ by
      rw [Measure.map_apply (hY i) hF.measurableSet,
        Measure.map_apply (hZ m i) hFδ_closed.measurableSet]
      refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
      exact if hd : δ < dist (Y i ω) (Z m i ω) then Or.inr hd
        else Or.inl (Metric.mem_cthickening_of_dist_le _ _ δ F hω
          (by rw [dist_comm]; exact not_lt.1 hd))
    refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
    have hev_m := isExpGoodApprox_iff_forall_lt.1 hgood δ hδ z
    rcases lt_or_ge (-z) 0 with hzn | hz0
    · obtain ⟨m, hm⟩ := hev_m.exists
      have hup_m := ((hLDP m).upper_bound _ hFδ_closed).trans
        ((show -((⨅ y ∈ Metric.cthickening δ F, I m y : ℝ≥0∞) : EReal) ≤ 0 by
          simp [EReal.coe_ennreal_nonneg]).trans (EReal.coe_pos.2 (neg_neg_iff_pos.1 hzn)).le)
      exact limsup_mul_log_le_of_le_add hε (hmeas m) hup_m hm.le
    · have hfreq : ∃ᶠ m : ℕ in atTop,
          ENNReal.ofReal (-z) < ⨅ y ∈ Metric.cthickening δ F, I m y :=
        frequently_lt_of_lt_limsup
          (u := fun m : ℕ ↦ ⨅ y ∈ Metric.cthickening δ F, I m y) (by isBoundedDefault)
          ((ofReal_neg_lt_of_neg_lt' hz0 hz).trans_le (hdom _ hFδ_closed))
      obtain ⟨m, hm1, hm2⟩ := (hfreq.and_eventually hev_m).exists
      have hup_m := ((hLDP m).upper_bound _ hFδ_closed).trans
        (neg_coe_ennreal_le_of_ofReal_neg_le' hm1.le)
      exact limsup_mul_log_le_of_le_add hε (hmeas m) hup_m hm2.le
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
  rcases lt_or_ge (-z) 0 with hzn | hz0
  · exact (hbound_δ 1 zero_lt_one).trans
      ((show -((⨅ y ∈ Metric.cthickening 1 F, expGoodApproxRate I y : ℝ≥0∞) : EReal) ≤ 0 by
        simp [EReal.coe_ennreal_nonneg]).trans (EReal.coe_pos.2 (neg_neg_iff_pos.1 hzn)).le)
  · have hrz : ENNReal.ofReal (-z) < ⨅ y ∈ F, expGoodApproxRate I y :=
      ofReal_neg_lt_of_neg_lt' hz0 hz
    have hK := hI_good.isCompact_sublevel (ENNReal.ofReal (-z)) ENNReal.ofReal_ne_top
    have hdisj : Disjoint {y : X | expGoodApproxRate I y ≤ ENNReal.ofReal (-z)} F :=
      disjoint_left.2 fun y hy hyF ↦ not_lt_of_ge ((biInf_le _ hyF).trans hy) hrz
    obtain ⟨δ, hδ_pos, hdisj_δ⟩ := hdisj.exists_cthickenings hK hF
    have hsub_disj := hdisj_δ.mono_left (Metric.self_subset_cthickening _)
    refine (hbound_δ δ hδ_pos).trans
      (neg_coe_ennreal_le_of_ofReal_neg_le' (le_iInf₂ fun y hy ↦ ?_))
    by_contra hlt
    exact disjoint_left.1 hsub_disj (le_of_lt (not_le.1 hlt)) hy

end ExpGoodApprox

/-! ### General-Speed Borel–Cantelli FLLN -/

section GeneralSpeedFLLN

/-- If `v k / Real.log (k + 2) → +∞`, then `fun k ↦ Real.exp (-c * v k)` is summable for every
`c > 0`. -/
theorem summable_exp_neg_mul_of_tendsto_div_log {v : ℕ → ℝ}
    (hv : Tendsto (fun k : ℕ ↦ v k / Real.log ((k : ℝ) + 2)) atTop atTop)
    {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℕ ↦ Real.exp (-c * v k)) := by
  have hbase : Summable (fun k : ℕ ↦ (((k : ℝ) + 2) ^ 2)⁻¹) := by
    have hp : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.2 (by norm_num)
    simpa [Function.comp_def, Nat.cast_add] using hp.comp_injective (add_left_injective 2)
  refine Summable.of_norm_bounded_eventually_nat hbase ?_
  filter_upwards [hv.eventually_ge_atTop (2 / c)] with k hk
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hlog_pos : 0 < Real.log ((k : ℝ) + 2) := Real.log_pos (by linarith)
  have hcv : 2 * Real.log ((k : ℝ) + 2) ≤ c * v k := by
    have h2 := mul_le_mul_of_nonneg_left ((le_div_iff₀ hlog_pos).1 hk) hc.le
    have hc_mul : c * (2 / c * Real.log ((k : ℝ) + 2)) = 2 * Real.log ((k : ℝ) + 2) := by
      field_simp [hc.ne']
    linarith
  have hlog_inv : Real.exp (-(2 * Real.log ((k : ℝ) + 2))) = (((k : ℝ) + 2) ^ 2)⁻¹ := by
    rw [Real.exp_neg, show (2 : ℝ) * Real.log ((k : ℝ) + 2) =
      ((2 : ℕ) : ℝ) * Real.log ((k : ℝ) +
          2) by norm_num, Real.exp_natCast_mul, Real.exp_log hk2_pos]
  exact (Real.exp_le_exp.2 (by linarith)).trans_eq hlog_inv

variable {Ω X : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {v : ℕ → ℝ} {Y : ℕ → Ω → X} {I : X → ℝ≥0∞} {x₀ : X}

/-- **General-speed Borel–Cantelli tail summability.** -/
theorem summable_measureReal_dist_ge_of_hasLDP_invSpeed
    (hsum : ∀ c : ℝ, 0 < c → Summable (fun k : ℕ ↦ Real.exp (-c * v k)))
    (hY : ∀ k, Measurable (Y k)) (h : HasLDP atTop (invSpeed v) (fun k ↦ P.map (Y k)) I)
    {δ : ℝ} (hc : 0 < sInf (I '' (Metric.ball x₀ δ)ᶜ)) :
    Summable (fun k : ℕ ↦ P.real {ω | δ ≤ dist (Y k ω) x₀}) := by
  have hv_pos : ∀ᶠ k : ℕ in atTop, 0 < v k := by
    filter_upwards [(tendsto_order.1 (hsum 1 zero_lt_one).tendsto_atTop_zero).2 1 zero_lt_one]
      with k hk
    linarith [Real.exp_lt_one_iff.1 hk]
  set F : Set X := (Metric.ball x₀ δ)ᶜ
  have hF_closed : IsClosed F := Metric.isOpen_ball.isClosed_compl
  have hF_pre : ∀ k, (Y k) ⁻¹' F = {ω | δ ≤ dist (Y k ω) x₀} := fun k ↦ by ext ω; simp [F]
  obtain ⟨γ, h0γ, hγc⟩ := EReal.exists_between_coe_real (EReal.coe_ennreal_pos.2 hc)
  have hγ_pos : 0 < γ := EReal.coe_pos.1 h0γ
  have hup : limsup (fun k : ℕ ↦ ((invSpeed v k : ℝ) : EReal) *
      ENNReal.log ((P.map (Y k)) F)) atTop < (-γ : EReal) :=
    lt_of_le_of_lt (sInf_image (f := I) (s := F) ▸ h.upper_bound F hF_closed)
      (by simpa using EReal.neg_lt_neg_iff.2 hγc)
  refine Summable.of_norm_bounded_eventually_nat (hsum γ hγ_pos) ?_
  filter_upwards [hv_pos, eventually_lt_of_limsup_lt hup] with k hvk hk
  rw [Real.norm_of_nonneg measureReal_nonneg]
  rw [Measure.map_apply (hY k) hF_closed.measurableSet, hF_pre] at hk
  rcases eq_or_ne (P {ω | δ ≤ dist (Y k ω) x₀}) 0 with hp0 | hp0
  · simp [Measure.real, hp0, Real.exp_nonneg]
  · have hptop : P {ω | δ ≤ dist (Y k ω) x₀} ≠ ∞ := measure_ne_top P _
    have hp_pos : 0 < P.real {ω | δ ≤ dist (Y k ω) x₀} := ENNReal.toReal_pos hp0 hptop
    rw [invSpeed_mul_log_of_pos_ne_top hvk hp0 hptop, ← EReal.coe_neg, EReal.coe_lt_coe_iff,
      inv_mul_lt_iff₀ hvk] at hk
    have hlog : Real.log (P.real {ω | δ ≤ dist (Y k ω) x₀}) ≤ -γ * v k := by
      change Real.log (P {ω | δ ≤ dist (Y k ω) x₀}).toReal ≤ _; linarith
    exact (Real.exp_log hp_pos).symm.trans_le (Real.exp_le_exp.2 hlog)

/-- **General-speed almost-sure convergence from an LDP via Borel–Cantelli.** -/
theorem ae_tendsto_of_hasLDP_invSpeed
    (hsum : ∀ c : ℝ, 0 < c → Summable (fun k : ℕ ↦ Real.exp (-c * v k)))
    (hY : ∀ k, Measurable (Y k)) (h : HasLDP atTop (invSpeed v) (fun k ↦ P.map (Y k)) I)
    (hc : ∀ δ : ℝ, 0 < δ → 0 < sInf (I '' (Metric.ball x₀ δ)ᶜ)) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ Y k ω) atTop (𝓝 x₀) := by
  have hbc : ∀ m : ℕ,
      ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop, dist (Y k ω) x₀ < ((m : ℝ) + 1)⁻¹ := fun m ↦ by
    set rm : ℝ := ((m : ℝ) + 1)⁻¹
    have hrm : 0 < rm := by positivity
    have hsum_m := summable_measureReal_dist_ge_of_hasLDP_invSpeed hsum hY h (hc rm hrm)
    have htsum : (∑' k : ℕ, P {ω | rm ≤ dist (Y k ω) x₀}) ≠ ∞ := by
      have hconv : (fun k : ℕ ↦ P {ω | rm ≤ dist (Y k ω) x₀}) =
          fun k : ℕ ↦ ENNReal.ofReal (P.real {ω | rm ≤ dist (Y k ω) x₀}) :=
        funext fun k ↦ (ofReal_measureReal (measure_ne_top P _)).symm
      rw [hconv, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_m]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem htsum] with ω hω
    exact hω.mono fun k hk ↦ lt_of_not_ge hk
  filter_upwards [ae_all_iff.2 hbc] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt ε⁻¹
  have hm_inv : ((m : ℝ) + 1)⁻¹ < ε := inv_lt_of_inv_lt₀ hε (lt_trans hm (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hω m)
  exact ⟨N, fun k hk ↦ (hN k hk).trans hm_inv⟩

/-- **General-speed Borel–Cantelli FLLN for a good rate function with a unique zero.** -/
theorem ae_tendsto_of_hasLDP_of_unique_zero_invSpeed
    (hsum : ∀ c : ℝ, 0 < c → Summable (fun k : ℕ ↦ Real.exp (-c * v k)))
    (hY : ∀ k, Measurable (Y k)) (h : HasLDP atTop (invSpeed v) (fun k ↦ P.map (Y k)) I)
    (hI : IsGoodRateFunction I) (hzero : ∀ x, I x = 0 ↔ x = x₀) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ Y k ω) atTop (𝓝 x₀) :=
  ae_tendsto_of_hasLDP_invSpeed hsum hY h fun _ hδ ↦
    sInf_compl_ball_pos_of_unique_zero hI hzero hδ

/-- **Logarithmic-speed Borel–Cantelli FLLN.** Whenever `v k / Real.log (k + 2) → +∞` and the laws
of `Y k` satisfy `HasLDP atTop (invSpeed v)` with a good rate function `I` having unique zero
`x₀`, `Y k → x₀` holds `P`-almost surely. -/
theorem ae_tendsto_of_hasLDP_of_log_div_speed
    (hv : Tendsto (fun k : ℕ ↦ v k / Real.log ((k : ℝ) + 2)) atTop atTop)
    (hY : ∀ k, Measurable (Y k)) (h : HasLDP atTop (invSpeed v) (fun k ↦ P.map (Y k)) I)
    (hI : IsGoodRateFunction I) (hzero : ∀ x, I x = 0 ↔ x = x₀) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ Y k ω) atTop (𝓝 x₀) :=
  ae_tendsto_of_hasLDP_of_unique_zero_invSpeed
    (fun _ hc ↦ summable_exp_neg_mul_of_tendsto_div_log hv hc) hY h hI hzero

end GeneralSpeedFLLN

/-! ### Non-Vacuity and Sharpness Witnesses on `ℝ` -/

section Witnesses

private lemma lowerSemicontinuous_diracRate (x₀ : ℝ) :
    LowerSemicontinuous (Set.indicator ({x₀}ᶜ : Set ℝ) (fun _ ↦ (∞ : ℝ≥0∞))) :=
  isClosed_singleton.isOpen_compl.lowerSemicontinuous_indicator bot_le

private lemma biInf_diracRate_eq_zero {x₀ : ℝ} {S : Set ℝ} (h : x₀ ∈ S) :
    (⨅ x ∈ S, Set.indicator ({x₀}ᶜ : Set ℝ) (fun _ ↦ (∞ : ℝ≥0∞)) x) = 0 :=
  le_antisymm (iInf₂_le_of_le x₀ h (by simp)) bot_le

private lemma biInf_diracRate_eq_top {x₀ : ℝ} {S : Set ℝ} (h : x₀ ∉ S) :
    (⨅ x ∈ S, Set.indicator ({x₀}ᶜ : Set ℝ) (fun _ ↦ (∞ : ℝ≥0∞)) x) = ∞ :=
  le_antisymm le_top (le_iInf₂ fun x hx ↦ by
    simp [Set.indicator_of_mem (show x ∈ ({x₀}ᶜ : Set ℝ) from fun hEq ↦ h (hEq ▸ hx))])

private lemma isExponentiallyTight_dirac_invSpeedReal (x₀ : ℝ) :
    IsExponentiallyTight atTop invSpeedReal (fun _ : ℝ ↦ Measure.dirac x₀) :=
  (isExponentiallyTight_def atTop invSpeedReal _).2 fun _ ↦ ⟨{x₀}, isCompact_singleton, by
    have hEq : (fun v : ℝ ↦ ((invSpeedReal v : ℝ) : EReal) *
        ENNReal.log (Measure.dirac x₀ ({x₀} : Set ℝ)ᶜ)) =ᶠ[atTop] fun _ ↦ (⊥ : EReal) :=
      eventually_invSpeedReal_pos.mono fun _ hv ↦ by
        simp only [Measure.dirac_apply' _ isClosed_singleton.isOpen_compl.measurableSet,
          Set.indicator_of_notMem (by simp : x₀ ∉ ({x₀} : Set ℝ)ᶜ), ENNReal.log_zero]
        exact coe_nnreal_mul_bot_of_pos' hv
    rw [limsup_congr hEq, limsup_const_bot, ← EReal.coe_neg]; exact EReal.bot_lt_coe _⟩

private lemma dirac_ball_log_eq_zero (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (fun v : ℝ ↦ ((invSpeedReal v : ℝ) : EReal) *
      ENNReal.log (Measure.dirac x (Metric.ball x δ))) = fun _ ↦ (0 : EReal) :=
  funext fun _ ↦ by
    simp [Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet, Metric.mem_ball_self hδ]

/-- Positive witness for `hasWeakLDP_of_ball_bounds` and `invSpeedReal` on `ℝ`. -/
theorem hasWeakLDP_dirac_invSpeedReal (x₀ : ℝ) :
    HasWeakLDP atTop invSpeedReal (fun _ : ℝ ↦ Measure.dirac x₀)
      (Set.indicator ({x₀}ᶜ) (fun _ ↦ ∞)) := by
  refine hasWeakLDP_of_ball_bounds tendsto_invSpeedReal_zero eventually_invSpeedReal_pos
    (lowerSemicontinuous_diracRate x₀) (fun x δ hδ ↦ ?_) (fun x ↦ ?_)
  · by_cases hx : x = x₀
    · subst hx; rw [dirac_ball_log_eq_zero x hδ, liminf_const]; simp
    · simp [Set.indicator_of_mem (show x ∈ ({x₀}ᶜ : Set ℝ) from hx)]
  · by_cases hx : x = x₀
    · subst hx
      refine iInf₂_le_of_le 1 zero_lt_one ?_
      rw [dirac_ball_log_eq_zero x zero_lt_one, limsup_const]; simp
    · have hdist : 0 < dist x x₀ := dist_pos.2 hx
      refine iInf₂_le_of_le (dist x x₀ / 2) (half_pos hdist) ?_
      have hnot : x₀ ∉ Metric.ball x (dist x x₀ / 2) := by
        simp only [Metric.mem_ball, dist_comm x₀ x]; linarith
      simp only [Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet,
        Set.indicator_of_notMem hnot, ENNReal.log_zero]
      rw [limsup_mul_bot_of_eventually_pos' eventually_invSpeedReal_pos]; exact bot_le

/-- Positive witness for `hasLDP_of_ball_bounds_of_isExponentiallyTight` on `ℝ`. -/
theorem hasLDP_dirac_invSpeedReal (x₀ : ℝ) :
    HasLDP atTop invSpeedReal (fun _ : ℝ ↦ Measure.dirac x₀)
      (Set.indicator ({x₀}ᶜ) (fun _ ↦ ∞)) :=
  (hasWeakLDP_dirac_invSpeedReal x₀).hasLDP_of_isExponentiallyTight tendsto_invSpeedReal_zero
    (isExponentiallyTight_dirac_invSpeedReal x₀)

/-- Positive witness for `hasLDP_of_continuous_injective_map` via `Real.arctan : ℝ → ℝ`. -/
theorem hasLDP_dirac_invSpeedReal_via_arctan (x₀ : ℝ) :
    HasLDP atTop invSpeedReal (fun _ : ℝ ↦ Measure.dirac x₀)
      ((Set.indicator ({Real.arctan x₀}ᶜ) (fun _ ↦ ∞)) ∘ Real.arctan) := by
  have hmap : (fun _ : ℝ ↦ (Measure.dirac x₀).map Real.arctan) =
      fun _ : ℝ ↦ Measure.dirac (Real.arctan x₀) :=
    funext fun _ ↦ Measure.map_dirac' Real.continuous_arctan.measurable x₀
  exact hasLDP_of_continuous_injective_map tendsto_invSpeedReal_zero Real.continuous_arctan
    Real.arctan_strictMono.injective (isExponentiallyTight_dirac_invSpeedReal x₀)
    (hmap ▸ hasLDP_dirac_invSpeedReal (Real.arctan x₀))

/-- Goodness witness for the Dirac rate at `π / 2` on `ℝ`. -/
theorem isGoodRateFunction_dirac_pi_div_two :
    IsGoodRateFunction (Set.indicator ({Real.pi / 2}ᶜ : Set ℝ) (fun _ ↦ ∞)) where
  lowerSemicontinuous := lowerSemicontinuous_diracRate (Real.pi / 2)
  isCompact_sublevel α hα := by
    have hsub : {x : ℝ | Set.indicator ({Real.pi / 2}ᶜ : Set ℝ) (fun _ ↦ (∞ : ℝ≥0∞)) x ≤ α} =
        {Real.pi / 2} := by ext x; by_cases hx : x = Real.pi / 2 <;> simp [hα, hx]
    rw [hsub]; exact isCompact_singleton

/-- **Sharpness counterexample for exponential tightness in the inverse contraction principle.**
Under `Real.arctan : ℝ → ℝ`, the pushforward of `n ↦ Measure.dirac (n : ℝ)` satisfies a full
good-rate LDP at `π / 2`, whereas `n ↦ Measure.dirac (n : ℝ)` fails `HasLDP` for every rate
function (`not_hasLDP_escaping_dirac_real`) because it is not exponentially tight. -/
theorem hasLDP_map_arctan_escaping_dirac_real :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n : ℕ ↦ (Measure.dirac (n : ℝ)).map Real.arctan)
      (Set.indicator ({Real.pi / 2}ᶜ) (fun _ ↦ ∞)) := by
  have htend : Tendsto (fun n : ℕ ↦ Real.arctan (n : ℝ)) atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp tendsto_natCast_atTop_atTop
  simp_rw [Measure.map_dirac' Real.continuous_arctan.measurable]
  refine ⟨lowerSemicontinuous_diracRate (Real.pi / 2), fun G hG ↦ ?_, fun F hF ↦ ?_⟩
  · by_cases hmem : Real.pi / 2 ∈ G
    · have hEq : (fun n : ℕ ↦ ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) *
          ENNReal.log (Measure.dirac (Real.arctan (n : ℝ)) G)) =ᶠ[atTop] fun _ ↦ (0 : EReal) :=
        (htend.eventually (hG.mem_nhds hmem)).mono fun _ hn ↦ by
          simp [Measure.dirac_apply' _ hG.measurableSet, Set.indicator_of_mem hn]
      rw [biInf_diracRate_eq_zero hmem, liminf_congr hEq, liminf_const]; simp
    · rw [biInf_diracRate_eq_top hmem]; exact bot_le
  · by_cases hmem : Real.pi / 2 ∈ F
    · rw [biInf_diracRate_eq_zero hmem]
      refine (limsup_le_limsup (Eventually.of_forall fun _ ↦
        mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 (by positivity))
          (ENNReal.log_le_zero_iff.2 ((measure_mono (subset_univ F)).trans
            (by simp))))).trans_eq ?_; simp
    · have hEq : (fun n : ℕ ↦ ((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) *
          ENNReal.log (Measure.dirac (Real.arctan (n : ℝ)) F)) =ᶠ[atTop] fun _ ↦ (⊥ : EReal) :=
        (htend.eventually (hF.isOpen_compl.mem_nhds hmem)).mono fun _ hn ↦ by
          simp only [Measure.dirac_apply' _ hF.measurableSet, Set.indicator_of_notMem hn,
            ENNReal.log_zero]
          exact coe_nnreal_mul_bot_of_pos' (by positivity)
      rw [biInf_diracRate_eq_top hmem, limsup_congr hEq, limsup_const_bot]; exact le_rfl

/-- Positive witness for `IsExpGoodApprox` strictly beyond exponential equivalence:
`Z m i ω := (m + 1 : ℝ)⁻¹` approximates `Y i ω := 0` on `(ℝ, Measure.dirac 0)`. -/
theorem isExpGoodApprox_inv_nat_dirac_real :
    IsExpGoodApprox atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun _ : ℕ ↦ Measure.dirac (0 : ℝ)) (fun _ _ ↦ (0 : ℝ))
      (fun m _ _ ↦ ((m : ℝ) + 1)⁻¹) := by
  rw [isExpGoodApprox_iff_forall_lt]
  intro δ hδ z
  obtain ⟨M, hM⟩ := exists_nat_gt δ⁻¹
  refine eventually_atTop.2 ⟨M, fun m hm ↦ ?_⟩
  have hMm : (M : ℝ) ≤ m := by exact_mod_cast hm
  have hle : ((m : ℝ) + 1)⁻¹ ≤ δ := (inv_lt_of_inv_lt₀ hδ (lt_of_lt_of_le hM (by linarith))).le
  have hempty : {ω : ℝ | δ < dist (0 : ℝ) ((m : ℝ) + 1)⁻¹} = ∅ := by
    ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, Real.dist_eq,
      zero_sub, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1)⁻¹)]; exact hle
  simp only [hempty, measure_empty, ENNReal.log_zero]
  rw [limsup_mul_bot_of_eventually_pos' (Eventually.of_forall fun n : ℕ ↦ by positivity)]
  exact EReal.bot_lt_coe z

/-- Negative witness for `IsExpGoodApprox`: `Z m i ω := 1` is not an exponentially good
approximation of `Y i ω := 0` on `(ℝ, Measure.dirac 0)`. -/
theorem not_isExpGoodApprox_const_real :
    ¬ IsExpGoodApprox atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun _ : ℕ ↦ Measure.dirac (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) (fun _ _ _ ↦ (1 : ℝ)) := by
  intro h
  obtain ⟨_, hm⟩ := (isExpGoodApprox_iff_forall_lt.1 h (1 / 2) (by norm_num) (-1)).exists
  have huniv : {ω : ℝ | (1 : ℝ) / 2 < dist (0 : ℝ) 1} = Set.univ := by
    ext ω; simp [Real.dist_eq]; norm_num
  simp only [huniv, measure_univ, ENNReal.log_one, mul_zero, limsup_const] at hm
  rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hm; linarith

end Witnesses

end TauCeti.Probability
