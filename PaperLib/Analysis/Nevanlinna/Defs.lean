module

public import PaperLib.Analysis.Nevanlinna.Counting
public import PaperLib.NumberTheory.Analytic.LogarithmicMeasure

import PaperLib.Analysis.MeromorphicDifference.CharacteristicShift
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Maximum Modulus, Lower Order, Nevanlinna Type, Deficiency, and Convergence Exponents

Foundational definitions, equivalences, dominance stability laws, logarithmic-measure
equivalences, and exponential/polynomial benchmarks for complex growth invariants on `ℂ`.

## Main declarations

* `Complex`: `maxMod`, `maxModOrder`, `maxModLowerOrder`, `maxModType`, `maxModLowerType`, entire
  equivalences (`maxModOrder_eq_nevanlinnaOrder`, `maxModLowerOrder_eq_lowerOrder`), stability,
  and polynomial/exponential growth benchmarks.
* `ValueDistribution`: `lowerOrder`, `nevanlinnaType`, `lowerType`, `nevanlinnaDeficiency`,
  `poleConvergenceExponent`, `zeroConvergenceExponent`, `nevanlinnaOrder_eq_limsup`,
  `poleConvergenceExponent_eq_limsup_unintegrated`, stability laws, `characteristic_cexp_mul_pow`.
* `MeasureTheory`: `hasFiniteLogMeasure_iff_lintegral_Ioi_one`,
  `hasFiniteLogMeasure_of_volume_lt_top`, `not_hasFiniteLogMeasure_iUnion_Ico`,
  `frequently_notMem_atTop_of_not_hasFiniteLogMeasure`.

## References

* Rachid Bellaama, Benharrat Belaïdi, *Lower Bound Estimates of the Order of Meromorphic
  Solutions to Non-Homogeneous Linear Differential-Difference Equations*, arXiv:2106.00101
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Asymptotics Filter MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped ENNReal Function NNReal Polynomial

/-! ### Private Growth & Limit Helpers -/

private lemma posLog_eq_log_of_one_le {x : ℝ} (hx : 1 ≤ x) : Real.posLog x = Real.log x :=
  Real.posLog_eq_log (hx.trans (le_abs_self x))
private lemma lt_of_ofReal_lt_coe {x : ℝ} {c : ℝ≥0} (h : ENNReal.ofReal x < (c : ℝ≥0∞)) :
    x < (c : ℝ) := not_le.mp fun hle ↦
  not_le.mpr h ((ENNReal.ofReal_coe_nnreal (p := c)).symm ▸ ENNReal.ofReal_le_ofReal hle)
private lemma coe_lt_ofReal_imp {c : ℝ≥0} {x : ℝ} (h : (c : ℝ≥0∞) < ENNReal.ofReal x) :
    (c : ℝ) < x := not_le.mp fun hle ↦
  not_le.mpr h ((ENNReal.ofReal_le_ofReal hle).trans_eq ENNReal.ofReal_coe_nnreal)
private lemma eventually_lt_limsup_toReal_add {u : ℝ → ℝ} {L : ℝ≥0∞}
    (hL : L = limsup (fun r ↦ ENNReal.ofReal (u r)) atTop) (hfin : L < ⊤) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ r : ℝ in atTop, u r < L.toReal + ε := by
  lift L to ℝ≥0 using hfin.ne with τ hτ
  let τ' : ℝ≥0 := ⟨(τ : ℝ) + ε, by positivity⟩
  have hlt : limsup (fun r ↦ ENNReal.ofReal (u r)) atTop < (τ' : ℝ≥0∞) := by
    rw [← hL]; exact_mod_cast lt_add_of_pos_right (τ : ℝ) hε
  exact (eventually_lt_of_limsup_lt hlt).mono fun _ h ↦
    show u _ < (τ : ℝ) + ε from lt_of_ofReal_lt_coe h
private lemma eventually_lt_of_lt_liminf_ofReal {u : ℝ → ℝ} {c : ℝ} {L : ℝ≥0∞} (hc0 : 0 ≤ c)
    (hL : L = liminf (fun r ↦ ENNReal.ofReal (u r)) atTop) (hc : ENNReal.ofReal c < L) :
    ∀ᶠ r : ℝ in atTop, c < u r := by
  let c₀ : ℝ≥0 := ⟨c, hc0⟩
  have hc' : (c₀ : ℝ≥0∞) < liminf (fun r ↦ ENNReal.ofReal (u r)) atTop := by
    rw [← hL, show (c₀ : ℝ≥0∞) = ENNReal.ofReal c from (ENNReal.ofReal_eq_coe_nnreal hc0).symm]
    exact hc
  exact (eventually_lt_of_lt_liminf hc').mono fun _ h ↦ coe_lt_ofReal_imp h
private lemma le_rpow_of_posLog_lt_mul_log {x σ r : ℝ} (hr1 : 1 < r) (hσ : 0 ≤ σ)
    (h : Real.posLog x < σ * Real.log r) : x ≤ r ^ σ := by
  rcases le_or_gt x 1 with hle1 | hgt1; · exact hle1.trans (Real.one_le_rpow hr1.le hσ)
  rw [posLog_eq_log_of_one_le hgt1.le] at h; have hexp := Real.exp_lt_exp.mpr h
  rw [Real.exp_log (zero_lt_one.trans hgt1), mul_comm,
    ← Real.rpow_def_of_pos (zero_lt_one.trans hr1)] at hexp; exact hexp.le
private lemma rpow_le_of_mul_log_lt_posLog {x τ r : ℝ} (hr1 : 1 < r) (hτ : 0 ≤ τ) (hx : 0 ≤ x)
    (h : τ * Real.log r < Real.posLog x) : r ^ τ ≤ x := by
  have hgt1 : 1 < x := by
    by_contra! hle1; rw [(Real.posLog_eq_zero_iff x).mpr (by rwa [abs_of_nonneg hx])] at h
    linarith [mul_nonneg hτ (Real.log_pos hr1).le]
  rw [posLog_eq_log_of_one_le hgt1.le] at h; have hexp := Real.exp_lt_exp.mpr h
  rw [Real.exp_log (zero_lt_one.trans hgt1), mul_comm,
    ← Real.rpow_def_of_pos (zero_lt_one.trans hr1)] at hexp; exact hexp.le
private lemma le_exp_of_posLog_le {x y : ℝ} (hy : 0 ≤ y) (h : Real.posLog x ≤ y) :
    x ≤ Real.exp y := by
  rcases le_or_gt x 1 with hle1 | hgt1; · exact hle1.trans (Real.one_le_exp hy)
  rw [posLog_eq_log_of_one_le hgt1.le] at h
  have hexp := Real.exp_le_exp.mpr h; rwa [Real.exp_log (zero_lt_one.trans hgt1)] at hexp
private lemma tendsto_const_div_log_add_mul_ratio (A σ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun r : ℝ ↦ A / Real.log r + σ * (Real.log (lam * r) / Real.log r))
      atTop (𝓝 σ) := by
  have hratio : Tendsto (fun r : ℝ ↦ Real.log (lam * r) / Real.log r) atTop (𝓝 1) :=
    (by simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := Real.log lam)).div_atTop
      Real.tendsto_log_atTop) :
      Tendsto (fun r : ℝ ↦ 1 + Real.log lam / Real.log r) atTop (𝓝 1)).congr'
      ((eventually_gt_atTop (1 : ℝ)).mono fun r hr ↦ by
        dsimp only; rw [Real.log_mul hlam.ne' (zero_lt_one.trans hr).ne', add_comm, add_div,
          div_self (Real.log_pos hr).ne'])
  simpa using ((tendsto_const_nhds (x := A)).div_atTop Real.tendsto_log_atTop).add
    (hratio.const_mul σ)
private lemma posLog_div_log_le_of_mul_add {g₁ g₂ : ℝ → ℝ} {C K lam σ r : ℝ} (hr1 : 1 < r)
    (hrlam : 1 < lam * r) (hg₁ : 0 ≤ g₁ r) (hle : g₁ r ≤ C * g₂ (lam * r) + K)
    (hσ : Real.posLog (g₂ (lam * r)) / Real.log (lam * r) < σ) :
    Real.posLog (g₁ r) / Real.log r ≤ (Real.log 2 + Real.posLog C + Real.posLog K) / Real.log r +
        σ * (Real.log (lam * r) / Real.log r) := by
  have hpl2 := (div_lt_iff₀ (Real.log_pos hrlam)).mp hσ
  have h1 := (Real.posLog_le_posLog (by linarith) hle).trans Real.posLog_add
  have h2 : Real.posLog (C * g₂ (lam * r)) ≤ Real.posLog C + Real.posLog (g₂ (lam * r)) :=
    Real.posLog_mul
  have hpl1 : Real.posLog (g₁ r) ≤
      Real.log 2 + Real.posLog C + Real.posLog K + σ * Real.log (lam * r) := by linarith
  exact (div_le_div_of_nonneg_right hpl1 (Real.log_pos hr1).le).trans_eq (by ring)
private lemma limsup_ofReal_div_log_le_of_eventually {g₁ g₂ : ℝ → ℝ} {C K lam : ℝ}
    (hlam : 0 < lam) (hg₁ : ∀ᶠ r : ℝ in atTop, 0 ≤ g₁ r)
    (hle : ∀ᶠ r : ℝ in atTop, g₁ r ≤ C * g₂ (lam * r) + K) :
    limsup (fun r : ℝ ↦ ENNReal.ofReal (Real.posLog (g₁ r) / Real.log r)) atTop ≤
      limsup (fun r : ℝ ↦ ENNReal.ofReal (Real.posLog (g₂ r) / Real.log r)) atTop := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  rcases eq_or_ne b ⊤ with rfl | hb_top; · simp
  lift b to ℝ≥0 using hb_top; obtain ⟨σ, hσ_gt, hσ_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  have hev := (tendsto_id.const_mul_atTop hlam).eventually
    ((eventually_lt_of_limsup_lt hσ_gt).mono fun _ h ↦ lt_of_ofReal_lt_coe h)
  have hlim := tendsto_const_div_log_add_mul_ratio (Real.log 2 + Real.posLog C + Real.posLog K)
    (σ : ℝ) hlam
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (tendsto_id.const_mul_atTop hlam).eventually (eventually_gt_atTop (1 : ℝ)), hg₁, hle, hev,
    hlim.eventually (Iio_mem_nhds (by exact_mod_cast hσ_lt : (σ : ℝ) < (b : ℝ)))]
    with _ hr1 hrlam hg1r hler hσr hlim_lt
  exact (ENNReal.ofReal_le_ofReal ((posLog_div_log_le_of_mul_add hr1 hrlam hg1r hler hσr).trans
    (Set.mem_Iio.mp hlim_lt).le)).trans_eq ENNReal.ofReal_coe_nnreal
private lemma liminf_ofReal_div_log_le_of_eventually {g₁ g₂ : ℝ → ℝ} {C K lam : ℝ}
    (hlam : 0 < lam) (hg₁ : ∀ᶠ r : ℝ in atTop, 0 ≤ g₁ r)
    (hle : ∀ᶠ r : ℝ in atTop, g₁ r ≤ C * g₂ (lam * r) + K) :
    liminf (fun r : ℝ ↦ ENNReal.ofReal (Real.posLog (g₁ r) / Real.log r)) atTop ≤
      liminf (fun r : ℝ ↦ ENNReal.ofReal (Real.posLog (g₂ r) / Real.log r)) atTop := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  rcases eq_or_ne b ⊤ with rfl | hb_top; · simp
  lift b to ℝ≥0 using hb_top; obtain ⟨σ, hσ_gt, hσ_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  have hfreq : ∃ᶠ r : ℝ in atTop, Real.posLog (g₂ r) / Real.log r < (σ : ℝ) :=
    (frequently_lt_of_liminf_lt (by isBoundedDefault) hσ_gt).mono fun _ h ↦ lt_of_ofReal_lt_coe h
  have hfreq2 : ∃ᶠ r : ℝ in atTop,
      Real.posLog (g₂ (lam * r)) / Real.log (lam * r) < (σ : ℝ) := by
    rw [Filter.frequently_atTop] at hfreq ⊢; intro R; obtain ⟨u, _, hu_lt⟩ := hfreq (lam * max R 1)
    exact ⟨u / lam, (le_div_iff₀ hlam).mpr (by nlinarith [le_max_left R 1]),
      by simpa [mul_div_cancel₀ _ hlam.ne'] using hu_lt⟩
  have hlim := tendsto_const_div_log_add_mul_ratio (Real.log 2 + Real.posLog C + Real.posLog K)
    (σ : ℝ) hlam
  refine liminf_le_of_le (by isBoundedDefault) fun c hc ↦ ?_
  obtain ⟨_, hσr, hr1, hrlam, hg1r, hler, hlim_lt, hcr⟩ := (hfreq2.and_eventually
    ((eventually_gt_atTop (1 : ℝ)).and (((tendsto_id.const_mul_atTop hlam).eventually
      (eventually_gt_atTop (1 : ℝ))).and (hg₁.and (hle.and ((hlim.eventually
      (Iio_mem_nhds (by exact_mod_cast hσ_lt : (σ : ℝ) < (b : ℝ)))).and hc)))))).exists
  exact hcr.trans ((ENNReal.ofReal_le_ofReal ((posLog_div_log_le_of_mul_add hr1 hrlam hg1r hler
    hσr).trans (Set.mem_Iio.mp hlim_lt).le)).trans_eq ENNReal.ofReal_coe_nnreal)
private lemma eventually_div_rpow_le_add {a b w : ℝ → ℝ} {ρ : ℝ}
    (hab : ∀ᶠ r : ℝ in atTop, |a r - b r| ≤ w r)
    (hw : Tendsto (fun r : ℝ ↦ w r / r ^ ρ) atTop (𝓝 0)) :
    ∀ ε > (0 : ℝ), ∀ᶠ r : ℝ in atTop, a r / r ^ ρ ≤ b r / r ^ ρ + ε := fun ε hε ↦ by
  filter_upwards [eventually_gt_atTop (0 : ℝ), hab, hw.eventually (Iio_mem_nhds hε)]
    with r hr h1 h2
  have hrp : 0 < r ^ ρ := Real.rpow_pos_of_pos hr ρ
  have hle : |a r / r ^ ρ - b r / r ^ ρ| ≤ ε := by
    rw [← sub_div, abs_div, abs_of_pos hrp]
    exact (div_le_div_of_nonneg_right h1 hrp.le).trans (Set.mem_Iio.mp h2).le
  linarith [(abs_le.mp hle).2]
private lemma limsup_ofReal_div_rpow_eq {u v w : ℝ → ℝ} {ord₁ ord₂ : ℝ≥0∞} (hord : ord₁ = ord₂)
    (huv : ∀ᶠ r : ℝ in atTop, |u r - v r| ≤ w r)
    (hw : Tendsto (fun r : ℝ ↦ w r / r ^ ord₂.toReal) atTop (𝓝 0)) :
    limsup (fun r : ℝ ↦ ENNReal.ofReal (u r / r ^ ord₁.toReal)) atTop =
      limsup (fun r : ℝ ↦ ENNReal.ofReal (v r / r ^ ord₂.toReal)) atTop := by
  subst hord
  have step : ∀ {a b : ℝ → ℝ}, (∀ᶠ r : ℝ in atTop, |a r - b r| ≤ w r) →
      limsup (fun r ↦ ENNReal.ofReal (a r / r ^ ord₁.toReal)) atTop ≤
        limsup (fun r ↦ ENNReal.ofReal (b r / r ^ ord₁.toReal)) atTop := fun hab ↦ by
    refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    rcases eq_or_ne c ⊤ with rfl | hc_top; · simp
    lift c to ℝ≥0 using hc_top; obtain ⟨τ, hτ_gt, hτ_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hc
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_lt_of_limsup_lt hτ_gt, eventually_div_rpow_le_add hab hw _
      (sub_pos.mpr (by exact_mod_cast hτ_lt : (τ : ℝ) < c))] with _ hr_lt hle
    exact (ENNReal.ofReal_le_ofReal (by linarith [lt_of_ofReal_lt_coe hr_lt])).trans_eq
      ENNReal.ofReal_coe_nnreal
  exact le_antisymm (step huv) (step (huv.mono fun _ h ↦ by rwa [abs_sub_comm]))
private lemma liminf_ofReal_div_rpow_eq {u v w : ℝ → ℝ} {ord₁ ord₂ : ℝ≥0∞} (hord : ord₁ = ord₂)
    (huv : ∀ᶠ r : ℝ in atTop, |u r - v r| ≤ w r)
    (hw : Tendsto (fun r : ℝ ↦ w r / r ^ ord₂.toReal) atTop (𝓝 0)) :
    liminf (fun r : ℝ ↦ ENNReal.ofReal (u r / r ^ ord₁.toReal)) atTop =
      liminf (fun r : ℝ ↦ ENNReal.ofReal (v r / r ^ ord₂.toReal)) atTop := by
  subst hord
  have step : ∀ {a b : ℝ → ℝ}, (∀ᶠ r : ℝ in atTop, |a r - b r| ≤ w r) →
      liminf (fun r ↦ ENNReal.ofReal (a r / r ^ ord₁.toReal)) atTop ≤
        liminf (fun r ↦ ENNReal.ofReal (b r / r ^ ord₁.toReal)) atTop := fun hab ↦ by
    refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    rcases eq_or_ne c ⊤ with rfl | hc_top; · simp
    lift c to ℝ≥0 using hc_top; obtain ⟨τ, hτ_gt, hτ_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hc
    refine liminf_le_of_le (by isBoundedDefault) fun d hd ↦ ?_
    obtain ⟨_, _, _, hdr⟩ := (((frequently_lt_of_liminf_lt (by isBoundedDefault) hτ_gt).mono
      fun _ hr ↦ lt_of_ofReal_lt_coe hr).and_eventually ((eventually_div_rpow_le_add hab hw _
      (sub_pos.mpr (by exact_mod_cast hτ_lt : (τ : ℝ) < c))).and hd)).exists
    exact hdr.trans ((ENNReal.ofReal_le_ofReal (by linarith)).trans_eq ENNReal.ofReal_coe_nnreal)
  exact le_antisymm (step huv) (step (huv.mono fun _ h ↦ by rwa [abs_sub_comm]))
private lemma tendsto_add_const_div_rpow_zero_of_le {u : ℝ → ℝ} {ρ σ : ℝ} (hρ : 0 < ρ)
    (hσρ : σ < ρ) (hu0 : ∀ᶠ r : ℝ in atTop, 0 ≤ u r) (hu : ∀ᶠ r : ℝ in atTop, u r ≤ r ^ σ)
    (C : ℝ) : Tendsto (fun r : ℝ ↦ (u r + C) / r ^ ρ) atTop (𝓝 0) := by
  have h0 : Tendsto (fun r : ℝ ↦ r ^ (-(ρ - σ)) + |C| * r ^ (-ρ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hσρ)).add
      ((tendsto_rpow_neg_atTop hρ).const_mul |C|)
  have hlim : Tendsto (fun r : ℝ ↦ (r ^ σ + |C|) / r ^ ρ) atTop (𝓝 0) :=
    h0.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ by
      dsimp only; rw [add_div, show -(ρ - σ) = σ - ρ by ring, ← Real.rpow_sub hr,
        div_eq_mul_inv, ← Real.rpow_neg hr.le])
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ), hu0, hu] with r hr h0 hle
  have hrp : 0 < r ^ ρ := Real.rpow_pos_of_pos hr ρ
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hrp]
  exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans
    (by rw [abs_of_nonneg h0]; exact add_le_add hle le_rfl)) hrp.le

/-! ### Section 1: Maximum Modulus and Complex Growth Invariants -/

namespace Complex
section MaxMod
variable {E : Type*} [NormedAddCommGroup E]

/-- Maximum modulus `M(r, f) = sup_{|z| = r} ‖f z‖` of a map `f : ℂ → E`. -/
noncomputable def maxMod (f : ℂ → E) (r : ℝ) : ℝ :=
  sSup ((fun z : ℂ ↦ ‖f z‖) '' Metric.sphere (0 : ℂ) r)
theorem maxMod_def (f : ℂ → E) (r : ℝ) :
    maxMod f r = sSup ((fun z : ℂ ↦ ‖f z‖) '' Metric.sphere (0 : ℂ) r) := by rfl
/-- `Complex.maxMod` is always non-negative. -/
theorem maxMod_nonneg (f : ℂ → E) (r : ℝ) : 0 ≤ maxMod f r := by
  rw [maxMod_def]; exact Real.sSup_nonneg (by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg _)
@[simp] theorem maxMod_neg (f : ℂ → E) (r : ℝ) : maxMod (-f) r = maxMod f r := by simp [maxMod_def]
@[simp] theorem maxMod_const (c : E) {r : ℝ} (hr : 0 ≤ r) : maxMod (fun _ : ℂ ↦ c) r = ‖c‖ := by
  have hne : (Metric.sphere (0 : ℂ) r).Nonempty := ⟨(r : ℂ), by simp [Real.norm_of_nonneg hr]⟩
  rw [maxMod_def, hne.image_const, csSup_singleton]
/-- On `Metric.sphere 0 r`, a continuous map is bounded in norm by `maxMod f r`. -/
theorem norm_le_maxMod_of_mem_sphere {f : ℂ → E} (hf : Continuous f) {r : ℝ} {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) r) : ‖f z‖ ≤ maxMod f r :=
  le_csSup ((isCompact_sphere (0 : ℂ) r).image hf.norm).bddAbove ⟨z, hz, rfl⟩
/-- A continuous map attains `maxMod f r` at some point of `Metric.sphere 0 r` when `0 ≤ r`. -/
theorem exists_mem_sphere_norm_eq_maxMod {f : ℂ → E} (hf : Continuous f) {r : ℝ} (hr : 0 ≤ r) :
    ∃ z ∈ Metric.sphere (0 : ℂ) r, ‖f z‖ = maxMod f r := by
  have hne : (Metric.sphere (0 : ℂ) r).Nonempty := ⟨(r : ℂ), by simp [Real.norm_of_nonneg hr]⟩
  obtain ⟨z, hz, hmax⟩ := (isCompact_sphere (0 : ℂ) r).exists_isMaxOn hne hf.norm.continuousOn
  refine ⟨z, hz, le_antisymm (norm_le_maxMod_of_mem_sphere hf hz) ?_⟩
  rw [maxMod_def]; exact csSup_le (hne.image _) (by rintro _ ⟨w, hw, rfl⟩; exact hmax hw)
/-- Subadditivity of `Complex.maxMod` for continuous maps. -/
theorem maxMod_add_le {f g : ℂ → E} (hf : Continuous f) (hg : Continuous g) {r : ℝ} (hr : 0 ≤ r) :
    maxMod (f + g) r ≤ maxMod f r + maxMod g r := by
  obtain ⟨z, hz, hzeq⟩ := exists_mem_sphere_norm_eq_maxMod (hf.add hg) hr; rw [← hzeq, Pi.add_apply]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_le_maxMod_of_mem_sphere hf hz) (norm_le_maxMod_of_mem_sphere hg hz))
/-- Submultiplicativity of `Complex.maxMod` for continuous complex-valued maps. -/
theorem maxMod_mul_le {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) {r : ℝ} (hr : 0 ≤ r) :
    maxMod (f * g) r ≤ maxMod f r * maxMod g r := by
  obtain ⟨z, hz, hzeq⟩ := exists_mem_sphere_norm_eq_maxMod (hf.mul hg) hr
  rw [← hzeq, Pi.mul_apply, norm_mul]
  exact mul_le_mul (norm_le_maxMod_of_mem_sphere hf hz) (norm_le_maxMod_of_mem_sphere hg hz)
    (norm_nonneg _) (maxMod_nonneg f r)
/-- For an entire map `f : ℂ → E`, `‖f z‖ ≤ maxMod f r` whenever `‖z‖ ≤ r`. -/
theorem norm_le_maxMod_of_norm_le [NormedSpace ℂ E] {f : ℂ → E} (hf : Differentiable ℂ f)
    {r : ℝ} {z : ℂ} (hz : ‖z‖ ≤ r) : ‖f z‖ ≤ maxMod f r := by
  rcases ((norm_nonneg z).trans hz).eq_or_lt with rfl | hr_pos
  · rw [norm_eq_zero.mp (le_antisymm hz (norm_nonneg z))]
    exact norm_le_maxMod_of_mem_sphere hf.continuous (by simp)
  · have hcb : z ∈ closure (Metric.ball (0 : ℂ) r) := by
      rw [closure_ball (0 : ℂ) hr_pos.ne']; simpa [mem_closedBall_zero_iff] using hz
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      hf.differentiableOn.diffContOnCl (fun w hw ↦ ?_) hcb
    rw [frontier_ball (0 : ℂ) hr_pos.ne'] at hw; exact norm_le_maxMod_of_mem_sphere hf.continuous hw
/-- For an entire map `f : ℂ → E`, `Complex.maxMod f` is monotone on `[0, ∞)`. -/
theorem maxMod_monoOn [NormedSpace ℂ E] {f : ℂ → E} (hf : Differentiable ℂ f) :
    MonotoneOn (maxMod f) (Set.Ici 0) := fun r₁ hr₁ _ _ hr₁₂ ↦ by
  obtain ⟨z, hz, hzeq⟩ := exists_mem_sphere_norm_eq_maxMod hf.continuous hr₁
  rw [← hzeq]; exact norm_le_maxMod_of_norm_le hf
    ((by simpa [mem_sphere_zero_iff_norm] using hz : ‖z‖ = r₁).le.trans hr₁₂)
private lemma exists_mem_sphere_mul_pow_eq (a : ℂ) {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r) :
    ∃ z ∈ Metric.sphere (0 : ℂ) r, a * z ^ k = ((‖a‖ * r ^ k : ℝ) : ℂ) := by
  let θ : ℝ := -Complex.arg a / k; let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  refine ⟨z, by rw [mem_sphere_zero_iff_norm]; simp [z, Complex.norm_exp_ofReal_mul_I,
    Real.norm_of_nonneg hr], ?_⟩
  have hpow : z ^ k = ((r ^ k : ℝ) : ℂ) * Complex.exp (((-Complex.arg a : ℝ) : ℂ) * Complex.I) := by
    rw [mul_pow, ← Complex.ofReal_pow, ← exp_natCast_mul, ← mul_assoc, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  have harg : a * Complex.exp (((-Complex.arg a : ℝ) : ℂ) * Complex.I) = (‖a‖ : ℂ) := by
    conv_lhs => arg 1; rw [← Complex.norm_mul_exp_arg_mul_I a]
    rw [mul_assoc, ← Complex.exp_add, Complex.ofReal_neg, neg_mul, add_neg_cancel,
      Complex.exp_zero, mul_one]
  rw [hpow, mul_left_comm, harg, mul_comm]; push_cast; ring
/-- For `1 ≤ k` and `0 ≤ r`, `maxMod (fun z ↦ exp (a * z ^ k)) r = exp (‖a‖ * r ^ k)`. -/
theorem maxMod_cexp_mul_pow (a : ℂ) {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r) :
    maxMod (fun z : ℂ ↦ Complex.exp (a * z ^ k)) r = Real.exp (‖a‖ * r ^ k) := by
  have hcont : Continuous (fun z : ℂ ↦ Complex.exp (a * z ^ k)) := by fun_prop
  refine le_antisymm ?_ ?_
  · obtain ⟨z, hz, hzeq⟩ := exists_mem_sphere_norm_eq_maxMod hcont hr
    rw [← hzeq, Complex.norm_exp, Real.exp_le_exp]; exact (Complex.re_le_norm _).trans_eq (by
      rw [norm_mul, norm_pow, (by simpa [mem_sphere_zero_iff_norm] using hz : ‖z‖ = r)])
  · obtain ⟨z, hz_mem, hmul⟩ := exists_mem_sphere_mul_pow_eq a hk hr
    have hnorm := norm_le_maxMod_of_mem_sphere hcont hz_mem
    rwa [Complex.norm_exp, hmul, Complex.ofReal_re] at hnorm

end MaxMod
end Complex

/-! ### Section 2: Extended-Real Growth Invariants in `ValueDistribution` and `Complex` -/

namespace ValueDistribution
section Definitions
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The lower order `μ(f) ∈ [0, ∞]` of `f : ℂ → E`. -/
noncomputable def lowerOrder (f : ℂ → E) : ℝ≥0∞ :=
  liminf (fun r : ℝ ↦ ENNReal.ofReal (Real.posLog (characteristic f ⊤ r) / Real.log r)) atTop
theorem lowerOrder_def (f : ℂ → E) : lowerOrder f = liminf
    (fun r : ℝ ↦ ENNReal.ofReal (Real.posLog (characteristic f ⊤ r) / Real.log r)) atTop := by rfl
/-- The Nevanlinna type `τ(f) ∈ [0, ∞]` (`0` unless `0 < nevanlinnaOrder f < ⊤`). -/
noncomputable def nevanlinnaType (f : ℂ → E) : ℝ≥0∞ :=
  if 0 < nevanlinnaOrder f ∧ nevanlinnaOrder f < ⊤ then
    limsup (fun r ↦ ENNReal.ofReal (characteristic f ⊤ r / r ^ (nevanlinnaOrder f).toReal)) atTop
  else 0
theorem nevanlinnaType_def (f : ℂ → E) : nevanlinnaType f =
    if 0 < nevanlinnaOrder f ∧ nevanlinnaOrder f < ⊤ then
      limsup (fun r : ℝ ↦ ENNReal.ofReal (characteristic f ⊤ r / r ^ (nevanlinnaOrder f).toReal))
        atTop else 0 := by rfl
theorem nevanlinnaType_eq_of_pos_of_lt_top {f : ℂ → E} (hpos : 0 < nevanlinnaOrder f)
    (hfin : nevanlinnaOrder f < ⊤) : nevanlinnaType f = limsup (fun r : ℝ ↦
      ENNReal.ofReal (characteristic f ⊤ r / r ^ (nevanlinnaOrder f).toReal)) atTop := by
  exact ite_eq_left ⟨hpos, hfin⟩
theorem nevanlinnaType_eq_zero_of_not {f : ℂ → E}
    (h : ¬ (0 < nevanlinnaOrder f ∧ nevanlinnaOrder f < ⊤)) : nevanlinnaType f = 0 := by
  exact ite_eq_right h
/-- The Nevanlinna lower type `τ̲(f) ∈ [0, ∞]` (`0` unless `0 < lowerOrder f < ⊤`). -/
noncomputable def lowerType (f : ℂ → E) : ℝ≥0∞ :=
  if 0 < lowerOrder f ∧ lowerOrder f < ⊤ then
    liminf (fun r ↦ ENNReal.ofReal (characteristic f ⊤ r / r ^ (lowerOrder f).toReal)) atTop else 0
theorem lowerType_def (f : ℂ → E) : lowerType f =
    if 0 < lowerOrder f ∧ lowerOrder f < ⊤ then
      liminf (fun r : ℝ ↦ ENNReal.ofReal (characteristic f ⊤ r / r ^ (lowerOrder f).toReal)) atTop
    else 0 := by rfl
theorem lowerType_eq_of_pos_of_lt_top {f : ℂ → E} (hpos : 0 < lowerOrder f)
    (hfin : lowerOrder f < ⊤) : lowerType f = liminf (fun r : ℝ ↦
      ENNReal.ofReal (characteristic f ⊤ r / r ^ (lowerOrder f).toReal)) atTop := by
  exact ite_eq_left ⟨hpos, hfin⟩
theorem lowerType_eq_zero_of_not {f : ℂ → E}
    (h : ¬ (0 < lowerOrder f ∧ lowerOrder f < ⊤)) : lowerType f = 0 := by exact ite_eq_right h
/-- The Nevanlinna deficiency `δ(a, f) ∈ [0, ∞]` of `f : ℂ → E` at `a : WithTop E`. -/
noncomputable def nevanlinnaDeficiency (f : ℂ → E) (a : WithTop E) : ℝ≥0∞ :=
  liminf (fun r : ℝ ↦ ENNReal.ofReal (proximity f a r / characteristic f ⊤ r)) atTop
theorem nevanlinnaDeficiency_def (f : ℂ → E) (a : WithTop E) : nevanlinnaDeficiency f a =
    liminf (fun r : ℝ ↦ ENNReal.ofReal (proximity f a r / characteristic f ⊤ r)) atTop := by rfl
/-- The exponent of convergence of poles `λ(1/f) ∈ [0, ∞]` of `f : ℂ → E`. -/
noncomputable def poleConvergenceExponent (f : ℂ → E) : ℝ≥0∞ :=
  limsup (fun r : ℝ ↦ ENNReal.ofReal (Real.posLog (logCounting f ⊤ r) / Real.log r)) atTop
theorem poleConvergenceExponent_def (f : ℂ → E) : poleConvergenceExponent f = limsup
    (fun r : ℝ ↦ ENNReal.ofReal (Real.posLog (logCounting f ⊤ r) / Real.log r)) atTop := by rfl
/-- The exponent of convergence of zeros `λ(f) ∈ [0, ∞]` of `f : ℂ → ℂ`. -/
noncomputable def zeroConvergenceExponent (f : ℂ → ℂ) : ℝ≥0∞ := poleConvergenceExponent f⁻¹
theorem zeroConvergenceExponent_def (f : ℂ → ℂ) :
    zeroConvergenceExponent f = poleConvergenceExponent f⁻¹ := by rfl

/-- For `f : ℂ → E`, `nevanlinnaOrder f` equals
`limsup (fun r ↦ ENNReal.ofReal (Real.posLog (characteristic f ⊤ r) / Real.log r)) atTop`. -/
theorem nevanlinnaOrder_eq_limsup (f : ℂ → E) : nevanlinnaOrder f =
    limsup (fun r : ℝ ↦ ENNReal.ofReal (Real.posLog (characteristic f ⊤ r) / Real.log r))
      atTop := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    rcases eq_or_ne b ⊤ with rfl | hb_top; · simp
    lift b to ℝ≥0 using hb_top; obtain ⟨σ, hσ_gt, hσ_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
    refine (nevanlinnaOrder_le_coe_iff.mpr fun σ' hσ' ↦ ?_).trans hσ_lt.le
    have hσ'_pos : 0 < σ' := lt_of_le_of_lt σ.coe_nonneg hσ'
    have hlt_enn : (σ : ℝ≥0∞) < ENNReal.ofReal σ' := by
      rw [ENNReal.ofReal_eq_coe_nnreal hσ'_pos.le]; exact ENNReal.coe_lt_coe.mpr hσ'
    refine IsBigO.of_bound 1 ((eventually_lt_of_limsup_lt (hσ_gt.trans hlt_enn)).and
      (eventually_gt_atTop (1 : ℝ)) |>.mono fun r ⟨hr, h1⟩ ↦ ?_)
    have hdiv_lt : Real.posLog (characteristic f ⊤ r) / Real.log r < σ' :=
      not_le.mp fun hge ↦ not_le.mpr hr (ENNReal.ofReal_le_ofReal hge)
    rw [one_mul, Real.norm_of_nonneg (characteristic_nonneg h1.le),
      Real.norm_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans h1).le σ')]
    exact le_rpow_of_posLog_lt_mul_log h1 hσ'_pos.le ((div_lt_iff₀ (Real.log_pos h1)).mp hdiv_lt)
  · refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    rcases eq_or_ne b ⊤ with rfl | hb_top; · simp
    lift b to ℝ≥0 using hb_top; obtain ⟨σ, hσ_gt, hσ_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
    let τ : ℝ := ((σ : ℝ) + (b : ℝ)) / 2
    have hσ_lt_b : (σ : ℝ) < (b : ℝ) := by exact_mod_cast hσ_lt
    obtain ⟨C, _, hC⟩ := ((nevanlinnaOrder_le_coe_iff.mp hσ_gt.le) τ
      (by dsimp [τ]; linarith)).exists_pos
    have hlim : Tendsto (fun r : ℝ ↦ Real.posLog C / Real.log r + τ) atTop (𝓝 τ) := by
      simpa using (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add tendsto_const_nhds
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ), hC.bound,
      hlim.eventually (Iio_mem_nhds (by dsimp [τ]; linarith : τ < (b : ℝ)))]
      with r hr1 hCr hlim_lt
    have hr_pos : 0 < r := zero_lt_one.trans hr1; have hlog_pos : 0 < Real.log r := Real.log_pos hr1
    have hT_nn := characteristic_nonneg (f := f) (a := ⊤) hr1.le
    rw [Real.norm_of_nonneg hT_nn, Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le τ)] at hCr
    have hpl : Real.posLog (characteristic f ⊤ r) ≤ Real.posLog C + τ * Real.log r := by
      have h1 := (Real.posLog_le_posLog (by linarith) hCr).trans Real.posLog_mul
      rwa [posLog_eq_log_of_one_le (Real.one_le_rpow hr1.le (by dsimp [τ]; linarith [σ.coe_nonneg,
        b.coe_nonneg])), Real.log_rpow hr_pos] at h1
    exact (ENNReal.ofReal_le_ofReal (((div_le_div_of_nonneg_right hpl hlog_pos.le).trans_eq
      (by rw [add_div, mul_div_cancel_right₀ _ hlog_pos.ne'])).trans
        (Set.mem_Iio.mp hlim_lt).le)).trans_eq ENNReal.ofReal_coe_nnreal

/-- `ValueDistribution.lowerOrder f ≤ ValueDistribution.nevanlinnaOrder f`. -/
theorem lowerOrder_le_nevanlinnaOrder (f : ℂ → E) : lowerOrder f ≤ nevanlinnaOrder f := by
  rw [lowerOrder_def, nevanlinnaOrder_eq_limsup]; exact Filter.liminf_le_limsup
/-- Congruence under codiscrete equality for `lowerOrder`. -/
theorem lowerOrder_congr_codiscrete {f g : ℂ → E} (h : f =ᶠ[codiscrete ℂ] g) :
    lowerOrder f = lowerOrder g :=
  liminf_congr ((eventually_gt_atTop (0 : ℝ)).mono fun _ hr ↦ by
    rw [characteristic_congr_codiscrete h hr.ne'])
/-- Congruence under codiscrete equality for `nevanlinnaOrder`. -/
theorem nevanlinnaOrder_congr_codiscrete {f g : ℂ → E} (h : f =ᶠ[codiscrete ℂ] g) :
    nevanlinnaOrder f = nevanlinnaOrder g := by
  simp_rw [nevanlinnaOrder_eq_limsup]
  exact limsup_congr ((eventually_gt_atTop (0 : ℝ)).mono fun _ hr ↦ by
    rw [characteristic_congr_codiscrete h hr.ne'])
/-- Congruence under codiscrete equality for `nevanlinnaType`. -/
theorem nevanlinnaType_congr_codiscrete {f g : ℂ → E} (h : f =ᶠ[codiscrete ℂ] g) :
    nevanlinnaType f = nevanlinnaType g := by
  simp_rw [nevanlinnaType_def, nevanlinnaOrder_congr_codiscrete h]
  split_ifs; exacts [limsup_congr ((eventually_gt_atTop (0 : ℝ)).mono fun _ hr ↦ by
    rw [characteristic_congr_codiscrete h hr.ne']), rfl]
/-- Congruence under codiscrete equality for `lowerType`. -/
theorem lowerType_congr_codiscrete {f g : ℂ → E} (h : f =ᶠ[codiscrete ℂ] g) :
    lowerType f = lowerType g := by
  simp_rw [lowerType_def, lowerOrder_congr_codiscrete h]
  split_ifs; exacts [liminf_congr ((eventually_gt_atTop (0 : ℝ)).mono fun _ hr ↦ by
    rw [characteristic_congr_codiscrete h hr.ne']), rfl]
/-- Congruence under codiscrete equality for `poleConvergenceExponent`. -/
theorem poleConvergenceExponent_congr_codiscrete {f g : ℂ → E} (h : f =ᶠ[codiscrete ℂ] g) :
    poleConvergenceExponent f = poleConvergenceExponent g :=
  limsup_congr ((eventually_gt_atTop (0 : ℝ)).mono fun _ _ ↦ by rw [logCounting_congr_codiscrete h])
@[simp] theorem nevanlinnaOrder_const (c : ℂ) : nevanlinnaOrder (fun _ : ℂ ↦ c) = 0 :=
  nevanlinnaOrder_eq_zero_of_isBigO_log <| IsBigO.of_bound (Real.posLog ‖c‖) <|
    (eventually_ge_atTop (Real.exp 1)).mono fun r hr ↦ by
      have h1 : 1 ≤ Real.log r := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hr
      rw [characteristic_const, Real.norm_of_nonneg Real.posLog_nonneg,
        Real.norm_of_nonneg (zero_le_one.trans h1)]
      exact le_mul_of_one_le_right Real.posLog_nonneg h1
@[simp] theorem lowerOrder_const (c : ℂ) : lowerOrder (fun _ : ℂ ↦ c) = 0 :=
  nonpos_iff_eq_zero.mp ((lowerOrder_le_nevanlinnaOrder _).trans_eq (nevanlinnaOrder_const c))
@[simp] theorem poleConvergenceExponent_const (c : E) :
    poleConvergenceExponent (fun _ : ℂ ↦ c) = 0 := by simp [poleConvergenceExponent_def]
@[simp] theorem nevanlinnaType_const (c : ℂ) : nevanlinnaType (fun _ : ℂ ↦ c) = 0 :=
  nevanlinnaType_eq_zero_of_not (by simp)
@[simp] theorem lowerType_const (c : ℂ) : lowerType (fun _ : ℂ ↦ c) = 0 :=
  lowerType_eq_zero_of_not (by simp)
@[simp] theorem nevanlinnaType_zero : nevanlinnaType (0 : ℂ → ℂ) = 0 := nevanlinnaType_const 0
@[simp] theorem lowerType_zero : lowerType (0 : ℂ → ℂ) = 0 := lowerType_const 0
/-- Any map whose Nevanlinna characteristic is `O(Real.log)` has lower order `0`. -/
theorem lowerOrder_eq_zero_of_isBigO_log {f : ℂ → E} (h : characteristic f ⊤ =O[atTop] Real.log) :
    lowerOrder f = 0 :=
  nonpos_iff_eq_zero.mp
    ((lowerOrder_le_nevanlinnaOrder f).trans_eq (nevanlinnaOrder_eq_zero_of_isBigO_log h))
@[simp] theorem lowerOrder_polynomial_eval (P : ℂ[X]) : lowerOrder P.eval = 0 :=
  nonpos_iff_eq_zero.mp
    ((lowerOrder_le_nevanlinnaOrder P.eval).trans_eq (nevanlinnaOrder_polynomial_eval P))
/-- Submax inequality for the Nevanlinna order of a quotient `f / g` of meromorphic functions. -/
theorem nevanlinnaOrder_div_le {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g) :
    nevanlinnaOrder (f / g) ≤ max (nevanlinnaOrder f) (nevanlinnaOrder g) := by
  change nevanlinnaOrder (f * g⁻¹) ≤ max (nevanlinnaOrder f) (nevanlinnaOrder g)
  exact (nevanlinnaOrder_mul_le hf hg.inv).trans (by rw [nevanlinnaOrder_inv hg])
/-- Submax inequality for the Nevanlinna order of a finite sum of meromorphic functions. -/
theorem nevanlinnaOrder_sum_le {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ i ∈ s, Meromorphic (F i)) :
    nevanlinnaOrder (fun z ↦ ∑ i ∈ s, F i z) ≤ s.sup (fun i ↦ nevanlinnaOrder (F i)) := by
  classical induction s using Finset.induction with | empty => simp | insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.sup_insert]
    have hsum : Meromorphic (fun z ↦ ∑ i ∈ s, F i z) := fun z ↦
      MeromorphicAt.fun_sum fun i hi ↦ hF i (Finset.mem_insert_of_mem hi) z
    exact (nevanlinnaOrder_add_le (hF a (Finset.mem_insert_self a s)) hsum).trans
      (max_le_max_left _ (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)))
/-- An entire function whose characteristic is eventually positive has deficiency `1` at `⊤`. -/
theorem nevanlinnaDeficiency_top_eq_one_of_differentiable {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hpos : ∀ᶠ r : ℝ in atTop, 0 < characteristic f ⊤ r) :
    nevanlinnaDeficiency f ⊤ = 1 := by
  have hcongr : (fun r : ℝ ↦ ENNReal.ofReal (proximity f ⊤ r / characteristic f ⊤ r)) =ᶠ[atTop]
      fun _ ↦ 1 := hpos.mono fun r hr ↦ by
    dsimp only; rw [characteristic_top_eq_proximity_of_differentiable hf r] at hr ⊢
    rw [div_self hr.ne', ENNReal.ofReal_one]
  rw [nevanlinnaDeficiency_def, liminf_congr hcongr, liminf_const]
/-- Equivalence of `poleConvergenceExponent f` with the `limsup` of
`Real.posLog (unintegratedCounting f r) / Real.log r`. -/
theorem poleConvergenceExponent_eq_limsup_unintegrated (f : ℂ → ℂ) :
    poleConvergenceExponent f =
      limsup (fun r : ℝ ↦ ENNReal.ofReal (Real.posLog (unintegratedCounting f r) / Real.log r))
        atTop := by
  rw [poleConvergenceExponent_def]; refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    rcases eq_or_ne b ⊤ with rfl | hb_top; · simp
    lift b to ℝ≥0 using hb_top; obtain ⟨σ, hσ_gt, hσ_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
    have hlog_comp : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
    have hlim : Tendsto (fun r : ℝ ↦ Real.posLog (1 + |logCounting f ⊤ 1|) / Real.log r +
        (Real.log 2 / Real.log r + Real.log (Real.log r) / Real.log r) + (σ : ℝ))
        atTop (𝓝 (σ : ℝ)) := by
      simpa using ((tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add
        ((tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add
          (hlog_comp.comp Real.tendsto_log_atTop))).add tendsto_const_nhds
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_gt_atTop (Real.exp 1), (eventually_lt_of_limsup_lt hσ_gt).mono
      fun _ hr ↦ lt_of_ofReal_lt_coe hr, hlim.eventually (Iio_mem_nhds
        (by exact_mod_cast hσ_lt : (σ : ℝ) < (b : ℝ)))] with r hr_exp hr_un hlim_lt
    have hr1 : 1 ≤ r := (Real.one_le_exp zero_le_one).trans hr_exp.le
    have hlog_gt1 : 1 < Real.log r := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hr_exp
    have hlog_pos : 0 < Real.log r := zero_lt_one.trans hlog_gt1
    have hN_le := logCounting_sub_le_unintegratedCounting_mul_log_div f one_pos hr1
    rw [div_one] at hN_le
    let C₁ : ℝ := 1 + |logCounting f ⊤ 1|; let n₁ : ℝ := max (unintegratedCounting f r) 1
    have hC1 : 1 ≤ C₁ := by dsimp [C₁]; linarith [abs_nonneg (logCounting f ⊤ 1)]
    have hN_tot : logCounting f ⊤ r ≤ C₁ * (Real.log r + 1) * n₁ := by
      have h1 := mul_le_mul_of_nonneg_right ((le_max_left (unintegratedCounting f r) 1).trans
        (le_mul_of_one_le_left (by positivity) hC1)) hlog_pos.le
      have h2 : logCounting f ⊤ 1 ≤ C₁ * n₁ := (le_abs_self _ |>.trans (by
        linarith : |logCounting f ⊤ 1| ≤ C₁)).trans (le_mul_of_one_le_right (by positivity)
        (le_max_right _ _))
      linarith [show C₁ * (Real.log r + 1) * n₁ = C₁ * n₁ * Real.log r + C₁ * n₁ by ring]
    have hpl_max : Real.posLog n₁ ≤ (σ : ℝ) * Real.log r := by
      rcases le_or_gt (unintegratedCounting f r) 1 with h1 | h1
      · rw [show n₁ = 1 from max_eq_right h1, Real.posLog_one]; positivity
      · rw [show n₁ = unintegratedCounting f r from max_eq_left h1.le]
        exact ((div_lt_iff₀ hlog_pos).mp hr_un).le
    have hpl_log1 : Real.posLog (Real.log r + 1) ≤ Real.log 2 + Real.log (Real.log r) := by
      rw [posLog_eq_log_of_one_le (by linarith), ← Real.log_mul (by norm_num) hlog_pos.ne']
      exact Real.log_le_log (by linarith) (by linarith)
    have hpl_tot : Real.posLog (logCounting f ⊤ r) ≤
        Real.posLog C₁ + (Real.log 2 + Real.log (Real.log r)) + (σ : ℝ) * Real.log r := by
      have h1 := (Real.posLog_le_posLog (by linarith [logCounting_nonneg (f := f) (e := ⊤) hr1])
        hN_tot).trans Real.posLog_mul
      linarith [Real.posLog_mul (x := C₁) (y := Real.log r + 1)]
    have h3 : (Real.posLog C₁ + (Real.log 2 + Real.log (Real.log r)) + (σ : ℝ) * Real.log r) /
        Real.log r = Real.posLog C₁ / Real.log r +
          (Real.log 2 / Real.log r + Real.log (Real.log r) / Real.log r) + (σ : ℝ) := by
      field_simp [hlog_pos.ne']
    exact (ENNReal.ofReal_le_ofReal (((div_le_div_of_nonneg_right hpl_tot
      hlog_pos.le).trans_eq h3).trans (Set.mem_Iio.mp hlim_lt).le)).trans_eq
        ENNReal.ofReal_coe_nnreal
  · refine limsup_ofReal_div_log_le_of_eventually (C := (Real.log 2)⁻¹) (K := 0) (lam := 2)
      two_pos ((eventually_ge_atTop (1 : ℝ)).mono fun r _ ↦ unintegratedCounting_nonneg f r)
      ((eventually_ge_atTop (1 : ℝ)).mono fun r hr1 ↦ ?_)
    have hr : 0 < r := zero_lt_one.trans_le hr1
    have hlow := unintegratedCounting_mul_log_div_le_logCounting_sub f hr (by linarith : r ≤ 2 * r)
    rw [show 2 * r / r = 2 by field_simp [hr.ne']] at hlow
    have hdiv : unintegratedCounting f r ≤ (Real.log 2)⁻¹ * logCounting f ⊤ (2 * r) := by
      rw [inv_mul_eq_div, le_div_iff₀ (Real.log_pos one_lt_two)]
      linarith [logCounting_nonneg (f := f) (e := ⊤) hr1]
    linarith
/-- `poleConvergenceExponent f ≤ nevanlinnaOrder f` for every `f : ℂ → E`. -/
theorem poleConvergenceExponent_le_nevanlinnaOrder (f : ℂ → E) :
    poleConvergenceExponent f ≤ nevanlinnaOrder f := by
  rw [poleConvergenceExponent_def, nevanlinnaOrder_eq_limsup]
  refine limsup_le_limsup ((eventually_ge_atTop (1 : ℝ)).mono fun r hr1 ↦ ?_)
    (by isBoundedDefault) (by isBoundedDefault)
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (Real.log_nonneg hr1))
  refine Real.posLog_le_posLog (by linarith [logCounting_nonneg (f := f) (e := ⊤) hr1]) ?_
  have hm : 0 ≤ proximity f ⊤ r := proximity_nonneg r
  change logCounting f ⊤ r ≤ proximity f ⊤ r + logCounting f ⊤ r; linarith
end Definitions

/-! ### Section 3: Asymptotic Growth Extraction Lemmas -/

section Asymptotics
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- If `nevanlinnaOrder f < ⊤` and `ε > 0`, then eventually
`characteristic f ⊤ r ≤ r ^ ((nevanlinnaOrder f).toReal + ε)`. -/
theorem eventually_characteristic_le_rpow {f : ℂ → E} (hfin : nevanlinnaOrder f < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, characteristic f ⊤ r ≤ r ^ ((nevanlinnaOrder f).toReal + ε) := by
  lift nevanlinnaOrder f to ℝ≥0 using hfin.ne with ρ hρ
  obtain ⟨C, _, hC⟩ :=
    ((nevanlinnaOrder_le_coe_iff.mp hρ.ge) ((ρ : ℝ) + ε / 2) (by linarith)).exists_pos
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (1 : ℝ), hC.bound,
    (by simpa using (tendsto_rpow_neg_atTop (half_pos hε)).const_mul C :
      Tendsto (fun r : ℝ ↦ C * r ^ (-(ε / 2))) atTop (𝓝 0)).eventually
        (Iio_mem_nhds zero_lt_one)] with r hr_pos hr1 hCr hC_lt
  rw [Real.norm_of_nonneg (characteristic_nonneg hr1),
    Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _)] at hCr
  have h1 : C * r ^ ((ρ : ℝ) + ε / 2) ≤ 1 * r ^ ((ρ : ℝ) + ε) := by
    rw [show r ^ ((ρ : ℝ) + ε / 2) = r ^ (-(ε / 2)) * r ^ ((ρ : ℝ) + ε) by
      rw [← Real.rpow_add hr_pos]; congr 1; ring, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Set.mem_Iio.mp hC_lt).le (Real.rpow_nonneg hr_pos.le _)
  simpa [hρ.symm] using hCr.trans (by linarith)
private lemma eventually_rpow_le_characteristic_of_lt {f : ℂ → E} {τ : ℝ} (hτ : 0 ≤ τ)
    (hlt : ENNReal.ofReal τ < lowerOrder f) : ∀ᶠ r : ℝ in atTop, r ^ τ ≤ characteristic f ⊤ r := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_lt_of_lt_liminf hlt] with r hr1 hr_lt
  exact rpow_le_of_mul_log_lt_posLog hr1 hτ (characteristic_nonneg hr1.le)
    ((lt_div_iff₀ (Real.log_pos hr1)).mp (by
      by_contra! hle; exact not_le.mpr hr_lt (ENNReal.ofReal_le_ofReal hle)))
/-- If `0 < lowerOrder f < ⊤` and `ε > 0`, then eventually
`r ^ ((lowerOrder f).toReal - ε) ≤ characteristic f ⊤ r`. -/
theorem eventually_rpow_le_characteristic {f : ℂ → E} (hpos : 0 < lowerOrder f)
    (hfin : lowerOrder f < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, r ^ ((lowerOrder f).toReal - ε) ≤ characteristic f ⊤ r := by
  lift lowerOrder f to ℝ≥0 using hfin.ne with μ hμ
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast (hμ ▸ hpos : (0 : ℝ≥0∞) < μ)
  let δ : ℝ := min ε (μ / 2); have hτ_nn : 0 ≤ (μ : ℝ) - δ := by linarith [min_le_right ε (μ / 2)]
  have hlt : ENNReal.ofReal ((μ : ℝ) - δ) < lowerOrder f := by
    rw [← hμ, ENNReal.ofReal_eq_coe_nnreal hτ_nn]
    exact_mod_cast sub_lt_self (μ : ℝ) (lt_min hε (half_pos hμ_pos))
  refine (eventually_gt_atTop (1 : ℝ)).and (eventually_rpow_le_characteristic_of_lt hτ_nn hlt)
    |>.mono fun r ⟨hr1, hle⟩ ↦ ?_
  simpa [hμ.symm] using
    (Real.rpow_le_rpow_of_exponent_le hr1.le (sub_le_sub_left (min_le_left _ _) _)).trans hle
/-- If `0 < nevanlinnaOrder f < ⊤` and `nevanlinnaType f < ⊤`, then eventually
`characteristic f ⊤ r ≤ ((nevanlinnaType f).toReal + ε) * r ^ (nevanlinnaOrder f).toReal`. -/
theorem eventually_characteristic_le_type_mul {f : ℂ → E} (hpos : 0 < nevanlinnaOrder f)
    (hfin : nevanlinnaOrder f < ⊤) (hτ : nevanlinnaType f < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop,
      characteristic f ⊤ r ≤ ((nevanlinnaType f).toReal + ε) * r ^ (nevanlinnaOrder f).toReal :=
  ((eventually_gt_atTop (0 : ℝ)).and
    (eventually_lt_limsup_toReal_add (nevanlinnaType_eq_of_pos_of_lt_top hpos hfin) hτ hε)).mono
    fun _ ⟨hr, h⟩ ↦ ((div_lt_iff₀ (Real.rpow_pos_of_pos hr _)).mp h).le
/-- If `0 ≤ c` and `ENNReal.ofReal c < lowerType f`, then eventually
`c * r ^ (lowerOrder f).toReal ≤ characteristic f ⊤ r`. -/
theorem eventually_mul_le_characteristic_of_lt_lowerType {f : ℂ → E} {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ENNReal.ofReal c < lowerType f) :
    ∀ᶠ r : ℝ in atTop, c * r ^ (lowerOrder f).toReal ≤ characteristic f ⊤ r := by
  have hord : 0 < lowerOrder f ∧ lowerOrder f < ⊤ :=
    not_not.mp fun h ↦ not_lt_zero (lowerType_eq_zero_of_not h ▸ hc)
  exact ((eventually_gt_atTop (0 : ℝ)).and
    (eventually_lt_of_lt_liminf_ofReal hc0 (lowerType_eq_of_pos_of_lt_top hord.1 hord.2) hc)).mono
    fun _ ⟨hr, h⟩ ↦ ((lt_div_iff₀ (Real.rpow_pos_of_pos hr _)).mp h).le
/-- Special case of `eventually_mul_le_characteristic_of_lt_lowerType` for `0 < lowerType f < ⊤`
and `ε > 0`. -/
theorem eventually_lowerType_sub_mul_le_characteristic {f : ℂ → E} (hτ : lowerType f < ⊤)
    {ε : ℝ} (hε : 0 < ε) (hτ_pos : 0 < lowerType f) :
    ∀ᶠ r : ℝ in atTop,
      max ((lowerType f).toReal - ε) 0 * r ^ (lowerOrder f).toReal ≤ characteristic f ⊤ r := by
  refine eventually_mul_le_characteristic_of_lt_lowerType (le_max_right _ _) ?_
  lift lowerType f to ℝ≥0 using hτ.ne with τ hτ_eq
  have hτ_r : 0 < (τ : ℝ) := by exact_mod_cast (hτ_eq ▸ hτ_pos : (0 : ℝ≥0∞) < τ)
  rw [ENNReal.coe_toReal, ENNReal.ofReal_eq_coe_nnreal (le_max_right _ _)]
  exact_mod_cast max_lt (sub_lt_self (τ : ℝ) hε) hτ_r
/-- If `poleConvergenceExponent f < ⊤` and `ε > 0`, then eventually
`logCounting f ⊤ r ≤ r ^ ((poleConvergenceExponent f).toReal + ε)`. -/
theorem eventually_logCounting_le_rpow {f : ℂ → E} (hfin : poleConvergenceExponent f < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, logCounting f ⊤ r ≤ r ^ ((poleConvergenceExponent f).toReal + ε) :=
  ((eventually_gt_atTop (1 : ℝ)).and
    (eventually_lt_limsup_toReal_add (poleConvergenceExponent_def f) hfin hε)).mono
      fun _ ⟨hr1, hr_lt⟩ ↦ le_rpow_of_posLog_lt_mul_log hr1
        (add_nonneg ENNReal.toReal_nonneg hε.le) ((div_lt_iff₀ (Real.log_pos hr1)).mp hr_lt)
/-- If `ENNReal.ofReal c < nevanlinnaDeficiency f a` with `0 ≤ c`, then eventually
`c * characteristic f ⊤ r ≤ proximity f a r`. -/
theorem eventually_mul_characteristic_le_proximity_of_lt_deficiency {f : ℂ → E} {a : WithTop E}
    {c : ℝ} (hc0 : 0 ≤ c) (hc : ENNReal.ofReal c < nevanlinnaDeficiency f a) :
    ∀ᶠ r : ℝ in atTop, c * characteristic f ⊤ r ≤ proximity f a r := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_lt_of_lt_liminf_ofReal hc0 (nevanlinnaDeficiency_def f a) hc] with r hr1 hr_lt
  have hT_pos : 0 < characteristic f ⊤ r := by
    by_contra! hle; rw [le_antisymm hle (characteristic_nonneg hr1), div_zero] at hr_lt; linarith
  exact ((lt_div_iff₀ hT_pos).mp hr_lt).le

end Asymptotics

/-! ### Section 4: Dominance Stability Laws in `ValueDistribution` -/

section Stability

private lemma mul_inv_eventuallyEq_codiscrete {f g : ℂ → ℂ} (hg : Meromorphic g)
    (hg0 : ¬ (g =ᶠ[codiscrete ℂ] 0)) : (f * g) * g⁻¹ =ᶠ[codiscrete ℂ] f := by
  have hne : {z : ℂ | g z ≠ 0} ∈ codiscrete ℂ := MeromorphicOn.codiscreteWithin_setOfPred_ne_zero
    (U := Set.univ) hg.meromorphicOn fun z _ htop ↦
      hg0 (hg.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩)
  exact (eventually_of_mem hne fun _ hz ↦ hz).mono fun z hz ↦ by
    simp [Pi.mul_apply, Pi.inv_apply, mul_inv_cancel_right₀ hz]
private lemma eventually_abs_characteristic_add_sub_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E}
    (hf : Meromorphic f) (hg : Meromorphic g) :
    ∀ᶠ r : ℝ in atTop,
      |characteristic (f + g) ⊤ r - characteristic f ⊤ r| ≤ characteristic g ⊤ r + Real.log 2 := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have h1 := characteristic_add_top_le hf hg hr
  have h2 := show characteristic f ⊤ r ≤ characteristic (f + g) ⊤ r + characteristic g ⊤ r +
      Real.log 2 by
    conv_lhs => rw [show f = (f + g) + (-g) by ext z; simp]
    simpa [characteristic_neg] using characteristic_add_top_le (hf.add hg) hg.neg hr
  exact abs_le.mpr ⟨by linarith, by linarith⟩
private lemma eventually_abs_characteristic_mul_sub_le {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : Meromorphic g) (hg0 : ¬ (g =ᶠ[codiscrete ℂ] 0)) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ r : ℝ in atTop,
      |characteristic (f * g) ⊤ r - characteristic f ⊤ r| ≤ characteristic g ⊤ r + C := by
  let C := max |Real.log ‖g 0‖| |Real.log ‖meromorphicTrailingCoeffAt g 0‖|
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (le_max_left _ _)
  refine ⟨C, hC0, (eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ ?_⟩
  have h1 := characteristic_mul_top_le_add hf hg hr
  have h2 : characteristic f ⊤ r ≤ characteristic (f * g) ⊤ r + characteristic g⁻¹ ⊤ r := by
    rw [← characteristic_congr_codiscrete (mul_inv_eventuallyEq_codiscrete hg hg0) (by linarith)]
    exact characteristic_mul_top_le_add (hf.mul hg) hg.inv hr
  have hinv : -C ≤ characteristic g ⊤ r - characteristic g⁻¹ ⊤ r :=
    (abs_le.mp (characteristic_sub_characteristic_inv_le hg (R := r))).1
  exact abs_le.mpr ⟨by linarith, by linarith⟩
private lemma tendsto_characteristic_add_const_div_rpow_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℂ → E} {ρ : ℝ} (hρ : 0 < ρ)
    (hlt : nevanlinnaOrder g < ENNReal.ofReal ρ) (C : ℝ) :
    Tendsto (fun r : ℝ ↦ (characteristic g ⊤ r + C) / r ^ ρ) atTop (𝓝 0) := by
  have hg_fin : nevanlinnaOrder g < ⊤ := hlt.trans ENNReal.ofReal_lt_top
  have hg_lt : (nevanlinnaOrder g).toReal < ρ := not_le.mp fun hle ↦
    not_le.mpr hlt ((ENNReal.ofReal_toReal hg_fin.ne) ▸ ENNReal.ofReal_le_ofReal hle)
  exact tendsto_add_const_div_rpow_zero_of_le hρ (by linarith) characteristic_eventually_nonneg
    (eventually_characteristic_le_rpow hg_fin (half_pos (sub_pos.mpr hg_lt))) C
private lemma lowerOrder_eq_of_abs_characteristic_sub_le {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    {h f : ℂ → E₁} {g : ℂ → E₂} (hlt : nevanlinnaOrder g < lowerOrder f) {C : ℝ}
    (habs : ∀ᶠ r : ℝ in atTop,
      |characteristic h ⊤ r - characteristic f ⊤ r| ≤ characteristic g ⊤ r + C) :
    lowerOrder h = lowerOrder f := by
  obtain ⟨σ, hσ_gt, hσ_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  have hg_fin : nevanlinnaOrder g < ⊤ := hlt.trans_le le_top
  have hg_lt : (nevanlinnaOrder g).toReal < (σ : ℝ) := by
    rw [← ENNReal.ofReal_toReal hg_fin.ne] at hσ_gt; exact lt_of_ofReal_lt_coe hσ_gt
  let ε : ℝ := ((σ : ℝ) - (nevanlinnaOrder g).toReal) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := by linarith [ENNReal.toReal_nonneg (a := nevanlinnaOrder g)]
  have hσρ : (nevanlinnaOrder g).toReal + ε < (σ : ℝ) := by dsimp [ε]; linarith
  have hsmall : ∀ᶠ r : ℝ in atTop,
      characteristic g ⊤ r + C ≤ (1 / 2 : ℝ) * characteristic f ⊤ r := by
    have hdiv_lt := tendsto_add_const_div_rpow_zero_of_le hσ_pos hσρ
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ hr ↦ Real.rpow_nonneg hr _)
      (Eventually.of_forall fun _ ↦ le_rfl) C
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_characteristic_le_rpow hg_fin hε,
      eventually_rpow_le_characteristic_of_lt σ.coe_nonneg (by rwa [ENNReal.ofReal_coe_nnreal]),
      hdiv_lt.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with r hr1 hgr hfr hlt2
    have hmul := (div_le_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hr1) _)).mp
      (Set.mem_Iio.mp hlt2).le
    nlinarith
  have hev_le : ∀ᶠ r : ℝ in atTop, characteristic h ⊤ r ≤ 2 * characteristic f ⊤ r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), habs, hsmall] with r hr1 h1 h2
    linarith [characteristic_nonneg (f := f) (a := ⊤) hr1, (abs_le.mp h1).2]
  have hev_ge : ∀ᶠ r : ℝ in atTop, characteristic f ⊤ r ≤ 2 * characteristic h ⊤ r := by
    filter_upwards [habs, hsmall] with r h1 h2; linarith [(abs_le.mp h1).1]
  exact le_antisymm
    (liminf_ofReal_div_log_le_of_eventually (C := 2) (K := 0) (lam := 1) one_pos
      characteristic_eventually_nonneg (hev_le.mono fun _ h ↦ by simpa using h))
    (liminf_ofReal_div_log_le_of_eventually (C := 2) (K := 0) (lam := 1) one_pos
      characteristic_eventually_nonneg (hev_ge.mono fun _ h ↦ by simpa using h))
/-- Inversion invariance of the Nevanlinna lower order for meromorphic functions on `ℂ`. -/
@[simp] theorem lowerOrder_inv {f : ℂ → ℂ} (hf : Meromorphic f) :
    lowerOrder f⁻¹ = lowerOrder f := by
  have hle : ∀ {h : ℂ → ℂ}, Meromorphic h → lowerOrder h⁻¹ ≤ lowerOrder h := fun {h} hh ↦
    liminf_ofReal_div_log_le_of_eventually (C := 1)
      (K := max |Real.log ‖h 0‖| |Real.log ‖meromorphicTrailingCoeffAt h 0‖|) (lam := 1) one_pos
      characteristic_eventually_nonneg (Eventually.of_forall fun r ↦ by
        have := (abs_le.mp (characteristic_sub_characteristic_inv_le hh (R := r))).1
        simp only [one_mul]; linarith)
  exact le_antisymm (hle hf) (by simpa using hle hf.inv)
/-- Shift invariance of the Nevanlinna lower order for meromorphic functions on `ℂ`. -/
@[simp] theorem lowerOrder_shift {f : ℂ → ℂ} (hf : Meromorphic f) (c : ℂ) :
    lowerOrder (fun z ↦ f (z + c)) = lowerOrder f := by
  obtain ⟨K₁, _, hK₁⟩ :=
    exists_characteristic_shift_top_eventuallyLE hf c (by norm_num : (1 : ℝ) < 2)
  obtain ⟨K₂, _, hK₂⟩ :=
    exists_characteristic_top_le_shift_eventually hf c (by norm_num : (1 : ℝ) < 2)
  exact le_antisymm
    (liminf_ofReal_div_log_le_of_eventually (C := 1) (K := K₁) (lam := 2) two_pos
      characteristic_eventually_nonneg (hK₁.mono fun _ h ↦ by simpa using h))
    (liminf_ofReal_div_log_le_of_eventually (C := 1) (K := K₂) (lam := 2) two_pos
      characteristic_eventually_nonneg (hK₂.mono fun _ h ↦ by simpa using h))
/-- Dominance stability of `nevanlinnaOrder` under addition. -/
theorem nevanlinnaOrder_add_eq_left_of_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} (hf : Meromorphic f) (hg : Meromorphic g)
    (hlt : nevanlinnaOrder g < nevanlinnaOrder f) :
    nevanlinnaOrder (f + g) = nevanlinnaOrder f := by
  refine le_antisymm ((nevanlinnaOrder_add_le hf hg).trans (max_eq_left hlt.le).le) ?_
  have hle : nevanlinnaOrder f ≤ max (nevanlinnaOrder (f + g)) (nevanlinnaOrder g) := by
    rw [show f = (f + g) + (-g) by ext z; simp]
    simpa [nevanlinnaOrder_neg] using nevanlinnaOrder_add_le (hf.add hg) hg.neg
  exact le_of_not_gt fun hgt ↦ (hle.trans_lt (max_lt hgt hlt)).false
/-- Dominance stability of `nevanlinnaOrder` under multiplication by a non-codiscretely-zero
function of strictly smaller order. -/
theorem nevanlinnaOrder_mul_eq_left_of_lt {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : Meromorphic g) (hlt : nevanlinnaOrder g < nevanlinnaOrder f)
    (hg0 : ¬ (g =ᶠ[codiscrete ℂ] 0)) : nevanlinnaOrder (f * g) = nevanlinnaOrder f := by
  refine le_antisymm ((nevanlinnaOrder_mul_le hf hg).trans (max_eq_left hlt.le).le) ?_
  have hle : nevanlinnaOrder f ≤ max (nevanlinnaOrder (f * g)) (nevanlinnaOrder g) := by
    rw [← nevanlinnaOrder_congr_codiscrete (mul_inv_eventuallyEq_codiscrete (f := f) hg hg0)]
    exact (nevanlinnaOrder_mul_le (hf.mul hg) hg.inv).trans (by rw [nevanlinnaOrder_inv hg])
  exact le_of_not_gt fun hgt ↦ (hle.trans_lt (max_lt hgt hlt)).false
/-- Dominance stability of `lowerOrder` under addition. -/
theorem lowerOrder_add_eq_left_of_nevanlinnaOrder_lt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E} (hf : Meromorphic f)
    (hg : Meromorphic g) (hlt : nevanlinnaOrder g < lowerOrder f) :
    lowerOrder (f + g) = lowerOrder f :=
  lowerOrder_eq_of_abs_characteristic_sub_le hlt (eventually_abs_characteristic_add_sub_le hf hg)
/-- Dominance stability of `lowerOrder` under multiplication. -/
theorem lowerOrder_mul_eq_left_of_nevanlinnaOrder_lt {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : Meromorphic g) (hlt : nevanlinnaOrder g < lowerOrder f)
    (hg0 : ¬ (g =ᶠ[codiscrete ℂ] 0)) : lowerOrder (f * g) = lowerOrder f :=
  let ⟨_, _, hC⟩ := eventually_abs_characteristic_mul_sub_le hf hg hg0
  lowerOrder_eq_of_abs_characteristic_sub_le hlt hC
/-- Dominance stability of `nevanlinnaType` under addition. -/
theorem nevanlinnaType_add_of_nevanlinnaOrder_lt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E} (hf : Meromorphic f)
    (hg : Meromorphic g) (hpos : 0 < nevanlinnaOrder f) (hfin : nevanlinnaOrder f < ⊤)
    (hlt : nevanlinnaOrder g < nevanlinnaOrder f) : nevanlinnaType (f + g) = nevanlinnaType f := by
  have hord := nevanlinnaOrder_add_eq_left_of_lt hf hg hlt
  rw [nevanlinnaType_eq_of_pos_of_lt_top (hord ▸ hpos) (hord ▸ hfin),
    nevanlinnaType_eq_of_pos_of_lt_top hpos hfin]
  exact limsup_ofReal_div_rpow_eq hord (eventually_abs_characteristic_add_sub_le hf hg)
    (tendsto_characteristic_add_const_div_rpow_zero (ENNReal.toReal_pos hpos.ne' hfin.ne)
      (by rwa [ENNReal.ofReal_toReal hfin.ne]) (Real.log 2))
/-- Dominance stability of `nevanlinnaType` under multiplication. -/
theorem nevanlinnaType_mul_of_nevanlinnaOrder_lt {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : Meromorphic g) (hpos : 0 < nevanlinnaOrder f) (hfin : nevanlinnaOrder f < ⊤)
    (hlt : nevanlinnaOrder g < nevanlinnaOrder f) (hg0 : ¬ (g =ᶠ[codiscrete ℂ] 0)) :
    nevanlinnaType (f * g) = nevanlinnaType f := by
  have hord := nevanlinnaOrder_mul_eq_left_of_lt hf hg hlt hg0
  rw [nevanlinnaType_eq_of_pos_of_lt_top (hord ▸ hpos) (hord ▸ hfin),
    nevanlinnaType_eq_of_pos_of_lt_top hpos hfin]
  obtain ⟨C, _, hC⟩ := eventually_abs_characteristic_mul_sub_le hf hg hg0
  exact limsup_ofReal_div_rpow_eq hord hC (tendsto_characteristic_add_const_div_rpow_zero
    (ENNReal.toReal_pos hpos.ne' hfin.ne) (by rwa [ENNReal.ofReal_toReal hfin.ne]) C)
/-- Dominance stability of `lowerType` under addition. -/
theorem lowerType_add_of_nevanlinnaOrder_lt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E} (hf : Meromorphic f)
    (hg : Meromorphic g) (hpos : 0 < lowerOrder f) (hfin : lowerOrder f < ⊤)
    (hlt : nevanlinnaOrder g < lowerOrder f) : lowerType (f + g) = lowerType f := by
  have hord := lowerOrder_add_eq_left_of_nevanlinnaOrder_lt hf hg hlt
  rw [lowerType_eq_of_pos_of_lt_top (hord ▸ hpos) (hord ▸ hfin),
    lowerType_eq_of_pos_of_lt_top hpos hfin]
  exact liminf_ofReal_div_rpow_eq hord (eventually_abs_characteristic_add_sub_le hf hg)
    (tendsto_characteristic_add_const_div_rpow_zero (ENNReal.toReal_pos hpos.ne' hfin.ne)
      (by rwa [ENNReal.ofReal_toReal hfin.ne]) (Real.log 2))
/-- Dominance stability of `lowerType` under multiplication. -/
theorem lowerType_mul_of_nevanlinnaOrder_lt {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : Meromorphic g) (hpos : 0 < lowerOrder f) (hfin : lowerOrder f < ⊤)
    (hlt : nevanlinnaOrder g < lowerOrder f) (hg0 : ¬ (g =ᶠ[codiscrete ℂ] 0)) :
    lowerType (f * g) = lowerType f := by
  have hord := lowerOrder_mul_eq_left_of_nevanlinnaOrder_lt hf hg hlt hg0
  rw [lowerType_eq_of_pos_of_lt_top (hord ▸ hpos) (hord ▸ hfin),
    lowerType_eq_of_pos_of_lt_top hpos hfin]
  obtain ⟨C, _, hC⟩ := eventually_abs_characteristic_mul_sub_le hf hg hg0
  exact liminf_ofReal_div_rpow_eq hord hC (tendsto_characteristic_add_const_div_rpow_zero
    (ENNReal.toReal_pos hpos.ne' hfin.ne) (by rwa [ENNReal.ofReal_toReal hfin.ne]) C)
end Stability
end ValueDistribution

namespace Complex
section MaxModInvariants
variable {E : Type*} [NormedAddCommGroup E]

/-- Maximum-modulus order `ρ_M(f) ∈ [0, ∞]` of `f : ℂ → E`. -/
noncomputable def maxModOrder (f : ℂ → E) : ℝ≥0∞ :=
  limsup (fun r : ℝ ↦ ENNReal.ofReal (Real.posLog (Real.posLog (maxMod f r)) / Real.log r)) atTop
theorem maxModOrder_def (f : ℂ → E) : maxModOrder f = limsup
    (fun r : ℝ ↦ ENNReal.ofReal (Real.posLog (Real.posLog (maxMod f r)) / Real.log r))
      atTop := by rfl
/-- Maximum-modulus lower order `μ_M(f) ∈ [0, ∞]` of `f : ℂ → E`. -/
noncomputable def maxModLowerOrder (f : ℂ → E) : ℝ≥0∞ :=
  liminf (fun r : ℝ ↦ ENNReal.ofReal (Real.posLog (Real.posLog (maxMod f r)) / Real.log r)) atTop
theorem maxModLowerOrder_def (f : ℂ → E) : maxModLowerOrder f = liminf
    (fun r : ℝ ↦ ENNReal.ofReal (Real.posLog (Real.posLog (maxMod f r)) / Real.log r))
      atTop := by rfl
/-- Maximum-modulus type `τ_M(f) ∈ [0, ∞]` (`0` unless `0 < maxModOrder f < ⊤`). -/
noncomputable def maxModType (f : ℂ → E) : ℝ≥0∞ :=
  if 0 < maxModOrder f ∧ maxModOrder f < ⊤ then
    limsup (fun r ↦ ENNReal.ofReal (Real.posLog (maxMod f r) / r ^ (maxModOrder f).toReal)) atTop
  else 0
theorem maxModType_def (f : ℂ → E) : maxModType f =
    if 0 < maxModOrder f ∧ maxModOrder f < ⊤ then
      limsup (fun r : ℝ ↦ ENNReal.ofReal (Real.posLog (maxMod f r) / r ^ (maxModOrder f).toReal))
        atTop else 0 := by rfl
theorem maxModType_eq_of_pos_of_lt_top {f : ℂ → E} (hpos : 0 < maxModOrder f)
    (hfin : maxModOrder f < ⊤) : maxModType f = limsup (fun r : ℝ ↦
      ENNReal.ofReal (Real.posLog (maxMod f r) / r ^ (maxModOrder f).toReal)) atTop := by
  exact ite_eq_left ⟨hpos, hfin⟩
theorem maxModType_eq_zero_of_not {f : ℂ → E}
    (h : ¬ (0 < maxModOrder f ∧ maxModOrder f < ⊤)) : maxModType f = 0 := by exact ite_eq_right h
/-- Maximum-modulus lower type `τ̲_M(f) ∈ [0, ∞]` (`0` unless `0 < maxModLowerOrder f < ⊤`). -/
noncomputable def maxModLowerType (f : ℂ → E) : ℝ≥0∞ :=
  if 0 < maxModLowerOrder f ∧ maxModLowerOrder f < ⊤ then
    liminf (fun r : ℝ ↦ ENNReal.ofReal
      (Real.posLog (maxMod f r) / r ^ (maxModLowerOrder f).toReal)) atTop else 0
theorem maxModLowerType_def (f : ℂ → E) : maxModLowerType f =
    if 0 < maxModLowerOrder f ∧ maxModLowerOrder f < ⊤ then
      liminf (fun r : ℝ ↦ ENNReal.ofReal
        (Real.posLog (maxMod f r) / r ^ (maxModLowerOrder f).toReal)) atTop else 0 := by rfl
theorem maxModLowerType_eq_of_pos_of_lt_top {f : ℂ → E} (hpos : 0 < maxModLowerOrder f)
    (hfin : maxModLowerOrder f < ⊤) : maxModLowerType f = liminf (fun r : ℝ ↦
      ENNReal.ofReal (Real.posLog (maxMod f r) / r ^ (maxModLowerOrder f).toReal)) atTop := by
  exact ite_eq_left ⟨hpos, hfin⟩
theorem maxModLowerType_eq_zero_of_not {f : ℂ → E}
    (h : ¬ (0 < maxModLowerOrder f ∧ maxModLowerOrder f < ⊤)) : maxModLowerType f = 0 := by
  exact ite_eq_right h
/-- `Complex.maxModLowerOrder f ≤ Complex.maxModOrder f`. -/
theorem maxModLowerOrder_le_maxModOrder (f : ℂ → E) : maxModLowerOrder f ≤ maxModOrder f := by
  rw [maxModLowerOrder_def, maxModOrder_def]; exact Filter.liminf_le_limsup
@[simp] theorem maxModOrder_const (c : E) : maxModOrder (fun _ : ℂ ↦ c) = 0 := by
  rw [maxModOrder_def, limsup_congr ((eventually_ge_atTop (0 : ℝ)).mono fun r hr ↦ show
    _ = ENNReal.ofReal (Real.posLog (Real.posLog ‖c‖) / Real.log r) from by rw [maxMod_const c hr])]
  simpa [Function.comp_def] using (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)).limsup_eq
@[simp] theorem maxModLowerOrder_const (c : E) : maxModLowerOrder (fun _ : ℂ ↦ c) = 0 :=
  nonpos_iff_eq_zero.mp ((maxModLowerOrder_le_maxModOrder _).trans_eq (maxModOrder_const c))
@[simp] theorem maxModType_const (c : E) : maxModType (fun _ : ℂ ↦ c) = 0 :=
  maxModType_eq_zero_of_not (by simp)
@[simp] theorem maxModLowerType_const (c : E) : maxModLowerType (fun _ : ℂ ↦ c) = 0 :=
  maxModLowerType_eq_zero_of_not (by simp)
@[simp] theorem maxModType_zero : maxModType (0 : ℂ → E) = 0 := maxModType_const (0 : E)
@[simp] theorem maxModLowerType_zero : maxModLowerType (0 : ℂ → E) = 0 := maxModLowerType_const 0
/-- If `maxModOrder f < ⊤`, then eventually
`maxMod f r ≤ Real.exp (r ^ ((maxModOrder f).toReal + ε))`. -/
theorem eventually_maxMod_le_exp_rpow {f : ℂ → E} (hfin : maxModOrder f < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, maxMod f r ≤ Real.exp (r ^ ((maxModOrder f).toReal + ε)) :=
  ((eventually_gt_atTop (1 : ℝ)).and
    (eventually_lt_limsup_toReal_add (maxModOrder_def f) hfin hε)).mono fun _ ⟨hr1, hr_lt⟩ ↦
      le_exp_of_posLog_le (Real.rpow_nonneg (zero_lt_one.trans hr1).le _)
        (le_rpow_of_posLog_lt_mul_log hr1 (add_nonneg ENNReal.toReal_nonneg hε.le)
          ((div_lt_iff₀ (Real.log_pos hr1)).mp hr_lt))
/-- If `0 < maxModLowerOrder f < ⊤`, then eventually
`Real.exp (r ^ ((maxModLowerOrder f).toReal - ε)) ≤ maxMod f r`. -/
theorem eventually_exp_rpow_le_maxMod {f : ℂ → E} (hpos : 0 < maxModLowerOrder f)
    (hfin : maxModLowerOrder f < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, Real.exp (r ^ ((maxModLowerOrder f).toReal - ε)) ≤ maxMod f r := by
  lift maxModLowerOrder f to ℝ≥0 using hfin.ne with μ hμ
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast (hμ ▸ hpos : (0 : ℝ≥0∞) < μ)
  let δ : ℝ := min ε (μ / 2); have hτ_nn : 0 ≤ (μ : ℝ) - δ := by linarith [min_le_right ε (μ / 2)]
  let τ : ℝ≥0 := ⟨(μ : ℝ) - δ, hτ_nn⟩
  have hlt : (τ : ℝ≥0∞) < maxModLowerOrder f := by
    rw [← hμ]; exact_mod_cast sub_lt_self (μ : ℝ) (lt_min hε (half_pos hμ_pos))
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_lt_of_lt_liminf hlt] with r hr1 hr_lt
  have hpl1_ge := rpow_le_of_mul_log_lt_posLog hr1 τ.coe_nonneg Real.posLog_nonneg
    ((lt_div_iff₀ (Real.log_pos hr1)).mp (coe_lt_ofReal_imp hr_lt))
  have hr_le : r ^ ((μ : ℝ) - ε) ≤ r ^ (τ : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hr1.le (sub_le_sub_left (min_le_left _ _) _)
  have hM_gt1 : 1 < maxMod f r := by
    by_contra! hle1
    rw [(Real.posLog_eq_zero_iff _).mpr (by rwa [abs_of_nonneg (maxMod_nonneg f r)])] at hpl1_ge
    linarith [Real.rpow_pos_of_pos (zero_lt_one.trans hr1) (τ : ℝ)]
  rw [posLog_eq_log_of_one_le hM_gt1.le] at hpl1_ge
  have hexp := Real.exp_le_exp.mpr (hr_le.trans hpl1_ge)
  rw [Real.exp_log (zero_lt_one.trans hM_gt1)] at hexp; simpa [← hμ] using hexp
/-- If `0 < maxModOrder f < ⊤` and `maxModType f < ⊤`, then eventually
`maxMod f r ≤ Real.exp (((maxModType f).toReal + ε) * r ^ (maxModOrder f).toReal)`. -/
theorem eventually_maxMod_le_exp_type_mul {f : ℂ → E} (hpos : 0 < maxModOrder f)
    (hfin : maxModOrder f < ⊤) (hτ : maxModType f < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop,
      maxMod f r ≤ Real.exp (((maxModType f).toReal + ε) * r ^ (maxModOrder f).toReal) :=
  ((eventually_gt_atTop (0 : ℝ)).and
    (eventually_lt_limsup_toReal_add (maxModType_eq_of_pos_of_lt_top hpos hfin) hτ hε)).mono
    fun _ ⟨hr_pos, hr_lt⟩ ↦ le_exp_of_posLog_le (mul_nonneg (add_nonneg ENNReal.toReal_nonneg hε.le)
      (Real.rpow_nonneg hr_pos.le _)) ((div_lt_iff₀ (Real.rpow_pos_of_pos hr_pos _)).mp hr_lt).le
/-- If `0 < c` and `ENNReal.ofReal c < maxModLowerType f`, then eventually
`Real.exp (c * r ^ (maxModLowerOrder f).toReal) ≤ maxMod f r`. -/
theorem eventually_exp_mul_le_maxMod_of_lt_lowerType {f : ℂ → E} {c : ℝ} (hc0 : 0 < c)
    (hc : ENNReal.ofReal c < maxModLowerType f) :
    ∀ᶠ r : ℝ in atTop, Real.exp (c * r ^ (maxModLowerOrder f).toReal) ≤ maxMod f r := by
  have hord : 0 < maxModLowerOrder f ∧ maxModLowerOrder f < ⊤ :=
    not_not.mp fun h ↦ not_lt_zero (maxModLowerType_eq_zero_of_not h ▸ hc)
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_lt_of_lt_liminf_ofReal hc0.le
    (maxModLowerType_eq_of_pos_of_lt_top hord.1 hord.2) hc] with r hr_pos hr_lt
  have hpl_gt := (lt_div_iff₀ (Real.rpow_pos_of_pos hr_pos _)).mp hr_lt
  have hM_gt1 : 1 < maxMod f r := by
    by_contra! hle1
    rw [(Real.posLog_eq_zero_iff _).mpr (by rwa [abs_of_nonneg (maxMod_nonneg f r)])] at hpl_gt
    linarith [mul_pos hc0 (Real.rpow_pos_of_pos hr_pos (maxModLowerOrder f).toReal)]
  rw [posLog_eq_log_of_one_le hM_gt1.le] at hpl_gt
  have hexp := Real.exp_lt_exp.mpr hpl_gt
  rw [Real.exp_log (zero_lt_one.trans hM_gt1)] at hexp; exact hexp.le
end MaxModInvariants

section EntireEquivalence
private lemma differentiable_polynomial_eval (P : ℂ[X]) : Differentiable ℂ P.eval := by
  rw [show P.eval = fun z ↦ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * z ^ i from
    funext P.eval_eq_sum_range]; fun_prop
/-- For an entire function `f : ℂ → ℂ`, `T(r, f) ≤ posLog M(r, f)` for all `0 ≤ r`. -/
theorem characteristic_top_le_posLog_maxMod {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r : ℝ}
    (hr : 0 ≤ r) : ValueDistribution.characteristic f ⊤ r ≤ Real.posLog (maxMod f r) := by
  rw [ValueDistribution.characteristic_top_eq_proximity_of_differentiable hf r,
    ValueDistribution.proximity_top]
  have hm : Meromorphic f := fun z ↦ (hf.analyticAt z).meromorphicAt
  refine circleAverage_mono_on_of_le_circle hm.meromorphicOn.circleIntegrable_posLog_norm
    fun z hz ↦ Real.posLog_le_posLog (by linarith [norm_nonneg (f z)])
      (norm_le_maxMod_of_norm_le hf <| by
        have hnorm : ‖z‖ = |r| := by simpa [mem_sphere_zero_iff_norm] using hz
        rw [abs_of_nonneg hr] at hnorm; exact hnorm.le)
/-- For an entire function `f : ℂ → ℂ` and `0 ≤ r < R`,
`posLog M(r, f) ≤ ((R + r) / (R - r)) * T(R, f)`. -/
theorem posLog_maxMod_le_characteristic_mul {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) :
    Real.posLog (maxMod f r) ≤ (R + r) / (R - r) * ValueDistribution.characteristic f ⊤ R := by
  obtain ⟨z, hz, hzeq⟩ := exists_mem_sphere_norm_eq_maxMod hf.continuous hr
  have hz_norm : ‖z‖ = r := by simpa [mem_sphere_zero_iff_norm] using hz
  have h1 := ValueDistribution.posLog_norm_le_characteristic_of_differentiable hf z
    (hz_norm.symm ▸ hrR); rwa [hzeq, hz_norm] at h1
private lemma posLog_maxMod_eventually_le_three_mul_characteristic {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) : ∀ᶠ r : ℝ in atTop,
      Real.posLog (maxMod f r) ≤ 3 * ValueDistribution.characteristic f ⊤ (2 * r) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hpj := posLog_maxMod_le_characteristic_mul hf hr.le (by linarith : r < 2 * r)
  rwa [show (2 * r + r) / (2 * r - r) = 3 by field_simp [hr.ne']; ring] at hpj
/-- For every entire function `f : ℂ → ℂ`,
`Complex.maxModOrder f = ValueDistribution.nevanlinnaOrder f`. -/
theorem maxModOrder_eq_nevanlinnaOrder {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    maxModOrder f = ValueDistribution.nevanlinnaOrder f := by
  rw [maxModOrder_def, ValueDistribution.nevanlinnaOrder_eq_limsup]; refine le_antisymm
    (limsup_ofReal_div_log_le_of_eventually (C := 3) (K := 0) (lam := 2) two_pos
      (Eventually.of_forall fun _ ↦ Real.posLog_nonneg)
      ((posLog_maxMod_eventually_le_three_mul_characteristic hf).mono fun _ h ↦ by simpa using h))
    (limsup_le_limsup ((eventually_gt_atTop (1 : ℝ)).mono fun r hr1 ↦
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (Real.posLog_le_posLog
        (by linarith [ValueDistribution.characteristic_nonneg (f := f) (a := ⊤) hr1.le])
        (characteristic_top_le_posLog_maxMod hf (zero_le_one.trans hr1.le)))
        (Real.log_pos hr1).le)) (by isBoundedDefault) (by isBoundedDefault))
/-- For every entire function `f : ℂ → ℂ`,
`Complex.maxModLowerOrder f = ValueDistribution.lowerOrder f`. -/
theorem maxModLowerOrder_eq_lowerOrder {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    maxModLowerOrder f = ValueDistribution.lowerOrder f := by
  rw [maxModLowerOrder_def, ValueDistribution.lowerOrder_def]; refine le_antisymm
    (liminf_ofReal_div_log_le_of_eventually (C := 3) (K := 0) (lam := 2) two_pos
      (Eventually.of_forall fun _ ↦ Real.posLog_nonneg)
      ((posLog_maxMod_eventually_le_three_mul_characteristic hf).mono fun _ h ↦ by simpa using h))
    (liminf_le_liminf ((eventually_gt_atTop (1 : ℝ)).mono fun r hr1 ↦
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (Real.posLog_le_posLog
        (by linarith [ValueDistribution.characteristic_nonneg (f := f) (a := ⊤) hr1.le])
        (characteristic_top_le_posLog_maxMod hf (zero_le_one.trans hr1.le)))
        (Real.log_pos hr1).le)) (by isBoundedDefault) (by isBoundedDefault))
@[simp] theorem maxModOrder_polynomial_eval (P : ℂ[X]) : maxModOrder P.eval = 0 :=
  (maxModOrder_eq_nevanlinnaOrder (differentiable_polynomial_eval P)).trans
    (ValueDistribution.nevanlinnaOrder_polynomial_eval P)
@[simp] theorem maxModLowerOrder_polynomial_eval (P : ℂ[X]) : maxModLowerOrder P.eval = 0 :=
  (maxModLowerOrder_eq_lowerOrder (differentiable_polynomial_eval P)).trans
    (ValueDistribution.lowerOrder_polynomial_eval P)
/-- Dominance stability of `maxModOrder` under addition of entire functions. -/
theorem maxModOrder_add_eq_left_of_lt {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hlt : maxModOrder g < maxModOrder f) :
    maxModOrder (f + g) = maxModOrder f := by
  rw [maxModOrder_eq_nevanlinnaOrder (hf.add hg), maxModOrder_eq_nevanlinnaOrder hf]
  rw [maxModOrder_eq_nevanlinnaOrder hg, maxModOrder_eq_nevanlinnaOrder hf] at hlt
  exact ValueDistribution.nevanlinnaOrder_add_eq_left_of_lt
    (fun z ↦ (hf.analyticAt z).meromorphicAt) (fun z ↦ (hg.analyticAt z).meromorphicAt) hlt
/-- Dominance stability of `maxModLowerOrder` under addition of entire functions. -/
theorem maxModLowerOrder_add_eq_left_of_maxModOrder_lt {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hlt : maxModOrder g < maxModLowerOrder f) :
    maxModLowerOrder (f + g) = maxModLowerOrder f := by
  rw [maxModLowerOrder_eq_lowerOrder (hf.add hg), maxModLowerOrder_eq_lowerOrder hf]
  rw [maxModOrder_eq_nevanlinnaOrder hg, maxModLowerOrder_eq_lowerOrder hf] at hlt
  exact ValueDistribution.lowerOrder_add_eq_left_of_nevanlinnaOrder_lt
    (fun z ↦ (hf.analyticAt z).meromorphicAt) (fun z ↦ (hg.analyticAt z).meromorphicAt) hlt
private lemma tendsto_posLog_maxMod_add_const_div_rpow_zero {g : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hlt : maxModOrder g < ENNReal.ofReal ρ) (C : ℝ) :
    Tendsto (fun r : ℝ ↦ (Real.posLog (maxMod g r) + C) / r ^ ρ) atTop (𝓝 0) := by
  have hg_fin : maxModOrder g < ⊤ := hlt.trans ENNReal.ofReal_lt_top
  have hg_lt : (maxModOrder g).toReal < ρ := by
    rw [← ENNReal.ofReal_toReal hg_fin.ne] at hlt
    by_contra! hle; exact not_le.mpr hlt (ENNReal.ofReal_le_ofReal hle)
  let ε : ℝ := (ρ - (maxModOrder g).toReal) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hσρ : (maxModOrder g).toReal + ε < ρ := by dsimp [ε]; linarith
  refine tendsto_add_const_div_rpow_zero_of_le hρ hσρ
    (Eventually.of_forall fun _ ↦ Real.posLog_nonneg) ?_ C
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_maxMod_le_exp_rpow hg_fin hε]
    with r hr hgr
  have h1 := Real.posLog_le_posLog (neg_one_lt_zero.le.trans (maxMod_nonneg g r)) hgr
  conv_rhs at h1 => rw [Real.posLog_apply, Real.log_exp]
  rwa [max_eq_right (Real.rpow_nonneg hr.le _)] at h1
private lemma eventually_abs_posLog_maxMod_add_sub_le {f g : ℂ → ℂ}
    (hf : Continuous f) (hg : Continuous g) : ∀ᶠ r : ℝ in atTop,
      |Real.posLog (maxMod (f + g) r) - Real.posLog (maxMod f r)| ≤
        Real.posLog (maxMod g r) + Real.log 2 := by
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  have h1 := (Real.posLog_le_posLog (neg_one_lt_zero.le.trans (maxMod_nonneg (f + g) r))
    (maxMod_add_le hf hg hr)).trans Real.posLog_add
  have h2 : Real.posLog (maxMod f r) ≤
      Real.log 2 + Real.posLog (maxMod (f + g) r) + Real.posLog (maxMod g r) := by
    have hsub : maxMod f r ≤ maxMod (f + g) r + maxMod g r := by
      rw [show f = (f + g) + (-g) by ext z; simp]
      simpa [maxMod_neg] using maxMod_add_le (hf.add hg) hg.neg hr
    exact (Real.posLog_le_posLog (neg_one_lt_zero.le.trans (maxMod_nonneg f r)) hsub).trans
      Real.posLog_add
  exact abs_le.mpr ⟨by linarith, by linarith⟩
/-- Dominance stability of `maxModType` under addition of entire functions. -/
theorem maxModType_add_of_maxModOrder_lt {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hpos : 0 < maxModOrder f) (hfin : maxModOrder f < ⊤)
    (hlt : maxModOrder g < maxModOrder f) : maxModType (f + g) = maxModType f := by
  have hord := maxModOrder_add_eq_left_of_lt hf hg hlt
  rw [maxModType_eq_of_pos_of_lt_top (hord ▸ hpos) (hord ▸ hfin),
    maxModType_eq_of_pos_of_lt_top hpos hfin]
  exact limsup_ofReal_div_rpow_eq hord
    (eventually_abs_posLog_maxMod_add_sub_le hf.continuous hg.continuous)
    (tendsto_posLog_maxMod_add_const_div_rpow_zero (ENNReal.toReal_pos hpos.ne' hfin.ne)
      (by rwa [ENNReal.ofReal_toReal hfin.ne]) (Real.log 2))
/-- Dominance stability of `maxModLowerType` under addition of entire functions. -/
theorem maxModLowerType_add_of_maxModOrder_lt {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hpos : 0 < maxModLowerOrder f) (hfin : maxModLowerOrder f < ⊤)
    (hlt : maxModOrder g < maxModLowerOrder f) : maxModLowerType (f + g) = maxModLowerType f := by
  have hord := maxModLowerOrder_add_eq_left_of_maxModOrder_lt hf hg hlt
  rw [maxModLowerType_eq_of_pos_of_lt_top (hord ▸ hpos) (hord ▸ hfin),
    maxModLowerType_eq_of_pos_of_lt_top hpos hfin]
  exact liminf_ofReal_div_rpow_eq hord
    (eventually_abs_posLog_maxMod_add_sub_le hf.continuous hg.continuous)
    (tendsto_posLog_maxMod_add_const_div_rpow_zero (ENNReal.toReal_pos hpos.ne' hfin.ne)
      (by rwa [ENNReal.ofReal_toReal hfin.ne]) (Real.log 2))
private lemma maxModOrder_cexp_neg_eq {h : ℂ → ℂ} (hh : Differentiable ℂ h) :
    maxModOrder (fun z ↦ Complex.exp (-h z)) = maxModOrder (fun z ↦ Complex.exp (h z)) := by
  rw [maxModOrder_eq_nevanlinnaOrder (by fun_prop), maxModOrder_eq_nevanlinnaOrder (by fun_prop),
    show (fun z ↦ Complex.exp (-h z)) = (fun z ↦ Complex.exp (h z))⁻¹ from
      funext fun z ↦ by simp [Complex.exp_neg]]
  exact ValueDistribution.nevanlinnaOrder_inv fun z ↦ (hh.cexp.analyticAt z).meromorphicAt
private lemma not_codiscrete_zero_cexp (h : ℂ → ℂ) (hh : Differentiable ℂ h) :
    ¬ ((fun z ↦ Complex.exp (h z)) =ᶠ[codiscrete ℂ] 0) := fun h0 ↦
  let ⟨_, hz1, hz2⟩ := ((eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.mp h0 0).and
    ((hh.cexp.continuous.continuousAt.eventually_ne (Complex.exp_ne_zero _)).filter_mono
      nhdsWithin_le_nhds)).exists
  hz2 hz1
private lemma eventually_abs_posLog_maxMod_mul_cexp_sub_le {f h : ℂ → ℂ}
    (hf : Continuous f) (hh : Continuous h) : ∀ᶠ r : ℝ in atTop,
      |Real.posLog (maxMod (fun z ↦ f z * Complex.exp (h z)) r) - Real.posLog (maxMod f r)| ≤
        Real.posLog (maxMod (fun z ↦ Complex.exp (h z)) r) +
          Real.posLog (maxMod (fun z ↦ Complex.exp (-h z)) r) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  have h1 : Real.posLog (maxMod (fun z ↦ f z * Complex.exp (h z)) r) ≤
      Real.posLog (maxMod f r) + Real.posLog (maxMod (fun z ↦ Complex.exp (h z)) r) :=
    (Real.posLog_le_posLog (neg_one_lt_zero.le.trans (maxMod_nonneg _ r))
      (maxMod_mul_le hf hh.cexp hr)).trans Real.posLog_mul
  have h2 : Real.posLog (maxMod f r) ≤
      Real.posLog (maxMod (fun z ↦ f z * Complex.exp (h z)) r) +
        Real.posLog (maxMod (fun z ↦ Complex.exp (-h z)) r) :=
    (Real.posLog_le_posLog (neg_one_lt_zero.le.trans (maxMod_nonneg f r)) (by
      conv_lhs => rw [show f = (fun z ↦ f z * Complex.exp (h z)) * fun z ↦ Complex.exp (-h z)
        from funext fun z ↦ by simp [Complex.exp_neg]]
      exact maxMod_mul_le (hf.mul hh.cexp) hh.neg.cexp hr)).trans Real.posLog_mul
  exact abs_le.mpr ⟨by linarith [Real.posLog_nonneg (x := maxMod (fun z ↦ Complex.exp (h z)) r)],
    by linarith [Real.posLog_nonneg (x := maxMod (fun z ↦ Complex.exp (-h z)) r)]⟩
private lemma tendsto_posLog_cexp_mul_error_div_rpow {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    {ρ : ℝ} (hρ : 0 < ρ) (hlt : maxModOrder (fun z ↦ Complex.exp (h z)) < ENNReal.ofReal ρ) :
    Tendsto (fun r : ℝ ↦ (Real.posLog (maxMod (fun z ↦ Complex.exp (h z)) r) +
        Real.posLog (maxMod (fun z ↦ Complex.exp (-h z)) r)) / r ^ ρ) atTop (𝓝 0) := by
  simpa [add_div] using (tendsto_posLog_maxMod_add_const_div_rpow_zero hρ hlt 0).add
    (tendsto_posLog_maxMod_add_const_div_rpow_zero hρ (by rwa [maxModOrder_cexp_neg_eq hh]) 0)
/-- Multiplicative stability of `maxModType` by an exponential factor of strictly lower order. -/
theorem maxModType_mul_cexp_of_maxModOrder_lt {f h : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hh : Differentiable ℂ h) (hpos : 0 < maxModOrder f) (hfin : maxModOrder f < ⊤)
    (hlt : maxModOrder (fun z ↦ Complex.exp (h z)) < maxModOrder f) :
    maxModType (fun z ↦ f z * Complex.exp (h z)) = maxModType f := by
  have he : Differentiable ℂ (fun z ↦ Complex.exp (h z)) := hh.cexp
  have hfe : Differentiable ℂ (fun z ↦ f z * Complex.exp (h z)) := hf.fun_mul he
  have hord : maxModOrder (fun z ↦ f z * Complex.exp (h z)) = maxModOrder f := by
    rw [maxModOrder_eq_nevanlinnaOrder hfe, maxModOrder_eq_nevanlinnaOrder hf]
    rw [maxModOrder_eq_nevanlinnaOrder he, maxModOrder_eq_nevanlinnaOrder hf] at hlt
    exact ValueDistribution.nevanlinnaOrder_mul_eq_left_of_lt
      (fun z ↦ (hf.analyticAt z).meromorphicAt) (fun z ↦ (he.analyticAt z).meromorphicAt)
      hlt (not_codiscrete_zero_cexp h hh)
  rw [maxModType_eq_of_pos_of_lt_top (hord ▸ hpos) (hord ▸ hfin),
    maxModType_eq_of_pos_of_lt_top hpos hfin]
  exact limsup_ofReal_div_rpow_eq hord
    (eventually_abs_posLog_maxMod_mul_cexp_sub_le hf.continuous hh.continuous)
    (tendsto_posLog_cexp_mul_error_div_rpow hh (ENNReal.toReal_pos hpos.ne' hfin.ne)
      (by rwa [ENNReal.ofReal_toReal hfin.ne]))
/-- Multiplicative stability of `maxModLowerType` by an exponential factor of strictly lower
order. -/
theorem maxModLowerType_mul_cexp_of_maxModOrder_lt {f h : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hh : Differentiable ℂ h) (hpos : 0 < maxModLowerOrder f) (hfin : maxModLowerOrder f < ⊤)
    (hlt : maxModOrder (fun z ↦ Complex.exp (h z)) < maxModLowerOrder f) :
    maxModLowerType (fun z ↦ f z * Complex.exp (h z)) = maxModLowerType f := by
  have he : Differentiable ℂ (fun z ↦ Complex.exp (h z)) := hh.cexp
  have hfe : Differentiable ℂ (fun z ↦ f z * Complex.exp (h z)) := hf.fun_mul he
  have hord : maxModLowerOrder (fun z ↦ f z * Complex.exp (h z)) = maxModLowerOrder f := by
    rw [maxModLowerOrder_eq_lowerOrder hfe, maxModLowerOrder_eq_lowerOrder hf]
    rw [maxModOrder_eq_nevanlinnaOrder he, maxModLowerOrder_eq_lowerOrder hf] at hlt
    exact ValueDistribution.lowerOrder_mul_eq_left_of_nevanlinnaOrder_lt
      (fun z ↦ (hf.analyticAt z).meromorphicAt) (fun z ↦ (he.analyticAt z).meromorphicAt)
      hlt (not_codiscrete_zero_cexp h hh)
  rw [maxModLowerType_eq_of_pos_of_lt_top (hord ▸ hpos) (hord ▸ hfin),
    maxModLowerType_eq_of_pos_of_lt_top hpos hfin]
  exact liminf_ofReal_div_rpow_eq hord
    (eventually_abs_posLog_maxMod_mul_cexp_sub_le hf.continuous hh.continuous)
    (tendsto_posLog_cexp_mul_error_div_rpow hh (ENNReal.toReal_pos hpos.ne' hfin.ne)
      (by rwa [ENNReal.ofReal_toReal hfin.ne]))
end EntireEquivalence

section ExponentialWitnesses
private lemma tendsto_posLog_mul_pow_div_log {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℝ ↦ Real.posLog (c * r ^ k) / Real.log r) atTop (𝓝 (k : ℝ)) := by
  have hlim : Tendsto (fun r : ℝ ↦ Real.log c / Real.log r + (k : ℝ)) atTop (𝓝 (k : ℝ)) := by
    simpa using (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add tendsto_const_nhds
  refine hlim.congr' ((eventually_gt_atTop (1 : ℝ)).and
    (((tendsto_pow_atTop (by omega : k ≠ 0)).const_mul_atTop hc).eventually_ge_atTop 1) |>.mono
    fun r ⟨hr1, h1⟩ ↦ ?_)
  dsimp only; rw [posLog_eq_log_of_one_le h1,
    Real.log_mul hc.ne' (pow_pos (zero_lt_one.trans hr1) k).ne', Real.log_pow, add_div,
    mul_div_assoc, div_self (Real.log_pos hr1).ne', mul_one]
private lemma tendsto_posLog_maxMod_cexp_mul_pow_add_div {a : ℂ} (ha : a ≠ 0) {k : ℕ}
    (hk : 1 ≤ k) {h : ℂ → ℂ} (hc : Continuous h)
    (ho : (fun r : ℝ ↦ maxMod h r) =o[atTop] fun r : ℝ ↦ r ^ k) :
    Tendsto (fun r : ℝ ↦ Real.posLog (maxMod (fun z ↦ Complex.exp (a * z ^ k + h z)) r) / r ^ k)
      atTop (𝓝 ‖a‖) := by
  let g : ℂ → ℂ := fun z ↦ Complex.exp (a * z ^ k + h z)
  have hg_cont : Continuous g := ((continuous_const.mul (continuous_id.pow k)).add hc).cexp
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hlim_zero : Tendsto (fun r : ℝ ↦ maxMod h r / r ^ k) atTop (𝓝 0) := ho.tendsto_div_nhds_zero
  have hsub_lim : Tendsto (fun r : ℝ ↦ Real.posLog (maxMod g r) / r ^ k - ‖a‖) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim_zero
    filter_upwards [eventually_gt_atTop (0 : ℝ), hlim_zero.eventually (Iio_mem_nhds ha_pos)]
      with r hr hhr
    have hrk_pos : 0 < r ^ k := pow_pos hr k
    have hupper : maxMod g r ≤ Real.exp (‖a‖ * r ^ k + maxMod h r) := by
      obtain ⟨z, hz, hzeq⟩ := exists_mem_sphere_norm_eq_maxMod hg_cont hr.le
      rw [← hzeq]; dsimp only [g]; rw [Complex.norm_exp, Real.exp_le_exp, Complex.add_re]
      exact add_le_add ((Complex.re_le_norm _).trans (by
        rw [norm_mul, norm_pow, (by simpa [mem_sphere_zero_iff_norm] using hz : ‖z‖ = r)]))
        ((Complex.re_le_norm _).trans (norm_le_maxMod_of_mem_sphere hc hz))
    have hlower : Real.exp (‖a‖ * r ^ k - maxMod h r) ≤ maxMod g r := by
      obtain ⟨z, hz, hmul⟩ := exists_mem_sphere_mul_pow_eq a hk hr.le
      have hre2 : -(h z).re ≤ maxMod h r := (neg_le_abs (h z).re).trans
        ((Complex.abs_re_le_norm _).trans (norm_le_maxMod_of_mem_sphere hc hz))
      exact (by dsimp only [g]; rw [Complex.norm_exp, Real.exp_le_exp, Complex.add_re, hmul,
        Complex.ofReal_re]; linarith : Real.exp (‖a‖ * r ^ k - maxMod h r) ≤ ‖g z‖).trans
        (norm_le_maxMod_of_mem_sphere hg_cont hz)
    have hpl_lo : ‖a‖ * r ^ k - maxMod h r ≤ Real.posLog (maxMod g r) := by
      have h1 := Real.posLog_le_posLog (neg_one_lt_zero.le.trans (Real.exp_pos _).le) hlower
      conv_lhs at h1 => rw [Real.posLog_apply, Real.log_exp]
      rwa [max_eq_right (by linarith [(div_lt_iff₀ hrk_pos).mp (Set.mem_Iio.mp hhr)])] at h1
    have hpl_hi : Real.posLog (maxMod g r) ≤ ‖a‖ * r ^ k + maxMod h r := by
      have h1 := Real.posLog_le_posLog (neg_one_lt_zero.le.trans (maxMod_nonneg g r)) hupper
      conv_rhs at h1 => rw [Real.posLog_apply, Real.log_exp]
      rwa [max_eq_right (add_nonneg (mul_nonneg ha_pos.le hrk_pos.le) (maxMod_nonneg h r))] at h1
    have h1 := (div_le_div_of_nonneg_right hpl_lo hrk_pos.le).trans_eq'
      (by rw [sub_div, mul_div_cancel_right₀ _ hrk_pos.ne'])
    have h2 := (div_le_div_of_nonneg_right hpl_hi hrk_pos.le).trans_eq
      (by rw [add_div, mul_div_cancel_right₀ _ hrk_pos.ne'])
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [le_abs_self (maxMod h r / r ^ k),
      abs_of_nonneg (div_nonneg (maxMod_nonneg h r) hrk_pos.le)]
  simpa using hsub_lim.add (tendsto_const_nhds (x := ‖a‖))
private lemma tendsto_log_posLog_maxMod_cexp_mul_pow_add {a : ℂ} (ha : a ≠ 0) {k : ℕ}
    (hk : 1 ≤ k) {h : ℂ → ℂ} (hc : Continuous h)
    (ho : (fun r : ℝ ↦ maxMod h r) =o[atTop] fun r : ℝ ↦ r ^ k) : Tendsto (fun r : ℝ ↦
      Real.posLog (Real.posLog (maxMod (fun z ↦ Complex.exp (a * z ^ k + h z)) r)) / Real.log r)
      atTop (𝓝 (k : ℝ)) := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hdiv := tendsto_posLog_maxMod_cexp_mul_pow_add_div ha hk hc ho
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_posLog_mul_pow_div_log hk
    (half_pos ha_pos)) (tendsto_posLog_mul_pow_div_log hk (mul_pos two_pos ha_pos)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ),
      hdiv.eventually (Ici_mem_nhds (by linarith : ‖a‖ / 2 < ‖a‖))] with r hr1 hr_ge
    have h1 := mul_le_mul_of_nonneg_right hr_ge (pow_nonneg (zero_lt_one.trans hr1).le k)
    rw [div_mul_cancel₀ _ (pow_ne_zero k (zero_lt_one.trans hr1).ne')] at h1
    exact div_le_div_of_nonneg_right (Real.posLog_le_posLog
      (neg_one_lt_zero.le.trans (by positivity)) h1) (Real.log_pos hr1).le
  · filter_upwards [eventually_gt_atTop (1 : ℝ),
      hdiv.eventually (Iic_mem_nhds (by linarith : ‖a‖ < 2 * ‖a‖))] with r hr1 hr_le
    have h1 := mul_le_mul_of_nonneg_right hr_le (pow_nonneg (zero_lt_one.trans hr1).le k)
    rw [div_mul_cancel₀ _ (pow_ne_zero k (zero_lt_one.trans hr1).ne')] at h1
    exact div_le_div_of_nonneg_right (Real.posLog_le_posLog
      (neg_one_lt_zero.le.trans Real.posLog_nonneg) h1) (Real.log_pos hr1).le
/-- For `1 ≤ k`, `a ≠ 0`, and `h` continuous with `maxMod h r = o(r ^ k)`,
`maxModOrder (fun z ↦ Complex.exp (a * z ^ k + h z)) = k`. -/
theorem maxModOrder_cexp_mul_pow_add {a : ℂ} (ha : a ≠ 0) {k : ℕ} (hk : 1 ≤ k) {h : ℂ → ℂ}
    (hc : Continuous h) (ho : (fun r : ℝ ↦ maxMod h r) =o[atTop] fun r : ℝ ↦ r ^ k) :
    maxModOrder (fun z : ℂ ↦ Complex.exp (a * z ^ k + h z)) = k := by
  rw [maxModOrder_def]; simpa [Function.comp_def] using
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_log_posLog_maxMod_cexp_mul_pow_add ha hk hc ho)).limsup_eq
/-- For `1 ≤ k`, `a ≠ 0`, and `h` continuous with `maxMod h r = o(r ^ k)`,
`maxModLowerOrder (fun z ↦ Complex.exp (a * z ^ k + h z)) = k`. -/
theorem maxModLowerOrder_cexp_mul_pow_add {a : ℂ} (ha : a ≠ 0) {k : ℕ} (hk : 1 ≤ k) {h : ℂ → ℂ}
    (hc : Continuous h) (ho : (fun r : ℝ ↦ maxMod h r) =o[atTop] fun r : ℝ ↦ r ^ k) :
    maxModLowerOrder (fun z : ℂ ↦ Complex.exp (a * z ^ k + h z)) = k := by
  rw [maxModLowerOrder_def]; simpa [Function.comp_def] using
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_log_posLog_maxMod_cexp_mul_pow_add ha hk hc ho)).liminf_eq
/-- For `1 ≤ k`, `a ≠ 0`, and `h` continuous with `maxMod h r = o(r ^ k)`,
`maxModType (fun z ↦ Complex.exp (a * z ^ k + h z)) = ENNReal.ofReal ‖a‖`. -/
theorem maxModType_cexp_mul_pow_add {a : ℂ} (ha : a ≠ 0) {k : ℕ} (hk : 1 ≤ k) {h : ℂ → ℂ}
    (hc : Continuous h) (ho : (fun r : ℝ ↦ maxMod h r) =o[atTop] fun r : ℝ ↦ r ^ k) :
    maxModType (fun z : ℂ ↦ Complex.exp (a * z ^ k + h z)) = ENNReal.ofReal ‖a‖ := by
  have hord := maxModOrder_cexp_mul_pow_add ha hk hc ho
  rw [maxModType_eq_of_pos_of_lt_top (hord ▸ by exact_mod_cast hk)
    (hord ▸ ENNReal.natCast_lt_top k), hord, ENNReal.toReal_natCast]
  simpa [Function.comp_def, Real.rpow_natCast] using
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_posLog_maxMod_cexp_mul_pow_add_div ha hk hc ho)).limsup_eq
/-- For `1 ≤ k`, `a ≠ 0`, and `h` continuous with `maxMod h r = o(r ^ k)`,
`maxModLowerType (fun z ↦ Complex.exp (a * z ^ k + h z)) = ENNReal.ofReal ‖a‖`. -/
theorem maxModLowerType_cexp_mul_pow_add {a : ℂ} (ha : a ≠ 0) {k : ℕ} (hk : 1 ≤ k) {h : ℂ → ℂ}
    (hc : Continuous h) (ho : (fun r : ℝ ↦ maxMod h r) =o[atTop] fun r : ℝ ↦ r ^ k) :
    maxModLowerType (fun z : ℂ ↦ Complex.exp (a * z ^ k + h z)) = ENNReal.ofReal ‖a‖ := by
  have hord := maxModLowerOrder_cexp_mul_pow_add ha hk hc ho
  rw [maxModLowerType_eq_of_pos_of_lt_top (hord ▸ by exact_mod_cast hk)
    (hord ▸ ENNReal.natCast_lt_top k), hord, ENNReal.toReal_natCast]
  simpa [Function.comp_def, Real.rpow_natCast] using
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_posLog_maxMod_cexp_mul_pow_add_div ha hk hc ho)).liminf_eq
private lemma isLittleO_maxMod_zero (k : ℕ) :
    (fun r : ℝ ↦ maxMod (0 : ℂ → ℂ) r) =o[atTop] fun r : ℝ ↦ r ^ k :=
  (isLittleO_zero _ _).congr' ((eventually_ge_atTop (0 : ℝ)).mono fun r hr ↦ by
    change 0 = maxMod (fun _ : ℂ ↦ (0 : ℂ)) r; rw [maxMod_const 0 hr, norm_zero]) EventuallyEq.rfl
@[simp] theorem maxModOrder_cexp_mul_pow {a : ℂ} (ha : a ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    maxModOrder (fun z : ℂ ↦ Complex.exp (a * z ^ k)) = k :=
  by simpa using maxModOrder_cexp_mul_pow_add ha hk continuous_zero (isLittleO_maxMod_zero k)
@[simp] theorem maxModLowerOrder_cexp_mul_pow {a : ℂ} (ha : a ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    maxModLowerOrder (fun z : ℂ ↦ Complex.exp (a * z ^ k)) = k :=
  by simpa using maxModLowerOrder_cexp_mul_pow_add ha hk continuous_zero (isLittleO_maxMod_zero k)
@[simp] theorem maxModType_cexp_mul_pow {a : ℂ} (ha : a ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    maxModType (fun z : ℂ ↦ Complex.exp (a * z ^ k)) = ENNReal.ofReal ‖a‖ :=
  by simpa using maxModType_cexp_mul_pow_add ha hk continuous_zero (isLittleO_maxMod_zero k)
@[simp] theorem maxModLowerType_cexp_mul_pow {a : ℂ} (ha : a ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    maxModLowerType (fun z : ℂ ↦ Complex.exp (a * z ^ k)) = ENNReal.ofReal ‖a‖ :=
  by simpa using maxModLowerType_cexp_mul_pow_add ha hk continuous_zero (isLittleO_maxMod_zero k)
end ExponentialWitnesses
end Complex

/-! ### Section 3: Logarithmic Measure and Avoidance Helpers -/

namespace MeasureTheory

/-- Every half-open interval `(a, b]` has finite logarithmic measure. -/
theorem hasFiniteLogMeasure_Ioc (a b : ℝ) : HasFiniteLogMeasure (Set.Ioc a b) :=
  (hasFiniteLogMeasure_Icc a b).mono Set.Ioc_subset_Icc_self
/-- Every lower ray `(-∞, b)` has finite logarithmic measure. -/
theorem hasFiniteLogMeasure_Iio (b : ℝ) : HasFiniteLogMeasure (Set.Iio b) := by
  rw [hasFiniteLogMeasure_iff]
  have hsub : Set.Iio b ⊆ Set.Iio (2 : ℝ) ∪ Set.Icc (2 : ℝ) (max b 2) := fun x hx ↦
    (lt_or_ge x 2).imp id fun h2 ↦ ⟨h2, (Set.mem_Iio.mp hx).le.trans (le_max_left b 2)⟩
  exact ((measure_mono hsub).trans (measure_union_le _ _)).trans_lt (by
    rw [logMeasure_Iio_two, zero_add, logMeasure_Icc le_rfl (le_max_right b 2)]
    exact ENNReal.ofReal_lt_top)
/-- `MeasureTheory.logMeasure` is bounded above by the Lebesgue measure restricted to `[2, ∞)`. -/
theorem logMeasure_le_volume_restrict_Ici : logMeasure ≤ volume.restrict (Set.Ici (2 : ℝ)) := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [logMeasure_def, withDensity_apply _ hs, Measure.restrict_restrict hs]
  refine (setLIntegral_mono' (hs.inter measurableSet_Ici) fun _ ht ↦ ENNReal.ofReal_le_one.mpr
    (inv_le_one_of_one_le₀ (by linarith [Set.mem_Ici.mp ht.2]))).trans_eq
    (by rw [setLIntegral_one, Measure.restrict_apply hs])
/-- Any set `E` whose restriction to `[2, ∞)` has finite Lebesgue measure has finite logarithmic
measure. -/
theorem hasFiniteLogMeasure_of_volume_inter_Ici_lt_top {E : Set ℝ}
    (hE : volume (E ∩ Set.Ici (2 : ℝ)) < ⊤) : HasFiniteLogMeasure E := by
  rw [hasFiniteLogMeasure_iff]; refine (logMeasure_le_volume_restrict_Ici E).trans_lt ?_
  rwa [Measure.restrict_apply' measurableSet_Ici]
/-- Any set `E` of finite Lebesgue measure has finite logarithmic measure. -/
theorem hasFiniteLogMeasure_of_volume_lt_top {E : Set ℝ} (hE : volume E < ⊤) :
    HasFiniteLogMeasure E :=
  hasFiniteLogMeasure_of_volume_inter_Ici_lt_top ((measure_mono Set.inter_subset_left).trans_lt hE)
/-- A set `E ⊆ ℝ` has finite logarithmic measure if and only if
`∫⁻ r in E ∩ Set.Ioi 1, ENNReal.ofReal r⁻¹ < ⊤`. -/
theorem hasFiniteLogMeasure_iff_lintegral_Ioi_one {E : Set ℝ} :
    HasFiniteLogMeasure E ↔ ∫⁻ r in E ∩ Set.Ioi (1 : ℝ), ENNReal.ofReal r⁻¹ < ⊤ := by
  have hlog_eq : logMeasure E = ∫⁻ r in E ∩ Set.Ici (2 : ℝ), ENNReal.ofReal r⁻¹ := by
    rw [logMeasure_def, withDensity_apply' (μ := volume.restrict (Set.Ici (2 : ℝ))),
      Measure.restrict_restrict' measurableSet_Ici]
  rw [hasFiniteLogMeasure_iff, hlog_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ lt_of_le_of_lt (lintegral_mono_set
    (Set.inter_subset_inter_right E fun _ hr ↦
      Set.mem_Ioi.mpr (one_lt_two.trans_le (Set.mem_Ici.mp hr)))) h⟩
  have hsub : E ∩ Set.Ioi (1 : ℝ) ⊆ (E ∩ Set.Ici (2 : ℝ)) ∪ Set.Ioo (1 : ℝ) 2 := fun r ⟨h1, h2⟩ ↦
    (lt_or_ge r 2).imp (fun hr2 ↦ ⟨h2, hr2⟩) (fun hr2 ↦ ⟨h1, hr2⟩) |>.symm
  have hIoo : ∫⁻ r in Set.Ioo (1 : ℝ) 2, ENNReal.ofReal r⁻¹ ≤ 1 :=
    (setLIntegral_mono' measurableSet_Ioo fun _ hr ↦ ENNReal.ofReal_le_one.mpr
      (inv_le_one_of_one_le₀ hr.1.le)).trans_eq
      (by rw [setLIntegral_one, Real.volume_Ioo]; norm_num)
  exact ((lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)).trans_lt
    ((add_le_add_right hIoo _).trans_lt (ENNReal.add_lt_top.mpr ⟨h, ENNReal.one_lt_top⟩))
/-- A pairwise disjoint union of intervals `[a k, b k)` in `[2, ∞)` whose logarithmic lengths
`log (b k / a k)` are not summable has infinite logarithmic measure. -/
theorem not_hasFiniteLogMeasure_iUnion_Ico {a b : ℕ → ℝ}
    (ha : ∀ k, 2 ≤ a k) (hab : ∀ k, a k ≤ b k) (hstep : ∀ k, b k ≤ a (k + 1))
    (hdiv : ¬ Summable (fun k ↦ Real.log (b k / a k))) :
    ¬ HasFiniteLogMeasure (⋃ k : ℕ, Set.Ico (a k) (b k)) := by
  have hmono : Monotone a := monotone_nat_of_le_succ fun k ↦ (hab k).trans (hstep k)
  have hdisj : Pairwise (Disjoint on fun k : ℕ ↦ Set.Ico (a k) (b k)) := fun i j hij ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro _ hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · linarith [(hstep i).trans (hmono hlt), hxi.2, hxj.1]
    · linarith [(hstep j).trans (hmono hlt), hxi.1, hxj.2]
  rw [hasFiniteLogMeasure_iff, measure_iUnion hdisj fun _ ↦ measurableSet_Ico,
    tsum_congr fun k ↦ logMeasure_Ico (ha k) (hab k), not_lt, top_le_iff]; by_contra hne
  exact hdiv ((NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hne)).congr fun k ↦
    Real.coe_toNNReal _ (Real.log_nonneg ((one_le_div (by linarith [ha k])).mpr (hab k))))
/-- If `E` has infinite logarithmic measure and `F` has finite logarithmic measure, then
`E \ F` is unbounded above (`∃ᶠ r in atTop, r ∈ E ∧ r ∉ F`). -/
theorem frequently_notMem_atTop_of_not_hasFiniteLogMeasure {E F : Set ℝ}
    (hE : ¬ HasFiniteLogMeasure E) (hF : HasFiniteLogMeasure F) :
    ∃ᶠ r : ℝ in atTop, r ∈ E ∧ r ∉ F := by
  rw [Filter.frequently_atTop]; by_contra! ⟨R, hR⟩
  exact hE (((hasFiniteLogMeasure_Iio R).union hF).mono
    (fun r hr ↦ (lt_or_ge r R).imp id fun hge ↦ hR r hge hr))

end MeasureTheory

/-! ### Section 4: Exact Characteristic and Type of `z ↦ exp (a * z ^ k)` -/

namespace ValueDistribution

private lemma periodic_max_zero_cos :
    Function.Periodic (fun θ : ℝ ↦ max (0 : ℝ) (Real.cos θ)) (2 * Real.pi) :=
  fun θ ↦ by simp [Real.cos_add_two_pi]
private lemma integral_max_zero_cos :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), max 0 (Real.cos θ) = 2 := by
  have hcont : Continuous (fun θ : ℝ ↦ max (0 : ℝ) (Real.cos θ)) := by fun_prop
  have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), max 0 (Real.cos θ) =
      ∫ θ in (-Real.pi / 2)..(3 * Real.pi / 2), max 0 (Real.cos θ) := by
    simpa [show -Real.pi / 2 + 2 * Real.pi = 3 * Real.pi / 2 by ring] using
      (periodic_max_zero_cos.intervalIntegral_add_eq (-Real.pi / 2) 0).symm
  have h1 : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), max 0 (Real.cos θ) =
      ∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.cos θ :=
    intervalIntegral.integral_congr fun θ hθ ↦ max_eq_right (Real.cos_nonneg_of_mem_Icc <| by
      rwa [Set.uIcc_of_le (by linarith [Real.pi_pos]),
        show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring] at hθ)
  have h2 : ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), max 0 (Real.cos θ) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun θ hθ ↦ by
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have h := Real.cos_nonneg_of_mem_Icc (x := θ - Real.pi)
        ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      rw [Real.cos_sub_pi] at h; exact max_eq_left (by linarith), intervalIntegral.integral_zero]
  rw [hshift, ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
    (hcont.intervalIntegrable _ _), h1, h2, add_zero, integral_cos,
    show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]; norm_num
private lemma integral_max_zero_cos_mul_add {k : ℕ} (hk : 1 ≤ k) (φ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), max 0 (Real.cos (k * θ + φ)) = 2 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hmul : ∫ θ in (0 : ℝ)..(2 * Real.pi), max 0 (Real.cos (k * θ + φ)) =
      (k : ℝ)⁻¹ * ∫ u in φ..(k * (2 * Real.pi) + φ), max 0 (Real.cos u) := by
    simpa [mul_zero, zero_add, smul_eq_mul] using intervalIntegral.integral_comp_mul_add
      (a := 0) (b := 2 * Real.pi) (fun u : ℝ ↦ max 0 (Real.cos u)) hk_pos.ne' φ
  have hper_eq : ∫ u in φ..(k * (2 * Real.pi) + φ), max 0 (Real.cos u) =
      ∫ u in (0 : ℝ)..(k * (2 * Real.pi)), max 0 (Real.cos u) := by
    have hk_per : Function.Periodic (fun u : ℝ ↦ max (0 : ℝ) (Real.cos u))
        ((k : ℝ) * (2 * Real.pi)) := fun _ ↦ by simp
    have heq := hk_per.intervalIntegral_add_eq φ 0; rwa [zero_add, add_comm φ _] at heq
  have hsum : ∫ u in (0 : ℝ)..(k * (2 * Real.pi)), max 0 (Real.cos u) =
      (k : ℝ) * ∫ u in (0 : ℝ)..(2 * Real.pi), max 0 (Real.cos u) := by
    simpa [zero_add, zsmul_eq_mul] using periodic_max_zero_cos.intervalIntegral_add_zsmul_eq
      (k : ℤ) 0 (fun a b ↦
        (by fun_prop : Continuous fun u : ℝ ↦ max (0 : ℝ) (Real.cos u)).intervalIntegrable a b)
  rw [hmul, hper_eq, hsum, integral_max_zero_cos, inv_mul_cancel_left₀ hk_pos.ne']
/-- Exact Nevanlinna characteristic of `z ↦ Complex.exp (a * z ^ k)` (`1 ≤ k`, `0 ≤ r`). -/
theorem characteristic_cexp_mul_pow (a : ℂ) {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r) :
    characteristic (fun z : ℂ ↦ Complex.exp (a * z ^ k)) ⊤ r = ‖a‖ / Real.pi * r ^ k := by
  rw [characteristic_top_eq_proximity_of_differentiable (by fun_prop) r, proximity_top,
    circleAverage_def]; simp only [smul_eq_mul]
  have hrew : ∀ θ : ℝ, Real.posLog ‖Complex.exp (a * circleMap 0 r θ ^ k)‖ =
      (‖a‖ * r ^ k) * max 0 (Real.cos (k * θ + Complex.arg a)) := fun θ ↦ by
    have hpow : circleMap 0 r θ ^ k =
        ((r ^ k : ℝ) : ℂ) * Complex.exp (((k * θ : ℝ) : ℂ) * Complex.I) := by
      rw [circleMap, zero_add, mul_pow, ← Complex.ofReal_pow, ← Complex.exp_natCast_mul]; congr 2
      push_cast; ring
    have hprod : a * circleMap 0 r θ ^ k = ((‖a‖ * r ^ k : ℝ) : ℂ) *
        Complex.exp (((k * θ + Complex.arg a : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => arg 1; rw [← Complex.norm_mul_exp_arg_mul_I a]
      rw [hpow]; push_cast; ring_nf; rw [Complex.exp_add]; ring
    have hre : (a * circleMap 0 r θ ^ k).re = (‖a‖ * r ^ k) * Real.cos (k * θ + Complex.arg a) := by
      rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
    rw [Complex.norm_exp, hre, Real.posLog_apply, Real.log_exp,
      mul_max_of_nonneg 0 (Real.cos _) (by positivity), mul_zero]
  simp_rw [hrew, intervalIntegral.integral_const_mul, integral_max_zero_cos_mul_add hk]
  field_simp [Real.pi_ne_zero]
private lemma eventually_characteristic_cexp_mul_pow_div (a : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    (fun r : ℝ ↦ ENNReal.ofReal (characteristic (fun z ↦ Complex.exp (a * z ^ k)) ⊤ r /
      r ^ (k : ℝ))) =ᶠ[atTop] fun _ ↦ ENNReal.ofReal (‖a‖ / Real.pi) :=
  (eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ by
    dsimp only; rw [characteristic_cexp_mul_pow a hk hr.le, Real.rpow_natCast,
      mul_div_cancel_right₀ _ (pow_ne_zero k hr.ne')]
/-- Exact Nevanlinna order of `z ↦ Complex.exp (a * z ^ k)` (`a ≠ 0`, `1 ≤ k`). -/
@[simp] theorem nevanlinnaOrder_cexp_mul_pow {a : ℂ} (ha : a ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    nevanlinnaOrder (fun z : ℂ ↦ Complex.exp (a * z ^ k)) = k :=
  (Complex.maxModOrder_eq_nevanlinnaOrder (by fun_prop)).symm.trans
    (Complex.maxModOrder_cexp_mul_pow ha hk)
/-- Exact Nevanlinna lower order of `z ↦ Complex.exp (a * z ^ k)` (`a ≠ 0`, `1 ≤ k`). -/
@[simp] theorem lowerOrder_cexp_mul_pow {a : ℂ} (ha : a ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    lowerOrder (fun z : ℂ ↦ Complex.exp (a * z ^ k)) = k :=
  (Complex.maxModLowerOrder_eq_lowerOrder (by fun_prop)).symm.trans
    (Complex.maxModLowerOrder_cexp_mul_pow ha hk)
/-- Exact Nevanlinna type of `z ↦ Complex.exp (a * z ^ k)` (`a ≠ 0`, `1 ≤ k`). -/
@[simp] theorem nevanlinnaType_cexp_mul_pow {a : ℂ} (ha : a ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    nevanlinnaType (fun z : ℂ ↦ Complex.exp (a * z ^ k)) = ENNReal.ofReal (‖a‖ / Real.pi) := by
  have hord := nevanlinnaOrder_cexp_mul_pow ha hk
  rw [nevanlinnaType_eq_of_pos_of_lt_top (hord ▸ by exact_mod_cast hk)
    (hord ▸ ENNReal.natCast_lt_top k), hord, ENNReal.toReal_natCast,
    limsup_congr (eventually_characteristic_cexp_mul_pow_div a hk), limsup_const]
/-- Exact Nevanlinna lower type of `z ↦ Complex.exp (a * z ^ k)` (`a ≠ 0`, `1 ≤ k`). -/
@[simp] theorem lowerType_cexp_mul_pow {a : ℂ} (ha : a ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    lowerType (fun z : ℂ ↦ Complex.exp (a * z ^ k)) = ENNReal.ofReal (‖a‖ / Real.pi) := by
  have hord := lowerOrder_cexp_mul_pow ha hk
  rw [lowerType_eq_of_pos_of_lt_top (hord ▸ by exact_mod_cast hk)
    (hord ▸ ENNReal.natCast_lt_top k), hord, ENNReal.toReal_natCast,
    liminf_congr (eventually_characteristic_cexp_mul_pow_div a hk), liminf_const]
end ValueDistribution
