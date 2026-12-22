module

public import PaperLib.Analysis.ODE.PeriodicBernoulli
public import PaperLib.Dynamics.NonautonomousDichotomy.Continuous

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Bohl Exponents, Scalar Propagators, and Half-Line Exponential Dichotomy Spectra

This module develops the one-dimensional Bohl exponent theory and dichotomy spectrum for bounded
continuous scalar linear differential equations `x'(t) = f(t) x(t)` on `[0, \infty)`:

1. Time averages `Dynamics.timeAverage`, the Bohl tail filter `Dynamics.bohlFilter`, upper and lower
   Bohl exponents `Dynamics.bohlUpper`, `Dynamics.bohlLower`, upper and lower Lyapunov exponents
   `Dynamics.lyapunovUpper`, `Dynamics.lyapunovLower`, ordering inequalities, monotonicity, shift
   invariance, negation/additive-constant laws, periodic averaging limits via
   `ODE.periodicAverage`, and sharp threshold equivalences.
2. Scalar propagators `Dynamics.scalarPropagator` (cocycle law, inversion, time-average exponential
   formula, one-sided derivatives, and ODE uniqueness via
   `TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul`), half-line forward and backward scalar
   exponential dichotomies `Dynamics.HasForwardScalarExpDichotomy`,
   `Dynamics.HasBackwardScalarExpDichotomy`, their mutual exclusivity,
   `Dynamics.HasScalarExpDichotomy`, the scalar dichotomy spectrum
   `Dynamics.scalarDichotomySpectrum`, and equivalence with `Dynamics.HasUniformContMuDichotomyOn`
   and `Dynamics.uniformDichotomySpectrum` for `Dynamics.scalarEvolOp`.
3. The Bohl spectrum theorem identifying `Dynamics.scalarDichotomySpectrum` with the compact
   interval `[bohlLower f, bohlUpper f]`, exponential decay when `bohlUpper f < 0`, and exponential
   growth of nontrivial solutions when `0 < bohlLower f`.

## Main declarations

- `Dynamics.timeAverage`, `Dynamics.timeAverage_mono`, `Dynamics.timeAverage_shift`,
  `Dynamics.bohlFilter`, `Dynamics.bohlUpper`, `Dynamics.bohlLower`,
  `Dynamics.lyapunovUpper`, `Dynamics.lyapunovLower`
- `Dynamics.bohlLower_le_lyapunovLower`, `Dynamics.lyapunovLower_le_lyapunovUpper`,
  `Dynamics.lyapunovUpper_le_bohlUpper`, `Dynamics.bohlLower_le_bohlUpper`
- `Dynamics.bohlUpper_mono`, `Dynamics.bohlLower_mono`,
  `Dynamics.lyapunovUpper_mono`, `Dynamics.lyapunovLower_mono`
- `Dynamics.bohlUpper_shift`, `Dynamics.bohlLower_shift`,
  `Dynamics.lyapunovUpper_shift`, `Dynamics.lyapunovLower_shift`
- `Dynamics.bohlUpper_add_const`, `Dynamics.bohlLower_add_const`,
  `Dynamics.bohlUpper_neg`, `Dynamics.bohlLower_neg`,
  `Dynamics.lyapunovUpper_add_const`, `Dynamics.lyapunovLower_add_const`,
  `Dynamics.lyapunovUpper_neg`, `Dynamics.lyapunovLower_neg`
- `Dynamics.tendsto_timeAverage_periodic`, `Dynamics.bohlUpper_periodic`,
  `Dynamics.bohlLower_periodic`, `Dynamics.lyapunovUpper_periodic`,
  `Dynamics.lyapunovLower_periodic`
- `Dynamics.bohlUpper_lt_iff`, `Dynamics.lt_bohlLower_iff`
- `Dynamics.scalarPropagator`, `Dynamics.scalarPropagator_mul`,
  `Dynamics.eq_scalarPropagator_mul_of_hasDerivWithinAt`
- `Dynamics.HasForwardScalarExpDichotomy`, `Dynamics.HasBackwardScalarExpDichotomy`,
  `Dynamics.not_hasForwardScalarExpDichotomy_and_hasBackwardScalarExpDichotomy`,
  `Dynamics.HasScalarExpDichotomy`, `Dynamics.scalarDichotomySpectrum`, `Dynamics.scalarEvolOp`
- `Dynamics.hasScalarExpDichotomy_iff_hasUniformContMuDichotomyOn`,
  `Dynamics.scalarDichotomySpectrum_eq_uniformDichotomySpectrum`
- `Dynamics.hasForwardScalarExpDichotomy_iff`, `Dynamics.hasBackwardScalarExpDichotomy_iff`,
  `Dynamics.scalarDichotomySpectrum_eq_Icc`, `Dynamics.hasScalarExpDichotomy_zero_iff`
- `Dynamics.exists_exp_decay_of_bohlUpper_neg`, `Dynamics.tendsto_zero_of_bohlUpper_neg`,
  `Dynamics.exists_exp_growth_of_bohlLower_pos`, `Dynamics.tendsto_atTop_abs_of_bohlLower_pos`

## References

* Gonzalo Robledo, Ramiro Bustamante, *Generalizing the Levins metapopulation model to time
  varying colonization and extinction rates*, arXiv:2504.20396 (2025) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Topology intervalIntegral

namespace Dynamics

/-! ### 1. Time averages, Bohl filter, and Lyapunov/Bohl exponents -/

section TimeAveragesAndExponents

/-- The time average of a scalar rate `f : ℝ → ℝ` over `[s, t]`, defined as
`(t - s)⁻¹ * ∫ r in s..t, f r` (evaluating to `0` when `s = t`). -/
noncomputable def timeAverage (f : ℝ → ℝ) (s t : ℝ) : ℝ :=
  (t - s)⁻¹ * ∫ r in s..t, f r

lemma timeAverage_def (f : ℝ → ℝ) :
    timeAverage f = fun s t ↦ (t - s)⁻¹ * ∫ r in s..t, f r := rfl

@[simp, grind =]
lemma timeAverage_apply (f : ℝ → ℝ) (s t : ℝ) :
    timeAverage f s t = (t - s)⁻¹ * ∫ r in s..t, f r := rfl

/-- Time average over a degenerate interval `[t, t]` equals `0`. -/
lemma timeAverage_self (f : ℝ → ℝ) (t : ℝ) : timeAverage f t t = 0 := by
  simp

/-- Symmetry of time averages under endpoint reversal: `timeAverage f s t = timeAverage f t s`. -/
lemma timeAverage_symm (f : ℝ → ℝ) (s t : ℝ) : timeAverage f s t = timeAverage f t s := by
  rw [timeAverage_apply, timeAverage_apply, intervalIntegral.integral_symm s t,
    show t - s = -(s - t) by ring, inv_neg]
  ring

/-- Time average of a constant function `c` over distinct endpoints `s ≠ t` equals `c`. -/
lemma timeAverage_const (c : ℝ) {s t : ℝ} (hst : s ≠ t) :
    timeAverage (fun _ ↦ c) s t = c := by
  rw [timeAverage_apply, intervalIntegral.integral_const, smul_eq_mul,
    inv_mul_cancel_left₀ (sub_ne_zero.mpr hst.symm)]

/-- Negation law for `timeAverage`. -/
lemma timeAverage_neg (f : ℝ → ℝ) (s t : ℝ) :
    timeAverage (fun r ↦ -f r) s t = -timeAverage f s t := by
  rw [timeAverage_apply, timeAverage_apply, intervalIntegral.integral_neg, mul_neg]

/-- Constant addition law for `timeAverage` on nondegenerate intervals `[s, t]` inside `[0, ∞)`
for functions continuous on `[0, ∞)`. -/
lemma timeAverage_add_const {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) (c : ℝ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s ≠ t) :
    timeAverage (fun r ↦ f r + c) s t = timeAverage f s t + c := by
  have hint : IntervalIntegrable f volume s t :=
    (hf.mono (ordConnected_Ici.uIcc_subset hs ht)).intervalIntegrable
  rw [timeAverage_apply, intervalIntegral.integral_add hint intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, mul_add,
    inv_mul_cancel_left₀ (sub_ne_zero.mpr hst.symm), timeAverage_apply]

/-- Constant subtraction on the left for `timeAverage`. -/
lemma timeAverage_const_sub {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) (c : ℝ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s ≠ t) :
    timeAverage (fun r ↦ c - f r) s t = c - timeAverage f s t := by
  have hf_neg : ContinuousOn (fun r ↦ -f r) (Ici 0) := hf.neg
  have heq : (fun r ↦ c - f r) = fun r ↦ -f r + c := by ext r; ring
  rw [heq, timeAverage_add_const hf_neg c hs ht hst, timeAverage_neg]
  ring

/-- Constant subtraction on the right for `timeAverage`. -/
lemma timeAverage_sub_const {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) (c : ℝ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s ≠ t) :
    timeAverage (fun r ↦ f r - c) s t = timeAverage f s t - c := by
  have heq : (fun r ↦ f r - c) = fun r ↦ f r + -c := by ext r; ring
  rw [heq, timeAverage_add_const hf (-c) hs ht hst, sub_eq_add_neg]

/-- Uniform bound on `|timeAverage f s t|` for `0 ≤ s, t` when `|f r| ≤ M` on `[0, ∞)`. -/
lemma timeAverage_abs_le {f : ℝ → ℝ} {M : ℝ} (hf : ∀ r ≥ 0, |f r| ≤ M) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) : |timeAverage f s t| ≤ M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf 0 le_rfl)
  rcases eq_or_ne s t with rfl | hst
  · simpa [timeAverage_self] using hM
  · have hpos : 0 < |t - s| := abs_pos.mpr (sub_ne_zero.mpr hst.symm)
    have hint_le : |∫ r in s..t, f r| ≤ M * |t - s| := by
      calc |∫ r in s..t, f r|
          = ‖∫ r in s..t, f r‖ := (Real.norm_eq_abs _).symm
        _ ≤ M * |t - s| := intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ by
            have hr0 : 0 ≤ r := (ordConnected_Ici.uIcc_subset hs ht) (uIoc_subset_uIcc hr)
            simpa only [Real.norm_eq_abs] using hf r hr0
    rw [timeAverage_apply, abs_mul, abs_inv]
    calc |t - s|⁻¹ * |∫ r in s..t, f r|
        ≤ |t - s|⁻¹ * (M * |t - s|) := mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = M := by field_simp [hpos.ne']

/-- Monotonicity of `Dynamics.timeAverage`: if `f ≤ g` on `[0, ∞)` and both are continuous on
`[0, ∞)`, then `timeAverage f s t ≤ timeAverage g s t` for all `0 ≤ s ≤ t`. -/
lemma timeAverage_mono {f g : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hg_cont : ContinuousOn g (Ici 0)) (hfg : ∀ r ≥ 0, f r ≤ g r) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) :
    timeAverage f s t ≤ timeAverage g s t := by
  rcases hst.eq_or_lt with rfl | hlt
  · simp
  · have hpos : 0 < t - s := sub_pos.mpr hlt
    have hint_f : IntervalIntegrable f volume s t :=
      (hf_cont.mono (ordConnected_Ici.uIcc_subset hs (hs.trans hst))).intervalIntegrable
    have hint_g : IntervalIntegrable g volume s t :=
      (hg_cont.mono (ordConnected_Ici.uIcc_subset hs (hs.trans hst))).intervalIntegrable
    rw [timeAverage_apply, timeAverage_apply]
    exact mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_on hst hint_f hint_g fun r hr ↦ hfg r (hs.trans hr.1))
      (inv_nonneg.mpr hpos.le)

/-- Translation identity for interval time averages:
`timeAverage (fun r ↦ f (r + h)) s t = timeAverage f (s + h) (t + h)`. -/
lemma timeAverage_shift (f : ℝ → ℝ) (h s t : ℝ) :
    timeAverage (fun r ↦ f (r + h)) s t = timeAverage f (s + h) (t + h) := by
  rw [timeAverage_apply, timeAverage_apply, intervalIntegral.integral_comp_add_right f h,
    show (t + h) - (s + h) = t - s by ring]

/-- The Bohl tail filter on `ℝ × ℝ` along `p.2 - p.1 → +∞` restricted to `0 ≤ p.1`. -/
def bohlFilter : Filter (ℝ × ℝ) :=
  Filter.comap (fun p : ℝ × ℝ ↦ p.2 - p.1) Filter.atTop ⊓ Filter.principal {p : ℝ × ℝ | 0 ≤ p.1}

lemma bohlFilter_def :
    bohlFilter =
      Filter.comap (fun p : ℝ × ℝ ↦ p.2 - p.1) Filter.atTop ⊓
        Filter.principal {p : ℝ × ℝ | 0 ≤ p.1} := rfl

/-- Characterization of eventual properties along `Dynamics.bohlFilter`. -/
@[simp, grind =]
theorem eventually_bohlFilter_iff {P : ℝ × ℝ → Prop} :
    (∀ᶠ p in bohlFilter, P p) ↔ ∃ T : ℝ, ∀ s t : ℝ, 0 ≤ s → T ≤ t - s → P (s, t) := by
  rw [bohlFilter_def, eventually_inf_principal, eventually_comap]
  simp only [eventually_atTop, mem_ofPred_eq]
  exact ⟨fun ⟨T, hT⟩ ↦ ⟨T, fun s t hs hst ↦ hT (t - s) hst (s, t) rfl hs⟩,
    fun ⟨T, hT⟩ ↦ ⟨T, fun _ hb p hp hs ↦ hT p.1 p.2 hs (hp.symm ▸ hb)⟩⟩

/-- Positive-threshold characterization of eventual properties along `Dynamics.bohlFilter`. -/
theorem eventually_bohlFilter_iff_pos {P : ℝ × ℝ → Prop} :
    (∀ᶠ p in bohlFilter, P p) ↔
      ∃ T : ℝ, 0 < T ∧ ∀ s t : ℝ, 0 ≤ s → T ≤ t - s → P (s, t) := by
  rw [eventually_bohlFilter_iff]
  exact ⟨fun ⟨T, hT⟩ ↦ ⟨max T 1, by positivity, fun s t hs hst ↦
      hT s t hs ((le_max_left T 1).trans hst)⟩, fun ⟨T, _, hT⟩ ↦ ⟨T, hT⟩⟩

/-- Characterization of frequent properties along `Dynamics.bohlFilter`. -/
theorem frequently_bohlFilter_iff {P : ℝ × ℝ → Prop} :
    (∃ᶠ p in bohlFilter, P p) ↔ ∀ T : ℝ, ∃ s t : ℝ, 0 ≤ s ∧ T ≤ t - s ∧ P (s, t) := by
  simp only [Filter.Frequently, eventually_bohlFilter_iff]
  push Not
  rfl

/-- `Dynamics.bohlFilter` is nontrivial (`NeBot`). -/
instance instNeBotBohlFilter : NeBot bohlFilter := by
  rw [neBot_iff]
  intro hbot
  have hmem : ∀ᶠ p in bohlFilter, False := by rw [hbot]; simp
  obtain ⟨T, hT⟩ := eventually_bohlFilter_iff.mp hmem
  exact hT 0 T le_rfl (by ring_nf; exact le_rfl)

/-- The slice `t ↦ (0, t)` tends from `Filter.atTop` into `Dynamics.bohlFilter`. -/
theorem tendsto_zero_prod_atTop_bohlFilter :
    Tendsto (fun t : ℝ ↦ (0, t)) atTop bohlFilter := by
  rw [bohlFilter_def, tendsto_inf, tendsto_comap_iff, tendsto_principal]
  refine ⟨?_, Eventually.of_forall fun _ ↦ (le_rfl : (0 : ℝ) ≤ 0)⟩
  have hid : ((fun p : ℝ × ℝ ↦ p.2 - p.1) ∘ fun t : ℝ ↦ (0, t)) = id := by
    ext t; simp
  rw [hid]
  exact tendsto_id

/-- Upper Bohl exponent `β⁺(f) = limsup_{(s,t) along bohlFilter} (t - s)⁻¹ ∫_s^t f`. -/
noncomputable def bohlUpper (f : ℝ → ℝ) : ℝ :=
  Filter.limsup (fun p : ℝ × ℝ ↦ timeAverage f p.1 p.2) bohlFilter

/-- Lower Bohl exponent `β⁻(f) = liminf_{(s,t) along bohlFilter} (t - s)⁻¹ ∫_s^t f`. -/
noncomputable def bohlLower (f : ℝ → ℝ) : ℝ :=
  Filter.liminf (fun p : ℝ × ℝ ↦ timeAverage f p.1 p.2) bohlFilter

/-- Upper Lyapunov exponent `χ⁺(f) = limsup_{t → ∞} t⁻¹ ∫_0^t f`. -/
noncomputable def lyapunovUpper (f : ℝ → ℝ) : ℝ :=
  Filter.limsup (fun t : ℝ ↦ timeAverage f 0 t) atTop

/-- Lower Lyapunov exponent `χ⁻(f) = liminf_{t → ∞} t⁻¹ ∫_0^t f`. -/
noncomputable def lyapunovLower (f : ℝ → ℝ) : ℝ :=
  Filter.liminf (fun t : ℝ ↦ timeAverage f 0 t) atTop

lemma bohlUpper_def (f : ℝ → ℝ) :
    bohlUpper f = Filter.limsup (fun p : ℝ × ℝ ↦ timeAverage f p.1 p.2) bohlFilter := rfl

lemma bohlLower_def (f : ℝ → ℝ) :
    bohlLower f = Filter.liminf (fun p : ℝ × ℝ ↦ timeAverage f p.1 p.2) bohlFilter := rfl

lemma lyapunovUpper_def (f : ℝ → ℝ) :
    lyapunovUpper f = Filter.limsup (fun t : ℝ ↦ timeAverage f 0 t) atTop := rfl

lemma lyapunovLower_def (f : ℝ → ℝ) :
    lyapunovLower f = Filter.liminf (fun t : ℝ ↦ timeAverage f 0 t) atTop := rfl

section BoundedExponents

variable {f : ℝ → ℝ}

lemma isBoundedUnder_le_timeAverage_bohlFilter (hf : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) :
    IsBoundedUnder (· ≤ ·) bohlFilter (fun p : ℝ × ℝ ↦ timeAverage f p.1 p.2) := by
  obtain ⟨M, hM⟩ := hf
  exact isBoundedUnder_of_eventually_le <| eventually_bohlFilter_iff.mpr
    ⟨0, fun s t hs hst ↦ (abs_le.mp (timeAverage_abs_le hM hs (by linarith))).2⟩

lemma isBoundedUnder_ge_timeAverage_bohlFilter (hf : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) :
    IsBoundedUnder (· ≥ ·) bohlFilter (fun p : ℝ × ℝ ↦ timeAverage f p.1 p.2) := by
  obtain ⟨M, hM⟩ := hf
  exact isBoundedUnder_of_eventually_ge <| eventually_bohlFilter_iff.mpr
    ⟨0, fun s t hs hst ↦ (abs_le.mp (timeAverage_abs_le hM hs (by linarith))).1⟩

lemma isCoboundedUnder_le_timeAverage_bohlFilter (hf : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) :
    IsCoboundedUnder (· ≤ ·) bohlFilter (fun p : ℝ × ℝ ↦ timeAverage f p.1 p.2) :=
  (isBoundedUnder_ge_timeAverage_bohlFilter hf).isCoboundedUnder_le

lemma isCoboundedUnder_ge_timeAverage_bohlFilter (hf : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) :
    IsCoboundedUnder (· ≥ ·) bohlFilter (fun p : ℝ × ℝ ↦ timeAverage f p.1 p.2) :=
  (isBoundedUnder_le_timeAverage_bohlFilter hf).isCoboundedUnder_ge

lemma isBoundedUnder_le_timeAverage_atTop (hf : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) :
    IsBoundedUnder (· ≤ ·) atTop (fun t : ℝ ↦ timeAverage f 0 t) := by
  obtain ⟨M, hM⟩ := hf
  exact isBoundedUnder_of_eventually_le <|
    (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (abs_le.mp (timeAverage_abs_le hM le_rfl ht)).2

lemma isBoundedUnder_ge_timeAverage_atTop (hf : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) :
    IsBoundedUnder (· ≥ ·) atTop (fun t : ℝ ↦ timeAverage f 0 t) := by
  obtain ⟨M, hM⟩ := hf
  exact isBoundedUnder_of_eventually_ge <|
    (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (abs_le.mp (timeAverage_abs_le hM le_rfl ht)).1

lemma isCoboundedUnder_le_timeAverage_atTop (hf : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) :
    IsCoboundedUnder (· ≤ ·) atTop (fun t : ℝ ↦ timeAverage f 0 t) :=
  (isBoundedUnder_ge_timeAverage_atTop hf).isCoboundedUnder_le

lemma isCoboundedUnder_ge_timeAverage_atTop (hf : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) :
    IsCoboundedUnder (· ≥ ·) atTop (fun t : ℝ ↦ timeAverage f 0 t) :=
  (isBoundedUnder_le_timeAverage_atTop hf).isCoboundedUnder_ge

/-- Lower Bohl exponent bounds the lower Lyapunov exponent from below: `β⁻(f) ≤ χ⁻(f)`. -/
theorem bohlLower_le_lyapunovLower (hf : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) :
    bohlLower f ≤ lyapunovLower f :=
  tendsto_zero_prod_atTop_bohlFilter.liminf_le_liminf_comp
    (isCoboundedUnder_ge_timeAverage_atTop hf) (isBoundedUnder_ge_timeAverage_bohlFilter hf)

/-- Lower Lyapunov exponent is at most the upper Lyapunov exponent: `χ⁻(f) ≤ χ⁺(f)`. -/
theorem lyapunovLower_le_lyapunovUpper (hf : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) :
    lyapunovLower f ≤ lyapunovUpper f :=
  liminf_le_limsup (isBoundedUnder_le_timeAverage_atTop hf)
    (isBoundedUnder_ge_timeAverage_atTop hf)

/-- Upper Lyapunov exponent is at most the upper Bohl exponent: `χ⁺(f) ≤ β⁺(f)`. -/
theorem lyapunovUpper_le_bohlUpper (hf : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) :
    lyapunovUpper f ≤ bohlUpper f :=
  tendsto_zero_prod_atTop_bohlFilter.limsup_comp_le_limsup
    (isCoboundedUnder_le_timeAverage_atTop hf) (isBoundedUnder_le_timeAverage_bohlFilter hf)

/-- Lower Bohl exponent is at most the upper Bohl exponent: `β⁻(f) ≤ β⁺(f)`. -/
theorem bohlLower_le_bohlUpper (hf : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) :
    bohlLower f ≤ bohlUpper f :=
  liminf_le_limsup (isBoundedUnder_le_timeAverage_bohlFilter hf)
    (isBoundedUnder_ge_timeAverage_bohlFilter hf)

/-- Upper Bohl exponent of a constant function `c` equals `c`. -/
@[simp]
theorem bohlUpper_const (c : ℝ) : bohlUpper (fun _ ↦ c) = c := by
  rw [bohlUpper_def]
  refine (limsup_congr ?_).trans (limsup_const c)
  exact eventually_bohlFilter_iff.mpr ⟨1, fun s t _ hst ↦ timeAverage_const c (by linarith)⟩

/-- Lower Bohl exponent of a constant function `c` equals `c`. -/
@[simp]
theorem bohlLower_const (c : ℝ) : bohlLower (fun _ ↦ c) = c := by
  rw [bohlLower_def]
  refine (liminf_congr ?_).trans (liminf_const c)
  exact eventually_bohlFilter_iff.mpr ⟨1, fun s t _ hst ↦ timeAverage_const c (by linarith)⟩

/-- Upper Lyapunov exponent of a constant function `c` equals `c`. -/
@[simp]
theorem lyapunovUpper_const (c : ℝ) : lyapunovUpper (fun _ ↦ c) = c := by
  rw [lyapunovUpper_def]
  refine (limsup_congr ?_).trans (limsup_const c)
  exact (eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ timeAverage_const c (by linarith)

/-- Lower Lyapunov exponent of a constant function `c` equals `c`. -/
@[simp]
theorem lyapunovLower_const (c : ℝ) : lyapunovLower (fun _ ↦ c) = c := by
  rw [lyapunovLower_def]
  refine (liminf_congr ?_).trans (liminf_const c)
  exact (eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ timeAverage_const c (by linarith)

/-- Additive constant shift for upper Bohl exponents: `β⁺(f + c) = β⁺(f) + c`. -/
theorem bohlUpper_add_const (hf_cont : ContinuousOn f (Ici 0))
    (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) (c : ℝ) :
    bohlUpper (fun t ↦ f t + c) = bohlUpper f + c := by
  rw [bohlUpper_def]
  have hcongr : (fun p : ℝ × ℝ ↦ timeAverage (fun t ↦ f t + c) p.1 p.2) =ᶠ[bohlFilter]
      fun p : ℝ × ℝ ↦ timeAverage f p.1 p.2 + c :=
    eventually_bohlFilter_iff.mpr
      ⟨1, fun s t hs hst ↦ timeAverage_add_const hf_cont c hs (by linarith) (by linarith)⟩
  exact (limsup_congr hcongr).trans (limsup_add_const bohlFilter _ c
    (isBoundedUnder_le_timeAverage_bohlFilter hf_bdd)
    (isCoboundedUnder_le_timeAverage_bohlFilter hf_bdd))

/-- Additive constant shift for lower Bohl exponents: `β⁻(f + c) = β⁻(f) + c`. -/
theorem bohlLower_add_const (hf_cont : ContinuousOn f (Ici 0))
    (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) (c : ℝ) :
    bohlLower (fun t ↦ f t + c) = bohlLower f + c := by
  rw [bohlLower_def]
  have hcongr : (fun p : ℝ × ℝ ↦ timeAverage (fun t ↦ f t + c) p.1 p.2) =ᶠ[bohlFilter]
      fun p : ℝ × ℝ ↦ timeAverage f p.1 p.2 + c :=
    eventually_bohlFilter_iff.mpr
      ⟨1, fun s t hs hst ↦ timeAverage_add_const hf_cont c hs (by linarith) (by linarith)⟩
  exact (liminf_congr hcongr).trans (liminf_add_const bohlFilter _ c
    (isCoboundedUnder_ge_timeAverage_bohlFilter hf_bdd)
    (isBoundedUnder_ge_timeAverage_bohlFilter hf_bdd))

/-- Negation law for upper Bohl exponents: `β⁺(-f) = -β⁻(f)`. -/
theorem bohlUpper_neg (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) :
    bohlUpper (fun t ↦ -f t) = -bohlLower f := by
  have heq : (fun p : ℝ × ℝ ↦ timeAverage (fun t ↦ -f t) p.1 p.2) =
      fun p : ℝ × ℝ ↦ (0 : ℝ) - timeAverage f p.1 p.2 := by
    ext p; rw [timeAverage_neg, zero_sub]
  rw [bohlUpper_def, heq, limsup_const_sub bohlFilter _ 0
    (isCoboundedUnder_ge_timeAverage_bohlFilter hf_bdd)
    (isBoundedUnder_ge_timeAverage_bohlFilter hf_bdd), zero_sub, bohlLower_def]

/-- Negation law for lower Bohl exponents: `β⁻(-f) = -β⁺(f)`. -/
theorem bohlLower_neg (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) :
    bohlLower (fun t ↦ -f t) = -bohlUpper f := by
  have heq : (fun p : ℝ × ℝ ↦ timeAverage (fun t ↦ -f t) p.1 p.2) =
      fun p : ℝ × ℝ ↦ (0 : ℝ) - timeAverage f p.1 p.2 := by
    ext p; rw [timeAverage_neg, zero_sub]
  rw [bohlLower_def, heq, liminf_const_sub bohlFilter _ 0
    (isBoundedUnder_le_timeAverage_bohlFilter hf_bdd)
    (isCoboundedUnder_le_timeAverage_bohlFilter hf_bdd), zero_sub, bohlUpper_def]

private lemma cont_neg {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) :
    ContinuousOn (fun t ↦ -f t) (Ici 0) := hf.neg

private lemma bdd_neg {f : ℝ → ℝ} (hf : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) :
    ∃ M : ℝ, ∀ t ≥ 0, |-f t| ≤ M :=
  let ⟨M, hM⟩ := hf; ⟨M, fun t ht ↦ by simpa [abs_neg] using hM t ht⟩

/-- Left subtraction shift for upper Bohl exponents: `β⁺(c - f) = c - β⁻(f)`. -/
theorem bohlUpper_const_sub (hf_cont : ContinuousOn f (Ici 0))
    (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) (c : ℝ) :
    bohlUpper (fun t ↦ c - f t) = c - bohlLower f := by
  have heq : (fun t ↦ c - f t) = fun t ↦ -f t + c := by ext t; ring
  rw [heq, bohlUpper_add_const (cont_neg hf_cont) (bdd_neg hf_bdd) c, bohlUpper_neg hf_bdd]
  ring

/-- Left subtraction shift for lower Bohl exponents: `β⁻(c - f) = c - β⁺(f)`. -/
theorem bohlLower_const_sub (hf_cont : ContinuousOn f (Ici 0))
    (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) (c : ℝ) :
    bohlLower (fun t ↦ c - f t) = c - bohlUpper f := by
  have heq : (fun t ↦ c - f t) = fun t ↦ -f t + c := by ext t; ring
  rw [heq, bohlLower_add_const (cont_neg hf_cont) (bdd_neg hf_bdd) c, bohlLower_neg hf_bdd]
  ring

/-- Right subtraction shift for upper Bohl exponents: `β⁺(f - c) = β⁺(f) - c`. -/
theorem bohlUpper_sub_const (hf_cont : ContinuousOn f (Ici 0))
    (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) (c : ℝ) :
    bohlUpper (fun t ↦ f t - c) = bohlUpper f - c := by
  have heq : (fun t ↦ f t - c) = fun t ↦ f t + -c := by ext t; ring
  rw [heq, bohlUpper_add_const hf_cont hf_bdd (-c), sub_eq_add_neg]

/-- Right subtraction shift for lower Bohl exponents: `β⁻(f - c) = β⁻(f) - c`. -/
theorem bohlLower_sub_const (hf_cont : ContinuousOn f (Ici 0))
    (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) (c : ℝ) :
    bohlLower (fun t ↦ f t - c) = bohlLower f - c := by
  have heq : (fun t ↦ f t - c) = fun t ↦ f t + -c := by ext t; ring
  rw [heq, bohlLower_add_const hf_cont hf_bdd (-c), sub_eq_add_neg]

/-- Additive constant shift for upper Lyapunov exponents: `χ⁺(f + c) = χ⁺(f) + c`. -/
theorem lyapunovUpper_add_const (hf_cont : ContinuousOn f (Ici 0))
    (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) (c : ℝ) :
    lyapunovUpper (fun t ↦ f t + c) = lyapunovUpper f + c := by
  rw [lyapunovUpper_def]
  have hcongr : (fun t : ℝ ↦ timeAverage (fun r ↦ f r + c) 0 t) =ᶠ[atTop]
      fun t : ℝ ↦ timeAverage f 0 t + c :=
    (eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦
      timeAverage_add_const hf_cont c le_rfl (by linarith) (by linarith)
  exact (limsup_congr hcongr).trans (limsup_add_const atTop _ c
    (isBoundedUnder_le_timeAverage_atTop hf_bdd)
    (isCoboundedUnder_le_timeAverage_atTop hf_bdd))

/-- Additive constant shift for lower Lyapunov exponents: `χ⁻(f + c) = χ⁻(f) + c`. -/
theorem lyapunovLower_add_const (hf_cont : ContinuousOn f (Ici 0))
    (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) (c : ℝ) :
    lyapunovLower (fun t ↦ f t + c) = lyapunovLower f + c := by
  rw [lyapunovLower_def]
  have hcongr : (fun t : ℝ ↦ timeAverage (fun r ↦ f r + c) 0 t) =ᶠ[atTop]
      fun t : ℝ ↦ timeAverage f 0 t + c :=
    (eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦
      timeAverage_add_const hf_cont c le_rfl (by linarith) (by linarith)
  exact (liminf_congr hcongr).trans (liminf_add_const atTop _ c
    (isCoboundedUnder_ge_timeAverage_atTop hf_bdd)
    (isBoundedUnder_ge_timeAverage_atTop hf_bdd))

/-- Negation law for upper Lyapunov exponents: `χ⁺(-f) = -χ⁻(f)`. -/
theorem lyapunovUpper_neg (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) :
    lyapunovUpper (fun t ↦ -f t) = -lyapunovLower f := by
  have heq : (fun t : ℝ ↦ timeAverage (fun r ↦ -f r) 0 t) =
      fun t : ℝ ↦ (0 : ℝ) - timeAverage f 0 t := by
    ext t; rw [timeAverage_neg, zero_sub]
  rw [lyapunovUpper_def, heq, limsup_const_sub atTop _ 0
    (isCoboundedUnder_ge_timeAverage_atTop hf_bdd)
    (isBoundedUnder_ge_timeAverage_atTop hf_bdd), zero_sub, lyapunovLower_def]

/-- Negation law for lower Lyapunov exponents: `χ⁻(-f) = -χ⁺(f)`. -/
theorem lyapunovLower_neg (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) :
    lyapunovLower (fun t ↦ -f t) = -lyapunovUpper f := by
  have heq : (fun t : ℝ ↦ timeAverage (fun r ↦ -f r) 0 t) =
      fun t : ℝ ↦ (0 : ℝ) - timeAverage f 0 t := by
    ext t; rw [timeAverage_neg, zero_sub]
  rw [lyapunovLower_def, heq, liminf_const_sub atTop _ 0
    (isBoundedUnder_le_timeAverage_atTop hf_bdd)
    (isCoboundedUnder_le_timeAverage_atTop hf_bdd), zero_sub, lyapunovUpper_def]

/-- Left subtraction shift for upper Lyapunov exponents: `χ⁺(c - f) = c - χ⁻(f)`. -/
theorem lyapunovUpper_const_sub (hf_cont : ContinuousOn f (Ici 0))
    (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) (c : ℝ) :
    lyapunovUpper (fun t ↦ c - f t) = c - lyapunovLower f := by
  have heq : (fun t ↦ c - f t) = fun t ↦ -f t + c := by ext t; ring
  rw [heq, lyapunovUpper_add_const (cont_neg hf_cont) (bdd_neg hf_bdd) c, lyapunovUpper_neg hf_bdd]
  ring

/-- Left subtraction shift for lower Lyapunov exponents: `χ⁻(c - f) = c - χ⁺(f)`. -/
theorem lyapunovLower_const_sub (hf_cont : ContinuousOn f (Ici 0))
    (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) (c : ℝ) :
    lyapunovLower (fun t ↦ c - f t) = c - lyapunovUpper f := by
  have heq : (fun t ↦ c - f t) = fun t ↦ -f t + c := by ext t; ring
  rw [heq, lyapunovLower_add_const (cont_neg hf_cont) (bdd_neg hf_bdd) c, lyapunovLower_neg hf_bdd]
  ring

/-- Right subtraction shift for upper Lyapunov exponents: `χ⁺(f - c) = χ⁺(f) - c`. -/
theorem lyapunovUpper_sub_const (hf_cont : ContinuousOn f (Ici 0))
    (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) (c : ℝ) :
    lyapunovUpper (fun t ↦ f t - c) = lyapunovUpper f - c := by
  have heq : (fun t ↦ f t - c) = fun t ↦ f t + -c := by ext t; ring
  rw [heq, lyapunovUpper_add_const hf_cont hf_bdd (-c), sub_eq_add_neg]

/-- Right subtraction shift for lower Lyapunov exponents: `χ⁻(f - c) = χ⁻(f) - c`. -/
theorem lyapunovLower_sub_const (hf_cont : ContinuousOn f (Ici 0))
    (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) (c : ℝ) :
    lyapunovLower (fun t ↦ f t - c) = lyapunovLower f - c := by
  have heq : (fun t ↦ f t - c) = fun t ↦ f t + -c := by ext t; ring
  rw [heq, lyapunovLower_add_const hf_cont hf_bdd (-c), sub_eq_add_neg]

/-- For a continuous `ω`-periodic function (`0 < ω`), `timeAverage f s t` converges along
`Dynamics.bohlFilter` to `ODE.periodicAverage ω f`. -/
theorem tendsto_timeAverage_periodic {ω : ℝ} (hω : 0 < ω) (hf_cont : Continuous f)
    (hf_per : Function.Periodic f ω) :
    Tendsto (fun p : ℝ × ℝ ↦ timeAverage f p.1 p.2) bohlFilter (𝓝 (ODE.periodicAverage ω f)) := by
  let g : ℝ → ℝ := fun t ↦ f t - ODE.periodicAverage ω f
  have hg_cont : Continuous g := hf_cont.sub continuous_const
  have hg_per : Function.Periodic g ω := fun t ↦ by simp only [g, hf_per t]
  have hg_int : IntervalIntegrable g volume 0 ω := hg_cont.intervalIntegrable 0 ω
  have hg_zero : ∫ r in (0 : ℝ)..ω, g r = 0 := by
    rw [intervalIntegral.integral_sub (hf_cont.intervalIntegrable 0 ω) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, ODE.periodicAverage_def,
      mul_inv_cancel_left₀ hω.ne', sub_self]
  let m : ℝ := sInf ((fun t ↦ ∫ r in (0 : ℝ)..t, g r) '' Icc 0 ω)
  let M : ℝ := sSup ((fun t ↦ ∫ r in (0 : ℝ)..t, g r) '' Icc 0 ω)
  have hprim_bd : ∀ t : ℝ, m ≤ ∫ r in (0 : ℝ)..t, g r ∧ ∫ r in (0 : ℝ)..t, g r ≤ M := fun t ↦ by
    have hlow := hg_per.sInf_add_zsmul_le_integral_of_pos hg_int hω t
    have hhi := hg_per.integral_le_sSup_add_zsmul_of_pos hg_int hω t
    simp only [hg_zero, smul_zero, add_zero] at hlow hhi
    exact ⟨hlow, hhi⟩
  have hdiff_bd : ∀ s t : ℝ, |∫ r in s..t, g r| ≤ M - m := fun s t ↦ by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) 0 s) (hg_cont.intervalIntegrable (μ := volume) s t)
    have hst : ∫ r in s..t, g r = (∫ r in (0 : ℝ)..t, g r) - ∫ r in (0 : ℝ)..s, g r := by
      linarith
    rw [hst]
    exact abs_le.mpr ⟨by linarith [(hprim_bd t).1, (hprim_bd s).2],
      by linarith [(hprim_bd t).2, (hprim_bd s).1]⟩
  have hmM : 0 ≤ M - m := by linarith [(hprim_bd 0).1, (hprim_bd 0).2]
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_bohlFilter_iff]
  refine ⟨max 1 ((M - m + 1) / ε), fun s t _ hst ↦ ?_⟩
  have h1 : 1 ≤ t - s := (le_max_left _ _).trans hst
  have hpos : 0 < t - s := zero_lt_one.trans_le h1
  have h2 : (M - m + 1) / ε ≤ t - s := (le_max_right _ _).trans hst
  have havg_eq : timeAverage f s t - ODE.periodicAverage ω f = (t - s)⁻¹ * ∫ r in s..t, g r := by
    have hsub : ∫ r in s..t, g r = (∫ r in s..t, f r) - (t - s) * ODE.periodicAverage ω f := by
      rw [intervalIntegral.integral_sub (hf_cont.intervalIntegrable s t) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
    rw [timeAverage_apply, hsub, mul_sub, inv_mul_cancel_left₀ hpos.ne']
  rw [Real.dist_eq, havg_eq, abs_mul, abs_inv, abs_of_pos hpos]
  calc (t - s)⁻¹ * |∫ r in s..t, g r|
      ≤ (t - s)⁻¹ * (M - m) := mul_le_mul_of_nonneg_left (hdiff_bd s t) (by positivity)
    _ < (t - s)⁻¹ * (M - m + 1) := mul_lt_mul_of_pos_left (lt_add_one _) (by positivity)
    _ ≤ ε := by
        rw [inv_mul_eq_div, div_le_iff₀ hpos]
        nlinarith [(div_le_iff₀ hε).mp h2]

/-- Upper Bohl exponent of a continuous `ω`-periodic function (`0 < ω`) equals its periodic
average. -/
theorem bohlUpper_periodic {ω : ℝ} (hω : 0 < ω) (hf_cont : Continuous f)
    (hf_per : Function.Periodic f ω) : bohlUpper f = ODE.periodicAverage ω f :=
  (tendsto_timeAverage_periodic hω hf_cont hf_per).limsup_eq

/-- Lower Bohl exponent of a continuous `ω`-periodic function (`0 < ω`) equals its periodic
average. -/
theorem bohlLower_periodic {ω : ℝ} (hω : 0 < ω) (hf_cont : Continuous f)
    (hf_per : Function.Periodic f ω) : bohlLower f = ODE.periodicAverage ω f :=
  (tendsto_timeAverage_periodic hω hf_cont hf_per).liminf_eq

/-- Upper Lyapunov exponent of a continuous `ω`-periodic function (`0 < ω`) equals its periodic
average. -/
theorem lyapunovUpper_periodic {ω : ℝ} (hω : 0 < ω) (hf_cont : Continuous f)
    (hf_per : Function.Periodic f ω) : lyapunovUpper f = ODE.periodicAverage ω f :=
  ((tendsto_timeAverage_periodic hω hf_cont hf_per).comp
    tendsto_zero_prod_atTop_bohlFilter).limsup_eq

/-- Lower Lyapunov exponent of a continuous `ω`-periodic function (`0 < ω`) equals its periodic
average. -/
theorem lyapunovLower_periodic {ω : ℝ} (hω : 0 < ω) (hf_cont : Continuous f)
    (hf_per : Function.Periodic f ω) : lyapunovLower f = ODE.periodicAverage ω f :=
  ((tendsto_timeAverage_periodic hω hf_cont hf_per).comp
    tendsto_zero_prod_atTop_bohlFilter).liminf_eq

/-- Upper Bohl exponent threshold equivalence: `β⁺(f) < λ` holds if and only if all sufficiently
long time averages on `[0, ∞)` are uniformly bounded above by `λ - α` for some `α > 0`. -/
theorem bohlUpper_lt_iff (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) {lam : ℝ} :
    bohlUpper f < lam ↔
      ∃ α T : ℝ, 0 < α ∧ 0 < T ∧ ∀ s t : ℝ, 0 ≤ s → T ≤ t - s → timeAverage f s t ≤ lam - α := by
  constructor
  · intro hlt
    have hα : 0 < (lam - bohlUpper f) / 2 := by linarith
    have hev : ∀ᶠ p in bohlFilter, timeAverage f p.1 p.2 < lam - (lam - bohlUpper f) / 2 :=
      eventually_lt_of_limsup_lt (by rw [← bohlUpper_def]; linarith)
        (isBoundedUnder_le_timeAverage_bohlFilter hf_bdd)
    obtain ⟨T, hT, hbound⟩ := eventually_bohlFilter_iff_pos.mp hev
    exact ⟨(lam - bohlUpper f) / 2, T, hα, hT, fun s t hs hst ↦ (hbound s t hs hst).le⟩
  · rintro ⟨α, T, hα, _, hbound⟩
    have hle : bohlUpper f ≤ lam - α := limsup_le_of_le
      (isCoboundedUnder_le_timeAverage_bohlFilter hf_bdd)
      (eventually_bohlFilter_iff.mpr ⟨T, hbound⟩)
    linarith

/-- Lower Bohl exponent threshold equivalence: `λ < β⁻(f)` holds if and only if all sufficiently
long time averages on `[0, ∞)` are uniformly bounded below by `λ + η` for some `η > 0`. -/
theorem lt_bohlLower_iff (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) {lam : ℝ} :
    lam < bohlLower f ↔
      ∃ η T : ℝ, 0 < η ∧ 0 < T ∧ ∀ s t : ℝ, 0 ≤ s → T ≤ t - s → lam + η ≤ timeAverage f s t := by
  constructor
  · intro hlt
    have hη : 0 < (bohlLower f - lam) / 2 := by linarith
    have hev : ∀ᶠ p in bohlFilter, lam + (bohlLower f - lam) / 2 < timeAverage f p.1 p.2 :=
      eventually_lt_of_lt_liminf (by rw [← bohlLower_def]; linarith)
        (isBoundedUnder_ge_timeAverage_bohlFilter hf_bdd)
    obtain ⟨T, hT, hbound⟩ := eventually_bohlFilter_iff_pos.mp hev
    exact ⟨(bohlLower f - lam) / 2, T, hη, hT, fun s t hs hst ↦ (hbound s t hs hst).le⟩
  · rintro ⟨η, T, hη, _, hbound⟩
    have hle : lam + η ≤ bohlLower f := le_liminf_of_le
      (isCoboundedUnder_ge_timeAverage_bohlFilter hf_bdd)
      (eventually_bohlFilter_iff.mpr ⟨T, hbound⟩)
    linarith

/-- Monotonicity of upper Bohl exponents: if `f ≤ g` on `[0, ∞)`, then `β⁺(f) ≤ β⁺(g)`. -/
theorem bohlUpper_mono {g : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hg_cont : ContinuousOn g (Ici 0)) (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M)
    (hg_bdd : ∃ M : ℝ, ∀ t ≥ 0, |g t| ≤ M) (hfg : ∀ t ≥ 0, f t ≤ g t) :
    bohlUpper f ≤ bohlUpper g := by
  rw [bohlUpper_def, bohlUpper_def]
  exact limsup_le_limsup
    (eventually_bohlFilter_iff.mpr ⟨0, fun s t hs hst ↦
      timeAverage_mono hf_cont hg_cont hfg hs (by linarith)⟩)
    (isCoboundedUnder_le_timeAverage_bohlFilter hf_bdd)
    (isBoundedUnder_le_timeAverage_bohlFilter hg_bdd)

/-- Monotonicity of lower Bohl exponents: if `f ≤ g` on `[0, ∞)`, then `β⁻(f) ≤ β⁻(g)`. -/
theorem bohlLower_mono {g : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hg_cont : ContinuousOn g (Ici 0)) (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M)
    (hg_bdd : ∃ M : ℝ, ∀ t ≥ 0, |g t| ≤ M) (hfg : ∀ t ≥ 0, f t ≤ g t) :
    bohlLower f ≤ bohlLower g := by
  rw [bohlLower_def, bohlLower_def]
  exact liminf_le_liminf
    (eventually_bohlFilter_iff.mpr ⟨0, fun s t hs hst ↦
      timeAverage_mono hf_cont hg_cont hfg hs (by linarith)⟩)
    (isBoundedUnder_ge_timeAverage_bohlFilter hf_bdd)
    (isCoboundedUnder_ge_timeAverage_bohlFilter hg_bdd)

/-- Monotonicity of upper Lyapunov exponents: if `f ≤ g` on `[0, ∞)`, then `χ⁺(f) ≤ χ⁺(g)`. -/
theorem lyapunovUpper_mono {g : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hg_cont : ContinuousOn g (Ici 0)) (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M)
    (hg_bdd : ∃ M : ℝ, ∀ t ≥ 0, |g t| ≤ M) (hfg : ∀ t ≥ 0, f t ≤ g t) :
    lyapunovUpper f ≤ lyapunovUpper g := by
  rw [lyapunovUpper_def, lyapunovUpper_def]
  exact limsup_le_limsup
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ timeAverage_mono hf_cont hg_cont hfg le_rfl ht)
    (isCoboundedUnder_le_timeAverage_atTop hf_bdd)
    (isBoundedUnder_le_timeAverage_atTop hg_bdd)

/-- Monotonicity of lower Lyapunov exponents: if `f ≤ g` on `[0, ∞)`, then `χ⁻(f) ≤ χ⁻(g)`. -/
theorem lyapunovLower_mono {g : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hg_cont : ContinuousOn g (Ici 0)) (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M)
    (hg_bdd : ∃ M : ℝ, ∀ t ≥ 0, |g t| ≤ M) (hfg : ∀ t ≥ 0, f t ≤ g t) :
    lyapunovLower f ≤ lyapunovLower g := by
  rw [lyapunovLower_def, lyapunovLower_def]
  exact liminf_le_liminf
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ timeAverage_mono hf_cont hg_cont hfg le_rfl ht)
    (isBoundedUnder_ge_timeAverage_atTop hf_bdd)
    (isCoboundedUnder_ge_timeAverage_atTop hg_bdd)

private lemma timeAverage_sub_shift_le (hf_cont : ContinuousOn f (Ici 0)) {M : ℝ}
    (hM : ∀ r ≥ 0, |f r| ≤ M) {s h t : ℝ} (hs : 0 ≤ s) (hsh : s ≤ h) (hht : h < t) :
    |timeAverage f s t - timeAverage f h t| ≤ 2 * M * h / (t - s) := by
  have hh0 : 0 ≤ h := hs.trans hsh
  have ht0 : 0 ≤ t := hh0.trans hht.le
  have hts_pos : 0 < t - s := by linarith
  have hth_pos : 0 < t - h := sub_pos.mpr hht
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 le_rfl)
  have hint_sh : IntervalIntegrable f volume s h :=
    (hf_cont.mono (ordConnected_Ici.uIcc_subset hs hh0)).intervalIntegrable
  have hint_ht : IntervalIntegrable f volume h t :=
    (hf_cont.mono (ordConnected_Ici.uIcc_subset hh0 ht0)).intervalIntegrable
  have hsplit : ∫ r in s..t, f r = (∫ r in s..h, f r) + ∫ r in h..t, f r :=
    (intervalIntegral.integral_add_adjacent_intervals hint_sh hint_ht).symm
  have hdiff_eq : timeAverage f s t - timeAverage f h t =
      (t - s)⁻¹ * (∫ r in s..h, f r) - ((h - s) / (t - s)) * timeAverage f h t := by
    rw [timeAverage_apply, timeAverage_apply, hsplit]
    field_simp [hts_pos.ne', hth_pos.ne']
    ring
  have hint_bd : |∫ r in s..h, f r| ≤ M * h := by
    have hnorm : |∫ r in s..h, f r| ≤ M * |h - s| := by
      calc |∫ r in s..h, f r|
          = ‖∫ r in s..h, f r‖ := (Real.norm_eq_abs _).symm
        _ ≤ M * |h - s| := intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ by
            have hr0 : 0 ≤ r := (ordConnected_Ici.uIcc_subset hs hh0) (uIoc_subset_uIcc hr)
            simpa only [Real.norm_eq_abs] using hM r hr0
    rw [abs_of_nonneg (sub_nonneg.mpr hsh)] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_left (by linarith) hM0)
  have havg_bd : |timeAverage f h t| ≤ M := timeAverage_abs_le hM hh0 ht0
  rw [hdiff_eq]
  calc |(t - s)⁻¹ * (∫ r in s..h, f r) - ((h - s) / (t - s)) * timeAverage f h t|
      ≤ |(t - s)⁻¹ * (∫ r in s..h, f r)| + |((h - s) / (t - s)) * timeAverage f h t| :=
        abs_sub _ _
    _ = (t - s)⁻¹ * |∫ r in s..h, f r| + ((h - s) / (t - s)) * |timeAverage f h t| := by
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hts_pos),
          abs_of_nonneg (div_nonneg (sub_nonneg.mpr hsh) hts_pos.le)]
    _ ≤ (t - s)⁻¹ * (M * h) + (h / (t - s)) * M := by
        refine add_le_add (mul_le_mul_of_nonneg_left hint_bd (inv_pos.mpr hts_pos).le) ?_
        exact mul_le_mul (div_le_div_of_nonneg_right (by linarith) hts_pos.le) havg_bd
          (abs_nonneg _) (div_nonneg hh0 hts_pos.le)
    _ = 2 * M * h / (t - s) := by ring

private lemma lyapunovUpper_lt_iff (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) {lam : ℝ} :
    lyapunovUpper f < lam ↔
      ∃ α T : ℝ, 0 < α ∧ 0 < T ∧ ∀ t : ℝ, T ≤ t → timeAverage f 0 t ≤ lam - α := by
  constructor
  · intro hlt
    have hα : 0 < (lam - lyapunovUpper f) / 2 := by linarith
    have hev : ∀ᶠ t : ℝ in atTop, timeAverage f 0 t < lam - (lam - lyapunovUpper f) / 2 :=
      eventually_lt_of_limsup_lt (by rw [← lyapunovUpper_def]; linarith)
        (isBoundedUnder_le_timeAverage_atTop hf_bdd)
    obtain ⟨T, hbound⟩ := eventually_atTop.mp hev
    exact ⟨(lam - lyapunovUpper f) / 2, max T 1, hα, by positivity,
      fun t ht ↦ (hbound t ((le_max_left T 1).trans ht)).le⟩
  · rintro ⟨α, T, hα, _, hbound⟩
    have hle : lyapunovUpper f ≤ lam - α := limsup_le_of_le
      (isCoboundedUnder_le_timeAverage_atTop hf_bdd) (eventually_atTop.mpr ⟨T, hbound⟩)
    linarith

/-- Shift invariance for upper Bohl exponents: `β⁺(t ↦ f (t + h)) = β⁺(f)` for all `h ≥ 0`. -/
theorem bohlUpper_shift (hf_cont : ContinuousOn f (Ici 0))
    (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) {h : ℝ} (hh : 0 ≤ h) :
    bohlUpper (fun t ↦ f (t + h)) = bohlUpper f := by
  let g : ℝ → ℝ := fun t ↦ f (t + h)
  obtain ⟨M, hM⟩ := hf_bdd
  have hf_bdd' : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M := ⟨M, hM⟩
  have hg_bdd : ∃ M : ℝ, ∀ t ≥ 0, |g t| ≤ M := ⟨M, fun t ht ↦ hM (t + h) (add_nonneg ht hh)⟩
  have h_le : ∀ lam : ℝ, bohlUpper f < lam → bohlUpper g < lam := fun lam hlt ↦ by
    obtain ⟨α, T, hα, hT, havg⟩ := (bohlUpper_lt_iff hf_bdd').mp hlt
    refine (bohlUpper_lt_iff hg_bdd).mpr ⟨α, T, hα, hT, fun s t hs hst ↦ ?_⟩
    rw [show timeAverage g s t = timeAverage f (s + h) (t + h) from timeAverage_shift f h s t]
    exact havg (s + h) (t + h) (add_nonneg hs hh) (by linarith)
  have h_ge : ∀ lam : ℝ, bohlUpper g < lam → bohlUpper f < lam := fun lam hlt ↦ by
    obtain ⟨α, T, hα, hT, havg⟩ := (bohlUpper_lt_iff hg_bdd).mp hlt
    let T₁ : ℝ := max (T + h) ((2 * M * h + 1) / (α / 2))
    have hT₁ : 0 < T₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    refine (bohlUpper_lt_iff hf_bdd').mpr ⟨α / 2, T₁, by positivity, hT₁, fun s t hs hst ↦ ?_⟩
    by_cases hhs : h ≤ s
    · have havg_eq : timeAverage f s t = timeAverage g (s - h) (t - h) := by
        rw [timeAverage_shift]; simp only [sub_add_cancel]
      rw [havg_eq]
      exact (havg (s - h) (t - h) (sub_nonneg.mpr hhs)
        (by linarith [(le_max_left (T + h) ((2 * M * h + 1) / (α / 2))).trans hst])).trans
        (by linarith)
    · have hsh : s ≤ h := (lt_of_not_ge hhs).le
      have hth : h < t := by linarith [(le_max_left (T + h) ((2 * M * h + 1) / (α / 2))).trans hst]
      have hT_le : T ≤ (t - h) - 0 := by
        linarith [(le_max_left (T + h) ((2 * M * h + 1) / (α / 2))).trans hst]
      have hg_bd : timeAverage f h t ≤ lam - α := by
        have heq : timeAverage f h t = timeAverage g 0 (t - h) := by
          rw [timeAverage_shift, zero_add, sub_add_cancel]
        rw [heq]; exact havg 0 (t - h) le_rfl hT_le
      have hdiff := timeAverage_sub_shift_le hf_cont hM hs hsh hth
      have hts_pos : 0 < t - s := hT₁.trans_le hst
      have hsmall : 2 * M * h / (t - s) ≤ α / 2 := by
        have hdiv : (2 * M * h + 1) / (α / 2) ≤ t - s := (le_max_right _ _).trans hst
        have hmul := (div_le_iff₀ (by positivity : 0 < α / 2)).mp hdiv
        rw [div_le_iff₀ hts_pos]
        linarith
      linarith [(abs_le.mp hdiff).2]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact lt_irrefl _ (h_ge (bohlUpper f) hlt)
  · exact lt_irrefl _ (h_le (bohlUpper g) hgt)

/-- Shift invariance for lower Bohl exponents: `β⁻(t ↦ f (t + h)) = β⁻(f)` for all `h ≥ 0`. -/
theorem bohlLower_shift (hf_cont : ContinuousOn f (Ici 0))
    (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) {h : ℝ} (hh : 0 ≤ h) :
    bohlLower (fun t ↦ f (t + h)) = bohlLower f := by
  have hbdd' : ∃ M : ℝ, ∀ t ≥ 0, |f (t + h)| ≤ M := by
    obtain ⟨M, hM⟩ := hf_bdd; exact ⟨M, fun t ht ↦ hM (t + h) (add_nonneg ht hh)⟩
  have hneg := bohlUpper_shift (cont_neg hf_cont) (bdd_neg hf_bdd) hh
  rw [bohlUpper_neg hbdd', bohlUpper_neg hf_bdd] at hneg
  linarith

/-- Shift invariance for upper Lyapunov exponents: `χ⁺(t ↦ f (t + h)) = χ⁺(f)` for all
`h ≥ 0`. -/
theorem lyapunovUpper_shift (hf_cont : ContinuousOn f (Ici 0))
    (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) {h : ℝ} (hh : 0 ≤ h) :
    lyapunovUpper (fun t ↦ f (t + h)) = lyapunovUpper f := by
  let g : ℝ → ℝ := fun t ↦ f (t + h)
  obtain ⟨M, hM⟩ := hf_bdd
  have hf_bdd' : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M := ⟨M, hM⟩
  have hg_bdd : ∃ M : ℝ, ∀ t ≥ 0, |g t| ≤ M := ⟨M, fun t ht ↦ hM (t + h) (add_nonneg ht hh)⟩
  have h_le : ∀ lam : ℝ, lyapunovUpper f < lam → lyapunovUpper g < lam := fun lam hlt ↦ by
    obtain ⟨α, T, hα, hT, havg⟩ := (lyapunovUpper_lt_iff hf_bdd').mp hlt
    let T₁ : ℝ := max T ((2 * M * h + 1) / (α / 2))
    have hT₁ : 0 < T₁ := lt_of_lt_of_le hT (le_max_left _ _)
    refine (lyapunovUpper_lt_iff hg_bdd).mpr ⟨α / 2, T₁, by positivity, hT₁, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := hT₁.trans_le ht
    have hdiff := timeAverage_sub_shift_le hf_cont hM le_rfl hh (by linarith : h < t + h)
    have havg_bd : timeAverage f 0 (t + h) ≤ lam - α :=
      havg (t + h) (by linarith [(le_max_left T ((2 * M * h + 1) / (α / 2))).trans ht])
    have heq : timeAverage g 0 t = timeAverage f h (t + h) := by
      rw [timeAverage_shift, zero_add]
    have hsmall : 2 * M * h / (t + h - 0) ≤ α / 2 := by
      have hdiv : (2 * M * h + 1) / (α / 2) ≤ t := (le_max_right _ _).trans ht
      have hmul := (div_le_iff₀ (by positivity : 0 < α / 2)).mp hdiv
      rw [div_le_iff₀ (by linarith : 0 < t + h - 0)]
      nlinarith
    rw [heq]
    linarith [(abs_le.mp hdiff).1]
  have h_ge : ∀ lam : ℝ, lyapunovUpper g < lam → lyapunovUpper f < lam := fun lam hlt ↦ by
    obtain ⟨α, T, hα, hT, havg⟩ := (lyapunovUpper_lt_iff hg_bdd).mp hlt
    let T₁ : ℝ := max (T + h) ((2 * M * h + 1) / (α / 2))
    have hT₁ : 0 < T₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    refine (lyapunovUpper_lt_iff hf_bdd').mpr ⟨α / 2, T₁, by positivity, hT₁, fun t ht ↦ ?_⟩
    have hth : h < t := by linarith [(le_max_left (T + h) ((2 * M * h + 1) / (α / 2))).trans ht]
    have hdiff := timeAverage_sub_shift_le hf_cont hM le_rfl hh hth
    have havg_bd : timeAverage f h t ≤ lam - α := by
      have heq : timeAverage f h t = timeAverage g 0 (t - h) := by
        rw [timeAverage_shift, zero_add, sub_add_cancel]
      rw [heq]
      exact havg (t - h) (by linarith [(le_max_left (T + h) ((2 * M * h + 1) / (α / 2))).trans ht])
    have hsmall : 2 * M * h / (t - 0) ≤ α / 2 := by
      have hdiv : (2 * M * h + 1) / (α / 2) ≤ t := (le_max_right _ _).trans ht
      have hmul := (div_le_iff₀ (by positivity : 0 < α / 2)).mp hdiv
      rw [div_le_iff₀ (by linarith : 0 < t - 0)]
      nlinarith
    linarith [(abs_le.mp hdiff).2]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact lt_irrefl _ (h_ge (lyapunovUpper f) hlt)
  · exact lt_irrefl _ (h_le (lyapunovUpper g) hgt)

/-- Shift invariance for lower Lyapunov exponents: `χ⁻(t ↦ f (t + h)) = χ⁻(f)` for all
`h ≥ 0`. -/
theorem lyapunovLower_shift (hf_cont : ContinuousOn f (Ici 0))
    (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) {h : ℝ} (hh : 0 ≤ h) :
    lyapunovLower (fun t ↦ f (t + h)) = lyapunovLower f := by
  have hbdd' : ∃ M : ℝ, ∀ t ≥ 0, |f (t + h)| ≤ M := by
    obtain ⟨M, hM⟩ := hf_bdd; exact ⟨M, fun t ht ↦ hM (t + h) (add_nonneg ht hh)⟩
  have hneg := lyapunovUpper_shift (cont_neg hf_cont) (bdd_neg hf_bdd) hh
  rw [lyapunovUpper_neg hbdd', lyapunovUpper_neg hf_bdd] at hneg
  linarith

end BoundedExponents

end TimeAveragesAndExponents

/-! ### 2. Scalar propagator and half-line exponential dichotomies -/

section ScalarPropagator

/-- Scalar fundamental propagator `Φ(t, s) = exp (∫ r in s..t, f r)` of `x' = f(t) x`. -/
noncomputable def scalarPropagator (f : ℝ → ℝ) (t s : ℝ) : ℝ :=
  Real.exp (∫ r in s..t, f r)

lemma scalarPropagator_def (f : ℝ → ℝ) :
    scalarPropagator f = fun t s ↦ Real.exp (∫ r in s..t, f r) := rfl

@[simp, grind =]
lemma scalarPropagator_apply (f : ℝ → ℝ) (t s : ℝ) :
    scalarPropagator f t s = Real.exp (∫ r in s..t, f r) := rfl

/-- Diagonal identity `Φ(t, t) = 1`. -/
lemma scalarPropagator_self (f : ℝ → ℝ) (t : ℝ) : scalarPropagator f t t = 1 := by
  simp

/-- Strict positivity of `Dynamics.scalarPropagator`. -/
lemma scalarPropagator_pos (f : ℝ → ℝ) (t s : ℝ) : 0 < scalarPropagator f t s :=
  Real.exp_pos _

/-- Nonvanishing of `Dynamics.scalarPropagator`. -/
lemma scalarPropagator_ne_zero (f : ℝ → ℝ) (t s : ℝ) : scalarPropagator f t s ≠ 0 :=
  (scalarPropagator_pos f t s).ne'

/-- Cocycle identity `Φ(t, u) * Φ(u, s) = Φ(t, s)` on `[0, ∞)` when `f` is continuous on
`[0, ∞)`. -/
theorem scalarPropagator_mul {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) {t u s : ℝ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hs : 0 ≤ s) :
    scalarPropagator f t u * scalarPropagator f u s = scalarPropagator f t s := by
  have hint₁ : IntervalIntegrable f volume s u :=
    (hf.mono (ordConnected_Ici.uIcc_subset hs hu)).intervalIntegrable
  have hint₂ : IntervalIntegrable f volume u t :=
    (hf.mono (ordConnected_Ici.uIcc_subset hu ht)).intervalIntegrable
  rw [scalarPropagator_apply, scalarPropagator_apply, scalarPropagator_apply, ← Real.exp_add,
    add_comm, intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂]

/-- Inversion law `(Φ(t, s))⁻¹ = Φ(s, t)`. -/
theorem scalarPropagator_inv (f : ℝ → ℝ) (t s : ℝ) :
    (scalarPropagator f t s)⁻¹ = scalarPropagator f s t := by
  rw [scalarPropagator_apply, scalarPropagator_apply, ← Real.exp_neg,
    intervalIntegral.integral_symm s t]

/-- Exponential representation of `Dynamics.scalarPropagator` via `Dynamics.timeAverage` for
distinct endpoints `t ≠ s`. -/
theorem scalarPropagator_eq_exp_timeAverage (f : ℝ → ℝ) {t s : ℝ} (hts : t ≠ s) :
    scalarPropagator f t s = Real.exp ((t - s) * timeAverage f s t) := by
  rw [scalarPropagator_apply, timeAverage_apply,
    mul_inv_cancel_left₀ (sub_ne_zero.mpr hts)]

/-- Half-line derivative of `τ ↦ scalarPropagator f τ s` on `[0, ∞)`. -/
theorem hasDerivWithinAt_scalarPropagator_fst {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ scalarPropagator f τ s) (f t * scalarPropagator f t s) (Ici 0) t := by
  let f' : ℝ → ℝ := fun r ↦ f (max 0 r)
  have hf' : Continuous f' :=
    hf.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _
  have hcongr : EqOn (fun τ ↦ Real.exp (∫ r in s..τ, f r))
      (fun τ ↦ Real.exp (∫ r in s..τ, f' r)) (Ici 0) := fun τ hτ ↦ by
    dsimp only
    congr 1
    exact intervalIntegral.integral_congr fun r hr ↦ by
      have hr0 : 0 ≤ r := ordConnected_Ici.uIcc_subset hs hτ hr
      rw [show f' r = f (max 0 r) from rfl, max_eq_right hr0]
  have hd : HasDerivWithinAt (fun τ ↦ Real.exp (∫ r in s..τ, f' r))
      (Real.exp (∫ r in s..t, f' r) * f' t) (Ici 0) t :=
    (hf'.integral_hasStrictDerivAt s t).hasDerivAt.exp.hasDerivWithinAt
  refine (hd.congr hcongr (hcongr ht)).congr_deriv ?_
  have hft : f' t = f t := by rw [show f' t = f (max 0 t) from rfl, max_eq_right ht]
  have hint : ∫ r in s..t, f' r = ∫ r in s..t, f r :=
    intervalIntegral.integral_congr fun r hr ↦ by
      rw [show f' r = f (max 0 r) from rfl, max_eq_right (ordConnected_Ici.uIcc_subset hs ht hr)]
  rw [hft, hint, mul_comm, scalarPropagator_apply]

/-- Half-line derivative of `σ ↦ scalarPropagator f t σ` on `[0, ∞)`. -/
theorem hasDerivWithinAt_scalarPropagator_snd {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    HasDerivWithinAt (fun σ ↦ scalarPropagator f t σ)
      (-f s * scalarPropagator f t s) (Ici 0) s := by
  let f' : ℝ → ℝ := fun r ↦ f (max 0 r)
  have hf' : Continuous f' :=
    hf.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _
  have hcongr : EqOn (fun σ ↦ Real.exp (∫ r in σ..t, f r))
      (fun σ ↦ Real.exp (-(∫ r in t..σ, f' r))) (Ici 0) := fun σ hσ ↦ by
    dsimp only
    congr 1
    have hint1 : ∫ r in σ..t, f r = ∫ r in σ..t, f' r :=
      intervalIntegral.integral_congr fun r hr ↦ by
        rw [show f' r = f (max 0 r) from rfl, max_eq_right (ordConnected_Ici.uIcc_subset hσ ht hr)]
    rw [hint1, intervalIntegral.integral_symm σ t, neg_neg]
  have hd : HasDerivWithinAt (fun σ ↦ Real.exp (-(∫ r in t..σ, f' r)))
      (Real.exp (-(∫ r in t..s, f' r)) * (-f' s)) (Ici 0) s :=
    (hf'.integral_hasStrictDerivAt t s).hasDerivAt.neg.exp.hasDerivWithinAt
  refine (hd.congr hcongr (hcongr hs)).congr_deriv ?_
  have hfs : f' s = f s := by rw [show f' s = f (max 0 s) from rfl, max_eq_right hs]
  have hint : -(∫ r in t..s, f' r) = ∫ r in s..t, f r := by
    have hint2 : ∫ r in s..t, f' r = ∫ r in s..t, f r :=
      intervalIntegral.integral_congr fun r hr ↦ by
        rw [show f' r = f (max 0 r) from rfl, max_eq_right (ordConnected_Ici.uIcc_subset hs ht hr)]
    rw [intervalIntegral.integral_symm s t, neg_neg, hint2]
  rw [hfs, hint, mul_comm, scalarPropagator_apply]

/-- Uniqueness of solutions of `x' = f x` on `[0, ∞)`: any solution satisfies
`x t = scalarPropagator f t t₀ * x t₀` for all `t, t₀ ≥ 0`. -/
theorem eq_scalarPropagator_mul_of_hasDerivWithinAt {f x : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hx : ∀ t ∈ Ici 0, HasDerivWithinAt x (f t * x t) (Ici 0) t) {t₀ t : ℝ}
    (ht₀ : 0 ≤ t₀) (ht : 0 ≤ t) :
    x t = scalarPropagator f t t₀ * x t₀ := by
  have h := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Ici hf
    (fun u hu ↦ by convert hx u hu using 1) ht₀ ht
  simpa only [smul_eq_mul, scalarPropagator_apply] using h

end ScalarPropagator

section DichotomyDefinitions

/-- Forward half-line scalar exponential dichotomy with spectral shift `λ`: there exist `K ≥ 1` and
`α > 0` such that `Φ(τ, s) exp(-λ(τ - s)) ≤ K exp(-α(τ - s))` for all `0 ≤ s ≤ τ`. -/
def HasForwardScalarExpDichotomy (f : ℝ → ℝ) (lam : ℝ) : Prop :=
  ∃ K α : ℝ, 1 ≤ K ∧ 0 < α ∧ ∀ τ s : ℝ, 0 ≤ s → s ≤ τ →
    scalarPropagator f τ s * Real.exp (-lam * (τ - s)) ≤ K * Real.exp (-α * (τ - s))

lemma hasForwardScalarExpDichotomy_def (f : ℝ → ℝ) (lam : ℝ) :
    HasForwardScalarExpDichotomy f lam =
      (∃ K α : ℝ, 1 ≤ K ∧ 0 < α ∧ ∀ τ s : ℝ, 0 ≤ s → s ≤ τ →
        scalarPropagator f τ s * Real.exp (-lam * (τ - s)) ≤ K * Real.exp (-α * (τ - s))) := rfl

@[grind =]
lemma hasForwardScalarExpDichotomy_iff_exists {f : ℝ → ℝ} {lam : ℝ} :
    HasForwardScalarExpDichotomy f lam ↔
      ∃ K α : ℝ, 1 ≤ K ∧ 0 < α ∧ ∀ τ s : ℝ, 0 ≤ s → s ≤ τ →
        scalarPropagator f τ s * Real.exp (-lam * (τ - s)) ≤ K * Real.exp (-α * (τ - s)) :=
  Iff.rfl

/-- Backward half-line scalar exponential dichotomy with spectral shift `λ`: there exist `L ≥ 1` and
`η > 0` such that `Φ(τ, s) exp(-λ(τ - s)) ≤ L exp(-η(s - τ))` for all `0 ≤ τ ≤ s`. -/
def HasBackwardScalarExpDichotomy (f : ℝ → ℝ) (lam : ℝ) : Prop :=
  ∃ L η : ℝ, 1 ≤ L ∧ 0 < η ∧ ∀ τ s : ℝ, 0 ≤ τ → τ ≤ s →
    scalarPropagator f τ s * Real.exp (-lam * (τ - s)) ≤ L * Real.exp (-η * (s - τ))

lemma hasBackwardScalarExpDichotomy_def (f : ℝ → ℝ) (lam : ℝ) :
    HasBackwardScalarExpDichotomy f lam =
      (∃ L η : ℝ, 1 ≤ L ∧ 0 < η ∧ ∀ τ s : ℝ, 0 ≤ τ → τ ≤ s →
        scalarPropagator f τ s * Real.exp (-lam * (τ - s)) ≤ L * Real.exp (-η * (s - τ))) := rfl

@[grind =]
lemma hasBackwardScalarExpDichotomy_iff_exists {f : ℝ → ℝ} {lam : ℝ} :
    HasBackwardScalarExpDichotomy f lam ↔
      ∃ L η : ℝ, 1 ≤ L ∧ 0 < η ∧ ∀ τ s : ℝ, 0 ≤ τ → τ ≤ s →
        scalarPropagator f τ s * Real.exp (-lam * (τ - s)) ≤ L * Real.exp (-η * (s - τ)) :=
  Iff.rfl

/-- Scalar exponential dichotomy on `[0, ∞)` at spectral shift `λ`: either a forward or a backward
half-line scalar exponential dichotomy holds. -/
def HasScalarExpDichotomy (f : ℝ → ℝ) (lam : ℝ) : Prop :=
  HasForwardScalarExpDichotomy f lam ∨ HasBackwardScalarExpDichotomy f lam

lemma hasScalarExpDichotomy_def (f : ℝ → ℝ) (lam : ℝ) :
    HasScalarExpDichotomy f lam =
      (HasForwardScalarExpDichotomy f lam ∨ HasBackwardScalarExpDichotomy f lam) := rfl

@[simp, grind =]
lemma hasScalarExpDichotomy_iff {f : ℝ → ℝ} {lam : ℝ} :
    HasScalarExpDichotomy f lam ↔
      HasForwardScalarExpDichotomy f lam ∨ HasBackwardScalarExpDichotomy f lam := Iff.rfl

/-- Scalar dichotomy spectrum on `[0, ∞)`: the set of `λ ∈ ℝ` at which `x' = (f(t) - λ) x` fails
to admit a half-line scalar exponential dichotomy. -/
def scalarDichotomySpectrum (f : ℝ → ℝ) : Set ℝ :=
  {lam : ℝ | ¬ HasScalarExpDichotomy f lam}

lemma scalarDichotomySpectrum_def (f : ℝ → ℝ) :
    scalarDichotomySpectrum f = {lam : ℝ | ¬ HasScalarExpDichotomy f lam} := rfl

@[simp, grind =]
lemma mem_scalarDichotomySpectrum_iff {f : ℝ → ℝ} {lam : ℝ} :
    lam ∈ scalarDichotomySpectrum f ↔ ¬ HasScalarExpDichotomy f lam := Iff.rfl

/-- Evolution operator `T_f(t, s) : ℝ →L[ℝ] ℝ` associated to `x' = f(t) x`, acting as scalar
multiplication by `scalarPropagator f t s`. -/
noncomputable def scalarEvolOp (f : ℝ → ℝ) (t s : ℝ) : ℝ →L[ℝ] ℝ :=
  scalarPropagator f t s • ContinuousLinearMap.id ℝ ℝ

lemma scalarEvolOp_def (f : ℝ → ℝ) (t s : ℝ) :
    scalarEvolOp f t s = scalarPropagator f t s • ContinuousLinearMap.id ℝ ℝ := rfl

@[simp, grind =]
lemma scalarEvolOp_apply (f : ℝ → ℝ) (t s v : ℝ) :
    scalarEvolOp f t s v = scalarPropagator f t s * v := rfl

/-- When `f` is continuous on `[0, ∞)`, `scalarEvolOp f` forms a continuous-time half-line
evolution family. -/
theorem isHalfLineEvolutionFamily_scalarEvolOp {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) :
    IsHalfLineEvolutionFamily (scalarEvolOp f) := by
  refine ⟨fun t _ ↦ ?_, fun t ht s hs r hr _ _ ↦ ?_, fun s hs v ↦ ?_⟩
  · ext; simp
  · ext
    simp only [ContinuousLinearMap.comp_apply, scalarEvolOp_apply, mul_one,
      scalarPropagator_mul hf ht hs hr]
  · have hcont : ContinuousOn (fun t ↦ scalarPropagator f t s) (Ici 0) := fun t ht ↦
      (hasDerivWithinAt_scalarPropagator_fst hf hs ht).continuousWithinAt
    exact (hcont.mono inter_subset_left).mul continuousOn_const

private lemma shiftedEvol_scalarEvolOp (f : ℝ → ℝ) (lam t s : ℝ) :
    shiftedEvol (scalarEvolOp f) Real.exp lam t s =
      (scalarPropagator f t s * Real.exp (-lam * (t - s))) • ContinuousLinearMap.id ℝ ℝ := by
  rw [shiftedEvol_def, scalarEvolOp_def, smul_smul, ← Real.exp_sub, ← Real.exp_mul,
    mul_comm (t - s) (-lam), mul_comm]

private lemma norm_smul_id_real (c : ℝ) :
    ‖c • ContinuousLinearMap.id ℝ ℝ‖ = |c| := by
  rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one]

private lemma restrictsToKerEquiv_smul_id_zero {c : ℝ} (hc : c ≠ 0) :
    RestrictsToKerEquiv (c • ContinuousLinearMap.id ℝ ℝ) 0 0 := by
  let e : LinearMap.ker ((0 : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) ≃L[ℝ]
      LinearMap.ker ((0 : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) :=
    { toFun := fun v ↦ ⟨c * v.val, by simp⟩
      invFun := fun w ↦ ⟨c⁻¹ * w.val, by simp⟩
      left_inv := fun v ↦ Subtype.ext (inv_mul_cancel_left₀ hc v.val)
      right_inv := fun w ↦ Subtype.ext (mul_inv_cancel_left₀ hc w.val)
      map_add' := fun u v ↦ Subtype.ext (by simp [mul_add])
      map_smul' := fun r v ↦ Subtype.ext (by simp; ring)
      continuous_toFun :=
        (continuous_const.mul continuous_subtypeVal).subtype_mk (fun _ ↦ by simp)
      continuous_invFun :=
        (continuous_const.mul continuous_subtypeVal).subtype_mk (fun _ ↦ by simp) }
  exact ⟨e, fun _ ↦ rfl⟩

/-- Bridge between scalar half-line exponential dichotomy and uniform exponential dichotomy in
`PaperLib.Dynamics.NonautonomousDichotomy.Continuous`. -/
theorem hasScalarExpDichotomy_iff_hasUniformContMuDichotomyOn (f : ℝ → ℝ) (lam : ℝ) :
    HasScalarExpDichotomy f lam ↔
      HasUniformContMuDichotomyOn (Ici 0) (shiftedEvol (scalarEvolOp f) Real.exp lam) Real.exp := by
  set T : ℝ → ℝ → ℝ →L[ℝ] ℝ := shiftedEvol (scalarEvolOp f) Real.exp lam
  let c : ℝ → ℝ → ℝ := fun t s ↦ scalarPropagator f t s * Real.exp (-lam * (t - s))
  have hT_eq : ∀ t s, T t s = c t s • ContinuousLinearMap.id ℝ ℝ := shiftedEvol_scalarEvolOp f lam
  have hc_pos : ∀ t s, 0 < c t s := fun t s ↦ mul_pos (scalarPropagator_pos f t s) (Real.exp_pos _)
  have hc_inv : ∀ t s, c s t * c t s = 1 := fun t s ↦ by
    change (scalarPropagator f s t * Real.exp (-lam * (s - t))) *
      (scalarPropagator f t s * Real.exp (-lam * (t - s))) = 1
    rw [mul_mul_mul_comm, ← scalarPropagator_inv f t s,
      inv_mul_cancel₀ (scalarPropagator_ne_zero f t s), one_mul, ← Real.exp_add,
      show -lam * (s - t) + -lam * (t - s) = 0 by ring, Real.exp_zero]
  constructor
  · rintro (⟨K, α, hK, hα, hfwd⟩ | ⟨L, η, hL, hη, hbwd⟩)
    · refine ⟨α, K, fun _ ↦ ContinuousLinearMap.id ℝ ℝ, hα, le_rfl, hK,
        fun _ _ ↦ ContinuousLinearMap.id_comp _,
        fun _ _ _ _ _ ↦ by rw [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp],
        fun _ _ _ _ _ ↦ ⟨ContinuousLinearEquiv.refl ℝ _, fun v ↦ by
          have hv : (v : ℝ) = 0 := by simpa using v.property
          rw [ContinuousLinearEquiv.refl_apply, hv, map_zero]⟩,
        fun t _ s hs hst ↦ ?_, fun _ _ _ _ _ ↦ ?_⟩
      · rw [ContinuousLinearMap.comp_id, hT_eq t s, norm_smul_id_real,
          abs_of_pos (hc_pos t s), Real.rpow_zero, mul_one, ← Real.exp_sub, ← Real.exp_mul,
          mul_comm (t - s) (-α)]
        exact hfwd t s hs hst
      · rw [sub_self, ContinuousLinearMap.comp_zero, norm_zero]
        positivity
    · refine ⟨η, L, fun _ ↦ 0, hη, le_rfl, hL, fun _ _ ↦ by simp [IsIdempotentElem],
        fun _ _ _ _ _ ↦ by simp,
        fun t _ s _ _ ↦ by rw [hT_eq t s]; exact restrictsToKerEquiv_smul_id_zero (hc_pos t s).ne',
        fun _ _ _ _ _ ↦ by rw [ContinuousLinearMap.comp_zero, norm_zero]; positivity,
        fun t ht s hs hts ↦ ?_⟩
      have hker : RestrictsToKerEquiv (T s t) 0 0 := by
        rw [hT_eq s t]; exact restrictsToKerEquiv_smul_id_zero (hc_pos s t).ne'
      have hback : contEvolBack T (fun _ ↦ 0) t s = c t s • ContinuousLinearMap.id ℝ ℝ := by
        ext
        symm
        refine eq_contEvolBack_of_mem_ker (by simp [IsIdempotentElem]) hker (by simp) ?_
        simp only [hT_eq s t, smul_apply, ContinuousLinearMap.id_apply, sub_zero, smul_eq_mul]
        calc c s t * (c t s * 1) = (c s t * c t s) * 1 := by ring
          _ = 1 := by rw [hc_inv t s, one_mul]
      rw [hback, sub_zero, ContinuousLinearMap.comp_id, norm_smul_id_real, abs_of_pos (hc_pos t s),
        Real.rpow_zero, mul_one, ← Real.exp_sub, ← Real.exp_mul, mul_comm (s - t) (-η)]
      exact hbwd t s ht hts
  · rintro ⟨ν, N, P, hν, -, hN, hidem, hcomm, hker, hfwd, hbwd⟩
    set q : ℝ := P 0 1
    have hq_def : P 0 1 = q := rfl
    have hP_eq : ∀ u : ℝ, P u = (P u 1) • ContinuousLinearMap.id ℝ ℝ := fun u ↦ by
      ext; simp
    have hP_const : ∀ t ≥ 0, P t = P 0 := fun t ht ↦ by
      have hc0 := DFunLike.congr_fun (hcomm t ht 0 le_rfl ht) 1
      simp only [ContinuousLinearMap.comp_apply, hT_eq t 0, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, mul_one] at hc0
      have hm := (P t).map_smul (c t 0) (1 : ℝ)
      simp only [smul_eq_mul, mul_one] at hm
      rw [hm] at hc0
      have hq_eq : P t 1 = P 0 1 := mul_left_cancel₀ (hc_pos t 0).ne' hc0.symm
      rw [hP_eq t, hP_eq 0, hq_eq]
    have hq_idem : q * q = q := by
      have hid := DFunLike.congr_fun (hidem 0 le_rfl).eq 1
      change P 0 (P 0 1) = P 0 1 at hid
      conv_lhs at hid => rw [hP_eq 0]
      simpa [hq_def] using hid
    have hq_cases : q = 0 ∨ q = 1 := by
      have hmul : q * (q - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    rcases hq_cases with hq0 | hq1
    · refine Or.inr ⟨N, ν, hN, hν, fun t s ht hts ↦ ?_⟩
      have hPs : P s = 0 := by rw [hP_const s (ht.trans hts), hP_eq 0, hq_def, hq0, zero_smul]
      have hPt : P t = 0 := by rw [hP_const t ht, hP_eq 0, hq_def, hq0, zero_smul]
      have hback : contEvolBack T P t s = c t s • ContinuousLinearMap.id ℝ ℝ := by
        ext
        symm
        refine eq_contEvolBack_of_mem_ker (hidem s (ht.trans hts))
          (hker s (ht.trans hts) t ht hts) (by simp [hPt]) ?_
        simp only [hT_eq s t, hPs, smul_apply, ContinuousLinearMap.id_apply, sub_zero, smul_eq_mul]
        calc c s t * (c t s * 1) = (c s t * c t s) * 1 := by ring
          _ = 1 := by rw [hc_inv t s, one_mul]
      have hb := hbwd t ht s (ht.trans hts) hts
      rw [hback, hPs, sub_zero, ContinuousLinearMap.comp_id, norm_smul_id_real,
        abs_of_pos (hc_pos t s), Real.rpow_zero, mul_one, ← Real.exp_sub, ← Real.exp_mul,
        mul_comm (s - t) (-ν)] at hb
      exact hb
    · refine Or.inl ⟨N, ν, hN, hν, fun t s hs hst ↦ ?_⟩
      have hPs : P s = ContinuousLinearMap.id ℝ ℝ := by
        rw [hP_const s hs, hP_eq 0, hq_def, hq1, one_smul]
      have hf := hfwd t (hs.trans hst) s hs hst
      rw [hPs, ContinuousLinearMap.comp_id, hT_eq t s, norm_smul_id_real,
        abs_of_pos (hc_pos t s), Real.rpow_zero, mul_one, ← Real.exp_sub, ← Real.exp_mul,
        mul_comm (t - s) (-ν)] at hf
      exact hf

/-- Equality of the scalar dichotomy spectrum and the uniform Sacker–Sell dichotomy spectrum of
`Dynamics.scalarEvolOp` on `[0, ∞)`. -/
theorem scalarDichotomySpectrum_eq_uniformDichotomySpectrum (f : ℝ → ℝ) :
    scalarDichotomySpectrum f = uniformDichotomySpectrum (Ici 0) (scalarEvolOp f) Real.exp := by
  ext lam
  simp only [mem_scalarDichotomySpectrum_iff, mem_uniformDichotomySpectrum_iff,
    hasScalarExpDichotomy_iff_hasUniformContMuDichotomyOn]

/-- **Mutual exclusivity of directional dichotomies**: no equation `x' = (f(t) - λ) x` on `[0, ∞)`
can admit both a forward and a backward half-line scalar exponential dichotomy. -/
theorem not_hasForwardScalarExpDichotomy_and_hasBackwardScalarExpDichotomy
    (f : ℝ → ℝ) (lam : ℝ) :
    ¬ (HasForwardScalarExpDichotomy f lam ∧ HasBackwardScalarExpDichotomy f lam) := by
  rintro ⟨⟨K, α, hK, hα, hfwd⟩, ⟨L, η, hL, hη, hbwd⟩⟩
  let t : ℝ := max 0 ((Real.log (K * L) + 1) / (α + η))
  have ht0 : 0 ≤ t := le_max_left _ _
  have h1 := hfwd t 0 le_rfl ht0
  have h2 := hbwd 0 t le_rfl ht0
  have hprod_le := mul_le_mul h1 h2
    (mul_pos (scalarPropagator_pos f 0 t) (Real.exp_pos _)).le
    (mul_nonneg (zero_lt_one.trans_le hK).le (Real.exp_pos _).le)
  have hlhs : (scalarPropagator f t 0 * Real.exp (-lam * (t - 0))) *
      (scalarPropagator f 0 t * Real.exp (-lam * (0 - t))) = 1 := by
    rw [mul_mul_mul_comm, ← scalarPropagator_inv f t 0,
      mul_inv_cancel₀ (scalarPropagator_ne_zero f t 0), one_mul, ← Real.exp_add,
      show -lam * (t - 0) + -lam * (0 - t) = 0 by ring, Real.exp_zero]
  have hrhs : (K * Real.exp (-α * (t - 0))) * (L * Real.exp (-η * (t - 0))) =
      K * L * Real.exp (-(α + η) * t) := by
    rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring
  rw [hlhs, hrhs] at hprod_le
  have hKL_pos : 0 < K * L := mul_pos (zero_lt_one.trans_le hK) (zero_lt_one.trans_le hL)
  have hexp_arg : -(α + η) * t ≤ -(Real.log (K * L) + 1) := by
    have hmul := (div_le_iff₀ (add_pos hα hη)).mp
      (le_max_right 0 ((Real.log (K * L) + 1) / (α + η)))
    linarith
  have hlt : K * L * Real.exp (-(α + η) * t) < 1 := calc
    K * L * Real.exp (-(α + η) * t)
        ≤ K * L * Real.exp (-(Real.log (K * L) + 1)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) hKL_pos.le
    _ < K * L * Real.exp (-Real.log (K * L)) := by gcongr; linarith
    _ = 1 := by rw [Real.exp_neg, Real.exp_log hKL_pos, mul_inv_cancel₀ hKL_pos.ne']
  exact hlt.not_ge hprod_le

end DichotomyDefinitions

/-! ### 3. Scalar Bohl spectrum theorem and solution asymptotics -/

section SpectrumAndAsymptotics

/-- **Forward dichotomy characterization**: a bounded function on `[0, ∞)` admits a forward scalar
exponential dichotomy at `λ` if and only if `β⁺(f) < λ`. -/
theorem hasForwardScalarExpDichotomy_iff {f : ℝ → ℝ} (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M)
    (lam : ℝ) :
    HasForwardScalarExpDichotomy f lam ↔ bohlUpper f < lam := by
  constructor
  · rintro ⟨K, α, hK, hα, hbound⟩
    have hK_pos : 0 < K := zero_lt_one.trans_le hK
    set T : ℝ := max 1 (2 * Real.log K / α)
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine (bohlUpper_lt_iff hf_bdd).mpr ⟨α / 2, T, by positivity, hT_pos, fun s τ hs hst ↦ ?_⟩
    have h1 : 0 < τ - s := hT_pos.trans_le hst
    have hlog_le : Real.log K ≤ (α / 2) * (τ - s) := by
      have hdiv := (div_le_iff₀ hα).mp ((le_max_right _ _).trans hst)
      linarith
    have hexp_le := hbound τ s hs (sub_nonneg.mp h1.le)
    rw [scalarPropagator_apply, ← Real.exp_add, ← Real.exp_log hK_pos, ← Real.exp_add,
      Real.exp_le_exp] at hexp_le
    rw [timeAverage_apply, mul_comm, ← div_eq_mul_inv, div_le_iff₀ h1]
    linarith
  · intro hlt
    obtain ⟨α, T, hα, hT, havg⟩ := (bohlUpper_lt_iff hf_bdd).mp hlt
    obtain ⟨M, hM⟩ := hf_bdd
    set K : ℝ := Real.exp (max 0 (M - lam + α) * T)
    refine ⟨K, α, Real.one_le_exp (mul_nonneg (le_max_left _ _) hT.le), hα,
      fun τ s hs hst ↦ ?_⟩
    rw [scalarPropagator_apply, ← Real.exp_add]
    by_cases hlong : T ≤ τ - s
    · have hpos : 0 < τ - s := hT.trans_le hlong
      have hint_le : ∫ r in s..τ, f r ≤ (lam - α) * (τ - s) := by
        have h := havg s τ hs hlong
        rwa [timeAverage_apply, mul_comm, ← div_eq_mul_inv, div_le_iff₀ hpos] at h
      calc Real.exp ((∫ r in s..τ, f r) + -lam * (τ - s))
          ≤ Real.exp (-α * (τ - s)) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ K * Real.exp (-α * (τ - s)) :=
            le_mul_of_one_le_left (Real.exp_pos _).le
              (Real.one_le_exp (mul_nonneg (le_max_left _ _) hT.le))
    · have hshort : τ - s < T := lt_of_not_ge hlong
      have hint_le : ∫ r in s..τ, f r ≤ M * (τ - s) := by
        have hnorm : |∫ r in s..τ, f r| ≤ M * |τ - s| := by
          calc |∫ r in s..τ, f r|
              = ‖∫ r in s..τ, f r‖ := (Real.norm_eq_abs _).symm
            _ ≤ M * |τ - s| := intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ by
                have hr0 : 0 ≤ r := (ordConnected_Ici.uIcc_subset hs (hs.trans hst))
                  (uIoc_subset_uIcc hr)
                simpa only [Real.norm_eq_abs] using hM r hr0
        rw [abs_of_nonneg (sub_nonneg.mpr hst)] at hnorm
        exact (le_abs_self _).trans hnorm
      have hterm_le : (M - lam + α) * (τ - s) ≤ max 0 (M - lam + α) * T :=
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hst)).trans
          (mul_le_mul_of_nonneg_left hshort.le (le_max_left _ _))
      rw [show K * Real.exp (-α * (τ - s)) = Real.exp (max 0 (M - lam + α) * T + -α * (τ - s))
        by simp only [K, Real.exp_add]]
      exact Real.exp_le_exp.mpr (by linarith)

/-- **Backward dichotomy characterization**: a bounded function on `[0, ∞)` admits a backward scalar
exponential dichotomy at `λ` if and only if `λ < β⁻(f)`. -/
theorem hasBackwardScalarExpDichotomy_iff {f : ℝ → ℝ} (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M)
    (lam : ℝ) :
    HasBackwardScalarExpDichotomy f lam ↔ lam < bohlLower f := by
  constructor
  · rintro ⟨L, η, hL, hη, hbound⟩
    have hL_pos : 0 < L := zero_lt_one.trans_le hL
    set T : ℝ := max 1 (2 * Real.log L / η)
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine (lt_bohlLower_iff hf_bdd).mpr ⟨η / 2, T, by positivity, hT_pos, fun τ s hτ hts ↦ ?_⟩
    have h1 : 0 < s - τ := hT_pos.trans_le hts
    have hlog_le : Real.log L ≤ (η / 2) * (s - τ) := by
      have hdiv := (div_le_iff₀ hη).mp ((le_max_right _ _).trans hts)
      linarith
    have hexp_le := hbound τ s hτ (sub_nonneg.mp h1.le)
    rw [scalarPropagator_apply, intervalIntegral.integral_symm τ s, ← Real.exp_add,
      ← Real.exp_log hL_pos, ← Real.exp_add, Real.exp_le_exp] at hexp_le
    rw [timeAverage_apply, mul_comm, le_mul_inv_iff₀ h1]
    linarith
  · intro hlt
    obtain ⟨η, T, hη, hT, havg⟩ := (lt_bohlLower_iff hf_bdd).mp hlt
    obtain ⟨M, hM⟩ := hf_bdd
    set L : ℝ := Real.exp (max 0 (M + lam + η) * T)
    refine ⟨L, η, Real.one_le_exp (mul_nonneg (le_max_left _ _) hT.le), hη,
      fun τ s hτ hτs ↦ ?_⟩
    rw [scalarPropagator_apply, intervalIntegral.integral_symm τ s, ← Real.exp_add]
    by_cases hlong : T ≤ s - τ
    · have hpos : 0 < s - τ := hT.trans_le hlong
      have hint_ge : (lam + η) * (s - τ) ≤ ∫ r in τ..s, f r := by
        have h := havg τ s hτ hlong
        rwa [timeAverage_apply, mul_comm, le_mul_inv_iff₀ hpos] at h
      calc Real.exp (-(∫ r in τ..s, f r) + -lam * (τ - s))
          ≤ Real.exp (-η * (s - τ)) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ L * Real.exp (-η * (s - τ)) :=
            le_mul_of_one_le_left (Real.exp_pos _).le
              (Real.one_le_exp (mul_nonneg (le_max_left _ _) hT.le))
    · have hshort : s - τ < T := lt_of_not_ge hlong
      have hint_neg_le : -(∫ r in τ..s, f r) ≤ M * (s - τ) := by
        have hnorm : |∫ r in τ..s, f r| ≤ M * |s - τ| := by
          calc |∫ r in τ..s, f r|
              = ‖∫ r in τ..s, f r‖ := (Real.norm_eq_abs _).symm
            _ ≤ M * |s - τ| := intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ by
                have hr0 : 0 ≤ r := (ordConnected_Ici.uIcc_subset hτ (hτ.trans hτs))
                  (uIoc_subset_uIcc hr)
                simpa only [Real.norm_eq_abs] using hM r hr0
        rw [abs_of_nonneg (sub_nonneg.mpr hτs)] at hnorm
        exact (neg_le_abs _).trans hnorm
      have hterm_le : (M + lam + η) * (s - τ) ≤ max 0 (M + lam + η) * T :=
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hτs)).trans
          (mul_le_mul_of_nonneg_left hshort.le (le_max_left _ _))
      rw [show L * Real.exp (-η * (s - τ)) = Real.exp (max 0 (M + lam + η) * T + -η * (s - τ))
        by simp only [L, Real.exp_add]]
      exact Real.exp_le_exp.mpr (by linarith)

/-- **Scalar Bohl spectrum theorem**: for any bounded function `f : ℝ → ℝ` on `[0, ∞)`, its scalar
dichotomy spectrum equals the compact Bohl interval `[β⁻(f), β⁺(f)]`. -/
theorem scalarDichotomySpectrum_eq_Icc {f : ℝ → ℝ} (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) :
    scalarDichotomySpectrum f = Icc (bohlLower f) (bohlUpper f) := by
  ext lam
  rw [mem_scalarDichotomySpectrum_iff, hasScalarExpDichotomy_iff,
    hasForwardScalarExpDichotomy_iff hf_bdd, hasBackwardScalarExpDichotomy_iff hf_bdd,
    not_or, not_lt, not_lt, mem_Icc, and_comm]

/-- A bounded scalar equation `x' = f(t) x` has a half-line exponential dichotomy at `0` if and
only if `0 ∉ [β⁻(f), β⁺(f)]`. -/
theorem hasScalarExpDichotomy_zero_iff {f : ℝ → ℝ} (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) :
    HasScalarExpDichotomy f 0 ↔ (0 : ℝ) ∉ Icc (bohlLower f) (bohlUpper f) := by
  rw [← scalarDichotomySpectrum_eq_Icc hf_bdd, mem_scalarDichotomySpectrum_iff, not_not]

/-- Uniform exponential decay of all solutions of `x' = f(t) x` on `[0, ∞)` when `β⁺(f) < 0`. -/
theorem exists_uniform_exp_decay_of_bohlUpper_neg {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) (hneg : bohlUpper f < 0) :
    ∃ K α : ℝ, 1 ≤ K ∧ 0 < α ∧ ∀ {x : ℝ → ℝ},
      (∀ t ∈ Ici 0, HasDerivWithinAt x (f t * x t) (Ici 0) t) →
      ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → |x t| ≤ K * |x t₀| * Real.exp (-α * (t - t₀)) := by
  obtain ⟨K, α, hK, hα, hbound⟩ := (hasForwardScalarExpDichotomy_iff hf_bdd 0).mpr hneg
  refine ⟨K, α, hK, hα, fun {x} hx t₀ t ht₀ hle ↦ ?_⟩
  have hprop := hbound t t₀ ht₀ hle
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hprop
  rw [eq_scalarPropagator_mul_of_hasDerivWithinAt hf_cont hx ht₀ (ht₀.trans hle), abs_mul,
    abs_of_pos (scalarPropagator_pos f t t₀)]
  calc scalarPropagator f t t₀ * |x t₀|
      ≤ (K * Real.exp (-α * (t - t₀))) * |x t₀| :=
        mul_le_mul_of_nonneg_right hprop (abs_nonneg _)
    _ = K * |x t₀| * Real.exp (-α * (t - t₀)) := by ring

/-- Every solution of `x' = f(t) x` on `[0, ∞)` satisfies an exponential decay estimate when
`β⁺(f) < 0`. -/
theorem exists_exp_decay_of_bohlUpper_neg {f x : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) (hneg : bohlUpper f < 0)
    (hx : ∀ t ∈ Ici 0, HasDerivWithinAt x (f t * x t) (Ici 0) t) :
    ∃ K α : ℝ, 1 ≤ K ∧ 0 < α ∧ ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
      |x t| ≤ K * |x t₀| * Real.exp (-α * (t - t₀)) := by
  obtain ⟨K, α, hK, hα, hbound⟩ := exists_uniform_exp_decay_of_bohlUpper_neg hf_cont hf_bdd hneg
  exact ⟨K, α, hK, hα, hbound hx⟩

/-- Asymptotic convergence to `0` of every solution of `x' = f(t) x` on `[0, ∞)` when
`β⁺(f) < 0`. -/
theorem tendsto_zero_of_bohlUpper_neg {f x : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) (hneg : bohlUpper f < 0)
    (hx : ∀ t ∈ Ici 0, HasDerivWithinAt x (f t * x t) (Ici 0) t) :
    Tendsto x atTop (𝓝 0) := by
  obtain ⟨K, α, _, hα, hbound⟩ := exists_exp_decay_of_bohlUpper_neg hf_cont hf_bdd hneg hx
  have hlim : Tendsto (fun t : ℝ ↦ K * |x 0| * Real.exp (-α * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) tendsto_id)).const_mul (K * |x 0|)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa only [Real.norm_eq_abs, sub_zero] using hbound 0 t le_rfl ht

/-- Uniform backward-exponential growth estimate for all solutions of `x' = f(t) x` on `[0, ∞)`
when `0 < β⁻(f)`. -/
theorem exists_uniform_exp_growth_of_bohlLower_pos {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) (hpos : 0 < bohlLower f) :
    ∃ L η : ℝ, 1 ≤ L ∧ 0 < η ∧ ∀ {x : ℝ → ℝ},
      (∀ t ∈ Ici 0, HasDerivWithinAt x (f t * x t) (Ici 0) t) →
      ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → |x t₀| ≤ L * |x t| * Real.exp (-η * (t - t₀)) := by
  obtain ⟨L, η, hL, hη, hbound⟩ := (hasBackwardScalarExpDichotomy_iff hf_bdd 0).mpr hpos
  refine ⟨L, η, hL, hη, fun {x} hx t₀ t ht₀ hle ↦ ?_⟩
  have hprop := hbound t₀ t ht₀ hle
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hprop
  rw [eq_scalarPropagator_mul_of_hasDerivWithinAt hf_cont hx (ht₀.trans hle) ht₀, abs_mul,
    abs_of_pos (scalarPropagator_pos f t₀ t)]
  calc scalarPropagator f t₀ t * |x t|
      ≤ (L * Real.exp (-η * (t - t₀))) * |x t| :=
        mul_le_mul_of_nonneg_right hprop (abs_nonneg _)
    _ = L * |x t| * Real.exp (-η * (t - t₀)) := by ring

/-- Every solution of `x' = f(t) x` on `[0, ∞)` satisfies the exponential growth lower estimate
`|x t₀| ≤ L * |x t| * exp(-η * (t - t₀))` when `0 < β⁻(f)`. -/
theorem exists_exp_growth_of_bohlLower_pos {f x : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) (hpos : 0 < bohlLower f)
    (hx : ∀ t ∈ Ici 0, HasDerivWithinAt x (f t * x t) (Ici 0) t) :
    ∃ L η : ℝ, 1 ≤ L ∧ 0 < η ∧ ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
      |x t₀| ≤ L * |x t| * Real.exp (-η * (t - t₀)) := by
  obtain ⟨L, η, hL, hη, hbound⟩ := exists_uniform_exp_growth_of_bohlLower_pos hf_cont hf_bdd hpos
  exact ⟨L, η, hL, hη, hbound hx⟩

/-- Divergence of `|x(t)|` to `+∞` for every nontrivial solution of `x' = f(t) x` on `[0, ∞)` when
`0 < β⁻(f)`. -/
theorem tendsto_atTop_abs_of_bohlLower_pos {f x : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) (hpos : 0 < bohlLower f)
    (hx : ∀ t ∈ Ici 0, HasDerivWithinAt x (f t * x t) (Ici 0) t) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hx₀ : x t₀ ≠ 0) :
    Tendsto (fun t : ℝ ↦ |x t|) atTop atTop := by
  obtain ⟨L, η, hL, hη, hbound⟩ := exists_exp_growth_of_bohlLower_pos hf_cont hf_bdd hpos hx
  have hL_pos : 0 < L := zero_lt_one.trans_le hL
  have hlim : Tendsto (fun t : ℝ ↦ (|x t₀| / L) * Real.exp (η * (t - t₀))) atTop atTop := by
    have hlin : Tendsto (fun t : ℝ ↦ η * (t - t₀)) atTop atTop :=
      Tendsto.const_mul_atTop hη (tendsto_id.atTop_add tendsto_const_nhds)
    exact Tendsto.const_mul_atTop (div_pos (abs_pos.mpr hx₀) hL_pos)
      (Real.tendsto_exp_atTop.comp hlin)
  refine tendsto_atTop_mono' atTop ?_ hlim
  filter_upwards [eventually_ge_atTop t₀] with t ht
  have hb := hbound t₀ t ht₀ ht
  have hexp_pos : 0 < Real.exp (η * (t - t₀)) := Real.exp_pos _
  rw [show -η * (t - t₀) = -(η * (t - t₀)) by ring, Real.exp_neg, ← div_eq_mul_inv,
    le_div_iff₀ hexp_pos] at hb
  rw [div_mul_eq_mul_div, div_le_iff₀ hL_pos]
  linarith

end SpectrumAndAsymptotics

end Dynamics
