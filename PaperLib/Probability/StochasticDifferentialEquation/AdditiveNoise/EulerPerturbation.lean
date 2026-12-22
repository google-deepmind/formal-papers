module

public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.GaussianMoments

import PaperLib.Probability.SPDE.StochasticWave.Gronwall
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Multivariate Additive-Noise SDEs and Euler–Maruyama Perturbation Bounds

Continuous-time multivariate additive-noise SDEs and piecewise-interpolated Euler–Maruyama
discretizations on `[0, T]`: `MemLp` integrability and dimension-explicit `L^q` Grönwall moment
bounds (`1 ≤ q`), strong `L^q` Euler–Maruyama perturbation bounds under Lipschitz drift, and
pathwise existence, uniqueness, joint measurability, independence, and expectation preservation
for the explicit continuous Euler–Maruyama process.

## Main declarations

* `ProbabilityTheory.IsAdditiveNoiseProcess`, `ProbabilityTheory.eulerGridFloor`,
  `ProbabilityTheory.IsAdditiveNoiseEuler` and their definitional, path, and witness APIs.
* `ProbabilityTheory.norm_le_add_integral_of_isAdditiveNoiseProcess`,
  `ProbabilityTheory.memLp_norm_of_isAdditiveNoiseProcess`,
  `ProbabilityTheory.rpow_integral_norm_le_exp_of_isAdditiveNoiseProcess`,
  `ProbabilityTheory.bddAbove_and_sSup_rpow_integral_norm_le_of_isAdditiveNoiseProcess`.
* `ProbabilityTheory.sub_eulerGridFloor_eq_of_isAdditiveNoiseProcess`,
  `ProbabilityTheory.memLp_norm_sub_eulerGridFloor_of_isAdditiveNoiseProcess`,
  `ProbabilityTheory.rpow_integral_norm_sub_eulerGridFloor_le_of_isAdditiveNoiseProcess`,
  `ProbabilityTheory.norm_sub_le_exp_mul_integral_of_isAdditiveNoiseProcess`,
  `ProbabilityTheory.memLp_norm_sub_of_isAdditiveNoiseEuler`,
  `ProbabilityTheory.rpow_integral_norm_sub_le_of_isAdditiveNoiseEuler`.
* `ProbabilityTheory.eulerGridState`, `ProbabilityTheory.eulerProcessPath`,
  `ProbabilityTheory.eulerProcess`, `ProbabilityTheory.isAdditiveNoiseProcess_eulerProcess`,
  `ProbabilityTheory.eq_eulerProcess_of_isAdditiveNoiseProcess`,
  `ProbabilityTheory.measurable_eulerProcessPath`,
  `ProbabilityTheory.measurable_uncurry_eulerProcess_eval`,
  `ProbabilityTheory.measurable_uncurry_eulerProcess`,
  `ProbabilityTheory.iIndepFun_eval_of_isAdditiveNoiseProcess_eulerGridFloor`,
  `ProbabilityTheory.integral_eval_eq_of_isAdditiveNoiseProcess_eulerGridFloor`.
-/

public section

open MeasureTheory Matrix WithLp Set
open scoped ENNReal NNReal Real Topology

namespace ProbabilityTheory

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### Continuous-time additive-noise processes and Euler–Maruyama grid floor -/
section Definitions
variable {Ω : Type*} {d m : ℕ}

/-- Continuous-time additive-noise integral equation on `[0, T]`: `Y` has continuous sample paths
on `[0, T]` and satisfies `Y t ω = ξ ω + (∫ s in 0..t, f₁ (Y (χ s) ω)) + B (W t ω)` for every
`t ∈ [0, T]` and `ω : Ω` (`χ = id` for the exact SDE, `χ = eulerGridFloor h` for Euler–Maruyama). -/
def IsAdditiveNoiseProcess (T : ℝ) (ξ : Ω → Euc(d)) (f₁ : Euc(d) → Euc(d)) (χ : ℝ → ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ) (W : ℝ → Ω → Euc(m)) (Y : ℝ → Ω → Euc(d)) : Prop :=
  (∀ ω, ContinuousOn (fun t ↦ Y t ω) (Icc 0 T)) ∧ (∀ t ∈ Icc 0 T, ∀ ω,
    Y t ω = ξ ω + (∫ s in (0 : ℝ)..t, f₁ (Y (χ s) ω)) + Matrix.toEuclideanLin B (W t ω))

theorem isAdditiveNoiseProcess_def (T : ℝ) (ξ : Ω → Euc(d)) (f₁ : Euc(d) → Euc(d)) (χ : ℝ → ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ) (W : ℝ → Ω → Euc(m)) (Y : ℝ → Ω → Euc(d)) :
    IsAdditiveNoiseProcess T ξ f₁ χ B W Y = ((∀ ω, ContinuousOn (fun t ↦ Y t ω) (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, ∀ ω,
        Y t ω = ξ ω + (∫ s in (0 : ℝ)..t, f₁ (Y (χ s) ω)) + Matrix.toEuclideanLin B (W t ω))) := by
  rfl
section ProcessAPI
variable {T : ℝ} {ξ : Ω → Euc(d)} {f₁ : Euc(d) → Euc(d)} {χ : ℝ → ℝ}
  {B : Matrix (Fin d) (Fin m) ℝ} {W : ℝ → Ω → Euc(m)} {Y : ℝ → Ω → Euc(d)}
@[simp, grind =] theorem isAdditiveNoiseProcess_iff :
    IsAdditiveNoiseProcess T ξ f₁ χ B W Y ↔ (∀ ω, ContinuousOn (fun t ↦ Y t ω) (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, ∀ ω,
        Y t ω = ξ ω + (∫ s in (0 : ℝ)..t, f₁ (Y (χ s) ω)) + Matrix.toEuclideanLin B (W t ω)) := by
  rfl

theorem IsAdditiveNoiseProcess.continuousOn_path (hY : IsAdditiveNoiseProcess T ξ f₁ χ B W Y)
    (ω : Ω) : ContinuousOn (fun t ↦ Y t ω) (Icc 0 T) := hY.1 ω

theorem IsAdditiveNoiseProcess.eq_add_integral (hY : IsAdditiveNoiseProcess T ξ f₁ χ B W Y)
    {t : ℝ} (ht : t ∈ Icc 0 T) (ω : Ω) :
    Y t ω = ξ ω + (∫ s in (0 : ℝ)..t, f₁ (Y (χ s) ω)) + Matrix.toEuclideanLin B (W t ω) :=
  hY.2 t ht ω

theorem IsAdditiveNoiseProcess.eval_zero (hT : 0 ≤ T) (hY : IsAdditiveNoiseProcess T ξ f₁ χ B W Y)
    {ω : Ω} (hW0 : W 0 ω = 0) : Y 0 ω = ξ ω := by
  simpa [hW0] using hY.eq_add_integral ⟨le_rfl, hT⟩ ω
end ProcessAPI

/-- For zero drift `f₁ = 0` and continuous driver `W`, `ξ + B W` is an `IsAdditiveNoiseProcess`. -/
theorem isAdditiveNoiseProcess_zero_drift (T : ℝ) (ξ : Ω → Euc(d)) (χ : ℝ → ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ) {W : ℝ → Ω → Euc(m)} (hW : ∀ ω, Continuous (fun t ↦ W t ω)) :
    IsAdditiveNoiseProcess T ξ 0 χ B W (fun t ω ↦ ξ ω + Matrix.toEuclideanLin B (W t ω)) :=
  ⟨fun ω ↦ continuousOn_const.add
    (((Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW ω)).continuousOn),
    fun _ _ _ ↦ by simp⟩

/-- Non-vacuity negative witness for `IsAdditiveNoiseProcess` on a nontrivial space (`d ≥ 1`). -/
theorem exists_not_isAdditiveNoiseProcess (hd : 0 < d) {T : ℝ} (hT : 0 ≤ T) :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (ξ : Ω → Euc(d)) (Y : ℝ → Ω → Euc(d)),
      (∀ ω, Continuous (fun t ↦ Y t ω)) ∧
      ¬ IsAdditiveNoiseProcess T ξ 0 id (0 : Matrix (Fin d) (Fin m) ℝ) (fun _ _ ↦ 0) Y := by
  refine ⟨ℝ, inferInstance, fun _ ↦ 0, fun _ _ ↦ WithLp.toLp 2 fun _ ↦ 1, fun _ ↦ continuous_const,
    fun hY ↦ ?_⟩
  have h0 := congrArg (fun v : Euc(d) ↦ v ⟨0, hd⟩) (hY.eval_zero hT (ω := 0) rfl)
  norm_num at h0

/-- Left-endpoint uniform grid floor `χ_h(t) = h * ⌊t / h⌋₊` (`0` when `t < 0` or `h ≤ 0`). -/
noncomputable def eulerGridFloor (h t : ℝ) : ℝ := if h ≤ 0 then 0 else h * (⌊t / h⌋₊ : ℝ)

theorem eulerGridFloor_def (h t : ℝ) :
    eulerGridFloor h t = if h ≤ 0 then 0 else h * (⌊t / h⌋₊ : ℝ) := by rfl

theorem eulerGridFloor_of_pos {h : ℝ} (hh : 0 < h) (t : ℝ) :
    eulerGridFloor h t = h * (⌊t / h⌋₊ : ℝ) := by
  rw [eulerGridFloor_def, ite_eq_right (not_le.mpr hh)]

@[simp, grind =] theorem eulerGridFloor_of_nonpos {h : ℝ} (hh : h ≤ 0) (t : ℝ) :
    eulerGridFloor h t = 0 := by rw [eulerGridFloor_def, ite_eq_left hh]

@[simp, grind =] theorem eulerGridFloor_zero (h : ℝ) : eulerGridFloor h 0 = 0 := by
  by_cases hh : h ≤ 0 <;> simp [eulerGridFloor_def, hh]

theorem eulerGridFloor_of_nonpos_right (h : ℝ) {t : ℝ} (ht : t ≤ 0) : eulerGridFloor h t = 0 := by
  by_cases hh : h ≤ 0; · exact eulerGridFloor_of_nonpos hh t
  push Not at hh
  simp [eulerGridFloor_of_pos hh, Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht hh.le)]

theorem eulerGridFloor_nonneg (h t : ℝ) : 0 ≤ eulerGridFloor h t := by
  by_cases hh : h ≤ 0; · simp [hh]
  push Not at hh; rw [eulerGridFloor_of_pos hh]; positivity

theorem eulerGridFloor_le (h : ℝ) {t : ℝ} (ht : 0 ≤ t) : eulerGridFloor h t ≤ t := by
  by_cases hh : h ≤ 0; · simpa [hh] using ht
  push Not at hh; rw [eulerGridFloor_of_pos hh, mul_comm]
  exact (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg ht hh.le))

theorem eulerGridFloor_mem_Icc (h : ℝ) {t : ℝ} (ht : 0 ≤ t) : eulerGridFloor h t ∈ Icc 0 t :=
  ⟨eulerGridFloor_nonneg h t, eulerGridFloor_le h ht⟩

theorem lt_eulerGridFloor_add {h : ℝ} (hh : 0 < h) (t : ℝ) : t < eulerGridFloor h t + h := by
  rw [eulerGridFloor_of_pos hh]; linarith [(div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (t / h))]

theorem sub_eulerGridFloor_le {h : ℝ} (hh : 0 < h) (t : ℝ) : t - eulerGridFloor h t ≤ h :=
  sub_le_iff_le_add'.mpr (lt_eulerGridFloor_add hh t).le

@[simp, grind =] theorem eulerGridFloor_nat_mul {h : ℝ} (hh : 0 < h) (k : ℕ) :
    eulerGridFloor h ((k : ℝ) * h) = (k : ℝ) * h := by
  rw [eulerGridFloor_of_pos hh, mul_div_cancel_right₀ (k : ℝ) hh.ne', Nat.floor_natCast, mul_comm]

theorem eulerGridFloor_eq_of_mem_Ico {h s : ℝ} (hh : 0 < h) (k : ℕ)
    (hs : s ∈ Ico ((k : ℝ) * h) (((k : ℝ) + 1) * h)) : eulerGridFloor h s = (k : ℝ) * h := by
  rw [eulerGridFloor_of_pos hh]; have h1 : (k : ℝ) ≤ s / h := (le_div_iff₀ hh).mpr hs.1
  rw [(Nat.floor_eq_iff ((Nat.cast_nonneg k).trans h1)).mpr ⟨h1, (div_lt_iff₀ hh).mpr hs.2⟩,
    mul_comm]

@[fun_prop] theorem measurable_eulerGridFloor (h : ℝ) : Measurable (eulerGridFloor h) := by
  by_cases hh : h ≤ 0; · exact (funext (eulerGridFloor_of_nonpos hh)).symm ▸ measurable_const
  push Not at hh
  rw [show eulerGridFloor h = fun t ↦ h * (⌊t / h⌋₊ : ℝ) from funext (eulerGridFloor_of_pos hh)]
  exact measurable_const.mul
    ((measurable_of_countable _).comp (measurable_id.div_const h).nat_floor)

/-- Coupled additive-noise SDE and continuous-time Euler–Maruyama pair `(X, Y)` on `[0, T]` with
step size `0 < h ≤ T`, sharing `(ξ, f₁, B, W)`. -/
structure IsAdditiveNoiseEuler (T h : ℝ) (ξ : Ω → Euc(d)) (f₁ : Euc(d) → Euc(d))
    (B : Matrix (Fin d) (Fin m) ℝ) (W : ℝ → Ω → Euc(m)) (X Y : ℝ → Ω → Euc(d)) : Prop where
  /-- Strictly positive step size `0 < h`. -/
  step_pos : 0 < h
  /-- Step size at most the horizon `h ≤ T`. -/
  step_le : h ≤ T
  /-- `X` solves the exact additive-noise SDE (`χ = id`) on `[0, T]`. -/
  exact_process : IsAdditiveNoiseProcess T ξ f₁ id B W X
  /-- `Y` solves the Euler–Maruyama integral equation (`χ = eulerGridFloor h`) on `[0, T]`. -/
  euler_process : IsAdditiveNoiseProcess T ξ f₁ (eulerGridFloor h) B W Y

@[simp, grind =] theorem isAdditiveNoiseEuler_iff {T h : ℝ} {ξ : Ω → Euc(d)}
    {f₁ : Euc(d) → Euc(d)} {B : Matrix (Fin d) (Fin m) ℝ} {W : ℝ → Ω → Euc(m)}
    {X Y : ℝ → Ω → Euc(d)} :
    IsAdditiveNoiseEuler T h ξ f₁ B W X Y ↔ 0 < h ∧ h ≤ T ∧
      IsAdditiveNoiseProcess T ξ f₁ id B W X ∧
      IsAdditiveNoiseProcess T ξ f₁ (eulerGridFloor h) B W Y :=
  ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Positive witness for `IsAdditiveNoiseEuler` (`0 < h ≤ T`, zero drift). -/
theorem isAdditiveNoiseEuler_zero_drift {T h : ℝ} (hh : 0 < h) (hhT : h ≤ T) (ξ : Ω → Euc(d))
    (B : Matrix (Fin d) (Fin m) ℝ) {W : ℝ → Ω → Euc(m)} (hW : ∀ ω, Continuous (fun t ↦ W t ω)) :
    IsAdditiveNoiseEuler T h ξ 0 B W (fun t ω ↦ ξ ω + Matrix.toEuclideanLin B (W t ω))
      (fun t ω ↦ ξ ω + Matrix.toEuclideanLin B (W t ω)) :=
  ⟨hh, hhT, isAdditiveNoiseProcess_zero_drift T ξ id B hW,
    isAdditiveNoiseProcess_zero_drift T ξ (eulerGridFloor h) B hW⟩

/-- Negative witness for `IsAdditiveNoiseEuler` on a nontrivial space (`d ≥ 1`, `0 < h ≤ T`). -/
theorem exists_not_isAdditiveNoiseEuler (hd : 0 < d) {T h : ℝ} (hh : 0 < h) (hhT : h ≤ T) :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (ξ : Ω → Euc(d)) (X Y : ℝ → Ω → Euc(d)),
      (∀ ω, Continuous (fun t ↦ X t ω)) ∧ (∀ ω, Continuous (fun t ↦ Y t ω)) ∧
      ¬ IsAdditiveNoiseEuler T h ξ 0 (0 : Matrix (Fin d) (Fin m) ℝ) (fun _ _ ↦ 0) X Y := by
  obtain ⟨Ω, hΩ, ξ, X, hXc, hnot⟩ := exists_not_isAdditiveNoiseProcess (m := m) hd (hh.le.trans hhT)
  exact ⟨Ω, hΩ, ξ, X, X, hXc, hXc, fun hE ↦ hnot hE.exact_process⟩
end Definitions

/-! ### Pathwise continuous-time Grönwall and a priori `L^q` moment bounds -/
section PathwiseAndLqBounds
private lemma intervalIntegrable_comp_Icc_of_norm_le {E F : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] {T C₀ C₁ : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Icc 0 T)) {χ : ℝ → ℝ} (hχ : Measurable χ)
    (hχ_mem : ∀ s ∈ Icc 0 T, χ s ∈ Icc 0 T) {f₁ : E → F} (hf₁ : Measurable f₁)
    (hf₁_g : ∀ x, ‖f₁ x‖ ≤ C₀ + C₁ * ‖x‖) {u : ℝ} (hu : u ∈ Icc 0 T) :
    IntervalIntegrable (fun s ↦ f₁ (g (χ s))) volume 0 u := by
  classical
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1]
  have hpi : Measurable ((Icc 0 T).piecewise g 0) :=
    hg.measurable_piecewise continuousOn_const measurableSet_Icc
  refine IntegrableOn.of_bound measure_Ioc_lt_top
    (((hf₁.comp (hpi.comp hχ)).aestronglyMeasurable).congr <|
      (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
        congrArg f₁ (Set.piecewise_eq_of_mem _ _ _ (hχ_mem s ⟨hs.1.le, hs.2.trans hu.2⟩)))
    (C₀ + |C₁| * |M|) ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
  have hgx := hM (χ s) (hχ_mem s ⟨hs.1.le, hs.2.trans hu.2⟩)
  calc ‖f₁ (g (χ s))‖ ≤ C₀ + C₁ * ‖g (χ s)‖ := hf₁_g _
    _ ≤ C₀ + |C₁| * ‖g (χ s)‖ := by gcongr; exact le_abs_self C₁
    _ ≤ C₀ + |C₁| * |M| := by gcongr; exact hgx.trans (le_abs_self M)

private lemma intervalIntegrable_comp_Icc {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {T : ℝ} {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T))
    {χ : ℝ → ℝ} (hχ : Measurable χ) (hχ_mem : ∀ s ∈ Icc 0 T, χ s ∈ Icc 0 T) {u : ℝ}
    (hu : u ∈ Icc 0 T) : IntervalIntegrable (fun s ↦ g (χ s)) volume 0 u :=
  intervalIntegrable_comp_Icc_of_norm_le hg hχ hχ_mem measurable_id (C₀ := 0) (C₁ := 1)
    (fun _ ↦ by simp) hu

private lemma memLp_of_eLpNorm'_lt_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {q : ℝ} (hq : 0 < q) (hf_meas : Measurable f) (hlt : eLpNorm' f q P < ⊤) :
    MemLp f (ENNReal.ofReal q) P := (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hq)).mpr <| by
  rwa [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
    hf_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le]

private lemma eLpNorm'_memLp_eq_rpow_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {q : ℝ} (hq : 0 < q) (hf_nn : ∀ ω, 0 ≤ f ω) (hf : MemLp f (ENNReal.ofReal q) P) :
    eLpNorm' f q P = ENNReal.ofReal ((∫ ω, f ω ^ q ∂P) ^ (1 / q)) := by
  have hcongr : ∫⁻ ω, ‖f ω‖ₑ ^ q ∂P = ∫⁻ ω, ENNReal.ofReal (f ω ^ q) ∂P :=
    lintegral_congr fun ω ↦ by
      rw [← ofReal_norm, Real.norm_of_nonneg (hf_nn ω),
        ENNReal.ofReal_rpow_of_nonneg (hf_nn ω) hq.le]
  have hf_int : Integrable (fun ω ↦ f ω ^ q) P := by
    refine ⟨(hf.aestronglyMeasurable.aemeasurable.pow_const q).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun ω ↦ Real.rpow_nonneg (hf_nn ω) q), ← hcongr]
    have hlt := hf.eLpNorm_lt_top
    rwa [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hq).ne'
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le] at hlt
  rw [eLpNorm'_eq_lintegral_eNorm, hcongr, ← ofReal_integral_eq_lintegral_ofReal hf_int
    (.of_forall fun ω ↦ Real.rpow_nonneg (hf_nn ω) q),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun ω ↦ Real.rpow_nonneg (hf_nn ω) q)
      (by positivity)]

private lemma rpow_integral_le_of_eLpNorm'_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {q b : ℝ} (hq : 0 < q) (hb : 0 ≤ b) (hf_nn : ∀ ω, 0 ≤ f ω)
    (hf_meas : Measurable f) (hle : eLpNorm' f q P ≤ ENNReal.ofReal b) :
    (∫ ω, f ω ^ q ∂P) ^ (1 / q) ≤ b := by
  rw [eLpNorm'_memLp_eq_rpow_integral hq hf_nn
    (memLp_of_eLpNorm'_lt_top hq hf_meas (hle.trans_lt ENNReal.ofReal_lt_top))] at hle
  exact (ENNReal.ofReal_le_ofReal_iff hb).mp hle

private lemma sSup_rpow_norm_nonneg {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) (Y : ℝ → Ω → E) (q : ℝ) (s : Set ℝ) :
    0 ≤ sSup ((fun r ↦ (∫ ω, ‖Y r ω‖ ^ q ∂P) ^ (1 / q)) '' s) :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦
    h ▸ Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q) _

private lemma eLpNorm'_intervalIntegral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SFinite P] {u q : ℝ} (hu : 0 ≤ u) (hq : 1 ≤ q) {g : ℝ → Ω → ℝ} (hg_nn : ∀ s ω, 0 ≤ g s ω)
    (hg_meas : Measurable (Function.uncurry g))
    (hg_path : ∀ ω, IntervalIntegrable (fun s ↦ g s ω) volume 0 u) :
    eLpNorm' (fun ω ↦ ∫ s in (0 : ℝ)..u, g s ω) q P ≤
      ∫⁻ s in Ioc 0 u, eLpNorm' (g s) q P ∂volume := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 u)
  have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := P) (ν := ν) (f := fun ω s ↦ ‖g s ω‖ₑ)
    (hg_meas.comp measurable_swap).eNorm.aemeasurable hq
  have hlhs : eLpNorm' (fun ω ↦ ∫ s in (0 : ℝ)..u, g s ω) q P =
      (∫⁻ ω, (∫⁻ s, ‖g s ω‖ₑ ∂ν) ^ q ∂P) ^ (1 / q) := by
    rw [eLpNorm'_eq_lintegral_eNorm]; congr 1; refine lintegral_congr fun ω ↦ ?_; congr 1
    rw [← ofReal_norm, Real.norm_of_nonneg (intervalIntegral.integral_nonneg hu fun s _ ↦
      hg_nn s ω), intervalIntegral.integral_of_le hu, ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mp (hg_path ω))
        (.of_forall fun s ↦ hg_nn s ω)]
    exact lintegral_congr fun s ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (hg_nn s ω)]
  exact hlhs ▸ hmink.trans_eq (lintegral_congr fun s ↦ (eLpNorm'_eq_lintegral_eNorm (g s) q P).symm)

private lemma measurable_intervalIntegral_nonneg {Ω : Type*} [MeasurableSpace Ω] {u : ℝ}
    (hu : 0 ≤ u) {g : ℝ → Ω → ℝ} (hg_nn : ∀ s ω, 0 ≤ g s ω)
    (hg_meas : Measurable (Function.uncurry g))
    (hg_path : ∀ ω, IntervalIntegrable (fun s ↦ g s ω) volume 0 u) :
    Measurable (fun ω ↦ ∫ s in (0 : ℝ)..u, g s ω) := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 u)
  have heq : (fun ω ↦ ∫ s in (0 : ℝ)..u, g s ω) =
      fun ω ↦ (∫⁻ s, ENNReal.ofReal (g s ω) ∂ν).toReal := funext fun ω ↦ by
    rw [intervalIntegral.integral_of_le hu, ← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mp (hg_path ω))
      (.of_forall fun s ↦ hg_nn s ω), ENNReal.toReal_ofReal (integral_nonneg fun s ↦ hg_nn s ω)]
  exact heq ▸ (((hg_meas.comp measurable_swap).ennreal_ofReal).lintegral_prod_right'
    (ν := ν)).ennreal_toReal

private lemma eLpNorm'_le_of_add_four_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q c : ℝ} (hq : 1 ≤ q) (hc : 0 ≤ c) {f₀ f₁ f₂ f₃ : Ω → ℝ}
    (hf₀_nn : ∀ ω, 0 ≤ f₀ ω) (hf₁_m : AEStronglyMeasurable f₁ P) (hf₂_m : AEStronglyMeasurable f₂ P)
    (hf₃_m : AEStronglyMeasurable f₃ P) {b₁ b₂ b₃ : ℝ} (hb₁_nn : 0 ≤ b₁) (hb₂_nn : 0 ≤ b₂)
    (hb₃_nn : 0 ≤ b₃) (hdom : ∀ ω, f₀ ω ≤ (f₁ ω + c) + f₂ ω + f₃ ω)
    (hb₁ : eLpNorm' f₁ q P ≤ ENNReal.ofReal b₁) (hb₂ : eLpNorm' f₂ q P ≤ ENNReal.ofReal b₂)
    (hb₃ : eLpNorm' f₃ q P ≤ ENNReal.ofReal b₃) :
    eLpNorm' f₀ q P ≤ ENNReal.ofReal (b₁ + c + b₂ + b₃) := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hmono : eLpNorm' f₀ q P ≤ eLpNorm' (fun ω ↦ (f₁ ω + c) + f₂ ω + f₃ ω) q P :=
    eLpNorm'_mono_ae hq_pos.le (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hf₀_nn ω)]; exact (hdom ω).trans (le_abs_self _))
  have hc_eLp : eLpNorm' (fun _ : Ω ↦ c) q P = ENNReal.ofReal c := by
    rw [eLpNorm'_const _ hq_pos, measure_univ, ENNReal.one_rpow, mul_one,
      ← ofReal_norm, Real.norm_of_nonneg hc]
  have htri : eLpNorm' (fun ω ↦ (f₁ ω + c) + f₂ ω + f₃ ω) q P ≤
      ((eLpNorm' f₁ q P + eLpNorm' (fun _ ↦ c) q P) + eLpNorm' f₂ q P) + eLpNorm' f₃ q P :=
    (eLpNorm'_add_le (f := fun ω ↦ (f₁ ω + c) + f₂ ω) (g := f₃)
      ((hf₁_m.add aestronglyMeasurable_const).add hf₂_m) hf₃_m hq).trans <| add_le_add_left
      ((eLpNorm'_add_le (f := fun ω ↦ f₁ ω + c) (g := f₂)
        (hf₁_m.add aestronglyMeasurable_const) hf₂_m hq).trans <| add_le_add_left
        (eLpNorm'_add_le (f := f₁) (g := fun _ ↦ c) hf₁_m aestronglyMeasurable_const hq) _) _
  refine (hmono.trans htri).trans <|
    (add_le_add (add_le_add (add_le_add hb₁ hc_eLp.le) hb₂) hb₃).trans_eq ?_
  rw [← ENNReal.ofReal_add hb₁_nn hc, ← ENNReal.ofReal_add (add_nonneg hb₁_nn hc) hb₂_nn,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg hb₁_nn hc) hb₂_nn) hb₃_nn]

private lemma eLpNorm'_const_mul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q c b : ℝ}
    (hq : 0 < q) (hc : 0 ≤ c) {f : Ω → ℝ} (hf : eLpNorm' f q P ≤ ENNReal.ofReal b) :
    eLpNorm' (fun ω ↦ c * f ω) q P ≤ ENNReal.ofReal (c * b) := by
  rw [show (fun ω ↦ c * f ω) = c • f from rfl, eLpNorm'_const_smul _ hq, ← ofReal_norm,
    Real.norm_of_nonneg hc, ENNReal.ofReal_mul hc]
  exact mul_le_mul_of_nonneg_left hf (by positivity)

/-- Pathwise affine-growth integral inequality for an `IsAdditiveNoiseProcess`. -/
theorem norm_le_add_integral_of_isAdditiveNoiseProcess {Ω : Type*} {d m : ℕ} {T C₀ C₁ : ℝ}
    {ξ : Ω → Euc(d)} {f₁ : Euc(d) → Euc(d)} (hf₁_meas : Measurable f₁)
    (hf₁_growth : ∀ x, ‖f₁ x‖ ≤ C₀ + C₁ * ‖x‖) {χ : ℝ → ℝ} (hχ_meas : Measurable χ)
    (hχ_mem : ∀ s ∈ Icc 0 T, χ s ∈ Icc 0 T) {B : Matrix (Fin d) (Fin m) ℝ} {W : ℝ → Ω → Euc(m)}
    {Y : ℝ → Ω → Euc(d)} (hY : IsAdditiveNoiseProcess T ξ f₁ χ B W Y) {u : ℝ} (hu : u ∈ Icc 0 T)
    (ω : Ω) :
    ‖Y u ω‖ ≤ ‖ξ ω‖ + C₀ * u + C₁ * (∫ s in (0 : ℝ)..u, ‖Y (χ s) ω‖) +
      ‖Matrix.toEuclideanLin B (W u ω)‖ := by
  have hY_i := (intervalIntegrable_comp_Icc (hY.continuousOn_path ω) hχ_meas hχ_mem hu).norm
  have h_mono := intervalIntegral.integral_mono_on hu.1
    (intervalIntegrable_comp_Icc_of_norm_le (hY.continuousOn_path ω)
      hχ_meas hχ_mem hf₁_meas hf₁_growth hu).norm
    (intervalIntegrable_const.add (hY_i.const_mul C₁)) (fun s _ ↦ hf₁_growth (Y (χ s) ω))
  rw [intervalIntegral.integral_add intervalIntegrable_const (hY_i.const_mul C₁),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero,
    smul_eq_mul, mul_comm u C₀] at h_mono
  have h3 : ‖∫ s in (0 : ℝ)..u, f₁ (Y (χ s) ω)‖ ≤ ∫ s in (0 : ℝ)..u, ‖f₁ (Y (χ s) ω)‖ :=
    intervalIntegral.norm_integral_le_integral_norm hu.1
  rw [hY.eq_add_integral hu ω]
  linarith [norm_add_le (ξ ω + ∫ s in (0 : ℝ)..u, f₁ (Y (χ s) ω)) (Matrix.toEuclideanLin B (W u ω)),
    norm_add_le (ξ ω) (∫ s in (0 : ℝ)..u, f₁ (Y (χ s) ω))]
section MomentBounds
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d m : ℕ} {T C₀ C₁ q : ℝ}
  {ξ : Ω → Euc(d)} {f₁ : Euc(d) → Euc(d)} {χ : ℝ → ℝ} {B : Matrix (Fin d) (Fin m) ℝ}
  {W : ℝ → Ω → Euc(m)} {Y : ℝ → Ω → Euc(d)}
  (hT : 0 ≤ T) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hq : 1 ≤ q)
  (hξ : MemLp (fun ω ↦ ‖ξ ω‖) (ENNReal.ofReal q) P) (hf₁_meas : Measurable f₁)
  (hf₁_growth : ∀ x, ‖f₁ x‖ ≤ C₀ + C₁ * ‖x‖) (hχ_meas : Measurable χ)
  (hχ_le : ∀ s ∈ Icc 0 T, 0 ≤ χ s ∧ χ s ≤ s) (hW : IsStandardBrownianVec W P)
  (hY : IsAdditiveNoiseProcess T ξ f₁ χ B W Y) (hY_meas : Measurable (Function.uncurry Y))
include hT hC₀ hC₁ hq hξ hf₁_meas hf₁_growth hχ_meas hχ_le hW hY hY_meas
private lemma eLpNorm'_le_of_isAdditiveNoiseProcess {t : ℝ} (ht : t ∈ Icc 0 T) :
    eLpNorm' (fun ω ↦ ‖Y t ω‖) q P ≤ ENNReal.ofReal (((∫ ω, ‖ξ ω‖ ^ q ∂P) ^ (1 / q) + C₀ * t +
      √(max 1 (q - 1)) * √(Matrix.trace (Bᵀ * B)) * √t) * Real.exp (C₁ * t)) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hq_pos : 0 < q := zero_lt_one.trans_le hq; have hCt_nn : 0 ≤ C₀ * t := mul_nonneg hC₀ ht.1
  have hχ_mem : ∀ s ∈ Icc 0 T, χ s ∈ Icc 0 T := fun s hs ↦
    ⟨(hχ_le s hs).1, (hχ_le s hs).2.trans hs.2⟩
  let J : Ω → ℝ := fun ω ↦ ∫ s in (0 : ℝ)..T, ‖Y (χ s) ω‖
  have hJ_path : ∀ u ∈ Icc 0 T, ∀ ω, IntervalIntegrable (fun s ↦ ‖Y (χ s) ω‖) volume 0 u :=
    fun u hu ω ↦ (intervalIntegrable_comp_Icc (hY.continuousOn_path ω) hχ_meas hχ_mem hu).norm
  have hJ_meas : Measurable J := measurable_intervalIntegral_nonneg hT (fun _ _ ↦ norm_nonneg _)
    (hY_meas.comp (hχ_meas.prodMap measurable_id)).norm (hJ_path T ⟨hT, le_rfl⟩)
  let E : ℕ → Set Ω := fun n ↦ {ω | J ω ≤ n}
  let g : ℕ → ℝ → Ω → ℝ := fun n u ω ↦ (E n).indicator (fun ω ↦ ‖Y u ω‖) ω
  have hg_nn : ∀ n u ω, 0 ≤ g n u ω := fun _ _ ω ↦ indicator_nonneg (fun _ _ ↦ norm_nonneg _) ω
  have hg_meas : ∀ n, Measurable (Function.uncurry (g n)) := fun n ↦
    (show Function.uncurry (g n) = (univ ×ˢ E n).indicator (fun p : ℝ × Ω ↦ ‖Y p.1 p.2‖) by
      ext ⟨u, ω⟩; by_cases hω : ω ∈ E n <;> simp [g, hω]) ▸
      hY_meas.norm.indicator (MeasurableSet.univ.prod (measurableSet_le hJ_meas measurable_const))
  have hg_path : ∀ n, ∀ u ∈ Icc 0 T, ∀ ω, IntervalIntegrable (fun s ↦ g n (χ s) ω) volume 0 u :=
    fun n u hu ω ↦ by
      by_cases hω : ω ∈ E n
      · simpa only [g, indicator_of_mem hω] using hJ_path u hu ω
      · simpa only [g, indicator_of_notMem hω] using intervalIntegrable_const
  let bξ : ℝ := (∫ ω, ‖ξ ω‖ ^ q ∂P) ^ (1 / q)
  let bW : ℝ := √(max 1 (q - 1)) * √(Matrix.trace (Bᵀ * B)) * √t
  have hbξ_nn : 0 ≤ bξ :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q) _
  have hbW_nn : 0 ≤ bW := by dsimp [bW]; positivity
  have hξ_eLp : eLpNorm' (fun ω ↦ ‖ξ ω‖) q P ≤ ENNReal.ofReal bξ :=
    (eLpNorm'_memLp_eq_rpow_integral hq_pos (fun _ ↦ norm_nonneg _) hξ).le
  have hW_aesm : ∀ u, AEStronglyMeasurable (fun ω ↦ ‖Matrix.toEuclideanLin B (W u ω)‖) P := fun u ↦
    ((Matrix.toEuclideanLin B).continuous_of_finiteDimensional.measurable.comp
      (hW.measurable_eval u)).norm.aestronglyMeasurable
  have hW_eLp : ∀ u ∈ Icc 0 t,
      eLpNorm' (fun ω ↦ ‖Matrix.toEuclideanLin B (W u ω)‖) q P ≤ ENNReal.ofReal bW := fun u hu ↦ by
    have hWm : MemLp (fun ω ↦ ‖Matrix.toEuclideanLin B (W u ω)‖) (ENNReal.ofReal q) P := by
      simpa [hW.init_zero] using hW.memLp_norm_toEuclideanLin_sub B le_rfl hu.1 hq_pos
    rw [eLpNorm'_memLp_eq_rpow_integral hq_pos (fun _ ↦ norm_nonneg _) hWm]
    exact ENNReal.ofReal_le_ofReal ((hW.rpow_integral_norm_toEuclideanLin_le B hu.1 hq_pos).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu.2) (by positivity)))
  have h_gron_n : ∀ n : ℕ, eLpNorm' (g n t) q P ≤
      ENNReal.ofReal ((bξ + C₀ * t + bW) * Real.exp (C₁ * t)) := fun n ↦ by
    let R : ℝ := C₁ * n; have hR_nn : 0 ≤ R := mul_nonneg hC₁ (Nat.cast_nonneg n)
    have hh_bdd_u : ∀ u ∈ Icc 0 t,
        eLpNorm' (g n u) q P ≤ ENNReal.ofReal (bξ + C₀ * t + R + bW) := fun u hu ↦ by
      refine eLpNorm'_le_of_add_four_nonneg (f₂ := fun _ ↦ R) hq hCt_nn (hg_nn n u)
        hξ.aestronglyMeasurable aestronglyMeasurable_const (hW_aesm u) hbξ_nn hR_nn hbW_nn
        (fun ω ↦ ?_) hξ_eLp (by rw [eLpNorm'_const _ hq_pos, measure_univ, ENNReal.one_rpow,
          mul_one, ← ofReal_norm, Real.norm_of_nonneg hR_nn]) (hW_eLp u hu)
      have huT : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans ht.2⟩
      by_cases hω : ω ∈ E n
      · simp only [g, indicator_of_mem hω]
        have hleJ := intervalIntegral.integral_mono_interval le_rfl hu.1 huT.2
          (.of_forall fun _ ↦ norm_nonneg _) (hJ_path T ⟨hT, le_rfl⟩ ω)
        linarith [norm_le_add_integral_of_isAdditiveNoiseProcess hf₁_meas hf₁_growth
          hχ_meas hχ_mem hY huT ω, mul_le_mul_of_nonneg_left hu.2 hC₀,
          mul_le_mul_of_nonneg_left (hleJ.trans (show J ω ≤ n from hω)) hC₁]
      · simp only [g, indicator_of_notMem hω]
        linarith [hCt_nn, hR_nn, norm_nonneg (ξ ω), norm_nonneg (Matrix.toEuclideanLin B (W u ω))]
    let h_u : ℝ → ℝ := fun u ↦ (eLpNorm' (g n u) q P).toReal
    have hh_bdd : BddAbove (h_u '' Icc 0 t) := ⟨bξ + C₀ * t + R + bW, fun _ ⟨u, hu, h⟩ ↦ h ▸
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hh_bdd_u u hu)).trans_eq
        (ENNReal.toReal_ofReal (by linarith))⟩
    let M : ℝ → ℝ := fun s ↦ sSup (h_u '' Icc 0 (min t (max 0 s)))
    have hM_bdd : ∀ s, BddAbove (h_u '' Icc 0 (min t (max 0 s))) := fun s ↦
      hh_bdd.mono (image_mono (Icc_subset_Icc_right (min_le_left _ _)))
    have hM_mono : Monotone M := fun s₁ s₂ hs ↦ csSup_le_csSup (hM_bdd s₂)
      ⟨h_u 0, 0, ⟨le_rfl, le_min ht.1 (le_max_left _ _)⟩, rfl⟩
      (image_mono (Icc_subset_Icc_right (min_le_min_left t (max_le_max_left 0 hs))))
    have hM_nn : ∀ s, 0 ≤ M s := fun s ↦ ENNReal.toReal_nonneg.trans
      (le_csSup (hM_bdd s) ⟨0, ⟨le_rfl, le_min ht.1 (le_max_left _ _)⟩, rfl⟩)
    have hM_eq : ∀ u ∈ Icc 0 t, M u = sSup (h_u '' Icc 0 u) := fun u hu ↦ by
      simp only [M, max_eq_right hu.1, min_eq_right hu.2]
    have hstep : ∀ u ∈ Icc 0 t, h_u u ≤ (bξ + C₀ * t + bW) + C₁ * ∫ s in (0 : ℝ)..u, M s :=
      fun u hu ↦ by
        have huT : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans ht.2⟩
        have hg_χ := (hg_meas n).comp (hχ_meas.prodMap measurable_id)
        have hI_meas := measurable_intervalIntegral_nonneg hu.1 (fun s ω ↦ hg_nn n (χ s) ω)
          hg_χ (hg_path n u huT)
        have hmink_u : eLpNorm' (fun ω ↦ ∫ s in (0 : ℝ)..u, g n (χ s) ω) q P ≤
            ENNReal.ofReal (∫ s in (0 : ℝ)..u, M s) := by
          refine (eLpNorm'_intervalIntegral_le hu.1 hq (fun s ω ↦ hg_nn n (χ s) ω)
            hg_χ (hg_path n u huT)).trans ?_
          have hslice : ∀ s ∈ Ioc 0 u, eLpNorm' (g n (χ s)) q P ≤ ENNReal.ofReal (M s) :=
            fun s hs ↦ by
              have hχs := hχ_le s ⟨hs.1.le, hs.2.trans huT.2⟩
              have hχ_t : χ s ∈ Icc 0 t := ⟨hχs.1, hχs.2.trans (hs.2.trans hu.2)⟩
              rw [← ENNReal.ofReal_toReal
                (((hh_bdd_u (χ s) hχ_t).trans_lt ENNReal.ofReal_lt_top).ne)]
              exact ENNReal.ofReal_le_ofReal (le_csSup (hM_bdd s)
                ⟨χ s, ⟨hχs.1, le_min hχ_t.2 (hχs.2.trans (le_max_right 0 s))⟩, rfl⟩)
          have hmono := setLIntegral_mono' (μ := volume) measurableSet_Ioc hslice
          rwa [← ofReal_integral_eq_lintegral_ofReal
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1).mp hM_mono.intervalIntegrable)
            ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun s _ ↦ hM_nn s)),
            ← intervalIntegral.integral_of_le hu.1] at hmono
        have hCM_nn : 0 ≤ C₁ * ∫ s in (0 : ℝ)..u, M s :=
          mul_nonneg hC₁ (intervalIntegral.integral_nonneg hu.1 fun s _ ↦ hM_nn s)
        have htot := eLpNorm'_le_of_add_four_nonneg hq hCt_nn (hg_nn n u) hξ.aestronglyMeasurable
          (hI_meas.const_mul C₁).aestronglyMeasurable (hW_aesm u) hbξ_nn hCM_nn hbW_nn
          (fun ω ↦ by
            by_cases hω : ω ∈ E n
            · simp only [g, indicator_of_mem hω]
              linarith [norm_le_add_integral_of_isAdditiveNoiseProcess hf₁_meas hf₁_growth
                hχ_meas hχ_mem hY huT ω, mul_le_mul_of_nonneg_left hu.2 hC₀]
            · rw [show g n u ω = 0 from indicator_of_notMem hω _]
              have hIn : 0 ≤ C₁ * ∫ s in (0 : ℝ)..u, g n (χ s) ω :=
                mul_nonneg hC₁ (intervalIntegral.integral_nonneg hu.1 fun s _ ↦ hg_nn n (χ s) ω)
              linarith [hCt_nn, norm_nonneg (ξ ω), norm_nonneg (Matrix.toEuclideanLin B (W u ω))])
          hξ_eLp (eLpNorm'_const_mul_le hq_pos hC₁ hmink_u) (hW_eLp u hu)
        linarith [(ENNReal.toReal_mono ENNReal.ofReal_ne_top htot).trans_eq
          (ENNReal.toReal_ofReal (by linarith))]
    have hM_gron : ∀ u ∈ Icc 0 t, M u ≤ (bξ + C₀ * t + bW) + C₁ * ∫ s in (0 : ℝ)..u, M s :=
      fun u hu ↦ (hM_eq u hu).symm ▸ csSup_le ⟨h_u 0, 0, ⟨le_rfl, hu.1⟩, rfl⟩
        fun _ ⟨v, hv, heq⟩ ↦ heq ▸ (hstep v ⟨hv.1, hv.2.trans hu.2⟩).trans
          (add_le_add_right (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval
            le_rfl hv.1 hv.2 (.of_forall hM_nn) hM_mono.intervalIntegrable) hC₁) _)
    rw [← ENNReal.ofReal_toReal (((hh_bdd_u t ⟨ht.1, le_rfl⟩).trans_lt ENNReal.ofReal_lt_top).ne)]
    exact ENNReal.ofReal_le_ofReal (((le_csSup hh_bdd ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩).trans_eq
      (hM_eq t ⟨ht.1, le_rfl⟩).symm).trans
        (PaperLib.ProbabilityTheory.le_mul_exp_of_integrable_integral_gronwall
          hM_mono.intervalIntegrable hC₁ hM_gron t ⟨ht.1, le_rfl⟩))
  have h_sup : ∀ ω, (⨆ n : ℕ, ‖g n t ω‖ₑ ^ q) = ‖(‖Y t ω‖)‖ₑ ^ q := fun ω ↦
    le_antisymm (iSup_le fun n ↦ ENNReal.rpow_le_rpow
        (eNorm_le_iff_norm_le.mpr (by by_cases hω : ω ∈ E n <;> simp [g, hω])) hq_pos.le)
      (let ⟨n, hn⟩ := exists_nat_ge (J ω); le_iSup_of_le n (by simp [g, E, hn]))
  have h_mono_n : Monotone (fun n ω ↦ ‖g n t ω‖ₑ ^ q) := fun k n hkn ω ↦
    ENNReal.rpow_le_rpow (eNorm_le_iff_norm_le.mpr <| by
      rw [Real.norm_of_nonneg (hg_nn k t ω), Real.norm_of_nonneg (hg_nn n t ω)]
      exact indicator_le_indicator_of_subset
        (show E k ⊆ E n from fun _ (hω : J _ ≤ k) ↦ hω.trans (Nat.cast_le.mpr hkn))
        (fun _ ↦ norm_nonneg _) ω) hq_pos.le
  have hgn_m : ∀ n, Measurable (fun ω ↦ ‖g n t ω‖ₑ ^ q) := fun n ↦
    (((hg_meas n).comp (measurable_const.prodMk measurable_id)).eNorm).pow_const q
  rw [eLpNorm'_eq_lintegral_eNorm, lintegral_congr fun ω ↦ (h_sup ω).symm,
    lintegral_iSup hgn_m h_mono_n, ENNReal.iSup_rpow_of_pos (by positivity)]
  exact iSup_le fun n ↦ by simpa only [eLpNorm'_eq_lintegral_eNorm] using h_gron_n n

/-- `L^q` integrability (`MemLp`) of an additive-noise process under affine drift (`1 ≤ q`). -/
theorem memLp_norm_of_isAdditiveNoiseProcess {t : ℝ} (ht : t ∈ Icc 0 T) :
    MemLp (fun ω ↦ ‖Y t ω‖) (ENNReal.ofReal q) P :=
  memLp_of_eLpNorm'_lt_top (zero_lt_one.trans_le hq)
    (hY_meas.comp (measurable_const.prodMk measurable_id)).norm
    ((eLpNorm'_le_of_isAdditiveNoiseProcess hT hC₀ hC₁ hq hξ hf₁_meas hf₁_growth
      hχ_meas hχ_le hW hY hY_meas ht).trans_lt ENNReal.ofReal_lt_top)

/-- A priori `L^q` Grönwall moment bound for additive-noise processes (`1 ≤ q`, `t ∈ [0, T]`). -/
theorem rpow_integral_norm_le_exp_of_isAdditiveNoiseProcess {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ ω, ‖Y t ω‖ ^ q ∂P) ^ (1 / q) ≤ ((∫ ω, ‖ξ ω‖ ^ q ∂P) ^ (1 / q) + C₀ * t +
      √(max 1 (q - 1)) * √(Matrix.trace (Bᵀ * B)) * √t) * Real.exp (C₁ * t) := by
  have hξ_nn : 0 ≤ (∫ ω, ‖ξ ω‖ ^ q ∂P) ^ (1 / q) :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q) _
  have hCt_nn : 0 ≤ C₀ * t := mul_nonneg hC₀ ht.1
  exact rpow_integral_le_of_eLpNorm'_le (zero_lt_one.trans_le hq) (by positivity)
    (fun _ ↦ norm_nonneg _) (hY_meas.comp (measurable_const.prodMk measurable_id)).norm
    (eLpNorm'_le_of_isAdditiveNoiseProcess hT hC₀ hC₁ hq hξ hf₁_meas hf₁_growth
      hχ_meas hχ_le hW hY hY_meas ht)

/-- Uniform horizon-`T` boundedness above and supremum bound on `[0, T]`. -/
theorem bddAbove_and_sSup_rpow_integral_norm_le_of_isAdditiveNoiseProcess :
    BddAbove ((fun s ↦ (∫ ω, ‖Y s ω‖ ^ q ∂P) ^ (1 / q)) '' Icc 0 T) ∧
      sSup ((fun s ↦ (∫ ω, ‖Y s ω‖ ^ q ∂P) ^ (1 / q)) '' Icc 0 T) ≤
        ((∫ ω, ‖ξ ω‖ ^ q ∂P) ^ (1 / q) + C₀ * T +
          √(max 1 (q - 1)) * √(Matrix.trace (Bᵀ * B)) * √T) * Real.exp (C₁ * T) := by
  let B_T : ℝ := ((∫ ω, ‖ξ ω‖ ^ q ∂P) ^ (1 / q) + C₀ * T +
    √(max 1 (q - 1)) * √(Matrix.trace (Bᵀ * B)) * √T) * Real.exp (C₁ * T)
  have hpt : ∀ s ∈ Icc 0 T, (∫ ω, ‖Y s ω‖ ^ q ∂P) ^ (1 / q) ≤ B_T := fun s hs ↦ by
    refine (rpow_integral_norm_le_exp_of_isAdditiveNoiseProcess hT hC₀ hC₁ hq hξ hf₁_meas
      hf₁_growth hχ_meas hχ_le hW hY hY_meas hs).trans ?_
    have hξ_nn : 0 ≤ (∫ ω, ‖ξ ω‖ ^ q ∂P) ^ (1 / q) :=
      Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q) _
    have hCs_nn : 0 ≤ C₀ * s := mul_nonneg hC₀ hs.1
    have hW_le := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs.2)
      (show 0 ≤ √(max 1 (q - 1)) * √(Matrix.trace (Bᵀ * B)) by positivity)
    exact mul_le_mul (by linarith [mul_le_mul_of_nonneg_left hs.2 hC₀])
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hC₁)) (Real.exp_pos _).le (by positivity)
  exact ⟨⟨B_T, fun _ ⟨s, hs, h⟩ ↦ h ▸ hpt s hs⟩,
    csSup_le ⟨_, ⟨0, ⟨le_rfl, hT⟩, rfl⟩⟩ fun _ ⟨s, hs, h⟩ ↦ h ▸ hpt s hs⟩
end MomentBounds
end PathwiseAndLqBounds

/-! ### Strong `L^q` Euler–Maruyama perturbation bounds and explicit pathwise Euler process -/
section ExplicitEulerAndPerturbation
private lemma intervalIntegrable_and_integral_eulerGridFloor_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {h a b : ℝ} (hh : 0 < h) (k : ℕ) (hab : a ≤ b)
    (ha : (k : ℝ) * h ≤ a) (hb : b ≤ ((k : ℝ) + 1) * h) (g : ℝ → E) :
    IntervalIntegrable (fun s ↦ g (eulerGridFloor h s)) volume a b ∧
      (∫ s in a..b, g (eulerGridFloor h s)) = (b - a) • g ((k : ℝ) * h) := by
  have h_ae : ∀ᵐ s ∂volume, s ∈ uIoc a b → g (eulerGridFloor h s) = g ((k : ℝ) * h) := by
    refine (by rw [ae_iff]; simp : ∀ᵐ s ∂volume, s ≠ ((k : ℝ) + 1) * h).mono fun s hs h_mem ↦ ?_
    rw [uIoc_of_le hab] at h_mem
    rw [eulerGridFloor_eq_of_mem_Ico hh k
      ⟨ha.trans h_mem.1.le, lt_of_le_of_ne (h_mem.2.trans hb) hs⟩]
  exact ⟨intervalIntegrable_const.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
      (h_ae.mono fun s hs h_mem ↦ (hs h_mem).symm)),
    by rw [intervalIntegral.integral_congr_ae h_ae, intervalIntegral.integral_const]⟩

private lemma intervalIntegrable_and_integral_eulerGridFloor_nat_mul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {h : ℝ} (hh : 0 < h) (k : ℕ)
    (g : ℝ → E) :
    IntervalIntegrable (fun s ↦ g (eulerGridFloor h s)) volume 0 ((k : ℝ) * h) ∧
      (∫ s in (0 : ℝ)..((k : ℝ) * h), g (eulerGridFloor h s)) =
        ∑ j ∈ Finset.range k, h • g ((j : ℝ) * h) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h2i, h2v⟩ := intervalIntegrable_and_integral_eulerGridFloor_Icc hh k
      (by linarith) le_rfl le_rfl g
    rw [Nat.cast_add, Nat.cast_one]
    exact ⟨ih.1.trans h2i, by
      rw [← intervalIntegral.integral_add_adjacent_intervals ih.1 h2i, ih.2, h2v,
        Finset.sum_range_succ, show ((k : ℝ) + 1) * h - (k : ℝ) * h = h by ring]⟩

private lemma intervalIntegrable_and_integral_eulerGridFloor_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (g : ℝ → E) :
    IntervalIntegrable (fun s ↦ g (eulerGridFloor h s)) volume 0 t ∧
      (∫ s in (0 : ℝ)..t, g (eulerGridFloor h s)) =
        (∑ j ∈ Finset.range ⌊t / h⌋₊, h • g ((j : ℝ) * h)) +
          (t - eulerGridFloor h t) • g (eulerGridFloor h t) := by
  have hk_le : (⌊t / h⌋₊ : ℝ) * h ≤ t := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg ht hh.le))
  obtain ⟨h1i, h1v⟩ := intervalIntegrable_and_integral_eulerGridFloor_nat_mul hh ⌊t / h⌋₊ g
  obtain ⟨h2i, h2v⟩ := intervalIntegrable_and_integral_eulerGridFloor_Icc hh ⌊t / h⌋₊ hk_le le_rfl
    ((div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (t / h))).le g
  exact ⟨h1i.trans h2i, by
    rw [← intervalIntegral.integral_add_adjacent_intervals h1i h2i, h1v, h2v,
      eulerGridFloor_of_pos hh, mul_comm h]⟩
section PerturbationBounds

/-- Exact one-step increment identity for any continuous-time Euler–Maruyama process (`0 < h`). -/
theorem sub_eulerGridFloor_eq_of_isAdditiveNoiseProcess {Ω : Type*} {d m : ℕ} {T h : ℝ} (hh : 0 < h)
    {ξ : Ω → Euc(d)} {f₁ : Euc(d) → Euc(d)} {B : Matrix (Fin d) (Fin m) ℝ} {W : ℝ → Ω → Euc(m)}
    {Y : ℝ → Ω → Euc(d)} (hY : IsAdditiveNoiseProcess T ξ f₁ (eulerGridFloor h) B W Y) {s : ℝ}
    (hs : s ∈ Icc 0 T) (ω : Ω) :
    Y s ω - Y (eulerGridFloor h s) ω = (s - eulerGridFloor h s) • f₁ (Y (eulerGridFloor h s) ω) +
      Matrix.toEuclideanLin B (W s ω - W (eulerGridFloor h s) ω) := by
  have hχs_eq : eulerGridFloor h s = (⌊s / h⌋₊ : ℝ) * h := by
    rw [eulerGridFloor_of_pos hh, mul_comm]
  have h1 := hY.eq_add_integral hs ω
  have h2 := hY.eq_add_integral ⟨eulerGridFloor_nonneg h s, (eulerGridFloor_le h hs.1).trans hs.2⟩ ω
  rw [(intervalIntegrable_and_integral_eulerGridFloor_zero hh hs.1 (fun u ↦ f₁ (Y u ω))).2] at h1
  rw [hχs_eq, (intervalIntegrable_and_integral_eulerGridFloor_nat_mul hh ⌊s / h⌋₊
    (fun u ↦ f₁ (Y u ω))).2, ← hχs_eq] at h2
  rw [h1, h2, map_sub]; abel
section EulerStepBounds
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d m : ℕ} {T h C₀ C₁ q : ℝ}
  {ξ : Ω → Euc(d)} {f₁ : Euc(d) → Euc(d)} {B : Matrix (Fin d) (Fin m) ℝ}
  {W : ℝ → Ω → Euc(m)} {Y : ℝ → Ω → Euc(d)}
  (hT : 0 ≤ T) (hh : 0 < h) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hq : 1 ≤ q)
  (hξ : MemLp (fun ω ↦ ‖ξ ω‖) (ENNReal.ofReal q) P) (hf₁_meas : Measurable f₁)
  (hf₁_growth : ∀ x, ‖f₁ x‖ ≤ C₀ + C₁ * ‖x‖) (hW : IsStandardBrownianVec W P)
  (hY : IsAdditiveNoiseProcess T ξ f₁ (eulerGridFloor h) B W Y)
  (hY_meas : Measurable (Function.uncurry Y))
include hT hh hC₀ hC₁ hq hξ hf₁_meas hf₁_growth hW hY hY_meas
private lemma eLpNorm'_sub_eulerGridFloor_le {s : ℝ} (hs : s ∈ Icc 0 T) :
    eLpNorm' (fun ω ↦ ‖Y s ω - Y (eulerGridFloor h s) ω‖) q P ≤
      ENNReal.ofReal (h * (C₀ + C₁ * sSup ((fun r ↦ (∫ ω, ‖Y r ω‖ ^ q ∂P) ^ (1 / q)) '' Icc 0 T)) +
        √(max 1 (q - 1)) * √(Matrix.trace (Bᵀ * B)) * √h) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hχ_le : ∀ r ∈ Icc 0 T, 0 ≤ eulerGridFloor h r ∧ eulerGridFloor h r ≤ r :=
    fun r hr ↦ eulerGridFloor_mem_Icc h hr.1
  have hχs_mem : eulerGridFloor h s ∈ Icc 0 T :=
    ⟨eulerGridFloor_nonneg h s, (eulerGridFloor_le h hs.1).trans hs.2⟩
  have hY_bdd := (bddAbove_and_sSup_rpow_integral_norm_le_of_isAdditiveNoiseProcess hT hC₀ hC₁ hq
    hξ hf₁_meas hf₁_growth (measurable_eulerGridFloor h) hχ_le hW hY hY_meas).1
  have hYχ_mem := memLp_norm_of_isAdditiveNoiseProcess hT hC₀ hC₁ hq hξ hf₁_meas hf₁_growth
    (measurable_eulerGridFloor h) hχ_le hW hY hY_meas hχs_mem
  let SY : ℝ := sSup ((fun r ↦ (∫ ω, ‖Y r ω‖ ^ q ∂P) ^ (1 / q)) '' Icc 0 T)
  have hSY_nn : 0 ≤ SY := sSup_rpow_norm_nonneg P Y q (Icc 0 T)
  let bW : ℝ := √(max 1 (q - 1)) * √(Matrix.trace (Bᵀ * B)) * √h
  have hW_mem := hW.memLp_norm_toEuclideanLin_sub B (eulerGridFloor_nonneg h s)
    (eulerGridFloor_le h hs.1) hq_pos
  have hW_eLp : eLpNorm' (fun ω ↦ ‖Matrix.toEuclideanLin B (W s ω - W (eulerGridFloor h s) ω)‖) q P
      ≤ ENNReal.ofReal bW :=
    (eLpNorm'_memLp_eq_rpow_integral hq_pos (fun _ ↦ norm_nonneg _) hW_mem).trans_le <|
      ENNReal.ofReal_le_ofReal ((hW.rpow_integral_norm_toEuclideanLin_sub_le B
        (eulerGridFloor_nonneg h s) (eulerGridFloor_le h hs.1) hq_pos).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_eulerGridFloor_le hh s))
          (by positivity)))
  have hC₁Y_eLp : eLpNorm' (fun ω ↦ (h * C₁) * ‖Y (eulerGridFloor h s) ω‖) q P ≤
      ENNReal.ofReal (h * C₁ * SY) :=
    eLpNorm'_const_mul_le hq_pos (mul_nonneg hh.le hC₁)
      ((eLpNorm'_memLp_eq_rpow_integral hq_pos (fun _ ↦ norm_nonneg _) hYχ_mem).trans_le
        (ENNReal.ofReal_le_ofReal (le_csSup hY_bdd ⟨eulerGridFloor h s, hχs_mem, rfl⟩)))
  refine (eLpNorm'_le_of_add_four_nonneg (f₂ := fun _ ↦ 0) hq (mul_nonneg hh.le hC₀)
    (fun _ ↦ norm_nonneg _) (hYχ_mem.aestronglyMeasurable.const_mul (h * C₁))
    aestronglyMeasurable_const hW_mem.aestronglyMeasurable (by positivity) le_rfl
    (by dsimp [bW]; positivity) (fun ω ↦ ?_) hC₁Y_eLp (by rw [eLpNorm'_const _ hq_pos]; simp)
    hW_eLp).trans_eq (congrArg ENNReal.ofReal (by dsimp [bW]; ring))
  have hdt_nn : 0 ≤ s - eulerGridFloor h s := sub_nonneg.mpr (eulerGridFloor_le h hs.1)
  have h1 := norm_add_le ((s - eulerGridFloor h s) • f₁ (Y (eulerGridFloor h s) ω))
    (Matrix.toEuclideanLin B (W s ω - W (eulerGridFloor h s) ω))
  rw [norm_smul, Real.norm_of_nonneg hdt_nn] at h1
  have hfg := hf₁_growth (Y (eulerGridFloor h s) ω)
  have h2 := (mul_le_mul_of_nonneg_left hfg hdt_nn).trans
    (mul_le_mul_of_nonneg_right (sub_eulerGridFloor_le hh s) ((norm_nonneg _).trans hfg))
  rw [sub_eulerGridFloor_eq_of_isAdditiveNoiseProcess hh hY hs ω]; linarith

/-- `L^q` integrability (`MemLp`) of the Euler step `Y s - Y (eulerGridFloor h s)`. -/
theorem memLp_norm_sub_eulerGridFloor_of_isAdditiveNoiseProcess {s : ℝ} (hs : s ∈ Icc 0 T) :
    MemLp (fun ω ↦ ‖Y s ω - Y (eulerGridFloor h s) ω‖) (ENNReal.ofReal q) P :=
  memLp_of_eLpNorm'_lt_top (zero_lt_one.trans_le hq)
    (((hY_meas.comp (measurable_const.prodMk measurable_id)).sub
      (hY_meas.comp (measurable_const.prodMk measurable_id))).norm)
    ((eLpNorm'_sub_eulerGridFloor_le hT hh hC₀ hC₁ hq hξ hf₁_meas hf₁_growth hW hY hY_meas
      hs).trans_lt ENNReal.ofReal_lt_top)

/-- `L^q` discretization-step bound for a continuous-time Euler–Maruyama process (`0 < h`). -/
theorem rpow_integral_norm_sub_eulerGridFloor_le_of_isAdditiveNoiseProcess {s : ℝ}
    (hs : s ∈ Icc 0 T) :
    (∫ ω, ‖Y s ω - Y (eulerGridFloor h s) ω‖ ^ q ∂P) ^ (1 / q) ≤
      h * (C₀ + C₁ * sSup ((fun r ↦ (∫ ω, ‖Y r ω‖ ^ q ∂P) ^ (1 / q)) '' Icc 0 T)) +
        √(max 1 (q - 1)) * √(Matrix.trace (Bᵀ * B)) * √h := by
  have hSY_nn := sSup_rpow_norm_nonneg P Y q (Icc 0 T)
  exact rpow_integral_le_of_eLpNorm'_le (zero_lt_one.trans_le hq) (by positivity)
    (fun _ ↦ norm_nonneg _) (((hY_meas.comp (measurable_const.prodMk measurable_id)).sub
      (hY_meas.comp (measurable_const.prodMk measurable_id))).norm)
    (eLpNorm'_sub_eulerGridFloor_le hT hh hC₀ hC₁ hq hξ hf₁_meas hf₁_growth hW hY hY_meas hs)
end EulerStepBounds

private lemma lipschitz_continuous_and_growth {d : ℕ} {L₁ : ℝ} {f₁ : Euc(d) → Euc(d)}
    (hL₁ : 0 ≤ L₁) (hf₁_lip : ∀ x y, ‖f₁ x - f₁ y‖ ≤ L₁ * ‖x - y‖) :
    Continuous f₁ ∧ ∀ x, ‖f₁ x‖ ≤ ‖f₁ 0‖ + L₁ * ‖x‖ :=
  ⟨(LipschitzWith.of_dist_le_mul (K := ⟨L₁, hL₁⟩) fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact hf₁_lip x y).continuous, fun x ↦ by
    have h1 := norm_add_le (f₁ 0) (f₁ x - f₁ 0); have h2 := hf₁_lip x 0
    simp only [add_sub_cancel, sub_zero] at h1 h2; linarith⟩

/-- Pathwise Grönwall perturbation bound between an exact additive-noise SDE solution `X` and a
retarded approximation `Y` under `L₁`-Lipschitz drift (`t ∈ [0, T]`). -/
theorem norm_sub_le_exp_mul_integral_of_isAdditiveNoiseProcess {Ω : Type*} {d m : ℕ} {T L₁ : ℝ}
    (hL₁ : 0 ≤ L₁) {ξ : Ω → Euc(d)} {f₁ : Euc(d) → Euc(d)}
    (hf₁_lip : ∀ x y, ‖f₁ x - f₁ y‖ ≤ L₁ * ‖x - y‖) {χ : ℝ → ℝ} (hχ_meas : Measurable χ)
    (hχ_mem : ∀ s ∈ Icc 0 T, χ s ∈ Icc 0 T) {B : Matrix (Fin d) (Fin m) ℝ} {W : ℝ → Ω → Euc(m)}
    {X Y : ℝ → Ω → Euc(d)} (hX : IsAdditiveNoiseProcess T ξ f₁ id B W X)
    (hY : IsAdditiveNoiseProcess T ξ f₁ χ B W Y) {t : ℝ} (ht : t ∈ Icc 0 T) (ω : Ω) :
    ‖X t ω - Y t ω‖ ≤ Real.exp (L₁ * t) * (L₁ * ∫ s in (0 : ℝ)..t, ‖Y s ω - Y (χ s) ω‖) := by
  obtain ⟨hf₁_cont, hf₁_growth⟩ := lipschitz_continuous_and_growth hL₁ hf₁_lip
  have hXY_cont : ContinuousOn (fun s ↦ ‖X s ω - Y s ω‖) (Icc 0 t) :=
    ((hX.continuousOn_path ω).sub (hY.continuousOn_path ω)).norm.mono (Icc_subset_Icc_right ht.2)
  have h_disc_int : ∀ u ∈ Icc 0 t, IntervalIntegrable (fun s ↦ ‖Y s ω - Y (χ s) ω‖) volume 0 u :=
    fun u hu ↦ (((hY.continuousOn_path ω).mono
      (Icc_subset_Icc_right (hu.2.trans ht.2))).intervalIntegrable_of_Icc (μ := volume) hu.1).sub
      (intervalIntegrable_comp_Icc (hY.continuousOn_path ω) hχ_meas hχ_mem
        ⟨hu.1, hu.2.trans ht.2⟩) |>.norm
  let G : ℝ → ℝ := fun u ↦ L₁ * ∫ s in (0 : ℝ)..u, ‖Y s ω - Y (χ s) ω‖
  have hG_mono : MonotoneOn G (Icc 0 t) := fun u₁ hu₁ u₂ hu₂ hu12 ↦
    mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval le_rfl hu₁.1 hu12
      (.of_forall fun _ ↦ norm_nonneg _) (h_disc_int u₂ hu₂)) hL₁
  have hgron : ∀ u ∈ Icc 0 t, ‖X u ω - Y u ω‖ ≤
      G u + L₁ * ∫ s in (0 : ℝ)..u, ‖X s ω - Y s ω‖ := fun u hu ↦ by
    have huT : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans ht.2⟩
    have hfX := intervalIntegrable_comp_Icc_of_norm_le (hX.continuousOn_path ω)
      measurable_id (fun _ hs ↦ hs) hf₁_cont.measurable hf₁_growth huT
    have hfY := intervalIntegrable_comp_Icc_of_norm_le (hY.continuousOn_path ω)
      hχ_meas hχ_mem hf₁_cont.measurable hf₁_growth huT
    have hsub_eq : X u ω - Y u ω = ∫ s in (0 : ℝ)..u, (f₁ (X s ω) - f₁ (Y (χ s) ω)) := by
      have h1 : X u ω - Y u ω = (∫ s in (0 : ℝ)..u, f₁ (X (id s) ω)) -
          ∫ s in (0 : ℝ)..u, f₁ (Y (χ s) ω) := by
        rw [hX.eq_add_integral huT ω, hY.eq_add_integral huT ω]; abel
      rw [h1, ← intervalIntegral.integral_sub hfX hfY]; rfl
    have hint_XY := (hXY_cont.mono (Icc_subset_Icc_right hu.2)).intervalIntegrable_of_Icc
      (μ := volume) hu.1
    have hmono := intervalIntegral.integral_mono_on hu.1 (hfX.sub hfY).norm
      ((hint_XY.const_mul L₁).add ((h_disc_int u hu).const_mul L₁)) fun s _ ↦ by
        dsimp only [id_eq]; have hlip := hf₁_lip (X s ω) (Y (χ s) ω)
        rw [show X s ω - Y (χ s) ω = (X s ω - Y s ω) + (Y s ω - Y (χ s) ω) by abel] at hlip
        linarith [mul_le_mul_of_nonneg_left (norm_add_le (X s ω - Y s ω) (Y s ω - Y (χ s) ω)) hL₁]
    rw [intervalIntegral.integral_add (hint_XY.const_mul L₁) ((h_disc_int u hu).const_mul L₁),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    have hni : ‖∫ s in (0 : ℝ)..u, (f₁ (X s ω) - f₁ (Y (χ s) ω))‖ ≤
        ∫ s in (0 : ℝ)..u, ‖f₁ (X s ω) - f₁ (Y (χ s) ω)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hu.1
    rw [hsub_eq]; dsimp [G] at hmono ⊢; linarith
  linarith [PaperLib.ProbabilityTheory.le_mul_exp_of_monotoneOn_forcing_integral_gronwall
    (hXY_cont.intervalIntegrable_of_Icc ht.1) hL₁ hG_mono hgron t ⟨ht.1, le_rfl⟩,
    mul_comm (G t) (Real.exp (L₁ * t))]
section EulerErrorBounds
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d m : ℕ} {T h L₁ q : ℝ}
  {ξ : Ω → Euc(d)} {f₁ : Euc(d) → Euc(d)} {B : Matrix (Fin d) (Fin m) ℝ}
  {W : ℝ → Ω → Euc(m)} {X Y : ℝ → Ω → Euc(d)}
  (hL₁ : 0 ≤ L₁) (hq : 1 ≤ q) (hξ : MemLp (fun ω ↦ ‖ξ ω‖) (ENNReal.ofReal q) P)
  (hf₁_lip : ∀ x y, ‖f₁ x - f₁ y‖ ≤ L₁ * ‖x - y‖) (hW : IsStandardBrownianVec W P)
  (hXY : IsAdditiveNoiseEuler T h ξ f₁ B W X Y)
include hL₁ hq hξ hf₁_lip hW hXY
private lemma eLpNorm'_sub_le_of_isAdditiveNoiseEuler (hY_meas : Measurable (Function.uncurry Y))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    eLpNorm' (fun ω ↦ ‖X t ω - Y t ω‖) q P ≤ ENNReal.ofReal (Real.exp (L₁ * t) * L₁ * t *
      (h * (‖f₁ 0‖ + L₁ * sSup ((fun r ↦ (∫ ω, ‖Y r ω‖ ^ q ∂P) ^ (1 / q)) '' Icc 0 T)) +
        √(max 1 (q - 1)) * √(Matrix.trace (Bᵀ * B)) * √h)) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hT : 0 ≤ T := hXY.step_pos.le.trans hXY.step_le
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  obtain ⟨hf₁_cont, hf₁_growth⟩ := lipschitz_continuous_and_growth hL₁ hf₁_lip
  let χ : ℝ → ℝ := eulerGridFloor h; have hχ_meas : Measurable χ := measurable_eulerGridFloor h
  have hχ_mem : ∀ s ∈ Icc 0 T, χ s ∈ Icc 0 T := fun s hs ↦
    ⟨eulerGridFloor_nonneg h s, (eulerGridFloor_le h hs.1).trans hs.2⟩
  let K : ℝ := h * (‖f₁ 0‖ + L₁ * sSup ((fun r ↦ (∫ ω, ‖Y r ω‖ ^ q ∂P) ^ (1 / q)) '' Icc 0 T)) +
    √(max 1 (q - 1)) * √(Matrix.trace (Bᵀ * B)) * √h
  have h_disc_path : ∀ ω, IntervalIntegrable (fun s ↦ ‖Y s ω - Y (χ s) ω‖) volume 0 t := fun ω ↦
    (((hXY.euler_process.continuousOn_path ω).mono
      (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1).sub
      (intervalIntegrable_comp_Icc (hXY.euler_process.continuousOn_path ω)
        hχ_meas hχ_mem ht) |>.norm
  have hmink : eLpNorm' (fun ω ↦ ∫ s in (0 : ℝ)..t, ‖Y s ω - Y (χ s) ω‖) q P ≤
      ENNReal.ofReal (t * K) := by
    refine (eLpNorm'_intervalIntegral_le ht.1 hq (fun _ _ ↦ norm_nonneg _)
      (hY_meas.sub (hY_meas.comp (hχ_meas.prodMap measurable_id))).norm h_disc_path).trans ?_
    have hslice : ∀ s ∈ Ioc 0 t, eLpNorm' (fun ω ↦ ‖Y s ω - Y (χ s) ω‖) q P ≤ ENNReal.ofReal K :=
      fun s hs ↦ eLpNorm'_sub_eulerGridFloor_le hT hXY.step_pos (norm_nonneg _) hL₁ hq hξ
        hf₁_cont.measurable hf₁_growth hW hXY.euler_process hY_meas ⟨hs.1.le, hs.2.trans ht.2⟩
    simpa [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul ht.1, mul_comm] using
      setLIntegral_mono' (μ := volume) measurableSet_Ioc hslice
  let c_t : ℝ := Real.exp (L₁ * t) * L₁; have hc_nn : 0 ≤ c_t := mul_nonneg (Real.exp_pos _).le hL₁
  refine (eLpNorm'_mono_ae (g := fun ω ↦ c_t * ∫ s in (0 : ℝ)..t, ‖Y s ω - Y (χ s) ω‖)
    hq_pos.le (.of_forall fun ω ↦ ?_)).trans
    ((eLpNorm'_const_mul_le hq_pos hc_nn hmink).trans_eq (congrArg ENNReal.ofReal (by ring)))
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg
    (mul_nonneg hc_nn (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _))]
  simpa [c_t, mul_assoc] using norm_sub_le_exp_mul_integral_of_isAdditiveNoiseProcess hL₁
    hf₁_lip hχ_meas hχ_mem hXY.exact_process hXY.euler_process ht ω

/-- `L^q` integrability (`MemLp`) of the strong Euler–Maruyama error `X t - Y t`. -/
theorem memLp_norm_sub_of_isAdditiveNoiseEuler (hX_meas : Measurable (Function.uncurry X))
    (hY_meas : Measurable (Function.uncurry Y)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    MemLp (fun ω ↦ ‖X t ω - Y t ω‖) (ENNReal.ofReal q) P :=
  memLp_of_eLpNorm'_lt_top (zero_lt_one.trans_le hq)
    (((hX_meas.comp (measurable_const.prodMk measurable_id)).sub
      (hY_meas.comp (measurable_const.prodMk measurable_id))).norm)
    ((eLpNorm'_sub_le_of_isAdditiveNoiseEuler hL₁ hq hξ hf₁_lip hW hXY hY_meas ht).trans_lt
      ENNReal.ofReal_lt_top)

/-- Strong `L^q` Euler–Maruyama perturbation bound for `IsAdditiveNoiseEuler` (`1 ≤ q`). -/
theorem rpow_integral_norm_sub_le_of_isAdditiveNoiseEuler
    (hX_meas : Measurable (Function.uncurry X)) (hY_meas : Measurable (Function.uncurry Y))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ ω, ‖X t ω - Y t ω‖ ^ q ∂P) ^ (1 / q) ≤ Real.exp (L₁ * t) * L₁ * t *
      (h * (‖f₁ 0‖ + L₁ * sSup ((fun r ↦ (∫ ω, ‖Y r ω‖ ^ q ∂P) ^ (1 / q)) '' Icc 0 T)) +
        √(max 1 (q - 1)) * √(Matrix.trace (Bᵀ * B)) * √h) := by
  have hSY_nn := sSup_rpow_norm_nonneg P Y q (Icc 0 T)
  have hh_nn : 0 ≤ h := hXY.step_pos.le; have ht_nn : 0 ≤ t := ht.1
  exact rpow_integral_le_of_eLpNorm'_le (zero_lt_one.trans_le hq) (by positivity)
    (fun _ ↦ norm_nonneg _) (((hX_meas.comp (measurable_const.prodMk measurable_id)).sub
      (hY_meas.comp (measurable_const.prodMk measurable_id))).norm)
    (eLpNorm'_sub_le_of_isAdditiveNoiseEuler hL₁ hq hξ hf₁_lip hW hXY hY_meas ht)
end EulerErrorBounds
end PerturbationBounds

section ExplicitProcess
variable {d m : ℕ}
section PathFunctional
variable (h : ℝ) (f₁ : Euc(d) → Euc(d)) (B : Matrix (Fin d) (Fin m) ℝ)
  (w : ℝ → Euc(m)) (x : Euc(d))

/-- Deterministic discrete-time Euler–Maruyama grid state at step `k : ℕ`. -/
noncomputable def eulerGridState : ℕ → Euc(d)
  | 0 => x
  | k + 1 => eulerGridState k + h • f₁ (eulerGridState k) +
      Matrix.toEuclideanLin B (w (((k : ℝ) + 1) * h) - w ((k : ℝ) * h))

@[simp, grind =] theorem eulerGridState_zero : eulerGridState h f₁ B w x 0 = x := by rfl

@[simp, grind =] theorem eulerGridState_succ (k : ℕ) :
    eulerGridState h f₁ B w x (k + 1) = eulerGridState h f₁ B w x k +
      h • f₁ (eulerGridState h f₁ B w x k) +
      Matrix.toEuclideanLin B (w (((k : ℝ) + 1) * h) - w ((k : ℝ) * h)) := by rfl

/-- Continuous-time piecewise-interpolated Euler–Maruyama path functional at time `t : ℝ`. -/
noncomputable def eulerProcessPath (t : ℝ) : Euc(d) :=
  eulerGridState h f₁ B w x ⌊t / h⌋₊ +
    (t - eulerGridFloor h t) • f₁ (eulerGridState h f₁ B w x ⌊t / h⌋₊) +
    Matrix.toEuclideanLin B (w t - w (eulerGridFloor h t))

theorem eulerProcessPath_def (t : ℝ) :
    eulerProcessPath h f₁ B w x t = eulerGridState h f₁ B w x ⌊t / h⌋₊ +
      (t - eulerGridFloor h t) • f₁ (eulerGridState h f₁ B w x ⌊t / h⌋₊) +
      Matrix.toEuclideanLin B (w t - w (eulerGridFloor h t)) := by rfl

private lemma eulerGridState_eq_add_sum (k : ℕ) :
    eulerGridState h f₁ B w x k = x + (∑ j ∈ Finset.range k, h • f₁ (eulerGridState h f₁ B w x j)) +
      Matrix.toEuclideanLin B (w ((k : ℝ) * h) - w 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [eulerGridState_succ, ih, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, map_sub]
    abel
end PathFunctional

/-- Continuous-time Euler–Maruyama process driven by `W : ℝ → Ω → Euc(m)`. -/
noncomputable def eulerProcess {Ω : Type*} (h : ℝ) (f₁ : Euc(d) → Euc(d))
    (B : Matrix (Fin d) (Fin m) ℝ) (W : ℝ → Ω → Euc(m)) (x : Euc(d)) (t : ℝ) (ω : Ω) : Euc(d) :=
  eulerProcessPath h f₁ B (fun s ↦ W s ω) x t

@[simp, grind =] theorem eulerProcess_apply {Ω : Type*} (h : ℝ) (f₁ : Euc(d) → Euc(d))
    (B : Matrix (Fin d) (Fin m) ℝ) (W : ℝ → Ω → Euc(m)) (x : Euc(d)) (t : ℝ) (ω : Ω) :
    eulerProcess h f₁ B W x t ω = eulerProcessPath h f₁ B (fun s ↦ W s ω) x t := by rfl
section PathIdentities
variable {h : ℝ} (hh : 0 < h) (f₁ : Euc(d) → Euc(d)) (B : Matrix (Fin d) (Fin m) ℝ)
  (w : ℝ → Euc(m)) (x : Euc(d))
include hh
@[simp, grind =] theorem eulerProcessPath_nat_mul (k : ℕ) :
    eulerProcessPath h f₁ B w x ((k : ℝ) * h) = eulerGridState h f₁ B w x k := by
  rw [eulerProcessPath_def, mul_div_cancel_right₀ _ hh.ne', Nat.floor_natCast,
    eulerGridFloor_nat_mul hh, sub_self, zero_smul, sub_self, map_zero, add_zero, add_zero]

@[simp, grind =] theorem eulerProcessPath_eulerGridFloor (t : ℝ) :
    eulerProcessPath h f₁ B w x (eulerGridFloor h t) = eulerGridState h f₁ B w x ⌊t / h⌋₊ := by
  rw [eulerGridFloor_of_pos hh, mul_comm, eulerProcessPath_nat_mul hh]

private lemma eulerProcessPath_eq_add_integral {t : ℝ} (ht : 0 ≤ t) (hw0 : w 0 = 0) :
    eulerProcessPath h f₁ B w x t =
      x + (∫ s in (0 : ℝ)..t, f₁ (eulerProcessPath h f₁ B w x (eulerGridFloor h s))) +
        Matrix.toEuclideanLin B (w t) := by
  rw [(intervalIntegrable_and_integral_eulerGridFloor_zero hh ht
      (fun u ↦ f₁ (eulerProcessPath h f₁ B w x u))).2, eulerProcessPath_eulerGridFloor hh]
  simp_rw [eulerProcessPath_nat_mul hh]
  rw [eulerProcessPath_def, eulerGridState_eq_add_sum, eulerGridFloor_of_pos hh, mul_comm h, hw0,
    sub_zero, map_sub]; abel
end PathIdentities

/-- Pathwise Euler–Maruyama existence: for any drift `f₁`, `0 < h`, and continuous driver `W` with
`W 0 ω = 0`, `eulerProcess h f₁ B W x` satisfies `IsAdditiveNoiseProcess`. -/
theorem isAdditiveNoiseProcess_eulerProcess {Ω : Type*} {T h : ℝ} (hh : 0 < h)
    (f₁ : Euc(d) → Euc(d)) (B : Matrix (Fin d) (Fin m) ℝ) {W : ℝ → Ω → Euc(m)}
    (hW0 : ∀ ω, W 0 ω = 0) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) (x : Euc(d)) :
    IsAdditiveNoiseProcess T (fun _ ↦ x) f₁ (eulerGridFloor h) B W (eulerProcess h f₁ B W x) := by
  refine ⟨fun ω ↦ ?_, fun t ht ω ↦ eulerProcessPath_eq_add_integral hh f₁ B _ x ht.1 (hW0 ω)⟩
  by_cases hT : 0 ≤ T
  · refine ContinuousOn.congr ?_
      (fun t ht ↦ eulerProcessPath_eq_add_integral hh f₁ B _ x ht.1 (hW0 ω))
    have h_int : IntegrableOn
        (fun s ↦ f₁ (eulerProcessPath h f₁ B (fun u ↦ W u ω) x (eulerGridFloor h s)))
        (uIcc 0 T) volume := by
      rw [uIcc_of_le hT, ← intervalIntegrable_iff_integrableOn_Icc_of_le hT]
      exact (intervalIntegrable_and_integral_eulerGridFloor_zero hh hT
        (fun u ↦ f₁ (eulerProcessPath h f₁ B (fun v ↦ W v ω) x u))).1
    exact (continuousOn_const.add (by
      simpa [uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval h_int)).add
      (((Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW_cont ω)).continuousOn)
  · rw [Icc_eq_empty hT]; exact continuousOn_empty _

/-- Pathwise Euler–Maruyama uniqueness on `[0, T]` (`0 < h`, `W 0 ω = 0`), requiring no Lipschitz or
measurability assumption on `f₁`. -/
theorem eq_eulerProcess_of_isAdditiveNoiseProcess {Ω : Type*} {T h : ℝ} (hh : 0 < h)
    {f₁ : Euc(d) → Euc(d)} {B : Matrix (Fin d) (Fin m) ℝ} {W : ℝ → Ω → Euc(m)}
    {Y : ℝ → Ω → Euc(d)} {x : Euc(d)}
    (hY : IsAdditiveNoiseProcess T (fun _ ↦ x) f₁ (eulerGridFloor h) B W Y)
    {ω : Ω} (hW0 : W 0 ω = 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Y t ω = eulerProcess h f₁ B W x t ω := by
  have hgrid : ∀ k : ℕ, (k : ℝ) * h ≤ T →
      Y ((k : ℝ) * h) ω = eulerGridState h f₁ B (fun s ↦ W s ω) x k := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkT
      rw [hY.eq_add_integral ⟨mul_nonneg (Nat.cast_nonneg k) hh.le, hkT⟩ ω,
        (intervalIntegrable_and_integral_eulerGridFloor_nat_mul hh k (fun u ↦ f₁ (Y u ω))).2,
        eulerGridState_eq_add_sum, hW0, sub_zero]
      congr 2; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ih j (Finset.mem_range.mp hj)
        ((mul_le_mul_of_nonneg_right (Nat.cast_lt.mpr (Finset.mem_range.mp hj)).le hh.le).trans
          hkT)]
  have hkT : (⌊t / h⌋₊ : ℝ) * h ≤ T :=
    ((le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg ht.1 hh.le))).trans ht.2
  have hχt : eulerGridFloor h t = (⌊t / h⌋₊ : ℝ) * h := by rw [eulerGridFloor_of_pos hh, mul_comm]
  rw [hY.eq_add_integral ht ω,
    (intervalIntegrable_and_integral_eulerGridFloor_zero hh ht.1 (fun u ↦ f₁ (Y u ω))).2,
    hχt, hgrid ⌊t / h⌋₊ hkT, eulerProcess_apply, eulerProcessPath_def, hχt,
    eulerGridState_eq_add_sum, hW0, sub_zero,
    Finset.sum_congr rfl fun j hj ↦ by rw [hgrid j ((mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.mem_range.mp hj).le) hh.le).trans hkT)], map_sub]; abel
section EulerMeasurability
variable (h : ℝ) {f₁ : Euc(d) → Euc(d)} (hf₁ : Measurable f₁) (B : Matrix (Fin d) (Fin m) ℝ)
include hf₁
private lemma measurable_eulerGridState_uncurry (k : ℕ) :
    Measurable (fun p : Euc(d) × (ℝ → Euc(m)) ↦ eulerGridState h f₁ B p.2 p.1 k) := by
  induction k with
  | zero => exact measurable_fst
  | succ k ih =>
    exact (ih.add ((hf₁.comp ih).const_smul h)).add
      ((Matrix.toEuclideanLin B).continuous_of_finiteDimensional.measurable.comp
        (((measurable_pi_apply (((k : ℝ) + 1) * h)).comp measurable_snd).sub
          ((measurable_pi_apply ((k : ℝ) * h)).comp measurable_snd)))

/-- Measurability of `w ↦ eulerProcessPath h f₁ B w x t` on product path space. -/
theorem measurable_eulerProcessPath (x : Euc(d)) (t : ℝ) :
    Measurable (fun w : ℝ → Euc(m) ↦ eulerProcessPath h f₁ B w x t) := by
  have hk := (measurable_eulerGridState_uncurry h hf₁ B ⌊t / h⌋₊).comp
    ((measurable_const (a := x)).prodMk measurable_id)
  exact (hk.add ((hf₁.comp hk).const_smul (t - eulerGridFloor h t))).add
    ((Matrix.toEuclideanLin B).continuous_of_finiteDimensional.measurable.comp
      ((measurable_pi_apply t).sub (measurable_pi_apply (eulerGridFloor h t))))

/-- Joint measurability of `(x, ω) ↦ eulerProcess h f₁ B W x t ω` at any fixed time `t`. -/
theorem measurable_uncurry_eulerProcess_eval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → Euc(m)} (hW : IsStandardBrownianVec W P) (t : ℝ) :
    Measurable (Function.uncurry fun x ω ↦ eulerProcess h f₁ B W x t ω) := by
  have hk := (measurable_eulerGridState_uncurry h hf₁ B ⌊t / h⌋₊).comp
    (measurable_fst.prodMk ((measurable_pi_iff.mpr hW.measurable_eval).comp measurable_snd))
  exact (hk.add ((hf₁.comp hk).const_smul (t - eulerGridFloor h t))).add
    ((Matrix.toEuclideanLin B).continuous_of_finiteDimensional.measurable.comp
      (((hW.measurable_eval t).comp measurable_snd).sub
        ((hW.measurable_eval (eulerGridFloor h t)).comp measurable_snd)))

/-- Joint measurability of `(t, ω) ↦ eulerProcess h f₁ B W x t ω` for any fixed initial `x`. -/
theorem measurable_uncurry_eulerProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → Euc(m)} (hW : IsStandardBrownianVec W P) (x : Euc(d)) :
    Measurable (Function.uncurry (eulerProcess h f₁ B W x)) := by
  have hW_pi : Measurable (fun ω (s : ℝ) ↦ W s ω) := measurable_pi_iff.mpr hW.measurable_eval
  have h_grid_prod : Measurable (fun p : ℕ × Ω ↦ eulerGridState h f₁ B (fun s ↦ W s p.2) x p.1) :=
    measurable_from_prod_countable_right fun k ↦
      (measurable_eulerGridState_uncurry h hf₁ B k).comp ((measurable_const (a := x)).prodMk hW_pi)
  have h_grid := h_grid_prod.comp (((measurable_fst.div_const h).nat_floor).prodMk measurable_snd)
  have h_χ : Measurable (fun p : ℝ × Ω ↦ eulerGridFloor h p.1) :=
    (measurable_eulerGridFloor h).comp measurable_fst
  exact (h_grid.add ((measurable_fst.sub h_χ).smul (hf₁.comp h_grid))).add
    ((Matrix.toEuclideanLin B).continuous_of_finiteDimensional.measurable.comp
      (hW.measurable_uncurry.sub (hW.measurable_uncurry.comp (h_χ.prodMk measurable_snd))))
end EulerMeasurability

/-- Mutual independence of Euler–Maruyama solutions `ω ↦ Y i x t ω` (`t ∈ [0, T]`, `0 < h`). -/
theorem iIndepFun_eval_of_isAdditiveNoiseProcess_eulerGridFloor {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T h t : ℝ} (hh : 0 < h) (ht : t ∈ Icc 0 T) {f₁ : Euc(d) → Euc(d)}
    (hf₁ : Measurable f₁) {B : Matrix (Fin d) (Fin m) ℝ} {W : ι → ℝ → Ω → Euc(m)}
    (hW0 : ∀ i ω, W i 0 ω = 0) (hW_indep : iIndepFun (fun i ω (s : ℝ) ↦ W i s ω) P)
    {Y : ι → Euc(d) → ℝ → Ω → Euc(d)}
    (hY : ∀ i x, IsAdditiveNoiseProcess T (fun _ ↦ x) f₁ (eulerGridFloor h) B (W i) (Y i x))
    (x : Euc(d)) : iIndepFun (fun i ω ↦ Y i x t ω) P :=
  (funext fun i ↦ funext fun ω ↦
    eq_eulerProcess_of_isAdditiveNoiseProcess hh (hY i x) (hW0 i ω) ht) ▸
    hW_indep.comp (fun _ w ↦ eulerProcessPath h f₁ B w x t)
      (fun _ ↦ measurable_eulerProcessPath h hf₁ B x t)

/-- Identical expectation `∫ f₀(Y i x t ω) ∂P = ∫ f₀(Y i₀ x t ω) ∂P` (`t ∈ [0, T]`, `0 < h`). -/
theorem integral_eval_eq_of_isAdditiveNoiseProcess_eulerGridFloor {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T h t : ℝ} (hh : 0 < h) (ht : t ∈ Icc 0 T) {f₀ : Euc(d) → ℝ}
    (hf₀ : Measurable f₀) {f₁ : Euc(d) → Euc(d)} (hf₁ : Measurable f₁)
    {B : Matrix (Fin d) (Fin m) ℝ} {W : ι → ℝ → Ω → Euc(m)} (hW0 : ∀ j ω, W j 0 ω = 0)
    (i i₀ : ι) (hW_ident : IdentDistrib (fun ω (s : ℝ) ↦ W i s ω) (fun ω (s : ℝ) ↦ W i₀ s ω) P P)
    {Y : ι → Euc(d) → ℝ → Ω → Euc(d)}
    (hY : ∀ j x, IsAdditiveNoiseProcess T (fun _ ↦ x) f₁ (eulerGridFloor h) B (W j) (Y j x))
    (x : Euc(d)) : ∫ ω, f₀ (Y i x t ω) ∂P = ∫ ω, f₀ (Y i₀ x t ω) ∂P :=
  have heq : ∀ j, (fun ω ↦ f₀ (Y j x t ω)) =
      fun ω ↦ f₀ (eulerProcessPath h f₁ B (fun s ↦ W j s ω) x t) := fun j ↦
    funext fun ω ↦ congrArg f₀ (eq_eulerProcess_of_isAdditiveNoiseProcess hh (hY j x) (hW0 j ω) ht)
  heq i ▸ heq i₀ ▸ (hW_ident.comp (hf₀.comp (measurable_eulerProcessPath h hf₁ B x t))).integral_eq
end ExplicitProcess
end ExplicitEulerAndPerturbation
end ProbabilityTheory
