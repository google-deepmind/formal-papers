module

public import PaperLib.Optimization.OptimalSearch.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Koopman–Stone Water-Filling Optimality

Measure-theoretic Koopman–Stone water-filling theory for optimal stationary search under regular
detection functions over an ambient measurable space `(X, μ)` restricted to a possibility region
`s`.

## Main declarations

- `Optimization.OptimalSearch.marginalReturn`, `Optimization.OptimalSearch.maxMarginalReturn`,
  `Optimization.OptimalSearch.maxMarginalReturn_pos`,
  `Optimization.OptimalSearch.aestronglyMeasurable_marginalReturn`.
- `Optimization.OptimalSearch.invMarginalReturn`,
  `Optimization.OptimalSearch.marginalReturn_invMarginalReturn`,
  `Optimization.OptimalSearch.invMarginalReturn_one_sub_exp_mul`,
  `Optimization.OptimalSearch.invMarginalReturn_one_sub_exp`,
  `Optimization.OptimalSearch.lt_invMarginalReturn_iff`,
  `Optimization.OptimalSearch.invMarginalReturn_eq_iSup_rat`,
  `Optimization.OptimalSearch.invMarginalReturn_lt_div`,
  `Optimization.OptimalSearch.aestronglyMeasurable_invMarginalReturn`,
  `Optimization.OptimalSearch.invMarginalReturn_le_div`,
  `Optimization.OptimalSearch.isAllocationOn_invMarginalReturn`.
- `Optimization.OptimalSearch.totalInvMarginal`, `Optimization.OptimalSearch.invTotalMarginal`,
  `Optimization.OptimalSearch.tendsto_totalInvMarginal_nhdsWithin_lt`,
  `Optimization.OptimalSearch.totalInvMarginal_invTotalMarginal`,
  `Optimization.OptimalSearch.invTotalMarginal_eq_ofReal_of_totalInvMarginal_eq`,
  `Optimization.OptimalSearch.strictAntiOn_invTotalMarginal`,
  `Optimization.OptimalSearch.continuousOn_toReal_invTotalMarginal`,
  `Optimization.OptimalSearch.continuousOn_invTotalMarginal`.
- `Optimization.OptimalSearch.waterFillingPlan`,
  `Optimization.OptimalSearch.inPlanClass_waterFillingPlan`,
  `Optimization.OptimalSearch.lagrangian_le_invMarginalReturn`,
  `Optimization.OptimalSearch.subjectiveDetectionProb_le_waterFillingPlan`,
  `Optimization.OptimalSearch.isUniformlyOptimalPlan_waterFillingPlan`,
  `Optimization.OptimalSearch.subjectiveDetectionProb_eq_waterFillingPlan_iff`,
  `Optimization.OptimalSearch.subjectiveDetectionProb_lt_waterFillingPlan`.
- `Optimization.OptimalSearch.searchedRegion`,
  `Optimization.OptimalSearch.posteriorDenom_waterFillingPlan_pos`,
  `Optimization.OptimalSearch.posteriorDensity_waterFillingPlan_eq_on_compl`,
  `Optimization.OptimalSearch.posteriorDensity_waterFillingPlan_eq_on_searched_one_sub_exp_mul`,
  `Optimization.OptimalSearch.posteriorDensity_waterFillingPlan_eq_on_searched_one_sub_exp`.

## References

* Liang Hong, *The true detection probability versus the subjective detection probability of a
  uniformly optimal search plan*, arXiv:2601.00350 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Optimization.OptimalSearch

/-! ### Pointwise marginal return and essential supremum of initial marginal return -/

section MarginalReturn

variable {X : Type*} {s : Set X} {π : X → ℝ} {d : X → ℝ → ℝ}

/-- Pointwise marginal detection return `s.indicator (fun x ↦ π x * detectionDeriv d x y) x`. -/
noncomputable def marginalReturn (s : Set X) (π : X → ℝ) (d : X → ℝ → ℝ) (x : X) (y : ℝ) : ℝ :=
  s.indicator (fun x ↦ π x * detectionDeriv d x y) x

/-- Definitional unfolding of `marginalReturn`. -/
theorem marginalReturn_def (s : Set X) (π : X → ℝ) (d : X → ℝ → ℝ) (x : X) (y : ℝ) :
    marginalReturn s π d x y = s.indicator (fun x ↦ π x * detectionDeriv d x y) x := by rfl

@[simp, grind =] lemma marginalReturn_of_mem {x : X} (hx : x ∈ s) (y : ℝ) :
    marginalReturn s π d x y = π x * detectionDeriv d x y := by exact indicator_of_mem hx _

@[simp, grind =] lemma marginalReturn_of_notMem {x : X} (hx : x ∉ s) (y : ℝ) :
    marginalReturn s π d x y = 0 := by exact indicator_of_notMem hx _

/-- When `π x = 0`, the pointwise marginal detection return at `x` vanishes. -/
theorem marginalReturn_eq_zero_of_pi_eq_zero {x : X} (hπx : π x = 0) (y : ℝ) :
    marginalReturn s π d x y = 0 := by
  by_cases hx : x ∈ s <;> simp [hx, hπx]

/-- Nonnegativity of `marginalReturn s π d x y` for `y ≥ 0`. -/
theorem marginalReturn_nonneg (hπ : ∀ x ∈ s, 0 ≤ π x) (hd : IsRegularDetectionOn s d) (x : X)
    {y : ℝ} (hy : 0 ≤ y) : 0 ≤ marginalReturn s π d x y := by
  by_cases hx : x ∈ s
  · rw [marginalReturn_of_mem hx]
    exact mul_nonneg (hπ x hx) ((isRegularDetectionOn_iff.mp hd).2.2.2.1 x hx y hy).le
  · simp [hx]

/-- Strict positivity of `marginalReturn s π d x y` for `x ∈ s` with `π x > 0` and `y ≥ 0`. -/
theorem marginalReturn_pos (hd : IsRegularDetectionOn s d) {x : X} (hx : x ∈ s) (hπx : 0 < π x)
    {y : ℝ} (hy : 0 ≤ y) : 0 < marginalReturn s π d x y := by
  rw [marginalReturn_of_mem hx]
  exact mul_pos hπx ((isRegularDetectionOn_iff.mp hd).2.2.2.1 x hx y hy)

/-- Strict decrease of `y ↦ marginalReturn s π d x y` on `[0, ∞)` when `x ∈ s` and `π x > 0`. -/
theorem strictAntiOn_marginalReturn (hd : IsRegularDetectionOn s d) {x : X} (hx : x ∈ s)
    (hπx : 0 < π x) : StrictAntiOn (marginalReturn s π d x) (Ici 0) := fun _ hy₁ _ hy₂ hlt ↦ by
  rw [marginalReturn_of_mem hx, marginalReturn_of_mem hx]
  exact mul_lt_mul_of_pos_left ((isRegularDetectionOn_iff.mp hd).2.2.2.2 x hx hy₁ hy₂ hlt) hπx

/-- Continuity of `y ↦ marginalReturn s π d x y` on `[0, ∞)`. -/
theorem continuousOn_marginalReturn (hd : IsRegularDetectionOn s d) (x : X) :
    ContinuousOn (marginalReturn s π d x) (Ici 0) := by
  by_cases hx : x ∈ s
  · exact (continuousOn_const.mul ((isRegularDetectionOn_iff.mp hd).2.2.1 x hx)).congr
      fun y _ ↦ marginalReturn_of_mem hx y
  · exact (continuousOn_const (c := (0 : ℝ))).congr fun y _ ↦ marginalReturn_of_notMem hx y

/-- Asymptotic vanishing `lim_{y → ∞} marginalReturn s π d x y = 0` at every point `x : X`. -/
theorem tendsto_marginalReturn_atTop (hd : IsRegularDetectionOn s d) (x : X) :
    Tendsto (marginalReturn s π d x) atTop (𝓝 0) := by
  by_cases hx : x ∈ s
  · have hlim : Tendsto (fun y ↦ π x * detectionDeriv d x y) atTop (𝓝 (π x * 0)) :=
      tendsto_const_nhds.mul (hd.tendsto_detectionDeriv_atTop hx)
    rw [mul_zero] at hlim
    exact hlim.congr fun y ↦ (marginalReturn_of_mem hx y).symm
  · exact tendsto_const_nhds.congr fun y ↦ (marginalReturn_of_notMem hx y).symm

/-- Marginal detection return of the Koopman exponential law `y ↦ 1 - exp (-c * y)` on `[0, ∞)`. -/
theorem marginalReturn_one_sub_exp (s : Set X) (π : X → ℝ) (c : ℝ) (x : X) {y : ℝ} (hy : 0 ≤ y) :
    marginalReturn s π (fun _ z ↦ 1 - Real.exp (-c * z)) x y =
      s.indicator (fun x ↦ π x * (c * Real.exp (-c * y))) x := by
  by_cases hx : x ∈ s
  · rw [marginalReturn_of_mem hx, indicator_of_mem hx, detectionDeriv_one_sub_exp c x hy]
  · rw [marginalReturn_of_notMem hx, indicator_of_notMem hx]

end MarginalReturn

section MaxMarginalReturn

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X} {π : X → ℝ} {d : X → ℝ → ℝ}

/-- Measurability of `x ↦ marginalReturn s π d x y` on `μ.restrict s` at any `y ≥ 0`, obtained as
a pointwise difference-quotient limit without requiring `MeasurableSet s`. -/
theorem aestronglyMeasurable_marginalReturn (hπ : IsTargetDensityOn μ s π)
    (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ z ≥ 0, AEStronglyMeasurable (fun x ↦ d x z * π x) (μ.restrict s))
    {y : ℝ} (hy : 0 ≤ y) :
    AEStronglyMeasurable (fun x ↦ marginalReturn s π d x y) (μ.restrict s) := by
  let gk : ℕ → X → ℝ := fun k x ↦
    (d x (y + 1 / ((k : ℝ) + 1)) * π x - d x y * π x) * ((k : ℝ) + 1)
  have hgk_meas : ∀ k, AEStronglyMeasurable (gk k) (μ.restrict s) := fun k ↦
    ((hd_meas _ (by positivity)).sub (hd_meas y hy)).mul_const ((k : ℝ) + 1)
  refine aestronglyMeasurable_of_tendsto_ae (u := atTop) hgk_meas (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ s
  · rw [marginalReturn_of_mem hx]
    have hderiv := hasDerivWithinAt_iff_tendsto_slope.mp (hd.hasDerivWithinAt hx hy)
    have hu_nhds : Tendsto (fun k : ℕ ↦ y + 1 / ((k : ℝ) + 1)) atTop (𝓝 y) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hu_mem : ∀ᶠ k : ℕ in atTop, y + 1 / ((k : ℝ) + 1) ∈ Ici (0 : ℝ) \ {y} :=
      Eventually.of_forall fun k ↦ by
        have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        simp only [Set.mem_sdiff, mem_Ici, mem_singleton_iff]
        exact ⟨by linarith, by linarith⟩
    refine ((hderiv.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hu_nhds hu_mem)).const_mul (π x)).congr fun k ↦ ?_
    have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    dsimp [gk, Function.comp_apply]; rw [slope_def_field]; field_simp [hk_ne]; ring
  · simp [hx, gk, (isTargetDensityOn_iff.mp hπ).2.1 x hx]

/-- Essential supremum `Λ₀ = essSup_{x ∈ s} q_x(0) ∈ (0, ∞]` of initial marginal return on
`μ.restrict s`. -/
noncomputable def maxMarginalReturn (μ : Measure X) (s : Set X) (π : X → ℝ)
    (d : X → ℝ → ℝ) : ℝ≥0∞ :=
  essSup (fun x ↦ ENNReal.ofReal (marginalReturn s π d x 0)) (μ.restrict s)

/-- Definitional unfolding of `maxMarginalReturn`. -/
theorem maxMarginalReturn_def (μ : Measure X) (s : Set X) (π : X → ℝ) (d : X → ℝ → ℝ) :
    maxMarginalReturn μ s π d =
      essSup (fun x ↦ ENNReal.ofReal (marginalReturn s π d x 0)) (μ.restrict s) := by rfl

/-- Strict positivity `0 < maxMarginalReturn μ s π d` for any target density `π` and regular
detection function `d` on `s`. -/
theorem maxMarginalReturn_pos (hπ : IsTargetDensityOn μ s π) (hd : IsRegularDetectionOn s d) :
    0 < maxMarginalReturn μ s π d := by
  rw [pos_iff_ne_zero, ne_eq, maxMarginalReturn, ENNReal.essSup_eq_zero_iff]
  intro hae
  have hπ_ae : π =ᵐ[μ.restrict s] 0 := by
    filter_upwards [hae] with x hx0
    by_cases hxs : x ∈ s
    · rw [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hx0
      by_contra hne
      have hpos : 0 < π x := lt_of_le_of_ne ((isTargetDensityOn_iff.mp hπ).1 x hxs) (Ne.symm hne)
      exact (marginalReturn_pos hd hxs hpos le_rfl).not_ge hx0
    · exact (isTargetDensityOn_iff.mp hπ).2.1 x hxs
  have hint := integral_congr_ae hπ_ae
  rw [(isTargetDensityOn_iff.mp hπ).2.2.2, Pi.zero_def, integral_zero] at hint
  exact one_ne_zero hint

end MaxMarginalReturn

/-! ### Pointwise inverse marginal return -/

section InvMarginalReturn

variable {X : Type*} {s : Set X} {π : X → ℝ} {d : X → ℝ → ℝ}

/-- Pointwise Koopman–Stone inverse marginal return `q_x⁻¹(λ)` for extended multiplier
`lam : ℝ≥0∞`: returns `0` when `lam = 0`, `lam = ⊤`, `x ∉ s`, or `q_x(0) ≤ lam`, and otherwise
returns the unique positive effort `y > 0` solving `q_x(y) = lam.toReal`. -/
noncomputable def invMarginalReturn (s : Set X) (π : X → ℝ) (d : X → ℝ → ℝ) (x : X)
    (lam : ℝ≥0∞) : ℝ :=
  @dite ℝ (0 < lam ∧ lam ≠ ⊤ ∧ x ∈ s ∧ lam.toReal < marginalReturn s π d x 0 ∧
      ∃ y > 0, marginalReturn s π d x y = lam.toReal)
    (Classical.propDecidable _) (fun h ↦ h.2.2.2.2.choose) (fun _ ↦ 0)

/-- Definitional unfolding of `invMarginalReturn`. -/
theorem invMarginalReturn_def (s : Set X) (π : X → ℝ) (d : X → ℝ → ℝ) (x : X) (lam : ℝ≥0∞) :
    invMarginalReturn s π d x lam =
      @dite ℝ (0 < lam ∧ lam ≠ ⊤ ∧ x ∈ s ∧ lam.toReal < marginalReturn s π d x 0 ∧
          ∃ y > 0, marginalReturn s π d x y = lam.toReal)
        (Classical.propDecidable _) (fun h ↦ h.2.2.2.2.choose) (fun _ ↦ 0) := by rfl

@[simp, grind =] lemma invMarginalReturn_top (s : Set X) (π : X → ℝ) (d : X → ℝ → ℝ) (x : X) :
    invMarginalReturn s π d x ⊤ = 0 := by simp [invMarginalReturn]

@[simp, grind =] lemma invMarginalReturn_zero (s : Set X) (π : X → ℝ) (d : X → ℝ → ℝ) (x : X) :
    invMarginalReturn s π d x 0 = 0 := by simp [invMarginalReturn]

@[simp, grind =] lemma invMarginalReturn_of_notMem (π : X → ℝ) (d : X → ℝ → ℝ) {x : X}
    (hx : x ∉ s) (lam : ℝ≥0∞) : invMarginalReturn s π d x lam = 0 := by simp [invMarginalReturn, hx]

/-- Global nonnegativity `0 ≤ invMarginalReturn s π d x lam`. -/
theorem invMarginalReturn_nonneg (s : Set X) (π : X → ℝ) (d : X → ℝ → ℝ) (x : X) (lam : ℝ≥0∞) :
    0 ≤ invMarginalReturn s π d x lam := by
  classical dsimp [invMarginalReturn]; split_ifs with h
  · exact h.2.2.2.2.choose_spec.1.le
  · exact le_rfl

private lemma exists_marginalReturn_eq (hd : IsRegularDetectionOn s d) {x : X} {r : ℝ} (hr0 : 0 < r)
    (hr : r < marginalReturn s π d x 0) : ∃ y > 0, marginalReturn s π d x y = r := by
  obtain ⟨M, hM0, hMr⟩ := (eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_marginalReturn_atTop (π := π) hd x).eventually (gt_mem_nhds hr0)) |>.exists
  obtain ⟨y, ⟨hy0, _⟩, hyr⟩ := intermediate_value_Icc' hM0.le
    ((continuousOn_marginalReturn hd x).mono fun _ hz ↦ hz.1) ⟨hMr.le, hr.le⟩
  exact ⟨y, lt_of_le_of_ne hy0 (by rintro rfl; exact hr.ne' hyr), hyr⟩

private lemma invMarginalReturn_spec (hd : IsRegularDetectionOn s d) {x : X} (hx : x ∈ s)
    {lam : ℝ≥0∞} (hlam0 : 0 < lam) (hlam_top : lam ≠ ⊤)
    (hlt : lam.toReal < marginalReturn s π d x 0) :
    0 < invMarginalReturn s π d x lam ∧
      marginalReturn s π d x (invMarginalReturn s π d x lam) = lam.toReal := by
  classical dsimp [invMarginalReturn]; split_ifs with h
  · exact h.2.2.2.2.choose_spec
  · exact (h ⟨hlam0, hlam_top, hx, hlt,
      exists_marginalReturn_eq hd (ENNReal.toReal_pos hlam0.ne' hlam_top) hlt⟩).elim

/-- Characterization of vanishing inverse marginal return for `0 < lam`. -/
theorem invMarginalReturn_eq_zero_iff (hd : IsRegularDetectionOn s d) (x : X)
    {lam : ℝ≥0∞} (hlam : 0 < lam) :
    invMarginalReturn s π d x lam = 0 ↔ ENNReal.ofReal (marginalReturn s π d x 0) ≤ lam := by
  rcases eq_or_ne lam ⊤ with rfl | htop
  · simp
  by_cases hx : x ∈ s
  · rw [ENNReal.ofReal_le_iff_le_toReal htop]
    refine ⟨fun h0 ↦ ?_, fun hle ↦ by simp [invMarginalReturn, not_lt.mpr hle]⟩
    by_contra! hlt
    exact (invMarginalReturn_spec hd hx hlam htop hlt).1.ne' h0
  · simp [hx]

/-- Characterization of strictly positive inverse marginal return for `0 < lam`. -/
theorem invMarginalReturn_pos_iff (hd : IsRegularDetectionOn s d) (x : X)
    {lam : ℝ≥0∞} (hlam : 0 < lam) :
    0 < invMarginalReturn s π d x lam ↔ lam < ENNReal.ofReal (marginalReturn s π d x 0) := by
  rw [(invMarginalReturn_nonneg s π d x lam).lt_iff_ne', ne_eq,
    invMarginalReturn_eq_zero_iff hd x hlam, not_le]

/-- Exact inversion identity `marginalReturn s π d x (invMarginalReturn s π d x lam) = lam.toReal`
whenever `x ∈ s`, `0 < lam < ∞`, and `lam.toReal ≤ marginalReturn s π d x 0`. -/
theorem marginalReturn_invMarginalReturn (hd : IsRegularDetectionOn s d) {x : X} (hx : x ∈ s)
    {lam : ℝ≥0∞} (hlam0 : 0 < lam) (hlam_top : lam ≠ ⊤)
    (hle : lam.toReal ≤ marginalReturn s π d x 0) :
    marginalReturn s π d x (invMarginalReturn s π d x lam) = lam.toReal := by
  rcases hle.lt_or_eq with hlt | heq
  · exact (invMarginalReturn_spec hd hx hlam0 hlam_top hlt).2
  · have hzero : invMarginalReturn s π d x lam = 0 := by simp [invMarginalReturn, heq.not_lt]
    rw [hzero, heq]

/-- Left-inverse identity: if `x ∈ s`, `y ≥ 0`, `r > 0`, and `marginalReturn s π d x y = r`, then
`invMarginalReturn s π d x (ENNReal.ofReal r) = y`. -/
theorem invMarginalReturn_eq_of_marginalReturn_eq (hd : IsRegularDetectionOn s d) {x : X}
    (hx : x ∈ s) {y r : ℝ} (hy : 0 ≤ y) (hr : 0 < r) (heq : marginalReturn s π d x y = r) :
    invMarginalReturn s π d x (ENNReal.ofReal r) = y := by
  have hπx : 0 < π x := by
    have hr' := heq; rw [marginalReturn_of_mem hx] at hr'
    nlinarith [(isRegularDetectionOn_iff.mp hd).2.2.2.1 x hx y hy]
  have hanti := strictAntiOn_marginalReturn hd hx hπx
  have hle0 : r ≤ marginalReturn s π d x 0 := heq ▸ hanti.antitoneOn le_rfl hy hy
  have hinv := marginalReturn_invMarginalReturn hd hx (ENNReal.ofReal_pos.mpr hr)
    ENNReal.ofReal_ne_top (by simpa [ENNReal.toReal_ofReal hr.le] using hle0)
  rw [ENNReal.toReal_ofReal hr.le] at hinv
  exact hanti.injOn (invMarginalReturn_nonneg s π d x (ENNReal.ofReal r)) hy (hinv.trans heq.symm)

/-- For `r > 0` above the initial marginal return `marginalReturn s π d x 0 ≤ r`,
`invMarginalReturn s π d x (ENNReal.ofReal r) = 0`. -/
theorem invMarginalReturn_ofReal_eq_zero_of_le (x : X) {r : ℝ} (hr : 0 < r)
    (hle : marginalReturn s π d x 0 ≤ r) :
    invMarginalReturn s π d x (ENNReal.ofReal r) = 0 := by
  have hnot : ¬ (ENNReal.ofReal r).toReal < marginalReturn s π d x 0 := by
    rw [ENNReal.toReal_ofReal hr.le]; exact not_lt.mpr hle
  simp [invMarginalReturn, hnot]

/-- Closed-form inverse marginal return for the spatially varying Koopman exponential detection
function `(x, y) ↦ 1 - exp (-w x * y)` at `x ∈ s` and `r > 0`. -/
theorem invMarginalReturn_one_sub_exp_mul {w : X → ℝ} {x : X} (hx : x ∈ s) (_ : 0 ≤ π x)
    (hw : 0 < w x) {r : ℝ} (hr : 0 < r) :
    invMarginalReturn s π (fun x y ↦ 1 - Real.exp (-w x * y)) x (ENNReal.ofReal r) =
      if r ≤ w x * π x then (-Real.log r + Real.log (w x * π x)) / w x else 0 := by
  let dExp : X → ℝ → ℝ := fun z y ↦ 1 - Real.exp (-w z * y)
  have hmr : ∀ y ≥ 0, marginalReturn s π dExp x y = π x * (w x * Real.exp (-w x * y)) :=
    fun y hy ↦ by rw [marginalReturn_of_mem hx, detectionDeriv_one_sub_exp_mul w x hy]
  split_ifs with hle
  · have hπx : 0 < π x := pos_of_mul_pos_right (hr.trans_le hle) hw.le
    let y := (-Real.log r + Real.log (w x * π x)) / w x
    have hy : 0 ≤ y := div_nonneg (by linarith [Real.log_le_log hr hle]) hw.le
    have heq : marginalReturn s π dExp x y = r := by
      rw [hmr y hy, show -w x * y = Real.log (r / (w x * π x)) from by
        rw [Real.log_div hr.ne' (by positivity)]; dsimp [y]; field_simp; ring,
        Real.exp_log (div_pos hr (by positivity))]
      field_simp
    rcases hle.eq_or_lt with heq_r | hlt
    · rw [show (-Real.log r + Real.log (w x * π x)) / w x = 0 from by simp [heq_r]]
      exact invMarginalReturn_ofReal_eq_zero_of_le x hr
        (by rw [hmr 0 le_rfl]; simp [heq_r, mul_comm])
    · have hlt0 : (ENNReal.ofReal r).toReal < marginalReturn s π dExp x 0 := by
        rw [ENNReal.toReal_ofReal hr.le, hmr 0 le_rfl]; simpa [mul_comm] using hlt
      dsimp only [invMarginalReturn]; split_ifs with h
      · obtain ⟨hz0, hzeq⟩ := h.2.2.2.2.choose_spec
        have hzeq' : marginalReturn s π dExp x h.2.2.2.2.choose = r :=
          hzeq.trans (ENNReal.toReal_ofReal hr.le)
        have hd_x := isRegularDetectionOn_one_sub_exp_mul {x} fun z hz ↦
          mem_singleton_iff.mp hz ▸ hw
        exact (strictAntiOn_marginalReturn hd_x (mem_singleton x) hπx).injOn hz0.le hy (by
          rw [marginalReturn_of_mem (mem_singleton x), marginalReturn_of_mem (mem_singleton x),
            ← marginalReturn_of_mem hx (π := π) (d := dExp),
            ← marginalReturn_of_mem hx (π := π) (d := dExp)]
          exact hzeq'.trans heq.symm)
      · exact (h ⟨ENNReal.ofReal_pos.mpr hr, ENNReal.ofReal_ne_top, hx, hlt0, y,
          div_pos (by linarith [Real.log_lt_log hr hlt]) hw,
          by rwa [ENNReal.toReal_ofReal hr.le]⟩).elim
  · exact invMarginalReturn_ofReal_eq_zero_of_le x hr (by
      rw [hmr 0 le_rfl]; simp only [mul_zero, Real.exp_zero, mul_one]; linarith [not_le.mp hle])

/-- Closed-form inverse marginal return for the homogeneous Koopman exponential detection function
`(x, y) ↦ 1 - exp (-c * y)` at `x ∈ s` and `r > 0`. -/
theorem invMarginalReturn_one_sub_exp {c : ℝ} (hc : 0 < c) {x : X} (hx : x ∈ s)
    (hπ : 0 ≤ π x) {r : ℝ} (hr : 0 < r) :
    invMarginalReturn s π (fun _ y ↦ 1 - Real.exp (-c * y)) x (ENNReal.ofReal r) =
      if r ≤ c * π x then (-Real.log r + Real.log (c * π x)) / c else 0 :=
  invMarginalReturn_one_sub_exp_mul hx hπ hc hr

/-- Threshold characterization `c < invMarginalReturn s π d x lam ↔ lam < ofReal (q_x(c))` for
`0 < lam` and `0 ≤ c`. -/
theorem lt_invMarginalReturn_iff (hd : IsRegularDetectionOn s d) (x : X)
    {lam : ℝ≥0∞} (hlam : 0 < lam) {c : ℝ} (hc : 0 ≤ c) :
    c < invMarginalReturn s π d x lam ↔ lam < ENNReal.ofReal (marginalReturn s π d x c) := by
  rcases eq_or_ne lam ⊤ with rfl | htop
  · simp [hc]
  by_cases hx : x ∈ s
  · by_cases hπx : 0 < π x
    · have hanti := strictAntiOn_marginalReturn hd hx hπx
      rw [ENNReal.lt_ofReal_iff_toReal_lt htop]
      constructor
      · intro hlt
        have hpos : 0 < invMarginalReturn s π d x lam := lt_of_le_of_lt hc hlt
        have hlt0 := (ENNReal.lt_ofReal_iff_toReal_lt htop).mp
          ((invMarginalReturn_pos_iff hd x hlam).mp hpos)
        exact (invMarginalReturn_spec hd hx hlam htop hlt0).2 ▸ hanti hc hpos.le hlt
      · intro hlt
        obtain ⟨hpos, heq⟩ := invMarginalReturn_spec hd hx hlam htop
          (hlt.trans_le (hanti.antitoneOn le_rfl hc hc))
        by_contra! hge
        exact (heq ▸ hlt).not_ge (hanti.antitoneOn hpos.le hc hge)
    · have hπ_le : π x ≤ 0 := not_lt.mp hπx
      have hq0 : marginalReturn s π d x 0 ≤ 0 := by
        rw [marginalReturn_of_mem hx]
        exact mul_nonpos_of_nonpos_of_nonneg hπ_le
          ((isRegularDetectionOn_iff.mp hd).2.2.2.1 x hx 0 le_rfl).le
      have hqc : marginalReturn s π d x c ≤ 0 := by
        rw [marginalReturn_of_mem hx]
        exact mul_nonpos_of_nonpos_of_nonneg hπ_le
          ((isRegularDetectionOn_iff.mp hd).2.2.2.1 x hx c hc).le
      have hinv0 : invMarginalReturn s π d x lam = 0 :=
        (invMarginalReturn_eq_zero_iff hd x hlam).mpr (by simp [ENNReal.ofReal_of_nonpos hq0])
      simp [hinv0, ENNReal.ofReal_of_nonpos hqc, hc]
  · simp [hx, hc]

/-- Countable rational supremum representation of `invMarginalReturn` for `0 < lam`. -/
theorem invMarginalReturn_eq_iSup_rat (hd : IsRegularDetectionOn s d) (x : X)
    {lam : ℝ≥0∞} (hlam : 0 < lam) :
    invMarginalReturn s π d x lam =
      ⨆ q : {q : ℚ // 0 ≤ q},
        if lam < ENNReal.ofReal (marginalReturn s π d x (q : ℝ)) then (q : ℝ) else 0 := by
  classical
  let f : {q : ℚ // 0 ≤ q} → ℝ := fun q ↦
    if lam < ENNReal.ofReal (marginalReturn s π d x (q : ℝ)) then (q : ℝ) else 0
  have hle : ∀ q, f q ≤ invMarginalReturn s π d x lam := fun q ↦ by
    dsimp [f]; split_ifs with hlt
    · exact ((lt_invMarginalReturn_iff hd x hlam (Rat.cast_nonneg.mpr q.property)).mpr hlt).le
    · exact invMarginalReturn_nonneg s π d x lam
  have hbdd : BddAbove (range f) := ⟨invMarginalReturn s π d x lam, forall_mem_range.mpr hle⟩
  have hf0 : 0 ≤ f ⟨0, le_rfl⟩ := by dsimp [f]; split_ifs <;> norm_num
  refine le_antisymm ?_ (Real.iSup_le hle (invMarginalReturn_nonneg s π d x lam))
  by_cases hpos : 0 < invMarginalReturn s π d x lam
  · refine le_of_forall_lt fun b hb ↦ ?_
    rcases lt_or_ge b 0 with hb0 | hb0
    · exact lt_of_lt_of_le hb0 (hf0.trans (le_ciSup hbdd ⟨0, le_rfl⟩))
    · obtain ⟨q, hbq, hq_lt⟩ := exists_rat_btwn hb
      have hq0 : 0 ≤ q := by exact_mod_cast hb0.trans hbq.le
      have hlt_q := (lt_invMarginalReturn_iff hd x hlam (Rat.cast_nonneg.mpr hq0)).mp hq_lt
      have hfq : f ⟨q, hq0⟩ = (q : ℝ) := by simp [f, hlt_q]
      exact hbq.trans_le (hfq ▸ le_ciSup hbdd ⟨q, hq0⟩)
  · rw [le_antisymm (not_lt.mp hpos) (invMarginalReturn_nonneg s π d x lam)]
    exact hf0.trans (le_ciSup hbdd ⟨0, le_rfl⟩)

/-- Strict integrable majorant bound `invMarginalReturn s π d x (ENNReal.ofReal r) < π x / r`
whenever `x ∈ s` and `0 < r < marginalReturn s π d x 0`. -/
theorem invMarginalReturn_lt_div (hd : IsRegularDetectionOn s d) {x : X} (hx : x ∈ s) {r : ℝ}
    (hr : 0 < r) (hr_lt : r < marginalReturn s π d x 0) :
    invMarginalReturn s π d x (ENNReal.ofReal r) < π x / r := by
  let y := invMarginalReturn s π d x (ENNReal.ofReal r)
  change y < π x / r
  have hpos : 0 < y := (invMarginalReturn_pos_iff hd x (ENNReal.ofReal_pos.mpr hr)).mpr
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le).mpr hr_lt)
  have hπx : 0 < π x := by
    rw [marginalReturn_of_mem hx] at hr_lt
    by_contra! hle
    exact (hr.trans hr_lt).not_ge (mul_nonpos_of_nonpos_of_nonneg hle
      ((isRegularDetectionOn_iff.mp hd).2.2.2.1 x hx 0 le_rfl).le)
  have heq : marginalReturn s π d x y = (ENNReal.ofReal r).toReal :=
    marginalReturn_invMarginalReturn hd hx (ENNReal.ofReal_pos.mpr hr)
      ENNReal.ofReal_ne_top (by simpa [ENNReal.toReal_ofReal hr.le] using hr_lt.le)
  rw [ENNReal.toReal_ofReal hr.le, marginalReturn_of_mem hx] at heq
  have hmul : r < π x * (1 / y) :=
    heq.symm.trans_lt (mul_lt_mul_of_pos_left (hd.detectionDeriv_lt_one_div hx hpos) hπx)
  rw [lt_div_iff₀ hr]
  have hne : y ≠ 0 := hpos.ne'
  calc y * r < y * (π x * (1 / y)) := mul_lt_mul_of_pos_left hmul hpos
    _ = π x := by field_simp [hne]

end InvMarginalReturn

section InvMarginalReturnMeasure

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X} {π : X → ℝ} {d : X → ℝ → ℝ}

/-- Measurability of `x ↦ invMarginalReturn s π d x lam` on `μ.restrict s` for every `lam : ℝ≥0∞`,
without requiring `MeasurableSet s`. -/
theorem aestronglyMeasurable_invMarginalReturn (hπ : IsTargetDensityOn μ s π)
    (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s))
    (lam : ℝ≥0∞) :
    AEStronglyMeasurable (fun x ↦ invMarginalReturn s π d x lam) (μ.restrict s) := by
  rcases eq_or_lt_of_le (zero_le (a := lam)) with h0 | hlam
  · subst h0; simp [aestronglyMeasurable_const]
  classical
  have hmk : ∀ q : {q : ℚ // 0 ≤ q}, ∃ mq : X → ℝ≥0∞, Measurable mq ∧
      mq =ᵐ[μ.restrict s] fun x ↦ ENNReal.ofReal (marginalReturn s π d x (q : ℝ)) := fun q ↦ by
    have hae := ENNReal.measurable_ofReal.comp_aemeasurable
      (aestronglyMeasurable_marginalReturn hπ hd hd_meas
        (Rat.cast_nonneg.mpr q.property)).aemeasurable
    exact ⟨hae.mk _, hae.measurable_mk, hae.ae_eq_mk.symm⟩
  choose mq hmq_meas hmq_ae using hmk
  let g : {q : ℚ // 0 ≤ q} → X → ℝ := fun q x ↦ if lam < mq q x then (q : ℝ) else 0
  have hg_meas : ∀ q, Measurable (g q) := fun q ↦
    Measurable.ite (measurableSet_lt measurable_const (hmq_meas q))
      measurable_const measurable_const
  have hg_ae : ∀ q, g q =ᵐ[μ.restrict s] fun x ↦
      if lam < ENNReal.ofReal (marginalReturn s π d x (q : ℝ)) then (q : ℝ) else 0 := fun q ↦
    (hmq_ae q).mono fun x hx ↦ by dsimp [g]; rw [hx]
  let G : X → ℝ := fun x ↦ ENNReal.toReal (⨆ q : {q : ℚ // 0 ≤ q}, ENNReal.ofReal (g q x))
  have hG_meas : Measurable G :=
    ENNReal.measurable_toReal.comp (.iSup fun q ↦ ENNReal.measurable_ofReal.comp (hg_meas q))
  refine hG_meas.aestronglyMeasurable.congr ?_
  filter_upwards [ae_all_iff.mpr hg_ae] with x hx
  dsimp [G]
  let fq : {q : ℚ // 0 ≤ q} → ℝ := fun q ↦
    if lam < ENNReal.ofReal (marginalReturn s π d x (q : ℝ)) then (q : ℝ) else 0
  simp_rw [show ∀ q, ENNReal.ofReal (g q x) = ENNReal.ofReal (fq q) from fun q ↦ by rw [hx q]]
  have hle : ∀ q, fq q ≤ invMarginalReturn s π d x lam := fun q ↦ by
    dsimp [fq]; split_ifs with hlt
    · exact ((lt_invMarginalReturn_iff hd x hlam (Rat.cast_nonneg.mpr q.property)).mpr hlt).le
    · exact invMarginalReturn_nonneg s π d x lam
  have htop_sup : (⨆ r, ENNReal.ofReal (fq r)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le fun r ↦ ENNReal.ofReal_le_ofReal (hle r))
  have hsup_eq : (⨆ q, ENNReal.ofReal (fq q)) = ENNReal.ofReal (⨆ q, fq q) := by
    refine le_antisymm (iSup_le fun q ↦ ENNReal.ofReal_le_ofReal
      (le_ciSup ⟨invMarginalReturn s π d x lam, forall_mem_range.mpr hle⟩ q)) ?_
    rw [ENNReal.ofReal_le_iff_le_toReal htop_sup]
    exact Real.iSup_le (fun q ↦ (ENNReal.ofReal_le_iff_le_toReal htop_sup).mp
      (le_iSup (fun r ↦ ENNReal.ofReal (fq r)) q)) ENNReal.toReal_nonneg
  rw [hsup_eq, ENNReal.toReal_ofReal]
  · exact (invMarginalReturn_eq_iSup_rat hd x hlam).symm
  · exact invMarginalReturn_eq_iSup_rat hd x hlam ▸ invMarginalReturn_nonneg s π d x lam

/-- Universal integrable majorant bound `invMarginalReturn s π d x (ENNReal.ofReal r) ≤ π x / r`
for `r > 0`. -/
theorem invMarginalReturn_le_div (hπ : IsTargetDensityOn μ s π) (hd : IsRegularDetectionOn s d)
    (x : X) {r : ℝ} (hr : 0 < r) : invMarginalReturn s π d x (ENNReal.ofReal r) ≤ π x / r := by
  by_cases hpos : 0 < invMarginalReturn s π d x (ENNReal.ofReal r)
  · have hx : x ∈ s := by by_contra hxs; simp [hxs] at hpos
    exact (invMarginalReturn_lt_div hd hx hr
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le).mp
        ((invMarginalReturn_pos_iff hd x (ENNReal.ofReal_pos.mpr hr)).mp hpos))).le
  · rw [le_antisymm (not_lt.mp hpos) (invMarginalReturn_nonneg s π d x _)]
    exact div_nonneg (hπ.nonneg x) hr.le

/-- `μ`-integrability on `s` of `x ↦ invMarginalReturn s π d x lam` for every `0 < lam`. -/
theorem integrableOn_invMarginalReturn (hπ : IsTargetDensityOn μ s π)
    (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s))
    {lam : ℝ≥0∞} (hlam : 0 < lam) :
    IntegrableOn (fun x ↦ invMarginalReturn s π d x lam) s μ := by
  rcases eq_or_ne lam ⊤ with rfl | htop
  · simp
  rw [(ENNReal.ofReal_toReal htop).symm]
  refine (hπ.integrable_restrict.div_const lam.toReal).mono'
    (aestronglyMeasurable_invMarginalReturn hπ hd hd_meas _) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (invMarginalReturn_nonneg s π d x _)]
  exact invMarginalReturn_le_div hπ hd x (ENNReal.toReal_pos hlam.ne' htop)

/-- Every positive multiplier `0 < lam` induces a valid search allocation on `(μ, s)`. -/
theorem isAllocationOn_invMarginalReturn (hπ : IsTargetDensityOn μ s π)
    (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s))
    {lam : ℝ≥0∞} (hlam : 0 < lam) :
    IsAllocationOn μ s (fun x ↦ invMarginalReturn s π d x lam) :=
  ⟨fun x _ ↦ invMarginalReturn_nonneg s π d x lam,
    fun _ hx ↦ invMarginalReturn_of_notMem π d hx lam,
    integrableOn_invMarginalReturn hπ hd hd_meas hlam⟩

end InvMarginalReturnMeasure

section InvMarginalReturnOrder

variable {X : Type*} {s : Set X} {π : X → ℝ} {d : X → ℝ → ℝ}

/-- Antitonicity of `lam ↦ invMarginalReturn s π d x lam` on `(0, ∞]`. -/
theorem antitoneOn_invMarginalReturn (hd : IsRegularDetectionOn s d) (x : X) :
    AntitoneOn (invMarginalReturn s π d x) (Ioi (0 : ℝ≥0∞)) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hle
  by_contra! hlt
  have hc := invMarginalReturn_nonneg s π d x lam₁
  exact ((lt_invMarginalReturn_iff hd x hlam₁ hc).mpr
    (hle.trans_lt ((lt_invMarginalReturn_iff hd x hlam₂ hc).mp hlt))).ne rfl

/-- Strict decrease `invMarginalReturn s π d x lam₂ < invMarginalReturn s π d x lam₁` when
`0 < lam₁ < lam₂` and `lam₁ < ENNReal.ofReal (marginalReturn s π d x 0)`. -/
theorem strictAnti_invMarginalReturn (hd : IsRegularDetectionOn s d) (x : X)
    {lam₁ lam₂ : ℝ≥0∞} (hlam₁ : 0 < lam₁) (hlt : lam₁ < lam₂)
    (hq0 : lam₁ < ENNReal.ofReal (marginalReturn s π d x 0)) :
    invMarginalReturn s π d x lam₂ < invMarginalReturn s π d x lam₁ := by
  have hlam₂ : 0 < lam₂ := hlam₁.trans hlt
  by_cases h2 : lam₂ < ENNReal.ofReal (marginalReturn s π d x 0)
  · have htop₂ : lam₂ ≠ ⊤ := h2.ne_top
    have hx : x ∈ s := by by_contra hxs; simp [hxs] at hq0
    have hpos₂ := (invMarginalReturn_pos_iff hd x hlam₂).mpr h2
    have heq₂ := marginalReturn_invMarginalReturn hd hx hlam₂ htop₂
      ((ENNReal.lt_ofReal_iff_toReal_lt htop₂).mp h2).le
    rw [lt_invMarginalReturn_iff hd x hlam₁ hpos₂.le, heq₂, ENNReal.ofReal_toReal htop₂]
    exact hlt
  · rw [(invMarginalReturn_eq_zero_iff hd x hlam₂).mpr (not_lt.mp h2)]
    exact (invMarginalReturn_pos_iff hd x hlam₁).mpr hq0

/-- Continuity of `r ↦ invMarginalReturn s π d x (ENNReal.ofReal r)` on `(0, ∞)`. -/
theorem continuousOn_invMarginalReturn_ofReal (hd : IsRegularDetectionOn s d) (x : X) :
    ContinuousOn (fun r : ℝ ↦ invMarginalReturn s π d x (ENNReal.ofReal r)) (Ioi 0) := by
  by_cases hx : x ∈ s
  · by_cases hπx : 0 < π x
    · let g : ℝ → ℝ := fun r ↦ invMarginalReturn s π d x (ENNReal.ofReal r)
      have hg_anti : AntitoneOn g (Ioi 0) := fun r₁ hr₁ r₂ hr₂ hle ↦
        antitoneOn_invMarginalReturn hd x (ENNReal.ofReal_pos.mpr hr₁)
          (ENNReal.ofReal_pos.mpr hr₂) (ENNReal.ofReal_le_ofReal hle)
      intro r₀ hr₀
      have hneg_cont : ContinuousAt (fun r ↦ -g r) r₀ := by
        rw [continuousAt_iff_continuous_left_right]
        constructor
        · refine continuousWithinAt_left_of_monotoneOn_of_exists_between
            (s := Ioc 0 r₀) (fun r₁ hr₁ r₂ hr₂ hle ↦ neg_le_neg (hg_anti hr₁.1 hr₂.1 hle))
            (Ioc_mem_nhdsLE hr₀) fun b hb ↦ ?_
          obtain ⟨u, hu_lt, hub⟩ := exists_between (lt_neg_of_lt_neg hb)
          have hu_pos : 0 < u := lt_of_le_of_lt (invMarginalReturn_nonneg s π d x _) hu_lt
          let c : ℝ := marginalReturn s π d x u
          have hc_pos : 0 < c := marginalReturn_pos hd hx hπx hu_pos.le
          have hgu : g c = u :=
            invMarginalReturn_eq_of_marginalReturn_eq hd hx hu_pos.le hc_pos rfl
          have hcr₀ : c < r₀ := by
            by_contra! hge; exact hu_lt.not_ge (hgu ▸ hg_anti hr₀ hc_pos hge)
          exact ⟨c, ⟨hc_pos, hcr₀.le⟩, by linarith, by linarith⟩
        · by_cases hr₀_ge : marginalReturn s π d x 0 ≤ r₀
          · have hconst : ∀ r ≥ r₀, -g r = 0 := fun r hr ↦ by
              simp [g, invMarginalReturn_ofReal_eq_zero_of_le x (lt_of_lt_of_le hr₀ hr)
                (hr₀_ge.trans hr)]
            exact (continuousWithinAt_const (b := (0 : ℝ))).congr
              (fun r hr ↦ hconst r hr) (hconst r₀ le_rfl)
          · push Not at hr₀_ge
            have hgr₀_pos : 0 < g r₀ :=
              (invMarginalReturn_pos_iff hd x (ENNReal.ofReal_pos.mpr hr₀)).mpr
                ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr₀.le).mpr hr₀_ge)
            refine continuousWithinAt_right_of_monotoneOn_of_exists_between (s := Ici r₀)
              (fun r₁ hr₁ r₂ hr₂ hle ↦ neg_le_neg
                (hg_anti (lt_of_lt_of_le hr₀ hr₁) (lt_of_lt_of_le hr₀ hr₂) hle))
              self_mem_nhdsWithin fun b hb ↦ ?_
            obtain ⟨u, hu_gt, hu_lt⟩ := exists_between (max_lt hgr₀_pos (neg_lt.mp hb))
            have hu_nonneg : 0 ≤ u := (le_max_left 0 (-b)).trans hu_gt.le
            let c : ℝ := marginalReturn s π d x u
            have hc_pos : 0 < c := marginalReturn_pos hd hx hπx hu_nonneg
            have hgu : g c = u :=
              invMarginalReturn_eq_of_marginalReturn_eq hd hx hu_nonneg hc_pos rfl
            have hr₀c : r₀ < c := by
              by_contra! hle; exact hu_lt.not_ge (hgu ▸ hg_anti hc_pos hr₀ hle)
            have hub : -b < u := (le_max_right 0 (-b)).trans_lt hu_gt
            exact ⟨c, hr₀c.le, by linarith, by linarith⟩
      exact (hneg_cont.neg.congr (Eventually.of_forall fun r ↦ neg_neg (g r))).continuousWithinAt
    · have hq0 : marginalReturn s π d x 0 ≤ 0 := by
        rw [marginalReturn_of_mem hx]
        exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hπx)
          ((isRegularDetectionOn_iff.mp hd).2.2.2.1 x hx 0 le_rfl).le
      exact (continuousOn_const (c := (0 : ℝ))).congr fun r hr ↦
        invMarginalReturn_ofReal_eq_zero_of_le x hr (hq0.trans (le_of_lt hr))
  · exact (continuousOn_const (c := (0 : ℝ))).congr fun _ _ ↦ invMarginalReturn_of_notMem π d hx _

/-- Asymptotic vanishing `lim_{r → ∞} invMarginalReturn s π d x (ENNReal.ofReal r) = 0`. -/
theorem tendsto_invMarginalReturn_atTop (s : Set X) (π : X → ℝ) (d : X → ℝ → ℝ) (x : X) :
    Tendsto (fun r : ℝ ↦ invMarginalReturn s π d x (ENNReal.ofReal r)) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (marginalReturn s π d x 0))] with r hr
  exact (invMarginalReturn_ofReal_eq_zero_of_le x ((le_max_left 0 _).trans_lt hr)
    ((le_max_right 0 _).trans_lt hr).le).symm

/-- Divergence `lim_{r → 0⁺} invMarginalReturn s π d x (ENNReal.ofReal r) = +∞` whenever
`x ∈ s` and `0 < π x`. -/
theorem tendsto_invMarginalReturn_nhdsWithin_zero (hd : IsRegularDetectionOn s d) {x : X}
    (hx : x ∈ s) (hπx : 0 < π x) :
    Tendsto (fun r : ℝ ↦ invMarginalReturn s π d x (ENNReal.ofReal r)) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]; intro M
  let M' : ℝ := max 0 M
  have hM'0 : 0 ≤ M' := le_max_left 0 M
  filter_upwards [Ioo_mem_nhdsGT (marginalReturn_pos hd hx hπx hM'0)] with r ⟨hr0, hr_lt⟩
  exact ((le_max_right 0 M).trans_lt ((lt_invMarginalReturn_iff hd x
    (ENNReal.ofReal_pos.mpr hr0) hM'0).mpr
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr0.le).mpr hr_lt))).le

end InvMarginalReturnOrder

/-! ### Aggregate inverse effort functional and multiplier inversion -/

section TotalInvMarginal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X} {π : X → ℝ} {d : X → ℝ → ℝ}

/-- Aggregate Koopman–Stone inverse effort functional
`Q(λ) = ∫ x in s, invMarginalReturn s π d x λ ∂μ`. -/
noncomputable def totalInvMarginal (μ : Measure X) (s : Set X) (π : X → ℝ) (d : X → ℝ → ℝ)
    (lam : ℝ≥0∞) : ℝ :=
  ∫ x in s, invMarginalReturn s π d x lam ∂μ

/-- Definitional unfolding of `totalInvMarginal`. -/
theorem totalInvMarginal_def (μ : Measure X) (s : Set X) (π : X → ℝ) (d : X → ℝ → ℝ)
    (lam : ℝ≥0∞) :
    totalInvMarginal μ s π d lam = ∫ x in s, invMarginalReturn s π d x lam ∂μ := by rfl

@[simp, grind =] lemma totalInvMarginal_top (μ : Measure X) (s : Set X) (π : X → ℝ)
    (d : X → ℝ → ℝ) : totalInvMarginal μ s π d ⊤ = 0 := by simp [totalInvMarginal]

/-- Countable discrete series formula for `totalInvMarginal Measure.count s π d lam`. -/
theorem totalInvMarginal_count [MeasurableSingletonClass X] [Countable X] (s : Set X) (π : X → ℝ)
    (d : X → ℝ → ℝ) (lam : ℝ≥0∞) :
    totalInvMarginal Measure.count s π d lam = ∑' x : s, invMarginalReturn s π d x lam :=
  effortCost_count s (fun x ↦ invMarginalReturn s π d x lam)

@[simp, grind =] theorem totalInvMarginal_count_finset [MeasurableSingletonClass X] (F : Finset X)
    (π : X → ℝ) (d : X → ℝ → ℝ) (lam : ℝ≥0∞) :
    totalInvMarginal Measure.count (F : Set X) π d lam =
      ∑ x ∈ F, invMarginalReturn (F : Set X) π d x lam :=
  effortCost_count_finset F (fun x ↦ invMarginalReturn (F : Set X) π d x lam)

/-- Nonnegativity `0 ≤ totalInvMarginal μ s π d lam` for all `lam : ℝ≥0∞`. -/
theorem totalInvMarginal_nonneg (μ : Measure X) (s : Set X) (π : X → ℝ) (d : X → ℝ → ℝ)
    (lam : ℝ≥0∞) : 0 ≤ totalInvMarginal μ s π d lam :=
  integral_nonneg fun x ↦ invMarginalReturn_nonneg s π d x lam

/-- Global upper bound `totalInvMarginal μ s π d (ENNReal.ofReal r) ≤ 1 / r` for `r > 0`. -/
theorem totalInvMarginal_le_one_div (hπ : IsTargetDensityOn μ s π) (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s))
    {r : ℝ} (hr : 0 < r) : totalInvMarginal μ s π d (ENNReal.ofReal r) ≤ 1 / r := by
  calc totalInvMarginal μ s π d (ENNReal.ofReal r)
      ≤ ∫ x in s, π x / r ∂μ := integral_mono
          (integrableOn_invMarginalReturn hπ hd hd_meas (ENNReal.ofReal_pos.mpr hr))
          (hπ.integrable_restrict.div_const r) fun x ↦ invMarginalReturn_le_div hπ hd x hr
    _ = (∫ x in s, π x ∂μ) / r := integral_div r π
    _ = 1 / r := by rw [(isTargetDensityOn_iff.mp hπ).2.2.2]

/-- Above `maxMarginalReturn μ s π d ≤ lam` (with `0 < lam`), `totalInvMarginal μ s π d lam = 0`. -/
theorem totalInvMarginal_eq_zero_of_le (hd : IsRegularDetectionOn s d) {lam : ℝ≥0∞} (hlam : 0 < lam)
    (hle : maxMarginalReturn μ s π d ≤ lam) : totalInvMarginal μ s π d lam = 0 := by
  have hae : (fun x ↦ invMarginalReturn s π d x lam) =ᵐ[μ.restrict s] 0 :=
    (ENNReal.ae_le_essSup (μ := μ.restrict s)
      (fun x ↦ ENNReal.ofReal (marginalReturn s π d x 0))).mono fun x hx ↦
      (invMarginalReturn_eq_zero_iff hd x hlam).mpr (hx.trans hle)
  simpa [totalInvMarginal] using integral_congr_ae hae

/-- Strict positivity `0 < totalInvMarginal μ s π d lam` on `(0, maxMarginalReturn μ s π d)`. -/
theorem totalInvMarginal_pos_of_lt (hπ : IsTargetDensityOn μ s π) (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s))
    {lam : ℝ≥0∞} (hlam : 0 < lam) (hlt : lam < maxMarginalReturn μ s π d) :
    0 < totalInvMarginal μ s π d lam := by
  rw [totalInvMarginal, integral_pos_iff_support_of_nonneg
    (fun x ↦ invMarginalReturn_nonneg s π d x lam)
    (integrableOn_invMarginalReturn hπ hd hd_meas hlam)]
  by_contra h0
  have hae : ∀ᵐ x ∂μ.restrict s, ENNReal.ofReal (marginalReturn s π d x 0) ≤ lam := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (nonpos_iff_eq_zero.mp (not_lt.mp h0))
    rw [Set.mem_ofPred_eq, not_le] at hx
    exact Function.mem_support.mpr ((invMarginalReturn_pos_iff hd x hlam).mpr hx).ne'
  exact hlt.not_ge (essSup_le_of_ae_le lam hae)

/-- Antitonicity of `totalInvMarginal μ s π d` on `(0, ∞]`. -/
theorem antitoneOn_totalInvMarginal (hπ : IsTargetDensityOn μ s π) (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s)) :
    AntitoneOn (totalInvMarginal μ s π d) (Ioi 0) :=
  fun _ hlam₁ _ hlam₂ hle ↦ integral_mono (integrableOn_invMarginalReturn hπ hd hd_meas hlam₂)
    (integrableOn_invMarginalReturn hπ hd hd_meas hlam₁)
    fun x ↦ antitoneOn_invMarginalReturn hd x hlam₁ hlam₂ hle

/-- Strict decrease of `totalInvMarginal μ s π d` on `(0, maxMarginalReturn μ s π d)`. -/
theorem strictAntiOn_totalInvMarginal (hπ : IsTargetDensityOn μ s π)
    (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s)) :
    StrictAntiOn (totalInvMarginal μ s π d) (Ioo 0 (maxMarginalReturn μ s π d)) := by
  intro lam₁ ⟨hlam₁, _⟩ lam₂ ⟨hlam₂, hlt_max⟩ hlt
  have hint₁ := integrableOn_invMarginalReturn hπ hd hd_meas hlam₁
  have hint₂ := integrableOn_invMarginalReturn hπ hd hd_meas hlam₂
  rw [totalInvMarginal, totalInvMarginal, ← sub_pos, ← integral_sub hint₁ hint₂,
    integral_pos_iff_support_of_nonneg
      (fun x ↦ sub_nonneg.mpr (antitoneOn_invMarginalReturn hd x hlam₁ hlam₂ hlt.le))
      (hint₁.sub hint₂)]
  by_contra h0
  have hae : ∀ᵐ x ∂μ.restrict s, ENNReal.ofReal (marginalReturn s π d x 0) ≤ lam₂ := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (nonpos_iff_eq_zero.mp (not_lt.mp h0))
    rw [Set.mem_ofPred_eq, not_le] at hx
    exact Function.mem_support.mpr (sub_ne_zero.mpr
      (strictAnti_invMarginalReturn hd x hlam₁ hlt (hlt.trans hx)).ne')
  exact hlt_max.not_ge (essSup_le_of_ae_le lam₂ hae)

/-- Continuity of `r ↦ totalInvMarginal μ s π d (ENNReal.ofReal r)` on `(0, ∞)`. -/
theorem continuousOn_totalInvMarginal_ofReal (hπ : IsTargetDensityOn μ s π)
    (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s)) :
    ContinuousOn (fun r : ℝ ↦ totalInvMarginal μ s π d (ENNReal.ofReal r)) (Ioi 0) := by
  intro r₀ hr₀
  have hr_half : 0 < r₀ / 2 := half_pos hr₀
  refine (continuousAt_of_dominated
    (F := fun r x ↦ invMarginalReturn s π d x (ENNReal.ofReal r))
    (bound := fun x ↦ π x / (r₀ / 2))
    (Eventually.of_forall fun _ ↦ aestronglyMeasurable_invMarginalReturn hπ hd hd_meas _) ?_
    (hπ.integrable_restrict.div_const (r₀ / 2))
    (Eventually.of_forall fun x ↦ (continuousOn_invMarginalReturn_ofReal hd x).continuousAt
      (Ioi_mem_nhds hr₀))).continuousWithinAt
  filter_upwards [Ioi_mem_nhds (half_lt_self hr₀)] with r hr
  refine Eventually.of_forall fun x ↦ ?_
  rw [Real.norm_of_nonneg (invMarginalReturn_nonneg s π d x _)]
  exact (antitoneOn_invMarginalReturn hd x (ENNReal.ofReal_pos.mpr hr_half)
    (ENNReal.ofReal_pos.mpr (hr_half.trans hr)) (ENNReal.ofReal_le_ofReal hr.le)).trans
    (invMarginalReturn_le_div hπ hd x hr_half)

/-- Asymptotic vanishing `lim_{r → ∞} totalInvMarginal μ s π d (ENNReal.ofReal r) = 0`. -/
theorem tendsto_totalInvMarginal_atTop (hπ : IsTargetDensityOn μ s π)
    (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s)) :
    Tendsto (fun r : ℝ ↦ totalInvMarginal μ s π d (ENNReal.ofReal r)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun r : ℝ ↦ 1 / r) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
    (Eventually.of_forall fun _ ↦ totalInvMarginal_nonneg μ s π d _)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hr ↦ totalInvMarginal_le_one_div hπ hd hd_meas hr)

/-- Finite-ceiling left limit `lim_{r → Λ₀⁻} totalInvMarginal μ s π d (ENNReal.ofReal r) = 0`
when `maxMarginalReturn μ s π d ≠ ⊤`. -/
theorem tendsto_totalInvMarginal_ofReal_nhdsWithin_lt (hπ : IsTargetDensityOn μ s π)
    (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s))
    (htop : maxMarginalReturn μ s π d ≠ ⊤) :
    Tendsto (fun r : ℝ ↦ totalInvMarginal μ s π d (ENNReal.ofReal r))
      (𝓝[<] (maxMarginalReturn μ s π d).toReal) (𝓝 0) := by
  have hpos := maxMarginalReturn_pos hπ hd
  have hL_pos : 0 < (maxMarginalReturn μ s π d).toReal := ENNReal.toReal_pos hpos.ne' htop
  have hval : totalInvMarginal μ s π d (ENNReal.ofReal (maxMarginalReturn μ s π d).toReal) = 0 := by
    rw [ENNReal.ofReal_toReal htop]
    exact totalInvMarginal_eq_zero_of_le hd hpos le_rfl
  exact hval ▸ ((continuousOn_totalInvMarginal_ofReal hπ hd hd_meas).continuousAt
    (Ioi_mem_nhds hL_pos)).tendsto.mono_left nhdsWithin_le_nhds

/-- Unified left-hand ceiling limit `lim_{lam → Λ₀⁻} totalInvMarginal μ s π d lam = 0` in `ℝ≥0∞`,
covering both finite and infinite `maxMarginalReturn μ s π d`. -/
theorem tendsto_totalInvMarginal_nhdsWithin_lt (hπ : IsTargetDensityOn μ s π)
    (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s)) :
    Tendsto (totalInvMarginal μ s π d) (𝓝[<] (maxMarginalReturn μ s π d)) (𝓝 0) := by
  rcases eq_or_ne (maxMarginalReturn μ s π d) ⊤ with htop | htop
  · rw [htop, Metric.tendsto_nhds]
    intro ε hε
    let R := max 1 (2 / ε)
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    filter_upwards [Ioo_mem_nhdsLT (ENNReal.ofReal_lt_top (r := R))] with lam ⟨hgt, hlt⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (totalInvMarginal_nonneg μ s π d lam)]
    have hR_lt := (ENNReal.ofReal_lt_iff_lt_toReal hR_pos.le hlt.ne).mp hgt
    have hlam_pos : 0 < lam.toReal := hR_pos.trans hR_lt
    have hle1 : totalInvMarginal μ s π d lam ≤ 1 / lam.toReal := by
      simpa [ENNReal.ofReal_toReal hlt.ne] using totalInvMarginal_le_one_div hπ hd hd_meas hlam_pos
    have hmul : 2 < ε * lam.toReal := by
      have := (div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right 1 (2 / ε)) hR_lt); linarith
    exact hle1.trans_lt ((div_lt_iff₀ hlam_pos).mpr (by linarith))
  · have hpos := maxMarginalReturn_pos hπ hd
    have htend := (tendsto_totalInvMarginal_ofReal_nhdsWithin_lt hπ hd hd_meas htop).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((ENNReal.continuousAt_toReal htop).tendsto.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [Ioo_mem_nhdsLT hpos] with l hl
            exact (ENNReal.toReal_lt_toReal hl.2.ne_top htop).mpr hl.2))
    refine htend.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hpos] with lam ⟨_, hlt⟩
    dsimp [Function.comp_apply]; rw [ENNReal.ofReal_toReal hlt.ne_top]

/-- Boundary divergence `lim_{r → 0⁺} totalInvMarginal μ s π d (ENNReal.ofReal r) = +∞`. -/
theorem tendsto_totalInvMarginal_nhdsWithin_zero (hπ : IsTargetDensityOn μ s π)
    (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s)) :
    Tendsto (fun r : ℝ ↦ totalInvMarginal μ s π d (ENNReal.ofReal r)) (𝓝[>] 0) atTop := by
  let fk : ℕ → X → ℝ≥0∞ := fun k x ↦
    ENNReal.ofReal (invMarginalReturn s π d x (ENNReal.ofReal (1 / ((k : ℝ) + 1))))
  have hfk_meas : ∀ k, AEMeasurable (fk k) (μ.restrict s) := fun k ↦
    ENNReal.measurable_ofReal.comp_aemeasurable
      (aestronglyMeasurable_invMarginalReturn hπ hd hd_meas _).aemeasurable
  have hfk_mono : Monotone fk := fun k₁ k₂ hle x ↦ by
    have hdiv : 1 / ((k₂ : ℝ) + 1) ≤ 1 / ((k₁ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hle 1)
    exact ENNReal.ofReal_le_ofReal (antitoneOn_invMarginalReturn hd x
      (ENNReal.ofReal_pos.mpr (by positivity)) (ENNReal.ofReal_pos.mpr (by positivity))
      (ENNReal.ofReal_le_ofReal hdiv))
  have hmct : ∫⁻ x, (⨆ k, fk k x) ∂μ.restrict s = ⨆ k, ∫⁻ x, fk k x ∂μ.restrict s :=
    lintegral_iSup' hfk_meas (Eventually.of_forall fun x _ _ hle ↦ hfk_mono hle x)
  have hsup_top : ∫⁻ x, (⨆ k, fk k x) ∂μ.restrict s = ⊤ := by
    have hsupp_pos : 0 < μ.restrict s (Function.support π) :=
      (integral_pos_iff_support_of_nonneg hπ.nonneg hπ.integrable_restrict).mp
        (by linarith [(isTargetDensityOn_iff.mp hπ).2.2.2])
    have htop_on_supp : ∀ x ∈ Function.support π, (⨆ k, fk k x) = ⊤ := fun x hx_supp ↦ by
      rw [Function.mem_support] at hx_supp
      have hx_s : x ∈ s := by
        by_contra hxs; exact hx_supp ((isTargetDensityOn_iff.mp hπ).2.1 x hxs)
      have hπx : 0 < π x := lt_of_le_of_ne ((isTargetDensityOn_iff.mp hπ).1 x hx_s) hx_supp.symm
      rw [eq_top_iff]; refine le_of_forall_lt fun c hc ↦ ?_
      have hseq : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          (Eventually.of_forall fun _ ↦ mem_Ioi.mpr (by positivity))
      obtain ⟨k, hk⟩ := ((tendsto_atTop.mp
        ((tendsto_invMarginalReturn_nhdsWithin_zero hd hx_s hπx).comp hseq))
        (c.toReal + 1)).exists
      dsimp [Function.comp_apply] at hk
      refine lt_of_lt_of_le ?_ (le_iSup (fun n ↦ fk n x) k)
      have hfk_pos : 0 < invMarginalReturn s π d x (ENNReal.ofReal (1 / ((k : ℝ) + 1))) := by
        linarith [ENNReal.toReal_nonneg (a := c)]
      rw [← ENNReal.ofReal_toReal hc.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hfk_pos).mpr (by linarith)
    rw [← top_le_iff]
    have hπ_meas := hπ.integrable_restrict.aestronglyMeasurable.aemeasurable
    let A : Set X := {x | hπ_meas.mk π x ≠ 0}
    have hA_meas : MeasurableSet A :=
      (measurableSet_eq_fun hπ_meas.measurable_mk measurable_const).compl
    have hA_pos : 0 < μ.restrict s A := by
      have hcongr : μ.restrict s A = μ.restrict s (Function.support π) :=
        measure_congr (hπ_meas.ae_eq_mk.symm.mono fun x hx ↦ by simp [A, Function.mem_support, hx])
      exact hcongr ▸ hsupp_pos
    have htop_ae : ∀ᵐ x ∂(μ.restrict s).restrict A, (⨆ k, fk k x) = ⊤ := by
      rw [ae_restrict_iff' hA_meas]
      filter_upwards [hπ_meas.ae_eq_mk] with x hx hxA
      exact htop_on_supp x (Function.mem_support.mpr (hx ▸ hxA))
    calc ⊤ = ⊤ * μ.restrict s A := (ENNReal.top_mul hA_pos.ne').symm
      _ = ∫⁻ _, (⊤ : ℝ≥0∞) ∂(μ.restrict s).restrict A := by simp
      _ = ∫⁻ x in A, (⨆ k, fk k x) ∂μ.restrict s := (lintegral_congr_ae htop_ae).symm
      _ ≤ ∫⁻ x, (⨆ k, fk k x) ∂μ.restrict s := lintegral_mono' Measure.restrict_le_self le_rfl
  rw [hsup_top] at hmct
  rw [tendsto_atTop]; intro M
  let M' : ℝ := max 1 M
  have hlt_sup : ENNReal.ofReal M' < ⨆ k, ∫⁻ x, fk k x ∂μ.restrict s := by
    rw [← hmct]; exact ENNReal.ofReal_lt_top
  obtain ⟨k, hk⟩ := lt_iSup_iff.mp hlt_sup
  have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hlint_eq : ∫⁻ x, fk k x ∂μ.restrict s =
      ENNReal.ofReal (totalInvMarginal μ s π d (ENNReal.ofReal (1 / ((k : ℝ) + 1)))) := by
    rw [totalInvMarginal, ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_invMarginalReturn hπ hd hd_meas (ENNReal.ofReal_pos.mpr hk_pos))
      (Eventually.of_forall fun x ↦ invMarginalReturn_nonneg s π d x _)]
  rw [hlint_eq] at hk
  have htot_pos : 0 < totalInvMarginal μ s π d (ENNReal.ofReal (1 / ((k : ℝ) + 1))) := by
    by_contra! hle0; rw [ENNReal.ofReal_of_nonpos hle0] at hk; exact not_lt_zero hk
  have hM'_lt := (ENNReal.ofReal_lt_ofReal_iff htot_pos).mp hk
  filter_upwards [Ioo_mem_nhdsGT hk_pos] with r ⟨hr0, hr_lt⟩
  exact (le_max_right 1 M).trans (hM'_lt.le.trans (antitoneOn_totalInvMarginal hπ hd hd_meas
    (ENNReal.ofReal_pos.mpr hr0) (ENNReal.ofReal_pos.mpr hk_pos)
    (ENNReal.ofReal_le_ofReal hr_lt.le)))

/-- Inverse multiplier map `Q⁻¹ : ℝ → ℝ≥0∞`: returns `⊤` for `K ≤ 0`, and for `K > 0` returns the
unique multiplier `lam ∈ (0, maxMarginalReturn μ s π d)` solving `totalInvMarginal μ s π d lam = K`
(defaulting to `⊤` if no such multiplier exists). -/
noncomputable def invTotalMarginal (μ : Measure X) (s : Set X) (π : X → ℝ) (d : X → ℝ → ℝ)
    (K : ℝ) : ℝ≥0∞ :=
  @dite ℝ≥0∞ (0 < K ∧ ∃ lam ∈ Ioo 0 (maxMarginalReturn μ s π d), totalInvMarginal μ s π d lam = K)
    (Classical.propDecidable _) (fun h ↦ h.2.choose) (fun _ ↦ ⊤)

/-- Definitional unfolding of `invTotalMarginal`. -/
theorem invTotalMarginal_def (μ : Measure X) (s : Set X) (π : X → ℝ) (d : X → ℝ → ℝ) (K : ℝ) :
    invTotalMarginal μ s π d K =
      @dite ℝ≥0∞
        (0 < K ∧ ∃ lam ∈ Ioo 0 (maxMarginalReturn μ s π d), totalInvMarginal μ s π d lam = K)
        (Classical.propDecidable _) (fun h ↦ h.2.choose) (fun _ ↦ ⊤) := by rfl

@[simp, grind =] lemma invTotalMarginal_zero (μ : Measure X) (s : Set X) (π : X → ℝ)
    (d : X → ℝ → ℝ) : invTotalMarginal μ s π d 0 = ⊤ := by simp [invTotalMarginal]

/-- For nonpositive budgets `K ≤ 0`, `invTotalMarginal μ s π d K = ⊤`. -/
theorem invTotalMarginal_of_nonpos (μ : Measure X) (s : Set X) (π : X → ℝ) (d : X → ℝ → ℝ)
    {K : ℝ} (hK : K ≤ 0) : invTotalMarginal μ s π d K = ⊤ := by
  simp [invTotalMarginal, not_lt.mpr hK]

private lemma exists_totalInvMarginal_eq (hπ : IsTargetDensityOn μ s π)
    (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s))
    {K : ℝ} (hK : 0 < K) :
    ∃ lam ∈ Ioo 0 (maxMarginalReturn μ s π d), totalInvMarginal μ s π d lam = K := by
  obtain ⟨r₁, hr₁_ge, hr₁_pos⟩ := ((tendsto_atTop.mp
    (tendsto_totalInvMarginal_nhdsWithin_zero hπ hd hd_meas)) (K + 1)).and self_mem_nhdsWithin
    |>.exists
  obtain ⟨r₂, hr₂_gt_r₁, hr₂_lt⟩ := (eventually_gt_atTop r₁).and
    ((tendsto_totalInvMarginal_atTop hπ hd hd_meas).eventually (gt_mem_nhds hK)) |>.exists
  obtain ⟨r, ⟨hr_ge, _⟩, hr_eq⟩ := intermediate_value_Icc' hr₂_gt_r₁.le
    ((continuousOn_totalInvMarginal_ofReal hπ hd hd_meas).mono
      fun _ hz ↦ lt_of_lt_of_le hr₁_pos hz.1) ⟨hr₂_lt.le, by linarith⟩
  have hlam_pos : 0 < ENNReal.ofReal r := ENNReal.ofReal_pos.mpr (lt_of_lt_of_le hr₁_pos hr_ge)
  have hlam_lt : ENNReal.ofReal r < maxMarginalReturn μ s π d := by
    by_contra! hge; linarith [totalInvMarginal_eq_zero_of_le hd hlam_pos hge]
  exact ⟨ENNReal.ofReal r, ⟨hlam_pos, hlam_lt⟩, hr_eq⟩

private lemma invTotalMarginal_spec (hπ : IsTargetDensityOn μ s π) (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s))
    {K : ℝ} (hK : 0 < K) :
    invTotalMarginal μ s π d K ∈ Ioo 0 (maxMarginalReturn μ s π d) ∧
      totalInvMarginal μ s π d (invTotalMarginal μ s π d K) = K := by
  classical dsimp [invTotalMarginal]; split_ifs with h
  · exact h.2.choose_spec
  · exact (h ⟨hK, exists_totalInvMarginal_eq hπ hd hd_meas hK⟩).elim

/-- Exact budget inversion `totalInvMarginal μ s π d (invTotalMarginal μ s π d K) = K` for
`0 ≤ K`. -/
theorem totalInvMarginal_invTotalMarginal (hπ : IsTargetDensityOn μ s π)
    (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s))
    {K : ℝ} (hK : 0 ≤ K) : totalInvMarginal μ s π d (invTotalMarginal μ s π d K) = K := by
  rcases hK.eq_or_lt with rfl | hpos
  · simp
  · exact (invTotalMarginal_spec hπ hd hd_meas hpos).2

/-- Strict positivity `0 < invTotalMarginal μ s π d K` for every real `K`. -/
theorem invTotalMarginal_pos (hπ : IsTargetDensityOn μ s π) (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s)) (K : ℝ) :
    0 < invTotalMarginal μ s π d K := by
  rcases le_or_gt K 0 with hle | hpos
  · simp [invTotalMarginal_of_nonpos μ s π d hle]
  · exact (invTotalMarginal_spec hπ hd hd_meas hpos).1.1

/-- For `K > 0`, `invTotalMarginal μ s π d K < maxMarginalReturn μ s π d`. -/
theorem invTotalMarginal_lt_maxMarginalReturn (hπ : IsTargetDensityOn μ s π)
    (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s))
    {K : ℝ} (hK : 0 < K) : invTotalMarginal μ s π d K < maxMarginalReturn μ s π d :=
  (invTotalMarginal_spec hπ hd hd_meas hK).1.2

/-- Finiteness `invTotalMarginal μ s π d K ≠ ⊤` for `K > 0`. -/
theorem invTotalMarginal_ne_top (hπ : IsTargetDensityOn μ s π) (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s))
    {K : ℝ} (hK : 0 < K) : invTotalMarginal μ s π d K ≠ ⊤ :=
  (invTotalMarginal_lt_maxMarginalReturn hπ hd hd_meas hK).ne_top

/-- Strict positivity `0 < (invTotalMarginal μ s π d K).toReal` for `K > 0`. -/
theorem pos_toReal_invTotalMarginal (hπ : IsTargetDensityOn μ s π) (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s))
    {K : ℝ} (hK : 0 < K) : 0 < (invTotalMarginal μ s π d K).toReal :=
  ENNReal.toReal_pos (invTotalMarginal_pos hπ hd hd_meas K).ne'
    (invTotalMarginal_ne_top hπ hd hd_meas hK)

/-- Round-trip `ENNReal.ofReal (invTotalMarginal μ s π d K).toReal = invTotalMarginal μ s π d K`
for `K > 0`. -/
theorem ofReal_toReal_invTotalMarginal (hπ : IsTargetDensityOn μ s π)
    (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s))
    {K : ℝ} (hK : 0 < K) :
    ENNReal.ofReal (invTotalMarginal μ s π d K).toReal = invTotalMarginal μ s π d K :=
  ENNReal.ofReal_toReal (invTotalMarginal_ne_top hπ hd hd_meas hK)

/-- Upper bound `(invTotalMarginal μ s π d K).toReal ≤ 1 / K` for `K > 0`. -/
theorem toReal_invTotalMarginal_le_one_div (hπ : IsTargetDensityOn μ s π)
    (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s))
    {K : ℝ} (hK : 0 < K) : (invTotalMarginal μ s π d K).toReal ≤ 1 / K := by
  have hr_pos := pos_toReal_invTotalMarginal hπ hd hd_meas hK
  have hbound := totalInvMarginal_le_one_div hπ hd hd_meas hr_pos
  rw [ofReal_toReal_invTotalMarginal hπ hd hd_meas hK,
    totalInvMarginal_invTotalMarginal hπ hd hd_meas hK.le] at hbound
  have hmul : K * (invTotalMarginal μ s π d K).toReal ≤ 1 := (le_div_iff₀ hr_pos).mp hbound
  rw [le_div_iff₀ hK]; linarith

/-- Uniqueness characterization: if `K > 0`, `r > 0`, and
`totalInvMarginal μ s π d (ENNReal.ofReal r) = K`, then
`invTotalMarginal μ s π d K = ENNReal.ofReal r`. -/
theorem invTotalMarginal_eq_ofReal_of_totalInvMarginal_eq (hπ : IsTargetDensityOn μ s π)
    (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s))
    {K r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (heq : totalInvMarginal μ s π d (ENNReal.ofReal r) = K) :
    invTotalMarginal μ s π d K = ENNReal.ofReal r := by
  have hlam_pos : 0 < ENNReal.ofReal r := ENNReal.ofReal_pos.mpr hr
  have hlam_lt : ENNReal.ofReal r < maxMarginalReturn μ s π d := by
    by_contra! hge; linarith [totalInvMarginal_eq_zero_of_le hd hlam_pos hge]
  obtain ⟨hmem, hinv_eq⟩ := invTotalMarginal_spec hπ hd hd_meas hK
  exact (strictAntiOn_totalInvMarginal hπ hd hd_meas).injOn hmem ⟨hlam_pos, hlam_lt⟩
    (hinv_eq.trans heq.symm)

/-- Strict decrease of `invTotalMarginal μ s π d` on `[0, ∞)`. -/
theorem strictAntiOn_invTotalMarginal (hπ : IsTargetDensityOn μ s π)
    (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s)) :
    StrictAntiOn (invTotalMarginal μ s π d) (Ici 0) := by
  intro K₁ hK₁ K₂ _ hlt
  have hK₂_pos : 0 < K₂ := lt_of_le_of_lt hK₁ hlt
  rcases eq_or_lt_of_le hK₁ with rfl | hK₁_pos
  · rw [invTotalMarginal_zero]
    exact lt_top_iff_ne_top.mpr (invTotalMarginal_ne_top hπ hd hd_meas hK₂_pos)
  · obtain ⟨hmem₁, heq₁⟩ := invTotalMarginal_spec hπ hd hd_meas hK₁_pos
    obtain ⟨hmem₂, heq₂⟩ := invTotalMarginal_spec hπ hd hd_meas hK₂_pos
    by_contra! hge
    linarith [(strictAntiOn_totalInvMarginal hπ hd hd_meas).antitoneOn hmem₁ hmem₂ hge]

/-- Antitonicity of `invTotalMarginal μ s π d` on `[0, ∞)`. -/
theorem antitoneOn_invTotalMarginal (hπ : IsTargetDensityOn μ s π)
    (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s)) :
    AntitoneOn (invTotalMarginal μ s π d) (Ici 0) :=
  (strictAntiOn_invTotalMarginal hπ hd hd_meas).antitoneOn

/-- Continuity of `K ↦ (invTotalMarginal μ s π d K).toReal` on `(0, ∞)`. -/
theorem continuousOn_toReal_invTotalMarginal (hπ : IsTargetDensityOn μ s π)
    (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s)) :
    ContinuousOn (fun K : ℝ ↦ (invTotalMarginal μ s π d K).toReal) (Ioi 0) := by
  intro K₀ hK₀
  refine (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_).continuousWithinAt
  let r₀ := (invTotalMarginal μ s π d K₀).toReal
  have hr₀_pos : 0 < r₀ := pos_toReal_invTotalMarginal hπ hd hd_meas hK₀
  have hr₀_ofReal : ENNReal.ofReal r₀ = invTotalMarginal μ s π d K₀ :=
    ofReal_toReal_invTotalMarginal hπ hd hd_meas hK₀
  have hr₀_lt_max : ENNReal.ofReal r₀ < maxMarginalReturn μ s π d :=
    hr₀_ofReal ▸ invTotalMarginal_lt_maxMarginalReturn hπ hd hd_meas hK₀
  let r₁ := max (r₀ / 2) (r₀ - ε / 2)
  have hr₁_pos : 0 < r₁ := lt_of_lt_of_le (half_pos hr₀_pos) (le_max_left _ _)
  have hr₁_lt : r₁ < r₀ := max_lt (half_lt_self hr₀_pos) (by linarith)
  have hr₂_ex : ∃ r₂ : ℝ, r₀ < r₂ ∧ r₂ ≤ r₀ + ε / 2 ∧
      ENNReal.ofReal r₂ < maxMarginalReturn μ s π d := by
    rcases eq_or_ne (maxMarginalReturn μ s π d) ⊤ with htop | htop
    · exact ⟨r₀ + ε / 2, by linarith, le_rfl, htop ▸ ENNReal.ofReal_lt_top⟩
    · have hr₀_lt_L := (ENNReal.ofReal_lt_iff_lt_toReal hr₀_pos.le htop).mp hr₀_lt_max
      let r₂ := min (r₀ + ε / 2) ((r₀ + (maxMarginalReturn μ s π d).toReal) / 2)
      have hr₂_gt : r₀ < r₂ := lt_min (by linarith) (by linarith)
      exact ⟨r₂, hr₂_gt, min_le_left _ _,
        (ENNReal.ofReal_lt_iff_lt_toReal (hr₀_pos.trans hr₂_gt).le htop).mpr
          ((min_le_right _ _).trans_lt (by linarith))⟩
  obtain ⟨r₂, hr₀_lt_r₂, hr₂_le, hr₂_lt_max⟩ := hr₂_ex
  have hr₂_pos : 0 < r₂ := hr₀_pos.trans hr₀_lt_r₂
  let K₁ := totalInvMarginal μ s π d (ENNReal.ofReal r₁)
  let K₂ := totalInvMarginal μ s π d (ENNReal.ofReal r₂)
  have hK₂_pos : 0 < K₂ :=
    totalInvMarginal_pos_of_lt hπ hd hd_meas (ENNReal.ofReal_pos.mpr hr₂_pos) hr₂_lt_max
  have hK₀_eq : totalInvMarginal μ s π d (ENNReal.ofReal r₀) = K₀ := by
    rw [hr₀_ofReal, totalInvMarginal_invTotalMarginal hπ hd hd_meas hK₀.le]
  have hr₁_lt' := (ENNReal.ofReal_lt_ofReal_iff hr₀_pos).mpr hr₁_lt
  have hK₀_lt_K₁ : K₀ < K₁ := hK₀_eq ▸ strictAntiOn_totalInvMarginal hπ hd hd_meas
    ⟨ENNReal.ofReal_pos.mpr hr₁_pos, hr₁_lt'.trans hr₀_lt_max⟩
    ⟨ENNReal.ofReal_pos.mpr hr₀_pos, hr₀_lt_max⟩ hr₁_lt'
  have hK₂_lt_K₀ : K₂ < K₀ := hK₀_eq ▸ strictAntiOn_totalInvMarginal hπ hd hd_meas
    ⟨ENNReal.ofReal_pos.mpr hr₀_pos, hr₀_lt_max⟩ ⟨ENNReal.ofReal_pos.mpr hr₂_pos, hr₂_lt_max⟩
    ((ENNReal.ofReal_lt_ofReal_iff hr₂_pos).mpr hr₀_lt_r₂)
  refine ⟨min (K₀ - K₂) (K₁ - K₀), lt_min (sub_pos.mpr hK₂_lt_K₀) (sub_pos.mpr hK₀_lt_K₁),
    fun {K} hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hdist ⊢
  have hK_gt_K₂ : K₂ < K := by linarith [min_le_left (K₀ - K₂) (K₁ - K₀)]
  have hK_lt_K₁ : K < K₁ := by linarith [min_le_right (K₀ - K₂) (K₁ - K₀)]
  have hK_pos : 0 < K := hK₂_pos.trans hK_gt_K₂
  have htop_K := invTotalMarginal_ne_top hπ hd hd_meas hK_pos
  have hinv₁ := invTotalMarginal_eq_ofReal_of_totalInvMarginal_eq hπ hd hd_meas
    (hK₀.trans hK₀_lt_K₁) hr₁_pos rfl
  have hinv₂ := invTotalMarginal_eq_ofReal_of_totalInvMarginal_eq hπ hd hd_meas hK₂_pos hr₂_pos rfl
  have hr₁_lt_K : r₁ < (invTotalMarginal μ s π d K).toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal hr₁_pos.le htop_K).mp (hinv₁ ▸
      strictAntiOn_invTotalMarginal hπ hd hd_meas hK_pos.le (hK₀.trans hK₀_lt_K₁).le hK_lt_K₁)
  have hK_lt_r₂ : (invTotalMarginal μ s π d K).toReal < r₂ :=
    (ENNReal.lt_ofReal_iff_toReal_lt htop_K).mp (hinv₂ ▸
      strictAntiOn_invTotalMarginal hπ hd hd_meas hK₂_pos.le hK_pos.le hK_gt_K₂)
  exact ⟨by linarith [le_max_right (r₀ / 2) (r₀ - ε / 2)], by linarith⟩

/-- Continuity of `invTotalMarginal μ s π d : ℝ → ℝ≥0∞` on `(0, ∞)`. -/
theorem continuousOn_invTotalMarginal (hπ : IsTargetDensityOn μ s π)
    (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s)) :
    ContinuousOn (invTotalMarginal μ s π d) (Ioi 0) :=
  (ENNReal.continuous_ofReal.comp_continuousOn
    (continuousOn_toReal_invTotalMarginal hπ hd hd_meas)).congr
    fun _ hK ↦ (ofReal_toReal_invTotalMarginal hπ hd hd_meas hK).symm

end TotalInvMarginal

/-! ### Canonical water-filling plan, uniform optimality, and asymptotics -/

section WaterFillingPlan

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X} {π : X → ℝ} {d : X → ℝ → ℝ}

/-- Stone's canonical water-filling cumulative search plan
`φ*(x, t) = invMarginalReturn s π d x (invTotalMarginal μ s π d (E t))`. -/
@[expose] noncomputable def waterFillingPlan (μ : Measure X) (s : Set X) (π : X → ℝ) (d : X → ℝ → ℝ)
    (E : ℝ → ℝ) (x : X) (t : ℝ) : ℝ :=
  invMarginalReturn s π d x (invTotalMarginal μ s π d (E t))

/-- Definitional unfolding of `waterFillingPlan`. -/
theorem waterFillingPlan_def (μ : Measure X) (s : Set X) (π : X → ℝ) (d : X → ℝ → ℝ)
    (E : ℝ → ℝ) (x : X) (t : ℝ) :
    waterFillingPlan μ s π d E x t =
      invMarginalReturn s π d x (invTotalMarginal μ s π d (E t)) := by rfl

@[simp, grind =] lemma waterFillingPlan_of_notMem (μ : Measure X) {s : Set X} (π : X → ℝ)
    (d : X → ℝ → ℝ) (E : ℝ → ℝ) {x : X} (hx : x ∉ s) (t : ℝ) :
    waterFillingPlan μ s π d E x t = 0 := by
  simp [waterFillingPlan, hx]

@[simp, grind =] lemma waterFillingPlan_of_effort_zero (μ : Measure X) (s : Set X) (π : X → ℝ)
    (d : X → ℝ → ℝ) {E : ℝ → ℝ} (x : X) {t : ℝ} (hEt : E t = 0) :
    waterFillingPlan μ s π d E x t = 0 := by simp [waterFillingPlan, hEt]

/-- At every time `t : ℝ`, `x ↦ waterFillingPlan μ s π d E x t` is a valid search allocation on
`(μ, s)`. -/
theorem isAllocationOn_waterFillingPlan (hπ : IsTargetDensityOn μ s π)
    (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s))
    (E : ℝ → ℝ) (t : ℝ) : IsAllocationOn μ s (fun x ↦ waterFillingPlan μ s π d E x t) :=
  isAllocationOn_invMarginalReturn hπ hd hd_meas (invTotalMarginal_pos hπ hd hd_meas (E t))

/-- Budget exhaustion `effortCost μ s (fun x ↦ waterFillingPlan μ s π d E x t) = E t` whenever
`0 ≤ E t`. -/
theorem effortCost_waterFillingPlan (hπ : IsTargetDensityOn μ s π) (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s))
    {E : ℝ → ℝ} {t : ℝ} (hEt : 0 ≤ E t) :
    effortCost μ s (fun x ↦ waterFillingPlan μ s π d E x t) = E t :=
  totalInvMarginal_invTotalMarginal hπ hd hd_meas hEt

/-- Membership `InPlanClass μ s E (waterFillingPlan μ s π d E)` for any nonnegative, monotone
cumulative effort schedule `E` on `[0, ∞)`. -/
theorem inPlanClass_waterFillingPlan (hπ : IsTargetDensityOn μ s π) (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s))
    {E : ℝ → ℝ} (hE_nonneg : ∀ t ≥ 0, 0 ≤ E t) (hE_mono : MonotoneOn E (Ici 0)) :
    InPlanClass μ s E (waterFillingPlan μ s π d E) :=
  ⟨⟨fun t _ ↦ isAllocationOn_waterFillingPlan hπ hd hd_meas E t, fun x _ t₁ ht₁ t₂ ht₂ hle ↦
      antitoneOn_invMarginalReturn hd x (invTotalMarginal_pos hπ hd hd_meas (E t₂))
        (invTotalMarginal_pos hπ hd hd_meas (E t₁))
        (antitoneOn_invTotalMarginal hπ hd hd_meas (hE_nonneg t₁ ht₁) (hE_nonneg t₂ ht₂)
          (hE_mono ht₁ ht₂ hle))⟩,
    fun t ht ↦ effortCost_waterFillingPlan hπ hd hd_meas (hE_nonneg t ht)⟩

/-- Convenience wrapper for `InPlanClass` under `IsEffortSchedule E`. -/
theorem IsEffortSchedule.inPlanClass_waterFillingPlan (hπ : IsTargetDensityOn μ s π)
    (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s))
    {E : ℝ → ℝ} (hE : IsEffortSchedule E) :
    InPlanClass μ s E (waterFillingPlan μ s π d E) :=
  Optimization.OptimalSearch.inPlanClass_waterFillingPlan hπ hd hd_meas
    (isEffortSchedule_iff.mp hE).1 (isEffortSchedule_iff.mp hE).2.1

omit [MeasurableSpace X] in
private lemma lagrangian_discrepancy_pos_of_ne (hd : IsRegularDetectionOn s d) {x : X}
    (hx : x ∈ s) (hπ_nn : 0 ≤ π x) {lam : ℝ≥0∞} (hlam0 : 0 < lam) (hlam_top : lam ≠ ⊤)
    {y : ℝ} (hy : 0 ≤ y) (hne : y ≠ invMarginalReturn s π d x lam) :
    0 < (d x (invMarginalReturn s π d x lam) * π x - lam.toReal * invMarginalReturn s π d x lam) -
      (d x y * π x - lam.toReal * y) := by
  let yStar := invMarginalReturn s π d x lam
  change 0 < (d x yStar * π x - lam.toReal * yStar) - (d x y * π x - lam.toReal * y)
  have hyStar0 : 0 ≤ yStar := invMarginalReturn_nonneg s π d x lam
  have hr0 : 0 < lam.toReal := ENNReal.toReal_pos hlam0.ne' hlam_top
  by_cases hπx : 0 < π x
  · have hmul := mul_lt_mul_of_pos_right (hd.sub_lt_detectionDeriv_mul hx hy hyStar0 hne) hπx
    have hq_eq : detectionDeriv d x yStar * (y - yStar) * π x =
        marginalReturn s π d x yStar * (y - yStar) := by rw [marginalReturn_of_mem hx]; ring
    rw [sub_mul, hq_eq] at hmul
    by_cases hlt : lam.toReal < marginalReturn s π d x 0
    · have heq := marginalReturn_invMarginalReturn hd hx hlam0 hlam_top hlt.le
      rw [show invMarginalReturn s π d x lam = yStar from rfl] at heq; rw [heq] at hmul; linarith
    · push Not at hlt
      have hyStar_zero : yStar = 0 := (invMarginalReturn_eq_zero_iff hd x hlam0).mpr
        ((ENNReal.ofReal_le_iff_le_toReal hlam_top).mpr hlt)
      rw [hyStar_zero] at hmul ⊢
      linarith [mul_le_mul_of_nonneg_right hlt hy]
  · have hπ0 : π x = 0 := le_antisymm (not_lt.mp hπx) hπ_nn
    have hyStar_zero : yStar = 0 := (invMarginalReturn_eq_zero_iff hd x hlam0).mpr
      (by simp [marginalReturn_eq_zero_of_pi_eq_zero hπ0 0])
    rw [hπ0, hyStar_zero]
    linarith [mul_pos hr0 (lt_of_le_of_ne hy (hyStar_zero ▸ hne.symm))]

omit [MeasurableSpace X] in
private lemma lagrangian_discrepancy_nonneg (hd : IsRegularDetectionOn s d) {x : X}
    (hx : x ∈ s) (hπ_nn : 0 ≤ π x) {lam : ℝ≥0∞} (hlam0 : 0 < lam) (hlam_top : lam ≠ ⊤)
    {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ (d x (invMarginalReturn s π d x lam) * π x - lam.toReal * invMarginalReturn s π d x lam) -
      (d x y * π x - lam.toReal * y) := by
  rcases eq_or_ne y (invMarginalReturn s π d x lam) with rfl | hne
  · simp
  · exact (lagrangian_discrepancy_pos_of_ne hd hx hπ_nn hlam0 hlam_top hy hne).le

omit [MeasurableSpace X] in
/-- Pointwise Lagrangian optimality inequality: for `x ∈ s`, `0 ≤ π x`, `0 < lam < ⊤`, and
`y ≥ 0`, `y⋆ = invMarginalReturn s π d x lam` maximizes `d x y * π x - lam.toReal * y`. -/
theorem lagrangian_le_invMarginalReturn (hd : IsRegularDetectionOn s d) {x : X} (hx : x ∈ s)
    (hπ_nn : 0 ≤ π x) {lam : ℝ≥0∞} (hlam0 : 0 < lam) (hlam_top : lam ≠ ⊤) {y : ℝ}
    (hy : 0 ≤ y) :
    d x y * π x - lam.toReal * y ≤
      d x (invMarginalReturn s π d x lam) * π x -
        lam.toReal * invMarginalReturn s π d x lam :=
  sub_nonneg.mp (lagrangian_discrepancy_nonneg hd hx hπ_nn hlam0 hlam_top hy)

private lemma subjectiveDetectionProb_waterFillingPlan_sub (hπ : IsTargetDensityOn μ s π)
    (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s))
    {E : ℝ → ℝ} {t : ℝ} (hpos : 0 < E t) {f : X → ℝ} (hf : IsAllocationOn μ s f) :
    ∃ Δ : X → ℝ, (∀ x, 0 ≤ Δ x) ∧ Integrable Δ (μ.restrict s) ∧
      (∀ x, Δ x = 0 ↔ f x = waterFillingPlan μ s π d E x t) ∧
      subjectiveDetectionProb μ s π d (fun x ↦ waterFillingPlan μ s π d E x t) -
        subjectiveDetectionProb μ s π d f = (∫ x in s, Δ x ∂μ) +
          (invTotalMarginal μ s π d (E t)).toReal * (E t - effortCost μ s f) := by
  have hd_rcont : ∀ x ∈ s, ∀ y ≥ 0, ContinuousWithinAt (d x) (Ici y) y := fun x hx y hy ↦
    ((hd.continuousOn hx) y hy).mono (Ici_subset_Ici.mpr hy)
  let fStar : X → ℝ := fun x ↦ waterFillingPlan μ s π d E x t
  have hfStar := isAllocationOn_waterFillingPlan hπ hd hd_meas E t
  let r := (invTotalMarginal μ s π d (E t)).toReal
  have hlam0 := invTotalMarginal_pos hπ hd hd_meas (E t)
  have hlam_top := invTotalMarginal_ne_top hπ hd hd_meas hpos
  have hint_f := integrableOn_detection_comp_mul hπ hd.1 hd_rcont hd_meas hf
  have hint_star := integrableOn_detection_comp_mul hπ hd.1 hd_rcont hd_meas hfStar
  let Δ : X → ℝ := fun x ↦ (d x (fStar x) * π x - r * fStar x) - (d x (f x) * π x - r * f x)
  have hΔ_nonneg : ∀ x, 0 ≤ Δ x := fun x ↦ by
    by_cases hxs : x ∈ s
    · exact lagrangian_discrepancy_nonneg hd hxs (hπ.1 x hxs) hlam0 hlam_top (hf.nonneg x)
    · simp [Δ, fStar, hxs, hf.2.1 x hxs, hπ.2.1 x hxs]
  have hΔ_int : Integrable Δ (μ.restrict s) :=
    (hint_star.sub (hfStar.2.2.const_mul r)).sub (hint_f.sub (hf.2.2.const_mul r))
  have hΔ_zero : ∀ x, Δ x = 0 ↔ f x = fStar x := fun x ↦ by
    by_cases hxs : x ∈ s
    · refine ⟨fun hx0 ↦ ?_, fun heq ↦ by simp [Δ, heq]⟩
      by_contra hne
      exact (lagrangian_discrepancy_pos_of_ne hd hxs (hπ.1 x hxs) hlam0 hlam_top (hf.nonneg x)
        hne).ne' hx0
    · simp [Δ, fStar, hxs, hf.2.1 x hxs, hπ.2.1 x hxs]
  refine ⟨Δ, hΔ_nonneg, hΔ_int, hΔ_zero, ?_⟩
  have hcost_star : ∫ x in s, fStar x ∂μ = E t := effortCost_waterFillingPlan hπ hd hd_meas hpos.le
  change subjectiveDetectionProb μ s π d fStar - subjectiveDetectionProb μ s π d f =
    (∫ x in s, Δ x ∂μ) + r * (E t - effortCost μ s f)
  have hint_lin : Integrable (fun x ↦ r * (fStar x - f x)) (μ.restrict s) :=
    (hfStar.2.2.sub hf.2.2).const_mul r
  rw [subjectiveDetectionProb_def, subjectiveDetectionProb_def, effortCost_def,
    ← integral_sub hint_star hint_f, ← hcost_star, ← integral_sub hfStar.2.2 hf.2.2,
    ← integral_const_mul, ← integral_add hΔ_int hint_lin]
  congr 1 with x; dsimp [Δ, r]; ring

/-- Static water-filling optimality: for any nonnegative effort budget `0 ≤ E t` and any
allocation `f` with `effortCost μ s f ≤ E t`,
`subjectiveDetectionProb μ s π d f ≤ subjectiveDetectionProb μ s π d (waterFillingPlan · t)`. -/
theorem subjectiveDetectionProb_le_waterFillingPlan (hπ : IsTargetDensityOn μ s π)
    (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s))
    {E : ℝ → ℝ} {t : ℝ} (hEt : 0 ≤ E t) {f : X → ℝ} (hf : IsAllocationOn μ s f)
    (hcost : effortCost μ s f ≤ E t) :
    subjectiveDetectionProb μ s π d f ≤
      subjectiveDetectionProb μ s π d (fun x ↦ waterFillingPlan μ s π d E x t) := by
  rcases hEt.eq_or_lt with h0 | hpos
  · have hf_ae0 : f =ᵐ[μ.restrict s] 0 :=
      (integral_eq_zero_iff_of_nonneg hf.nonneg hf.2.2).mp
        (le_antisymm (hcost.trans_eq h0.symm) (effortCost_nonneg hf))
    have hzero : (fun x ↦ d x (f x) * π x) =ᵐ[μ.restrict s] 0 := by
      filter_upwards [hf_ae0] with x hx0
      by_cases hxs : x ∈ s
      · simp [hx0, hd.1.2 x hxs]
      · simp [hπ.2.1 x hxs]
    rw [show subjectiveDetectionProb μ s π d f = 0 from by
      rw [subjectiveDetectionProb_def, integral_congr_ae hzero, Pi.zero_def, integral_zero]]
    exact subjectiveDetectionProb_nonneg hπ hd.1
      (isAllocationOn_waterFillingPlan hπ hd hd_meas E t).1
  · obtain ⟨Δ, hΔ_nonneg, _, _, hdiff⟩ :=
      subjectiveDetectionProb_waterFillingPlan_sub hπ hd hd_meas hpos hf
    have h1 : 0 ≤ ∫ x in s, Δ x ∂μ := integral_nonneg hΔ_nonneg
    have h2 : 0 ≤ (invTotalMarginal μ s π d (E t)).toReal * (E t - effortCost μ s f) :=
      mul_nonneg (pos_toReal_invTotalMarginal hπ hd hd_meas hpos).le (sub_nonneg.mpr hcost)
    linarith

/-- Koopman–Stone uniform optimality: Stone's canonical water-filling plan `waterFillingPlan` is
uniformly optimal across `InPlanClass μ s E`. -/
theorem isUniformlyOptimalPlan_waterFillingPlan (hπ : IsTargetDensityOn μ s π)
    (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s))
    {E : ℝ → ℝ} (hE_nonneg : ∀ t ≥ 0, 0 ≤ E t) (hE_mono : MonotoneOn E (Ici 0)) :
    IsUniformlyOptimalPlan μ s π d E (waterFillingPlan μ s π d E) :=
  ⟨inPlanClass_waterFillingPlan hπ hd hd_meas hE_nonneg hE_mono, fun _ hφ t ht ↦
    subjectiveDetectionProb_le_waterFillingPlan hπ hd hd_meas (hE_nonneg t ht)
      ((inPlanClass_iff.mp hφ).1.1 t ht) ((inPlanClass_iff.mp hφ).2 t ht).le⟩

/-- Strict almost-everywhere uniqueness of the water-filling allocation at budget `E t ≥ 0`. -/
theorem subjectiveDetectionProb_eq_waterFillingPlan_iff (hπ : IsTargetDensityOn μ s π)
    (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s))
    {E : ℝ → ℝ} {t : ℝ} (hEt : 0 ≤ E t) {f : X → ℝ} (hf : IsAllocationOn μ s f)
    (hcost : effortCost μ s f ≤ E t) :
    subjectiveDetectionProb μ s π d f =
      subjectiveDetectionProb μ s π d (fun x ↦ waterFillingPlan μ s π d E x t) ↔
      f =ᵐ[μ.restrict s] fun x ↦ waterFillingPlan μ s π d E x t := by
  constructor
  · intro heq_prob
    rcases hEt.eq_or_lt with h0 | hpos
    · have hf_ae0 : f =ᵐ[μ.restrict s] 0 :=
        (integral_eq_zero_iff_of_nonneg hf.nonneg hf.2.2).mp
          (le_antisymm (hcost.trans_eq h0.symm) (effortCost_nonneg hf))
      filter_upwards [hf_ae0] with x hx0
      simp [hx0, waterFillingPlan_of_effort_zero μ s π d x h0.symm]
    · obtain ⟨Δ, hΔ_nonneg, hΔ_int, hΔ_zero, hdiff⟩ :=
        subjectiveDetectionProb_waterFillingPlan_sub hπ hd hd_meas hpos hf
      have h1 : 0 ≤ ∫ x in s, Δ x ∂μ := integral_nonneg hΔ_nonneg
      have h2 : 0 ≤ (invTotalMarginal μ s π d (E t)).toReal * (E t - effortCost μ s f) :=
        mul_nonneg (pos_toReal_invTotalMarginal hπ hd hd_meas hpos).le (sub_nonneg.mpr hcost)
      have hΔ_ae0 : Δ =ᵐ[μ.restrict s] 0 :=
        (integral_eq_zero_iff_of_nonneg hΔ_nonneg hΔ_int).mp (by linarith)
      filter_upwards [hΔ_ae0] with x hx0 using (hΔ_zero x).mp hx0
  · intro hae
    rw [subjectiveDetectionProb_def, subjectiveDetectionProb_def]
    exact integral_congr_ae (hae.mono fun x hx ↦ by dsimp at hx ⊢; rw [hx])

/-- Strict suboptimality of any allocation `f` with `effortCost μ s f ≤ E t` that differs from
`waterFillingPlan μ s π d E · t` on a subset of positive `μ.restrict s`-measure. -/
theorem subjectiveDetectionProb_lt_waterFillingPlan (hπ : IsTargetDensityOn μ s π)
    (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s))
    {E : ℝ → ℝ} {t : ℝ} (hEt : 0 ≤ E t) {f : X → ℝ} (hf : IsAllocationOn μ s f)
    (hcost : effortCost μ s f ≤ E t)
    (hne : ¬ (f =ᵐ[μ.restrict s] fun x ↦ waterFillingPlan μ s π d E x t)) :
    subjectiveDetectionProb μ s π d f <
      subjectiveDetectionProb μ s π d (fun x ↦ waterFillingPlan μ s π d E x t) :=
  lt_of_le_of_ne (subjectiveDetectionProb_le_waterFillingPlan hπ hd hd_meas hEt hf hcost)
    fun heq ↦ hne ((subjectiveDetectionProb_eq_waterFillingPlan_iff hπ hd hd_meas hEt hf hcost).mp
      heq)

end WaterFillingPlan

/-! ### Searched region and Bayesian posterior densities -/

section SearchedRegionAndPosterior

variable {X : Type*} [MeasurableSpace X]

/-- Searched region by horizon `T`: `{x ∈ s | invTotalMarginal μ s π d (E T) ≤ q_x(0)}`. -/
def searchedRegion (μ : Measure X) (s : Set X) (π : X → ℝ) (d : X → ℝ → ℝ)
    (E : ℝ → ℝ) (T : ℝ) : Set X :=
  {x ∈ s | invTotalMarginal μ s π d (E T) ≤ ENNReal.ofReal (marginalReturn s π d x 0)}

/-- Definitional unfolding of `searchedRegion`. -/
theorem searchedRegion_def (μ : Measure X) (s : Set X) (π : X → ℝ) (d : X → ℝ → ℝ)
    (E : ℝ → ℝ) (T : ℝ) : searchedRegion μ s π d E T =
      {x ∈ s | invTotalMarginal μ s π d (E T) ≤ ENNReal.ofReal (marginalReturn s π d x 0)} := by
  rfl

/-- Membership characterization for `searchedRegion`. -/
@[simp, grind =] theorem mem_searchedRegion_iff {μ : Measure X} {s : Set X} {π : X → ℝ}
    {d : X → ℝ → ℝ} {E : ℝ → ℝ} {T : ℝ} {x : X} : x ∈ searchedRegion μ s π d E T ↔
      x ∈ s ∧ invTotalMarginal μ s π d (E T) ≤ ENNReal.ofReal (marginalReturn s π d x 0) := by
  exact Iff.rfl

/-- The searched region by horizon `T` is a subset of `s`. -/
theorem searchedRegion_subset (μ : Measure X) (s : Set X) (π : X → ℝ) (d : X → ℝ → ℝ)
    (E : ℝ → ℝ) (T : ℝ) : searchedRegion μ s π d E T ⊆ s := fun _ hx ↦ hx.1

/-- Measurability of `searchedRegion` when `s`, `π`, and
`s.indicator (fun x ↦ detectionDeriv d x 0)` are measurable. -/
theorem measurableSet_searchedRegion {μ : Measure X} {s : Set X} (hs : MeasurableSet s)
    {π : X → ℝ} (hπ : Measurable π) {d : X → ℝ → ℝ}
    (hd0 : Measurable (s.indicator fun x ↦ detectionDeriv d x 0)) (E : ℝ → ℝ) (T : ℝ) :
    MeasurableSet (searchedRegion μ s π d E T) := by
  have heq : searchedRegion μ s π d E T = s ∩ {x : X | invTotalMarginal μ s π d (E T) ≤
      ENNReal.ofReal (π x * s.indicator (fun x ↦ detectionDeriv d x 0) x)} := by
    ext x; by_cases hx : x ∈ s <;> simp [hx]
  exact heq ▸ hs.inter (measurableSet_le measurable_const (ENNReal.measurable_ofReal.comp
    (hπ.mul hd0)))

/-- Strict positivity `0 < posteriorDenom μ s π d (waterFillingPlan μ s π d E) T` under
non-detection at any horizon `T`. -/
theorem posteriorDenom_waterFillingPlan_pos {μ : Measure X} {s : Set X} {π : X → ℝ}
    {d : X → ℝ → ℝ} (hπ : IsTargetDensityOn μ s π) (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s))
    (E : ℝ → ℝ) (T : ℝ) :
    0 < posteriorDenom μ s π d (waterFillingPlan μ s π d E) T := by
  have hd_rcont : ∀ x ∈ s, ∀ y ≥ 0, ContinuousWithinAt (d x) (Ici y) y := fun x hx y hy ↦
    ((hd.continuousOn hx) y hy).mono (Ici_subset_Ici.mpr hy)
  have halloc := isAllocationOn_waterFillingPlan hπ hd hd_meas E T
  let g : X → ℝ := fun x ↦ (1 - d x (waterFillingPlan μ s π d E x T)) * π x
  have hg_int : Integrable g (μ.restrict s) :=
    (hπ.integrable_restrict.sub (integrableOn_detection_comp_mul hπ hd.1 hd_rcont hd_meas
      halloc)).congr (Eventually.of_forall fun x ↦ by dsimp [g]; ring)
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by
    by_cases hx : x ∈ s
    · exact mul_nonneg (sub_nonneg.mpr (hd.1.1 x hx _ (halloc.nonneg x)).2) (hπ.1 x hx)
    · simp [g, hπ.2.1 x hx]
  rw [posteriorDenom_def, integral_pos_iff_support_of_nonneg hg_nn hg_int]
  refine hπ.measure_restrict_pos_of_pos.trans_le (measure_mono fun x hπx ↦ ?_)
  have hx : x ∈ s := by by_contra hxs; exact hπx.ne' (hπ.2.1 x hxs)
  exact (mul_pos (sub_pos.mpr (hd.lt_one hx (halloc.nonneg x))) hπx).ne'

/-- Outside `searchedRegion μ s π d E T`, `waterFillingPlan` allocates zero effort and the
Bayesian posterior density reduces to `π x / Z_T`. -/
theorem posteriorDensity_waterFillingPlan_eq_on_compl {μ : Measure X} {s : Set X} {π : X → ℝ}
    {d : X → ℝ → ℝ} (hd : IsRegularDetectionOn s d) (E : ℝ → ℝ) (T : ℝ) {x : X}
    (hx : x ∈ s \ searchedRegion μ s π d E T) :
    posteriorDensity μ s π d (waterFillingPlan μ s π d E) T x =
      π x / posteriorDenom μ s π d (waterFillingPlan μ s π d E) T := by
  have hlt : ENNReal.ofReal (marginalReturn s π d x 0) < invTotalMarginal μ s π d (E T) := by
    by_contra! hle; exact hx.2 ⟨hx.1, hle⟩
  have h0 : waterFillingPlan μ s π d E x T = 0 :=
    (invMarginalReturn_eq_zero_iff hd x (lt_of_le_of_lt bot_le hlt)).mpr hlt.le
  rw [posteriorDensity_apply, h0, hd.1.2 x hx.1, sub_zero, one_mul]

/-- For `(x, y) ↦ 1 - exp (-w x * y)`, the Bayesian posterior density at `x ∈ searchedRegion`
equals `((invTotalMarginal ... (E T)).toReal / w x) / Z_T`. -/
theorem posteriorDensity_waterFillingPlan_eq_on_searched_one_sub_exp_mul {μ : Measure X}
    {s : Set X} {π w : X → ℝ} (hπ : IsTargetDensityOn μ s π) (hw : ∀ x ∈ s, 0 < w x)
    (hw_meas : AEStronglyMeasurable w (μ.restrict s)) {E : ℝ → ℝ} {T : ℝ} {x : X}
    (hx : x ∈ searchedRegion μ s π (fun x y ↦ 1 - Real.exp (-w x * y)) E T) :
    posteriorDensity μ s π (fun x y ↦ 1 - Real.exp (-w x * y))
        (waterFillingPlan μ s π (fun x y ↦ 1 - Real.exp (-w x * y)) E) T x =
      ((invTotalMarginal μ s π (fun x y ↦ 1 - Real.exp (-w x * y)) (E T)).toReal / w x) /
        posteriorDenom μ s π (fun x y ↦ 1 - Real.exp (-w x * y))
          (waterFillingPlan μ s π (fun x y ↦ 1 - Real.exp (-w x * y)) E) T := by
  let dExp : X → ℝ → ℝ := fun z y ↦ 1 - Real.exp (-w z * y)
  have hd := isRegularDetectionOn_one_sub_exp_mul s hw
  have hlam0 := invTotalMarginal_pos hπ hd (aestronglyMeasurable_one_sub_exp_mul hπ hw_meas) (E T)
  have hlam_top : invTotalMarginal μ s π dExp (E T) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx.2
  let r := (invTotalMarginal μ s π dExp (E T)).toReal
  have hr0 : 0 < r := ENNReal.toReal_pos hlam0.ne' hlam_top
  have hmr0 : marginalReturn s π dExp x 0 = w x * π x := by
    rw [marginalReturn_of_mem hx.1, detectionDeriv_one_sub_exp_mul w x le_rfl]; simp [mul_comm]
  have hle : r ≤ w x * π x := (ENNReal.le_ofReal_iff_toReal_le hlam_top
    (mul_nonneg (hw x hx.1).le (hπ.1 x hx.1))).mp (hmr0 ▸ hx.2)
  have hπx : 0 < π x := pos_of_mul_pos_right (hr0.trans_le hle) (hw x hx.1).le
  have hwx_pos : 0 < w x := hw x hx.1
  rw [posteriorDensity_apply, waterFillingPlan_def]
  conv_lhs => rw [← ENNReal.ofReal_toReal hlam_top]
  rw [invMarginalReturn_one_sub_exp_mul hx.1 hπx.le hwx_pos hr0]; simp only [hle, ↓reduceIte]
  rw [show -w x * ((-Real.log r + Real.log (w x * π x)) / w x) = Real.log (r / (w x * π x)) from
    by rw [Real.log_div hr0.ne' (mul_pos hwx_pos hπx).ne']; field_simp [hwx_pos.ne']; ring,
    Real.exp_log (div_pos hr0 (mul_pos hwx_pos hπx))]
  rw [show (1 - (1 - r / (w x * π x))) * π x = r / w x from by
    field_simp [hwx_pos.ne', hπx.ne']; ring]

/-- For homogeneous Koopman exponential detection `(x, y) ↦ 1 - exp (-c * y)` (`c > 0`), the
Bayesian posterior density is spatially constant across `searchedRegion`, equal to
`((invTotalMarginal ... (E T)).toReal / c) / Z_T`. -/
theorem posteriorDensity_waterFillingPlan_eq_on_searched_one_sub_exp {μ : Measure X} {s : Set X}
    {π : X → ℝ} (hπ : IsTargetDensityOn μ s π) {c : ℝ} (hc : 0 < c) {E : ℝ → ℝ} {T : ℝ}
    {x : X} (hx : x ∈ searchedRegion μ s π (fun _ y ↦ 1 - Real.exp (-c * y)) E T) :
    posteriorDensity μ s π (fun _ y ↦ 1 - Real.exp (-c * y))
        (waterFillingPlan μ s π (fun _ y ↦ 1 - Real.exp (-c * y)) E) T x =
      ((invTotalMarginal μ s π (fun _ y ↦ 1 - Real.exp (-c * y)) (E T)).toReal / c) /
        posteriorDenom μ s π (fun _ y ↦ 1 - Real.exp (-c * y))
          (waterFillingPlan μ s π (fun _ y ↦ 1 - Real.exp (-c * y)) E) T :=
  posteriorDensity_waterFillingPlan_eq_on_searched_one_sub_exp_mul hπ (fun _ _ ↦ hc)
    aestronglyMeasurable_const hx

end SearchedRegionAndPosterior

end Optimization.OptimalSearch
