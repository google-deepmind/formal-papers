module

public import PaperLib.Statistics.MultipleTesting.BenjaminiHochberg
public import Mathlib.Probability.Distributions.Binomial

import Mathlib.MeasureTheory.Function.Floor

/-!
# Positive Regression Dependence on a Subset (PRDS) and Step-Up Inverse-Moment Bounds

Reusable multiple testing theory extending `PaperLib.Statistics.MultipleTesting.StepUp`
and `PaperLib.Statistics.MultipleTesting.BenjaminiHochberg` with Blanchard--Roquain
inverse-expectation bounds, exact binomial inverse moments, step-up majorization stability, and
Benjamini--Yekutieli FDR control under Positive Regression Dependence on a Subset (`PRDS`):

1. **Blanchard--Roquain super-uniform inverse-expectation lemmas**: both the deterministic
   antitone-function bound (`Statistics.integrable_inv_of_superUniform_antitone`,
   `Statistics.integral_inv_le_of_superUniform_antitone`,
   `Statistics.integrable_inv_of_superUniform_antitoneOn`,
   `Statistics.integral_inv_le_of_superUniform_antitoneOn`, and sharpness counterexample
   `Statistics.exists_superUniform_monotone_integral_inv_gt`) and the conditional-monotonicity
   bound (`Statistics.integrable_inv_of_superUniform_cond_monotone`,
   `Statistics.integral_inv_le_of_superUniform_cond_monotone`,
   `Statistics.integrable_inv_of_superUniform_Icc_cond_monotone`,
   `Statistics.integral_inv_le_of_superUniform_Icc_cond_monotone`,
   `Statistics.integrable_inv_of_superUniform_Icc_cond_monotoneOn`,
   `Statistics.integral_inv_le_of_superUniform_Icc_cond_monotoneOn`, and sharpness counterexample
   `Statistics.exists_superUniform_not_le_one_cond_monotoneOn_Icc_integral_gt`).
2. **Benjamini--Krieger--Yekutieli exact binomial inverse-moment identity**:
   `Statistics.integral_binomial_inv_add_one`, `Statistics.integral_binomial_inv_add_one_le`,
   `ProbabilityTheory.HasLaw.integral_inv_add_one`, and
   `ProbabilityTheory.HasLaw.integral_inv_add_one_le`.
3. **Step-up and Benjamini--Hochberg majorization stability**:
   `Statistics.stepUpCount_eq_and_le_iff_of_majorized` and
   `Statistics.bhCount_eq_and_le_iff_of_majorized`.
4. **Positive Regression Dependence (`IsPRDSOn`) and Benjamini--Yekutieli FDR control**:
   `Statistics.IsPRDSOn`, `Statistics.isPRDSOn_def`, `Statistics.isPRDSOn_iff`,
   `Statistics.IsPRDSOn.mono`, `Statistics.IsPRDSOn.of_indepFun_monotone`,
   `Statistics.IsPRDSOn.monotoneOn_cond`, `Statistics.integral_bh_fdp_le_of_isPRDSOn`, and
   `Statistics.fdr_bhRejectionSet_le_of_isPRDSOn`.
5. **Correlated non-vacuity witness**: `Statistics.prdsComonotoneWitness_fdr_le`, exhibiting
   comonotonic uniform `[0, 1]` `p`-values on `Fin 2` that are dependent (`¬ IndepFun`) yet
   satisfy `IsPRDSOn` and Benjamini--Hochberg FDR control.

## Main declarations

- `Statistics.integrable_inv_of_superUniform_antitone`,
  `Statistics.integral_inv_le_of_superUniform_antitone`,
  `Statistics.integrable_inv_of_superUniform_antitoneOn`,
  `Statistics.integral_inv_le_of_superUniform_antitoneOn`,
  `Statistics.exists_superUniform_monotone_integral_inv_gt`.
- `Statistics.integrable_inv_of_superUniform_cond_monotone`,
  `Statistics.integral_inv_le_of_superUniform_cond_monotone`,
  `Statistics.integrable_inv_of_superUniform_Icc_cond_monotone`,
  `Statistics.integral_inv_le_of_superUniform_Icc_cond_monotone`,
  `Statistics.integrable_inv_of_superUniform_Icc_cond_monotoneOn`,
  `Statistics.integral_inv_le_of_superUniform_Icc_cond_monotoneOn`,
  `Statistics.exists_superUniform_not_le_one_cond_monotoneOn_Icc_integral_gt`.
- `Statistics.integral_binomial_inv_add_one`, `Statistics.integral_binomial_inv_add_one_le`,
  `ProbabilityTheory.HasLaw.integral_inv_add_one`,
  `ProbabilityTheory.HasLaw.integral_inv_add_one_le`.
- `Statistics.stepUpCount_eq_and_le_iff_of_majorized`,
  `Statistics.bhCount_eq_and_le_iff_of_majorized`.
- `Statistics.IsPRDSOn`, `Statistics.isPRDSOn_def`, `Statistics.isPRDSOn_iff`,
  `Statistics.IsPRDSOn.mono`, `Statistics.IsPRDSOn.of_indepFun_monotone`,
  `Statistics.IsPRDSOn.monotoneOn_cond`.
- `Statistics.integral_bh_fdp_le_of_isPRDSOn`, `Statistics.fdr_bhRejectionSet_le_of_isPRDSOn`,
  `Statistics.prdsComonotoneWitness_fdr_le`.

## References

* Ulysse Gazin, Ruth Heller, Ariane Marandon, Etienne Roquain, *Selecting informative conformal
  prediction sets with false coverage rate control*, arXiv:2403.12295 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set PaperLib.Statistics
open scoped ENNReal NNReal Finset unitInterval

namespace Statistics

/-! ### Blanchard--Roquain super-uniform inverse-expectation lemmas -/

section BlanchardRoquain

private theorem measureReal_le_of_superUniform {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {U : 𝒳 → ℝ}
    (hU : ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | U x ≤ u} ≤ u) {v : ℝ} (hv : 0 ≤ v) :
    μ.real {x | U x ≤ v} ≤ v := by
  by_cases hv1 : v ≤ 1
  · exact hU v ⟨hv, hv1⟩
  · exact (by simp : μ.real {x | U x ≤ v} ≤ 1).trans (le_of_not_ge hv1)

private theorem ae_pos_of_superUniform {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {U : 𝒳 → ℝ}
    (hU : ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | U x ≤ u} ≤ u) :
    ∀ᵐ x ∂μ, 0 < U x := by
  have h0 : μ.real {x | U x ≤ 0} = 0 :=
    le_antisymm (hU 0 ⟨le_rfl, zero_le_one⟩) MeasureTheory.measureReal_nonneg
  have hset : {x | ¬ 0 < U x} = {x | U x ≤ 0} := by ext x; simp [not_lt]
  rw [ae_iff, hset]
  exact (measureReal_eq_zero_iff).mp h0

private theorem integral_ite_const {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    {P : 𝒳 → Prop} [DecidablePred P] (hP : MeasurableSet {x | P x}) (c : ℝ) :
    ∫ x, (if P x then c else 0) ∂μ = μ.real {x | P x} * c := by
  rw [show (fun x ↦ if P x then c else 0) = {x | P x}.indicator (fun _ ↦ c) by
      ext x; simp [Set.indicator],
    integral_indicator hP, setIntegral_const, smul_eq_mul]

private theorem integrable_ite_const {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    [IsFiniteMeasure μ] {P : 𝒳 → Prop} [DecidablePred P] (hP : MeasurableSet {x | P x})
    (c : ℝ) :
    Integrable (fun x ↦ if P x then c else 0) μ := by
  rw [show (fun x ↦ if P x then c else 0) = {x | P x}.indicator (fun _ ↦ c) by
      ext x; simp [Set.indicator]]
  exact (integrable_const c).indicator hP

private noncomputable def extendAntitoneIci (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  g (max 0 u)

private theorem antitone_extendAntitoneIci {g : ℝ → ℝ} (hg : AntitoneOn g (Set.Ici 0)) :
    Antitone (extendAntitoneIci g) := fun u v huv ↦
  hg (le_max_left 0 u) (le_max_left 0 v) (max_le_max_left 0 huv)

private noncomputable def extendAntitoneIcc (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  g (max 0 (min u 1))

private theorem antitone_extendAntitoneIcc {g : ℝ → ℝ} (hg : AntitoneOn g (Set.Icc 0 1)) :
    Antitone (extendAntitoneIcc g) := fun u v huv ↦
  hg ⟨le_max_left 0 _, max_le zero_le_one (min_le_right u 1)⟩
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_right v 1)⟩
    (max_le_max_left 0 (min_le_min_right 1 huv))

private theorem inv_le_const_of_superUniform_antitone {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {U : 𝒳 → ℝ} (hU_meas : Measurable U)
    (hU_unif : ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | U x ≤ u} ≤ u)
    {g : ℝ → ℝ} (hg_anti : AntitoneOn g (Set.Ici 0)) (hg_pos : ∀ u ∈ Set.Ici (0 : ℝ), 0 < g u)
    {c : ℝ} (hc : 0 ≤ c) :
    let g' := extendAntitoneIci g
    let f : 𝒳 → ℝ := fun x ↦ if U x ≤ c * g' (U x) then (g' (U x))⁻¹ else 0
    Integrable f μ ∧ ∫ x, f x ∂μ ≤ c := by
  intro g' f
  have hg'_anti : Antitone g' := antitone_extendAntitoneIci hg_anti
  have hg'_meas : Measurable g' := hg'_anti.measurable
  have hg'_pos (u : ℝ) : 0 < g' u := hg_pos _ (le_max_left 0 u)
  have hf_meas : Measurable f :=
    Measurable.ite (measurableSet_le hU_meas (measurable_const.mul (hg'_meas.comp hU_meas)))
      ((hg'_meas.comp hU_meas).inv) measurable_const
  let S : Set ℝ := {u ∈ Set.Ioi (0 : ℝ) | u ≤ c * g' u}
  by_cases hS : S.Nonempty
  · have hbdd : BddAbove S := ⟨c * g' 0, fun u hu ↦
      hu.2.trans (mul_le_mul_of_nonneg_left (hg'_anti hu.1.le) hc)⟩
    set uStar : ℝ := sSup S
    rcases hS with ⟨u₀, hu₀⟩
    have huStar_pos : 0 < uStar := lt_of_lt_of_le hu₀.1 (le_csSup hbdd hu₀)
    have hbound (x : 𝒳) (hx : 0 < U x) : f x ≤ if U x ≤ uStar then c / uStar else 0 := by
      simp only [f]; split_ifs with hcond hu_le
      · have huStar_le : uStar ≤ c * g' (U x) := csSup_le ⟨u₀, hu₀⟩ fun w hw ↦ by
          rcases le_total w (U x) with hwu | huw
          · exact hwu.trans hcond
          · exact hw.2.trans (mul_le_mul_of_nonneg_left (hg'_anti huw) hc)
        rw [le_div_iff₀ huStar_pos]
        have := mul_le_mul_of_nonneg_left huStar_le (inv_nonneg.mpr (hg'_pos (U x)).le)
        rwa [mul_comm _ (c * g' (U x)), mul_assoc, mul_inv_cancel₀ (hg'_pos (U x)).ne',
          mul_one] at this
      · exact absurd (le_csSup hbdd ⟨hx, hcond⟩) hu_le
      · exact div_nonneg hc huStar_pos.le
      · exact le_rfl
    have hf_nonneg (x : 𝒳) : 0 ≤ f x := by
      simp only [f]; split_ifs <;> [exact inv_nonneg.mpr (hg'_pos _).le; exact le_rfl]
    have h_ae_pos := ae_pos_of_superUniform hU_unif
    have hf_int : Integrable f μ := by
      refine Integrable.of_bound hf_meas.aestronglyMeasurable (c / uStar) ?_
      filter_upwards [h_ae_pos] with x hx
      rw [Real.norm_of_nonneg (hf_nonneg x)]
      refine (hbound x hx).trans ?_
      split_ifs <;> [exact le_rfl; exact div_nonneg hc huStar_pos.le]
    have h_dom_int : Integrable (fun x ↦ if U x ≤ uStar then c / uStar else 0) μ :=
      integrable_ite_const (measurableSet_le hU_meas measurable_const) _
    have h_int_le : ∫ x, f x ∂μ ≤ c := by
      calc
        ∫ x, f x ∂μ
          ≤ ∫ x, (if U x ≤ uStar then c / uStar else 0) ∂μ :=
            integral_mono_ae hf_int h_dom_int (h_ae_pos.mono fun x hx ↦ hbound x hx)
        _ = μ.real {x | U x ≤ uStar} * (c / uStar) :=
            integral_ite_const (measurableSet_le hU_meas measurable_const) _
        _ ≤ uStar * (c / uStar) := mul_le_mul_of_nonneg_right
            (measureReal_le_of_superUniform hU_unif huStar_pos.le) (div_nonneg hc huStar_pos.le)
        _ = c := by field_simp [huStar_pos.ne']
    exact ⟨hf_int, h_int_le⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    have h_ae_zero : f =ᵐ[μ] (0 : 𝒳 → ℝ) := by
      filter_upwards [ae_pos_of_superUniform hU_unif] with x hx
      have hnot : ¬ U x ≤ c * g' (U x) := fun hle ↦ by
        have hmem : U x ∈ S := ⟨hx, hle⟩; rw [hS] at hmem; exact hmem
      simp [f, hnot]
    exact ⟨(integrable_zero 𝒳 ℝ μ).congr h_ae_zero.symm,
      ((integral_congr_ae h_ae_zero).trans (by simp)).trans_le hc⟩

/-- Blanchard--Roquain super-uniform inverse-expectation integrability on `[0, ∞)`: if `U` is
measurable and super-uniform on `[0, 1]` under a probability measure `μ`, `g` is positive and
antitone on `[0, ∞)`, and `0 ≤ c`, then `x ↦ if U x ≤ c * g (U x) then (g (U x))⁻¹ else 0` is
`μ`-integrable. -/
theorem integrable_inv_of_superUniform_antitone {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {U : 𝒳 → ℝ} (hU_meas : Measurable U)
    (hU_unif : ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | U x ≤ u} ≤ u)
    {g : ℝ → ℝ} (hg_anti : AntitoneOn g (Set.Ici 0)) (hg_pos : ∀ u ∈ Set.Ici (0 : ℝ), 0 < g u)
    {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun x ↦ if U x ≤ c * g (U x) then (g (U x))⁻¹ else 0) μ := by
  refine (inv_le_const_of_superUniform_antitone hU_meas hU_unif hg_anti hg_pos hc).1.congr ?_
  filter_upwards [ae_pos_of_superUniform hU_unif] with x hx
  simp [extendAntitoneIci, max_eq_right hx.le]

/-- Blanchard--Roquain super-uniform inverse-expectation bound on `[0, ∞)`: under the hypotheses
of `integrable_inv_of_superUniform_antitone`, the inverse-expectation integral is at most `c`. -/
theorem integral_inv_le_of_superUniform_antitone {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {U : 𝒳 → ℝ} (hU_meas : Measurable U)
    (hU_unif : ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | U x ≤ u} ≤ u)
    {g : ℝ → ℝ} (hg_anti : AntitoneOn g (Set.Ici 0)) (hg_pos : ∀ u ∈ Set.Ici (0 : ℝ), 0 < g u)
    {c : ℝ} (hc : 0 ≤ c) :
    ∫ x, (if U x ≤ c * g (U x) then (g (U x))⁻¹ else 0) ∂μ ≤ c := by
  refine (integral_congr_ae ?_).trans_le
    (inv_le_const_of_superUniform_antitone hU_meas hU_unif hg_anti hg_pos hc).2
  filter_upwards [ae_pos_of_superUniform hU_unif] with x hx
  simp [extendAntitoneIci, max_eq_right hx.le]

private theorem inv_le_const_of_superUniform_antitoneOn {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {U : 𝒳 → ℝ} (hU_meas : Measurable U)
    (hU_le : ∀ᵐ x ∂μ, U x ≤ 1)
    (hU_unif : ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | U x ≤ u} ≤ u)
    {g : ℝ → ℝ} (hg_anti : AntitoneOn g (Set.Icc 0 1)) (hg_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u)
    {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun x ↦ if U x ≤ c * g (U x) then (g (U x))⁻¹ else 0) μ ∧
      ∫ x, (if U x ≤ c * g (U x) then (g (U x))⁻¹ else 0) ∂μ ≤ c := by
  let g' := extendAntitoneIcc g
  have hg'_anti : AntitoneOn g' (Set.Ici 0) := (antitone_extendAntitoneIcc hg_anti).antitoneOn _
  have hg'_pos : ∀ u ∈ Set.Ici (0 : ℝ), 0 < g' u := fun u _ ↦
    hg_pos _ ⟨le_max_left 0 _, max_le zero_le_one (min_le_right u 1)⟩
  have h_ae : (fun x ↦ if U x ≤ c * g' (U x) then (g' (U x))⁻¹ else 0) =ᵐ[μ]
      (fun x ↦ if U x ≤ c * g (U x) then (g (U x))⁻¹ else 0) := by
    filter_upwards [ae_pos_of_superUniform hU_unif, hU_le] with x hx0 hx1
    simp [g', extendAntitoneIcc, min_eq_left hx1, max_eq_right hx0.le]
  exact ⟨(integrable_inv_of_superUniform_antitone hU_meas hU_unif hg'_anti hg'_pos hc).congr h_ae,
    (integral_congr_ae h_ae.symm).trans_le
      (integral_inv_le_of_superUniform_antitone hU_meas hU_unif hg'_anti hg'_pos hc)⟩

/-- Blanchard--Roquain super-uniform inverse-expectation integrability on `[0, 1]`: if `U` is
measurable, `U ≤ 1` `μ`-a.e., `U` is super-uniform on `[0, 1]`, `g` is positive and antitone on
`[0, 1]`, and `0 ≤ c`, then `x ↦ if U x ≤ c * g (U x) then (g (U x))⁻¹ else 0` is `μ`-integrable. -/
theorem integrable_inv_of_superUniform_antitoneOn {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {U : 𝒳 → ℝ} (hU_meas : Measurable U)
    (hU_le : ∀ᵐ x ∂μ, U x ≤ 1)
    (hU_unif : ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | U x ≤ u} ≤ u)
    {g : ℝ → ℝ} (hg_anti : AntitoneOn g (Set.Icc 0 1)) (hg_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u)
    {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun x ↦ if U x ≤ c * g (U x) then (g (U x))⁻¹ else 0) μ :=
  (inv_le_const_of_superUniform_antitoneOn hU_meas hU_le hU_unif hg_anti hg_pos hc).1

/-- Blanchard--Roquain super-uniform inverse-expectation bound on `[0, 1]`: under the hypotheses
of `integrable_inv_of_superUniform_antitoneOn`, the inverse-expectation integral is at most `c`. -/
theorem integral_inv_le_of_superUniform_antitoneOn {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {U : 𝒳 → ℝ} (hU_meas : Measurable U)
    (hU_le : ∀ᵐ x ∂μ, U x ≤ 1)
    (hU_unif : ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | U x ≤ u} ≤ u)
    {g : ℝ → ℝ} (hg_anti : AntitoneOn g (Set.Icc 0 1)) (hg_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u)
    {c : ℝ} (hc : 0 ≤ c) :
    ∫ x, (if U x ≤ c * g (U x) then (g (U x))⁻¹ else 0) ∂μ ≤ c :=
  (inv_le_const_of_superUniform_antitoneOn hU_meas hU_le hU_unif hg_anti hg_pos hc).2

/-- Hypothesis sharpness for the deterministic Blanchard--Roquain bound: replacing `Antitone` by
`Monotone` allows the inverse-expectation integral to strictly exceed `c`. On `Fin 3` with weights
`1/8, 3/8, 1/2`, `U = ![1/8, 1/2, 1]`, `g u = if u ≤ 1/4 then 1/4 else 1`, and `c = 1/2`, the
integral equals `7/8 > 1/2`. -/
theorem exists_superUniform_monotone_integral_inv_gt :
    ∃ (μ : Measure (Fin 3)) (U : Fin 3 → ℝ) (g : ℝ → ℝ) (c : ℝ),
      IsProbabilityMeasure μ ∧ Measurable U ∧ (∀ x, U x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | U x ≤ u} ≤ u) ∧
      Monotone g ∧ (∀ u, 0 < g u) ∧ 0 < c ∧
      ∫ x, (if U x ≤ c * g (U x) then (g (U x))⁻¹ else 0) ∂μ = 7 / 8 ∧
      c < ∫ x, (if U x ≤ c * g (U x) then (g (U x))⁻¹ else 0) ∂μ := by
  let w0 : ℝ≥0 := 1 / 8
  let w1 : ℝ≥0 := 3 / 8
  let w2 : ℝ≥0 := 1 / 2
  let μ : Measure (Fin 3) := (w0 : ℝ≥0∞) • Measure.dirac 0 +
    ((w1 : ℝ≥0∞) • Measure.dirac 1 + (w2 : ℝ≥0∞) • Measure.dirac 2)
  let U : Fin 3 → ℝ := ![1 / 8, 1 / 2, 1]
  let g : ℝ → ℝ := fun u ↦ if u ≤ 1 / 4 then 1 / 4 else 1
  let c : ℝ := 1 / 2
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact_mod_cast (by norm_num [w0, w1, w2] : (w0 + (w1 + w2) : ℝ≥0) = 1)⟩
  have hU_Icc : ∀ x, U x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    fin_cases x <;> simp [U] <;> norm_num
  have hU_unif : ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | U x ≤ u} ≤ u := fun u hu ↦ by
    have hsum : μ.real {x | U x ≤ u} =
        (1 / 8 : ℝ) * (if U 0 ≤ u then 1 else 0) +
        ((3 / 8 : ℝ) * (if U 1 ≤ u then 1 else 0) +
          (1 / 2 : ℝ) * (if U 2 ≤ u then 1 else 0)) := by
      simp only [μ, Measure.real, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
      have h0 : ((w0 : ℝ≥0∞) * if U 0 ≤ u then 1 else 0) ≠ ∞ := by split_ifs <;> simp
      have h1 : ((w1 : ℝ≥0∞) * if U 1 ≤ u then 1 else 0) ≠ ∞ := by split_ifs <;> simp
      have h2 : ((w2 : ℝ≥0∞) * if U 2 ≤ u then 1 else 0) ≠ ∞ := by split_ifs <;> simp
      rw [ENNReal.toReal_add h0 (ENNReal.add_ne_top.mpr ⟨h1, h2⟩), ENNReal.toReal_add h1 h2]
      simp only [ENNReal.toReal_mul, ENNReal.coe_toReal]
      split_ifs <;> simp [w0, w1, w2]
    rw [hsum]
    have hU0 : U 0 = 1 / 8 := rfl
    have hU1 : U 1 = 1 / 2 := rfl
    have hU2 : U 2 = 1 := rfl
    rw [hU0, hU1, hU2]
    split_ifs <;> linarith [hu.1, hu.2]
  have hg_mono : Monotone g := fun u v huv ↦ by simp only [g]; split_ifs <;> linarith
  have hg_pos : ∀ u, 0 < g u := fun u ↦ by simp only [g]; split_ifs <;> norm_num
  have hint : ∫ x, (if U x ≤ c * g (U x) then (g (U x))⁻¹ else 0) ∂μ = 7 / 8 := by
    let f : Fin 3 → ℝ := fun x ↦ if U x ≤ c * g (U x) then (g (U x))⁻¹ else 0
    have hμ_int : ∫ x, f x ∂μ = (1 / 8 : ℝ) * f 0 + ((3 / 8 : ℝ) * f 1 + (1 / 2 : ℝ) * f 2) := by
      simp only [μ]
      have h12 : Integrable f ((w1 : ℝ≥0∞) • Measure.dirac 1 + (w2 : ℝ≥0∞) • Measure.dirac 2) :=
        ((integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top).add_measure
          ((integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top)
      rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top) h12,
        integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top)
          ((integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top),
        integral_smul_measure, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        ENNReal.coe_toReal, ENNReal.coe_toReal, ENNReal.coe_toReal]
      norm_num [w0, w1, w2]
    rw [hμ_int, show f 0 = 4 by simp [f, U, g, c]; norm_num,
      show f 1 = 1 by simp [f, U, g, c]; norm_num,
      show f 2 = 0 by simp [f, U, g, c]; norm_num]
    norm_num
  refine ⟨μ, U, g, c, hμ_prob, Measurable.of_discrete, hU_Icc, hU_unif, hg_mono, hg_pos,
    by norm_num [c], hint, ?_⟩
  rw [hint]; norm_num [c]

private theorem four_pow_div_two_pow (N : ℕ) :
    ((4 ^ N : ℕ) : ℝ) / (2 : ℝ) ^ N = (2 : ℝ) ^ N := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have h4 : ((4 ^ N : ℕ) : ℝ) = (2 : ℝ) ^ N * (2 : ℝ) ^ N := by
    push_cast; rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  rw [h4, mul_div_cancel_right₀ _ hpow.ne']

private noncomputable def approxGrid (N : ℕ) {𝒳 : Type*} (V : 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  if V x ≤ 0 then 0
  else if V x < (2 : ℝ) ^ N then ((Nat.floor ((2 : ℝ) ^ N * V x) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N
  else (2 : ℝ) ^ N

private theorem measurable_approxGrid (N : ℕ) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {V : 𝒳 → ℝ} (hV : Measurable V) :
    Measurable (approxGrid N V) := by
  change Measurable fun x ↦ if V x ≤ 0 then 0 else if V x < (2 : ℝ) ^ N then
    ((Nat.floor ((2 : ℝ) ^ N * V x) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N else (2 : ℝ) ^ N
  refine Measurable.ite (measurableSet_le hV measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt hV measurable_const) ?_ measurable_const)
  exact ((Measurable.of_discrete (f := fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ))).comp
    (Nat.measurable_floor.comp (measurable_const.mul hV))).div_const _

private theorem approxGrid_lt_iff {N : ℕ} {𝒳 : Type*} {V : 𝒳 → ℝ}
    (hV_nn : ∀ x, 0 ≤ V x) {j : ℕ} (hj2 : 2 ≤ j) (hj_le : j ≤ 4 ^ N) :
    {x | approxGrid N V x < (j : ℝ) / (2 : ℝ) ^ N} =
      {x | V x < ((j - 1 : ℕ) : ℝ) / (2 : ℝ) ^ N} := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  ext x; simp only [Set.mem_ofPred_eq, approxGrid]
  split_ifs with hx0 hxN
  · have hj1 : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) / (2 : ℝ) ^ N := by
      have : 1 ≤ j - 1 := by omega
      positivity
    exact ⟨fun _ ↦ hx0.trans_lt hj1, fun _ ↦ by positivity⟩
  · rw [div_lt_div_iff_of_pos_right hpow, Nat.cast_lt,
      show Nat.floor ((2 : ℝ) ^ N * V x) + 1 < j ↔ Nat.floor ((2 : ℝ) ^ N * V x) < j - 1 by omega,
      Nat.floor_lt (mul_nonneg hpow.le (hV_nn x)), Nat.cast_sub (by omega),
      ← div_lt_div_iff_of_pos_right hpow, mul_div_cancel_left₀ _ hpow.ne',
      ← Nat.cast_sub (by omega)]
  · have hge_lhs : ¬ (2 : ℝ) ^ N < (j : ℝ) / (2 : ℝ) ^ N := by
      rw [not_lt]
      exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hj_le) hpow.le).trans
        (four_pow_div_two_pow N).le
    have hge_rhs : ¬ V x < ((j - 1 : ℕ) : ℝ) / (2 : ℝ) ^ N := by
      rw [not_lt]
      have hsub : ((j - 1 : ℕ) : ℝ) / (2 : ℝ) ^ N ≤ (2 : ℝ) ^ N :=
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hpow.le).trans
          (four_pow_div_two_pow N).le
      exact hsub.trans (not_lt.mp hxN)
    exact ⟨fun h ↦ absurd h hge_lhs, fun h ↦ absurd h hge_rhs⟩

private theorem approxGrid_eq_div_iff (N : ℕ) {𝒳 : Type*} {V : 𝒳 → ℝ}
    (hV_nn : ∀ x, 0 ≤ V x) (x : 𝒳) :
    (approxGrid N V x = 0 ∧ V x = 0) ∨
      ∃ k ∈ Finset.Icc (1 : ℕ) (4 ^ N), approxGrid N V x = (k : ℝ) / (2 : ℝ) ^ N := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  by_cases hx0 : V x ≤ 0
  · exact Or.inl ⟨by simp [approxGrid, hx0], le_antisymm hx0 (hV_nn x)⟩
  · by_cases hxN : V x < (2 : ℝ) ^ N
    · right
      set m := Nat.floor ((2 : ℝ) ^ N * V x)
      have hm_lt : m < 4 ^ N := by
        rw [Nat.floor_lt (mul_nonneg hpow.le (hV_nn x))]
        have h4 : ((4 ^ N : ℕ) : ℝ) = (2 : ℝ) ^ N * (2 : ℝ) ^ N := by
          push_cast; rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
        rw [h4]; exact mul_lt_mul_of_pos_left hxN hpow
      refine ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      simp [approxGrid, hx0, hxN, m]
    · right
      refine ⟨4 ^ N, Finset.mem_Icc.mpr ⟨Nat.one_le_pow N 4 (by norm_num), le_rfl⟩, ?_⟩
      simp only [approxGrid, hx0, hxN, ↓reduceIte]; exact (four_pow_div_two_pow N).symm

private theorem telescoping_sum_le {q : ℕ → ℕ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (hstep : ∀ k, a ≤ k → k < b → q k (k + 1) ≤ q (k + 1) (k + 1)) :
    ∑ k ∈ Finset.Icc a b, (q k (k + 1) - q k k) ≤ q b (b + 1) - q a a := by
  rw [← Finset.Ico_succ_right_eq_Icc a b, Order.succ_eq_add_one, Finset.sum_sub_distrib,
    Finset.sum_Ico_succ_top hab, Finset.sum_eq_sum_Ico_succ_bot (by omega : a < b + 1)]
  have hle : ∑ k ∈ Finset.Ico a b, q k (k + 1) ≤ ∑ k ∈ Finset.Ico (a + 1) (b + 1), q k k := by
    rw [← Finset.sum_Ico_add' (fun k ↦ q k k) a b 1]
    exact Finset.sum_le_sum fun k hk ↦ hstep k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
  linarith

private theorem approxGrid_levelSet_eq_sdiff {𝒳 : Type*} {V : 𝒳 → ℝ}
    (hV_nn : ∀ x, 0 ≤ V x) (N : ℕ) {k : ℕ} (hk : k ∈ Finset.Icc (1 : ℕ) (4 ^ N)) :
    let V_N := approxGrid N V
    let v : ℕ → ℝ := fun j ↦ (j : ℝ) / (2 : ℝ) ^ N
    let A : ℕ → Set 𝒳 := fun j ↦ if j ≤ 4 ^ N then {x | V_N x < v j} else Set.univ
    {x | V_N x = v k} = A (k + 1) \ A k := by
  intro V_N v A
  have hpow : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  rw [Finset.mem_Icc] at hk; ext x
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, A, hk.2, ↓reduceIte]; constructor
  · intro hxk
    refine ⟨?_, by simp [hxk]⟩
    split_ifs with hk1
    · simp only [Set.mem_ofPred_eq, hxk, v]
      exact div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self k) hpow
    · trivial
  · rintro ⟨hx_up, hx_nlo⟩
    rcases approxGrid_eq_div_iff N hV_nn x with ⟨h0, _⟩ | ⟨m, hm, hxm⟩
    · exfalso; apply hx_nlo
      have hVN0 : V_N x = 0 := h0
      rw [hVN0]; simp only [v]
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk.1
      positivity
    · have hxm' : V_N x = (m : ℝ) / (2 : ℝ) ^ N := hxm
      rw [hxm']; have hmk : m = k := by
        have hm_ge : k ≤ m := by
          by_contra hlt; apply hx_nlo; simp only [hxm', v]
          exact div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_of_not_ge hlt) hpow
        have hm_le : m ≤ k := by
          by_cases hk1 : k + 1 ≤ 4 ^ N
          · simp only [hk1, ↓reduceIte, Set.mem_ofPred_eq, hxm', v] at hx_up
            rw [div_lt_div_iff_of_pos_right hpow, Nat.cast_lt] at hx_up; omega
          · have hk_eq : k = 4 ^ N := by omega
            rw [hk_eq]; exact (Finset.mem_Icc.mp hm).2
        omega
      simp [v, hmk]

private theorem integral_approxGrid_inv_eq_sum {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {U V : 𝒳 → ℝ} (hU_meas : Measurable U)
    (hV_meas : Measurable V) (hV_nn : ∀ x, 0 ≤ V x)
    (hU_unif : ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | U x ≤ u} ≤ u)
    (c : ℝ) (N : ℕ) :
    let V_N := approxGrid N V
    let v : ℕ → ℝ := fun j ↦ (j : ℝ) / (2 : ℝ) ^ N
    let A : ℕ → Set 𝒳 := fun j ↦ if j ≤ 4 ^ N then {x | V_N x < v j} else Set.univ
    let f_N : 𝒳 → ℝ := fun x ↦ if U x ≤ c * V_N x then (V_N x)⁻¹ else 0
    Integrable f_N μ ∧
      ∫ x, f_N x ∂μ = ∑ k ∈ Finset.Icc (1 : ℕ) (4 ^ N),
        (v k)⁻¹ * μ.real ({x | U x ≤ c * v k} ∩ (A (k + 1) \ A k)) := by
  intro V_N v A f_N
  have hVN_meas := measurable_approxGrid N hV_meas
  have hpow : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hf_meas : Measurable f_N :=
    Measurable.ite (measurableSet_le hU_meas (measurable_const.mul hVN_meas))
      hVN_meas.inv measurable_const
  have hf_nonneg (x : 𝒳) : 0 ≤ f_N x := by
    simp only [f_N]; split_ifs
    · rcases approxGrid_eq_div_iff N hV_nn x with ⟨h0, _⟩ | ⟨k, _, hkq⟩
      · rw [show V_N x = 0 from h0]; simp
      · rw [show V_N x = (k : ℝ) / (2 : ℝ) ^ N from hkq]; positivity
    · exact le_rfl
  have hf_int : Integrable f_N μ := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable ((2 : ℝ) ^ N) ?_
    filter_upwards [ae_pos_of_superUniform hU_unif] with x hx
    rw [Real.norm_of_nonneg (hf_nonneg x)]; simp only [f_N]; split_ifs with hle
    · rcases approxGrid_eq_div_iff N hV_nn x with ⟨h0, _⟩ | ⟨k, hk, hkq⟩
      · exfalso; rw [show V_N x = 0 from h0, mul_zero] at hle; linarith
      · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        rw [show V_N x = (k : ℝ) / (2 : ℝ) ^ N from hkq, inv_div]
        exact div_le_self hpow.le hk1
    · positivity
  have hf_ae_sum : f_N =ᵐ[μ] fun x ↦ ∑ k ∈ Finset.Icc (1 : ℕ) (4 ^ N),
      if U x ≤ c * v k ∧ V_N x = v k then (v k)⁻¹ else 0 := by
    filter_upwards [ae_pos_of_superUniform hU_unif] with x hx
    rcases approxGrid_eq_div_iff N hV_nn x with ⟨h0, _⟩ | ⟨m, hm, hxm⟩
    · have hVN0 : V_N x = 0 := h0
      have hnot : ¬ U x ≤ c * V_N x := by rw [hVN0, mul_zero]; linarith
      simp only [f_N, hnot, ↓reduceIte]; symm
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk1 := (Finset.mem_Icc.mp hk).1
      have hvk_pos : 0 < v k := by simp only [v]; positivity
      simp [hVN0, hvk_pos.ne]
    · have hxm' : V_N x = v m := hxm
      rw [Finset.sum_eq_single m]
      · simp [f_N, hxm']
      · intro k _ hkm
        have hne : V_N x ≠ v k := fun heq ↦ hkm.symm <| by
          have heq' : (m : ℝ) / (2 : ℝ) ^ N = (k : ℝ) / (2 : ℝ) ^ N := by
            simpa [v] using hxm'.symm.trans heq
          exact_mod_cast (div_left_inj₀ hpow.ne').mp heq'
        simp [hne]
      · exact fun hnot ↦ absurd hm hnot
  have hterm_meas (k : ℕ) : MeasurableSet {x | U x ≤ c * v k ∧ V_N x = v k} :=
    (measurableSet_le hU_meas measurable_const).inter
      (measurableSet_eq_fun hVN_meas measurable_const)
  refine ⟨hf_int, ?_⟩
  rw [integral_congr_ae hf_ae_sum, MeasureTheory.integral_finsetSum _
    fun k _ ↦ integrable_ite_const (hterm_meas k) _]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [integral_ite_const (hterm_meas k), mul_comm,
    show {x | U x ≤ c * v k ∧ V_N x = v k} = {x | U x ≤ c * v k} ∩ {x | V_N x = v k} from rfl,
    approxGrid_levelSet_eq_sdiff hV_nn N hk]

private theorem integral_approxGrid_inv_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {U V : 𝒳 → ℝ} (hU_meas : Measurable U)
    (hV_meas : Measurable V) (hV_nn : ∀ x, 0 ≤ V x)
    (hU_unif : ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | U x ≤ u} ≤ u)
    {c : ℝ} (hc_pos : 0 < c)
    (hcond : ∀ r > 0, MonotoneOn (fun u ↦ (μ[|{x | U x ≤ u}]).real {x | V x < r})
      {u : ℝ | 0 < u ∧ μ {x | U x ≤ u} ≠ 0}) (N : ℕ) :
    let V_N := approxGrid N V
    Integrable (fun x ↦ if U x ≤ c * V_N x then (V_N x)⁻¹ else 0) μ ∧
      ∫ x, (if U x ≤ c * V_N x then (V_N x)⁻¹ else 0) ∂μ ≤ c := by
  intro V_N
  have hVN_meas := measurable_approxGrid N hV_meas
  have hpow : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  let v : ℕ → ℝ := fun k ↦ (k : ℝ) / (2 : ℝ) ^ N
  let f_N : 𝒳 → ℝ := fun x ↦ if U x ≤ c * V_N x then (V_N x)⁻¹ else 0
  let A : ℕ → Set 𝒳 := fun j ↦ if j ≤ 4 ^ N then {x | V_N x < v j} else Set.univ
  have hA_meas (j : ℕ) : MeasurableSet (A j) := by
    simp only [A]; split_ifs
    · exact measurableSet_lt hVN_meas measurable_const
    · exact MeasurableSet.univ
  have hA_mono {j : ℕ} (hj : j ≤ 4 ^ N) : A j ⊆ A (j + 1) := fun x hx ↦ by
    by_cases hj' : j + 1 ≤ 4 ^ N
    · simp only [A, hj, hj', ↓reduceIte, Set.mem_ofPred_eq] at hx ⊢
      exact hx.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hpow.le)
    · simp [A, hj']
  obtain ⟨hf_int, hf_eq_sum⟩ := integral_approxGrid_inv_eq_sum hU_meas hV_meas hV_nn hU_unif c N
  let S : ℕ → Set 𝒳 := fun k ↦ {x | U x ≤ c * v k}
  have hS_meas (k : ℕ) : MeasurableSet (S k) := measurableSet_le hU_meas measurable_const
  by_cases hne : ((Finset.Icc (1 : ℕ) (4 ^ N)).filter fun k ↦ μ (S k) ≠ 0).Nonempty
  · set Kpos := (Finset.Icc (1 : ℕ) (4 ^ N)).filter (fun k ↦ μ (S k) ≠ 0)
    set k₀ := Kpos.min' hne
    have hk₀_mem := Finset.min'_mem Kpos hne
    have hk₀_Icc := (Finset.mem_filter.mp hk₀_mem).1
    have hk₀_1 : 1 ≤ k₀ := (Finset.mem_Icc.mp hk₀_Icc).1
    have hk₀_top : k₀ ≤ 4 ^ N := (Finset.mem_Icc.mp hk₀_Icc).2
    have hk₀_ne : μ (S k₀) ≠ 0 := (Finset.mem_filter.mp hk₀_mem).2
    have hS_ne {k : ℕ} (hk : k₀ ≤ k) : μ (S k) ≠ 0 := fun h0 ↦ hk₀_ne <|
      measure_mono_null (fun x hx ↦ hx.trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) hpow.le) hc_pos.le)) h0
    let q : ℕ → ℕ → ℝ := fun k j ↦ (μ[|S k]).real (A j)
    have h_term_eq (k : ℕ) (hk : k ∈ Finset.Icc (1 : ℕ) (4 ^ N)) :
        (v k)⁻¹ * μ.real (S k ∩ (A (k + 1) \ A k)) =
          if k₀ ≤ k then (μ.real (S k) / v k) * (q k (k + 1) - q k k) else 0 := by
      split_ifs with hge
      · have hsdiff : S k ∩ (A (k + 1) \ A k) = (S k ∩ A (k + 1)) \ (S k ∩ A k) := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff]; tauto
        rw [hsdiff, measureReal_sdiff (Set.inter_subset_inter_right _
          (hA_mono (Finset.mem_Icc.mp hk).2)) ((hS_meas k).inter (hA_meas k))]
        have hcond_eq (j : ℕ) : μ.real (S k ∩ A j) = μ.real (S k) * q k j := by
          simp only [q, Measure.real, ProbabilityTheory.cond_apply (hS_meas k), ENNReal.toReal_mul]
          rw [ENNReal.toReal_inv,
            mul_inv_cancel_left₀ (ENNReal.toReal_ne_zero.mpr ⟨hS_ne hge, measure_ne_top μ _⟩)]
        rw [hcond_eq (k + 1), hcond_eq k, div_eq_mul_inv]; ring
      · have hμ0 : μ (S k) = 0 := by
          by_contra hne0
          exact absurd (Finset.min'_le Kpos k (Finset.mem_filter.mpr ⟨hk, hne0⟩))
            (not_le.mpr (lt_of_not_ge hge))
        simp [Measure.real, measure_mono_null Set.inter_subset_left hμ0]
    have h_le_c (k : ℕ) (hk : k ∈ Finset.Icc k₀ (4 ^ N)) :
        (μ.real (S k) / v k) * (q k (k + 1) - q k k) ≤ c * (q k (k + 1) - q k k) := by
      have hk1 : 1 ≤ k := hk₀_1.trans (Finset.mem_Icc.mp hk).1
      have hvk_pos : 0 < v k := by simp only [v]; positivity
      exact mul_le_mul_of_nonneg_right
        ((div_le_iff₀ hvk_pos).mpr (measureReal_le_of_superUniform hU_unif
          (mul_nonneg hc_pos.le hvk_pos.le)))
        (sub_nonneg.mpr (measureReal_mono (hA_mono (Finset.mem_Icc.mp hk).2)))
    have hq_step (k : ℕ) (hk_ge : k₀ ≤ k) (hk_lt : k < 4 ^ N) :
        q k (k + 1) ≤ q (k + 1) (k + 1) := by
      have hk1 : 1 ≤ k := hk₀_1.trans hk_ge
      have hAk1 : A (k + 1) = {x | V x < (((k + 1) - 1 : ℕ) : ℝ) / (2 : ℝ) ^ N} := by
        simp only [A, show k + 1 ≤ 4 ^ N by omega, ↓reduceIte]
        exact approxGrid_lt_iff hV_nn (by omega) (by omega)
      have hr_pos : 0 < (((k + 1) - 1 : ℕ) : ℝ) / (2 : ℝ) ^ N := by
        have : 1 ≤ (k + 1) - 1 := by omega
        positivity
      simpa only [q, S, hAk1] using hcond _ hr_pos
        ⟨mul_pos hc_pos (by simp only [v]; positivity), hS_ne hk_ge⟩
        ⟨mul_pos hc_pos (by simp only [v]; positivity), hS_ne (hk_ge.trans (Nat.le_succ k))⟩
        (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hpow.le) hc_pos.le)
    have hq_top : q (4 ^ N) (4 ^ N + 1) = 1 := by
      have hcond_prob : IsProbabilityMeasure (μ[|S (4 ^ N)]) :=
        ProbabilityTheory.cond_isProbabilityMeasure (hS_ne hk₀_top)
      simp [q, show A (4 ^ N + 1) = Set.univ from by simp [A]]
    have h_split :
        (∑ k ∈ Finset.Icc (1 : ℕ) (4 ^ N),
          if k₀ ≤ k then (μ.real (S k) / v k) * (q k (k + 1) - q k k) else 0) =
        ∑ k ∈ Finset.Icc k₀ (4 ^ N), (μ.real (S k) / v k) * (q k (k + 1) - q k k) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega)
        fun _ _ ↦ rfl
    have hsum_le : ∫ x, f_N x ∂μ ≤ c := by
      rw [hf_eq_sum, Finset.sum_congr rfl h_term_eq, h_split]
      calc
        ∑ k ∈ Finset.Icc k₀ (4 ^ N), (μ.real (S k) / v k) * (q k (k + 1) - q k k)
          ≤ ∑ k ∈ Finset.Icc k₀ (4 ^ N), c * (q k (k + 1) - q k k) := Finset.sum_le_sum h_le_c
        _ = c * ∑ k ∈ Finset.Icc k₀ (4 ^ N), (q k (k + 1) - q k k) := (Finset.mul_sum _ _ _).symm
        _ ≤ c * (q (4 ^ N) (4 ^ N + 1) - q k₀ k₀) :=
            mul_le_mul_of_nonneg_left (telescoping_sum_le hk₀_top hq_step) hc_pos.le
        _ ≤ c * 1 := mul_le_mul_of_nonneg_left
            (by rw [hq_top]; linarith
              [MeasureTheory.measureReal_nonneg (μ := μ[|S k₀]) (s := A k₀)])
            hc_pos.le
        _ = c := mul_one c
    exact ⟨hf_int, hsum_le⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hzero : ∫ x, f_N x ∂μ = 0 := by
      rw [hf_eq_sum]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hμ0 : μ (S k) = 0 := by
        by_contra hne0
        exact Finset.notMem_empty k (hne ▸ Finset.mem_filter.mpr ⟨hk, hne0⟩)
      simp [Measure.real, measure_mono_null (s := {x | U x ≤ c * (↑k / 2 ^ N)} ∩ _)
        Set.inter_subset_left hμ0]
    exact ⟨hf_int, hzero.trans_le hc_pos.le⟩

private theorem inv_cond_monotone_aux {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {U V : 𝒳 → ℝ} (hU_meas : Measurable U)
    (hV_meas : Measurable V) (hV_nn : ∀ x, 0 ≤ V x)
    (hU_unif : ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | U x ≤ u} ≤ u)
    {c : ℝ} (hc : 0 ≤ c)
    (hcond : ∀ r > 0, MonotoneOn (fun u ↦ (μ[|{x | U x ≤ u}]).real {x | V x < r})
      {u : ℝ | 0 < u ∧ μ {x | U x ≤ u} ≠ 0}) :
    let f : 𝒳 → ℝ := fun x ↦ if U x ≤ c * V x then (V x)⁻¹ else 0
    Integrable f μ ∧ ∫ x, f x ∂μ ≤ c := by
  intro f
  have hf_meas : Measurable f :=
    Measurable.ite (measurableSet_le hU_meas (measurable_const.mul hV_meas))
      hV_meas.inv measurable_const
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have h_ae0 : f =ᵐ[μ] (0 : 𝒳 → ℝ) := by
      filter_upwards [ae_pos_of_superUniform hU_unif] with x hx
      simp [f, not_le.mpr hx]
    have hint0 : ∫ x, f x ∂μ = 0 := (integral_congr_ae h_ae0).trans (by simp)
    exact ⟨(integrable_zero 𝒳 ℝ μ).congr h_ae0.symm, hint0.le⟩
  · let f_N : ℕ → 𝒳 → ℝ := fun N x ↦
      if U x ≤ c * approxGrid N V x then (approxGrid N V x)⁻¹ else 0
    have hfN_meas (N : ℕ) : Measurable (f_N N) :=
      Measurable.ite
        (measurableSet_le hU_meas (measurable_const.mul (measurable_approxGrid N hV_meas)))
        (measurable_approxGrid N hV_meas).inv measurable_const
    have hf_nonneg (x : 𝒳) : 0 ≤ f x := by
      simp only [f]; split_ifs <;> [exact inv_nonneg.mpr (hV_nn x); exact le_rfl]
    have hfN_nonneg (N : ℕ) (x : 𝒳) : 0 ≤ f_N N x := by
      simp only [f_N]; split_ifs
      · rcases approxGrid_eq_div_iff N hV_nn x with ⟨h0, _⟩ | ⟨k, _, hkq⟩
        · rw [h0]; simp
        · rw [hkq]; positivity
      · exact le_rfl
    have h_ae_liminf : ∀ᵐ x ∂μ,
        ENNReal.ofReal (f x) ≤ Filter.liminf (fun N ↦ ENNReal.ofReal (f_N N x)) Filter.atTop := by
      filter_upwards [ae_pos_of_superUniform hU_unif] with x _
      by_cases hcond_x : U x ≤ c * V x
      · have hVx_pos : 0 < V x := by
          by_contra hle
          have hV0 : V x = 0 := le_antisymm (not_lt.mp hle) (hV_nn x)
          rw [hV0, mul_zero] at hcond_x; linarith
        have h_ev_lt : ∀ᶠ N : ℕ in Filter.atTop, V x < (2 : ℝ) ^ N :=
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_gt_atTop (V x)
        have h_ev_bound : ∀ᶠ N : ℕ in Filter.atTop,
            V x ≤ approxGrid N V x ∧ approxGrid N V x ≤ V x + ((2 : ℝ) ^ N)⁻¹ := by
          filter_upwards [h_ev_lt] with N hVN
          have hpow : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
          simp only [approxGrid, not_le.mpr hVx_pos, hVN, ↓reduceIte]
          have h1 : (2 : ℝ) ^ N * V x < ((Nat.floor ((2 : ℝ) ^ N * V x) + 1 : ℕ) : ℝ) := by
            push_cast; exact Nat.lt_floor_add_one _
          have h2 : ((Nat.floor ((2 : ℝ) ^ N * V x) + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ N * V x + 1 := by
            push_cast; linarith [Nat.floor_le (mul_nonneg hpow.le (hV_nn x))]
          exact ⟨(le_div_iff₀ hpow).mpr (by linarith),
            (div_le_iff₀ hpow).mpr (by rw [add_mul, inv_mul_cancel₀ hpow.ne']; linarith)⟩
        have h_tendsto_VN :
            Filter.Tendsto (fun N ↦ approxGrid N V x) Filter.atTop (nhds (V x)) := by
          have h_hi : Filter.Tendsto (fun N : ℕ ↦ V x + ((2 : ℝ) ^ N)⁻¹) Filter.atTop
              (nhds (V x + 0)) := tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
                (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)))
          rw [add_zero] at h_hi
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_hi
            (h_ev_bound.mono fun _ h ↦ h.1) (h_ev_bound.mono fun _ h ↦ h.2)
        have h_tendsto_fN : Filter.Tendsto (fun N ↦ f_N N x) Filter.atTop (nhds (f x)) := by
          rw [show f x = (V x)⁻¹ by simp [f, hcond_x]]
          refine (h_tendsto_VN.inv₀ hVx_pos.ne').congr' ?_
          filter_upwards [h_ev_bound] with N hN
          simp [f_N, hcond_x.trans (mul_le_mul_of_nonneg_left hN.1 hc_pos.le)]
        exact le_of_eq
          (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h_tendsto_fN).liminf_eq.symm
      · simp only [f, hcond_x, ↓reduceIte, ENNReal.ofReal_zero]; exact bot_le
    have h_lint_le : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal c := by
      calc
        ∫⁻ x, ENNReal.ofReal (f x) ∂μ
          ≤ ∫⁻ x, Filter.liminf (fun N ↦ ENNReal.ofReal (f_N N x)) Filter.atTop ∂μ :=
            lintegral_mono_ae h_ae_liminf
        _ ≤ Filter.liminf (fun N ↦ ∫⁻ x, ENNReal.ofReal (f_N N x) ∂μ) Filter.atTop :=
            lintegral_liminf_le fun N ↦ ENNReal.measurable_ofReal.comp (hfN_meas N)
        _ ≤ ENNReal.ofReal c := Filter.liminf_le_of_frequently_le' <|
            Filter.Eventually.frequently <| Filter.Eventually.of_forall fun N ↦ by
              have hN := integral_approxGrid_inv_le hU_meas hV_meas hV_nn hU_unif hc_pos hcond N
              rw [← ofReal_integral_eq_lintegral_ofReal hN.1 (ae_of_all μ (hfN_nonneg N))]
              exact ENNReal.ofReal_le_ofReal hN.2
    have hf_int : Integrable f μ := ⟨hf_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all μ hf_nonneg)).mpr
        (h_lint_le.trans_lt ENNReal.ofReal_lt_top)⟩
    exact ⟨hf_int, (ENNReal.ofReal_le_ofReal_iff hc_pos.le).mp <| by
      rw [ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all μ hf_nonneg)]; exact h_lint_le⟩

/-- Blanchard--Roquain super-uniform inverse-expectation integrability under conditional
monotonicity: if `U, V : 𝒳 → ℝ` are measurable with `0 ≤ V`, `U` is super-uniform on `[0, 1]`
under a probability measure `μ`, `0 ≤ c`, and `u ↦ (μ[|{x | U x ≤ u}]).real {x | V x < r}` is
nondecreasing on `{u | 0 < u ∧ μ {x | U x ≤ u} ≠ 0}` for every `r > 0`, then
`x ↦ if U x ≤ c * V x then (V x)⁻¹ else 0` is `μ`-integrable. -/
theorem integrable_inv_of_superUniform_cond_monotone {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {U V : 𝒳 → ℝ} (hU_meas : Measurable U) (hV_meas : Measurable V) (hV_nonneg : ∀ x, 0 ≤ V x)
    (hU_unif : ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | U x ≤ u} ≤ u)
    {c : ℝ} (hc : 0 ≤ c)
    (hcond : ∀ r > 0, MonotoneOn (fun u ↦ (μ[|{x | U x ≤ u}]).real {x | V x < r})
      {u : ℝ | 0 < u ∧ μ {x | U x ≤ u} ≠ 0}) :
    Integrable (fun x ↦ if U x ≤ c * V x then (V x)⁻¹ else 0) μ :=
  (inv_cond_monotone_aux hU_meas hV_meas hV_nonneg hU_unif hc hcond).1

/-- Blanchard--Roquain super-uniform inverse-expectation bound under conditional monotonicity:
under the hypotheses of `integrable_inv_of_superUniform_cond_monotone`,
`∫ x, (if U x ≤ c * V x then (V x)⁻¹ else 0) ∂μ ≤ c`. -/
theorem integral_inv_le_of_superUniform_cond_monotone {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {U V : 𝒳 → ℝ} (hU_meas : Measurable U) (hV_meas : Measurable V) (hV_nonneg : ∀ x, 0 ≤ V x)
    (hU_unif : ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | U x ≤ u} ≤ u)
    {c : ℝ} (hc : 0 ≤ c)
    (hcond : ∀ r > 0, MonotoneOn (fun u ↦ (μ[|{x | U x ≤ u}]).real {x | V x < r})
      {u : ℝ | 0 < u ∧ μ {x | U x ≤ u} ≠ 0}) :
    ∫ x, (if U x ≤ c * V x then (V x)⁻¹ else 0) ∂μ ≤ c :=
  (inv_cond_monotone_aux hU_meas hV_meas hV_nonneg hU_unif hc hcond).2

private theorem cond_monotone_of_Ioc {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {U V : 𝒳 → ℝ} (hV_meas : Measurable V) (hU_le : ∀ᵐ x ∂μ, U x ≤ 1)
    (hcond : ∀ r > 0, MonotoneOn (fun u ↦ (μ[|{x | U x ≤ u}]).real {x | V x < r})
      {u ∈ Set.Ioc (0 : ℝ) 1 | μ {x | U x ≤ u} ≠ 0}) :
    ∀ r > 0, MonotoneOn (fun u ↦ (μ[|{x | U x ≤ u}]).real {x | V x < r})
      {u : ℝ | 0 < u ∧ μ {x | U x ≤ u} ≠ 0} := by
  intro r hr u₁ hu₁ u₂ hu₂ hu₁₂
  have ht_meas : MeasurableSet {x | V x < r} := measurableSet_lt hV_meas measurable_const
  have h1_ae : {x | U x ≤ 1} =ᵐ[μ] Set.univ := hU_le.mono fun x hx ↦ by simp [hx]
  have h1_mem : (1 : ℝ) ∈ {u ∈ Set.Ioc (0 : ℝ) 1 | μ {x | U x ≤ u} ≠ 0} :=
    ⟨⟨zero_lt_one, le_rfl⟩, by rw [measure_congr h1_ae]; simp⟩
  have h_eq_one {u : ℝ} (hu : 1 ≤ u) :
      (μ[|{x | U x ≤ u}]).real {x | V x < r} = (μ[|{x | U x ≤ 1}]).real {x | V x < r} := by
    have hS_ae : {x | U x ≤ u} =ᵐ[μ] {x | U x ≤ 1} :=
      hU_le.mono fun x hx ↦ by simp [hx, hx.trans hu]
    simp only [Measure.real, ProbabilityTheory.cond_apply' ht_meas,
      measure_congr hS_ae, measure_congr (hS_ae.inter Filter.EventuallyEqSet.rfl)]
  by_cases hu₂_le : u₂ ≤ 1
  · exact hcond r hr ⟨⟨hu₁.1, hu₁₂.trans hu₂_le⟩, hu₁.2⟩
      ⟨⟨lt_of_lt_of_le hu₁.1 hu₁₂, hu₂_le⟩, hu₂.2⟩ hu₁₂
  · dsimp only; rw [h_eq_one (not_le.mp hu₂_le).le]
    by_cases hu₁_le : u₁ ≤ 1
    · exact hcond r hr ⟨⟨hu₁.1, hu₁_le⟩, hu₁.2⟩ h1_mem hu₁_le
    · rw [h_eq_one (not_le.mp hu₁_le).le]

/-- Blanchard--Roquain `[0, 1]` integrability specialization under conditional monotonicity: if
`U ≤ 1` `μ`-a.e. and conditional monotonicity holds on `{u ∈ Set.Ioc 0 1 | μ {x | U x ≤ u} ≠ 0}`,
then `x ↦ if U x ≤ c * V x then (V x)⁻¹ else 0` is `μ`-integrable. -/
theorem integrable_inv_of_superUniform_Icc_cond_monotone {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {U V : 𝒳 → ℝ} (hU_meas : Measurable U) (hV_meas : Measurable V) (hV_nonneg : ∀ x, 0 ≤ V x)
    (hU_le : ∀ᵐ x ∂μ, U x ≤ 1)
    (hU_unif : ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | U x ≤ u} ≤ u)
    {c : ℝ} (hc : 0 ≤ c)
    (hcond : ∀ r > 0, MonotoneOn (fun u ↦ (μ[|{x | U x ≤ u}]).real {x | V x < r})
      {u ∈ Set.Ioc (0 : ℝ) 1 | μ {x | U x ≤ u} ≠ 0}) :
    Integrable (fun x ↦ if U x ≤ c * V x then (V x)⁻¹ else 0) μ :=
  integrable_inv_of_superUniform_cond_monotone hU_meas hV_meas hV_nonneg hU_unif hc
    (cond_monotone_of_Ioc hV_meas hU_le hcond)

/-- Blanchard--Roquain `[0, 1]` expectation bound under conditional monotonicity: if `U ≤ 1`
`μ`-a.e. and conditional monotonicity holds on `{u ∈ Set.Ioc 0 1 | μ {x | U x ≤ u} ≠ 0}`, then
`∫ x, (if U x ≤ c * V x then (V x)⁻¹ else 0) ∂μ ≤ c`. -/
theorem integral_inv_le_of_superUniform_Icc_cond_monotone {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {U V : 𝒳 → ℝ} (hU_meas : Measurable U) (hV_meas : Measurable V) (hV_nonneg : ∀ x, 0 ≤ V x)
    (hU_le : ∀ᵐ x ∂μ, U x ≤ 1)
    (hU_unif : ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | U x ≤ u} ≤ u)
    {c : ℝ} (hc : 0 ≤ c)
    (hcond : ∀ r > 0, MonotoneOn (fun u ↦ (μ[|{x | U x ≤ u}]).real {x | V x < r})
      {u ∈ Set.Ioc (0 : ℝ) 1 | μ {x | U x ≤ u} ≠ 0}) :
    ∫ x, (if U x ≤ c * V x then (V x)⁻¹ else 0) ∂μ ≤ c :=
  integral_inv_le_of_superUniform_cond_monotone hU_meas hV_meas hV_nonneg hU_unif hc
    (cond_monotone_of_Ioc hV_meas hU_le hcond)

/-- Convenience integrability corollary of `integrable_inv_of_superUniform_Icc_cond_monotone`
taking conditional monotonicity on `Set.Icc 0 1`. -/
theorem integrable_inv_of_superUniform_Icc_cond_monotoneOn {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {U V : 𝒳 → ℝ} (hU_meas : Measurable U) (hV_meas : Measurable V) (hV_nonneg : ∀ x, 0 ≤ V x)
    (hU_le : ∀ᵐ x ∂μ, U x ≤ 1)
    (hU_unif : ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | U x ≤ u} ≤ u)
    {c : ℝ} (hc : 0 ≤ c)
    (hcond : ∀ r > 0, MonotoneOn (fun u ↦ (μ[|{x | U x ≤ u}]).real {x | V x < r})
      (Set.Icc (0 : ℝ) 1)) :
    Integrable (fun x ↦ if U x ≤ c * V x then (V x)⁻¹ else 0) μ :=
  integrable_inv_of_superUniform_Icc_cond_monotone hU_meas hV_meas hV_nonneg hU_le hU_unif hc
    fun r hr ↦ (hcond r hr).mono fun _ hu ↦ ⟨hu.1.1.le, hu.1.2⟩

/-- Convenience corollary of `integral_inv_le_of_superUniform_Icc_cond_monotone` taking
conditional monotonicity on `Set.Icc 0 1`. -/
theorem integral_inv_le_of_superUniform_Icc_cond_monotoneOn {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {U V : 𝒳 → ℝ} (hU_meas : Measurable U) (hV_meas : Measurable V) (hV_nonneg : ∀ x, 0 ≤ V x)
    (hU_le : ∀ᵐ x ∂μ, U x ≤ 1)
    (hU_unif : ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | U x ≤ u} ≤ u)
    {c : ℝ} (hc : 0 ≤ c)
    (hcond : ∀ r > 0, MonotoneOn (fun u ↦ (μ[|{x | U x ≤ u}]).real {x | V x < r})
      (Set.Icc (0 : ℝ) 1)) :
    ∫ x, (if U x ≤ c * V x then (V x)⁻¹ else 0) ∂μ ≤ c :=
  integral_inv_le_of_superUniform_Icc_cond_monotone hU_meas hV_meas hV_nonneg hU_le hU_unif hc
    fun r hr ↦ (hcond r hr).mono fun _ hu ↦ ⟨hu.1.1.le, hu.1.2⟩

/-- Hypothesis sharpness for the `[0, 1]` conditional-monotonicity bound: when `U ≤ 1` a.e.
is dropped and conditional monotonicity is assumed only on `Set.Icc 0 1`, the inverse-expectation
integral can strictly exceed `c`. On `Bool` with fair coin weights `(1/2, 1/2)`, `U = (1/2, 2)`,
`V = (1, 4)`, and `c = 1/2`, the integral equals `5/8 > 1/2`. -/
theorem exists_superUniform_not_le_one_cond_monotoneOn_Icc_integral_gt :
    ∃ (μ : Measure Bool) (U V : Bool → ℝ) (c : ℝ),
      IsProbabilityMeasure μ ∧ Measurable U ∧ Measurable V ∧ (∀ x, 0 ≤ V x) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | U x ≤ u} ≤ u) ∧
      (∀ r > 0, MonotoneOn (fun u ↦ (μ[|{x | U x ≤ u}]).real {x | V x < r})
        (Set.Icc (0 : ℝ) 1)) ∧
      ¬ (∀ᵐ x ∂μ, U x ≤ 1) ∧ 0 < c ∧
      ∫ x, (if U x ≤ c * V x then (V x)⁻¹ else 0) ∂μ = 5 / 8 ∧
      c < ∫ x, (if U x ≤ c * V x then (V x)⁻¹ else 0) ∂μ := by
  let phalf : ℝ≥0 := 1 / 2
  let μ : Measure Bool := (phalf : ℝ≥0∞) • Measure.dirac false +
    (phalf : ℝ≥0∞) • Measure.dirac true
  let U : Bool → ℝ := fun b ↦ if b then 2 else 1 / 2
  let V : Bool → ℝ := fun b ↦ if b then 4 else 1
  let c : ℝ := 1 / 2
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact_mod_cast (by norm_num [phalf] : (phalf + phalf : ℝ≥0) = 1)⟩
  have hV_nn : ∀ x, 0 ≤ V x := fun x ↦ by cases x <;> simp [V]
  have hU_unif : ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | U x ≤ u} ≤ u := fun u hu ↦ by
    have hsum : μ.real {x | U x ≤ u} =
        (1 / 2 : ℝ) * (if U false ≤ u then 1 else 0) +
        (1 / 2 : ℝ) * (if U true ≤ u then 1 else 0) := by
      simp only [μ, Measure.real, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
      have h0 : ((phalf : ℝ≥0∞) * if U false ≤ u then 1 else 0) ≠ ∞ := by split_ifs <;> simp
      have h1 : ((phalf : ℝ≥0∞) * if U true ≤ u then 1 else 0) ≠ ∞ := by split_ifs <;> simp
      rw [ENNReal.toReal_add h0 h1]
      simp only [ENNReal.toReal_mul, ENNReal.coe_toReal]
      split_ifs <;> simp [phalf]
    rw [hsum]; simp only [U, ↓reduceIte, Bool.false_eq_true]
    split_ifs <;> linarith [hu.1, hu.2]
  have hcond : ∀ r > 0, MonotoneOn (fun u ↦ (μ[|{x | U x ≤ u}]).real {x | V x < r})
      (Set.Icc (0 : ℝ) 1) := by
    intro r _ u₁ hu₁ u₂ hu₂ hu₁₂
    have hval (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
        (μ[|{x | U x ≤ u}]).real {x | V x < r} =
          if u < 1 / 2 then 0 else if 1 < r then 1 else 0 := by
      by_cases hlt : u < 1 / 2
      · have hemp : {x | U x ≤ u} = ∅ := by
          ext b; cases b <;> simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_le, U] <;> norm_num <;> linarith
        simp only [hemp, ProbabilityTheory.cond_empty, measureReal_zero_apply, hlt, ↓reduceIte]
      · have hset : {x | U x ≤ u} = {false} := by
          ext b; cases b <;> simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff,
            Bool.false_eq_true, iff_true, U] <;> norm_num <;> linarith [hu.2]
        have hμf : μ {false} = (phalf : ℝ≥0∞) := by simp [μ]
        have hμ_int : μ ({false} ∩ {x | V x < r}) = if 1 < r then (phalf : ℝ≥0∞) else 0 := by
          split_ifs with hr
          · rw [show {false} ∩ {x | V x < r} = {false} from
              by ext b; cases b <;> simp [V, hr], hμf]
          · rw [show {false} ∩ {x | V x < r} = ∅ from
              by ext b; cases b <;> simp [V, hr]]; simp
        rw [hset, Measure.real, ProbabilityTheory.cond_apply (measurableSet_singleton false),
          hμf, hμ_int]
        simp only [hlt, ↓reduceIte]; split_ifs
        · rw [ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_cancel₀]; norm_num [phalf]
        · simp
    dsimp only; rw [hval u₁ hu₁, hval u₂ hu₂]; split_ifs <;> linarith
  have hnot_le1 : ¬ (∀ᵐ x ∂μ, U x ≤ 1) := fun hle ↦ by
    have h0 : μ {x | ¬ U x ≤ 1} = 0 := ae_iff.mp hle
    have hpos : (0 : ℝ≥0∞) < μ {x | ¬ U x ≤ 1} := lt_of_lt_of_le
      (by simp [μ, phalf] : (0 : ℝ≥0∞) < μ {true})
      (measure_mono (Set.singleton_subset_iff.mpr (by simp [U])))
    exact hpos.ne' h0
  have hint : ∫ x, (if U x ≤ c * V x then (V x)⁻¹ else 0) ∂μ = 5 / 8 := by
    let f : Bool → ℝ := fun x ↦ if U x ≤ c * V x then (V x)⁻¹ else 0
    have hμ_int : ∫ x, f x ∂μ = (1 / 2 : ℝ) * f false + (1 / 2 : ℝ) * f true := by
      simp only [μ]
      rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top)
        ((integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
        smul_eq_mul, smul_eq_mul, ENNReal.coe_toReal]
      norm_num [phalf]
    rw [hμ_int, show f false = 1 by simp [f, U, V, c],
      show f true = 1 / 4 by simp [f, U, V, c]; norm_num]
    norm_num
  refine ⟨μ, U, V, c, hμ_prob, Measurable.of_discrete, Measurable.of_discrete, hV_nn,
    hU_unif, hcond, hnot_le1, by norm_num [c], hint, ?_⟩
  rw [hint]; norm_num [c]

end BlanchardRoquain

/-! ### Benjamini--Krieger--Yekutieli exact binomial inverse-moment identity -/

section BinomialInvMoment

/-- Exact binomial inverse-moment identity: for `n : ℕ` and `p ∈ (0, 1]`, the expected value of
`(K + 1)⁻¹` under `K ~ Bin(n, p)` equals `(1 - (1 - p) ^ (n + 1)) / ((n + 1) * p)`. -/
theorem integral_binomial_inv_add_one (n : ℕ) {p : unitInterval} (hp₀ : 0 < (p : ℝ)) :
    ∫ k, ((k : ℝ) + 1)⁻¹ ∂(ProbabilityTheory.binomial n p) =
      (1 - (1 - (p : ℝ)) ^ (n + 1)) / (((n : ℝ) + 1) * (p : ℝ)) := by
  rw [ProbabilityTheory.integral_binomial, ← Nat.range_succ_eq_Iic]
  have hden : (((n : ℝ) + 1) * (p : ℝ)) ≠ 0 := by positivity
  refine eq_div_of_mul_eq hden ?_
  rw [Finset.sum_mul]
  have hterm (k : ℕ) :
      ((n.choose k * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) • ((k : ℝ) + 1)⁻¹) *
          (((n : ℝ) + 1) * (p : ℝ)) =
        (p : ℝ) ^ (k + 1) * (1 - (p : ℝ)) ^ (n - k) * ((n + 1).choose (k + 1) : ℝ) := by
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hchoose : ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) =
        ((n + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n k
    push_cast at hchoose
    simp only [smul_eq_mul]
    calc
      n.choose k * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * ((k : ℝ) + 1)⁻¹ *
          (((n : ℝ) + 1) * (p : ℝ))
        = (((n : ℝ) + 1) * n.choose k) * ((k : ℝ) + 1)⁻¹ *
            ((p : ℝ) * (p : ℝ) ^ k) * (1 - (p : ℝ)) ^ (n - k) := by ring
      _ = ((n + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 1)⁻¹ *
            (p : ℝ) ^ (k + 1) * (1 - (p : ℝ)) ^ (n - k) := by rw [hchoose, pow_succ']
      _ = (p : ℝ) ^ (k + 1) * (1 - (p : ℝ)) ^ (n - k) * ((n + 1).choose (k + 1) : ℝ) := by
          rw [mul_assoc (((n + 1).choose (k + 1) : ℝ)), mul_inv_cancel₀ hk1, mul_one]; ring
  simp_rw [hterm]
  have hbin : (1 : ℝ) = ((p : ℝ) + (1 - (p : ℝ))) ^ (n + 1) := by norm_num
  rw [add_pow (p : ℝ) (1 - (p : ℝ)) (n + 1), Finset.sum_range_succ'] at hbin
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one,
    Nat.sub_zero, Nat.succ_sub_succ_eq_sub] at hbin
  linarith

/-- Upper bound form of `integral_binomial_inv_add_one`: for `n : ℕ` and `p ∈ (0, 1]`,
`∫ k, ((k : ℝ) + 1)⁻¹ ∂(ProbabilityTheory.binomial n p) ≤ (((n : ℝ) + 1) * (p : ℝ))⁻¹`. -/
theorem integral_binomial_inv_add_one_le (n : ℕ) {p : unitInterval} (hp₀ : 0 < (p : ℝ)) :
    ∫ k, ((k : ℝ) + 1)⁻¹ ∂(ProbabilityTheory.binomial n p) ≤
      (((n : ℝ) + 1) * (p : ℝ))⁻¹ := by
  rw [integral_binomial_inv_add_one n hp₀, ← one_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h1p : 0 ≤ (1 - (p : ℝ)) ^ (n + 1) := pow_nonneg (sub_nonneg.mpr p.property.2) _
  linarith

end BinomialInvMoment

end Statistics

namespace ProbabilityTheory

/-- `HasLaw` transport of `Statistics.integral_binomial_inv_add_one`: any `ℕ`-valued random
variable `T` distributed as `Bin(n, p)` with `0 < p` has
`∫ x, ((T x : ℝ) + 1)⁻¹ ∂μ = (1 - (1 - p) ^ (n + 1)) / ((n + 1) * p)`. -/
theorem HasLaw.integral_inv_add_one {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    {T : 𝒳 → ℕ} {n : ℕ} {p : unitInterval}
    (hT : HasLaw T (ProbabilityTheory.binomial n p) μ) (hp₀ : 0 < (p : ℝ)) :
    ∫ x, ((T x : ℝ) + 1)⁻¹ ∂μ =
      (1 - (1 - (p : ℝ)) ^ (n + 1)) / (((n : ℝ) + 1) * (p : ℝ)) := by
  have hcomp : ∫ x, ((T x : ℝ) + 1)⁻¹ ∂μ =
      ∫ k, ((k : ℝ) + 1)⁻¹ ∂(ProbabilityTheory.binomial n p) :=
    hT.integral_comp (f := fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹)
      (Measurable.of_discrete.aestronglyMeasurable)
  exact hcomp.trans (Statistics.integral_binomial_inv_add_one n hp₀)

/-- `HasLaw` transport of `Statistics.integral_binomial_inv_add_one_le`: any `ℕ`-valued random
variable `T` distributed as `Bin(n, p)` with `0 < p` satisfies
`∫ x, ((T x : ℝ) + 1)⁻¹ ∂μ ≤ (((n : ℝ) + 1) * p)⁻¹`. -/
theorem HasLaw.integral_inv_add_one_le {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    {T : 𝒳 → ℕ} {n : ℕ} {p : unitInterval}
    (hT : HasLaw T (ProbabilityTheory.binomial n p) μ) (hp₀ : 0 < (p : ℝ)) :
    ∫ x, ((T x : ℝ) + 1)⁻¹ ∂μ ≤ (((n : ℝ) + 1) * (p : ℝ))⁻¹ :=
  (hT.integral_inv_add_one hp₀).trans_le <| by
    rw [← Statistics.integral_binomial_inv_add_one n hp₀]
    exact Statistics.integral_binomial_inv_add_one_le n hp₀

end ProbabilityTheory

namespace Statistics

/-! ### Step-up and Benjamini--Hochberg majorization stability -/

section MajorizationStability

/-- Step-up majorization stability: if `τ` is nondecreasing on `{0, ..., #ι}` and `q'` majorizes
`q` below `q i` while agreeing with `q` above `q i`
(`∀ j, (q j ≤ q i → q' j ≤ q j) ∧ (q i < q j → q' j = q j)`), then `q i` passes the step-up
threshold for `q` iff it passes for `q'`, in which case `stepUpCount τ q = stepUpCount τ q'`, and
`i ∈ stepUpSet τ q` iff `q i ≤ τ (stepUpCount τ q')` (and iff `0 < stepUpCount τ q'` and
`q i ≤ τ (stepUpCount τ q')`). -/
theorem stepUpCount_eq_and_le_iff_of_majorized {ι : Type*} [Fintype ι] {τ : ℕ → ℝ}
    (hτ : MonotoneOn τ (Set.Icc 0 (Fintype.card ι))) (i : ι) {q q' : ι → ℝ}
    (hmaj : ∀ j, (q j ≤ q i → q' j ≤ q j) ∧ (q i < q j → q' j = q j)) :
    (q i ≤ τ (stepUpCount τ q) ↔ q i ≤ τ (stepUpCount τ q')) ∧
      (q i ≤ τ (stepUpCount τ q') → stepUpCount τ q = stepUpCount τ q') ∧
      (i ∈ stepUpSet τ q ↔
        (0 < stepUpCount τ q' ∧ q i ≤ τ (stepUpCount τ q'))) ∧
      (i ∈ stepUpSet τ q ↔ q i ≤ τ (stepUpCount τ q')) := by
  classical
  have hle_all : ∀ j, q' j ≤ q j := fun j ↦ by
    rcases le_or_gt (q j) (q i) with hj | hj
    · exact (hmaj j).1 hj
    · exact (hmaj j).2 hj |>.le
  have hk_le : stepUpCount τ q ≤ stepUpCount τ q' := stepUpCount_anti_pvalues τ hle_all
  have h_imp : q i ≤ τ (stepUpCount τ q') → stepUpCount τ q = stepUpCount τ q' := by
    intro hqi
    refine le_antisymm hk_le ?_
    by_cases hk'0 : stepUpCount τ q' = 0
    · simp [hk'0]
    · have hk'_pos : 0 < stepUpCount τ q' := Nat.pos_of_ne_zero hk'0
      refine le_stepUpCount_of_le_card_filter τ q hk'_pos (stepUpCount_le_card τ q') ?_
      refine (stepUpCount_le_card_filter_of_pos τ q' hk'_pos).trans
        (Finset.card_le_card fun j hj ↦ ?_)
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨hj.1, ?_⟩
      rcases le_or_gt (q j) (q i) with hji | hji
      · exact hji.trans hqi
      · rw [← (hmaj j).2 hji]; exact hj.2
  have h_iff : q i ≤ τ (stepUpCount τ q) ↔ q i ≤ τ (stepUpCount τ q') :=
    ⟨fun hqi ↦ hqi.trans (hτ ⟨Nat.zero_le _, stepUpCount_le_card τ q⟩
      ⟨Nat.zero_le _, stepUpCount_le_card τ q'⟩ hk_le), fun hqi ↦ by rwa [h_imp hqi]⟩
  have h_pos_of_le : q i ≤ τ (stepUpCount τ q') → 0 < stepUpCount τ q' := by
    intro hqi; by_contra h0
    have hk'0 : stepUpCount τ q' = 0 := by omega
    have hcard_pos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
    have hτ01 : τ 0 ≤ τ 1 := hτ ⟨le_rfl, Nat.zero_le _⟩ ⟨Nat.zero_le _, hcard_pos⟩ zero_le_one
    have hqi1 : q' i ≤ τ 1 := (hle_all i).trans ((hk'0 ▸ hqi).trans hτ01)
    have h1_le := le_stepUpCount_of_le_card_filter τ q' le_rfl hcard_pos
      (Finset.one_le_card.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hqi1⟩⟩)
    omega
  refine ⟨h_iff, h_imp, ?_, ?_⟩
  · constructor
    · intro hi; rw [mem_stepUpSet_iff] at hi
      exact ⟨lt_of_lt_of_le hi.1 hk_le, h_iff.mp hi.2⟩
    · rintro ⟨hk'_pos, hqi⟩
      rw [mem_stepUpSet_iff, h_imp hqi]
      exact ⟨hk'_pos, hqi⟩
  · constructor
    · intro hi; rw [mem_stepUpSet_iff] at hi; exact h_iff.mp hi.2
    · intro hqi; rw [mem_stepUpSet_iff]
      exact ⟨(h_imp hqi).symm ▸ h_pos_of_le hqi, h_iff.mpr hqi⟩

/-- Benjamini--Hochberg specialization of `stepUpCount_eq_and_le_iff_of_majorized` for `0 ≤ α`. -/
theorem bhCount_eq_and_le_iff_of_majorized {ι : Type*} [Fintype ι] (i : ι)
    {q q' : ι → ℝ} (hmaj : ∀ j, (q j ≤ q i → q' j ≤ q j) ∧ (q i < q j → q' j = q j))
    {α : ℝ} (hα : 0 ≤ α) :
    (q i ≤ bhThreshold ι α (bhCount α q) ↔ q i ≤ bhThreshold ι α (bhCount α q')) ∧
      (q i ≤ bhThreshold ι α (bhCount α q') → bhCount α q = bhCount α q') ∧
      (i ∈ bhRejectionSet α q ↔
        (0 < bhCount α q' ∧ q i ≤ bhThreshold ι α (bhCount α q'))) ∧
      (i ∈ bhRejectionSet α q ↔ q i ≤ bhThreshold ι α (bhCount α q')) := by
  simpa only [bhCount_def, bhRejectionSet_def] using
    stepUpCount_eq_and_le_iff_of_majorized ((monotone_bhThreshold ι hα).monotoneOn _) i hmaj

end MajorizationStability

/-! ### Positive Regression Dependence (`IsPRDSOn`) and Benjamini--Yekutieli FDR control -/

section PRDS

/-- Positive Regression Dependence on a Subset (`PRDS` on `I₀`): for every `i ∈ I₀`, there
exists a regular conditional distribution `κ : ℝ → Measure (ι → ℝ)` of `(P j)_j` given `P i`
such that for every measurable upper set `D ⊆ (ι → ℝ)`, `u ↦ (κ u).real D` is nondecreasing on
`Set.Icc 0 1`. -/
def IsPRDSOn {ι 𝒳 : Type*} [MeasurableSpace 𝒳] (I₀ : Set ι) (P : ι → 𝒳 → ℝ)
    (μ : Measure 𝒳) : Prop :=
  ∀ i ∈ I₀, ∃ κ : ℝ → Measure (ι → ℝ),
    (∀ u, IsProbabilityMeasure (κ u)) ∧
    (∀ ⦃B : Set (ι → ℝ)⦄, MeasurableSet B → Measurable fun u ↦ κ u B) ∧
    (∀ ⦃A : Set ℝ⦄, MeasurableSet A → ∀ ⦃B : Set (ι → ℝ)⦄, MeasurableSet B →
      μ {x | P i x ∈ A ∧ (fun j ↦ P j x) ∈ B} =
        ∫⁻ u in A, κ u B ∂(Measure.map (P i) μ)) ∧
    (∀ ⦃D : Set (ι → ℝ)⦄, IsUpperSet D → MeasurableSet D →
      MonotoneOn (fun u ↦ (κ u).real D) (Set.Icc 0 1))

/-- Definitional equality for `IsPRDSOn`. -/
theorem isPRDSOn_def {ι 𝒳 : Type*} [MeasurableSpace 𝒳] (I₀ : Set ι) (P : ι → 𝒳 → ℝ)
    (μ : Measure 𝒳) :
    IsPRDSOn I₀ P μ =
      ∀ i ∈ I₀, ∃ κ : ℝ → Measure (ι → ℝ),
        (∀ u, IsProbabilityMeasure (κ u)) ∧
        (∀ ⦃B : Set (ι → ℝ)⦄, MeasurableSet B → Measurable fun u ↦ κ u B) ∧
        (∀ ⦃A : Set ℝ⦄, MeasurableSet A → ∀ ⦃B : Set (ι → ℝ)⦄, MeasurableSet B →
          μ {x | P i x ∈ A ∧ (fun j ↦ P j x) ∈ B} =
            ∫⁻ u in A, κ u B ∂(Measure.map (P i) μ)) ∧
        (∀ ⦃D : Set (ι → ℝ)⦄, IsUpperSet D → MeasurableSet D →
          MonotoneOn (fun u ↦ (κ u).real D) (Set.Icc 0 1)) :=
  rfl

/-- Equivalence rewriting `IsPRDSOn I₀ P μ` into its regular conditional distribution
characterization. -/
@[simp, grind =]
theorem isPRDSOn_iff {ι 𝒳 : Type*} [MeasurableSpace 𝒳] (I₀ : Set ι) (P : ι → 𝒳 → ℝ)
    (μ : Measure 𝒳) :
    IsPRDSOn I₀ P μ ↔
      ∀ i ∈ I₀, ∃ κ : ℝ → Measure (ι → ℝ),
        (∀ u, IsProbabilityMeasure (κ u)) ∧
        (∀ ⦃B : Set (ι → ℝ)⦄, MeasurableSet B → Measurable fun u ↦ κ u B) ∧
        (∀ ⦃A : Set ℝ⦄, MeasurableSet A → ∀ ⦃B : Set (ι → ℝ)⦄, MeasurableSet B →
          μ {x | P i x ∈ A ∧ (fun j ↦ P j x) ∈ B} =
            ∫⁻ u in A, κ u B ∂(Measure.map (P i) μ)) ∧
        (∀ ⦃D : Set (ι → ℝ)⦄, IsUpperSet D → MeasurableSet D →
          MonotoneOn (fun u ↦ (κ u).real D) (Set.Icc 0 1)) :=
  Iff.rfl

/-- `IsPRDSOn` is antitone in the subset `I₀`. -/
theorem IsPRDSOn.mono {ι 𝒳 : Type*} [MeasurableSpace 𝒳] {I₀ I₀' : Set ι}
    {P : ι → 𝒳 → ℝ} {μ : Measure 𝒳} (hsub : I₀' ⊆ I₀) (hPRDS : IsPRDSOn I₀ P μ) :
    IsPRDSOn I₀' P μ :=
  fun i hi ↦ hPRDS i (hsub hi)

/-- Sufficient condition for `IsPRDSOn {i} P μ`: if `(P j)_j =ᵐ[μ] Φ (P i, W)` for a measurable
`W` independent of `P i` and a jointly measurable `Φ` monotone in its first argument on `[0, 1]`,
then `IsPRDSOn {i} P μ` holds (via `κ u := Measure.map (fun x ↦ Φ (u, W x)) μ`). -/
theorem IsPRDSOn.of_indepFun_monotone {ι 𝒳 𝒲 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒲]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] (i : ι) {P : ι → 𝒳 → ℝ}
    (hP_meas : ∀ j, Measurable (P j)) {W : 𝒳 → 𝒲} (hW_meas : Measurable W)
    (hPW_indep : IndepFun (P i) W μ) {Φ : ℝ × 𝒲 → (ι → ℝ)} (hΦ_meas : Measurable Φ)
    (hP_eq : (fun x j ↦ P j x) =ᵐ[μ] (fun x ↦ Φ (P i x, W x)))
    (hΦ_mono : ∀ w, MonotoneOn (fun u ↦ Φ (u, w)) (Set.Icc 0 1)) :
    IsPRDSOn {i} P μ := by
  intro j hj
  rw [Set.mem_singleton_iff] at hj
  subst j
  let κ : ℝ → Measure (ι → ℝ) := fun u ↦ Measure.map (fun x ↦ Φ (u, W x)) μ
  have hΦ_u (u : ℝ) : Measurable (fun x ↦ Φ (u, W x)) :=
    hΦ_meas.comp (measurable_const.prodMk hW_meas)
  refine ⟨κ, fun u ↦ (Measure.isProbabilityMeasure_map_iff (hΦ_u u).aemeasurable).mpr inferInstance,
    ?_, ?_, ?_⟩
  · intro B hB
    have h_eq (u : ℝ) : κ u B = ∫⁻ x, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Φ (u, W x)) ∂μ := by
      dsimp only [κ]
      rw [Measure.map_apply (hΦ_u u) hB, ← lintegral_indicator_one ((hΦ_u u) hB)]
      congr 1
    simp_rw [h_eq]
    exact ((measurable_const.indicator hB).comp
      (hΦ_meas.comp (measurable_fst.prodMk (hW_meas.comp measurable_snd)))).lintegral_prod_right'
  · intro A hA B hB
    have h_ae_set : {x | P i x ∈ A ∧ (fun j ↦ P j x) ∈ B} =ᵐ[μ]
        {x | P i x ∈ A ∧ Φ (P i x, W x) ∈ B} := by
      filter_upwards [hP_eq] with x hx
      rw [hx]
    let S : Set (ℝ × 𝒲) := {p : ℝ × 𝒲 | p.1 ∈ A ∧ Φ p ∈ B}
    have hS_meas : MeasurableSet S := (hA.preimage measurable_fst).inter (hB.preimage hΦ_meas)
    have hprod := hPW_indep.map_prod_eq_prod_map_map (hP_meas i).aemeasurable hW_meas.aemeasurable
    have hpre : (fun x ↦ (P i x, W x)) ⁻¹' S = {x | P i x ∈ A ∧ Φ (P i x, W x) ∈ B} := rfl
    rw [measure_congr h_ae_set, ← hpre, ← Measure.map_apply ((hP_meas i).prodMk hW_meas) hS_meas,
      hprod, Measure.prod_apply hS_meas]
    have h_ind : (fun u : ℝ ↦ (Measure.map W μ) (Prod.mk u ⁻¹' S)) =
        A.indicator (fun u ↦ κ u B) := by
      ext u; by_cases hu : u ∈ A
      · have hpre_u : Prod.mk u ⁻¹' S = (fun w ↦ Φ (u, w)) ⁻¹' B := by
          ext w; simp [S, hu]
        have hB_pre : MeasurableSet ((fun w ↦ Φ (u, w)) ⁻¹' B) :=
          hB.preimage (hΦ_meas.comp (measurable_const.prodMk measurable_id))
        simp only [Set.indicator_of_mem hu, hpre_u]
        rw [Measure.map_apply hW_meas hB_pre]
        dsimp only [κ]
        rw [Measure.map_apply (hΦ_u u) hB]; rfl
      · have hemp : Prod.mk u ⁻¹' S = ∅ := by ext w; simp [S, hu]
        simp [hu, hemp]
    rw [h_ind, lintegral_indicator hA]
  · intro D hD_up hD_meas u₁ hu₁ u₂ hu₂ hu₁₂
    have hsub : (fun x ↦ Φ (u₁, W x)) ⁻¹' D ⊆ (fun x ↦ Φ (u₂, W x)) ⁻¹' D := fun x hx ↦
      hD_up (hΦ_mono (W x) hu₁ hu₂ hu₁₂) hx
    dsimp only [κ]
    rw [map_measureReal_apply (hΦ_u u₁) hD_meas, map_measureReal_apply (hΦ_u u₂) hD_meas]
    exact measureReal_mono hsub

/-- Conditional lower-tail monotonicity of upper-set probabilities under `IsPRDSOn`: if
`IsPRDSOn I₀ P μ`, `i ∈ I₀`, all `P j` are measurable, `P i ∈ [0, 1]` `μ`-a.e., and `D` is a
measurable upper set in `ι → ℝ`, then `u ↦ (μ[|{x | P i x ≤ u}]).real {x | (fun j ↦ P j x) ∈ D}`
is nondecreasing on `{u ∈ Set.Ioc 0 1 | μ {x | P i x ≤ u} ≠ 0}` and on `Set.Icc 0 1`. -/
theorem IsPRDSOn.monotoneOn_cond {ι 𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {I₀ : Set ι} {P : ι → 𝒳 → ℝ}
    (hPRDS : IsPRDSOn I₀ P μ) {i : ι} (hi : i ∈ I₀) (hP_meas : ∀ j, Measurable (P j))
    (hP_Icc : ∀ᵐ x ∂μ, P i x ∈ Set.Icc (0 : ℝ) 1)
    {D : Set (ι → ℝ)} (hD_up : IsUpperSet D) (hD_meas : MeasurableSet D) :
    MonotoneOn (fun u ↦ (μ[|{x | P i x ≤ u}]).real {x | (fun j ↦ P j x) ∈ D})
      {u ∈ Set.Ioc (0 : ℝ) 1 | μ {x | P i x ≤ u} ≠ 0} ∧
    MonotoneOn (fun u ↦ (μ[|{x | P i x ≤ u}]).real {x | (fun j ↦ P j x) ∈ D})
      (Set.Icc (0 : ℝ) 1) := by
  have hmono : MonotoneOn (fun u ↦ (μ[|{x | P i x ≤ u}]).real {x | (fun j ↦ P j x) ∈ D})
      (Set.Icc (0 : ℝ) 1) := by
    intro u₁ hu₁ u₂ hu₂ hu₁₂
    by_cases hμ₁ : μ {x | P i x ≤ u₁} = 0
    · simp only [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hμ₁, measureReal_zero_apply]
      exact MeasureTheory.measureReal_nonneg
    · rcases eq_or_lt_of_le hu₁₂ with rfl | _
      · exact le_rfl
      · let E : Set 𝒳 := {x | (fun j ↦ P j x) ∈ D}
        have hE_meas : MeasurableSet E := hD_meas.preimage (Measurable.of_eval hP_meas)
        let S₁ : Set 𝒳 := {x | P i x ≤ u₁}
        let S₂ : Set 𝒳 := {x | P i x ≤ u₂}
        let S₁₂ : Set 𝒳 := {x | u₁ < P i x ∧ P i x ≤ u₂}
        have hS₁_meas : MeasurableSet S₁ := measurableSet_le (hP_meas i) measurable_const
        have hS₂_meas : MeasurableSet S₂ := measurableSet_le (hP_meas i) measurable_const
        have hS₁₂_meas : MeasurableSet S₁₂ :=
          (measurableSet_lt measurable_const (hP_meas i)).inter
            (measurableSet_le (hP_meas i) measurable_const)
        have hμ₂ : μ S₂ ≠ 0 := fun h0 ↦ hμ₁ (measure_mono_null (fun _ hx ↦ hx.trans hu₁₂) h0)
        obtain ⟨κ, _, _, hκ_disint, hκ_mono⟩ := hPRDS i hi
        let ν : Measure ℝ := Measure.map (P i) μ
        have hν_ae : ∀ᵐ t ∂ν, t ∈ Set.Icc (0 : ℝ) 1 :=
          (ae_map_iff (hP_meas i).aemeasurable measurableSet_Icc).mpr hP_Icc
        have hκ_le_Iic : μ (S₁ ∩ E) ≤ κ u₁ D * μ S₁ := by
          have h_ae : ∀ᵐ t ∂ν, t ∈ Set.Iic u₁ → κ t D ≤ κ u₁ D := by
            filter_upwards [hν_ae] with t ht ht_le
            rw [← ofReal_measureReal (measure_ne_top (κ t) D),
              ← ofReal_measureReal (measure_ne_top (κ u₁) D)]
            exact ENNReal.ofReal_le_ofReal (hκ_mono hD_up hD_meas ht hu₁ ht_le)
          calc
            μ (S₁ ∩ E) = ∫⁻ t in Set.Iic u₁, κ t D ∂ν := hκ_disint measurableSet_Iic hD_meas
            _ ≤ ∫⁻ _ in Set.Iic u₁, κ u₁ D ∂ν := setLIntegral_mono_ae' measurableSet_Iic h_ae
            _ = κ u₁ D * ν (Set.Iic u₁) := setLIntegral_const (Set.Iic u₁) (κ u₁ D)
            _ = κ u₁ D * μ S₁ := by rw [Measure.map_apply (hP_meas i) measurableSet_Iic]; rfl
        have hκ_le_Ioc : κ u₁ D * μ S₁₂ ≤ μ (S₁₂ ∩ E) := by
          have h_ae : ∀ᵐ t ∂ν, t ∈ Set.Ioc u₁ u₂ → κ u₁ D ≤ κ t D := by
            filter_upwards [hν_ae] with t ht ht_ioc
            rw [← ofReal_measureReal (measure_ne_top (κ u₁) D),
              ← ofReal_measureReal (measure_ne_top (κ t) D)]
            exact ENNReal.ofReal_le_ofReal (hκ_mono hD_up hD_meas hu₁ ht ht_ioc.1.le)
          calc
            κ u₁ D * μ S₁₂ = κ u₁ D * ν (Set.Ioc u₁ u₂) := by
                rw [Measure.map_apply (hP_meas i) measurableSet_Ioc]; rfl
            _ = ∫⁻ _ in Set.Ioc u₁ u₂, κ u₁ D ∂ν := (setLIntegral_const (Set.Ioc u₁ u₂) _).symm
            _ ≤ ∫⁻ t in Set.Ioc u₁ u₂, κ t D ∂ν := setLIntegral_mono_ae' measurableSet_Ioc h_ae
            _ = μ (S₁₂ ∩ E) := (hκ_disint measurableSet_Ioc hD_meas).symm
        have hκ_le_Iic_real : μ.real (S₁ ∩ E) ≤ (κ u₁).real D * μ.real S₁ := by
          simpa only [Measure.real, ENNReal.toReal_mul] using ENNReal.toReal_mono
            (ENNReal.mul_ne_top (measure_ne_top (κ u₁) D) (measure_ne_top μ S₁)) hκ_le_Iic
        have hκ_le_Ioc_real : (κ u₁).real D * μ.real S₁₂ ≤ μ.real (S₁₂ ∩ E) := by
          simpa only [Measure.real, ENNReal.toReal_mul] using
            ENNReal.toReal_mono (measure_ne_top μ _) hκ_le_Ioc
        have hcross : μ.real (S₁ ∩ E) * μ.real S₁₂ ≤ μ.real (S₁₂ ∩ E) * μ.real S₁ := by
          calc
            μ.real (S₁ ∩ E) * μ.real S₁₂
              ≤ ((κ u₁).real D * μ.real S₁) * μ.real S₁₂ :=
                mul_le_mul_of_nonneg_right hκ_le_Iic_real MeasureTheory.measureReal_nonneg
            _ = μ.real S₁ * ((κ u₁).real D * μ.real S₁₂) := by ring
            _ ≤ μ.real S₁ * μ.real (S₁₂ ∩ E) :=
                mul_le_mul_of_nonneg_left hκ_le_Ioc_real MeasureTheory.measureReal_nonneg
            _ = μ.real (S₁₂ ∩ E) * μ.real S₁ := mul_comm _ _
        have hdisjS : Disjoint S₁ S₁₂ :=
          Set.disjoint_left.mpr fun _ hx₁ hx₁₂ ↦ not_lt.mpr hx₁ hx₁₂.1
        have hunionS : S₂ = S₁ ∪ S₁₂ := by
          ext x; simp only [S₂, S₁, S₁₂, Set.mem_union, Set.mem_ofPred_eq]; constructor
          · intro hx2; rcases le_or_gt (P i x) u₁ with hx1 | hx1
            · exact Or.inl hx1
            · exact Or.inr ⟨hx1, hx2⟩
          · rintro (hx1 | ⟨_, hx2⟩) <;> [exact hx1.trans hu₁₂; exact hx2]
        have hS₂_add : μ.real S₂ = μ.real S₁ + μ.real S₁₂ := by
          rw [hunionS, measureReal_union hdisjS hS₁₂_meas]
        have hSE₂_add : μ.real (S₂ ∩ E) = μ.real (S₁ ∩ E) + μ.real (S₁₂ ∩ E) := by
          rw [show S₂ ∩ E = (S₁ ∩ E) ∪ (S₁₂ ∩ E) by rw [hunionS, Set.union_inter_distrib_right],
            measureReal_union (hdisjS.mono Set.inter_subset_left Set.inter_subset_left)
              (hS₁₂_meas.inter hE_meas)]
        have hcond_eq {S : Set 𝒳} (hS : MeasurableSet S) :
            (μ[|S]).real E = μ.real (S ∩ E) / μ.real S := by
          simp only [Measure.real, ProbabilityTheory.cond_apply hS, ENNReal.toReal_mul,
            ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]
        have hp₁_pos : 0 < μ.real S₁ := ENNReal.toReal_pos hμ₁ (measure_ne_top μ S₁)
        have hp₂_pos : 0 < μ.real S₂ := ENNReal.toReal_pos hμ₂ (measure_ne_top μ S₂)
        change (μ[|S₁]).real E ≤ (μ[|S₂]).real E
        rw [hcond_eq hS₁_meas, hcond_eq hS₂_meas, div_le_div_iff₀ hp₁_pos hp₂_pos,
          hS₂_add, hSE₂_add]
        linarith
  exact ⟨hmono.mono fun _ hu ↦ ⟨hu.1.1.le, hu.1.2⟩, hmono⟩

/-- Expected FDP upper bound for the Benjamini--Hochberg procedure under Positive Regression
Dependence on a Subset (`IsPRDSOn`): if `0 ≤ α`, `P` is measurable, `IsPRDSOn (↑I₀) P μ`, and each
null `P i` (`i ∈ I₀`) satisfies `P i ≤ 1` a.e. and super-uniformity on `[0, 1]`, then the expected
FDP is at most `α * #I₀ / max #ι 1`. -/
theorem integral_bh_fdp_le_of_isPRDSOn {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    (I₀ : Finset ι) {α : ℝ} (hα : 0 ≤ α) {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_prds : IsPRDSOn (↑I₀ : Set ι) P μ)
    (hP_le : ∀ i ∈ I₀, ∀ᵐ x ∂μ, P i x ≤ 1)
    (hP_unif : ∀ i ∈ I₀, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} ≤ u) :
    ∫ x, (#(bhRejectionSet α (fun i ↦ P i x) ∩ I₀) : ℝ) /
        max (#(bhRejectionSet α (fun i ↦ P i x)) : ℝ) 1 ∂μ ≤
      α * (#I₀ : ℝ) / max (Fintype.card ι : ℝ) 1 := by
  classical
  by_cases hι : IsEmpty ι
  · have hI₀ : I₀ = ∅ := Finset.eq_empty_of_isEmpty I₀
    have hem (x : 𝒳) : bhRejectionSet α (fun i ↦ P i x) = ∅ := Finset.eq_empty_of_isEmpty _
    simp [hI₀, hem]
  · rw [not_isEmpty_iff] at hι
    have hmax : max (Fintype.card ι : ℝ) 1 = (Fintype.card ι : ℝ) :=
      max_eq_left (by exact_mod_cast Fintype.card_pos)
    rw [hmax]
    let R : 𝒳 → Finset ι := fun x ↦ bhRejectionSet α (fun i ↦ P i x)
    let K : 𝒳 → ℕ := fun x ↦ bhCount α (fun i ↦ P i x)
    let c : ℝ := α / (Fintype.card ι : ℝ)
    have hc : 0 ≤ c := by positivity
    have hR_meas : Measurable R := measurable_bhRejectionSet α hP_meas
    have hK_meas : Measurable K := measurable_bhCount α hP_meas
    let f_ind : ι → 𝒳 → ℝ := fun i x ↦ if i ∈ R x then (max (#(R x) : ℝ) 1)⁻¹ else 0
    have hf_ind_int (i : ι) : Integrable (f_ind i) μ := by
      have hm_set : MeasurableSet {x | i ∈ R x} :=
        (Set.toFinite {S : Finset ι | i ∈ S}).measurableSet.preimage hR_meas
      have hm : Measurable (f_ind i) := Measurable.ite hm_set
        ((Measurable.of_discrete (f := fun S : Finset ι ↦ (max (#S : ℝ) 1)⁻¹)).comp hR_meas)
        measurable_const
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all μ fun x ↦ ?_)
      have h0 : 0 ≤ f_ind i x := by simp only [f_ind]; split_ifs <;> positivity
      rw [Real.norm_of_nonneg h0]; simp only [f_ind]
      split_ifs <;> [exact inv_le_one_of_one_le₀ (le_max_right _ _); exact zero_le_one]
    have h_fdp_eq (x : 𝒳) :
        (#(R x ∩ I₀) : ℝ) / max (#(R x) : ℝ) 1 = ∑ i ∈ I₀, f_ind i x := by
      have hfilter_eq : R x ∩ I₀ = I₀.filter (· ∈ R x) := by
        rw [Finset.inter_comm, Finset.filter_mem_eq_inter]
      rw [div_eq_mul_inv, hfilter_eq, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ R x <;> simp only [f_ind, hi, ↓reduceIte, Nat.cast_one, Nat.cast_zero,
        one_mul, zero_mul]
    change ∫ x, (#(R x ∩ I₀) : ℝ) / max (#(R x) : ℝ) 1 ∂μ ≤ _
    simp_rw [h_fdp_eq]
    rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ hf_ind_int i]
    have h_each (i : ι) (hi : i ∈ I₀) : ∫ x, f_ind i x ∂μ ≤ c := by
      let V : 𝒳 → ℝ := fun x ↦ (K x : ℝ)
      have hV_meas : Measurable V :=
        (Measurable.of_discrete (f := fun m : ℕ ↦ (m : ℝ))).comp hK_meas
      have hP_Icc : ∀ᵐ x ∂μ, P i x ∈ Set.Icc (0 : ℝ) 1 := by
        filter_upwards [ae_pos_of_superUniform (hP_unif i hi), hP_le i hi] with x hx0 hx1
        exact ⟨hx0.le, hx1⟩
      have hcond : ∀ r > 0, MonotoneOn (fun u ↦ (μ[|{x | P i x ≤ u}]).real {x | V x < r})
          (Set.Icc (0 : ℝ) 1) := fun r _ ↦ by
        let D : Set (ι → ℝ) := {p : ι → ℝ | (bhCount α p : ℝ) < r}
        have hD_up : IsUpperSet D := fun p q hpq (hp : (bhCount α p : ℝ) < r) ↦
          lt_of_le_of_lt (Nat.cast_le.mpr (bhCount_anti_pvalues α hpq)) hp
        have hD_meas : MeasurableSet D := measurableSet_lt
          ((Measurable.of_discrete (f := fun m : ℕ ↦ (m : ℝ))).comp
            (measurable_bhCount α measurable_pi_apply)) measurable_const
        simpa [D, V, K] using (hP_prds.monotoneOn_cond hi hP_meas hP_Icc hD_up hD_meas).2
      have h_ae_eq :
          f_ind i =ᵐ[μ] fun x ↦ if P i x ≤ c * V x then (V x)⁻¹ else 0 := by
        filter_upwards [ae_pos_of_superUniform (hP_unif i hi)] with x hx0
        have h_mul : c * V x = bhThreshold ι α (K x) := by simp only [c, V, bhThreshold_def]; ring
        have hmem_iff : i ∈ R x ↔ 0 < K x ∧ P i x ≤ bhThreshold ι α (K x) := by
          simp only [R, K, bhRejectionSet_def, bhCount_def, mem_stepUpSet_iff]
        rw [h_mul]
        by_cases hiR : i ∈ R x
        · have hmem := hmem_iff.mp hiR
          have hmax_R : max (#(R x) : ℝ) 1 = (K x : ℝ) := by
            rw [card_bhRejectionSet hα _]; exact max_eq_left (by exact_mod_cast hmem.1)
          simp only [f_ind, hiR, ↓reduceIte, hmem.2, hmax_R, V]
        · have hnot_le : ¬ P i x ≤ bhThreshold ι α (K x) := fun hle ↦ by
            by_cases hK0 : K x = 0
            · have hτ0 : bhThreshold ι α 0 = 0 := by simp [bhThreshold_def]
              rw [hK0, hτ0] at hle; linarith
            · exact hiR (hmem_iff.mpr ⟨Nat.pos_of_ne_zero hK0, hle⟩)
          simp [f_ind, hiR, hnot_le]
      rw [integral_congr_ae h_ae_eq]
      exact integral_inv_le_of_superUniform_Icc_cond_monotoneOn (hP_meas i) hV_meas
        (fun x ↦ Nat.cast_nonneg _) (hP_le i hi) (hP_unif i hi) hc hcond
    calc
      ∑ i ∈ I₀, ∫ x, f_ind i x ∂μ ≤ ∑ _i ∈ I₀, c := Finset.sum_le_sum h_each
      _ = α * (#I₀ : ℝ) / (Fintype.card ι : ℝ) := by
          simp only [Finset.sum_const, nsmul_eq_mul, c]; ring

/-- Benjamini--Yekutieli FDR control under `IsPRDSOn`, specialized to `Statistics.fdr`. -/
theorem fdr_bhRejectionSet_le_of_isPRDSOn {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝒳] (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 0 ≤ α) {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_prds : IsPRDSOn (↑(trueNulls H μ) : Set ι) P μ)
    (hP_le : ∀ i ∈ trueNulls H μ, ∀ᵐ x ∂μ, P i x ≤ 1)
    (hP_unif : ∀ i ∈ trueNulls H μ, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} ≤ u) :
    fdr H μ (fun x ↦ bhRejectionSet α (fun i ↦ P i x)) ≤
      α * (#(trueNulls H μ) : ℝ) / max (Fintype.card ι : ℝ) 1 := by
  simpa [fdr_def, fdp_def, falseDiscoveries_def] using
    integral_bh_fdp_le_of_isPRDSOn (trueNulls H μ) hα hP_meas hP_prds hP_le hP_unif

end PRDS

/-! ### Correlated non-vacuity witness -/

section Witness

/-- Non-vacuity witness on a genuinely dependent (`¬ IndepFun`) model: on `Fin 2` with
`uniformUnitIntervalMeasure` and comonotonic `p`-values `P _ x := x`, `P 0` and `P 1` are not
independent, yet `IsPRDSOn` holds on `Finset.univ` and Benjamini--Hochberg at `α = 1/2` controls
`fdr ≤ 1/4`. -/
theorem prdsComonotoneWitness_fdr_le :
    let μ := uniformUnitIntervalMeasure
    let P : Fin 2 → ℝ → ℝ := fun _ x ↦ x
    let H : Fin 2 → Set (Measure ℝ) := fun i ↦ if i = 0 then {μ} else ∅
    Nontrivial (Fin 2) ∧ ¬ IndepFun (P 0) (P 1) μ ∧
      IsPRDSOn (↑(Finset.univ : Finset (Fin 2))) P μ ∧
      (∀ i ∈ trueNulls H μ, ∀ᵐ x ∂μ, P i x ≤ 1) ∧
      (∀ i ∈ trueNulls H μ, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} = u) ∧
      fdr H μ (fun x ↦ bhRejectionSet (1 / 2 : ℝ) (fun i ↦ P i x)) ≤ (1 / 4 : ℝ) := by
  intro μ P H
  have hnot_indep : ¬ IndepFun (P 0) (P 1) μ := by
    intro hind
    have hmul := hind.measure_inter_preimage_eq_mul (Set.Iic (1 / 2 : ℝ)) (Set.Iic (1 / 2 : ℝ))
      measurableSet_Iic measurableSet_Iic
    change μ (Set.Iic (1 / 2 : ℝ) ∩ Set.Iic (1 / 2 : ℝ)) =
      μ (Set.Iic (1 / 2 : ℝ)) * μ (Set.Iic (1 / 2 : ℝ)) at hmul
    rw [Set.inter_self] at hmul
    have hreal : μ.real (Set.Iic (1 / 2 : ℝ)) =
        μ.real (Set.Iic (1 / 2 : ℝ)) * μ.real (Set.Iic (1 / 2 : ℝ)) := by
      simpa [Measure.real, ENNReal.toReal_mul] using congrArg ENNReal.toReal hmul
    rw [uniformUnitIntervalMeasure_real_Iic ⟨by norm_num, by norm_num⟩] at hreal
    norm_num at hreal
  have hPRDS : IsPRDSOn (↑(Finset.univ : Finset (Fin 2))) P μ := by
    rw [isPRDSOn_iff]; intro i _
    have hsingle := IsPRDSOn.of_indepFun_monotone i (fun _ ↦ measurable_id) measurable_const
      (indepFun_const_right (μ := μ) (P i) ()) (Φ := fun (p : ℝ × Unit) _ ↦ p.1)
      (Measurable.of_eval fun _ ↦ measurable_fst) Filter.EventuallyEq.rfl
      (fun _ _ _ _ _ huv _ ↦ huv)
    exact (isPRDSOn_iff _ _ _).mp hsingle i rfl
  have hle1 : ∀ i ∈ trueNulls H μ, ∀ᵐ x ∂μ, P i x ≤ 1 := fun _ _ ↦ by
    have hae : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1 := by
      rw [show μ = uniformUnitIntervalMeasure from rfl, uniformUnitIntervalMeasure_def]
      exact ProbabilityTheory.ae_cond_mem measurableSet_Icc
    exact hae.mono fun _ hx ↦ hx.2
  have hunif : ∀ i ∈ trueNulls H μ, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} = u :=
    fun _ _ _ hu ↦ uniformUnitIntervalMeasure_real_Iic hu
  have htrue : trueNulls H μ = {0} := by
    ext i; fin_cases i <;> simp [mem_trueNulls_iff, H]
  have hfdr : fdr H μ (fun x ↦ bhRejectionSet (1 / 2 : ℝ) (fun i ↦ P i x)) ≤ (1 / 4 : ℝ) := by
    have hbound := fdr_bhRejectionSet_le_of_isPRDSOn H (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (fun _ ↦ measurable_id)
      (hPRDS.mono (Finset.coe_subset.mpr (Finset.subset_univ _)))
      hle1 (fun i hi u hu ↦ (hunif i hi u hu).le)
    rw [htrue] at hbound; norm_num at hbound; exact hbound
  exact ⟨inferInstance, hnot_indep, hPRDS, hle1, hunif, hfdr⟩

end Witness

end Statistics
