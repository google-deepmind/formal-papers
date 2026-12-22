module

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Kernel.Composition.Power

import PaperLib.Probability.Coupling.MaximalCoupling
import PaperLib.Probability.MarkovChain.FosterDrift
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Weighted Total-Variation Harris Ergodicity for Markov Kernels and Semigroups

This module develops Hairer–Mattingly's weighted total-variation contraction and Harris ergodic
theory for discrete-time Markov kernels and continuous-time Markov semigroups on arbitrary
measurable spaces without topological or countability assumptions:

1. **Weighted total-variation distance** (`ProbabilityTheory.weightedTVDist`): dual supremum over
   measurable observables `|h| ≤ W`, exact Jordan–Hahn representation against `(μ - μ ⊓ ν) +
   (ν - μ ⊓ ν)`, linearity in affine weights `1 + β * V`, faithfulness on finite measures when
   `1 ≤ W`, triangle inequality, and weight-comparison bounds.
2. **Discrete-time Hairer–Mattingly contraction and Harris ergodicity**: under Foster–Lyapunov
   geometric drift `∫ V ∂(κ x) ≤ γ * V x + K` (`γ ∈ [0, 1)`, `K ≥ 0`) and small-set Doeblin
   minorization `IsSmallSetDoeblinMinorized κ {x | V x ≤ R} α ν` (`R > 2 * K / (1 - γ)`,
   `α > 0`), contraction of `weightedTVDist (1 + β₀ * V)` along `μ ↦ μ.bind κ`, existence and
   unconditional uniqueness of the `κ`-invariant probability measure `π`, invariant moment bound
   `∫ V ∂π ≤ K / (1 - γ)`, and geometric ergodicity in `weightedTVDist (1 + V)`.
3. **Continuous-time Markov semigroups** (`ProbabilityTheory.IsMarkovSemigroup`): semigroup
   lifting of the discrete-time Hairer–Mattingly theorem under finite-horizon exponential drift
   and skeleton minorization at step `T > 0`, yielding a unique semigroup-invariant probability
   measure `π` with `∫ V ∂π ≤ b / δ`, exponential convergence in `weightedTVDist V`, and a
   weight-comparison corollary.
4. **Reset semigroup and nontrivial witnesses**: `ProbabilityTheory.resetSemigroup` on arbitrary
   measurable spaces, a concrete nonconstant-weight exponential-ergodicity witness on `Bool`, and
   negative witnesses on `Bool` refuting uniqueness without drift/minorization and refuting the
   semigroup identity law.

## Main declarations

* `ProbabilityTheory.weightedTVDist`, `ProbabilityTheory.weightedTVDist_eq_integral_sub_inf`,
  `ProbabilityTheory.weightedTVDist_one`, `ProbabilityTheory.weightedTVDist_one_add_mul`,
  `ProbabilityTheory.weightedTVDist_triangle`, `ProbabilityTheory.weightedTVDist_eq_zero_iff`,
  `ProbabilityTheory.weightedTVDist_le_mul_of_le_mul`,
  `ProbabilityTheory.weightedTVDist_le_inv_mul_of_mul_le`: weighted total-variation distance and
  its Jordan–Hahn duality and comparison API.
* `ProbabilityTheory.weightedTVDist_comp_contraction_of_drift_minorization`,
  `ProbabilityTheory.integrable_and_integral_le_of_drift_invariant`,
  `ProbabilityTheory.existsUnique_invariant_of_drift_minorization`,
  `ProbabilityTheory.weightedTVDist_pow_invariant_le_of_drift_minorization`,
  `ProbabilityTheory.existsUnique_invariant_geometric_ergodic_of_drift_minorization`:
  Hairer–Mattingly contraction and discrete-time Harris geometric ergodicity.
* `ProbabilityTheory.IsMarkovSemigroup`,
  `ProbabilityTheory.existsUnique_invariant_of_semigroup_drift_minorization`,
  `ProbabilityTheory.existsUnique_invariant_exponential_ergodic_of_semigroup_drift_minorization`,
  `ProbabilityTheory.weightedTVDist_exponential_decay_of_weight_equiv`: continuous-time Markov
  semigroup lifting and weight-comparison exponential decay.
* `ProbabilityTheory.resetSemigroup`, `ProbabilityTheory.isMarkovSemigroup_resetSemigroup`,
  `ProbabilityTheory.exists_isMarkovSemigroup_exponential_ergodic_bool`,
  `ProbabilityTheory.not_unique_invariant_const_id_bool`,
  `ProbabilityTheory.not_isMarkovSemigroup_const_dirac_bool`: continuous-time reset semigroup and
  nontrivial positive and negative witnesses.

## References

* Mark Gluzman, *Processing Network Controls via Deep Reinforcement Learning*, arXiv:2205.02119
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Weighted Total-Variation Distance -/

section WeightedTVDist

variable {S : Type*} [MeasurableSpace S]

/-- **Weighted total-variation distance** between two measures `μ, ν` on `S` with respect to a
weight function `W : S → ℝ`:
`weightedTVDist W μ ν = sup { |∫ h dμ - ∫ h dν| : h measurable, ∀ x, |h x| ≤ W x }`. -/
def weightedTVDist (W : S → ℝ) (μ ν : Measure S) : ℝ :=
  sSup {r : ℝ | ∃ h : S → ℝ, Measurable h ∧ (∀ x, |h x| ≤ W x) ∧
    r = |∫ x, h x ∂μ - ∫ x, h x ∂ν|}

/-- Definitional unfolding of `ProbabilityTheory.weightedTVDist`. -/
theorem weightedTVDist_def (W : S → ℝ) (μ ν : Measure S) :
    weightedTVDist W μ ν =
      sSup {r : ℝ | ∃ h : S → ℝ, Measurable h ∧ (∀ x, |h x| ≤ W x) ∧
        r = |∫ x, h x ∂μ - ∫ x, h x ∂ν|} := rfl

/-- The weighted total-variation distance is always nonnegative. -/
@[simp]
theorem weightedTVDist_nonneg (W : S → ℝ) (μ ν : Measure S) : 0 ≤ weightedTVDist W μ ν :=
  Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ abs_nonneg _

/-- The weighted total-variation distance from a measure to itself vanishes. -/
@[simp]
theorem weightedTVDist_self (W : S → ℝ) (μ : Measure S) : weightedTVDist W μ μ = 0 := by
  refine le_antisymm ?_ (weightedTVDist_nonneg W μ μ)
  rw [weightedTVDist_def]
  exact Real.sSup_le (fun _ ⟨_, _, _, hr⟩ ↦ by simp [hr]) le_rfl

/-- Symmetry of the weighted total-variation distance. -/
theorem weightedTVDist_symm (W : S → ℝ) (μ ν : Measure S) :
    weightedTVDist W μ ν = weightedTVDist W ν μ := by
  simp only [weightedTVDist_def, abs_sub_comm]

private lemma abs_sub_integral_le_of_le_weight {W : S → ℝ} {μ ν : Measure S}
    (hWμ : Integrable W μ) (hWν : Integrable W ν) {h : S → ℝ} (hm : Measurable h)
    (hle : ∀ x, |h x| ≤ W x) :
    |∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ ∫ x, W x ∂μ + ∫ x, W x ∂ν :=
  (abs_sub _ _).trans <| add_le_add
    (abs_integral_le_integral_abs.trans <|
      integral_mono (hWμ.mono' hm.aestronglyMeasurable (ae_of_all _ hle)).norm hWμ hle)
    (abs_integral_le_integral_abs.trans <|
      integral_mono (hWν.mono' hm.aestronglyMeasurable (ae_of_all _ hle)).norm hWν hle)

private lemma bddAbove_weightedTVDist_set {W : S → ℝ} {μ ν : Measure S}
    (hWμ : Integrable W μ) (hWν : Integrable W ν) :
    BddAbove {r : ℝ | ∃ h : S → ℝ, Measurable h ∧ (∀ x, |h x| ≤ W x) ∧
      r = |∫ x, h x ∂μ - ∫ x, h x ∂ν|} :=
  ⟨∫ x, W x ∂μ + ∫ x, W x ∂ν, fun _ ⟨_, hm, hle, hr⟩ ↦
    hr ▸ abs_sub_integral_le_of_le_weight hWμ hWν hm hle⟩

/-- Every measurable observable `h` with `|h x| ≤ W x` satisfies
`|∫ h ∂μ - ∫ h ∂ν| ≤ weightedTVDist W μ ν` whenever `W` is integrable against `μ` and `ν`. -/
theorem abs_integral_sub_le_weightedTVDist {W : S → ℝ} {μ ν : Measure S}
    (hWμ : Integrable W μ) (hWν : Integrable W ν) {h : S → ℝ} (hm : Measurable h)
    (hle : ∀ x, |h x| ≤ W x) :
    |∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ weightedTVDist W μ ν :=
  le_csSup (bddAbove_weightedTVDist_set hWμ hWν) ⟨h, hm, hle, rfl⟩

/-- Crude moment upper bound `weightedTVDist W μ ν ≤ ∫ W ∂μ + ∫ W ∂ν`. -/
theorem weightedTVDist_le_add_integral {W : S → ℝ} {μ ν : Measure S}
    (hW0 : ∀ x, 0 ≤ W x) (hWμ : Integrable W μ) (hWν : Integrable W ν) :
    weightedTVDist W μ ν ≤ ∫ x, W x ∂μ + ∫ x, W x ∂ν :=
  Real.sSup_le (fun _ ⟨_, hm, hle, hr⟩ ↦ hr ▸ abs_sub_integral_le_of_le_weight hWμ hWν hm hle)
    (add_nonneg (integral_nonneg hW0) (integral_nonneg hW0))

/-- Universal upper-bound characterization of `weightedTVDist W μ ν` for `0 ≤ b`. -/
theorem weightedTVDist_le_iff {W : S → ℝ} {μ ν : Measure S}
    (hWμ : Integrable W μ) (hWν : Integrable W ν) {b : ℝ} (hb : 0 ≤ b) :
    weightedTVDist W μ ν ≤ b ↔
      ∀ h : S → ℝ, Measurable h → (∀ x, |h x| ≤ W x) →
        |∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ b :=
  ⟨fun hle _ hm hW ↦ (abs_integral_sub_le_weightedTVDist hWμ hWν hm hW).trans hle,
    fun hall ↦ Real.sSup_le (fun _ ⟨h, hm, hW, hr⟩ ↦ hr ▸ hall h hm hW) hb⟩

/-- **Triangle inequality** for `weightedTVDist`. -/
theorem weightedTVDist_triangle {W : S → ℝ} {μ₁ μ₂ μ₃ : Measure S}
    (hW1 : Integrable W μ₁) (hW2 : Integrable W μ₂) (hW3 : Integrable W μ₃) :
    weightedTVDist W μ₁ μ₃ ≤ weightedTVDist W μ₁ μ₂ + weightedTVDist W μ₂ μ₃ := by
  refine (weightedTVDist_le_iff hW1 hW3
    (add_nonneg (weightedTVDist_nonneg W μ₁ μ₂) (weightedTVDist_nonneg W μ₂ μ₃))).mpr
    fun h hm hle ↦ ?_
  calc |∫ x, h x ∂μ₁ - ∫ x, h x ∂μ₃|
      = |(∫ x, h x ∂μ₁ - ∫ x, h x ∂μ₂) + (∫ x, h x ∂μ₂ - ∫ x, h x ∂μ₃)| := by ring_nf
    _ ≤ |∫ x, h x ∂μ₁ - ∫ x, h x ∂μ₂| + |∫ x, h x ∂μ₂ - ∫ x, h x ∂μ₃| := abs_add_le _ _
    _ ≤ weightedTVDist W μ₁ μ₂ + weightedTVDist W μ₂ μ₃ :=
      add_le_add (abs_integral_sub_le_weightedTVDist hW1 hW2 hm hle)
        (abs_integral_sub_le_weightedTVDist hW2 hW3 hm hle)

/-- Monotonicity of `weightedTVDist` in the weight function. -/
theorem weightedTVDist_mono_weight {W₁ W₂ : S → ℝ} {μ ν : Measure S}
    (hW₁ : Integrable W₁ μ) (hW₁' : Integrable W₁ ν)
    (hW₂ : Integrable W₂ μ) (hW₂' : Integrable W₂ ν) (hle : ∀ x, W₁ x ≤ W₂ x) :
    weightedTVDist W₁ μ ν ≤ weightedTVDist W₂ μ ν :=
  (weightedTVDist_le_iff hW₁ hW₁' (weightedTVDist_nonneg W₂ μ ν)).mpr fun _ hm hbound ↦
    abs_integral_sub_le_weightedTVDist hW₂ hW₂' hm fun x ↦ (hbound x).trans (hle x)

/-- Positive homogeneity of `weightedTVDist` in the weight function: for `0 ≤ c`,
`weightedTVDist (fun x ↦ c * W x) μ ν = c * weightedTVDist W μ ν`. -/
theorem weightedTVDist_const_mul {W : S → ℝ} {μ ν : Measure S} {c : ℝ} (hc : 0 ≤ c)
    (hWμ : Integrable W μ) (hWν : Integrable W ν) :
    weightedTVDist (fun x ↦ c * W x) μ ν = c * weightedTVDist W μ ν := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp only [zero_mul]
    refine le_antisymm ((weightedTVDist_le_iff (integrable_zero _ _ _) (integrable_zero _ _ _)
      le_rfl).mpr fun h _ hle ↦ ?_) (weightedTVDist_nonneg _ μ ν)
    simp [show h = 0 from funext fun x ↦ abs_nonpos_iff.mp (hle x)]
  · refine le_antisymm ?_ ?_
    · refine (weightedTVDist_le_iff (hWμ.const_mul c) (hWν.const_mul c)
        (mul_nonneg hc (weightedTVDist_nonneg W μ ν))).mpr fun h hm hle ↦ ?_
      have hdiv : ∀ x, |c⁻¹ * h x| ≤ W x := fun x ↦ by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hcpos)]
        exact (inv_mul_le_iff₀ hcpos).mpr (hle x)
      have hbound := abs_integral_sub_le_weightedTVDist hWμ hWν (hm.const_mul c⁻¹) hdiv
      rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.mpr hcpos)] at hbound
      exact (inv_mul_le_iff₀ hcpos).mp hbound
    · refine (le_inv_mul_iff₀ hcpos).mp <| (weightedTVDist_le_iff hWμ hWν
        (mul_nonneg (inv_nonneg.mpr hc) (weightedTVDist_nonneg _ μ ν))).mpr fun h hm hle ↦ ?_
      have hmul : ∀ x, |c * h x| ≤ c * W x := fun x ↦ by
        rw [abs_mul, abs_of_pos hcpos]; exact mul_le_mul_of_nonneg_left (hle x) hc
      have hbound := abs_integral_sub_le_weightedTVDist (hWμ.const_mul c) (hWν.const_mul c)
        (hm.const_mul c) hmul
      rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul, abs_of_pos hcpos] at hbound
      exact (le_inv_mul_iff₀ hcpos).mpr (by linarith)

/-- Weight comparison: if `W₁ ≤ C * W₂` with `0 ≤ C`, then
`weightedTVDist W₁ μ ν ≤ C * weightedTVDist W₂ μ ν`. -/
theorem weightedTVDist_le_mul_of_le_mul {W₁ W₂ : S → ℝ} {μ ν : Measure S} {C : ℝ} (hC : 0 ≤ C)
    (hW₁ : Integrable W₁ μ) (hW₁' : Integrable W₁ ν)
    (hW₂ : Integrable W₂ μ) (hW₂' : Integrable W₂ ν) (hle : ∀ x, W₁ x ≤ C * W₂ x) :
    weightedTVDist W₁ μ ν ≤ C * weightedTVDist W₂ μ ν :=
  (weightedTVDist_mono_weight hW₁ hW₁' (hW₂.const_mul C) (hW₂'.const_mul C) hle).trans_eq
    (weightedTVDist_const_mul hC hW₂ hW₂')

/-- Weight comparison: if `c * W₁ ≤ W₂` with `0 < c`, then
`weightedTVDist W₁ μ ν ≤ c⁻¹ * weightedTVDist W₂ μ ν`. -/
theorem weightedTVDist_le_inv_mul_of_mul_le {W₁ W₂ : S → ℝ} {μ ν : Measure S} {c : ℝ} (hc : 0 < c)
    (hW₁ : Integrable W₁ μ) (hW₁' : Integrable W₁ ν)
    (hW₂ : Integrable W₂ μ) (hW₂' : Integrable W₂ ν) (hle : ∀ x, c * W₁ x ≤ W₂ x) :
    weightedTVDist W₁ μ ν ≤ c⁻¹ * weightedTVDist W₂ μ ν :=
  weightedTVDist_le_mul_of_le_mul (inv_nonneg.mpr hc.le) hW₁ hW₁' hW₂ hW₂' fun x ↦
    (le_inv_mul_iff₀ hc).mpr (hle x)

/-- **Exact Jordan–Hahn representation of `weightedTVDist`**: for finite measures `μ, ν` and a
measurable nonnegative weight `W` integrable against both `μ` and `ν`,
`weightedTVDist W μ ν = ∫ x, W x ∂(μ - μ ⊓ ν) + ∫ x, W x ∂(ν - μ ⊓ ν)`. -/
theorem weightedTVDist_eq_integral_sub_inf {W : S → ℝ} {μ ν : Measure S}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hW : Measurable W) (hW0 : ∀ x, 0 ≤ W x)
    (hWμ : Integrable W μ) (hWν : Integrable W ν) :
    weightedTVDist W μ ν = ∫ x, W x ∂(μ - μ ⊓ ν) + ∫ x, W x ∂(ν - μ ⊓ ν) := by
  set σ : Measure S := μ ⊓ ν
  have : IsFiniteMeasure σ := isFiniteMeasure_of_le μ inf_le_left
  set P : Measure S := μ - σ; set N : Measure S := ν - σ
  have hμ_eq : σ + P = μ := add_comm σ P ▸ Measure.sub_add_cancel_of_le inf_le_left
  have hν_eq : σ + N = ν := add_comm σ N ▸ Measure.sub_add_cancel_of_le inf_le_right
  have hWσ : Integrable W σ := hWμ.mono_measure inf_le_left
  have hWP : Integrable W P := hWμ.mono_measure Measure.sub_le
  have hWN : Integrable W N := hWν.mono_measure Measure.sub_le
  refine le_antisymm ?_ ?_
  · refine (weightedTVDist_le_iff hWμ hWν
      (add_nonneg (integral_nonneg hW0) (integral_nonneg hW0))).mpr fun h hm hle ↦ ?_
    have hhσ := hWσ.mono' hm.aestronglyMeasurable (ae_of_all _ hle)
    have hhP := hWP.mono' hm.aestronglyMeasurable (ae_of_all _ hle)
    have hhN := hWN.mono' hm.aestronglyMeasurable (ae_of_all _ hle)
    rw [show ∫ x, h x ∂μ - ∫ x, h x ∂ν = ∫ x, h x ∂P - ∫ x, h x ∂N by
      rw [← hμ_eq, ← hν_eq, integral_add_measure hhσ hhP, integral_add_measure hhσ hhN]; ring]
    exact abs_sub_integral_le_of_le_weight hWP hWN hm hle
  · classical
    obtain ⟨E, hE, hPE, hNEc⟩ := mutuallySingular_sub_inf (μ := μ) (ν := ν)
    let h : S → ℝ := fun x ↦ if x ∈ E then -W x else W x
    have hm : Measurable h := Measurable.ite hE hW.neg hW
    have hle : ∀ x, |h x| ≤ W x := fun x ↦ by
      dsimp only [h]; split_ifs <;> simp [abs_of_nonneg (hW0 x)]
    have hhσ := hWσ.mono' hm.aestronglyMeasurable (ae_of_all _ hle)
    have hhP := hWP.mono' hm.aestronglyMeasurable (ae_of_all _ hle)
    have hhN := hWN.mono' hm.aestronglyMeasurable (ae_of_all _ hle)
    have hP_eq : ∫ x, h x ∂P = ∫ x, W x ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [show ∀ᵐ x ∂P, x ∉ E by rw [ae_iff]; simpa using hPE] with x hx
      simp [h, hx]
    have hN_eq : ∫ x, h x ∂N = -∫ x, W x ∂N := by
      rw [← integral_neg]; refine integral_congr_ae ?_
      filter_upwards [show ∀ᵐ x ∂N, x ∈ E by rw [ae_iff]; simpa [N, Set.compl_def] using hNEc]
        with x hx
      simp [h, hx]
    have hdiff : ∫ x, h x ∂μ - ∫ x, h x ∂ν = ∫ x, W x ∂P + ∫ x, W x ∂N := by
      rw [← hμ_eq, ← hν_eq, integral_add_measure hhσ hhP, integral_add_measure hhσ hhN,
        hP_eq, hN_eq]; ring
    calc ∫ x, W x ∂P + ∫ x, W x ∂N
        = |∫ x, h x ∂μ - ∫ x, h x ∂ν| := by
          rw [hdiff, abs_of_nonneg (add_nonneg (integral_nonneg hW0) (integral_nonneg hW0))]
      _ ≤ weightedTVDist W μ ν := abs_integral_sub_le_weightedTVDist hWμ hWν hm hle

/-- With constant unit weight `W ≡ 1`, `weightedTVDist` coincides with `MeasureTheory.tvDist`. -/
@[simp]
theorem weightedTVDist_one (μ ν : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    weightedTVDist (fun _ : S ↦ (1 : ℝ)) μ ν = tvDist μ ν := by
  rw [weightedTVDist_eq_integral_sub_inf measurable_const (fun _ ↦ zero_le_one)
    (integrable_const 1) (integrable_const 1), integral_const, integral_const,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, tvDist_eq_sub_inf_real_univ_add]

/-- When `1 ≤ W` pointwise, `weightedTVDist W` dominates the unweighted total-variation distance. -/
theorem tvDist_le_weightedTVDist {W : S → ℝ} {μ ν : Measure S}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hW1 : ∀ x, 1 ≤ W x)
    (hWμ : Integrable W μ) (hWν : Integrable W ν) :
    tvDist μ ν ≤ weightedTVDist W μ ν :=
  weightedTVDist_one μ ν ▸
    weightedTVDist_mono_weight (integrable_const 1) (integrable_const 1) hWμ hWν hW1

/-- Faithfulness of `weightedTVDist`: for finite measures `μ, ν` and a weight `W ≥ 1` integrable
against both `μ` and `ν`, `weightedTVDist W μ ν = 0` iff `μ = ν`. -/
theorem weightedTVDist_eq_zero_iff {W : S → ℝ} {μ ν : Measure S}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hW1 : ∀ x, 1 ≤ W x)
    (hWμ : Integrable W μ) (hWν : Integrable W ν) :
    weightedTVDist W μ ν = 0 ↔ μ = ν :=
  ⟨fun h0 ↦ tvDist_eq_zero_iff.mp <|
    le_antisymm (h0 ▸ tvDist_le_weightedTVDist hW1 hWμ hWν) tvDist_nonneg,
    fun h ↦ h ▸ weightedTVDist_self W μ⟩

/-- Affine-weight decomposition: for finite measures `μ, ν`, measurable `V ≥ 0` integrable against
both, and `0 ≤ β`, `weightedTVDist (1 + β * V) μ ν = tvDist μ ν + β * weightedTVDist V μ ν`. -/
theorem weightedTVDist_one_add_mul {V : S → ℝ} {μ ν : Measure S} {β : ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    (hβ : 0 ≤ β) (hVμ : Integrable V μ) (hVν : Integrable V ν) :
    weightedTVDist (fun x ↦ 1 + β * V x) μ ν = tvDist μ ν + β * weightedTVDist V μ ν := by
  have : IsFiniteMeasure (μ - μ ⊓ ν) := isFiniteMeasure_of_le μ Measure.sub_le
  have : IsFiniteMeasure (ν - μ ⊓ ν) := isFiniteMeasure_of_le ν Measure.sub_le
  rw [weightedTVDist_eq_integral_sub_inf (W := fun x ↦ 1 + β * V x)
      (measurable_const.add (hV.const_mul β)) (fun x ↦ by linarith [mul_nonneg hβ (hV0 x)])
      ((integrable_const 1).add (hVμ.const_mul β)) ((integrable_const 1).add (hVν.const_mul β)),
    weightedTVDist_eq_integral_sub_inf hV hV0 hVμ hVν, tvDist_eq_sub_inf_real_univ_add,
    integral_add (integrable_const 1) ((hVμ.mono_measure Measure.sub_le).const_mul β),
    integral_add (integrable_const 1) ((hVν.mono_measure Measure.sub_le).const_mul β),
    integral_const, integral_const, integral_const_mul, integral_const_mul,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  ring

end WeightedTVDist

/-! ### 2. Hairer–Mattingly Contraction and Discrete-Time Harris Ergodicity -/

section HairerMattingly

variable {S : Type*} [MeasurableSpace S]

private lemma integrable_comp_of_drift {κ : Kernel S S}
    {V : S → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x) {γ K : ℝ}
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γ * V x + K)
    {μ : Measure S} [IsFiniteMeasure μ] (hVμ : Integrable V μ) :
    Integrable V (κ ∘ₘ μ) := by
  refine (Measure.integrable_comp_iff hV.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun x ↦ (hdrift x).1, ?_⟩
  have hsm : AEStronglyMeasurable (fun x ↦ ∫ y, ‖V y‖ ∂κ x) μ :=
    hV.norm.stronglyMeasurable.integral_kernel.aestronglyMeasurable
  have hdom : Integrable (fun x ↦ γ * V x + K) μ := (hVμ.const_mul γ).add (integrable_const K)
  refine hdom.mono' hsm (ae_of_all _ fun x ↦ ?_)
  have hnorm_eq : (∫ y, ‖V y‖ ∂κ x) = ∫ y, V y ∂κ x :=
    integral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (hV0 y)])
  rw [Real.norm_eq_abs, hnorm_eq, abs_of_nonneg (integral_nonneg hV0)]
  exact (hdrift x).2

private lemma integral_comp_measure {κ : Kernel S S}
    {μ : Measure S} {f : S → ℝ} (hf : Integrable f (κ ∘ₘ μ)) :
    ∫ z, f z ∂(κ ∘ₘ μ) = ∫ x, ∫ y, f y ∂κ x ∂μ := by
  have hcomp : κ ∘ₘ μ = (κ ∘ₖ Kernel.const Unit μ) () := Measure.comp_eq_comp_const_apply
  rw [hcomp] at hf ⊢
  simpa only [Kernel.const_apply] using Kernel.integral_comp hf

private lemma integrable_comp_pow_and_drift {κ : Kernel S S} [IsMarkovKernel κ]
    {V : S → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x) {γ K : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK0 : 0 ≤ K)
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γ * V x + K)
    (x₀ : S) (n : ℕ) :
    Integrable V ((κ ^ n) x₀) ∧ ∫ y, V y ∂((κ ^ n) x₀) ≤ γ ^ n * V x₀ + K / (1 - γ) := by
  induction n with
  | zero =>
    have h0 : (κ ^ 0 : Kernel S S) x₀ = Measure.dirac x₀ := by
      simp [Kernel.one_def, Kernel.id_apply]
    rw [h0, pow_zero, one_mul]
    refine ⟨integrable_dirac' hV.stronglyMeasurable (by simp), ?_⟩
    rw [integral_dirac' V x₀ hV.stronglyMeasurable]
    linarith [div_nonneg hK0 (sub_pos.mpr hγ1).le]
  | succ n ih =>
    have hstep : (κ ^ (n + 1) : Kernel S S) x₀ = κ ∘ₘ ((κ ^ n) x₀) := by
      rw [pow_succ']
      exact Kernel.comp_apply κ (κ ^ n) x₀
    rw [hstep]
    have hint : Integrable V (κ ∘ₘ ((κ ^ n) x₀)) :=
      integrable_comp_of_drift hV hV0 hdrift ih.1
    refine ⟨hint, ?_⟩
    rw [integral_comp_measure hint]
    have hdom : Integrable (fun y ↦ γ * V y + K) ((κ ^ n) x₀) :=
      (ih.1.const_mul γ).add (integrable_const K)
    have h1 : ∫ y, ∫ z, V z ∂κ y ∂((κ ^ n) x₀) ≤ ∫ y, (γ * V y + K) ∂((κ ^ n) x₀) :=
      integral_mono (by
        have h' : Integrable V ((κ ∘ₖ Kernel.const Unit ((κ ^ n) x₀)) ()) := by
          rwa [← Measure.comp_eq_comp_const_apply]
        simpa [Kernel.const_apply] using h'.integral_comp) hdom fun y ↦ (hdrift y).2
    rw [integral_add (ih.1.const_mul γ) (integrable_const K), integral_const_mul,
      integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at h1
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
    have h2 : γ * (γ ^ n * V x₀ + K / (1 - γ)) + K = γ ^ (n + 1) * V x₀ + K / (1 - γ) := by
      rw [pow_succ']
      field_simp [h1γ.ne']
      ring
    linarith [mul_le_mul_of_nonneg_left ih.2 hγ0]

private lemma pointwise_hairer_mattingly_contraction {κ : Kernel S S} [IsMarkovKernel κ]
    {V : S → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    {γ K R α : ℝ} {ν : Measure S}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK0 : 0 ≤ K) (hR : 2 * K / (1 - γ) < R)
    (hα0 : 0 < α)
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γ * V x + K)
    (hmin : IsSmallSetDoeblinMinorized κ {x | V x ≤ R} α ν) :
    let β₀ : ℝ := α / (2 * (K + 1))
    let γbar : ℝ := γ + 2 * K / R
    let ρ : ℝ := max ((2 + β₀ * γbar * R) / (2 + β₀ * R)) (max (1 - α / 2) γ)
    0 < β₀ ∧ ρ ∈ Ioo (0 : ℝ) 1 ∧
      ∀ x y : S, weightedTVDist (fun z ↦ 1 + β₀ * V z) (κ x) (κ y) ≤
        ρ * ((1 + β₀ * V x) + (1 + β₀ * V y)) := by
  intro β₀ γbar ρ
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hRpos : 0 < R := lt_of_le_of_lt (div_nonneg (by linarith) h1γ.le) hR
  have hβpos : 0 < β₀ := div_pos hα0 (by linarith)
  have hβK : β₀ * K ≤ α / 2 := by
    have hK1 : 0 < K + 1 := by linarith
    have heq : β₀ * K = (α / 2) * (K / (K + 1)) := by dsimp [β₀]; field_simp [hK1.ne']
    rw [heq]
    have hfrac : K / (K + 1) ≤ 1 := (div_le_one hK1).mpr (by linarith)
    nlinarith
  have hγbar0 : 0 ≤ γbar := add_nonneg hγ0 (div_nonneg (by linarith) hRpos.le)
  have hγbar1 : γbar < 1 := by
    have h2K : 2 * K < R * (1 - γ) := (div_lt_iff₀ h1γ).mp hR
    have hdiv : 2 * K / R < 1 - γ := (div_lt_iff₀ hRpos).mpr (by linarith)
    linarith
  have hβR_pos : 0 < β₀ * R := mul_pos hβpos hRpos
  have hρ1_pos : 0 < (2 + β₀ * γbar * R) / (2 + β₀ * R) :=
    div_pos (by nlinarith [mul_nonneg hβR_pos.le hγbar0]) (by linarith)
  have hρ1_lt1 : (2 + β₀ * γbar * R) / (2 + β₀ * R) < 1 :=
    (div_lt_one (by linarith)).mpr (by nlinarith)
  have hρ2_lt1 : max (1 - α / 2) γ < 1 := max_lt (by linarith) hγ1
  have hρ_mem : ρ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le hρ1_pos (le_max_left _ _), max_lt hρ1_lt1 hρ2_lt1⟩
  refine ⟨hβpos, hρ_mem, fun x y ↦ ?_⟩
  have hVx := (hdrift x).1
  have hVy := (hdrift y).1
  have hW_eq := weightedTVDist_one_add_mul (μ := κ x) (ν := κ y) hV hV0 hβpos.le hVx hVy
  have hV_le : weightedTVDist V (κ x) (κ y) ≤ γ * (V x + V y) + 2 * K := by
    rw [weightedTVDist_eq_integral_sub_inf hV hV0 hVx hVy]
    have h1 : ∫ z, V z ∂(κ x - κ x ⊓ κ y) ≤ ∫ z, V z ∂(κ x) :=
      integral_mono_measure Measure.sub_le (ae_of_all _ hV0) hVx
    have h2 : ∫ z, V z ∂(κ y - κ x ⊓ κ y) ≤ ∫ z, V z ∂(κ y) :=
      integral_mono_measure Measure.sub_le (ae_of_all _ hV0) hVy
    linarith [(hdrift x).2, (hdrift y).2]
  by_cases hC : V x ≤ R ∧ V y ≤ R
  · have htv : tvDist (κ x) (κ y) ≤ 2 * (1 - α) := hmin.tvDist_le hC.1 hC.2
    have hρ2_le : max (1 - α / 2) γ ≤ ρ := le_max_right _ _
    have h1a : 1 - α / 2 ≤ ρ := (le_max_left _ _).trans hρ2_le
    have hγρ : γ ≤ ρ := (le_max_right _ _).trans hρ2_le
    have hβS : 0 ≤ β₀ * (V x + V y) := mul_nonneg hβpos.le (add_nonneg (hV0 x) (hV0 y))
    rw [hW_eq]
    nlinarith
  · have hSge : R ≤ V x + V y := by
      rcases not_and_or.mp hC with hx | hy
      · linarith [hV0 y]
      · linarith [hV0 x]
    have htv2 : tvDist (κ x) (κ y) ≤ 2 :=
      tvDist_le_add.trans_eq (by norm_num [Measure.real, measure_univ])
    have hγS : γ * (V x + V y) + 2 * K ≤ γbar * (V x + V y) := by
      have h2K_le : 2 * K ≤ (2 * K / R) * (V x + V y) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hRpos]
        nlinarith
      dsimp only [γbar]
      nlinarith
    have hρ1_le : (2 + β₀ * γbar * R) / (2 + β₀ * R) ≤ ρ := le_max_left _ _
    have hden : 0 < 2 + β₀ * R := by linarith
    have hmain : 2 + β₀ * γbar * (V x + V y) ≤
        ((2 + β₀ * γbar * R) / (2 + β₀ * R)) * (2 + β₀ * (V x + V y)) := by
      have hdiff_ge : 0 ≤ 2 * β₀ * (1 - γbar) * (V x + V y - R) :=
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hβpos.le) (by linarith)) (by linarith)
      have hprod : (2 + β₀ * γbar * (V x + V y)) * (2 + β₀ * R) ≤
          (2 + β₀ * γbar * R) * (2 + β₀ * (V x + V y)) := by nlinarith
      exact (le_div_iff₀ hden).mpr (by linarith) |>.trans_eq (div_mul_eq_mul_div _ _ _).symm
    have hW_pos : 0 ≤ (1 + β₀ * V x) + (1 + β₀ * V y) := by
      have := hV0 x; have := hV0 y; nlinarith
    rw [hW_eq]
    have hstep1 : tvDist (κ x) (κ y) + β₀ * weightedTVDist V (κ x) (κ y) ≤
        2 + β₀ * γbar * (V x + V y) := by nlinarith
    have hstep2 : ((2 + β₀ * γbar * R) / (2 + β₀ * R)) * (2 + β₀ * (V x + V y)) ≤
        ρ * ((1 + β₀ * V x) + (1 + β₀ * V y)) := by
      have heq : 2 + β₀ * (V x + V y) = (1 + β₀ * V x) + (1 + β₀ * V y) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hρ1_le hW_pos
    exact hstep1.trans (hmain.trans hstep2)

private lemma weightedTVDist_comp_le_of_pointwise {κ : Kernel S S} [IsMarkovKernel κ]
    {V : S → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    {γ K β₀ ρ : ℝ} (hβ0 : 0 ≤ β₀) (hρ0 : 0 ≤ ρ)
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γ * V x + K)
    (hpt : ∀ x y : S, weightedTVDist (fun z ↦ 1 + β₀ * V z) (κ x) (κ y) ≤
      ρ * ((1 + β₀ * V x) + (1 + β₀ * V y)))
    {μ₁ μ₂ : Measure S} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hV1 : Integrable V μ₁) (hV2 : Integrable V μ₂) :
    weightedTVDist (fun z ↦ 1 + β₀ * V z) (μ₁.bind κ) (μ₂.bind κ) ≤
      ρ * weightedTVDist (fun z ↦ 1 + β₀ * V z) μ₁ μ₂ := by
  set W : S → ℝ := fun z ↦ 1 + β₀ * V z
  have hWm : Measurable W := measurable_const.add (hV.const_mul β₀)
  have hW0 : ∀ z, 0 ≤ W z := fun z ↦ by linarith [mul_nonneg hβ0 (hV0 z)]
  have hW1 : Integrable W μ₁ := (integrable_const 1).add (hV1.const_mul β₀)
  have hW2 : Integrable W μ₂ := (integrable_const 1).add (hV2.const_mul β₀)
  have hV1k : Integrable V (κ ∘ₘ μ₁) := integrable_comp_of_drift hV hV0 hdrift hV1
  have hV2k : Integrable V (κ ∘ₘ μ₂) := integrable_comp_of_drift hV hV0 hdrift hV2
  have hW1k : Integrable W (κ ∘ₘ μ₁) := (integrable_const 1).add (hV1k.const_mul β₀)
  have hW2k : Integrable W (κ ∘ₘ μ₂) := (integrable_const 1).add (hV2k.const_mul β₀)
  set σ : Measure S := μ₁ ⊓ μ₂
  set P : Measure S := μ₁ - σ
  set N : Measure S := μ₂ - σ
  have hfinσ : IsFiniteMeasure σ := isFiniteMeasure_of_le μ₁ inf_le_left
  have hfinP : IsFiniteMeasure P := isFiniteMeasure_of_le μ₁ Measure.sub_le
  have hfinN : IsFiniteMeasure N := isFiniteMeasure_of_le μ₂ Measure.sub_le
  have hμ₁_eq : σ + P = μ₁ := add_comm σ P ▸ Measure.sub_add_cancel_of_le inf_le_left
  have hμ₂_eq : σ + N = μ₂ := add_comm σ N ▸ Measure.sub_add_cancel_of_le inf_le_right
  have hPN_univ : P univ = N univ := sub_inf_univ_eq (by simp)
  have hπ : IsCoupling ((P univ)⁻¹ • P.prod N) P N := isCoupling_inv_smul_prod hPN_univ
  set π : Measure (S × S) := (P univ)⁻¹ • P.prod N
  have hWσk : Integrable W (κ ∘ₘ σ) :=
    (integrable_const 1).add ((integrable_comp_of_drift hV hV0 hdrift
      (hV1.mono_measure inf_le_left)).const_mul β₀)
  have hWPk : Integrable W (κ ∘ₘ P) :=
    (integrable_const 1).add ((integrable_comp_of_drift hV hV0 hdrift
      (hV1.mono_measure Measure.sub_le)).const_mul β₀)
  have hWNk : Integrable W (κ ∘ₘ N) :=
    (integrable_const 1).add ((integrable_comp_of_drift hV hV0 hdrift
      (hV2.mono_measure Measure.sub_le)).const_mul β₀)
  have hWP : Integrable W P := hW1.mono_measure Measure.sub_le
  have hWN : Integrable W N := hW2.mono_measure Measure.sub_le
  refine (weightedTVDist_le_iff hW1k hW2k
    (mul_nonneg hρ0 (weightedTVDist_nonneg W μ₁ μ₂))).mpr fun h hm hle ↦ ?_
  have hhσk : Integrable h (κ ∘ₘ σ) := hWσk.mono' hm.aestronglyMeasurable (ae_of_all _ hle)
  have hhPk : Integrable h (κ ∘ₘ P) := hWPk.mono' hm.aestronglyMeasurable (ae_of_all _ hle)
  have hhNk : Integrable h (κ ∘ₘ N) := hWNk.mono' hm.aestronglyMeasurable (ae_of_all _ hle)
  have hdiff : ∫ z, h z ∂(κ ∘ₘ μ₁) - ∫ z, h z ∂(κ ∘ₘ μ₂) =
      (∫ x, ∫ z, h z ∂κ x ∂P) - ∫ y, ∫ z, h z ∂κ y ∂N := by
    rw [← hμ₁_eq, ← hμ₂_eq, Measure.comp_add, Measure.comp_add,
      integral_add_measure hhσk hhPk, integral_add_measure hhσk hhNk,
      integral_comp_measure hhPk, integral_comp_measure hhNk]
    ring
  let g : S → ℝ := fun x ↦ ∫ z, h z ∂κ x
  have hgm : StronglyMeasurable g := hm.stronglyMeasurable.integral_kernel
  have hgP : Integrable g P := by
    have h' : Integrable h ((κ ∘ₖ Kernel.const Unit P) ()) := by
      rwa [← Measure.comp_eq_comp_const_apply]
    simpa [g, Kernel.const_apply] using h'.integral_comp
  have hgN : Integrable g N := by
    have h' : Integrable h ((κ ∘ₖ Kernel.const Unit N) ()) := by
      rwa [← Measure.comp_eq_comp_const_apply]
    simpa [g, Kernel.const_apply] using h'.integral_comp
  have hg1π : Integrable (fun p : S × S ↦ g p.1) π := hπ.integrable_comp_fst hgP
  have hg2π : Integrable (fun p : S × S ↦ g p.2) π := hπ.integrable_comp_snd hgN
  have hW1π : Integrable (fun p : S × S ↦ W p.1) π := hπ.integrable_comp_fst hWP
  have hW2π : Integrable (fun p : S × S ↦ W p.2) π := hπ.integrable_comp_snd hWN
  have hint_g1 : ∫ p, g p.1 ∂π = ∫ x, g x ∂P := hπ.integral_comp_fst hgm.aestronglyMeasurable
  have hint_g2 : ∫ p, g p.2 ∂π = ∫ y, g y ∂N := hπ.integral_comp_snd hgm.aestronglyMeasurable
  have hint_W1 : ∫ p, W p.1 ∂π = ∫ x, W x ∂P := hπ.integral_comp_fst hWm.aestronglyMeasurable
  have hint_W2 : ∫ p, W p.2 ∂π = ∫ y, W y ∂N := hπ.integral_comp_snd hWm.aestronglyMeasurable
  have hpt_g : ∀ p : S × S, |g p.1 - g p.2| ≤ ρ * (W p.1 + W p.2) := fun p ↦ by
    have hWx : Integrable W (κ p.1) := (integrable_const 1).add ((hdrift p.1).1.const_mul β₀)
    have hWy : Integrable W (κ p.2) := (integrable_const 1).add ((hdrift p.2).1.const_mul β₀)
    exact (abs_integral_sub_le_weightedTVDist hWx hWy hm hle).trans (hpt p.1 p.2)
  rw [hdiff, ← hint_g1, ← hint_g2, ← integral_sub hg1π hg2π]
  calc |∫ p, (g p.1 - g p.2) ∂π|
      ≤ ∫ p, |g p.1 - g p.2| ∂π := abs_integral_le_integral_abs
    _ ≤ ∫ p, ρ * (W p.1 + W p.2) ∂π :=
      integral_mono (hg1π.sub hg2π).norm ((hW1π.add hW2π).const_mul ρ) hpt_g
    _ = ρ * (∫ x, W x ∂P + ∫ y, W y ∂N) := by
      rw [integral_const_mul, integral_add hW1π hW2π, hint_W1, hint_W2]
    _ = ρ * weightedTVDist W μ₁ μ₂ := by
      rw [weightedTVDist_eq_integral_sub_inf hWm hW0 hW1 hW2]

/-- **Hairer–Mattingly (2011) Weighted Total-Variation Contraction Theorem**: for a Markov kernel
`κ` satisfying geometric Foster–Lyapunov drift `∫ V ∂(κ x) ≤ γ * V x + K` (`γ ∈ [0, 1)`, `K ≥ 0`)
and small-set Doeblin minorization on `{x | V x ≤ R}` (`R > 2 * K / (1 - γ)`, `α > 0`), there
exist `β₀ > 0` and `ρ ∈ (0, 1)` such that the pushforward `μ ↦ μ.bind κ` is a strict contraction
in `weightedTVDist (1 + β₀ * V)` on probability measures with finite `V`-moment. -/
theorem weightedTVDist_comp_contraction_of_drift_minorization {κ : Kernel S S} [IsMarkovKernel κ]
    {V : S → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    {γ K R α : ℝ} {ν : Measure S}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK0 : 0 ≤ K) (hR : 2 * K / (1 - γ) < R)
    (hα0 : 0 < α)
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γ * V x + K)
    (hmin : IsSmallSetDoeblinMinorized κ {x | V x ≤ R} α ν) :
    ∃ β₀ > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1,
      ∀ (μ₁ μ₂ : Measure S) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
        Integrable V μ₁ → Integrable V μ₂ →
        weightedTVDist (fun x ↦ 1 + β₀ * V x) (μ₁.bind κ) (μ₂.bind κ) ≤
          ρ * weightedTVDist (fun x ↦ 1 + β₀ * V x) μ₁ μ₂ := by
  have hpt := pointwise_hairer_mattingly_contraction hV hV0 hγ0 hγ1 hK0 hR hα0 hdrift hmin
  refine ⟨_, hpt.1, _, hpt.2.1, fun μ₁ μ₂ _ _ hV1 hV2 ↦ ?_⟩
  exact weightedTVDist_comp_le_of_pointwise hV hV0 hpt.1.le hpt.2.1.1.le hdrift hpt.2.2 hV1 hV2

/-- **Invariant moment bound from geometric Foster–Lyapunov drift**: any `κ`-invariant probability
measure `π` has finite `V`-moment bounded by `K / (1 - γ)`. -/
theorem integrable_and_integral_le_of_drift_invariant {κ : Kernel S S} [IsMarkovKernel κ]
    {V : S → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    {γ K : ℝ} (hγ1 : γ < 1) (hK0 : 0 ≤ K)
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γ * V x + K)
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) :
    Integrable V π ∧ ∫ x, V x ∂π ≤ K / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hlint : ∫⁻ x, ENNReal.ofReal ((1 - γ) * V x) ∂π ≤ ∫⁻ _, ENNReal.ofReal K ∂π := by
    refine Kernel.lintegral_ofReal_le_of_foster_invariant κ hπ (hV.const_mul (1 - γ)) hV fun x ↦ ?_
    have htr : κ.transitionOp (fun y ↦ ENNReal.ofReal (V y)) x =
        ENNReal.ofReal (∫ y, V y ∂κ x) := by
      rw [Kernel.transitionOp_apply, ← ofReal_integral_eq_lintegral_ofReal (hdrift x).1
        (ae_of_all _ hV0)]
    rw [htr, ← ENNReal.ofReal_add (mul_nonneg h1γ.le (hV0 x)) (integral_nonneg hV0),
      ← ENNReal.ofReal_add (hV0 x) hK0]
    exact ENNReal.ofReal_le_ofReal (by linarith [(hdrift x).2])
  rw [lintegral_const, measure_univ, mul_one] at hlint
  have hmul : ∫⁻ x, ENNReal.ofReal ((1 - γ) * V x) ∂π =
      ENNReal.ofReal (1 - γ) * ∫⁻ x, ENNReal.ofReal (V x) ∂π := by
    simp_rw [ENNReal.ofReal_mul h1γ.le]
    exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp hV)
  rw [hmul] at hlint
  have hV_lint : ∫⁻ x, ENNReal.ofReal (V x) ∂π ≤ ENNReal.ofReal (K / (1 - γ)) := by
    rw [ENNReal.ofReal_div_of_pos h1γ]
    exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr h1γ).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr (by rwa [mul_comm])
  have hV_lt_top : ∫⁻ x, ‖V x‖ₑ ∂π < ∞ := by
    have heq : (fun x ↦ ‖V x‖ₑ) = fun x ↦ ENNReal.ofReal (V x) :=
      funext fun x ↦ by rw [Real.eNorm_eq_ofReal (hV0 x)]
    rw [heq]
    exact lt_of_le_of_lt hV_lint ENNReal.ofReal_lt_top
  have hVπ : Integrable V π := ⟨hV.aestronglyMeasurable, hV_lt_top⟩
  refine ⟨hVπ, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hVπ (ae_of_all _ hV0)] at hV_lint
  exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg hK0 h1γ.le)).mp hV_lint

private lemma kernel_pow_succ_comp (κ : Kernel S S) (n : ℕ) (μ : Measure S) :
    (κ ^ (n + 1) : Kernel S S) ∘ₘ μ = κ ∘ₘ ((κ ^ n : Kernel S S) ∘ₘ μ) := by
  have h : (κ ^ (n + 1) : Kernel S S) = κ ∘ₖ (κ ^ n) := pow_succ' κ n
  rw [h, ← Measure.comp_assoc]

private lemma integrable_comp_pow_measure {κ : Kernel S S} [IsMarkovKernel κ]
    {V : S → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x) {γ K : ℝ}
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γ * V x + K)
    {μ : Measure S} [IsFiniteMeasure μ] (hVμ : Integrable V μ) (n : ℕ) :
    Integrable V ((κ ^ n : Kernel S S) ∘ₘ μ) := by
  induction n with
  | zero => rw [pow_zero, Kernel.one_def, Measure.id_comp]; exact hVμ
  | succ k ihk =>
    rw [kernel_pow_succ_comp]
    exact integrable_comp_of_drift hV hV0 hdrift ihk

private lemma weightedTVDist_pow_contraction {κ : Kernel S S} [IsMarkovKernel κ]
    {V : S → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    {γ K β₀ ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γ * V x + K)
    (hstep : ∀ (μ₁ μ₂ : Measure S) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
      Integrable V μ₁ → Integrable V μ₂ →
      weightedTVDist (fun x ↦ 1 + β₀ * V x) (μ₁.bind κ) (μ₂.bind κ) ≤
        ρ * weightedTVDist (fun x ↦ 1 + β₀ * V x) μ₁ μ₂)
    {μ₁ μ₂ : Measure S} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hV1 : Integrable V μ₁) (hV2 : Integrable V μ₂) (n : ℕ) :
    weightedTVDist (fun x ↦ 1 + β₀ * V x) ((κ ^ n : Kernel S S) ∘ₘ μ₁)
        ((κ ^ n : Kernel S S) ∘ₘ μ₂) ≤
      ρ ^ n * weightedTVDist (fun x ↦ 1 + β₀ * V x) μ₁ μ₂ := by
  induction n with
  | zero =>
    rw [pow_zero, Kernel.one_def, Measure.id_comp, Measure.id_comp, pow_zero, one_mul]
  | succ n ih =>
    have hV1n := integrable_comp_pow_measure hV hV0 hdrift hV1 n
    have hV2n := integrable_comp_pow_measure hV hV0 hdrift hV2 n
    rw [kernel_pow_succ_comp, kernel_pow_succ_comp, pow_succ']
    calc weightedTVDist _ (κ ∘ₘ ((κ ^ n : Kernel S S) ∘ₘ μ₁))
            (κ ∘ₘ ((κ ^ n : Kernel S S) ∘ₘ μ₂))
        ≤ ρ * weightedTVDist _ ((κ ^ n : Kernel S S) ∘ₘ μ₁) ((κ ^ n : Kernel S S) ∘ₘ μ₂) :=
          hstep _ _ hV1n hV2n
      _ ≤ ρ * (ρ ^ n * weightedTVDist _ μ₁ μ₂) := mul_le_mul_of_nonneg_left ih hρ0
      _ = ρ * ρ ^ n * weightedTVDist _ μ₁ μ₂ := (mul_assoc _ _ _).symm

private lemma ofReal_lim_iUnion_of_unif {μ : ℕ → Measure S} [∀ n, IsProbabilityMeasure (μ n)]
    {L : Set S → ℝ} {C₀ ρ : ℝ} (hC0 : 0 ≤ C₀) (hρ0 : 0 ≤ ρ)
    (htend_bound : Tendsto (fun n : ℕ ↦ C₀ * ρ ^ n) atTop (𝓝 0))
    (hL_tendsto : ∀ {A : Set S}, MeasurableSet A → Tendsto (fun n ↦ (μ n).real A) atTop (𝓝 (L A)))
    (hL_nonneg : ∀ {A : Set S}, MeasurableSet A → 0 ≤ L A)
    (hL_unif : ∀ {A : Set S}, MeasurableSet A → ∀ n : ℕ, |(μ n).real A - L A| ≤ C₀ * ρ ^ n)
    {f : ℕ → Set S} (hf : ∀ i, MeasurableSet (f i)) (hdisj : Pairwise (Disjoint on f)) :
    ENNReal.ofReal (L (⋃ i, f i)) = ∑' i, ENNReal.ofReal (L (f i)) := by
  have hfin_sum : ∀ N : ℕ, L (⋃ i ∈ Finset.range N, f i) = ∑ i ∈ Finset.range N, L (f i) := by
    intro N
    have hmeasN : MeasurableSet (⋃ i ∈ Finset.range N, f i) :=
      Finset.measurableSet_biUnion _ fun i _ ↦ hf i
    have hterm : ∀ n, (μ n).real (⋃ i ∈ Finset.range N, f i) =
        ∑ i ∈ Finset.range N, (μ n).real (f i) := fun n ↦
      measureReal_biUnion_finset (fun i _ j _ hij ↦ hdisj hij) (fun i _ ↦ hf i)
        (fun b _ ↦ measure_ne_top _ _)
    have hsum_t : ∀ k : ℕ, Tendsto (fun n ↦ ∑ i ∈ Finset.range k, (μ n).real (f i)) atTop
        (𝓝 (∑ i ∈ Finset.range k, L (f i))) := fun k ↦ by
      induction k with
      | zero => simp
      | succ m ihm => simp_rw [Finset.sum_range_succ]; exact ihm.add (hL_tendsto (hf m))
    exact tendsto_nhds_unique (hL_tendsto hmeasN) (by simpa only [← hterm] using hsum_t N)
  let T : ℕ → Set S := fun N ↦ ⋃ i ≥ N, f i
  have hTm : ∀ N, MeasurableSet (T N) := fun N ↦
    MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ hf i
  have hsplit : ∀ N : ℕ, L (⋃ i, f i) = (∑ i ∈ Finset.range N, L (f i)) + L (T N) := fun N ↦ by
    have hmeasN : MeasurableSet (⋃ i ∈ Finset.range N, f i) :=
      Finset.measurableSet_biUnion _ fun i _ ↦ hf i
    have hunion_eq : (⋃ i, f i) = (⋃ i ∈ Finset.range N, f i) ∪ T N := by
      ext x; simp only [mem_iUnion, mem_union, Finset.mem_range, T]
      exact ⟨fun ⟨i, hi⟩ ↦ if h : i < N then Or.inl ⟨i, h, hi⟩
        else Or.inr ⟨i, le_of_not_gt h, hi⟩, fun h ↦ h.elim (fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩)
          fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩⟩
    have hdisjN : Disjoint (⋃ i ∈ Finset.range N, f i) (T N) := by
      rw [Set.disjoint_left]; rintro x hx1 hx2
      simp only [mem_iUnion, Finset.mem_range, T] at hx1 hx2
      obtain ⟨i, _, hxi⟩ := hx1; obtain ⟨j, _, hxj⟩ := hx2
      exact Set.disjoint_left.mp (hdisj (by omega)) hxi hxj
    have hterm : ∀ n, (μ n).real (⋃ i, f i) =
        (μ n).real (⋃ i ∈ Finset.range N, f i) + (μ n).real (T N) := fun n ↦ by
      rw [hunion_eq, measureReal_union hdisjN (hTm N) (measure_ne_top _ _) (measure_ne_top _ _)]
    rw [← hfin_sum N]
    exact tendsto_nhds_unique (hL_tendsto (MeasurableSet.iUnion hf))
      (by simpa only [← hterm] using (hL_tendsto hmeasN).add (hL_tendsto (hTm N)))
  have hT_zero : Tendsto (fun N ↦ L (T N)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.mp htend_bound) (ε / 2) (half_pos hε)
    have hCbound : C₀ * ρ ^ n₀ < ε / 2 := by
      have := hn₀ n₀ le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC0 (pow_nonneg hρ0 n₀))] at this
    have hT_anti : Antitone T := fun a b hab ↦
      iUnion₂_mono' fun i hi ↦ ⟨i, le_trans hab hi, subset_rfl⟩
    have hT_inter : (⋂ N, T N) = ∅ := by
      ext x; simp only [mem_iInter, mem_iUnion, mem_empty_iff_false, iff_false, not_forall, T]
      by_contra hall; push Not at hall
      obtain ⟨i, -, hxi⟩ := hall 0; obtain ⟨j, _, hxj⟩ := hall (i + 1)
      exact Set.disjoint_left.mp (hdisj (by omega)) hxi hxj
    have hμT : Tendsto (fun N ↦ (μ n₀).real (T N)) atTop (𝓝 0) := by
      have h1 := tendsto_measure_iInter_atTop (fun N ↦ (hTm N).nullMeasurableSet) hT_anti
        ⟨0, measure_ne_top (μ n₀) _⟩
      rw [hT_inter, measure_empty] at h1
      simpa only [Function.comp_def, Measure.real, ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hμT) (ε / 2) (half_pos hε)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hL_nonneg (hTm N))]
    have hμN : (μ n₀).real (T N) < ε / 2 := by
      have := hN₀ N hN
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at this
    have hsub : L (T N) - (μ n₀).real (T N) ≤ C₀ * ρ ^ n₀ :=
      (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (hL_unif (hTm N) n₀))
    linarith
  have hhasSum : HasSum (fun i ↦ L (f i)) (L (⋃ i, f i)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun i ↦ hL_nonneg (hf i)),
      show (fun N ↦ ∑ i ∈ Finset.range N, L (f i)) = fun N ↦ L (⋃ i, f i) - L (T N) from
        funext fun N ↦ by linarith [hsplit N]]
    simpa only [sub_zero] using tendsto_const_nhds.sub hT_zero
  rw [← hhasSum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hL_nonneg (hf i)) hhasSum.summable]

private lemma exists_tvDist_limit_measure {μ : ℕ → Measure S} [∀ n, IsProbabilityMeasure (μ n)]
    {C₀ ρ : ℝ} (hC0 : 0 ≤ C₀) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcauchy : ∀ n m : ℕ, tvDist (μ n) (μ (n + m)) ≤ C₀ * ρ ^ n) :
    ∃ π : Measure S, IsProbabilityMeasure π ∧
      Tendsto (fun n ↦ tvDist (μ n) π) atTop (𝓝 0) := by
  have hevent : ∀ {A : Set S}, MeasurableSet A → ∀ n m : ℕ,
      |(μ n).real A - (μ (n + m)).real A| ≤ C₀ * ρ ^ n := fun hA n m ↦
    (abs_measureReal_sub_le_tvDist hA).trans (hcauchy n m)
  have htend_bound : Tendsto (fun n : ℕ ↦ C₀ * ρ ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul C₀
  have hlim : ∀ {A : Set S}, MeasurableSet A →
      ∃ L : ℝ, Tendsto (fun n ↦ (μ n).real A) atTop (𝓝 L) := fun hA ↦ by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend_bound) ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [Real.dist_eq]
    have hbound := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC0 (pow_nonneg hρ0 m))] at hbound
    exact (hevent hA m k).trans_lt hbound
  let L : Set S → ℝ := fun A ↦ limUnder atTop (fun n ↦ (μ n).real A)
  have hL_tendsto : ∀ {A : Set S}, MeasurableSet A →
      Tendsto (fun n ↦ (μ n).real A) atTop (𝓝 (L A)) := fun hA ↦ by
    obtain ⟨l, hl⟩ := hlim hA; rwa [show L _ = l from hl.limUnder_eq]
  have hL_nonneg : ∀ {A : Set S}, MeasurableSet A → 0 ≤ L A := fun hA ↦
    ge_of_tendsto (hL_tendsto hA) (Eventually.of_forall fun _ ↦ measureReal_nonneg)
  have hL_unif : ∀ {A : Set S}, MeasurableSet A → ∀ n : ℕ,
      |(μ n).real A - L A| ≤ C₀ * ρ ^ n := fun {A} hA n ↦ by
    have ht0 : Tendsto (fun m ↦ (μ (n + m)).real A) atTop (𝓝 (L A)) := by
      simpa only [Function.comp_def, add_comm] using (hL_tendsto hA).comp (tendsto_add_atTop_nat n)
    exact le_of_tendsto (tendsto_const_nhds.sub ht0).abs
      (Eventually.of_forall fun m ↦ hevent hA n m)
  have hL_empty : L ∅ = 0 := tendsto_nhds_unique (hL_tendsto .empty)
    (by simp only [measureReal_empty]; exact tendsto_const_nhds)
  have hL_univ : L univ = 1 := tendsto_nhds_unique (hL_tendsto .univ)
    (by simp only [Measure.real, measure_univ, ENNReal.toReal_one]; exact tendsto_const_nhds)
  let π : Measure S := Measure.ofMeasurable (fun A _ ↦ ENNReal.ofReal (L A)) (by simp [hL_empty])
    fun f hf hdisj ↦ ofReal_lim_iUnion_of_unif hC0 hρ0 htend_bound hL_tendsto hL_nonneg hL_unif
      hf hdisj
  have hπ_apply : ∀ {A : Set S}, MeasurableSet A → π A = ENNReal.ofReal (L A) := fun {A} hA ↦
    Measure.ofMeasurable_apply A hA
  have hπ_prob : IsProbabilityMeasure π := ⟨by rw [hπ_apply .univ, hL_univ, ENNReal.ofReal_one]⟩
  have hπ_real : ∀ {A : Set S}, MeasurableSet A → π.real A = L A := fun hA ↦ by
    rw [Measure.real, hπ_apply hA, ENNReal.toReal_ofReal (hL_nonneg hA)]
  have htv_le : ∀ n : ℕ, tvDist (μ n) π ≤ 2 * (C₀ * ρ ^ n) := fun n ↦ by
    have hetv : etvDist (μ n) π ≤ 2 * ENNReal.ofReal (C₀ * ρ ^ n) := by
      refine (etvDist_le_two_mul_iff (by simp)).mpr fun A hA ↦ ?_
      have hsub : (μ n).real A ≤ π.real A + C₀ * ρ ^ n := by
        rw [hπ_real hA]; linarith [(le_abs_self _).trans (hL_unif hA n)]
      have h1 := ENNReal.ofReal_le_ofReal hsub
      rwa [ENNReal.ofReal_add measureReal_nonneg (mul_nonneg hC0 (pow_nonneg hρ0 n)),
        ofReal_measureReal, ofReal_measureReal] at h1
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hetv
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (mul_nonneg hC0 (pow_nonneg hρ0 n)), ← tvDist] at htr
  refine ⟨π, hπ_prob, squeeze_zero (fun _ ↦ tvDist_nonneg) htv_le ?_⟩
  simpa only [mul_zero] using htend_bound.const_mul 2

/-- **Existence and uniqueness of the invariant probability measure** under discrete-time
Foster–Lyapunov drift and small-set Doeblin minorization (Hairer–Mattingly 2011). -/
theorem existsUnique_invariant_of_drift_minorization [Nonempty S] {κ : Kernel S S}
    [IsMarkovKernel κ] {V : S → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    {γ K R α : ℝ} {ν : Measure S}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK0 : 0 ≤ K) (hR : 2 * K / (1 - γ) < R)
    (hα0 : 0 < α)
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γ * V x + K)
    (hmin : IsSmallSetDoeblinMinorized κ {x | V x ≤ R} α ν) :
    ∃! π : Measure S, IsProbabilityMeasure π ∧ κ.Invariant π := by
  obtain ⟨β₀, hβ0, ρ, ⟨hρ0, hρ1⟩, hcontr⟩ :=
    weightedTVDist_comp_contraction_of_drift_minorization hV hV0 hγ0 hγ1 hK0 hR hα0 hdrift hmin
  obtain ⟨x₀⟩ := ‹Nonempty S›
  let μ : ℕ → Measure S := fun n ↦ (κ ^ n) x₀
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  set C₀ : ℝ := (1 + β₀ * V x₀) + (1 + β₀ * (V x₀ + K / (1 - γ)))
  have hC0 : 0 ≤ C₀ := by
    have := hV0 x₀; have := div_nonneg hK0 h1γ.le; nlinarith
  have hcauchy : ∀ n m : ℕ, tvDist (μ n) (μ (n + m)) ≤ C₀ * ρ ^ n := fun n m ↦ by
    have hV0' : Integrable V (Measure.dirac x₀) :=
      integrable_dirac' hV.stronglyMeasurable (by simp)
    have hVm : Integrable V (μ m) :=
      (integrable_comp_pow_and_drift hV hV0 hγ0 hγ1 hK0 hdrift x₀ m).1
    have hVn : Integrable V (μ n) :=
      (integrable_comp_pow_and_drift hV hV0 hγ0 hγ1 hK0 hdrift x₀ n).1
    have hVnm : Integrable V (μ (n + m)) :=
      (integrable_comp_pow_and_drift hV hV0 hγ0 hγ1 hK0 hdrift x₀ (n + m)).1
    have hW1 : ∀ x, 1 ≤ 1 + β₀ * V x := fun x ↦ by linarith [mul_nonneg hβ0.le (hV0 x)]
    have hW0 : ∀ x, 0 ≤ 1 + β₀ * V x := fun x ↦ le_trans zero_le_one (hW1 x)
    have hbind_n : (Measure.dirac x₀).bind (κ ^ n) = μ n := Measure.dirac_bind (κ ^ n).measurable x₀
    have hbind_nm : (μ m).bind (κ ^ n) = μ (n + m) := by
      change ((κ ^ n : Kernel S S) * (κ ^ m)) x₀ = (κ ^ (n + m)) x₀
      rw [← pow_add]
    have htv_le : tvDist (μ n) (μ (n + m)) ≤
        weightedTVDist (fun x ↦ 1 + β₀ * V x) (μ n) (μ (n + m)) :=
      tvDist_le_weightedTVDist hW1 ((integrable_const 1).add (hVn.const_mul β₀))
        ((integrable_const 1).add (hVnm.const_mul β₀))
    have hpow := weightedTVDist_pow_contraction hV hV0 hρ0.le hdrift hcontr hV0' hVm n
    rw [hbind_n, hbind_nm] at hpow
    have hinit : weightedTVDist (fun x ↦ 1 + β₀ * V x) (Measure.dirac x₀) (μ m) ≤ C₀ := by
      refine (weightedTVDist_le_add_integral hW0 ((integrable_const 1).add (hV0'.const_mul β₀))
        ((integrable_const 1).add (hVm.const_mul β₀))).trans ?_
      have hWsm : StronglyMeasurable fun x ↦ 1 + β₀ * V x :=
        (measurable_const.add (hV.const_mul β₀)).stronglyMeasurable
      rw [integral_dirac' _ x₀ hWsm, integral_add (integrable_const 1) (hVm.const_mul β₀),
        integral_const, integral_const_mul, smul_eq_mul, Measure.real, measure_univ,
        ENNReal.toReal_one, one_mul]
      have hm_le := (integrable_comp_pow_and_drift hV hV0 hγ0 hγ1 hK0 hdrift x₀ m).2
      have hγpow : γ ^ m ≤ 1 := pow_le_one₀ hγ0 hγ1.le
      have hγV : γ ^ m * V x₀ ≤ V x₀ := by nlinarith [hV0 x₀]
      nlinarith
    exact htv_le.trans (hpow.trans (by nlinarith [pow_nonneg hρ0.le n]))
  obtain ⟨π, hπ_prob, hπ_tend⟩ := exists_tvDist_limit_measure hC0 hρ0.le hρ1 hcauchy
  have hπ_inv : κ.Invariant π := by
    have htv0 : tvDist (κ ∘ₘ π) π = 0 := by
      have ht : Tendsto (fun n ↦ tvDist (κ ∘ₘ π) (μ (n + 1)) + tvDist (μ (n + 1)) π) atTop
          (𝓝 (0 + 0)) := by
        refine Tendsto.add ?_ (hπ_tend.comp (tendsto_add_atTop_nat 1))
        refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ ?_) hπ_tend
        have hsucc : μ (n + 1) = κ ∘ₘ μ n := by
          change (κ ^ (n + 1)) x₀ = κ ∘ₘ (κ ^ n) x₀
          rw [pow_succ']
          exact Kernel.comp_apply κ (κ ^ n) x₀
        rw [hsucc, tvDist_comm (κ ∘ₘ π)]
        have huniv : μ n univ = π univ := by rw [measure_univ, measure_univ]
        exact tvDist_comp_le κ huniv
      rw [add_zero] at ht
      have hle : ∀ n, tvDist (κ ∘ₘ π) π ≤
          tvDist (κ ∘ₘ π) (μ (n + 1)) + tvDist (μ (n + 1)) π := fun n ↦ tvDist_triangle _ _ _
      exact le_antisymm (ge_of_tendsto ht (Eventually.of_forall hle)) tvDist_nonneg
    exact tvDist_eq_zero_iff.mp htv0
  refine ⟨π, ⟨hπ_prob, hπ_inv⟩, fun π' ⟨hπ'_prob, hπ'_inv⟩ ↦ ?_⟩
  have hVπ := (integrable_and_integral_le_of_drift_invariant hV hV0 hγ1 hK0 hdrift hπ_inv).1
  have hVπ' := (integrable_and_integral_le_of_drift_invariant hV hV0 hγ1 hK0 hdrift hπ'_inv).1
  have hstep := hcontr π' π hVπ' hVπ
  change weightedTVDist _ (κ ∘ₘ π') (κ ∘ₘ π) ≤ _ at hstep
  rw [hπ'_inv.def, hπ_inv.def] at hstep
  have h0 : weightedTVDist (fun x ↦ 1 + β₀ * V x) π' π = 0 :=
    le_antisymm (by nlinarith [weightedTVDist_nonneg (fun x ↦ 1 + β₀ * V x) π' π])
      (weightedTVDist_nonneg _ π' π)
  exact (weightedTVDist_eq_zero_iff (W := fun x ↦ 1 + β₀ * V x)
    (fun x ↦ by linarith [mul_nonneg hβ0.le (hV0 x)])
    ((integrable_const 1).add (hVπ'.const_mul β₀))
    ((integrable_const 1).add (hVπ.const_mul β₀))).mp h0

/-- **Discrete-time geometric ergodicity in `weightedTVDist (1 + V)`**: for any invariant
probability measure `π` of `κ` under drift and small-set minorization, there exist `M > 0` and
`r ∈ (0, 1)` such that `weightedTVDist (1 + V) ((κ ^ n) x) π ≤ M * (1 + V x) * r ^ n` for all
`x : S` and `n : ℕ`. -/
theorem weightedTVDist_pow_invariant_le_of_drift_minorization {κ : Kernel S S} [IsMarkovKernel κ]
    {V : S → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    {γ K R α : ℝ} {ν : Measure S}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK0 : 0 ≤ K) (hR : 2 * K / (1 - γ) < R)
    (hα0 : 0 < α)
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γ * V x + K)
    (hmin : IsSmallSetDoeblinMinorized κ {x | V x ≤ R} α ν)
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) :
    ∃ M > 0, ∃ r ∈ Ioo (0 : ℝ) 1, ∀ (x : S) (n : ℕ),
      weightedTVDist (fun y ↦ 1 + V y) ((κ ^ n) x) π ≤ M * (1 + V x) * r ^ n := by
  obtain ⟨β₀, hβ0, r, ⟨hr0, hr1⟩, hcontr⟩ :=
    weightedTVDist_comp_contraction_of_drift_minorization hV hV0 hγ0 hγ1 hK0 hR hα0 hdrift hmin
  obtain ⟨hVπ, hVπ_le⟩ :=
    integrable_and_integral_le_of_drift_invariant hV hV0 hγ1 hK0 hdrift hπ
  set cβ : ℝ := min 1 β₀
  set Cβ : ℝ := max 1 β₀
  have hcβ : 0 < cβ := lt_min zero_lt_one hβ0
  have hCβ : 0 < Cβ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  set M : ℝ := cβ⁻¹ * (Cβ + (1 + β₀ * (K / (1 - γ))))
  have hM : 0 < M :=
    mul_pos (inv_pos.mpr hcβ) (by linarith [mul_nonneg hβ0.le (div_nonneg hK0 h1γ.le)])
  refine ⟨M, hM, r, ⟨hr0, hr1⟩, fun x n ↦ ?_⟩
  have hVdir : Integrable V (Measure.dirac x) :=
    integrable_dirac' hV.stronglyMeasurable (by simp)
  have hVn : Integrable V ((κ ^ n) x) :=
    (integrable_comp_pow_and_drift hV hV0 hγ0 hγ1 hK0 hdrift x n).1
  have hcomp_le : ∀ y, cβ * (1 + V y) ≤ 1 + β₀ * V y := fun y ↦ by
    have hc1 : cβ ≤ 1 := min_le_left _ _
    have hc2 : cβ ≤ β₀ := min_le_right _ _
    nlinarith [hV0 y]
  have hcomp_ge : 1 + β₀ * V x ≤ Cβ * (1 + V x) := by
    have hC1 : 1 ≤ Cβ := le_max_left _ _
    have hC2 : β₀ ≤ Cβ := le_max_right _ _
    nlinarith [hV0 x]
  have hW_cmp : weightedTVDist (fun y ↦ 1 + V y) ((κ ^ n) x) π ≤
      cβ⁻¹ * weightedTVDist (fun y ↦ 1 + β₀ * V y) ((κ ^ n) x) π :=
    weightedTVDist_le_inv_mul_of_mul_le hcβ ((integrable_const 1).add hVn)
      ((integrable_const 1).add hVπ) ((integrable_const 1).add (hVn.const_mul β₀))
      ((integrable_const 1).add (hVπ.const_mul β₀)) hcomp_le
  have hpow := weightedTVDist_pow_contraction hV hV0 hr0.le hdrift hcontr hVdir hVπ n
  have hbind_x : (Measure.dirac x).bind (κ ^ n) = (κ ^ n) x :=
    Measure.dirac_bind (κ ^ n).measurable x
  have hbind_π : π.bind (κ ^ n) = π := hπ.pow_comp n
  rw [hbind_x, hbind_π] at hpow
  have hW0 : ∀ y, 0 ≤ 1 + β₀ * V y := fun y ↦ by linarith [mul_nonneg hβ0.le (hV0 y)]
  have hinit : weightedTVDist (fun y ↦ 1 + β₀ * V y) (Measure.dirac x) π ≤
      (Cβ + (1 + β₀ * (K / (1 - γ)))) * (1 + V x) := by
    refine (weightedTVDist_le_add_integral hW0 ((integrable_const 1).add (hVdir.const_mul β₀))
      ((integrable_const 1).add (hVπ.const_mul β₀))).trans ?_
    have hWsm : StronglyMeasurable fun y ↦ 1 + β₀ * V y :=
      (measurable_const.add (hV.const_mul β₀)).stronglyMeasurable
    rw [integral_dirac' _ x hWsm, integral_add (integrable_const 1) (hVπ.const_mul β₀),
      integral_const, integral_const_mul, smul_eq_mul, Measure.real, measure_univ,
      ENNReal.toReal_one, one_mul]
    have h1Vx : 1 ≤ 1 + V x := by linarith [hV0 x]
    have hconst_nn : 0 ≤ 1 + β₀ * (K / (1 - γ)) := by
      linarith [mul_nonneg hβ0.le (div_nonneg hK0 h1γ.le)]
    nlinarith
  have hrn : 0 ≤ r ^ n := pow_nonneg hr0.le n
  have hstep1 : cβ⁻¹ * weightedTVDist (fun y ↦ 1 + β₀ * V y) ((κ ^ n) x) π ≤
      cβ⁻¹ * (r ^ n * ((Cβ + (1 + β₀ * (K / (1 - γ)))) * (1 + V x))) :=
    mul_le_mul_of_nonneg_left (hpow.trans (mul_le_mul_of_nonneg_left hinit hrn))
      (inv_nonneg.mpr hcβ.le)
  exact hW_cmp.trans (hstep1.trans_eq (by dsimp only [M]; ring))

/-- **Discrete-Time Harris Geometric Ergodicity Theorem (Hairer–Mattingly 2011)**: under
Foster–Lyapunov geometric drift and small-set Doeblin minorization on a nonempty measurable space,
`κ` admits a unique invariant probability measure `π`, with `Integrable V π`,
`∫ V ∂π ≤ K / (1 - γ)`, and geometric convergence in `weightedTVDist (1 + V)`. -/
theorem existsUnique_invariant_geometric_ergodic_of_drift_minorization [Nonempty S]
    {κ : Kernel S S} [IsMarkovKernel κ] {V : S → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    {γ K R α : ℝ} {ν : Measure S}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK0 : 0 ≤ K) (hR : 2 * K / (1 - γ) < R)
    (hα0 : 0 < α)
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γ * V x + K)
    (hmin : IsSmallSetDoeblinMinorized κ {x | V x ≤ R} α ν) :
    ∃ π : Measure S,
      IsProbabilityMeasure π ∧ κ.Invariant π ∧
      (∀ π' : Measure S, IsProbabilityMeasure π' → κ.Invariant π' → π' = π) ∧
      Integrable V π ∧ ∫ x, V x ∂π ≤ K / (1 - γ) ∧
      ∃ M > 0, ∃ r ∈ Ioo (0 : ℝ) 1, ∀ (x : S) (n : ℕ),
        weightedTVDist (fun y ↦ 1 + V y) ((κ ^ n) x) π ≤ M * (1 + V x) * r ^ n := by
  obtain ⟨π, ⟨hπ_prob, hπ_inv⟩, hπ_uniq⟩ :=
    existsUnique_invariant_of_drift_minorization hV hV0 hγ0 hγ1 hK0 hR hα0 hdrift hmin
  obtain ⟨hVπ, hVπ_le⟩ :=
    integrable_and_integral_le_of_drift_invariant hV hV0 hγ1 hK0 hdrift hπ_inv
  obtain ⟨M, hM, r, hr, hgeom⟩ :=
    weightedTVDist_pow_invariant_le_of_drift_minorization hV hV0 hγ0 hγ1 hK0 hR hα0
      hdrift hmin hπ_inv
  exact ⟨π, hπ_prob, hπ_inv, fun π' h1 h2 ↦ hπ_uniq π' ⟨h1, h2⟩, hVπ, hVπ_le, M, hM, r, hr, hgeom⟩

end HairerMattingly

/-! ### 3. Continuous-Time Markov Semigroups and Exponential Ergodicity -/

section ContinuousTimeSemigroup

variable {S : Type*} [MeasurableSpace S]

/-- **Continuous-time Markov transition semigroup**: a family of transition kernels
`P : ℝ → Kernel S S` such that `P t` is a Markov kernel for every `t ≥ 0`, `P 0 = Kernel.id`, and
the Chapman–Kolmogorov semigroup law `P (s + t) = P t ∘ₖ P s` holds for all `s ≥ 0` and `t ≥ 0`. -/
def IsMarkovSemigroup (P : ℝ → Kernel S S) : Prop :=
  (∀ t ≥ 0, IsMarkovKernel (P t)) ∧
    P 0 = Kernel.id ∧
    ∀ s ≥ 0, ∀ t ≥ 0, P (s + t) = P t ∘ₖ P s

/-- Definitional unfolding of `ProbabilityTheory.IsMarkovSemigroup`. -/
theorem isMarkovSemigroup_def (P : ℝ → Kernel S S) :
    IsMarkovSemigroup P =
      ((∀ t ≥ 0, IsMarkovKernel (P t)) ∧
        P 0 = Kernel.id ∧
        ∀ s ≥ 0, ∀ t ≥ 0, P (s + t) = P t ∘ₖ P s) := rfl

/-- Defining characterization of `ProbabilityTheory.IsMarkovSemigroup`. -/
@[simp, grind =]
theorem isMarkovSemigroup_iff {P : ℝ → Kernel S S} :
    IsMarkovSemigroup P ↔
      (∀ t ≥ 0, IsMarkovKernel (P t)) ∧
        P 0 = Kernel.id ∧
        ∀ s ≥ 0, ∀ t ≥ 0, P (s + t) = P t ∘ₖ P s := Iff.rfl

section SemigroupProjections

variable {P : ℝ → Kernel S S}

/-- For `t ≥ 0`, `P t` is a Markov kernel. -/
theorem IsMarkovSemigroup.isMarkovKernel (hP : IsMarkovSemigroup P) {t : ℝ} (ht : 0 ≤ t) :
    IsMarkovKernel (P t) := hP.1 t ht

/-- At time `0`, a Markov semigroup equals the identity kernel `Kernel.id`. -/
theorem IsMarkovSemigroup.zero_eq_id (hP : IsMarkovSemigroup P) : P 0 = Kernel.id := hP.2.1

/-- Chapman–Kolmogorov semigroup law `P (s + t) = P t ∘ₖ P s` for `s ≥ 0`, `t ≥ 0`. -/
theorem IsMarkovSemigroup.add_eq_comp (hP : IsMarkovSemigroup P) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) : P (s + t) = P t ∘ₖ P s := hP.2.2 s hs t ht

/-- Skeleton powers: for `T ≥ 0` and `n : ℕ`, `P (n * T) = (P T) ^ n`. -/
theorem IsMarkovSemigroup.mul_nat_eq_pow (hP : IsMarkovSemigroup P) {T : ℝ} (hT : 0 ≤ T)
    (n : ℕ) : P (n * T) = (P T) ^ n := by
  induction n with
  | zero => simp [hP.zero_eq_id, Kernel.one_def]
  | succ n ih =>
    have hnT : 0 ≤ (n : ℝ) * T := mul_nonneg (Nat.cast_nonneg n) hT
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm,
      hP.add_eq_comp hT hnT, ih, pow_succ]
    rfl

/-- Pointwise Chapman–Kolmogorov disintegration: `P (s + t) x = (P s x).bind (P t)`. -/
theorem IsMarkovSemigroup.comp_apply (hP : IsMarkovSemigroup P) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (x : S) : P (s + t) x = (P s x).bind (P t) := by
  rw [hP.add_eq_comp hs ht, Kernel.comp_apply]

end SemigroupProjections

/-- **Existence and uniqueness of the invariant probability measure for a continuous-time Markov
semigroup** under finite-horizon exponential drift and sublevel small-set minorization at step
`T > 0`. -/
theorem existsUnique_invariant_of_semigroup_drift_minorization [Nonempty S]
    {P : ℝ → Kernel S S} (hP : IsMarkovSemigroup P)
    {V : S → ℝ} (hV : Measurable V) (hV1 : ∀ x, 1 ≤ V x)
    {δ b T R α : ℝ} {ν : Measure S}
    (hδ : 0 < δ) (hb : 0 ≤ b) (hT : 0 < T) (hα0 : 0 < α)
    (hR : 2 * (b / δ) / (1 - Real.exp (-δ * T)) < R)
    (hdrift : ∀ t ≥ 0, ∀ x, Integrable V (P t x) ∧
      ∫ y, V y ∂(P t x) ≤ Real.exp (-δ * t) * V x + b / δ)
    (hmin : IsSmallSetDoeblinMinorized (P T) {x | V x ≤ R} α ν) :
    ∃! π : Measure S, IsProbabilityMeasure π ∧ ∀ t ≥ 0, (P t).Invariant π := by
  have : IsMarkovKernel (P T) := hP.isMarkovKernel hT.le
  have hV0 : ∀ x, 0 ≤ V x := fun x ↦ le_trans zero_le_one (hV1 x)
  have hγ0 : 0 ≤ Real.exp (-δ * T) := (Real.exp_pos _).le
  have hγ1 : Real.exp (-δ * T) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hK0 : 0 ≤ b / δ := div_nonneg hb hδ.le
  obtain ⟨π, ⟨hπ_prob, hπ_T⟩, hπ_uniq⟩ :=
    existsUnique_invariant_of_drift_minorization hV hV0 hγ0 hγ1 hK0 hR hα0 (hdrift T hT.le) hmin
  have hπ_all : ∀ t ≥ 0, (P t).Invariant π := fun t ht ↦ by
    have : IsMarkovKernel (P t) := hP.isMarkovKernel ht
    have hprob' : IsProbabilityMeasure ((P t) ∘ₘ π) := inferInstance
    have hinv' : (P T).Invariant ((P t) ∘ₘ π) := by
      rw [Kernel.Invariant, Measure.comp_assoc, ← hP.add_eq_comp ht hT.le, add_comm,
        hP.add_eq_comp hT.le ht, ← Measure.comp_assoc, hπ_T.def]
    exact hπ_uniq ((P t) ∘ₘ π) ⟨hprob', hinv'⟩
  exact ⟨π, ⟨hπ_prob, hπ_all⟩, fun π' ⟨h1, h2⟩ ↦ hπ_uniq π' ⟨h1, h2 T hT.le⟩⟩

/-- **Continuous-Time Weighted Total-Variation Exponential Ergodicity**: under a Markov semigroup
`P`, measurable weight `V ≥ 1`, finite-horizon exponential drift
`∫ V ∂(P t x) ≤ exp(-δ * t) * V x + b / δ`, and small-set Doeblin minorization of `P T` on
`{x | V x ≤ R}` (`R > 2 * (b / δ) / (1 - exp(-δ * T))`, `α > 0`), there exists a unique
semigroup-invariant probability measure `π`, with `Integrable V π`, `∫ V ∂π ≤ b / δ`, and constants
`M > 0`, `ρ > 0` such that `weightedTVDist V (P t x) π ≤ M * V x * exp(-ρ * t)` for all `t ≥ 0`
and `x : S`. -/
theorem existsUnique_invariant_exponential_ergodic_of_semigroup_drift_minorization [Nonempty S]
    {P : ℝ → Kernel S S} (hP : IsMarkovSemigroup P)
    {V : S → ℝ} (hV : Measurable V) (hV1 : ∀ x, 1 ≤ V x)
    {δ b T R α : ℝ} {ν : Measure S}
    (hδ : 0 < δ) (hb : 0 ≤ b) (hT : 0 < T) (hα0 : 0 < α)
    (hR : 2 * (b / δ) / (1 - Real.exp (-δ * T)) < R)
    (hdrift : ∀ t ≥ 0, ∀ x, Integrable V (P t x) ∧
      ∫ y, V y ∂(P t x) ≤ Real.exp (-δ * t) * V x + b / δ)
    (hmin : IsSmallSetDoeblinMinorized (P T) {x | V x ≤ R} α ν) :
    ∃ π : Measure S,
      (IsProbabilityMeasure π ∧ ∀ t ≥ 0, (P t).Invariant π) ∧
      (∀ π' : Measure S, IsProbabilityMeasure π' → (∀ t ≥ 0, (P t).Invariant π') → π' = π) ∧
      Integrable V π ∧ ∫ x, V x ∂π ≤ b / δ ∧
      ∃ M > 0, ∃ ρ > 0, ∀ t ≥ 0, ∀ x : S,
        weightedTVDist V (P t x) π ≤ M * V x * Real.exp (-ρ * t) := by
  have : IsMarkovKernel (P T) := hP.isMarkovKernel hT.le
  have hV0 : ∀ x, 0 ≤ V x := fun x ↦ le_trans zero_le_one (hV1 x)
  have hγ0 : 0 ≤ Real.exp (-δ * T) := (Real.exp_pos _).le
  have hγ1 : Real.exp (-δ * T) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hK0 : 0 ≤ b / δ := div_nonneg hb hδ.le
  obtain ⟨π, ⟨hπ_prob, hπ_all⟩, hπ_uniq⟩ :=
    existsUnique_invariant_of_semigroup_drift_minorization hP hV hV1 hδ hb hT hα0 hR hdrift hmin
  have hπ_T : (P T).Invariant π := hπ_all T hT.le
  have hVπ : Integrable V π :=
    (integrable_and_integral_le_of_drift_invariant hV hV0 hγ1 hK0 (hdrift T hT.le) hπ_T).1
  have hVπ_bound : ∫ x, V x ∂π ≤ b / δ := by
    have hstep_t : ∀ t : ℝ, 0 ≤ t →
        ∫ x, V x ∂π ≤ Real.exp (-δ * t) * (∫ x, V x ∂π) + b / δ := fun t ht ↦ by
      have : IsMarkovKernel (P t) := hP.isMarkovKernel ht
      have hinv := hπ_all t ht
      have hVt : Integrable V ((P t) ∘ₘ π) := by rwa [hinv.def]
      calc ∫ x, V x ∂π = ∫ x, V x ∂((P t) ∘ₘ π) := by rw [hinv.def]
        _ = ∫ x, ∫ y, V y ∂(P t x) ∂π := integral_comp_measure hVt
        _ ≤ ∫ x, (Real.exp (-δ * t) * V x + b / δ) ∂π := by
          have hint_inner : Integrable (fun x ↦ ∫ y, V y ∂(P t x)) π := by
            have h' : Integrable V ((P t ∘ₖ Kernel.const Unit π) ()) := by
              rwa [← Measure.comp_eq_comp_const_apply]
            simpa [Kernel.const_apply] using h'.integral_comp
          exact integral_mono hint_inner ((hVπ.const_mul _).add (integrable_const _))
            fun x ↦ (hdrift t ht x).2
        _ = Real.exp (-δ * t) * (∫ x, V x ∂π) + b / δ := by
          rw [integral_add (hVπ.const_mul _) (integrable_const _), integral_const_mul,
            integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
    have htend : Tendsto (fun t : ℝ ↦ Real.exp (-δ * t) * (∫ x, V x ∂π) + b / δ) atTop
        (𝓝 (0 * (∫ x, V x ∂π) + b / δ)) := by
      refine Tendsto.add (Tendsto.mul ?_ tendsto_const_nhds) tendsto_const_nhds
      have hmul : Tendsto (fun t : ℝ ↦ -δ * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ) tendsto_id
      exact Real.tendsto_exp_atBot.comp hmul
    rw [zero_mul, zero_add] at htend
    exact ge_of_tendsto htend (eventually_ge_atTop 0 |>.mono hstep_t)
  obtain ⟨M₀, hM₀, r, ⟨hr0, hr1⟩, hgeom⟩ :=
    weightedTVDist_pow_invariant_le_of_drift_minorization hV hV0 hγ0 hγ1 hK0 hR hα0
      (hdrift T hT.le) hmin hπ_T
  set ρ : ℝ := -Real.log r / T
  have hlogr : Real.log r < 0 := Real.log_neg hr0 hr1
  have hρ : 0 < ρ := div_pos (neg_pos.mpr hlogr) hT
  set M : ℝ := 2 * M₀ * (1 + b / δ) * r⁻¹
  have hM : 0 < M :=
    mul_pos (mul_pos (mul_pos zero_lt_two hM₀) (by linarith)) (inv_pos.mpr hr0)
  refine ⟨π, ⟨hπ_prob, hπ_all⟩, fun π' h1 h2 ↦ hπ_uniq π' ⟨h1, h2⟩, hVπ, hVπ_bound,
    M, hM, ρ, hρ, fun t ht x ↦ ?_⟩
  set n : ℕ := Nat.floor (t / T)
  set s : ℝ := t - n * T
  have hdiv0 : 0 ≤ t / T := div_nonneg ht hT.le
  have hn_le : (n : ℝ) * T ≤ t := (le_div_iff₀ hT).mp (Nat.floor_le hdiv0)
  have ht_lt : t < ((n : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t / T))
  have hs0 : 0 ≤ s := sub_nonneg.mpr hn_le
  have hts : t = s + (n : ℝ) * T := by dsimp [s]; ring
  set κn : Kernel S S := (P T) ^ n
  have hPt_eq : P t x = κn ∘ₘ (P s x) := by
    rw [hts, hP.comp_apply hs0 (mul_nonneg (Nat.cast_nonneg n) hT.le), hP.mul_nat_eq_pow hT.le n]
  have : IsMarkovKernel (P s) := hP.isMarkovKernel hs0
  have : IsMarkovKernel (P t) := hP.isMarkovKernel ht
  have hVt : Integrable V (P t x) := (hdrift t ht x).1
  have hVs : Integrable V (P s x) := (hdrift s hs0 x).1
  have hstep_bound : weightedTVDist V (P t x) π ≤ 2 * M₀ * r ^ n * ∫ y, V y ∂(P s x) := by
    have hbd_nn : 0 ≤ 2 * M₀ * r ^ n * ∫ y, V y ∂(P s x) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hM₀.le) (pow_nonneg hr0.le n))
        (integral_nonneg hV0)
    refine (weightedTVDist_le_iff hVt hVπ hbd_nn).mpr fun h hm hle ↦ ?_
    have hh_t : Integrable h (P t x) := hVt.mono' hm.aestronglyMeasurable (ae_of_all _ hle)
    have hh_comp : Integrable h (κn ∘ₘ (P s x)) := hPt_eq ▸ hh_t
    have hint_inner : Integrable (fun y ↦ ∫ z, h z ∂κn y) (P s x) := by
      have h' : Integrable h ((κn ∘ₖ Kernel.const Unit (P s x)) ()) := by
        rwa [← Measure.comp_eq_comp_const_apply]
      simpa [Kernel.const_apply] using h'.integral_comp
    have hdiff : ∫ z, h z ∂(P t x) - ∫ z, h z ∂π =
        ∫ y, (∫ z, h z ∂κn y - ∫ z, h z ∂π) ∂(P s x) := by
      rw [hPt_eq, integral_comp_measure hh_comp,
        integral_sub hint_inner (integrable_const _), integral_const, smul_eq_mul,
        Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
    rw [hdiff]
    have hpt_y : ∀ y : S, |∫ z, h z ∂κn y - ∫ z, h z ∂π| ≤ 2 * M₀ * r ^ n * V y :=
      fun y ↦ by
        have hVy : Integrable V (κn y) :=
          (integrable_comp_pow_and_drift hV hV0 hγ0 hγ1 hK0 (hdrift T hT.le) y n).1
        have h1 : |∫ z, h z ∂κn y - ∫ z, h z ∂π| ≤
            weightedTVDist (fun z ↦ 1 + V z) (κn y) π :=
          abs_integral_sub_le_weightedTVDist (W := fun z ↦ 1 + V z)
            ((integrable_const 1).add hVy) ((integrable_const 1).add hVπ) hm
            fun z ↦ (hle z).trans (by linarith)
        have h2 : weightedTVDist (fun z ↦ 1 + V z) (κn y) π ≤ M₀ * (1 + V y) * r ^ n := hgeom y n
        have h1Vy : 1 + V y ≤ 2 * V y := by linarith [hV1 y]
        have hrn : 0 ≤ r ^ n := pow_nonneg hr0.le n
        have h3 : M₀ * (1 + V y) * r ^ n ≤ 2 * M₀ * r ^ n * V y := by
          have hM₀_vy : M₀ * (1 + V y) ≤ 2 * M₀ * V y := by nlinarith
          nlinarith
        exact h1.trans (h2.trans h3)
    calc |∫ y, (∫ z, h z ∂κn y - ∫ z, h z ∂π) ∂(P s x)|
        ≤ ∫ y, |∫ z, h z ∂κn y - ∫ z, h z ∂π| ∂(P s x) := abs_integral_le_integral_abs
      _ ≤ ∫ y, (2 * M₀ * r ^ n * V y) ∂(P s x) :=
        integral_mono (hint_inner.sub (integrable_const _)).norm (hVs.const_mul _) hpt_y
      _ = 2 * M₀ * r ^ n * ∫ y, V y ∂(P s x) := integral_const_mul _ _
  have hVs_le : ∫ y, V y ∂(P s x) ≤ (1 + b / δ) * V x := by
    have hexp_le : Real.exp (-δ * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h1 := (hdrift s hs0 x).2
    nlinarith [hV1 x]
  have hrn_le : r ^ n ≤ r⁻¹ * Real.exp (-ρ * t) := by
    have hrn_exp : r ^ n = Real.exp (-ρ * ((n : ℝ) * T)) := by
      rw [← Real.rpow_natCast r n, Real.rpow_def_of_pos hr0]
      congr 1
      dsimp only [ρ]
      field_simp [hT.ne']
    have hinv_exp : r⁻¹ = Real.exp (ρ * T) := by
      rw [← Real.exp_log hr0, ← Real.exp_neg]
      congr 1
      dsimp only [ρ]
      field_simp [hT.ne']
    rw [hrn_exp, hinv_exp, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hcoeff_nn : 0 ≤ 2 * M₀ * r ^ n :=
    mul_nonneg (mul_nonneg zero_le_two hM₀.le) (pow_nonneg hr0.le n)
  have hcoeff2_nn : 0 ≤ 2 * M₀ * (1 + b / δ) * V x :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hM₀.le) (by linarith)) (hV0 x)
  calc weightedTVDist V (P t x) π
      ≤ 2 * M₀ * r ^ n * ∫ y, V y ∂(P s x) := hstep_bound
    _ ≤ 2 * M₀ * r ^ n * ((1 + b / δ) * V x) := mul_le_mul_of_nonneg_left hVs_le hcoeff_nn
    _ = 2 * M₀ * (1 + b / δ) * V x * r ^ n := by ring
    _ ≤ 2 * M₀ * (1 + b / δ) * V x * (r⁻¹ * Real.exp (-ρ * t)) :=
      mul_le_mul_of_nonneg_left hrn_le hcoeff2_nn
    _ = M * V x * Real.exp (-ρ * t) := by dsimp only [M]; ring

/-- **Weight-comparison corollary**: if `c * W ≤ V ≤ C * W` (`c, C > 0`) for a nonnegative
measurable weight `W`, then exponential decay in `weightedTVDist V` transfers to
`weightedTVDist W` with constant `M * C / c` and the same decay rate `ρ`. -/
theorem weightedTVDist_exponential_decay_of_weight_equiv {P : ℝ → Kernel S S} {π : Measure S}
    {V W : S → ℝ} (hW : Measurable W) (hW0 : ∀ x, 0 ≤ W x)
    {c C M ρ : ℝ} (hc : 0 < c) (hC : 0 < C) (hM : 0 ≤ M)
    (hcW : ∀ x, c * W x ≤ V x) (hVC : ∀ x, V x ≤ C * W x)
    (hVπ : Integrable V π) (hVP : ∀ t ≥ 0, ∀ x, Integrable V (P t x))
    (hdecay : ∀ t ≥ 0, ∀ x : S, weightedTVDist V (P t x) π ≤ M * V x * Real.exp (-ρ * t)) :
    ∀ t ≥ 0, ∀ x : S, weightedTVDist W (P t x) π ≤ (M * C / c) * W x * Real.exp (-ρ * t) := by
  intro t ht x
  have hW_le_inv : ∀ y, |W y| ≤ c⁻¹ * V y := fun y ↦ by
    rw [abs_of_nonneg (hW0 y)]
    exact (le_inv_mul_iff₀ hc).mpr (hcW y)
  have hWπ : Integrable W π :=
    (hVπ.const_mul c⁻¹).mono' hW.aestronglyMeasurable (ae_of_all _ hW_le_inv)
  have hWP : Integrable W (P t x) :=
    ((hVP t ht x).const_mul c⁻¹).mono' hW.aestronglyMeasurable (ae_of_all _ hW_le_inv)
  calc weightedTVDist W (P t x) π
      ≤ c⁻¹ * weightedTVDist V (P t x) π :=
        weightedTVDist_le_inv_mul_of_mul_le hc hWP hWπ (hVP t ht x) hVπ hcW
    _ ≤ c⁻¹ * (M * V x * Real.exp (-ρ * t)) :=
        mul_le_mul_of_nonneg_left (hdecay t ht x) (inv_nonneg.mpr hc.le)
    _ ≤ c⁻¹ * (M * (C * W x) * Real.exp (-ρ * t)) := by
        have hexp : 0 ≤ Real.exp (-ρ * t) := (Real.exp_pos _).le
        have h1 : M * V x * Real.exp (-ρ * t) ≤ M * (C * W x) * Real.exp (-ρ * t) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hVC x) hM) hexp
        exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
    _ = (M * C / c) * W x * Real.exp (-ρ * t) := by
        have := hC
        field_simp [hc.ne']

end ContinuousTimeSemigroup

/-! ### 4. Continuous-Time Reset Semigroup and Nontrivial Witnesses -/

section Witnesses

variable {S : Type*} [MeasurableSpace S]

/-- **Rate-`1` continuous-time reset semigroup** with target measure `ν`:
`resetSemigroup ν t = resetMixtureKernel (1 - Real.exp (-t)) ν`.
For `t ≥ 0` and a probability measure `ν`, `resetSemigroup ν t x = e^{-t} δ_x + (1 - e^{-t}) ν`. -/
def resetSemigroup (ν : Measure S) (t : ℝ) : Kernel S S :=
  resetMixtureKernel (1 - Real.exp (-t)) ν

/-- Definitional unfolding of `ProbabilityTheory.resetSemigroup`. -/
theorem resetSemigroup_def (ν : Measure S) (t : ℝ) :
    resetSemigroup ν t = resetMixtureKernel (1 - Real.exp (-t)) ν := rfl

/-- Pointwise evaluation of `ProbabilityTheory.resetSemigroup`. -/
@[simp, grind =]
theorem resetSemigroup_apply (ν : Measure S) (t : ℝ) (x : S) :
    resetSemigroup ν t x =
      ENNReal.ofReal (Real.exp (-t)) • Measure.dirac x +
        ENNReal.ofReal (1 - Real.exp (-t)) • ν := by
  rw [resetSemigroup_def, resetMixtureKernel_apply, sub_sub_cancel]

/-- For every probability measure `ν`, `resetSemigroup ν` is a continuous-time Markov semigroup. -/
theorem isMarkovSemigroup_resetSemigroup (ν : Measure S) [IsProbabilityMeasure ν] :
    IsMarkovSemigroup (resetSemigroup ν) := by
  refine ⟨fun t ht ↦ ?_, ?_, fun s hs t ht ↦ ?_⟩
  · have h1 : 0 ≤ 1 - Real.exp (-t) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have h2 : 1 - Real.exp (-t) ≤ 1 := by linarith [Real.exp_pos (-t)]
    exact isMarkovKernel_resetMixtureKernel h1 h2 ν
  · simp [resetSemigroup_def]
  · ext x B hB
    rw [Kernel.comp_apply]
    simp only [resetSemigroup_def]
    rw [resetMixtureKernel_comp]
    have h1s : 0 ≤ 1 - Real.exp (-s) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have h1t : 0 ≤ 1 - Real.exp (-t) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have h2s : 1 - Real.exp (-s) ≤ 1 := by linarith [Real.exp_pos (-s)]
    have : IsMarkovKernel (resetMixtureKernel (1 - Real.exp (-s)) ν) :=
      isMarkovKernel_resetMixtureKernel h1s h2s ν
    rw [measure_univ, mul_one, resetMixtureKernel_apply, resetMixtureKernel_apply,
      sub_sub_cancel, sub_sub_cancel, sub_sub_cancel]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, mul_add]
    have hc1 : ENNReal.ofReal (Real.exp (-t)) *
          (ENNReal.ofReal (Real.exp (-s)) * Measure.dirac x B) =
        ENNReal.ofReal (Real.exp (-(s + t))) * Measure.dirac x B := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos (-t)).le, ← Real.exp_add]
      exact congrArg (fun u : ℝ ↦ ENNReal.ofReal (Real.exp u) * Measure.dirac x B) (by ring)
    have hc2 : ENNReal.ofReal (Real.exp (-t)) * (ENNReal.ofReal (1 - Real.exp (-s)) * ν B) +
        ENNReal.ofReal (1 - Real.exp (-t)) * ν B =
        ENNReal.ofReal (1 - Real.exp (-(s + t))) * ν B := by
      rw [← mul_assoc, ← add_mul, ← ENNReal.ofReal_mul (Real.exp_pos (-t)).le,
        ← ENNReal.ofReal_add (mul_nonneg (Real.exp_pos (-t)).le h1s) h1t]
      refine congrArg (fun r : ℝ ↦ ENNReal.ofReal r * ν B) ?_
      have hexp : Real.exp (-t) * Real.exp (-s) = Real.exp (-(s + t)) := by
        rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
      linarith
    rw [add_assoc, hc1, hc2]

/-- For every `t ≥ 0` and probability measure `ν`, `ν` is invariant under `resetSemigroup ν t`. -/
theorem invariant_resetSemigroup (ν : Measure S) [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 ≤ t) :
    (resetSemigroup ν t).Invariant ν :=
  invariant_resetMixtureKernel (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
    (by linarith [Real.exp_pos (-t)]) ν

/-- The constant identity family `fun _ ↦ Kernel.id` is a continuous-time Markov semigroup. -/
theorem isMarkovSemigroup_const_id : IsMarkovSemigroup (fun _ : ℝ ↦ (Kernel.id : Kernel S S)) :=
  ⟨fun _ _ ↦ inferInstance, rfl, fun _ _ _ _ ↦ by simp⟩

/-- **Nontrivial positive witness on `Bool`**: the continuous-time reset semigroup toward
`Measure.dirac false` with nonconstant weight `V b = if b then 2 else 1` satisfies all hypotheses
of `existsUnique_invariant_exponential_ergodic_of_semigroup_drift_minorization`, and converges
exponentially to its unique invariant law `Measure.dirac false`. -/
theorem exists_isMarkovSemigroup_exponential_ergodic_bool :
    ∃ (P : ℝ → Kernel Bool Bool) (V : Bool → ℝ) (π : Measure Bool),
      IsMarkovSemigroup P ∧ Measurable V ∧ (∀ x, 1 ≤ V x) ∧ V false ≠ V true ∧
      IsProbabilityMeasure π ∧ (∀ t ≥ 0, (P t).Invariant π) ∧
      (∀ π' : Measure Bool, IsProbabilityMeasure π' → (∀ t ≥ 0, (P t).Invariant π') → π' = π) ∧
      ∃ M > 0, ∃ ρ > 0, ∀ t ≥ 0, ∀ x : Bool,
        weightedTVDist V (P t x) π ≤ M * V x * Real.exp (-ρ * t) := by
  let ν : Measure Bool := Measure.dirac false
  have : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.dirac false))
  let P : ℝ → Kernel Bool Bool := resetSemigroup ν
  let V : Bool → ℝ := fun b ↦ if b then 2 else 1
  have hP : IsMarkovSemigroup P := isMarkovSemigroup_resetSemigroup ν
  have hV : Measurable V := Measurable.of_discrete
  have hV1 : ∀ x : Bool, 1 ≤ V x := fun x ↦ by cases x <;> norm_num [V]
  have hdrift : ∀ t ≥ 0, ∀ x : Bool,
      Integrable V (P t x) ∧ ∫ y, V y ∂(P t x) ≤ Real.exp (-(1 : ℝ) * t) * V x + 1 / 1 := by
    intro t ht x
    have : IsMarkovKernel (P t) := hP.isMarkovKernel ht
    refine ⟨Integrable.of_finite, ?_⟩
    have h1t : 0 ≤ 1 - Real.exp (-t) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have : IsFiniteMeasure (ENNReal.ofReal (Real.exp (-t)) • Measure.dirac x) := ⟨by simp⟩
    have : IsFiniteMeasure (ENNReal.ofReal (1 - Real.exp (-t)) • ν) :=
      ⟨by rw [_root_.smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩
    have hVdir1 : Integrable V (ENNReal.ofReal (Real.exp (-t)) • Measure.dirac x) :=
      Integrable.of_finite
    have hVdir2 : Integrable V (ENNReal.ofReal (1 - Real.exp (-t)) • ν) :=
      Integrable.of_finite
    rw [show P t x = ENNReal.ofReal (Real.exp (-t)) • Measure.dirac x +
        ENNReal.ofReal (1 - Real.exp (-t)) • ν from resetSemigroup_apply ν t x,
      integral_add_measure hVdir1 hVdir2, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (Real.exp_pos (-t)).le, ENNReal.toReal_ofReal h1t,
      smul_eq_mul, smul_eq_mul, integral_dirac, integral_dirac]
    simp only [V, Bool.false_eq_true, ↓reduceIte, mul_one, neg_mul, one_mul, div_one]
    linarith [Real.exp_pos (-t)]
  have hR : 2 * ((1 : ℝ) / 1) / (1 - Real.exp (-(1 : ℝ) * 1)) < 4 := by
    have hexp : Real.exp (-1 : ℝ) < 1 / 2 := by
      have h1 : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      simpa using h1
    have hden : 0 < 1 - Real.exp (-(1 : ℝ) * 1) := by
      rw [neg_mul, one_mul]; linarith
    rw [div_lt_iff₀ hden, neg_mul, one_mul]
    linarith
  have hα0 : 0 < 1 - Real.exp (-1 : ℝ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hmin : IsSmallSetDoeblinMinorized (P 1) {x | V x ≤ 4} (1 - Real.exp (-1)) ν :=
    isSmallSetDoeblinMinorized_resetMixtureKernel hα0.le _ ν
  obtain ⟨π, ⟨hπ_prob, hπ_all⟩, hπ_uniq, -, -, M, hM, ρ, hρ, hdecay⟩ :=
    existsUnique_invariant_exponential_ergodic_of_semigroup_drift_minorization hP hV hV1
      (δ := 1) (b := 1) (T := 1) (R := 4) (α := 1 - Real.exp (-1))
      zero_lt_one zero_le_one zero_lt_one hα0 hR hdrift hmin
  exact ⟨P, V, π, hP, hV, hV1, by norm_num [V], hπ_prob, hπ_all, hπ_uniq, M, hM, ρ, hρ, hdecay⟩

/-- **Nontrivial negative witness on `Bool` (failure of uniqueness without minorization/drift)**:
the identity semigroup `fun _ ↦ Kernel.id` is a valid Markov semigroup on `Bool` admitting two
distinct invariant probability measures (`Measure.dirac false ≠ Measure.dirac true`). -/
theorem not_unique_invariant_const_id_bool :
    IsMarkovSemigroup (fun _ : ℝ ↦ (Kernel.id : Kernel Bool Bool)) ∧
      ∃ π₁ π₂ : Measure Bool,
        IsProbabilityMeasure π₁ ∧ IsProbabilityMeasure π₂ ∧
        (∀ t ≥ 0, (Kernel.id : Kernel Bool Bool).Invariant π₁) ∧
        (∀ t ≥ 0, (Kernel.id : Kernel Bool Bool).Invariant π₂) ∧
        π₁ ≠ π₂ := by
  refine ⟨isMarkovSemigroup_const_id, Measure.dirac false, Measure.dirac true, inferInstance,
    inferInstance, fun _ _ ↦ Measure.id_comp, fun _ _ ↦ Measure.id_comp, fun heq ↦ ?_⟩
  have h := congrArg (fun m : Measure Bool ↦ m {false}) heq
  simp at h

/-- **Non-tautology witness for `IsMarkovSemigroup`**: on `Bool`, the constant Dirac kernel family
`fun _ ↦ Kernel.const Bool (Measure.dirac false)` fails `IsMarkovSemigroup` because at `t = 0` it
does not equal `Kernel.id`. -/
theorem not_isMarkovSemigroup_const_dirac_bool :
    ¬ IsMarkovSemigroup (fun _ : ℝ ↦ Kernel.const Bool (Measure.dirac false)) := by
  intro h
  have h0 := congrArg (fun κ : Kernel Bool Bool ↦ κ true {true}) h.zero_eq_id
  simp [Kernel.id_apply] at h0

end Witnesses

end ProbabilityTheory
