module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Continuous Energy Estimates and Samarskii Two- and Three-Level Operator Schemes

Hilbert-space energy estimates, canonical operator-difference formulations, step solvability, and
sharpness witnesses for two-level and three-level weighted time-stepping schemes.

The continuous and discrete energy bounds hold on any real inner product space
(`[NormedAddCommGroup H] [InnerProductSpace ℝ H]`) for symmetric bounded operators
`A.IsSymmetric` (`(A : H →ₗ[ℝ] H).IsSymmetric`, equivalent to `IsSelfAdjoint A` via
`ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric` whenever `[CompleteSpace H]`). Completeness
`[CompleteSpace H]` is required only for the unconditional step-solvability theorems via
`ContinuousLinearMap.IsPositive.isUnit_one_add`.

## Main declarations

* `PaperLib.NumericalAnalysis.SolutionSplitting.inner_self_continuous_cauchy_le`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.inner_self_continuous_cauchy_le_of_continuousOn`:
  continuous Cauchy energy estimates on `[0, t]` for `v'(s) = φ s - A (v s)`.
* `PaperLib.NumericalAnalysis.SolutionSplitting.IsTwoLevelCanonicalStep`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.isTwoLevelCanonicalStep_def`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.isTwoLevelCanonicalStep_iff`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.IsTwoLevelWeightedStep`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.isTwoLevelWeightedStep_def`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.isTwoLevelWeightedStep_iff`:
  two-level Samarskii canonical and weighted step predicates.
* `PaperLib.NumericalAnalysis.SolutionSplitting.twoLevelCanonical_step_bound`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.twoLevelCanonical_energy_bound`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.isTwoLevelCanonicalStep_of_weighted`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.twoLevelWeighted_energy_bound`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.existsUnique_twoLevelWeighted_step`:
  two-level step and telescoping energy bounds, weighted-to-canonical reduction, and step
  solvability.
* `PaperLib.NumericalAnalysis.SolutionSplitting.threeLevelAvg`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.threeLevelAvg_def`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.threeLevelAvg_self`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.threeLevelDiffQuot`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.threeLevelDiffQuot_def`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.threeLevelDiffQuot_self`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.threeLevelDiffQuot_zero_step`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.IsThreeLevelCanonicalStep`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.isThreeLevelCanonicalStep_def`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.isThreeLevelCanonicalStep_iff`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.IsThreeLevelWeightedStep`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.isThreeLevelWeightedStep_def`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.isThreeLevelWeightedStep_iff`:
  three-level averages, difference quotients, and Samarskii canonical and weighted step predicates.
* `PaperLib.NumericalAnalysis.SolutionSplitting.threeLevelCanonical_step_bound`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.threeLevelCanonical_energy_bound`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.isThreeLevelCanonicalStep_of_weighted`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.threeLevelWeighted_canonical_energy_bound`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.threeLevelWeighted_energy_bound`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.existsUnique_threeLevelWeighted_step_of_nonneg`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.existsUnique_threeLevelWeighted_step`:
  three-level step and telescoping energy bounds, weighted-to-canonical reduction, and step
  solvability.
* `PaperLib.NumericalAnalysis.SolutionSplitting.exists_twoLevelWeighted_energy_growth_finTwo`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.exists_threeLevelWeighted_energy_growth_finTwo`:
  concrete sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` for `σ < 1 / 2` (two-level) and
  `σ < 1 / 4` (three-level).

## References

* P. N. Vabishchevich, *Additive Operator-Difference Schemes: Splitting Schemes*, Walter de
  Gruyter, Berlin, 2013, doi:10.1515/9783110321463.
* P. Vabishchevich, *On a new class of additive (splitting) operator-difference schemes*,
  Math. Comp. **81** (2011), no. 277, 267–276, doi:10.1090/s0025-5718-2011-02492-0.
* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, Springer-Verlag,
  Berlin, 1997, doi:10.1007/978-3-662-03359-3.
* Petr N. Vabishchevich, *Subdomain solution decomposition method for nonstationary problems*,
  arXiv:2206.12143 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace PaperLib.NumericalAnalysis.SolutionSplitting

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma inner_sub_add_eq_of_isSymmetric {A : H →L[ℝ] H} (hA : A.IsSymmetric)
    (x y : H) : ⟪x - y, A (x + y)⟫_ℝ = ⟪x, A x⟫_ℝ - ⟪y, A y⟫_ℝ := by
  rw [map_add, inner_sub_left, inner_add_right, inner_add_right]
  have hxy : ⟪x, A y⟫_ℝ = ⟪y, A x⟫_ℝ := by rw [← hA.apply_clm, real_inner_comm]
  linarith

private lemma inner_sub_sq_le_quarter_norm_sq (w φ : H) :
    ⟪w, φ⟫_ℝ - ‖w‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖φ‖ ^ 2 := by
  have hsq : 0 ≤ ‖(1 / 2 : ℝ) • φ - w‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num), inner_smul_left,
    RCLike.conj_to_real] at hsq
  have hcomm : ⟪φ, w⟫_ℝ = ⟪w, φ⟫_ℝ := real_inner_comm w φ
  rw [hcomm, mul_pow] at hsq
  linarith

private lemma existsUnique_of_isUnit_apply {u : (H →L[ℝ] H)ˣ} {P : H → Prop} (rhs : H)
    (hequiv : ∀ y : H, P y ↔ (u : H →L[ℝ] H) y = rhs) : ∃! y : H, P y := by
  refine ⟨((u⁻¹ : (H →L[ℝ] H)ˣ) : H →L[ℝ] H) rhs, (hequiv _).mpr ?_, fun y hy ↦ ?_⟩
  · change ((u * u⁻¹ : (H →L[ℝ] H)ˣ) : H →L[ℝ] H) rhs = rhs
    simp
  · have hy' := (hequiv y).mp hy
    calc y = ((u⁻¹ * u : (H →L[ℝ] H)ˣ) : H →L[ℝ] H) y := by simp
      _ = ((u⁻¹ : (H →L[ℝ] H)ˣ) : H →L[ℝ] H) ((u : H →L[ℝ] H) y) := rfl
      _ = ((u⁻¹ : (H →L[ℝ] H)ˣ) : H →L[ℝ] H) rhs := by rw [hy']

end Helpers

/-! ### 1. Continuous Cauchy Energy Estimate -/

section ContinuousEnergy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Continuous Cauchy energy estimate for a symmetric bounded operator `A : H →L[ℝ] H`:
if `v'(s) = φ s - A (v s)` on `[0, t]` with `0 ≤ t`, and both `φ` and `‖φ ·‖ ^ 2` are interval
integrable on `0..t`, then
`⟪v t, A (v t)⟫_ℝ ≤ ⟪v 0, A (v 0)⟫_ℝ + (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, ‖φ s‖ ^ 2`. -/
theorem inner_self_continuous_cauchy_le {A : H →L[ℝ] H} (hA : A.IsSymmetric) {t : ℝ} (ht : 0 ≤ t)
    {v φ : ℝ → H} (hv : ∀ s ∈ Set.Icc 0 t, HasDerivAt v (φ s - A (v s)) s)
    (hφ_int : IntervalIntegrable φ MeasureTheory.volume 0 t)
    (hφ_sq : IntervalIntegrable (fun s ↦ ‖φ s‖ ^ 2) MeasureTheory.volume 0 t) :
    ⟪v t, A (v t)⟫_ℝ ≤ ⟪v 0, A (v 0)⟫_ℝ + (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, ‖φ s‖ ^ 2 := by
  let E : ℝ → ℝ := fun s ↦ ⟪v s, A (v s)⟫_ℝ
  let E' : ℝ → ℝ := fun s ↦ 2 * ⟪A (v s), φ s⟫_ℝ - 2 * ‖A (v s)‖ ^ 2
  have hderiv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt E (E' s) s := by
    intro s hs
    have hs_icc : s ∈ Set.Icc 0 t := by rwa [Set.uIcc_of_le ht] at hs
    have hvs := hv s hs_icc
    have hAvs : HasDerivAt (fun r ↦ A (v r)) (A (φ s - A (v s))) s :=
      A.hasFDerivAt.comp_hasDerivAt s hvs
    have hE := hvs.inner ℝ hAvs
    have hsymm : ⟪v s, A (φ s - A (v s))⟫_ℝ = ⟪φ s - A (v s), A (v s)⟫_ℝ := by
      rw [← hA.apply_clm, real_inner_comm]
    have hcomm : ⟪φ s, A (v s)⟫_ℝ = ⟪A (v s), φ s⟫_ℝ := real_inner_comm (A (v s)) (φ s)
    have hval : ⟪v s, A (φ s - A (v s))⟫_ℝ + ⟪φ s - A (v s), A (v s)⟫_ℝ = E' s := by
      rw [hsymm, inner_sub_left, real_inner_self_eq_norm_sq, hcomm]
      dsimp only [E']
      ring
    exact hval ▸ hE
  have hv_cont : ContinuousOn v (Set.Icc 0 t) :=
    fun s hs ↦ (hv s hs).continuousAt.continuousWithinAt
  have hAv_cont : ContinuousOn (fun s ↦ A (v s)) (Set.Icc 0 t) :=
    A.continuous.comp_continuousOn hv_cont
  have h_inner_int :
      IntervalIntegrable (fun s ↦ ⟪A (v s), φ s⟫_ℝ) MeasureTheory.volume 0 t := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hAv_cont
    have hAv_meas :
        MeasureTheory.AEStronglyMeasurable (fun s ↦ A (v s))
          (MeasureTheory.volume.restrict (Set.Ioc 0 t)) :=
      hAv_cont.aestronglyMeasurable_of_subset_isCompact isCompact_Icc measurableSet_Ioc
        Set.Ioc_subset_Icc_self
    have h_meas :
        MeasureTheory.AEStronglyMeasurable (fun s ↦ ⟪A (v s), φ s⟫_ℝ)
          (MeasureTheory.volume.restrict (Set.Ioc 0 t)) :=
      hAv_meas.inner hφ_int.1.aestronglyMeasurable
    have h_bound :
        ∀ᵐ s ∂(MeasureTheory.volume.restrict (Set.Ioc 0 t)),
          ‖⟪A (v s), φ s⟫_ℝ‖ ≤ C * ‖φ s‖ := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs
      calc ‖⟪A (v s), φ s⟫_ℝ‖ ≤ ‖A (v s)‖ * ‖φ s‖ := norm_inner_le_norm _ _
        _ ≤ C * ‖φ s‖ :=
          mul_le_mul_of_nonneg_right (hC s (Set.Ioc_subset_Icc_self hs)) (norm_nonneg _)
    refine ⟨(hφ_int.1.norm.const_mul C).mono' h_meas h_bound, ?_⟩
    rw [Set.Ioc_eq_empty (not_lt.mpr ht)]
    exact MeasureTheory.integrableOn_empty
  have hAv_sq_int :
      IntervalIntegrable (fun s ↦ ‖A (v s)‖ ^ 2) MeasureTheory.volume 0 t :=
    (hAv_cont.norm.pow 2).intervalIntegrable_of_Icc ht
  have hE'_int : IntervalIntegrable E' MeasureTheory.volume 0 t :=
    (h_inner_int.const_mul 2).sub (hAv_sq_int.const_mul 2)
  have hftc : ∫ s in (0 : ℝ)..t, E' s = E t - E 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hE'_int
  have hpt : ∀ s, E' s ≤ (1 / 2 : ℝ) * ‖φ s‖ ^ 2 := fun s ↦ by
    have hle := inner_sub_sq_le_quarter_norm_sq (A (v s)) (φ s)
    dsimp only [E']
    linarith
  have hmono :
      ∫ s in (0 : ℝ)..t, E' s ≤ ∫ s in (0 : ℝ)..t, (1 / 2 : ℝ) * ‖φ s‖ ^ 2 :=
    intervalIntegral.integral_mono ht hE'_int (hφ_sq.const_mul (1 / 2 : ℝ)) hpt
  rw [hftc, intervalIntegral.integral_const_mul] at hmono
  dsimp only [E] at hmono
  linarith

/-- Continuous Cauchy energy estimate when the forcing term `φ` is continuous on `[0, t]`. -/
theorem inner_self_continuous_cauchy_le_of_continuousOn {A : H →L[ℝ] H} (hA : A.IsSymmetric)
    {t : ℝ} (ht : 0 ≤ t) {v φ : ℝ → H}
    (hv : ∀ s ∈ Set.Icc 0 t, HasDerivAt v (φ s - A (v s)) s)
    (hφ_cont : ContinuousOn φ (Set.Icc 0 t)) :
    ⟪v t, A (v t)⟫_ℝ ≤ ⟪v 0, A (v 0)⟫_ℝ + (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, ‖φ s‖ ^ 2 :=
  inner_self_continuous_cauchy_le hA ht hv (hφ_cont.intervalIntegrable_of_Icc ht)
    ((hφ_cont.norm.pow 2).intervalIntegrable_of_Icc ht)

end ContinuousEnergy

/-! ### 2. Two-Level Samarskii Canonical and Weighted Schemes -/

section TwoLevelSchemes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Two-level Samarskii canonical operator-difference step:
`(1 + τ • D) ((1 / τ) • (y₁ - y₀)) + A ((1 / 2 : ℝ) • (y₁ + y₀)) = φ`. -/
def IsTwoLevelCanonicalStep (A D : H →L[ℝ] H) (τ : ℝ) (y₀ y₁ φ : H) : Prop :=
  (1 + τ • D) ((1 / τ) • (y₁ - y₀)) + A ((1 / 2 : ℝ) • (y₁ + y₀)) = φ

theorem isTwoLevelCanonicalStep_def (A D : H →L[ℝ] H) (τ : ℝ) (y₀ y₁ φ : H) :
    IsTwoLevelCanonicalStep A D τ y₀ y₁ φ =
      ((1 + τ • D) ((1 / τ) • (y₁ - y₀)) + A ((1 / 2 : ℝ) • (y₁ + y₀)) = φ) := by rfl

@[grind =]
theorem isTwoLevelCanonicalStep_iff (A D : H →L[ℝ] H) (τ : ℝ) (y₀ y₁ φ : H) :
    IsTwoLevelCanonicalStep A D τ y₀ y₁ φ ↔
      (1 + τ • D) ((1 / τ) • (y₁ - y₀)) + A ((1 / 2 : ℝ) • (y₁ + y₀)) = φ := by rfl

/-- Two-level weighted operator-difference step with weight `σ`:
`(1 / τ) • (y₁ - y₀) + A (σ • y₁ + (1 - σ) • y₀) = φ`. -/
def IsTwoLevelWeightedStep (A : H →L[ℝ] H) (σ τ : ℝ) (y₀ y₁ φ : H) : Prop :=
  (1 / τ) • (y₁ - y₀) + A (σ • y₁ + (1 - σ) • y₀) = φ

theorem isTwoLevelWeightedStep_def (A : H →L[ℝ] H) (σ τ : ℝ) (y₀ y₁ φ : H) :
    IsTwoLevelWeightedStep A σ τ y₀ y₁ φ =
      ((1 / τ) • (y₁ - y₀) + A (σ • y₁ + (1 - σ) • y₀) = φ) := by rfl

@[grind =]
theorem isTwoLevelWeightedStep_iff (A : H →L[ℝ] H) (σ τ : ℝ) (y₀ y₁ φ : H) :
    IsTwoLevelWeightedStep A σ τ y₀ y₁ φ ↔
      (1 / τ) • (y₁ - y₀) + A (σ • y₁ + (1 - σ) • y₀) = φ := by rfl

/-- Single-step energy bound for the two-level Samarskii canonical scheme when `A` is symmetric,
`0 ≤ D`, and `0 < τ`. -/
theorem twoLevelCanonical_step_bound {A D : H →L[ℝ] H} (hA : A.IsSymmetric) (hD : 0 ≤ D)
    {τ : ℝ} (hτ : 0 < τ) {y₀ y₁ φ : H} (hstep : IsTwoLevelCanonicalStep A D τ y₀ y₁ φ) :
    ⟪y₁, A y₁⟫_ℝ ≤ ⟪y₀, A y₀⟫_ℝ + (1 / 2 : ℝ) * τ * ‖φ‖ ^ 2 := by
  let yt : H := (1 / τ) • (y₁ - y₀)
  have hstep' : (1 + τ • D) yt + A ((1 / 2 : ℝ) • (y₁ + y₀)) = φ :=
    (isTwoLevelCanonicalStep_iff A D τ y₀ y₁ φ).mp hstep
  have hinner_step := congrArg (fun z ↦ ⟪yt, z⟫_ℝ) hstep'
  have h1 : ⟪yt, (1 + τ • D) yt⟫_ℝ = ‖yt‖ ^ 2 + τ * ⟪yt, D yt⟫_ℝ := by
    rw [add_apply, one_apply_eq_self, smul_apply, inner_add_right, real_inner_self_eq_norm_sq,
      inner_smul_right]
  have h2 : ⟪yt, A ((1 / 2 : ℝ) • (y₁ + y₀))⟫_ℝ =
      (1 / τ) * ((1 / 2 : ℝ) * (⟪y₁, A y₁⟫_ℝ - ⟪y₀, A y₀⟫_ℝ)) := by
    dsimp only [yt]
    rw [map_smul, inner_smul_right, inner_smul_left, RCLike.conj_to_real,
      inner_sub_add_eq_of_isSymmetric hA]
    ring
  rw [inner_add_right, h1, h2] at hinner_step
  have hD_nonneg : 0 ≤ ⟪yt, D yt⟫_ℝ :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hD).re_inner_nonneg_right yt
  have hD_term : 0 ≤ τ * ⟪yt, D yt⟫_ℝ := mul_nonneg hτ.le hD_nonneg
  have hq := inner_sub_sq_le_quarter_norm_sq yt φ
  have hdiff : (1 / τ) * ((1 / 2 : ℝ) * (⟪y₁, A y₁⟫_ℝ - ⟪y₀, A y₀⟫_ℝ)) ≤
      (1 / 4 : ℝ) * ‖φ‖ ^ 2 := by
    linarith
  have hmul : 2 * τ * ((1 / τ) * ((1 / 2 : ℝ) * (⟪y₁, A y₁⟫_ℝ - ⟪y₀, A y₀⟫_ℝ))) ≤
      2 * τ * ((1 / 4 : ℝ) * ‖φ‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hdiff (by positivity)
  have h_lhs : 2 * τ * ((1 / τ) * ((1 / 2 : ℝ) * (⟪y₁, A y₁⟫_ℝ - ⟪y₀, A y₀⟫_ℝ))) =
      ⟪y₁, A y₁⟫_ℝ - ⟪y₀, A y₀⟫_ℝ := by
    field_simp [hτ.ne']
  rw [h_lhs] at hmul
  linarith

/-- Telescoping energy bound over `n + 1` steps of the two-level Samarskii canonical scheme. -/
theorem twoLevelCanonical_energy_bound {A D : H →L[ℝ] H} (hA : A.IsSymmetric) (hD : 0 ≤ D)
    {τ : ℝ} (hτ : 0 < τ) {y φ : ℕ → H} (n : ℕ)
    (hstep : ∀ k ≤ n, IsTwoLevelCanonicalStep A D τ (y k) (y (k + 1)) (φ k)) :
    ⟪y (n + 1), A (y (n + 1))⟫_ℝ ≤
      ⟪y 0, A (y 0)⟫_ℝ + (1 / 2 : ℝ) * ∑ k ∈ Finset.range (n + 1), τ * ‖φ k‖ ^ 2 := by
  induction n with
  | zero =>
    simpa [mul_assoc] using twoLevelCanonical_step_bound hA hD hτ (hstep 0 le_rfl)
  | succ m ih =>
    have hprev := ih fun k hk ↦ hstep k (Nat.le_succ_of_le hk)
    have hcur := twoLevelCanonical_step_bound hA hD hτ (hstep (m + 1) le_rfl)
    rw [Finset.sum_range_succ, mul_add]
    linarith

/-- Equivalence between a two-level `σ`-weighted step and a two-level canonical step with
regularizing operator `D = (σ - 1 / 2) • A`, for any `τ ≠ 0`. -/
theorem isTwoLevelCanonicalStep_of_weighted (A : H →L[ℝ] H) (σ : ℝ) {τ : ℝ} (hτ : τ ≠ 0)
    (y₀ y₁ φ : H) :
    IsTwoLevelWeightedStep A σ τ y₀ y₁ φ ↔
      IsTwoLevelCanonicalStep A ((σ - 1 / 2) • A) τ y₀ y₁ φ := by
  rw [isTwoLevelWeightedStep_iff, isTwoLevelCanonicalStep_iff]
  have heq : (1 + τ • ((σ - 1 / 2) • A)) ((1 / τ) • (y₁ - y₀)) +
        A ((1 / 2 : ℝ) • (y₁ + y₀)) =
      (1 / τ) • (y₁ - y₀) + A (σ • y₁ + (1 - σ) • y₀) := by
    simp only [add_apply, one_apply_eq_self, smul_apply, map_smul, map_add, map_sub, smul_add,
      smul_sub, smul_smul]
    have hτ' : 1 / τ * (τ * (σ - 1 / 2)) = σ - 1 / 2 := by field_simp [hτ]
    rw [hτ']
    module
  rw [heq]

/-- Telescoping energy stability bound for the two-level weighted scheme when `0 ≤ A`,
`1 / 2 ≤ σ`, and `0 < τ`. -/
theorem twoLevelWeighted_energy_bound {A : H →L[ℝ] H} (hA : 0 ≤ A) {σ τ : ℝ} (hσ : 1 / 2 ≤ σ)
    (hτ : 0 < τ) {y φ : ℕ → H} (n : ℕ)
    (hstep : ∀ k ≤ n, IsTwoLevelWeightedStep A σ τ (y k) (y (k + 1)) (φ k)) :
    ⟪y (n + 1), A (y (n + 1))⟫_ℝ ≤
      ⟪y 0, A (y 0)⟫_ℝ + (1 / 2 : ℝ) * ∑ k ∈ Finset.range (n + 1), τ * ‖φ k‖ ^ 2 := by
  have hApos := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
  have hD : 0 ≤ (σ - 1 / 2) • A :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (hApos.smul_of_nonneg (sub_nonneg.mpr hσ))
  exact twoLevelCanonical_energy_bound hApos.isSymmetric hD hτ n fun k hk ↦
    (isTwoLevelCanonicalStep_of_weighted A σ hτ.ne' _ _ _).mp (hstep k hk)

/-- Unconditional unique solvability of one step of the two-level weighted scheme on a complete
real Hilbert space for `0 ≤ A`, `0 < τ`, and `0 ≤ σ`. -/
theorem existsUnique_twoLevelWeighted_step [CompleteSpace H] {A : H →L[ℝ] H} (hA : 0 ≤ A)
    {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 < τ) (y₀ φ : H) :
    ∃! y₁ : H, IsTwoLevelWeightedStep A σ τ y₀ y₁ φ := by
  have hApos := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
  have hTpos : ((τ * σ) • A).IsPositive := hApos.smul_of_nonneg (mul_nonneg hτ.le hσ)
  obtain ⟨u, hu⟩ := hTpos.isUnit_one_add
  let rhs : H := y₀ + τ • φ - (τ * (1 - σ)) • A y₀
  have hinv_ne : (1 / τ : ℝ) ≠ 0 := one_div_ne_zero hτ.ne'
  have hequiv : ∀ y₁ : H,
      IsTwoLevelWeightedStep A σ τ y₀ y₁ φ ↔ (u : H →L[ℝ] H) y₁ = rhs := fun y₁ ↦ by
    rw [isTwoLevelWeightedStep_iff, hu, ← sub_eq_zero, ← sub_eq_zero (a := (1 + (τ * σ) • A) y₁)]
    have hrel : (1 / τ) • (y₁ - y₀) + A (σ • y₁ + (1 - σ) • y₀) - φ =
        (1 / τ) • ((1 + (τ * σ) • A) y₁ - rhs) := by
      dsimp only [rhs]
      simp only [add_apply, one_apply_eq_self, smul_apply, map_add, map_smul, smul_add, smul_sub,
        smul_smul]
      have hτ1 : 1 / τ * (τ * σ) = σ := by field_simp [hτ.ne']
      have hτ2 : 1 / τ * (τ * (1 - σ)) = 1 - σ := by field_simp [hτ.ne']
      have hτ3 : 1 / τ * τ = 1 := by field_simp [hτ.ne']
      rw [hτ1, hτ2, hτ3]
      module
    rw [hrel, smul_eq_zero, or_iff_right_of_imp (fun h ↦ absurd h hinv_ne)]
  exact existsUnique_of_isUnit_apply rhs hequiv

end TwoLevelSchemes

/-! ### 3. Three-Level Samarskii Canonical and Weighted Schemes -/

section ThreeLevelSchemes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Two-point midpoint average `(1 / 2 : ℝ) • (y₁ + y₀)` used in three-level schemes. -/
def threeLevelAvg (y₀ y₁ : H) : H := (1 / 2 : ℝ) • (y₁ + y₀)

theorem threeLevelAvg_def (y₀ y₁ : H) :
    threeLevelAvg y₀ y₁ = (1 / 2 : ℝ) • (y₁ + y₀) := by rfl

@[simp, grind =]
theorem threeLevelAvg_self (y : H) : threeLevelAvg y y = y := by
  rw [threeLevelAvg_def, ← two_smul ℝ y, smul_smul]
  norm_num

/-- Backward difference quotient `(1 / τ) • (y₁ - y₀)` used in three-level schemes. -/
def threeLevelDiffQuot (τ : ℝ) (y₀ y₁ : H) : H := (1 / τ) • (y₁ - y₀)

theorem threeLevelDiffQuot_def (τ : ℝ) (y₀ y₁ : H) :
    threeLevelDiffQuot τ y₀ y₁ = (1 / τ) • (y₁ - y₀) := by rfl

@[simp, grind =]
theorem threeLevelDiffQuot_self (τ : ℝ) (y : H) : threeLevelDiffQuot τ y y = 0 := by
  rw [threeLevelDiffQuot_def, sub_self, smul_zero]

@[simp, grind =]
theorem threeLevelDiffQuot_zero_step (y₀ y₁ : H) : threeLevelDiffQuot 0 y₀ y₁ = 0 := by
  rw [threeLevelDiffQuot_def, div_zero, zero_smul]

/-- Three-level Samarskii canonical operator-difference step on `(y₀, y₁, y₂)`:
`(1 / 2 : ℝ) • (r₂ + r₁) + D ((1 / τ) • (r₂ - r₁)) + A ((1 / 2 : ℝ) • (s₂ + s₁)) = φ`,
where `r₁ = threeLevelDiffQuot τ y₀ y₁`, `r₂ = threeLevelDiffQuot τ y₁ y₂`,
`s₁ = threeLevelAvg y₀ y₁`, and `s₂ = threeLevelAvg y₁ y₂`. -/
def IsThreeLevelCanonicalStep (A D : H →L[ℝ] H) (τ : ℝ) (y₀ y₁ y₂ φ : H) : Prop :=
  (1 / 2 : ℝ) • (threeLevelDiffQuot τ y₁ y₂ + threeLevelDiffQuot τ y₀ y₁) +
    D ((1 / τ) • (threeLevelDiffQuot τ y₁ y₂ - threeLevelDiffQuot τ y₀ y₁)) +
    A ((1 / 2 : ℝ) • (threeLevelAvg y₁ y₂ + threeLevelAvg y₀ y₁)) = φ

theorem isThreeLevelCanonicalStep_def (A D : H →L[ℝ] H) (τ : ℝ) (y₀ y₁ y₂ φ : H) :
    IsThreeLevelCanonicalStep A D τ y₀ y₁ y₂ φ =
      ((1 / 2 : ℝ) • (threeLevelDiffQuot τ y₁ y₂ + threeLevelDiffQuot τ y₀ y₁) +
        D ((1 / τ) • (threeLevelDiffQuot τ y₁ y₂ - threeLevelDiffQuot τ y₀ y₁)) +
        A ((1 / 2 : ℝ) • (threeLevelAvg y₁ y₂ + threeLevelAvg y₀ y₁)) = φ) := by rfl

@[grind =]
theorem isThreeLevelCanonicalStep_iff (A D : H →L[ℝ] H) (τ : ℝ) (y₀ y₁ y₂ φ : H) :
    IsThreeLevelCanonicalStep A D τ y₀ y₁ y₂ φ ↔
      (1 / 2 : ℝ) • (threeLevelDiffQuot τ y₁ y₂ + threeLevelDiffQuot τ y₀ y₁) +
        D ((1 / τ) • (threeLevelDiffQuot τ y₁ y₂ - threeLevelDiffQuot τ y₀ y₁)) +
        A ((1 / 2 : ℝ) • (threeLevelAvg y₁ y₂ + threeLevelAvg y₀ y₁)) = φ := by rfl

/-- Three-level weighted operator-difference step with symmetric weight `σ`:
`(1 / (2 * τ)) • (y₂ - y₀) + A (σ • y₂ + (1 - 2 * σ) • y₁ + σ • y₀) = φ`. -/
def IsThreeLevelWeightedStep (A : H →L[ℝ] H) (σ τ : ℝ) (y₀ y₁ y₂ φ : H) : Prop :=
  (1 / (2 * τ)) • (y₂ - y₀) + A (σ • y₂ + (1 - 2 * σ) • y₁ + σ • y₀) = φ

theorem isThreeLevelWeightedStep_def (A : H →L[ℝ] H) (σ τ : ℝ) (y₀ y₁ y₂ φ : H) :
    IsThreeLevelWeightedStep A σ τ y₀ y₁ y₂ φ =
      ((1 / (2 * τ)) • (y₂ - y₀) + A (σ • y₂ + (1 - 2 * σ) • y₁ + σ • y₀) = φ) := by rfl

@[grind =]
theorem isThreeLevelWeightedStep_iff (A : H →L[ℝ] H) (σ τ : ℝ) (y₀ y₁ y₂ φ : H) :
    IsThreeLevelWeightedStep A σ τ y₀ y₁ y₂ φ ↔
      (1 / (2 * τ)) • (y₂ - y₀) + A (σ • y₂ + (1 - 2 * σ) • y₁ + σ • y₀) = φ := by rfl

private lemma threeLevel_half_diffQuot_eq (τ : ℝ) (y₀ y₁ y₂ : H) :
    (1 / 2 : ℝ) • (threeLevelDiffQuot τ y₁ y₂ + threeLevelDiffQuot τ y₀ y₁) =
      (1 / τ) • (threeLevelAvg y₁ y₂ - threeLevelAvg y₀ y₁) := by
  rw [threeLevelDiffQuot_def, threeLevelDiffQuot_def, threeLevelAvg_def, threeLevelAvg_def]
  simp only [smul_add, smul_sub, smul_smul]
  module

/-- Single-step energy bound for the three-level Samarskii canonical scheme when `A` and `D` are
symmetric and `0 < τ`. -/
theorem threeLevelCanonical_step_bound {A D : H →L[ℝ] H} (hA : A.IsSymmetric)
    (hD : D.IsSymmetric) {τ : ℝ} (hτ : 0 < τ) {y₀ y₁ y₂ φ : H}
    (hstep : IsThreeLevelCanonicalStep A D τ y₀ y₁ y₂ φ) :
    ⟪threeLevelDiffQuot τ y₁ y₂, D (threeLevelDiffQuot τ y₁ y₂)⟫_ℝ +
        ⟪threeLevelAvg y₁ y₂, A (threeLevelAvg y₁ y₂)⟫_ℝ ≤
      ⟪threeLevelDiffQuot τ y₀ y₁, D (threeLevelDiffQuot τ y₀ y₁)⟫_ℝ +
        ⟪threeLevelAvg y₀ y₁, A (threeLevelAvg y₀ y₁)⟫_ℝ + (1 / 2 : ℝ) * τ * ‖φ‖ ^ 2 := by
  let r₁ := threeLevelDiffQuot τ y₀ y₁
  let r₂ := threeLevelDiffQuot τ y₁ y₂
  let s₁ := threeLevelAvg y₀ y₁
  let s₂ := threeLevelAvg y₁ y₂
  let w : H := (1 / 2 : ℝ) • (r₂ + r₁)
  have hw_s : w = (1 / τ) • (s₂ - s₁) := threeLevel_half_diffQuot_eq τ y₀ y₁ y₂
  have hstep' : w + D ((1 / τ) • (r₂ - r₁)) + A ((1 / 2 : ℝ) • (s₂ + s₁)) = φ :=
    (isThreeLevelCanonicalStep_iff A D τ y₀ y₁ y₂ φ).mp hstep
  have hinner := congrArg (fun z ↦ ⟪w, z⟫_ℝ) hstep'
  rw [inner_add_right, inner_add_right, real_inner_self_eq_norm_sq] at hinner
  have hD_term : ⟪w, D ((1 / τ) • (r₂ - r₁))⟫_ℝ =
      (1 / (2 * τ)) * (⟪r₂, D r₂⟫_ℝ - ⟪r₁, D r₁⟫_ℝ) := by
    dsimp only [w]
    rw [map_smul, inner_smul_right, inner_smul_left, RCLike.conj_to_real,
      ← hD.apply_clm, real_inner_comm, inner_sub_add_eq_of_isSymmetric hD]
    ring
  have hA_term : ⟪w, A ((1 / 2 : ℝ) • (s₂ + s₁))⟫_ℝ =
      (1 / (2 * τ)) * (⟪s₂, A s₂⟫_ℝ - ⟪s₁, A s₁⟫_ℝ) := by
    conv_lhs => rw [hw_s]
    rw [map_smul, inner_smul_right, inner_smul_left, RCLike.conj_to_real,
      inner_sub_add_eq_of_isSymmetric hA]
    ring
  rw [hD_term, hA_term] at hinner
  have hq := inner_sub_sq_le_quarter_norm_sq w φ
  have hdiff :
      (1 / (2 * τ)) * ((⟪r₂, D r₂⟫_ℝ + ⟪s₂, A s₂⟫_ℝ) - (⟪r₁, D r₁⟫_ℝ + ⟪s₁, A s₁⟫_ℝ)) ≤
        (1 / 4 : ℝ) * ‖φ‖ ^ 2 := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hdiff (by positivity : (0 : ℝ) ≤ 2 * τ)
  have h_lhs : 2 * τ *
      ((1 / (2 * τ)) * ((⟪r₂, D r₂⟫_ℝ + ⟪s₂, A s₂⟫_ℝ) - (⟪r₁, D r₁⟫_ℝ + ⟪s₁, A s₁⟫_ℝ))) =
      (⟪r₂, D r₂⟫_ℝ + ⟪s₂, A s₂⟫_ℝ) - (⟪r₁, D r₁⟫_ℝ + ⟪s₁, A s₁⟫_ℝ) := by
    field_simp [hτ.ne']
  rw [h_lhs] at hmul
  linarith

/-- Telescoping energy bound for all `n : ℕ` for the three-level Samarskii canonical scheme. -/
theorem threeLevelCanonical_energy_bound {A D : H →L[ℝ] H} (hA : A.IsSymmetric)
    (hD : D.IsSymmetric) {τ : ℝ} (hτ : 0 < τ) {y φ : ℕ → H} (n : ℕ)
    (hstep : ∀ k, 1 ≤ k → k ≤ n →
      IsThreeLevelCanonicalStep A D τ (y (k - 1)) (y k) (y (k + 1)) (φ k)) :
    ⟪threeLevelDiffQuot τ (y n) (y (n + 1)), D (threeLevelDiffQuot τ (y n) (y (n + 1)))⟫_ℝ +
        ⟪threeLevelAvg (y n) (y (n + 1)), A (threeLevelAvg (y n) (y (n + 1)))⟫_ℝ ≤
      ⟪threeLevelDiffQuot τ (y 0) (y 1), D (threeLevelDiffQuot τ (y 0) (y 1))⟫_ℝ +
        ⟪threeLevelAvg (y 0) (y 1), A (threeLevelAvg (y 0) (y 1))⟫_ℝ +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 n, τ * ‖φ k‖ ^ 2 := by
  induction n with
  | zero =>
    simp
  | succ m ih =>
    have hprev := ih fun k hk1 hkm ↦ hstep k hk1 (Nat.le_succ_of_le hkm)
    have hcur := threeLevelCanonical_step_bound hA hD hτ
      (hstep (m + 1) (by omega) le_rfl)
    simp only [Nat.add_sub_cancel] at hcur
    have hsum : ∑ k ∈ Finset.Icc 1 (m + 1), τ * ‖φ k‖ ^ 2 =
        (∑ k ∈ Finset.Icc 1 m, τ * ‖φ k‖ ^ 2) + τ * ‖φ (m + 1)‖ ^ 2 := by
      rw [← Finset.Ico_succ_right_eq_Icc 1 (m + 1), ← Finset.Ico_succ_right_eq_Icc 1 m]
      simp only [Order.succ_eq_add_one]
      rw [Finset.sum_Ico_succ_top (f := fun k ↦ τ * ‖φ k‖ ^ 2) (by omega : 1 ≤ m + 1)]
    rw [hsum, mul_add]
    linarith

/-- Equivalence between a three-level `σ`-weighted step and a three-level canonical step with
regularizing operator `D = ((σ - 1 / 4) * τ ^ 2) • A`, for any `τ ≠ 0`. -/
theorem isThreeLevelCanonicalStep_of_weighted (A : H →L[ℝ] H) (σ : ℝ) {τ : ℝ} (hτ : τ ≠ 0)
    (y₀ y₁ y₂ φ : H) :
    IsThreeLevelWeightedStep A σ τ y₀ y₁ y₂ φ ↔
      IsThreeLevelCanonicalStep A (((σ - 1 / 4) * τ ^ 2) • A) τ y₀ y₁ y₂ φ := by
  rw [isThreeLevelWeightedStep_iff, isThreeLevelCanonicalStep_iff, threeLevelDiffQuot_def,
    threeLevelDiffQuot_def, threeLevelAvg_def, threeLevelAvg_def]
  have heq : (1 / 2 : ℝ) • ((1 / τ) • (y₂ - y₁) + (1 / τ) • (y₁ - y₀)) +
        (((σ - 1 / 4) * τ ^ 2) • A) ((1 / τ) • ((1 / τ) • (y₂ - y₁) - (1 / τ) • (y₁ - y₀))) +
        A ((1 / 2 : ℝ) • ((1 / 2 : ℝ) • (y₂ + y₁) + (1 / 2 : ℝ) • (y₁ + y₀))) =
      (1 / (2 * τ)) • (y₂ - y₀) + A (σ • y₂ + (1 - 2 * σ) • y₁ + σ • y₀) := by
    simp only [smul_apply, map_smul, map_add, map_sub, smul_add, smul_sub, smul_smul]
    have h1 : 1 / τ * (1 / τ) * ((σ - 1 / 4) * τ ^ 2) = σ - 1 / 4 := by field_simp [hτ]
    rw [h1]
    module
  rw [heq]

/-- Telescoping canonical-energy identity bound for the three-level weighted scheme when `A` is
symmetric, `0 < τ`, and `σ : ℝ` is arbitrary. -/
theorem threeLevelWeighted_canonical_energy_bound {A : H →L[ℝ] H} (hA : A.IsSymmetric)
    (σ : ℝ) {τ : ℝ} (hτ : 0 < τ) {y φ : ℕ → H} (n : ℕ)
    (hstep : ∀ k, 1 ≤ k → k ≤ n →
      IsThreeLevelWeightedStep A σ τ (y (k - 1)) (y k) (y (k + 1)) (φ k)) :
    ((σ - 1 / 4) * τ ^ 2) *
          ⟪threeLevelDiffQuot τ (y n) (y (n + 1)), A (threeLevelDiffQuot τ (y n) (y (n + 1)))⟫_ℝ +
        ⟪threeLevelAvg (y n) (y (n + 1)), A (threeLevelAvg (y n) (y (n + 1)))⟫_ℝ ≤
      ((σ - 1 / 4) * τ ^ 2) *
          ⟪threeLevelDiffQuot τ (y 0) (y 1), A (threeLevelDiffQuot τ (y 0) (y 1))⟫_ℝ +
        ⟪threeLevelAvg (y 0) (y 1), A (threeLevelAvg (y 0) (y 1))⟫_ℝ +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 n, τ * ‖φ k‖ ^ 2 := by
  have hDsymm : ((((σ - 1 / 4) * τ ^ 2) • A : H →L[ℝ] H) : H →ₗ[ℝ] H).IsSymmetric :=
    hA.smul (by simp)
  have hcan := threeLevelCanonical_energy_bound hA hDsymm hτ n fun k hk1 hkn ↦
    (isThreeLevelCanonicalStep_of_weighted A σ hτ.ne' _ _ _ _).mp (hstep k hk1 hkn)
  simpa only [smul_apply, inner_smul_right] using hcan

/-- Telescoping energy stability bound for the three-level weighted scheme when `0 ≤ A`,
`1 / 4 ≤ σ`, and `0 < τ`. -/
theorem threeLevelWeighted_energy_bound {A : H →L[ℝ] H} (hA : 0 ≤ A) {σ τ : ℝ} (hσ : 1 / 4 ≤ σ)
    (hτ : 0 < τ) {y φ : ℕ → H} (n : ℕ)
    (hstep : ∀ k, 1 ≤ k → k ≤ n →
      IsThreeLevelWeightedStep A σ τ (y (k - 1)) (y k) (y (k + 1)) (φ k)) :
    ⟪threeLevelAvg (y n) (y (n + 1)), A (threeLevelAvg (y n) (y (n + 1)))⟫_ℝ ≤
      ((σ - 1 / 4) * τ ^ 2) *
          ⟪threeLevelDiffQuot τ (y 0) (y 1), A (threeLevelDiffQuot τ (y 0) (y 1))⟫_ℝ +
        ⟪threeLevelAvg (y 0) (y 1), A (threeLevelAvg (y 0) (y 1))⟫_ℝ +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 n, τ * ‖φ k‖ ^ 2 := by
  have hApos := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
  have h_nonneg : 0 ≤ ((σ - 1 / 4) * τ ^ 2) *
      ⟪threeLevelDiffQuot τ (y n) (y (n + 1)), A (threeLevelDiffQuot τ (y n) (y (n + 1)))⟫_ℝ :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hσ) (sq_nonneg τ))
      (hApos.re_inner_nonneg_right _)
  linarith [threeLevelWeighted_canonical_energy_bound hApos.isSymmetric σ hτ n hstep]

/-- Unconditional unique solvability of one step of the three-level weighted scheme on a complete
real Hilbert space for `0 ≤ A`, `0 < τ`, and `0 ≤ σ`. -/
theorem existsUnique_threeLevelWeighted_step_of_nonneg [CompleteSpace H] {A : H →L[ℝ] H}
    (hA : 0 ≤ A) {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 < τ) (y₀ y₁ φ : H) :
    ∃! y₂ : H, IsThreeLevelWeightedStep A σ τ y₀ y₁ y₂ φ := by
  have hApos := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
  have hTpos : ((2 * τ * σ) • A).IsPositive :=
    hApos.smul_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hτ.le) hσ)
  obtain ⟨u, hu⟩ := hTpos.isUnit_one_add
  let rhs : H := y₀ + (2 * τ) • φ - (2 * τ * (1 - 2 * σ)) • A y₁ - (2 * τ * σ) • A y₀
  have hinv_ne : (1 / (2 * τ) : ℝ) ≠ 0 := one_div_ne_zero (mul_ne_zero two_ne_zero hτ.ne')
  have hequiv : ∀ y₂ : H,
      IsThreeLevelWeightedStep A σ τ y₀ y₁ y₂ φ ↔ (u : H →L[ℝ] H) y₂ = rhs := fun y₂ ↦ by
    rw [isThreeLevelWeightedStep_iff, hu, ← sub_eq_zero,
      ← sub_eq_zero (a := (1 + (2 * τ * σ) • A) y₂)]
    have hrel : (1 / (2 * τ)) • (y₂ - y₀) + A (σ • y₂ + (1 - 2 * σ) • y₁ + σ • y₀) - φ =
        (1 / (2 * τ)) • ((1 + (2 * τ * σ) • A) y₂ - rhs) := by
      dsimp only [rhs]
      simp only [add_apply, one_apply_eq_self, smul_apply, map_add, map_smul, smul_add, smul_sub,
        smul_smul]
      have hτ1 : 1 / (2 * τ) * (2 * τ * σ) = σ := by field_simp [hτ.ne']
      have hτ2 : 1 / (2 * τ) * (2 * τ * (1 - 2 * σ)) = 1 - 2 * σ := by field_simp [hτ.ne']
      have hτ3 : 1 / (2 * τ) * (2 * τ) = 1 := by field_simp [hτ.ne']
      rw [hτ1, hτ2, hτ3]
      module
    rw [hrel, smul_eq_zero, or_iff_right_of_imp (fun h ↦ absurd h hinv_ne)]
  exact existsUnique_of_isUnit_apply rhs hequiv

/-- Unconditional unique solvability of one step of the three-level weighted scheme on a complete
real Hilbert space for `0 ≤ A`, `0 < τ`, and `0 < σ`. -/
theorem existsUnique_threeLevelWeighted_step [CompleteSpace H] {A : H →L[ℝ] H} (hA : 0 ≤ A)
    {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (y₀ y₁ φ : H) :
    ∃! y₂ : H, IsThreeLevelWeightedStep A σ τ y₀ y₁ y₂ φ :=
  existsUnique_threeLevelWeighted_step_of_nonneg hA hσ.le hτ y₀ y₁ φ

end ThreeLevelSchemes

/-! ### 4. Sharpness Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private def diagFinTwoCLM (a d : ℝ) : E2 →L[ℝ] E2 :=
  (Matrix.toEuclideanLin (Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => a | 1, 1 => d | _, _ => 0)).toContinuousLinearMap

private lemma diagFinTwoCLM_apply_zero (a d : ℝ) (x : E2) :
    diagFinTwoCLM a d x 0 = a * x 0 := by
  simp [diagFinTwoCLM, Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma diagFinTwoCLM_apply_one (a d : ℝ) (x : E2) :
    diagFinTwoCLM a d x 1 = d * x 1 := by
  simp [diagFinTwoCLM, Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma diagFinTwoCLM_e0 (a d : ℝ) :
    diagFinTwoCLM a d (EuclideanSpace.single 0 (1 : ℝ)) = a • EuclideanSpace.single 0 (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [diagFinTwoCLM_apply_zero, diagFinTwoCLM_apply_one]

private lemma inner_diagFinTwoCLM (a d : ℝ) (x y : E2) :
    ⟪x, diagFinTwoCLM a d y⟫_ℝ = a * y 0 * x 0 + d * y 1 * x 1 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    star_trivial, diagFinTwoCLM_apply_zero, diagFinTwoCLM_apply_one]

private lemma nonneg_diagFinTwoCLM {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
    0 ≤ diagFinTwoCLM a d := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · change ⟪diagFinTwoCLM a d x, y⟫_ℝ = ⟪x, diagFinTwoCLM a d y⟫_ℝ
    rw [real_inner_comm, inner_diagFinTwoCLM, inner_diagFinTwoCLM]
    ring
  · change 0 ≤ ⟪diagFinTwoCLM a d x, x⟫_ℝ
    rw [real_inner_comm, inner_diagFinTwoCLM]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

private lemma norm_sq_e0 : ‖(EuclideanSpace.single 0 (1 : ℝ) : E2)‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp

private lemma inner_e0_diagFinTwoCLM_e0 :
    ⟪(EuclideanSpace.single 0 (1 : ℝ) : E2),
      diagFinTwoCLM 1 2 (EuclideanSpace.single 0 (1 : ℝ))⟫_ℝ = 1 := by
  rw [diagFinTwoCLM_e0, one_smul, real_inner_self_eq_norm_sq, norm_sq_e0]

private lemma diagFinTwoCLM_one_two_posdef (x : E2) :
    ‖x‖ ^ 2 ≤ ⟪x, diagFinTwoCLM 1 2 x⟫_ℝ := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, inner_diagFinTwoCLM]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (x 1)]

private lemma diagFinTwoCLM_one_two_ne_zero : diagFinTwoCLM 1 2 ≠ 0 := fun h ↦ by
  have h1 := DFunLike.congr_fun h (EuclideanSpace.single 0 (1 : ℝ))
  rw [diagFinTwoCLM_e0, one_smul, zero_apply] at h1
  have h2 := congrArg (fun z : E2 ↦ ‖z‖ ^ 2) h1
  rw [norm_sq_e0, norm_zero] at h2
  norm_num at h2

private lemma one_add_mul_ne_zero_of_ge {a τ : ℝ} (hτ : 0 < τ) (hle : 2 / |a| ≤ τ) :
    1 + a * τ ≠ 0 := by
  by_cases ha0 : a = 0
  · simp [ha0]
  · have h2 : 2 ≤ |a| * τ := (div_le_iff₀' (abs_pos.mpr ha0)).mp hle
    have h3 : |a * τ| = |a| * τ := by rw [abs_mul, abs_of_pos hτ]
    intro hzero
    have h4 : |a * τ| = 1 := by
      have hneg : a * τ = -1 := by linarith
      rw [hneg, abs_neg, abs_one]
    linarith

private lemma coeff_weighted_eq_zero {σ s : ℝ} (hs : s ≠ 0) (hden : 1 + σ * s ≠ 0) :
    (1 / s) * (((1 - (1 - σ) * s) / (1 + σ * s)) - 1) +
      (σ * ((1 - (1 - σ) * s) / (1 + σ * s)) + (1 - σ)) = 0 := by
  set c := (1 - (1 - σ) * s) / (1 + σ * s)
  have hnum : (1 + σ * s) * c = 1 - (1 - σ) * s := mul_div_cancel₀ _ hden
  have h1 : s * (1 / s) = 1 := mul_one_div_cancel hs
  apply mul_left_cancel₀ hs
  apply mul_left_cancel₀ hden
  have heq : (1 + σ * s) * (s * ((1 / s) * (c - 1) + (σ * c + (1 - σ)))) =
      (s * (1 / s)) * ((1 + σ * s) * c - (1 + σ * s)) +
        s * (σ * ((1 + σ * s) * c) + (1 - σ) * (1 + σ * s)) := by ring
  rw [heq, h1, one_mul, hnum]
  ring

/-- **Sharpness witness (two-level scheme)**: on `EuclideanSpace ℝ (Fin 2)` with `A = diag(1, 2)`
(`A ≠ 0`, `0 ≤ A`, strictly positive definite), for every `σ < 1 / 2` and every sufficiently large
`τ > 0`, there exists a homogeneous two-level weighted step (`φ = 0`) along which the `A`-energy
strictly increases: `⟪y₀, A y₀⟫_ℝ < ⟪y₁, A y₁⟫_ℝ`. -/
theorem exists_twoLevelWeighted_energy_growth_finTwo {σ : ℝ} (hσ : σ < 1 / 2) :
    ∃ (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (T : ℝ),
      A ≠ 0 ∧ 0 ≤ A ∧ (∀ x, ‖x‖ ^ 2 ≤ ⟪x, A x⟫_ℝ) ∧ 0 < T ∧
        ∀ τ ≥ T, ∃ y₀ y₁ : EuclideanSpace ℝ (Fin 2),
          IsTwoLevelWeightedStep A σ τ y₀ y₁ 0 ∧ ⟪y₀, A y₀⟫_ℝ < ⟪y₁, A y₁⟫_ℝ := by
  let A := diagFinTwoCLM 1 2
  let T : ℝ := max (3 / (1 - 2 * σ)) (2 / |σ|)
  have h12σ : 0 < 1 - 2 * σ := by linarith
  have hT : 0 < T := lt_of_lt_of_le (div_pos (by norm_num) h12σ) (le_max_left _ _)
  refine ⟨A, T, diagFinTwoCLM_one_two_ne_zero, nonneg_diagFinTwoCLM (by norm_num) (by norm_num),
    diagFinTwoCLM_one_two_posdef, hT, fun τ hτ ↦ ?_⟩
  have hτ_pos : 0 < τ := lt_of_lt_of_le hT hτ
  have hτ1 : 2 < (1 - 2 * σ) * τ := by
    have h3 : 3 ≤ (1 - 2 * σ) * τ := (div_le_iff₀' h12σ).mp (le_trans (le_max_left _ _) hτ)
    linarith
  have hden : 1 + σ * τ ≠ 0 := one_add_mul_ne_zero_of_ge hτ_pos (le_trans (le_max_right _ _) hτ)
  let c : ℝ := (1 - (1 - σ) * τ) / (1 + σ * τ)
  let e₀ : E2 := EuclideanSpace.single 0 (1 : ℝ)
  have hAe₀ : A e₀ = e₀ := by dsimp only [A, e₀]; rw [diagFinTwoCLM_e0, one_smul]
  refine ⟨e₀, c • e₀, ?_, ?_⟩
  · rw [isTwoLevelWeightedStep_iff]
    simp only [map_add, map_smul, hAe₀]
    calc (1 / τ) • (c • e₀ - e₀) + (σ • (c • e₀) + (1 - σ) • e₀)
        = ((1 / τ) * (c - 1) + (σ * c + (1 - σ))) • e₀ := by module
      _ = 0 := by rw [coeff_weighted_eq_zero hτ_pos.ne' hden, zero_smul]
  · rw [inner_e0_diagFinTwoCLM_e0, map_smul, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, inner_e0_diagFinTwoCLM_e0, mul_one, ← sq]
    have hdiff : c ^ 2 - 1 = τ * ((1 - 2 * σ) * τ - 2) / (1 + σ * τ) ^ 2 := by
      dsimp only [c]
      field_simp [hden]
      ring
    have hpos : 0 < c ^ 2 - 1 := by
      rw [hdiff]
      exact div_pos (mul_pos hτ_pos (by linarith)) (sq_pos_of_ne_zero hden)
    linarith

/-- **Sharpness witness (three-level scheme)**: on `EuclideanSpace ℝ (Fin 2)` with `A = diag(1, 2)`
(`A ≠ 0`, `0 ≤ A`, strictly positive definite), for every `σ < 1 / 4` and every sufficiently large
`τ > 0`, the regularizer `D = ((σ - 1 / 4) * τ ^ 2) • A` fails to be positive, and there exists a
homogeneous three-level weighted step (`φ = 0`) with `y₀ = y₁` (`r₁ = 0`) along which both the
averaged-state energy and the canonical upper bound strictly increase:
`⟪s₁, A s₁⟫_ℝ < ⟪s₂, A s₂⟫_ℝ`. -/
theorem exists_threeLevelWeighted_energy_growth_finTwo {σ : ℝ} (hσ : σ < 1 / 4) :
    ∃ (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (T : ℝ),
      A ≠ 0 ∧ 0 ≤ A ∧ (∀ x, ‖x‖ ^ 2 ≤ ⟪x, A x⟫_ℝ) ∧ 0 < T ∧
        ∀ τ ≥ T, ¬ (0 ≤ ((σ - 1 / 4) * τ ^ 2) • A) ∧
          ∃ y₀ y₁ y₂ : EuclideanSpace ℝ (Fin 2),
            IsThreeLevelWeightedStep A σ τ y₀ y₁ y₂ 0 ∧
              ((σ - 1 / 4) * τ ^ 2) *
                  ⟪threeLevelDiffQuot τ y₀ y₁, A (threeLevelDiffQuot τ y₀ y₁)⟫_ℝ +
                ⟪threeLevelAvg y₀ y₁, A (threeLevelAvg y₀ y₁)⟫_ℝ <
                ⟪threeLevelAvg y₁ y₂, A (threeLevelAvg y₁ y₂)⟫_ℝ ∧
              ⟪threeLevelAvg y₀ y₁, A (threeLevelAvg y₀ y₁)⟫_ℝ <
                ⟪threeLevelAvg y₁ y₂, A (threeLevelAvg y₁ y₂)⟫_ℝ := by
  let A := diagFinTwoCLM 1 2
  let T : ℝ := max (3 / (1 - 4 * σ)) (2 / |2 * σ|)
  have h14σ : 0 < 1 - 4 * σ := by linarith
  have hT : 0 < T := lt_of_lt_of_le (div_pos (by norm_num) h14σ) (le_max_left _ _)
  refine ⟨A, T, diagFinTwoCLM_one_two_ne_zero, nonneg_diagFinTwoCLM (by norm_num) (by norm_num),
    diagFinTwoCLM_one_two_posdef, hT, fun τ hτ ↦ ?_⟩
  have hτ_pos : 0 < τ := lt_of_lt_of_le hT hτ
  have hτ1 : 2 < (1 - 4 * σ) * τ := by
    have h3 : 3 ≤ (1 - 4 * σ) * τ := (div_le_iff₀' h14σ).mp (le_trans (le_max_left _ _) hτ)
    linarith
  have hden : 1 + 2 * σ * τ ≠ 0 := by
    simpa [mul_assoc] using one_add_mul_ne_zero_of_ge hτ_pos (le_trans (le_max_right _ _) hτ)
  have hden' : 1 + σ * (2 * τ) ≠ 0 := by convert hden using 2; ring
  let e₀ : E2 := EuclideanSpace.single 0 (1 : ℝ)
  have hAe₀ : A e₀ = e₀ := by dsimp only [A, e₀]; rw [diagFinTwoCLM_e0, one_smul]
  have hnot_pos : ¬ (0 ≤ ((σ - 1 / 4) * τ ^ 2) • A) := fun hD ↦ by
    have hre := (ContinuousLinearMap.nonneg_iff_isPositive.mp hD).re_inner_nonneg_right e₀
    rw [RCLike.re_to_real, smul_apply, inner_smul_right, inner_e0_diagFinTwoCLM_e0, mul_one] at hre
    linarith [mul_neg_of_neg_of_pos (by linarith : σ - 1 / 4 < 0) (sq_pos_of_pos hτ_pos)]
  let c : ℝ := (1 - (2 - 2 * σ) * τ) / (1 + 2 * σ * τ)
  refine ⟨hnot_pos, e₀, e₀, c • e₀, ?_, ?_⟩
  · rw [isThreeLevelWeightedStep_iff]
    simp only [map_add, map_smul, hAe₀]
    have hcoeff := coeff_weighted_eq_zero (mul_ne_zero two_ne_zero hτ_pos.ne') hden'
    have hcoeff' : (1 / (2 * τ)) * (c - 1) + (σ * c + (1 - 2 * σ) + σ) = 0 := by
      have hc : c = (1 - (1 - σ) * (2 * τ)) / (1 + σ * (2 * τ)) := by dsimp only [c]; ring_nf
      rw [hc]
      linarith [hcoeff]
    calc (1 / (2 * τ)) • (c • e₀ - e₀) + (σ • (c • e₀) + (1 - 2 * σ) • e₀ + σ • e₀)
        = ((1 / (2 * τ)) * (c - 1) + (σ * c + (1 - 2 * σ) + σ)) • e₀ := by module
      _ = 0 := by rw [hcoeff', zero_smul]
  · have hs2 : threeLevelAvg e₀ (c • e₀) = ((c + 1) / 2) • e₀ := by
      rw [threeLevelAvg_def]; module
    have hs1 : ⟪threeLevelAvg e₀ e₀, A (threeLevelAvg e₀ e₀)⟫_ℝ = 1 := by
      rw [threeLevelAvg_self, inner_e0_diagFinTwoCLM_e0]
    have hs2_val : ⟪threeLevelAvg e₀ (c • e₀), A (threeLevelAvg e₀ (c • e₀))⟫_ℝ =
        ((c + 1) / 2) ^ 2 := by
      rw [hs2, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        inner_e0_diagFinTwoCLM_e0, mul_one, ← sq]
    have hdiff : ((c + 1) / 2) ^ 2 - 1 = τ * ((1 - 4 * σ) * τ - 2) / (1 + 2 * σ * τ) ^ 2 := by
      dsimp only [c]; field_simp [hden]; ring
    have hlt : 1 < ((c + 1) / 2) ^ 2 := by
      have hpos : 0 < τ * ((1 - 4 * σ) * τ - 2) / (1 + 2 * σ * τ) ^ 2 :=
        div_pos (mul_pos hτ_pos (by linarith)) (sq_pos_of_ne_zero hden)
      linarith
    rw [threeLevelDiffQuot_self, map_zero, inner_zero_right, mul_zero, zero_add, hs1, hs2_val]
    exact ⟨hlt, hlt⟩

end Witnesses

end PaperLib.NumericalAnalysis.SolutionSplitting
