module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.Optimization.StochasticProgramming.Basic

import Mathlib.Analysis.Convex.Integral
import PaperLib.Optimization.Minimax.DanskinEnvelope

/-!
# Two-Stage Stochastic Recourse Objectives and Value Functionals

Reusable optimization infrastructure over `ℝ` for two-stage stochastic recourse models in both
measure-theoretic (`MeasureTheory.Measure`) and finite-scenario (`[Fintype S]`) formulations:

1. **Attainment and negation-duality bridges on `ℝ`**: infimal image attainment
   `sInf_image_eq_of_isMinOn` (paired with `Optimization.sSup_image_eq_of_isMaxOn` from
   `PaperLib.Optimization.Minimax.DanskinEnvelope`), boundedness from attained extrema, and
   unconditional negation duality `sInf ((fun x ↦ -g x) '' X) = -sSup (g '' X)`.
2. **Scenario probability simplex**: `IsScenarioSimplex` for finite scenario weight vectors
   `p : S → ℝ` (`0 ≤ p s` and `∑ s, p s = 1`), basic bounds, existence of a positive-weight
   scenario, and the canonical uniform distribution `uniformScenarioWeights` on nonempty finite
   scenario types.
3. **Measure-theoretic and finite-scenario expected objectives and mean scenarios**:
   `expectedObjective`, `expectedScenarioPoint`, `weightedObjective`, and `weightedScenarioPoint`,
   with linearity, monotonicity, constant-evaluation, and convex-domain preservation APIs.
4. **Recourse Problem (`RP`) and Wait-and-See (`WS`) value functionals**:
   `recourseSupVal`, `recourseInfVal`, `waitAndSeeSupVal`, `waitAndSeeInfVal`, and their
   finite-scenario counterparts `weightedRecourseSupVal`, `weightedRecourseInfVal`,
   `weightedWaitAndSeeSupVal`, `weightedWaitAndSeeInfVal`, together with attained-optimizer
   evaluation lemmas and exact cost-payoff negation duality `f = -v`.

## Main definitions

- `PaperLib.Optimization.IsScenarioSimplex`, `PaperLib.Optimization.uniformScenarioWeights`.
- `PaperLib.Optimization.expectedObjective`, `PaperLib.Optimization.expectedScenarioPoint`,
  `PaperLib.Optimization.weightedObjective`, `PaperLib.Optimization.weightedScenarioPoint`.
- `PaperLib.Optimization.recourseSupVal`, `PaperLib.Optimization.recourseInfVal`,
  `PaperLib.Optimization.waitAndSeeSupVal`, `PaperLib.Optimization.waitAndSeeInfVal`,
  `PaperLib.Optimization.weightedRecourseSupVal`, `PaperLib.Optimization.weightedRecourseInfVal`,
  `PaperLib.Optimization.weightedWaitAndSeeSupVal`,
  `PaperLib.Optimization.weightedWaitAndSeeInfVal`.

## Main results

- **Attainment & negation bridges**: `sInf_image_eq_of_isMinOn`, `bddAbove_image_of_isMaxOn`,
  `bddBelow_image_of_isMinOn`, `sInf_image_neg`, `sSup_image_neg`.
- **Scenario simplex**: `IsScenarioSimplex.nonneg`, `IsScenarioSimplex.sum_eq_one`,
  `IsScenarioSimplex.le_one`, `IsScenarioSimplex.exists_pos`, `uniformScenarioWeights_pos`,
  `isScenarioSimplex_uniformScenarioWeights`.
- **Expected & weighted objectives and mean scenarios**: `expectedObjective_neg`,
  `expectedObjective_const`, `expectedObjective_smul`, `expectedObjective_add`,
  `expectedObjective_sub`, `expectedObjective_mono_ae`, `expectedObjective_mono`,
  `expectedScenarioPoint_const`, `expectedScenarioPoint_mem_of_convex`, `weightedObjective_neg`,
  `weightedObjective_const`, `weightedObjective_const_of_isScenarioSimplex`,
  `weightedObjective_smul`, `weightedObjective_add`, `weightedObjective_sub`,
  `weightedObjective_mono_of_pos`, `weightedObjective_mono`, `weightedScenarioPoint_const`,
  `weightedScenarioPoint_const_of_isScenarioSimplex`, `weightedScenarioPoint_mem_of_convex`.
- **Recourse and Wait-and-See value functionals**: `le_recourseSupVal`, `recourseInfVal_le`,
  `recourseSupVal_eq_of_isMaxOn`, `recourseInfVal_eq_of_isMinOn`,
  `waitAndSeeSupVal_eq_integral_of_ae_isMaxOn`, `waitAndSeeInfVal_eq_integral_of_ae_isMinOn`,
  `recourseInfVal_neg`, `recourseSupVal_neg`, `waitAndSeeInfVal_neg`, `waitAndSeeSupVal_neg`,
  `le_weightedRecourseSupVal`, `weightedRecourseInfVal_le`, `weightedRecourseSupVal_eq_of_isMaxOn`,
  `weightedRecourseInfVal_eq_of_isMinOn`, `weightedWaitAndSeeSupVal_eq_sum_of_isMaxOn`,
  `weightedWaitAndSeeInfVal_eq_sum_of_isMinOn`, `weightedRecourseInfVal_neg`,
  `weightedRecourseSupVal_neg`, `weightedWaitAndSeeInfVal_neg`, `weightedWaitAndSeeSupVal_neg`.
- **Fixed-decision Jensen bounds & scenario-envelope convexity/concavity**:
  `weightedObjective_le_map_weightedScenarioPoint`,
  `map_weightedScenarioPoint_le_weightedObjective`,
  `expectedObjective_le_map_expectedScenarioPoint`,
  `map_expectedScenarioPoint_le_expectedObjective`, `convexOn_sInf_scenario`,
  `concaveOn_sSup_scenario`.

## References

- J. R. Birge and F. Louveaux, *Introduction to Stochastic Programming*, 2nd ed., Springer (2011),
  `doi:10.1007/978-1-4614-0237-4`.
- A. Shapiro, D. Dentcheva, and A. Ruszczyński, *Lectures on Stochastic Programming*, SIAM (2009),
  `doi:10.1137/1.9780898718751`.
- D. W. Walkup and R. J.-B. Wets, *Stochastic Programs with Recourse*, SIAM J. Appl. Math. 15
  (1967), 1299–1314, `doi:10.1137/0115113`.
- J. R. Birge, *The value of the stochastic solution in stochastic linear programs with fixed
  recourse*, Math. Program. 24 (1982), 314–325, `doi:10.1007/bf01585113`.
- C. C. Huang, W. T. Ziemba, and A. Ben-Tal, *Bounds on the Expectation of a Convex Function of a
  Random Variable: With Applications to Stochastic Programming*, Oper. Res. 25 (1977), 315–325,
  `doi:10.1287/opre.25.2.315`.
* Hanyu Cheng, Liangqi Cheng, Xiwen Bai, *Dynamic Carbon Intensity Indicator (CII) Management in
  Stochastic Tramp Shipping Market*, arXiv:2511.14471 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory

namespace PaperLib.Optimization

/-! ### 1. Attainment and negation-duality bridges on `ℝ` -/

section ExtremaBridges

/-- At any minimizer `u ∈ C` of `f : Y → ℝ` over `C`, `sInf (f '' C) = f u`. -/
theorem sInf_image_eq_of_isMinOn {Y : Type*} {C : Set Y} {f : Y → ℝ} {u : Y}
    (hu : u ∈ C) (hmin : IsMinOn f C u) : sInf (f '' C) = f u :=
  Optimization.sInf_eq_value_of_isMinOn hmin hu

/-- Any point `u` satisfying `IsMaxOn f C u` witnesses `BddAbove (f '' C)`. -/
theorem bddAbove_image_of_isMaxOn {Y : Type*} {C : Set Y} {f : Y → ℝ} {u : Y}
    (hmax : IsMaxOn f C u) : BddAbove (f '' C) :=
  ⟨f u, by rintro _ ⟨v, hv, rfl⟩; exact hmax hv⟩

/-- Any point `u` satisfying `IsMinOn f C u` witnesses `BddBelow (f '' C)`. -/
theorem bddBelow_image_of_isMinOn {Y : Type*} {C : Set Y} {f : Y → ℝ} {u : Y}
    (hmin : IsMinOn f C u) : BddBelow (f '' C) :=
  ⟨f u, by rintro _ ⟨v, hv, rfl⟩; exact hmin hv⟩

open scoped Pointwise in
/-- Unconditional negation duality `sInf ((fun x ↦ -g x) '' X) = -sSup (g '' X)` on `ℝ`. -/
theorem sInf_image_neg {α : Type*} (X : Set α) (g : α → ℝ) :
    sInf ((fun x ↦ -g x) '' X) = -sSup (g '' X) := by
  have hImg : (fun x ↦ -g x) '' X = -(g '' X) := by
    ext y
    simp only [Set.mem_image, Set.mem_neg]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (neg_neg (g x)).symm⟩
    · rintro ⟨x, hx, hy⟩
      exact ⟨x, hx, neg_eq_iff_eq_neg.mpr hy⟩
  rw [hImg, Real.sInf_neg]

/-- Unconditional negation duality `sSup ((fun x ↦ -g x) '' X) = -sInf (g '' X)` on `ℝ`. -/
theorem sSup_image_neg {α : Type*} (X : Set α) (g : α → ℝ) :
    sSup ((fun x ↦ -g x) '' X) = -sInf (g '' X) := by
  have h := sInf_image_neg X (fun x ↦ -g x)
  simp only [neg_neg] at h
  linarith

end ExtremaBridges

/-! ### 2. Finite-scenario probability simplex -/

section ScenarioSimplex

variable {S : Type*} [Fintype S]

/-- Predicate that scenario weights `p : S → ℝ` form a probability distribution on `S`:
every weight is nonnegative and the weights sum to `1`. -/
def IsScenarioSimplex (p : S → ℝ) : Prop :=
  Optimization.IsProbWeights p

lemma isScenarioSimplex_def (p : S → ℝ) :
    IsScenarioSimplex p = ((∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1) := by rfl

@[grind =] lemma isScenarioSimplex_iff {p : S → ℝ} :
    IsScenarioSimplex p ↔ (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1 := by rfl

/-- Every scenario weight on the simplex is nonnegative. -/
theorem IsScenarioSimplex.nonneg {p : S → ℝ} (hp : IsScenarioSimplex p) (s : S) :
    0 ≤ p s :=
  Optimization.IsProbWeights.nonneg hp s

/-- Scenario simplex weights sum to `1`. -/
theorem IsScenarioSimplex.sum_eq_one {p : S → ℝ} (hp : IsScenarioSimplex p) :
    ∑ s, p s = 1 :=
  Optimization.IsProbWeights.sum_eq_one hp

/-- Every scenario weight on the simplex is bounded above by `1`. -/
theorem IsScenarioSimplex.le_one {p : S → ℝ} (hp : IsScenarioSimplex p) (s : S) :
    p s ≤ 1 :=
  Optimization.IsProbWeights.le_one hp s

/-- Any scenario weight vector on the simplex admits at least one strictly positive scenario. -/
theorem IsScenarioSimplex.exists_pos {p : S → ℝ} (hp : IsScenarioSimplex p) :
    ∃ s, 0 < p s := by
  by_contra h
  push Not at h
  have hZero : ∑ s, p s ≤ 0 := Finset.sum_nonpos fun s _ ↦ h s
  linarith [hp.sum_eq_one]

end ScenarioSimplex

section UniformScenarioWeights

/-- Uniform probability weights `s ↦ (Fintype.card S : ℝ)⁻¹` on a finite scenario type `S`. -/
noncomputable def uniformScenarioWeights (S : Type*) [Fintype S] : S → ℝ :=
  Optimization.uniformWeights S

lemma uniformScenarioWeights_def (S : Type*) [Fintype S] :
    uniformScenarioWeights S = fun _ ↦ (Fintype.card S : ℝ)⁻¹ := by rfl

@[simp, grind =] lemma uniformScenarioWeights_apply {S : Type*} [Fintype S] (s : S) :
    uniformScenarioWeights S s = (Fintype.card S : ℝ)⁻¹ := by rfl

/-- On a nonempty finite scenario set `S`, every uniform scenario weight is strictly positive. -/
theorem uniformScenarioWeights_pos {S : Type*} [Fintype S] [Nonempty S] (s : S) :
    0 < uniformScenarioWeights S s := by
  rw [uniformScenarioWeights_apply]
  exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

/-- On a nonempty finite scenario set `S`, `uniformScenarioWeights S` lies on the scenario
probability simplex. -/
theorem isScenarioSimplex_uniformScenarioWeights (S : Type*) [Fintype S] [Nonempty S] :
    IsScenarioSimplex (uniformScenarioWeights S) :=
  Optimization.isProbWeights_uniformWeights S

end UniformScenarioWeights

/-! ### 3. Measure-theoretic expected objective and expected scenario point -/

section MeasureObjective

section BasicMeasureObjective

variable {Ω α Ξ : Type*} [MeasurableSpace Ω]

/-- Measure-theoretic expected objective `∫ ω, v x (ξ ω) ∂μ` at decision `x : α` under scenario
random variable `ξ : Ω → Ξ`. -/
noncomputable def expectedObjective (μ : Measure Ω) (v : α → Ξ → ℝ) (ξ : Ω → Ξ) (x : α) : ℝ :=
  ∫ ω, v x (ξ ω) ∂μ

lemma expectedObjective_def (μ : Measure Ω) (v : α → Ξ → ℝ) (ξ : Ω → Ξ) (x : α) :
    expectedObjective μ v ξ x = ∫ ω, v x (ξ ω) ∂μ := by rfl

@[simp, grind =] lemma expectedObjective_apply (μ : Measure Ω) (v : α → Ξ → ℝ) (ξ : Ω → Ξ)
    (x : α) :
    expectedObjective μ v ξ x = ∫ ω, v x (ξ ω) ∂μ := by rfl

/-- Negating the scenario payoff negates `expectedObjective`. -/
theorem expectedObjective_neg (μ : Measure Ω) (v : α → Ξ → ℝ) (ξ : Ω → Ξ) (x : α) :
    expectedObjective μ (fun y ξ₀ ↦ -v y ξ₀) ξ x = -expectedObjective μ v ξ x :=
  integral_neg _

/-- Under a probability measure `μ`, a constant payoff `c` has expected objective `c`. -/
theorem expectedObjective_const (μ : Measure Ω) [IsProbabilityMeasure μ] (c : ℝ) (ξ : Ω → Ξ)
    (x : α) :
    expectedObjective μ (fun _ _ ↦ c) ξ x = c := by
  simp [expectedObjective_apply]

/-- Scalar homogeneity of `expectedObjective` in the payoff function. -/
theorem expectedObjective_smul (μ : Measure Ω) (c : ℝ) (v : α → Ξ → ℝ) (ξ : Ω → Ξ) (x : α) :
    expectedObjective μ (fun y ξ₀ ↦ c * v y ξ₀) ξ x = c * expectedObjective μ v ξ x :=
  integral_const_mul c _

/-- Additivity of `expectedObjective` for `μ`-integrable scenario evaluations at `x`. -/
theorem expectedObjective_add {μ : Measure Ω} {v₁ v₂ : α → Ξ → ℝ} {ξ : Ω → Ξ} {x : α}
    (h₁ : Integrable (fun ω ↦ v₁ x (ξ ω)) μ) (h₂ : Integrable (fun ω ↦ v₂ x (ξ ω)) μ) :
    expectedObjective μ (fun y ξ₀ ↦ v₁ y ξ₀ + v₂ y ξ₀) ξ x =
      expectedObjective μ v₁ ξ x + expectedObjective μ v₂ ξ x :=
  integral_add h₁ h₂

/-- Subtractitivity of `expectedObjective` for `μ`-integrable scenario evaluations at `x`. -/
theorem expectedObjective_sub {μ : Measure Ω} {v₁ v₂ : α → Ξ → ℝ} {ξ : Ω → Ξ} {x : α}
    (h₁ : Integrable (fun ω ↦ v₁ x (ξ ω)) μ) (h₂ : Integrable (fun ω ↦ v₂ x (ξ ω)) μ) :
    expectedObjective μ (fun y ξ₀ ↦ v₁ y ξ₀ - v₂ y ξ₀) ξ x =
      expectedObjective μ v₁ ξ x - expectedObjective μ v₂ ξ x :=
  integral_sub h₁ h₂

/-- Almost-everywhere monotonicity of `expectedObjective` for `μ`-integrable evaluations. -/
theorem expectedObjective_mono_ae {μ : Measure Ω} {v₁ v₂ : α → Ξ → ℝ} {ξ : Ω → Ξ} {x : α}
    (h₁ : Integrable (fun ω ↦ v₁ x (ξ ω)) μ) (h₂ : Integrable (fun ω ↦ v₂ x (ξ ω)) μ)
    (hLe : ∀ᵐ ω ∂μ, v₁ x (ξ ω) ≤ v₂ x (ξ ω)) :
    expectedObjective μ v₁ ξ x ≤ expectedObjective μ v₂ ξ x :=
  integral_mono_ae h₁ h₂ hLe

/-- Pointwise monotonicity of `expectedObjective` for `μ`-integrable evaluations. -/
theorem expectedObjective_mono {μ : Measure Ω} {v₁ v₂ : α → Ξ → ℝ} {ξ : Ω → Ξ} {x : α}
    (h₁ : Integrable (fun ω ↦ v₁ x (ξ ω)) μ) (h₂ : Integrable (fun ω ↦ v₂ x (ξ ω)) μ)
    (hLe : ∀ ω, v₁ x (ξ ω) ≤ v₂ x (ξ ω)) :
    expectedObjective μ v₁ ξ x ≤ expectedObjective μ v₂ ξ x :=
  integral_mono h₁ h₂ hLe

end BasicMeasureObjective

section ExpectedScenarioPoint

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]

/-- Expected scenario point `∫ ω, ξ ω ∂μ` in a real normed scenario space `Ξ`. -/
noncomputable def expectedScenarioPoint (μ : Measure Ω) (ξ : Ω → Ξ) : Ξ :=
  ∫ ω, ξ ω ∂μ

lemma expectedScenarioPoint_def (μ : Measure Ω) (ξ : Ω → Ξ) :
    expectedScenarioPoint μ ξ = ∫ ω, ξ ω ∂μ := by rfl

@[simp, grind =] lemma expectedScenarioPoint_apply (μ : Measure Ω) (ξ : Ω → Ξ) :
    expectedScenarioPoint μ ξ = ∫ ω, ξ ω ∂μ := by rfl

/-- Under a probability measure `μ` in a complete real normed space `Ξ`, the expected scenario
point of a constant map `ξ₀` is `ξ₀`. -/
theorem expectedScenarioPoint_const [CompleteSpace Ξ] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ₀ : Ξ) :
    expectedScenarioPoint μ (fun _ ↦ ξ₀) = ξ₀ := by
  simp [expectedScenarioPoint_apply, integral_const]

/-- In a complete real normed space `Ξ`, the expected scenario point of an integrable random
parameter `μ`-almost everywhere valued in a closed convex set `C` belongs to `C`. -/
theorem expectedScenarioPoint_mem_of_convex [CompleteSpace Ξ] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {C : Set Ξ} {ξ : Ω → Ξ}
    (hConv : Convex ℝ C) (hClosed : IsClosed C) (hMem : ∀ᵐ ω ∂μ, ξ ω ∈ C)
    (hInt : Integrable ξ μ) :
    expectedScenarioPoint μ ξ ∈ C :=
  hConv.integral_mem hClosed hMem hInt

end ExpectedScenarioPoint

end MeasureObjective

/-! ### 4. Finite-scenario weighted objective and weighted scenario point -/

section WeightedObjective

section BasicWeightedObjective

variable {S α Ξ : Type*} [Fintype S]

/-- Finite-scenario weighted objective `∑ s, p s * v x (ξ s)` at decision `x : α`. -/
def weightedObjective (p : S → ℝ) (v : α → Ξ → ℝ) (ξ : S → Ξ) (x : α) : ℝ :=
  Optimization.recourseObjective p (fun s y ↦ v y (ξ s)) x

lemma weightedObjective_def (p : S → ℝ) (v : α → Ξ → ℝ) (ξ : S → Ξ) (x : α) :
    weightedObjective p v ξ x = ∑ s, p s * v x (ξ s) := by rfl

@[simp, grind =] lemma weightedObjective_apply (p : S → ℝ) (v : α → Ξ → ℝ) (ξ : S → Ξ) (x : α) :
    weightedObjective p v ξ x = ∑ s, p s * v x (ξ s) := by rfl

/-- Negating the scenario payoff negates `weightedObjective`. -/
theorem weightedObjective_neg (p : S → ℝ) (v : α → Ξ → ℝ) (ξ : S → Ξ) (x : α) :
    weightedObjective p (fun y ξ₀ ↦ -v y ξ₀) ξ x = -weightedObjective p v ξ x := by
  simp only [weightedObjective_apply, mul_neg, Finset.sum_neg_distrib]

/-- Constant-payoff identity `weightedObjective p (fun _ _ ↦ c) ξ x = (∑ s, p s) * c`. -/
theorem weightedObjective_const (p : S → ℝ) (c : ℝ) (ξ : S → Ξ) (x : α) :
    weightedObjective p (fun _ _ ↦ c) ξ x = (∑ s, p s) * c := by
  simp only [weightedObjective_apply, ← Finset.sum_mul]

/-- On the scenario probability simplex, a constant payoff `c` has weighted objective `c`. -/
theorem weightedObjective_const_of_isScenarioSimplex {p : S → ℝ} (hp : IsScenarioSimplex p)
    (c : ℝ) (ξ : S → Ξ) (x : α) :
    weightedObjective p (fun _ _ ↦ c) ξ x = c :=
  Optimization.recourseObjective_const hp c x

/-- Scalar homogeneity of `weightedObjective` in the payoff function. -/
theorem weightedObjective_smul (p : S → ℝ) (c : ℝ) (v : α → Ξ → ℝ) (ξ : S → Ξ) (x : α) :
    weightedObjective p (fun y ξ₀ ↦ c * v y ξ₀) ξ x = c * weightedObjective p v ξ x :=
  Optimization.recourseObjective_const_mul p c (fun s y ↦ v y (ξ s)) x

/-- Additivity of `weightedObjective` in the payoff function. -/
theorem weightedObjective_add (p : S → ℝ) (v₁ v₂ : α → Ξ → ℝ) (ξ : S → Ξ) (x : α) :
    weightedObjective p (fun y ξ₀ ↦ v₁ y ξ₀ + v₂ y ξ₀) ξ x =
      weightedObjective p v₁ ξ x + weightedObjective p v₂ ξ x :=
  Optimization.recourseObjective_add p (fun s y ↦ v₁ y (ξ s)) (fun s y ↦ v₂ y (ξ s)) x

/-- Subtractitivity of `weightedObjective` in the payoff function. -/
theorem weightedObjective_sub (p : S → ℝ) (v₁ v₂ : α → Ξ → ℝ) (ξ : S → Ξ) (x : α) :
    weightedObjective p (fun y ξ₀ ↦ v₁ y ξ₀ - v₂ y ξ₀) ξ x =
      weightedObjective p v₁ ξ x - weightedObjective p v₂ ξ x := by
  simp only [weightedObjective_apply, mul_sub, Finset.sum_sub_distrib]

/-- Monotonicity of `weightedObjective` under nonnegative weights when `v₁ x (ξ s) ≤ v₂ x (ξ s)`
holds on every positive-weight scenario `0 < p s`. -/
theorem weightedObjective_mono_of_pos {p : S → ℝ} {v₁ v₂ : α → Ξ → ℝ} {ξ : S → Ξ} {x : α}
    (hp : ∀ s, 0 ≤ p s) (hLe : ∀ s, 0 < p s → v₁ x (ξ s) ≤ v₂ x (ξ s)) :
    weightedObjective p v₁ ξ x ≤ weightedObjective p v₂ ξ x := by
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rcases eq_or_lt_of_le (hp s) with hZero | hPos
  · simp [← hZero]
  · exact mul_le_mul_of_nonneg_left (hLe s hPos) hPos.le

/-- Monotonicity of `weightedObjective` under nonnegative weights and scenario-wise domination. -/
theorem weightedObjective_mono {p : S → ℝ} {v₁ v₂ : α → Ξ → ℝ} {ξ : S → Ξ} {x : α}
    (hp : ∀ s, 0 ≤ p s) (hLe : ∀ s, v₁ x (ξ s) ≤ v₂ x (ξ s)) :
    weightedObjective p v₁ ξ x ≤ weightedObjective p v₂ ξ x :=
  Optimization.recourseObjective_mono hp hLe

end BasicWeightedObjective

section WeightedScenarioPoint

variable {S Ξ : Type*} [Fintype S] [AddCommGroup Ξ] [Module ℝ Ξ]

/-- Finite-scenario weighted mean scenario `∑ s, p s • ξ s` in a real vector space `Ξ`. -/
def weightedScenarioPoint (p : S → ℝ) (ξ : S → Ξ) : Ξ :=
  Optimization.scenarioExpectation p ξ

lemma weightedScenarioPoint_def (p : S → ℝ) (ξ : S → Ξ) :
    weightedScenarioPoint p ξ = ∑ s, p s • ξ s := by rfl

@[simp, grind =] lemma weightedScenarioPoint_apply (p : S → ℝ) (ξ : S → Ξ) :
    weightedScenarioPoint p ξ = ∑ s, p s • ξ s := by rfl

/-- Constant-scenario identity `weightedScenarioPoint p (fun _ ↦ ξ₀) = (∑ s, p s) • ξ₀`. -/
theorem weightedScenarioPoint_const (p : S → ℝ) (ξ₀ : Ξ) :
    weightedScenarioPoint p (fun _ ↦ ξ₀) = (∑ s, p s) • ξ₀ := by
  rw [weightedScenarioPoint_apply, Finset.sum_smul]

/-- On the scenario probability simplex, the weighted scenario point of a constant map `ξ₀` is
`ξ₀`. -/
theorem weightedScenarioPoint_const_of_isScenarioSimplex {p : S → ℝ} (hp : IsScenarioSimplex p)
    (ξ₀ : Ξ) :
    weightedScenarioPoint p (fun _ ↦ ξ₀) = ξ₀ :=
  Optimization.scenarioExpectation_const hp ξ₀

/-- If `p` lies on the scenario simplex and every scenario `ξ s` belongs to a convex set `C ⊆ Ξ`,
then `weightedScenarioPoint p ξ ∈ C`. -/
theorem weightedScenarioPoint_mem_of_convex {p : S → ℝ} {C : Set Ξ} {ξ : S → Ξ}
    (hp : IsScenarioSimplex p) (hConv : Convex ℝ C) (hMem : ∀ s, ξ s ∈ C) :
    weightedScenarioPoint p ξ ∈ C :=
  Optimization.scenarioExpectation_mem_convex hConv hp hMem

end WeightedScenarioPoint

end WeightedObjective

/-! ### 5. Measure-theoretic Recourse Problem and Wait-and-See value functionals -/

section MeasureValueFunctionals

variable {Ω α Ξ : Type*} [MeasurableSpace Ω]

/-- Measure-theoretic Here-and-Now / Recourse Problem supremal value
`sSup ((expectedObjective μ v ξ) '' X)` in maximization convention. -/
noncomputable def recourseSupVal (μ : Measure Ω) (X : Set α) (v : α → Ξ → ℝ) (ξ : Ω → Ξ) : ℝ :=
  sSup ((expectedObjective μ v ξ) '' X)

lemma recourseSupVal_def (μ : Measure Ω) (X : Set α) (v : α → Ξ → ℝ) (ξ : Ω → Ξ) :
    recourseSupVal μ X v ξ = sSup ((expectedObjective μ v ξ) '' X) := by rfl

@[simp, grind =] lemma recourseSupVal_apply (μ : Measure Ω) (X : Set α) (v : α → Ξ → ℝ)
    (ξ : Ω → Ξ) :
    recourseSupVal μ X v ξ = sSup ((expectedObjective μ v ξ) '' X) := by rfl

/-- Measure-theoretic Here-and-Now / Recourse Problem infimal value
`sInf ((expectedObjective μ f ξ) '' X)` in minimization convention. -/
noncomputable def recourseInfVal (μ : Measure Ω) (X : Set α) (f : α → Ξ → ℝ) (ξ : Ω → Ξ) : ℝ :=
  sInf ((expectedObjective μ f ξ) '' X)

lemma recourseInfVal_def (μ : Measure Ω) (X : Set α) (f : α → Ξ → ℝ) (ξ : Ω → Ξ) :
    recourseInfVal μ X f ξ = sInf ((expectedObjective μ f ξ) '' X) := by rfl

@[simp, grind =] lemma recourseInfVal_apply (μ : Measure Ω) (X : Set α) (f : α → Ξ → ℝ)
    (ξ : Ω → Ξ) :
    recourseInfVal μ X f ξ = sInf ((expectedObjective μ f ξ) '' X) := by rfl

/-- Measure-theoretic Wait-and-See supremal value
`∫ ω, sSup ((fun x ↦ v x (ξ ω)) '' X) ∂μ` in maximization convention. -/
noncomputable def waitAndSeeSupVal (μ : Measure Ω) (X : Set α) (v : α → Ξ → ℝ) (ξ : Ω → Ξ) : ℝ :=
  ∫ ω, sSup ((fun x ↦ v x (ξ ω)) '' X) ∂μ

lemma waitAndSeeSupVal_def (μ : Measure Ω) (X : Set α) (v : α → Ξ → ℝ) (ξ : Ω → Ξ) :
    waitAndSeeSupVal μ X v ξ = ∫ ω, sSup ((fun x ↦ v x (ξ ω)) '' X) ∂μ := by rfl

@[simp, grind =] lemma waitAndSeeSupVal_apply (μ : Measure Ω) (X : Set α) (v : α → Ξ → ℝ)
    (ξ : Ω → Ξ) :
    waitAndSeeSupVal μ X v ξ = ∫ ω, sSup ((fun x ↦ v x (ξ ω)) '' X) ∂μ := by rfl

/-- Measure-theoretic Wait-and-See infimal value
`∫ ω, sInf ((fun x ↦ f x (ξ ω)) '' X) ∂μ` in minimization convention. -/
noncomputable def waitAndSeeInfVal (μ : Measure Ω) (X : Set α) (f : α → Ξ → ℝ) (ξ : Ω → Ξ) : ℝ :=
  ∫ ω, sInf ((fun x ↦ f x (ξ ω)) '' X) ∂μ

lemma waitAndSeeInfVal_def (μ : Measure Ω) (X : Set α) (f : α → Ξ → ℝ) (ξ : Ω → Ξ) :
    waitAndSeeInfVal μ X f ξ = ∫ ω, sInf ((fun x ↦ f x (ξ ω)) '' X) ∂μ := by rfl

@[simp, grind =] lemma waitAndSeeInfVal_apply (μ : Measure Ω) (X : Set α) (f : α → Ξ → ℝ)
    (ξ : Ω → Ξ) :
    waitAndSeeInfVal μ X f ξ = ∫ ω, sInf ((fun x ↦ f x (ξ ω)) '' X) ∂μ := by rfl

/-- Any feasible decision `x ∈ X` is bounded above by `recourseSupVal μ X v ξ` when the expected
objective image on `X` is bounded above. -/
theorem le_recourseSupVal {μ : Measure Ω} {X : Set α} {v : α → Ξ → ℝ} {ξ : Ω → Ξ} {x : α}
    (hx : x ∈ X) (hBdd : BddAbove ((expectedObjective μ v ξ) '' X)) :
    expectedObjective μ v ξ x ≤ recourseSupVal μ X v ξ :=
  le_csSup hBdd ⟨x, hx, rfl⟩

/-- Any feasible decision `x ∈ X` dominates `recourseInfVal μ X f ξ` when the expected objective
image on `X` is bounded below. -/
theorem recourseInfVal_le {μ : Measure Ω} {X : Set α} {f : α → Ξ → ℝ} {ξ : Ω → Ξ} {x : α}
    (hx : x ∈ X) (hBdd : BddBelow ((expectedObjective μ f ξ) '' X)) :
    recourseInfVal μ X f ξ ≤ expectedObjective μ f ξ x :=
  csInf_le hBdd ⟨x, hx, rfl⟩

/-- Attainment of `recourseSupVal` at an `RP` maximizer `xRP ∈ X`. -/
theorem recourseSupVal_eq_of_isMaxOn {μ : Measure Ω} {X : Set α} {v : α → Ξ → ℝ} {ξ : Ω → Ξ}
    {xRP : α} (hxRP : xRP ∈ X) (hRP : IsMaxOn (expectedObjective μ v ξ) X xRP) :
    recourseSupVal μ X v ξ = expectedObjective μ v ξ xRP :=
  Optimization.sSup_image_eq_of_isMaxOn hxRP hRP

/-- Attainment of `recourseInfVal` at an `RP` minimizer `xRP ∈ X`. -/
theorem recourseInfVal_eq_of_isMinOn {μ : Measure Ω} {X : Set α} {f : α → Ξ → ℝ} {ξ : Ω → Ξ}
    {xRP : α} (hxRP : xRP ∈ X) (hRP : IsMinOn (expectedObjective μ f ξ) X xRP) :
    recourseInfVal μ X f ξ = expectedObjective μ f ξ xRP :=
  sInf_image_eq_of_isMinOn hxRP hRP

/-- Attainment of `waitAndSeeSupVal` along a `μ`-almost-everywhere family of scenario maximizers
`xStar : Ω → α`. -/
theorem waitAndSeeSupVal_eq_integral_of_ae_isMaxOn {μ : Measure Ω} {X : Set α} {v : α → Ξ → ℝ}
    {ξ : Ω → Ξ} {xStar : Ω → α}
    (hMax : ∀ᵐ ω ∂μ, xStar ω ∈ X ∧ IsMaxOn (fun x ↦ v x (ξ ω)) X (xStar ω)) :
    waitAndSeeSupVal μ X v ξ = ∫ ω, v (xStar ω) (ξ ω) ∂μ :=
  integral_congr_ae (hMax.mono fun _ hω ↦ Optimization.sSup_image_eq_of_isMaxOn hω.1 hω.2)

/-- Attainment of `waitAndSeeInfVal` along a `μ`-almost-everywhere family of scenario minimizers
`xStar : Ω → α`. -/
theorem waitAndSeeInfVal_eq_integral_of_ae_isMinOn {μ : Measure Ω} {X : Set α} {f : α → Ξ → ℝ}
    {ξ : Ω → Ξ} {xStar : Ω → α}
    (hMin : ∀ᵐ ω ∂μ, xStar ω ∈ X ∧ IsMinOn (fun x ↦ f x (ξ ω)) X (xStar ω)) :
    waitAndSeeInfVal μ X f ξ = ∫ ω, f (xStar ω) (ξ ω) ∂μ :=
  integral_congr_ae (hMin.mono fun _ hω ↦ sInf_image_eq_of_isMinOn hω.1 hω.2)

/-- Negation duality `recourseInfVal μ X (-v) ξ = -recourseSupVal μ X v ξ`. -/
theorem recourseInfVal_neg (μ : Measure Ω) (X : Set α) (v : α → Ξ → ℝ) (ξ : Ω → Ξ) :
    recourseInfVal μ X (fun x ξ₀ ↦ -v x ξ₀) ξ = -recourseSupVal μ X v ξ := by
  have hFun : expectedObjective μ (fun x ξ₀ ↦ -v x ξ₀) ξ = fun x ↦ -expectedObjective μ v ξ x := by
    ext x
    exact expectedObjective_neg μ v ξ x
  rw [recourseInfVal_apply, recourseSupVal_apply, hFun, sInf_image_neg]

/-- Negation duality `recourseSupVal μ X (-f) ξ = -recourseInfVal μ X f ξ`. -/
theorem recourseSupVal_neg (μ : Measure Ω) (X : Set α) (f : α → Ξ → ℝ) (ξ : Ω → Ξ) :
    recourseSupVal μ X (fun x ξ₀ ↦ -f x ξ₀) ξ = -recourseInfVal μ X f ξ := by
  have hFun : expectedObjective μ (fun x ξ₀ ↦ -f x ξ₀) ξ = fun x ↦ -expectedObjective μ f ξ x := by
    ext x
    exact expectedObjective_neg μ f ξ x
  rw [recourseSupVal_apply, recourseInfVal_apply, hFun, sSup_image_neg]

/-- Negation duality `waitAndSeeInfVal μ X (-v) ξ = -waitAndSeeSupVal μ X v ξ`. -/
theorem waitAndSeeInfVal_neg (μ : Measure Ω) (X : Set α) (v : α → Ξ → ℝ) (ξ : Ω → Ξ) :
    waitAndSeeInfVal μ X (fun x ξ₀ ↦ -v x ξ₀) ξ = -waitAndSeeSupVal μ X v ξ := by
  simp only [waitAndSeeInfVal_apply, waitAndSeeSupVal_apply, sInf_image_neg, integral_neg]

/-- Negation duality `waitAndSeeSupVal μ X (-f) ξ = -waitAndSeeInfVal μ X f ξ`. -/
theorem waitAndSeeSupVal_neg (μ : Measure Ω) (X : Set α) (f : α → Ξ → ℝ) (ξ : Ω → Ξ) :
    waitAndSeeSupVal μ X (fun x ξ₀ ↦ -f x ξ₀) ξ = -waitAndSeeInfVal μ X f ξ := by
  simp only [waitAndSeeSupVal_apply, waitAndSeeInfVal_apply, sSup_image_neg, integral_neg]

end MeasureValueFunctionals

/-! ### 6. Finite-scenario Recourse Problem and Wait-and-See value functionals -/

section WeightedValueFunctionals

variable {S α Ξ : Type*} [Fintype S]

/-- Finite-scenario Recourse Problem supremal value `sSup ((weightedObjective p v ξ) '' X)`. -/
noncomputable def weightedRecourseSupVal (p : S → ℝ) (X : Set α) (v : α → Ξ → ℝ)
    (ξ : S → Ξ) : ℝ :=
  sSup ((weightedObjective p v ξ) '' X)

lemma weightedRecourseSupVal_def (p : S → ℝ) (X : Set α) (v : α → Ξ → ℝ) (ξ : S → Ξ) :
    weightedRecourseSupVal p X v ξ = sSup ((weightedObjective p v ξ) '' X) := by rfl

@[simp, grind =] lemma weightedRecourseSupVal_apply (p : S → ℝ) (X : Set α) (v : α → Ξ → ℝ)
    (ξ : S → Ξ) :
    weightedRecourseSupVal p X v ξ = sSup ((weightedObjective p v ξ) '' X) := by rfl

/-- Finite-scenario Recourse Problem infimal value `sInf ((weightedObjective p f ξ) '' X)`. -/
noncomputable def weightedRecourseInfVal (p : S → ℝ) (X : Set α) (f : α → Ξ → ℝ)
    (ξ : S → Ξ) : ℝ :=
  Optimization.recourseOptVal X p (fun s x ↦ f x (ξ s))

lemma weightedRecourseInfVal_def (p : S → ℝ) (X : Set α) (f : α → Ξ → ℝ) (ξ : S → Ξ) :
    weightedRecourseInfVal p X f ξ = sInf ((weightedObjective p f ξ) '' X) := by rfl

@[simp, grind =] lemma weightedRecourseInfVal_apply (p : S → ℝ) (X : Set α) (f : α → Ξ → ℝ)
    (ξ : S → Ξ) :
    weightedRecourseInfVal p X f ξ = sInf ((weightedObjective p f ξ) '' X) := by rfl

/-- Finite-scenario Wait-and-See supremal value `∑ s, p s * sSup ((fun x ↦ v x (ξ s)) '' X)`. -/
noncomputable def weightedWaitAndSeeSupVal (p : S → ℝ) (X : Set α) (v : α → Ξ → ℝ)
    (ξ : S → Ξ) : ℝ :=
  ∑ s, p s * sSup ((fun x ↦ v x (ξ s)) '' X)

lemma weightedWaitAndSeeSupVal_def (p : S → ℝ) (X : Set α) (v : α → Ξ → ℝ) (ξ : S → Ξ) :
    weightedWaitAndSeeSupVal p X v ξ = ∑ s, p s * sSup ((fun x ↦ v x (ξ s)) '' X) := by rfl

@[simp, grind =] lemma weightedWaitAndSeeSupVal_apply (p : S → ℝ) (X : Set α) (v : α → Ξ → ℝ)
    (ξ : S → Ξ) :
    weightedWaitAndSeeSupVal p X v ξ = ∑ s, p s * sSup ((fun x ↦ v x (ξ s)) '' X) := by rfl

/-- Finite-scenario Wait-and-See infimal value `∑ s, p s * sInf ((fun x ↦ f x (ξ s)) '' X)`. -/
noncomputable def weightedWaitAndSeeInfVal (p : S → ℝ) (X : Set α) (f : α → Ξ → ℝ)
    (ξ : S → Ξ) : ℝ :=
  Optimization.waitAndSeeVal X p (fun s x ↦ f x (ξ s))

lemma weightedWaitAndSeeInfVal_def (p : S → ℝ) (X : Set α) (f : α → Ξ → ℝ) (ξ : S → Ξ) :
    weightedWaitAndSeeInfVal p X f ξ = ∑ s, p s * sInf ((fun x ↦ f x (ξ s)) '' X) := by rfl

@[simp, grind =] lemma weightedWaitAndSeeInfVal_apply (p : S → ℝ) (X : Set α) (f : α → Ξ → ℝ)
    (ξ : S → Ξ) :
    weightedWaitAndSeeInfVal p X f ξ = ∑ s, p s * sInf ((fun x ↦ f x (ξ s)) '' X) := by rfl

/-- Any feasible decision `x ∈ X` is bounded above by `weightedRecourseSupVal p X v ξ` when the
weighted objective image on `X` is bounded above. -/
theorem le_weightedRecourseSupVal {p : S → ℝ} {X : Set α} {v : α → Ξ → ℝ} {ξ : S → Ξ} {x : α}
    (hx : x ∈ X) (hBdd : BddAbove ((weightedObjective p v ξ) '' X)) :
    weightedObjective p v ξ x ≤ weightedRecourseSupVal p X v ξ :=
  le_csSup hBdd ⟨x, hx, rfl⟩

/-- Any feasible decision `x ∈ X` dominates `weightedRecourseInfVal p X f ξ` when the weighted
objective image on `X` is bounded below. -/
theorem weightedRecourseInfVal_le {p : S → ℝ} {X : Set α} {f : α → Ξ → ℝ} {ξ : S → Ξ} {x : α}
    (hx : x ∈ X) (hBdd : BddBelow ((weightedObjective p f ξ) '' X)) :
    weightedRecourseInfVal p X f ξ ≤ weightedObjective p f ξ x :=
  Optimization.recourseOptVal_le hBdd hx

/-- Attainment of `weightedRecourseSupVal` at an `RP` maximizer `xRP ∈ X`. -/
theorem weightedRecourseSupVal_eq_of_isMaxOn {p : S → ℝ} {X : Set α} {v : α → Ξ → ℝ} {ξ : S → Ξ}
    {xRP : α} (hxRP : xRP ∈ X) (hRP : IsMaxOn (weightedObjective p v ξ) X xRP) :
    weightedRecourseSupVal p X v ξ = weightedObjective p v ξ xRP :=
  Optimization.sSup_image_eq_of_isMaxOn hxRP hRP

/-- Attainment of `weightedRecourseInfVal` at an `RP` minimizer `xRP ∈ X`. -/
theorem weightedRecourseInfVal_eq_of_isMinOn {p : S → ℝ} {X : Set α} {f : α → Ξ → ℝ} {ξ : S → Ξ}
    {xRP : α} (hxRP : xRP ∈ X) (hRP : IsMinOn (weightedObjective p f ξ) X xRP) :
    weightedRecourseInfVal p X f ξ = weightedObjective p f ξ xRP :=
  Optimization.recourseOptVal_eq_of_isMinOn hRP hxRP

/-- Attainment of `weightedWaitAndSeeSupVal` along a family of scenario maximizers `xStar : S → α`
on positive-weight scenarios. -/
theorem weightedWaitAndSeeSupVal_eq_sum_of_isMaxOn {p : S → ℝ} {X : Set α} {v : α → Ξ → ℝ}
    {ξ : S → Ξ} {xStar : S → α}
    (hMax : ∀ s, p s ≠ 0 → xStar s ∈ X ∧ IsMaxOn (fun x ↦ v x (ξ s)) X (xStar s)) :
    weightedWaitAndSeeSupVal p X v ξ = ∑ s, p s * v (xStar s) (ξ s) := by
  rw [weightedWaitAndSeeSupVal_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hps : p s = 0
  · simp [hps]
  · rw [Optimization.sSup_image_eq_of_isMaxOn (hMax s hps).1 (hMax s hps).2]

/-- Attainment of `weightedWaitAndSeeInfVal` along a family of scenario minimizers `xStar : S → α`
on positive-weight scenarios. -/
theorem weightedWaitAndSeeInfVal_eq_sum_of_isMinOn {p : S → ℝ} {X : Set α} {f : α → Ξ → ℝ}
    {ξ : S → Ξ} {xStar : S → α}
    (hMin : ∀ s, p s ≠ 0 → xStar s ∈ X ∧ IsMinOn (fun x ↦ f x (ξ s)) X (xStar s)) :
    weightedWaitAndSeeInfVal p X f ξ = ∑ s, p s * f (xStar s) (ξ s) := by
  rw [weightedWaitAndSeeInfVal_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hps : p s = 0
  · simp [hps]
  · rw [sInf_image_eq_of_isMinOn (hMin s hps).1 (hMin s hps).2]

/-- Negation duality `weightedRecourseInfVal p X (-v) ξ = -weightedRecourseSupVal p X v ξ`. -/
theorem weightedRecourseInfVal_neg (p : S → ℝ) (X : Set α) (v : α → Ξ → ℝ) (ξ : S → Ξ) :
    weightedRecourseInfVal p X (fun x ξ₀ ↦ -v x ξ₀) ξ = -weightedRecourseSupVal p X v ξ := by
  have hFun : weightedObjective p (fun x ξ₀ ↦ -v x ξ₀) ξ = fun x ↦ -weightedObjective p v ξ x := by
    ext x
    exact weightedObjective_neg p v ξ x
  rw [weightedRecourseInfVal_apply, weightedRecourseSupVal_apply, hFun, sInf_image_neg]

/-- Negation duality `weightedRecourseSupVal p X (-f) ξ = -weightedRecourseInfVal p X f ξ`. -/
theorem weightedRecourseSupVal_neg (p : S → ℝ) (X : Set α) (f : α → Ξ → ℝ) (ξ : S → Ξ) :
    weightedRecourseSupVal p X (fun x ξ₀ ↦ -f x ξ₀) ξ = -weightedRecourseInfVal p X f ξ := by
  have hFun : weightedObjective p (fun x ξ₀ ↦ -f x ξ₀) ξ = fun x ↦ -weightedObjective p f ξ x := by
    ext x
    exact weightedObjective_neg p f ξ x
  rw [weightedRecourseSupVal_apply, weightedRecourseInfVal_apply, hFun, sSup_image_neg]

/-- Negation duality `weightedWaitAndSeeInfVal p X (-v) ξ = -weightedWaitAndSeeSupVal p X v ξ`. -/
theorem weightedWaitAndSeeInfVal_neg (p : S → ℝ) (X : Set α) (v : α → Ξ → ℝ) (ξ : S → Ξ) :
    weightedWaitAndSeeInfVal p X (fun x ξ₀ ↦ -v x ξ₀) ξ = -weightedWaitAndSeeSupVal p X v ξ := by
  simp only [weightedWaitAndSeeInfVal_apply, weightedWaitAndSeeSupVal_apply, sInf_image_neg,
    mul_neg, Finset.sum_neg_distrib]

/-- Negation duality `weightedWaitAndSeeSupVal p X (-f) ξ = -weightedWaitAndSeeInfVal p X f ξ`. -/
theorem weightedWaitAndSeeSupVal_neg (p : S → ℝ) (X : Set α) (f : α → Ξ → ℝ) (ξ : S → Ξ) :
    weightedWaitAndSeeSupVal p X (fun x ξ₀ ↦ -f x ξ₀) ξ = -weightedWaitAndSeeInfVal p X f ξ := by
  simp only [weightedWaitAndSeeSupVal_apply, weightedWaitAndSeeInfVal_apply, sSup_image_neg,
    mul_neg, Finset.sum_neg_distrib]

end WeightedValueFunctionals

/-! ### 7. Fixed-decision Jensen bounds and scenario-envelope convexity/concavity -/

section JensenAndEnvelopes

section FiniteDecisionJensen

variable {S α Ξ : Type*} [Fintype S] [AddCommGroup Ξ] [Module ℝ Ξ]

/-- Finite-scenario concave Jensen bound `weightedObjective p v ξ x ≤ v x (weightedScenarioPoint p
ξ)` at fixed decision `x`. -/
theorem weightedObjective_le_map_weightedScenarioPoint {p : S → ℝ} {C : Set Ξ} {v : α → Ξ → ℝ}
    {ξ : S → Ξ} {x : α} (hp : IsScenarioSimplex p) (hξ : ∀ s, ξ s ∈ C)
    (hv : ConcaveOn ℝ C (v x)) :
    weightedObjective p v ξ x ≤ v x (weightedScenarioPoint p ξ) := by
  rw [weightedObjective_apply, weightedScenarioPoint_apply]
  simpa only [smul_eq_mul] using
    hv.le_map_sum (fun s _ ↦ hp.nonneg s) hp.sum_eq_one fun s _ ↦ hξ s

/-- Finite-scenario convex Jensen bound `f x (weightedScenarioPoint p ξ) ≤ weightedObjective p f ξ
x` at fixed decision `x`. -/
theorem map_weightedScenarioPoint_le_weightedObjective {p : S → ℝ} {C : Set Ξ} {f : α → Ξ → ℝ}
    {ξ : S → Ξ} {x : α} (hp : IsScenarioSimplex p) (hξ : ∀ s, ξ s ∈ C)
    (hf : ConvexOn ℝ C (f x)) :
    f x (weightedScenarioPoint p ξ) ≤ weightedObjective p f ξ x :=
  Optimization.finite_jensen_scenarioExpectation hf hp hξ

end FiniteDecisionJensen

section MeasureDecisionJensen

variable {Ω α Ξ : Type*} [MeasurableSpace Ω] [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
  [CompleteSpace Ξ]

/-- Bochner integral concave Jensen bound at a fixed decision `x`. -/
theorem expectedObjective_le_map_expectedScenarioPoint {μ : Measure Ω} [IsProbabilityMeasure μ]
    {C : Set Ξ} {v : α → Ξ → ℝ} {ξ : Ω → Ξ} {x : α} (hClosed : IsClosed C)
    (hξ : ∀ᵐ ω ∂μ, ξ ω ∈ C) (hIntξ : Integrable ξ μ) (hv : ConcaveOn ℝ C (v x))
    (hCont : ContinuousOn (v x) C) (hIntV : Integrable (fun ω ↦ v x (ξ ω)) μ) :
    expectedObjective μ v ξ x ≤ v x (expectedScenarioPoint μ ξ) :=
  hv.le_map_integral hCont hClosed hξ hIntξ hIntV

/-- Bochner integral convex Jensen bound at a fixed decision `x`. -/
theorem map_expectedScenarioPoint_le_expectedObjective {μ : Measure Ω} [IsProbabilityMeasure μ]
    {C : Set Ξ} {f : α → Ξ → ℝ} {ξ : Ω → Ξ} {x : α} (hClosed : IsClosed C)
    (hξ : ∀ᵐ ω ∂μ, ξ ω ∈ C) (hIntξ : Integrable ξ μ) (hf : ConvexOn ℝ C (f x))
    (hCont : ContinuousOn (f x) C) (hIntF : Integrable (fun ω ↦ f x (ξ ω)) μ) :
    f x (expectedScenarioPoint μ ξ) ≤ expectedObjective μ f ξ x :=
  hf.map_integral_le hCont hClosed hξ hIntξ hIntF

end MeasureDecisionJensen

section ScenarioEnvelopes

variable {α Ξ : Type*} [AddCommGroup α] [Module ℝ α] [AddCommGroup Ξ] [Module ℝ Ξ]

/-- Convexity of `ξ₀ ↦ sInf ((fun x ↦ f x ξ₀) '' X)` on `C` under joint convexity on `X ×ˢ C`. -/
theorem convexOn_sInf_scenario {X : Set α} {C : Set Ξ} {f : α → Ξ → ℝ}
    (hXne : X.Nonempty) (hX : Convex ℝ X) (hC : Convex ℝ C)
    (hf : ConvexOn ℝ (X ×ˢ C) (Function.uncurry f))
    (hBdd : ∀ ξ₀ ∈ C, BddBelow ((fun x ↦ f x ξ₀) '' X)) :
    ConvexOn ℝ C (fun ξ₀ ↦ sInf ((fun x ↦ f x ξ₀) '' X)) := by
  have hQ : ConvexOn ℝ (C ×ˢ X) (fun p : Ξ × α ↦ f p.2 p.1) := by
    refine ⟨hC.prod hX, fun p₁ h₁ p₂ h₂ a b ha hb hab ↦ ?_⟩
    simpa only [Prod.smul_mk, Prod.mk_add_mk, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
      Prod.smul_snd, Function.uncurry_apply_pair] using
      hf.2 (x := (p₁.2, p₁.1)) ⟨h₁.2, h₁.1⟩ (y := (p₂.2, p₂.1)) ⟨h₂.2, h₂.1⟩ ha hb hab
  exact Optimization.convexOn_waitAndSee_inf hXne hQ hBdd

/-- Concavity of `ξ₀ ↦ sSup ((fun x ↦ v x ξ₀) '' X)` on `C` under joint concavity on `X ×ˢ C`. -/
theorem concaveOn_sSup_scenario {X : Set α} {C : Set Ξ} {v : α → Ξ → ℝ}
    (hXne : X.Nonempty) (hX : Convex ℝ X) (hC : Convex ℝ C)
    (hv : ConcaveOn ℝ (X ×ˢ C) (Function.uncurry v))
    (hBdd : ∀ ξ₀ ∈ C, BddAbove ((fun x ↦ v x ξ₀) '' X)) :
    ConcaveOn ℝ C (fun ξ₀ ↦ sSup ((fun x ↦ v x ξ₀) '' X)) := by
  have hConv : ConvexOn ℝ C (fun ξ₀ ↦ sInf ((fun x ↦ -v x ξ₀) '' X)) :=
    convexOn_sInf_scenario hXne hX hC hv.neg fun ξ₀ hξ₀ ↦ by
      rcases hBdd ξ₀ hξ₀ with ⟨M, hM⟩
      exact ⟨-M, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hM ⟨x, hx, rfl⟩)⟩
  have hEq : (fun ξ₀ ↦ sSup ((fun x ↦ v x ξ₀) '' X)) =
      -(fun ξ₀ ↦ sInf ((fun x ↦ -v x ξ₀) '' X)) := by
    ext ξ₀; simp only [Pi.neg_apply, sInf_image_neg, neg_neg]
  exact hEq ▸ hConv.neg

end ScenarioEnvelopes

end JensenAndEnvelopes

end PaperLib.Optimization
