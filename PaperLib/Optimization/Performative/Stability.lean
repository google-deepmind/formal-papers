module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.Performative.Sensitivity
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Performative Risk, Performative Stability, and Repeated Risk Minimization Contraction

This module develops the foundational fixed-point theory of performative prediction on general
complete real inner product spaces:

1. **Performative risk, decoupled risk, and decoupled expected gradient**
   (`Performative.performativeRisk`, `Performative.decoupledRisk`,
   `Performative.decoupledGrad`): the decision-dependent expected loss
   $V(\theta) = \int_Z \ell(\theta, z) \, \mathrm{d}(D(\theta))(z)$, the decoupled objective
   $f(\theta_1, \theta_2) = \int_Z \ell(\theta_1, z) \, \mathrm{d}(D(\theta_2))(z)$, and its
   expected parameter gradient $\nabla_1 f(\theta_1, \theta_2) = \int_Z g(\theta_1, z) \,
   \mathrm{d}(D(\theta_2))(z)$.
2. **Performative stable points** (`Performative.IsPerformativeStableOn`,
   `Performative.IsPerformativeStable`): fixed points $\theta_{\mathrm{PS}}$ minimizing the
   decoupled risk $\theta \mapsto f(\theta, \theta_{\mathrm{PS}})$ against the frozen induced
   distribution $D(\theta_{\mathrm{PS}})$, together with their first-order characterization
   $\nabla_1 f(\theta_{\mathrm{PS}}, \theta_{\mathrm{PS}}) = 0$.
3. **Smoothness and strong monotonicity of decoupled expectations**
   (`Performative.hasFDerivAt_integral_of_hasLipschitzGrad`,
   `Performative.hasLipschitzGrad_decoupledRisk`,
   `Performative.strong_monotone_decoupledGrad`): differentiation under the integral sign for
   losses with $L$-Lipschitz parameter gradients against any probability measure, strong
   monotonicity of `decoupledGrad` in its first argument, and $L\varepsilon$-Lipschitz distribution
   shift sensitivity in its second argument.
4. **Unconstrained Hilbert minimizers and Perdomo–Zrnic–Mendler-Dünner–Hardt stability**
   (`Performative.existsUnique_isMinOn_univ_of_strongConvexOn_hasLipschitzGrad`,
   `Performative.repeatedRiskMap`, `Performative.lipschitzWith_repeatedRiskMap`,
   `Performative.existsUnique_isPerformativeStable`): existence and uniqueness of global minimizers
   for unconstrained $\mu$-strongly convex $L$-smooth functionals on arbitrary complete real inner
   product spaces, $(L\varepsilon / \mu)$-Lipschitz continuity of repeated risk minimization, and
   existence and uniqueness of the performative stable point under standard Lean axioms whenever
   $\varepsilon L < \mu$, paired with a sharpness witness at the critical threshold
   $\varepsilon L = \mu$.

## Main declarations

- `Performative.performativeRisk`, `Performative.decoupledRisk`, `Performative.decoupledGrad`:
  performative risk, decoupled expected loss, and decoupled expected gradient.
- `Performative.IsPerformativeStableOn`, `Performative.IsPerformativeStable`: constrained and
  unconstrained performative stability predicates.
- `Performative.hasFDerivAt_integral_of_hasLipschitzGrad`,
  `Performative.hasLipschitzGrad_decoupledRisk`,
  `Performative.isPerformativeStable_iff_decoupledGrad_eq_zero`,
  `Performative.strong_monotone_decoupledGrad`: calculus and first-order optimality of decoupled
  expected risk.
- `Performative.existsUnique_isMinOn_univ_of_strongConvexOn_hasLipschitzGrad`: unique global
  minimizer of an unconstrained strongly convex smooth objective on a complete real inner product
  space.
- `Performative.repeatedRiskMap`, `Performative.lipschitzWith_repeatedRiskMap`,
  `Performative.existsUnique_isPerformativeStable`,
  `Performative.existsUnique_isPerformativeStable_of_lt_div`: contraction of repeated risk
  minimization and unique performative stable point when $\varepsilon L < \mu$.
- `Performative.isPerformativeStable_quadratic_dirac`,
  `Performative.not_exists_isPerformativeStable_critical`: positive closed-form witness and
  critical-threshold non-existence sharpness witness.

## References

* Qiang Li, Hoi-To Wai, *State Dependent Performative Prediction with Stochastic Approximation*,
  arXiv:2110.00800 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Performative

/-! ### 1. Performative risk, decoupled risk, and performative stability -/

section Definitions

variable {E Z : Type*} [MeasurableSpace Z]

/-- **Performative risk** `V(θ) = ∫ z, ℓ θ z ∂(D θ)` of a parameter `θ : E` under a
decision-dependent distribution map `D : E → Measure Z` and sample loss `ℓ : E → Z → ℝ`. -/
def performativeRisk (D : E → Measure Z) (ℓ : E → Z → ℝ) : E → ℝ :=
  fun θ ↦ ∫ z, ℓ θ z ∂(D θ)

/-- Unapplied definitional unfolding of `Performative.performativeRisk`. -/
theorem performativeRisk_def (D : E → Measure Z) (ℓ : E → Z → ℝ) :
    performativeRisk D ℓ = fun θ ↦ ∫ z, ℓ θ z ∂(D θ) := by rfl

@[simp, grind =]
theorem performativeRisk_apply (D : E → Measure Z) (ℓ : E → Z → ℝ) (θ : E) :
    performativeRisk D ℓ θ = ∫ z, ℓ θ z ∂(D θ) := by rfl

/-- **Decoupled expected risk** `f(θ₁, θ₂) = ∫ z, ℓ θ₁ z ∂(D θ₂)`, evaluating the loss at
model parameter `θ₁` against the data distribution induced by deployed parameter `θ₂`. -/
def decoupledRisk (D : E → Measure Z) (ℓ : E → Z → ℝ) : E → E → ℝ :=
  fun θ₁ θ₂ ↦ ∫ z, ℓ θ₁ z ∂(D θ₂)

/-- Unapplied definitional unfolding of `Performative.decoupledRisk`. -/
theorem decoupledRisk_def (D : E → Measure Z) (ℓ : E → Z → ℝ) :
    decoupledRisk D ℓ = fun θ₁ θ₂ ↦ ∫ z, ℓ θ₁ z ∂(D θ₂) := by rfl

@[simp, grind =]
theorem decoupledRisk_apply (D : E → Measure Z) (ℓ : E → Z → ℝ) (θ₁ θ₂ : E) :
    decoupledRisk D ℓ θ₁ θ₂ = ∫ z, ℓ θ₁ z ∂(D θ₂) := by rfl

/-- Diagonal evaluation of `decoupledRisk` recovers `performativeRisk`. -/
theorem performativeRisk_eq_decoupledRisk (D : E → Measure Z) (ℓ : E → Z → ℝ) (θ : E) :
    performativeRisk D ℓ θ = decoupledRisk D ℓ θ θ := by rfl

/-- **Decoupled expected gradient** `∇₁ f(θ₁, θ₂) = ∫ z, g θ₁ z ∂(D θ₂)` of a sample gradient map
`g : E → Z → F` integrated against the distribution `D θ₂`. -/
def decoupledGrad {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : E → Measure Z) (g : E → Z → F) : E → E → F :=
  fun θ₁ θ₂ ↦ ∫ z, g θ₁ z ∂(D θ₂)

/-- Unapplied definitional unfolding of `Performative.decoupledGrad`. -/
theorem decoupledGrad_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : E → Measure Z) (g : E → Z → F) :
    decoupledGrad D g = fun θ₁ θ₂ ↦ ∫ z, g θ₁ z ∂(D θ₂) := by rfl

@[simp, grind =]
theorem decoupledGrad_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : E → Measure Z) (g : E → Z → F) (θ₁ θ₂ : E) :
    decoupledGrad D g θ₁ θ₂ = ∫ z, g θ₁ z ∂(D θ₂) := by rfl

/-- Constrained **performative stability** on a feasible set `s : Set E`: `θ_ps ∈ s` minimizes the
frozen-distribution risk `θ ↦ decoupledRisk D ℓ θ θ_ps` over `s`. -/
def IsPerformativeStableOn (s : Set E) (D : E → Measure Z) (ℓ : E → Z → ℝ) (θ_ps : E) : Prop :=
  θ_ps ∈ s ∧ IsMinOn (fun θ ↦ decoupledRisk D ℓ θ θ_ps) s θ_ps

/-- Unapplied characterization of `Performative.IsPerformativeStableOn`. -/
theorem isPerformativeStableOn_def (s : Set E) (D : E → Measure Z) (ℓ : E → Z → ℝ) (θ_ps : E) :
    IsPerformativeStableOn s D ℓ θ_ps ↔
      θ_ps ∈ s ∧ IsMinOn (fun θ ↦ decoupledRisk D ℓ θ θ_ps) s θ_ps := by rfl

@[simp, grind =]
theorem isPerformativeStableOn_iff {s : Set E} {D : E → Measure Z} {ℓ : E → Z → ℝ} {θ_ps : E} :
    IsPerformativeStableOn s D ℓ θ_ps ↔
      θ_ps ∈ s ∧ IsMinOn (fun θ ↦ decoupledRisk D ℓ θ θ_ps) s θ_ps := by rfl

/-- Unconstrained **performative stability**: `θ_ps : E` minimizes the frozen-distribution risk
`θ ↦ decoupledRisk D ℓ θ θ_ps` over `Set.univ`. -/
def IsPerformativeStable (D : E → Measure Z) (ℓ : E → Z → ℝ) (θ_ps : E) : Prop :=
  IsMinOn (fun θ ↦ decoupledRisk D ℓ θ θ_ps) Set.univ θ_ps

/-- Unapplied characterization of `Performative.IsPerformativeStable`. -/
theorem isPerformativeStable_def (D : E → Measure Z) (ℓ : E → Z → ℝ) (θ_ps : E) :
    IsPerformativeStable D ℓ θ_ps ↔
      IsMinOn (fun θ ↦ decoupledRisk D ℓ θ θ_ps) Set.univ θ_ps := by rfl

@[simp, grind =]
theorem isPerformativeStable_iff {D : E → Measure Z} {ℓ : E → Z → ℝ} {θ_ps : E} :
    IsPerformativeStable D ℓ θ_ps ↔
      IsMinOn (fun θ ↦ decoupledRisk D ℓ θ θ_ps) Set.univ θ_ps := by rfl

/-- Unconstrained performative stability coincides with `IsPerformativeStableOn Set.univ`. -/
theorem isPerformativeStable_iff_on_univ {D : E → Measure Z} {ℓ : E → Z → ℝ} {θ_ps : E} :
    IsPerformativeStable D ℓ θ_ps ↔ IsPerformativeStableOn Set.univ D ℓ θ_ps := by
  simp

end Definitions

/-! ### 2. Smoothness, strong monotonicity, and first-order optimality of decoupled risk -/

section CalculusBasic

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Z]

/-- **Strong monotonicity of Fréchet gradients of strongly convex functions**: if `f` is
`μ`-strongly convex on `Set.univ` with Fréchet gradients `g x` at `x` and `g y` at `y`, then
`μ * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ`. -/
theorem strong_monotone_of_strongConvexOn {μ : ℝ} {f : E → ℝ} {g : E → E}
    (hf : StrongConvexOn Set.univ μ f) {x y : E}
    (hx : HasFDerivAt f (innerSL ℝ (g x)) x) (hy : HasFDerivAt f (innerSL ℝ (g y)) y) :
    μ * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ := by
  have h1 := hf.add_inner_add_half_le_of_hasFDerivAt hx y
  have h2 := hf.add_inner_add_half_le_of_hasFDerivAt hy x
  rw [norm_sub_rev y x] at h1
  have hneg : ⟪g x, y - x⟫_ℝ = -⟪g x, x - y⟫_ℝ := by rw [← inner_neg_right, neg_sub]
  rw [inner_sub_left]
  linarith

/-- **Lipschitz continuity of `decoupledGrad` in its first argument**. -/
theorem norm_decoupledGrad_sub_left_le {D : E → Measure Z} {L : ℝ} {g : E → Z → E} {θ₂ : E}
    [IsProbabilityMeasure (D θ₂)] {θ₁ θ₁' : E}
    (hg : ∀ z : Z, ‖g θ₁ z - g θ₁' z‖ ≤ L * ‖θ₁ - θ₁'‖)
    (h₁ : Integrable (g θ₁) (D θ₂)) (h₁' : Integrable (g θ₁') (D θ₂)) :
    ‖decoupledGrad D g θ₁ θ₂ - decoupledGrad D g θ₁' θ₂‖ ≤ L * ‖θ₁ - θ₁'‖ :=
  norm_integral_sub_integral_le_of_pointwise hg h₁ h₁'

/-- **Distribution-shift Lipschitz sensitivity of `decoupledGrad` in its second argument**: under
`ε`-sensitivity of `D` and `L`-Lipschitz dependence of `g θ` on `z`,
`‖decoupledGrad D g θ θ₂ - decoupledGrad D g θ θ₂'‖ ≤ L * ε * ‖θ₂ - θ₂'‖`. -/
theorem norm_decoupledGrad_sub_right_le [PseudoMetricSpace Z] {D : E → Measure Z} {ε L : ℝ}
    (hD : IsEpsilonSensitive D ε) (hL : 0 ≤ L) {g : E → Z → E} {θ θ₂ θ₂' : E}
    (hg : ∀ z₁ z₂ : Z, ‖g θ z₁ - g θ z₂‖ ≤ L * dist z₁ z₂)
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    (h₂ : Integrable (g θ) (D θ₂)) (h₂' : Integrable (g θ) (D θ₂')) :
    ‖decoupledGrad D g θ θ₂ - decoupledGrad D g θ θ₂'‖ ≤ L * ε * ‖θ₂ - θ₂'‖ := by
  simpa only [decoupledGrad_apply, dist_eq_norm] using
    norm_integral_grad_sub_le_of_isEpsilonSensitive hD hL hg hd h₂ h₂'

/-- **First-order optimality characterization of `IsPerformativeStable`**: when the frozen
objective `θ ↦ decoupledRisk D ℓ θ θ_ps` is convex (`0 ≤ μ`-strongly convex) and has Fréchet
gradient `decoupledGrad D g θ_ps θ_ps` at `θ_ps`, `θ_ps` is performative stable if and only if
`decoupledGrad D g θ_ps θ_ps = 0`. -/
theorem isPerformativeStable_iff_decoupledGrad_eq_zero {D : E → Measure Z} {μ : ℝ}
    {ℓ : E → Z → ℝ} {g : E → Z → E} {θ_ps : E} (hμ : 0 ≤ μ)
    (hconv : StrongConvexOn Set.univ μ (fun θ ↦ decoupledRisk D ℓ θ θ_ps))
    (hfderiv :
      HasFDerivAt (fun θ ↦ decoupledRisk D ℓ θ θ_ps)
        (innerSL ℝ (decoupledGrad D g θ_ps θ_ps)) θ_ps) :
    IsPerformativeStable D ℓ θ_ps ↔ decoupledGrad D g θ_ps θ_ps = 0 := by
  constructor
  · intro hmin
    have hopt := isFirstOrderOptimalOn_of_isMinOn convex_univ (mem_univ θ_ps) hmin hfderiv
    have hle : 0 ≤ ⟪decoupledGrad D g θ_ps θ_ps,
        (θ_ps - decoupledGrad D g θ_ps θ_ps) - θ_ps⟫_ℝ :=
      hopt.2 _ (mem_univ _)
    simp only [sub_sub_cancel_left, inner_neg_right, real_inner_self_eq_norm_sq] at hle
    have hnorm0 : ‖decoupledGrad D g θ_ps θ_ps‖ ^ 2 = 0 :=
      le_antisymm (by linarith) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  · intro hzero
    refine isMinOn_of_isFirstOrderOptimalOn hμ hconv hfderiv ⟨mem_univ _, fun y _ ↦ ?_⟩
    rw [hzero, inner_zero_left]

/-- At any performative stable point `θ_ps`, the decoupled expected gradient vanishes:
`decoupledGrad D g θ_ps θ_ps = 0`. -/
theorem decoupledGrad_eq_zero_of_isPerformativeStable {D : E → Measure Z} {μ : ℝ}
    {ℓ : E → Z → ℝ} {g : E → Z → E} {θ_ps : E} (hμ : 0 ≤ μ)
    (hconv : StrongConvexOn Set.univ μ (fun θ ↦ decoupledRisk D ℓ θ θ_ps))
    (hfderiv :
      HasFDerivAt (fun θ ↦ decoupledRisk D ℓ θ θ_ps)
        (innerSL ℝ (decoupledGrad D g θ_ps θ_ps)) θ_ps)
    (hps : IsPerformativeStable D ℓ θ_ps) :
    decoupledGrad D g θ_ps θ_ps = 0 :=
  (isPerformativeStable_iff_decoupledGrad_eq_zero hμ hconv hfderiv).mp hps

end CalculusBasic

section CalculusComplete

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace Z]

/-- **Differentiation under the integral sign for smooth losses**: if `θ ↦ ℓ θ z` has `L`-Lipschitz
Fréchet gradient `θ ↦ g θ z` for every `z : Z`, `μ` is a probability measure on `Z`, `ℓ θ` is
`μ`-integrable for every `θ : E`, and `g x` is Bochner integrable against `μ`, then
`θ ↦ ∫ z, ℓ θ z ∂μ` has Fréchet derivative `innerSL ℝ (∫ z, g x z ∂μ)` at `x`. -/
theorem hasFDerivAt_integral_of_hasLipschitzGrad {μ : Measure Z} [IsProbabilityMeasure μ]
    {L : ℝ} {ℓ : E → Z → ℝ} {g : E → Z → E}
    (hℓ : ∀ z : Z, TauCeti.HasLipschitzGrad L (fun θ ↦ ℓ θ z) (fun θ ↦ g θ z))
    (hintℓ : ∀ θ : E, Integrable (ℓ θ) μ) {x : E} (hintg : Integrable (g x) μ) :
    HasFDerivAt (fun θ ↦ ∫ z, ℓ θ z ∂μ) (innerSL ℝ (∫ z, g x z ∂μ)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  have hL0 : 0 ≤ L := by
    rcases isEmpty_or_nonempty Z with hZ | ⟨⟨z₀⟩⟩
    · have : μ = 0 := Subsingleton.elim _ _
      exact absurd (IsProbabilityMeasure.ne_zero μ) (by simp [this])
    · exact (hℓ z₀).nonneg
  have hδ : 0 < 2 * c / (L + 1) := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with h hh
  simp only [mem_ball_zero_iff] at hh
  have hint_inner : Integrable (fun z ↦ ⟪g x z, h⟫_ℝ) μ := by
    have hclm : Integrable (fun z ↦ (innerSL ℝ h) (g x z)) μ :=
      (innerSL ℝ h).integrable_comp hintg
    simpa only [innerSL_apply_apply, real_inner_comm] using hclm
  have hcomm : ⟪∫ z, g x z ∂μ, h⟫_ℝ = ∫ z, ⟪g x z, h⟫_ℝ ∂μ := by
    have hclm := (innerSL ℝ h).integral_comp_comm hintg
    simpa only [innerSL_apply_apply, real_inner_comm] using hclm.symm
  have hint_sub : Integrable (fun z ↦ ℓ (x + h) z - ℓ x z) μ :=
    Integrable.sub (hintℓ (x + h)) (hintℓ x)
  have hdiff_eq :
      (∫ z, ℓ (x + h) z ∂μ) - (∫ z, ℓ x z ∂μ) - (innerSL ℝ (∫ z, g x z ∂μ)) h =
        ∫ z, (ℓ (x + h) z - ℓ x z - ⟪g x z, h⟫_ℝ) ∂μ := by
    rw [innerSL_apply_apply, hcomm,
      ← integral_sub (f := fun z ↦ ℓ (x + h) z) (g := fun z ↦ ℓ x z) (hintℓ (x + h)) (hintℓ x),
      ← integral_sub (f := fun z ↦ ℓ (x + h) z - ℓ x z) (g := fun z ↦ ⟪g x z, h⟫_ℝ)
        hint_sub hint_inner]
  rw [hdiff_eq, Real.norm_eq_abs]
  have hpt : ∀ z : Z, |ℓ (x + h) z - ℓ x z - ⟪g x z, h⟫_ℝ| ≤ L / 2 * ‖h‖ ^ 2 := by
    intro z
    simpa only [add_sub_cancel_left] using (hℓ z).abs_sub_sub_inner_le x (x + h)
  have hint_rem : Integrable (fun z ↦ ℓ (x + h) z - ℓ x z - ⟪g x z, h⟫_ℝ) μ :=
    Integrable.sub hint_sub hint_inner
  have hquad : |∫ z, (ℓ (x + h) z - ℓ x z - ⟪g x z, h⟫_ℝ) ∂μ| ≤ L / 2 * ‖h‖ ^ 2 := by
    calc
      |∫ z, (ℓ (x + h) z - ℓ x z - ⟪g x z, h⟫_ℝ) ∂μ|
          ≤ ∫ z, |ℓ (x + h) z - ℓ x z - ⟪g x z, h⟫_ℝ| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _z, (L / 2 * ‖h‖ ^ 2) ∂μ :=
          integral_mono hint_rem.abs (integrable_const _) hpt
      _ = L / 2 * ‖h‖ ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  have hle_h : L / 2 * ‖h‖ ≤ c := by
    have h1 : (L + 1) * ‖h‖ ≤ 2 * c := by
      have := mul_lt_mul_of_pos_left hh (by positivity : (0 : ℝ) < L + 1)
      have hcancel : (L + 1) * (2 * c / (L + 1)) = 2 * c :=
        mul_div_cancel₀ (2 * c) (by positivity)
      linarith
    nlinarith [norm_nonneg h]
  calc
    |∫ z, (ℓ (x + h) z - ℓ x z - ⟪g x z, h⟫_ℝ) ∂μ|
        ≤ (L / 2 * ‖h‖) * ‖h‖ := by
          have hring : L / 2 * ‖h‖ ^ 2 = (L / 2 * ‖h‖) * ‖h‖ := by ring
          linarith
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hle_h (norm_nonneg h)

/-- **Smoothness of decoupled expected risk**: for fixed `θ₂ : E`, if `D θ₂` is a probability
measure, each `ℓ · z` has `L`-Lipschitz Fréchet gradient `g · z`, and `ℓ θ` and `g θ` are
integrable against `D θ₂` for every `θ : E`, then `θ ↦ decoupledRisk D ℓ θ θ₂` has `L`-Lipschitz
Fréchet gradient `θ ↦ decoupledGrad D g θ θ₂`. -/
theorem hasLipschitzGrad_decoupledRisk {D : E → Measure Z} {L : ℝ} {ℓ : E → Z → ℝ}
    {g : E → Z → E} {θ₂ : E} [IsProbabilityMeasure (D θ₂)]
    (hL : 0 ≤ L)
    (hℓ : ∀ z : Z, TauCeti.HasLipschitzGrad L (fun θ ↦ ℓ θ z) (fun θ ↦ g θ z))
    (hintℓ : ∀ θ : E, Integrable (ℓ θ) (D θ₂))
    (hintg : ∀ θ : E, Integrable (g θ) (D θ₂)) :
    TauCeti.HasLipschitzGrad L (fun θ ↦ decoupledRisk D ℓ θ θ₂)
      (fun θ ↦ decoupledGrad D g θ θ₂) := by
  refine ⟨hL, fun θ ↦ hasFDerivAt_integral_of_hasLipschitzGrad hℓ hintℓ (hintg θ), fun x y ↦ ?_⟩
  exact norm_integral_sub_integral_le_of_pointwise (fun z ↦ (hℓ z).lipschitz x y)
    (hintg x) (hintg y)

/-- **Strong monotonicity of `decoupledGrad` in its first argument**: if `D θ₂` is a probability
measure and each `ℓ · z` is `μ`-strongly convex on `Set.univ` with integrable Fréchet gradient
`g · z`, then `μ * ‖θ₁ - θ₁'‖ ^ 2 ≤ ⟪decoupledGrad D g θ₁ θ₂ - decoupledGrad D g θ₁' θ₂,
θ₁ - θ₁'⟫_ℝ`. -/
theorem strong_monotone_decoupledGrad {D : E → Measure Z} {μ : ℝ} {ℓ : E → Z → ℝ}
    {g : E → Z → E} {θ₂ : E} [IsProbabilityMeasure (D θ₂)]
    (hconv : ∀ z : Z, StrongConvexOn Set.univ μ (fun θ ↦ ℓ θ z))
    (hgrad : ∀ θ z, HasFDerivAt (fun θ' ↦ ℓ θ' z) (innerSL ℝ (g θ z)) θ)
    {θ₁ θ₁' : E} (h₁ : Integrable (g θ₁) (D θ₂)) (h₁' : Integrable (g θ₁') (D θ₂)) :
    μ * ‖θ₁ - θ₁'‖ ^ 2 ≤
      ⟪decoupledGrad D g θ₁ θ₂ - decoupledGrad D g θ₁' θ₂, θ₁ - θ₁'⟫_ℝ := by
  have hpt : ∀ z : Z, μ * ‖θ₁ - θ₁'‖ ^ 2 ≤ ⟪g θ₁ z - g θ₁' z, θ₁ - θ₁'⟫_ℝ := fun z ↦
    strong_monotone_of_strongConvexOn (g := fun θ ↦ g θ z) (hconv z) (hgrad θ₁ z) (hgrad θ₁' z)
  have hint_sub : Integrable (fun z ↦ g θ₁ z - g θ₁' z) (D θ₂) := Integrable.sub h₁ h₁'
  have hint_inner : Integrable (fun z ↦ ⟪g θ₁ z - g θ₁' z, θ₁ - θ₁'⟫_ℝ) (D θ₂) := by
    have := (innerSL ℝ (θ₁ - θ₁')).integrable_comp hint_sub
    simpa only [innerSL_apply_apply, real_inner_comm] using this
  have hcomm :
      ⟪decoupledGrad D g θ₁ θ₂ - decoupledGrad D g θ₁' θ₂, θ₁ - θ₁'⟫_ℝ =
        ∫ z, ⟪g θ₁ z - g θ₁' z, θ₁ - θ₁'⟫_ℝ ∂(D θ₂) := by
    rw [decoupledGrad_apply, decoupledGrad_apply,
      ← integral_sub (f := fun z ↦ g θ₁ z) (g := fun z ↦ g θ₁' z) h₁ h₁']
    have := (innerSL ℝ (θ₁ - θ₁')).integral_comp_comm hint_sub
    simpa only [innerSL_apply_apply, real_inner_comm] using this.symm
  rw [hcomm]
  calc
    μ * ‖θ₁ - θ₁'‖ ^ 2 = ∫ _z, (μ * ‖θ₁ - θ₁'‖ ^ 2) ∂(D θ₂) := by
      rw [integral_const, probReal_univ, one_smul]
    _ ≤ ∫ z, ⟪g θ₁ z - g θ₁' z, θ₁ - θ₁'⟫_ℝ ∂(D θ₂) :=
      integral_mono (integrable_const _) hint_inner hpt

end CalculusComplete

/-! ### 3. Global minimizers on Hilbert spaces and repeated risk minimization contraction -/

section RepeatedRiskDef

variable {E Z : Type*} [Zero E] [MeasurableSpace Z]

/-- **Repeated risk minimization operator** `G(θ) = argmin_{θ'} f(θ', θ)`, returning the global
minimizer of `θ' ↦ decoupledRisk D ℓ θ' θ` on `Set.univ` when one exists (and `0` otherwise). -/
def repeatedRiskMap (D : E → Measure Z) (ℓ : E → Z → ℝ) (θ : E) : E :=
  @dite E (∃ x : E, IsMinOn (fun θ' ↦ decoupledRisk D ℓ θ' θ) Set.univ x)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Unapplied definitional characterization of `Performative.repeatedRiskMap`. -/
theorem repeatedRiskMap_def (D : E → Measure Z) (ℓ : E → Z → ℝ) (θ : E) :
    repeatedRiskMap D ℓ θ =
      @dite E (∃ x : E, IsMinOn (fun θ' ↦ decoupledRisk D ℓ θ' θ) Set.univ x)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := by
  rfl

end RepeatedRiskDef

section Contraction

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace Z]

/-- **Existence and uniqueness of the unconstrained global minimizer** of a `μ`-strongly convex
(`0 < μ`), `L`-smooth functional on an arbitrary complete real inner product space `E` (without
finite-dimensionality assumptions). -/
theorem existsUnique_isMinOn_univ_of_strongConvexOn_hasLipschitzGrad {μ L : ℝ} {f : E → ℝ}
    {g : E → E} (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) :
    ∃! xStar : E, IsMinOn f Set.univ xStar := by
  have hL : 0 ≤ L := hsmooth.nonneg
  let η : ℝ := μ / (L ^ 2 + 2 * μ ^ 2)
  have hdenom : 0 < L ^ 2 + 2 * μ ^ 2 := by positivity
  have hη_pos : 0 < η := div_pos hμ hdenom
  let q : ℝ := L ^ 2 * (L ^ 2 + 3 * μ ^ 2) / (L ^ 2 + 2 * μ ^ 2) ^ 2
  have hq_nonneg : 0 ≤ q := by positivity
  have hq_lt_one : q < 1 := by
    have hdiff :
        (L ^ 2 + 2 * μ ^ 2) ^ 2 - L ^ 2 * (L ^ 2 + 3 * μ ^ 2) =
          μ ^ 2 * (L ^ 2 + 4 * μ ^ 2) := by ring
    have hnum_lt : L ^ 2 * (L ^ 2 + 3 * μ ^ 2) < (L ^ 2 + 2 * μ ^ 2) ^ 2 := by
      have : 0 < μ ^ 2 * (L ^ 2 + 4 * μ ^ 2) := by positivity
      linarith
    exact (div_lt_one (sq_pos_of_pos hdenom)).mpr hnum_lt
  let K : ℝ≥0 := ⟨Real.sqrt q, Real.sqrt_nonneg q⟩
  have hK_lt_one : K < 1 := by
    change Real.sqrt q < 1
    calc
      Real.sqrt q < Real.sqrt 1 := Real.sqrt_lt_sqrt hq_nonneg hq_lt_one
      _ = 1 := Real.sqrt_one
  let T : E → E := fun x ↦ x - η • g x
  have hlip : LipschitzWith K T := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [dist_eq_norm, T]
    have hrew : (x - η • g x) - (y - η • g y) = (x - y) - η • (g x - g y) := by
      rw [smul_sub]
      abel
    rw [hrew]
    have hmono : μ * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫_ℝ :=
      strong_monotone_of_strongConvexOn hconv (hsmooth.hasFDerivAt x) (hsmooth.hasFDerivAt y)
    have hglip : ‖g x - g y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2 := by
      have h1 := hsmooth.lipschitz x y
      nlinarith [norm_nonneg (g x - g y), norm_nonneg (x - y)]
    have hexp :
        ‖(x - y) - η • (g x - g y)‖ ^ 2 =
          ‖x - y‖ ^ 2 - 2 * η * ⟪x - y, g x - g y⟫_ℝ + η ^ 2 * ‖g x - g y‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη_pos.le, inner_smul_right]
      ring
    have hinner_symm : ⟪x - y, g x - g y⟫_ℝ = ⟪g x - g y, x - y⟫_ℝ := real_inner_comm _ _
    have hcoeff : 1 - 2 * η * μ + η ^ 2 * L ^ 2 = q := by
      dsimp only [η, q]
      field_simp [hdenom.ne']
      ring
    have hsq_le : ‖(x - y) - η • (g x - g y)‖ ^ 2 ≤ q * ‖x - y‖ ^ 2 := by
      rw [hexp, hinner_symm]
      calc
        ‖x - y‖ ^ 2 - 2 * η * ⟪g x - g y, x - y⟫_ℝ + η ^ 2 * ‖g x - g y‖ ^ 2
            ≤ ‖x - y‖ ^ 2 - 2 * η * (μ * ‖x - y‖ ^ 2) + η ^ 2 * (L ^ 2 * ‖x - y‖ ^ 2) := by
              nlinarith [hη_pos]
        _ = (1 - 2 * η * μ + η ^ 2 * L ^ 2) * ‖x - y‖ ^ 2 := by ring
        _ = q * ‖x - y‖ ^ 2 := by rw [hcoeff]
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hq_nonneg,
      Real.sqrt_sq (norm_nonneg _)] at hsqrt
    exact hsqrt
  have hcontr : ContractingWith K T := ⟨hK_lt_one, hlip⟩
  obtain ⟨xStar, hfix, _, _⟩ := hcontr.exists_fixedPoint (0 : E) (edist_ne_top (0 : E) (T 0))
  have hg0 : g xStar = 0 := by
    have hsub : xStar - η • g xStar = xStar := hfix
    have hsmul : η • g xStar = 0 := by
      have := congrArg (fun v ↦ xStar - v) hsub
      simpa using this
    exact (smul_eq_zero.mp hsmul).resolve_left hη_pos.ne'
  have hmin : IsMinOn f Set.univ xStar := by
    refine isMinOn_of_isFirstOrderOptimalOn hμ.le hconv (hsmooth.hasFDerivAt xStar)
      ⟨mem_univ _, fun y _ ↦ ?_⟩
    rw [hg0, inner_zero_left]
  exact ⟨xStar, hmin, fun y hy ↦
    eq_of_isMinOn_of_strongConvexOn hμ hconv (mem_univ y) (mem_univ xStar) hy hmin⟩

/-- Under strong convexity and smoothness of the sample loss, `repeatedRiskMap D ℓ θ` minimizes
`θ' ↦ decoupledRisk D ℓ θ' θ` over `Set.univ`. -/
theorem isMinOn_repeatedRiskMap {D : E → Measure Z} {μ L : ℝ} {ℓ : E → Z → ℝ} {g : E → Z → E}
    {θ : E} [IsProbabilityMeasure (D θ)] (hμ : 0 < μ) (hL : 0 ≤ L)
    (hconv : ∀ z : Z, StrongConvexOn Set.univ μ (fun θ' ↦ ℓ θ' z))
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad L (fun θ' ↦ ℓ θ' z) (fun θ' ↦ g θ' z))
    (hintℓ : ∀ θ' : E, Integrable (ℓ θ') (D θ))
    (hintg : ∀ θ' : E, Integrable (g θ') (D θ)) :
    IsMinOn (fun θ' ↦ decoupledRisk D ℓ θ' θ) Set.univ (repeatedRiskMap D ℓ θ) := by
  have hsc : StrongConvexOn Set.univ μ (fun θ' ↦ decoupledRisk D ℓ θ' θ) :=
    strongConvexOn_integral convex_univ hconv (fun x _ ↦ hintℓ x)
  have hsm :
      TauCeti.HasLipschitzGrad L (fun θ' ↦ decoupledRisk D ℓ θ' θ)
        (fun θ' ↦ decoupledGrad D g θ' θ) :=
    hasLipschitzGrad_decoupledRisk hL hsmooth hintℓ hintg
  obtain ⟨xStar, hxStar, _⟩ :=
    existsUnique_isMinOn_univ_of_strongConvexOn_hasLipschitzGrad hμ hsc hsm
  have hex : ∃ x : E, IsMinOn (fun θ' ↦ decoupledRisk D ℓ θ' θ) Set.univ x := ⟨xStar, hxStar⟩
  rw [repeatedRiskMap_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec

/-- First-order stationarity of `repeatedRiskMap D ℓ θ`:
`decoupledGrad D g (repeatedRiskMap D ℓ θ) θ = 0`. -/
theorem decoupledGrad_repeatedRiskMap_eq_zero {D : E → Measure Z} {μ L : ℝ} {ℓ : E → Z → ℝ}
    {g : E → Z → E} {θ : E} [IsProbabilityMeasure (D θ)] (hμ : 0 < μ) (hL : 0 ≤ L)
    (hconv : ∀ z : Z, StrongConvexOn Set.univ μ (fun θ' ↦ ℓ θ' z))
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad L (fun θ' ↦ ℓ θ' z) (fun θ' ↦ g θ' z))
    (hintℓ : ∀ θ' : E, Integrable (ℓ θ') (D θ))
    (hintg : ∀ θ' : E, Integrable (g θ') (D θ)) :
    decoupledGrad D g (repeatedRiskMap D ℓ θ) θ = 0 := by
  have hsm :
      TauCeti.HasLipschitzGrad L (fun θ' ↦ decoupledRisk D ℓ θ' θ)
        (fun θ' ↦ decoupledGrad D g θ' θ) :=
    hasLipschitzGrad_decoupledRisk hL hsmooth hintℓ hintg
  exact hsm.grad_eq_zero_of_isMin (isMinOn_repeatedRiskMap hμ hL hconv hsmooth hintℓ hintg)

/-- Under strong convexity and smoothness, `θ` is performative stable if and only if it is a fixed
point of `repeatedRiskMap D ℓ`. -/
theorem isPerformativeStable_iff_repeatedRiskMap_eq {D : E → Measure Z} {μ L : ℝ}
    {ℓ : E → Z → ℝ} {g : E → Z → E} {θ : E} [IsProbabilityMeasure (D θ)]
    (hμ : 0 < μ) (hL : 0 ≤ L)
    (hconv : ∀ z : Z, StrongConvexOn Set.univ μ (fun θ' ↦ ℓ θ' z))
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad L (fun θ' ↦ ℓ θ' z) (fun θ' ↦ g θ' z))
    (hintℓ : ∀ θ' : E, Integrable (ℓ θ') (D θ))
    (hintg : ∀ θ' : E, Integrable (g θ') (D θ)) :
    IsPerformativeStable D ℓ θ ↔ repeatedRiskMap D ℓ θ = θ := by
  have hsc : StrongConvexOn Set.univ μ (fun θ' ↦ decoupledRisk D ℓ θ' θ) :=
    strongConvexOn_integral convex_univ hconv (fun x _ ↦ hintℓ x)
  have hmin_rrm := isMinOn_repeatedRiskMap hμ hL hconv hsmooth hintℓ hintg
  constructor
  · intro hps
    exact eq_of_isMinOn_of_strongConvexOn hμ hsc (mem_univ _) (mem_univ _) hmin_rrm hps
  · intro hfix
    simpa only [isPerformativeStable_iff, hfix] using hmin_rrm

/-- **Pointwise sensitivity of `repeatedRiskMap`**: under `ε`-sensitivity of `D`, `μ`-strong
convexity of `ℓ · z`, and `L`-Lipschitz dependence of `g` on both arguments,
`‖repeatedRiskMap D ℓ θ₁ - repeatedRiskMap D ℓ θ₂‖ ≤ (L * ε / μ) * ‖θ₁ - θ₂‖`. -/
theorem norm_repeatedRiskMap_sub_le [PseudoMetricSpace Z] {D : E → Measure Z} {ε μ L : ℝ}
    {ℓ : E → Z → ℝ} {g : E → Z → E} [∀ θ, IsProbabilityMeasure (D θ)]
    (hμ : 0 < μ) (hL : 0 ≤ L) (hD : IsEpsilonSensitive D ε)
    (hconv : ∀ z : Z, StrongConvexOn Set.univ μ (fun θ' ↦ ℓ θ' z))
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad L (fun θ' ↦ ℓ θ' z) (fun θ' ↦ g θ' z))
    (hg_z : ∀ θ' : E, ∀ z₁ z₂ : Z, ‖g θ' z₁ - g θ' z₂‖ ≤ L * dist z₁ z₂)
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    (hintℓ : ∀ θ' θ : E, Integrable (ℓ θ') (D θ))
    (hintg : ∀ θ' θ : E, Integrable (g θ') (D θ)) (θ₁ θ₂ : E) :
    ‖repeatedRiskMap D ℓ θ₁ - repeatedRiskMap D ℓ θ₂‖ ≤ (L * ε / μ) * ‖θ₁ - θ₂‖ := by
  have hsm₁ := hasLipschitzGrad_decoupledRisk hL hsmooth (fun θ' ↦ hintℓ θ' θ₁)
    (fun θ' ↦ hintg θ' θ₁)
  have hsm₂ := hasLipschitzGrad_decoupledRisk hL hsmooth (fun θ' ↦ hintℓ θ' θ₂)
    (fun θ' ↦ hintg θ' θ₂)
  simpa only [dist_eq_norm] using
    norm_sub_le_of_isMinOn_expected_loss convex_univ hμ hL hD hconv
      (fun x _ ↦ hintℓ x θ₁) (hg_z (repeatedRiskMap D ℓ θ₂)) hd
      (hintg (repeatedRiskMap D ℓ θ₂) θ₁) (hintg (repeatedRiskMap D ℓ θ₂) θ₂)
      (mem_univ _) (mem_univ _)
      (isMinOn_repeatedRiskMap hμ hL hconv hsmooth (fun θ' ↦ hintℓ θ' θ₁) (fun θ' ↦ hintg θ' θ₁))
      (isMinOn_repeatedRiskMap hμ hL hconv hsmooth (fun θ' ↦ hintℓ θ' θ₂) (fun θ' ↦ hintg θ' θ₂))
      (hsm₁.hasFDerivAt _) (hsm₁.hasFDerivAt _) (hsm₂.hasFDerivAt _)

/-- **`(L * ε / μ)`-Lipschitz continuity of `repeatedRiskMap`**. -/
theorem lipschitzWith_repeatedRiskMap [PseudoMetricSpace Z] {D : E → Measure Z} {ε μ L : ℝ}
    {ℓ : E → Z → ℝ} {g : E → Z → E} [∀ θ, IsProbabilityMeasure (D θ)]
    (hμ : 0 < μ) (hL : 0 ≤ L) (hD : IsEpsilonSensitive D ε)
    (hconv : ∀ z : Z, StrongConvexOn Set.univ μ (fun θ' ↦ ℓ θ' z))
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad L (fun θ' ↦ ℓ θ' z) (fun θ' ↦ g θ' z))
    (hg_z : ∀ θ' : E, ∀ z₁ z₂ : Z, ‖g θ' z₁ - g θ' z₂‖ ≤ L * dist z₁ z₂)
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    (hintℓ : ∀ θ' θ : E, Integrable (ℓ θ') (D θ))
    (hintg : ∀ θ' θ : E, Integrable (g θ') (D θ)) :
    LipschitzWith ⟨L * ε / μ, div_nonneg (mul_nonneg hL hD.nonneg) hμ.le⟩
      (repeatedRiskMap D ℓ) := by
  refine LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ ?_
  change dist (repeatedRiskMap D ℓ θ₁) (repeatedRiskMap D ℓ θ₂) ≤ (L * ε / μ) * dist θ₁ θ₂
  simpa only [dist_eq_norm] using
    norm_repeatedRiskMap_sub_le hμ hL hD hconv hsmooth hg_z hd hintℓ hintg θ₁ θ₂

/-- **Perdomo–Zrnic–Mendler-Dünner–Hardt Performative Stability Theorem**: if `D` is `ε`-sensitive,
each `ℓ · z` is `μ`-strongly convex (`0 < μ`) with `L`-Lipschitz gradient `g` in both `(θ, z)`, and
`ε * L < μ`, then there exists a unique performative stable point `θ_ps : E`. -/
theorem existsUnique_isPerformativeStable [PseudoMetricSpace Z] {D : E → Measure Z} {ε μ L : ℝ}
    {ℓ : E → Z → ℝ} {g : E → Z → E} [∀ θ, IsProbabilityMeasure (D θ)]
    (hμ : 0 < μ) (hL : 0 ≤ L) (hD : IsEpsilonSensitive D ε) (hstab : ε * L < μ)
    (hconv : ∀ z : Z, StrongConvexOn Set.univ μ (fun θ' ↦ ℓ θ' z))
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad L (fun θ' ↦ ℓ θ' z) (fun θ' ↦ g θ' z))
    (hg_z : ∀ θ' : E, ∀ z₁ z₂ : Z, ‖g θ' z₁ - g θ' z₂‖ ≤ L * dist z₁ z₂)
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    (hintℓ : ∀ θ' θ : E, Integrable (ℓ θ') (D θ))
    (hintg : ∀ θ' θ : E, Integrable (g θ') (D θ)) :
    ∃! θ_ps : E, IsPerformativeStable D ℓ θ_ps := by
  let K : ℝ≥0 := ⟨L * ε / μ, div_nonneg (mul_nonneg hL hD.nonneg) hμ.le⟩
  have hK : K < 1 := by
    change L * ε / μ < 1
    rw [div_lt_one hμ]
    linarith
  have hcontr : ContractingWith K (repeatedRiskMap D ℓ) :=
    ⟨hK, lipschitzWith_repeatedRiskMap hμ hL hD hconv hsmooth hg_z hd hintℓ hintg⟩
  have : Nonempty E := ⟨0⟩
  let θ_ps : E := ContractingWith.fixedPoint (repeatedRiskMap D ℓ) hcontr
  have hfix : repeatedRiskMap D ℓ θ_ps = θ_ps := hcontr.fixedPoint_isFixedPt
  refine ⟨θ_ps,
    (isPerformativeStable_iff_repeatedRiskMap_eq hμ hL hconv hsmooth
      (fun θ' ↦ hintℓ θ' θ_ps) (fun θ' ↦ hintg θ' θ_ps)).mpr hfix,
    fun y hy ↦ ?_⟩
  have hy_fix : repeatedRiskMap D ℓ y = y :=
    (isPerformativeStable_iff_repeatedRiskMap_eq hμ hL hconv hsmooth
      (fun θ' ↦ hintℓ θ' y) (fun θ' ↦ hintg θ' y)).mp hy
  exact hcontr.fixedPoint_unique hy_fix

/-- Ratio-form specialization `ε < μ / L` (for `0 < L`) of `existsUnique_isPerformativeStable`. -/
theorem existsUnique_isPerformativeStable_of_lt_div [PseudoMetricSpace Z] {D : E → Measure Z}
    {ε μ L : ℝ} {ℓ : E → Z → ℝ} {g : E → Z → E} [∀ θ, IsProbabilityMeasure (D θ)]
    (hμ : 0 < μ) (hL : 0 < L) (hD : IsEpsilonSensitive D ε) (hstab : ε < μ / L)
    (hconv : ∀ z : Z, StrongConvexOn Set.univ μ (fun θ' ↦ ℓ θ' z))
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad L (fun θ' ↦ ℓ θ' z) (fun θ' ↦ g θ' z))
    (hg_z : ∀ θ' : E, ∀ z₁ z₂ : Z, ‖g θ' z₁ - g θ' z₂‖ ≤ L * dist z₁ z₂)
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    (hintℓ : ∀ θ' θ : E, Integrable (ℓ θ') (D θ))
    (hintg : ∀ θ' θ : E, Integrable (g θ') (D θ)) :
    ∃! θ_ps : E, IsPerformativeStable D ℓ θ_ps :=
  existsUnique_isPerformativeStable hμ hL.le hD ((lt_div_iff₀ hL).mp hstab) hconv hsmooth hg_z hd
    hintℓ hintg

end Contraction

/-! ### 4. Concrete closed-form and critical-threshold sharpness witnesses -/

section Witnesses

/-- **Closed-form performative stable point** for 1D quadratic location estimation
`ℓ(θ, z) = (θ - z) ^ 2 / 2` under shifted Dirac law `D(θ) = δ_{z₀ + ε θ}` when `ε ≠ 1`: the unique
performative stable point is `z₀ / (1 - ε)`. -/
theorem isPerformativeStable_quadratic_dirac (z₀ ε : ℝ) (hε : ε ≠ 1) :
    IsPerformativeStable (fun θ : ℝ ↦ Measure.dirac (z₀ + ε * θ))
      (fun θ z : ℝ ↦ (θ - z) ^ 2 / 2) (z₀ / (1 - ε)) ∧
    ∀ y : ℝ,
      IsPerformativeStable (fun θ : ℝ ↦ Measure.dirac (z₀ + ε * θ))
        (fun θ z : ℝ ↦ (θ - z) ^ 2 / 2) y → y = z₀ / (1 - ε) := by
  have h1 : 1 - ε ≠ 0 := sub_ne_zero.mpr hε.symm
  constructor
  · rw [isPerformativeStable_iff, isMinOn_iff]
    intro θ _
    simp only [decoupledRisk_apply, integral_dirac]
    have hzero : z₀ / (1 - ε) - (z₀ + ε * (z₀ / (1 - ε))) = 0 := by
      field_simp [h1]
      ring
    rw [hzero]
    have hnn : 0 ≤ (θ - (z₀ + ε * (z₀ / (1 - ε)))) ^ 2 / 2 :=
      div_nonneg (sq_nonneg _) (by norm_num)
    linarith
  · intro y hy
    rw [isPerformativeStable_iff, isMinOn_iff] at hy
    have hle := hy (z₀ + ε * y) (mem_univ _)
    simp only [decoupledRisk_apply, integral_dirac, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div] at hle
    have hsq : (y - (z₀ + ε * y)) ^ 2 ≤ 0 := by linarith
    have heq0 : y - (z₀ + ε * y) = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    have hlin : y * (1 - ε) = z₀ := by linarith
    exact eq_div_of_mul_eq h1 hlin

/-- **Critical-threshold sharpness at `ε * L = μ`**: for `μ = L = ε = 1` with quadratic loss
`ℓ(θ, z) = (θ - z) ^ 2 / 2` and `1`-sensitive shifted Dirac law `D(θ) = δ_{θ + 1}`, all
regularity hypotheses hold (`StrongConvexOn Set.univ 1`, `HasLipschitzGrad 1`, and
`IsEpsilonSensitive D 1`), yet no performative stable point exists. -/
theorem not_exists_isPerformativeStable_critical :
    IsEpsilonSensitive (fun θ : ℝ ↦ Measure.dirac (θ + 1)) 1 ∧
      ¬ ∃ θ_ps : ℝ,
        IsPerformativeStable (fun θ : ℝ ↦ Measure.dirac (θ + 1))
          (fun θ z : ℝ ↦ (θ - z) ^ 2 / 2) θ_ps := by
  refine ⟨?_, ?_⟩
  · have hlip : LipschitzWith 1 (fun θ : ℝ ↦ θ + (1 : ℝ)) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      simp [dist_eq_norm]
    have hsens := isEpsilonSensitive_dirac_of_lipschitzWith hlip
    simpa only [NNReal.coe_one] using hsens
  · rintro ⟨θ_ps, hps⟩
    rw [isPerformativeStable_iff, isMinOn_iff] at hps
    have hle := hps (θ_ps + 1) (mem_univ _)
    simp only [decoupledRisk_apply, integral_dirac] at hle
    linarith

end Witnesses

end Performative
end
