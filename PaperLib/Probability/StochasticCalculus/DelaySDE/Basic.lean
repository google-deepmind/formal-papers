module

public import PaperLib.Probability.StochasticCalculus.DelayPath
public import PaperLib.Probability.StochasticCalculus.MultiIto
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# Globally Lipschitz Multidimensional Delay SDE Definitions

This module introduces coefficient regularity predicates and strong continuous solution predicates
for multidimensional stochastic differential delay equations (SDDEs) in `EuclideanSpace ℝ d`
driven by a finite family of independent continuous filtered Brownian motions
`B : κ → ℝ≥0 → Ω → ℝ` with measurable delay `τf : ℝ≥0 → ℝ` and continuous initial history
`ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ d)`:

1. `ProbabilityTheory.IsMultiLipschitzDelaySDECoeff` and joint continuity of drift and diffusion.
2. `ProbabilityTheory.IsMultiLipschitzBoundDelaySDECoeff` (global Lipschitz plus uniform bound).
3. `ProbabilityTheory.IsMultiBrownianDelaySDESolution` and its component projections.

## Main declarations

* `ProbabilityTheory.IsMultiLipschitzDelaySDECoeff`,
  `ProbabilityTheory.isMultiLipschitzDelaySDECoeff_iff`,
  `ProbabilityTheory.IsMultiLipschitzDelaySDECoeff.continuous_drift`,
  `ProbabilityTheory.IsMultiLipschitzDelaySDECoeff.continuous_diffusion`
* `ProbabilityTheory.IsMultiLipschitzBoundDelaySDECoeff`,
  `ProbabilityTheory.isMultiLipschitzBoundDelaySDECoeff_iff`,
  `ProbabilityTheory.IsMultiLipschitzBoundDelaySDECoeff.isMultiLipschitzDelaySDECoeff`
* `ProbabilityTheory.IsMultiBrownianDelaySDESolution`,
  `ProbabilityTheory.isMultiBrownianDelaySDESolution_iff`,
  `ProbabilityTheory.IsMultiBrownianDelaySDESolution.adapted`,
  `ProbabilityTheory.IsMultiBrownianDelaySDESolution.ae_continuous`,
  `ProbabilityTheory.IsMultiBrownianDelaySDESolution.zero_ae_eq`,
  `ProbabilityTheory.IsMultiBrownianDelaySDESolution.locallyBrownianIntegrable`,
  `ProbabilityTheory.IsMultiBrownianDelaySDESolution.ae_integrableOn`,
  `ProbabilityTheory.IsMultiBrownianDelaySDESolution.ae_eq_decomp`

## References

* Guangqiang Lan, Qi Liu, *Mean square exponential stability of numerical methods for stochastic
  differential delay equations*, arXiv:2306.12116 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Globally Lipschitz Delay SDE Coefficients and Strong Solutions -/

section DelaySDEDefs

section CoeffDefs
variable {d κ : Type*} [Fintype d] [Fintype κ]

/-- Global Lipschitz continuity for multidimensional delay SDE drift and diffusion coefficients
`(b, σ)` with Lipschitz constant `L ≥ 0` in the Euclidean state norm and Hilbert–Schmidt matrix
norm. -/
def IsMultiLipschitzDelaySDECoeff (L : ℝ)
    (b : EuclideanSpace ℝ d → EuclideanSpace ℝ d → EuclideanSpace ℝ d)
    (σ : EuclideanSpace ℝ d → EuclideanSpace ℝ d → κ → EuclideanSpace ℝ d) : Prop :=
  0 ≤ L ∧
    (∀ x y x' y', ‖b x y - b x' y'‖ ≤ L * (‖x - x'‖ + ‖y - y'‖)) ∧
    (∀ x y x' y', ∑ k : κ, ‖σ x y k - σ x' y' k‖ ^ 2 ≤ (L * (‖x - x'‖ + ‖y - y'‖)) ^ 2)

/-- Definitional `↔` characterization of `IsMultiLipschitzDelaySDECoeff`. -/
@[simp, grind =]
theorem isMultiLipschitzDelaySDECoeff_iff {L : ℝ}
    {b : EuclideanSpace ℝ d → EuclideanSpace ℝ d → EuclideanSpace ℝ d}
    {σ : EuclideanSpace ℝ d → EuclideanSpace ℝ d → κ → EuclideanSpace ℝ d} :
    IsMultiLipschitzDelaySDECoeff L b σ ↔
      0 ≤ L ∧
        (∀ x y x' y', ‖b x y - b x' y'‖ ≤ L * (‖x - x'‖ + ‖y - y'‖)) ∧
        (∀ x y x' y',
          ∑ k : κ, ‖σ x y k - σ x' y' k‖ ^ 2 ≤ (L * (‖x - x'‖ + ‖y - y'‖)) ^ 2) :=
  Iff.rfl

private lemma continuous_of_pair_lipschitz {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {L : ℝ} (hL : 0 ≤ L) {φ : E → E → F}
    (hφ : ∀ x y x' y', ‖φ x y - φ x' y'‖ ≤ L * (‖x - x'‖ + ‖y - y'‖)) :
    Continuous (fun p : E × E ↦ φ p.1 p.2) := by
  refine Metric.continuous_iff.mpr fun ⟨x, y⟩ ε hε ↦ ?_
  have hLpos : (0 : ℝ) < L + 1 := by linarith
  refine ⟨ε / (2 * (L + 1)), div_pos hε (by linarith), fun ⟨x', y'⟩ hlt ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hlt
  dsimp only at hlt
  have hsum : dist x' x + dist y' y < 2 * (ε / (2 * (L + 1))) := by linarith [hlt.1, hlt.2]
  calc dist (φ x' y') (φ x y) = ‖φ x' y' - φ x y‖ := dist_eq_norm _ _
    _ ≤ L * (‖x' - x‖ + ‖y' - y‖) := hφ x' y' x y
    _ = L * (dist x' x + dist y' y) := by simp only [dist_eq_norm]
    _ ≤ (L + 1) * (dist x' x + dist y' y) :=
        mul_le_mul_of_nonneg_right (by linarith) (add_nonneg dist_nonneg dist_nonneg)
    _ < (L + 1) * (2 * (ε / (2 * (L + 1)))) := mul_lt_mul_of_pos_left hsum hLpos
    _ = ε := by have : L + 1 ≠ 0 := hLpos.ne'; field_simp

/-- Global Lipschitz continuity implies joint continuity of `b`. -/
theorem IsMultiLipschitzDelaySDECoeff.continuous_drift {L : ℝ}
    {b : EuclideanSpace ℝ d → EuclideanSpace ℝ d → EuclideanSpace ℝ d}
    {σ : EuclideanSpace ℝ d → EuclideanSpace ℝ d → κ → EuclideanSpace ℝ d}
    (h : IsMultiLipschitzDelaySDECoeff L b σ) :
    Continuous (fun p : EuclideanSpace ℝ d × EuclideanSpace ℝ d ↦ b p.1 p.2) :=
  continuous_of_pair_lipschitz h.1 h.2.1

/-- Global Lipschitz continuity implies joint continuity of each diffusion column `σ · · k`. -/
theorem IsMultiLipschitzDelaySDECoeff.continuous_diffusion {L : ℝ}
    {b : EuclideanSpace ℝ d → EuclideanSpace ℝ d → EuclideanSpace ℝ d}
    {σ : EuclideanSpace ℝ d → EuclideanSpace ℝ d → κ → EuclideanSpace ℝ d}
    (h : IsMultiLipschitzDelaySDECoeff L b σ) (k : κ) :
    Continuous (fun p : EuclideanSpace ℝ d × EuclideanSpace ℝ d ↦ σ p.1 p.2 k) := by
  refine continuous_of_pair_lipschitz (E := EuclideanSpace ℝ d) (F := EuclideanSpace ℝ d)
    (φ := fun x y ↦ σ x y k) h.1 fun x y x' y' ↦ ?_
  have hsq : ‖σ x y k - σ x' y' k‖ ^ 2 ≤ (L * (‖x - x'‖ + ‖y - y'‖)) ^ 2 :=
    (Finset.single_le_sum (f := fun j ↦ ‖σ x y j - σ x' y' j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans (h.2.2 x y x' y')
  rw [← abs_of_nonneg (norm_nonneg _),
    ← abs_of_nonneg (mul_nonneg h.1 (add_nonneg (norm_nonneg _) (norm_nonneg _)))]
  exact sq_le_sq.mp hsq

/-- Global Lipschitz continuity (`L ≥ 0`) together with uniform boundedness (`M ≥ 0`) for
multidimensional delay SDE coefficients `(b, σ)`. -/
def IsMultiLipschitzBoundDelaySDECoeff (L M : ℝ)
    (b : EuclideanSpace ℝ d → EuclideanSpace ℝ d → EuclideanSpace ℝ d)
    (σ : EuclideanSpace ℝ d → EuclideanSpace ℝ d → κ → EuclideanSpace ℝ d) : Prop :=
  0 ≤ L ∧ 0 ≤ M ∧
    (∀ x y x' y', ‖b x y - b x' y'‖ ≤ L * (‖x - x'‖ + ‖y - y'‖)) ∧
    (∀ x y x' y', ∑ k : κ, ‖σ x y k - σ x' y' k‖ ^ 2 ≤ (L * (‖x - x'‖ + ‖y - y'‖)) ^ 2) ∧
    (∀ x y, ‖b x y‖ ≤ M) ∧
    (∀ x y, ∑ k : κ, ‖σ x y k‖ ^ 2 ≤ M ^ 2)

/-- Definitional `↔` characterization of `IsMultiLipschitzBoundDelaySDECoeff`. -/
@[simp, grind =]
theorem isMultiLipschitzBoundDelaySDECoeff_iff {L M : ℝ}
    {b : EuclideanSpace ℝ d → EuclideanSpace ℝ d → EuclideanSpace ℝ d}
    {σ : EuclideanSpace ℝ d → EuclideanSpace ℝ d → κ → EuclideanSpace ℝ d} :
    IsMultiLipschitzBoundDelaySDECoeff L M b σ ↔
      0 ≤ L ∧ 0 ≤ M ∧
        (∀ x y x' y', ‖b x y - b x' y'‖ ≤ L * (‖x - x'‖ + ‖y - y'‖)) ∧
        (∀ x y x' y',
          ∑ k : κ, ‖σ x y k - σ x' y' k‖ ^ 2 ≤ (L * (‖x - x'‖ + ‖y - y'‖)) ^ 2) ∧
        (∀ x y, ‖b x y‖ ≤ M) ∧
        (∀ x y, ∑ k : κ, ‖σ x y k‖ ^ 2 ≤ M ^ 2) :=
  Iff.rfl

/-- Extract `IsMultiLipschitzDelaySDECoeff` from `IsMultiLipschitzBoundDelaySDECoeff`. -/
theorem IsMultiLipschitzBoundDelaySDECoeff.isMultiLipschitzDelaySDECoeff {L M : ℝ}
    {b : EuclideanSpace ℝ d → EuclideanSpace ℝ d → EuclideanSpace ℝ d}
    {σ : EuclideanSpace ℝ d → EuclideanSpace ℝ d → κ → EuclideanSpace ℝ d}
    (h : IsMultiLipschitzBoundDelaySDECoeff L M b σ) :
    IsMultiLipschitzDelaySDECoeff L b σ :=
  ⟨h.1, h.2.2.1, h.2.2.2.1⟩

end CoeffDefs

/-- Strong continuous multi-Brownian SDDE solution predicate: `X` is `ℱ`-adapted with `P`-a.s.
continuous sample paths, matches `ξ 0` at `t = 0` `P`-a.s., has locally Brownian-integrable
diffusion columns and locally Lebesgue-integrable drift components, and satisfies the integral
equation `P`-almost surely simultaneously for all `t : ℝ≥0`. -/
def IsMultiBrownianDelaySDESolution {d κ Ω : Type*} [Fintype κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : κ → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    {τ : ℝ≥0} (τf : ℝ≥0 → ℝ) (ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ d))
    (b : EuclideanSpace ℝ d → EuclideanSpace ℝ d → EuclideanSpace ℝ d)
    (σ : EuclideanSpace ℝ d → EuclideanSpace ℝ d → κ → EuclideanSpace ℝ d)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ d) : Prop :=
  Adapted ℱ X ∧
    (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
    (∀ᵐ ω ∂P, X 0 ω = ξ ω (clampDelayTime τ 0)) ∧
    (∀ k j, LocallyBrownianIntegrable ℱ P (fun s ω ↦
      (σ (predictableLeftSample X s ω) (delayPredictableSample τf ξ X s ω) k).ofLp j)) ∧
    (∀ j (T : ℝ≥0), ∀ᵐ ω ∂P, IntegrableOn (fun s ↦
      (b (X s ω) (extendedDelayPath (ξ ω) (fun r ↦ X r ω) ((s : ℝ) - τf s))).ofLp j)
      (Set.Iic T) nnvolume) ∧
    (∀ j, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (X t ω).ofLp j = (ξ ω (clampDelayTime τ 0)).ofLp j +
        multiLocalItoIntegral hB (fun k s ω' ↦
          (σ (predictableLeftSample X s ω') (delayPredictableSample τf ξ X s ω') k).ofLp j) t ω +
        ∫ s in Set.Iic t,
          (b (X s ω) (extendedDelayPath (ξ ω) (fun r ↦ X r ω) ((s : ℝ) - τf s))).ofLp j
            ∂nnvolume)

section SolutionProjections
variable {d κ Ω : Type*} [Fintype κ]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : κ → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
  {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ d)}
  {b : EuclideanSpace ℝ d → EuclideanSpace ℝ d → EuclideanSpace ℝ d}
  {σ : EuclideanSpace ℝ d → EuclideanSpace ℝ d → κ → EuclideanSpace ℝ d}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ d}

/-- Definitional `↔` characterization of `IsMultiBrownianDelaySDESolution`. -/
@[simp, grind =]
theorem isMultiBrownianDelaySDESolution_iff :
    IsMultiBrownianDelaySDESolution hB τf ξ b σ X ↔
      Adapted ℱ X ∧
        (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
        (∀ᵐ ω ∂P, X 0 ω = ξ ω (clampDelayTime τ 0)) ∧
        (∀ k j, LocallyBrownianIntegrable ℱ P (fun s ω ↦
          (σ (predictableLeftSample X s ω) (delayPredictableSample τf ξ X s ω) k).ofLp j)) ∧
        (∀ j (T : ℝ≥0), ∀ᵐ ω ∂P, IntegrableOn (fun s ↦
          (b (X s ω) (extendedDelayPath (ξ ω) (fun r ↦ X r ω) ((s : ℝ) - τf s))).ofLp j)
          (Set.Iic T) nnvolume) ∧
        (∀ j, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
          (X t ω).ofLp j = (ξ ω (clampDelayTime τ 0)).ofLp j +
            multiLocalItoIntegral hB (fun k s ω' ↦
              (σ (predictableLeftSample X s ω')
                (delayPredictableSample τf ξ X s ω') k).ofLp j) t ω +
            ∫ s in Set.Iic t,
              (b (X s ω) (extendedDelayPath (ξ ω) (fun r ↦ X r ω) ((s : ℝ) - τf s))).ofLp j
                ∂nnvolume) :=
  Iff.rfl

/-- Extract `Adapted ℱ X` from `IsMultiBrownianDelaySDESolution`. -/
theorem IsMultiBrownianDelaySDESolution.adapted
    (h : IsMultiBrownianDelaySDESolution hB τf ξ b σ X) : Adapted ℱ X := h.1

/-- Extract a.s. sample-path continuity from `IsMultiBrownianDelaySDESolution`. -/
theorem IsMultiBrownianDelaySDESolution.ae_continuous
    (h : IsMultiBrownianDelaySDESolution hB τf ξ b σ X) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := h.2.1

/-- Extract `t = 0` agreement with `ξ 0` from `IsMultiBrownianDelaySDESolution`. -/
theorem IsMultiBrownianDelaySDESolution.zero_ae_eq
    (h : IsMultiBrownianDelaySDESolution hB τf ξ b σ X) :
    ∀ᵐ ω ∂P, X 0 ω = ξ ω (clampDelayTime τ 0) := h.2.2.1

/-- Extract local Brownian integrability of diffusion columns from
`IsMultiBrownianDelaySDESolution`. -/
theorem IsMultiBrownianDelaySDESolution.locallyBrownianIntegrable
    (h : IsMultiBrownianDelaySDESolution hB τf ξ b σ X) (k : κ) (j : d) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦
      (σ (predictableLeftSample X s ω) (delayPredictableSample τf ξ X s ω) k).ofLp j) :=
  h.2.2.2.1 k j

/-- Extract pathwise Lebesgue integrability of drift components on `[0, T]` from
`IsMultiBrownianDelaySDESolution`. -/
theorem IsMultiBrownianDelaySDESolution.ae_integrableOn
    (h : IsMultiBrownianDelaySDESolution hB τf ξ b σ X) (j : d) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s ↦
      (b (X s ω) (extendedDelayPath (ξ ω) (fun r ↦ X r ω) ((s : ℝ) - τf s))).ofLp j)
      (Set.Iic T) nnvolume :=
  h.2.2.2.2.1 j T

/-- Extract the coordinate integral equation from `IsMultiBrownianDelaySDESolution`. -/
theorem IsMultiBrownianDelaySDESolution.ae_eq_decomp
    (h : IsMultiBrownianDelaySDESolution hB τf ξ b σ X) :
    ∀ j, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (X t ω).ofLp j = (ξ ω (clampDelayTime τ 0)).ofLp j +
        multiLocalItoIntegral hB (fun k s ω' ↦
          (σ (predictableLeftSample X s ω') (delayPredictableSample τf ξ X s ω') k).ofLp j) t ω +
        ∫ s in Set.Iic t,
          (b (X s ω) (extendedDelayPath (ξ ω) (fun r ↦ X r ω) ((s : ℝ) - τf s))).ofLp j
            ∂nnvolume := h.2.2.2.2.2

end SolutionProjections

end DelaySDEDefs

end ProbabilityTheory

end
end
