module

public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.MultiChannelIto
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.LinearQuadraticGaussian.LinearItoSDE
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Globally Lipschitz Multi-Brownian Itô SDEs: Carrier, Itô Identities, and Strong Existence

This module develops the canonical finite-dimensional multi-Brownian Itô stochastic differential
equation framework on an arbitrary raw filtered probability space `(Ω, mΩ, ℱ, P)` driven by a
finite family of mutually independent filtered Brownian motions
`hB : ProbabilityTheory.IsFilteredIndepPreBrownian ℱ B P` (`ι κ : Type*`, `[Fintype ι]`,
`[Fintype κ]`):
$$dX_t = b(t, X_t)\,dt + \sigma(t, X_t)\,dB_t, \qquad X_0 = \xi.$$

1. **Frobenius norm carrier (`frobNorm`)**: elementary algebraic and Cauchy–Schwarz inequalities
   without introducing a scoped `Norm (Matrix ι κ ℝ)` instance diamond.
2. **SDE solution predicate (`IsMultiBrownianSDESolution`)**: unfolding/projection APIs, linear
   functional projection (`IsMultiBrownianSDESolution.inner_sde`), and Euclidean norm-squared Itô
   identities for single solutions (`IsMultiBrownianSDESolution.ito_norm_sq`) and solution
   differences (`IsMultiBrownianSDESolution.ito_norm_sq_sub`).
3. **Strong existence via Picard iteration (`exists_isMultiBrownianSDESolution_of_lipschitz`)**:
   globally Lipschitz `(b, σ)` with bounded values at `0` and `L²(P)` `ℱ 0`-strongly measurable
   initial condition `ξ` admit a strongly predictable, `P`-almost surely continuous strong solution
   `X` with globally `BrownianIntegrable` diffusion coefficients and `L²(P)` running supremum on
   `[0, T]` (together with the finite-horizon clipped variant
   `exists_isMultiBrownianSDESolution_of_lipschitz_on_Iic`).

Pathwise uniqueness under one-sided Lipschitz drift, stopped coincidence, uniform `L^p` supremum
moment bounds (`p > 0`), and non-degenerate Wiener-space witnesses are developed in
`PaperLib.Probability.StochasticDifferentialEquation.LipschitzSDEMoments`.

## Main declarations

* `ProbabilityTheory.frobNorm`, `ProbabilityTheory.frobNorm_def`,
  `ProbabilityTheory.frobNorm_nonneg`, `ProbabilityTheory.frobNorm_sq`,
  `ProbabilityTheory.frobNorm_zero`, `ProbabilityTheory.frobNorm_neg`,
  `ProbabilityTheory.frobNorm_add_le`, `ProbabilityTheory.frobNorm_sub_le`,
  `ProbabilityTheory.abs_entry_le_frobNorm`, `ProbabilityTheory.sum_col_sq_le_frobNorm_sq`,
  `ProbabilityTheory.norm_mulVec_le`.
* `ProbabilityTheory.IsMultiBrownianSDESolution`,
  `ProbabilityTheory.isMultiBrownianSDESolution_def`,
  `ProbabilityTheory.isMultiBrownianSDESolution_iff`,
  `ProbabilityTheory.IsMultiBrownianSDESolution.isStronglyPredictable`,
  `ProbabilityTheory.IsMultiBrownianSDESolution.ae_continuous`,
  `ProbabilityTheory.IsMultiBrownianSDESolution.ae_integrableOn_drift`,
  `ProbabilityTheory.IsMultiBrownianSDESolution.locallyBrownianIntegrable_diff`,
  `ProbabilityTheory.IsMultiBrownianSDESolution.ae_eq_coord`,
  `ProbabilityTheory.IsMultiBrownianSDESolution.zero_ae_eq`,
  `ProbabilityTheory.IsMultiBrownianSDESolution.inner_sde`,
  `ProbabilityTheory.IsMultiBrownianSDESolution.ito_norm_sq`,
  `ProbabilityTheory.IsMultiBrownianSDESolution.ito_norm_sq_sub`.
* `ProbabilityTheory.exists_isMultiBrownianSDESolution_of_lipschitz`,
  `ProbabilityTheory.exists_isMultiBrownianSDESolution_of_lipschitz_on_Iic`.

## References

* Minh-Thang Do, Hoang-Long Ngo, Dai Taguchi, *Strong solution and approximation of
  time-dependent radial Dunkl processes with multiplicative noise*, arXiv:2410.10457 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Section 1: Frobenius norm on real matrices -/

section FrobeniusNorm
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Euclidean Frobenius norm $\sqrt{\sum_{i, j} A_{ij}^2}$ of a real matrix `A : Matrix ι κ ℝ`.
Defined directly to avoid scoped `Norm (Matrix ι κ ℝ)` instance diamonds. -/
def frobNorm (A : Matrix ι κ ℝ) : ℝ :=
  Real.sqrt (∑ i : ι, ∑ j : κ, (A i j) ^ 2)

/-- Definitional unfolding of `frobNorm`. -/
theorem frobNorm_def (A : Matrix ι κ ℝ) :
    frobNorm A = Real.sqrt (∑ i : ι, ∑ j : κ, (A i j) ^ 2) := by rfl

/-- `frobNorm A` is always nonnegative. -/
@[simp] theorem frobNorm_nonneg (A : Matrix ι κ ℝ) : 0 ≤ frobNorm A := Real.sqrt_nonneg _

/-- Squared Frobenius norm equals the sum of squared entries. -/
@[simp, grind =]
theorem frobNorm_sq (A : Matrix ι κ ℝ) : frobNorm A ^ 2 = ∑ i : ι, ∑ j : κ, (A i j) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The Frobenius norm of the zero matrix vanishes. -/
@[simp] theorem frobNorm_zero : frobNorm (0 : Matrix ι κ ℝ) = 0 := by simp [frobNorm_def]

/-- Negation preserves the Frobenius norm. -/
@[simp]
theorem frobNorm_neg (A : Matrix ι κ ℝ) : frobNorm (-A) = frobNorm A := by simp [frobNorm_def]

/-- Triangle inequality for the Frobenius norm. -/
theorem frobNorm_add_le (A B : Matrix ι κ ℝ) : frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have hcs : ∑ i : ι, ∑ j : κ, A i j * B i j ≤ frobNorm A * frobNorm B := by
    have hpair := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × κ))
      (fun p ↦ A p.1 p.2) (fun p ↦ B p.1 p.2)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
      ← frobNorm_sq A, ← frobNorm_sq B, ← mul_pow] at hpair
    exact (le_abs_self _).trans (by
      simpa only [Real.sqrt_sq_eq_abs,
        Real.sqrt_sq (mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B))] using
        Real.sqrt_le_sqrt hpair)
  have hsq : frobNorm (A + B) ^ 2 ≤ (frobNorm A + frobNorm B) ^ 2 := by
    rw [frobNorm_sq, add_sq, frobNorm_sq, frobNorm_sq,
      show ∑ i : ι, ∑ j : κ, ((A + B) i j) ^ 2 = (∑ i : ι, ∑ j : κ, (A i j) ^ 2) +
          2 * (∑ i : ι, ∑ j : κ, A i j * B i j) + ∑ i : ι, ∑ j : κ, (B i j) ^ 2 by
        simp_rw [Matrix.add_apply, add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]]
    linarith
  simpa only [Real.sqrt_sq (frobNorm_nonneg _),
    Real.sqrt_sq (add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B))] using Real.sqrt_le_sqrt hsq

/-- Subadditivity of `frobNorm` under matrix subtraction. -/
theorem frobNorm_sub_le (A B : Matrix ι κ ℝ) : frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  simpa only [sub_eq_add_neg, frobNorm_neg] using frobNorm_add_le A (-B)

/-- Every matrix entry has absolute value bounded by the Frobenius norm. -/
theorem abs_entry_le_frobNorm (A : Matrix ι κ ℝ) (i : ι) (j : κ) : |A i j| ≤ frobNorm A := by
  have hsq : (A i j) ^ 2 ≤ frobNorm A ^ 2 := by
    rw [frobNorm_sq]
    exact (Finset.single_le_sum (f := fun j' : κ ↦ (A i j') ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i' : ι ↦ ∑ j' : κ, (A i' j') ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_sq (frobNorm_nonneg A)] using Real.sqrt_le_sqrt hsq

/-- Each column's squared Euclidean norm is bounded by `frobNorm A ^ 2`. -/
theorem sum_col_sq_le_frobNorm_sq (A : Matrix ι κ ℝ) (j : κ) :
    ∑ i : ι, (A i j) ^ 2 ≤ frobNorm A ^ 2 := by
  rw [frobNorm_sq]
  exact Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum (f := fun j' : κ ↦ (A i j') ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)

/-- Operator-norm domination by Frobenius norm: `‖toLp 2 (A *ᵥ x.ofLp)‖ ≤ frobNorm A * ‖x‖`. -/
theorem norm_mulVec_le (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    ‖WithLp.toLp 2 (A.mulVec x.ofLp)‖ ≤ frobNorm A * ‖x‖ := by
  have hx : ∑ j : κ, (x.ofLp j) ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hsq : ‖WithLp.toLp 2 (A.mulVec x.ofLp)‖ ^ 2 ≤ (frobNorm A * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, frobNorm_sq, ← hx]
    calc ∑ i : ι, ‖(WithLp.toLp 2 (A.mulVec x.ofLp)).ofLp i‖ ^ 2
        = ∑ i : ι, (∑ j : κ, A i j * x.ofLp j) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
            rw [Real.norm_eq_abs, sq_abs]; simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ i : ι, ((∑ j : κ, (A i j) ^ 2) * ∑ j : κ, (x.ofLp j) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) x.ofLp
      _ = (∑ i : ι, ∑ j : κ, (A i j) ^ 2) * ∑ j : κ, (x.ofLp j) ^ 2 := by rw [← Finset.sum_mul]
  simpa only [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (frobNorm_nonneg A) (norm_nonneg x))] using Real.sqrt_le_sqrt hsq
end FrobeniusNorm

/-! ### Section 2: Multi-Brownian SDE Solution Predicate, Projections, and Norm-Squared Itô -/

section SDESolution

variable {ι κ Ω : Type*} [Fintype κ] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- `IsMultiBrownianSDESolution hB T b σ ξ X` asserts that `X : ℝ≥0 → Ω → EuclideanSpace ℝ ι` is
a strongly predictable, `P`-almost surely continuous strong solution on `[0, T]` of the
multi-Brownian Itô SDE $dX_t = b(t, X_t)\,dt + \sigma(t, X_t)\,dB_t$ with initial value $\xi$. -/
def IsMultiBrownianSDESolution
    (hB : IsFilteredIndepPreBrownian ℱ B P) (T : ℝ≥0)
    (b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (σ : ℝ≥0 → EuclideanSpace ℝ ι → Matrix ι κ ℝ)
    (ξ : Ω → EuclideanSpace ℝ ι) (X : ℝ≥0 → Ω → EuclideanSpace ℝ ι) : Prop :=
  IsStronglyPredictable ℱ X ∧
  (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
  (∀ i : ι, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (b s (X s ω)).ofLp i) (Set.Iic T) nnvolume) ∧
  (∀ i : ι, ∀ j : κ, LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ s (X s ω) i j)) ∧
  ∀ i : ι, ∀ᵐ ω ∂P, ∀ t ≤ T,
    (X t ω).ofLp i = (ξ ω).ofLp i +
      ∫ s in Set.Iic t, (b s (X s ω)).ofLp i ∂nnvolume +
      multiLocalItoIntegral hB (fun j s ω' ↦ σ s (X s ω') i j) t ω

/-- Definitional unfolding of `IsMultiBrownianSDESolution`. -/
theorem isMultiBrownianSDESolution_def
    (hB : IsFilteredIndepPreBrownian ℱ B P) (T : ℝ≥0)
    (b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (σ : ℝ≥0 → EuclideanSpace ℝ ι → Matrix ι κ ℝ)
    (ξ : Ω → EuclideanSpace ℝ ι) (X : ℝ≥0 → Ω → EuclideanSpace ℝ ι) :
    IsMultiBrownianSDESolution hB T b σ ξ X =
      (IsStronglyPredictable ℱ X ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
        (∀ i : ι, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (b s (X s ω)).ofLp i) (Set.Iic T) nnvolume) ∧
        (∀ i : ι, ∀ j : κ, LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ s (X s ω) i j)) ∧
        ∀ i : ι, ∀ᵐ ω ∂P, ∀ t ≤ T, (X t ω).ofLp i = (ξ ω).ofLp i +
          ∫ s in Set.Iic t, (b s (X s ω)).ofLp i ∂nnvolume +
          multiLocalItoIntegral hB (fun j s ω' ↦ σ s (X s ω') i j) t ω) := by rfl

/-- Characterization of `IsMultiBrownianSDESolution`. -/
@[simp, grind =]
theorem isMultiBrownianSDESolution_iff
    {hB : IsFilteredIndepPreBrownian ℱ B P} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → Matrix ι κ ℝ}
    {ξ : Ω → EuclideanSpace ℝ ι} {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι} :
    IsMultiBrownianSDESolution hB T b σ ξ X ↔
      IsStronglyPredictable ℱ X ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
      (∀ i : ι, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (b s (X s ω)).ofLp i) (Set.Iic T) nnvolume) ∧
      (∀ i : ι, ∀ j : κ, LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ s (X s ω) i j)) ∧
      ∀ i : ι, ∀ᵐ ω ∂P, ∀ t ≤ T, (X t ω).ofLp i = (ξ ω).ofLp i +
        ∫ s in Set.Iic t, (b s (X s ω)).ofLp i ∂nnvolume +
        multiLocalItoIntegral hB (fun j s ω' ↦ σ s (X s ω') i j) t ω := by rfl

namespace IsMultiBrownianSDESolution

section Projections

variable {hB : IsFilteredIndepPreBrownian ℱ B P} {T : ℝ≥0}
  {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {σ : ℝ≥0 → EuclideanSpace ℝ ι → Matrix ι κ ℝ}
  {ξ : Ω → EuclideanSpace ℝ ι} {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι}

/-- Extract strong predictability from `IsMultiBrownianSDESolution`. -/
theorem isStronglyPredictable (hX : IsMultiBrownianSDESolution hB T b σ ξ X) :
    IsStronglyPredictable ℱ X := hX.1

/-- Extract almost-sure sample-path continuity from `IsMultiBrownianSDESolution`. -/
theorem ae_continuous (hX : IsMultiBrownianSDESolution hB T b σ ξ X) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := hX.2.1

/-- Extract coordinatewise drift integrability on `Set.Iic T`. -/
theorem ae_integrableOn_drift (hX : IsMultiBrownianSDESolution hB T b σ ξ X) (i : ι) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (b s (X s ω)).ofLp i) (Set.Iic T) nnvolume := hX.2.2.1 i

/-- Extract entrywise local Brownian integrability of the diffusion matrix. -/
theorem locallyBrownianIntegrable_diff (hX : IsMultiBrownianSDESolution hB T b σ ξ X)
    (i : ι) (j : κ) : LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ s (X s ω) i j) := hX.2.2.2.1 i j

/-- Extract the coordinatewise integral equation on `[0, T]`. -/
theorem ae_eq_coord (hX : IsMultiBrownianSDESolution hB T b σ ξ X) (i : ι) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, (X t ω).ofLp i = (ξ ω).ofLp i +
      ∫ s in Set.Iic t, (b s (X s ω)).ofLp i ∂nnvolume +
      multiLocalItoIntegral hB (fun j s ω' ↦ σ s (X s ω') i j) t ω := hX.2.2.2.2 i

/-- At time `t = 0`, `X 0 =ᵐ[P] ξ`. -/
theorem zero_ae_eq [Countable ι] (hX : IsMultiBrownianSDESolution hB T b σ ξ X)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω)) : X 0 =ᵐ[P] ξ := by
  filter_upwards [ae_all_iff.mpr fun i ↦ hX.ae_eq_coord i,
    ae_all_iff.mpr fun i ↦ hB.multiLocalItoIntegral_zero_time_ae_eq hc
      fun j ↦ hX.locallyBrownianIntegrable_diff i j] with ω hcoord hloc0
  ext i; have hi := hcoord i 0 zero_le
  have h0i : multiLocalItoIntegral hB (fun j s ω' ↦ σ s (X s ω') i j) 0 ω = 0 := hloc0 i
  have hmu0 : nnvolume.restrict (Set.Iic (0 : ℝ≥0)) = 0 := by
    rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; simp
  rw [h0i, hmu0, integral_zero_measure, add_zero, add_zero] at hi; exact hi

end Projections

section InnerAndNormSq

variable [Fintype ι] {hB : IsFilteredIndepPreBrownian ℱ B P} {T : ℝ≥0}
  {b b₁ b₂ : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {σ σ₁ σ₂ : ℝ≥0 → EuclideanSpace ℝ ι → Matrix ι κ ℝ}
  {ξ ξ₁ ξ₂ : Ω → EuclideanSpace ℝ ι} {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ ι}

private lemma sum_ofLp_sq (v : EuclideanSpace ℝ ι) : ∑ i : ι, (v.ofLp i) ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]

private lemma locallyBrownianIntegrable_finsetSum {α : Type*}
    (s : Finset α) {H : α → ℝ≥0 → Ω → ℝ} (hH : ∀ a ∈ s, LocallyBrownianIntegrable ℱ P (H a)) :
    LocallyBrownianIntegrable ℱ P (fun t ω ↦ ∑ a ∈ s, H a t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha, Pi.add_apply] using
      (hH a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hH b (Finset.mem_insert_of_mem hb))

private lemma multiLocalItoIntegral_finsetSum_indist {α : Type*}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω)) (s : Finset α)
    {H : α → κ → ℝ≥0 → Ω → ℝ} (hH : ∀ a ∈ s, ∀ j, LocallyBrownianIntegrable ℱ P (H a j)) :
    multiLocalItoIntegral hB (fun j t ω ↦ ∑ a ∈ s, H a j t ω) ≡ᵐ[P]
      fun t ω ↦ ∑ a ∈ s, multiLocalItoIntegral hB (H a) t ω := by
  classical
  have := hB.isProbabilityMeasure
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [ae_all_iff.mpr fun j ↦
      (hB.coord_isFilteredPreBrownianReal j).localItoIntegral_zero_indist (hc j)] with ω hω t
    simp only [multiLocalItoIntegral_apply, Finset.sum_empty]
    exact Finset.sum_eq_zero fun j _ ↦ hω j t
  | @insert a s ha ih =>
    have hadd_j (j : κ) := (hB.coord_isFilteredPreBrownianReal j).localItoIntegral_add_indist (hc j)
      (hH a (Finset.mem_insert_self a s) j)
      (locallyBrownianIntegrable_finsetSum s fun b hb ↦ hH b (Finset.mem_insert_of_mem hb) j)
    filter_upwards [ae_all_iff.mpr hadd_j, ih fun b hb ↦ hH b (Finset.mem_insert_of_mem hb)]
      with ω h1 h2 t
    simp only [Finset.sum_insert ha, multiLocalItoIntegral_apply]
    have hsplit : ∑ j : κ, (hB.coord_isFilteredPreBrownianReal j).localItoIntegral
        (fun t ω ↦ H a j t ω + ∑ b ∈ s, H b j t ω) t ω =
        ∑ j : κ, ((hB.coord_isFilteredPreBrownianReal j).localItoIntegral (H a j) t ω +
          (hB.coord_isFilteredPreBrownianReal j).localItoIntegral
            (fun t ω ↦ ∑ b ∈ s, H b j t ω) t ω) :=
      Finset.sum_congr rfl fun j _ ↦ h1 j t
    rw [hsplit, Finset.sum_add_distrib]
    exact congrArg (_ + ·) (by simpa only [multiLocalItoIntegral_apply] using h2 t)

private lemma ito_norm_sq_semimartingale
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω)) {T : ℝ≥0}
    {Z dB : ℝ≥0 → Ω → EuclideanSpace ℝ ι} {ζ : Ω → EuclideanSpace ℝ ι}
    {dσ : ι → κ → ℝ≥0 → Ω → ℝ}
    (hZ_pred : IsStronglyPredictable ℱ Z) (hZ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Z t ω))
    (hZ0 : Z 0 =ᵐ[P] ζ)
    (hdB : ∀ i, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (dB s ω).ofLp i) (Set.Iic T) nnvolume)
    (hdσ : ∀ i j, LocallyBrownianIntegrable ℱ P (dσ i j))
    (hZ_eq : ∀ i, ∀ᵐ ω ∂P, ∀ t ≤ T,
      (Z t ω).ofLp i = (ζ ω).ofLp i + (∫ s in Set.Iic t, (dB s ω).ofLp i ∂nnvolume) +
        multiLocalItoIntegral hB (fun j ↦ dσ i j) t ω) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      ‖Z t ω‖ ^ 2 - ‖ζ ω‖ ^ 2 =
        multiLocalItoIntegral hB (fun j s ω' ↦ 2 * ∑ i : ι, (Z s ω').ofLp i * dσ i j s ω') t ω +
        ∫ s in Set.Iic t,
          (2 * ⟪Z s ω, dB s ω⟫_ℝ + ∑ i : ι, ∑ j : κ, (dσ i j s ω) ^ 2) ∂nnvolume := by
  have hd1 : deriv (fun z : ℝ ↦ z ^ 2) = fun z ↦ 2 * z := funext fun z ↦ by simp
  have hd2 : deriv (deriv (fun z : ℝ ↦ z ^ 2)) = fun _ ↦ 2 := by
    rw [hd1]; exact funext fun _ ↦ by simp
  have hcoord_pred (i : ι) := (isStronglyPredictable_euclidean_iff.mp hZ_pred) i
  have hcoord_cont (i : ι) := (ae_continuous_euclidean_iff.mp hZ_cont) i
  have hcoord_ito (i : ι) : ∀ᵐ ω ∂P, ∀ t ≤ T,
      ((Z t ω).ofLp i) ^ 2 - ((Z 0 ω).ofLp i) ^ 2 =
        multiLocalItoIntegral hB (fun j s ω' ↦ 2 * (Z s ω').ofLp i * dσ i j s ω') t ω +
        ∫ s in Set.Iic t, (2 * (Z s ω).ofLp i * (dB s ω).ofLp i +
          ∑ j : κ, (dσ i j s ω) ^ 2) ∂nnvolume := by
    have hZi_eq : ∀ᵐ ω ∂P, ∀ t ≤ T,
        (Z t ω).ofLp i = (Z 0 ω).ofLp i + multiLocalItoIntegral hB (fun j ↦ dσ i j) t ω +
          ∫ s in Set.Iic t, (dB s ω).ofLp i ∂nnvolume := by
      filter_upwards [hZ_eq i, hZ0] with ω hω h0 t ht
      rw [congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp i) h0, hω t ht]; ring
    filter_upwards [hB.ito_formula_contDiff_multi_predictable hc
      (show ContDiff ℝ 2 (fun z : ℝ ↦ z ^ 2) from contDiff_id.pow 2)
      (hcoord_pred i) (hcoord_cont i) (fun j ↦ hdσ i j) (hdB i) hZi_eq] with ω hω t ht
    have h1 := hω t ht; rw [hd2, hd1] at h1
    simpa only [show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul] using h1
  have hloc_2Zσ (i : ι) (j : κ) :
      LocallyBrownianIntegrable ℱ P (fun s ω ↦ 2 * (Z s ω).ofLp i * dσ i j s ω) := by
    have h1 := locallyBrownianIntegrable_deriv_comp_mul
      (show ContDiff ℝ 2 (fun z : ℝ ↦ z ^ 2) from contDiff_id.pow 2)
      (fun t ↦ ((hcoord_pred i).stronglyAdapted t).measurable) (hcoord_cont i) (hdσ i j)
    refine ⟨?_, (hcoord_cont i |>.and h1.ae_memLp).mono fun ω ⟨hcZ, hlp⟩ S ↦
      (hlp S).ae_eq (.of_forall fun s ↦ by
        rw [hd1]
        have hpls := predictableLeftSample_eq_of_continuous (X := fun t ω' ↦ (Z t ω').ofLp i)
          hcZ s
        dsimp only at hpls ⊢; rw [hpls])⟩
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (stronglyMeasurable_const.mul (hcoord_pred i)).mul (hdσ i j).isStronglyPredictable
  have hsum_ito := multiLocalItoIntegral_finsetSum_indist hB hc Finset.univ
    (H := fun i j s ω ↦ 2 * (Z s ω).ofLp i * dσ i j s ω) fun i _ j ↦ hloc_2Zσ i j
  rw [show (fun j s ω ↦ ∑ i : ι, 2 * (Z s ω).ofLp i * dσ i j s ω) =
      fun j s ω ↦ 2 * ∑ i : ι, (Z s ω).ofLp i * dσ i j s ω by
    ext j s ω; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring] at hsum_ito
  have hdr_int (i : ι) : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ 2 * (Z s ω).ofLp i * (dB s ω).ofLp i +
      ∑ j : κ, (dσ i j s ω) ^ 2) (Set.Iic T) nnvolume := by
    filter_upwards [hcoord_cont i, hdB i,
      ae_all_iff.mpr fun j ↦ (hdσ i j).ae_integrableOn_sq] with ω hcZ hbω hσsq
    have h2Z : Continuous (fun s ↦ (2 : ℝ) * (Z s ω).ofLp i) := continuous_const.mul hcZ
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
      h2Z.continuousOn
    have h1 : IntegrableOn (fun s ↦ 2 * (Z s ω).ofLp i * (dB s ω).ofLp i) (Set.Iic T) nnvolume :=
      (hbω.norm.const_mul C).mono' ((h2Z.continuousOn.aestronglyMeasurable
        measurableSet_Iic).mul hbω.aestronglyMeasurable) ((ae_restrict_mem measurableSet_Iic).mono
        fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (by simpa only [Real.norm_eq_abs] using hC s ⟨zero_le, hs⟩) (abs_nonneg _))
    refine h1.add ?_
    rw [IntegrableOn, show nnvolume.restrict (Set.Iic T) = nnvolume.restrict (Set.Ioc 0 T) by
      rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl]
    exact integrable_finsetSum Finset.univ fun j _ ↦ hσsq j T
  filter_upwards [ae_all_iff.mpr hcoord_ito, hZ0, hsum_ito, ae_all_iff.mpr hdr_int]
    with ω hito h0 hsum hdr t ht
  rw [← sum_ofLp_sq (Z t ω), ← sum_ofLp_sq (ζ ω), ← h0, ← Finset.sum_sub_distrib,
    show ∑ i : ι, (((Z t ω).ofLp i) ^ 2 - ((Z 0 ω).ofLp i) ^ 2) =
      (∑ i : ι, multiLocalItoIntegral hB (fun j s ω' ↦ 2 * (Z s ω').ofLp i * dσ i j s ω') t ω) +
      ∑ i : ι, ∫ s in Set.Iic t, (2 * (Z s ω).ofLp i * (dB s ω).ofLp i +
        ∑ j : κ, (dσ i j s ω) ^ 2) ∂nnvolume by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ hito i t ht,
    ← hsum t, ← integral_finsetSum Finset.univ fun i _ ↦
      (hdr i).mono_set (Set.Iic_subset_Iic.mpr ht)]
  congr 1; refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
  rw [Finset.sum_add_distrib, PiLp.inner_apply, Finset.mul_sum]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm, mul_assoc]

/-- **Linear projection of a multi-Brownian SDE solution**: for any constant direction
`α : EuclideanSpace ℝ ι`, the scalar projection `Z t ω := ⟪α, X t ω⟫_ℝ` is strongly predictable,
a.s. continuous, and satisfies the projected 1D multi-channel semimartingale decomposition on
`[0, T]` with drift `⟪α, b(s, X_s)⟫_ℝ` and channel-`j` diffusion `∑ i, α_i σ_{ij}(s, X_s)`. -/
theorem inner_sde (hX : IsMultiBrownianSDESolution hB T b σ ξ X)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω)) (α : EuclideanSpace ℝ ι) :
    IsStronglyPredictable ℱ (fun t ω ↦ ⟪α, X t ω⟫_ℝ) ∧
    (∀ᵐ ω ∂P, Continuous (fun t ↦ ⟪α, X t ω⟫_ℝ)) ∧
    (∀ᵐ ω ∂P, IntegrableOn (fun s ↦ ⟪α, b s (X s ω)⟫_ℝ) (Set.Iic T) nnvolume) ∧
    (∀ j : κ, LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ ∑ i : ι, α.ofLp i * σ s (X s ω) i j)) ∧
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      ⟪α, X t ω⟫_ℝ = ⟪α, ξ ω⟫_ℝ +
        multiLocalItoIntegral hB (fun j s ω' ↦ ∑ i : ι, α.ofLp i * σ s (X s ω') i j) t ω +
        ∫ s in Set.Iic t, ⟪α, b s (X s ω)⟫_ℝ ∂nnvolume := by
  have := hB.isProbabilityMeasure
  have hinner_eq (v : EuclideanSpace ℝ ι) : ⟪α, v⟫_ℝ = ∑ i : ι, α.ofLp i * v.ofLp i := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  refine ⟨?_, hX.ae_continuous.mono fun _ hcX ↦ continuous_const.inner hcX,
    (ae_all_iff.mpr fun i ↦ hX.ae_integrableOn_drift i).mono fun _ hω ↦ by
      simp_rw [hinner_eq]
      exact integrable_finsetSum Finset.univ fun i _ ↦ (hω i).const_mul (α.ofLp i),
    fun j ↦ locallyBrownianIntegrable_finsetSum Finset.univ fun i _ ↦
      (hX.locallyBrownianIntegrable_diff i j).const_mul (α.ofLp i), ?_⟩
  · let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (continuous_const.inner continuous_id).comp_stronglyMeasurable hX.isStronglyPredictable
  have hsum_ito := multiLocalItoIntegral_finsetSum_indist hB hc Finset.univ
    (H := fun i j s ω ↦ α.ofLp i * σ s (X s ω) i j)
    fun i _ j ↦ (hX.locallyBrownianIntegrable_diff i j).const_mul (α.ofLp i)
  have hmul_ito (i : ι) := hB.multiLocalItoIntegral_const_mul_indist hc (α.ofLp i)
    fun j ↦ hX.locallyBrownianIntegrable_diff i j
  filter_upwards [ae_all_iff.mpr fun i ↦ hX.ae_eq_coord i,
    ae_all_iff.mpr fun i ↦ hX.ae_integrableOn_drift i,
    hsum_ito, ae_all_iff.mpr hmul_ito] with ω hcoord hbω hsum hmul t ht
  simp_rw [hinner_eq]
  rw [hsum t, integral_finsetSum Finset.univ fun i _ ↦
    ((hbω i).mono_set (Set.Iic_subset_Iic.mpr ht)).const_mul (α.ofLp i),
    show ∑ i : ι, α.ofLp i * (X t ω).ofLp i = ∑ i : ι, (α.ofLp i * (ξ ω).ofLp i +
        α.ofLp i * multiLocalItoIntegral hB (fun j s ω' ↦ σ s (X s ω') i j) t ω +
        ∫ s in Set.Iic t, α.ofLp i * (b s (X s ω)).ofLp i ∂nnvolume) from
      Finset.sum_congr rfl fun i _ ↦ by rw [hcoord i t ht, integral_const_mul]; ring,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1; congr 1; exact Finset.sum_congr rfl fun i _ ↦ (hmul i t).symm

/-- **Euclidean norm-squared Itô formula** for a multi-Brownian SDE solution on `[0, T]`:
`‖X t‖^2 - ‖ξ‖^2 = 2 ∑_j ∫_0^t ⟪X s, σ_{·j}(s, X s)⟫ dB_s^(j)`
`+ ∫_0^t (2 ⟪X s, b(s, X s)⟫ + ‖σ(s, X s)‖_F^2) ds`. -/
theorem ito_norm_sq (hX : IsMultiBrownianSDESolution hB T b σ ξ X)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω)) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      ‖X t ω‖ ^ 2 - ‖ξ ω‖ ^ 2 =
        multiLocalItoIntegral hB
          (fun j s ω' ↦ 2 * ∑ i : ι, (X s ω').ofLp i * σ s (X s ω') i j) t ω +
        ∫ s in Set.Iic t, (2 * ⟪X s ω, b s (X s ω)⟫_ℝ +
          ∑ i : ι, ∑ j : κ, (σ s (X s ω) i j) ^ 2) ∂nnvolume :=
  ito_norm_sq_semimartingale hB hc hX.isStronglyPredictable hX.ae_continuous (hX.zero_ae_eq hc)
    (fun i ↦ hX.ae_integrableOn_drift i) (fun i j ↦ hX.locallyBrownianIntegrable_diff i j)
    (fun i ↦ hX.ae_eq_coord i)

/-- **Difference Euclidean norm-squared Itô formula**: for two solutions `X` of `(b₁, σ₁, ξ₁)` and
`Y` of `(b₂, σ₂, ξ₂)` driven by the same independent Brownian family `hB` on `[0, T]`,
`‖X_t - Y_t‖^2 - ‖ξ₁ - ξ₂‖^2` obeys the exact norm-squared Itô expansion. -/
theorem ito_norm_sq_sub
    (hX : IsMultiBrownianSDESolution hB T b₁ σ₁ ξ₁ X)
    (hY : IsMultiBrownianSDESolution hB T b₂ σ₂ ξ₂ Y)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω)) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      ‖X t ω - Y t ω‖ ^ 2 - ‖ξ₁ ω - ξ₂ ω‖ ^ 2 =
        multiLocalItoIntegral hB (fun j s ω' ↦ 2 * ∑ i : ι,
          (X s ω' - Y s ω').ofLp i * (σ₁ s (X s ω') i j - σ₂ s (Y s ω') i j)) t ω +
        ∫ s in Set.Iic t, (2 * ⟪X s ω - Y s ω, b₁ s (X s ω) - b₂ s (Y s ω)⟫_ℝ +
          ∑ i : ι, ∑ j : κ, (σ₁ s (X s ω) i j - σ₂ s (Y s ω) i j) ^ 2) ∂nnvolume := by
  have hsub_ito (i : ι) :
      multiLocalItoIntegral hB (fun j s ω ↦ σ₁ s (X s ω) i j - σ₂ s (Y s ω) i j) ≡ᵐ[P]
        fun t ω ↦ multiLocalItoIntegral hB (fun j s ω' ↦ σ₁ s (X s ω') i j) t ω -
          multiLocalItoIntegral hB (fun j s ω' ↦ σ₂ s (Y s ω') i j) t ω := by
    have hcoord (j : κ) := (hB.coord_isFilteredPreBrownianReal j).localItoIntegral_sub_indist (hc j)
      (hX.locallyBrownianIntegrable_diff i j) (hY.locallyBrownianIntegrable_diff i j)
    filter_upwards [ae_all_iff.mpr hcoord] with ω hω t
    simp only [multiLocalItoIntegral_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hω j t
  refine ito_norm_sq_semimartingale hB hc (hX.isStronglyPredictable.sub hY.isStronglyPredictable)
    ((hX.ae_continuous.and hY.ae_continuous).mono fun _ ⟨h1, h2⟩ ↦ h1.sub h2)
    (((hX.zero_ae_eq hc).and (hY.zero_ae_eq hc)).mono fun _ ⟨h1, h2⟩ ↦ by simp [h1, h2])
    (fun i ↦ ((hX.ae_integrableOn_drift i).and (hY.ae_integrableOn_drift i)).mono
      fun _ ⟨h1, h2⟩ ↦ h1.sub h2)
    (fun i j ↦ (hX.locallyBrownianIntegrable_diff i j).sub (hY.locallyBrownianIntegrable_diff i j))
    (fun i ↦ ?_)
  filter_upwards [hX.ae_eq_coord i, hY.ae_eq_coord i, hX.ae_integrableOn_drift i,
    hY.ae_integrableOn_drift i, hsub_ito i] with ω hXω hYω hb1 hb2 hsub t ht
  simp only [PiLp.sub_apply]
  rw [integral_sub (hb1.mono_set (Set.Iic_subset_Iic.mpr ht))
    (hb2.mono_set (Set.Iic_subset_Iic.mpr ht)), hsub t, hXω t ht, hYω t ht]
  ring

end InnerAndNormSq

end IsMultiBrownianSDESolution

end SDESolution

/-! ### Section 3: Strong Existence for Globally Lipschitz Multi-Brownian SDEs (Picard Iteration) -/

section PicardExistence

variable {ι κ Ω : Type*} [Fintype κ] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma nnvolume_Iic_eq_Ioc (t : ℝ≥0) :
    nnvolume.restrict (Set.Iic t) = nnvolume.restrict (Set.Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma sum_ofLp_sq' {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) :
    ∑ i : ι, (v.ofLp i) ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]

private lemma measurableSet_predictable_Iic_univ (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) :
    MeasurableSet[ℱ.predictable] ((Set.Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)) := by
  rw [show (Set.Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω) =
      ({0} ×ˢ (Set.univ : Set Ω)) ∪ (Set.Ioc 0 T ×ˢ (Set.univ : Set Ω)) by
    ext ⟨s, ω⟩; simp only [Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_Ioc]
    exact ⟨fun h ↦ (eq_or_lt_of_le (zero_le : 0 ≤ s)).imp Eq.symm fun h0 ↦ ⟨h0, h⟩,
      fun h ↦ h.elim (fun h0 ↦ h0 ▸ zero_le) fun h1 ↦ h1.2⟩]
  exact (measurableSet_predictable_singleton_bot_prod MeasurableSet.univ).union
    (measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ)

private lemma isStronglyPredictable_clip {E : Type*} [NormedAddCommGroup E]
    {f : ℝ≥0 → Ω → E} (hf : IsStronglyPredictable ℱ f) (T : ℝ≥0) :
    IsStronglyPredictable ℱ (fun s ω ↦ if s ≤ T then f s ω else 0) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  change StronglyMeasurable[ℱ.predictable] (Function.uncurry _)
  rw [show Function.uncurry (fun s ω ↦ if s ≤ T then f s ω else 0) =
      ((Set.Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)).indicator (Function.uncurry f) by
    ext ⟨s, ω⟩; by_cases hs : s ≤ T <;> simp [Function.uncurry, hs]]
  exact hf.indicator (measurableSet_predictable_Iic_univ ℱ T)

private lemma isStronglyPredictable_comp_pair [Finite ι] {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {g : ℝ≥0 × EuclideanSpace ℝ ι → E} (hg : Measurable g)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι} (hX : IsStronglyPredictable ℱ X) :
    IsStronglyPredictable ℱ (fun s ω ↦ g (s, X s ω)) := by
  have := Fintype.ofFinite ι; let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact (hg.comp (ℱ.measurable_fst_predictable.prodMk hX.measurable)).stronglyMeasurable

private lemma timeMeasure_prod_mono [IsProbabilityMeasure P] {s t : ℝ≥0} (hst : s ≤ t) :
    (timeMeasure s).prod P ≤ (timeMeasure t).prod P :=
  Measure.prod_mono (by
    rw [timeMeasure_eq_nnvolume_restrict, timeMeasure_eq_nnvolume_restrict]
    exact Measure.restrict_mono (Set.Ioc_subset_Ioc_right hst) le_rfl) le_rfl

private lemma ae_le_timeMeasure (T : ℝ≥0) : ∀ᵐ s ∂(timeMeasure T), s ≤ T := by
  rw [timeMeasure_eq_nnvolume_restrict]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hs.2

private lemma integrable_sq_norm_of_memLp {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : α → E} (hf : MemLp f 2 μ) :
    Integrable (fun x ↦ ‖f x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

private lemma integrableOn_Ioc_ae_of_bi [IsProbabilityMeasure P]
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ H s ω) (Set.Ioc 0 T) nnvolume := by
  filter_upwards [((hH.memLp_timeMeasure T).integrable one_le_two).prod_left_ae] with ω hω
  simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict,
    Function.uncurry_apply_pair] using hω

private lemma brownianIntegrable_clip_of_growth [Fintype ι] [IsProbabilityMeasure P] {T : ℝ≥0}
    {C₀ L : ℝ} {Y : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hY_lp : MemLp (Function.uncurry Y) 2 ((timeMeasure T).prod P))
    {F : ℝ≥0 → Ω → ℝ} (hF_pred : IsStronglyPredictable ℱ F)
    (hF_le : ∀ s ≤ T, ∀ ω, |F s ω| ≤ C₀ + L * ‖Y s ω‖) :
    BrownianIntegrable ℱ P (fun s ω ↦ if s ≤ T then F s ω else 0) := by
  let Fc (s : ℝ≥0) (ω : Ω) : ℝ := if s ≤ T then F s ω else 0
  have hFc_pred : IsStronglyPredictable ℱ Fc := isStronglyPredictable_clip hF_pred T
  refine ⟨hFc_pred, fun S ↦ ?_⟩
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
  have hsm : AEStronglyMeasurable (Function.uncurry Fc) ((timeMeasure S).prod P) :=
    (hFc_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hsm).mpr ⟨hsm.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)]
  have hdom_T : Integrable (fun p : ℝ≥0 × Ω ↦ 2 * C₀ ^ 2 + 2 * L ^ 2 * ‖Y p.1 p.2‖ ^ 2)
      ((timeMeasure T).prod P) :=
    (integrable_const _).add ((integrable_sq_norm_of_memLp hY_lp).const_mul (2 * L ^ 2))
  have hdom_fin : ∫⁻ p, ENNReal.ofReal (2 * C₀ ^ 2 + 2 * L ^ 2 * ‖Y p.1 p.2‖ ^ 2)
      ∂((timeMeasure T).prod P) < ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hdom_T (.of_forall fun _ ↦ by positivity)]
    exact ENNReal.ofReal_lt_top
  refine lt_of_le_of_lt ?_ hdom_fin
  have hsplit : ∫⁻ p, ENNReal.ofReal (Function.uncurry Fc p ^ 2) ∂((timeMeasure S).prod P) =
      ∫⁻ p, ENNReal.ofReal (Function.uncurry Fc p ^ 2) ∂((timeMeasure (min S T)).prod P) := by
    have hsm' : AEStronglyMeasurable (Function.uncurry Fc) ((timeMeasure (min S T)).prod P) :=
      (hFc_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
    rw [lintegral_prod _ (hsm.aemeasurable.pow_const 2).ennreal_ofReal,
      lintegral_prod _ (hsm'.aemeasurable.pow_const 2).ennreal_ofReal,
      timeMeasure_eq_nnvolume_restrict, timeMeasure_eq_nnvolume_restrict,
      show Set.Ioc (0 : ℝ≥0) (min S T) = Set.Iic T ∩ Set.Ioc 0 S by
        ext s; simp only [Set.mem_Ioc, Set.mem_inter_iff, Set.mem_Iic, le_min_iff]; tauto,
      ← Measure.restrict_restrict measurableSet_Iic, ← lintegral_indicator measurableSet_Iic]
    refine setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    by_cases hs : s ≤ T
    · simp only [Set.indicator_of_mem (show s ∈ Set.Iic T from hs)]
    · simp only [Set.indicator_of_notMem (show s ∉ Set.Iic T from hs), Function.uncurry_apply_pair,
        Fc, ite_eq_right hs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        ENNReal.ofReal_zero, lintegral_const, zero_mul]
  rw [hsplit]
  refine (lintegral_mono_ae ?_).trans
    (lintegral_mono' (timeMeasure_prod_mono (min_le_right S T)) le_rfl)
  filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
    ((ae_le_timeMeasure (min S T)).mono fun _ hs ↦ hs.trans (min_le_right S T))] with p hp
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : |Function.uncurry Fc p| ≤ C₀ + L * ‖Y p.1 p.2‖ := by
    change |if p.1 ≤ T then F p.1 p.2 else 0| ≤ _; rw [ite_eq_left hp]; exact hF_le p.1 hp p.2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs] at h2; nlinarith [sq_nonneg (C₀ - L * ‖Y p.1 p.2‖)]

private lemma summable_sqrt_mul_pow_div_fact (C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R) :
    Summable (fun m : ℕ ↦ Real.sqrt (C * R ^ m / (m.factorial : ℝ))) := by
  have hdom : Summable (fun m : ℕ ↦ C * (4 * R) ^ m / (m.factorial : ℝ) + (2⁻¹ : ℝ) ^ m) :=
    (((Real.summable_pow_div_factorial (4 * R)).mul_left C).congr fun _ ↦ by ring).add
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.sqrt_nonneg _) (fun m ↦ ?_) hdom
  set x := C * R ^ m / (m.factorial : ℝ); have hx : 0 ≤ x := by positivity
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h2m_ge : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have h4m : (2 : ℝ) ^ m * ((2 : ℝ) ^ m * x) = C * (4 * R) ^ m / (m.factorial : ℝ) := by
    dsimp only [x]; rw [← mul_assoc, ← mul_pow]; norm_num; ring
  have h1 : 2 * (2 : ℝ) ^ m * Real.sqrt x ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ m * x) + 1 := by
    have hsq := sq_nonneg ((2 : ℝ) ^ m * Real.sqrt x - 1)
    have hrx : ((2 : ℝ) ^ m * Real.sqrt x) ^ 2 = (2 : ℝ) ^ m * ((2 : ℝ) ^ m * x) := by
      rw [mul_pow, Real.sq_sqrt hx]; ring
    nlinarith
  have h2 : Real.sqrt x ≤ ((2 : ℝ) ^ m * ((2 : ℝ) ^ m * x) + 1) / (2 * (2 : ℝ) ^ m) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  refine h2.trans ?_; rw [add_div, h4m]
  have h3 : (C * (4 * R) ^ m / (m.factorial : ℝ)) / (2 * (2 : ℝ) ^ m) ≤
      C * (4 * R) ^ m / (m.factorial : ℝ) := div_le_self (by positivity) (by linarith)
  have h4 : 1 / (2 * (2 : ℝ) ^ m) ≤ (2⁻¹ : ℝ) ^ m := by
    rw [inv_pow, one_div]; exact inv_anti₀ h2m (by linarith)
  linarith

private lemma eLpNorm_two_le_ofReal_sqrt' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) {B : ℝ} (hB : 0 ≤ B)
    (hle : ∫ x, (f x) ^ 2 ∂μ ≤ B) : eLpNorm f 2 μ ≤ ENNReal.ofReal (Real.sqrt B) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div]
  have hlint : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ x, (f x) ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    change ‖f x‖ₑ ^ ((2 : ℕ) : ℝ) = ENNReal.ofReal (f x ^ 2)
    rw [ENNReal.rpow_natCast, ← eNorm_pow, Real.eNorm_eq_ofReal (sq_nonneg _)]
  rw [hlint]
  exact (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hle) (by norm_num)).trans_eq (by
    rw [ENNReal.ofReal_rpow_of_nonneg hB (by positivity), Real.sqrt_eq_rpow, one_div])

private lemma ae_continuous_setIntegral_Ioc_bi [IsProbabilityMeasure P]
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) := by
  filter_upwards [ae_all_iff.mpr fun k : ℕ ↦ integrableOn_Ioc_ae_of_bi hH k] with ω hω
  refine continuous_integral_Ioc_of_forall_integrable fun S ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_ge S; exact (hω k).mono_set (Set.Ioc_subset_Ioc_right hk)

private lemma memLp_and_sq_integral_Ioc_le_bi [IsProbabilityMeasure P]
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) (t : ℝ≥0) :
    MemLp (fun ω ↦ ∫ s in Set.Ioc 0 t, |H s ω| ∂nnvolume) 2 P ∧
    MemLp (fun ω ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) 2 P ∧
    ∫ ω, (∫ s in Set.Ioc 0 t, |H s ω| ∂nnvolume) ^ 2 ∂P ≤
      (t : ℝ) * ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) := by
  have hsq_prod : Integrable (fun p : ℝ≥0 × Ω ↦ (H p.1 p.2) ^ 2) ((timeMeasure t).prod P) :=
    (hH.memLp_timeMeasure t).integrable_sq
  have hsq_int : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 t, (H s ω) ^ 2 ∂nnvolume) P := by
    simpa only [timeMeasure_eq_nnvolume_restrict] using hsq_prod.integral_prod_right
  have habs_meas : AEStronglyMeasurable (fun ω ↦ ∫ s in Set.Ioc 0 t, |H s ω| ∂nnvolume) P := by
    simpa only [timeMeasure_eq_nnvolume_restrict, Function.uncurry_apply_pair] using
      ((hH.memLp_timeMeasure t).integrable one_le_two).abs.integral_prod_right.aestronglyMeasurable
  have hae_cs : ∀ᵐ ω ∂P, (∫ s in Set.Ioc 0 t, |H s ω| ∂nnvolume) ^ 2 ≤
      (t : ℝ) * ∫ s in Set.Ioc 0 t, (H s ω) ^ 2 ∂nnvolume := by
    filter_upwards [hsq_prod.prod_left_ae,
      ((hH.memLp_timeMeasure t).integrable one_le_two).prod_left_ae] with ω hωsq hωm
    exact sq_setIntegral_Ioc_abs_le
      ((memLp_two_iff_integrable_sq hωm.aestronglyMeasurable).mpr hωsq)
  have hsq_le : Integrable (fun ω ↦ (∫ s in Set.Ioc 0 t, |H s ω| ∂nnvolume) ^ 2) P :=
    (hsq_int.const_mul (t : ℝ)).mono' (habs_meas.pow 2) (hae_cs.mono fun _ hω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω)
  have habs_lp : MemLp (fun ω ↦ ∫ s in Set.Ioc 0 t, |H s ω| ∂nnvolume) 2 P :=
    (memLp_two_iff_integrable_sq habs_meas).mpr hsq_le
  have hint_lp : MemLp (fun ω ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) 2 P :=
    habs_lp.mono ((((isStronglyPredictable_integral_Ioc hH.isStronglyPredictable).stronglyAdapted
      t).mono (ℱ.le t)).aestronglyMeasurable) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s ↦ H s ω))
  refine ⟨habs_lp, hint_lp, ?_⟩
  calc ∫ ω, (∫ s in Set.Ioc 0 t, |H s ω| ∂nnvolume) ^ 2 ∂P
      ≤ ∫ ω, (t : ℝ) * (∫ s in Set.Ioc 0 t, (H s ω) ^ 2 ∂nnvolume) ∂P :=
        integral_mono_ae hsq_le (hsq_int.const_mul (t : ℝ)) hae_cs
    _ = (t : ℝ) * ∫ ω, (∫ s, (H s ω) ^ 2 ∂(timeMeasure t)) ∂P := by
        rw [integral_const_mul]; simp only [timeMeasure_eq_nnvolume_restrict]
    _ = (t : ℝ) * ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) := by
        rw [integral_prod_symm _ hsq_prod]

private lemma integral_multiItoQuadVar_eq_sum_prod
    (hB : IsFilteredIndepPreBrownian ℱ B P) {H : κ → ℝ≥0 → Ω → ℝ}
    (hH : ∀ j, BrownianIntegrable ℱ P (H j)) (t : ℝ≥0) :
    ∫ ω, multiItoQuadVar H t ω ∂P =
      ∑ j : κ, ∫ p, (H j p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) := by
  have := hB.isProbabilityMeasure
  have hsq (j : κ) : Integrable (fun p : ℝ≥0 × Ω ↦ (H j p.1 p.2) ^ 2) ((timeMeasure t).prod P) :=
    (hH j).memLp_timeMeasure t |>.integrable_sq
  simp_rw [multiItoQuadVar_apply, itoQuadVar_apply]
  rw [integral_finsetSum Finset.univ fun j _ ↦ by
    simpa only [timeMeasure_eq_nnvolume_restrict] using (hsq j).integral_prod_right]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simpa only [timeMeasure_eq_nnvolume_restrict] using
      (integral_prod_symm (fun p : ℝ≥0 × Ω ↦ (H j p.1 p.2) ^ 2) (hsq j)).symm

private lemma memLp_sSup_norm_of_pred_cont [Fintype ι]
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ ι} (hZ_pred : IsStronglyPredictable ℱ Z)
    (hZ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Z t ω)) {T : ℝ≥0}
    {G : Ω → ℝ} (hG_lp : MemLp G 2 P)
    (hbd : ∀ᵐ ω ∂P, ∀ s ∈ Set.Icc 0 T, ‖Z s ω‖ ≤ G ω) :
    MemLp (fun ω ↦ sSup ((fun t ↦ ‖Z t ω‖) '' Set.Icc 0 T)) 2 P := by
  let S (ω : Ω) : ℝ := sSup ((fun t ↦ ‖Z t ω‖) '' Set.Icc 0 T)
  have haesm : AEStronglyMeasurable S P := by
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Set.Icc (0 : ℝ≥0) T)
    let _ : Countable D := hDc.to_subtype
    have hsup_m : Measurable (fun ω ↦ ⨆ d : D, ENNReal.ofReal ‖Z d.val.val ω‖) :=
      Measurable.iSup fun d : D ↦
        (((hZ_pred.stronglyAdapted d.val.val).mono (ℱ.le d.val.val)).norm.measurable).ennreal_ofReal
    refine hsup_m.ennreal_toReal.aestronglyMeasurable.congr ?_
    filter_upwards [hZ_cont] with ω hω
    have hbdd : BddAbove ((fun s ↦ ‖Z s ω‖) '' Set.Icc 0 T) :=
      (isCompact_Icc.image hω.norm).bddAbove
    have hS_nn : 0 ≤ S ω := (norm_nonneg (Z 0 ω)).trans (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
    have hfin : (⨆ d : D, ENNReal.ofReal ‖Z d.val.val ω‖) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (iSup_le fun d ↦
        ENNReal.ofReal_le_ofReal
            (le_csSup hbdd ⟨d.val.val, d.val.property, rfl⟩)) ENNReal.ofReal_lt_top)
    have heq : ENNReal.ofReal (S ω) = ⨆ d : D, ENNReal.ofReal ‖Z d.val.val ω‖ := by
      refine le_antisymm ((ENNReal.ofReal_le_iff_le_toReal hfin).mpr ?_)
        (iSup_le fun d ↦ ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨d.val.val, d.val.property, rfl⟩))
      refine csSup_le ⟨‖Z 0 ω‖, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_; rintro _ ⟨t, ht, rfl⟩
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp
        ((hω.norm.comp continuous_subtypeVal).continuousAt (x := ⟨t, ht⟩)) ε hε
      obtain ⟨d, hdist, hdD⟩ := Metric.dense_iff.mp hDd ⟨t, ht⟩ δ hδ
      have hlt : |‖Z d.val ω‖ - ‖Z t ω‖| < ε := by
        simpa only [Function.comp_apply, Real.dist_eq] using hclose (Metric.mem_ball.mp hdist)
      have hle_sup : ‖Z d.val ω‖ ≤ (⨆ x : D, ENNReal.ofReal ‖Z x.val.val ω‖).toReal := by
        rw [← ENNReal.ofReal_le_iff_le_toReal hfin]
        exact le_iSup (fun x : D ↦ ENNReal.ofReal ‖Z x.val.val ω‖) ⟨d, hdD⟩
      linarith [(abs_lt.mp hlt).1]
    rw [← heq, ENNReal.toReal_ofReal hS_nn]
  refine hG_lp.mono haesm ?_
  filter_upwards [hZ_cont, hbd] with ω hω hb
  have hS_nn : 0 ≤ S ω := (norm_nonneg (Z 0 ω)).trans
    (le_csSup (isCompact_Icc.image hω.norm).bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
  have hS_le : S ω ≤ G ω := csSup_le ⟨‖Z 0 ω‖, 0, ⟨le_rfl, zero_le⟩, rfl⟩
    fun _ ⟨s, hs, hr⟩ ↦ hr ▸ hb s hs
  rw [Real.norm_of_nonneg hS_nn, Real.norm_of_nonneg (hS_nn.trans hS_le)]; exact hS_le

private lemma norm_euclidean_le_sum_abs [Fintype ι] (v : EuclideanSpace ℝ ι) :
    ‖v‖ ≤ ∑ i : ι, |v.ofLp i| := by
  have hsq : ‖v‖ ^ 2 ≤ (∑ i : ι, |v.ofLp i|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact (Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs]).trans_le
      (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _)
  simpa only [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] using Real.sqrt_le_sqrt hsq

private lemma abs_setIntegral_Ioc_le_abs {f : ℝ≥0 → ℝ} {s T : ℝ≥0} (hs : s ≤ T)
    (hf : IntegrableOn f (Set.Ioc 0 T) nnvolume) :
    |∫ u in Set.Ioc 0 s, f u ∂nnvolume| ≤ ∫ u in Set.Ioc 0 T, |f u| ∂nnvolume := by
  have h1 : |∫ u in Set.Ioc 0 s, f u ∂nnvolume| ≤ ∫ u in Set.Ioc 0 s, |f u| ∂nnvolume := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
  exact h1.trans (setIntegral_mono_set hf.abs (.of_forall fun _ ↦ abs_nonneg _)
    (Set.Ioc_subset_Ioc_right hs).eventuallySubset)

private lemma picard_diff_sup_bound [Fintype ι]
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {T s : ℝ≥0} (hsT : s ≤ T) {Z : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    {db : ℝ≥0 → Ω → EuclideanSpace ℝ ι} {dσ : ι → κ → ℝ≥0 → Ω → ℝ}
    (hdb : ∀ i, BrownianIntegrable ℱ P (fun u ω ↦ (db u ω).ofLp i))
    (hdσ : ∀ i j, BrownianIntegrable ℱ P (dσ i j))
    (hZ : ∀ i, ∀ t ω, (Z t ω).ofLp i =
      (∫ u in Set.Ioc 0 t, (db u ω).ofLp i ∂nnvolume) +
        indepMultiIto hB (fun j ↦ dσ i j) t ω)
    {L : ℝ} {E : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hE_lp : MemLp (Function.uncurry E) 2 ((timeMeasure T).prod P))
    (hdb_le : ∀ u ≤ T, ∀ ω, ‖db u ω‖ ≤ L * ‖E u ω‖)
    (hdσ_le : ∀ u ≤ T, ∀ ω, ∑ i : ι, ∑ j : κ, (dσ i j u ω) ^ 2 ≤ L ^ 2 * ‖E u ω‖ ^ 2) :
    let K : ℝ := 2 * (T : ℝ) * L ^ 2 + 8 * L ^ 2
    MemLp (Z s) 2 P ∧
    ∫ ω, ‖Z s ω‖ ^ 2 ∂P ≤ K * ∫ p, ‖E p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) ∧
    MemLp (fun ω ↦ sSup ((fun t ↦ ‖Z t ω‖) '' Set.Icc 0 s)) 2 P ∧
    ∫ ω, sSup ((fun t ↦ ‖Z t ω‖) '' Set.Icc 0 s) ^ 2 ∂P ≤
      K * ∫ p, ‖E p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) := by
  have := hB.isProbabilityMeasure; intro K
  let A (i : ι) (t : ℝ≥0) (ω : Ω) : ℝ := ∫ u in Set.Ioc 0 t, (db u ω).ofLp i ∂nnvolume
  let Aabs (i : ι) (t : ℝ≥0) (ω : Ω) : ℝ := ∫ u in Set.Ioc 0 t, |(db u ω).ofLp i| ∂nnvolume
  let M (i : ι) (t : ℝ≥0) (ω : Ω) : ℝ := indepMultiIto hB (fun j ↦ dσ i j) t ω
  let Msup (i : ι) (ω : Ω) : ℝ := sSup ((fun t ↦ |M i t ω|) '' Set.Icc 0 s)
  have hZ_pred : IsStronglyPredictable ℱ Z := isStronglyPredictable_euclidean_iff.mpr fun i ↦ by
    rw [show (fun t ω ↦ (Z t ω).ofLp i) = fun t ω ↦ A i t ω + M i t ω from funext₂ (hZ i)]
    exact (isStronglyPredictable_integral_Ioc (hdb i).isStronglyPredictable).add
      (hB.isStronglyPredictable_indepMultiIto hc fun j ↦ hdσ i j)
  have hZ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Z t ω) := ae_continuous_euclidean_iff.mpr fun i ↦ by
    filter_upwards [ae_continuous_setIntegral_Ioc_bi (hdb i),
      hB.ae_continuous_indepMultiIto hc fun j ↦ hdσ i j] with ω h1 h2
    rw [show (fun t ↦ (Z t ω).ofLp i) = fun t ↦ A i t ω + M i t ω from funext fun t ↦ hZ i t ω]
    exact h1.add h2
  have hMsup_lp (i : ι) : MemLp (Msup i) 2 P :=
    (hB.martingale_indepMultiIto hc fun j ↦ hdσ i j).memLp_sSup_abs_Icc
      (hB.ae_continuous_indepMultiIto hc fun j ↦ hdσ i j) s
      (hB.memLp_indepMultiIto hc (fun j ↦ hdσ i j) s)
  have hMsup_sq (i : ι) : ∫ ω, Msup i ω ^ 2 ∂P ≤
      4 * ∑ j : κ, ∫ p, (dσ i j p.1 p.2) ^ 2 ∂((timeMeasure s).prod P) := by
    have hdoob := (hB.martingale_indepMultiIto hc fun j ↦ hdσ i j).integral_sq_sSup_abs_Icc_le
      (hB.ae_continuous_indepMultiIto hc fun j ↦ hdσ i j) s
      (hB.memLp_indepMultiIto hc (fun j ↦ hdσ i j) s)
    linarith [hB.integral_sq_indepMultiIto hc (fun j ↦ hdσ i j) s,
      integral_multiItoQuadVar_eq_sum_prod hB (fun j ↦ hdσ i j) s]
  have hdb_sq_int (i : ι) :
      Integrable (fun p : ℝ≥0 × Ω ↦ ((db p.1 p.2).ofLp i) ^ 2) ((timeMeasure s).prod P) :=
    ((hdb i).memLp_timeMeasure s).integrable_sq
  have hdσ_sq_int (i : ι) (j : κ) :
      Integrable (fun p : ℝ≥0 × Ω ↦ (dσ i j p.1 p.2) ^ 2) ((timeMeasure s).prod P) :=
    ((hdσ i j).memLp_timeMeasure s).integrable_sq
  have hE_int : Integrable (fun p : ℝ≥0 × Ω ↦ ‖E p.1 p.2‖ ^ 2) ((timeMeasure s).prod P) :=
    (integrable_sq_norm_of_memLp hE_lp).mono_measure (timeMeasure_prod_mono hsT)
  have hdb_prod_le : ∑ i : ι, ∫ p, ((db p.1 p.2).ofLp i) ^ 2 ∂((timeMeasure s).prod P) ≤
      L ^ 2 * ∫ p, ‖E p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hdb_sq_int i, ← integral_const_mul]
    refine integral_mono_ae (integrable_finsetSum Finset.univ fun i _ ↦ hdb_sq_int i)
      (hE_int.const_mul (L ^ 2)) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
      ((ae_le_timeMeasure s).mono fun _ hu ↦ hu.trans hsT)] with p hp
    have hnorm : ∑ i : ι, ((db p.1 p.2).ofLp i) ^ 2 = ‖db p.1 p.2‖ ^ 2 := sum_ofLp_sq' _
    rw [hnorm, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hdb_le p.1 hp p.2) 2
  have hdσ_prod_le : ∑ i : ι, ∑ j : κ, ∫ p, (dσ i j p.1 p.2) ^ 2 ∂((timeMeasure s).prod P) ≤
      L ^ 2 * ∫ p, ‖E p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) := by
    rw [show ∑ i : ι, ∑ j : κ, ∫ p, (dσ i j p.1 p.2) ^ 2 ∂((timeMeasure s).prod P) =
        ∫ p, ∑ i : ι, ∑ j : κ, (dσ i j p.1 p.2) ^ 2 ∂((timeMeasure s).prod P) by
      rw [integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hdσ_sq_int i j]
      exact Finset.sum_congr rfl fun i _ ↦
        (integral_finsetSum Finset.univ fun j _ ↦ hdσ_sq_int i j).symm, ← integral_const_mul]
    refine integral_mono_ae (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hdσ_sq_int i j) (hE_int.const_mul (L ^ 2))
      (Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
        ((ae_le_timeMeasure s).mono fun _ hu ↦ hu.trans hsT) |>.mono fun p hp ↦ hdσ_le p.1 hp p.2)
  let Svec (ω : Ω) : ℝ := sSup ((fun t ↦ ‖Z t ω‖) '' Set.Icc 0 s)
  have hSvec_lp : MemLp Svec 2 P := by
    refine memLp_sSup_norm_of_pred_cont hZ_pred hZ_cont
      (memLp_finsetSum Finset.univ fun i _ ↦
        (memLp_and_sq_integral_Ioc_le_bi (hdb i) s).1.add (hMsup_lp i)) ?_
    filter_upwards [ae_all_iff.mpr fun i ↦ integrableOn_Ioc_ae_of_bi (hdb i) s,
      ae_all_iff.mpr fun i ↦ hB.ae_continuous_indepMultiIto hc fun j ↦ hdσ i j]
      with ω hdbω hMc u hu
    refine (norm_euclidean_le_sum_abs (Z u ω)).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [hZ i u ω]
    exact (abs_add_le _ _).trans (add_le_add (abs_setIntegral_Ioc_le_abs hu.2 (hdbω i))
      (le_csSup (isCompact_Icc.image (hMc i).abs).bddAbove ⟨u, hu, rfl⟩))
  have hSvec_sq : ∫ ω, Svec ω ^ 2 ∂P ≤ K * ∫ p, ‖E p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) := by
    have hpw : ∀ᵐ ω ∂P, Svec ω ^ 2 ≤ ∑ i : ι, (2 * Aabs i s ω ^ 2 + 2 * Msup i ω ^ 2) := by
      filter_upwards [hZ_cont, ae_all_iff.mpr fun i ↦ integrableOn_Ioc_ae_of_bi (hdb i) s,
        ae_all_iff.mpr fun i ↦ hB.ae_continuous_indepMultiIto hc fun j ↦ hdσ i j]
        with ω hZc hdbω hMc
      have hS_nn : 0 ≤ Svec ω := (norm_nonneg (Z 0 ω)).trans
        (le_csSup (isCompact_Icc.image hZc.norm).bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
      have hsup_le : Svec ω ≤ Real.sqrt (∑ i : ι, (2 * Aabs i s ω ^ 2 + 2 * Msup i ω ^ 2)) := by
        refine csSup_le ⟨‖Z 0 ω‖, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_; rintro _ ⟨u, hu, rfl⟩
        change ‖Z u ω‖ ≤ _
        rw [← Real.sqrt_sq (norm_nonneg (Z u ω)), ← sum_ofLp_sq' (Z u ω)]
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [hZ i u ω]
        have h1 : (A i u ω) ^ 2 ≤ (Aabs i s ω) ^ 2 := by
          rw [← sq_abs (A i u ω)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_setIntegral_Ioc_le_abs hu.2 (hdbω i)) 2
        have h2 : (M i u ω) ^ 2 ≤ (Msup i ω) ^ 2 := by
          rw [← sq_abs (M i u ω)]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (le_csSup (isCompact_Icc.image (hMc i).abs).bddAbove ⟨u, hu, rfl⟩) 2
        nlinarith [sq_nonneg (A i u ω - M i u ω)]
      exact (pow_le_pow_left₀ hS_nn hsup_le 2).trans_eq
        (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity))
    have hrhs_int (i : ι) : Integrable (fun ω ↦ 2 * Aabs i s ω ^ 2 + 2 * Msup i ω ^ 2) P :=
      ((memLp_and_sq_integral_Ioc_le_bi (hdb i) s).1.integrable_sq.const_mul 2).add
        ((hMsup_lp i).integrable_sq.const_mul 2)
    have hnn_db : 0 ≤ ∑ i : ι, ∫ p, ((db p.1 p.2).ofLp i) ^ 2 ∂((timeMeasure s).prod P) :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    calc ∫ ω, Svec ω ^ 2 ∂P
        ≤ ∫ ω, ∑ i : ι, (2 * Aabs i s ω ^ 2 + 2 * Msup i ω ^ 2) ∂P :=
          integral_mono_ae hSvec_lp.integrable_sq
            (integrable_finsetSum Finset.univ fun i _ ↦ hrhs_int i) hpw
      _ = ∑ i : ι, (2 * ∫ ω, Aabs i s ω ^ 2 ∂P + 2 * ∫ ω, Msup i ω ^ 2 ∂P) := by
          rw [integral_finsetSum Finset.univ fun i _ ↦ hrhs_int i]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [integral_add ((memLp_and_sq_integral_Ioc_le_bi (hdb i) s).1.integrable_sq.const_mul
              2) ((hMsup_lp i).integrable_sq.const_mul 2), integral_const_mul, integral_const_mul]
      _ ≤ ∑ i : ι, (2 * ((s : ℝ) * ∫ p, ((db p.1 p.2).ofLp i) ^ 2 ∂((timeMeasure s).prod P)) +
            2 * (4 * ∑ j : κ, ∫ p, (dσ i j p.1 p.2) ^ 2 ∂((timeMeasure s).prod P))) :=
          Finset.sum_le_sum fun i _ ↦ add_le_add
            (mul_le_mul_of_nonneg_left (memLp_and_sq_integral_Ioc_le_bi (hdb i) s).2.2
              (by norm_num))
            (mul_le_mul_of_nonneg_left (hMsup_sq i) (by norm_num))
      _ = 2 * (s : ℝ) * (∑ i : ι, ∫ p, ((db p.1 p.2).ofLp i) ^ 2 ∂((timeMeasure s).prod P)) +
            8 * ∑ i : ι, ∑ j : κ, ∫ p, (dσ i j p.1 p.2) ^ 2 ∂((timeMeasure s).prod P) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum]; ring
      _ ≤ 2 * (T : ℝ) * (L ^ 2 * ∫ p, ‖E p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P)) +
            8 * (L ^ 2 * ∫ p, ‖E p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P)) := by
          have h1 := mul_le_mul_of_nonneg_right
            (by linarith [NNReal.coe_le_coe.mpr hsT] : 2 * (s : ℝ) ≤ 2 * (T : ℝ)) hnn_db
          have h2 := mul_le_mul_of_nonneg_left hdb_prod_le (by positivity : (0 : ℝ) ≤ 2 * (T : ℝ))
          have h3 := mul_le_mul_of_nonneg_left hdσ_prod_le (by norm_num : (0 : ℝ) ≤ 8)
          linarith
      _ = K * ∫ p, ‖E p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) := by dsimp only [K]; ring
  have hZs_le : ∀ᵐ ω ∂P, ‖Z s ω‖ ≤ Svec ω := hZ_cont.mono fun _ hω ↦
    le_csSup (isCompact_Icc.image hω.norm).bddAbove ⟨s, ⟨zero_le, le_rfl⟩, rfl⟩
  have hZs_lp : MemLp (Z s) 2 P :=
    hSvec_lp.mono (((hZ_pred.stronglyAdapted s).mono (ℱ.le s)).aestronglyMeasurable)
      (hZs_le.mono fun _ hω ↦ by rw [Real.norm_of_nonneg ((norm_nonneg _).trans hω)]; exact hω)
  refine ⟨hZs_lp, (integral_mono_ae (integrable_sq_norm_of_memLp hZs_lp) hSvec_lp.integrable_sq
    (hZs_le.mono fun _ hω ↦ pow_le_pow_left₀ (norm_nonneg _) hω 2)).trans hSvec_sq,
    hSvec_lp, hSvec_sq⟩

private lemma isStronglyPredictable_clamp [Finite ι]
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ ι} (hZ : IsStronglyPredictable ℱ Z) (T : ℝ≥0) :
    IsStronglyPredictable ℱ (fun t ω ↦ Z (min t T) ω) := by
  classical
  have := Fintype.ofFinite ι
  refine isStronglyPredictable_euclidean_iff.mpr fun i ↦ ?_
  have hZi := (isStronglyPredictable_euclidean_iff.mp hZ) i
  have hgt_p : IsStronglyPredictable ℱ (fun t ω ↦ if T < t then (Z T ω).ofLp i else 0) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hZT : Measurable[ℱ T] (fun ω ↦ (Z T ω).ofLp i) := (hZi.stronglyAdapted T).measurable
    refine Measurable.stronglyMeasurable fun A hA ↦ ?_
    change MeasurableSet[ℱ.predictable]
      ((fun p : ℝ≥0 × Ω ↦ if T < p.1 then (Z T p.2).ofLp i else 0) ⁻¹' A)
    rw [show (fun p : ℝ≥0 × Ω ↦ if T < p.1 then (Z T p.2).ofLp i else 0) ⁻¹' A =
        (Set.Ioi T ×ˢ ((fun ω ↦ (Z T ω).ofLp i) ⁻¹' A)) ∪
          (if (0 : ℝ) ∈ A then Set.Iic T ×ˢ Set.univ else ∅) by
      ext ⟨t, ω⟩; by_cases ht : T < t <;> by_cases h0 : (0 : ℝ) ∈ A <;>
        simp [ht, h0, not_le_of_gt, le_of_not_gt]]
    refine (measurableSet_predictable_Ioi_prod (hZT hA)).union ?_
    by_cases h0 : (0 : ℝ) ∈ A
    · rw [ite_eq_left h0]; exact measurableSet_predictable_Iic_univ ℱ T
    · rw [ite_eq_right h0]; exact MeasurableSet.empty
  rw [show (fun t ω ↦ (Z (min t T) ω).ofLp i) = fun t ω ↦
      (if t ≤ T then (Z t ω).ofLp i else 0) + (if T < t then (Z T ω).ofLp i else 0) by
    ext t ω; by_cases ht : t ≤ T
    · rw [min_eq_left ht, ite_eq_left ht, ite_eq_right (not_lt.mpr ht), add_zero]
    · have hgt := lt_of_not_ge ht
      rw [min_eq_right hgt.le, ite_eq_right ht, ite_eq_left hgt, zero_add]]
  exact (isStronglyPredictable_clip hZi T).add hgt_p

private lemma picard_series_limit [Fintype ι] [IsProbabilityMeasure P]
    {T : ℝ≥0} {ξ : Ω → EuclideanSpace ℝ ι} (hξ_sm : StronglyMeasurable[ℱ 0] ξ)
    (hξ_lp : MemLp ξ 2 P) {Y : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hY0 : Y 0 = fun _ ω ↦ ξ ω)
    (hY_pred : ∀ m, IsStronglyPredictable ℱ (Y m))
    (hY_cont : ∀ m, ∀ᵐ ω ∂P, Continuous (fun t ↦ Y m t ω))
    (hS_lp : ∀ m, MemLp (fun ω ↦ sSup ((fun t ↦ ‖Y (m + 1) t ω - Y m t ω‖) '' Set.Icc 0 T)) 2 P)
    {M₀ K : ℝ} (hM₀ : 0 ≤ M₀) (hK : 0 ≤ K)
    (hS_sq : ∀ m, ∫ ω, sSup ((fun t ↦ ‖Y (m + 1) t ω - Y m t ω‖) '' Set.Icc 0 T) ^ 2 ∂P ≤
      M₀ * (K * (T : ℝ)) ^ m / (m.factorial : ℝ)) :
    ∃ (X : ℝ≥0 → Ω → EuclideanSpace ℝ ι) (rem : ℕ → Ω → ℝ),
      IsStronglyPredictable ℱ X ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
      (∀ t ω, X t ω = X (min t T) ω) ∧
      MemLp (fun ω ↦ sSup ((fun t ↦ ‖X t ω‖) '' Set.Icc 0 T)) 2 P ∧
      MemLp (Function.uncurry X) 2 ((timeMeasure T).prod P) ∧
      (∀ t ≤ T, MemLp (X t) 2 P) ∧ (∀ N, MemLp (rem N) 2 P) ∧
      Tendsto (fun N : ℕ ↦ ∫ ω, rem N ω ^ 2 ∂P) atTop (𝓝 0) ∧
      (∀ᵐ ω ∂P, ∀ N : ℕ, ∀ s ∈ Set.Icc 0 T, ‖Y N s ω - X s ω‖ ≤ rem N ω) := by
  let Δ (m : ℕ) (t : ℝ≥0) (ω : Ω) := Y (m + 1) t ω - Y m t ω
  let X (t : ℝ≥0) (ω : Ω) := ξ ω + ∑' m : ℕ, Δ m (min t T) ω
  let S (m : ℕ) (ω : Ω) := sSup ((fun t ↦ ‖Δ m t ω‖) '' Set.Icc 0 T)
  let rem (N : ℕ) (ω : Ω) := (∑' m : ℕ, S m ω) - ∑ m ∈ Finset.range N, S m ω
  have hΔ_pred (m : ℕ) : IsStronglyPredictable ℱ (Δ m) := (hY_pred (m + 1)).sub (hY_pred m)
  have hΔ_cont (m : ℕ) : ∀ᵐ ω ∂P, Continuous (fun t ↦ Δ m t ω) :=
    ((hY_cont (m + 1)).and (hY_cont m)).mono fun _ ⟨h1, h2⟩ ↦ h1.sub h2
  have htsum_ne_top : (∑' m : ℕ, eLpNorm (S m) 2 P) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum fun m ↦
      eLpNorm_two_le_ofReal_sqrt' (hS_lp m) (by positivity) (hS_sq m)) ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.sqrt_nonneg _)
      (summable_sqrt_mul_pow_div_fact M₀ (K * (T : ℝ)) hM₀ (by positivity))]
    exact ENNReal.ofReal_lt_top
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  let g (m : ℕ) : Lp ℝ 2 P := (hS_lp m).toLp (S m)
  have hg_ne_top : (∑' m : ℕ, ‖g m‖ₑ) ≠ ⊤ := by simpa only [g, Lp.eNorm_toLp] using htsum_ne_top
  let Stot (ω : Ω) : ℝ := ∑' m : ℕ, S m ω
  have hStot_lp : MemLp Stot 2 P := (Lp.memLp (∑' m : ℕ, g m)).ae_eq (by
    filter_upwards [Lp.coeFn_tsum hg_ne_top, ae_all_iff.mpr fun m ↦ (hS_lp m).coeFn_toLp]
      with ω h1 h2; exact h1.trans (tsum_congr h2))
  have hae_env : ∀ᵐ ω ∂P, (∀ m, Continuous (fun t ↦ Δ m t ω)) ∧
      (∀ m, 0 ≤ S m ω ∧ ∀ s ∈ Set.Icc 0 T, ‖Δ m s ω‖ ≤ S m ω) ∧ Summable (fun m ↦ S m ω) := by
    filter_upwards [ae_all_iff.mpr hΔ_cont,
      summable_norm_of_tsum_eLpNorm_ne_top one_le_two htsum_ne_top] with ω hcΔ hsum_n
    have hS_props (m : ℕ) : 0 ≤ S m ω ∧ ∀ s ∈ Set.Icc 0 T, ‖Δ m s ω‖ ≤ S m ω := by
      have hbdd : BddAbove ((fun t ↦ ‖Δ m t ω‖) '' Set.Icc 0 T) :=
        (isCompact_Icc.image (hcΔ m).norm).bddAbove
      exact ⟨(norm_nonneg (Δ m 0 ω)).trans (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩),
        fun s hs ↦ le_csSup hbdd ⟨s, hs, rfl⟩⟩
    exact ⟨hcΔ, hS_props, hsum_n.congr fun m ↦ Real.norm_of_nonneg (hS_props m).1⟩
  have hX_pred : IsStronglyPredictable ℱ X := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (isStronglyPredictable_euclidean_iff.mpr fun i ↦
      ((brownianIntegrable_const_iff (P := P)).mpr ⟨(stronglyMeasurable_euclidean_iff.mp hξ_sm) i,
        (memLp_two_euclidean_iff.mp hξ_lp) i⟩).isStronglyPredictable).add
      (StronglyMeasurable.tsum fun m ↦ isStronglyPredictable_clamp (hΔ_pred m) T)
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := hae_env.mono fun ω ⟨hcΔ, hS_bds, hS_sum⟩ ↦
    continuous_const.add (continuous_tsum
      (fun m ↦ (hcΔ m).comp (continuous_id.min continuous_const)) hS_sum
      fun m t ↦ (hS_bds m).2 (min t T) ⟨zero_le, min_le_right t T⟩)
  have hrem_lp (N : ℕ) : MemLp (rem N) 2 P :=
    hStot_lp.sub (memLp_finsetSum (Finset.range N) fun m _ ↦ hS_lp m)
  have hiter_sum (N : ℕ) (t : ℝ≥0) (ω : Ω) : Y N t ω = ξ ω + ∑ m ∈ Finset.range N, Δ m t ω := by
    induction N with
    | zero => simp [hY0]
    | succ N ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih]; dsimp only [Δ]; abel
  have hae_rem : ∀ᵐ ω ∂P, ∀ N : ℕ, 0 ≤ rem N ω ∧ rem N ω ≤ Stot ω ∧
      ∀ s ∈ Set.Icc 0 T, ‖X s ω‖ ≤ ‖ξ ω‖ + Stot ω ∧ ‖Y N s ω - X s ω‖ ≤ rem N ω := by
    filter_upwards [hae_env] with ω ⟨_, hS_bds, hS_sum⟩ N
    refine ⟨sub_nonneg.mpr (hS_sum.sum_le_tsum (Finset.range N) fun m _ ↦ (hS_bds m).1),
      sub_le_self _ (Finset.sum_nonneg fun m _ ↦ (hS_bds m).1), fun s hs ↦ ?_⟩
    have hΔ_le (m : ℕ) : ‖Δ m s ω‖ ≤ S m ω := (hS_bds m).2 s hs
    have hΔ_sum_n := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hΔ_le hS_sum
    have hXs_eq : X s ω = ξ ω + ∑' m : ℕ, Δ m s ω := by simp only [X, min_eq_left hs.2]
    refine ⟨by rw [hXs_eq]; exact (norm_add_le _ _).trans (add_le_add_right
      ((norm_tsum_le_tsum_norm hΔ_sum_n).trans (hΔ_sum_n.tsum_le_tsum hΔ_le hS_sum)) _), ?_⟩
    have hdiff_eq : X s ω - Y N s ω = ∑' k : ℕ, Δ (k + N) s ω := by
      rw [hXs_eq, hiter_sum N s ω, ← hΔ_sum_n.of_norm.sum_add_tsum_nat_add N]; abel
    have htail_S : ∑' k : ℕ, S (k + N) ω = rem N ω := by
      dsimp only [rem, Stot]; linarith [hS_sum.sum_add_tsum_nat_add N]
    rw [norm_sub_rev, hdiff_eq, ← htail_S]
    have hΔ_shift : Summable (fun k : ℕ ↦ ‖Δ (k + N) s ω‖) :=
      (summable_nat_add_iff (f := fun m ↦ ‖Δ m s ω‖) N).mpr hΔ_sum_n
    have hS_shift : Summable (fun k : ℕ ↦ S (k + N) ω) :=
      (summable_nat_add_iff (f := fun m ↦ S m ω) N).mpr hS_sum
    exact (norm_tsum_le_tsum_norm hΔ_shift).trans
      (hΔ_shift.tsum_le_tsum (fun k ↦ hΔ_le (k + N)) hS_shift)
  have hdom_lp : MemLp (fun ω ↦ ‖ξ ω‖ + Stot ω) 2 P := hξ_lp.norm.add hStot_lp
  have hrem_tendsto : Tendsto (fun N : ℕ ↦ ∫ ω, rem N ω ^ 2 ∂P) atTop (𝓝 0) := by
    have hlim := tendsto_integral_of_dominated_convergence (bound := fun ω ↦ Stot ω ^ 2)
      (fun N ↦ (hrem_lp N).integrable_sq.aestronglyMeasurable) hStot_lp.integrable_sq
      (fun N ↦ hae_rem.mono fun ω hω ↦ by
        obtain ⟨hnn, hle, _⟩ := hω N; rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ hnn hle 2)
      (hae_env.mono fun ω ⟨_, _, hS_sum⟩ ↦ by
        have ht : Tendsto (fun N ↦ rem N ω) atTop (𝓝 0) := by
          simpa only [rem, sub_self] using
            (tendsto_const_nhds (x := ∑' m : ℕ, S m ω)).sub hS_sum.hasSum.tendsto_sum_nat
        simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using ht.pow 2)
    rwa [integral_const, smul_zero] at hlim
  refine ⟨X, rem, hX_pred, hX_cont, fun t ω ↦ by simp only [X, min_eq_left (min_le_right t T)],
    memLp_sSup_norm_of_pred_cont hX_pred hX_cont hdom_lp
      (hae_rem.mono fun ω hω s hs ↦ ((hω 0).2.2 s hs).1), ?_,
    fun t ht ↦ hdom_lp.mono (((hX_pred.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable)
      (hae_rem.mono fun ω hω ↦ by
        have hb0 := ((hω 0).2.2 t ⟨zero_le, ht⟩).1
        rw [Real.norm_of_nonneg ((norm_nonneg _).trans hb0)]; exact hb0),
    hrem_lp, hrem_tendsto, hae_rem.mono fun ω hω N s hs ↦ ((hω N).2.2 s hs).2⟩
  refine (hdom_lp.comp_snd (timeMeasure T)).mono
    ((hX_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (ae_le_timeMeasure T),
    Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hae_rem] with p hp1 hp2
  have hb0 := ((hp2 0).2.2 p.1 ⟨zero_le, hp1⟩).1
  rw [Function.uncurry_apply_pair, Real.norm_of_nonneg ((norm_nonneg _).trans hb0)]; exact hb0

private lemma picard_core_existence [Fintype ι]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (T : ℝ≥0) {ξ : Ω → EuclideanSpace ℝ ι}
    (hξ_sm : StronglyMeasurable[ℱ 0] ξ) (hξ_lp : MemLp ξ 2 P)
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → Matrix ι κ ℝ}
    (hb_meas : Measurable (Function.uncurry b))
    (hσ_meas : ∀ i j, Measurable (fun p : ℝ≥0 × EuclideanSpace ℝ ι ↦ σ p.1 p.2 i j))
    {C₀ L : ℝ} (hb0 : ∀ s ≤ T, ‖b s 0‖ ≤ C₀) (hσ0 : ∀ s ≤ T, frobNorm (σ s 0) ≤ C₀)
    (hb_lip : ∀ s ≤ T, ∀ x y, ‖b s x - b s y‖ ≤ L * ‖x - y‖)
    (hσ_lip : ∀ s ≤ T, ∀ x y, frobNorm (σ s x - σ s y) ≤ L * ‖x - y‖) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ ι,
      IsStronglyPredictable ℱ X ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
      (∀ t ω, X t ω = X (min t T) ω) ∧
      (∀ i, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (b s (X s ω)).ofLp i) (Set.Iic T) nnvolume) ∧
      (∀ i j, BrownianIntegrable ℱ P (fun s ω ↦ if s ≤ T then σ s (X s ω) i j else 0)) ∧
      (∀ i, ∀ᵐ ω ∂P, ∀ t ≤ T, (X t ω).ofLp i = (ξ ω).ofLp i +
        (∫ s in Set.Iic t, (b s (X s ω)).ofLp i ∂nnvolume) +
        multiLocalItoIntegral hB (fun j s ω' ↦ if s ≤ T then σ s (X s ω') i j else 0) t ω) ∧
      MemLp (fun ω ↦ sSup ((fun t ↦ ‖X t ω‖) '' Set.Icc 0 T)) 2 P := by
  have := hB.isProbabilityMeasure
  let bc (s : ℝ≥0) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := if s ≤ T then b s x else 0
  let σc (i : ι) (j : κ) (s : ℝ≥0) (x : EuclideanSpace ℝ ι) : ℝ := if s ≤ T then σ s x i j else 0
  let step (Y : ℝ≥0 → Ω → EuclideanSpace ℝ ι) : ℝ≥0 → Ω → EuclideanSpace ℝ ι :=
    fun t ω ↦ WithLp.toLp 2 fun i : ι ↦
      (ξ ω).ofLp i + (∫ s in Set.Ioc 0 t, (bc s (Y s ω)).ofLp i ∂nnvolume) +
        indepMultiIto hB (fun j s ω' ↦ σc i j s (Y s ω')) t ω
  let Y : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ ι := Nat.rec (fun _ ω ↦ ξ ω) fun _ prev ↦ step prev
  have hbc_bi {Z : ℝ≥0 → Ω → EuclideanSpace ℝ ι} (hZ_pred : IsStronglyPredictable ℱ Z)
      (hZ_lp : MemLp (Function.uncurry Z) 2 ((timeMeasure T).prod P)) (i : ι) :
      BrownianIntegrable ℱ P (fun s ω ↦ (bc s (Z s ω)).ofLp i) := by
    rw [show (fun s ω ↦ (bc s (Z s ω)).ofLp i) = fun s ω ↦ if s ≤ T then (b s (Z s ω)).ofLp i
      else 0 by ext s ω; by_cases hs : s ≤ T <;> simp [bc, hs]]
    refine brownianIntegrable_clip_of_growth (C₀ := C₀) (L := L) hZ_lp
      ((isStronglyPredictable_euclidean_iff.mp
        (isStronglyPredictable_comp_pair hb_meas hZ_pred)) i) fun s hs ω ↦ ?_
    have hcoord : |(b s (Z s ω)).ofLp i| ≤ ‖b s (Z s ω)‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (b s (Z s ω)) i
    have htri : ‖b s (Z s ω)‖ ≤ ‖b s 0‖ + ‖b s (Z s ω) - b s 0‖ := by
      simpa only [add_sub_cancel] using norm_add_le (b s 0) (b s (Z s ω) - b s 0)
    have hlip := hb_lip s hs (Z s ω) 0; rw [sub_zero] at hlip; linarith [hb0 s hs]
  have hσc_bi {Z : ℝ≥0 → Ω → EuclideanSpace ℝ ι} (hZ_pred : IsStronglyPredictable ℱ Z)
      (hZ_lp : MemLp (Function.uncurry Z) 2 ((timeMeasure T).prod P)) (i : ι) (j : κ) :
      BrownianIntegrable ℱ P (fun s ω ↦ σc i j s (Z s ω)) := by
    refine brownianIntegrable_clip_of_growth (C₀ := C₀) (L := L) hZ_lp
      (isStronglyPredictable_comp_pair (hσ_meas i j) hZ_pred) fun s hs ω ↦ ?_
    have h1 := abs_entry_le_frobNorm (σ s (Z s ω)) i j
    have h2 : frobNorm (σ s (Z s ω)) ≤ frobNorm (σ s 0) + frobNorm (σ s (Z s ω) - σ s 0) := by
      simpa only [add_sub_cancel] using frobNorm_add_le (σ s 0) (σ s (Z s ω) - σ s 0)
    have hlip := hσ_lip s hs (Z s ω) 0; rw [sub_zero] at hlip; linarith [hσ0 s hs]
  have hstep_reg {Z : ℝ≥0 → Ω → EuclideanSpace ℝ ι} (hZ_pred : IsStronglyPredictable ℱ Z)
      (hZ_lp : MemLp (Function.uncurry Z) 2 ((timeMeasure T).prod P)) :
      IsStronglyPredictable ℱ (step Z) ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ step Z t ω)) ∧
      (∀ s ≤ T, MemLp (step Z s) 2 P) ∧
      MemLp (fun ω ↦ sSup ((fun t ↦ ‖step Z t ω‖) '' Set.Icc 0 T)) 2 P ∧
      MemLp (Function.uncurry (step Z)) 2 ((timeMeasure T).prod P) := by
    have hpred : IsStronglyPredictable ℱ (step Z) := isStronglyPredictable_euclidean_iff.mpr fun i ↦
      ((((brownianIntegrable_const_iff (P := P)).mpr ⟨(stronglyMeasurable_euclidean_iff.mp hξ_sm) i,
        (memLp_two_euclidean_iff.mp hξ_lp) i⟩).isStronglyPredictable).add
        (isStronglyPredictable_integral_Ioc (hbc_bi hZ_pred hZ_lp i).isStronglyPredictable)).add
        (hB.isStronglyPredictable_indepMultiIto hc fun j ↦ hσc_bi hZ_pred hZ_lp i j)
    have hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ step Z t ω) := ae_continuous_euclidean_iff.mpr fun i ↦
      ((ae_continuous_setIntegral_Ioc_bi (hbc_bi hZ_pred hZ_lp i)).and
        (hB.ae_continuous_indepMultiIto hc fun j ↦ hσc_bi hZ_pred hZ_lp i j)).mono
        fun _ ⟨h1, h2⟩ ↦ (continuous_const.add h1).add h2
    have hmem (s : ℝ≥0) : MemLp (step Z s) 2 P := memLp_two_euclidean_iff.mpr fun i ↦
      ((memLp_two_euclidean_iff.mp hξ_lp) i |>.add
        (memLp_and_sq_integral_Ioc_le_bi (hbc_bi hZ_pred hZ_lp i) s).2.1).add
        (hB.memLp_indepMultiIto hc (fun j ↦ hσc_bi hZ_pred hZ_lp i j) s)
    have hsup_lp : MemLp (fun ω ↦ sSup ((fun t ↦ ‖step Z t ω‖) '' Set.Icc 0 T)) 2 P := by
      refine memLp_sSup_norm_of_pred_cont hpred hcont (memLp_finsetSum Finset.univ fun i _ ↦
        (((memLp_two_euclidean_iff.mp hξ_lp) i).norm.add
          (memLp_and_sq_integral_Ioc_le_bi (hbc_bi hZ_pred hZ_lp i) T).1).add
          ((hB.martingale_indepMultiIto hc fun j ↦ hσc_bi hZ_pred hZ_lp i j).memLp_sSup_abs_Icc
            (hB.ae_continuous_indepMultiIto hc fun j ↦ hσc_bi hZ_pred hZ_lp i j) T
            (hB.memLp_indepMultiIto hc (fun j ↦ hσc_bi hZ_pred hZ_lp i j) T))) ?_
      filter_upwards [ae_all_iff.mpr fun i ↦ integrableOn_Ioc_ae_of_bi (hbc_bi hZ_pred hZ_lp i) T,
        ae_all_iff.mpr fun i ↦ hB.ae_continuous_indepMultiIto hc fun j ↦ hσc_bi hZ_pred hZ_lp i j]
        with ω hbω hMc s hs
      refine (norm_euclidean_le_sum_abs (step Z s ω)).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      have hA_le := abs_setIntegral_Ioc_le_abs hs.2 (hbω i)
      have hM_le := le_csSup (isCompact_Icc.image (hMc i).abs).bddAbove ⟨s, hs, rfl⟩
      have h1 := abs_add_le ((ξ ω).ofLp i + ∫ u in Set.Ioc 0 s, (bc u (Z u ω)).ofLp i ∂nnvolume)
        (indepMultiIto hB (fun j u ω' ↦ σc i j u (Z u ω')) s ω)
      have h2 := abs_add_le ((ξ ω).ofLp i) (∫ u in Set.Ioc 0 s, (bc u (Z u ω)).ofLp i ∂nnvolume)
      simp only [step, Pi.add_apply, Real.norm_eq_abs]; linarith
    refine ⟨hpred, hcont, fun s _ ↦ hmem s, hsup_lp, (hsup_lp.comp_snd (timeMeasure T)).mono
      ((hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable) ?_⟩
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (ae_le_timeMeasure T),
      Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hcont] with p hp hcp
    have hle := le_csSup (isCompact_Icc.image hcp.norm).bddAbove ⟨p.1, ⟨zero_le, hp⟩, rfl⟩
    rw [Function.uncurry_apply_pair, Real.norm_of_nonneg ((norm_nonneg _).trans hle)]; exact hle
  have hY_reg (m : ℕ) : IsStronglyPredictable ℱ (Y m) ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ Y m t ω)) ∧
      (∀ s ≤ T, MemLp (Y m s) 2 P) ∧
      MemLp (fun ω ↦ sSup ((fun t ↦ ‖Y m t ω‖) '' Set.Icc 0 T)) 2 P ∧
      MemLp (Function.uncurry (Y m)) 2 ((timeMeasure T).prod P) := by
    induction m with
    | zero =>
      exact ⟨isStronglyPredictable_euclidean_iff.mpr fun i ↦
        ((brownianIntegrable_const_iff (P := P)).mpr ⟨(stronglyMeasurable_euclidean_iff.mp hξ_sm) i,
          (memLp_two_euclidean_iff.mp hξ_lp) i⟩).isStronglyPredictable,
        .of_forall fun _ ↦ continuous_const, fun _ _ ↦ hξ_lp,
        hξ_lp.norm.ae_eq (.of_forall fun _ ↦ by
          simp [Y, (Set.nonempty_Icc.mpr (zero_le : (0 : ℝ≥0) ≤ T)).image_const]),
        hξ_lp.comp_snd (timeMeasure T)⟩
    | succ m ih => exact hstep_reg ih.1 ih.2.2.2.2
  have hstep_sub {Z₁ Z₂ : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
      (hZ₁_p : IsStronglyPredictable ℱ Z₁)
      (hZ₁_l : MemLp (Function.uncurry Z₁) 2 ((timeMeasure T).prod P))
      (hZ₂_p : IsStronglyPredictable ℱ Z₂)
      (hZ₂_l : MemLp (Function.uncurry Z₂) 2 ((timeMeasure T).prod P)) {s : ℝ≥0} (hs : s ≤ T) :
      let K : ℝ := 2 * (T : ℝ) * L ^ 2 + 8 * L ^ 2
      MemLp (fun ω ↦ step Z₁ s ω - step Z₂ s ω) 2 P ∧
      ∫ ω, ‖step Z₁ s ω - step Z₂ s ω‖ ^ 2 ∂P ≤
        K * ∫ p, ‖Z₁ p.1 p.2 - Z₂ p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) ∧
      MemLp (fun ω ↦ sSup ((fun t ↦ ‖step Z₁ t ω - step Z₂ t ω‖) '' Set.Icc 0 s)) 2 P ∧
      ∫ ω, sSup ((fun t ↦ ‖step Z₁ t ω - step Z₂ t ω‖) '' Set.Icc 0 s) ^ 2 ∂P ≤
        K * ∫ p, ‖Z₁ p.1 p.2 - Z₂ p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) := by
    let db (u : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ ι := bc u (Z₁ u ω) - bc u (Z₂ u ω)
    let dσ (i : ι) (j : κ) (u : ℝ≥0) (ω : Ω) : ℝ := σc i j u (Z₁ u ω) - σc i j u (Z₂ u ω)
    let D' (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i : ι ↦
      (∫ u in Set.Ioc 0 t, (db u ω).ofLp i ∂nnvolume) + indepMultiIto hB (fun j ↦ dσ i j) t ω
    have hD'_eq : (fun t ω ↦ step Z₁ t ω - step Z₂ t ω) ≡ᵐ[P] D' := by
      filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
          (hB.coord_isFilteredPreBrownianReal j).itoIntegral_sub_indist (hc j)
            (hσc_bi hZ₁_p hZ₁_l i j) (hσc_bi hZ₂_p hZ₂_l i j),
        ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k : ℕ ↦
          integrableOn_Ioc_ae_of_bi (hbc_bi hZ₁_p hZ₁_l i) k,
        ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k : ℕ ↦
          integrableOn_Ioc_ae_of_bi (hbc_bi hZ₂_p hZ₂_l i) k] with ω hsub h1 h2 t
      ext i; obtain ⟨k, hk⟩ := exists_nat_ge t
      have hI_eq : indepMultiIto hB (fun j ↦ dσ i j) t ω =
          indepMultiIto hB (fun j u ω' ↦ σc i j u (Z₁ u ω')) t ω -
            indepMultiIto hB (fun j u ω' ↦ σc i j u (Z₂ u ω')) t ω := by
        simp only [indepMultiIto_apply, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ hsub i j t
      simp only [step, D', PiLp.sub_apply, db, hI_eq,
        integral_sub ((h1 i k).mono_set (Set.Ioc_subset_Ioc_right hk))
          ((h2 i k).mono_set (Set.Ioc_subset_Ioc_right hk))]
      ring
    have hbd := picard_diff_sup_bound hB hc hs (Z := D')
      (fun i ↦ (hbc_bi hZ₁_p hZ₁_l i).sub (hbc_bi hZ₂_p hZ₂_l i))
      (fun i j ↦ (hσc_bi hZ₁_p hZ₁_l i j).sub (hσc_bi hZ₂_p hZ₂_l i j)) (fun _ _ _ ↦ rfl)
      (L := L) (E := fun u ω ↦ Z₁ u ω - Z₂ u ω) (hZ₁_l.sub hZ₂_l)
      (fun u hu ω ↦ by simp only [db, bc, ite_eq_left hu]; exact hb_lip u hu _ _)
      (fun u hu ω ↦ by
        have hsq := pow_le_pow_left₀ (frobNorm_nonneg _) (hσ_lip u hu (Z₁ u ω) (Z₂ u ω)) 2
        rw [frobNorm_sq, mul_pow] at hsq
        exact (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          simp only [Pi.sub_apply, Matrix.sub_apply, σc, ite_eq_left hu]).trans_le hsq)
    have hae : (fun ω ↦ step Z₁ s ω - step Z₂ s ω) =ᵐ[P] D' s := hD'_eq.mono fun _ hω ↦ hω s
    have hsup_ae : (fun ω ↦ sSup ((fun t ↦ ‖step Z₁ t ω - step Z₂ t ω‖) '' Set.Icc 0 s)) =ᵐ[P]
        fun ω ↦ sSup ((fun t ↦ ‖D' t ω‖) '' Set.Icc 0 s) :=
      hD'_eq.mono fun _ hω ↦ congrArg sSup (Set.image_congr fun t _ ↦ congrArg norm (hω t))
    refine ⟨hbd.1.ae_eq hae.symm, ?_, hbd.2.2.1.ae_eq hsup_ae.symm, ?_⟩
    · rw [integral_congr_ae (hae.mono fun _ hω ↦ congrArg (fun v ↦ ‖v‖ ^ 2) hω)]; exact hbd.2.1
    · rw [integral_congr_ae (hsup_ae.mono fun _ hω ↦ congrArg (fun x ↦ x ^ 2) hω)]; exact hbd.2.2.2
  let Δ (m : ℕ) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ ι := Y (m + 1) t ω - Y m t ω
  let S (m : ℕ) (ω : Ω) : ℝ := sSup ((fun t ↦ ‖Δ m t ω‖) '' Set.Icc 0 T)
  have hS_lp (m : ℕ) : MemLp (S m) 2 P := by
    cases m with
    | zero =>
      refine memLp_sSup_norm_of_pred_cont (Z := Δ 0) ((hY_reg 1).1.sub (hY_reg 0).1)
        (((hY_reg 1).2.1.and (hY_reg 0).2.1).mono fun _ ⟨h1, h2⟩ ↦ h1.sub h2)
        ((hY_reg 1).2.2.2.1.add hξ_lp.norm) ?_
      filter_upwards [(hY_reg 1).2.1] with ω h1 s hs
      have hle := le_csSup (isCompact_Icc.image h1.norm).bddAbove ⟨s, hs, rfl⟩
      have htri := norm_sub_le (Y 1 s ω) (ξ ω)
      change ‖Y 1 s ω - ξ ω‖ ≤ sSup ((fun t ↦ ‖Y 1 t ω‖) '' Set.Icc 0 T) + ‖ξ ω‖; linarith
    | succ m => exact (hstep_sub (hY_reg (m + 1)).1 (hY_reg (m + 1)).2.2.2.2
        (hY_reg m).1 (hY_reg m).2.2.2.2 le_rfl).2.2.1
  let K : ℝ := 2 * (T : ℝ) * L ^ 2 + 8 * L ^ 2
  have hK_nn : 0 ≤ K := by positivity
  let M₀ : ℝ := ∫ ω, S 0 ω ^ 2 ∂P
  have hdecay : ∀ m : ℕ,
      (∀ s ≤ T, ∫ ω, ‖Δ m s ω‖ ^ 2 ∂P ≤ M₀ * (K * (s : ℝ)) ^ m / (m.factorial : ℝ)) ∧
        ∫ ω, S m ω ^ 2 ∂P ≤ M₀ * (K * (T : ℝ)) ^ m / (m.factorial : ℝ) := by
    intro m; induction m with
    | zero =>
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      refine ⟨fun s hs ↦ integral_mono_ae
        (integrable_sq_norm_of_memLp (((hY_reg 1).2.2.1 s hs).sub ((hY_reg 0).2.2.1 s hs)))
        (hS_lp 0).integrable_sq (((hY_reg 1).2.1.and (hY_reg 0).2.1).mono fun _ ⟨h1, h2⟩ ↦
          pow_le_pow_left₀ (norm_nonneg _) (le_csSup (isCompact_Icc.image (h1.sub h2).norm).bddAbove
            ⟨s, ⟨zero_le, hs⟩, rfl⟩) 2), le_rfl⟩
    | succ m ih =>
      have hprod_le (s : ℝ≥0) (hs : s ≤ T) :
          ∫ p, ‖Δ m p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) ≤
            M₀ * K ^ m * (s : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
        have hΔm_tm : Integrable (fun p : ℝ≥0 × Ω ↦ ‖Δ m p.1 p.2‖ ^ 2)
            ((timeMeasure s).prod P) := integrable_sq_norm_of_memLp
          (((hY_reg (m + 1)).2.2.2.2.sub (hY_reg m).2.2.2.2).mono_measure
            (timeMeasure_prod_mono hs))
        rw [integral_prod _ hΔm_tm, timeMeasure_eq_nnvolume_restrict]
        have hpow_int : IntegrableOn (fun u : ℝ≥0 ↦ (u : ℝ) ^ m) (Set.Ioc 0 s) nnvolume := by
          rw [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
          exact (MemLp.of_bound (NNReal.continuous_coe.measurable.pow_const m).aestronglyMeasurable
            ((s : ℝ) ^ m) ((ae_le_timeMeasure s).mono fun u hu ↦ by
              rw [Real.norm_of_nonneg (pow_nonneg u.coe_nonneg m)]
              exact pow_le_pow_left₀ u.coe_nonneg (NNReal.coe_le_coe.mpr hu) m)).integrable
            one_le_two
        calc ∫ u in Set.Ioc 0 s, (∫ ω, ‖Δ m u ω‖ ^ 2 ∂P) ∂nnvolume
            ≤ ∫ u in Set.Ioc 0 s, ((M₀ * K ^ m / (m.factorial : ℝ)) * (u : ℝ) ^ m) ∂nnvolume :=
              integral_mono_ae
                (by simpa only [← timeMeasure_eq_nnvolume_restrict] using hΔm_tm.integral_prod_left)
                (hpow_int.const_mul _) ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦
                  (ih.1 u (hu.2.trans hs)).trans_eq (by rw [mul_pow]; ring))
          _ = (M₀ * K ^ m / (m.factorial : ℝ)) * ((s : ℝ) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) := by
              rw [integral_const_mul, setIntegral_Ioc_coe_pow_nnvolume]
          _ = M₀ * K ^ m * (s : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
              rw [Nat.factorial_succ, Nat.cast_mul]; ring
      refine ⟨fun s hs ↦ ((hstep_sub (hY_reg (m + 1)).1 (hY_reg (m + 1)).2.2.2.2
          (hY_reg m).1 (hY_reg m).2.2.2.2 hs).2.1.trans
        (mul_le_mul_of_nonneg_left (hprod_le s hs) hK_nn)).trans_eq
          (by rw [mul_pow, pow_succ']; ring),
        ((hstep_sub (hY_reg (m + 1)).1 (hY_reg (m + 1)).2.2.2.2
          (hY_reg m).1 (hY_reg m).2.2.2.2 le_rfl).2.2.2.trans
        (mul_le_mul_of_nonneg_left (hprod_le T le_rfl) hK_nn)).trans_eq
          (by rw [mul_pow, pow_succ']; ring)⟩
  obtain ⟨X, rem, hX_pred, hX_cont, hX_clamp, hX_sup_lp, hX_prod_lp, hX_t_lp, hrem_lp,
      hrem_tendsto, hae_rem⟩ :=
    picard_series_limit hξ_sm hξ_lp rfl (fun m ↦ (hY_reg m).1) (fun m ↦ (hY_reg m).2.1) hS_lp
      (integral_nonneg fun _ ↦ sq_nonneg _) hK_nn (fun m ↦ (hdecay m).2)
  have hX_step_ae (t : ℝ≥0) (ht : t ≤ T) : X t =ᵐ[P] step X t := by
    have hZ_reg := hstep_reg hX_pred hX_prod_lp
    have hXZ_int := integrable_sq_norm_of_memLp ((hX_t_lp t ht).sub (hZ_reg.2.2.1 t ht))
    have hle_seq (N : ℕ) : ∫ ω, ‖X t ω - step X t ω‖ ^ 2 ∂P ≤
        2 * (∫ ω, rem (N + 1) ω ^ 2 ∂P) + 2 * K * (T : ℝ) * (∫ ω, rem N ω ^ 2 ∂P) := by
      have hstN := (hstep_sub (hY_reg N).1 (hY_reg N).2.2.2.2 hX_pred hX_prod_lp ht).2.1
      have h1_int := integrable_sq_norm_of_memLp ((hX_t_lp t ht).sub ((hY_reg (N + 1)).2.2.1 t ht))
      have h2_int := integrable_sq_norm_of_memLp
        (((hY_reg (N + 1)).2.2.1 t ht).sub (hZ_reg.2.2.1 t ht))
      have htri : ∫ ω, ‖X t ω - step X t ω‖ ^ 2 ∂P ≤
          2 * (∫ ω, ‖X t ω - Y (N + 1) t ω‖ ^ 2 ∂P) +
            2 * (∫ ω, ‖Y (N + 1) t ω - step X t ω‖ ^ 2 ∂P) := by
        have h1' : Integrable (fun ω ↦ 2 * ‖X t ω - Y (N + 1) t ω‖ ^ 2) P := h1_int.const_mul 2
        have h2' : Integrable (fun ω ↦ 2 * ‖Y (N + 1) t ω - step X t ω‖ ^ 2) P := h2_int.const_mul 2
        rw [← integral_const_mul, ← integral_const_mul, ← integral_add h1' h2']
        refine integral_mono_ae hXZ_int (h1'.add h2') (.of_forall fun ω ↦ ?_)
        have hsq := pow_le_pow_left₀ (norm_nonneg _)
          (norm_sub_le_norm_sub_add_norm_sub (X t ω) (Y (N + 1) t ω) (step X t ω)) 2
        nlinarith [sq_nonneg (‖X t ω - Y (N + 1) t ω‖ - ‖Y (N + 1) t ω - step X t ω‖)]
      have h1_le : ∫ ω, ‖X t ω - Y (N + 1) t ω‖ ^ 2 ∂P ≤ ∫ ω, rem (N + 1) ω ^ 2 ∂P :=
        integral_mono_ae h1_int (hrem_lp (N + 1)).integrable_sq (hae_rem.mono fun ω hω ↦ by
          dsimp only; rw [norm_sub_rev]
          exact pow_le_pow_left₀ (norm_nonneg _) (hω (N + 1) t ⟨zero_le, ht⟩) 2)
      have h2_prod : ∫ p, ‖Y N p.1 p.2 - X p.1 p.2‖ ^ 2 ∂((timeMeasure t).prod P) ≤
          (T : ℝ) * ∫ ω, rem N ω ^ 2 ∂P := by
        have hdiff_int := integrable_sq_norm_of_memLp
          (((hY_reg N).2.2.2.2.sub hX_prod_lp).mono_measure (timeMeasure_prod_mono ht))
        have hrem_prod := ((hrem_lp N).comp_snd (timeMeasure t)).integrable_sq
        calc ∫ p, ‖Y N p.1 p.2 - X p.1 p.2‖ ^ 2 ∂((timeMeasure t).prod P)
            ≤ ∫ p, rem N p.2 ^ 2 ∂((timeMeasure t).prod P) :=
              integral_mono_ae hdiff_int hrem_prod (by
                filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
                    ((ae_le_timeMeasure t).mono fun _ hs ↦ hs.trans ht),
                  Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hae_rem] with p hp1 hp2
                exact pow_le_pow_left₀ (norm_nonneg _) (hp2 N p.1 ⟨zero_le, hp1⟩) 2)
          _ = (t : ℝ) * ∫ ω, rem N ω ^ 2 ∂P := by
              rw [integral_prod _ hrem_prod]; dsimp only
              rw [integral_const, smul_eq_mul, Measure.real, timeMeasure_eq_nnvolume_restrict,
                Measure.restrict_apply_univ, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal]
          _ ≤ (T : ℝ) * ∫ ω, rem N ω ^ 2 ∂P := mul_le_mul_of_nonneg_right
              (NNReal.coe_le_coe.mpr ht) (integral_nonneg fun _ ↦ sq_nonneg _)
      have h2_le := hstN.trans (mul_le_mul_of_nonneg_left h2_prod hK_nn)
      have hYN1 : Y (N + 1) t = step (Y N) t := rfl
      rw [hYN1] at htri h1_le; linarith
    have hlim_rhs : Tendsto (fun N : ℕ ↦ 2 * (∫ ω, rem (N + 1) ω ^ 2 ∂P) +
        2 * K * (T : ℝ) * (∫ ω, rem N ω ^ 2 ∂P)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ 2 * ∫ ω, rem (N + 1) ω ^ 2 ∂P) atTop (𝓝 0) := by
        simpa only [Function.comp_apply, mul_zero] using
          (hrem_tendsto.comp (tendsto_add_atTop_nat 1)).const_mul 2
      have h2 : Tendsto (fun N : ℕ ↦ 2 * K * (T : ℝ) * ∫ ω, rem N ω ^ 2 ∂P) atTop (𝓝 0) := by
        simpa only [mul_zero] using hrem_tendsto.const_mul (2 * K * (T : ℝ))
      simpa only [add_zero] using h1.add h2
    have hint_zero := le_antisymm (ge_of_tendsto hlim_rhs (.of_forall hle_seq))
      (integral_nonneg fun _ ↦ sq_nonneg _)
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hXZ_int).mp hint_zero]
      with _ hω
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))
  have hX_step_all : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω = step X t ω := by
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Set.Icc (0 : ℝ≥0) T)
    let _ : Countable D := hDc.to_subtype
    filter_upwards [hX_cont, (hstep_reg hX_pred hX_prod_lp).2.1,
      ae_all_iff.mpr fun d : D ↦ hX_step_ae d.val.val d.val.property.2] with ω hcX hcZ hd t ht
    exact congrFun (Continuous.ext_on hDd (hcX.comp continuous_subtypeVal)
      (hcZ.comp continuous_subtypeVal) fun d hdD ↦ hd ⟨d, hdD⟩) ⟨t, ⟨zero_le, ht⟩⟩
  have hb_int (i : ι) :
      ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (b s (X s ω)).ofLp i) (Set.Iic T) nnvolume := by
    filter_upwards [integrableOn_Ioc_ae_of_bi (hbc_bi hX_pred hX_prod_lp i) T] with ω h1
    rw [IntegrableOn, nnvolume_Iic_eq_Ioc]
    exact h1.congr_fun (fun s hs ↦ by simp only [bc, ite_eq_left hs.2]) measurableSet_Ioc
  have hσc_X (i : ι) (j : κ) := hσc_bi hX_pred hX_prod_lp i j
  refine ⟨X, hX_pred, hX_cont, hX_clamp, hb_int, hσc_X, fun i ↦ ?_, hX_sup_lp⟩
  filter_upwards [hX_step_all,
    hB.multiLocalItoIntegral_eq_indepMultiIto_indist hc fun j ↦ hσc_X i j] with ω hst hloc t ht
  have hi := congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp i) (hst t ht)
  have hint_eq : ∫ s in Set.Ioc 0 t, (bc s (X s ω)).ofLp i ∂nnvolume =
      ∫ s in Set.Iic t, (b s (X s ω)).ofLp i ∂nnvolume := by
    rw [nnvolume_Iic_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      simp only [bc, ite_eq_left (hs.2.trans ht)]
  dsimp only [step] at hi; rw [WithLp.ofLp_toLp, hint_eq, ← hloc t] at hi; exact hi

/-- **Strong existence for globally Lipschitz multi-Brownian Itô SDEs (Picard iteration)**:
given a finite family of mutually independent continuous filtered Brownian motions `hB`, an
`ℱ 0`-strongly measurable `L²(P)` initial value `ξ`, and measurable coefficients `(b, σ)` that are
uniformly bounded at `0` and globally Lipschitz, there exists a strongly predictable, `P`-almost
surely continuous solution `X` satisfying `IsMultiBrownianSDESolution hB T b σ ξ X` with globally
`BrownianIntegrable ℱ P` diffusion coefficients `σ(s, X_s)` and `L²(P)` running supremum on
`[0, T]`. -/
theorem exists_isMultiBrownianSDESolution_of_lipschitz [Fintype ι]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (T : ℝ≥0) {ξ : Ω → EuclideanSpace ℝ ι}
    (hξ_sm : StronglyMeasurable[ℱ 0] ξ) (hξ_lp : MemLp ξ 2 P)
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → Matrix ι κ ℝ}
    (hb_meas : Measurable (Function.uncurry b))
    (hσ_meas : ∀ i j, Measurable (fun p : ℝ≥0 × EuclideanSpace ℝ ι ↦ σ p.1 p.2 i j))
    {C₀ L : ℝ} (hL : 0 ≤ L)
    (hb0 : ∀ s ≤ T, ‖b s 0‖ ≤ C₀) (hσ0 : ∀ s, frobNorm (σ s 0) ≤ C₀)
    (hb_lip : ∀ s ≤ T, ∀ x y, ‖b s x - b s y‖ ≤ L * ‖x - y‖)
    (hσ_lip : ∀ s, ∀ x y, frobNorm (σ s x - σ s y) ≤ L * ‖x - y‖) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ ι,
      IsMultiBrownianSDESolution hB T b σ ξ X ∧
      (∀ i j, BrownianIntegrable ℱ P (fun s ω ↦ σ s (X s ω) i j)) ∧
      MemLp (fun ω ↦ sSup ((fun t ↦ ‖X t ω‖) '' Set.Icc 0 T)) 2 P := by
  have := hB.isProbabilityMeasure
  obtain ⟨X, hX_pred, hX_cont, hX_clamp, hb_int, _, hX_eq, hX_sup_lp⟩ :=
    picard_core_existence hB hc T hξ_sm hξ_lp hb_meas hσ_meas hb0
      (fun s _ ↦ hσ0 s) hb_lip (fun s _ ↦ hσ_lip s)
  have hσ_bi (i : ι) (j : κ) : BrownianIntegrable ℱ P (fun s ω ↦ σ s (X s ω) i j) := by
    have hpred := isStronglyPredictable_comp_pair (hσ_meas i j) hX_pred
    refine ⟨hpred, fun S ↦ ?_⟩
    rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
    refine (((memLp_const C₀).add (hX_sup_lp.const_mul L)).comp_snd (timeMeasure S)).mono
      ((hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hX_cont] with p hcp
    have h1 := abs_entry_le_frobNorm (σ p.1 (X p.1 p.2)) i j
    have h2 : frobNorm (σ p.1 (X p.1 p.2)) ≤
        frobNorm (σ p.1 0) + frobNorm (σ p.1 (X p.1 p.2) - σ p.1 0) := by
      simpa only [add_sub_cancel] using frobNorm_add_le (σ p.1 0) (σ p.1 (X p.1 p.2) - σ p.1 0)
    have hlip := hσ_lip p.1 (X p.1 p.2) 0; rw [sub_zero] at hlip
    have hnorm_le : ‖X p.1 p.2‖ ≤ sSup ((fun t ↦ ‖X t p.2‖) '' Set.Icc 0 T) := by
      rw [hX_clamp p.1 p.2]
      exact le_csSup (isCompact_Icc.image hcp.norm).bddAbove
        ⟨min p.1 T, ⟨zero_le, min_le_right p.1 T⟩, rfl⟩
    have hbd : |σ p.1 (X p.1 p.2) i j| ≤ C₀ + L * sSup ((fun t ↦ ‖X t p.2‖) '' Set.Icc 0 T) := by
      have h3 := mul_le_mul_of_nonneg_left hnorm_le hL; linarith [hσ0 p.1]
    change ‖σ p.1 (X p.1 p.2) i j‖ ≤ ‖C₀ + L * sSup ((fun t ↦ ‖X t p.2‖) '' Set.Icc 0 T)‖
    rw [Real.norm_eq_abs, Real.norm_of_nonneg ((abs_nonneg _).trans hbd)]; exact hbd
  have hloc_eq (i : ι) : ∀ᵐ ω ∂P, ∀ t ≤ T,
      multiLocalItoIntegral hB (fun j s ω' ↦ if s ≤ T then σ s (X s ω') i j else 0) t ω =
        multiLocalItoIntegral hB (fun j s ω' ↦ σ s (X s ω') i j) t ω := by
    have hcoord (j : κ) := (hB.coord_isFilteredPreBrownianReal j).localItoIntegral_ite_le_indist
      (hc j) (hσ_bi i j).locallyBrownianIntegrable (isStoppingTime_const ℱ T)
    filter_upwards [ae_all_iff.mpr hcoord] with ω hω t ht
    simp only [multiLocalItoIntegral_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 := hω j t
    rw [show (fun (s : ℝ≥0) ω' ↦ if (s : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) then
        σ s (X s ω') i j else 0) = fun s ω' ↦ if s ≤ T then σ s (X s ω') i j else 0 by
      ext s ω'; simp only [WithTop.coe_le_coe]] at h1
    exact h1.trans (stoppedProcess_eq_of_le (WithTop.coe_le_coe.mpr ht))
  refine ⟨X, ⟨hX_pred, hX_cont, hb_int, fun i j ↦ (hσ_bi i j).locallyBrownianIntegrable,
    fun i ↦ ?_⟩, hσ_bi, hX_sup_lp⟩
  filter_upwards [hX_eq i, hloc_eq i] with ω h1 h2 t ht; rw [← h2 t ht]; exact h1 t ht

/-- **Finite-horizon variant of `exists_isMultiBrownianSDESolution_of_lipschitz`**: assumes
boundedness at `0` and Lipschitz bounds strictly on `s ≤ T`, producing a strong solution `X` for
the `[0, T]`-clipped diffusion `fun s x ↦ if s ≤ T then σ s x else 0` (which agrees identically
with `σ` on `[0, T]`). -/
theorem exists_isMultiBrownianSDESolution_of_lipschitz_on_Iic [Fintype ι]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (T : ℝ≥0) {ξ : Ω → EuclideanSpace ℝ ι}
    (hξ_sm : StronglyMeasurable[ℱ 0] ξ) (hξ_lp : MemLp ξ 2 P)
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → Matrix ι κ ℝ}
    (hb_meas : Measurable (Function.uncurry b))
    (hσ_meas : ∀ i j, Measurable (fun p : ℝ≥0 × EuclideanSpace ℝ ι ↦ σ p.1 p.2 i j))
    {C₀ L : ℝ} (hC₀ : 0 ≤ C₀) (hL : 0 ≤ L)
    (hb0 : ∀ s ≤ T, ‖b s 0‖ ≤ C₀) (hσ0 : ∀ s ≤ T, frobNorm (σ s 0) ≤ C₀)
    (hb_lip : ∀ s ≤ T, ∀ x y, ‖b s x - b s y‖ ≤ L * ‖x - y‖)
    (hσ_lip : ∀ s ≤ T, ∀ x y, frobNorm (σ s x - σ s y) ≤ L * ‖x - y‖) :
    let σT : ℝ≥0 → EuclideanSpace ℝ ι → Matrix ι κ ℝ := fun s x ↦ if s ≤ T then σ s x else 0
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ ι,
      IsMultiBrownianSDESolution hB T b σT ξ X ∧
      (∀ i j, BrownianIntegrable ℱ P (fun s ω ↦ σT s (X s ω) i j)) ∧
      MemLp (fun ω ↦ sSup ((fun t ↦ ‖X t ω‖) '' Set.Icc 0 T)) 2 P := by
  intro σT
  have hσT_meas (i : ι) (j : κ) :
      Measurable (fun p : ℝ≥0 × EuclideanSpace ℝ ι ↦ σT p.1 p.2 i j) := by
    rw [show (fun p : ℝ≥0 × EuclideanSpace ℝ ι ↦ σT p.1 p.2 i j) =
        fun p ↦ if p.1 ≤ T then σ p.1 p.2 i j else 0 by
      ext p; by_cases hs : p.1 ≤ T <;> simp [σT, hs]]
    exact Measurable.ite ((measurableSet_Iic (a := T)).preimage measurable_fst) (hσ_meas i j)
      measurable_const
  exact exists_isMultiBrownianSDESolution_of_lipschitz hB hc T hξ_sm hξ_lp hb_meas hσT_meas hL
    hb0 (fun s ↦ by
      by_cases hs : s ≤ T
      · simpa only [σT, ite_eq_left hs] using hσ0 s hs
      · simpa only [σT, ite_eq_right hs, frobNorm_zero] using hC₀) hb_lip
    (fun s x y ↦ by
      by_cases hs : s ≤ T
      · simpa only [σT, ite_eq_left hs] using hσ_lip s hs x y
      · simp only [σT, ite_eq_right hs, sub_self, frobNorm_zero]; positivity)

end PicardExistence

end ProbabilityTheory

end
end
