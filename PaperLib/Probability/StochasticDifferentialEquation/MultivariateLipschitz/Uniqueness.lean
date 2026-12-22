module

public import PaperLib.Probability.StochasticCalculus.MultiIto
public import PaperLib.Probability.StochasticCalculus.MultiItoExpectation

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Multivariate Lipschitz SDEs: Solution Predicate and Pathwise Uniqueness

Defines `L²` strong solutions `ProbabilityTheory.IsMultiSDESolution` for multivariate SDEs on
`EuclideanSpace ℝ ι` driven by a finite family of filtered independent pre-Brownian motions
`(W k)_{k ∈ κ}` on a general filtered probability space `(Ω, ℱ, P)`:
$$dX_t = b(t, X_t)\,dt + \sum_{k \in \kappa} \sigma_{\cdot, k}(t, X_t)\,dW^{(k)}_t,
  \qquad X_0 = x_0,$$
and establishes pathwise uniqueness under local-in-time spatial Lipschitz bounds on every compact
horizon `[0, T]`.

## Main declarations

* `ProbabilityTheory.isCrossOrthogonalBrownian_of_isFilteredIndepPreBrownian`: bridges
  `IsFilteredIndepPreBrownian` to `IsCrossOrthogonalBrownian`.
* `ProbabilityTheory.IsMultiSDESolution`, `ProbabilityTheory.isMultiSDESolution_def`,
  `ProbabilityTheory.isMultiSDESolution_iff`,
  `ProbabilityTheory.IsMultiSDESolution.isStronglyPredictable_coord`,
  `ProbabilityTheory.IsMultiSDESolution.ae_continuous`,
  `ProbabilityTheory.IsMultiSDESolution.memLp`,
  `ProbabilityTheory.IsMultiSDESolution.memLp_coord`,
  `ProbabilityTheory.IsMultiSDESolution.brownianIntegrable_drift`,
  `ProbabilityTheory.IsMultiSDESolution.brownianIntegrable_diff`,
  `ProbabilityTheory.IsMultiSDESolution.ae_eq`,
  `ProbabilityTheory.IsMultiSDESolution.isMultiItoProcess_coord`,
  `ProbabilityTheory.IsMultiSDESolution.zero_ae_eq`: strong solution predicate, projections,
  coordinatewise `IsMultiItoProcess` extraction, and initial-value identification.
* `ProbabilityTheory.IsMultiItoProcess.sub_coord`,
  `ProbabilityTheory.IsMultiItoProcess.integral_sum_sq_zero_init_le`,
  `ProbabilityTheory.IsMultiItoProcess.integral_sq_sSup_zero_init_le`,
  `ProbabilityTheory.integral_sq_drift_diff_sub_le`,
  `ProbabilityTheory.isStronglyPredictable_euclideanSpace_of_coord`,
  `ProbabilityTheory.isStronglyPredictable_comp_continuous`,
  `ProbabilityTheory.memLp_euclideanSpace_of_coord`,
  `ProbabilityTheory.brownianIntegrable_of_sq_le_growth`,
  `ProbabilityTheory.ae_integrableOn_and_continuous_integral_Ioc_general`,
  `ProbabilityTheory.memLp_and_integral_sq_integral_Ioc_le_general`,
  `ProbabilityTheory.exists_growth_bound_Icc`,
  `ProbabilityTheory.isStronglyPredictable_itoIntegral_any`,
  `ProbabilityTheory.eLpNorm_timeMeasure_le_of_sq_le`,
  `ProbabilityTheory.brownianIntegrable_b_sigma_of_uniform_L2`: multivariate `L²` Itô-difference,
  predictability, `BrownianIntegrable`, and Lipschitz growth estimates.
* `ProbabilityTheory.IsMultiSDESolution.indist`: pathwise uniqueness under local-in-time
  spatial Lipschitz bounds.

## References

* Shingyu Leung, *A Moment-Based Eulerian Method for Variance-Based Finite-Time Lyapunov
  Exponent Computation in Stochastic Flows*, arXiv:2606.19681 (2026) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Cross-Orthogonality Bridge and Multivariate SDE Solution Predicate -/

section BridgeAndDef

/-- Any `IsFilteredIndepPreBrownian` family with a.s. continuous coordinate sample paths satisfies
`IsCrossOrthogonalBrownian`. -/
theorem isCrossOrthogonalBrownian_of_isFilteredIndepPreBrownian
    {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : κ → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) :
    IsCrossOrthogonalBrownian ℱ W P hW.coord_isFilteredPreBrownianReal := by
  have := hW.isProbabilityMeasure
  rw [isCrossOrthogonalBrownian_iff]
  intro k₁ k₂ hne H₁ H₂ hH₁ hH₂ t
  have hset := (hW.martingale_itoIntegral_mul_of_ne hne (hW_cont k₁) (hW_cont k₂) hH₁ hH₂
    ).setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ
  rw [Measure.restrict_univ] at hset
  have h0₁ := (hW.coord_isFilteredPreBrownianReal k₁).itoIntegral_zero_ae_eq (hW_cont k₁) hH₁
  rw [← hset, integral_congr_ae (g := fun _ ↦ (0 : ℝ))
    (h0₁.mono fun ω hω ↦ by rw [hω, Pi.zero_apply, zero_mul]), integral_zero]

/-- `IsMultiSDESolution ℱ W P hW x₀ b σ X` states that `X : ℝ≥0 → Ω → EuclideanSpace ℝ ι` is a
continuous, coordinatewise strongly predictable, `L²(P)`-valued strong solution of the multivariate
Itô SDE $dX_t = b(t, X_t)\,dt + \sum_{k \in \kappa} \sigma_{\cdot, k}(t, X_t)\,dW^{(k)}_t$
starting from `x₀ : EuclideanSpace ℝ ι`. -/
def IsMultiSDESolution {ι κ Ω : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : κ → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (x₀ : EuclideanSpace ℝ ι)
    (b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (σ : ℝ≥0 → EuclideanSpace ℝ ι → Matrix ι κ ℝ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ ι) : Prop :=
  (∀ i : ι, IsStronglyPredictable ℱ (fun t ω ↦ X t ω i)) ∧
  (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧ (∀ t : ℝ≥0, MemLp (X t) 2 P) ∧
  (∀ i : ι, BrownianIntegrable ℱ P (fun t ω ↦ b t (X t ω) i)) ∧
  (∀ i : ι, ∀ k : κ, BrownianIntegrable ℱ P (fun t ω ↦ σ t (X t ω) i k)) ∧
  (∀ t : ℝ≥0, ∀ i : ι, (fun ω ↦ X t ω i) =ᵐ[P] fun ω ↦ x₀ i +
    (∫ s in Set.Ioc 0 t, b s (X s ω) i ∂nnvolume) +
    ∑ k : κ, (hW.coord_isFilteredPreBrownianReal k).itoIntegral
      (fun s ω' ↦ σ s (X s ω') i k) t ω)

/-- Definitional unfolding of `ProbabilityTheory.IsMultiSDESolution`. -/
theorem isMultiSDESolution_def {ι κ Ω : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : κ → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (x₀ : EuclideanSpace ℝ ι)
    (b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (σ : ℝ≥0 → EuclideanSpace ℝ ι → Matrix ι κ ℝ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ ι) :
    IsMultiSDESolution ℱ W P hW x₀ b σ X =
      ((∀ i : ι, IsStronglyPredictable ℱ (fun t ω ↦ X t ω i)) ∧
       (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧ (∀ t : ℝ≥0, MemLp (X t) 2 P) ∧
       (∀ i : ι, BrownianIntegrable ℱ P (fun t ω ↦ b t (X t ω) i)) ∧
       (∀ i : ι, ∀ k : κ, BrownianIntegrable ℱ P (fun t ω ↦ σ t (X t ω) i k)) ∧
       (∀ t : ℝ≥0, ∀ i : ι, (fun ω ↦ X t ω i) =ᵐ[P] fun ω ↦ x₀ i +
         (∫ s in Set.Ioc 0 t, b s (X s ω) i ∂nnvolume) +
         ∑ k : κ, (hW.coord_isFilteredPreBrownianReal k).itoIntegral
           (fun s ω' ↦ σ s (X s ω') i k) t ω)) := rfl

/-- Definitional `↔` characterization of `ProbabilityTheory.IsMultiSDESolution`. -/
@[simp, grind =]
theorem isMultiSDESolution_iff {ι κ Ω : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredIndepPreBrownian ℱ W P} {x₀ : EuclideanSpace ℝ ι}
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → Matrix ι κ ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι} :
    IsMultiSDESolution ℱ W P hW x₀ b σ X ↔
      (∀ i : ι, IsStronglyPredictable ℱ (fun t ω ↦ X t ω i)) ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧ (∀ t : ℝ≥0, MemLp (X t) 2 P) ∧
      (∀ i : ι, BrownianIntegrable ℱ P (fun t ω ↦ b t (X t ω) i)) ∧
      (∀ i : ι, ∀ k : κ, BrownianIntegrable ℱ P (fun t ω ↦ σ t (X t ω) i k)) ∧
      (∀ t : ℝ≥0, ∀ i : ι, (fun ω ↦ X t ω i) =ᵐ[P] fun ω ↦ x₀ i +
        (∫ s in Set.Ioc 0 t, b s (X s ω) i ∂nnvolume) +
        ∑ k : κ, (hW.coord_isFilteredPreBrownianReal k).itoIntegral
          (fun s ω' ↦ σ s (X s ω') i k) t ω) := Iff.rfl

section Projections

variable {ι κ Ω : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {hW : IsFilteredIndepPreBrownian ℱ W P} {x₀ : EuclideanSpace ℝ ι}
  {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {σ : ℝ≥0 → EuclideanSpace ℝ ι → Matrix ι κ ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι}

/-- Coordinatewise strong predictability of an `IsMultiSDESolution`. -/
theorem IsMultiSDESolution.isStronglyPredictable_coord
    (hX : IsMultiSDESolution ℱ W P hW x₀ b σ X) (i : ι) :
    IsStronglyPredictable ℱ (fun t ω ↦ X t ω i) := hX.1 i

/-- Almost-sure sample-path continuity of an `IsMultiSDESolution`. -/
theorem IsMultiSDESolution.ae_continuous (hX : IsMultiSDESolution ℱ W P hW x₀ b σ X) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := hX.2.1

/-- Fixed-time `L²(P)` membership of an `IsMultiSDESolution`. -/
theorem IsMultiSDESolution.memLp (hX : IsMultiSDESolution ℱ W P hW x₀ b σ X) (t : ℝ≥0) :
    MemLp (X t) 2 P := hX.2.2.1 t

/-- Fixed-time coordinatewise `L²(P)` membership of an `IsMultiSDESolution`. -/
theorem IsMultiSDESolution.memLp_coord (hX : IsMultiSDESolution ℱ W P hW x₀ b σ X)
    (t : ℝ≥0) (i : ι) : MemLp (fun ω ↦ X t ω i) 2 P :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ ℝ) i).comp_memLp' (hX.memLp t)

/-- Drift `BrownianIntegrable` regularity of an `IsMultiSDESolution`. -/
theorem IsMultiSDESolution.brownianIntegrable_drift
    (hX : IsMultiSDESolution ℱ W P hW x₀ b σ X) (i : ι) :
    BrownianIntegrable ℱ P (fun t ω ↦ b t (X t ω) i) := hX.2.2.2.1 i

/-- Diffusion `BrownianIntegrable` regularity of an `IsMultiSDESolution`. -/
theorem IsMultiSDESolution.brownianIntegrable_diff
    (hX : IsMultiSDESolution ℱ W P hW x₀ b σ X) (i : ι) (k : κ) :
    BrownianIntegrable ℱ P (fun t ω ↦ σ t (X t ω) i k) := hX.2.2.2.2.1 i k

/-- Coordinatewise almost-sure SDE integral equation for an `IsMultiSDESolution`. -/
theorem IsMultiSDESolution.ae_eq (hX : IsMultiSDESolution ℱ W P hW x₀ b σ X) (t : ℝ≥0) (i : ι) :
    (fun ω ↦ X t ω i) =ᵐ[P] fun ω ↦ x₀ i + (∫ s in Set.Ioc 0 t, b s (X s ω) i ∂nnvolume) +
      ∑ k : κ, (hW.coord_isFilteredPreBrownianReal k).itoIntegral
        (fun s ω' ↦ σ s (X s ω') i k) t ω := hX.2.2.2.2.2 t i

/-- Each coordinate of an `IsMultiSDESolution` is an `IsMultiItoProcess`. -/
theorem IsMultiSDESolution.isMultiItoProcess_coord
    (hX : IsMultiSDESolution ℱ W P hW x₀ b σ X) (i : ι) :
    IsMultiItoProcess ℱ W P hW.coord_isFilteredPreBrownianReal (fun t ω ↦ X t ω i)
      (fun _ ↦ x₀ i) (fun t ω ↦ b t (X t ω) i) (fun k t ω ↦ σ t (X t ω) i k) := by
  have := hW.isProbabilityMeasure
  exact isMultiItoProcess_iff.mpr ⟨stronglyMeasurable_const, memLp_const _,
    hX.isStronglyPredictable_coord i,
    hX.ae_continuous.mono fun _ hω ↦ (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp hω,
    fun t ↦ hX.memLp_coord t i, hX.brownianIntegrable_drift i, hX.brownianIntegrable_diff i,
    fun t ↦ hX.ae_eq t i⟩

/-- At time `0`, an `IsMultiSDESolution` agrees `P`-almost everywhere with its initial vector
`x₀`. -/
theorem IsMultiSDESolution.zero_ae_eq (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hX : IsMultiSDESolution ℱ W P hW x₀ b σ X) : X 0 =ᵐ[P] fun _ ↦ x₀ := by
  filter_upwards [ae_all_iff.mpr fun i ↦ (hX.isMultiItoProcess_coord i).zero_ae_eq hW_cont]
    with ω hω; ext i; exact hω i

end Projections

end BridgeAndDef

/-! ### 2. Multi-Itô Difference and Lipschitz `L²` Coefficient Estimates -/

section MultiItoEstimates

private lemma integral_prod_sum_sq_le
    {κ Ω : Type*} [Fintype κ] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {a : ℝ≥0 → Ω → ℝ} {d : κ → ℝ≥0 → Ω → ℝ}
    (ha : BrownianIntegrable ℱ P a) (hd : ∀ k, BrownianIntegrable ℱ P (d k))
    (t : ℝ≥0) {lhs c₁ c₂ : ℝ}
    (hbound : lhs ≤ c₁ * (∫ p, (a p.1 p.2) ^ 2 ∂((timeMeasure t).prod P)) +
      c₂ * ∑ k : κ, ∫ p, (d k p.1 p.2) ^ 2 ∂((timeMeasure t).prod P)) :
    lhs ≤ max c₁ c₂ * ∫ s, ((∫ ω, (a s ω) ^ 2 ∂P) + ∑ k : κ, ∫ ω, (d k s ω) ^ 2 ∂P)
        ∂(timeMeasure t) := by
  have ha_int : Integrable (fun s ↦ ∫ ω, (a s ω) ^ 2 ∂P) (timeMeasure t) :=
    (ha.memLp_timeMeasure t).integrable_sq.integral_prod_left
  have hd_int (k : κ) : Integrable (fun s ↦ ∫ ω, (d k s ω) ^ 2 ∂P) (timeMeasure t) :=
    ((hd k).memLp_timeMeasure t).integrable_sq.integral_prod_left
  rw [show ∫ p : ℝ≥0 × Ω, (a p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) =
      ∫ s, (∫ ω, (a s ω) ^ 2 ∂P) ∂(timeMeasure t) from
      integral_prod (fun p : ℝ≥0 × Ω ↦ (a p.1 p.2) ^ 2)
        (ha.memLp_timeMeasure t).integrable_sq] at hbound
  simp_rw [show ∀ k : κ, ∫ p : ℝ≥0 × Ω, (d k p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) =
      ∫ s, (∫ ω, (d k s ω) ^ 2 ∂P) ∂(timeMeasure t) from fun k ↦
      integral_prod (fun p : ℝ≥0 × Ω ↦ (d k p.1 p.2) ^ 2)
        ((hd k).memLp_timeMeasure t).integrable_sq] at hbound
  rw [integral_add ha_int (integrable_finsetSum Finset.univ fun k _ ↦ hd_int k),
    integral_finsetSum Finset.univ fun k _ ↦ hd_int k]
  have ha_nn : 0 ≤ ∫ s, (∫ ω, (a s ω) ^ 2 ∂P) ∂(timeMeasure t) :=
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hd_nn : 0 ≤ ∑ k : κ, ∫ s, (∫ ω, (d k s ω) ^ 2 ∂P) ∂(timeMeasure t) :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have h1 := le_max_left c₁ c₂; have h2 := le_max_right c₁ c₂; nlinarith

private lemma integral_sq_zero_init_le
    {κ Ω : Type*} [Fintype κ] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : κ, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {Z a : ℝ≥0 → Ω → ℝ} {d : κ → ℝ≥0 → Ω → ℝ}
    (hZ : IsMultiItoProcess ℱ W P hW Z 0 a d) {t T : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, (Z t ω) ^ 2 ∂P ≤ 3 * ((T : ℝ) + (Fintype.card κ : ℝ)) *
      ∫ s, ((∫ ω, (a s ω) ^ 2 ∂P) + ∑ k : κ, ∫ ω, (d k s ω) ^ 2 ∂P) ∂(timeMeasure t) := by
  have h0 := hZ.integral_sq_le_of_le hW_cont (s := t) (T := t) le_rfl
  simp only [Pi.zero_apply, zero_pow two_ne_zero, integral_zero, mul_zero, zero_add] at h0
  refine (integral_prod_sum_sq_le hZ.brownianIntegrable_drift hZ.brownianIntegrable_diff
    t h0).trans (mul_le_mul_of_nonneg_right (max_le ?_ ?_) (integral_nonneg fun _ ↦
      add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)))
  · have : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht
    have hκ : (0 : ℝ) ≤ (Fintype.card κ : ℝ) := Nat.cast_nonneg _; nlinarith
  · nlinarith [T.coe_nonneg]

/-- Uniform $L^2$ norm bound for a `EuclideanSpace ℝ ι`-valued process whose coordinates are
zero-initial-value `IsMultiItoProcess`es. -/
theorem IsMultiItoProcess.integral_sum_sq_zero_init_le
    {ι κ Ω : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : κ, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ ι} {a : ι → ℝ≥0 → Ω → ℝ} {d : ι → κ → ℝ≥0 → Ω → ℝ}
    (hZ : ∀ i : ι, IsMultiItoProcess ℱ W P hW (fun t ω ↦ Z t ω i) (fun _ ↦ 0) (a i) (d i))
    {t T : ℝ≥0} (ht : t ≤ T) : ∫ ω, ‖Z t ω‖ ^ 2 ∂P ≤ 3 * ((T : ℝ) + (Fintype.card κ : ℝ)) *
      ∫ s, (∑ i : ι, ((∫ ω, (a i s ω) ^ 2 ∂P) + ∑ k : κ, ∫ ω, (d i k s ω) ^ 2 ∂P))
        ∂(timeMeasure t) := by
  have hsum_eq : ∫ ω, ‖Z t ω‖ ^ 2 ∂P = ∑ i : ι, ∫ ω, (Z t ω i) ^ 2 ∂P := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    exact integral_finsetSum Finset.univ fun i _ ↦ ((hZ i).memLp_X t).integrable_sq
  have hfin := integral_finsetSum Finset.univ (μ := timeMeasure t)
    (f := fun i s ↦ (∫ ω, (a i s ω) ^ 2 ∂P) + ∑ k : κ, ∫ ω, (d i k s ω) ^ 2 ∂P)
    fun i _ ↦ ((hZ i).brownianIntegrable_drift.memLp_timeMeasure t
      ).integrable_sq.integral_prod_left.add (integrable_finsetSum Finset.univ fun k _ ↦
        (((hZ i).brownianIntegrable_diff k).memLp_timeMeasure t).integrable_sq.integral_prod_left)
  rw [hsum_eq, hfin, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ integral_sq_zero_init_le hW_cont (hZ i) ht

/-- Doob $L^2$ path-supremum bound for a zero-initial-value `IsMultiItoProcess`. -/
theorem IsMultiItoProcess.integral_sq_sSup_zero_init_le
    {κ Ω : Type*} [Fintype κ] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : κ, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {Z a : ℝ≥0 → Ω → ℝ} {d : κ → ℝ≥0 → Ω → ℝ}
    (hZ : IsMultiItoProcess ℱ W P hW Z 0 a d) (T : ℝ≥0) :
    ∫ ω, (sSup ((fun s ↦ |Z s ω|) '' Set.Icc 0 T)) ^ 2 ∂P ≤
      3 * ((T : ℝ) + 4 * (Fintype.card κ : ℝ)) *
        ∫ s, ((∫ ω, (a s ω) ^ 2 ∂P) + ∑ k : κ, ∫ ω, (d k s ω) ^ 2 ∂P) ∂(timeMeasure T) := by
  have h0 := hZ.integral_sq_sSup_abs_le hW_cont T
  simp only [Pi.zero_apply, zero_pow two_ne_zero, integral_zero, mul_zero, zero_add] at h0
  refine (integral_prod_sum_sq_le hZ.brownianIntegrable_drift hZ.brownianIntegrable_diff
    T h0).trans (mul_le_mul_of_nonneg_right (max_le ?_ ?_) (integral_nonneg fun _ ↦
      add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)))
  · have hκ : (0 : ℝ) ≤ (Fintype.card κ : ℝ) := Nat.cast_nonneg _; nlinarith
  · nlinarith [T.coe_nonneg]

/-- Coordinatewise difference of two `IsMultiItoProcess` decompositions on `EuclideanSpace ℝ ι`
is again an `IsMultiItoProcess`. -/
theorem IsMultiItoProcess.sub_coord {ι κ Ω : Type*} [Fintype κ] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {X₁ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ ι} {x₁ x₂ : EuclideanSpace ℝ ι}
    {a₁ a₂ : ℝ≥0 → Ω → ℝ} {d₁ d₂ : κ → ℝ≥0 → Ω → ℝ} (i : ι)
    (h₁ : IsMultiItoProcess ℱ W P hW.coord_isFilteredPreBrownianReal
      (fun t ω ↦ X₁ t ω i) (fun _ ↦ x₁ i) a₁ d₁)
    (h₂ : IsMultiItoProcess ℱ W P hW.coord_isFilteredPreBrownianReal
      (fun t ω ↦ X₂ t ω i) (fun _ ↦ x₂ i) a₂ d₂) :
    IsMultiItoProcess ℱ W P hW.coord_isFilteredPreBrownianReal (fun t ω ↦ X₁ t ω i - X₂ t ω i)
      (fun _ ↦ x₁ i - x₂ i) (fun t ω ↦ a₁ t ω - a₂ t ω) (fun k t ω ↦ d₁ k t ω - d₂ k t ω) := by
  have := hW.isProbabilityMeasure
  have ha₁ := h₁.brownianIntegrable_drift.locallyBrownianIntegrable.ae_integrableOn
  have ha₂ := h₂.brownianIntegrable_drift.locallyBrownianIntegrable.ae_integrableOn
  refine isMultiItoProcess_iff.mpr ⟨stronglyMeasurable_const, memLp_const _,
    h₁.isStronglyPredictable_X.sub h₂.isStronglyPredictable_X,
    (h₁.ae_continuous_X.and h₂.ae_continuous_X).mono fun _ ⟨hc₁, hc₂⟩ ↦ hc₁.sub hc₂,
    fun t ↦ (h₁.memLp_X t).sub (h₂.memLp_X t),
    h₁.brownianIntegrable_drift.sub h₂.brownianIntegrable_drift,
    fun k ↦ (h₁.brownianIntegrable_diff k).sub (h₂.brownianIntegrable_diff k), fun t ↦ ?_⟩
  have hito (k : κ) := ((hW.coord_isFilteredPreBrownianReal k).itoIntegral_sub_indist
    (hW_cont k) (h₁.brownianIntegrable_diff k) (h₂.brownianIntegrable_diff k)).ae_eq_eval t
  filter_upwards [h₁.ae_eq t, h₂.ae_eq t, ha₁, ha₂, ae_all_iff.mpr hito] with ω heq₁ heq₂ hi₁ hi₂ hs
  have hdiff_int := (integral_sub (hi₁ t) (hi₂ t)).symm
  have hdiff_ito : ∑ k : κ, ((hW.coord_isFilteredPreBrownianReal k).itoIntegral (d₁ k) t ω -
      (hW.coord_isFilteredPreBrownianReal k).itoIntegral (d₂ k) t ω) = ∑ k : κ,
      (hW.coord_isFilteredPreBrownianReal k).itoIntegral (fun s ω' ↦ d₁ k s ω' - d₂ k s ω') t ω :=
    Finset.sum_congr rfl fun k _ ↦ (hs k).symm
  rw [heq₁, heq₂, ← hdiff_ito, Finset.sum_sub_distrib]; linarith

/-- Fixed-time $L^2$ drift and diffusion Lipschitz bound for two adapted `EuclideanSpace ℝ ι`
processes `U, V`. -/
theorem integral_sq_drift_diff_sub_le
    {ι κ Ω : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → Matrix ι κ ℝ}
    {U V : ℝ≥0 → Ω → EuclideanSpace ℝ ι} {s : ℝ≥0} {L : ℝ}
    (hL : ∀ x y, ‖b s x - b s y‖ ^ 2 + ∑ i, ∑ k, (σ s x i k - σ s y i k) ^ 2 ≤ L * ‖x - y‖ ^ 2)
    (hb_m : ∀ i, StronglyMeasurable[ℱ s] (fun ω ↦ b s (U s ω) i - b s (V s ω) i))
    (hσ_m : ∀ i k, StronglyMeasurable[ℱ s] (fun ω ↦ σ s (U s ω) i k - σ s (V s ω) i k))
    (hUV_lp : MemLp (fun ω ↦ U s ω - V s ω) 2 P) :
    (∀ i : ι, (∫ ω, (b s (U s ω) i - b s (V s ω) i) ^ 2 ∂P) +
        ∑ k : κ, ∫ ω, (σ s (U s ω) i k - σ s (V s ω) i k) ^ 2 ∂P ≤
      L * ∫ ω, ‖U s ω - V s ω‖ ^ 2 ∂P) ∧
    (∑ i : ι, ((∫ ω, (b s (U s ω) i - b s (V s ω) i) ^ 2 ∂P) +
        ∑ k : κ, ∫ ω, (σ s (U s ω) i k - σ s (V s ω) i k) ^ 2 ∂P) ≤
      L * ∫ ω, ‖U s ω - V s ω‖ ^ 2 ∂P) := by
  have hUV_sq := hUV_lp.norm.integrable_sq
  have ha_le (i : ι) (ω : Ω) :
      (b s (U s ω) i - b s (V s ω) i) ^ 2 ≤ ‖b s (U s ω) - b s (V s ω)‖ ^ 2 := by
    simpa [Real.norm_eq_abs] using sq_le_sq.mpr
      ((PiLp.norm_apply_le (b s (U s ω) - b s (V s ω)) i).trans (le_abs_self _))
  have ha_sq (i : ι) : Integrable (fun ω ↦ (b s (U s ω) i - b s (V s ω) i) ^ 2) P :=
    (hUV_sq.const_mul L).mono' (((hb_m i).mono (ℱ.le s)).aestronglyMeasurable.pow 2)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (ha_le i ω).trans ((le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans (hL _ _)))
  have hd_sq (i : ι) (k : κ) : Integrable (fun ω ↦ (σ s (U s ω) i k - σ s (V s ω) i k) ^ 2) P :=
    (hUV_sq.const_mul L).mono' (((hσ_m i k).mono (ℱ.le s)).aestronglyMeasurable.pow 2)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact ((Finset.single_le_sum (f := fun k' ↦ (σ s (U s ω) i k' - σ s (V s ω) i k') ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans (Finset.single_le_sum (f := fun i' ↦
            ∑ k' : κ, (σ s (U s ω) i' k' - σ s (V s ω) i' k') ^ 2)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))).trans
          ((le_add_of_nonneg_left (sq_nonneg _)).trans (hL _ _)))
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [← integral_finsetSum Finset.univ fun k _ ↦ hd_sq i k, ← integral_add (ha_sq i)
      (integrable_finsetSum Finset.univ fun k _ ↦ hd_sq i k), ← integral_const_mul]
    exact integral_mono_ae ((ha_sq i).add (integrable_finsetSum Finset.univ fun k _ ↦ hd_sq i k))
      (hUV_sq.const_mul L) (.of_forall fun ω ↦ (add_le_add (ha_le i ω) (Finset.single_le_sum
        (f := fun i' ↦ ∑ k : κ, (σ s (U s ω) i' k - σ s (V s ω) i' k) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))).trans (hL _ _))
  · have h_rhs : ∫ ω, (∑ i : ι, (b s (U s ω) i - b s (V s ω) i) ^ 2 +
        ∑ i : ι, ∑ k : κ, (σ s (U s ω) i k - σ s (V s ω) i k) ^ 2) ∂P =
        ∑ i : ι, ((∫ ω, (b s (U s ω) i - b s (V s ω) i) ^ 2 ∂P) +
          ∑ k : κ, ∫ ω, (σ s (U s ω) i k - σ s (V s ω) i k) ^ 2 ∂P) := by
      rw [integral_add (integrable_finsetSum Finset.univ fun i _ ↦ ha_sq i)
          (integrable_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun k _ ↦ hd_sq i k),
        integral_finsetSum Finset.univ fun i _ ↦ ha_sq i, integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun k _ ↦ hd_sq i k, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [integral_finsetSum Finset.univ fun k _ ↦ hd_sq i k]
    rw [← h_rhs, ← integral_const_mul]
    refine integral_mono_ae ((integrable_finsetSum Finset.univ fun i _ ↦ ha_sq i).add
        (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
          hd_sq i k)) (hUV_sq.const_mul L) (.of_forall fun ω ↦ ?_)
    have hnorm_b : ∑ i : ι, (b s (U s ω) i - b s (V s ω) i) ^ 2 =
        ‖b s (U s ω) - b s (V s ω)‖ ^ 2 := by
      simpa using (EuclideanSpace.real_norm_sq_eq (b s (U s ω) - b s (V s ω))).symm
    dsimp only; rw [hnorm_b]; exact hL _ _

/-- A `EuclideanSpace ℝ ι`-valued process whose coordinates are strongly predictable is itself
strongly predictable. -/
theorem isStronglyPredictable_euclideanSpace_of_coord
    {ι Ω : Type*} [Finite ι] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hZ : ∀ i : ι, IsStronglyPredictable ℱ (fun t ω ↦ Z t ω i)) : IsStronglyPredictable ℱ Z := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact ((WithLp.measurable_toLp 2 (ι → ℝ)).comp (Measurable.of_eval fun i ↦
    (hZ i).measurable)).stronglyMeasurable

/-- Composition of continuous coefficients `(b, σ)` with a coordinatewise strongly predictable
`EuclideanSpace ℝ ι`-valued process is coordinatewise strongly predictable. -/
theorem isStronglyPredictable_comp_continuous
    {ι κ Ω : Type*} [Finite ι] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → Matrix ι κ ℝ} (hb_cont : Continuous (Function.uncurry b))
    (hσ_cont : ∀ i k, Continuous fun p : ℝ≥0 × EuclideanSpace ℝ ι ↦ σ p.1 p.2 i k)
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hZ : ∀ i : ι, IsStronglyPredictable ℱ (fun t ω ↦ Z t ω i)) :
    (∀ i : ι, IsStronglyPredictable ℱ (fun t ω ↦ b t (Z t ω) i)) ∧
    (∀ i : ι, ∀ k : κ, IsStronglyPredictable ℱ (fun t ω ↦ σ t (Z t ω) i k)) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hpair : Measurable (fun p : ℝ≥0 × Ω ↦ (p.1, Z p.1 p.2)) :=
    ℱ.measurable_fst_predictable.prodMk
      (isStronglyPredictable_euclideanSpace_of_coord hZ).measurable
  exact ⟨fun i ↦ (((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp hb_cont).measurable.comp
      hpair).stronglyMeasurable,
    fun i k ↦ ((hσ_cont i k).measurable.comp hpair).stronglyMeasurable⟩

/-- Coordinatewise `MemLp` implies `MemLp` for a `EuclideanSpace ℝ ι`-valued function. -/
theorem memLp_euclideanSpace_of_coord {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℝ≥0∞} {f : Ω → EuclideanSpace ℝ ι}
    (hf : ∀ i : ι, MemLp (fun ω ↦ f ω i) p P) : MemLp f p P := by
  classical
  have hsum : f = fun ω ↦ ∑ i : ι, f ω i • EuclideanSpace.single i (1 : ℝ) := by
    ext ω j; simpa [PiLp.projₗ_apply] using (map_sum (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : ι ↦ ℝ) j)
      (fun i ↦ f ω i • EuclideanSpace.single i (1 : ℝ)) Finset.univ).symm ▸ by simp
  rw [hsum]
  exact memLp_finsetSum Finset.univ fun i _ ↦
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))).comp_memLp' (hf i)

/-- A strongly predictable scalar process `H` dominated quadratically by a process `Z` with
uniform compact-horizon $L^2$ bounds is `BrownianIntegrable`. -/
theorem brownianIntegrable_of_sq_le_growth
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ ι} {H : ℝ≥0 → Ω → ℝ} (hpred : IsStronglyPredictable ℱ H)
    (hZ_L2 : ∀ T : ℝ≥0, ∃ C ≥ 0, ∀ t ≤ T, MemLp (Z t) 2 P ∧ ∫ ω, ‖Z t ω‖ ^ 2 ∂P ≤ C)
    (hgrow : ∀ T : ℝ≥0, ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ t ≤ T, ∀ ω, (H t ω) ^ 2 ≤ A + B * ‖Z t ω‖ ^ 2) : BrownianIntegrable ℱ P H := by
  refine ⟨hpred, fun T ↦ ?_⟩
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
  obtain ⟨A, B, _, _, hbd⟩ := hgrow T; obtain ⟨C, _, hZ⟩ := hZ_L2 T
  have hm : AEStronglyMeasurable (Function.uncurry H) ((timeMeasure T).prod P) :=
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).mpr ⟨hm.pow 2, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod (fun a ↦ ‖Function.uncurry H a ^ 2‖ₑ) (hm.pow 2).eNorm]
  refine (?_ : ∫⁻ t, ∫⁻ ω, ‖(H t ω) ^ 2‖ₑ ∂P ∂(timeMeasure T) ≤
      ENNReal.ofReal (A + B * C) * (timeMeasure T) Set.univ).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
  rw [← lintegral_const]; refine lintegral_mono_ae ?_
  rw [timeMeasure_eq_nnvolume_restrict]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  obtain ⟨hmem, hle⟩ := hZ t ht.2
  have hsq : Integrable (fun ω ↦ (H t ω) ^ 2) P :=
    ((integrable_const A).add (hmem.norm.integrable_sq.const_mul B)).mono'
      (((hpred.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable.pow 2)
      (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbd t ht.2 ω)
  rw [show ∫⁻ ω, ‖(H t ω) ^ 2‖ₑ ∂P = ENNReal.ofReal (∫ ω, (H t ω) ^ 2 ∂P) from by
    rw [ofReal_integral_eq_lintegral_ofReal hsq (.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun _ ↦ Real.eNorm_eq_ofReal (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((integral_mono_ae hsq ((integrable_const A).add
    (hmem.norm.integrable_sq.const_mul B)) (.of_forall (hbd t ht.2))).trans ?_)
  simp only [Pi.add_apply]; rw [integral_add (integrable_const A)
    (hmem.norm.integrable_sq.const_mul B), integral_const, probReal_univ, one_smul,
    integral_const_mul]; gcongr

/-- Almost-sure local time integrability and sample-path continuity of the Lebesgue time integral
for any `BrownianIntegrable` process. -/
theorem ae_integrableOn_and_continuous_integral_Ioc_general
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    ∀ᵐ ω ∂P, (∀ T : ℝ≥0, IntegrableOn (fun s ↦ H s ω) (Set.Ioc 0 T) nnvolume) ∧
      Continuous (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) :=
  hH.locallyBrownianIntegrable.ae_integrableOn.mono fun _ hω ↦
    ⟨hω, continuous_integral_Ioc_of_forall_integrable hω⟩

/-- Fixed-time $L^2(P)$ membership and Cauchy-Schwarz $L^2$ bound for the Lebesgue time integral
of a `BrownianIntegrable` process. -/
theorem memLp_and_integral_sq_integral_Ioc_le_general
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) (t : ℝ≥0) :
    MemLp (fun ω ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) 2 P ∧
      ∫ ω, (∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) ^ 2 ∂P ≤
        (t : ℝ) * ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) := by
  have hsq_prod : Integrable (fun p : ℝ≥0 × Ω ↦ (H p.1 p.2) ^ 2) ((timeMeasure t).prod P) :=
    (hH.memLp_timeMeasure t).integrable_sq
  have hsq_int : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 t, (H s ω) ^ 2 ∂nnvolume) P := by
    simpa only [timeMeasure_eq_nnvolume_restrict] using hsq_prod.integral_prod_right
  have hA_meas : AEStronglyMeasurable (fun ω ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) P :=
    (((isStronglyPredictable_integral_Ioc hH.isStronglyPredictable).stronglyAdapted t).mono
      (ℱ.le t)).aestronglyMeasurable
  have hae_cs : ∀ᵐ ω ∂P, (∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) ^ 2 ≤
      (t : ℝ) * ∫ s in Set.Ioc 0 t, (H s ω) ^ 2 ∂nnvolume := by
    filter_upwards [hsq_prod.prod_left_ae,
      ((hH.memLp_timeMeasure t).integrable one_le_two).prod_left_ae] with ω hωsq hωm
    have hmem : MemLp (fun s ↦ H s ω) 2 (timeMeasure t) :=
      (memLp_two_iff_integrable_sq hωm.aestronglyMeasurable).mpr hωsq
    have h1 : |∫ s in Set.Ioc 0 t, H s ω ∂nnvolume| ≤ ∫ s in Set.Ioc 0 t, |H s ω| ∂nnvolume := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s ↦ H s ω)
    rw [← sq_abs (∫ s in Set.Ioc 0 t, H s ω ∂nnvolume)]
    exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans (sq_setIntegral_Ioc_abs_le hmem)
  have hsq_le : Integrable (fun ω ↦ (∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) ^ 2) P :=
    (hsq_int.const_mul (t : ℝ)).mono' (hA_meas.pow 2)
      (hae_cs.mono fun _ hω ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨(memLp_two_iff_integrable_sq hA_meas).mpr hsq_le,
    (integral_mono_ae hsq_le (hsq_int.const_mul (t : ℝ)) hae_cs).trans_eq ?_⟩
  simp only [← timeMeasure_eq_nnvolume_restrict]
  rw [integral_const_mul, integral_prod_symm _ hsq_prod]

/-- Linear growth and basepoint bounds on `[0, T]` derived from joint continuity and local-in-time
spatial Lipschitz continuity of `(b, σ)`. -/
theorem exists_growth_bound_Icc {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x₀ : EuclideanSpace ℝ ι) {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → Matrix ι κ ℝ} (hb_cont : Continuous (Function.uncurry b))
    (hσ_cont : ∀ i k, Continuous fun p : ℝ≥0 × EuclideanSpace ℝ ι ↦ σ p.1 p.2 i k)
    (hLip : ∀ T : ℝ≥0, ∃ L ≥ 0, ∀ t ≤ T, ∀ x y,
      ‖b t x - b t y‖ ^ 2 + ∑ i, ∑ k, (σ t x i k - σ t y i k) ^ 2 ≤ L * ‖x - y‖ ^ 2)
    (T : ℝ≥0) : ∃ L B₀ : ℝ, 0 ≤ L ∧ 0 ≤ B₀ ∧ (∀ t ≤ T, ∀ x y,
      ‖b t x - b t y‖ ^ 2 + ∑ i, ∑ k, (σ t x i k - σ t y i k) ^ 2 ≤ L * ‖x - y‖ ^ 2) ∧
      (∀ t ≤ T, ‖b t x₀‖ ^ 2 + ∑ i, ∑ k, (σ t x₀ i k) ^ 2 ≤ B₀) ∧
      (∀ t ≤ T, ∀ x, ‖b t x‖ ^ 2 + ∑ i, ∑ k, (σ t x i k) ^ 2 ≤
        (2 * B₀ + 4 * L * ‖x₀‖ ^ 2) + 4 * L * ‖x‖ ^ 2) := by
  obtain ⟨L, hL_nn, hL⟩ := hLip T
  let g (t : ℝ≥0) : ℝ := ‖b t x₀‖ ^ 2 + ∑ i : ι, ∑ k : κ, (σ t x₀ i k) ^ 2
  have hg_cont : Continuous g :=
    ((hb_cont.comp (continuous_id.prodMk continuous_const)).norm.pow 2).add
      (continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun k _ ↦
        ((hσ_cont i k).comp (continuous_id.prodMk continuous_const)).pow 2)
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ≥0), le_rfl, zero_le⟩
    hg_cont.continuousOn
  refine ⟨L, g t_max, hL_nn, by dsimp [g]; positivity, hL,
    fun t ht ↦ ht_max ⟨zero_le, ht⟩, fun t ht x ↦ ?_⟩
  have hb_tri : ‖b t x‖ ^ 2 ≤ 2 * ‖b t x₀‖ ^ 2 + 2 * ‖b t x - b t x₀‖ ^ 2 := by
    have h1 : ‖b t x‖ ≤ ‖b t x₀‖ + ‖b t x - b t x₀‖ := by
      calc ‖b t x‖ = ‖b t x₀ + (b t x - b t x₀)‖ := by abel_nf
        _ ≤ ‖b t x₀‖ + ‖b t x - b t x₀‖ := norm_add_le _ _
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, sq_nonneg (‖b t x₀‖ - ‖b t x - b t x₀‖)]
  have hσ_tri : ∑ i : ι, ∑ k : κ, (σ t x i k) ^ 2 ≤ 2 * (∑ i : ι, ∑ k : κ, (σ t x₀ i k) ^ 2) +
      2 * ∑ i : ι, ∑ k : κ, (σ t x i k - σ t x₀ i k) ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ by
      nlinarith [sq_nonneg (σ t x i k - 2 * σ t x₀ i k)]
  have hx_tri : ‖x - x₀‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖x₀‖ ^ 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x x₀) 2, sq_nonneg (‖x‖ - ‖x₀‖)]
  have hB : g t ≤ g t_max := ht_max ⟨zero_le, ht⟩
  have hLxy := hL t ht x x₀; dsimp only [g] at hB ⊢; nlinarith

/-- Any `IsFilteredPreBrownianReal` Itô integral `hW.itoIntegral H` is strongly predictable, even
without assuming `BrownianIntegrable` on `H`. -/
theorem isStronglyPredictable_itoIntegral_any {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (H : ℝ≥0 → Ω → ℝ) :
    IsStronglyPredictable ℱ (hW.itoIntegral H) := by
  classical
  rw [hW.itoIntegral_def]
  split_ifs with h
  · exact (hW.exists_isBrownianItoIntegral h.1 h.2).choose_spec.isStronglyPredictable
  · exact stronglyMeasurable_zero

/-- $L^2((timeMeasure t).prod P)$ comparison from pointwise quadratic domination on `(0, t]`. -/
theorem eLpNorm_timeMeasure_le_of_sq_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω} [IsFiniteMeasure P]
    {t : ℝ≥0} {L : ℝ} (hL : 0 ≤ L) {f : ℝ≥0 × Ω → ℝ} {g : ℝ≥0 × Ω → E}
    (hf_sm : AEStronglyMeasurable f ((timeMeasure t).prod P))
    (hbd : ∀ s ∈ Set.Ioc 0 t, ∀ ω, (f (s, ω)) ^ 2 ≤ L * ‖g (s, ω)‖ ^ 2) :
    eLpNorm f 2 ((timeMeasure t).prod P) ≤
      ENNReal.ofReal (Real.sqrt L) * eLpNorm g 2 ((timeMeasure t).prod P) := by
  have hnull : ((timeMeasure t).prod P) ((Set.Ioc 0 t)ᶜ ×ˢ (Set.univ : Set Ω)) = 0 := by
    rw [Measure.prod_prod, timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl,
      Set.compl_inter_self, measure_empty, zero_mul]
  have hae : (fun p ↦ ‖f p‖) ≤ᵐ[(timeMeasure t).prod P] fun p ↦ ‖Real.sqrt L • g p‖ := by
    filter_upwards [compl_mem_ae_iff.mpr hnull] with p hp
    have h2 := Real.sqrt_le_sqrt (hbd p.1 (by simpa using hp) p.2)
    rw [Real.sqrt_sq_eq_abs, ← Real.norm_eq_abs, Real.sqrt_mul hL,
      Real.sqrt_sq (norm_nonneg _)] at h2
    simpa [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)] using h2
  have hsc := eLpNorm_const_smul (Real.sqrt L) g 2 ((timeMeasure t).prod P)
  rw [Real.eNorm_eq_ofReal (Real.sqrt_nonneg _)] at hsc
  exact (eLpNorm_mono_ae hf_sm hae).trans_eq hsc

/-- Coordinatewise `BrownianIntegrable` regularity for `(b(·, Z), σ(·, Z))` whenever `Z` is
coordinatewise strongly predictable with uniform compact-horizon $L^2$ bounds. -/
theorem brownianIntegrable_b_sigma_of_uniform_L2
    {ι κ Ω : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (x₀ : EuclideanSpace ℝ ι) {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → Matrix ι κ ℝ} (hb_cont : Continuous (Function.uncurry b))
    (hσ_cont : ∀ i k, Continuous fun p : ℝ≥0 × EuclideanSpace ℝ ι ↦ σ p.1 p.2 i k)
    (hLip : ∀ T : ℝ≥0, ∃ L ≥ 0, ∀ t ≤ T, ∀ x y,
      ‖b t x - b t y‖ ^ 2 + ∑ i, ∑ k, (σ t x i k - σ t y i k) ^ 2 ≤ L * ‖x - y‖ ^ 2)
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hZ_pred : ∀ i : ι, IsStronglyPredictable ℱ (fun t ω ↦ Z t ω i))
    (hZ_L2 : ∀ T : ℝ≥0, ∃ C ≥ 0, ∀ t ≤ T, MemLp (Z t) 2 P ∧ ∫ ω, ‖Z t ω‖ ^ 2 ∂P ≤ C) :
    (∀ i : ι, BrownianIntegrable ℱ P (fun t ω ↦ b t (Z t ω) i)) ∧
    (∀ i : ι, ∀ k : κ, BrownianIntegrable ℱ P (fun t ω ↦ σ t (Z t ω) i k)) := by
  obtain ⟨hb_pred, hσ_pred⟩ := isStronglyPredictable_comp_continuous hb_cont hσ_cont hZ_pred
  refine ⟨fun i ↦ brownianIntegrable_of_sq_le_growth (hb_pred i) hZ_L2 fun T ↦ ?_,
    fun i k ↦ brownianIntegrable_of_sq_le_growth (hσ_pred i k) hZ_L2 fun T ↦ ?_⟩
  · obtain ⟨L, B₀, _, _, _, _, hgrow⟩ := exists_growth_bound_Icc x₀ hb_cont hσ_cont hLip T
    refine ⟨2 * B₀ + 4 * L * ‖x₀‖ ^ 2, 4 * L, by positivity, by positivity, fun t ht ω ↦ ?_⟩
    exact (by simpa [Real.norm_eq_abs] using sq_le_sq.mpr ((PiLp.norm_apply_le (b t (Z t ω))
      i).trans (le_abs_self _)) : (b t (Z t ω) i) ^ 2 ≤ ‖b t (Z t ω)‖ ^ 2).trans
      ((le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        sq_nonneg _)).trans (hgrow t ht (Z t ω)))
  · obtain ⟨L, B₀, _, _, _, _, hgrow⟩ := exists_growth_bound_Icc x₀ hb_cont hσ_cont hLip T
    refine ⟨2 * B₀ + 4 * L * ‖x₀‖ ^ 2, 4 * L, by positivity, by positivity, fun t ht ω ↦ ?_⟩
    exact ((Finset.single_le_sum (fun k' _ ↦ sq_nonneg (σ t (Z t ω) i k'))
      (Finset.mem_univ k)).trans (Finset.single_le_sum (f := fun i' ↦ ∑ k' : κ,
      (σ t (Z t ω) i' k') ^ 2) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i))).trans ((le_add_of_nonneg_left (sq_nonneg _)).trans
      (hgrow t ht (Z t ω)))

end MultiItoEstimates

/-! ### 3. Pathwise Uniqueness under Local-in-Time Spatial Lipschitz Bounds -/

section PathwiseUniqueness

variable {ι κ Ω : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- **Pathwise uniqueness** for multivariate Lipschitz SDEs: under local-in-time spatial
Lipschitz bounds on every compact horizon `[0, T]`, any two `IsMultiSDESolution` processes with the
same initial value `x₀` are indistinguishable (`X ≡ᵐ[P] Y`). -/
theorem IsMultiSDESolution.indist
    {hW : IsFilteredIndepPreBrownian ℱ W P} (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {x₀ : EuclideanSpace ℝ ι} {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → Matrix ι κ ℝ} {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hLip : ∀ T : ℝ≥0, ∃ L ≥ 0, ∀ t ≤ T, ∀ x y,
      ‖b t x - b t y‖ ^ 2 + ∑ i, ∑ k, (σ t x i k - σ t y i k) ^ 2 ≤ L * ‖x - y‖ ^ 2)
    (hX : IsMultiSDESolution ℱ W P hW x₀ b σ X) (hY : IsMultiSDESolution ℱ W P hW x₀ b σ Y) :
    X ≡ᵐ[P] Y := by
  have := hW.isProbabilityMeasure
  rw [indist_iff_forall_ae_eq hX.ae_continuous hY.ae_continuous]; intro T
  obtain ⟨L, _, hL⟩ := hLip T
  let Z (t : ℝ≥0) (ω : Ω) := X t ω - Y t ω
  let a (i : ι) (t : ℝ≥0) (ω : Ω) := b t (X t ω) i - b t (Y t ω) i
  let d (i : ι) (k : κ) (t : ℝ≥0) (ω : Ω) := σ t (X t ω) i k - σ t (Y t ω) i k
  have hZ (i : ι) : IsMultiItoProcess ℱ W P hW.coord_isFilteredPreBrownianReal
      (fun t ω ↦ Z t ω i) (fun _ ↦ 0) (a i) (d i) := by
    simpa only [Z, a, d, PiLp.sub_apply, sub_self] using IsMultiItoProcess.sub_coord hW hW_cont i
      (hX.isMultiItoProcess_coord i) (hY.isMultiItoProcess_coord i)
  have hcont_i (i : ι) : ContinuousOn (fun r : ℝ ↦ ∫ ω, (Z r.toNNReal ω i) ^ 2 ∂P)
      (Set.Icc 0 (T : ℝ)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let S (ω : Ω) := sSup ((fun s ↦ |Z s ω i|) '' Set.Icc 0 T)
    refine continuous_of_dominated (bound := fun ω ↦ (S ω) ^ 2)
      (fun r ↦ ((hZ i).memLp_X r.val.toNNReal).integrable_sq.aestronglyMeasurable)
      (fun r ↦ ((hZ i).ae_continuous_X).mono fun ω hω ↦ ?_)
      ((hZ i).memLp_sSup_abs_Icc hW_cont T).integrable_sq (((hZ i).ae_continuous_X).mono fun ω hω ↦
        (hω.comp (continuous_real_toNNReal.comp continuous_subtypeVal)).pow 2)
    have hr_le : r.val.toNNReal ≤ T := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ r.property.1]; exact r.property.2
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (Z r.val.toNNReal ω i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_csSup (isCompact_Icc.image hω.abs).bddAbove
      ⟨r.val.toNNReal, ⟨zero_le, hr_le⟩, rfl⟩) 2
  let φ (r : ℝ) : ℝ := ∑ i : ι, ∫ ω, (Z r.toNNReal ω i) ^ 2 ∂P
  let K : ℝ := 3 * ((T : ℝ) + (Fintype.card κ : ℝ)) * L
  have hφ_ineq : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ), φ r ≤ 0 + K * ∫ u in (0 : ℝ)..r, φ u := by
    intro r hr; let s : ℝ≥0 := r.toNNReal
    have hs_coe : (s : ℝ) = r := Real.coe_toNNReal r hr.1
    have hsT : s ≤ T := by rw [← NNReal.coe_le_coe, hs_coe]; exact hr.2
    have hZ_int (i : ι) : Integrable (fun u ↦ ∫ ω, (Z u ω i) ^ 2 ∂P) (timeMeasure s) :=
      ((hZ i).memLp_timeMeasure hW_cont s).integrable_sq.integral_prod_left
    have hsum_step : φ r ≤ 3 * ((T : ℝ) + (Fintype.card κ : ℝ)) *
        ∫ u, (∑ i : ι, ((∫ ω, (a i u ω) ^ 2 ∂P) + ∑ k : κ, ∫ ω, (d i k u ω) ^ 2 ∂P))
          ∂(timeMeasure s) := by
      have hLHS : ∫ ω, ‖Z s ω‖ ^ 2 ∂P = φ r := by
        simp_rw [EuclideanSpace.real_norm_sq_eq]
        rw [integral_finsetSum Finset.univ fun i _ ↦ ((hZ i).memLp_X s).integrable_sq]
      exact hLHS ▸ IsMultiItoProcess.integral_sum_sq_zero_init_le hW_cont hZ hsT
    have hmono : ∫ u, (∑ i : ι, ((∫ ω, (a i u ω) ^ 2 ∂P) +
          ∑ k : κ, ∫ ω, (d i k u ω) ^ 2 ∂P)) ∂(timeMeasure s) ≤
        L * ∫ u, (∑ i : ι, ∫ ω, (Z u ω i) ^ 2 ∂P) ∂(timeMeasure s) := by
      rw [← integral_const_mul]
      refine integral_mono_ae (integrable_finsetSum Finset.univ fun i _ ↦
        ((hZ i).brownianIntegrable_drift.memLp_timeMeasure s).integrable_sq.integral_prod_left.add
        (integrable_finsetSum Finset.univ fun k _ ↦ (((hZ i).brownianIntegrable_diff
          k).memLp_timeMeasure s).integrable_sq.integral_prod_left))
        ((integrable_finsetSum Finset.univ fun i _ ↦ hZ_int i).const_mul L) ?_
      rw [timeMeasure_eq_nnvolume_restrict]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hbound := integral_sq_drift_diff_sub_le (hL u (hu.2.trans hsT))
        (fun i ↦ (hZ i).brownianIntegrable_drift.isStronglyPredictable.stronglyAdapted u)
        (fun i k ↦ ((hZ i).brownianIntegrable_diff k).isStronglyPredictable.stronglyAdapted u)
        ((hX.memLp u).sub (hY.memLp u))
      have hsum_eq : ∑ i : ι, ∫ ω, (Z u ω i) ^ 2 ∂P = ∫ ω, ‖X u ω - Y u ω‖ ^ 2 ∂P := by
        simp_rw [EuclideanSpace.real_norm_sq_eq]
        exact (integral_finsetSum Finset.univ fun i _ ↦ ((hZ i).memLp_X u).integrable_sq).symm
      exact hsum_eq ▸ hbound.2
    have hZ_eq : ∫ u, (∑ i : ι, ∫ ω, (Z u ω i) ^ 2 ∂P) ∂(timeMeasure s) =
        ∫ u in (0 : ℝ)..r, φ u := by
      rw [integral_finsetSum Finset.univ fun i _ ↦ hZ_int i]
      simp_rw [integral_timeMeasure s, hs_coe,
        intervalIntegral.integral_of_le hr.1]
      exact (integral_finsetSum Finset.univ fun i _ ↦ ((hcont_i i).mono
        (Set.Icc_subset_Icc_right hr.2)).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self).symm
    have hmul := mul_le_mul_of_nonneg_left hmono
      (by positivity : (0 : ℝ) ≤ 3 * ((T : ℝ) + (Fintype.card κ : ℝ)))
    rw [hZ_eq] at hmul; exact hsum_step.trans (hmul.trans_eq (by dsimp [K]; ring))
  have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral
    (continuousOn_finsetSum Finset.univ fun i _ ↦ hcont_i i).integrableOn_Icc (by positivity)
    ((ae_restrict_mem measurableSet_Icc).mono hφ_ineq) ⟨T.coe_nonneg, le_rfl⟩
    (hφ_ineq (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩)
  simp only [zero_mul] at hgr
  have hcoord0 (i : ι) : (fun ω ↦ X T ω i) =ᵐ[P] fun ω ↦ Y T ω i := by
    have hle : ∫ ω, (Z T ω i) ^ 2 ∂P ≤ φ (T : ℝ) := by
      dsimp only [φ]; simpa only [Real.toNNReal_coe] using Finset.single_le_sum
        (f := fun j ↦ ∫ ω, (Z T ω j) ^ 2 ∂P) (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (Finset.mem_univ i)
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      ((hZ i).memLp_X T).integrable_sq).mp (le_antisymm (hle.trans hgr)
        (integral_nonneg fun _ ↦ sq_nonneg _))] with ω hω
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)
  filter_upwards [ae_all_iff.mpr hcoord0] with ω hω
  ext i; exact hω i

end PathwiseUniqueness

end ProbabilityTheory
