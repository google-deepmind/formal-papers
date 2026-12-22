module

public import PaperLib.Combinatorics.Enumerative.Mahonian.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.UniformOn

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.GroupTheory.Coxeter.Length
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.CentralLimitTheorem

/-!
# Mallows $\phi$ Ranking Distribution, Kendall's $\tau$ Distance, and Fligner--Verducci CLT

This module develops the mathematical theory of the Mallows $\phi$ exponential-family distribution
on the finite symmetric group `Equiv.Perm (Fin J)` with respect to Kendall's $\tau$ distance,
including exact Fligner--Verducci factorizations, moments, inverse mean mapping, and the central
limit theorem for sample mean Kendall's $\tau$ distances:

1. **Kendall's $\tau$ distance**: `ProbabilityTheory.kendallTauDist`, defined as
   `PaperLib.Equiv.Perm.invCount (τ⁻¹ * σ)`, with item-pair inversion characterizations, Coxeter
   length identification, symmetry, definiteness, left invariance, triangle inequality, triangular
   upper bound $\binom{J}{2}$, and order-reversal complementation.
2. **Mallows normalizing constant and derivatives**: `ProbabilityTheory.mallowsPsi`,
   `ProbabilityTheory.mallowsPsiDeriv`, `ProbabilityTheory.mallowsPsiDeriv2`, Fligner--Verducci
   product factorization and closed quotient product for $\theta \ne 0$, smoothness, strict
   monotonicity, and strict convexity sign checks for $J \ge 2$.
3. **Mallows probability measure**: `ProbabilityTheory.mallowsMeasure`, probability measure
   instance, singleton mass evaluations, specialization to `uniformOn Set.univ` at $\theta = 0$,
   Bochner integration over `Equiv.Perm (Fin J)`, left-translation and reversal symmetries,
   location-invariance of the Kendall's $\tau$ law, and exact moment- and cumulant-generating
   functions.
4. **Mean, variance, closed-form Fligner--Verducci identities, and inverse mean map**:
   `ProbabilityTheory.mallowsKappa`, `ProbabilityTheory.mallowsVar`, identification with the
   expectation and variance of `kendallTauDist · π₀`, logarithmic-derivative proofs of the
   Fligner--Verducci closed-form sums for $\theta \ne 0$, strict positivity of variance and strict
   anti-monotonicity for $J \ge 2$, limits at $\pm \infty$, and the inverse mapping
   `ProbabilityTheory.mallowsKappaInv` on $(0, \binom{J}{2})$ with continuity and derivative
   $-(\mathrm{Var}_\theta)^{-1}$.
5. **Fligner--Verducci central limit theorem**: weak convergence of centered and standardized
   sample-mean Kendall's $\tau$ distances of i.i.d. Mallows permutations to Gaussian limits.

## Main declarations

- `ProbabilityTheory.kendallTauDist`, `ProbabilityTheory.kendallTauDist_def`,
  `ProbabilityTheory.kendallTauDist_eq_permCoxeterSystem_length`,
  `ProbabilityTheory.kendallTauDist_eq_card_filter`,
  `ProbabilityTheory.kendallTauDist_eq_card_filter_lt`,
  `ProbabilityTheory.kendallTauDist_symm`, `ProbabilityTheory.kendallTauDist_eq_zero_iff`,
  `ProbabilityTheory.kendallTauDist_mul_left`, `ProbabilityTheory.kendallTauDist_triangle`,
  `ProbabilityTheory.kendallTauDist_le_choose_two`,
  `ProbabilityTheory.kendallTauDist_mul_revPerm_add`: Kendall's $\tau$ metric API.
- `ProbabilityTheory.mallowsPsi`, `ProbabilityTheory.mallowsPsiDeriv`,
  `ProbabilityTheory.mallowsPsiDeriv2`, `ProbabilityTheory.mallowsPsi_eq_prod_sum`,
  `ProbabilityTheory.mallowsPsi_eq_prod_div`, `ProbabilityTheory.hasDerivAt_mallowsPsi`,
  `ProbabilityTheory.hasDerivAt_mallowsPsiDeriv`: normalizing function and derivatives.
- `ProbabilityTheory.mallowsMeasure`, `ProbabilityTheory.instIsProbabilityMeasureMallowsMeasure`,
  `ProbabilityTheory.mallowsMeasure_real_singleton`,
  `ProbabilityTheory.mallowsMeasure_zero_eq_uniformOn`,
  `ProbabilityTheory.integral_mallowsMeasure`, `ProbabilityTheory.map_mulLeft_mallowsMeasure`,
  `ProbabilityTheory.map_mulRight_revPerm_mallowsMeasure`,
  `ProbabilityTheory.identDistrib_kendallTauDist_mallowsMeasure`,
  `ProbabilityTheory.mgf_kendallTauDist_mallowsMeasure`: Mallows measure, symmetries, and MGF.
- `ProbabilityTheory.mallowsKappa`, `ProbabilityTheory.mallowsVar`,
  `ProbabilityTheory.integral_kendallTauDist_mallowsMeasure`,
  `ProbabilityTheory.variance_kendallTauDist_mallowsMeasure`,
  `ProbabilityTheory.mallowsKappa_eq_sub_sum`, `ProbabilityTheory.mallowsVar_eq_sub_sum`,
  `ProbabilityTheory.hasDerivAt_mallowsKappa`, `ProbabilityTheory.mallowsVar_pos`,
  `ProbabilityTheory.strictAnti_mallowsKappa`, `ProbabilityTheory.mallowsKappaInv`,
  `ProbabilityTheory.hasDerivAt_mallowsKappaInv`,
  `ProbabilityTheory.mallowsKappaInv_choose_two_sub`: mean, variance, Fligner--Verducci
  identities, and inverse mapping.
- `ProbabilityTheory.tendstoInDistribution_sampleMean_kendallTauDist_mallowsMeasure`,
  `ProbabilityTheory.tendstoInDistribution_std_sampleMean_kendallTauDist_mallowsMeasure`:
  Fligner--Verducci central limit theorems.

## References

* Michael Pearce, Elena A. Erosheva, *On the validity of bootstrap uncertainty estimates in the
  Mallows-Binomial model*, arXiv:2206.12365 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Kendall's tau distance on `Equiv.Perm (Fin J)` -/

section KendallTau

variable {J : ℕ}

/-- **Kendall's $\tau$ distance** between permutations $\sigma, \tau \in \mathfrak{S}_J$, defined
as the inversion count `PaperLib.Equiv.Perm.invCount (τ⁻¹ * σ)`, counting unordered pairs of items
placed in opposite relative order by $\sigma$ and $\tau$. -/
def kendallTauDist (σ τ : Equiv.Perm (Fin J)) : ℕ :=
  PaperLib.Equiv.Perm.invCount (τ⁻¹ * σ)

/-- Definitional unfolding of `ProbabilityTheory.kendallTauDist`. -/
theorem kendallTauDist_def (σ τ : Equiv.Perm (Fin J)) :
    kendallTauDist σ τ = PaperLib.Equiv.Perm.invCount (τ⁻¹ * σ) := rfl

/-- Identification of `kendallTauDist` with Coxeter length in `TauCeti.permCoxeterSystem`. -/
theorem kendallTauDist_eq_permCoxeterSystem_length (σ τ : Equiv.Perm (Fin J)) :
    kendallTauDist σ τ = (TauCeti.permCoxeterSystem J).length (τ⁻¹ * σ) := by
  rw [kendallTauDist_def, PaperLib.Equiv.Perm.invCount_eq_permCoxeterSystem_length]

/-- Directed item-pair characterization of `kendallTauDist`: `kendallTauDist σ τ` counts pairs
`(a, b)` of items ordered before `b` in `σ` (`σ⁻¹ a < σ⁻¹ b`) and after `b` in `τ`
(`τ⁻¹ b < τ⁻¹ a`). -/
theorem kendallTauDist_eq_card_filter (σ τ : Equiv.Perm (Fin J)) :
    kendallTauDist σ τ =
      (Finset.univ.filter fun p : Fin J × Fin J ↦
        σ⁻¹ p.1 < σ⁻¹ p.2 ∧ τ⁻¹ p.2 < τ⁻¹ p.1).card := by
  rw [kendallTauDist_def, PaperLib.Equiv.Perm.invCount_eq_card_filter]
  refine Finset.card_bij (fun p _ ↦ (σ p.1, σ p.2)) ?_ ?_ ?_
  · intro p hp
    have hp2 := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · simpa using hp2.1
    · simpa [Equiv.Perm.mul_apply] using hp2.2
  · intro p₁ _ p₂ _ h
    exact Prod.ext (σ.injective (Prod.ext_iff.mp h).1) (σ.injective (Prod.ext_iff.mp h).2)
  · intro q hq
    have hq2 := (Finset.mem_filter.mp hq).2
    refine ⟨(σ⁻¹ q.1, σ⁻¹ q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by simp⟩
    · exact hq2.1
    · simpa [Equiv.Perm.mul_apply] using hq2.2

/-- Canonical unordered item-pair characterization of `kendallTauDist`: `kendallTauDist σ τ`
counts pairs `(a, b)` with `a < b` whose relative order differs between `σ⁻¹` and `τ⁻¹`. -/
theorem kendallTauDist_eq_card_filter_lt (σ τ : Equiv.Perm (Fin J)) :
    kendallTauDist σ τ =
      (Finset.univ.filter fun p : Fin J × Fin J ↦
        p.1 < p.2 ∧ (σ⁻¹ p.1 < σ⁻¹ p.2 ↔ τ⁻¹ p.2 < τ⁻¹ p.1)).card := by
  classical
  rw [kendallTauDist_eq_card_filter]
  refine Finset.card_bij
    (fun p _ ↦ if p.1 < p.2 then (p.1, p.2) else (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have hne : p.1 ≠ p.2 := fun h ↦ by simp [h] at hp
    split_ifs with hlt
    · exact ⟨hlt, iff_of_true hp.1 hp.2⟩
    · refine ⟨lt_of_le_of_ne (not_lt.mp hlt) hne.symm, iff_of_false ?_ ?_⟩
      · exact not_lt.mpr hp.1.le
      · exact not_lt.mpr hp.2.le
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    by_cases h1 : p₁.1 < p₁.2 <;> by_cases h2 : p₂.1 < p₂.2 <;> simp only [h1, h2, ↓reduceIte] at h
    · exact h
    · have hfst : p₁.1 = p₂.2 := (Prod.ext_iff.mp h).1
      have hsnd : p₁.2 = p₂.1 := (Prod.ext_iff.mp h).2
      rw [hfst, hsnd] at hp₁
      exact absurd (hp₁.1.trans hp₂.1) (lt_irrefl _)
    · have hfst : p₁.2 = p₂.1 := (Prod.ext_iff.mp h).1
      have hsnd : p₁.1 = p₂.2 := (Prod.ext_iff.mp h).2
      rw [← hfst, ← hsnd] at hp₂
      exact absurd (hp₁.1.trans hp₂.1) (lt_irrefl _)
    · exact Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    by_cases hord : σ⁻¹ q.1 < σ⁻¹ q.2
    · have hpi : τ⁻¹ q.2 < τ⁻¹ q.1 := hq.2.mp hord
      refine ⟨(q.1, q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hord, hpi⟩, ?_⟩
      simp [hq.1]
    · have hne : q.1 ≠ q.2 := hq.1.ne
      have hord' : σ⁻¹ q.2 < σ⁻¹ q.1 :=
        lt_of_le_of_ne (not_lt.mp hord) (σ⁻¹.injective.ne hne.symm)
      have hnot : ¬ τ⁻¹ q.2 < τ⁻¹ q.1 := mt hq.2.mpr hord
      have hpi' : τ⁻¹ q.1 < τ⁻¹ q.2 :=
        lt_of_le_of_ne (not_lt.mp hnot) (τ⁻¹.injective.ne hne)
      refine ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hord', hpi'⟩, ?_⟩
      simp [not_lt.mpr hq.1.le]

/-- Symmetry of Kendall's $\tau$ distance. -/
theorem kendallTauDist_symm (σ τ : Equiv.Perm (Fin J)) :
    kendallTauDist σ τ = kendallTauDist τ σ := by
  have hinv : (τ⁻¹ * σ)⁻¹ = σ⁻¹ * τ := by simp [mul_inv_rev]
  rw [kendallTauDist_def, kendallTauDist_def, ← PaperLib.Equiv.Perm.invCount_inv (τ⁻¹ * σ), hinv]

/-- Kendall's $\tau$ distance from a permutation to itself is `0`. -/
@[simp, grind =]
theorem kendallTauDist_self (σ : Equiv.Perm (Fin J)) : kendallTauDist σ σ = 0 := by
  simp [kendallTauDist_def]

/-- Kendall's $\tau$ distance vanishes if and only if the two permutations coincide. -/
@[simp, grind =]
theorem kendallTauDist_eq_zero_iff {σ τ : Equiv.Perm (Fin J)} :
    kendallTauDist σ τ = 0 ↔ σ = τ := by
  rw [kendallTauDist_def, PaperLib.Equiv.Perm.invCount_eq_zero_iff, inv_mul_eq_one, eq_comm]

/-- Kendall's $\tau$ distance to the identity permutation `1` equals
`PaperLib.Equiv.Perm.invCount σ`. -/
@[simp, grind =]
theorem kendallTauDist_one_right (σ : Equiv.Perm (Fin J)) :
    kendallTauDist σ 1 = PaperLib.Equiv.Perm.invCount σ := by
  simp [kendallTauDist_def]

/-- Kendall's $\tau$ distance from the identity permutation `1` equals
`PaperLib.Equiv.Perm.invCount τ`. -/
@[simp, grind =]
theorem kendallTauDist_one_left (τ : Equiv.Perm (Fin J)) :
    kendallTauDist 1 τ = PaperLib.Equiv.Perm.invCount τ := by
  rw [kendallTauDist_symm, kendallTauDist_one_right]

/-- Every pair of permutations on `Fin 0` has Kendall's $\tau$ distance `0`. -/
@[simp, grind =]
theorem kendallTauDist_zero_dim (σ τ : Equiv.Perm (Fin 0)) : kendallTauDist σ τ = 0 := by
  simp [kendallTauDist_def]

/-- Every pair of permutations on `Fin 1` has Kendall's $\tau$ distance `0`. -/
@[simp, grind =]
theorem kendallTauDist_fin_one (σ τ : Equiv.Perm (Fin 1)) : kendallTauDist σ τ = 0 := by
  simp [kendallTauDist_def]

/-- Left invariance of Kendall's $\tau$ distance under multiplication in `Equiv.Perm (Fin J)`. -/
@[simp, grind =]
theorem kendallTauDist_mul_left (ρ σ τ : Equiv.Perm (Fin J)) :
    kendallTauDist (ρ * σ) (ρ * τ) = kendallTauDist σ τ := by
  simp [kendallTauDist_def, mul_inv_rev, mul_assoc]

/-- Triangle inequality for Kendall's $\tau$ distance. -/
theorem kendallTauDist_triangle (σ ρ τ : Equiv.Perm (Fin J)) :
    kendallTauDist σ τ ≤ kendallTauDist σ ρ + kendallTauDist ρ τ := by
  rw [kendallTauDist_eq_permCoxeterSystem_length,
    kendallTauDist_eq_permCoxeterSystem_length,
    kendallTauDist_eq_permCoxeterSystem_length]
  have hmul : τ⁻¹ * σ = (τ⁻¹ * ρ) * (ρ⁻¹ * σ) := by simp [mul_assoc]
  rw [hmul]
  exact ((TauCeti.permCoxeterSystem J).length_mul_le (τ⁻¹ * ρ) (ρ⁻¹ * σ)).trans_eq (add_comm _ _)

/-- Sharp triangular upper bound on Kendall's $\tau$ distance: `kendallTauDist σ τ ≤ J.choose 2`. -/
theorem kendallTauDist_le_choose_two (σ τ : Equiv.Perm (Fin J)) :
    kendallTauDist σ τ ≤ J.choose 2 :=
  PaperLib.Equiv.Perm.invCount_le_choose_two _

/-- Right-reversal complementation sum for Kendall's $\tau$ distance:
`kendallTauDist (σ * Fin.revPerm) τ + kendallTauDist σ τ = J.choose 2`. -/
theorem kendallTauDist_mul_revPerm_add (σ τ : Equiv.Perm (Fin J)) :
    kendallTauDist (σ * Fin.revPerm) τ + kendallTauDist σ τ = J.choose 2 := by
  rw [kendallTauDist_def, kendallTauDist_def, ← mul_assoc]
  exact PaperLib.Equiv.Perm.invCount_mul_revPerm_add (τ⁻¹ * σ)

/-- Right-reversal identity:
`kendallTauDist (σ * Fin.revPerm) τ = J.choose 2 - kendallTauDist σ τ`. -/
theorem kendallTauDist_mul_revPerm (σ τ : Equiv.Perm (Fin J)) :
    kendallTauDist (σ * Fin.revPerm) τ = J.choose 2 - kendallTauDist σ τ := by
  have h := kendallTauDist_mul_revPerm_add σ τ
  omega

/-- Reversing the center permutation complements Kendall's $\tau$ distance to `J.choose 2`. -/
theorem kendallTauDist_revPerm_right_add (σ τ : Equiv.Perm (Fin J)) :
    kendallTauDist σ (τ * Fin.revPerm) + kendallTauDist σ τ = J.choose 2 := by
  rw [kendallTauDist_symm σ (τ * Fin.revPerm), kendallTauDist_symm σ τ]
  exact kendallTauDist_mul_revPerm_add τ σ

end KendallTau

/-! ### Mallows normalizing constant `mallowsPsi`, Fligner--Verducci product, and derivatives -/

section MallowsPsi

/-- Normalizing constant $\psi_J(\theta) = \sum_{\sigma \in \mathfrak{S}_J}
\exp(-\theta\,\mathrm{inv}(\sigma))$ of the Mallows $\phi$ distribution on $\mathfrak{S}_J$. -/
noncomputable def mallowsPsi (J : ℕ) (θ : ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin J), Real.exp (-θ * (PaperLib.Equiv.Perm.invCount σ : ℝ))

/-- Definitional unfolding of `ProbabilityTheory.mallowsPsi`. -/
theorem mallowsPsi_def (J : ℕ) (θ : ℝ) :
    mallowsPsi J θ =
      ∑ σ : Equiv.Perm (Fin J), Real.exp (-θ * (PaperLib.Equiv.Perm.invCount σ : ℝ)) := rfl

/-- First derivative of `mallowsPsi J`:
$\psi_J'(\theta) = -\sum_{\sigma \in \mathfrak{S}_J} \mathrm{inv}(\sigma)
\exp(-\theta\,\mathrm{inv}(\sigma))$. -/
noncomputable def mallowsPsiDeriv (J : ℕ) (θ : ℝ) : ℝ :=
  -∑ σ : Equiv.Perm (Fin J),
    (PaperLib.Equiv.Perm.invCount σ : ℝ) *
      Real.exp (-θ * (PaperLib.Equiv.Perm.invCount σ : ℝ))

/-- Definitional unfolding of `ProbabilityTheory.mallowsPsiDeriv`. -/
theorem mallowsPsiDeriv_def (J : ℕ) (θ : ℝ) :
    mallowsPsiDeriv J θ =
      -∑ σ : Equiv.Perm (Fin J),
        (PaperLib.Equiv.Perm.invCount σ : ℝ) *
          Real.exp (-θ * (PaperLib.Equiv.Perm.invCount σ : ℝ)) := rfl

/-- Second derivative of `mallowsPsi J`:
$\psi_J''(\theta) = \sum_{\sigma \in \mathfrak{S}_J} \mathrm{inv}(\sigma)^2
\exp(-\theta\,\mathrm{inv}(\sigma))$. -/
noncomputable def mallowsPsiDeriv2 (J : ℕ) (θ : ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin J),
    (PaperLib.Equiv.Perm.invCount σ : ℝ) ^ 2 *
      Real.exp (-θ * (PaperLib.Equiv.Perm.invCount σ : ℝ))

/-- Definitional unfolding of `ProbabilityTheory.mallowsPsiDeriv2`. -/
theorem mallowsPsiDeriv2_def (J : ℕ) (θ : ℝ) :
    mallowsPsiDeriv2 J θ =
      ∑ σ : Equiv.Perm (Fin J),
        (PaperLib.Equiv.Perm.invCount σ : ℝ) ^ 2 *
          Real.exp (-θ * (PaperLib.Equiv.Perm.invCount σ : ℝ)) := rfl

/-- For every `J : ℕ` and `θ : ℝ`, `1 ≤ mallowsPsi J θ` (coming from the identity term `σ = 1`). -/
theorem one_le_mallowsPsi (J : ℕ) (θ : ℝ) : 1 ≤ mallowsPsi J θ := by
  rw [mallowsPsi_def]
  have h1 :
      (1 : ℝ) = Real.exp (-θ * (PaperLib.Equiv.Perm.invCount (1 : Equiv.Perm (Fin J)) : ℝ)) := by
    simp
  rw [h1]
  exact Finset.single_le_sum
    (f := fun σ : Equiv.Perm (Fin J) ↦ Real.exp (-θ * (PaperLib.Equiv.Perm.invCount σ : ℝ)))
    (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ 1)

/-- Strict positivity `0 < mallowsPsi J θ` for all `J : ℕ` and `θ : ℝ`. -/
theorem mallowsPsi_pos (J : ℕ) (θ : ℝ) : 0 < mallowsPsi J θ :=
  lt_of_lt_of_le zero_lt_one (one_le_mallowsPsi J θ)

/-- Non-vanishing `mallowsPsi J θ ≠ 0` for all `J : ℕ` and `θ : ℝ`. -/
theorem mallowsPsi_ne_zero (J : ℕ) (θ : ℝ) : mallowsPsi J θ ≠ 0 :=
  (mallowsPsi_pos J θ).ne'

/-- At `θ = 0`, `mallowsPsi J 0 = J !`. -/
@[simp, grind =]
theorem mallowsPsi_zero_eq_factorial (J : ℕ) : mallowsPsi J 0 = (J.factorial : ℝ) := by
  simp [mallowsPsi_def, Fintype.card_perm]

/-- At `J = 0`, `mallowsPsi 0 θ = 1` for all `θ : ℝ`. -/
@[simp, grind =]
theorem mallowsPsi_zero_dim (θ : ℝ) : mallowsPsi 0 θ = 1 := by
  simp [mallowsPsi_def, Finset.univ_unique]

/-- At `J = 1`, `mallowsPsi 1 θ = 1` for all `θ : ℝ`. -/
@[simp, grind =]
theorem mallowsPsi_one_dim (θ : ℝ) : mallowsPsi 1 θ = 1 := by
  simp [mallowsPsi_def, Finset.univ_unique]

/-- Center-invariance of the normalizing sum: for any center permutation `π₀`,
`mallowsPsi J θ = ∑ σ, exp (-θ * kendallTauDist σ π₀)`. -/
theorem mallowsPsi_eq_sum_kendallTauDist (J : ℕ) (π₀ : Equiv.Perm (Fin J)) (θ : ℝ) :
    mallowsPsi J θ = ∑ σ : Equiv.Perm (Fin J), Real.exp (-θ * (kendallTauDist σ π₀ : ℝ)) := by
  rw [mallowsPsi_def]
  refine Fintype.sum_equiv (Equiv.mulLeft π₀) _ _ fun σ ↦ ?_
  simp only [Equiv.coe_mulLeft, kendallTauDist_def, inv_mul_cancel_left]

/-- Order-reversal identity for `mallowsPsi`:
`mallowsPsi J (-θ) = Real.exp (θ * (J.choose 2 : ℝ)) * mallowsPsi J θ`. -/
theorem mallowsPsi_neg (J : ℕ) (θ : ℝ) :
    mallowsPsi J (-θ) = Real.exp (θ * (J.choose 2 : ℝ)) * mallowsPsi J θ := by
  rw [mallowsPsi_def, mallowsPsi_def, Finset.mul_sum]
  refine (Fintype.sum_equiv (Equiv.mulRight (Fin.revPerm : Equiv.Perm (Fin J))) _ _
    fun σ ↦ ?_).symm
  simp only [Equiv.coe_mulRight, ← Real.exp_add]
  congr 1
  have hle : PaperLib.Equiv.Perm.invCount σ ≤ J.choose 2 :=
    PaperLib.Equiv.Perm.invCount_le_choose_two σ
  rw [PaperLib.Equiv.Perm.invCount_mul_revPerm, Nat.cast_sub hle]
  ring

private lemma one_sub_exp_neg_mul_ne_zero {c θ : ℝ} (hc : c ≠ 0) (hθ : θ ≠ 0) :
    1 - Real.exp (-c * θ) ≠ 0 := by
  rw [sub_ne_zero, ne_comm, ne_eq, Real.exp_eq_one_iff]
  simp [hc, hθ]

/-- **Fligner--Verducci product factorization** for all `J : ℕ` and all `θ : ℝ`:
$\psi_J(\theta) = \prod_{j=1}^J \sum_{k=0}^{j-1} e^{-k\theta}$. -/
theorem mallowsPsi_eq_prod_sum (J : ℕ) (θ : ℝ) :
    mallowsPsi J θ = ∏ j ∈ Finset.Icc 1 J, ∑ k ∈ Finset.range j, Real.exp (-θ * (k : ℝ)) := by
  have hpow :
      (fun σ : Equiv.Perm (Fin J) ↦ Real.exp (-θ * (PaperLib.Equiv.Perm.invCount σ : ℝ))) =
        fun σ : Equiv.Perm (Fin J) ↦ (Real.exp (-θ)) ^ PaperLib.Equiv.Perm.invCount σ := by
    ext σ
    rw [mul_comm, ← exp_natCast_mul]
  rw [mallowsPsi_def, hpow, PaperLib.Equiv.Perm.sum_pow_invCount]
  refine Finset.prod_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← exp_natCast_mul, mul_comm]

/-- **Fligner--Verducci closed quotient product** for `θ ≠ 0`:
$\psi_J(\theta) = \prod_{j=1}^J \frac{1 - e^{-j\theta}}{1 - e^{-\theta}}$. -/
theorem mallowsPsi_eq_prod_div (J : ℕ) {θ : ℝ} (hθ : θ ≠ 0) :
    mallowsPsi J θ =
      ∏ j ∈ Finset.Icc 1 J, (1 - Real.exp (-(j : ℝ) * θ)) / (1 - Real.exp (-θ)) := by
  rw [mallowsPsi_eq_prod_sum]
  have hne : 1 - Real.exp (-θ) ≠ 0 := by
    simpa using one_sub_exp_neg_mul_ne_zero one_ne_zero hθ
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hgeom : (∑ k ∈ Finset.range j, Real.exp (-θ * (k : ℝ))) * (1 - Real.exp (-θ)) =
      1 - Real.exp (-(j : ℝ) * θ) := by
    have hpow : ∑ k ∈ Finset.range j, Real.exp (-θ * (k : ℝ)) =
        ∑ k ∈ Finset.range j, (Real.exp (-θ)) ^ k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [← exp_natCast_mul, mul_comm]
    rw [hpow, ← neg_sub (Real.exp (-θ)) 1, mul_neg, geom_sum_mul (Real.exp (-θ)) j,
      ← exp_natCast_mul, neg_sub]
    ring_nf
  exact eq_div_of_mul_eq hne hgeom

/-- `mallowsPsi J` is smooth ($C^\infty$) on `ℝ`. -/
theorem contDiff_mallowsPsi (J : ℕ) : ContDiff ℝ ⊤ (mallowsPsi J) := by
  change ContDiff ℝ ⊤ fun θ : ℝ ↦
    ∑ σ : Equiv.Perm (Fin J), Real.exp (-θ * (PaperLib.Equiv.Perm.invCount σ : ℝ))
  refine ContDiff.sum fun σ _ ↦ ?_
  exact ((contDiff_id.neg.mul contDiff_const).exp)

/-- First derivative of `mallowsPsi J` at any `θ : ℝ`. -/
theorem hasDerivAt_mallowsPsi (J : ℕ) (θ : ℝ) :
    HasDerivAt (mallowsPsi J) (mallowsPsiDeriv J θ) θ := by
  have hterm : ∀ σ : Equiv.Perm (Fin J),
      HasDerivAt (fun t : ℝ ↦ Real.exp (-t * (PaperLib.Equiv.Perm.invCount σ : ℝ)))
        (-(PaperLib.Equiv.Perm.invCount σ : ℝ) *
          Real.exp (-θ * (PaperLib.Equiv.Perm.invCount σ : ℝ))) θ := fun σ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ -t * (PaperLib.Equiv.Perm.invCount σ : ℝ))
        (-(PaperLib.Equiv.Perm.invCount σ : ℝ)) θ := by
      simpa using (hasDerivAt_id θ).neg.mul_const (PaperLib.Equiv.Perm.invCount σ : ℝ)
    simpa [mul_comm] using hlin.exp
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin J))))
    fun σ _ ↦ hterm σ
  refine hsum.congr_deriv ?_
  rw [mallowsPsiDeriv_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  ring

/-- Second derivative of `mallowsPsi J` at any `θ : ℝ`. -/
theorem hasDerivAt_mallowsPsiDeriv (J : ℕ) (θ : ℝ) :
    HasDerivAt (mallowsPsiDeriv J) (mallowsPsiDeriv2 J θ) θ := by
  have hterm : ∀ σ : Equiv.Perm (Fin J),
      HasDerivAt (fun t : ℝ ↦ (PaperLib.Equiv.Perm.invCount σ : ℝ) *
          Real.exp (-t * (PaperLib.Equiv.Perm.invCount σ : ℝ)))
        (-((PaperLib.Equiv.Perm.invCount σ : ℝ) ^ 2 *
          Real.exp (-θ * (PaperLib.Equiv.Perm.invCount σ : ℝ)))) θ := fun σ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ -t * (PaperLib.Equiv.Perm.invCount σ : ℝ))
        (-(PaperLib.Equiv.Perm.invCount σ : ℝ)) θ := by
      simpa using (hasDerivAt_id θ).neg.mul_const (PaperLib.Equiv.Perm.invCount σ : ℝ)
    exact (hlin.exp.const_mul (PaperLib.Equiv.Perm.invCount σ : ℝ)).congr_deriv (by ring)
  have hsum := (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin J))))
    fun σ _ ↦ hterm σ).fun_neg
  exact hsum.congr_deriv (by
    rw [mallowsPsiDeriv2_def, Finset.sum_neg_distrib]
    simp only [neg_neg])

/-- Non-positivity of `mallowsPsiDeriv J θ`. -/
theorem mallowsPsiDeriv_nonpos (J : ℕ) (θ : ℝ) : mallowsPsiDeriv J θ ≤ 0 := by
  rw [mallowsPsiDeriv_def]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun σ _ ↦ by positivity)

/-- Strict negativity of `mallowsPsiDeriv J θ` for `2 ≤ J`. -/
theorem mallowsPsiDeriv_lt_zero {J : ℕ} (hJ : 2 ≤ J) (θ : ℝ) : mallowsPsiDeriv J θ < 0 := by
  rw [mallowsPsiDeriv_def, neg_lt_zero]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun σ : Equiv.Perm (Fin J) ↦
      (PaperLib.Equiv.Perm.invCount σ : ℝ) *
        Real.exp (-θ * (PaperLib.Equiv.Perm.invCount σ : ℝ)))
    (fun σ _ ↦ by positivity) (Finset.mem_univ (Fin.revPerm : Equiv.Perm (Fin J))))
  rw [PaperLib.Equiv.Perm.invCount_revPerm]
  have hchoose : 0 < J.choose 2 := Nat.choose_pos hJ
  positivity

/-- Non-negativity of `mallowsPsiDeriv2 J θ`. -/
theorem mallowsPsiDeriv2_nonneg (J : ℕ) (θ : ℝ) : 0 ≤ mallowsPsiDeriv2 J θ := by
  rw [mallowsPsiDeriv2_def]
  exact Finset.sum_nonneg fun σ _ ↦ by positivity

/-- Strict positivity of `mallowsPsiDeriv2 J θ` for `2 ≤ J`. -/
theorem mallowsPsiDeriv2_pos {J : ℕ} (hJ : 2 ≤ J) (θ : ℝ) : 0 < mallowsPsiDeriv2 J θ := by
  rw [mallowsPsiDeriv2_def]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun σ : Equiv.Perm (Fin J) ↦
      (PaperLib.Equiv.Perm.invCount σ : ℝ) ^ 2 *
        Real.exp (-θ * (PaperLib.Equiv.Perm.invCount σ : ℝ)))
    (fun σ _ ↦ by positivity) (Finset.mem_univ (Fin.revPerm : Equiv.Perm (Fin J))))
  rw [PaperLib.Equiv.Perm.invCount_revPerm]
  have hchoose : 0 < J.choose 2 := Nat.choose_pos hJ
  positivity

/-- For `2 ≤ J`, `mallowsPsi J` is strictly decreasing on `ℝ`. -/
theorem strictAnti_mallowsPsi {J : ℕ} (hJ : 2 ≤ J) : StrictAnti (mallowsPsi J) :=
  strictAnti_of_deriv_neg fun θ ↦ by
    rw [(hasDerivAt_mallowsPsi J θ).deriv]
    exact mallowsPsiDeriv_lt_zero hJ θ

end MallowsPsi

/-! ### The Mallows $\phi$ probability measure, symmetries, and generating functions -/

section MallowsMeasure

/-- The **Mallows $\phi$ probability measure** on `Equiv.Perm (Fin J)` with center permutation
`π₀ : Equiv.Perm (Fin J)` and dispersion parameter `θ : ℝ`, assigning mass
$\exp(-\theta\,d_\tau(\sigma, \pi_0)) / \psi_J(\theta)$ to each $\sigma \in \mathfrak{S}_J$. -/
noncomputable def mallowsMeasure (J : ℕ) (π₀ : Equiv.Perm (Fin J)) (θ : ℝ)
    [MeasurableSpace (Equiv.Perm (Fin J))] : Measure (Equiv.Perm (Fin J)) :=
  Measure.sum fun σ : Equiv.Perm (Fin J) ↦
    ENNReal.ofReal (Real.exp (-θ * (kendallTauDist σ π₀ : ℝ)) / mallowsPsi J θ) •
      Measure.dirac σ

/-- Definitional unfolding of `ProbabilityTheory.mallowsMeasure`. -/
theorem mallowsMeasure_def (J : ℕ) (π₀ : Equiv.Perm (Fin J)) (θ : ℝ)
    [MeasurableSpace (Equiv.Perm (Fin J))] :
    mallowsMeasure J π₀ θ =
      Measure.sum fun σ : Equiv.Perm (Fin J) ↦
        ENNReal.ofReal (Real.exp (-θ * (kendallTauDist σ π₀ : ℝ)) / mallowsPsi J θ) •
          Measure.dirac σ := rfl

private lemma mallowsWeight_nonneg (J : ℕ) (σ π₀ : Equiv.Perm (Fin J)) (θ : ℝ) :
    0 ≤ Real.exp (-θ * (kendallTauDist σ π₀ : ℝ)) / mallowsPsi J θ :=
  div_nonneg (Real.exp_pos _).le (mallowsPsi_pos J θ).le

private lemma sum_mallowsWeight_eq_one (J : ℕ) (π₀ : Equiv.Perm (Fin J)) (θ : ℝ) :
    ∑ σ : Equiv.Perm (Fin J), Real.exp (-θ * (kendallTauDist σ π₀ : ℝ)) / mallowsPsi J θ = 1 := by
  rw [← Finset.sum_div, ← mallowsPsi_eq_sum_kendallTauDist J π₀ θ,
    div_self (mallowsPsi_ne_zero J θ)]

/-- For every `J : ℕ`, `π₀ : Equiv.Perm (Fin J)`, and `θ : ℝ`, `mallowsMeasure J π₀ θ` is a
probability measure. -/
instance instIsProbabilityMeasureMallowsMeasure (J : ℕ) (π₀ : Equiv.Perm (Fin J)) (θ : ℝ)
    [MeasurableSpace (Equiv.Perm (Fin J))] :
    IsProbabilityMeasure (mallowsMeasure J π₀ θ) where
  measure_univ := by
    rw [mallowsMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [smul_apply, smul_eq_mul, measure_univ, mul_one, tsum_fintype,
      ← ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦ mallowsWeight_nonneg J σ π₀ θ),
      sum_mallowsWeight_eq_one, ENNReal.ofReal_one]

/-- Singleton `ℝ≥0∞` mass of `mallowsMeasure J π₀ θ` at `σ`. -/
@[simp, grind =]
theorem mallowsMeasure_singleton (J : ℕ) (π₀ : Equiv.Perm (Fin J)) (θ : ℝ)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    (σ : Equiv.Perm (Fin J)) :
    mallowsMeasure J π₀ θ {σ} =
      ENNReal.ofReal (Real.exp (-θ * (kendallTauDist σ π₀ : ℝ)) / mallowsPsi J θ) := by
  rw [mallowsMeasure_def, Measure.sum_smul_dirac_singleton]

/-- Singleton real mass of `mallowsMeasure J π₀ θ` at `σ`. -/
@[simp, grind =]
theorem mallowsMeasure_real_singleton (J : ℕ) (π₀ : Equiv.Perm (Fin J)) (θ : ℝ)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    (σ : Equiv.Perm (Fin J)) :
    (mallowsMeasure J π₀ θ).real {σ} =
      Real.exp (-θ * (kendallTauDist σ π₀ : ℝ)) / mallowsPsi J θ := by
  rw [measureReal_def, mallowsMeasure_singleton,
    ENNReal.toReal_ofReal (mallowsWeight_nonneg J σ π₀ θ)]

/-- Every singleton has strictly positive mass under `mallowsMeasure J π₀ θ`. -/
theorem mallowsMeasure_real_singleton_pos (J : ℕ) (π₀ : Equiv.Perm (Fin J)) (θ : ℝ)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    (σ : Equiv.Perm (Fin J)) :
    0 < (mallowsMeasure J π₀ θ).real {σ} := by
  rw [mallowsMeasure_real_singleton]
  exact div_pos (Real.exp_pos _) (mallowsPsi_pos J θ)

/-- At `θ = 0`, `mallowsMeasure J π₀ 0` equals the uniform probability measure `uniformOn Set.univ`
on `Equiv.Perm (Fin J)`. -/
theorem mallowsMeasure_zero_eq_uniformOn (J : ℕ) (π₀ : Equiv.Perm (Fin J))
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))] :
    mallowsMeasure J π₀ 0 =
      ProbabilityTheory.uniformOn (Set.univ : Set (Equiv.Perm (Fin J))) := by
  refine Measure.ext_of_singleton fun σ ↦ ?_
  rw [mallowsMeasure_singleton, uniformOn_univ, Measure.count_singleton, Fintype.card_perm,
    Fintype.card_fin, one_div]
  simp only [neg_zero, zero_mul, Real.exp_zero, mallowsPsi_zero_eq_factorial, one_div,
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos J)), ENNReal.ofReal_natCast]

/-- Every function on `Equiv.Perm (Fin J)` is integrable with respect to `mallowsMeasure J π₀ θ`. -/
theorem integrable_mallowsMeasure {E : Type*} (J : ℕ) (π₀ : Equiv.Perm (Fin J)) (θ : ℝ)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    [NormedAddCommGroup E] (f : Equiv.Perm (Fin J) → E) :
    Integrable f (mallowsMeasure J π₀ θ) :=
  Integrable.of_finite

/-- Bochner integral against `mallowsMeasure J π₀ θ` expressed as a finite weighted sum. -/
theorem integral_mallowsMeasure {E : Type*} (J : ℕ) (π₀ : Equiv.Perm (Fin J)) (θ : ℝ)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Equiv.Perm (Fin J) → E) :
    ∫ σ, f σ ∂mallowsMeasure J π₀ θ =
      ∑ σ : Equiv.Perm (Fin J),
        (Real.exp (-θ * (kendallTauDist σ π₀ : ℝ)) / mallowsPsi J θ) • f σ := by
  rw [integral_fintype (integrable_mallowsMeasure J π₀ θ f)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [mallowsMeasure_real_singleton]

/-- Real-valued Bochner integral against `mallowsMeasure J π₀ θ`. -/
theorem integral_mallowsMeasure_real (J : ℕ) (π₀ : Equiv.Perm (Fin J)) (θ : ℝ)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    (f : Equiv.Perm (Fin J) → ℝ) :
    ∫ σ, f σ ∂mallowsMeasure J π₀ θ =
      ∑ σ : Equiv.Perm (Fin J),
        (Real.exp (-θ * (kendallTauDist σ π₀ : ℝ)) / mallowsPsi J θ) * f σ := by
  simpa only [smul_eq_mul] using integral_mallowsMeasure J π₀ θ f

/-- Left multiplication by `τ` pushes `mallowsMeasure J π₀ θ` forward to
`mallowsMeasure J (τ * π₀) θ`. -/
theorem map_mulLeft_mallowsMeasure (J : ℕ) (τ π₀ : Equiv.Perm (Fin J)) (θ : ℝ)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))] :
    (mallowsMeasure J π₀ θ).map (τ * ·) = mallowsMeasure J (τ * π₀) θ := by
  refine Measure.ext_of_singleton fun σ ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton σ)]
  have hpre : (fun x : Equiv.Perm (Fin J) ↦ τ * x) ⁻¹' {σ} = {τ⁻¹ * σ} := by
    ext x
    simp [eq_inv_mul_iff_mul_eq]
  rw [hpre, mallowsMeasure_singleton, mallowsMeasure_singleton]
  have hdist : kendallTauDist (τ⁻¹ * σ) π₀ = kendallTauDist σ (τ * π₀) := by
    calc kendallTauDist (τ⁻¹ * σ) π₀
        = kendallTauDist (τ * (τ⁻¹ * σ)) (τ * π₀) := (kendallTauDist_mul_left τ _ _).symm
      _ = kendallTauDist σ (τ * π₀) := by rw [mul_inv_cancel_left]
  rw [hdist]

/-- Recentering via `π₀⁻¹ * ·` maps `mallowsMeasure J π₀ θ` to `mallowsMeasure J 1 θ`. -/
theorem map_mulLeft_inv_mallowsMeasure (J : ℕ) (π₀ : Equiv.Perm (Fin J)) (θ : ℝ)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))] :
    (mallowsMeasure J π₀ θ).map (π₀⁻¹ * ·) = mallowsMeasure J 1 θ := by
  simpa using map_mulLeft_mallowsMeasure J π₀⁻¹ π₀ θ

private lemma revPerm_mul_revPerm_eq_one (J : ℕ) :
    (Fin.revPerm : Equiv.Perm (Fin J)) * Fin.revPerm = 1 := by
  ext i
  simp

/-- Right order reversal `· * Fin.revPerm` flips the dispersion parameter `θ` to `-θ`. -/
theorem map_mulRight_revPerm_mallowsMeasure (J : ℕ) (π₀ : Equiv.Perm (Fin J)) (θ : ℝ)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))] :
    (mallowsMeasure J π₀ θ).map (· * (Fin.revPerm : Equiv.Perm (Fin J))) =
      mallowsMeasure J π₀ (-θ) := by
  refine Measure.ext_of_singleton fun σ ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton σ)]
  have hpre : (fun x : Equiv.Perm (Fin J) ↦ x * (Fin.revPerm : Equiv.Perm (Fin J))) ⁻¹' {σ} =
      {σ * (Fin.revPerm : Equiv.Perm (Fin J))} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      rw [← h, mul_assoc, revPerm_mul_revPerm_eq_one, mul_one]
    · intro h
      rw [h, mul_assoc, revPerm_mul_revPerm_eq_one, mul_one]
  rw [hpre, mallowsMeasure_singleton, mallowsMeasure_singleton]
  congr 1
  have hle : kendallTauDist σ π₀ ≤ J.choose 2 := kendallTauDist_le_choose_two σ π₀
  rw [kendallTauDist_mul_revPerm, Nat.cast_sub hle, mallowsPsi_neg]
  have hexp : Real.exp (-θ * ((J.choose 2 : ℝ) - (kendallTauDist σ π₀ : ℝ))) =
      Real.exp (-(-θ) * (kendallTauDist σ π₀ : ℝ)) / Real.exp (θ * (J.choose 2 : ℝ)) := by
    rw [eq_div_iff (Real.exp_pos _).ne', ← Real.exp_add]
    congr 1
    ring
  rw [hexp, div_div]

/-- Under `mallowsMeasure J π₀ θ`, `kendallTauDist · π₀` has the same distribution as
`PaperLib.Equiv.Perm.invCount` under `mallowsMeasure J 1 θ`. -/
theorem identDistrib_kendallTauDist_mallowsMeasure (J : ℕ) (π₀ : Equiv.Perm (Fin J)) (θ : ℝ)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))] :
    IdentDistrib (fun σ ↦ kendallTauDist σ π₀) (fun σ ↦ PaperLib.Equiv.Perm.invCount σ)
      (mallowsMeasure J π₀ θ) (mallowsMeasure J 1 θ) where
  aemeasurable_fst := Measurable.of_discrete.aemeasurable
  aemeasurable_snd := Measurable.of_discrete.aemeasurable
  map_eq := by
    have hcomp : (fun σ : Equiv.Perm (Fin J) ↦ kendallTauDist σ π₀) =
        PaperLib.Equiv.Perm.invCount ∘ (π₀⁻¹ * ·) := by
      ext σ
      rfl
    rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      map_mulLeft_inv_mallowsMeasure]

/-- Under `mallowsMeasure J π₀ θ`, `kendallTauDist · π₀` has law
`(mallowsMeasure J 1 θ).map PaperLib.Equiv.Perm.invCount`. -/
theorem hasLaw_kendallTauDist_mallowsMeasure (J : ℕ) (π₀ : Equiv.Perm (Fin J)) (θ : ℝ)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))] :
    HasLaw (fun σ ↦ kendallTauDist σ π₀)
      ((mallowsMeasure J 1 θ).map PaperLib.Equiv.Perm.invCount) (mallowsMeasure J π₀ θ) where
  aemeasurable := Measurable.of_discrete.aemeasurable
  map_eq := (identDistrib_kendallTauDist_mallowsMeasure J π₀ θ).map_eq

/-- Exact moment-generating function of `kendallTauDist · π₀` under `mallowsMeasure J π₀ θ`:
$M(t) = \psi_J(\theta - t) / \psi_J(\theta)$ for all `t : ℝ`. -/
theorem mgf_kendallTauDist_mallowsMeasure (J : ℕ) (π₀ : Equiv.Perm (Fin J)) (θ t : ℝ)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))] :
    mgf (fun σ ↦ (kendallTauDist σ π₀ : ℝ)) (mallowsMeasure J π₀ θ) t =
      mallowsPsi J (θ - t) / mallowsPsi J θ := by
  rw [mgf, integral_mallowsMeasure_real, mallowsPsi_eq_sum_kendallTauDist J π₀ (θ - t),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [div_mul_eq_mul_div, ← Real.exp_add]
  congr 2
  ring

/-- Exact cumulant-generating function of `kendallTauDist · π₀` under `mallowsMeasure J π₀ θ`:
$K(t) = \log \psi_J(\theta - t) - \log \psi_J(\theta)$ for all `t : ℝ`. -/
theorem cgf_kendallTauDist_mallowsMeasure (J : ℕ) (π₀ : Equiv.Perm (Fin J)) (θ t : ℝ)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))] :
    cgf (fun σ ↦ (kendallTauDist σ π₀ : ℝ)) (mallowsMeasure J π₀ θ) t =
      Real.log (mallowsPsi J (θ - t)) - Real.log (mallowsPsi J θ) := by
  rw [cgf, mgf_kendallTauDist_mallowsMeasure,
    Real.log_div (mallowsPsi_ne_zero J (θ - t)) (mallowsPsi_ne_zero J θ)]

end MallowsMeasure

/-! ### Mean, variance, Fligner--Verducci closed forms, and inverse mean map -/

section MallowsKappaVar

/-- Expected Kendall's $\tau$ distance $\kappa_J(\theta) = \mathbb{E}_\theta[d_\tau(\Sigma, \pi_0)]
= \sum_{\sigma \in \mathfrak{S}_J} \frac{e^{-\theta\,\mathrm{inv}(\sigma)}}{\psi_J(\theta)}
\mathrm{inv}(\sigma)$ under the Mallows $\phi$ distribution. -/
noncomputable def mallowsKappa (J : ℕ) (θ : ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin J),
    (Real.exp (-θ * (PaperLib.Equiv.Perm.invCount σ : ℝ)) / mallowsPsi J θ) *
      (PaperLib.Equiv.Perm.invCount σ : ℝ)

/-- Definitional unfolding of `ProbabilityTheory.mallowsKappa`. -/
theorem mallowsKappa_def (J : ℕ) (θ : ℝ) :
    mallowsKappa J θ =
      ∑ σ : Equiv.Perm (Fin J),
        (Real.exp (-θ * (PaperLib.Equiv.Perm.invCount σ : ℝ)) / mallowsPsi J θ) *
          (PaperLib.Equiv.Perm.invCount σ : ℝ) := rfl

/-- Variance $v_J(\theta) = \mathrm{Var}_\theta(d_\tau(\Sigma, \pi_0))$ of Kendall's $\tau$
distance under the Mallows $\phi$ distribution. -/
noncomputable def mallowsVar (J : ℕ) (θ : ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin J),
    (Real.exp (-θ * (PaperLib.Equiv.Perm.invCount σ : ℝ)) / mallowsPsi J θ) *
      ((PaperLib.Equiv.Perm.invCount σ : ℝ) - mallowsKappa J θ) ^ 2

/-- Definitional unfolding of `ProbabilityTheory.mallowsVar`. -/
theorem mallowsVar_def (J : ℕ) (θ : ℝ) :
    mallowsVar J θ =
      ∑ σ : Equiv.Perm (Fin J),
        (Real.exp (-θ * (PaperLib.Equiv.Perm.invCount σ : ℝ)) / mallowsPsi J θ) *
          ((PaperLib.Equiv.Perm.invCount σ : ℝ) - mallowsKappa J θ) ^ 2 := rfl

/-- At `J = 0`, `mallowsKappa 0 θ = 0`. -/
@[simp, grind =]
theorem mallowsKappa_zero_dim (θ : ℝ) : mallowsKappa 0 θ = 0 := by
  simp [mallowsKappa_def, Finset.univ_unique]

/-- At `J = 1`, `mallowsKappa 1 θ = 0`. -/
@[simp, grind =]
theorem mallowsKappa_one_dim (θ : ℝ) : mallowsKappa 1 θ = 0 := by
  simp [mallowsKappa_def, Finset.univ_unique]

/-- At `J = 0`, `mallowsVar 0 θ = 0`. -/
@[simp, grind =]
theorem mallowsVar_zero_dim (θ : ℝ) : mallowsVar 0 θ = 0 := by
  simp [mallowsVar_def, Finset.univ_unique]

/-- At `J = 1`, `mallowsVar 1 θ = 0`. -/
@[simp, grind =]
theorem mallowsVar_one_dim (θ : ℝ) : mallowsVar 1 θ = 0 := by
  simp [mallowsVar_def, Finset.univ_unique]

/-- Logarithmic-derivative expression $\kappa_J(\theta) = -\psi_J'(\theta) / \psi_J(\theta)$. -/
theorem mallowsKappa_eq_neg_mallowsPsiDeriv_div (J : ℕ) (θ : ℝ) :
    mallowsKappa J θ = -mallowsPsiDeriv J θ / mallowsPsi J θ := by
  rw [mallowsKappa_def, mallowsPsiDeriv_def, neg_neg, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  ring

/-- Second-moment expansion:
$v_J(\theta) = \psi_J''(\theta) / \psi_J(\theta) - \kappa_J(\theta)^2$. -/
theorem mallowsVar_eq_secondMoment_sub_sq (J : ℕ) (θ : ℝ) :
    mallowsVar J θ = mallowsPsiDeriv2 J θ / mallowsPsi J θ - mallowsKappa J θ ^ 2 := by
  rw [mallowsVar_def, mallowsPsiDeriv2_def, Finset.sum_div]
  have hexpand : ∀ σ : Equiv.Perm (Fin J),
      (Real.exp (-θ * (PaperLib.Equiv.Perm.invCount σ : ℝ)) / mallowsPsi J θ) *
          ((PaperLib.Equiv.Perm.invCount σ : ℝ) - mallowsKappa J θ) ^ 2 =
        ((PaperLib.Equiv.Perm.invCount σ : ℝ) ^ 2 *
          Real.exp (-θ * (PaperLib.Equiv.Perm.invCount σ : ℝ)) / mallowsPsi J θ) -
          2 * mallowsKappa J θ *
            ((Real.exp (-θ * (PaperLib.Equiv.Perm.invCount σ : ℝ)) / mallowsPsi J θ) *
              (PaperLib.Equiv.Perm.invCount σ : ℝ)) +
          mallowsKappa J θ ^ 2 *
            (Real.exp (-θ * (PaperLib.Equiv.Perm.invCount σ : ℝ)) / mallowsPsi J θ) :=
    fun σ ↦ by ring
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← mallowsKappa_def]
  have hsum1 :
      ∑ σ : Equiv.Perm (Fin J),
          Real.exp (-θ * (PaperLib.Equiv.Perm.invCount σ : ℝ)) / mallowsPsi J θ = 1 := by
    simpa [kendallTauDist_one_right] using sum_mallowsWeight_eq_one J 1 θ
  rw [hsum1, mul_one]
  ring

/-- Mean Kendall's $\tau$ distance under `mallowsMeasure J π₀ θ` equals `mallowsKappa J θ`. -/
theorem integral_kendallTauDist_mallowsMeasure (J : ℕ) (π₀ : Equiv.Perm (Fin J)) (θ : ℝ)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))] :
    ∫ σ, (kendallTauDist σ π₀ : ℝ) ∂mallowsMeasure J π₀ θ = mallowsKappa J θ := by
  rw [integral_mallowsMeasure_real, mallowsKappa_def]
  refine (Fintype.sum_equiv (Equiv.mulLeft π₀) _ _ fun σ ↦ ?_).symm
  simp only [Equiv.coe_mulLeft, kendallTauDist_def, inv_mul_cancel_left]

/-- Variance of Kendall's $\tau$ distance under `mallowsMeasure J π₀ θ` equals `mallowsVar J θ`. -/
theorem variance_kendallTauDist_mallowsMeasure (J : ℕ) (π₀ : Equiv.Perm (Fin J)) (θ : ℝ)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))] :
    Var[fun σ ↦ (kendallTauDist σ π₀ : ℝ); mallowsMeasure J π₀ θ] = mallowsVar J θ := by
  rw [variance_eq_integral Measurable.of_discrete.aemeasurable,
    integral_kendallTauDist_mallowsMeasure, integral_mallowsMeasure_real, mallowsVar_def]
  refine (Fintype.sum_equiv (Equiv.mulLeft π₀) _ _ fun σ ↦ ?_).symm
  simp only [Equiv.coe_mulLeft, kendallTauDist_def, inv_mul_cancel_left]

/-- Non-negativity of `mallowsKappa J θ`. -/
theorem mallowsKappa_nonneg (J : ℕ) (θ : ℝ) : 0 ≤ mallowsKappa J θ := by
  rw [mallowsKappa_def]
  exact Finset.sum_nonneg fun σ _ ↦
    mul_nonneg (div_nonneg (Real.exp_pos _).le (mallowsPsi_pos J θ).le) (Nat.cast_nonneg _)

/-- Upper bound `mallowsKappa J θ ≤ J.choose 2`. -/
theorem mallowsKappa_le_choose_two (J : ℕ) (θ : ℝ) : mallowsKappa J θ ≤ (J.choose 2 : ℝ) := by
  rw [mallowsKappa_def]
  calc ∑ σ : Equiv.Perm (Fin J),
        (Real.exp (-θ * (PaperLib.Equiv.Perm.invCount σ : ℝ)) / mallowsPsi J θ) *
          (PaperLib.Equiv.Perm.invCount σ : ℝ)
      ≤ ∑ σ : Equiv.Perm (Fin J),
          (Real.exp (-θ * (PaperLib.Equiv.Perm.invCount σ : ℝ)) / mallowsPsi J θ) *
            (J.choose 2 : ℝ) := by
        refine Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left ?_ ?_
        · exact_mod_cast PaperLib.Equiv.Perm.invCount_le_choose_two σ
        · exact div_nonneg (Real.exp_pos _).le (mallowsPsi_pos J θ).le
    _ = (J.choose 2 : ℝ) := by
        rw [← Finset.sum_mul, ← Finset.sum_div, ← mallowsPsi_def,
          div_self (mallowsPsi_ne_zero J θ), one_mul]

/-- Strict positivity `0 < mallowsKappa J θ` for `2 ≤ J`. -/
theorem mallowsKappa_pos {J : ℕ} (hJ : 2 ≤ J) (θ : ℝ) : 0 < mallowsKappa J θ := by
  rw [mallowsKappa_eq_neg_mallowsPsiDeriv_div]
  exact div_pos (neg_pos.mpr (mallowsPsiDeriv_lt_zero hJ θ)) (mallowsPsi_pos J θ)

/-- Strict upper bound `mallowsKappa J θ < J.choose 2` for `2 ≤ J`. -/
theorem mallowsKappa_lt_choose_two {J : ℕ} (hJ : 2 ≤ J) (θ : ℝ) :
    mallowsKappa J θ < (J.choose 2 : ℝ) := by
  have hlt : ∑ σ : Equiv.Perm (Fin J),
        (Real.exp (-θ * (PaperLib.Equiv.Perm.invCount σ : ℝ)) / mallowsPsi J θ) *
          (PaperLib.Equiv.Perm.invCount σ : ℝ) <
      ∑ σ : Equiv.Perm (Fin J),
        (Real.exp (-θ * (PaperLib.Equiv.Perm.invCount σ : ℝ)) / mallowsPsi J θ) *
          (J.choose 2 : ℝ) := by
    refine Finset.sum_lt_sum ?_ ?_
    · intro σ _
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Real.exp_pos _).le (mallowsPsi_pos J θ).le)
      exact_mod_cast PaperLib.Equiv.Perm.invCount_le_choose_two σ
    · refine ⟨(1 : Equiv.Perm (Fin J)), Finset.mem_univ _, ?_⟩
      simp only [PaperLib.Equiv.Perm.invCount_one, Nat.cast_zero, mul_zero]
      exact mul_pos (div_pos (Real.exp_pos _) (mallowsPsi_pos J θ))
        (Nat.cast_pos.mpr (Nat.choose_pos hJ))
  calc mallowsKappa J θ
      < ∑ σ : Equiv.Perm (Fin J),
          (Real.exp (-θ * (PaperLib.Equiv.Perm.invCount σ : ℝ)) / mallowsPsi J θ) *
            (J.choose 2 : ℝ) := hlt
    _ = (J.choose 2 : ℝ) := by
        rw [← Finset.sum_mul, ← Finset.sum_div, ← mallowsPsi_def,
          div_self (mallowsPsi_ne_zero J θ), one_mul]

/-- Non-negativity of `mallowsVar J θ`. -/
theorem mallowsVar_nonneg (J : ℕ) (θ : ℝ) : 0 ≤ mallowsVar J θ := by
  rw [mallowsVar_def]
  exact Finset.sum_nonneg fun σ _ ↦
    mul_nonneg (div_nonneg (Real.exp_pos _).le (mallowsPsi_pos J θ).le) (sq_nonneg _)

/-- Strict positivity of `mallowsVar J θ` for `2 ≤ J` and all `θ : ℝ`. -/
theorem mallowsVar_pos {J : ℕ} (hJ : 2 ≤ J) (θ : ℝ) : 0 < mallowsVar J θ := by
  refine lt_of_le_of_ne (mallowsVar_nonneg J θ) fun hzero ↦ ?_
  have hall : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin J))),
      (Real.exp (-θ * (PaperLib.Equiv.Perm.invCount σ : ℝ)) / mallowsPsi J θ) *
        ((PaperLib.Equiv.Perm.invCount σ : ℝ) - mallowsKappa J θ) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun σ _ ↦
      mul_nonneg (div_nonneg (Real.exp_pos _).le (mallowsPsi_pos J θ).le) (sq_nonneg _)).mp
      hzero.symm
  have h1 : (PaperLib.Equiv.Perm.invCount (1 : Equiv.Perm (Fin J)) : ℝ) = mallowsKappa J θ := by
    have h := hall 1 (Finset.mem_univ _)
    have hpos :
        0 < Real.exp (-θ * (PaperLib.Equiv.Perm.invCount (1 : Equiv.Perm (Fin J)) : ℝ)) /
          mallowsPsi J θ :=
      div_pos (Real.exp_pos _) (mallowsPsi_pos J θ)
    rcases mul_eq_zero.mp h with h0 | h0
    · exact absurd h0 hpos.ne'
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have h2 :
      (PaperLib.Equiv.Perm.invCount (Fin.revPerm : Equiv.Perm (Fin J)) : ℝ) =
        mallowsKappa J θ := by
    have h := hall Fin.revPerm (Finset.mem_univ _)
    have hpos : 0 <
        Real.exp (-θ *
          (PaperLib.Equiv.Perm.invCount (Fin.revPerm : Equiv.Perm (Fin J)) : ℝ)) /
            mallowsPsi J θ :=
      div_pos (Real.exp_pos _) (mallowsPsi_pos J θ)
    rcases mul_eq_zero.mp h with h0 | h0
    · exact absurd h0 hpos.ne'
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
  rw [PaperLib.Equiv.Perm.invCount_one, Nat.cast_zero] at h1
  rw [PaperLib.Equiv.Perm.invCount_revPerm] at h2
  have hchoose : (0 : ℝ) < (J.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hJ)
  linarith

/-- Reversal complementation for the Mallows mean:
`mallowsKappa J (-θ) + mallowsKappa J θ = J.choose 2`. -/
theorem mallowsKappa_neg_add (J : ℕ) (θ : ℝ) :
    mallowsKappa J (-θ) + mallowsKappa J θ = (J.choose 2 : ℝ) := by
  have hneg := hasDerivAt_mallowsPsi J (-θ)
  have hcomp : HasDerivAt (fun t : ℝ ↦ mallowsPsi J (-t)) (-mallowsPsiDeriv J (-θ)) θ :=
    (hneg.comp θ (hasDerivAt_neg θ)).congr_deriv (by ring)
  have heq : (fun t : ℝ ↦ mallowsPsi J (-t)) =
      fun t : ℝ ↦ Real.exp (t * (J.choose 2 : ℝ)) * mallowsPsi J t :=
    funext (mallowsPsi_neg J)
  have hrhs : HasDerivAt (fun t : ℝ ↦ Real.exp (t * (J.choose 2 : ℝ)) * mallowsPsi J t)
      (((J.choose 2 : ℝ) * Real.exp (θ * (J.choose 2 : ℝ))) * mallowsPsi J θ +
        Real.exp (θ * (J.choose 2 : ℝ)) * mallowsPsiDeriv J θ) θ := by
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (t * (J.choose 2 : ℝ)))
        ((J.choose 2 : ℝ) * Real.exp (θ * (J.choose 2 : ℝ))) θ := by
      simpa [mul_comm] using ((hasDerivAt_id θ).mul_const (J.choose 2 : ℝ)).exp
    exact hexp.fun_mul (hasDerivAt_mallowsPsi J θ)
  rw [heq] at hcomp
  have hderiv := hcomp.unique hrhs
  have hden : Real.exp (θ * (J.choose 2 : ℝ)) * mallowsPsi J θ ≠ 0 :=
    mul_ne_zero (Real.exp_pos _).ne' (mallowsPsi_ne_zero J θ)
  rw [mallowsKappa_eq_neg_mallowsPsiDeriv_div, mallowsKappa_eq_neg_mallowsPsiDeriv_div,
    mallowsPsi_neg]
  field_simp [hden, mallowsPsi_ne_zero J θ]
  linarith

/-- Symmetry of the Mallows variance under `θ ↦ -θ`: `mallowsVar J (-θ) = mallowsVar J θ`. -/
theorem mallowsVar_neg (J : ℕ) (θ : ℝ) : mallowsVar J (-θ) = mallowsVar J θ := by
  rw [mallowsVar_def, mallowsVar_def]
  refine (Fintype.sum_equiv (Equiv.mulRight (Fin.revPerm : Equiv.Perm (Fin J))) _ _
    fun σ ↦ ?_).symm
  simp only [Equiv.coe_mulRight]
  have hle : PaperLib.Equiv.Perm.invCount σ ≤ J.choose 2 :=
    PaperLib.Equiv.Perm.invCount_le_choose_two σ
  rw [PaperLib.Equiv.Perm.invCount_mul_revPerm, Nat.cast_sub hle, mallowsPsi_neg]
  have hkap : (J.choose 2 : ℝ) - (PaperLib.Equiv.Perm.invCount σ : ℝ) - mallowsKappa J (-θ) =
      -((PaperLib.Equiv.Perm.invCount σ : ℝ) - mallowsKappa J θ) := by
    linarith [mallowsKappa_neg_add J θ]
  rw [hkap, neg_sq]
  have hexp :
      Real.exp (-(-θ) * ((J.choose 2 : ℝ) - (PaperLib.Equiv.Perm.invCount σ : ℝ))) =
        Real.exp (θ * (J.choose 2 : ℝ)) *
          Real.exp (-θ * (PaperLib.Equiv.Perm.invCount σ : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp, mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- Mean at `θ = 0` (uniform distribution): `mallowsKappa J 0 = J.choose 2 / 2`. -/
@[simp, grind =]
theorem mallowsKappa_zero (J : ℕ) : mallowsKappa J 0 = (J.choose 2 : ℝ) / 2 := by
  have h := mallowsKappa_neg_add J 0
  rw [neg_zero] at h
  linarith

/-- Derivative of `mallowsKappa J`: $\kappa_J'(\theta) = -v_J(\theta)$. -/
theorem hasDerivAt_mallowsKappa (J : ℕ) (θ : ℝ) :
    HasDerivAt (mallowsKappa J) (-mallowsVar J θ) θ := by
  have hfun : mallowsKappa J = fun t ↦ -mallowsPsiDeriv J t / mallowsPsi J t :=
    funext (mallowsKappa_eq_neg_mallowsPsiDeriv_div J)
  rw [hfun]
  have hdiv := (hasDerivAt_mallowsPsiDeriv J θ).fun_neg.fun_div (hasDerivAt_mallowsPsi J θ)
    (mallowsPsi_ne_zero J θ)
  refine hdiv.congr_deriv ?_
  rw [mallowsVar_eq_secondMoment_sub_sq, mallowsKappa_eq_neg_mallowsPsiDeriv_div]
  field_simp [mallowsPsi_ne_zero J θ]
  ring

/-- `mallowsKappa J` is continuous on `ℝ`. -/
theorem continuous_mallowsKappa (J : ℕ) : Continuous (mallowsKappa J) :=
  continuous_iff_continuousAt.mpr fun θ ↦ (hasDerivAt_mallowsKappa J θ).continuousAt

/-- `mallowsKappa J` is smooth ($C^\infty$) on `ℝ`. -/
theorem contDiff_mallowsKappa (J : ℕ) : ContDiff ℝ ⊤ (mallowsKappa J) := by
  change ContDiff ℝ ⊤ fun θ : ℝ ↦
    ∑ σ : Equiv.Perm (Fin J),
      (Real.exp (-θ * (PaperLib.Equiv.Perm.invCount σ : ℝ)) / mallowsPsi J θ) *
        (PaperLib.Equiv.Perm.invCount σ : ℝ)
  refine ContDiff.sum fun σ _ ↦ ?_
  refine ContDiff.mul ?_ contDiff_const
  exact ((contDiff_id.neg.mul contDiff_const).exp).div (contDiff_mallowsPsi J)
    (mallowsPsi_ne_zero J)

/-- For `2 ≤ J`, `mallowsKappa J` is strictly decreasing on `ℝ`. -/
theorem strictAnti_mallowsKappa {J : ℕ} (hJ : 2 ≤ J) : StrictAnti (mallowsKappa J) :=
  strictAnti_of_deriv_neg fun θ ↦ by
    rw [(hasDerivAt_mallowsKappa J θ).deriv]
    exact neg_lt_zero.mpr (mallowsVar_pos hJ θ)

private lemma hasDerivAt_exp_ratio (c θ : ℝ) (hθ : θ ≠ 0) (hc : c ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ c * Real.exp (-c * t) / (1 - Real.exp (-c * t)))
      (-(c ^ 2 * Real.exp (-c * θ) / (1 - Real.exp (-c * θ)) ^ 2)) θ := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-c * t)) (-c * Real.exp (-c * θ)) θ :=
    (((hasDerivAt_id θ).const_mul (-c)).exp).congr_deriv (by simp only [id_eq]; ring)
  have hnum : HasDerivAt (fun t : ℝ ↦ c * Real.exp (-c * t))
      (c * (-c * Real.exp (-c * θ))) θ := hexp.const_mul c
  have hden : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-c * t))
      (-(-c * Real.exp (-c * θ))) θ :=
    ((hasDerivAt_const θ (1 : ℝ)).fun_sub hexp).congr_deriv (by ring)
  have hne : 1 - Real.exp (-c * θ) ≠ 0 := one_sub_exp_neg_mul_ne_zero hc hθ
  refine (hnum.fun_div hden hne).congr_deriv ?_
  field_simp [hne]
  ring

private lemma hasDerivAt_log_one_sub_exp (c θ : ℝ) (hθ : θ ≠ 0) (hc : c ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 - Real.exp (-c * t)))
      (c * Real.exp (-c * θ) / (1 - Real.exp (-c * θ))) θ := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-c * t)) (-c * Real.exp (-c * θ)) θ :=
    (((hasDerivAt_id θ).const_mul (-c)).exp).congr_deriv (by simp only [id_eq]; ring)
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-c * t))
      (c * Real.exp (-c * θ)) θ :=
    ((hasDerivAt_const θ (1 : ℝ)).fun_sub hexp).congr_deriv (by ring)
  exact hsub.log (one_sub_exp_neg_mul_ne_zero hc hθ)

private lemma log_mallowsPsi_eq_sum_sub (J : ℕ) {t : ℝ} (ht : t ≠ 0) :
    Real.log (mallowsPsi J t) =
      (∑ j ∈ Finset.Icc 1 J, Real.log (1 - Real.exp (-(j : ℝ) * t))) -
        (J : ℝ) * Real.log (1 - Real.exp (-t)) := by
  rw [mallowsPsi_eq_prod_div J ht]
  have hne_den : 1 - Real.exp (-t) ≠ 0 := by
    simpa using one_sub_exp_neg_mul_ne_zero one_ne_zero ht
  have hne_prod : ∀ j ∈ Finset.Icc 1 J,
      (1 - Real.exp (-(j : ℝ) * t)) / (1 - Real.exp (-t)) ≠ 0 := fun j hj ↦ by
    have hj_pos : (j : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hj).1)
    exact div_ne_zero (by simpa using one_sub_exp_neg_mul_ne_zero hj_pos ht) hne_den
  rw [Real.log_prod hne_prod]
  have hterm : ∀ j ∈ Finset.Icc 1 J,
      Real.log ((1 - Real.exp (-(j : ℝ) * t)) / (1 - Real.exp (-t))) =
        Real.log (1 - Real.exp (-(j : ℝ) * t)) - Real.log (1 - Real.exp (-t)) := fun j hj ↦ by
    have hj_pos : (j : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hj).1)
    exact Real.log_div (by simpa using one_sub_exp_neg_mul_ne_zero hj_pos ht) hne_den
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul]

/-- **Fligner--Verducci closed-form mean formula** for all `J : ℕ` and `θ ≠ 0`:
$\kappa_J(\theta) = \frac{J e^{-\theta}}{1 - e^{-\theta}} -
\sum_{j=1}^J \frac{j e^{-j\theta}}{1 - e^{-j\theta}}$. -/
theorem mallowsKappa_eq_sub_sum (J : ℕ) {θ : ℝ} (hθ : θ ≠ 0) :
    mallowsKappa J θ =
      (J : ℝ) * Real.exp (-θ) / (1 - Real.exp (-θ)) -
        ∑ j ∈ Finset.Icc 1 J,
          (j : ℝ) * Real.exp (-(j : ℝ) * θ) / (1 - Real.exp (-(j : ℝ) * θ)) := by
  have hL : HasDerivAt (fun t : ℝ ↦ Real.log (mallowsPsi J t)) (-mallowsKappa J θ) θ :=
    ((hasDerivAt_mallowsPsi J θ).log (mallowsPsi_ne_zero J θ)).congr_deriv (by
      rw [mallowsKappa_eq_neg_mallowsPsiDeriv_div]; ring)
  have hR_sum : HasDerivAt
      (fun t : ℝ ↦ (∑ j ∈ Finset.Icc 1 J, Real.log (1 - Real.exp (-(j : ℝ) * t))) -
        (J : ℝ) * Real.log (1 - Real.exp (-t)))
      ((∑ j ∈ Finset.Icc 1 J, (j : ℝ) * Real.exp (-(j : ℝ) * θ) /
          (1 - Real.exp (-(j : ℝ) * θ))) -
        (J : ℝ) * (1 * Real.exp (-(1 : ℝ) * θ) / (1 - Real.exp (-(1 : ℝ) * θ)))) θ := by
    refine (HasDerivAt.fun_sum fun j hj ↦ ?_).fun_sub ?_
    · have hj_ne : (j : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hj).1)
      exact hasDerivAt_log_one_sub_exp (j : ℝ) θ hθ hj_ne
    · simpa using (hasDerivAt_log_one_sub_exp 1 θ hθ one_ne_zero).const_mul (J : ℝ)
  have hev : (fun t : ℝ ↦ Real.log (mallowsPsi J t)) =ᶠ[𝓝 θ]
      fun t : ℝ ↦ (∑ j ∈ Finset.Icc 1 J, Real.log (1 - Real.exp (-(j : ℝ) * t))) -
        (J : ℝ) * Real.log (1 - Real.exp (-t)) := by
    filter_upwards [isOpen_ne.mem_nhds hθ] with t ht
    exact log_mallowsPsi_eq_sum_sub J ht
  have heq := hL.unique (hR_sum.congr_of_eventuallyEq hev)
  simp only [one_mul, neg_mul, mul_div_assoc] at heq ⊢
  linarith

/-- **Fligner--Verducci closed-form variance formula** for all `J : ℕ` and `θ ≠ 0`:
$v_J(\theta) = \frac{J e^{-\theta}}{(1 - e^{-\theta})^2} -
\sum_{j=1}^J \frac{j^2 e^{-j\theta}}{(1 - e^{-j\theta})^2}$. -/
theorem mallowsVar_eq_sub_sum (J : ℕ) {θ : ℝ} (hθ : θ ≠ 0) :
    mallowsVar J θ =
      (J : ℝ) * Real.exp (-θ) / (1 - Real.exp (-θ)) ^ 2 -
        ∑ j ∈ Finset.Icc 1 J,
          (j : ℝ) ^ 2 * Real.exp (-(j : ℝ) * θ) / (1 - Real.exp (-(j : ℝ) * θ)) ^ 2 := by
  have hL : HasDerivAt (mallowsKappa J) (-mallowsVar J θ) θ := hasDerivAt_mallowsKappa J θ
  have hR : HasDerivAt
      (fun t : ℝ ↦ (J : ℝ) * Real.exp (-t) / (1 - Real.exp (-t)) -
        ∑ j ∈ Finset.Icc 1 J,
          (j : ℝ) * Real.exp (-(j : ℝ) * t) / (1 - Real.exp (-(j : ℝ) * t)))
      ((J : ℝ) * (-(1 ^ 2 * Real.exp (-(1 : ℝ) * θ) / (1 - Real.exp (-(1 : ℝ) * θ)) ^ 2)) -
        ∑ j ∈ Finset.Icc 1 J,
          -((j : ℝ) ^ 2 * Real.exp (-(j : ℝ) * θ) / (1 - Real.exp (-(j : ℝ) * θ)) ^ 2)) θ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (J : ℝ) * Real.exp (-t) / (1 - Real.exp (-t)))
        ((J : ℝ) *
          (-(1 ^ 2 * Real.exp (-(1 : ℝ) * θ) / (1 - Real.exp (-(1 : ℝ) * θ)) ^ 2))) θ := by
      simpa [mul_div_assoc] using (hasDerivAt_exp_ratio 1 θ hθ one_ne_zero).const_mul (J : ℝ)
    refine h1.fun_sub (HasDerivAt.fun_sum fun j hj ↦ ?_)
    have hj_ne : (j : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hj).1)
    exact hasDerivAt_exp_ratio (j : ℝ) θ hθ hj_ne
  have hev : mallowsKappa J =ᶠ[𝓝 θ]
      fun t : ℝ ↦ (J : ℝ) * Real.exp (-t) / (1 - Real.exp (-t)) -
        ∑ j ∈ Finset.Icc 1 J,
          (j : ℝ) * Real.exp (-(j : ℝ) * t) / (1 - Real.exp (-(j : ℝ) * t)) := by
    filter_upwards [isOpen_ne.mem_nhds hθ] with t ht
    exact mallowsKappa_eq_sub_sum J ht
  have heq := hL.unique (hR.congr_of_eventuallyEq hev)
  simp only [one_pow, one_mul, neg_mul, Finset.sum_neg_distrib, mul_neg, sub_neg_eq_add,
    mul_div_assoc] at heq ⊢
  linarith

/-- As $\theta \to +\infty$, `mallowsKappa J θ → 0`. -/
theorem tendsto_mallowsKappa_atTop (J : ℕ) :
    Tendsto (mallowsKappa J) atTop (𝓝 0) := by
  have hbound : Tendsto (fun θ : ℝ ↦ (J.factorial : ℝ) * (J.choose 2 : ℝ) * Real.exp (-θ))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul Real.tendsto_exp_neg_atTop_nhds_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall (mallowsKappa_nonneg J)) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with θ hθ
  rw [mallowsKappa_def]
  calc ∑ σ : Equiv.Perm (Fin J),
        (Real.exp (-θ * (PaperLib.Equiv.Perm.invCount σ : ℝ)) / mallowsPsi J θ) *
          (PaperLib.Equiv.Perm.invCount σ : ℝ)
      ≤ ∑ σ : Equiv.Perm (Fin J),
          Real.exp (-θ * (PaperLib.Equiv.Perm.invCount σ : ℝ)) *
            (PaperLib.Equiv.Perm.invCount σ : ℝ) := by
        refine Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        exact div_le_self (Real.exp_pos _).le (one_le_mallowsPsi J θ)
    _ ≤ ∑ σ : Equiv.Perm (Fin J), Real.exp (-θ) * (J.choose 2 : ℝ) := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        by_cases h0 : PaperLib.Equiv.Perm.invCount σ = 0
        · simp only [h0, Nat.cast_zero, mul_zero]
          positivity
        · have h1 : (1 : ℝ) ≤ (PaperLib.Equiv.Perm.invCount σ : ℝ) :=
            Nat.one_le_cast.mpr (Nat.pos_of_ne_zero h0)
          have hexp : Real.exp (-θ * (PaperLib.Equiv.Perm.invCount σ : ℝ)) ≤ Real.exp (-θ) :=
            Real.exp_le_exp.mpr (by nlinarith)
          exact mul_le_mul hexp (Nat.cast_le.mpr (PaperLib.Equiv.Perm.invCount_le_choose_two σ))
            (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = (J.factorial : ℝ) * (J.choose 2 : ℝ) * Real.exp (-θ) := by
        simp [Fintype.card_perm, mul_assoc, mul_comm]

/-- As $\theta \to -\infty$, `mallowsKappa J θ → J.choose 2`. -/
theorem tendsto_mallowsKappa_atBot (J : ℕ) :
    Tendsto (mallowsKappa J) atBot (𝓝 (J.choose 2 : ℝ)) := by
  have heq : mallowsKappa J = fun θ : ℝ ↦ (J.choose 2 : ℝ) - mallowsKappa J (-θ) := by
    ext θ
    linarith [mallowsKappa_neg_add J θ]
  rw [heq]
  simpa using tendsto_const_nhds.sub ((tendsto_mallowsKappa_atTop J).comp tendsto_neg_atBot_atTop)

/-- Existence of a parameter $\theta \in \mathbb{R}$ solving `mallowsKappa J θ = u` for
every $u \in (0, \binom{J}{2})$. -/
theorem exists_mallowsKappa_eq {J : ℕ} {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) (J.choose 2 : ℝ)) :
    ∃ θ : ℝ, mallowsKappa J θ = u := by
  obtain ⟨a, ha⟩ := ((tendsto_mallowsKappa_atBot J).eventually (Ioi_mem_nhds hu.2)).exists
  obtain ⟨b, hb⟩ :=
    (((tendsto_mallowsKappa_atTop J).eventually (Iio_mem_nhds hu.1)).and
      (eventually_ge_atTop a)).exists
  have hmem : u ∈ Set.Icc (mallowsKappa J b) (mallowsKappa J a) := ⟨hb.1.le, ha.le⟩
  obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc' hb.2 (continuous_mallowsKappa J).continuousOn hmem
  exact ⟨θ, hθ⟩

/-- Inverse mapping $\kappa_J^{-1} \colon (0, \binom{J}{2}) \to \mathbb{R}$ of the expected
Kendall's $\tau$ distance `mallowsKappa J` (returning `0` outside its domain). -/
noncomputable def mallowsKappaInv (J : ℕ) (u : ℝ) : ℝ :=
  if h : 2 ≤ J ∧ u ∈ Set.Ioo (0 : ℝ) (J.choose 2 : ℝ) then
    Classical.choose (exists_mallowsKappa_eq h.2)
  else 0

/-- Definitional unfolding of `ProbabilityTheory.mallowsKappaInv`. -/
theorem mallowsKappaInv_def (J : ℕ) (u : ℝ) :
    mallowsKappaInv J u =
      if h : 2 ≤ J ∧ u ∈ Set.Ioo (0 : ℝ) (J.choose 2 : ℝ) then
        Classical.choose (exists_mallowsKappa_eq h.2)
      else 0 := rfl

/-- Right-inverse identity `mallowsKappa J (mallowsKappaInv J u) = u` on
`Set.Ioo 0 (J.choose 2 : ℝ)` when `2 ≤ J`. -/
theorem mallowsKappa_mallowsKappaInv {J : ℕ} (hJ : 2 ≤ J) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) (J.choose 2 : ℝ)) :
    mallowsKappa J (mallowsKappaInv J u) = u := by
  rw [mallowsKappaInv_def, dite_eq_left ⟨hJ, hu⟩]
  exact Classical.choose_spec (exists_mallowsKappa_eq hu)

/-- Left-inverse identity `mallowsKappaInv J (mallowsKappa J θ) = θ` for all `θ : ℝ` when
`2 ≤ J`. -/
theorem mallowsKappaInv_mallowsKappa {J : ℕ} (hJ : 2 ≤ J) (θ : ℝ) :
    mallowsKappaInv J (mallowsKappa J θ) = θ := by
  have hu : mallowsKappa J θ ∈ Set.Ioo (0 : ℝ) (J.choose 2 : ℝ) :=
    ⟨mallowsKappa_pos hJ θ, mallowsKappa_lt_choose_two hJ θ⟩
  exact (strictAnti_mallowsKappa hJ).injective (mallowsKappa_mallowsKappaInv hJ hu)

/-- Positivity characterization of `mallowsKappaInv`: for `u ∈ Set.Ioo 0 (J.choose 2 : ℝ)`,
`0 < mallowsKappaInv J u ↔ u < (J.choose 2 : ℝ) / 2`. -/
theorem mallowsKappaInv_pos_iff {J : ℕ} (hJ : 2 ≤ J) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) (J.choose 2 : ℝ)) :
    0 < mallowsKappaInv J u ↔ u < (J.choose 2 : ℝ) / 2 := by
  rw [← (strictAnti_mallowsKappa hJ).lt_iff_gt, mallowsKappa_mallowsKappaInv hJ hu,
    mallowsKappa_zero]

/-- Positivity of `mallowsKappaInv J u` for `u ∈ Set.Ioo 0 ((J.choose 2 : ℝ) / 2)`. -/
theorem mallowsKappaInv_pos {J : ℕ} (hJ : 2 ≤ J) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) ((J.choose 2 : ℝ) / 2)) :
    0 < mallowsKappaInv J u := by
  have hpos : (0 : ℝ) < (J.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hJ)
  exact (mallowsKappaInv_pos_iff hJ ⟨hu.1, hu.2.trans (half_lt_self hpos)⟩).mpr hu.2

/-- Midpoint evaluation `mallowsKappaInv J ((J.choose 2 : ℝ) / 2) = 0` for `2 ≤ J`. -/
@[simp]
theorem mallowsKappaInv_half {J : ℕ} (hJ : 2 ≤ J) :
    mallowsKappaInv J ((J.choose 2 : ℝ) / 2) = 0 := by
  simpa [mallowsKappa_zero] using mallowsKappaInv_mallowsKappa hJ 0

/-- Strict anti-monotonicity of `mallowsKappaInv J` on `Set.Ioo 0 (J.choose 2 : ℝ)`. -/
theorem strictAntiOn_mallowsKappaInv {J : ℕ} (hJ : 2 ≤ J) :
    StrictAntiOn (mallowsKappaInv J) (Set.Ioo (0 : ℝ) (J.choose 2 : ℝ)) := by
  intro u hu v hv huv
  rw [← (strictAnti_mallowsKappa hJ).lt_iff_gt, mallowsKappa_mallowsKappaInv hJ hu,
    mallowsKappa_mallowsKappaInv hJ hv]
  exact huv

/-- Continuity of `mallowsKappaInv J` at every `u ∈ Set.Ioo 0 (J.choose 2 : ℝ)`. -/
theorem continuousAt_mallowsKappaInv {J : ℕ} (hJ : 2 ≤ J) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) (J.choose 2 : ℝ)) :
    ContinuousAt (mallowsKappaInv J) u := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  set θ := mallowsKappaInv J u
  have hlow : mallowsKappa J (θ + ε) < u := by
    rw [← mallowsKappa_mallowsKappaInv hJ hu]
    exact strictAnti_mallowsKappa hJ (by linarith)
  have hhigh : u < mallowsKappa J (θ - ε) := by
    rw [← mallowsKappa_mallowsKappaInv hJ hu]
    exact strictAnti_mallowsKappa hJ (by linarith)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.isOpen_iff.mp isOpen_Ioo u ⟨hlow, hhigh⟩
  refine ⟨δ, hδ_pos, fun {y} hy ↦ ?_⟩
  obtain ⟨hy1, hy2⟩ := hδ_sub hy
  have hy_mem : y ∈ Set.Ioo (0 : ℝ) (J.choose 2 : ℝ) :=
    ⟨(mallowsKappa_pos hJ _).trans hy1, hy2.trans (mallowsKappa_lt_choose_two hJ _)⟩
  have h_gt : θ - ε < mallowsKappaInv J y := by
    rw [← (strictAnti_mallowsKappa hJ).lt_iff_gt, mallowsKappa_mallowsKappaInv hJ hy_mem]
    exact hy2
  have h_lt : mallowsKappaInv J y < θ + ε := by
    rw [← (strictAnti_mallowsKappa hJ).lt_iff_gt, mallowsKappa_mallowsKappaInv hJ hy_mem]
    exact hy1
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

/-- Continuity of `mallowsKappaInv J` on `Set.Ioo 0 (J.choose 2 : ℝ)`. -/
theorem continuousOn_mallowsKappaInv {J : ℕ} (hJ : 2 ≤ J) :
    ContinuousOn (mallowsKappaInv J) (Set.Ioo (0 : ℝ) (J.choose 2 : ℝ)) :=
  fun _ hu ↦ (continuousAt_mallowsKappaInv hJ hu).continuousWithinAt

/-- Derivative of `mallowsKappaInv J` at `u ∈ Set.Ioo 0 (J.choose 2 : ℝ)`:
$(\kappa_J^{-1})'(u) = -v_J(\kappa_J^{-1}(u))^{-1}$. -/
theorem hasDerivAt_mallowsKappaInv {J : ℕ} (hJ : 2 ≤ J) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) (J.choose 2 : ℝ)) :
    HasDerivAt (mallowsKappaInv J) (-(mallowsVar J (mallowsKappaInv J u))⁻¹) u := by
  have hev : ∀ᶠ y in 𝓝 u, mallowsKappa J (mallowsKappaInv J y) = y := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with y hy
    exact mallowsKappa_mallowsKappaInv hJ hy
  have hinv := (hasDerivAt_mallowsKappa J (mallowsKappaInv J u)).of_local_left_inverse
    (continuousAt_mallowsKappaInv hJ hu) (neg_ne_zero.mpr (mallowsVar_pos hJ _).ne') hev
  simpa only [inv_neg] using hinv

/-- Reversal symmetry of `mallowsKappaInv`:
$\kappa_J^{-1}(\binom{J}{2} - u) = -\kappa_J^{-1}(u)$ for all $u \in (0, \binom{J}{2})$. -/
theorem mallowsKappaInv_choose_two_sub {J : ℕ} (hJ : 2 ≤ J) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) (J.choose 2 : ℝ)) :
    mallowsKappaInv J ((J.choose 2 : ℝ) - u) = -mallowsKappaInv J u := by
  have hmem : (J.choose 2 : ℝ) - u ∈ Set.Ioo (0 : ℝ) (J.choose 2 : ℝ) :=
    ⟨sub_pos.mpr hu.2, sub_lt_self _ hu.1⟩
  refine (strictAnti_mallowsKappa hJ).injective ?_
  rw [mallowsKappa_mallowsKappaInv hJ hmem]
  linarith [mallowsKappa_neg_add J (mallowsKappaInv J u), mallowsKappa_mallowsKappaInv hJ hu]

end MallowsKappaVar

/-! ### Fligner--Verducci central limit theorem and witnesses -/

section MallowsCLT

/-- **Fligner--Verducci central limit theorem**: if `Q : ℕ → Ω → Equiv.Perm (Fin J)` is an i.i.d.
sequence of Mallows permutations with law `mallowsMeasure J π₀ θ` on `(Ω, P)`, then the rescaled
sample-mean deviations $\sqrt{n}(\bar{D}_n - \kappa_J(\theta))$ of Kendall's $\tau$ distances
$D_i = d_\tau(Q_i, \pi_0)$ converge in distribution to $\mathcal{N}(0, v_J(\theta))$. -/
theorem tendstoInDistribution_sampleMean_kendallTauDist_mallowsMeasure
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (J : ℕ) (π₀ : Equiv.Perm (Fin J)) (θ : ℝ)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    {Q : ℕ → Ω → Equiv.Perm (Fin J)} {Z : Ω' → ℝ}
    (hindep : iIndepFun Q P)
    (hLaw : ∀ i, HasLaw (Q i) (mallowsMeasure J π₀ θ) P)
    (hZ : HasLaw Z (gaussianReal 0 ⟨mallowsVar J θ, mallowsVar_nonneg J θ⟩) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) *
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (kendallTauDist (Q i ω) π₀ : ℝ) -
          mallowsKappa J θ))
      atTop Z (fun _ ↦ P) P' := by
  let f : Equiv.Perm (Fin J) → ℝ := fun σ ↦ (kendallTauDist σ π₀ : ℝ)
  let X : ℕ → Ω → ℝ := fun i ω ↦ f (Q i ω)
  have hf_meas : Measurable f := Measurable.of_discrete
  have hX_law : ∀ i, HasLaw (X i) ((mallowsMeasure J π₀ θ).map f) P := fun i ↦
    (hasLaw_map (hf_meas.aemeasurable (μ := mallowsMeasure J π₀ θ))).comp (hLaw i)
  have hX_indep : iIndepFun X P := hindep.comp (fun _ σ ↦ f σ) (fun _ ↦ hf_meas)
  have hX_ident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦
    ⟨(hX_law i).aemeasurable, (hX_law 0).aemeasurable,
      by rw [(hX_law i).map_eq, (hX_law 0).map_eq]⟩
  have hX0_mem2 : MemLp (X 0) 2 P :=
    (memLp_top_of_bound (hX_law 0).aemeasurable.aestronglyMeasurable (J.choose 2 : ℝ)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast kendallTauDist_le_choose_two (Q 0 ω) π₀)).mono_exponent le_top
  have hmean : P[X 0] = mallowsKappa J θ := by
    change P[f ∘ Q 0] = mallowsKappa J θ
    rw [(hLaw 0).integral_comp hf_meas.aestronglyMeasurable]
    exact integral_kendallTauDist_mallowsMeasure J π₀ θ
  have hvar : Var[X 0; P] = mallowsVar J θ := by
    have hid : IdentDistrib (X 0) f P (mallowsMeasure J π₀ θ) :=
      ⟨(hX_law 0).aemeasurable, hf_meas.aemeasurable, (hX_law 0).map_eq⟩
    rw [hid.variance_eq]
    exact variance_kendallTauDist_mallowsMeasure J π₀ θ
  have hZ' : HasLaw Z (gaussianReal 0 Var[X 0; P].toNNReal) P' := by
    have hnn : Var[X 0; P].toNNReal = ⟨mallowsVar J θ, mallowsVar_nonneg J θ⟩ := by
      ext
      simp only [hvar, Real.coe_toNNReal', mallowsVar_nonneg J θ, sup_of_le_left]
      rfl
    rwa [hnn]
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub hZ' hX0_mem2 hX_indep hX_ident
  have hfun : (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X k ω - n * P[X 0])) =
      fun (n : ℕ) ω ↦ √(n : ℝ) *
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (kendallTauDist (Q i ω) π₀ : ℝ) -
          mallowsKappa J θ) := by
    ext n ω
    rw [hmean]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hs_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      change (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, (kendallTauDist (Q i ω) π₀ : ℝ) -
          (n : ℝ) * mallowsKappa J θ) =
        √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (kendallTauDist (Q i ω) π₀ : ℝ) -
          mallowsKappa J θ)
      field_simp [hs_ne, hn_pos.ne']
      rw [Real.sq_sqrt hn_pos.le]
  rwa [hfun] at hclt

/-- **Standardized Fligner--Verducci central limit theorem** for `2 ≤ J`:
$\sqrt{n / v_J(\theta)}(\bar{D}_n - \kappa_J(\theta)) \xrightarrow{d} \mathcal{N}(0, 1)$. -/
theorem tendstoInDistribution_std_sampleMean_kendallTauDist_mallowsMeasure
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {J : ℕ} (hJ : 2 ≤ J) (π₀ : Equiv.Perm (Fin J)) (θ : ℝ)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    {Q : ℕ → Ω → Equiv.Perm (Fin J)} {Z : Ω' → ℝ}
    (hindep : iIndepFun Q P)
    (hLaw : ∀ i, HasLaw (Q i) (mallowsMeasure J π₀ θ) P)
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √((n : ℝ) / mallowsVar J θ) *
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (kendallTauDist (Q i ω) π₀ : ℝ) -
          mallowsKappa J θ))
      atTop Z (fun _ ↦ P) P' := by
  have hv : 0 < mallowsVar J θ := mallowsVar_pos hJ θ
  let vnn : ℝ≥0 := ⟨mallowsVar J θ, hv.le⟩
  have hZv : HasLaw (fun ω ↦ √(mallowsVar J θ) * Z ω) (gaussianReal 0 vnn) P' := by
    convert gaussianReal_const_mul hZ (√(mallowsVar J θ)) using 2
    · simp
    · ext
      simp [Real.sq_sqrt hv.le]
      rfl
  have hclt := (tendstoInDistribution_sampleMean_kendallTauDist_mallowsMeasure J π₀ θ
    hindep hLaw hZv).continuous_comp (g := fun x : ℝ ↦ (√(mallowsVar J θ))⁻¹ * x) (by fun_prop)
  simp only [Function.comp_def] at hclt
  have hlim : (fun ω ↦ (√(mallowsVar J θ))⁻¹ * (√(mallowsVar J θ) * Z ω)) = Z := by
    ext ω
    rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hv).ne', one_mul]
  have hseq : (fun (n : ℕ) ω ↦ (√(mallowsVar J θ))⁻¹ * (√(n : ℝ) *
      ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (kendallTauDist (Q i ω) π₀ : ℝ) -
        mallowsKappa J θ))) =
      fun (n : ℕ) ω ↦ √((n : ℝ) / mallowsVar J θ) *
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (kendallTauDist (Q i ω) π₀ : ℝ) -
          mallowsKappa J θ) := by
    ext n ω
    rw [← mul_assoc, Real.sqrt_div (Nat.cast_nonneg n), div_eq_mul_inv, mul_comm (√(n : ℝ))]
  rwa [hlim, hseq] at hclt

end MallowsCLT

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on `Fin 3` at `θ = 1` and `θ = 0`: verifies exact values of
`mallowsPsi 3 0`, `mallowsKappa 3 0`, strict positivity of `mallowsVar 3 1`, strict ordering
`0 < mallowsKappa 3 1 < 3 / 2`, inverse recovery `mallowsKappaInv 3 (mallowsKappa 3 1) = 1`, and
the Fligner--Verducci closed-form quotient product at `J = 3, θ = 1`. -/
theorem mallows_fin3_witness :
    mallowsPsi 3 0 = 6 ∧
      mallowsKappa 3 0 = 3 / 2 ∧
      mallowsKappaInv 3 (3 / 2) = 0 ∧
      0 < mallowsVar 3 1 ∧
      0 < mallowsKappa 3 1 ∧
      mallowsKappa 3 1 < 3 / 2 ∧
      mallowsKappaInv 3 (mallowsKappa 3 1) = 1 ∧
      mallowsPsi 3 1 =
        ((1 - Real.exp (-1)) / (1 - Real.exp (-1))) *
          ((1 - Real.exp (-2)) / (1 - Real.exp (-1))) *
          ((1 - Real.exp (-3)) / (1 - Real.exp (-1))) := by
  have hchoose : ((Nat.choose 3 2 : ℕ) : ℝ) = 3 := by norm_num
  have h3 : (2 : ℕ) ≤ 3 := by decide
  refine ⟨by norm_num [mallowsPsi_zero_eq_factorial], ?_, ?_, mallowsVar_pos h3 1,
      mallowsKappa_pos h3 1, ?_, mallowsKappaInv_mallowsKappa h3 1, ?_⟩
  · rw [mallowsKappa_zero, hchoose]
  · simpa [hchoose] using mallowsKappaInv_half h3
  · calc mallowsKappa 3 1 < mallowsKappa 3 0 := strictAnti_mallowsKappa h3 zero_lt_one
      _ = 3 / 2 := by rw [mallowsKappa_zero, hchoose]
  · rw [mallowsPsi_eq_prod_div 3 one_ne_zero]
    have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
    rw [hIcc, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton]
    norm_num
    ring

/-- Concrete measure and Kendall's $\tau$ witness on `Fin 3` with the discrete measurable space
`⊤` on `Equiv.Perm (Fin 3)`, checking non-identity Kendall's $\tau$ distances and Mallows
singleton mass at `Equiv.swap 0 1`. -/
theorem mallows_fin3_measure_witness :
    kendallTauDist (Equiv.swap (0 : Fin 3) 1) 1 = 1 ∧
      kendallTauDist (Fin.revPerm : Equiv.Perm (Fin 3)) (Equiv.swap 0 1) = 2 ∧
      (@mallowsMeasure 3 1 1 ⊤).real {Equiv.swap (0 : Fin 3) 1} =
        Real.exp (-1) / mallowsPsi 3 1 := by
  have hd1 : kendallTauDist (Equiv.swap (0 : Fin 3) 1) 1 = 1 := by
    rw [kendallTauDist_def, PaperLib.Equiv.Perm.invCount_eq_card_filter]
    decide
  have hd2 : kendallTauDist (Fin.revPerm : Equiv.Perm (Fin 3)) (Equiv.swap 0 1) = 2 := by
    rw [kendallTauDist_def, PaperLib.Equiv.Perm.invCount_eq_card_filter]
    decide
  refine ⟨hd1, hd2, ?_⟩
  let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
  rw [mallowsMeasure_real_singleton, hd1]
  simp

/-- Boundary sharpness witness on `Fin 1`: for `J = 1`, `mallowsPsi 1 θ = 1`,
`mallowsKappa 1 θ = 0`, and `mallowsVar 1 θ = 0` for every `θ : ℝ`, showing that `2 ≤ J` is sharp
for strict positivity of `mallowsVar` and strict anti-monotonicity of `mallowsKappa`. -/
theorem mallows_fin1_boundary_witness (θ : ℝ) :
    mallowsPsi 1 θ = 1 ∧ mallowsKappa 1 θ = 0 ∧ mallowsVar 1 θ = 0 :=
  ⟨mallowsPsi_one_dim θ, mallowsKappa_one_dim θ, mallowsVar_one_dim θ⟩

end Witnesses

end ProbabilityTheory
