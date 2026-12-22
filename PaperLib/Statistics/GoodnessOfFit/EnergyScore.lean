module

public import PaperLib.Statistics.GoodnessOfFit.RankedProbabilityScore
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic.Positivity

/-!
# Multivariate Energy Score and Empirical Energy Distance

Finite-ensemble Energy Score on seminormed spaces, its exact 1D reduction to
`Statistics.ensembleCrps`, its sharp norm-error lower bound and zero characterization on any
normed space, and empirical squared Energy Distance with conditional negative definiteness of the
Euclidean norm and strict properness on `EuclideanSpace ℝ (Fin d)` (Gneiting--Raftery,
Székely--Rizzo).

## Main declarations

- `Statistics.ensembleEnergyScore`, `Statistics.meanEnsembleEnergyScore`: finite-ensemble Energy
  Score $|s|^{-1} \sum_{i \in s} \|x - u_i\| - (2|s|^2)^{-1} \sum_{i \in s} \sum_{j \in s}
  \|u_i - u_j\|$ and grid-averaged ensemble Energy Score on any seminormed additive commutative
  group.
- `Statistics.ensembleEnergyScore_singleton`, `Statistics.ensembleEnergyScore_const`,
  `Statistics.ensembleEnergyScore_add_const`, `Statistics.ensembleEnergyScore_neg`,
  `Statistics.ensembleEnergyScore_smul`, `Statistics.ensembleEnergyScore_isometry`,
  `Statistics.ensembleEnergyScore_map_equiv`, `Statistics.ensembleEnergyScore_comp_equiv`,
  `Statistics.ensembleEnergyScore_le_meanNormError`,
  `Statistics.ensembleEnergyScore_eq_meanNormError_iff`: algebraic reductions, translation,
  reflection, scaling, isometry, and bijection equivariance, and spread comparison against the
  mean member norm error.
- `Statistics.ensembleEnergyScore_real_eq_ensembleCrps`,
  `Statistics.meanEnsembleEnergyScore_real_eq_meanEnsembleCrps`: exact 1D bridge identifying the
  real Energy Score with `Statistics.ensembleCrps` and `Statistics.meanEnsembleCrps`.
- `Statistics.div_sq_sum_norm_le_ensembleEnergyScore`, `Statistics.ensembleEnergyScore_nonneg`,
  `Statistics.ensembleEnergyScore_eq_zero_iff`, `Statistics.meanEnsembleEnergyScore_nonneg`,
  `Statistics.meanEnsembleEnergyScore_eq_zero_iff`: sharp triangle-inequality lower bound
  $|s|^{-2} \sum_{i \in s} \|x - u_i\| \le \mathrm{ES}_s(u, x)$, unconditional nonnegativity, and
  exact zero characterizations on any normed space.
- `Statistics.energyDistanceSq`, `Statistics.energyDistanceSq_symm`,
  `Statistics.energyDistanceSq_self`, `Statistics.energyDistanceSq_singleton_right`,
  `Statistics.mean_ensembleEnergyScore_sub_self_eq_half_energyDistanceSq`: empirical squared
  Energy Distance between two finite ensembles and the exact excess Energy Score identity.
- `Statistics.sum_mul_norm_sub_nonpos`, `Statistics.sum_mul_norm_sub_eq_zero_iff`: conditional
  negative definiteness of the Euclidean norm on `EuclideanSpace ℝ (Fin d)` and its exact
  equality characterization via aggregated point weights.
- `Statistics.energyDistanceSq_nonneg`, `Statistics.energyDistanceSq_eq_zero_iff`,
  `Statistics.mean_ensembleEnergyScore_self_le`,
  `Statistics.mean_ensembleEnergyScore_eq_self_iff`,
  `Statistics.mean_ensembleEnergyScore_strict_proper`: nonnegativity and zero-mass
  characterization of empirical Energy Distance, together with properness and strict properness
  of the Energy Score on `EuclideanSpace ℝ (Fin d)`.
- `Statistics.exists_nontrivial_ensembleEnergyScore_diversity_improvement`,
  `Statistics.exists_nontrivial_energyDistanceSq_pos`: nontrivial witnesses on
  `EuclideanSpace ℝ (Fin 2)` demonstrating diversity improvement over a collapsed mean forecast
  and strict properness separation between distinct empirical ensembles.

## References

* Eike Cramer, Leonard Paeleke, Alexander Mitsos, Manuel Dahmen, *Normalizing Flow-based
  Day-Ahead Wind Power Scenario Generation for Profitable and Reliable Delivery Commitments by
  Wind Farm Operators*, arXiv:2204.02242 (2022) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Statistics

/-! ### Finite-Ensemble Energy Score on Normed Spaces -/

section SeminormedEnergyScore
variable {ι κ E : Type*} [SeminormedAddCommGroup E]

/-- Finite-ensemble Energy Score
$|s|^{-1} \sum_{i \in s} \|x - u_i\| - (2 |s|^2)^{-1} \sum_{i \in s} \sum_{j \in s} \|u_i - u_j\|$
of an ensemble $u : \iota \to E$ against a realized observation $x \in E$, returning $0$ when
$s = \emptyset$ by totalized division. -/
@[expose]
noncomputable def ensembleEnergyScore (s : Finset ι) (u : ι → E) (x : E) : ℝ :=
  (∑ i ∈ s, ‖x - u i‖) / (s.card : ℝ) -
    (∑ i ∈ s, ∑ j ∈ s, ‖u i - u j‖) / (2 * (s.card : ℝ) ^ 2)

lemma ensembleEnergyScore_def (s : Finset ι) (u : ι → E) (x : E) :
    ensembleEnergyScore s u x =
      (∑ i ∈ s, ‖x - u i‖) / (s.card : ℝ) -
        (∑ i ∈ s, ∑ j ∈ s, ‖u i - u j‖) / (2 * (s.card : ℝ) ^ 2) := rfl

@[simp, grind =]
lemma ensembleEnergyScore_empty (u : ι → E) (x : E) :
    ensembleEnergyScore (∅ : Finset ι) u x = 0 := by
  simp [ensembleEnergyScore_def]

lemma ensembleEnergyScore_congr {s : Finset ι} {u₁ u₂ : ι → E} (hu : ∀ i ∈ s, u₁ i = u₂ i)
    (x : E) : ensembleEnergyScore s u₁ x = ensembleEnergyScore s u₂ x := by
  rw [ensembleEnergyScore_def, ensembleEnergyScore_def]
  congr 2
  · exact Finset.sum_congr rfl fun i hi ↦ by rw [hu i hi]
  · exact Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ by rw [hu i hi, hu j hj]

/-- Grid-averaged ensemble Energy Score
$|g|^{-1} \sum_{k \in g} \mathrm{ES}_s(u(\cdot, k), x(k))$ across a finite evaluation grid `grid`,
returning $0$ when `grid` or `s` is empty. -/
@[expose]
noncomputable def meanEnsembleEnergyScore (grid : Finset κ) (s : Finset ι)
    (u : ι → κ → E) (x : κ → E) : ℝ :=
  (∑ k ∈ grid, ensembleEnergyScore s (fun i ↦ u i k) (x k)) / (grid.card : ℝ)

lemma meanEnsembleEnergyScore_def (grid : Finset κ) (s : Finset ι)
    (u : ι → κ → E) (x : κ → E) :
    meanEnsembleEnergyScore grid s u x =
      (∑ k ∈ grid, ensembleEnergyScore s (fun i ↦ u i k) (x k)) / (grid.card : ℝ) := rfl

@[simp, grind =]
lemma meanEnsembleEnergyScore_empty_grid (s : Finset ι) (u : ι → κ → E) (x : κ → E) :
    meanEnsembleEnergyScore (∅ : Finset κ) s u x = 0 := by
  simp [meanEnsembleEnergyScore_def]

@[simp, grind =]
lemma meanEnsembleEnergyScore_empty_ensemble (grid : Finset κ) (u : ι → κ → E) (x : κ → E) :
    meanEnsembleEnergyScore grid (∅ : Finset ι) u x = 0 := by
  simp [meanEnsembleEnergyScore_def]

/-- For a single-member ensemble `{i₀}`, `Statistics.ensembleEnergyScore` reduces to the norm
error `‖x - u i₀‖`. -/
@[simp]
theorem ensembleEnergyScore_singleton (i₀ : ι) (u : ι → E) (x : E) :
    ensembleEnergyScore {i₀} u x = ‖x - u i₀‖ := by
  simp [ensembleEnergyScore_def]

/-- For a collapsed constant ensemble `fun _ ↦ c` on a nonempty finite set `s`,
`Statistics.ensembleEnergyScore` reduces to the point norm error `‖x - c‖`. -/
theorem ensembleEnergyScore_const {s : Finset ι} (hs : s.Nonempty) (c x : E) :
    ensembleEnergyScore s (fun _ ↦ c) x = ‖x - c‖ := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  simp [ensembleEnergyScore_def, mul_div_cancel_left₀ _ hcard]

/-- Translation invariance of `Statistics.ensembleEnergyScore`. -/
theorem ensembleEnergyScore_add_const (s : Finset ι) (u : ι → E) (x c : E) :
    ensembleEnergyScore s (fun i ↦ u i + c) (x + c) = ensembleEnergyScore s u x := by
  simp only [ensembleEnergyScore_def, add_sub_add_right_eq_sub]

/-- Reflection invariance of `Statistics.ensembleEnergyScore`. -/
theorem ensembleEnergyScore_neg (s : Finset ι) (u : ι → E) (x : E) :
    ensembleEnergyScore s (fun i ↦ -u i) (-x) = ensembleEnergyScore s u x := by
  rw [ensembleEnergyScore_def, ensembleEnergyScore_def]
  have hneg : ∀ a b : E, ‖-a - -b‖ = ‖a - b‖ := fun a b ↦ by
    rw [neg_sub_neg, norm_sub_rev]
  simp only [hneg]

/-- Isometry invariance of `Statistics.ensembleEnergyScore` (in particular, under orthogonal
transformations). -/
theorem ensembleEnergyScore_isometry {F : Type*} [SeminormedAddCommGroup F]
    {f : E → F} (hf : Isometry f) (s : Finset ι) (u : ι → E) (x : E) :
    ensembleEnergyScore s (f ∘ u) (f x) = ensembleEnergyScore s u x := by
  have hdist : ∀ a b : E, ‖f a - f b‖ = ‖a - b‖ := fun a b ↦ by
    simpa only [dist_eq_norm] using hf.dist_eq a b
  simp only [ensembleEnergyScore_def, Function.comp_apply, hdist]

/-- Reindexing an ensemble sample set along an equivalence preserves
`Statistics.ensembleEnergyScore`. -/
theorem ensembleEnergyScore_map_equiv {ι' : Type*} (e : ι' ≃ ι) (s : Finset ι')
    (u : ι → E) (x : E) :
    ensembleEnergyScore (s.map e.toEmbedding) u x = ensembleEnergyScore s (u ∘ e) x := by
  simp [ensembleEnergyScore_def]

/-- Reindexing along a bijection between finite ensemble index types preserves
`Statistics.ensembleEnergyScore` on `Finset.univ`. -/
theorem ensembleEnergyScore_comp_equiv {ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι' ≃ ι)
    (u : ι → E) (x : E) :
    ensembleEnergyScore Finset.univ (u ∘ e) x = ensembleEnergyScore Finset.univ u x := by
  simp only [ensembleEnergyScore_def, Function.comp_apply, Finset.card_univ, Fintype.card_congr e]
  congr 2
  · exact e.sum_comp fun i ↦ ‖x - u i‖
  · trans (∑ i : ι', ∑ j : ι, ‖u (e i) - u j‖)
    · exact Finset.sum_congr rfl fun i _ ↦ e.sum_comp fun j ↦ ‖u (e i) - u j‖
    · exact e.sum_comp fun i ↦ ∑ j : ι, ‖u i - u j‖

/-- Because the pairwise spread term is nonnegative, `Statistics.ensembleEnergyScore` never exceeds
the mean member norm error $|s|^{-1} \sum_{i \in s} \|x - u_i\|$. -/
theorem ensembleEnergyScore_le_meanNormError (s : Finset ι) (u : ι → E) (x : E) :
    ensembleEnergyScore s u x ≤ (∑ i ∈ s, ‖x - u i‖) / (s.card : ℝ) := by
  rw [ensembleEnergyScore_def, sub_le_self_iff]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (by positivity)

/-- Sharp triangle-inequality lower bound on any seminormed space:
$|s|^{-2} \sum_{i \in s} \|x - u_i\| \le \mathrm{ES}_s(u, x)$. -/
theorem div_sq_sum_norm_le_ensembleEnergyScore (s : Finset ι) (u : ι → E) (x : E) :
    (∑ i ∈ s, ‖x - u i‖) / (s.card : ℝ) ^ 2 ≤ ensembleEnergyScore s u x := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · classical
    have hcard : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
    have hden : (0 : ℝ) < 2 * (s.card : ℝ) ^ 2 := by positivity
    have hrewrite :
        2 * (s.card : ℝ) * (∑ i ∈ s, ‖x - u i‖) - ∑ i ∈ s, ∑ j ∈ s, ‖u i - u j‖ =
          ∑ i ∈ s, ∑ j ∈ s, (‖x - u i‖ + ‖x - u j‖ - ‖u i - u j‖) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [← Finset.mul_sum]
      ring
    have hterm_nonneg : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ ‖x - u i‖ + ‖x - u j‖ - ‖u i - u j‖ := by
      intro i _ j _
      have htri : ‖u i - u j‖ ≤ ‖x - u i‖ + ‖x - u j‖ := by
        calc ‖u i - u j‖ = ‖(u i - x) + (x - u j)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖u i - x‖ + ‖x - u j‖ := norm_add_le _ _
          _ = ‖x - u i‖ + ‖x - u j‖ := by rw [norm_sub_rev]
      linarith
    have hdiag : 2 * ∑ i ∈ s, ‖x - u i‖ ≤
        ∑ i ∈ s, ∑ j ∈ s, (‖x - u i‖ + ‖x - u j‖ - ‖u i - u j‖) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hsingle : 2 * ‖x - u i‖ = ‖x - u i‖ + ‖x - u i‖ - ‖u i - u i‖ := by
        simp [two_mul]
      rw [hsingle]
      exact Finset.single_le_sum (f := fun j ↦ ‖x - u i‖ + ‖x - u j‖ - ‖u i - u j‖)
        (fun j hj ↦ hterm_nonneg i hi j hj) hi
    have hnum : 2 * ∑ i ∈ s, ‖x - u i‖ ≤
        2 * (s.card : ℝ) * (∑ i ∈ s, ‖x - u i‖) - ∑ i ∈ s, ∑ j ∈ s, ‖u i - u j‖ := by
      rwa [hrewrite]
    have hdiv := div_le_div_of_nonneg_right hnum hden.le
    have hlhs : (2 * ∑ i ∈ s, ‖x - u i‖) / (2 * (s.card : ℝ) ^ 2) =
        (∑ i ∈ s, ‖x - u i‖) / (s.card : ℝ) ^ 2 := by
      field_simp [hcard.ne']
    have hrhs : (2 * (s.card : ℝ) * (∑ i ∈ s, ‖x - u i‖) - ∑ i ∈ s, ∑ j ∈ s, ‖u i - u j‖) /
        (2 * (s.card : ℝ) ^ 2) = ensembleEnergyScore s u x := by
      rw [ensembleEnergyScore_def]
      field_simp [hcard.ne']
    rwa [hlhs, hrhs] at hdiv

/-- Unconditional nonnegativity of `Statistics.ensembleEnergyScore` on any seminormed space. -/
theorem ensembleEnergyScore_nonneg (s : Finset ι) (u : ι → E) (x : E) :
    0 ≤ ensembleEnergyScore s u x := by
  refine le_trans ?_ (div_sq_sum_norm_le_ensembleEnergyScore s u x)
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)

/-- Unconditional nonnegativity of `Statistics.meanEnsembleEnergyScore` on any seminormed space. -/
theorem meanEnsembleEnergyScore_nonneg (grid : Finset κ) (s : Finset ι)
    (u : ι → κ → E) (x : κ → E) :
    0 ≤ meanEnsembleEnergyScore grid s u x :=
  div_nonneg
    (Finset.sum_nonneg fun k _ ↦ ensembleEnergyScore_nonneg s (fun i ↦ u i k) (x k))
    (Nat.cast_nonneg _)

end SeminormedEnergyScore

section NormedSpaceEnergyScore
variable {ι E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Scale equivariance of `Statistics.ensembleEnergyScore`: scaling both the ensemble and
observation by `c : ℝ` scales the score by `|c|`. -/
theorem ensembleEnergyScore_smul (s : Finset ι) (c : ℝ) (u : ι → E) (x : E) :
    ensembleEnergyScore s (fun i ↦ c • u i) (c • x) = |c| * ensembleEnergyScore s u x := by
  rw [ensembleEnergyScore_def, ensembleEnergyScore_def]
  have hsub : ∀ a b : E, ‖c • a - c • b‖ = |c| * ‖a - b‖ := fun a b ↦ by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  simp_rw [hsub, ← Finset.mul_sum]
  ring

end NormedSpaceEnergyScore

section NormedEnergyScore
variable {ι κ E : Type*} [NormedAddCommGroup E]

/-- On any normed space, `Statistics.ensembleEnergyScore` equals the mean member norm error if and
only if all ensemble members coincide on `s`. -/
theorem ensembleEnergyScore_eq_meanNormError_iff (s : Finset ι) (u : ι → E) (x : E) :
    ensembleEnergyScore s u x = (∑ i ∈ s, ‖x - u i‖) / (s.card : ℝ) ↔
      ∀ i ∈ s, ∀ j ∈ s, u i = u j := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
    have hden : 2 * (s.card : ℝ) ^ 2 ≠ 0 := by positivity
    rw [ensembleEnergyScore_def, sub_eq_self, div_eq_zero_iff, or_iff_left hden,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    constructor
    · intro h i hi j hj
      have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ norm_nonneg _)).mp (h i hi) j hj
      exact sub_eq_zero.mp (norm_eq_zero.mp hij)
    · intro h i hi
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ norm_nonneg _)).mpr fun j hj ↦ by
        rw [h i hi j hj, sub_self, norm_zero]

/-- On any normed space and any nonempty finite ensemble `s`, `Statistics.ensembleEnergyScore`
vanishes if and only if every ensemble member equals the realized observation `x`. -/
theorem ensembleEnergyScore_eq_zero_iff {s : Finset ι} (hs : s.Nonempty) (u : ι → E) (x : E) :
    ensembleEnergyScore s u x = 0 ↔ ∀ i ∈ s, u i = x := by
  constructor
  · intro hzero
    have hlow := div_sq_sum_norm_le_ensembleEnergyScore s u x
    rw [hzero] at hlow
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, ‖x - u i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hsq_pos : (0 : ℝ) < (s.card : ℝ) ^ 2 := by
      have hcard : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
      positivity
    have hsum_le : ∑ i ∈ s, ‖x - u i‖ ≤ 0 := by
      have h := mul_nonpos_of_nonpos_of_nonneg hlow hsq_pos.le
      rwa [div_mul_cancel₀ _ hsq_pos.ne'] at h
    have hsum_zero : ∑ i ∈ s, ‖x - u i‖ = 0 := le_antisymm hsum_le hsum_nonneg
    intro i hi
    have hi_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ norm_nonneg _)).mp hsum_zero i hi
    exact (sub_eq_zero.mp (norm_eq_zero.mp hi_zero)).symm
  · intro hall
    rw [ensembleEnergyScore_congr (u₂ := fun _ ↦ x) hall x, ensembleEnergyScore_const hs x x,
      sub_self, norm_zero]

/-- On any normed space with nonempty `grid` and nonempty `s`, `Statistics.meanEnsembleEnergyScore`
vanishes if and only if every ensemble member agrees with `x` at every grid point. -/
theorem meanEnsembleEnergyScore_eq_zero_iff {grid : Finset κ} {s : Finset ι}
    (hg : grid.Nonempty) (hs : s.Nonempty) (u : ι → κ → E) (x : κ → E) :
    meanEnsembleEnergyScore grid s u x = 0 ↔ ∀ k ∈ grid, ∀ i ∈ s, u i k = x k := by
  have hgcard : (grid.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg.card_ne_zero
  rw [meanEnsembleEnergyScore_def, div_eq_zero_iff, or_iff_left hgcard,
    Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ ↦ ensembleEnergyScore_nonneg s (fun i ↦ u i k) (x k))]
  exact forall₂_congr fun k _ ↦ ensembleEnergyScore_eq_zero_iff hs (fun i ↦ u i k) (x k)

end NormedEnergyScore

section RealCrpsBridge
variable {ι κ : Type*}

/-- Exact 1D bridge: on `ℝ`, `Statistics.ensembleEnergyScore` coincides identically with
`Statistics.ensembleCrps`. -/
theorem ensembleEnergyScore_real_eq_ensembleCrps (s : Finset ι) (u : ι → ℝ) (y : ℝ) :
    ensembleEnergyScore s u y = ensembleCrps s u y := by
  rw [ensembleEnergyScore_def, ensembleCrps_def]
  simp only [Real.norm_eq_abs, abs_sub_comm y]

/-- Exact 1D bridge: on `ℝ`, `Statistics.meanEnsembleEnergyScore` coincides identically with
`Statistics.meanEnsembleCrps`. -/
theorem meanEnsembleEnergyScore_real_eq_meanEnsembleCrps (grid : Finset κ) (s : Finset ι)
    (u : ι → κ → ℝ) (y : κ → ℝ) :
    meanEnsembleEnergyScore grid s u y = meanEnsembleCrps grid s u y := by
  rw [meanEnsembleEnergyScore_def, meanEnsembleCrps_def]
  simp only [ensembleEnergyScore_real_eq_ensembleCrps]

end RealCrpsBridge

/-! ### Empirical Energy Distance and Excess Energy Score Identity -/

section EnergyDistance
variable {ι κ E : Type*} [SeminormedAddCommGroup E]

/-- Empirical squared Energy Distance
$2(|s||t|)^{-1} \sum_{i \in s} \sum_{j \in t} \|u_i - v_j\| - |s|^{-2} \sum_{i, j \in s}
\|u_i - u_j\| - |t|^{-2} \sum_{i, j \in t} \|v_i - v_j\|$ between two finite ensembles $(s, u)$
and $(t, v)$ in a seminormed space. -/
@[expose]
noncomputable def energyDistanceSq (s : Finset ι) (t : Finset κ) (u : ι → E) (v : κ → E) : ℝ :=
  2 * (∑ i ∈ s, ∑ j ∈ t, ‖u i - v j‖) / ((s.card : ℝ) * (t.card : ℝ)) -
    (∑ i ∈ s, ∑ j ∈ s, ‖u i - u j‖) / ((s.card : ℝ) ^ 2) -
    (∑ i ∈ t, ∑ j ∈ t, ‖v i - v j‖) / ((t.card : ℝ) ^ 2)

lemma energyDistanceSq_def (s : Finset ι) (t : Finset κ) (u : ι → E) (v : κ → E) :
    energyDistanceSq s t u v =
      2 * (∑ i ∈ s, ∑ j ∈ t, ‖u i - v j‖) / ((s.card : ℝ) * (t.card : ℝ)) -
        (∑ i ∈ s, ∑ j ∈ s, ‖u i - u j‖) / ((s.card : ℝ) ^ 2) -
        (∑ i ∈ t, ∑ j ∈ t, ‖v i - v j‖) / ((t.card : ℝ) ^ 2) := rfl

@[simp, grind =]
lemma energyDistanceSq_empty_left (t : Finset κ) (u : ι → E) (v : κ → E) :
    energyDistanceSq (∅ : Finset ι) t u v =
      -(∑ i ∈ t, ∑ j ∈ t, ‖v i - v j‖) / ((t.card : ℝ) ^ 2) := by
  simp [energyDistanceSq_def, neg_div]

@[simp, grind =]
lemma energyDistanceSq_empty_right (s : Finset ι) (u : ι → E) (v : κ → E) :
    energyDistanceSq s (∅ : Finset κ) u v =
      -(∑ i ∈ s, ∑ j ∈ s, ‖u i - u j‖) / ((s.card : ℝ) ^ 2) := by
  simp [energyDistanceSq_def, neg_div]

/-- Symmetry of `Statistics.energyDistanceSq` in its two ensembles. -/
theorem energyDistanceSq_symm (s : Finset ι) (t : Finset κ) (u : ι → E) (v : κ → E) :
    energyDistanceSq s t u v = energyDistanceSq t s v u := by
  rw [energyDistanceSq_def, energyDistanceSq_def]
  have hcross : (∑ i ∈ s, ∑ j ∈ t, ‖u i - v j‖) = ∑ j ∈ t, ∑ i ∈ s, ‖v j - u i‖ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ norm_sub_rev _ _
  rw [hcross, mul_comm (s.card : ℝ) (t.card : ℝ)]
  ring

/-- Self-distance vanishing: `Statistics.energyDistanceSq s s u u = 0`. -/
@[simp, grind =]
theorem energyDistanceSq_self (s : Finset ι) (u : ι → E) :
    energyDistanceSq s s u u = 0 := by
  rw [energyDistanceSq_def, ← sq]
  ring

/-- Against a singleton target ensemble `{j₀}`, `Statistics.energyDistanceSq` equals twice
`Statistics.ensembleEnergyScore`. -/
theorem energyDistanceSq_singleton_right (s : Finset ι) (j₀ : κ) (u : ι → E) (v : κ → E) :
    energyDistanceSq s {j₀} u v = 2 * ensembleEnergyScore s u (v j₀) := by
  rw [energyDistanceSq_def, ensembleEnergyScore_def]
  have hcross : (∑ i ∈ s, ‖u i - v j₀‖) = ∑ i ∈ s, ‖v j₀ - u i‖ :=
    Finset.sum_congr rfl fun i _ ↦ norm_sub_rev _ _
  simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, mul_one, one_pow,
    sub_self, norm_zero, zero_div, sub_zero, hcross]
  ring

/-- Exact excess Energy Score identity: for any nonempty target ensemble `t`, the excess mean
Energy Score of `(s, u)` over the truthful self-score of `(t, v)` equals half of
`Statistics.energyDistanceSq s t u v`. -/
theorem mean_ensembleEnergyScore_sub_self_eq_half_energyDistanceSq
    (s : Finset ι) {t : Finset κ} (ht : t.Nonempty) (u : ι → E) (v : κ → E) :
    (∑ j ∈ t, ensembleEnergyScore s u (v j)) / (t.card : ℝ) -
        (∑ j ∈ t, ensembleEnergyScore t v (v j)) / (t.card : ℝ) =
      (1 / 2) * energyDistanceSq s t u v := by
  have htcard : (t.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.card_ne_zero
  have hleft : (∑ j ∈ t, ensembleEnergyScore s u (v j)) / (t.card : ℝ) =
      (∑ i ∈ s, ∑ j ∈ t, ‖u i - v j‖) / ((s.card : ℝ) * (t.card : ℝ)) -
        (∑ i ∈ s, ∑ j ∈ s, ‖u i - u j‖) / (2 * (s.card : ℝ) ^ 2) := by
    simp only [ensembleEnergyScore_def, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.sum_div]
    have hswap : (∑ j ∈ t, ∑ i ∈ s, ‖v j - u i‖) = ∑ i ∈ s, ∑ j ∈ t, ‖u i - v j‖ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ norm_sub_rev _ _
    rw [hswap, sub_div, div_div, mul_comm (s.card : ℝ) (t.card : ℝ),
      mul_div_cancel_left₀ _ htcard]
  have hself : (∑ j ∈ t, ensembleEnergyScore t v (v j)) / (t.card : ℝ) =
      (∑ i ∈ t, ∑ j ∈ t, ‖v i - v j‖) / (2 * (t.card : ℝ) ^ 2) := by
    simp only [ensembleEnergyScore_def, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.sum_div]
    rw [sub_div, div_div, ← sq, mul_div_cancel_left₀ _ htcard]
    ring
  rw [hleft, hself, energyDistanceSq_def]
  ring

end EnergyDistance

/-! ### Conditional Negative Definiteness of the Euclidean Norm and Strict Properness -/

section EuclideanStrictProperness

private lemma one_sub_exp_neg_mul_sq_nonneg {a : ℝ} (ha : 0 ≤ a) (r : ℝ) :
    0 ≤ 1 - Real.exp (-a * r ^ 2) := by
  have hle : -a * r ^ 2 ≤ 0 := by nlinarith [sq_nonneg r]
  linarith [Real.exp_le_one_iff.mpr hle]

private lemma one_sub_exp_neg_mul_sq_le (a r : ℝ) :
    1 - Real.exp (-a * r ^ 2) ≤ a * r ^ 2 := by
  have h := Real.add_one_le_exp (-a * r ^ 2)
  linarith

private lemma integrableOn_Ioi_one_sub_exp_div_sq {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun r : ℝ ↦ (1 - Real.exp (-a * r ^ 2)) / r ^ 2) (Set.Ioi 0) := by
  have hcont : ContinuousOn (fun r : ℝ ↦ (1 - Real.exp (-a * r ^ 2)) / r ^ 2) (Set.Ioi 0) :=
    ContinuousOn.div
      (continuousOn_const.sub (Real.continuous_exp.comp
        (continuous_const.mul (continuous_pow 2))).continuousOn)
      (continuous_pow 2).continuousOn fun r hr ↦ pow_ne_zero 2 (ne_of_gt hr)
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (C := a) (hs := by simp [Real.volume_Ioc])).mono'
      ((hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hrpos : 0 < r ^ 2 := sq_pos_of_pos hr.1
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (one_sub_exp_neg_mul_sq_nonneg ha r) hrpos.le)]
    exact (div_le_iff₀ hrpos).mpr (one_sub_exp_neg_mul_sq_le a r)
  · have hinv : IntegrableOn (fun r : ℝ ↦ r ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one
    refine hinv.mono'
      ((hcont.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hrpos : 0 < r := zero_lt_one.trans hr
    have hrpow : r ^ (-2 : ℝ) = 1 / r ^ 2 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hrpos.le,
        Real.rpow_natCast, one_div]
    rw [hrpow, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (one_sub_exp_neg_mul_sq_nonneg ha r) (sq_nonneg r))]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg r)
    linarith [Real.exp_pos (-a * r ^ 2)]

private lemma integral_Ioi_one_sub_exp_div_sq {a : ℝ} (ha : 0 ≤ a) :
    ∫ r in Set.Ioi (0 : ℝ), (1 - Real.exp (-a * r ^ 2)) / r ^ 2 =
      Real.sqrt Real.pi * Real.sqrt a := by
  rcases ha.eq_or_lt with rfl | hapos
  · simp
  · let F : ℝ → ℝ := fun r ↦ if r = 0 then 0 else -(1 - Real.exp (-a * r ^ 2)) / r
    let F' : ℝ → ℝ := fun r ↦ (1 - Real.exp (-a * r ^ 2)) / r ^ 2 - 2 * a * Real.exp (-a * r ^ 2)
    have hcont0 : ContinuousWithinAt F (Set.Ici 0) 0 := by
      rw [ContinuousWithinAt, show F 0 = 0 by simp [F]]
      have hbound : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ici 0), ‖F r‖ ≤ a * r := by
        filter_upwards [self_mem_nhdsWithin] with r hr
        rcases eq_or_lt_of_le hr with rfl | hrpos
        · simp [F]
        · simp only [F, hrpos.ne', ↓reduceIte, Real.norm_eq_abs, abs_div, abs_neg,
            abs_of_pos hrpos, abs_of_nonneg (one_sub_exp_neg_mul_sq_nonneg hapos.le r)]
          rw [div_le_iff₀ hrpos]
          calc 1 - Real.exp (-a * r ^ 2) ≤ a * r ^ 2 := one_sub_exp_neg_mul_sq_le a r
            _ = a * r * r := by ring
      have hlin : Tendsto (fun r : ℝ ↦ a * r) (nhdsWithin 0 (Set.Ici 0)) (𝓝 0) := by
        have hc : Continuous (fun r : ℝ ↦ a * r) := continuous_const.mul continuous_id
        simpa [ContinuousWithinAt] using hc.continuousWithinAt (s := Set.Ici 0) (x := 0)
      exact squeeze_zero_norm' hbound hlin
    have hderiv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt F (F' r) r := by
      intro r hr
      have hrne : r ≠ 0 := ne_of_gt hr
      have hF_eq : F =ᶠ[𝓝 r] fun t ↦ -(1 - Real.exp (-a * t ^ 2)) / t := by
        filter_upwards [eventually_ne_nhds hrne] with t ht
        simp [F, ht]
      have hpow : HasDerivAt (fun t : ℝ ↦ -a * t ^ 2) (-2 * a * r) r := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          ((hasDerivAt_pow 2 r).const_mul (-a))
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-a * t ^ 2))
          (Real.exp (-a * r ^ 2) * (-2 * a * r)) r := hpow.exp
      have hnum : HasDerivAt (fun t : ℝ ↦ -(1 - Real.exp (-a * t ^ 2)))
          (Real.exp (-a * r ^ 2) * (-2 * a * r)) r :=
        ((hexp.const_sub 1).neg).congr_deriv (neg_neg _)
      have hdiv := hnum.div (hasDerivAt_id r) hrne
      refine (hdiv.congr_of_eventuallyEq hF_eq).congr_deriv ?_
      simp only [F', id_eq]
      field_simp [hrne]
      ring
    have hF'int : IntegrableOn F' (Set.Ioi 0) :=
      (integrableOn_Ioi_one_sub_exp_div_sq hapos.le).sub
        ((integrableOn_Ioi_exp_neg_mul_sq_iff.mpr hapos).const_mul (2 * a))
    have htop : Tendsto F atTop (𝓝 0) := by
      have hbound : ∀ᶠ r : ℝ in atTop, ‖F r‖ ≤ r⁻¹ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
        simp only [F, hr.ne', ↓reduceIte, Real.norm_eq_abs, abs_div, abs_neg,
          abs_of_pos hr, abs_of_nonneg (one_sub_exp_neg_mul_sq_nonneg hapos.le r),
          inv_eq_one_div]
        refine div_le_div_of_nonneg_right ?_ hr.le
        linarith [Real.exp_pos (-a * r ^ 2)]
      exact squeeze_zero_norm' hbound tendsto_inv_atTop_zero
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv hF'int htop
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, sub_zero] at hftc
    have hsplit : ∫ r in Set.Ioi (0 : ℝ), F' r =
        (∫ r in Set.Ioi (0 : ℝ), (1 - Real.exp (-a * r ^ 2)) / r ^ 2) -
          2 * a * ∫ r in Set.Ioi (0 : ℝ), Real.exp (-a * r ^ 2) := by
      rw [integral_sub (integrableOn_Ioi_one_sub_exp_div_sq hapos.le)
        ((integrableOn_Ioi_exp_neg_mul_sq_iff.mpr hapos).const_mul (2 * a)),
        integral_const_mul]
    rw [hsplit, integral_gaussian_Ioi] at hftc
    have hgauss : 2 * a * (Real.sqrt (Real.pi / a) / 2) = Real.sqrt Real.pi * Real.sqrt a := by
      rw [Real.sqrt_div Real.pi_pos.le]
      have hsq : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr hapos).ne'
      field_simp [hsq]
      nlinarith [Real.mul_self_sqrt hapos.le]
    linarith

private lemma gaussian_kernel_quadratic_nonneg {d : ℕ} {ι : Type*} (s : Finset ι)
    (p : ι → EuclideanSpace ℝ (Fin d)) (c : ι → ℝ) (r : ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * Real.exp (-r ^ 2 * ‖p i - p j‖ ^ 2) := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) :=
    ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))
  let φ : ι → EuclideanSpace ℝ (Fin d) → ℂ := fun i ω ↦
    (c i : ℂ) * Complex.exp ((Real.sqrt 2 * r * ⟪ω, p i⟫ : ℝ) * Complex.I)
  have hφ_int : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun ω ↦ φ i ω * starRingEnd ℂ (φ j ω)) μ := by
    intro i _ j _
    refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) (|c i| * |c j|)
      (Eventually.of_forall fun ω ↦ ?_)
    · fun_prop
    · simp only [φ, map_mul, Complex.conj_ofReal, norm_mul, Complex.norm_conj,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one, le_rfl]
  have hpair : ∀ i j,
      ∫ ω, φ i ω * starRingEnd ℂ (φ j ω) ∂μ =
        ((c i * c j * Real.exp (-r ^ 2 * ‖p i - p j‖ ^ 2) : ℝ) : ℂ) := by
    intro i j
    have hfun : (fun ω ↦ φ i ω * starRingEnd ℂ (φ j ω)) =
        fun ω ↦ ((c i * c j : ℝ) : ℂ) *
          Complex.exp ((⟪ω, (Real.sqrt 2 * r) • (p i - p j)⟫ : ℝ) * Complex.I) := by
      ext ω
      simp only [φ, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I,
        Complex.ofReal_mul]
      rw [mul_mul_mul_comm, ← Complex.exp_add]
      congr 2
      rw [inner_smul_right, inner_sub_right]
      push_cast
      ring
    rw [hfun, integral_const_mul, ← MeasureTheory.charFun_apply,
      ProbabilityTheory.charFun_stdGaussian]
    have hnorm : -‖(Real.sqrt 2 * r) • (p i - p j)‖ ^ 2 / 2 = -r ^ 2 * ‖p i - p j‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, Real.sq_sqrt zero_le_two]
      ring
    have hnormC : -((‖(Real.sqrt 2 * r) • (p i - p j)‖ : ℂ) ^ 2) / 2 =
        ((-r ^ 2 * ‖p i - p j‖ ^ 2 : ℝ) : ℂ) := by exact_mod_cast hnorm
    rw [hnormC, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  have hnorm_sq : ∀ ω, ((‖∑ i ∈ s, φ i ω‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, φ i ω * starRingEnd ℂ (φ j ω) := by
    intro ω
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
  have heq_complex :
      ((∫ ω, ‖∑ i ∈ s, φ i ω‖ ^ 2 ∂μ : ℝ) : ℂ) =
        ((∑ i ∈ s, ∑ j ∈ s, c i * c j * Real.exp (-r ^ 2 * ‖p i - p j‖ ^ 2) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp_rw [hnorm_sq]
    rw [integral_finsetSum s (fun i hi ↦ integrable_finsetSum s fun j hj ↦ hφ_int i hi j hj)]
    have hinner : ∀ i ∈ s,
        (∫ ω, ∑ j ∈ s, φ i ω * starRingEnd ℂ (φ j ω) ∂μ) =
          ∑ j ∈ s, ((c i * c j * Real.exp (-r ^ 2 * ‖p i - p j‖ ^ 2) : ℝ) : ℂ) := by
      intro i hi
      rw [integral_finsetSum s (fun j hj ↦ hφ_int i hi j hj)]
      exact Finset.sum_congr rfl fun j _ ↦ hpair i j
    rw [Finset.sum_congr rfl hinner]
    push_cast
    rfl
  have heq_real :
      ∫ ω, ‖∑ i ∈ s, φ i ω‖ ^ 2 ∂μ =
        ∑ i ∈ s, ∑ j ∈ s, c i * c j * Real.exp (-r ^ 2 * ‖p i - p j‖ ^ 2) :=
    Complex.ofReal_injective heq_complex
  rw [← heq_real]
  exact integral_nonneg fun _ ↦ sq_nonneg _

private lemma integrableOn_and_integral_gaussian_kernel {d : ℕ} {ι : Type*} (s : Finset ι)
    (p : ι → EuclideanSpace ℝ (Fin d)) (c : ι → ℝ) (hc : ∑ i ∈ s, c i = 0) :
    IntegrableOn (fun r : ℝ ↦
        (∑ i ∈ s, ∑ j ∈ s, c i * c j * Real.exp (-r ^ 2 * ‖p i - p j‖ ^ 2)) / r ^ 2) (Set.Ioi 0) ∧
      (∫ r in Set.Ioi (0 : ℝ),
        (∑ i ∈ s, ∑ j ∈ s, c i * c j * Real.exp (-r ^ 2 * ‖p i - p j‖ ^ 2)) / r ^ 2) =
        -(Real.sqrt Real.pi * ∑ i ∈ s, ∑ j ∈ s, c i * c j * ‖p i - p j‖) := by
  have hconst : ∑ i ∈ s, ∑ j ∈ s, c i * c j = 0 := by
    rw [← Finset.sum_mul_sum, hc, mul_zero]
  have hfun : (fun r : ℝ ↦
        (∑ i ∈ s, ∑ j ∈ s, c i * c j * Real.exp (-r ^ 2 * ‖p i - p j‖ ^ 2)) / r ^ 2) =
      fun r : ℝ ↦ -(∑ i ∈ s, ∑ j ∈ s,
        c i * c j * ((1 - Real.exp (-‖p i - p j‖ ^ 2 * r ^ 2)) / r ^ 2)) := by
    ext r
    simp only [sub_div, mul_sub, Finset.sum_sub_distrib]
    have h1 : (∑ i ∈ s, ∑ j ∈ s, c i * c j * (1 / r ^ 2)) = 0 := by
      simp_rw [← Finset.sum_mul, hconst, zero_mul]
    rw [h1, zero_sub, neg_neg]
    have h2 : (∑ i ∈ s, ∑ j ∈ s, c i * c j * (Real.exp (-‖p i - p j‖ ^ 2 * r ^ 2) / r ^ 2)) =
        (∑ i ∈ s, ∑ j ∈ s, c i * c j * Real.exp (-r ^ 2 * ‖p i - p j‖ ^ 2)) / r ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_div_assoc]
      congr 2
      congr 1
      ring
    exact h2.symm
  have hterm_int : ∀ i ∈ s, ∀ j ∈ s,
      IntegrableOn (fun r : ℝ ↦ c i * c j * ((1 - Real.exp (-‖p i - p j‖ ^ 2 * r ^ 2)) / r ^ 2))
        (Set.Ioi 0) :=
    fun i _ j _ ↦ (integrableOn_Ioi_one_sub_exp_div_sq (sq_nonneg _)).const_mul (c i * c j)
  rw [hfun]
  refine ⟨(integrable_finsetSum s fun i hi ↦
    integrable_finsetSum s fun j hj ↦ hterm_int i hi j hj).neg, ?_⟩
  rw [integral_neg,
    integral_finsetSum s (fun i hi ↦ integrable_finsetSum s fun j hj ↦ hterm_int i hi j hj)]
  congr 1
  have hinner : ∀ i ∈ s,
      (∫ r in Set.Ioi (0 : ℝ), ∑ j ∈ s,
        c i * c j * ((1 - Real.exp (-‖p i - p j‖ ^ 2 * r ^ 2)) / r ^ 2)) =
        ∑ j ∈ s, c i * c j * (Real.sqrt Real.pi * ‖p i - p j‖) := by
    intro i hi
    rw [integral_finsetSum s (fun j hj ↦ hterm_int i hi j hj)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_Ioi_one_sub_exp_div_sq (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
  rw [Finset.sum_congr rfl hinner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Conditional negative definiteness of the Euclidean norm on `EuclideanSpace ℝ (Fin d)`:
whenever `∑ i ∈ s, c i = 0`, one has `∑ i ∈ s, ∑ j ∈ s, c i * c j * ‖p i - p j‖ ≤ 0`. -/
theorem sum_mul_norm_sub_nonpos {d : ℕ} {ι : Type*} (s : Finset ι)
    (p : ι → EuclideanSpace ℝ (Fin d)) (c : ι → ℝ) (hc : ∑ i ∈ s, c i = 0) :
    ∑ i ∈ s, ∑ j ∈ s, c i * c j * ‖p i - p j‖ ≤ 0 := by
  have hint := (integrableOn_and_integral_gaussian_kernel s p c hc).2
  have hnonneg : 0 ≤ ∫ r in Set.Ioi (0 : ℝ),
      (∑ i ∈ s, ∑ j ∈ s, c i * c j * Real.exp (-r ^ 2 * ‖p i - p j‖ ^ 2)) / r ^ 2 :=
    integral_nonneg fun r ↦ div_nonneg (gaussian_kernel_quadratic_nonneg s p c r) (sq_nonneg r)
  rw [hint, neg_nonneg] at hnonneg
  exact nonpos_of_mul_nonpos_right hnonneg (Real.sqrt_pos.mpr Real.pi_pos)

private lemma sum_fiberwise_double_mul {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (p : ι → α) (c : ι → ℝ) (f : α → α → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, c i * c j * f (p i) (p j) =
      ∑ y ∈ s.image p, ∑ z ∈ s.image p,
        (∑ i ∈ s with p i = y, c i) * (∑ j ∈ s with p j = z, c j) * f y z := by
  have h1 : ∀ i ∈ s, ∑ j ∈ s, c i * c j * f (p i) (p j) =
      ∑ z ∈ s.image p, c i * (∑ j ∈ s with p j = z, c j) * f (p i) z := by
    intro i _
    rw [← Finset.sum_fiberwise_of_maps_to (g := p) (fun j hj ↦ Finset.mem_image_of_mem p hj)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_congr rfl h1,
    ← Finset.sum_fiberwise_of_maps_to (g := p) (fun i hi ↦ Finset.mem_image_of_mem p hi)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]]
  simp only [Finset.sum_mul, mul_assoc]

/-- Exact equality characterization for conditional negative definiteness of the Euclidean norm
on `EuclideanSpace ℝ (Fin d)`: for zero-sum weights `c` on `s`, the quadratic form
`∑ i ∈ s, ∑ j ∈ s, c i * c j * ‖p i - p j‖` vanishes if and only if the aggregated weight at
every point `y` vanishes. -/
theorem sum_mul_norm_sub_eq_zero_iff {d : ℕ} {ι : Type*} (s : Finset ι)
    (p : ι → EuclideanSpace ℝ (Fin d)) (c : ι → ℝ) (hc : ∑ i ∈ s, c i = 0) :
    ∑ i ∈ s, ∑ j ∈ s, c i * c j * ‖p i - p j‖ = 0 ↔
      ∀ y : EuclideanSpace ℝ (Fin d), ∑ i ∈ s with p i = y, c i = 0 := by
  classical
  let S : Finset (EuclideanSpace ℝ (Fin d)) := s.image p
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ∑ i ∈ s with p i = y, c i
  constructor
  · intro hzero
    let h : ℝ → ℝ := fun r ↦
      (∑ i ∈ s, ∑ j ∈ s, c i * c j * Real.exp (-r ^ 2 * ‖p i - p j‖ ^ 2)) / r ^ 2
    obtain ⟨hh_int, hh_val⟩ := integrableOn_and_integral_gaussian_kernel s p c hc
    have hh_ae : h =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun r ↦ div_nonneg (gaussian_kernel_quadratic_nonneg s p c r)
        (sq_nonneg r)) hh_int).mp (by rw [hh_val, hzero, mul_zero, neg_zero])
    have hh_cont : ContinuousOn h (Set.Ioi 0) :=
      ContinuousOn.div
        (continuous_finsetSum s fun i _ ↦ continuous_finsetSum s fun j _ ↦
          continuous_const.mul (Real.continuous_exp.comp
            (((continuous_pow 2).neg).mul continuous_const))).continuousOn
        (continuous_pow 2).continuousOn fun r hr ↦ pow_ne_zero 2 (ne_of_gt hr)
    have hh_zero_on : Set.EqOn h 0 (Set.Ioi 0) :=
      Measure.eqOn_open_of_ae_eq hh_ae isOpen_Ioi hh_cont continuousOn_const
    have hkern_zero : ∀ r : ℝ, 0 < r →
        ∑ y ∈ S, ∑ z ∈ S, w y * w z * Real.exp (-r ^ 2 * ‖y - z‖ ^ 2) = 0 := by
      intro r hr
      have hnum : ∑ i ∈ s, ∑ j ∈ s, c i * c j * Real.exp (-r ^ 2 * ‖p i - p j‖ ^ 2) = 0 :=
        (div_eq_zero_iff.mp (hh_zero_on hr)).resolve_right (pow_ne_zero 2 (ne_of_gt hr))
      rwa [sum_fiberwise_double_mul s p c (fun y z ↦ Real.exp (-r ^ 2 * ‖y - z‖ ^ 2))] at hnum
    have htendsto : Tendsto (fun r : ℝ ↦
        ∑ y ∈ S, ∑ z ∈ S, w y * w z * Real.exp (-r ^ 2 * ‖y - z‖ ^ 2))
        atTop (𝓝 (∑ y ∈ S, w y ^ 2)) := by
      have hlim_term : ∀ y ∈ S, ∀ z ∈ S,
          Tendsto (fun r : ℝ ↦ w y * w z * Real.exp (-r ^ 2 * ‖y - z‖ ^ 2))
            atTop (𝓝 (if y = z then w y ^ 2 else 0)) := by
        intro y _ z _
        by_cases hyz : y = z
        · subst hyz
          simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero, mul_one,
            ↓reduceIte, ← sq]
          exact tendsto_const_nhds
        · simp only [hyz, ↓reduceIte]
          have hnorm_pos : 0 < ‖y - z‖ ^ 2 :=
            sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hyz))
          have harg : Tendsto (fun r : ℝ ↦ -r ^ 2 * ‖y - z‖ ^ 2) atTop atBot :=
            (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero)).atBot_mul_const
              hnorm_pos
          simpa using (Real.tendsto_exp_atBot.comp harg).const_mul (w y * w z)
      convert tendsto_finsetSum S fun y hy ↦ tendsto_finsetSum S fun z hz ↦ hlim_term y hy z hz
      simp [*]
    have hconst_zero : Tendsto (fun r : ℝ ↦
        ∑ y ∈ S, ∑ z ∈ S, w y * w z * Real.exp (-r ^ 2 * ‖y - z‖ ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
        exact (hkern_zero r hr).symm)
    have hsq_sum : ∑ y ∈ S, w y ^ 2 = 0 := tendsto_nhds_unique htendsto hconst_zero
    have hw_zero_S : ∀ y ∈ S, w y = 0 := fun y hy ↦
      sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsq_sum y hy)
    intro y
    by_cases hy : y ∈ S
    · exact hw_zero_S y hy
    · have hempty : (s.filter fun i ↦ p i = y) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun i hi hEq ↦ hy (Finset.mem_image.mpr ⟨i, hi, hEq⟩)
      simp [hempty]
  · intro hzero
    rw [sum_fiberwise_double_mul s p c (fun y z ↦ ‖y - z‖)]
    exact Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun z _ ↦ by simp [hzero y]

private lemma energyDistanceSq_eq_neg_disjSum {d : ℕ} {ι κ : Type*} {s : Finset ι} {t : Finset κ}
    (hs : s.Nonempty) (ht : t.Nonempty)
    (u : ι → EuclideanSpace ℝ (Fin d)) (v : κ → EuclideanSpace ℝ (Fin d)) :
    (∑ x ∈ s.disjSum t, Sum.elim (fun _ ↦ (s.card : ℝ)⁻¹) (fun _ ↦ -(t.card : ℝ)⁻¹) x = 0) ∧
      (∑ x ∈ s.disjSum t, ∑ y ∈ s.disjSum t,
        Sum.elim (fun _ ↦ (s.card : ℝ)⁻¹) (fun _ ↦ -(t.card : ℝ)⁻¹) x *
          Sum.elim (fun _ ↦ (s.card : ℝ)⁻¹) (fun _ ↦ -(t.card : ℝ)⁻¹) y *
          ‖Sum.elim u v x - Sum.elim u v y‖ = -energyDistanceSq s t u v) := by
  have hscard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  have htcard : (t.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.card_ne_zero
  constructor
  · simp only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, nsmul_eq_mul]
    field_simp [hscard, htcard]
    ring
  · simp only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]
    have hsymm : (∑ i ∈ t, ∑ j ∈ s, -(t.card : ℝ)⁻¹ * (s.card : ℝ)⁻¹ * ‖v i - u j‖) =
        ∑ i ∈ s, ∑ j ∈ t, (s.card : ℝ)⁻¹ * -(t.card : ℝ)⁻¹ * ‖u i - v j‖ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_sub_rev]
      ring
    rw [hsymm, energyDistanceSq_def]
    simp only [← Finset.mul_sum]
    field_simp [hscard, htcard]
    ring

/-- Nonnegativity of empirical squared Energy Distance on `EuclideanSpace ℝ (Fin d)` for nonempty
ensembles `s` and `t`. -/
theorem energyDistanceSq_nonneg {d : ℕ} {ι κ : Type*} {s : Finset ι} {t : Finset κ}
    (hs : s.Nonempty) (ht : t.Nonempty)
    (u : ι → EuclideanSpace ℝ (Fin d)) (v : κ → EuclideanSpace ℝ (Fin d)) :
    0 ≤ energyDistanceSq s t u v := by
  obtain ⟨hc, hquad⟩ := energyDistanceSq_eq_neg_disjSum hs ht u v
  have hnonpos := sum_mul_norm_sub_nonpos (s.disjSum t) (Sum.elim u v)
    (Sum.elim (fun _ ↦ (s.card : ℝ)⁻¹) (fun _ ↦ -(t.card : ℝ)⁻¹)) hc
  rw [hquad] at hnonpos
  linarith

/-- Zero characterization of empirical squared Energy Distance on `EuclideanSpace ℝ (Fin d)`: for
nonempty ensembles `s` and `t`, `Statistics.energyDistanceSq s t u v = 0` holds if and only if
the two ensembles assign identical empirical probability mass to every point. -/
theorem energyDistanceSq_eq_zero_iff {d : ℕ} {ι κ : Type*} {s : Finset ι} {t : Finset κ}
    (hs : s.Nonempty) (ht : t.Nonempty)
    (u : ι → EuclideanSpace ℝ (Fin d)) (v : κ → EuclideanSpace ℝ (Fin d)) :
    energyDistanceSq s t u v = 0 ↔
      ∀ x : EuclideanSpace ℝ (Fin d),
        ((s.filter fun i ↦ u i = x).card : ℝ) / (s.card : ℝ) =
          ((t.filter fun j ↦ v j = x).card : ℝ) / (t.card : ℝ) := by
  classical
  let c : ι ⊕ κ → ℝ := Sum.elim (fun _ ↦ (s.card : ℝ)⁻¹) (fun _ ↦ -(t.card : ℝ)⁻¹)
  obtain ⟨hc, hquad⟩ := energyDistanceSq_eq_neg_disjSum hs ht u v
  have heq : energyDistanceSq s t u v = 0 ↔
      ∑ x ∈ s.disjSum t, ∑ y ∈ s.disjSum t, c x * c y * ‖Sum.elim u v x - Sum.elim u v y‖ = 0 := by
    rw [hquad, neg_eq_zero]
  rw [heq, sum_mul_norm_sub_eq_zero_iff (s.disjSum t) (Sum.elim u v) c hc]
  refine forall_congr' fun x ↦ ?_
  have hfilt : ((s.disjSum t).filter fun z ↦ Sum.elim u v z = x) =
      (s.filter fun i ↦ u i = x).disjSum (t.filter fun j ↦ v j = x) := by
    ext z
    cases z <;> simp
  rw [hfilt, Finset.sum_disjSum]
  simp only [c, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, nsmul_eq_mul, mul_neg,
    ← div_eq_mul_inv, add_neg_eq_zero]

/-- Properness of the finite-ensemble Energy Score on `EuclideanSpace ℝ (Fin d)`: the truthful
empirical ensemble `(t, v)` minimizes the mean Energy Score over `(t, v)`. -/
theorem mean_ensembleEnergyScore_self_le {d : ℕ} {ι κ : Type*} {s : Finset ι} {t : Finset κ}
    (hs : s.Nonempty) (ht : t.Nonempty)
    (u : ι → EuclideanSpace ℝ (Fin d)) (v : κ → EuclideanSpace ℝ (Fin d)) :
    (∑ j ∈ t, ensembleEnergyScore t v (v j)) / (t.card : ℝ) ≤
      (∑ j ∈ t, ensembleEnergyScore s u (v j)) / (t.card : ℝ) := by
  have hexcess := mean_ensembleEnergyScore_sub_self_eq_half_energyDistanceSq s ht u v
  have hnonneg := energyDistanceSq_nonneg hs ht u v
  linarith

/-- Strict properness characterization of the Energy Score on `EuclideanSpace ℝ (Fin d)`:
equality in properness holds if and only if `(s, u)` and `(t, v)` have identical empirical
distributions. -/
theorem mean_ensembleEnergyScore_eq_self_iff {d : ℕ} {ι κ : Type*} {s : Finset ι} {t : Finset κ}
    (hs : s.Nonempty) (ht : t.Nonempty)
    (u : ι → EuclideanSpace ℝ (Fin d)) (v : κ → EuclideanSpace ℝ (Fin d)) :
    (∑ j ∈ t, ensembleEnergyScore s u (v j)) / (t.card : ℝ) =
        (∑ j ∈ t, ensembleEnergyScore t v (v j)) / (t.card : ℝ) ↔
      ∀ x : EuclideanSpace ℝ (Fin d),
        ((s.filter fun i ↦ u i = x).card : ℝ) / (s.card : ℝ) =
          ((t.filter fun j ↦ v j = x).card : ℝ) / (t.card : ℝ) := by
  have hexcess := mean_ensembleEnergyScore_sub_self_eq_half_energyDistanceSq s ht u v
  rw [← energyDistanceSq_eq_zero_iff hs ht u v]
  constructor <;> intro h <;> linarith

/-- Strict properness of the Energy Score on `EuclideanSpace ℝ (Fin d)`: if the empirical
distributions of `(s, u)` and `(t, v)` differ at some point `x`, then `(t, v)` achieves a strictly
lower mean Energy Score than `(s, u)`. -/
theorem mean_ensembleEnergyScore_strict_proper {d : ℕ} {ι κ : Type*} {s : Finset ι} {t : Finset κ}
    (hs : s.Nonempty) (ht : t.Nonempty)
    {u : ι → EuclideanSpace ℝ (Fin d)} {v : κ → EuclideanSpace ℝ (Fin d)}
    (hdiff : ∃ x : EuclideanSpace ℝ (Fin d),
      ((s.filter fun i ↦ u i = x).card : ℝ) / (s.card : ℝ) ≠
        ((t.filter fun j ↦ v j = x).card : ℝ) / (t.card : ℝ)) :
    (∑ j ∈ t, ensembleEnergyScore t v (v j)) / (t.card : ℝ) <
      (∑ j ∈ t, ensembleEnergyScore s u (v j)) / (t.card : ℝ) := by
  refine lt_of_le_of_ne (mean_ensembleEnergyScore_self_le hs ht u v) fun heq ↦ ?_
  obtain ⟨x, hx⟩ := hdiff
  exact hx ((mean_ensembleEnergyScore_eq_self_iff hs ht u v).mp heq.symm x)

end EuclideanStrictProperness

/-! ### Nontrivial Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma norm_euclideanTwo_sub (a₁ b₁ a₂ b₂ : ℝ) :
    ‖WithLp.toLp (2 : ENNReal) ![a₁, b₁] - WithLp.toLp (2 : ENNReal) ![a₂, b₂]‖ =
      Real.sqrt ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Nontrivial witness on `EuclideanSpace ℝ (Fin 2)` demonstrating diversity improvement for
`Statistics.ensembleEnergyScore`: against observation `x = (1, 0)`, the diverse 2-member ensemble
`{(0, 1), (0, -1)}` has strictly lower Energy Score (`√2 - 1 / 2`) than the collapsed mean
forecast `{(0, 0), (0, 0)}` (`1`), while exact concentration `{(1, 0), (1, 0)}` attains `0`. -/
theorem exists_nontrivial_ensembleEnergyScore_diversity_improvement :
    ∃ (uDiv uMean uExact : Fin 2 → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)),
      (uDiv 0 + uDiv 1) = (2 : ℝ) • uMean 0 ∧
      ensembleEnergyScore Finset.univ uExact x = 0 ∧
      ensembleEnergyScore Finset.univ uDiv x = Real.sqrt 2 - 1 / 2 ∧
      ensembleEnergyScore Finset.univ uMean x = 1 ∧
      ensembleEnergyScore Finset.univ uDiv x < ensembleEnergyScore Finset.univ uMean x := by
  let p0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let p1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
  let pm : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let px : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let uDiv : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![p0, p1]
  let uMean : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![pm, pm]
  let uExact : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![px, px]
  have hnorm_x_p0 : ‖px - p0‖ = Real.sqrt 2 := by rw [norm_euclideanTwo_sub]; norm_num
  have hnorm_x_p1 : ‖px - p1‖ = Real.sqrt 2 := by rw [norm_euclideanTwo_sub]; norm_num
  have hnorm_p0_p1 : ‖p0 - p1‖ = 2 := by
    rw [norm_euclideanTwo_sub, show ((0 : ℝ) - 0) ^ 2 + (1 - -1) ^ 2 = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hnorm_p1_p0 : ‖p1 - p0‖ = 2 := by rw [norm_sub_rev, hnorm_p0_p1]
  have hnorm_x_pm : ‖px - pm‖ = 1 := by rw [norm_euclideanTwo_sub]; norm_num
  have hdiv_val : ensembleEnergyScore Finset.univ uDiv px = Real.sqrt 2 - 1 / 2 := by
    rw [ensembleEnergyScore_def, Fin.sum_univ_two]
    simp only [uDiv, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two,
      Finset.card_univ, Fintype.card_fin, sub_self, norm_zero,
      hnorm_x_p0, hnorm_x_p1, hnorm_p0_p1, hnorm_p1_p0]
    ring
  have hmean_val : ensembleEnergyScore Finset.univ uMean px = 1 := by
    rw [ensembleEnergyScore_congr (u₂ := fun _ ↦ pm) (fun i _ ↦ by fin_cases i <;> rfl) px,
      ensembleEnergyScore_const Finset.univ_nonempty pm px, hnorm_x_pm]
  refine ⟨uDiv, uMean, uExact, px, ?_, ?_, hdiv_val, hmean_val, ?_⟩
  · ext i; fin_cases i <;> simp [uDiv, uMean, p0, p1, pm]
  · exact (ensembleEnergyScore_eq_zero_iff Finset.univ_nonempty uExact px).mpr
      fun i _ ↦ by fin_cases i <;> rfl
  · rw [hdiv_val, hmean_val]
    have hsq : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith

/-- Nontrivial witness on `EuclideanSpace ℝ (Fin 2)` separating two distinct empirical ensembles
via strictly positive `Statistics.energyDistanceSq` and strict properness of
`Statistics.ensembleEnergyScore`. -/
theorem exists_nontrivial_energyDistanceSq_pos :
    ∃ u v : Fin 2 → EuclideanSpace ℝ (Fin 2),
      0 < energyDistanceSq Finset.univ Finset.univ u v ∧
      (∑ j : Fin 2, ensembleEnergyScore Finset.univ v (v j)) / (Fintype.card (Fin 2) : ℝ) <
        (∑ j : Fin 2, ensembleEnergyScore Finset.univ u (v j)) / (Fintype.card (Fin 2) : ℝ) := by
  let q0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let q1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let q2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let u : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![q0, q1]
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![q0, q2]
  have hne : q1 ≠ q2 := by
    intro h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    norm_num [q1, q2] at h0
  have hne01 : q0 ≠ q1 := by
    intro h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    norm_num [q0, q1] at h0
  have hdiff :
      ((Finset.univ.filter fun i : Fin 2 ↦ u i = q1).card : ℝ) /
          ((Finset.univ : Finset (Fin 2)).card : ℝ) ≠
        ((Finset.univ.filter fun j : Fin 2 ↦ v j = q1).card : ℝ) /
          ((Finset.univ : Finset (Fin 2)).card : ℝ) := by
    have h1 : (Finset.univ.filter fun i : Fin 2 ↦ u i = q1) = {1} := by
      ext i; fin_cases i <;> simp [u, hne01]
    have h2 : (Finset.univ.filter fun j : Fin 2 ↦ v j = q1) = ∅ := by
      ext j; fin_cases j <;> simp [v, hne01, hne.symm]
    rw [h1, h2]
    norm_num
  have hpos : 0 < energyDistanceSq Finset.univ Finset.univ u v :=
    lt_of_le_of_ne (energyDistanceSq_nonneg Finset.univ_nonempty Finset.univ_nonempty u v)
      fun heq ↦ hdiff ((energyDistanceSq_eq_zero_iff Finset.univ_nonempty Finset.univ_nonempty
        u v).mp heq.symm q1)
  have hstrict := mean_ensembleEnergyScore_strict_proper Finset.univ_nonempty Finset.univ_nonempty
    (u := u) (v := v) ⟨q1, hdiff⟩
  exact ⟨u, v, hpos, by simpa only [Finset.card_univ] using hstrict⟩

end Witnesses

end Statistics
