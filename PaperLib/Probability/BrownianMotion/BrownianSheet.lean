module

public import PaperLib.Probability.EmpiricalProcess.PinnedBridge
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian

import Mathlib.Analysis.Matrix.Order
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.Moments.Covariance.InfiniteMeasure

/-!
# Multi-Parameter Brownian Sheet and Brownian Tents

This module formalizes the $p$-parameter Brownian sheet and multi-parameter Brownian tents on the
unit hypercube `Cube01 p := Fin p → unitInterval` under standard Lean axioms:

1. **Brownian Sheet Covariance Kernel and Canonical Law**:
   `ProbabilityTheory.brownianSheetCov`, symmetry, diagonal formula, vanishing on coordinate-zero
   hyperplanes (`ProbabilityTheory.brownianSheetCov_zero_of_coord_zero`), positive semidefiniteness
   via Schur/Hadamard product induction (`ProbabilityTheory.isCovarianceKernel_brownianSheetCov`),
   canonical Kolmogorov projective-limit law `ProbabilityTheory.brownianSheetLaw`, almost-sure
   boundary pinning (`ProbabilityTheory.ae_eq_zero_of_coord_zero_brownianSheetLaw`), and intrinsic
   characterization `ProbabilityTheory.IsBrownianSheet`.
2. **Multi-Parameter Brownian Tents**:
   partial-bridge covariance kernels `ProbabilityTheory.brownianTentCov H` indexed by coordinate
   subsets `H : Finset (Fin p)`, boundary vanishing on `{t_j ∈ {0, 1} : j ∈ H}`, positive
   semidefiniteness (`ProbabilityTheory.isCovarianceKernel_brownianTentCov`), canonical law
   `ProbabilityTheory.brownianTentLaw`, and characterization `ProbabilityTheory.IsBrownianTent`.
3. **Terminal-Chord Pinning Connection to the Uniform Pinned Bridge**:
   identification of `ProbabilityTheory.pinnedBrownianSheetCov` with
   `pinnedBridgeCov (cubeCdf volume)`
   (`ProbabilityTheory.pinnedBrownianSheetCov_eq_pinnedBridgeCov_volume`) and pathwise realization
   `W t ω - (∏ j, t j) * W 1 ω` from any Brownian sheet.
4. **Non-Vacuity and Negative Benchmarks**:
   `ProbabilityTheory.exists_nontrivial_brownianSheet`,
   `ProbabilityTheory.exists_nontrivial_brownianTent`, and
   `ProbabilityTheory.not_isCovarianceKernel_neg_brownianSheetCov`.

## Main declarations

* `ProbabilityTheory.brownianSheetCov`, `ProbabilityTheory.brownianSheetCov_def`,
  `ProbabilityTheory.brownianSheetCov_symm`, `ProbabilityTheory.brownianSheetCov_diag`,
  `ProbabilityTheory.brownianSheetCov_nonneg`, `ProbabilityTheory.brownianSheetCov_one_right`,
  `ProbabilityTheory.brownianSheetCov_one_left`,
  `ProbabilityTheory.brownianSheetCov_zero_of_coord_zero`,
  `ProbabilityTheory.isCovarianceKernel_brownianSheetCov`.
* `ProbabilityTheory.brownianSheetLaw`, `ProbabilityTheory.brownianSheetLaw_def`,
  `ProbabilityTheory.instIsProbabilityMeasureBrownianSheetLaw`,
  `ProbabilityTheory.isGaussianProcess_eval_brownianSheetLaw`,
  `ProbabilityTheory.integral_eval_brownianSheetLaw`,
  `ProbabilityTheory.covariance_eval_brownianSheetLaw`,
  `ProbabilityTheory.variance_eval_brownianSheetLaw`,
  `ProbabilityTheory.ae_eq_zero_of_coord_zero_brownianSheetLaw`.
* `ProbabilityTheory.IsBrownianSheet`, `ProbabilityTheory.isBrownianSheet_def`,
  `ProbabilityTheory.isBrownianSheet_iff`,
  `ProbabilityTheory.isBrownianSheet_eval_brownianSheetLaw`,
  `ProbabilityTheory.map_eq_brownianSheetLaw_of_isBrownianSheet`.
* `ProbabilityTheory.brownianTentCov`, `ProbabilityTheory.brownianTentCov_def`,
  `ProbabilityTheory.brownianTentCov_symm`, `ProbabilityTheory.brownianTentCov_diag`,
  `ProbabilityTheory.brownianTentCov_nonneg`, `ProbabilityTheory.brownianTentCov_empty`,
  `ProbabilityTheory.brownianTentCov_zero_of_boundary`,
  `ProbabilityTheory.brownianTentCov_zero_of_boundary_right`,
  `ProbabilityTheory.isCovarianceKernel_brownianTentCov`, `ProbabilityTheory.brownianTentLaw`,
  `ProbabilityTheory.brownianTentLaw_def`,
  `ProbabilityTheory.instIsProbabilityMeasureBrownianTentLaw`,
  `ProbabilityTheory.isGaussianProcess_eval_brownianTentLaw`,
  `ProbabilityTheory.integral_eval_brownianTentLaw`,
  `ProbabilityTheory.covariance_eval_brownianTentLaw`,
  `ProbabilityTheory.variance_eval_brownianTentLaw`, `ProbabilityTheory.IsBrownianTent`,
  `ProbabilityTheory.isBrownianTent_def`, `ProbabilityTheory.isBrownianTent_iff`,
  `ProbabilityTheory.isBrownianTent_eval_brownianTentLaw`,
  `ProbabilityTheory.map_eq_brownianTentLaw_of_isBrownianTent`,
  `ProbabilityTheory.ae_eq_zero_of_boundary_brownianTentLaw`.
* `ProbabilityTheory.pinnedBrownianSheetCov`, `ProbabilityTheory.pinnedBrownianSheetCov_def`,
  `ProbabilityTheory.pinnedBrownianSheetCov_eq_pinnedBridgeCov_volume`,
  `ProbabilityTheory.pinnedBrownianSheet`, `ProbabilityTheory.pinnedBrownianSheet_def`,
  `ProbabilityTheory.pinnedBrownianSheet_apply`,
  `ProbabilityTheory.isGaussianProcess_pinnedBrownianSheet`,
  `ProbabilityTheory.integral_pinnedBrownianSheet`,
  `ProbabilityTheory.covariance_pinnedBrownianSheet`,
  `ProbabilityTheory.isGaussianProcess_and_moments_sub_prod_eval_one_of_isBrownianSheet`.
* `ProbabilityTheory.exists_nontrivial_brownianSheet`,
  `ProbabilityTheory.exists_nontrivial_brownianTent`,
  `ProbabilityTheory.not_isCovarianceKernel_neg_brownianSheetCov`.

## References

* A. Cabaña, E. M. Cabaña, *Brownian sheet and uniformity tests on the hypercube*,
  arXiv:2509.06134 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Matrix MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory unitInterval

namespace ProbabilityTheory

/-! ### 1. Private Hadamard-product and zero-variance helpers -/

section Helpers

private lemma isCovarianceKernel_mul {T : Type*} {K₁ K₂ : T → T → ℝ}
    (h₁ : IsCovarianceKernel K₁) (h₂ : IsCovarianceKernel K₂) :
    IsCovarianceKernel (fun s t ↦ K₁ s t * K₂ s t) := fun J ↦ by
  have heq : (Matrix.of fun i j : J ↦ K₁ i.val j.val * K₂ i.val j.val) =
      (Matrix.of fun i j : J ↦ K₁ i.val j.val) ⊙ (Matrix.of fun i j : J ↦ K₂ i.val j.val) := by
    ext; simp
  exact heq ▸ (h₁ J).hadamard (h₂ J)

private lemma ae_eq_zero_of_isGaussianProcess_and_cov_diag_zero
    {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : T → Ω → ℝ}
    (hGP : IsGaussianProcess X P) (hmean : ∀ t, ∫ ω, X t ω ∂P = 0) {t : T}
    (hvar : cov[X t, X t; P] = 0) :
    ∀ᵐ ω ∂P, X t ω = 0 := by
  have : IsProbabilityMeasure P := hGP.isProbabilityMeasure
  have hL2 : MemLp (X t) 2 P := (hGP.hasGaussianLaw_eval t).memLp_two
  have hvar' : Var[X t; P] = 0 := by
    rw [← covariance_self hL2.aemeasurable]; exact hvar
  filter_upwards [ae_eq_integral_of_variance_eq_zero hL2 hvar'] with ω hω
  exact hω.trans (hmean t)

end Helpers

/-! ### 2. Brownian Sheet Covariance Kernel and Canonical Law -/

section BrownianSheet

/-- Covariance kernel $K_{\mathrm{sheet}}(s, t) = \prod_{j=1}^p \min(s_j, t_j)$ of the
$p$-parameter Brownian sheet on `Cube01 p`. -/
def brownianSheetCov (p : ℕ) (s t : Cube01 p) : ℝ :=
  ∏ j : Fin p, min (s j : ℝ) (t j : ℝ)

/-- Definitional unfolding of `brownianSheetCov`. -/
theorem brownianSheetCov_def (p : ℕ) (s t : Cube01 p) :
    brownianSheetCov p s t = ∏ j : Fin p, min (s j : ℝ) (t j : ℝ) := by rfl

/-- Symmetry of the Brownian sheet covariance kernel. -/
theorem brownianSheetCov_symm (p : ℕ) (s t : Cube01 p) :
    brownianSheetCov p s t = brownianSheetCov p t s := by
  simp only [brownianSheetCov_def, min_comm]

/-- Diagonal variance formula `brownianSheetCov p t t = ∏ j, (t j : ℝ)`. -/
theorem brownianSheetCov_diag (p : ℕ) (t : Cube01 p) :
    brownianSheetCov p t t = ∏ j : Fin p, (t j : ℝ) := by
  simp only [brownianSheetCov_def, min_self]

/-- Nonnegativity of `brownianSheetCov` on `Cube01 p`. -/
theorem brownianSheetCov_nonneg (p : ℕ) (s t : Cube01 p) :
    0 ≤ brownianSheetCov p s t := by
  rw [brownianSheetCov_def]
  exact Finset.prod_nonneg fun j _ ↦ le_min (s j).property.1 (t j).property.1

/-- Evaluation of `brownianSheetCov p t 1` at the top corner `(1 : Cube01 p)`. -/
@[simp]
theorem brownianSheetCov_one_right (p : ℕ) (t : Cube01 p) :
    brownianSheetCov p t 1 = ∏ j : Fin p, (t j : ℝ) := by
  simp only [brownianSheetCov_def, Pi.one_apply, Set.Icc.coe_one]
  exact Finset.prod_congr rfl fun j _ ↦ min_eq_left (t j).property.2

/-- Evaluation of `brownianSheetCov p 1 t` at the top corner `(1 : Cube01 p)`. -/
@[simp]
theorem brownianSheetCov_one_left (p : ℕ) (t : Cube01 p) :
    brownianSheetCov p 1 t = ∏ j : Fin p, (t j : ℝ) := by
  rw [brownianSheetCov_symm, brownianSheetCov_one_right]

/-- The Brownian sheet covariance vanishes whenever any coordinate of `s` or `t` is zero. -/
theorem brownianSheetCov_zero_of_coord_zero {p : ℕ} {s t : Cube01 p} {j : Fin p}
    (h : s j = 0 ∨ t j = 0) :
    brownianSheetCov p s t = 0 := by
  rw [brownianSheetCov_def]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  rcases h with hs | ht
  · rw [hs, Set.Icc.coe_zero, min_eq_left (t j).property.1]
  · rw [ht, Set.Icc.coe_zero, min_eq_right (s j).property.1]

/-- **Positive semidefiniteness of the Brownian sheet kernel**: for every `p : ℕ`,
`brownianSheetCov p` is a covariance kernel on `Cube01 p`. -/
theorem isCovarianceKernel_brownianSheetCov (p : ℕ) :
    IsCovarianceKernel (brownianSheetCov p) := by
  have hcoord (j : Fin p) :
      IsCovarianceKernel (fun s t : Cube01 p ↦ min (s j : ℝ) (t j : ℝ)) :=
    isCovarianceKernel_min.comp fun s : Cube01 p ↦ (⟨(s j : ℝ), (s j).property.1⟩ : ℝ≥0)
  have hprod : ∀ S : Finset (Fin p),
      IsCovarianceKernel (fun s t : Cube01 p ↦ ∏ j ∈ S, min (s j : ℝ) (t j : ℝ)) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty =>
        simpa using (isCovarianceKernel_const zero_le_one (T := Cube01 p))
    | @insert a S ha ih =>
        have heq : (fun s t : Cube01 p ↦ ∏ j ∈ insert a S, min (s j : ℝ) (t j : ℝ)) =
            fun s t : Cube01 p ↦
              min (s a : ℝ) (t a : ℝ) * ∏ j ∈ S, min (s j : ℝ) (t j : ℝ) := by
          ext s t; exact Finset.prod_insert ha
        rw [heq]
        exact isCovarianceKernel_mul (hcoord a) ih
  exact hprod Finset.univ

/-- **Canonical $p$-parameter Brownian sheet law** on `Cube01 p → ℝ`, realized as the Kolmogorov
projective limit `gaussianProcessLaw 0 (brownianSheetCov p)`. -/
noncomputable def brownianSheetLaw (p : ℕ) : Measure (Cube01 p → ℝ) :=
  gaussianProcessLaw 0 (brownianSheetCov p) (isCovarianceKernel_brownianSheetCov p)

/-- Definitional unfolding of `brownianSheetLaw`. -/
theorem brownianSheetLaw_def (p : ℕ) :
    brownianSheetLaw p =
      gaussianProcessLaw 0 (brownianSheetCov p) (isCovarianceKernel_brownianSheetCov p) := by rfl

/-- `brownianSheetLaw p` is a probability measure on `Cube01 p → ℝ`. -/
instance instIsProbabilityMeasureBrownianSheetLaw (p : ℕ) :
    IsProbabilityMeasure (brownianSheetLaw p) :=
  instIsProbabilityMeasureGaussianProcessLaw _ _ _

/-- Coordinate evaluation `(t, ω) ↦ ω t` under `brownianSheetLaw p` is a Gaussian process. -/
theorem isGaussianProcess_eval_brownianSheetLaw (p : ℕ) :
    IsGaussianProcess (fun t (ω : Cube01 p → ℝ) ↦ ω t) (brownianSheetLaw p) :=
  isGaussianProcess_eval_gaussianProcessLaw _ _ _

/-- Coordinate expectations vanish under `brownianSheetLaw p`. -/
@[simp]
theorem integral_eval_brownianSheetLaw (p : ℕ) (t : Cube01 p) :
    ∫ ω, ω t ∂brownianSheetLaw p = 0 :=
  integral_eval_gaussianProcessLaw _ _ _ t

/-- Coordinate covariance under `brownianSheetLaw p` equals `brownianSheetCov p s t`. -/
@[simp]
theorem covariance_eval_brownianSheetLaw (p : ℕ) (s t : Cube01 p) :
    cov[fun ω ↦ ω s, fun ω ↦ ω t; brownianSheetLaw p] = brownianSheetCov p s t :=
  covariance_eval_gaussianProcessLaw _ _ _ s t

/-- Coordinate variance under `brownianSheetLaw p` equals `brownianSheetCov p t t`. -/
@[simp]
theorem variance_eval_brownianSheetLaw (p : ℕ) (t : Cube01 p) :
    Var[fun ω ↦ ω t; brownianSheetLaw p] = brownianSheetCov p t t :=
  variance_eval_gaussianProcessLaw _ _ _ t

/-- Almost-sure boundary vanishing: under `brownianSheetLaw p`, `ω t = 0` almost surely whenever
at least one coordinate of `t` is zero. -/
theorem ae_eq_zero_of_coord_zero_brownianSheetLaw {p : ℕ} {t : Cube01 p}
    (ht : ∃ j : Fin p, t j = 0) :
    ∀ᵐ ω ∂brownianSheetLaw p, ω t = 0 := by
  obtain ⟨j, hj⟩ := ht
  refine ae_eq_zero_of_isGaussianProcess_and_cov_diag_zero
    (isGaussianProcess_eval_brownianSheetLaw p) (integral_eval_brownianSheetLaw p) ?_
  rw [covariance_eval_brownianSheetLaw]
  exact brownianSheetCov_zero_of_coord_zero (Or.inl hj)

/-- **Standard $p$-parameter Brownian sheet**: a real-valued stochastic process
`W : Cube01 p → Ω → ℝ` on `(Ω, P)` is a Brownian sheet if it is a centered Gaussian process with
covariance kernel `brownianSheetCov p`. -/
def IsBrownianSheet {Ω : Type*} [MeasurableSpace Ω] (p : ℕ) (W : Cube01 p → Ω → ℝ)
    (P : Measure Ω) : Prop :=
  IsGaussianProcess W P ∧ (∀ t, ∫ ω, W t ω ∂P = 0) ∧
    (∀ s t, cov[W s, W t; P] = brownianSheetCov p s t)

/-- Definitional unfolding of `IsBrownianSheet`. -/
theorem isBrownianSheet_def {Ω : Type*} [MeasurableSpace Ω] (p : ℕ) (W : Cube01 p → Ω → ℝ)
    (P : Measure Ω) :
    IsBrownianSheet p W P =
      (IsGaussianProcess W P ∧ (∀ t, ∫ ω, W t ω ∂P = 0) ∧
        (∀ s t, cov[W s, W t; P] = brownianSheetCov p s t)) := by rfl

/-- Equivalence characterization of `IsBrownianSheet`. -/
@[simp, grind =]
theorem isBrownianSheet_iff {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} {W : Cube01 p → Ω → ℝ}
    {P : Measure Ω} :
    IsBrownianSheet p W P ↔
      IsGaussianProcess W P ∧ (∀ t, ∫ ω, W t ω ∂P = 0) ∧
        (∀ s t, cov[W s, W t; P] = brownianSheetCov p s t) := by exact Iff.rfl

namespace IsBrownianSheet

variable {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} {W : Cube01 p → Ω → ℝ} {P : Measure Ω}

/-- A Brownian sheet is a Gaussian process. -/
theorem isGaussianProcess (hW : IsBrownianSheet p W P) : IsGaussianProcess W P := hW.1

/-- Every evaluation `W t` of a Brownian sheet has mean zero. -/
theorem integral_eval (hW : IsBrownianSheet p W P) (t : Cube01 p) : ∫ ω, W t ω ∂P = 0 :=
  hW.2.1 t

/-- The covariance of `W s` and `W t` under a Brownian sheet equals `brownianSheetCov p s t`. -/
theorem covariance_eval (hW : IsBrownianSheet p W P) (s t : Cube01 p) :
    cov[W s, W t; P] = brownianSheetCov p s t := hW.2.2 s t

/-- The ambient measure of a Brownian sheet is a probability measure. -/
theorem isProbabilityMeasure (hW : IsBrownianSheet p W P) : IsProbabilityMeasure P :=
  hW.isGaussianProcess.isProbabilityMeasure

/-- Any Brownian sheet vanishes almost surely at every point `t` having a zero coordinate. -/
theorem ae_eq_zero_of_coord_zero (hW : IsBrownianSheet p W P) {t : Cube01 p}
    (ht : ∃ j : Fin p, t j = 0) :
    ∀ᵐ ω ∂P, W t ω = 0 := by
  obtain ⟨j, hj⟩ := ht
  refine ae_eq_zero_of_isGaussianProcess_and_cov_diag_zero
    hW.isGaussianProcess hW.integral_eval ?_
  rw [hW.covariance_eval]
  exact brownianSheetCov_zero_of_coord_zero (Or.inl hj)

end IsBrownianSheet

/-- The canonical coordinate process on `(Cube01 p → ℝ, brownianSheetLaw p)` is a Brownian sheet. -/
theorem isBrownianSheet_eval_brownianSheetLaw (p : ℕ) :
    IsBrownianSheet p (fun t (ω : Cube01 p → ℝ) ↦ ω t) (brownianSheetLaw p) :=
  ⟨isGaussianProcess_eval_brownianSheetLaw p, integral_eval_brownianSheetLaw p,
    covariance_eval_brownianSheetLaw p⟩

/-- **Uniqueness of Brownian sheet path-space law**: for any measurable Brownian sheet `W` on
`(Ω, P)`, the induced path-space law `P.map (fun ω t ↦ W t ω)` equals `brownianSheetLaw p`. -/
theorem map_eq_brownianSheetLaw_of_isBrownianSheet {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℕ} {W : Cube01 p → Ω → ℝ}
    (hW_meas : ∀ t, Measurable (W t)) (hW : IsBrownianSheet p W P) :
    P.map (fun ω t ↦ W t ω) = brownianSheetLaw p := by
  obtain ⟨_, hmap⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess
    hW_meas hW.isGaussianProcess (m := 0) hW.integral_eval hW.covariance_eval
  exact hmap

end BrownianSheet

/-! ### 3. Multi-Parameter Brownian Tents -/

section BrownianTent

/-- Covariance kernel $K_{\mathrm{tent}, H}(s, t) = \prod_{j \in H} (\min(s_j, t_j) - s_j t_j)$
of the multi-parameter Brownian tent indexed by `H : Finset (Fin p)` on `Cube01 p`. -/
def brownianTentCov {p : ℕ} (H : Finset (Fin p)) (s t : Cube01 p) : ℝ :=
  ∏ j ∈ H, (min (s j : ℝ) (t j : ℝ) - (s j : ℝ) * (t j : ℝ))

/-- Definitional unfolding of `brownianTentCov`. -/
theorem brownianTentCov_def {p : ℕ} (H : Finset (Fin p)) (s t : Cube01 p) :
    brownianTentCov H s t =
      ∏ j ∈ H, (min (s j : ℝ) (t j : ℝ) - (s j : ℝ) * (t j : ℝ)) := by rfl

/-- Symmetry of the Brownian tent covariance kernel. -/
theorem brownianTentCov_symm {p : ℕ} (H : Finset (Fin p)) (s t : Cube01 p) :
    brownianTentCov H s t = brownianTentCov H t s := by
  simp only [brownianTentCov_def, min_comm, mul_comm]

/-- Diagonal variance formula `brownianTentCov H t t = ∏ j ∈ H, t j * (1 - t j)`. -/
theorem brownianTentCov_diag {p : ℕ} (H : Finset (Fin p)) (t : Cube01 p) :
    brownianTentCov H t t = ∏ j ∈ H, ((t j : ℝ) * (1 - (t j : ℝ))) := by
  simp only [brownianTentCov_def, min_self]
  exact Finset.prod_congr rfl fun j _ ↦ by ring

/-- Nonnegativity of `brownianTentCov H` on `Cube01 p`. -/
theorem brownianTentCov_nonneg {p : ℕ} (H : Finset (Fin p)) (s t : Cube01 p) :
    0 ≤ brownianTentCov H s t := by
  rw [brownianTentCov_def]
  refine Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr ?_
  rcases le_total (s j : ℝ) (t j : ℝ) with hst | hts
  · rw [min_eq_left hst]
    exact mul_le_of_le_one_right (s j).property.1 (t j).property.2
  · rw [min_eq_right hts]
    exact mul_le_of_le_one_left (t j).property.1 (s j).property.2

/-- On `H = ∅`, `brownianTentCov ∅ s t` reduces to the constant unit kernel `1`. -/
@[simp]
theorem brownianTentCov_empty {p : ℕ} (s t : Cube01 p) :
    brownianTentCov (∅ : Finset (Fin p)) s t = 1 := by
  simp [brownianTentCov_def]

/-- Boundary vanishing: `brownianTentCov H s t = 0` whenever `s j ∈ {0, 1}` for some `j ∈ H`. -/
theorem brownianTentCov_zero_of_boundary {p : ℕ} {H : Finset (Fin p)} {s t : Cube01 p}
    (hb : ∃ j ∈ H, s j = 0 ∨ s j = 1) :
    brownianTentCov H s t = 0 := by
  obtain ⟨j, hjH, hbj⟩ := hb
  rw [brownianTentCov_def]
  refine Finset.prod_eq_zero hjH ?_
  rcases hbj with h0 | h1
  · rw [h0, Set.Icc.coe_zero, min_eq_left (t j).property.1, zero_mul, sub_self]
  · rw [h1, Set.Icc.coe_one, min_eq_right (t j).property.2, one_mul, sub_self]

/-- Right-argument boundary vanishing: `brownianTentCov H s t = 0` whenever `t j ∈ {0, 1}` for some
`j ∈ H`. -/
theorem brownianTentCov_zero_of_boundary_right {p : ℕ} {H : Finset (Fin p)} {s t : Cube01 p}
    (hb : ∃ j ∈ H, t j = 0 ∨ t j = 1) :
    brownianTentCov H s t = 0 := by
  rw [brownianTentCov_symm]
  exact brownianTentCov_zero_of_boundary hb

/-- **Positive semidefiniteness of the Brownian tent kernel**: for every `p : ℕ` and
`H : Finset (Fin p)`, `brownianTentCov H` is a covariance kernel on `Cube01 p`. -/
theorem isCovarianceKernel_brownianTentCov {p : ℕ} (H : Finset (Fin p)) :
    IsCovarianceKernel (brownianTentCov H) := by
  have h1d (j : Fin p) :
      IsCovarianceKernel
        (fun s t : Cube01 p ↦ min (s j : ℝ) (t j : ℝ) - (s j : ℝ) * (t j : ℝ)) := by
    have hpb := (isCovarianceKernel_pinnedBridgeCov (volume : Measure (Cube01 1))).comp
      (fun s : Cube01 p ↦ (fun _ : Fin 1 ↦ s j))
    have heq : (fun s t : Cube01 p ↦
        pinnedBridgeCov (cubeCdf (volume : Measure (Cube01 1)))
          (fun _ : Fin 1 ↦ s j) (fun _ : Fin 1 ↦ t j)) =
        fun s t : Cube01 p ↦ min (s j : ℝ) (t j : ℝ) - (s j : ℝ) * (t j : ℝ) := by
      ext s t
      rw [pinnedBridgeCov_def, cubeCdf_volume, cubeCdf_volume, cubeCdf_volume]
      simp [Pi.inf_apply]
    exact heq ▸ hpb
  classical
  induction H using Finset.induction_on with
  | empty =>
      have heq : brownianTentCov (∅ : Finset (Fin p)) = fun _ _ : Cube01 p ↦ (1 : ℝ) := by
        ext s t; exact brownianTentCov_empty s t
      rw [heq]
      exact isCovarianceKernel_const zero_le_one
  | @insert a H ha ih =>
      have heq : brownianTentCov (insert a H) =
          fun s t : Cube01 p ↦
            (min (s a : ℝ) (t a : ℝ) - (s a : ℝ) * (t a : ℝ)) * brownianTentCov H s t := by
        ext s t; simp only [brownianTentCov_def, Finset.prod_insert ha]
      rw [heq]
      exact isCovarianceKernel_mul (h1d a) ih

/-- **Canonical multi-parameter Brownian tent law** indexed by `H : Finset (Fin p)` on
`Cube01 p → ℝ`, realized as `gaussianProcessLaw 0 (brownianTentCov H)`. -/
noncomputable def brownianTentLaw {p : ℕ} (H : Finset (Fin p)) : Measure (Cube01 p → ℝ) :=
  gaussianProcessLaw 0 (brownianTentCov H) (isCovarianceKernel_brownianTentCov H)

/-- Definitional unfolding of `brownianTentLaw`. -/
theorem brownianTentLaw_def {p : ℕ} (H : Finset (Fin p)) :
    brownianTentLaw H =
      gaussianProcessLaw 0 (brownianTentCov H) (isCovarianceKernel_brownianTentCov H) := by rfl

/-- `brownianTentLaw H` is a probability measure on `Cube01 p → ℝ`. -/
instance instIsProbabilityMeasureBrownianTentLaw {p : ℕ} (H : Finset (Fin p)) :
    IsProbabilityMeasure (brownianTentLaw H) :=
  instIsProbabilityMeasureGaussianProcessLaw _ _ _

/-- Coordinate evaluation `(t, ω) ↦ ω t` under `brownianTentLaw H` is a Gaussian process. -/
theorem isGaussianProcess_eval_brownianTentLaw {p : ℕ} (H : Finset (Fin p)) :
    IsGaussianProcess (fun t (ω : Cube01 p → ℝ) ↦ ω t) (brownianTentLaw H) :=
  isGaussianProcess_eval_gaussianProcessLaw _ _ _

/-- Coordinate expectations vanish under `brownianTentLaw H`. -/
@[simp]
theorem integral_eval_brownianTentLaw {p : ℕ} (H : Finset (Fin p)) (t : Cube01 p) :
    ∫ ω, ω t ∂brownianTentLaw H = 0 :=
  integral_eval_gaussianProcessLaw _ _ _ t

/-- Coordinate covariance under `brownianTentLaw H` equals `brownianTentCov H s t`. -/
@[simp]
theorem covariance_eval_brownianTentLaw {p : ℕ} (H : Finset (Fin p)) (s t : Cube01 p) :
    cov[fun ω ↦ ω s, fun ω ↦ ω t; brownianTentLaw H] = brownianTentCov H s t :=
  covariance_eval_gaussianProcessLaw _ _ _ s t

/-- Coordinate variance under `brownianTentLaw H` equals `brownianTentCov H t t`. -/
@[simp]
theorem variance_eval_brownianTentLaw {p : ℕ} (H : Finset (Fin p)) (t : Cube01 p) :
    Var[fun ω ↦ ω t; brownianTentLaw H] = brownianTentCov H t t :=
  variance_eval_gaussianProcessLaw _ _ _ t

/-- Almost-sure boundary pinning: under `brownianTentLaw H`, `ω t = 0` almost surely whenever
`t j ∈ {0, 1}` for at least one `j ∈ H`. -/
theorem ae_eq_zero_of_boundary_brownianTentLaw {p : ℕ} {H : Finset (Fin p)} {t : Cube01 p}
    (hb : ∃ j ∈ H, t j = 0 ∨ t j = 1) :
    ∀ᵐ ω ∂brownianTentLaw H, ω t = 0 := by
  refine ae_eq_zero_of_isGaussianProcess_and_cov_diag_zero
    (isGaussianProcess_eval_brownianTentLaw H) (integral_eval_brownianTentLaw H) ?_
  rw [covariance_eval_brownianTentLaw]
  exact brownianTentCov_zero_of_boundary hb

/-- **Multi-parameter Brownian tent**: a real-valued stochastic process `W : Cube01 p → Ω → ℝ`
on `(Ω, P)` is an `H`-Brownian tent if it is a centered Gaussian process with covariance kernel
`brownianTentCov H`. -/
def IsBrownianTent {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (H : Finset (Fin p))
    (W : Cube01 p → Ω → ℝ) (P : Measure Ω) : Prop :=
  IsGaussianProcess W P ∧ (∀ t, ∫ ω, W t ω ∂P = 0) ∧
    (∀ s t, cov[W s, W t; P] = brownianTentCov H s t)

/-- Definitional unfolding of `IsBrownianTent`. -/
theorem isBrownianTent_def {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (H : Finset (Fin p))
    (W : Cube01 p → Ω → ℝ) (P : Measure Ω) :
    IsBrownianTent H W P =
      (IsGaussianProcess W P ∧ (∀ t, ∫ ω, W t ω ∂P = 0) ∧
        (∀ s t, cov[W s, W t; P] = brownianTentCov H s t)) := by rfl

/-- Equivalence characterization of `IsBrownianTent`. -/
@[simp, grind =]
theorem isBrownianTent_iff {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} {H : Finset (Fin p)}
    {W : Cube01 p → Ω → ℝ} {P : Measure Ω} :
    IsBrownianTent H W P ↔
      IsGaussianProcess W P ∧ (∀ t, ∫ ω, W t ω ∂P = 0) ∧
        (∀ s t, cov[W s, W t; P] = brownianTentCov H s t) := by exact Iff.rfl

namespace IsBrownianTent

variable {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} {H : Finset (Fin p)}
  {W : Cube01 p → Ω → ℝ} {P : Measure Ω}

/-- An `H`-Brownian tent is a Gaussian process. -/
theorem isGaussianProcess (hW : IsBrownianTent H W P) : IsGaussianProcess W P := hW.1

/-- Every evaluation `W t` of an `H`-Brownian tent has mean zero. -/
theorem integral_eval (hW : IsBrownianTent H W P) (t : Cube01 p) : ∫ ω, W t ω ∂P = 0 :=
  hW.2.1 t

/-- The covariance of `W s` and `W t` under an `H`-Brownian tent equals `brownianTentCov H s t`. -/
theorem covariance_eval (hW : IsBrownianTent H W P) (s t : Cube01 p) :
    cov[W s, W t; P] = brownianTentCov H s t := hW.2.2 s t

/-- The ambient measure of an `H`-Brownian tent is a probability measure. -/
theorem isProbabilityMeasure (hW : IsBrownianTent H W P) : IsProbabilityMeasure P :=
  hW.isGaussianProcess.isProbabilityMeasure

/-- Any `H`-Brownian tent vanishes almost surely at every point `t` with `t j ∈ {0, 1}` for some
`j ∈ H`. -/
theorem ae_eq_zero_of_boundary (hW : IsBrownianTent H W P) {t : Cube01 p}
    (hb : ∃ j ∈ H, t j = 0 ∨ t j = 1) :
    ∀ᵐ ω ∂P, W t ω = 0 := by
  refine ae_eq_zero_of_isGaussianProcess_and_cov_diag_zero
    hW.isGaussianProcess hW.integral_eval ?_
  rw [hW.covariance_eval]
  exact brownianTentCov_zero_of_boundary hb

end IsBrownianTent

/-- The canonical coordinate process on `(Cube01 p → ℝ, brownianTentLaw H)` is an `H`-Brownian tent.
-/
theorem isBrownianTent_eval_brownianTentLaw {p : ℕ} (H : Finset (Fin p)) :
    IsBrownianTent H (fun t (ω : Cube01 p → ℝ) ↦ ω t) (brownianTentLaw H) :=
  ⟨isGaussianProcess_eval_brownianTentLaw H, integral_eval_brownianTentLaw H,
    covariance_eval_brownianTentLaw H⟩

/-- **Uniqueness of Brownian tent path-space law**: for any measurable `H`-Brownian tent `W` on
`(Ω, P)`, the induced path-space law `P.map (fun ω t ↦ W t ω)` equals `brownianTentLaw H`. -/
theorem map_eq_brownianTentLaw_of_isBrownianTent {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℕ} {H : Finset (Fin p)} {W : Cube01 p → Ω → ℝ}
    (hW_meas : ∀ t, Measurable (W t)) (hW : IsBrownianTent H W P) :
    P.map (fun ω t ↦ W t ω) = brownianTentLaw H := by
  obtain ⟨_, hmap⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess
    hW_meas hW.isGaussianProcess (m := 0) hW.integral_eval hW.covariance_eval
  exact hmap

end BrownianTent

/-! ### 4. Terminal-Chord Pinning Connection to `pinnedBridgeCov (cubeCdf volume)` -/

section PinnedBrownianSheet

/-- Covariance kernel
$K_{\mathrm{pin}}(s, t) = \prod_{j=1}^p \min(s_j, t_j) - \prod_{j=1}^p s_j \prod_{j=1}^p t_j$
of the terminal-chord pinned Brownian sheet on `Cube01 p`. -/
def pinnedBrownianSheetCov (p : ℕ) (s t : Cube01 p) : ℝ :=
  brownianSheetCov p s t - (∏ j : Fin p, (s j : ℝ)) * (∏ j : Fin p, (t j : ℝ))

/-- Definitional unfolding of `pinnedBrownianSheetCov`. -/
theorem pinnedBrownianSheetCov_def (p : ℕ) (s t : Cube01 p) :
    pinnedBrownianSheetCov p s t =
      brownianSheetCov p s t - (∏ j : Fin p, (s j : ℝ)) * (∏ j : Fin p, (t j : ℝ)) := by rfl

/-- Exact identification of `pinnedBrownianSheetCov p` with the uniform-measure pinned bridge
covariance kernel `pinnedBridgeCov (cubeCdf (volume : Measure (Cube01 p)))`. -/
theorem pinnedBrownianSheetCov_eq_pinnedBridgeCov_volume (p : ℕ) (s t : Cube01 p) :
    pinnedBrownianSheetCov p s t =
      pinnedBridgeCov (cubeCdf (volume : Measure (Cube01 p))) s t := by
  rw [pinnedBrownianSheetCov_def, brownianSheetCov_def, pinnedBridgeCov_def,
    cubeCdf_volume, cubeCdf_volume, cubeCdf_volume]
  rfl

/-- Pathwise terminal-chord pinned Brownian sheet `W t ω - (∏ j, t j) * W 1 ω` associated with a
process `W : Cube01 p → Ω → ℝ`. -/
def pinnedBrownianSheet {Ω : Type*} (p : ℕ) (W : Cube01 p → Ω → ℝ)
    (t : Cube01 p) (ω : Ω) : ℝ :=
  W t ω - (∏ j : Fin p, (t j : ℝ)) * W 1 ω

/-- Definitional unfolding of `pinnedBrownianSheet`. -/
theorem pinnedBrownianSheet_def {Ω : Type*} (p : ℕ) (W : Cube01 p → Ω → ℝ)
    (t : Cube01 p) (ω : Ω) :
    pinnedBrownianSheet p W t ω = W t ω - (∏ j : Fin p, (t j : ℝ)) * W 1 ω := by rfl

/-- Pointwise evaluation of `pinnedBrownianSheet`. -/
@[simp]
theorem pinnedBrownianSheet_apply {Ω : Type*} (p : ℕ) (W : Cube01 p → Ω → ℝ)
    (t : Cube01 p) (ω : Ω) :
    pinnedBrownianSheet p W t ω = W t ω - (∏ j : Fin p, (t j : ℝ)) * W 1 ω := by rfl

/-- Under `IsBrownianSheet p W P`, `pinnedBrownianSheet p W` is a Gaussian process on `Cube01 p`. -/
theorem isGaussianProcess_pinnedBrownianSheet {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℕ} {W : Cube01 p → Ω → ℝ} (hW : IsBrownianSheet p W P) :
    IsGaussianProcess (pinnedBrownianSheet p W) P := by
  apply hW.isGaussianProcess.of_isGaussianProcess
  intro t
  classical
  exact ⟨{t, 1},
    { toFun x := x ⟨t, by simp⟩ - (∏ j : Fin p, (t j : ℝ)) * x ⟨1, by simp⟩
      map_add' x y := by simp; ring
      map_smul' c x := by simp; ring },
    fun ω ↦ rfl⟩

/-- Every evaluation of `pinnedBrownianSheet p W` under `IsBrownianSheet p W P` has mean zero. -/
theorem integral_pinnedBrownianSheet {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℕ} {W : Cube01 p → Ω → ℝ} (hW : IsBrownianSheet p W P)
    (t : Cube01 p) :
    ∫ ω, pinnedBrownianSheet p W t ω ∂P = 0 := by
  have hfun : pinnedBrownianSheet p W t = fun ω ↦ W t ω - (∏ j : Fin p, (t j : ℝ)) * W 1 ω := rfl
  rw [hfun, integral_sub (hW.isGaussianProcess.hasGaussianLaw_eval t).integrable
      ((hW.isGaussianProcess.hasGaussianLaw_eval 1).integrable.const_mul _),
    integral_const_mul, hW.integral_eval, hW.integral_eval]
  ring

/-- Covariance of `pinnedBrownianSheet p W` equals `pinnedBridgeCov (cubeCdf volume)`. -/
theorem covariance_pinnedBrownianSheet {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℕ} {W : Cube01 p → Ω → ℝ} (hW : IsBrownianSheet p W P)
    (s t : Cube01 p) :
    cov[pinnedBrownianSheet p W s, pinnedBrownianSheet p W t; P] =
      pinnedBridgeCov (cubeCdf (volume : Measure (Cube01 p))) s t := by
  have := hW.isProbabilityMeasure
  let cs : ℝ := ∏ j : Fin p, (s j : ℝ)
  let ct : ℝ := ∏ j : Fin p, (t j : ℝ)
  have hL2 (u : Cube01 p) : MemLp (W u) 2 P :=
    (hW.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  have hcs : MemLp (fun ω ↦ cs * W 1 ω) 2 P := (hL2 1).const_mul cs
  have hct : MemLp (fun ω ↦ ct * W 1 ω) 2 P := (hL2 1).const_mul ct
  have hs_eq : pinnedBrownianSheet p W s = fun ω ↦ W s ω - cs * W 1 ω := rfl
  have ht_eq : pinnedBrownianSheet p W t = fun ω ↦ W t ω - ct * W 1 ω := rfl
  rw [hs_eq, ht_eq,
    covariance_fun_sub_left (Z := fun ω ↦ W t ω - ct * W 1 ω) (hL2 s) hcs ((hL2 t).sub hct),
    covariance_fun_sub_right (hL2 s) (hL2 t) hct,
    covariance_fun_sub_right hcs (hL2 t) hct,
    covariance_const_mul_right, covariance_const_mul_left,
    covariance_const_mul_left, covariance_const_mul_right,
    hW.covariance_eval, hW.covariance_eval, hW.covariance_eval, hW.covariance_eval,
    brownianSheetCov_one_right, brownianSheetCov_one_left, brownianSheetCov_one_right]
  have h1 : ∏ _j : Fin p, ((1 : Cube01 p) _j : ℝ) = 1 := by simp
  rw [h1, ← pinnedBrownianSheetCov_eq_pinnedBridgeCov_volume, pinnedBrownianSheetCov_def]
  dsimp only [cs, ct]
  ring

/-- **Terminal-chord pinning of a Brownian sheet**: for any Brownian sheet `W` on `(Ω, P)`, the
pinned process `fun t ω ↦ W t ω - (∏ j : Fin p, (t j : ℝ)) * W 1 ω` is a centered Gaussian process
with covariance `pinnedBridgeCov (cubeCdf (volume : Measure (Cube01 p)))`. -/
theorem isGaussianProcess_and_moments_sub_prod_eval_one_of_isBrownianSheet
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {W : Cube01 p → Ω → ℝ} (hW : IsBrownianSheet p W P) :
    IsGaussianProcess (fun t ω ↦ W t ω - (∏ j : Fin p, (t j : ℝ)) * W 1 ω) P ∧
    (∀ t : Cube01 p, ∫ ω, (W t ω - (∏ j : Fin p, (t j : ℝ)) * W 1 ω) ∂P = 0) ∧
    (∀ s t : Cube01 p,
      cov[fun ω ↦ W s ω - (∏ j : Fin p, (s j : ℝ)) * W 1 ω,
        fun ω ↦ W t ω - (∏ j : Fin p, (t j : ℝ)) * W 1 ω; P] =
        pinnedBridgeCov (cubeCdf (volume : Measure (Cube01 p))) s t) :=
  ⟨isGaussianProcess_pinnedBrownianSheet hW, integral_pinnedBrownianSheet hW,
    covariance_pinnedBrownianSheet hW⟩

end PinnedBrownianSheet

/-! ### 5. Non-Vacuity and Negative Covariance-Kernel Benchmarks -/

section Benchmarks

/-- Unconditional `[Nontrivial]` existence witness for a $p$-parameter Brownian sheet, realized
canonically on `(Cube01 p → ℝ, brownianSheetLaw p)` with unit variance at `t = 1`. -/
theorem exists_nontrivial_brownianSheet (p : ℕ) :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (W : Cube01 p → Ω → ℝ),
      (∀ t, Measurable (W t)) ∧ IsBrownianSheet p W P ∧ Var[W 1; P] = 1 := by
  refine ⟨Cube01 p → ℝ, inferInstance, inferInstance, brownianSheetLaw p, inferInstance,
    fun t ω ↦ ω t, fun t ↦ measurable_pi_apply t, isBrownianSheet_eval_brownianSheetLaw p, ?_⟩
  rw [variance_eval_brownianSheetLaw, brownianSheetCov_one_right]
  simp

/-- Unconditional `[Nontrivial]` existence witness for an `H`-Brownian tent, realized canonically
on `(Cube01 p → ℝ, brownianTentLaw H)`. -/
theorem exists_nontrivial_brownianTent {p : ℕ} (H : Finset (Fin p)) :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (W : Cube01 p → Ω → ℝ),
      (∀ t, Measurable (W t)) ∧ IsBrownianTent H W P :=
  ⟨Cube01 p → ℝ, inferInstance, inferInstance, brownianTentLaw H, inferInstance,
    fun t ω ↦ ω t, fun t ↦ measurable_pi_apply t, isBrownianTent_eval_brownianTentLaw H⟩

/-- Negative benchmark: the negated Brownian sheet kernel `-brownianSheetCov p` has diagonal `-1`
at `t = 1` and therefore fails `IsCovarianceKernel` for every `p : ℕ`. -/
theorem not_isCovarianceKernel_neg_brownianSheetCov (p : ℕ) :
    ¬ IsCovarianceKernel (fun s t : Cube01 p ↦ -brownianSheetCov p s t) := fun h ↦ by
  have hdiag := h.diag_nonneg 1
  rw [brownianSheetCov_one_right] at hdiag
  simp only [Pi.one_apply, Set.Icc.coe_one, Finset.prod_const_one,
    Left.nonneg_neg_iff] at hdiag
  linarith

end Benchmarks

end ProbabilityTheory
