module

public import PaperLib.Analysis.Matrix.LogDetDivergence.Basic
public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.Probability.MonteCarlo.Ergodicity
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import PaperLib.Probability.Coupling.MaximalCoupling
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Covariance-Adapted Gaussian Random-Walk Metropolis–Hastings Kernels

This module develops total-variation Lipschitz stability and uniform small-set Doeblin
minorization for covariance-adapted Gaussian random-walk Metropolis–Hastings (RWMH) kernels on
`EuclideanSpace ℝ ι`, following Vihola (2011).

## Main declarations

1. **Covariance-adapted Gaussian RWMH kernel**: `ProbabilityTheory.covGaussianRWStepPDF`,
   `ProbabilityTheory.covGaussianRWMHKernel`, Markov, reversibility, stationarity, and support
   preservation (`ProbabilityTheory.covGaussianRWMHKernel_apply_support_compl`,
   `ProbabilityTheory.covGaussianRWMHKernel_comp_apply_compl_eq_zero`).
2. **TV contraction for accept–reject and symmetric MH kernels**:
   `ProbabilityTheory.tvDist_acceptRejectKernel_le` and
   `ProbabilityTheory.tvDist_mhKernel_le_proposal_of_symm`.
3. **Exact Gaussian KL divergence**: `ProbabilityTheory.klDiv_multivariateGaussian_zero`.
4. **TV-Lipschitz bound (Vihola Proposition 26(i))**:
   `ProbabilityTheory.tvDist_multivariateGaussian_zero_le_frobenius` and
   `ProbabilityTheory.tvDist_covGaussianRWMHKernel_le_frobenius`.
5. **Uniform small-set Doeblin minorization (Vihola Theorem 7)**:
   `ProbabilityTheory.isSmallSetDoeblinMinorized_covGaussianRWMHKernel`.
6. **Non-vacuity and sharpness witnesses**:
   `ProbabilityTheory.exists_covGaussianRWMHKernel_doeblin_witness` and
   `ProbabilityTheory.exists_tvDist_covGaussian_unbounded_without_lower_bound`.

## References

* Isambi S. Mbalawata, Simo Särkkä, Matti Vihola, Heikki Haario, *Adaptive Metropolis Algorithm
  Using Variational Bayesian Adaptive Kalman Filter*, arXiv:1308.5875 (2013) (source licensed
  under CC BY 3.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace MatrixOrder Matrix

namespace ProbabilityTheory

/-! ### 1. Covariance-Adapted Gaussian RWMH Kernel -/

section CovGaussianRWMH

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real-valued proposal transition density of the covariance-adapted Gaussian random-walk
with covariance matrix `S` from state `x` to candidate `y` on `EuclideanSpace ℝ ι`. -/
def covGaussianRWStepPDF (S : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal x S y

/-- Definitional unfolding of `ProbabilityTheory.covGaussianRWStepPDF`. -/
theorem covGaussianRWStepPDF_def (S : Matrix ι ι ℝ) :
    covGaussianRWStepPDF S = fun x y ↦ TauCeti.Probability.multivariateGaussianPDFReal x S y := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.covGaussianRWStepPDF`. -/
@[simp]
theorem covGaussianRWStepPDF_apply (S : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    covGaussianRWStepPDF S x y = TauCeti.Probability.multivariateGaussianPDFReal x S y := by
  rfl

/-- `ProbabilityTheory.covGaussianRWStepPDF` is nonnegative everywhere. -/
theorem covGaussianRWStepPDF_nonneg (S : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    0 ≤ covGaussianRWStepPDF S x y :=
  TauCeti.Probability.multivariateGaussianPDFReal_nonneg x S y

/-- When `S` is positive definite, `ProbabilityTheory.covGaussianRWStepPDF` is strictly positive
everywhere. -/
theorem covGaussianRWStepPDF_pos {S : Matrix ι ι ℝ} (hS : S.PosDef) (x y : EuclideanSpace ℝ ι) :
    0 < covGaussianRWStepPDF S x y :=
  TauCeti.Probability.multivariateGaussianPDFReal_pos hS.det_pos x y

/-- `ProbabilityTheory.covGaussianRWStepPDF` is symmetric in `x` and `y`. -/
theorem covGaussianRWStepPDF_symm (S : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    covGaussianRWStepPDF S x y = covGaussianRWStepPDF S y x := by
  simp only [covGaussianRWStepPDF_apply, TauCeti.Probability.multivariateGaussianPDFReal_def]
  rw [show y - x = -(x - y) by abel, map_neg, inner_neg_left, inner_neg_right, neg_neg]

/-- Joint measurability of `ProbabilityTheory.covGaussianRWStepPDF`. -/
theorem measurable_uncurry_covGaussianRWStepPDF (S : Matrix ι ι ℝ) :
    Measurable (Function.uncurry (covGaussianRWStepPDF S)) := by
  have hfun : Function.uncurry (covGaussianRWStepPDF S) =
      fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪p.2 - p.1, S⁻¹.toEuclideanLin (p.2 - p.1)⟫ / 2) := by
    ext ⟨a, b⟩
    simp only [Function.uncurry_apply_pair, covGaussianRWStepPDF_apply,
      TauCeti.Probability.multivariateGaussianPDFReal_def]
  rw [hfun]
  have hlin : Continuous (fun z : EuclideanSpace ℝ ι ↦ S⁻¹.toEuclideanLin z) :=
    LinearMap.continuous_of_finiteDimensional _
  exact Continuous.measurable (by fun_prop)

/-- When `S` is positive definite, the `ENNReal.ofReal`-lifted Gaussian random-walk proposal
density integrates to `1` against Lebesgue measure from every starting point. -/
theorem lintegral_covGaussianRWStepPDF_eq_one {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (x : EuclideanSpace ℝ ι) :
    ∫⁻ y, ENNReal.ofReal (covGaussianRWStepPDF S x y) ∂volume = 1 := by
  have hmeas : (fun y ↦ ENNReal.ofReal (covGaussianRWStepPDF S x y)) =
      TauCeti.Probability.multivariateGaussianPDF x S := by
    ext y; simp [TauCeti.Probability.multivariateGaussianPDF_def]
  rw [hmeas, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← TauCeti.Probability.multivariateGaussian_eq_withDensity hS x, measure_univ]

/-- The **covariance-adapted Gaussian RWMH transition kernel** on `EuclideanSpace ℝ ι` for an
unnormalized real target density `πHat` and proposal covariance `S`. -/
def covGaussianRWMHKernel (πHat : EuclideanSpace ℝ ι → ℝ) (S : Matrix ι ι ℝ) :
    Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
  mhKernel volume (fun x ↦ ENNReal.ofReal (πHat x))
    (fun x y ↦ ENNReal.ofReal (covGaussianRWStepPDF S x y))

/-- Definitional unfolding of `ProbabilityTheory.covGaussianRWMHKernel`. -/
theorem covGaussianRWMHKernel_def (πHat : EuclideanSpace ℝ ι → ℝ) (S : Matrix ι ι ℝ) :
    covGaussianRWMHKernel πHat S =
      mhKernel volume (fun x ↦ ENNReal.ofReal (πHat x))
        (fun x y ↦ ENNReal.ofReal (covGaussianRWStepPDF S x y)) := by
  rfl

/-- When `πHat` is measurable and `S` is positive definite, `covGaussianRWMHKernel` is a Markov
kernel. -/
theorem isMarkovKernel_covGaussianRWMHKernel {πHat : EuclideanSpace ℝ ι → ℝ}
    {S : Matrix ι ι ℝ} (hπ : Measurable πHat) (hS : S.PosDef) :
    IsMarkovKernel (covGaussianRWMHKernel πHat S) :=
  isMarkovKernel_mhKernel volume hπ.ennreal_ofReal
    (measurable_uncurry_covGaussianRWStepPDF S).ennreal_ofReal
    (lintegral_covGaussianRWStepPDF_eq_one hS)

/-- `covGaussianRWMHKernel` is reversible wrt the normalized target density measure. -/
theorem isReversible_covGaussianRWMHKernel {πHat : EuclideanSpace ℝ ι → ℝ}
    {S : Matrix ι ι ℝ} (hπ : Measurable πHat) :
    (covGaussianRWMHKernel πHat S).IsReversible
      (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (πHat x))) :=
  isReversible_mhKernel_normalizedDensityMeasure volume hπ.ennreal_ofReal
    (measurable_uncurry_covGaussianRWStepPDF S).ennreal_ofReal
    (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ _ ↦ ENNReal.ofReal_ne_top)

/-- The normalized target density measure is invariant under `covGaussianRWMHKernel`. -/
theorem invariant_covGaussianRWMHKernel {πHat : EuclideanSpace ℝ ι → ℝ}
    {S : Matrix ι ι ℝ} (hπ : Measurable πHat) (hS : S.PosDef) :
    (covGaussianRWMHKernel πHat S).Invariant
      (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (πHat x))) :=
  invariant_mhKernel_normalizedDensityMeasure volume hπ.ennreal_ofReal
    (measurable_uncurry_covGaussianRWStepPDF S).ennreal_ofReal
    (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ _ ↦ ENNReal.ofReal_ne_top)
    (lintegral_covGaussianRWStepPDF_eq_one hS)

/-- Starting inside `{z | 0 < πHat z}`, one step of `covGaussianRWMHKernel` places zero mass on
its complement. -/
theorem covGaussianRWMHKernel_apply_support_compl {πHat : EuclideanSpace ℝ ι → ℝ}
    {S : Matrix ι ι ℝ} (hπ : Measurable πHat) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ {z | 0 < πHat z}) :
    covGaussianRWMHKernel πHat S x {z | 0 < πHat z}ᶜ = 0 := by
  let p : EuclideanSpace ℝ ι → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (πHat z)
  let q : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ≥0∞ :=
    fun z w ↦ ENNReal.ofReal (covGaussianRWStepPDF S z w)
  have hp : Measurable p := hπ.ennreal_ofReal
  have hq : Measurable (Function.uncurry q) :=
    (measurable_uncurry_covGaussianRWStepPDF S).ennreal_ofReal
  have hSc : MeasurableSet {z | 0 < πHat z}ᶜ := (measurableSet_lt measurable_const hπ).compl
  rw [covGaussianRWMHKernel_def, mhKernel_apply volume hp hq (fun _ _ ↦ ENNReal.ofReal_ne_top) x,
    add_apply, smul_apply, Measure.dirac_apply' x hSc,
    Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx), smul_eq_mul, mul_zero, add_zero,
    withDensity_apply _ hSc, setLIntegral_withDensity_eq_setLIntegral_mul volume
      hq.of_uncurry_left (measurable_uncurry_mhAcceptProb hp hq).of_uncurry_left hSc]
  refine (setLIntegral_eq_zero_iff hSc
    (hq.of_uncurry_left.mul (measurable_uncurry_mhAcceptProb hp hq).of_uncurry_left)).mpr
      (ae_of_all volume fun y hy ↦ ?_)
  dsimp only [Pi.mul_apply]
  by_cases hq0 : q x y = 0
  · simp [hq0]
  · have hpy : p y = 0 := by
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hy; exact ENNReal.ofReal_of_nonpos hy
    have hpq0 : p x * q x y ≠ 0 := mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr hx) hq0
    rw [mhAcceptProb_of_mul_ne_zero hpq0, hpy, zero_mul, ENNReal.zero_div, min_zero, mul_zero]

/-- Composing a `{z | 0 < πHat z}`-preserving kernel `κ` with `covGaussianRWMHKernel` places zero
mass on `{z | 0 < πHat z}ᶜ` when started inside `{z | 0 < πHat z}`. -/
theorem covGaussianRWMHKernel_comp_apply_compl_eq_zero {πHat : EuclideanSpace ℝ ι → ℝ}
    {S : Matrix ι ι ℝ} (hπ : Measurable πHat)
    {κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)}
    (hκ : ∀ y ∈ {z | 0 < πHat z}, κ y {z | 0 < πHat z}ᶜ = 0)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ {z | 0 < πHat z}) :
    (κ ∘ₖ covGaussianRWMHKernel πHat S) x {z | 0 < πHat z}ᶜ = 0 := by
  have hSc : MeasurableSet {z | 0 < πHat z}ᶜ := (measurableSet_lt measurable_const hπ).compl
  rw [Kernel.comp_apply' _ _ _ hSc]
  refine (lintegral_eq_zero_iff (κ.measurable_coe hSc)).mpr (ae_iff.mpr ?_)
  refine measure_mono_null (fun y hy ↦ ?_) (covGaussianRWMHKernel_apply_support_compl hπ hx)
  by_contra hmem; rw [Set.mem_compl_iff, not_not] at hmem; exact hy (hκ y hmem)

end CovGaussianRWMH

/-! ### 2. TV Bound for Metropolis Acceptance-Rejection Kernels -/

section AcceptRejectTV

private lemma tvDist_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ Set.univ = ν Set.univ)
    {f : α → β} (hf : Measurable f) : tvDist (μ.map f) (ν.map f) ≤ tvDist μ ν := by
  have : IsFiniteMeasure (μ.map f) := Measure.isFiniteMeasure_map μ f
  have hmap : μ.map f Set.univ = ν.map f Set.univ := by
    rw [Measure.map_apply hf MeasurableSet.univ, Measure.map_apply hf MeasurableSet.univ,
      preimage_univ, h]
  refine ENNReal.toReal_mono (etvDist_ne_top _ _) ?_
  rw [etvDist_eq_two_mul_iSup_sub hmap, etvDist_eq_two_mul_iSup_sub h]
  refine mul_le_mul_of_nonneg_left (iSup₂_le fun A hA ↦ ?_) (by norm_num)
  rw [Measure.map_apply hf hA, Measure.map_apply hf hA]
  exact le_iSup_of_le (f ⁻¹' A) (le_iSup_of_le (hf hA) le_rfl)

/-- Extended total-variation contraction for accept–reject transition kernels sharing the same
acceptance probability function `α ≤ 1`. -/
theorem etvDist_acceptRejectKernel_le {Θ : Type*} [MeasurableSpace Θ]
    (P₁ P₂ : Kernel Θ Θ) [IsMarkovKernel P₁] [IsMarkovKernel P₂]
    {α : Θ → Θ → ℝ≥0∞} (hα : Measurable (Function.uncurry α))
    (hα_le : ∀ x y, α x y ≤ 1) (x : Θ) :
    etvDist (acceptRejectKernel P₁ α x) (acceptRejectKernel P₂ α x) ≤ etvDist (P₁ x) (P₂ x) := by
  classical
  have : IsMarkovKernel (acceptRejectKernel P₁ α) := isMarkovKernel_acceptRejectKernel P₁ hα hα_le
  have : IsMarkovKernel (acceptRejectKernel P₂ α) := isMarkovKernel_acceptRejectKernel P₂ hα hα_le
  let σ : Measure Θ := P₁ x ⊓ P₂ x
  let R₁ : Measure Θ := P₁ x - σ
  let R₂ : Measure Θ := P₂ x - σ
  have : IsFiniteMeasure σ := isFiniteMeasure_of_le (P₁ x) inf_le_left
  have hP₁ : P₁ x = R₁ + σ := (Measure.sub_add_cancel_of_le inf_le_left).symm
  have hP₂ : P₂ x = R₂ + σ := (Measure.sub_add_cancel_of_le inf_le_right).symm
  have htv : etvDist (P₁ x) (P₂ x) = 2 * R₁ Set.univ := etvDist_eq_two_mul_sub_inf_univ (by simp)
  rw [htv, etvDist_le_two_mul_iff (by simp)]
  intro A hA
  let L : Measure Θ → ℝ≥0∞ :=
    fun μ ↦ (∫⁻ y in A, α x y ∂μ) + A.indicator (1 : Θ → ℝ≥0∞) x * ∫⁻ y, (1 - α x y) ∂μ
  have hAR : ∀ (P : Kernel Θ Θ) [IsMarkovKernel P], acceptRejectKernel P α x A = L (P x) :=
    fun P _ ↦ acceptRejectKernel_apply' P hα x hA
  have hL_add : ∀ μ₁ μ₂ : Measure Θ, L (μ₁ + μ₂) = L μ₁ + L μ₂ := fun μ₁ μ₂ ↦ by
    simp only [L, Measure.restrict_add, lintegral_add_measure, mul_add]; ring
  have hL_le : ∀ μ : Measure Θ, L μ ≤ μ Set.univ := fun μ ↦ by
    dsimp only [L]
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, Pi.one_apply, one_mul]
      calc (∫⁻ y in A, α x y ∂μ) + ∫⁻ y, (1 - α x y) ∂μ
          ≤ (∫⁻ y, α x y ∂μ) + ∫⁻ y, (1 - α x y) ∂μ :=
            add_le_add (setLIntegral_le_lintegral A (α x)) le_rfl
        _ = ∫⁻ y, (α x y + (1 - α x y)) ∂μ := (lintegral_add_left hα.of_uncurry_left _).symm
        _ = ∫⁻ _ : Θ, (1 : ℝ≥0∞) ∂μ := lintegral_congr fun y ↦ add_tsub_cancel_of_le (hα_le x y)
        _ = μ Set.univ := by simp
    · rw [Set.indicator_of_notMem hx, zero_mul, add_zero]
      exact (setLIntegral_le_lintegral A (α x)).trans ((lintegral_mono (hα_le x)).trans (by simp))
  rw [hAR P₁, hAR P₂, hP₁, hP₂, hL_add R₁ σ, hL_add R₂ σ]
  calc L R₁ + L σ ≤ R₁ Set.univ + L σ := add_le_add (hL_le R₁) le_rfl
    _ = L σ + R₁ Set.univ := add_comm _ _
    _ ≤ (L R₂ + L σ) + R₁ Set.univ := add_le_add le_add_self le_rfl

/-- Real-valued total-variation contraction for accept–reject transition kernels sharing the same
acceptance probability function `α ≤ 1`. -/
theorem tvDist_acceptRejectKernel_le {Θ : Type*} [MeasurableSpace Θ]
    (P₁ P₂ : Kernel Θ Θ) [IsMarkovKernel P₁] [IsMarkovKernel P₂]
    {α : Θ → Θ → ℝ≥0∞} (hα : Measurable (Function.uncurry α))
    (hα_le : ∀ x y, α x y ≤ 1) (x : Θ) :
    tvDist (acceptRejectKernel P₁ α x) (acceptRejectKernel P₂ α x) ≤ tvDist (P₁ x) (P₂ x) := by
  have : IsMarkovKernel (acceptRejectKernel P₁ α) := isMarkovKernel_acceptRejectKernel P₁ hα hα_le
  have : IsMarkovKernel (acceptRejectKernel P₂ α) := isMarkovKernel_acceptRejectKernel P₂ hα hα_le
  exact ENNReal.toReal_mono (etvDist_ne_top _ _) (etvDist_acceptRejectKernel_le P₁ P₂ hα hα_le x)

/-- Total-variation contraction for Metropolis–Hastings kernels with symmetric probability
proposal densities against the same target density. -/
theorem tvDist_mhKernel_le_proposal_of_symm {Θ : Type*} [MeasurableSpace Θ]
    (ν : Measure Θ) [SFinite ν] {π : Θ → ℝ≥0∞} {q₁ q₂ : Θ → Θ → ℝ≥0∞}
    (hπ : Measurable π)
    (hq₁ : Measurable (Function.uncurry q₁)) (hq₂ : Measurable (Function.uncurry q₂))
    (hsymm₁ : ∀ x y, q₁ x y = q₁ y x) (hsymm₂ : ∀ x y, q₂ x y = q₂ y x)
    (hq₁_top : ∀ x y, q₁ x y ≠ ⊤) (hq₂_top : ∀ x y, q₂ x y ≠ ⊤)
    (hprob₁ : ∀ x, ∫⁻ y, q₁ x y ∂ν = 1) (hprob₂ : ∀ x, ∫⁻ y, q₂ x y ∂ν = 1) (x : Θ) :
    tvDist (mhKernel ν π q₁ x) (mhKernel ν π q₂ x) ≤
      tvDist (proposalDensityKernel ν q₁ x) (proposalDensityKernel ν q₂ x) := by
  have : IsMarkovKernel (proposalDensityKernel ν q₁) :=
    isMarkovKernel_proposalDensityKernel ν hq₁ hprob₁
  have : IsMarkovKernel (proposalDensityKernel ν q₂) :=
    isMarkovKernel_proposalDensityKernel ν hq₂ hprob₂
  rw [mhKernel_eq_acceptRejectKernel_of_symm ν hπ hq₁ hsymm₁ hq₁_top,
    mhKernel_eq_acceptRejectKernel_of_symm ν hπ hq₂ hsymm₂ hq₂_top]
  exact tvDist_acceptRejectKernel_le (proposalDensityKernel ν q₁) (proposalDensityKernel ν q₂)
    (measurable_uncurry_targetRatioAcceptProb hπ) (targetRatioAcceptProb_le_one π) x

end AcceptRejectTV

/-! ### 3. Exact Gaussian KL Divergence -/

section GaussianKL

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma integrable_inner_toEuclideanLin_multivariateGaussian_zero
    {S : Matrix ι ι ℝ} (B : Matrix ι ι ℝ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ ⟪x, B.toEuclideanLin x⟫)
      (multivariateGaussian 0 S) := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  have hcoord : ∀ i : ι, MemLp (fun x : EuclideanSpace ℝ ι ↦ x i) 2 μ := fun i ↦ by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      (IsGaussian.memLp_two_id (μ := μ)).continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  have hpt : (fun x : EuclideanSpace ℝ ι ↦ ⟪x, B.toEuclideanLin x⟫) =
      fun x ↦ ∑ i, ∑ j, B i j * (x j * x i) := by
    ext x
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpt]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    ((hcoord j).integrable_mul (hcoord i)).const_mul _

private lemma integral_inner_toEuclideanLin_multivariateGaussian_zero
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (B : Matrix ι ι ℝ) :
    ∫ x, ⟪x, B.toEuclideanLin x⟫ ∂(multivariateGaussian 0 S) = (B * S).trace := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  have hmean : ∫ y, y ∂μ = 0 := integral_id_multivariateGaussian
  have hcov : TauCeti.covMatrix μ = S := TauCeti.Probability.covMatrix_multivariateGaussian 0 hS
  have htr := TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix
    μ IsGaussian.memLp_two_id B
  simp only [hmean, sub_zero, hcov] at htr
  simpa only [real_inner_comm] using htr

/-- **Exact Kullback–Leibler divergence between centered nondegenerate multivariate Gaussians**:
`klDiv N(0, S₁) N(0, S₂) = ENNReal.ofReal ((1 / 2) * PaperLib.Matrix.logDetDiv S₁ S₂)`. -/
theorem klDiv_multivariateGaussian_zero {S₁ S₂ : Matrix ι ι ℝ}
    (h₁ : S₁.PosDef) (h₂ : S₂.PosDef) :
    InformationTheory.klDiv (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₂) =
      ENNReal.ofReal ((1 / 2 : ℝ) * PaperLib.Matrix.logDetDiv S₁ S₂) := by
  let μ₁ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S₁
  let μ₂ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S₂
  let p₁ := TauCeti.Probability.multivariateGaussianPDF (0 : EuclideanSpace ℝ ι) S₁
  let p₂ := TauCeti.Probability.multivariateGaussianPDF (0 : EuclideanSpace ℝ ι) S₂
  have hp₂_meas : Measurable p₂ := TauCeti.Probability.measurable_multivariateGaussianPDF 0 S₂
  have hp₂_nz : ∀ᵐ x ∂volume, p₂ x ≠ 0 :=
    ae_of_all volume fun x ↦ (TauCeti.Probability.multivariateGaussianPDF_pos h₂.det_pos 0 x).ne'
  have hp₂_nt : ∀ᵐ x ∂volume, p₂ x ≠ ⊤ :=
    ae_of_all volume fun x ↦ TauCeti.Probability.multivariateGaussianPDF_ne_top 0 S₂ x
  have hμ₁_wd : μ₁ = volume.withDensity p₁ :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity h₁ 0
  have hμ₂_wd : μ₂ = volume.withDensity p₂ :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity h₂ 0
  have hμ₁_vol : μ₁ ≪ volume := by rw [hμ₁_wd]; exact withDensity_absolutelyContinuous volume p₁
  have h_ac : μ₁ ≪ μ₂ := hμ₁_vol.trans (by
    rw [hμ₂_wd]; exact withDensity_absolutelyContinuous' hp₂_meas.aemeasurable hp₂_nz)
  have hrn_right : μ₁.rnDeriv μ₂ =ᵐ[volume] fun x ↦ (p₂ x)⁻¹ * μ₁.rnDeriv volume x := by
    rw [hμ₂_wd]
    exact Measure.rnDeriv_withDensity_right μ₁ volume hp₂_meas.aemeasurable hp₂_nz hp₂_nt
  have hrn_μ₁ : μ₁.rnDeriv μ₂ =ᵐ[μ₁] fun x ↦ (p₂ x)⁻¹ * p₁ x := by
    refine hμ₁_vol.ae_le ?_
    filter_upwards [hrn_right, TauCeti.Probability.rnDeriv_multivariateGaussian h₁ 0] with x h1 h2
    rw [h1, h2]
  let g : EuclideanSpace ℝ ι → ℝ := fun x ↦
    -(1 / 2 : ℝ) * (Real.log S₁.det - Real.log S₂.det) +
      (1 / 2 : ℝ) * (⟪x, S₂⁻¹.toEuclideanLin x⟫ - ⟪x, S₁⁻¹.toEuclideanLin x⟫)
  have hllr : llr μ₁ μ₂ =ᵐ[μ₁] g := by
    filter_upwards [hrn_μ₁] with x hx
    rw [llr_def]; dsimp only
    rw [hx, ENNReal.toReal_mul, ENNReal.toReal_inv,
      TauCeti.Probability.toReal_multivariateGaussianPDF,
      TauCeti.Probability.toReal_multivariateGaussianPDF, ← div_eq_inv_mul]
    have hdiv : TauCeti.Probability.multivariateGaussianPDFReal 0 S₁ x /
        TauCeti.Probability.multivariateGaussianPDFReal 0 S₂ x =
        (S₁.det ^ (-(1 : ℝ) / 2) / S₂.det ^ (-(1 : ℝ) / 2)) * Real.exp ((1 / 2 : ℝ) *
          (⟪x, S₂⁻¹.toEuclideanLin x⟫ - ⟪x, S₁⁻¹.toEuclideanLin x⟫)) := by
      simp only [TauCeti.Probability.multivariateGaussianPDFReal_def, sub_zero]
      rw [mul_div_mul_comm, mul_div_mul_left _ _ (by positivity), ← Real.exp_sub]; congr 2; ring
    have hdet1 : 0 < S₁.det := h₁.det_pos
    have hdet2 : 0 < S₂.det := h₂.det_pos
    rw [hdiv, Real.log_mul (div_pos (by positivity) (by positivity)).ne' (Real.exp_pos _).ne',
      Real.log_div (by positivity) (by positivity), Real.log_rpow hdet1, Real.log_rpow hdet2,
      Real.log_exp]
    dsimp only [g]; ring
  have hdiff : Integrable
      (fun x : EuclideanSpace ℝ ι ↦ ⟪x, S₂⁻¹.toEuclideanLin x⟫ - ⟪x, S₁⁻¹.toEuclideanLin x⟫) μ₁ :=
    (integrable_inner_toEuclideanLin_multivariateGaussian_zero S₂⁻¹).sub
      (integrable_inner_toEuclideanLin_multivariateGaussian_zero S₁⁻¹)
  have hg_int : Integrable g μ₁ := (integrable_const _).add (hdiff.const_mul _)
  rw [InformationTheory.klDiv_of_ac_of_integrable h_ac (hg_int.congr hllr.symm),
    probReal_univ, probReal_univ, add_sub_cancel_right, integral_congr_ae hllr]
  have hI2 : ∫ x, ⟪x, S₂⁻¹.toEuclideanLin x⟫ ∂μ₁ = (S₁ * S₂⁻¹).trace := by
    rw [integral_inner_toEuclideanLin_multivariateGaussian_zero h₁.posSemidef S₂⁻¹,
      Matrix.trace_mul_comm]
  have hI1 : ∫ x, ⟪x, S₁⁻¹.toEuclideanLin x⟫ ∂μ₁ = Fintype.card ι := by
    rw [integral_inner_toEuclideanLin_multivariateGaussian_zero h₁.posSemidef S₁⁻¹,
      S₁.nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det S₁).mp h₁.isUnit), Matrix.trace_one]
  have hg_eval : ∫ x, g x ∂μ₁ = -(1 / 2 : ℝ) * (Real.log S₁.det - Real.log S₂.det) +
      (1 / 2 : ℝ) * ((S₁ * S₂⁻¹).trace - Fintype.card ι) := by
    dsimp only [g]
    rw [integral_add (integrable_const _) (hdiff.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul,
      integral_sub (integrable_inner_toEuclideanLin_multivariateGaussian_zero S₂⁻¹)
        (integrable_inner_toEuclideanLin_multivariateGaussian_zero S₁⁻¹), hI2, hI1]
  rw [hg_eval, PaperLib.Matrix.PosDef.logDetDiv_eq_sub_log_det h₁ h₂]
  simp only [RCLike.re_to_real]; congr 1; ring

end GaussianKL

/-! ### 4. TV-Lipschitz Stability (Vihola 2011, Proposition 26(i)) -/

section TVLipschitz

private lemma posDef_of_sub_smul_one_posSemidef {ι : Type*} [Finite ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} {μ : ℝ} (hμ : 0 < μ) (hS : (S - μ • (1 : Matrix ι ι ℝ)).PosSemidef) :
    S.PosDef := by
  let _inst := Fintype.ofFinite ι
  have hI : (μ • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hμ
  have hS_herm : S.IsHermitian := by
    rw [show S = (S - μ • (1 : Matrix ι ι ℝ)) + μ • (1 : Matrix ι ι ℝ) by abel]
    exact hS.isHermitian.add hI.isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hS_herm fun x hx ↦ ?_
  have h1 := hS.dotProduct_mulVec_nonneg x
  have h2 := hI.dotProduct_mulVec_pos hx
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at h1
  simp only [star_trivial] at h2 ⊢; linarith

private lemma trace_transpose_mul_posSemidef_nonneg {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (X : Matrix ι ι ℝ) : 0 ≤ (Xᵀ * A * X).trace := by
  classical
  have hXAX : (Xᵀ * A * X).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA.conjTranspose_mul_mul_same X
  rw [Matrix.trace]
  exact Finset.sum_nonneg fun i _ ↦ by
    simpa [Matrix.mulVec_single, dotProduct_single] using
      hXAX.dotProduct_mulVec_nonneg (Pi.single i 1)

private lemma trace_transpose_mul_le_of_sub_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {c : ℝ} (hA : (c • (1 : Matrix ι ι ℝ) - A).PosSemidef) (X : Matrix ι ι ℝ) :
    (Xᵀ * A * X).trace ≤ c * (Xᵀ * X).trace := by
  have hnn := trace_transpose_mul_posSemidef_nonneg hA X
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.trace_smul, smul_eq_mul] at hnn
  linarith

private lemma dotProduct_self_ofLp {ι : Type*} [Fintype ι] (w : EuclideanSpace ℝ ι) :
    w.ofLp ⬝ᵥ w.ofLp = ‖w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq w, EuclideanSpace.inner_eq_star_dotProduct]; simp

private lemma dotProduct_mulVec_ofLp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (w : EuclideanSpace ℝ ι) :
    w.ofLp ⬝ᵥ S.mulVec w.ofLp = ⟪w, S.toEuclideanLin w⟫ := by
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply]; simp

private lemma le_inner_toEuclideanLin_of_sub_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} {μ : ℝ} (hS : (S - μ • (1 : Matrix ι ι ℝ)).PosSemidef)
    (w : EuclideanSpace ℝ ι) : μ * ‖w‖ ^ 2 ≤ ⟪w, S.toEuclideanLin w⟫ := by
  have hq := hS.dotProduct_mulVec_nonneg w.ofLp
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, dotProduct_self_ofLp, dotProduct_mulVec_ofLp] at hq
  linarith

private lemma inner_toEuclideanLin_le_of_smul_one_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} {μ : ℝ} (hS : (μ • (1 : Matrix ι ι ℝ) - S).PosSemidef)
    (w : EuclideanSpace ℝ ι) : ⟪w, S.toEuclideanLin w⟫ ≤ μ * ‖w‖ ^ 2 := by
  have hq := hS.dotProduct_mulVec_nonneg w.ofLp
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, dotProduct_self_ofLp, dotProduct_mulVec_ofLp] at hq
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inv_cfcSqrt_specs {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    let Q := (CFC.sqrt S)⁻¹
    IsUnit Q ∧ Qᵀ = Q ∧ Q * Q = S⁻¹ ∧ Q * S * Q = 1 := by
  let R := CFC.sqrt S; let Q := R⁻¹
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hRu : IsUnit R := hS.isStrictlyPositive.isUnit_cfcSqrt S
  have h1 : Q * R = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hRu)
  have h2 : R * Q = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hRu)
  have hQT : Qᵀ = Q := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.inv.eq
  have hQQ : Q * Q = S⁻¹ := by rw [← Matrix.mul_inv_rev, hRR]
  have hQSQ : Q * S * Q = 1 := by
    calc Q * S * Q = Q * (R * R) * Q := by rw [hRR]
      _ = (Q * R) * (R * Q) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1, h2, Matrix.mul_one]
  exact ⟨⟨⟨Q, R, h1, h2⟩, rfl⟩, hQT, hQQ, hQSQ⟩

private lemma inv_sub_posSemidef_of_sub_smul_one {S : Matrix ι ι ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hS : (S - μ • (1 : Matrix ι ι ℝ)).PosSemidef) :
    (μ⁻¹ • (1 : Matrix ι ι ℝ) - S⁻¹).PosSemidef := by
  obtain ⟨_, hQT, hQQ, hQSQ⟩ := inv_cfcSqrt_specs (posDef_of_sub_smul_one_posSemidef hμ hS)
  let Q := (CFC.sqrt S)⁻¹
  have hQh : Qᴴ = Q := by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hQT]
  have hcong : Qᴴ * (μ⁻¹ • (S - μ • (1 : Matrix ι ι ℝ))) * Q =
      μ⁻¹ • (1 : Matrix ι ι ℝ) - S⁻¹ := by
    rw [hQh, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hQSQ,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQQ, smul_sub, smul_smul,
      inv_mul_cancel₀ hμ.ne', one_smul]
  rw [← hcong]; exact (hS.smul (inv_nonneg.mpr hμ.le)).conjTranspose_mul_mul_same Q

private lemma trace_sq_congr_inv_sqrt_sub_le {S₁ S₂ : Matrix ι ι ℝ} {μ₁ : ℝ}
    (hμ₁ : 0 < μ₁) (h₁ : (S₁ - μ₁ • (1 : Matrix ι ι ℝ)).PosSemidef)
    (h₂ : (S₂ - μ₁ • (1 : Matrix ι ι ℝ)).PosSemidef) :
    let Q := (CFC.sqrt S₂)⁻¹
    let M := Q * S₁ * Qᵀ
    ((M - 1) * (M - 1)).trace ≤ μ₁⁻¹ ^ 2 * ∑ i, ∑ j, (S₁ i j - S₂ i j) ^ 2 := by
  have hinv_psd := inv_sub_posSemidef_of_sub_smul_one hμ₁ h₂
  obtain ⟨_, hQT, hQQ, hQSQ⟩ := inv_cfcSqrt_specs (posDef_of_sub_smul_one_posSemidef hμ₁ h₂)
  let Q := (CFC.sqrt S₂)⁻¹; let D : Matrix ι ι ℝ := S₁ - S₂
  have hDT : Dᵀ = D := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact ((posDef_of_sub_smul_one_posSemidef hμ₁ h₁).isHermitian.sub
      (posDef_of_sub_smul_one_posSemidef hμ₁ h₂).isHermitian).eq
  have hDQ_T : (D * Q)ᵀ = Q * D := by rw [Matrix.transpose_mul, hQT, hDT]
  have hM1 : Q * S₁ * Qᵀ - 1 = Q * D * Q := by
    dsimp only [Q]; rw [hQT, ← hQSQ]; simp only [D, Matrix.mul_sub, Matrix.sub_mul]
  have htr_eq : ((Q * S₁ * Qᵀ - 1) * (Q * S₁ * Qᵀ - 1)).trace =
      ((D * Q)ᵀ * S₂⁻¹ * (D * Q)).trace := by
    rw [hM1, hDQ_T]; dsimp only [Q]; rw [← hQQ]; simp only [Matrix.mul_assoc]
  have hmid : ((D * Q)ᵀ * (D * Q)).trace = (Dᵀ * S₂⁻¹ * D).trace := by
    rw [hDQ_T, hDT]
    calc (Q * D * (D * Q)).trace = (Q * (D * D) * Q).trace := by simp only [Matrix.mul_assoc]
      _ = (Q * Q * (D * D)).trace := Matrix.trace_mul_cycle Q (D * D) Q
      _ = (S₂⁻¹ * D * D).trace := by dsimp only [Q]; rw [hQQ, Matrix.mul_assoc]
      _ = (D * S₂⁻¹ * D).trace := Matrix.trace_mul_cycle S₂⁻¹ D D
  have hDTD : (Dᵀ * D).trace = ∑ i, ∑ j, (S₁ i j - S₂ i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, D,
      Matrix.sub_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  calc ((Q * S₁ * Qᵀ - 1) * (Q * S₁ * Qᵀ - 1)).trace
      = ((D * Q)ᵀ * S₂⁻¹ * (D * Q)).trace := htr_eq
    _ ≤ μ₁⁻¹ * ((D * Q)ᵀ * (D * Q)).trace := trace_transpose_mul_le_of_sub_posSemidef hinv_psd _
    _ = μ₁⁻¹ * (Dᵀ * S₂⁻¹ * D).trace := by rw [hmid]
    _ ≤ μ₁⁻¹ * (μ₁⁻¹ * (Dᵀ * D).trace) := by
        gcongr; exact trace_transpose_mul_le_of_sub_posSemidef hinv_psd D
    _ = μ₁⁻¹ ^ 2 * ∑ i, ∑ j, (S₁ i j - S₂ i j) ^ 2 := by rw [hDTD]; ring

private lemma trace_sq_sub_one_eq_sum_eigenvalues {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    ((M - 1) * (M - 1)).trace = ∑ i, (hM.eigenvalues i - 1) ^ 2 := by
  let U : Matrix ι ι ℝ := hM.eigenvectorUnitary
  let d : Matrix ι ι ℝ := Matrix.diagonal fun i ↦ hM.eigenvalues i - 1
  have hU_mul : U * Uᴴ = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hU_mul' : Uᴴ * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hMspec : M = U * Matrix.diagonal hM.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      hM.spectral_theorem
  have hMsub : M - 1 = U * d * Uᴴ := by
    rw [hMspec, show (1 : Matrix ι ι ℝ) = U * 1 * Uᴴ by rw [Matrix.mul_one, hU_mul],
      ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; by_cases hij : i = j <;> simp [d, hij]
  have hsq : (M - 1) * (M - 1) = U * (d * d) * Uᴴ := by
    rw [hMsub]
    calc (U * d * Uᴴ) * (U * d * Uᴴ) = U * d * (Uᴴ * U) * d * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (d * d) * Uᴴ := by rw [hU_mul', Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hsq, Matrix.trace_mul_cycle, hU_mul', Matrix.one_mul]; simp [d, Matrix.trace, sq]

private lemma logDetScalar_le_sq_of_ge {δ t : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (ht : δ ≤ t) :
    PaperLib.Matrix.logDetScalar t ≤ (1 / (2 * δ)) * (t - 1) ^ 2 := by
  have hf_deriv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivAt (fun x ↦ (1 / (2 * δ)) * (x - 1) ^ 2 - (x - Real.log x - 1))
        (((u - 1) * (u - δ)) / (δ * u)) u := fun u hu ↦ by
    have hu0 : (0 : ℝ) < u := hu
    refine (((((hasDerivAt_id u).sub_const 1).pow 2).const_mul (1 / (2 * δ))).sub
      (((hasDerivAt_id u).sub (Real.hasDerivAt_log hu0.ne')).sub_const 1)).congr_deriv ?_
    field_simp [hδ0.ne', hu0.ne']; simp only [id_eq]; norm_num; ring
  have hcont : ContinuousOn (fun x ↦ (1 / (2 * δ)) * (x - 1) ^ 2 - (x - Real.log x - 1))
      (Ioi 0) := fun u hu ↦ (hf_deriv u hu).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun x ↦ (1 / (2 * δ)) * (x - 1) ^ 2 - (x - Real.log x - 1))
      (Ioi 0) := fun u hu ↦ (hf_deriv u hu).differentiableAt.differentiableWithinAt
  suffices h0 : 0 ≤ (1 / (2 * δ)) * (t - 1) ^ 2 - (t - Real.log t - 1) by
    rw [PaperLib.Matrix.logDetScalar_def]; linarith
  rcases le_or_gt t 1 with ht1 | h1t
  · have hanti : AntitoneOn (fun x ↦ (1 / (2 * δ)) * (x - 1) ^ 2 - (x - Real.log x - 1))
        (Icc δ 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc δ 1)
        (hcont.mono fun u (hu : u ∈ Icc δ 1) ↦ lt_of_lt_of_le hδ0 hu.1)
        ((hdiff.mono fun u (hu : u ∈ Icc δ 1) ↦ lt_of_lt_of_le hδ0 hu.1).mono interior_subset)
        fun u hu ↦ ?_
      have huI : u ∈ Ioo δ 1 := by rwa [interior_Icc] at hu
      have hu0 : 0 < u := lt_trans hδ0 huI.1
      rw [(hf_deriv u hu0).deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith [huI.2]) (by linarith [huI.1])) (by positivity)
    rw [← show (1 / (2 * δ)) * ((1 : ℝ) - 1) ^ 2 - (1 - Real.log 1 - 1) = 0 by simp]
    exact hanti ⟨ht, ht1⟩ ⟨hδ1, le_rfl⟩ ht1
  · have hmono : MonotoneOn (fun x ↦ (1 / (2 * δ)) * (x - 1) ^ 2 - (x - Real.log x - 1))
        (Ici 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
        (hcont.mono fun u (hu : u ∈ Ici 1) ↦ lt_of_lt_of_le one_pos hu)
        ((hdiff.mono fun u (hu : u ∈ Ici 1) ↦ lt_of_lt_of_le one_pos hu).mono interior_subset)
        fun u hu ↦ ?_
      have huI : 1 < u := by rwa [interior_Ici, Set.mem_Ioi] at hu
      have hu0 : 0 < u := lt_trans one_pos huI
      rw [(hf_deriv u hu0).deriv]
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    rw [← show (1 / (2 * δ)) * ((1 : ℝ) - 1) ^ 2 - (1 - Real.log 1 - 1) = 0 by simp]
    exact hmono le_rfl h1t.le h1t.le

/-- **Vihola (2011) Proposition 26(i)** for centered multivariate Gaussians: if
`μ₁ • 1 ≤ S₁ ≤ μ₂ • 1` and `μ₁ • 1 ≤ S₂ ≤ μ₂ • 1` in the Loewner order with `0 < μ₁ ≤ μ₂`, then
`tvDist N(0, S₁) N(0, S₂) ≤ (√(μ₂ / 2) / (μ₁ * √μ₁)) * ‖S₁ - S₂‖_F`. -/
theorem tvDist_multivariateGaussian_zero_le_frobenius {S₁ S₂ : Matrix ι ι ℝ} {μ₁ μ₂ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ ≤ μ₂)
    (h₁_lo : (S₁ - μ₁ • (1 : Matrix ι ι ℝ)).PosSemidef)
    (_h₁_hi : (μ₂ • (1 : Matrix ι ι ℝ) - S₁).PosSemidef)
    (h₂_lo : (S₂ - μ₁ • (1 : Matrix ι ι ℝ)).PosSemidef)
    (h₂_hi : (μ₂ • (1 : Matrix ι ι ℝ) - S₂).PosSemidef) :
    tvDist (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₂) ≤
      (Real.sqrt (μ₂ / 2) / (μ₁ * Real.sqrt μ₁)) *
        Real.sqrt (∑ i, ∑ j, (S₁ i j - S₂ i j) ^ 2) := by
  have hS₁def := posDef_of_sub_smul_one_posSemidef hμ₁ h₁_lo
  have hS₂def := posDef_of_sub_smul_one_posSemidef hμ₁ h₂_lo
  have hμ₂ : 0 < μ₂ := lt_of_lt_of_le hμ₁ hμ₁₂
  have hpinsker : etvDist (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₂) ^ 2 ≤
      ENNReal.ofReal (PaperLib.Matrix.logDetDiv S₁ S₂) := by
    have hp := TauCeti.etvDist_sq_le_two_mul_klDiv (μ := multivariateGaussian 0 S₁)
      (ν := multivariateGaussian 0 S₂)
    rw [klDiv_multivariateGaussian_zero hS₁def hS₂def] at hp
    conv_rhs at hp =>
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
    rwa [show (2 : ℝ) * ((1 / 2 : ℝ) * PaperLib.Matrix.logDetDiv S₁ S₂) =
        PaperLib.Matrix.logDetDiv S₁ S₂ by ring] at hp
  have htv_sq_le : tvDist (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₂) ^ 2 ≤
      PaperLib.Matrix.logDetDiv S₁ S₂ := by
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpinsker
    rwa [ENNReal.toReal_pow, ← tvDist,
      ENNReal.toReal_ofReal (PaperLib.Matrix.PosDef.logDetDiv_nonneg hS₁def hS₂def)] at hreal
  obtain ⟨hQunit, hQT, _, hQSQ⟩ := inv_cfcSqrt_specs hS₂def
  let Q : Matrix ι ι ℝ := (CFC.sqrt S₂)⁻¹; let M : Matrix ι ι ℝ := Q * S₁ * Qᵀ
  have hQh : Qᴴ = Q := by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hQT]
  have hMdef : M.PosDef := by
    rw [show M = star Qᴴ * S₁ * Qᴴ by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial]]
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff (by rw [hQh]; exact hQunit)).mpr hS₁def
  have hld_eq :
      PaperLib.Matrix.logDetDiv S₁ S₂ =
        ∑ i, PaperLib.Matrix.logDetScalar (hMdef.isHermitian.eigenvalues i) := by
    rw [← PaperLib.Matrix.PosDef.logDetDiv_congr hS₁def hS₂def hQunit,
      ← show M = Q * S₁ * Qᴴ by rw [Matrix.conjTranspose_eq_transpose_of_trivial],
      show Q * S₂ * Qᴴ = 1 by rw [hQh, hQSQ], PaperLib.Matrix.PosDef.logDetDiv_one_right hMdef]
  have heig_ge : ∀ i : ι, μ₁ / μ₂ ≤ hMdef.isHermitian.eigenvalues i := fun i ↦ by
    let v : EuclideanSpace ℝ ι := hMdef.isHermitian.eigenvectorBasis i
    let w : EuclideanSpace ℝ ι := Q.toEuclideanLin v
    have hwS₂ : ⟪w, S₂.toEuclideanLin w⟫ = 1 := by
      rw [Matrix.inner_toEuclideanLin_toEuclideanLin, show Qᴴ * S₂ * Q = 1 by rw [hQh, hQSQ],
        ← dotProduct_mulVec_ofLp 1 v, Matrix.one_mulVec, dotProduct_self_ofLp]
      dsimp only [v]
      rw [hMdef.isHermitian.eigenvectorBasis.orthonormal.1 i, one_pow]
    have hlo2 : 1 ≤ μ₂ * ‖w‖ ^ 2 := by
      linarith [inner_toEuclideanLin_le_of_smul_one_sub h₂_hi w, hwS₂]
    have hwS₁ : ⟪w, S₁.toEuclideanLin w⟫ = hMdef.isHermitian.eigenvalues i := by
      rw [Matrix.inner_toEuclideanLin_toEuclideanLin,
        show Qᴴ * S₁ * Q = M by dsimp only [M]; rw [hQh, hQT],
        hMdef.isHermitian.eigenvalues_eq i, RCLike.re_to_real, ← dotProduct_mulVec_ofLp M v]
      simp [v]
    calc μ₁ / μ₂ = μ₁ * (1 / μ₂) := by ring
      _ ≤ μ₁ * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hμ₂).mpr (by linarith)) hμ₁.le
      _ ≤ ⟪w, S₁.toEuclideanLin w⟫ := le_inner_toEuclideanLin_of_sub_smul_one h₁_lo w
      _ = hMdef.isHermitian.eigenvalues i := hwS₁
  have hld_le : PaperLib.Matrix.logDetDiv S₁ S₂ ≤
      (μ₂ / (2 * μ₁)) * ∑ i, (hMdef.isHermitian.eigenvalues i - 1) ^ 2 := by
    rw [hld_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsc := logDetScalar_le_sq_of_ge (div_pos hμ₁ hμ₂) ((div_le_one hμ₂).mpr hμ₁₂) (heig_ge i)
    rwa [show 1 / (2 * (μ₁ / μ₂)) = μ₂ / (2 * μ₁) by field_simp [hμ₁.ne', hμ₂.ne']] at hsc
  have htr_le := trace_sq_congr_inv_sqrt_sub_le hμ₁ h₁_lo h₂_lo
  dsimp only at htr_le
  rw [trace_sq_sub_one_eq_sum_eigenvalues hMdef.isHermitian] at htr_le
  have hsum_nn : 0 ≤ ∑ i, ∑ j, (S₁ i j - S₂ i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hrhs_sq : ((Real.sqrt (μ₂ / 2) / (μ₁ * Real.sqrt μ₁)) *
      Real.sqrt (∑ i, ∑ j, (S₁ i j - S₂ i j) ^ 2)) ^ 2 =
      (μ₂ / (2 * μ₁)) * (μ₁⁻¹ ^ 2 * ∑ i, ∑ j, (S₁ i j - S₂ i j) ^ 2) := by
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hμ₁.le,
      Real.sq_sqrt hsum_nn]
    field_simp [hμ₁.ne']
  exact le_of_sq_le_sq (hrhs_sq ▸ htv_sq_le.trans
    (hld_le.trans (mul_le_mul_of_nonneg_left htr_le (by positivity)))) (by positivity)

private lemma proposalDensityKernel_covGaussian_eq_map
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    proposalDensityKernel volume (fun z w ↦ ENNReal.ofReal (covGaussianRWStepPDF S z w)) x =
      (multivariateGaussian 0 S).map (fun z ↦ x + z) := by
  have hq : Measurable (Function.uncurry
      (fun z w : EuclideanSpace ℝ ι ↦ ENNReal.ofReal (covGaussianRWStepPDF S z w))) :=
    (measurable_uncurry_covGaussianRWStepPDF S).ennreal_ofReal
  rw [proposalDensityKernel_apply volume hq x,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0]
  have hwd := (Homeomorph.addLeft x).toMeasurableEquiv.map_withDensity volume
    (TauCeti.Probability.multivariateGaussianPDF 0 S)
  rw [show Measure.map ⇑(Homeomorph.addLeft x).toMeasurableEquiv volume = volume from
    (measurePreserving_add_left volume x).map_eq] at hwd
  change volume.withDensity (fun y ↦ ENNReal.ofReal (covGaussianRWStepPDF S x y)) =
    Measure.map ⇑(Homeomorph.addLeft x).toMeasurableEquiv
      (volume.withDensity (TauCeti.Probability.multivariateGaussianPDF 0 S))
  rw [hwd]
  refine withDensity_congr_ae (ae_of_all volume fun y ↦ ?_)
  have hsymm : (Homeomorph.addLeft x).toMeasurableEquiv.symm y = y - x := by
    simp [Homeomorph.addLeft_symm, neg_add_eq_sub]
  simp only [covGaussianRWStepPDF_apply, TauCeti.Probability.multivariateGaussianPDF_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def, hsymm, sub_zero]

/-- **Vihola (2011) Proposition 26(i)** for covariance-adapted Gaussian RWMH kernels: for any
measurable `πHat` and covariance matrices `S₁, S₂` in `[μ₁ • 1, μ₂ • 1]` (`0 < μ₁ ≤ μ₂`),
`tvDist (covGaussianRWMHKernel πHat S₁ x) (covGaussianRWMHKernel πHat S₂ x) ≤
  (√(μ₂ / 2) / (μ₁ * √μ₁)) * ‖S₁ - S₂‖_F`. -/
theorem tvDist_covGaussianRWMHKernel_le_frobenius {πHat : EuclideanSpace ℝ ι → ℝ}
    (hπ : Measurable πHat) {S₁ S₂ : Matrix ι ι ℝ} {μ₁ μ₂ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ ≤ μ₂)
    (h₁_lo : (S₁ - μ₁ • (1 : Matrix ι ι ℝ)).PosSemidef)
    (h₁_hi : (μ₂ • (1 : Matrix ι ι ℝ) - S₁).PosSemidef)
    (h₂_lo : (S₂ - μ₁ • (1 : Matrix ι ι ℝ)).PosSemidef)
    (h₂_hi : (μ₂ • (1 : Matrix ι ι ℝ) - S₂).PosSemidef)
    (x : EuclideanSpace ℝ ι) :
    tvDist (covGaussianRWMHKernel πHat S₁ x) (covGaussianRWMHKernel πHat S₂ x) ≤
      (Real.sqrt (μ₂ / 2) / (μ₁ * Real.sqrt μ₁)) *
        Real.sqrt (∑ i, ∑ j, (S₁ i j - S₂ i j) ^ 2) := by
  have hS₁def := posDef_of_sub_smul_one_posSemidef hμ₁ h₁_lo
  have hS₂def := posDef_of_sub_smul_one_posSemidef hμ₁ h₂_lo
  let q₁ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ≥0∞ :=
    fun z w ↦ ENNReal.ofReal (covGaussianRWStepPDF S₁ z w)
  let q₂ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ≥0∞ :=
    fun z w ↦ ENNReal.ofReal (covGaussianRWStepPDF S₂ z w)
  have hmh : tvDist (covGaussianRWMHKernel πHat S₁ x) (covGaussianRWMHKernel πHat S₂ x) ≤
      tvDist (proposalDensityKernel volume q₁ x) (proposalDensityKernel volume q₂ x) := by
    have hq₁ : Measurable (Function.uncurry q₁) :=
      (measurable_uncurry_covGaussianRWStepPDF S₁).ennreal_ofReal
    have hq₂ : Measurable (Function.uncurry q₂) :=
      (measurable_uncurry_covGaussianRWStepPDF S₂).ennreal_ofReal
    rw [covGaussianRWMHKernel_def, covGaussianRWMHKernel_def]
    exact tvDist_mhKernel_le_proposal_of_symm volume hπ.ennreal_ofReal hq₁ hq₂
      (fun a b ↦ congrArg ENNReal.ofReal (covGaussianRWStepPDF_symm S₁ a b))
      (fun a b ↦ congrArg ENNReal.ofReal (covGaussianRWStepPDF_symm S₂ a b))
      (fun _ _ ↦ ENNReal.ofReal_ne_top) (fun _ _ ↦ ENNReal.ofReal_ne_top)
      (lintegral_covGaussianRWStepPDF_eq_one hS₁def)
      (lintegral_covGaussianRWStepPDF_eq_one hS₂def) x
  have hmap : tvDist (proposalDensityKernel volume q₁ x) (proposalDensityKernel volume q₂ x) ≤
      tvDist (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₂) := by
    rw [proposalDensityKernel_covGaussian_eq_map hS₁def x,
      proposalDensityKernel_covGaussian_eq_map hS₂def x]
    exact tvDist_map_le (by simp) (by fun_prop)
  exact hmh.trans (hmap.trans (tvDist_multivariateGaussian_zero_le_frobenius hμ₁ hμ₁₂
    h₁_lo h₁_hi h₂_lo h₂_hi))

end TVLipschitz

/-! ### 5. Uniform Small-Set Doeblin Minorization (Vihola 2011, Theorem 7) -/

section DoeblinMinorization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Vihola (2011) Theorem 7** (uniform small-set Doeblin minorization): if `πHat` is bounded
above by `M_π > 0`, has `0 < ∫ x, πHat x ∂volume`, and vanishes outside `{x | ‖x‖ ≤ R}`, while
`μ₁ • 1 ≤ S ≤ μ₂ • 1` with `0 < μ₁ ≤ μ₂`, then `covGaussianRWMHKernel πHat S` satisfies small-set
Doeblin minorization on `{x | 0 < πHat x}` wrt the normalized target `π` with explicit constant
`ε = ((∫ x, πHat x ∂volume) / M_π) * (2π)^(-d/2) * μ₂^(-d/2) * exp (-2 * R^2 / μ₁) > 0`. -/
theorem isSmallSetDoeblinMinorized_covGaussianRWMHKernel
    {πHat : EuclideanSpace ℝ ι → ℝ} (hπ : Measurable πHat)
    {M_π R μ₁ μ₂ : ℝ} (hM_pos : 0 < M_π) (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ ≤ μ₂)
    (hπ_nonneg : ∀ x, 0 ≤ πHat x) (hπ_le : ∀ x, πHat x ≤ M_π)
    (hπ_int_pos : 0 < ∫ x, πHat x ∂volume)
    (hR_supp : ∀ x, R < ‖x‖ → πHat x = 0)
    {S : Matrix ι ι ℝ} (hS_lo : (S - μ₁ • (1 : Matrix ι ι ℝ)).PosSemidef)
    (hS_hi : (μ₂ • (1 : Matrix ι ι ℝ) - S).PosSemidef) :
    let Z := ∫ x, πHat x ∂volume
    let ε := (Z / M_π) * (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
      μ₂ ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-2 * R ^ 2 / μ₁)
    0 < ε ∧ IsSmallSetDoeblinMinorized (covGaussianRWMHKernel πHat S) {x | 0 < πHat x} ε
      (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (πHat x))) := by
  have hSdef := posDef_of_sub_smul_one_posSemidef hμ₁ hS_lo
  have hμ₂ : 0 < μ₂ := lt_of_lt_of_le hμ₁ hμ₁₂
  have hπ_int : Integrable πHat volume := by
    by_contra hni; rw [integral_undef hni] at hπ_int_pos; exact lt_irrefl 0 hπ_int_pos
  have hZ_eq : ∫⁻ x, ENNReal.ofReal (πHat x) ∂volume = ENNReal.ofReal (∫ x, πHat x ∂volume) :=
    (ofReal_integral_eq_lintegral_ofReal hπ_int (ae_of_all volume hπ_nonneg)).symm
  have hprob : IsProbabilityMeasure
      (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (πHat x))) :=
    isProbabilityMeasure_normalizedDensityMeasure
      (by rw [hZ_eq, ENNReal.ofReal_pos]; exact hπ_int_pos)
      (by rw [hZ_eq]; exact ENNReal.ofReal_ne_top)
  let c₀ : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
    μ₂ ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-2 * R ^ 2 / μ₁)
  have hc₀_pos : 0 < c₀ := by positivity
  have hε_pos : 0 < ((∫ x, πHat x ∂volume) / M_π) * c₀ := by positivity
  dsimp only
  refine ⟨by simpa [c₀, mul_assoc] using hε_pos, ?_⟩
  rw [isSmallSetDoeblinMinorized_iff]
  refine ⟨by simpa [c₀, mul_assoc] using hε_pos.le, hprob, fun x hx B hB ↦ ?_⟩
  have hx_norm : ‖x‖ ≤ R := by
    by_contra hlt; rw [not_le] at hlt
    have h0 := hR_supp x hlt; rw [Set.mem_ofPred_eq, h0] at hx; exact lt_irrefl 0 hx
  have hinv_psd := inv_sub_posSemidef_of_sub_smul_one hμ₁ hS_lo
  have hdet_le : S.det ≤ μ₂ ^ Fintype.card ι := by
    rw [hSdef.isHermitian.det_eq_prod_eigenvalues]
    have heig_le : ∀ i : ι, hSdef.isHermitian.eigenvalues i ≤ μ₂ := fun i ↦ by
      let v : EuclideanSpace ℝ ι := hSdef.isHermitian.eigenvectorBasis i
      have hvS : ⟪v, S.toEuclideanLin v⟫ = hSdef.isHermitian.eigenvalues i := by
        rw [hSdef.isHermitian.eigenvalues_eq i, RCLike.re_to_real]
        simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, star_trivial]
        dsimp only [v]
        rw [dotProduct_comm]
      linarith [inner_toEuclideanLin_le_of_smul_one_sub hS_hi v, hvS,
        show μ₂ * ‖v‖ ^ 2 = μ₂ by
          rw [hSdef.isHermitian.eigenvectorBasis.orthonormal.1 i, one_pow, mul_one]]
    calc ∏ i : ι, hSdef.isHermitian.eigenvalues i
        ≤ ∏ _i : ι, μ₂ :=
          Finset.prod_le_prod₀ (fun i _ ↦ (hSdef.eigenvalues_pos i).le) fun i _ ↦ heig_le i
      _ = μ₂ ^ Fintype.card ι := by simp
  have hdet_rpow : μ₂ ^ (-(Fintype.card ι : ℝ) / 2) ≤ S.det ^ (-(1 : ℝ) / 2) := by
    rw [show μ₂ ^ (-(Fintype.card ι : ℝ) / 2) = (μ₂ ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) by
      rw [← Real.rpow_natCast μ₂ (Fintype.card ι), ← Real.rpow_mul hμ₂.le]; congr 1; ring]
    exact Real.rpow_le_rpow_of_nonpos hSdef.det_pos hdet_le (by norm_num)
  let p : EuclideanSpace ℝ ι → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (πHat z)
  let q : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ≥0∞ :=
    fun z w ↦ ENNReal.ofReal (covGaussianRWStepPDF S z w)
  have hp : Measurable p := hπ.ennreal_ofReal
  have hq : Measurable (Function.uncurry q) :=
    (measurable_uncurry_covGaussianRWStepPDF S).ennreal_ofReal
  have hε_eq :
      ENNReal.ofReal (((∫ z, πHat z ∂volume) / M_π) *
          (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
          μ₂ ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-2 * R ^ 2 / μ₁)) *
        normalizedDensityMeasure volume p B =
        ∫⁻ y in B, ENNReal.ofReal (c₀ * (πHat y / M_π)) ∂volume := by
    rw [show ((∫ z, πHat z ∂volume) / M_π) * (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
        μ₂ ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-2 * R ^ 2 / μ₁) =
        ((∫ z, πHat z ∂volume) / M_π) * c₀ by dsimp only [c₀]; ring,
      normalizedDensityMeasure_apply volume p hB, hZ_eq,
      ← ENNReal.ofReal_inv_of_pos hπ_int_pos, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      show (((∫ z, πHat z ∂volume) / M_π) * c₀) * (∫ z, πHat z ∂volume)⁻¹ = c₀ / M_π by
        field_simp [hπ_int_pos.ne', hM_pos.ne'],
      ← lintegral_const_mul _ hp]
    refine setLIntegral_congr_fun hB fun y _ ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  rw [hε_eq, covGaussianRWMHKernel_def,
    mhKernel_apply volume hp hq (fun _ _ ↦ ENNReal.ofReal_ne_top) x, add_apply]
  refine le_trans ?_ le_self_add
  rw [withDensity_apply _ hB, setLIntegral_withDensity_eq_setLIntegral_mul volume
    hq.of_uncurry_left (measurable_uncurry_mhAcceptProb hp hq).of_uncurry_left hB]
  refine setLIntegral_mono' hB fun y _ ↦ ?_
  by_cases hy0 : πHat y ≤ 0
  · simp [le_antisymm hy0 (hπ_nonneg y)]
  · rw [not_le] at hy0
    have hy_norm : ‖y‖ ≤ R := by by_contra hlt; rw [not_le] at hlt; linarith [hR_supp y hlt]
    have hsq : ‖y - x‖ ^ 2 ≤ (2 * R) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (y - x), (norm_nonneg y).trans hy_norm])
        (by linarith [norm_sub_le y x])
    have hquad_le : ⟪y - x, S⁻¹.toEuclideanLin (y - x)⟫ ≤ 4 * R ^ 2 / μ₁ := by
      have h1 := inner_toEuclideanLin_le_of_smul_one_sub hinv_psd (y - x)
      have h2 := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hμ₁.le)
      linarith [show μ₁⁻¹ * (2 * R) ^ 2 = 4 * R ^ 2 / μ₁ by ring]
    have hexp_ge : Real.exp (-2 * R ^ 2 / μ₁) ≤
        Real.exp (-⟪y - x, S⁻¹.toEuclideanLin (y - x)⟫ / 2) := by
      refine Real.exp_le_exp.mpr ?_
      linarith [show -((4 * R ^ 2 / μ₁) / 2) = -2 * R ^ 2 / μ₁ by ring]
    have hq_ge : c₀ ≤ covGaussianRWStepPDF S x y := by
      simp only [covGaussianRWStepPDF_apply,
        TauCeti.Probability.multivariateGaussianPDFReal_def, c₀]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hdet_rpow (by positivity)) hexp_ge
        (by positivity) (mul_nonneg (by positivity) (Real.rpow_nonneg hSdef.det_pos.le _))
    have hacc_ge : ENNReal.ofReal (πHat y / M_π) ≤ mhAcceptProb p q x y := by
      have hpx0 : p x ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hx
      rw [mhAcceptProb_eq_targetRatioAcceptProb_of_symm
        (by simp only [q, covGaussianRWStepPDF_symm])
        (ENNReal.ofReal_pos.mpr (covGaussianRWStepPDF_pos hSdef x y)) ENNReal.ofReal_ne_top,
        targetRatioAcceptProb_of_ne_zero hpx0]
      refine le_min (ENNReal.ofReal_le_one.mpr ((div_le_one hM_pos).mpr (hπ_le y))) ?_
      rw [← ENNReal.ofReal_div_of_pos hx, ENNReal.ofReal_le_ofReal_iff (div_nonneg hy0.le hx.le)]
      exact div_le_div_of_nonneg_left hy0.le hx (hπ_le x)
    calc ENNReal.ofReal (c₀ * (πHat y / M_π))
        = ENNReal.ofReal c₀ * ENNReal.ofReal (πHat y / M_π) := ENNReal.ofReal_mul hc₀_pos.le
      _ ≤ q x y * mhAcceptProb p q x y := mul_le_mul' (ENNReal.ofReal_le_ofReal hq_ge) hacc_ge

end DoeblinMinorization

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness**: on `EuclideanSpace ℝ (Fin 2)` with the compactly supported indicator
target on `[-1, 1]^2` and distinct non-scalar positive-definite covariance matrices
`S₁ = diag(2, 3)` and `S₂ = diag(2, 4)`, both the TV-Lipschitz bound (Proposition 26(i)) and
uniform small-set Doeblin minorization (Theorem 7) hold with `0 < ε`. -/
theorem exists_covGaussianRWMHKernel_doeblin_witness :
    ∃ (πHat : EuclideanSpace ℝ (Fin 2) → ℝ) (S₁ S₂ : Matrix (Fin 2) (Fin 2) ℝ)
      (μ₁ μ₂ M_π R ε : ℝ),
      0 < μ₁ ∧ μ₁ ≤ μ₂ ∧ 0 < M_π ∧ 0 < R ∧ 0 < ε ∧ Measurable πHat ∧
      (∀ x, R < ‖x‖ → πHat x = 0) ∧
      (∀ c : ℝ, S₁ ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      (∀ x, tvDist (covGaussianRWMHKernel πHat S₁ x) (covGaussianRWMHKernel πHat S₂ x) ≤
        (Real.sqrt (μ₂ / 2) / (μ₁ * Real.sqrt μ₁)) *
          Real.sqrt (∑ i, ∑ j, (S₁ i j - S₂ i j) ^ 2)) ∧
      IsSmallSetDoeblinMinorized (covGaussianRWMHKernel πHat S₁) {x | 0 < πHat x} ε
        (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (πHat x))) := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i : Fin 2, x i ∈ Set.Icc (-1 : ℝ) 1}
  have hB_meas : MeasurableSet B := by
    rw [show B = ⋂ i : Fin 2, {x : EuclideanSpace ℝ (Fin 2) | x i ∈ Set.Icc (-1 : ℝ) 1} by
      ext x; simp [B]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_Icc.preimage (by fun_prop)
  let πHat : EuclideanSpace ℝ (Fin 2) → ℝ := B.indicator 1
  have hπ_meas : Measurable πHat := measurable_const.indicator hB_meas
  let S₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
  let S₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 4]
  have hS₁_lo : (S₁ - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
    rw [show S₁ - (1 : ℝ) • 1 = Matrix.diagonal ![1, 2] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S₁] <;> norm_num]
    exact Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hS₁_hi : ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - S₁).PosSemidef := by
    rw [show (4 : ℝ) • 1 - S₁ = Matrix.diagonal ![2, 1] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S₁] <;> norm_num]
    exact Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hS₂_lo : (S₂ - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
    rw [show S₂ - (1 : ℝ) • 1 = Matrix.diagonal ![1, 3] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S₂] <;> norm_num]
    exact Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hS₂_hi : ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - S₂).PosSemidef := by
    rw [show (4 : ℝ) • 1 - S₂ = Matrix.diagonal ![2, 0] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S₂]; norm_num]
    exact Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hnonscalar : ∀ c : ℝ, S₁ ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun c hc ↦ by
    have h0 := congrFun (congrFun hc 0) 0; have h1 := congrFun (congrFun hc 1) 1
    simp [S₁] at h0 h1; linarith
  have hπ_nonneg : ∀ x, 0 ≤ πHat x := Set.indicator_nonneg (fun _ _ ↦ zero_le_one)
  have hπ_le : ∀ x, πHat x ≤ 1 := fun x ↦ by by_cases hx : x ∈ B <;> simp [πHat, hx]
  have hR_supp : ∀ x, (2 : ℝ) < ‖x‖ → πHat x = 0 := fun x hx ↦ by
    by_cases hxB : x ∈ B
    · exfalso
      have hsq : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
      nlinarith [(hxB 0).1, (hxB 0).2, (hxB 1).1, (hxB 1).2]
    · simp [πHat, hxB]
  have hvolB : (volume : Measure (EuclideanSpace ℝ (Fin 2))) B = 4 := by
    have hmp : MeasurePreserving ⇑(MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) volume volume := by
      simpa [MeasurableEquiv.coe_toLp] using PiLp.volume_preserving_toLp (Fin 2)
    have hpre : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) ⁻¹' B =
        Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1) := by
      ext y; simp [B, Fin.forall_fin_two, Pi.le_def]; tauto
    rw [← hmp.measure_preimage hB_meas.nullMeasurableSet, hpre, MeasureTheory.volume_pi_pi,
      Fin.prod_univ_two, Real.volume_Icc]
    norm_num
  have hπ_int_pos : 0 < ∫ x, πHat x ∂volume := by
    rw [MeasureTheory.integral_indicator_one hB_meas, Measure.real_def, hvolB]; norm_num
  obtain ⟨hε_pos, hdoeb⟩ := isSmallSetDoeblinMinorized_covGaussianRWMHKernel hπ_meas
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 4)
    hπ_nonneg hπ_le hπ_int_pos hR_supp hS₁_lo hS₁_hi
  refine ⟨πHat, S₁, S₂, 1, 4, 1, 2, _, by norm_num, by norm_num, by norm_num, by norm_num,
    hε_pos, hπ_meas, hR_supp, hnonscalar, ?_, hdoeb⟩
  exact fun x ↦ tvDist_covGaussianRWMHKernel_le_frobenius hπ_meas (by norm_num) (by norm_num)
    hS₁_lo hS₁_hi hS₂_lo hS₂_hi x

private lemma multivariateGaussian_finOne_ball_real {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
        ((k * r) • (1 : Matrix (Fin 1) (Fin 1) ℝ))).real
        {x | x 0 ∈ Set.Icc (-Real.sqrt r) (Real.sqrt r)} =
      ∫ u in Set.Icc (-1 : ℝ) 1,
        (2 * Real.pi) ^ (-(1 : ℝ) / 2) * k ^ (-(1 : ℝ) / 2) * Real.exp (-u ^ 2 / (2 * k)) := by
  let S := (k * r) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hS : S.PosDef := Matrix.PosDef.one.smul (mul_pos hk hr)
  let B : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (-Real.sqrt r) (Real.sqrt r)}
  have hB : MeasurableSet B := measurableSet_Icc.preimage (by fun_prop)
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  let φ : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans e
  have htoLp : MeasurePreserving ⇑(MeasurableEquiv.toLp 2 (Fin 1 → ℝ)) volume volume := by
    simpa [MeasurableEquiv.coe_toLp] using PiLp.volume_preserving_toLp (Fin 1)
  have hφ_mp : MeasurePreserving φ volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp
      (MeasurePreserving.symm (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)) htoLp)
  have hφ_eq : ∀ x : EuclideanSpace ℝ (Fin 1), φ x = x 0 := fun x ↦ by
    simp [φ, e, Fin.default_eq_zero]
  have hB_pre : φ ⁻¹' Set.Icc (-Real.sqrt r) (Real.sqrt r) = B := by ext x; simp [hφ_eq, B]
  let g : ℝ → ℝ := fun u ↦
    (2 * Real.pi) ^ (-(1 : ℝ) / 2) * k ^ (-(1 : ℝ) / 2) * Real.exp (-u ^ 2 / (2 * k))
  have hinv : S⁻¹ = (k * r)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [S]
  have hdens : ∀ x : EuclideanSpace ℝ (Fin 1),
      TauCeti.Probability.multivariateGaussianPDF 0 S x =
        ENNReal.ofReal ((Real.sqrt r)⁻¹ * g (φ x / Real.sqrt r)) := fun x ↦ by
    have hquad : ⟪x, S⁻¹.toEuclideanLin x⟫ = (φ x / Real.sqrt r) ^ 2 / k := by
      simp only [hinv, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.smul_mulVec, Matrix.one_mulVec, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul,
        hφ_eq]
      field_simp [hk.ne', hr.ne']; rw [Real.sq_sqrt hr.le]; ring
    have hr_pow : (k * r) ^ (-(1 : ℝ) / 2) = k ^ (-(1 : ℝ) / 2) * (Real.sqrt r)⁻¹ := by
      rw [Real.mul_rpow hk.le hr.le, Real.sqrt_eq_rpow, ← Real.rpow_neg hr.le]; congr 2; ring
    simp only [TauCeti.Probability.multivariateGaussianPDF_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin, Nat.cast_one,
      sub_zero, show S.det = k * r by simp [S], hquad, hr_pow]
    congr 1; dsimp only [g]
    rw [show -((φ x / Real.sqrt r) ^ 2 / k) / 2 = -(φ x / Real.sqrt r) ^ 2 / (2 * k) by ring]
    ring
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hg_cont : Continuous (fun u : ℝ ↦ (Real.sqrt r)⁻¹ * g (u / Real.sqrt r)) := by
    dsimp only [g]; fun_prop
  have hlint : ∫⁻ x in B, TauCeti.Probability.multivariateGaussianPDF 0 S x ∂volume =
      ENNReal.ofReal (∫ u in Set.Icc (-1 : ℝ) 1, g u) := by
    simp_rw [hdens]
    rw [← hB_pre, hφ_mp.setLIntegral_comp_preimage_emb φ.measurableEmbedding
      (fun u ↦ ENNReal.ofReal ((Real.sqrt r)⁻¹ * g (u / Real.sqrt r)))
      (Set.Icc (-Real.sqrt r) (Real.sqrt r)),
      ← ofReal_integral_eq_lintegral_ofReal hg_cont.continuousOn.integrableOn_Icc
        (ae_of_all _ fun u ↦ mul_nonneg (inv_nonneg.mpr hsr.le) (by dsimp only [g]; positivity))]
    congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div g hsr.ne',
      smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hsr.ne', one_mul,
      neg_div, div_self hsr.ne', intervalIntegral.integral_of_le (by norm_num),
      ← integral_Icc_eq_integral_Ioc]
  rw [Measure.real, TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0,
    withDensity_apply _ hB, hlint, ENNReal.toReal_ofReal]
  exact setIntegral_nonneg measurableSet_Icc fun u _ ↦ by dsimp only [g]; positivity

/-- **Sharpness witness for the `μ₁ > 0` lower bound**: on `EuclideanSpace ℝ (Fin 1)`,
`tvDist N(0, r • 1) N(0, (2 * r) • 1) ≥ c > 0` for all `r > 0`, while `‖r • 1 - 2r • 1‖_F → 0`
as `r → 0+`. -/
theorem exists_tvDist_covGaussian_unbounded_without_lower_bound :
    ∃ c : ℝ, 0 < c ∧
      (∀ r : ℝ, 0 < r →
        ((r • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef ∧
          ((2 * r) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef ∧
          c ≤ tvDist (multivariateGaussian 0 (r • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
            (multivariateGaussian 0 ((2 * r) • (1 : Matrix (Fin 1) (Fin 1) ℝ))))) ∧
      ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧
        Real.sqrt (∑ i, ∑ j,
          ((r • (1 : Matrix (Fin 1) (Fin 1) ℝ) - (2 * r) • 1) i j) ^ 2) < δ := by
  let g₁ : ℝ → ℝ := fun u ↦ (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-u ^ 2 / 2)
  let g₂ : ℝ → ℝ :=
    fun u ↦ (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 : ℝ) ^ (-(1 : ℝ) / 2) * Real.exp (-u ^ 2 / 4)
  let c : ℝ := ∫ u in Set.Icc (-1 : ℝ) 1, (g₁ u - g₂ u)
  have hg_cont : Continuous (fun u : ℝ ↦ g₁ u - g₂ u) := by fun_prop
  have hg_pos : ∀ u ∈ Set.Icc (-1 : ℝ) 1, 0 < g₁ u - g₂ u := fun u hu ↦ by
    have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
    have h4 : (Real.exp (1 / 4 : ℝ)) ^ 4 < 2 ^ 2 := by
      rw [← Real.exp_natCast_mul]; norm_num; exact Real.exp_one_lt_d9.trans (by norm_num)
    have he14 : Real.exp (1 / 4 : ℝ) < Real.sqrt 2 := by
      have hsq2 : (Real.exp (1 / 4 : ℝ)) ^ 2 < 2 := by nlinarith [Real.exp_pos (1 / 4 : ℝ)]
      have h2eq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.exp_pos (1 / 4 : ℝ), Real.sqrt_nonneg 2]
    have hsub_pos : (2 : ℝ) ^ (-(1 : ℝ) / 2) < Real.exp (-u ^ 2 / 4) := by
      rw [show (2 : ℝ) ^ (-(1 : ℝ) / 2) = (Real.sqrt 2)⁻¹ by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num)]; congr 1; ring]
      exact lt_of_lt_of_le (by rw [Real.exp_neg]; exact inv_strictAnti₀ (Real.exp_pos _) he14)
        (Real.exp_le_exp.mpr (by linarith))
    have hdiff_eq : g₁ u - g₂ u = (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-u ^ 2 / 4) *
        (Real.exp (-u ^ 2 / 4) - (2 : ℝ) ^ (-(1 : ℝ) / 2)) := by
      dsimp only [g₁, g₂]
      rw [show Real.exp (-u ^ 2 / 2) = Real.exp (-u ^ 2 / 4) * Real.exp (-u ^ 2 / 4) by
        rw [← Real.exp_add]; congr 1; ring]
      ring
    rw [hdiff_eq]; exact mul_pos (by positivity) (sub_pos.mpr hsub_pos)
  have hc_pos : 0 < c := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae]
    · exact lt_of_lt_of_le (by rw [Real.volume_Icc]; norm_num)
        (measure_mono fun u hu ↦ ⟨(hg_pos u hu).ne', hu⟩)
    · exact ae_restrict_of_forall_mem measurableSet_Icc fun u hu ↦ (hg_pos u hu).le
    · exact hg_cont.continuousOn.integrableOn_Icc
  refine ⟨c, hc_pos, fun r hr ↦ ?_, fun δ hδ ↦ ?_⟩
  · have hS₁ : (r • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := Matrix.PosDef.one.smul hr
    have hS₂ : ((2 * r) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
      Matrix.PosDef.one.smul (by positivity)
    refine ⟨hS₁, hS₂, ?_⟩
    let B : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (-Real.sqrt r) (Real.sqrt r)}
    have hB : MeasurableSet B := measurableSet_Icc.preimage (by fun_prop)
    have hμ₁_eq : (multivariateGaussian 0 (r • (1 : Matrix (Fin 1) (Fin 1) ℝ))).real B =
        ∫ u in Set.Icc (-1 : ℝ) 1, g₁ u := by
      have hm1 := multivariateGaussian_finOne_ball_real one_pos hr
      rw [one_mul] at hm1; simpa [B, g₁] using hm1
    have hμ₂_eq : (multivariateGaussian 0 ((2 * r) • (1 : Matrix (Fin 1) (Fin 1) ℝ))).real B =
        ∫ u in Set.Icc (-1 : ℝ) 1, g₂ u := by
      have hm2 := multivariateGaussian_finOne_ball_real two_pos hr
      convert hm2 using 1
      refine setIntegral_congr_fun measurableSet_Icc fun u _ ↦ ?_
      dsimp only [g₂]; norm_num
    have hc_eq :
        (multivariateGaussian 0 (r • (1 : Matrix (Fin 1) (Fin 1) ℝ))).real B -
          (multivariateGaussian 0 ((2 * r) • (1 : Matrix (Fin 1) (Fin 1) ℝ))).real B = c := by
      rw [hμ₁_eq, hμ₂_eq, ← integral_sub
        (by fun_prop : Continuous g₁).continuousOn.integrableOn_Icc
        (by fun_prop : Continuous g₂).continuousOn.integrableOn_Icc]
    calc c ≤ |c| := le_abs_self c
      _ = |(multivariateGaussian 0 (r • (1 : Matrix (Fin 1) (Fin 1) ℝ))).real B -
            (multivariateGaussian 0 ((2 * r) • (1 : Matrix (Fin 1) (Fin 1) ℝ))).real B| := by
          rw [hc_eq]
      _ ≤ tvDist (multivariateGaussian 0 (r • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
            (multivariateGaussian 0 ((2 * r) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) :=
          MeasureTheory.abs_measureReal_sub_le_tvDist hB
  · refine ⟨δ / 2, by positivity, ?_⟩
    have hfro : Real.sqrt (∑ i, ∑ j,
        (((δ / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - (2 * (δ / 2)) • 1) i j) ^ 2) = δ / 2 := by
      have hsq : Real.sqrt ((δ / 2) ^ 2) = δ / 2 := Real.sqrt_sq (by positivity)
      simpa [show (δ / 2 - 2 * (δ / 2)) ^ 2 = (δ / 2) ^ 2 by ring] using hsq
    linarith

end Witnesses

end ProbabilityTheory

end
