module

public import PaperLib.Statistics.Asymptotic.Contiguity.Basic
public import PaperLib.Statistics.Asymptotic.Contiguity.LeCamFirst
public import PaperLib.Statistics.Asymptotic.Contiguity.LeCamThird

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Local Asymptotic Normality, Mutual Contiguity, and Shifted Central Score Law

Local asymptotic normality (LAN), introduced by Le Cam (1960), approximates the local
log-likelihood ratios `Λ i h` of a statistical experiment family `P i (θ₀ + (r i)⁻¹ • h)` by the
quadratic expansion `⟪h, Δ i ω⟫ - (1 / 2) * ⟪h, I₀_mat.toEuclideanLin h⟫ + R_i(h)` of a Gaussian
shift experiment with central score `Δ` and symmetric positive semidefinite Fisher information
matrix `I₀_mat`. Within a LAN experiment, local alternatives are mutually contiguous with the base
law (and hence pairwise mutually contiguous), the central score shifts linearly by
`I₀_mat.toEuclideanLin h` under `P i (θ₀ + (r i)⁻¹ • h)`, and pairwise log-likelihood ratios satisfy
a shifted quadratic score expansion.

## Main declarations

* `ProbabilityTheory.HasLAN`, `ProbabilityTheory.hasLAN_def`, `ProbabilityTheory.hasLAN_iff`,
  `ProbabilityTheory.HasLAN.of_tendstoInDistribution`: local asymptotic normality of a parametric
  probability measure family `P` at `θ₀` with rate `r`, central score `Δ`, log-likelihood ratios
  `Λ`, and Fisher information matrix `I₀_mat`.
* `ProbabilityTheory.IsLocallyRegularEstimator`, `ProbabilityTheory.isLocallyRegularEstimator_def`,
  `ProbabilityTheory.isLocallyRegularEstimator_iff`,
  `ProbabilityTheory.isLocallyRegularEstimator_id_iff`: local regularity of an estimator family `T`
  for a target map `ψ` at `θ₀` with rate `r` and limiting law `M`.
* `ProbabilityTheory.HasLAN.tendstoInDistribution_llr`,
  `ProbabilityTheory.HasLAN.isMutuallyContiguous_base`,
  `ProbabilityTheory.HasLAN.isMutuallyContiguous`,
  `ProbabilityTheory.HasLAN.tendstoInDistribution_score_shift`,
  `ProbabilityTheory.HasLAN.llr_sub_algebraic_eq`,
  `ProbabilityTheory.HasLAN.tendsto_measureReal_llr_sub_remainder`: Gaussian log-likelihood limit,
  mutual contiguity of local perturbations, shifted central score law, and pairwise log-likelihood
  quadratic expansion under local alternatives.
* `ProbabilityTheory.exists_gaussian_shift_lan_and_regular_estimator_witness`: active
  `[Nontrivial]` 2D Gaussian shift LAN model on `EuclideanSpace ℝ (Fin 2)` exhibiting both positive
  and negative witnesses for `HasLAN` and `IsLocallyRegularEstimator`.
-/

@[expose] public section

open BoundedContinuousFunction Complex Filter Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Local Asymptotic Normality and Locally Regular Estimators -/

section HasLANDefs

variable {ι I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
  {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- A parametric probability experiment family `P : (i : ι) → EuclideanSpace ℝ I₀ → Measure (Ω i)`
satisfies **local asymptotic normality (LAN)** along `l` at `θ₀` with scaling rate `r`, central
score sequence `Δ`, log-likelihood ratios `Λ`, and Fisher information matrix `I₀_mat` if `I₀_mat`
is positive semidefinite, `r i > 0` eventually with `r i → +∞`, `Δ` is a.e.-measurable under all
local perturbations and converges in distribution under `P · θ₀` to
`multivariateGaussian 0 I₀_mat`, and for each direction `h`, `P i (θ₀ + (r i)⁻¹ • h) ≪ P i θ₀`
eventually with Radon–Nikodym density `Real.exp (Λ i h ω)` and quadratic score expansion remainder
converging to `0` in `(P i θ₀)`-probability along `l`. -/
def HasLAN (l : Filter ι) (P : (i : ι) → EuclideanSpace ℝ I₀ → Measure (Ω i))
    [∀ i θ, IsProbabilityMeasure (P i θ)] (θ₀ : EuclideanSpace ℝ I₀) (r : ι → ℝ)
    (Δ : (i : ι) → Ω i → EuclideanSpace ℝ I₀)
    (Λ : (i : ι) → EuclideanSpace ℝ I₀ → Ω i → ℝ) (I₀_mat : Matrix I₀ I₀ ℝ) : Prop :=
  I₀_mat.PosSemidef ∧
    (∀ᶠ i in l, 0 < r i) ∧
    Tendsto r l atTop ∧
    TendstoInDistribution Δ l (id : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀)
      (fun i ↦ P i θ₀) (multivariateGaussian 0 I₀_mat) ∧
    (∀ h : EuclideanSpace ℝ I₀, ∀ i, AEMeasurable (Δ i) (P i (θ₀ + (r i)⁻¹ • h))) ∧
    (∀ h : EuclideanSpace ℝ I₀, ∀ i, AEMeasurable (Λ i h) (P i θ₀)) ∧
    (∀ h : EuclideanSpace ℝ I₀, ∀ᶠ i in l, P i (θ₀ + (r i)⁻¹ • h) ≪ P i θ₀) ∧
    (∀ h : EuclideanSpace ℝ I₀, ∀ᶠ i in l,
      (fun ω ↦ ((P i (θ₀ + (r i)⁻¹ • h)).rnDeriv (P i θ₀) ω).toReal) =ᵐ[P i θ₀]
        fun ω ↦ Real.exp (Λ i h ω)) ∧
    (∀ h : EuclideanSpace ℝ I₀, ∀ ε > 0,
      Tendsto (fun i ↦ (P i θ₀).real
        {ω | ε ≤ |Λ i h ω - (⟪h, Δ i ω⟫ - (1 / 2) * ⟪h, I₀_mat.toEuclideanLin h⟫)|}) l (𝓝 0))

/-- Unfolding lemma for `HasLAN`. -/
theorem hasLAN_def (l : Filter ι) (P : (i : ι) → EuclideanSpace ℝ I₀ → Measure (Ω i))
    [∀ i θ, IsProbabilityMeasure (P i θ)] (θ₀ : EuclideanSpace ℝ I₀) (r : ι → ℝ)
    (Δ : (i : ι) → Ω i → EuclideanSpace ℝ I₀)
    (Λ : (i : ι) → EuclideanSpace ℝ I₀ → Ω i → ℝ) (I₀_mat : Matrix I₀ I₀ ℝ) :
    HasLAN l P θ₀ r Δ Λ I₀_mat =
      (I₀_mat.PosSemidef ∧
        (∀ᶠ i in l, 0 < r i) ∧
        Tendsto r l atTop ∧
        TendstoInDistribution Δ l (id : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀)
          (fun i ↦ P i θ₀) (multivariateGaussian 0 I₀_mat) ∧
        (∀ h : EuclideanSpace ℝ I₀, ∀ i, AEMeasurable (Δ i) (P i (θ₀ + (r i)⁻¹ • h))) ∧
        (∀ h : EuclideanSpace ℝ I₀, ∀ i, AEMeasurable (Λ i h) (P i θ₀)) ∧
        (∀ h : EuclideanSpace ℝ I₀, ∀ᶠ i in l, P i (θ₀ + (r i)⁻¹ • h) ≪ P i θ₀) ∧
        (∀ h : EuclideanSpace ℝ I₀, ∀ᶠ i in l,
          (fun ω ↦ ((P i (θ₀ + (r i)⁻¹ • h)).rnDeriv (P i θ₀) ω).toReal) =ᵐ[P i θ₀]
            fun ω ↦ Real.exp (Λ i h ω)) ∧
        (∀ h : EuclideanSpace ℝ I₀, ∀ ε > 0,
          Tendsto (fun i ↦ (P i θ₀).real
            {ω | ε ≤ |Λ i h ω - (⟪h, Δ i ω⟫ - (1 / 2) * ⟪h, I₀_mat.toEuclideanLin h⟫)|})
            l (𝓝 0))) := by rfl

/-- Characterization of `HasLAN`. -/
@[simp, grind =]
theorem hasLAN_iff {l : Filter ι} {P : (i : ι) → EuclideanSpace ℝ I₀ → Measure (Ω i)}
    [∀ i θ, IsProbabilityMeasure (P i θ)] {θ₀ : EuclideanSpace ℝ I₀} {r : ι → ℝ}
    {Δ : (i : ι) → Ω i → EuclideanSpace ℝ I₀}
    {Λ : (i : ι) → EuclideanSpace ℝ I₀ → Ω i → ℝ} {I₀_mat : Matrix I₀ I₀ ℝ} :
    HasLAN l P θ₀ r Δ Λ I₀_mat ↔
      I₀_mat.PosSemidef ∧
        (∀ᶠ i in l, 0 < r i) ∧
        Tendsto r l atTop ∧
        TendstoInDistribution Δ l (id : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀)
          (fun i ↦ P i θ₀) (multivariateGaussian 0 I₀_mat) ∧
        (∀ h : EuclideanSpace ℝ I₀, ∀ i, AEMeasurable (Δ i) (P i (θ₀ + (r i)⁻¹ • h))) ∧
        (∀ h : EuclideanSpace ℝ I₀, ∀ i, AEMeasurable (Λ i h) (P i θ₀)) ∧
        (∀ h : EuclideanSpace ℝ I₀, ∀ᶠ i in l, P i (θ₀ + (r i)⁻¹ • h) ≪ P i θ₀) ∧
        (∀ h : EuclideanSpace ℝ I₀, ∀ᶠ i in l,
          (fun ω ↦ ((P i (θ₀ + (r i)⁻¹ • h)).rnDeriv (P i θ₀) ω).toReal) =ᵐ[P i θ₀]
            fun ω ↦ Real.exp (Λ i h ω)) ∧
        (∀ h : EuclideanSpace ℝ I₀, ∀ ε > 0,
          Tendsto (fun i ↦ (P i θ₀).real
            {ω | ε ≤ |Λ i h ω - (⟪h, Δ i ω⟫ - (1 / 2) * ⟪h, I₀_mat.toEuclideanLin h⟫)|})
            l (𝓝 0)) := Iff.rfl

namespace HasLAN

variable {l : Filter ι} {P : (i : ι) → EuclideanSpace ℝ I₀ → Measure (Ω i)}
  [∀ i θ, IsProbabilityMeasure (P i θ)] {θ₀ : EuclideanSpace ℝ I₀} {r : ι → ℝ}
  {Δ : (i : ι) → Ω i → EuclideanSpace ℝ I₀}
  {Λ : (i : ι) → EuclideanSpace ℝ I₀ → Ω i → ℝ} {I₀_mat : Matrix I₀ I₀ ℝ}

/-- The Fisher information matrix `I₀_mat` of a LAN experiment is positive semidefinite. -/
theorem posSemidef (hLAN : HasLAN l P θ₀ r Δ Λ I₀_mat) : I₀_mat.PosSemidef := hLAN.1

/-- Over `ℝ`, positive semidefiniteness of `I₀_mat` in `HasLAN` automatically implies symmetry. -/
theorem isSymm (hLAN : HasLAN l P θ₀ r Δ Λ I₀_mat) : I₀_mat.IsSymm := by
  simpa [Matrix.isHermitian_iff_isSymm] using hLAN.posSemidef.isHermitian

/-- Eventual positivity `0 < r i` of the LAN scaling rate along `l`. -/
theorem eventually_pos (hLAN : HasLAN l P θ₀ r Δ Λ I₀_mat) : ∀ᶠ i in l, 0 < r i := hLAN.2.1

/-- Divergence `r i → +∞` of the LAN scaling rate along `l`. -/
theorem tendsto_rate (hLAN : HasLAN l P θ₀ r Δ Λ I₀_mat) : Tendsto r l atTop := hLAN.2.2.1

/-- Central score convergence in distribution under `P · θ₀` to `multivariateGaussian 0 I₀_mat`. -/
theorem tendstoInDistribution_id (hLAN : HasLAN l P θ₀ r Δ Λ I₀_mat) :
    TendstoInDistribution Δ l (id : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀)
      (fun i ↦ P i θ₀) (multivariateGaussian 0 I₀_mat) := hLAN.2.2.2.1

/-- Almost-everywhere measurability of `Δ i` under every local alternative
`P i (θ₀ + (r i)⁻¹ • h)`. -/
theorem aemeasurable_score_local (hLAN : HasLAN l P θ₀ r Δ Λ I₀_mat)
    (h : EuclideanSpace ℝ I₀) (i : ι) :
    AEMeasurable (Δ i) (P i (θ₀ + (r i)⁻¹ • h)) := hLAN.2.2.2.2.1 h i

/-- Almost-everywhere measurability of `Δ i` under the base law `P i θ₀`. -/
theorem aemeasurable_score_base (hLAN : HasLAN l P θ₀ r Δ Λ I₀_mat) (i : ι) :
    AEMeasurable (Δ i) (P i θ₀) := hLAN.tendstoInDistribution_id.forall_aemeasurable i

/-- Almost-everywhere measurability of `Λ i h` under the base law `P i θ₀`. -/
theorem aemeasurable_llr (hLAN : HasLAN l P θ₀ r Δ Λ I₀_mat)
    (h : EuclideanSpace ℝ I₀) (i : ι) :
    AEMeasurable (Λ i h) (P i θ₀) := hLAN.2.2.2.2.2.1 h i

/-- Eventual absolute continuity `P i (θ₀ + (r i)⁻¹ • h) ≪ P i θ₀` along `l`. -/
theorem eventually_ac (hLAN : HasLAN l P θ₀ r Δ Λ I₀_mat) (h : EuclideanSpace ℝ I₀) :
    ∀ᶠ i in l, P i (θ₀ + (r i)⁻¹ • h) ≪ P i θ₀ := hLAN.2.2.2.2.2.2.1 h

/-- Eventual Radon–Nikodym representation `(dP_{i,θ₀+r_i⁻¹h}/dP_{i,θ₀}).toReal = exp (Λ i h)`. -/
theorem eventually_rnDeriv (hLAN : HasLAN l P θ₀ r Δ Λ I₀_mat) (h : EuclideanSpace ℝ I₀) :
    ∀ᶠ i in l, (fun ω ↦ ((P i (θ₀ + (r i)⁻¹ • h)).rnDeriv (P i θ₀) ω).toReal) =ᵐ[P i θ₀]
      fun ω ↦ Real.exp (Λ i h ω) := hLAN.2.2.2.2.2.2.2.1 h

/-- Stochastic quadratic expansion remainder convergence to `0` in `P i θ₀`-probability. -/
theorem tendsto_remainder (hLAN : HasLAN l P θ₀ r Δ Λ I₀_mat) (h : EuclideanSpace ℝ I₀)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i θ₀).real
      {ω | ε ≤ |Λ i h ω - (⟪h, Δ i ω⟫ - (1 / 2) * ⟪h, I₀_mat.toEuclideanLin h⟫)|}) l (𝓝 0) :=
  hLAN.2.2.2.2.2.2.2.2 h ε hε

/-- Constructor for `HasLAN` from central score convergence to an arbitrary Gaussian limit random
vector `Z : Ω' → EuclideanSpace ℝ I₀` satisfying `HasLaw Z (multivariateGaussian 0 I₀_mat) P'`. -/
theorem of_tendstoInDistribution {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : Ω' → EuclideanSpace ℝ I₀}
    (hI₀ : I₀_mat.PosSemidef) (hr_pos : ∀ᶠ i in l, 0 < r i) (hr_top : Tendsto r l atTop)
    (hΔ_dist : TendstoInDistribution Δ l Z (fun i ↦ P i θ₀) P')
    (hZ_law : HasLaw Z (multivariateGaussian 0 I₀_mat) P')
    (hΔ_meas : ∀ h : EuclideanSpace ℝ I₀, ∀ i, AEMeasurable (Δ i) (P i (θ₀ + (r i)⁻¹ • h)))
    (hΛ_meas : ∀ h : EuclideanSpace ℝ I₀, ∀ i, AEMeasurable (Λ i h) (P i θ₀))
    (hac : ∀ h : EuclideanSpace ℝ I₀, ∀ᶠ i in l, P i (θ₀ + (r i)⁻¹ • h) ≪ P i θ₀)
    (hrn : ∀ h : EuclideanSpace ℝ I₀, ∀ᶠ i in l,
      (fun ω ↦ ((P i (θ₀ + (r i)⁻¹ • h)).rnDeriv (P i θ₀) ω).toReal) =ᵐ[P i θ₀]
        fun ω ↦ Real.exp (Λ i h ω))
    (hrem : ∀ h : EuclideanSpace ℝ I₀, ∀ ε > 0,
      Tendsto (fun i ↦ (P i θ₀).real
        {ω | ε ≤ |Λ i h ω - (⟪h, Δ i ω⟫ - (1 / 2) * ⟪h, I₀_mat.toEuclideanLin h⟫)|}) l (𝓝 0)) :
    HasLAN l P θ₀ r Δ Λ I₀_mat :=
  ⟨hI₀, hr_pos, hr_top,
    hΔ_dist.congr_map hΔ_dist.forall_aemeasurable aemeasurable_id
      (Eventually.of_forall fun _ ↦ rfl) (hZ_law.map_eq.trans Measure.map_id.symm),
    hΔ_meas, hΛ_meas, hac, hrn, hrem⟩

/-- Transfer central score convergence in `HasLAN` to any target `Z` with law
`multivariateGaussian 0 I₀_mat`. -/
theorem tendstoInDistribution_score {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : Ω' → EuclideanSpace ℝ I₀}
    (hLAN : HasLAN l P θ₀ r Δ Λ I₀_mat)
    (hZ_law : HasLaw Z (multivariateGaussian 0 I₀_mat) P') :
    TendstoInDistribution Δ l Z (fun i ↦ P i θ₀) P' :=
  hLAN.tendstoInDistribution_id.congr_map hLAN.aemeasurable_score_base hZ_law.aemeasurable
    (Eventually.of_forall fun _ ↦ rfl) (Measure.map_id.trans hZ_law.map_eq.symm)

end HasLAN

end HasLANDefs

section RegularEstimatorDefs

variable {ι I₀ K₀ : Type*} [Fintype K₀] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- An estimator family `T : (i : ι) → Ω i → EuclideanSpace ℝ K₀` is **locally regular** at `θ₀`
for target `ψ : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ K₀` along `l` with rate `r` and limiting
probability law `M` if under every local perturbation `P i (θ₀ + (r i)⁻¹ • h)`, the scaled error
`r i • (T i ω - ψ (θ₀ + (r i)⁻¹ • h))` converges in distribution along `l` to `M`. -/
def IsLocallyRegularEstimator (l : Filter ι)
    (P : (i : ι) → EuclideanSpace ℝ I₀ → Measure (Ω i)) [∀ i θ, IsProbabilityMeasure (P i θ)]
    (θ₀ : EuclideanSpace ℝ I₀) (r : ι → ℝ) (ψ : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ K₀)
    (T : (i : ι) → Ω i → EuclideanSpace ℝ K₀) (M : Measure (EuclideanSpace ℝ K₀))
    [IsProbabilityMeasure M] : Prop :=
  ∀ h : EuclideanSpace ℝ I₀,
    TendstoInDistribution (fun i ω ↦ r i • (T i ω - ψ (θ₀ + (r i)⁻¹ • h))) l
      (id : EuclideanSpace ℝ K₀ → EuclideanSpace ℝ K₀) (fun i ↦ P i (θ₀ + (r i)⁻¹ • h)) M

/-- Unfolding lemma for `IsLocallyRegularEstimator`. -/
theorem isLocallyRegularEstimator_def (l : Filter ι)
    (P : (i : ι) → EuclideanSpace ℝ I₀ → Measure (Ω i)) [∀ i θ, IsProbabilityMeasure (P i θ)]
    (θ₀ : EuclideanSpace ℝ I₀) (r : ι → ℝ) (ψ : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ K₀)
    (T : (i : ι) → Ω i → EuclideanSpace ℝ K₀) (M : Measure (EuclideanSpace ℝ K₀))
    [IsProbabilityMeasure M] :
    IsLocallyRegularEstimator l P θ₀ r ψ T M =
      ∀ h : EuclideanSpace ℝ I₀,
        TendstoInDistribution (fun i ω ↦ r i • (T i ω - ψ (θ₀ + (r i)⁻¹ • h))) l
          (id : EuclideanSpace ℝ K₀ → EuclideanSpace ℝ K₀)
          (fun i ↦ P i (θ₀ + (r i)⁻¹ • h)) M := by rfl

/-- Characterization of `IsLocallyRegularEstimator`. -/
@[simp, grind =]
theorem isLocallyRegularEstimator_iff {l : Filter ι}
    {P : (i : ι) → EuclideanSpace ℝ I₀ → Measure (Ω i)} [∀ i θ, IsProbabilityMeasure (P i θ)]
    {θ₀ : EuclideanSpace ℝ I₀} {r : ι → ℝ} {ψ : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ K₀}
    {T : (i : ι) → Ω i → EuclideanSpace ℝ K₀} {M : Measure (EuclideanSpace ℝ K₀)}
    [IsProbabilityMeasure M] :
    IsLocallyRegularEstimator l P θ₀ r ψ T M ↔
      ∀ h : EuclideanSpace ℝ I₀,
        TendstoInDistribution (fun i ω ↦ r i • (T i ω - ψ (θ₀ + (r i)⁻¹ • h))) l
          (id : EuclideanSpace ℝ K₀ → EuclideanSpace ℝ K₀)
          (fun i ↦ P i (θ₀ + (r i)⁻¹ • h)) M := Iff.rfl

/-- Full-parameter specialization (`ψ = id`) of `IsLocallyRegularEstimator`. -/
theorem isLocallyRegularEstimator_id_iff {ι I₀ : Type*} [Fintype I₀]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {l : Filter ι}
    {P : (i : ι) → EuclideanSpace ℝ I₀ → Measure (Ω i)} [∀ i θ, IsProbabilityMeasure (P i θ)]
    {θ₀ : EuclideanSpace ℝ I₀} {r : ι → ℝ}
    {T : (i : ι) → Ω i → EuclideanSpace ℝ I₀} {M : Measure (EuclideanSpace ℝ I₀)}
    [IsProbabilityMeasure M] :
    IsLocallyRegularEstimator l P θ₀ r id T M ↔
      ∀ h : EuclideanSpace ℝ I₀,
        TendstoInDistribution (fun i ω ↦ r i • (T i ω - (θ₀ + (r i)⁻¹ • h))) l
          (id : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀)
          (fun i ↦ P i (θ₀ + (r i)⁻¹ • h)) M := Iff.rfl

/-- Constructor for `IsLocallyRegularEstimator` from convergence in distribution to any random
vector `Y : Ω' → EuclideanSpace ℝ K₀` with `HasLaw Y M P'`. -/
theorem IsLocallyRegularEstimator.of_tendstoInDistribution {l : Filter ι}
    {P : (i : ι) → EuclideanSpace ℝ I₀ → Measure (Ω i)} [∀ i θ, IsProbabilityMeasure (P i θ)]
    {θ₀ : EuclideanSpace ℝ I₀} {r : ι → ℝ} {ψ : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ K₀}
    {T : (i : ι) → Ω i → EuclideanSpace ℝ K₀} {M : Measure (EuclideanSpace ℝ K₀)}
    [IsProbabilityMeasure M] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Y : Ω' → EuclideanSpace ℝ K₀}
    (hY : HasLaw Y M P')
    (hT : ∀ h : EuclideanSpace ℝ I₀,
      TendstoInDistribution (fun i ω ↦ r i • (T i ω - ψ (θ₀ + (r i)⁻¹ • h))) l Y
        (fun i ↦ P i (θ₀ + (r i)⁻¹ • h)) P') :
    IsLocallyRegularEstimator l P θ₀ r ψ T M := fun h ↦
  (hT h).congr_map (hT h).forall_aemeasurable aemeasurable_id
    (Eventually.of_forall fun _ ↦ rfl) (hY.map_eq.trans Measure.map_id.symm)

end RegularEstimatorDefs

/-! ### 2. LAN Log-Likelihood Limit, Mutual Contiguity, and Shifted Central Score Law -/

section LANConsequences

/-- Under `HasLAN`, the Fisher information quadratic form `⟪x, I₀_mat.toEuclideanLin x⟫` is
nonnegative for every direction `x : EuclideanSpace ℝ I₀`. -/
theorem HasLAN.inner_toEuclideanLin_nonneg {ι I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → EuclideanSpace ℝ I₀ → Measure (Ω i)} [∀ i θ, IsProbabilityMeasure (P i θ)]
    {θ₀ : EuclideanSpace ℝ I₀} {r : ι → ℝ} {Δ : (i : ι) → Ω i → EuclideanSpace ℝ I₀}
    {Λ : (i : ι) → EuclideanSpace ℝ I₀ → Ω i → ℝ} {I₀_mat : Matrix I₀ I₀ ℝ}
    (hLAN : HasLAN l P θ₀ r Δ Λ I₀_mat) (x : EuclideanSpace ℝ I₀) :
    0 ≤ ⟪x, I₀_mat.toEuclideanLin x⟫ := by
  rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.inner_toEuclideanCLM]
  exact hLAN.posSemidef.dotProduct_mulVec_nonneg x.ofLp

variable {ι I₀ : Type*} [Fintype I₀] [DecidableEq I₀] {l : Filter ι}
  {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : (i : ι) → EuclideanSpace ℝ I₀ → Measure (Ω i)} [∀ i θ, IsProbabilityMeasure (P i θ)]
  {θ₀ : EuclideanSpace ℝ I₀} {r : ι → ℝ} {Δ : (i : ι) → Ω i → EuclideanSpace ℝ I₀}
  {Λ : (i : ι) → EuclideanSpace ℝ I₀ → Ω i → ℝ} {I₀_mat : Matrix I₀ I₀ ℝ}

namespace HasLAN

/-- **LAN Log-Likelihood Gaussian Limit (Part 1)**: under `HasLAN` along a countably generated
filter `l`, for every local direction `h : EuclideanSpace ℝ I₀`, the log-likelihood ratio
`Λ · h` converges in distribution under `P · θ₀` along `l` to
`gaussianReal (-(1 / 2) * ⟪h, I₀_mat.toEuclideanLin h⟫) ⟨⟪h, I₀_mat.toEuclideanLin h⟫, ...⟩`. -/
theorem tendstoInDistribution_llr [l.IsCountablyGenerated]
    (hLAN : HasLAN l P θ₀ r Δ Λ I₀_mat) (h : EuclideanSpace ℝ I₀) :
    let σ_sq : ℝ≥0 := ⟨⟪h, I₀_mat.toEuclideanLin h⟫, hLAN.inner_toEuclideanLin_nonneg h⟩
    TendstoInDistribution (fun i ω ↦ Λ i h ω) l (id : ℝ → ℝ) (fun i ↦ P i θ₀)
      (gaussianReal (-(1 / 2) * (σ_sq : ℝ)) σ_sq) := by
  intro σ_sq
  let lin_h : EuclideanSpace ℝ I₀ → ℝ := fun z ↦ ⟪h, z⟫ - (1 / 2) * (σ_sq : ℝ)
  have hlin_cont : Continuous lin_h := (continuous_const.inner continuous_id).sub continuous_const
  have hlin_dist : TendstoInDistribution (fun i ω ↦ lin_h (Δ i ω)) l lin_h (fun i ↦ P i θ₀)
      (multivariateGaussian 0 I₀_mat) :=
    hLAN.tendstoInDistribution_id.continuous_comp hlin_cont
  have hproj_law : HasLaw (fun z : EuclideanSpace ℝ I₀ ↦ ⟪z, h⟫) (gaussianReal 0 σ_sq)
      (multivariateGaussian 0 I₀_mat) := by
    have h1 := hasLaw_inner_right_multivariateGaussian hLAN.posSemidef
      (HasLaw.id (μ := multivariateGaussian 0 I₀_mat)) h
    have hv : (⟨h.ofLp ⬝ᵥ I₀_mat.mulVec h.ofLp,
        hLAN.posSemidef.dotProduct_mulVec_nonneg h.ofLp⟩ : ℝ≥0) = σ_sq := by
      ext
      exact (Matrix.inner_toEuclideanCLM I₀_mat h h).symm.trans
        (congrArg (⟪h, ·⟫) (Matrix.toEuclideanCLM_apply I₀_mat h))
    simpa [inner_zero_left, hv] using h1
  have hlin_law : HasLaw lin_h (gaussianReal (-(1 / 2) * (σ_sq : ℝ)) σ_sq)
      (multivariateGaussian 0 I₀_mat) := by
    have hshift := gaussianReal_add_const hproj_law (-(1 / 2) * (σ_sq : ℝ))
    rw [zero_add] at hshift
    have hfun : (fun z : EuclideanSpace ℝ I₀ ↦ ⟪z, h⟫ + -(1 / 2) * (σ_sq : ℝ)) = lin_h := by
      ext z; dsimp [lin_h]; rw [real_inner_comm]; ring
    rwa [hfun] at hshift
  have hlin_id : TendstoInDistribution (fun i ω ↦ lin_h (Δ i ω)) l (id : ℝ → ℝ) (fun i ↦ P i θ₀)
      (gaussianReal (-(1 / 2) * (σ_sq : ℝ)) σ_sq) :=
    hlin_dist.congr_map hlin_dist.forall_aemeasurable aemeasurable_id
      (Eventually.of_forall fun _ ↦ rfl) (hlin_law.map_eq.trans Measure.map_id.symm)
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hlin_id (hLAN.aemeasurable_llr h)
    fun ε hε ↦ ?_
  have hrem := hLAN.tendsto_remainder h hε
  refine hrem.congr fun i ↦ ?_
  refine congrArg (P i θ₀).real ?_; ext ω; rw [mem_ofPred_eq, mem_ofPred_eq, Real.dist_eq]; rfl

/-- Target-law polymorphic form of `ProbabilityTheory.HasLAN.tendstoInDistribution_llr`. -/
theorem tendstoInDistribution_llr_of_hasLaw [l.IsCountablyGenerated]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hLAN : HasLAN l P θ₀ r Δ Λ I₀_mat) (h : EuclideanSpace ℝ I₀)
    (hZ : HasLaw Z (gaussianReal (-(1 / 2) * ⟪h, I₀_mat.toEuclideanLin h⟫)
      ⟨⟪h, I₀_mat.toEuclideanLin h⟫, hLAN.inner_toEuclideanLin_nonneg h⟩) P') :
    TendstoInDistribution (fun i ω ↦ Λ i h ω) l Z (fun i ↦ P i θ₀) P' := by
  let σ_sq : ℝ≥0 := ⟨⟪h, I₀_mat.toEuclideanLin h⟫, hLAN.inner_toEuclideanLin_nonneg h⟩
  have hid : TendstoInDistribution (fun i ω ↦ Λ i h ω) l (id : ℝ → ℝ) (fun i ↦ P i θ₀)
      (gaussianReal (-(1 / 2) * (σ_sq : ℝ)) σ_sq) := hLAN.tendstoInDistribution_llr h
  exact hid.congr_map hid.forall_aemeasurable hZ.aemeasurable
    (Eventually.of_forall fun _ ↦ rfl) (Measure.map_id.trans hZ.map_eq.symm)

/-- **LAN Mutual Contiguity with Base Law (Part 2a)**: under `HasLAN` along a countably generated
filter `l`, the base measure sequence `P · θ₀` and local perturbation sequence
`P · (θ₀ + (r ·)⁻¹ • h)` are mutually contiguous along `l`. -/
theorem isMutuallyContiguous_base [l.IsCountablyGenerated]
    (hLAN : HasLAN l P θ₀ r Δ Λ I₀_mat) (h : EuclideanSpace ℝ I₀) :
    IsMutuallyContiguous l (fun i ↦ P i θ₀) (fun i ↦ P i (θ₀ + (r i)⁻¹ • h)) := by
  let σ_sq : ℝ≥0 := ⟨⟪h, I₀_mat.toEuclideanLin h⟫, hLAN.inner_toEuclideanLin_nonneg h⟩
  have hmean : -(1 / 2) * (σ_sq : ℝ) = -(σ_sq : ℝ) / 2 := by ring
  have hΛ : TendstoInDistribution (fun i ω ↦ Λ i h ω) l (id : ℝ → ℝ) (fun i ↦ P i θ₀)
      (gaussianReal (-(1 / 2) * (σ_sq : ℝ)) σ_sq) := hLAN.tendstoInDistribution_llr h
  rw [hmean] at hΛ
  exact isMutuallyContiguous_of_eventually_ac_tendstoInDistribution_gaussianReal
    hΛ (HasLaw.id (μ := gaussianReal (-(σ_sq : ℝ) / 2) σ_sq))
    (hLAN.eventually_ac h) (hLAN.eventually_rnDeriv h)

/-- **LAN Pairwise Mutual Contiguity (Part 2b)**: under `HasLAN` along a countably generated
filter `l`, any two local perturbation families `P · (θ₀ + (r ·)⁻¹ • h)` and
`P · (θ₀ + (r ·)⁻¹ • k)` are mutually contiguous along `l`. -/
theorem isMutuallyContiguous [l.IsCountablyGenerated]
    (hLAN : HasLAN l P θ₀ r Δ Λ I₀_mat) (h k : EuclideanSpace ℝ I₀) :
    IsMutuallyContiguous l (fun i ↦ P i (θ₀ + (r i)⁻¹ • h)) (fun i ↦ P i (θ₀ + (r i)⁻¹ • k)) :=
  (hLAN.isMutuallyContiguous_base h).symm.trans (hLAN.isMutuallyContiguous_base k)

/-- **LAN Shifted Central Score Law (Part 3a)**: under `HasLAN` along a countably generated filter
`l`, for every `h : EuclideanSpace ℝ I₀`, the central score `Δ` converges in distribution under
`P · (θ₀ + (r ·)⁻¹ • h)` along `l` to `multivariateGaussian (I₀_mat.toEuclideanLin h) I₀_mat`. -/
theorem tendstoInDistribution_score_shift [l.IsCountablyGenerated]
    (hLAN : HasLAN l P θ₀ r Δ Λ I₀_mat) (h : EuclideanSpace ℝ I₀) :
    TendstoInDistribution Δ l (id : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀)
      (fun i ↦ P i (θ₀ + (r i)⁻¹ • h))
      (multivariateGaussian (I₀_mat.toEuclideanLin h) I₀_mat) := by
  let R_seq : (i : ι) → Ω i → ℝ := fun i ω ↦
    Λ i h ω - (⟪h, Δ i ω⟫ - (1 / 2) * ⟪h, I₀_mat.toEuclideanLin h⟫)
  have hW_law : HasLaw (id : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀)
      (multivariateGaussian (0 + I₀_mat.toEuclideanLin h) I₀_mat)
      (multivariateGaussian (I₀_mat.toEuclideanLin h) I₀_mat) := by
    rw [zero_add]; exact HasLaw.id
  exact tendstoInDistribution_multivariateGaussian_shift_of_linear_expansion
    (R_seq := R_seq) hLAN.posSemidef hLAN.tendstoInDistribution_id HasLaw.id hW_law
    (hLAN.aemeasurable_score_local h) (hLAN.aemeasurable_llr h)
    (Eventually.of_forall fun i ω ↦ by dsimp [R_seq]; rw [inner_zero_right]; ring)
    (fun ε hε ↦ hLAN.tendsto_remainder h hε) (hLAN.eventually_ac h) (hLAN.eventually_rnDeriv h)

/-- Target-law polymorphic form of `ProbabilityTheory.HasLAN.tendstoInDistribution_score_shift`. -/
theorem tendstoInDistribution_score_shift_of_hasLaw [l.IsCountablyGenerated]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → EuclideanSpace ℝ I₀}
    (hLAN : HasLAN l P θ₀ r Δ Λ I₀_mat) (h : EuclideanSpace ℝ I₀)
    (hW : HasLaw W (multivariateGaussian (I₀_mat.toEuclideanLin h) I₀_mat) P') :
    TendstoInDistribution Δ l W (fun i ↦ P i (θ₀ + (r i)⁻¹ • h)) P' :=
  (hLAN.tendstoInDistribution_score_shift h).congr_map
    (hLAN.tendstoInDistribution_score_shift h).forall_aemeasurable hW.aemeasurable
    (Eventually.of_forall fun _ ↦ rfl) (Measure.map_id.trans hW.map_eq.symm)

/-- **LAN Pairwise Log-Likelihood Algebraic Identity (Part 3b)**: under symmetry of `I₀_mat`, the
pairwise log-likelihood difference remainder around `h` equals `R_k - R_h` identically. -/
theorem llr_sub_algebraic_eq (hLAN : HasLAN l P θ₀ r Δ Λ I₀_mat)
    (h k : EuclideanSpace ℝ I₀) (i : ι) (ω : Ω i) :
    (Λ i k ω - Λ i h ω) -
        (⟪k - h, Δ i ω - I₀_mat.toEuclideanLin h⟫ -
          (1 / 2) * ⟪k - h, I₀_mat.toEuclideanLin (k - h)⟫) =
      (Λ i k ω - (⟪k, Δ i ω⟫ - (1 / 2) * ⟪k, I₀_mat.toEuclideanLin k⟫)) -
        (Λ i h ω - (⟪h, Δ i ω⟫ - (1 / 2) * ⟪h, I₀_mat.toEuclideanLin h⟫)) := by
  have hsymm : ⟪h, I₀_mat.toEuclideanLin k⟫ = ⟪k, I₀_mat.toEuclideanLin h⟫ := by
    rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ) I₀_mat h,
      Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hLAN.isSymm.eq, dotProduct_comm]
  simp only [map_sub, inner_sub_left, inner_sub_right, hsymm]
  ring

/-- **LAN Pairwise Log-Likelihood Expansion Under Local Alternatives (Part 3c)**: under `HasLAN`
along a countably generated filter `l`, for all `h, k : EuclideanSpace ℝ I₀`, the pairwise
quadratic expansion remainder `(Λ i k ω - Λ i h ω) - (⟪k - h, Δ i ω - I₀_mat h⟫ - 1/2 ⟪k - h,
I₀_mat (k - h)⟫)` converges to `0` in `P i (θ₀ + (r i)⁻¹ • h)`-probability along `l`. -/
theorem tendsto_measureReal_llr_sub_remainder [l.IsCountablyGenerated]
    (hLAN : HasLAN l P θ₀ r Δ Λ I₀_mat) (h k : EuclideanSpace ℝ I₀) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i (θ₀ + (r i)⁻¹ • h)).real
      {ω | ε ≤ |(Λ i k ω - Λ i h ω) -
        (⟪k - h, Δ i ω - I₀_mat.toEuclideanLin h⟫ -
          (1 / 2) * ⟪k - h, I₀_mat.toEuclideanLin (k - h)⟫)|}) l (𝓝 0) := by
  let R_k : (i : ι) → Ω i → ℝ :=
    fun i ω ↦ Λ i k ω - (⟪k, Δ i ω⟫ - (1 / 2) * ⟪k, I₀_mat.toEuclideanLin k⟫)
  let R_h : (i : ι) → Ω i → ℝ :=
    fun i ω ↦ Λ i h ω - (⟪h, Δ i ω⟫ - (1 / 2) * ⟪h, I₀_mat.toEuclideanLin h⟫)
  have hP0 : Tendsto (fun i ↦ (P i θ₀).real {ω | ε ≤ |R_k i ω - R_h i ω|}) l (𝓝 0) := by
    have hk_t : Tendsto (fun i ↦ (P i θ₀).real {ω | ε / 2 ≤ |R_k i ω|}) l (𝓝 0) :=
      hLAN.tendsto_remainder k (half_pos hε)
    have hh_t : Tendsto (fun i ↦ (P i θ₀).real {ω | ε / 2 ≤ |R_h i ω|}) l (𝓝 0) :=
      hLAN.tendsto_remainder h (half_pos hε)
    have hsum : Tendsto (fun i ↦
        (P i θ₀).real {ω | ε / 2 ≤ |R_k i ω|} + (P i θ₀).real {ω | ε / 2 ≤ |R_h i ω|})
        l (𝓝 0) := by
      simpa using hk_t.add hh_t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ measureReal_nonneg) fun i ↦ ?_
    refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
    simp only [mem_ofPred_eq, mem_union] at hω ⊢
    by_contra! hlt
    linarith [abs_sub (R_k i ω) (R_h i ω), hlt.1, hlt.2]
  have hQh : Tendsto (fun i ↦ (P i (θ₀ + (r i)⁻¹ • h)).real
      {ω | ε ≤ dist (R_k i ω - R_h i ω) 0}) l (𝓝 0) :=
    (isMutuallyContiguous_iff.mp
      (hLAN.isMutuallyContiguous_base h)).1.tendsto_measureReal_dist_ge_outer
      (by simpa only [Real.dist_eq, sub_zero] using hP0)
  refine hQh.congr fun i ↦ ?_
  congr 1; ext ω
  simp only [mem_ofPred_eq, Real.dist_eq, sub_zero, hLAN.llr_sub_algebraic_eq h k i ω, R_k, R_h]

end HasLAN

end LANConsequences

/-! ### 3. Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private lemma multivariateGaussian_zero_one_ne_dirac_zero :
    multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ Measure.dirac 0 := by
  intro heq
  let e₀ : EuclideanSpace ℝ (Fin 2) := toLp 2 ![1, 0]
  have hcf := congrArg (fun μ ↦ ‖charFun μ e₀‖) heq
  rw [charFun_multivariateGaussian Matrix.PosDef.one.posSemidef e₀, charFun_dirac] at hcf
  simp only [inner_zero_right, inner_zero_left, ofReal_zero, zero_mul, zero_sub, Matrix.one_mulVec,
    Complex.norm_exp, zero_re, Real.exp_zero] at hcf
  have hdot : e₀.ofLp ⬝ᵥ e₀.ofLp = 1 := by simp [e₀, dotProduct, Fin.sum_univ_two]
  have hre : (-(((e₀.ofLp ⬝ᵥ e₀.ofLp : ℝ) : ℂ) / 2)).re = -(1 / 2 : ℝ) := by
    rw [hdot]; norm_num
  rw [hre] at hcf
  linarith [Real.exp_lt_one_iff.mpr (by norm_num : -(1 / 2 : ℝ) < 0)]

private lemma isProbabilityMeasure_gaussianShift2D (v : EuclideanSpace ℝ (Fin 2)) :
    let P₀ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let lin_v : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun ω ↦ ⟪v, ω⟫ - (1 / 2) * ⟪v, (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v⟫
    IsProbabilityMeasure (P₀.withDensity (fun ω ↦ ENNReal.ofReal (Real.exp (lin_v ω)))) := by
  intro P₀ lin_v
  have hI : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := Matrix.PosDef.one.posSemidef
  let σ_sq : ℝ≥0 := ⟨⟪v, (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v⟫, by
    rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.inner_toEuclideanCLM]
    exact hI.dotProduct_mulVec_nonneg v.ofLp⟩
  have hlin_law : HasLaw lin_v (gaussianReal (-(σ_sq : ℝ) / 2) σ_sq) P₀ := by
    have hproj := hasLaw_inner_right_multivariateGaussian hI (HasLaw.id (μ := P₀)) v
    have hv : (⟨v.ofLp ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec v.ofLp,
        hI.dotProduct_mulVec_nonneg v.ofLp⟩ : ℝ≥0) = σ_sq := by
      ext
      exact (Matrix.inner_toEuclideanCLM 1 v v).symm.trans
        (congrArg (⟪v, ·⟫) (Matrix.toEuclideanCLM_apply 1 v))
    have hproj' : HasLaw (fun ω : EuclideanSpace ℝ (Fin 2) ↦ ⟪ω, v⟫) (gaussianReal 0 σ_sq) P₀ := by
      rwa [inner_zero_left, hv] at hproj
    have hshift := gaussianReal_add_const hproj' (-(σ_sq : ℝ) / 2)
    have hcoe : (σ_sq : ℝ) = ⟪v, (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v⟫ := rfl
    have hfun : (fun ω : EuclideanSpace ℝ (Fin 2) ↦ ⟪ω, v⟫ + -(σ_sq : ℝ) / 2) = lin_v := by
      ext ω; dsimp only [lin_v]; rw [hcoe, real_inner_comm]; ring
    simpa [hfun] using hshift
  have hexp_int : Integrable (fun ω ↦ Real.exp (lin_v ω)) P₀ := by
    simpa [one_mul] using
      hlin_law.integrable_fun_comp (integrable_exp_mul_gaussianReal (μ := -(σ_sq : ℝ) / 2) 1)
  have hexp_eq1 : ∫ ω, Real.exp (lin_v ω) ∂P₀ = 1 := by
    rw [← Function.comp_def,
      hlin_law.integral_comp Real.continuous_exp.measurable.aestronglyMeasurable]
    exact integral_exp_gaussianReal_neg_half_var σ_sq
  exact isProbabilityMeasure_withDensity_of_integral_eq_one
    (ae_of_all _ fun _ ↦ Real.exp_nonneg _) hexp_int hexp_eq1

/-- Active `[Nontrivial]` 2D Gaussian shift LAN model on `EuclideanSpace ℝ (Fin 2)` providing both
positive and negative witnesses for `ProbabilityTheory.HasLAN` and
`ProbabilityTheory.IsLocallyRegularEstimator`. -/
theorem exists_gaussian_shift_lan_and_regular_estimator_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ (P : ℕ → EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)))
        (hP_prob : ∀ n θ, IsProbabilityMeasure (P n θ))
        (θ₀ : EuclideanSpace ℝ (Fin 2)) (r : ℕ → ℝ)
        (Δ : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (Λ : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
        (T_eff : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
        let _ := hP_prob
        θ₀ ≠ 0 ∧
        HasLAN atTop P θ₀ r Δ Λ (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
        ¬ HasLAN atTop P θ₀ r (fun _ _ ↦ 0) Λ (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
        IsLocallyRegularEstimator atTop P θ₀ r id T_eff
          (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
        ¬ IsLocallyRegularEstimator atTop P θ₀ r id (fun _ _ ↦ θ₀)
          (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
        (∀ n ω, r n • (T_eff n ω - θ₀) = Δ n ω) := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    ⟨0, toLp 2 ![1, 0], fun h ↦ zero_ne_one (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h)⟩
  let I₀_mat : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hI₀_psd : I₀_mat.PosSemidef := Matrix.PosDef.one.posSemidef
  let P₀ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 I₀_mat
  let θ₀ : EuclideanSpace ℝ (Fin 2) := toLp 2 ![1, -1]
  have hθ₀_ne : θ₀ ≠ 0 := fun h ↦
    one_ne_zero (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h)
  let r : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hr_pos (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr_top : Tendsto r atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  let lin_v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun v ω ↦ ⟪v, ω⟫ - (1 / 2) * ⟪v, I₀_mat.toEuclideanLin v⟫
  let P : ℕ → EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)) :=
    fun n θ ↦ P₀.withDensity (fun ω ↦ ENNReal.ofReal (Real.exp (lin_v (r n • (θ - θ₀)) ω)))
  have hP_prob (n : ℕ) (θ : EuclideanSpace ℝ (Fin 2)) : IsProbabilityMeasure (P n θ) :=
    isProbabilityMeasure_gaussianShift2D (r n • (θ - θ₀))
  let _ := hP_prob
  have hP_base (n : ℕ) : P n θ₀ = P₀ := by
    dsimp [P, lin_v]
    simp only [sub_self, smul_zero, inner_zero_left, map_zero, mul_zero, Real.exp_zero,
      ENNReal.ofReal_one]
    exact withDensity_one
  have hP_loc (n : ℕ) (h : EuclideanSpace ℝ (Fin 2)) :
      P n (θ₀ + (r n)⁻¹ • h) = P₀.withDensity (fun ω ↦ ENNReal.ofReal (Real.exp (lin_v h ω))) := by
    dsimp [P]
    rw [add_sub_cancel_left, smul_inv_smul₀ (hr_pos n).ne']
  let Δ : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ω ↦ ω
  let Λ : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ h ω ↦ lin_v h ω
  have hLAN : HasLAN atTop P θ₀ r Δ Λ I₀_mat := by
    refine ⟨hI₀_psd, Eventually.of_forall hr_pos, hr_top, ?_,
      fun _ _ ↦ aemeasurable_id, fun _ _ ↦ by dsimp [Λ, lin_v]; fun_prop,
      fun h ↦ Eventually.of_forall fun n ↦ ?_,
      fun h ↦ Eventually.of_forall fun n ↦ ?_,
      fun h ε hε ↦ ?_⟩
    · simp_rw [hP_base]
      exact tendstoInDistribution_const aemeasurable_id
    · rw [hP_loc, hP_base]
      exact withDensity_absolutelyContinuous _ _
    · rw [hP_loc, hP_base]
      have hmeas : Measurable (fun ω : EuclideanSpace ℝ (Fin 2) ↦
          ENNReal.ofReal (Real.exp (lin_v h ω))) := by dsimp [lin_v]; fun_prop
      filter_upwards [P₀.rnDeriv_withDensity hmeas] with ω hω
      rw [hω, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    · refine tendsto_const_nhds.congr fun n ↦ ?_
      have hempty : {ω : EuclideanSpace ℝ (Fin 2) |
          ε ≤ |Λ n h ω - (⟪h, Δ n ω⟫ - (1 / 2) * ⟪h, I₀_mat.toEuclideanLin h⟫)|} = ∅ := by
        ext ω; simp [Λ, lin_v, Δ, not_le_of_gt hε]
      rw [hempty, measureReal_empty]
  have hconst_zero_dist : TendstoInDistribution
      (fun (_ : ℕ) (_ : EuclideanSpace ℝ (Fin 2)) ↦ (0 : EuclideanSpace ℝ (Fin 2))) atTop
      (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun n ↦ P n θ₀) (Measure.dirac 0) :=
    (TendstoInDistribution.const_const (μ' := Measure.dirac 0)).congr_map
      (fun _ ↦ aemeasurable_const) aemeasurable_id
      (Eventually.of_forall fun _ ↦ rfl) (by simp)
  have hnotLAN : ¬ HasLAN atTop P θ₀ r (fun _ _ ↦ 0) Λ I₀_mat := by
    intro h0
    have huniq := tendstoInDistribution_unique (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
      h0.tendstoInDistribution_id hconst_zero_dist
    rw [Measure.map_id, Measure.map_id] at huniq
    exact multivariateGaussian_zero_one_ne_dirac_zero huniq
  let T_eff : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun n ω ↦ θ₀ + (r n)⁻¹ • ω
  have hTeff_eq (n : ℕ) (ω : EuclideanSpace ℝ (Fin 2)) :
      r n • (T_eff n ω - θ₀) = Δ n ω := by
    dsimp [T_eff, Δ]
    rw [add_sub_cancel_left, smul_inv_smul₀ (hr_pos n).ne']
  have hReg : IsLocallyRegularEstimator atTop P θ₀ r id T_eff P₀ := by
    intro h
    have hshift := (hLAN.tendstoInDistribution_score_shift h).continuous_comp
      (g := fun x : EuclideanSpace ℝ (Fin 2) ↦ x - h) (continuous_id.sub continuous_const)
    have hmap : (multivariateGaussian (I₀_mat.toEuclideanLin h) I₀_mat).map (fun x ↦ x - h) =
        P₀.map id := by
      have h1 := TauCeti.Probability.map_affine_multivariateGaussian
        (I₀_mat.toEuclideanLin h) hI₀_psd 1 (-h)
      have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦
          (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x + -h) = fun x ↦ x - h := by
        ext x i; simp [sub_eq_add_neg]
      have hmean : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (I₀_mat.toEuclideanLin h) + -h =
          0 := by
        ext i; simp [I₀_mat]
      have hcov : (1 : Matrix (Fin 2) (Fin 2) ℝ) * I₀_mat * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
          I₀_mat := by simp [I₀_mat]
      rw [hfun, hmean, hcov] at h1
      exact h1.trans Measure.map_id.symm
    have hseq : (fun n (ω : EuclideanSpace ℝ (Fin 2)) ↦ r n • (T_eff n ω - id (θ₀ + (r n)⁻¹ • h))) =
        fun n ω ↦ (fun x ↦ x - h) (Δ n ω) := by
      funext n ω
      dsimp [T_eff, Δ]
      have hsub : θ₀ + (r n)⁻¹ • ω - (θ₀ + (r n)⁻¹ • h) = (r n)⁻¹ • (ω - h) := by
        rw [add_sub_add_left_eq_sub, ← smul_sub]
      rw [hsub, smul_inv_smul₀ (hr_pos n).ne']
    rw [hseq]
    exact hshift.congr_map hshift.forall_aemeasurable aemeasurable_id
      (Eventually.of_forall fun _ ↦ rfl) (by simpa [Function.comp_id] using hmap)
  have hnotReg : ¬ IsLocallyRegularEstimator atTop P θ₀ r id (fun _ _ ↦ θ₀) P₀ := by
    intro hreg0
    have h0 := hreg0 0
    simp only [id_eq, smul_zero, add_zero, sub_self] at h0
    have huniq := tendstoInDistribution_unique (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
      h0 hconst_zero_dist
    rw [Measure.map_id, Measure.map_id] at huniq
    exact multivariateGaussian_zero_one_ne_dirac_zero huniq
  exact ⟨hnt, P, hP_prob, θ₀, r, Δ, Λ, T_eff, hθ₀_ne, hLAN, hnotLAN, hReg, hnotReg, hTeff_eq⟩

end NonVacuityWitnesses

end ProbabilityTheory

end
