module

public import PaperLib.Statistics.Nonparametric.MultidimensionalFejerKernel.Approximation
public import PaperLib.Statistics.Nonparametric.MultidimensionalFejerKernel.SpectralEstimation

/-!
# Asymptotic Unbiasedness and Nonparametric Hölder Bias of the Multidimensional Periodogram

This module combines the exact spectral convolution identities of the Bartlett–Fejér lag-window
spectral estimator `PaperLib.UnitAddTorus.bartlettSpectralEstimator` and the expected
multidimensional periodogram `PaperLib.UnitAddTorus.mPeriodogram` with the analytic Cesàro
approximation theory of `PaperLib.UnitAddTorus.mFejerConv` on the compact additive torus
`UnitAddTorus d = (ℝ / ℤ)^d`:

1. **Uniform asymptotic unbiasedness**: when an autocovariance sequence `γ : (d → ℤ) → ℂ` admits a
   continuous spectral density `f : C(UnitAddTorus d, ℂ)` via
   `γ k = ∫ y : UnitAddTorus d, mFourier k y * f y`, both the deterministic Bartlett–Fejér spectral
   estimator `bartlettSpectralEstimator N γ` and the expected multidimensional periodogram
   `x ↦ ∫ ω, (mPeriodogram N (X · ω) x : ℂ) ∂P` of any second-order stationary random field `X`
   converge uniformly to `f` on `UnitAddTorus d` as each coordinate bandwidth `N i → ∞`
   independently along `Filter.pi fun _ ↦ Filter.atTop`.
2. **Quantitative finite-sample nonparametric Hölder bias bounds**: for `0 < α < 1` and positive
   coordinate bandwidths `∀ i, 0 < N i`, coordinatewise `α`-Hölder or metric `HolderWith C α`
   regularity of the spectral density `f` yields the explicit nonasymptotic anisotropic bias bound
   `L * ((3 - 2 * α) / (2 * (1 - α))) * ∑ i, (N i : ℝ) ^ (-α)` for both
   `bartlettSpectralEstimator N γ` and the expected periodogram under finite-grid second-order
   stationarity on `∏ i, {0, …, N i - 1}`.
3. **Domain-authentic white-noise stationary random field witness**: on the nontrivial compact
   probability space `(UnitAddTorus (Fin 2), volume)`, the orthonormal Fourier random field
   `X m ω = mFourier (-m) ω` satisfies `∫ ω, X a ω * conj (X b ω) = if a = b then 1 else 0` and its
   expected periodogram converges uniformly to `1 : C(UnitAddTorus (Fin 2), ℂ)` along
   `Filter.pi fun _ ↦ Filter.atTop` (while vanishing at `N = 0` and taking value `1` whenever all
   coordinate bandwidths are positive).

## Main declarations

* `PaperLib.UnitAddTorus.eventually_norm_bartlettSpectralEstimator_sub_lt`,
  `PaperLib.UnitAddTorus.tendstoUniformly_bartlettSpectralEstimator`: uniform consistency of the
  Bartlett–Fejér spectral estimator along `Filter.pi fun _ ↦ Filter.atTop`.
* `PaperLib.UnitAddTorus.tendstoUniformly_integral_ofReal_mPeriodogram`,
  `PaperLib.UnitAddTorus.eventually_norm_integral_ofReal_mPeriodogram_sub_lt`: uniform asymptotic
  unbiasedness of the multidimensional periodogram along `Filter.pi fun _ ↦ Filter.atTop`.
* `PaperLib.UnitAddTorus.norm_bartlettSpectralEstimator_sub_le_of_coordHolder`,
  `PaperLib.UnitAddTorus.norm_bartlettSpectralEstimator_sub_le_of_holderWith`: quantitative
  finite-sample nonparametric `O(∑ i, N_i^{-α})` Hölder bias bounds for
  `bartlettSpectralEstimator`.
* `PaperLib.UnitAddTorus.norm_integral_ofReal_mPeriodogram_sub_le_of_coordHolder`,
  `PaperLib.UnitAddTorus.norm_integral_ofReal_mPeriodogram_sub_le_of_holderWith`: quantitative
  finite-sample nonparametric `O(∑ i, N_i^{-α})` Hölder bias bounds for the expected periodogram.
* `PaperLib.UnitAddTorus.integrable_mFourier_neg_mul_conj`,
  `PaperLib.UnitAddTorus.integral_mFourier_neg_mul_conj`,
  `PaperLib.UnitAddTorus.integral_mFourier_eq_ite`,
  `PaperLib.UnitAddTorus.integral_ofReal_mPeriodogram_mFourier_neg`,
  `PaperLib.UnitAddTorus.integral_ofReal_mPeriodogram_mFourier_neg_zero`,
  `PaperLib.UnitAddTorus.tendstoUniformly_integral_ofReal_mPeriodogram_mFourier_neg`,
  `PaperLib.UnitAddTorus.nontrivial_unitAddTorus_fin_two`,
  `PaperLib.UnitAddTorus.exists_whiteNoise_mPeriodogram_fin_two`: orthonormal Fourier white-noise
  stationary random field and nontrivial two-dimensional non-vacuity witness.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate NNReal Topology

namespace PaperLib.UnitAddTorus

open _root_.UnitAddTorus

/-! ### 1. Uniform asymptotic unbiasedness of the Bartlett estimator and expected periodogram -/

section AsymptoticUnbiasedness

variable {d : Type*} [Fintype d]

/-- **Explicit `ε` uniform error bound for the Bartlett–Fejér spectral estimator**: if an
autocovariance sequence `γ : (d → ℤ) → ℂ` admits a continuous spectral density
`f : C(UnitAddTorus d, ℂ)` via `γ k = ∫ y, mFourier k y * f y`, then for every `ε > 0`, eventually
along `Filter.pi fun _ ↦ Filter.atTop` one has `‖bartlettSpectralEstimator N γ x - f x‖ < ε`
uniformly in `x : UnitAddTorus d`. -/
theorem eventually_norm_bartlettSpectralEstimator_sub_lt {γ : (d → ℤ) → ℂ}
    (f : C(UnitAddTorus d, ℂ))
    (hspec : ∀ k : d → ℤ, γ k = ∫ y : UnitAddTorus d, mFourier k y * f y)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : d → ℕ in Filter.pi (fun _ ↦ atTop),
      ∀ x : UnitAddTorus d, ‖bartlettSpectralEstimator N γ x - f x‖ < ε := by
  have hf : Integrable f := f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  filter_upwards [eventually_norm_mFejerConvContinuousMap_sub_lt f hε] with N hN x
  rw [bartlettSpectralEstimator_eq_mFejerConv N hf hspec x]
  exact hN x

/-- **Uniform consistency of the deterministic Bartlett–Fejér spectral estimator**: if
`γ : (d → ℤ) → ℂ` admits a continuous spectral density `f : C(UnitAddTorus d, ℂ)` via
`γ k = ∫ y, mFourier k y * f y`, then `bartlettSpectralEstimator N γ` converges uniformly to `f`
on `UnitAddTorus d` as each coordinate bandwidth `N i → ∞` independently along
`Filter.pi fun _ ↦ Filter.atTop`. -/
theorem tendstoUniformly_bartlettSpectralEstimator {γ : (d → ℤ) → ℂ}
    (f : C(UnitAddTorus d, ℂ))
    (hspec : ∀ k : d → ℤ, γ k = ∫ y : UnitAddTorus d, mFourier k y * f y) :
    TendstoUniformly (fun (N : d → ℕ) (x : UnitAddTorus d) ↦ bartlettSpectralEstimator N γ x)
      f (Filter.pi fun _ ↦ atTop) := by
  have hf : Integrable f := f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have heq : (fun (N : d → ℕ) (x : UnitAddTorus d) ↦ bartlettSpectralEstimator N γ x) =
      fun N ↦ mFejerConv N f := by
    ext N x
    exact bartlettSpectralEstimator_eq_mFejerConv N hf hspec x
  rw [heq]
  exact tendstoUniformly_mFejerConv f

/-- **Uniform asymptotic unbiasedness of the multidimensional periodogram**: if `X` is a
second-order stationary random field on `(Ω, P)` with `P`-integrable pairwise products
`ω ↦ X a ω * conj (X b ω)`, autocovariance `∫ ω, X a ω * conj (X b ω) ∂P = γ (a - b)`, and
continuous spectral density `f : C(UnitAddTorus d, ℂ)` satisfying `γ k = ∫ y, mFourier k y * f y`,
then the expected periodogram `x ↦ ∫ ω, (mPeriodogram N (X · ω) x : ℂ) ∂P` converges uniformly to
`f` on `UnitAddTorus d` as each coordinate bandwidth `N i → ∞` independently along
`Filter.pi fun _ ↦ Filter.atTop`. -/
theorem tendstoUniformly_integral_ofReal_mPeriodogram {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {X : (d → ℤ) → Ω → ℂ} {γ : (d → ℤ) → ℂ} (f : C(UnitAddTorus d, ℂ))
    (hint : ∀ a b : d → ℤ, Integrable (fun ω ↦ X a ω * conj (X b ω)) P)
    (hcov : ∀ a b : d → ℤ, ∫ ω, X a ω * conj (X b ω) ∂P = γ (a - b))
    (hspec : ∀ k : d → ℤ, γ k = ∫ y : UnitAddTorus d, mFourier k y * f y) :
    TendstoUniformly
      (fun (N : d → ℕ) (x : UnitAddTorus d) ↦ ∫ ω, (mPeriodogram N (fun m ↦ X m ω) x : ℂ) ∂P)
      f (Filter.pi fun _ ↦ atTop) := by
  have heq :
      (fun (N : d → ℕ) (x : UnitAddTorus d) ↦
        ∫ ω, (mPeriodogram N (fun m ↦ X m ω) x : ℂ) ∂P) =
      fun N x ↦ bartlettSpectralEstimator N γ x := by
    ext N x
    exact integral_ofReal_mPeriodogram_eq_bartlettSpectralEstimator P N
      (fun a b _ _ ↦ hint a b) (fun a b _ _ ↦ hcov a b) x
  rw [heq]
  exact tendstoUniformly_bartlettSpectralEstimator f hspec

/-- **Explicit `ε`-supremum uniform asymptotic unbiasedness of the multidimensional periodogram**:
if `X` is a second-order stationary random field on `(Ω, P)` with `P`-integrable pairwise products
`ω ↦ X a ω * conj (X b ω)`, autocovariance `∫ ω, X a ω * conj (X b ω) ∂P = γ (a - b)`, and
continuous spectral density `f : C(UnitAddTorus d, ℂ)` satisfying `γ k = ∫ y, mFourier k y * f y`,
then for every `ε > 0`, eventually along `Filter.pi fun _ ↦ Filter.atTop` one has
`‖(∫ ω, (mPeriodogram N (X · ω) x : ℂ) ∂P) - f x‖ < ε` uniformly in `x : UnitAddTorus d`. -/
theorem eventually_norm_integral_ofReal_mPeriodogram_sub_lt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {X : (d → ℤ) → Ω → ℂ} {γ : (d → ℤ) → ℂ} (f : C(UnitAddTorus d, ℂ))
    (hint : ∀ a b : d → ℤ, Integrable (fun ω ↦ X a ω * conj (X b ω)) P)
    (hcov : ∀ a b : d → ℤ, ∫ ω, X a ω * conj (X b ω) ∂P = γ (a - b))
    (hspec : ∀ k : d → ℤ, γ k = ∫ y : UnitAddTorus d, mFourier k y * f y)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : d → ℕ in Filter.pi (fun _ ↦ atTop),
      ∀ x : UnitAddTorus d,
        ‖(∫ ω, (mPeriodogram N (fun m ↦ X m ω) x : ℂ) ∂P) - f x‖ < ε := by
  filter_upwards [eventually_norm_bartlettSpectralEstimator_sub_lt f hspec hε] with N hN x
  rw [integral_ofReal_mPeriodogram_eq_bartlettSpectralEstimator P N
    (fun a b _ _ ↦ hint a b) (fun a b _ _ ↦ hcov a b) x]
  exact hN x

end AsymptoticUnbiasedness

/-! ### 2. Quantitative finite-sample nonparametric Hölder bias bounds -/

section HolderBias

variable {d : Type*} [Fintype d]

/-- **Quantitative finite-sample coordinatewise Hölder bias bound for the Bartlett–Fejér spectral
estimator**: if `γ : (d → ℤ) → ℂ` has continuous spectral density `f : UnitAddTorus d → ℂ`
satisfying `‖f x - f y‖ ≤ L * ∑ i, ‖x i - y i‖ ^ α` with `0 < α < 1` and `0 ≤ L`, then for every
positive bandwidth tuple `∀ i, 0 < N i` and every frequency `x : UnitAddTorus d`,
`‖bartlettSpectralEstimator N γ x - f x‖ ≤ L * ((3 - 2 * α) / (2 * (1 - α))) * ∑ i, N_i ^ (-α)`. -/
theorem norm_bartlettSpectralEstimator_sub_le_of_coordHolder {N : d → ℕ} (hN : ∀ i, 0 < N i)
    {γ : (d → ℤ) → ℂ} {f : UnitAddTorus d → ℂ}
    (hspec : ∀ k : d → ℤ, γ k = ∫ y : UnitAddTorus d, mFourier k y * f y)
    (hf : Continuous f) {α L : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hL : 0 ≤ L)
    (hH : ∀ x y : UnitAddTorus d, ‖f x - f y‖ ≤ L * ∑ i : d, ‖x i - y i‖ ^ α)
    (x : UnitAddTorus d) :
    ‖bartlettSpectralEstimator N γ x - f x‖ ≤
      L * ((3 - 2 * α) / (2 * (1 - α))) * ∑ i : d, (N i : ℝ) ^ (-α) := by
  have hf_int : Integrable f := hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [bartlettSpectralEstimator_eq_mFejerConv N hf_int hspec x]
  exact norm_mFejerConv_sub_le_of_coordHolder hf hα₀ hα₁ hL hH hN x

/-- **`HolderWith` finite-sample bias bound for the Bartlett–Fejér spectral estimator**: for
`0 < α < 1` in `ℝ≥0` and any `HolderWith C α f` spectral density `f : UnitAddTorus d → ℂ` of `γ`,
every positive bandwidth tuple `∀ i, 0 < N i` satisfies
`‖bartlettSpectralEstimator N γ x - f x‖ ≤ C * ((3 - 2 * α) / (2 * (1 - α))) * ∑ i, N_i ^ (-α)`. -/
theorem norm_bartlettSpectralEstimator_sub_le_of_holderWith {N : d → ℕ} (hN : ∀ i, 0 < N i)
    {γ : (d → ℤ) → ℂ} {f : UnitAddTorus d → ℂ}
    (hspec : ∀ k : d → ℤ, γ k = ∫ y : UnitAddTorus d, mFourier k y * f y)
    {C α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1) (hf : HolderWith C α f)
    (x : UnitAddTorus d) :
    ‖bartlettSpectralEstimator N γ x - f x‖ ≤
      (C : ℝ) * ((3 - 2 * (α : ℝ)) / (2 * (1 - (α : ℝ)))) *
        ∑ i : d, (N i : ℝ) ^ (-(α : ℝ)) := by
  have hf_int : Integrable f :=
    (hf.continuous hα₀).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [bartlettSpectralEstimator_eq_mFejerConv N hf_int hspec x]
  exact norm_mFejerConv_sub_le_of_holderWith hα₀ hα₁ hf hN x

/-- **Quantitative finite-sample coordinatewise Hölder bias bound for the expected periodogram**:
if `X` is second-order stationary on the observation grid `∏ i, {0, …, N i - 1}` with `∀ i, 0 < N i`
and covariance `γ` represented by a continuous spectral density `f : UnitAddTorus d → ℂ` satisfying
`‖f x - f y‖ ≤ L * ∑ i, ‖x i - y i‖ ^ α` with `0 < α < 1` and `0 ≤ L`, then for every frequency
`x : UnitAddTorus d`,
`‖(∫ ω, (mPeriodogram N (X · ω) x : ℂ) ∂P) - f x‖ ≤
  L * ((3 - 2 * α) / (2 * (1 - α))) * ∑ i, (N i : ℝ) ^ (-α)`. -/
theorem norm_integral_ofReal_mPeriodogram_sub_le_of_coordHolder {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {N : d → ℕ} (hN : ∀ i, 0 < N i) {X : (d → ℤ) → Ω → ℂ}
    {γ : (d → ℤ) → ℂ} {f : UnitAddTorus d → ℂ}
    (hint : ∀ a b : d → ℤ, (∀ i, 0 ≤ a i ∧ a i < N i) → (∀ i, 0 ≤ b i ∧ b i < N i) →
      Integrable (fun ω ↦ X a ω * conj (X b ω)) P)
    (hcov : ∀ a b : d → ℤ, (∀ i, 0 ≤ a i ∧ a i < N i) → (∀ i, 0 ≤ b i ∧ b i < N i) →
      ∫ ω, X a ω * conj (X b ω) ∂P = γ (a - b))
    (hspec : ∀ k : d → ℤ, γ k = ∫ y : UnitAddTorus d, mFourier k y * f y)
    (hf : Continuous f) {α L : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hL : 0 ≤ L)
    (hH : ∀ x y : UnitAddTorus d, ‖f x - f y‖ ≤ L * ∑ i : d, ‖x i - y i‖ ^ α)
    (x : UnitAddTorus d) :
    ‖(∫ ω, (mPeriodogram N (fun m ↦ X m ω) x : ℂ) ∂P) - f x‖ ≤
      L * ((3 - 2 * α) / (2 * (1 - α))) * ∑ i : d, (N i : ℝ) ^ (-α) := by
  have hf_int : Integrable f := hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_ofReal_mPeriodogram_eq_mFejerConv P N hint hcov hf_int hspec x]
  exact norm_mFejerConv_sub_le_of_coordHolder hf hα₀ hα₁ hL hH hN x

/-- **`HolderWith` finite-sample bias bound for the expected periodogram**: if `X` is second-order
stationary on the observation grid `∏ i, {0, …, N i - 1}` with `∀ i, 0 < N i` and covariance `γ`
represented by a spectral density `f : UnitAddTorus d → ℂ` satisfying `HolderWith C α f` for
`0 < α < 1` in `ℝ≥0`, then for every frequency `x : UnitAddTorus d`,
`‖(∫ ω, (mPeriodogram N (X · ω) x : ℂ) ∂P) - f x‖ ≤
  C * ((3 - 2 * α) / (2 * (1 - α))) * ∑ i, (N i : ℝ) ^ (-α)`. -/
theorem norm_integral_ofReal_mPeriodogram_sub_le_of_holderWith {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {N : d → ℕ} (hN : ∀ i, 0 < N i) {X : (d → ℤ) → Ω → ℂ}
    {γ : (d → ℤ) → ℂ} {f : UnitAddTorus d → ℂ}
    (hint : ∀ a b : d → ℤ, (∀ i, 0 ≤ a i ∧ a i < N i) → (∀ i, 0 ≤ b i ∧ b i < N i) →
      Integrable (fun ω ↦ X a ω * conj (X b ω)) P)
    (hcov : ∀ a b : d → ℤ, (∀ i, 0 ≤ a i ∧ a i < N i) → (∀ i, 0 ≤ b i ∧ b i < N i) →
      ∫ ω, X a ω * conj (X b ω) ∂P = γ (a - b))
    (hspec : ∀ k : d → ℤ, γ k = ∫ y : UnitAddTorus d, mFourier k y * f y)
    {C α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1) (hf : HolderWith C α f)
    (x : UnitAddTorus d) :
    ‖(∫ ω, (mPeriodogram N (fun m ↦ X m ω) x : ℂ) ∂P) - f x‖ ≤
      (C : ℝ) * ((3 - 2 * (α : ℝ)) / (2 * (1 - (α : ℝ)))) *
        ∑ i : d, (N i : ℝ) ^ (-(α : ℝ)) := by
  have hf_int : Integrable f :=
    (hf.continuous hα₀).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_ofReal_mPeriodogram_eq_mFejerConv P N hint hcov hf_int hspec x]
  exact norm_mFejerConv_sub_le_of_holderWith hα₀ hα₁ hf hN x

end HolderBias

/-! ### 3. Orthonormal Fourier white-noise stationary random field witness -/

section WhiteNoiseWitness

section GeneralTorus

variable {d : Type*} [Fintype d]

/-- Pairwise second-order Haar integrability of the Fourier white-noise stationary random field
`X m ω = mFourier (-m) ω` on `(UnitAddTorus d, volume)`. -/
theorem integrable_mFourier_neg_mul_conj (a b : d → ℤ) :
    Integrable (fun ω : UnitAddTorus d ↦ mFourier (-a) ω * conj (mFourier (-b) ω)) volume :=
  ((mFourier (-a)).continuous.mul
    (Complex.conjCLE.continuous.comp
      (mFourier (-b)).continuous)).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- **Orthonormal covariance of the Fourier white-noise field**: on `(UnitAddTorus d, volume)`,
the random field `X m ω = mFourier (-m) ω` satisfies
`∫ ω, mFourier (-a) ω * conj (mFourier (-b) ω) = if a = b then 1 else 0`. -/
theorem integral_mFourier_neg_mul_conj (a b : d → ℤ) :
    ∫ ω : UnitAddTorus d, mFourier (-a) ω * conj (mFourier (-b) ω) =
      if a = b then 1 else 0 := by
  have hvol := TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := d)
  have horth := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := d))) a b
  rw [ContinuousMap.inner_toLp] at horth
  rw [hvol, ← horth]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  have hb : conj (mFourier (-b) ω) = mFourier b ω := by
    rw [← mFourier_neg, neg_neg]
  rw [mFourier_neg, hb, mul_comm]

/-- Haar integral of a multivariate Fourier monomial on `UnitAddTorus d`:
`∫ y, mFourier k y = if k = 0 then 1 else 0`. -/
theorem integral_mFourier_eq_ite (k : d → ℤ) :
    ∫ y : UnitAddTorus d, mFourier k y = if k = 0 then 1 else 0 := by
  have h := integral_mFourier_neg_mul_conj (-k) (0 : d → ℤ)
  simpa [mFourier_zero] using h

private lemma whiteNoise_hcov (a b : d → ℤ) :
    ∫ ω : UnitAddTorus d, mFourier (-a) ω * conj (mFourier (-b) ω) =
      if a - b = 0 then 1 else 0 := by
  rw [integral_mFourier_neg_mul_conj]
  simp only [sub_eq_zero]

private lemma whiteNoise_hspec (k : d → ℤ) :
    (if k = 0 then (1 : ℂ) else 0) =
      ∫ y : UnitAddTorus d, mFourier k y * (1 : C(UnitAddTorus d, ℂ)) y := by
  simpa using (integral_mFourier_eq_ite k).symm

/-- For every positive bandwidth tuple `∀ i, 0 < N i`, the expected periodogram of the orthonormal
Fourier white-noise field `X m ω = mFourier (-m) ω` equals `1` at every frequency
`x : UnitAddTorus d`. -/
theorem integral_ofReal_mPeriodogram_mFourier_neg {N : d → ℕ} (hN : ∀ i, 0 < N i)
    (x : UnitAddTorus d) :
    ∫ ω : UnitAddTorus d, (mPeriodogram N (fun m ↦ mFourier (-m) ω) x : ℂ) = 1 := by
  rw [integral_ofReal_mPeriodogram_eq_mFejerConv volume N
    (γ := fun k ↦ if k = 0 then 1 else 0) (f := (1 : C(UnitAddTorus d, ℂ)))
    (fun a b _ _ ↦ integrable_mFourier_neg_mul_conj a b)
    (fun a b _ _ ↦ whiteNoise_hcov a b)
    (integrable_const (1 : ℂ))
    whiteNoise_hspec x]
  exact mFejerConv_const hN (1 : ℂ) x

/-- At `N = 0` on any nonempty torus `UnitAddTorus d`, the expected periodogram of the Fourier
white-noise field vanishes identically, witnessing that finite-sample unbiasedness requires
positive bandwidths `∀ i, 0 < N i`. -/
theorem integral_ofReal_mPeriodogram_mFourier_neg_zero [Nonempty d] (x : UnitAddTorus d) :
    ∫ ω : UnitAddTorus d, (mPeriodogram 0 (fun m ↦ mFourier (-m) ω) x : ℂ) = 0 := by
  simp

/-- **Uniform convergence of the expected white-noise periodogram**: on `(UnitAddTorus d, volume)`,
the expected periodogram of `X m ω = mFourier (-m) ω` converges uniformly to the constant unit
spectral density `1 : C(UnitAddTorus d, ℂ)` along `Filter.pi fun _ ↦ Filter.atTop`. -/
theorem tendstoUniformly_integral_ofReal_mPeriodogram_mFourier_neg :
    TendstoUniformly
      (fun (N : d → ℕ) (x : UnitAddTorus d) ↦
        ∫ ω : UnitAddTorus d, (mPeriodogram N (fun m ↦ mFourier (-m) ω) x : ℂ))
      (1 : C(UnitAddTorus d, ℂ))
      (Filter.pi fun _ ↦ atTop) :=
  tendstoUniformly_integral_ofReal_mPeriodogram volume (1 : C(UnitAddTorus d, ℂ))
    integrable_mFourier_neg_mul_conj whiteNoise_hcov whiteNoise_hspec

end GeneralTorus

/-- Explicit nontriviality witness for the two-dimensional compact probability space
`UnitAddTorus (Fin 2)`. -/
theorem nontrivial_unitAddTorus_fin_two : Nontrivial (UnitAddTorus (Fin 2)) :=
  ⟨⟨ridgePoint, 0, ridgePoint_ne_zero⟩⟩

/-- **Domain-authentic two-dimensional white-noise non-vacuity witness**: on the nontrivial compact
probability space `Ω = UnitAddTorus (Fin 2)` with `P = volume`, the stationary random field
`X (m : Fin 2 → ℤ) (ω : UnitAddTorus (Fin 2)) : ℂ := mFourier (-m) ω` has distinct non-constant
lattice marginals (`X 0 ridgePoint ≠ X (Pi.single 0 1) ridgePoint`), orthonormal white-noise
covariance `∫ ω, X a ω * conj (X b ω) = if a = b then 1 else 0`, vanishing zero-bandwidth expected
periodogram, and expected periodogram converging uniformly to `1 : C(UnitAddTorus (Fin 2), ℂ)`
along `Filter.pi fun _ ↦ Filter.atTop`. -/
theorem exists_whiteNoise_mPeriodogram_fin_two :
    Nontrivial (UnitAddTorus (Fin 2)) ∧
      ∃ X : (Fin 2 → ℤ) → UnitAddTorus (Fin 2) → ℂ,
        X 0 ridgePoint ≠ X (Pi.single 0 1) ridgePoint ∧
        (∀ a b : Fin 2 → ℤ,
          ∫ ω : UnitAddTorus (Fin 2), X a ω * conj (X b ω) = if a = b then 1 else 0) ∧
        (∀ x : UnitAddTorus (Fin 2),
          ∫ ω : UnitAddTorus (Fin 2), (mPeriodogram 0 (fun m ↦ X m ω) x : ℂ) = 0) ∧
        TendstoUniformly
          (fun (N : Fin 2 → ℕ) (x : UnitAddTorus (Fin 2)) ↦
            ∫ ω : UnitAddTorus (Fin 2), (mPeriodogram N (fun m ↦ X m ω) x : ℂ))
          (1 : C(UnitAddTorus (Fin 2), ℂ))
          (Filter.pi fun _ ↦ atTop) := by
  refine ⟨nontrivial_unitAddTorus_fin_two, fun m ω ↦ mFourier (-m) ω, ?_,
    integral_mFourier_neg_mul_conj, integral_ofReal_mPeriodogram_mFourier_neg_zero,
    tendstoUniformly_integral_ofReal_mPeriodogram_mFourier_neg⟩
  dsimp only
  have h0 : mFourier (-(0 : Fin 2 → ℤ)) ridgePoint = 1 := by
    simp [mFourier_zero]
  have h1 : mFourier (-(Pi.single (0 : Fin 2) (1 : ℤ))) ridgePoint = -1 := by
    rw [mFourier_neg, mFourier_single ridgePoint 0, ridgePoint_zero, AddCircle.fourier_coe_apply]
    have hexp :
        (2 * Real.pi * Complex.I * (1 : ℤ) * (1 / 2 : ℝ) / (1 : ℝ) : ℂ) =
          Real.pi * Complex.I := by
      push_cast
      ring
    rw [hexp, Complex.exp_pi_mul_I, map_neg, map_one]
  rw [h0, h1]
  norm_num

end WhiteNoiseWitness

end PaperLib.UnitAddTorus
