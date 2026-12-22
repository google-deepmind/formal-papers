module

public import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic
public import PaperLib.Statistics.Nonparametric.GaussianWhiteNoise.Concentration
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Diagonal

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.InfinitePi

/-!
# White Noise Channels, Karhunen–Loève Series, and Mercer Covariance

Paley–Wiener–Zygmund Gaussian white noise sequence equivalence on `L²(timeMeasure 1)` and
Karhunen–Loève Gaussian process series on separable real Hilbert spaces with Mercer covariance
operators under standard Lean axioms:

1. **Hilbert-space series and Parseval risk identities**:
   `ProbabilityTheory.hilbertSeries`, `ProbabilityTheory.hilbertSeries_zero`,
   `ProbabilityTheory.hilbertSeries_of_not_summable`,
   `ProbabilityTheory.inner_hilbertSeries_right`, `ProbabilityTheory.inner_hilbertSeries_left`,
   `ProbabilityTheory.hasSum_hilbertSeries`, `ProbabilityTheory.hilbertSeries_eq_tsum`,
   `ProbabilityTheory.norm_sq_hilbertSeries`, `ProbabilityTheory.inner_hilbertSeries`,
   `ProbabilityTheory.hilbertSeries_finset_sum`,
   `ProbabilityTheory.hilbertBasis_lintegral_norm_sub_sq`, and
   `ProbabilityTheory.hilbertBasis_integral_norm_sub_sq`.
2. **Paley–Wiener–Zygmund white noise observation channel**:
   `ProbabilityTheory.whiteNoiseInner`, `ProbabilityTheory.whiteNoiseInner_def`,
   `ProbabilityTheory.whiteNoisePath`, `ProbabilityTheory.whiteNoisePath_def`,
   `ProbabilityTheory.IsPreBrownianReal.hasLaw_wienerIntegralL2_orthonormal`,
   `ProbabilityTheory.IsPreBrownianReal.iIndepFun_wienerIntegralL2_orthonormal`,
   `ProbabilityTheory.whiteNoiseInner_hasLaw`, `ProbabilityTheory.whiteNoiseInner_basis_iIndepFun`,
   `ProbabilityTheory.whiteNoiseInner_truncation_mse`, and
   `ProbabilityTheory.tendsto_whiteNoiseInner_truncation_mse`.
3. **Karhunen–Loève Hilbert-space series and Mercer covariance operators**:
   `ProbabilityTheory.karhunenLoevePartial`, `ProbabilityTheory.karhunenLoeve`,
   `ProbabilityTheory.karhunenLoevePartial_def`, `ProbabilityTheory.karhunenLoeve_def`,
   `ProbabilityTheory.stronglyMeasurable_karhunenLoevePartial`,
   `ProbabilityTheory.aestronglyMeasurable_karhunenLoevePartial`,
   `ProbabilityTheory.inner_karhunenLoevePartial_basis`,
   `ProbabilityTheory.ae_summable_sq_mul_gaussianReal`,
   `ProbabilityTheory.stronglyMeasurable_karhunenLoeve`,
   `ProbabilityTheory.aestronglyMeasurable_karhunenLoeve`,
   `ProbabilityTheory.karhunenLoeve_inner_basis_ae`,
   `ProbabilityTheory.karhunenLoeve_hasLaw_inner_basis`,
   `ProbabilityTheory.karhunenLoeve_iIndepFun_inner_basis`,
   `ProbabilityTheory.karhunenLoeve_integral_norm_sub_sq`,
   `HilbertBasis.inner_diagonal`,
   `ProbabilityTheory.karhunenLoeve_hasLaw_inner`,
   `ProbabilityTheory.karhunenLoeve_covariance_inner_eq_tsum`, and
   `ProbabilityTheory.karhunenLoeve_covariance_inner`.

## Main declarations

- `ProbabilityTheory.whiteNoiseInner`, `ProbabilityTheory.whiteNoisePath`: continuous-time
  Gaussian white noise observation functional and integrated path on `[0, 1]`.
- `ProbabilityTheory.IsPreBrownianReal.iIndepFun_wienerIntegralL2_orthonormal`,
  `ProbabilityTheory.whiteNoiseInner_hasLaw`, `ProbabilityTheory.whiteNoiseInner_basis_iIndepFun`,
  `ProbabilityTheory.whiteNoiseInner_truncation_mse`,
  `ProbabilityTheory.tendsto_whiteNoiseInner_truncation_mse`: unitary equivalence and $L^2(P)$
  reconstruction between continuous-time Gaussian white noise and countable independent Gaussian
  sequence models.
- `ProbabilityTheory.karhunenLoevePartial`, `ProbabilityTheory.karhunenLoeve`,
  `HilbertBasis.inner_diagonal`, `ProbabilityTheory.karhunenLoeve_hasLaw_inner_basis`,
  `ProbabilityTheory.karhunenLoeve_iIndepFun_inner_basis`,
  `ProbabilityTheory.karhunenLoeve_integral_norm_sub_sq`,
  `ProbabilityTheory.karhunenLoeve_hasLaw_inner`,
  `ProbabilityTheory.karhunenLoeve_covariance_inner_eq_tsum`,
  `ProbabilityTheory.karhunenLoeve_covariance_inner`: Karhunen–Loève series construction,
  coordinate independence, Parseval second moment, marginal Gaussian laws, and Mercer covariance
  calibration over `HilbertBasis.diagonal`.

## References

* Akira Horiguchi, Li Ma, Botond T. Szabó, *Sampling depth trade-off in function estimation
  under a two-level design*, arXiv:2310.02968 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Hilbert-space series and Parseval risk identities -/

section HilbertSeries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma ext_hilbertBasis (ψ : HilbertBasis ℕ ℝ H) {x y : H}
    (h : ∀ k : ℕ, ⟪ψ k, x⟫_ℝ = ⟪ψ k, y⟫_ℝ) : x = y := by
  rw [← sub_eq_zero, ← norm_eq_zero]
  have hs := ψ.hasSum_inner_mul_inner (x - y) (x - y)
  have hz : (fun k : ℕ ↦ ⟪x - y, ψ k⟫_ℝ * ⟪ψ k, x - y⟫_ℝ) = fun _ ↦ 0 := by
    ext k
    rw [inner_sub_right, h k, sub_self, mul_zero]
  rw [hz] at hs
  have hsq : ‖x - y‖ ^ 2 = 0 := by
    simpa only [real_inner_self_eq_norm_sq, ← sq] using hs.unique hasSum_zero
  exact sq_eq_zero_iff.mp hsq

/-- Construct the Hilbert-space vector `∑' k, c k • ψ k` from a square-summable coefficient
sequence `c : ℕ → ℝ` and an orthonormal basis `ψ : HilbertBasis ℕ ℝ H`, returning `0` when `c`
is not square-summable. -/
def hilbertSeries (ψ : HilbertBasis ℕ ℝ H) (c : ℕ → ℝ) : H := by
  classical
  exact if hc : Summable (fun k : ℕ ↦ c k ^ 2) then
    ψ.repr.symm ⟨c, memℓp_gen (by simpa [Real.norm_eq_abs, sq_abs] using hc)⟩
  else 0

/-- Evaluates `hilbertSeries` on a square-summable sequence `c` against `ψ k` on the right. -/
@[simp, grind =]
theorem inner_hilbertSeries_right (ψ : HilbertBasis ℕ ℝ H) {c : ℕ → ℝ}
    (hc : Summable (fun k : ℕ ↦ c k ^ 2)) (k : ℕ) :
    ⟪hilbertSeries ψ c, ψ k⟫_ℝ = c k := by
  classical
  unfold hilbertSeries
  split_ifs
  rw [real_inner_comm, ← ψ.repr_apply_apply, ψ.repr.apply_symm_apply, lp.coe_mk]

/-- Evaluates `hilbertSeries` on a square-summable sequence `c` against `ψ k` on the left. -/
@[simp, grind =]
theorem inner_hilbertSeries_left (ψ : HilbertBasis ℕ ℝ H) {c : ℕ → ℝ}
    (hc : Summable (fun k : ℕ ↦ c k ^ 2)) (k : ℕ) :
    ⟪ψ k, hilbertSeries ψ c⟫_ℝ = c k := by
  rw [real_inner_comm, inner_hilbertSeries_right ψ hc k]

/-- The Hilbert-space series with zero coefficients vanishes. -/
@[simp, grind =]
theorem hilbertSeries_zero (ψ : HilbertBasis ℕ ℝ H) :
    hilbertSeries ψ 0 = 0 := by
  refine ext_hilbertBasis ψ fun k ↦ ?_
  rw [inner_hilbertSeries_left ψ (by simp) k, Pi.zero_apply, inner_zero_right]

/-- `hilbertSeries` vanishes when the coefficient sequence is not square-summable. -/
theorem hilbertSeries_of_not_summable (ψ : HilbertBasis ℕ ℝ H) {c : ℕ → ℝ}
    (hc : ¬ Summable (fun k : ℕ ↦ c k ^ 2)) :
    hilbertSeries ψ c = 0 := by
  classical
  unfold hilbertSeries
  split_ifs
  rfl

/-- Unconditional norm convergence of `∑ k, c k • ψ k` to `hilbertSeries ψ c`. -/
theorem hasSum_hilbertSeries (ψ : HilbertBasis ℕ ℝ H) {c : ℕ → ℝ}
    (hc : Summable (fun k : ℕ ↦ c k ^ 2)) :
    HasSum (fun k : ℕ ↦ c k • ψ k) (hilbertSeries ψ c) := by
  classical
  unfold hilbertSeries
  split_ifs
  exact ψ.hasSum_repr_symm ⟨c, memℓp_gen (by simpa [Real.norm_eq_abs, sq_abs] using hc)⟩

/-- Representation of `hilbertSeries ψ c` as an infinite `tsum`. -/
theorem hilbertSeries_eq_tsum (ψ : HilbertBasis ℕ ℝ H) {c : ℕ → ℝ}
    (hc : Summable (fun k : ℕ ↦ c k ^ 2)) :
    hilbertSeries ψ c = ∑' k : ℕ, c k • ψ k :=
  (hasSum_hilbertSeries ψ hc).tsum_eq.symm

/-- Parseval's identity for the squared norm of `hilbertSeries ψ c`. -/
theorem norm_sq_hilbertSeries (ψ : HilbertBasis ℕ ℝ H) {c : ℕ → ℝ}
    (hc : Summable (fun k : ℕ ↦ c k ^ 2)) :
    ‖hilbertSeries ψ c‖ ^ 2 = ∑' k : ℕ, c k ^ 2 := by
  have h1 := ψ.hasSum_inner_mul_inner (hilbertSeries ψ c) (hilbertSeries ψ c)
  have hts : ‖hilbertSeries ψ c‖ ^ 2 =
      ∑' k : ℕ, ⟪ψ k, hilbertSeries ψ c⟫_ℝ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq, real_inner_comm (hilbertSeries ψ c), ← sq] using
      h1.tsum_eq.symm
  rw [hts]
  exact tsum_congr fun k ↦ by rw [inner_hilbertSeries_left ψ hc k]

/-- Parseval's identity for the inner product of two `hilbertSeries` expansions. -/
theorem inner_hilbertSeries (ψ : HilbertBasis ℕ ℝ H) {c d : ℕ → ℝ}
    (hc : Summable (fun k : ℕ ↦ c k ^ 2)) (hd : Summable (fun k : ℕ ↦ d k ^ 2)) :
    ⟪hilbertSeries ψ c, hilbertSeries ψ d⟫_ℝ = ∑' k : ℕ, c k * d k := by
  rw [← ψ.tsum_inner_mul_inner (hilbertSeries ψ c) (hilbertSeries ψ d)]
  refine tsum_congr fun k ↦ ?_
  rw [inner_hilbertSeries_right ψ hc k, inner_hilbertSeries_left ψ hd k]

/-- Finite-support specialization of `hilbertSeries`. -/
theorem hilbertSeries_finset_sum (ψ : HilbertBasis ℕ ℝ H) (s : Finset ℕ) (c : ℕ → ℝ) :
    hilbertSeries ψ (fun k ↦ if k ∈ s then c k else 0) = ∑ k ∈ s, c k • ψ k := by
  have hc : Summable (fun k : ℕ ↦ (if k ∈ s then c k else 0) ^ 2) := by
    refine summable_of_ne_finset_zero (s := s) fun k hk ↦ ?_
    simp [hk]
  refine ext_hilbertBasis ψ fun k ↦ ?_
  rw [inner_hilbertSeries_left ψ hc k, inner_sum]
  by_cases hk : k ∈ s
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
    symm
    rw [Finset.sum_eq_single k (fun j _ hj ↦ ?_) (fun h ↦ absurd hk h)]
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, ψ.orthonormal.1 k, one_pow, mul_one]
    · rw [real_inner_smul_right, orthonormal_iff_ite.mp ψ.orthonormal k j,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hj, mul_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hkj : k ≠ j := fun h ↦ hk (h ▸ hj)
    rw [real_inner_smul_right, orthonormal_iff_ite.mp ψ.orthonormal k j,
      ite_eq_right_iff.mpr fun h ↦ absurd h hkj, mul_zero]

/-- Parseval's identity in `ℝ≥0∞` for a.e.-strongly measurable Hilbert-space random variables. -/
theorem hilbertBasis_lintegral_norm_sub_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ψ : HilbertBasis ℕ ℝ H) {fhat : Ω → H} (hfhat : AEStronglyMeasurable fhat P) (g : H) :
    ∫⁻ ω, ENNReal.ofReal (‖fhat ω - g‖ ^ 2) ∂P =
      ∑' k : ℕ, ∫⁻ ω, ENNReal.ofReal ((⟪fhat ω, ψ k⟫_ℝ - ⟪g, ψ k⟫_ℝ) ^ 2) ∂P := by
  have haemeas : ∀ k : ℕ,
      AEMeasurable (fun ω ↦ ENNReal.ofReal ((⟪fhat ω, ψ k⟫_ℝ - ⟪g, ψ k⟫_ℝ) ^ 2)) P := fun k ↦ by
    have h1 : AEStronglyMeasurable (fun ω ↦ ⟪fhat ω, ψ k⟫_ℝ - ⟪g, ψ k⟫_ℝ) P :=
      (hfhat.inner aestronglyMeasurable_const).sub aestronglyMeasurable_const
    exact ENNReal.measurable_ofReal.comp_aemeasurable (h1.pow 2).aemeasurable
  rw [← lintegral_tsum haemeas]
  refine lintegral_congr_ae (ae_of_all P fun ω ↦ ?_)
  dsimp only
  have hsum : HasSum (fun k : ℕ ↦ ⟪fhat ω - g, ψ k⟫_ℝ ^ 2) (‖fhat ω - g‖ ^ 2) := by
    have h1 := ψ.hasSum_inner_mul_inner (fhat ω - g) (fhat ω - g)
    simpa only [real_inner_self_eq_norm_sq, real_inner_comm (ψ _), ← sq] using h1
  have hterm : (fun k : ℕ ↦ ENNReal.ofReal ((⟪fhat ω, ψ k⟫_ℝ - ⟪g, ψ k⟫_ℝ) ^ 2)) =
      fun k : ℕ ↦ ENNReal.ofReal (⟪fhat ω - g, ψ k⟫_ℝ ^ 2) := by
    ext k
    rw [inner_sub_left]
  rw [hterm, ← hsum.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun k ↦ sq_nonneg _) hsum.summable]

/-- Parseval's risk identity in `ℝ` for square-integrable Hilbert-space estimators. -/
theorem hilbertBasis_integral_norm_sub_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ψ : HilbertBasis ℕ ℝ H) {fhat : Ω → H} (hfhat : AEStronglyMeasurable fhat P) (g : H)
    (hint : Integrable (fun ω ↦ ‖fhat ω - g‖ ^ 2) P) :
    ∫ ω, ‖fhat ω - g‖ ^ 2 ∂P =
      ∑' k : ℕ, ∫ ω, (⟪fhat ω, ψ k⟫_ℝ - ⟪g, ψ k⟫_ℝ) ^ 2 ∂P := by
  have hlint := hilbertBasis_lintegral_norm_sub_sq P ψ hfhat g
  have htop : (∫⁻ ω, ENNReal.ofReal (‖fhat ω - g‖ ^ 2) ∂P) ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable hint.aestronglyMeasurable
      (ae_of_all P fun _ ↦ sq_nonneg _)).mpr hint
  have hcoord_aesm : ∀ k : ℕ,
      AEStronglyMeasurable (fun ω ↦ (⟪fhat ω, ψ k⟫_ℝ - ⟪g, ψ k⟫_ℝ) ^ 2) P := fun k ↦
    ((hfhat.inner aestronglyMeasurable_const).sub aestronglyMeasurable_const).pow 2
  have hcoord_ne_top : ∀ k : ℕ,
      (∫⁻ ω, ENNReal.ofReal ((⟪fhat ω, ψ k⟫_ℝ - ⟪g, ψ k⟫_ℝ) ^ 2) ∂P) ≠ ⊤ := by
    intro k
    have hle : (∫⁻ ω, ENNReal.ofReal ((⟪fhat ω, ψ k⟫_ℝ - ⟪g, ψ k⟫_ℝ) ^ 2) ∂P) ≤
        ∑' j : ℕ, ∫⁻ ω, ENNReal.ofReal ((⟪fhat ω, ψ j⟫_ℝ - ⟪g, ψ j⟫_ℝ) ^ 2) ∂P :=
      le_tsum (fun j ↦ ∫⁻ ω, ENNReal.ofReal ((⟪fhat ω, ψ j⟫_ℝ - ⟪g, ψ j⟫_ℝ) ^ 2) ∂P) k
    rw [← hlint] at hle
    exact (lt_of_le_of_lt hle htop.lt_top).ne
  have hcoord_int : ∀ k : ℕ, Integrable (fun ω ↦ (⟪fhat ω, ψ k⟫_ℝ - ⟪g, ψ k⟫_ℝ) ^ 2) P :=
    fun k ↦ (lintegral_ofReal_ne_top_iff_integrable (hcoord_aesm k)
      (ae_of_all P fun _ ↦ sq_nonneg _)).mp (hcoord_ne_top k)
  have hlhs : ∫ ω, ‖fhat ω - g‖ ^ 2 ∂P =
      (∫⁻ ω, ENNReal.ofReal (‖fhat ω - g‖ ^ 2) ∂P).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all P fun _ ↦ sq_nonneg _)
      hint.aestronglyMeasurable
  have hrhs : ∀ k : ℕ, ∫ ω, (⟪fhat ω, ψ k⟫_ℝ - ⟪g, ψ k⟫_ℝ) ^ 2 ∂P =
      (∫⁻ ω, ENNReal.ofReal ((⟪fhat ω, ψ k⟫_ℝ - ⟪g, ψ k⟫_ℝ) ^ 2) ∂P).toReal :=
    fun k ↦ integral_eq_lintegral_of_nonneg_ae (ae_of_all P fun _ ↦ sq_nonneg _)
      (hcoord_int k).aestronglyMeasurable
  simp_rw [hrhs]
  rw [hlhs, hlint, ENNReal.tsum_toReal_eq hcoord_ne_top]

end HilbertSeries

/-! ### 2. Paley–Wiener–Zygmund white noise channel and sequence equivalence -/

section WhiteNoiseChannel

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Continuous-time Gaussian white noise observation functional
`⟨Y, φ⟩ = ⟨f, φ⟩ + σ ∫₀¹ φ(t) dW_t` on `L²(timeMeasure 1)`. -/
def whiteNoiseInner (hB : IsPreBrownianReal B P) (f : Lp ℝ 2 (timeMeasure 1)) (σ : ℝ)
    (φ : Lp ℝ 2 (timeMeasure 1)) (ω : Ω) : ℝ :=
  ⟪f, φ⟫_ℝ + σ * hB.wienerIntegralL2 1 φ ω

/-- Definitional unfolding of `ProbabilityTheory.whiteNoiseInner`. -/
theorem whiteNoiseInner_def (hB : IsPreBrownianReal B P) (f : Lp ℝ 2 (timeMeasure 1)) (σ : ℝ)
    (φ : Lp ℝ 2 (timeMeasure 1)) (ω : Ω) :
    whiteNoiseInner hB f σ φ ω = ⟪f, φ⟫_ℝ + σ * hB.wienerIntegralL2 1 φ ω := by
  rfl

/-- Integrated observation path `Y_t = ⟨Y, 1_{(0, t]}⟩` of the Gaussian white noise model on
`[0, 1]`. -/
def whiteNoisePath (hB : IsPreBrownianReal B P) (f : Lp ℝ 2 (timeMeasure 1)) (σ : ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  whiteNoiseInner hB f σ
    (indicatorConstLp 2 (s := Ioc 0 t) measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)) ω

/-- Definitional unfolding of `ProbabilityTheory.whiteNoisePath`. -/
theorem whiteNoisePath_def (hB : IsPreBrownianReal B P) (f : Lp ℝ 2 (timeMeasure 1)) (σ : ℝ)
    (t : ℝ≥0) (ω : Ω) :
    whiteNoisePath hB f σ t ω =
      whiteNoiseInner hB f σ
        (indicatorConstLp 2 (s := Ioc 0 t) measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)) ω := by
  rfl

/-- For any orthonormal sequence `(ψ k)` in `L²(timeMeasure T)`, each Wiener integral
`hB.wienerIntegralL2 T (ψ k)` has standard normal law `gaussianReal 0 1`. -/
theorem IsPreBrownianReal.hasLaw_wienerIntegralL2_orthonormal (hB : IsPreBrownianReal B P)
    (T : ℝ≥0) {ψ : ℕ → Lp ℝ 2 (timeMeasure T)} (hψ : Orthonormal ℝ ψ) (k : ℕ) :
    HasLaw (fun ω ↦ hB.wienerIntegralL2 T (ψ k) ω) (gaussianReal 0 1) P := by
  have h := hB.hasLaw_wienerIntegralL2 T (ψ k)
  have hnorm : ‖ψ k‖₊ ^ 2 = 1 := by
    ext
    simp [hψ.1 k]
  rwa [hnorm] at h

/-- For any orthonormal sequence `(ψ k)` in `L²(timeMeasure T)`, the Wiener integrals
`k ↦ hB.wienerIntegralL2 T (ψ k)` are mutually independent under `P`. -/
theorem IsPreBrownianReal.iIndepFun_wienerIntegralL2_orthonormal (hB : IsPreBrownianReal B P)
    (T : ℝ≥0) {ψ : ℕ → Lp ℝ 2 (timeMeasure T)} (hψ : Orthonormal ℝ ψ) :
    iIndepFun (fun k ω ↦ hB.wienerIntegralL2 T (ψ k) ω) P := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hfin : ∀ s : Finset ℕ, iIndepFun (fun (i : s) ω ↦ hB.wienerIntegralL2 T (ψ i.val) ω) P := by
    intro s
    have haemeas : AEMeasurable (fun ω (i : s) ↦ hB.wienerIntegralL2 T (ψ i.val) ω) P :=
      AEMeasurable.of_eval fun i ↦ (Lp.stronglyMeasurable _).aemeasurable
    have hjoint : HasGaussianLaw (fun ω (i : s) ↦ hB.wienerIntegralL2 T (ψ i.val) ω) P := by
      refine ⟨haemeas, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
      let c : s → ℝ := fun i ↦ L (Pi.single i 1)
      have hL_eq (x : s → ℝ) : L x = ∑ i : s, c i * x i := by
        have hx : x = ∑ i : s, x i • Pi.single i (1 : ℝ) := by
          ext j
          simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hx]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      let h : Lp ℝ 2 (timeMeasure T) := ∑ i : s, c i • ψ i.val
      refine ⟨0, ‖h‖₊ ^ 2, ?_⟩
      rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable haemeas]
      have hae : L ∘ (fun ω (i : s) ↦ hB.wienerIntegralL2 T (ψ i.val) ω) =ᵐ[P]
          hB.wienerIntegralL2 T h := by
        have hlin : hB.wienerIntegralL2 T h =
            ∑ i : s, c i • hB.wienerIntegralL2 T (ψ i.val) := by
          simp [h, map_sum, map_smul]
        rw [hlin]
        have hcoe_sum := Lp.coeFn_finsetSum (s := Finset.univ)
          (fun i : s ↦ c i • hB.wienerIntegralL2 T (ψ i.val))
        have hcoe_terms : ∀ᵐ ω ∂P, ∀ i : s,
            (c i • hB.wienerIntegralL2 T (ψ i.val) : Lp ℝ 2 P) ω =
              c i * hB.wienerIntegralL2 T (ψ i.val) ω := by
          refine ae_all_iff.mpr fun i ↦ ?_
          filter_upwards [Lp.coeFn_smul (c i) (hB.wienerIntegralL2 T (ψ i.val))] with ω h1
          rw [h1]
          simp [Pi.smul_apply, smul_eq_mul]
        filter_upwards [hcoe_sum, hcoe_terms] with ω h1 h2
        simp only [Function.comp_apply, hL_eq, h1, Finset.sum_apply]
        exact Finset.sum_congr rfl fun i _ ↦ (h2 i).symm
      rw [Measure.map_congr hae, (hB.hasLaw_wienerIntegralL2 T h).map_eq]
    refine hjoint.iIndepFun_of_covariance_eq_zero fun i j hij ↦ ?_
    rw [hB.covariance_wienerIntegralL2 T (ψ i.val) (ψ j.val)]
    exact (orthonormal_iff_ite.mp hψ i.val j.val).trans (ite_eq_right_iff.mpr fun h ↦ absurd
      (Subtype.ext h) hij)
  rw [iIndepFun_iff]
  intro s f' hf'
  let g' : s → Set Ω := fun i ↦ f' i.val
  have hg' : ∀ i : s, MeasurableSet[MeasurableSpace.comap
      (fun ω ↦ hB.wienerIntegralL2 T (ψ i.val) ω) inferInstance] (g' i) :=
          fun i ↦ hf' i.val i.property
  have hmeas := (hfin s).meas_iInter hg'
  have hinter : (⋂ i ∈ s, f' i) = ⋂ i : s, g' i := by
    ext ω
    simp [g']
  have hprod : (∏ i ∈ s, P (f' i)) = ∏ i : s, P (g' i) :=
    (Finset.prod_coe_sort s fun i ↦ P (f' i)).symm
  rw [hinter, hprod, hmeas]

/-- Marginal Gaussian law of `whiteNoiseInner hB f σ φ`. -/
theorem whiteNoiseInner_hasLaw (hB : IsPreBrownianReal B P) (f : Lp ℝ 2 (timeMeasure 1))
    {σ : ℝ} (hσ : 0 ≤ σ) (φ : Lp ℝ 2 (timeMeasure 1)) :
    HasLaw (whiteNoiseInner hB f σ φ)
      (gaussianReal ⟪f, φ⟫_ℝ (σ.toNNReal ^ 2 * ‖φ‖₊ ^ 2)) P := by
  have hW := hB.hasLaw_wienerIntegralL2 1 φ
  have hmul : HasLaw (fun ω ↦ σ * hB.wienerIntegralL2 1 φ ω)
      (gaussianReal 0 (σ.toNNReal ^ 2 * ‖φ‖₊ ^ 2)) P := by
    refine ⟨aemeasurable_const.mul hW.aemeasurable, ?_⟩
    have hmap : (P.map fun ω ↦ σ * hB.wienerIntegralL2 1 φ ω) =
        (P.map fun ω ↦ hB.wienerIntegralL2 1 φ ω).map (σ * ·) :=
      (AEMeasurable.map_map_of_aemeasurable (measurable_const_mul σ).aemeasurable
        hW.aemeasurable).symm
    rw [hmap, hW.map_eq, gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp [Real.coe_toNNReal σ hσ]
  change HasLaw (fun ω ↦ ⟪f, φ⟫_ℝ + σ * hB.wienerIntegralL2 1 φ ω)
    (gaussianReal ⟪f, φ⟫_ℝ (σ.toNNReal ^ 2 * ‖φ‖₊ ^ 2)) P
  refine ⟨aemeasurable_const.add hmul.aemeasurable, ?_⟩
  have hmap : (P.map fun ω ↦ ⟪f, φ⟫_ℝ + σ * hB.wienerIntegralL2 1 φ ω) =
      (P.map fun ω ↦ σ * hB.wienerIntegralL2 1 φ ω).map (⟪f, φ⟫_ℝ + ·) :=
    (AEMeasurable.map_map_of_aemeasurable (measurable_const_add _).aemeasurable
      hmul.aemeasurable).symm
  rw [hmap, hmul.map_eq, gaussianReal_map_const_add, zero_add]

/-- For any Hilbert basis `ψ` of `L²(timeMeasure 1)`, the white noise coordinates
`k ↦ whiteNoiseInner hB f σ (ψ k)` are mutually independent and distributed as
`N(⟪f, ψ k⟫, σ²)`. -/
theorem whiteNoiseInner_basis_iIndepFun (hB : IsPreBrownianReal B P)
    (f : Lp ℝ 2 (timeMeasure 1)) {σ : ℝ} (hσ : 0 ≤ σ)
    (ψ : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure 1))) :
    iIndepFun (fun k ↦ whiteNoiseInner hB f σ (ψ k)) P ∧
      ∀ k : ℕ, HasLaw (whiteNoiseInner hB f σ (ψ k))
        (gaussianReal ⟪f, ψ k⟫_ℝ (σ.toNNReal ^ 2)) P := by
  refine ⟨?_, fun k ↦ ?_⟩
  · have hind := hB.iIndepFun_wienerIntegralL2_orthonormal 1 ψ.orthonormal
    have hcomp : (fun k ↦ whiteNoiseInner hB f σ (ψ k)) =
        fun k ↦ (fun z : ℝ ↦ ⟪f, ψ k⟫_ℝ + σ * z) ∘
          (fun ω ↦ hB.wienerIntegralL2 1 (ψ k) ω) := by
      ext k ω
      rfl
    rw [hcomp]
    exact hind.comp (fun k z ↦ ⟪f, ψ k⟫_ℝ + σ * z) fun k ↦ by fun_prop
  · have h := whiteNoiseInner_hasLaw hB f hσ (ψ k)
    have hnorm : ‖ψ k‖₊ ^ 2 = 1 := by
      ext
      simp [ψ.orthonormal.1 k]
    rwa [hnorm, mul_one] at h

/-- Exact $L^2(P)$ truncation identity for reconstructing `whiteNoiseInner hB f σ φ` from the
first `K` basis coordinates `Y_k = whiteNoiseInner hB f σ (ψ k)`:
`E[(⟨Y, φ⟩ - ∑_{k < K} ⟨φ, ψ_k⟩ Y_k)²] = ⟨f, φ - φ_K⟩² + σ² ∑_{k ≥ K} ⟨φ, ψ_{k+K}⟩²`. -/
theorem whiteNoiseInner_truncation_mse (hB : IsPreBrownianReal B P)
    (f : Lp ℝ 2 (timeMeasure 1)) (σ : ℝ) (ψ : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure 1)))
    (φ : Lp ℝ 2 (timeMeasure 1)) (K : ℕ) :
    ∫ ω, (whiteNoiseInner hB f σ φ ω -
        ∑ k ∈ Finset.range K, ⟪φ, ψ k⟫_ℝ * whiteNoiseInner hB f σ (ψ k) ω) ^ 2 ∂P =
      ⟪f, φ - ∑ k ∈ Finset.range K, ⟪φ, ψ k⟫_ℝ • ψ k⟫_ℝ ^ 2 +
        σ ^ 2 * ∑' k : ℕ, ⟪φ, ψ (k + K)⟫_ℝ ^ 2 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let φK : Lp ℝ 2 (timeMeasure 1) := ∑ k ∈ Finset.range K, ⟪φ, ψ k⟫_ℝ • ψ k
  let rem : Lp ℝ 2 (timeMeasure 1) := φ - φK
  have hdiff_ae : (fun ω ↦ whiteNoiseInner hB f σ φ ω -
      ∑ k ∈ Finset.range K, ⟪φ, ψ k⟫_ℝ * whiteNoiseInner hB f σ (ψ k) ω) =ᵐ[P]
      fun ω ↦ ⟪f, rem⟫_ℝ + σ * hB.wienerIntegralL2 1 rem ω := by
    have hlin : hB.wienerIntegralL2 1 rem = hB.wienerIntegralL2 1 φ -
        ∑ k ∈ Finset.range K, ⟪φ, ψ k⟫_ℝ • hB.wienerIntegralL2 1 (ψ k) := by
      simp [rem, φK, map_sub, map_sum, map_smul]
    have hcoe_sub := Lp.coeFn_sub (hB.wienerIntegralL2 1 φ)
      (∑ k ∈ Finset.range K, ⟪φ, ψ k⟫_ℝ • hB.wienerIntegralL2 1 (ψ k))
    have hcoe_sum := Lp.coeFn_finsetSum (s := Finset.range K)
      (fun k ↦ ⟪φ, ψ k⟫_ℝ • hB.wienerIntegralL2 1 (ψ k))
    have hcoe_terms : ∀ᶠ ω in ae P, ∀ k ∈ Finset.range K,
        (⟪φ, ψ k⟫_ℝ • hB.wienerIntegralL2 1 (ψ k) : Lp ℝ 2 P) ω =
          ⟪φ, ψ k⟫_ℝ * hB.wienerIntegralL2 1 (ψ k) ω := by
      refine eventually_all_finset (Finset.range K) |>.mpr fun k _ ↦ ?_
      filter_upwards [Lp.coeFn_smul ⟪φ, ψ k⟫_ℝ (hB.wienerIntegralL2 1 (ψ k))] with ω h1
      rw [h1]
      simp [Pi.smul_apply, smul_eq_mul]
    filter_upwards [hcoe_sub, hcoe_sum, hcoe_terms] with ω h1 h2 h3
    rw [hlin, h1, Pi.sub_apply, h2, Finset.sum_apply]
    have hf_orth : ⟪f, rem⟫_ℝ = ⟪f, φ⟫_ℝ - ∑ k ∈ Finset.range K, ⟪φ, ψ k⟫_ℝ * ⟪f, ψ k⟫_ℝ := by
      simp [rem, φK, inner_sub_right, inner_sum, real_inner_smul_right]
    simp only [whiteNoiseInner]
    have hsum_eq : (∑ k ∈ Finset.range K,
          ⟪φ, ψ k⟫_ℝ * (⟪f, ψ k⟫_ℝ + σ * hB.wienerIntegralL2 1 (ψ k) ω)) =
        (∑ k ∈ Finset.range K, ⟪φ, ψ k⟫_ℝ * ⟪f, ψ k⟫_ℝ) +
          σ * ∑ k ∈ Finset.range K, (⟪φ, ψ k⟫_ℝ • hB.wienerIntegralL2 1 (ψ k) : Lp ℝ 2 P) ω := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [h3 k hk]
      ring
    rw [hsum_eq, hf_orth]
    ring
  have hsq_ae : (fun ω ↦ (whiteNoiseInner hB f σ φ ω -
      ∑ k ∈ Finset.range K, ⟪φ, ψ k⟫_ℝ * whiteNoiseInner hB f σ (ψ k) ω) ^ 2) =ᵐ[P]
      fun ω ↦ ⟪f, rem⟫_ℝ ^ 2 + 2 * ⟪f, rem⟫_ℝ * σ * hB.wienerIntegralL2 1 rem ω +
        σ ^ 2 * (hB.wienerIntegralL2 1 rem ω) ^ 2 := by
    filter_upwards [hdiff_ae] with ω hω
    rw [hω]
    ring
  rw [integral_congr_ae hsq_ae]
  have hint_W : Integrable (fun ω ↦ hB.wienerIntegralL2 1 rem ω) P :=
    (Lp.memLp (hB.wienerIntegralL2 1 rem)).integrable one_le_two
  have hint_W2 : Integrable (fun ω ↦ (hB.wienerIntegralL2 1 rem ω) ^ 2) P :=
    (Lp.memLp (hB.wienerIntegralL2 1 rem)).integrable_sq
  have hint1 : Integrable (fun ω ↦ ⟪f, rem⟫_ℝ ^ 2 +
      2 * ⟪f, rem⟫_ℝ * σ * hB.wienerIntegralL2 1 rem ω) P :=
    (integrable_const _).add (hint_W.const_mul _)
  rw [integral_add hint1 (hint_W2.const_mul _),
    integral_add (integrable_const _) (hint_W.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul, hB.integral_wienerIntegralL2_eq_zero, mul_zero, add_zero,
    integral_const_mul]
  have hvar : ∫ ω, (hB.wienerIntegralL2 1 rem ω) ^ 2 ∂P = ‖rem‖ ^ 2 := by
    have hv := hB.variance_wienerIntegralL2 1 rem
    rw [variance_eq_sub (Lp.memLp _), hB.integral_wienerIntegralL2_eq_zero] at hv
    simpa [Pi.mul_apply, sq] using hv
  rw [hvar]
  congr 2
  have hparseval : ‖rem‖ ^ 2 = ∑' k : ℕ, ⟪rem, ψ k⟫_ℝ ^ 2 := by
    have h1 := ψ.hasSum_inner_mul_inner rem rem
    simpa only [real_inner_self_eq_norm_sq, real_inner_comm (ψ _), ← sq] using h1.tsum_eq.symm
  have hsumm : Summable (fun k : ℕ ↦ ⟪rem, ψ k⟫_ℝ ^ 2) := by
    have h1 := ψ.summable_inner_mul_inner rem rem
    simpa only [real_inner_comm (ψ _), ← sq] using h1
  rw [hparseval, ← hsumm.sum_add_tsum_nat_add K]
  have hzero : ∑ k ∈ Finset.range K, ⟪rem, ψ k⟫_ℝ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hinner : ⟪rem, ψ k⟫_ℝ = 0 := by
      simp only [rem, φK, inner_sub_left, sum_inner, real_inner_smul_left]
      rw [Finset.sum_eq_single k (fun j _ hj ↦ ?_) (fun h ↦ absurd hk h)]
      · rw [orthonormal_iff_ite.mp ψ.orthonormal k k, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          mul_one, sub_self]
      · rw [orthonormal_iff_ite.mp ψ.orthonormal j k, ite_eq_right_iff.mpr (fun h ↦ absurd h hj),
          mul_zero]
    rw [hinner, sq, mul_zero]
  rw [hzero, zero_add]
  refine tsum_congr fun k ↦ ?_
  have hinner : ⟪rem, ψ (k + K)⟫_ℝ = ⟪φ, ψ (k + K)⟫_ℝ := by
    simp only [rem, φK, inner_sub_left, sum_inner, real_inner_smul_left]
    have hsum0 : ∑ j ∈ Finset.range K, ⟪φ, ψ j⟫_ℝ * ⟪ψ j, ψ (k + K)⟫_ℝ = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjne : j ≠ k + K := by have := Finset.mem_range.mp hj; omega
      rw [orthonormal_iff_ite.mp ψ.orthonormal j (k + K),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hjne), mul_zero]
    rw [hsum0, sub_zero]
  rw [hinner]

/-- Mean-square convergence `E[(⟨Y, φ⟩ - ∑_{k < K} ⟨φ, ψ_k⟩ Y_k)²] → 0` as `K → ∞`, showing that
every continuous-time observation functional is recoverable in $L^2(P)$ from the basis sequence
`(Y_k)_{k ∈ ℕ}`. -/
theorem tendsto_whiteNoiseInner_truncation_mse (hB : IsPreBrownianReal B P)
    (f : Lp ℝ 2 (timeMeasure 1)) (σ : ℝ) (ψ : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure 1)))
    (φ : Lp ℝ 2 (timeMeasure 1)) :
    Tendsto (fun K : ℕ ↦ ∫ ω, (whiteNoiseInner hB f σ φ ω -
        ∑ k ∈ Finset.range K, ⟪φ, ψ k⟫_ℝ * whiteNoiseInner hB f σ (ψ k) ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
  simp_rw [whiteNoiseInner_truncation_mse]
  have hs_basis : HasSum (fun k : ℕ ↦ ⟪φ, ψ k⟫_ℝ • ψ k) φ := by
    refine (ψ.hasSum_repr φ).congr_fun fun k ↦ ?_
    rw [ψ.repr_apply_apply, real_inner_comm]
  have htend_rem : Tendsto (fun K : ℕ ↦ φ - ∑ k ∈ Finset.range K, ⟪φ, ψ k⟫_ℝ • ψ k)
      atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := φ)).sub hs_basis.tendsto_sum_nat
    rwa [sub_self] at h
  have htend_det : Tendsto
      (fun K : ℕ ↦ ⟪f, φ - ∑ k ∈ Finset.range K, ⟪φ, ψ k⟫_ℝ • ψ k⟫_ℝ ^ 2)
      atTop (𝓝 0) := by
    have hcont : Continuous (fun u : Lp ℝ 2 (timeMeasure 1) ↦ ⟪f, u⟫_ℝ ^ 2) := by fun_prop
    have h := hcont.continuousAt.tendsto.comp htend_rem
    simpa only [Function.comp_def, inner_zero_right, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] using h
  have hs_sq : Summable (fun k : ℕ ↦ ⟪φ, ψ k⟫_ℝ ^ 2) := by
    simpa only [real_inner_comm (ψ _), ← sq] using ψ.summable_inner_mul_inner φ φ
  have htend_tail : Tendsto (fun K : ℕ ↦ ∑' k : ℕ, ⟪φ, ψ (k + K)⟫_ℝ ^ 2) atTop (𝓝 0) := by
    have heq : (fun K : ℕ ↦ ∑' k : ℕ, ⟪φ, ψ (k + K)⟫_ℝ ^ 2) =
        fun K : ℕ ↦ (∑' k : ℕ, ⟪φ, ψ k⟫_ℝ ^ 2) - ∑ k ∈ Finset.range K, ⟪φ, ψ k⟫_ℝ ^ 2 := by
      ext K
      linarith [hs_sq.sum_add_tsum_nat_add K]
    rw [heq]
    have h := (tendsto_const_nhds (x := ∑' k : ℕ, ⟪φ, ψ k⟫_ℝ ^ 2)).sub hs_sq.hasSum.tendsto_sum_nat
    rwa [sub_self] at h
  simpa using htend_det.add (tendsto_const_nhds.mul htend_tail)

end WhiteNoiseChannel

/-! ### 3. Karhunen–Loève series and Mercer covariance operators -/

section KarhunenLoeve

variable {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Finite `K`-mode Karhunen–Loève partial sum `m + ∑_{k < K} √(λ_k) Z_k ψ_k`. -/
def karhunenLoevePartial (ψ : HilbertBasis ℕ ℝ H) (m : H) (lam : ℕ → ℝ≥0)
    (Z : ℕ → Ω → ℝ) (K : ℕ) (ω : Ω) : H :=
  m + ∑ k ∈ Finset.range K, (√(lam k : ℝ) * Z k ω) • ψ k

/-- Infinite Karhunen–Loève series `m + ∑' k, √(λ_k) Z_k ψ_k`. -/
def karhunenLoeve (ψ : HilbertBasis ℕ ℝ H) (m : H) (lam : ℕ → ℝ≥0)
    (Z : ℕ → Ω → ℝ) (ω : Ω) : H :=
  m + hilbertSeries ψ (fun k ↦ √(lam k : ℝ) * Z k ω)

/-- Definitional unfolding of `ProbabilityTheory.karhunenLoevePartial`. -/
theorem karhunenLoevePartial_def (ψ : HilbertBasis ℕ ℝ H) (m : H) (lam : ℕ → ℝ≥0)
    (Z : ℕ → Ω → ℝ) (K : ℕ) (ω : Ω) :
    karhunenLoevePartial ψ m lam Z K ω =
      m + ∑ k ∈ Finset.range K, (√(lam k : ℝ) * Z k ω) • ψ k := by
  rfl

/-- Definitional unfolding of `ProbabilityTheory.karhunenLoeve`. -/
theorem karhunenLoeve_def (ψ : HilbertBasis ℕ ℝ H) (m : H) (lam : ℕ → ℝ≥0)
    (Z : ℕ → Ω → ℝ) (ω : Ω) :
    karhunenLoeve ψ m lam Z ω = m + hilbertSeries ψ (fun k ↦ √(lam k : ℝ) * Z k ω) := by
  rfl

/-- Exact basis projection of `karhunenLoevePartial`. -/
theorem inner_karhunenLoevePartial_basis (ψ : HilbertBasis ℕ ℝ H) (m : H) (lam : ℕ → ℝ≥0)
    (Z : ℕ → Ω → ℝ) (K : ℕ) (ω : Ω) (k : ℕ) :
    ⟪karhunenLoevePartial ψ m lam Z K ω, ψ k⟫_ℝ =
      ⟪m, ψ k⟫_ℝ + if k < K then √(lam k : ℝ) * Z k ω else 0 := by
  simp only [karhunenLoevePartial, inner_add_left, sum_inner, real_inner_smul_left]
  congr 1
  by_cases hk : k < K
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
    rw [Finset.sum_eq_single k (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_range.mpr hk) h)]
    · rw [orthonormal_iff_ite.mp ψ.orthonormal k k,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
    · rw [orthonormal_iff_ite.mp ψ.orthonormal j k, ite_eq_right_iff.mpr (fun h ↦ absurd h hj),
        mul_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j ≠ k := fun h ↦ hk (h ▸ Finset.mem_range.mp hj)
    rw [orthonormal_iff_ite.mp ψ.orthonormal j k, ite_eq_right_iff.mpr (fun h ↦ absurd h hjk),
      mul_zero]

/-- Strong measurability of `karhunenLoevePartial` when each `Z k` is measurable. -/
theorem stronglyMeasurable_karhunenLoevePartial [MeasurableSpace Ω] (ψ : HilbertBasis ℕ ℝ H)
    (m : H) (lam : ℕ → ℝ≥0) {Z : ℕ → Ω → ℝ} (hZ : ∀ k, Measurable (Z k)) (K : ℕ) :
    StronglyMeasurable (karhunenLoevePartial ψ m lam Z K) := by
  induction K with
  | zero =>
      have heq : karhunenLoevePartial ψ m lam Z 0 = fun _ ↦ m := by
        ext ω; simp [karhunenLoevePartial]
      rw [heq]
      exact stronglyMeasurable_const
  | succ K ih =>
      have heq : karhunenLoevePartial ψ m lam Z (K + 1) =
          fun ω ↦ karhunenLoevePartial ψ m lam Z K ω + (√(lam K : ℝ) * Z K ω) • ψ K := by
        ext ω
        simp [karhunenLoevePartial, Finset.sum_range_succ, add_assoc]
      rw [heq]
      exact ih.add (((measurable_const.mul (hZ K)).stronglyMeasurable).smul
        stronglyMeasurable_const)

/-- Almost-everywhere strong measurability of `karhunenLoevePartial` when each `Z k` is
`AEMeasurable`. -/
theorem aestronglyMeasurable_karhunenLoevePartial [MeasurableSpace Ω] {P : Measure Ω}
    (ψ : HilbertBasis ℕ ℝ H) (m : H) (lam : ℕ → ℝ≥0) {Z : ℕ → Ω → ℝ}
    (hZ : ∀ k, AEMeasurable (Z k) P) (K : ℕ) :
    AEStronglyMeasurable (karhunenLoevePartial ψ m lam Z K) P := by
  induction K with
  | zero =>
      have heq : karhunenLoevePartial ψ m lam Z 0 = fun _ ↦ m := by
        ext ω; simp [karhunenLoevePartial]
      rw [heq]
      exact aestronglyMeasurable_const
  | succ K ih =>
      have heq : karhunenLoevePartial ψ m lam Z (K + 1) =
          fun ω ↦ karhunenLoevePartial ψ m lam Z K ω + (√(lam K : ℝ) * Z K ω) • ψ K := by
        ext ω
        simp [karhunenLoevePartial, Finset.sum_range_succ, add_assoc]
      rw [heq]
      exact ih.add (((aemeasurable_const.mul (hZ K)).aestronglyMeasurable).smul
        aestronglyMeasurable_const)

/-- If `∑' k, λ_k < ∞` and `Z_k ~ N(0, 1)`, then `∑_k λ_k Z_k(ω)² < ∞` almost surely. -/
theorem ae_summable_sq_mul_gaussianReal [MeasurableSpace Ω] {P : Measure Ω}
    {lam : ℕ → ℝ≥0} (hlam : Summable (fun k : ℕ ↦ (lam k : ℝ)))
    {Z : ℕ → Ω → ℝ} (hZ : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) :
    ∀ᵐ ω ∂P, Summable (fun k : ℕ ↦ (√(lam k : ℝ) * Z k ω) ^ 2) := by
  let Z' : ℕ → Ω → ℝ := fun k ↦ (hZ k).aemeasurable.mk (Z k)
  have hZ'_meas : ∀ k, Measurable (Z' k) := fun k ↦ (hZ k).aemeasurable.measurable_mk
  have hZ'_ae : ∀ k, Z k =ᵐ[P] Z' k := fun k ↦ (hZ k).aemeasurable.ae_eq_mk
  have hZ'_law : ∀ k, HasLaw (Z' k) (gaussianReal 0 1) P :=
    fun k ↦ (hZ k).congr (hZ'_ae k).symm
  have hmeas : ∀ k : ℕ, Measurable (fun ω ↦ ENNReal.ofReal ((lam k : ℝ) * Z' k ω ^ 2)) :=
    fun k ↦ ENNReal.measurable_ofReal.comp (measurable_const.mul ((hZ'_meas k).pow_const 2))
  have hlint_eq : ∫⁻ ω, ∑' k : ℕ, ENNReal.ofReal ((lam k : ℝ) * Z' k ω ^ 2) ∂P =
      ∑' k : ℕ, ENNReal.ofReal (lam k : ℝ) := by
    rw [lintegral_tsum fun k ↦ (hmeas k).aemeasurable]
    refine tsum_congr fun k ↦ ?_
    have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
      have h := (memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := 1) 2 (by simp)).integrable_norm_pow
        two_ne_zero
      simpa [Real.norm_eq_abs, sq_abs] using h
    have hint_k : Integrable (fun ω ↦ (lam k : ℝ) * Z' k ω ^ 2) P :=
      ((hZ'_law k).integrable_fun_comp hsq).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k
      (ae_of_all P fun ω ↦ mul_nonneg (lam k).coe_nonneg (sq_nonneg _))]
    congr 1
    rw [integral_const_mul,
      show (fun ω ↦ Z' k ω ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ Z' k from rfl,
      (hZ'_law k).integral_comp hsq.aestronglyMeasurable]
    have h2 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
      simpa using integral_sub_pow_two_mul_gaussianReal 0 1 1
    rw [h2, mul_one]
  have hlt : ∫⁻ ω, ∑' k : ℕ, ENNReal.ofReal ((lam k : ℝ) * Z' k ω ^ 2) ∂P < ⊤ := by
    rw [hlint_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (lam k).coe_nonneg) hlam]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (Measurable.tsum hmeas) hlt.ne, ae_all_iff.mpr hZ'_ae]
    with ω hω hZω
  have hsumm_enn : Summable (fun k : ℕ ↦ (ENNReal.ofReal ((lam k : ℝ) * Z' k ω ^ 2)).toReal) :=
    ENNReal.summable_toReal hω.ne
  refine hsumm_enn.congr fun k ↦ ?_
  rw [ENNReal.toReal_ofReal (mul_nonneg (lam k).coe_nonneg (sq_nonneg _)), ← hZω k, mul_pow,
    Real.sq_sqrt (lam k).coe_nonneg]

/-- Strong measurability of `karhunenLoeve` when each `Z k` is measurable. -/
theorem stronglyMeasurable_karhunenLoeve [MeasurableSpace Ω]
    (ψ : HilbertBasis ℕ ℝ H) (m : H) (lam : ℕ → ℝ≥0)
    {Z : ℕ → Ω → ℝ} (hZ : ∀ k, Measurable (Z k)) :
    StronglyMeasurable (karhunenLoeve ψ m lam Z) := by
  classical
  let f : ℕ → Ω → ℝ := fun k ω ↦ (√(lam k : ℝ) * Z k ω) ^ 2
  have hf_nn : ∀ k ω, 0 ≤ f k ω := fun k ω ↦ sq_nonneg _
  let S : Set Ω := {ω | Summable (fun k ↦ f k ω)}
  have hS_eq : S = ⋃ N : ℕ, ⋂ n : ℕ, {ω | ∑ k ∈ Finset.range n, f k ω ≤ (N : ℝ)} := by
    ext ω
    simp only [S, mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · intro hs
      obtain ⟨N, hN⟩ := exists_nat_ge (∑' k, f k ω)
      exact ⟨N, fun n ↦ (hs.sum_le_tsum (Finset.range n) fun k _ ↦ hf_nn k ω).trans hN⟩
    · rintro ⟨N, hN⟩
      exact summable_of_sum_range_le (fun k ↦ hf_nn k ω) hN
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    refine MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦ ?_
    refine measurableSet_le (Finset.measurable_sum (Finset.range n) fun k _ ↦ ?_) measurable_const
    exact (measurable_const.mul (hZ k)).pow_const 2
  let g : ℕ → Ω → H := fun K ω ↦ if ω ∈ S then karhunenLoevePartial ψ m lam Z K ω else m
  have hg_meas : ∀ K : ℕ, StronglyMeasurable (g K) := fun K ↦
    StronglyMeasurable.ite hS_meas
      (stronglyMeasurable_karhunenLoevePartial ψ m lam hZ K) stronglyMeasurable_const
  refine stronglyMeasurable_of_tendsto atTop hg_meas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  by_cases hω : ω ∈ S
  · have hg_eq : (fun K ↦ g K ω) = fun K ↦ karhunenLoevePartial ψ m lam Z K ω := by
      ext K
      exact ite_eq_left_iff.mpr fun h ↦ absurd hω h
    rw [hg_eq, karhunenLoeve_def]
    simpa [karhunenLoevePartial] using
      tendsto_const_nhds.add (hasSum_hilbertSeries ψ hω).tendsto_sum_nat
  · have hg_eq : (fun K ↦ g K ω) = fun _ ↦ m := by
      ext K
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hω
    have hkl_eq : karhunenLoeve ψ m lam Z ω = m := by
      rw [karhunenLoeve_def, hilbertSeries_of_not_summable ψ hω, add_zero]
    rw [hg_eq, hkl_eq]
    exact tendsto_const_nhds

/-- Almost-everywhere strong measurability of `karhunenLoeve` when each `Z k` is `AEMeasurable`. -/
theorem aestronglyMeasurable_karhunenLoeve [MeasurableSpace Ω]
    {P : Measure Ω} (ψ : HilbertBasis ℕ ℝ H) (m : H)
    (lam : ℕ → ℝ≥0) {Z : ℕ → Ω → ℝ} (hZ : ∀ k, AEMeasurable (Z k) P) :
    AEStronglyMeasurable (karhunenLoeve ψ m lam Z) P := by
  let Z' : ℕ → Ω → ℝ := fun k ↦ (hZ k).mk (Z k)
  have hsm : StronglyMeasurable (karhunenLoeve ψ m lam Z') :=
    stronglyMeasurable_karhunenLoeve ψ m lam fun k ↦ (hZ k).measurable_mk
  refine hsm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_all_iff.mpr fun k ↦ (hZ k).ae_eq_mk] with ω hω
  have hseq : (fun k ↦ √(lam k : ℝ) * Z' k ω) = fun k ↦ √(lam k : ℝ) * Z k ω := by
    ext k
    rw [hω k]
  rw [karhunenLoeve_def, karhunenLoeve_def, hseq]

/-- Almost-sure coordinate projection of a Karhunen–Loève series:
`⟪G, ψ k⟫ = ⟪m, ψ k⟫ + √(λ_k) Z_k` almost surely. -/
theorem karhunenLoeve_inner_basis_ae [MeasurableSpace Ω] {P : Measure Ω}
    (ψ : HilbertBasis ℕ ℝ H) (m : H) {lam : ℕ → ℝ≥0}
    (hlam : Summable (fun k : ℕ ↦ (lam k : ℝ))) {Z : ℕ → Ω → ℝ}
    (hZ : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) (k : ℕ) :
    (fun ω ↦ ⟪karhunenLoeve ψ m lam Z ω, ψ k⟫_ℝ) =ᵐ[P]
      fun ω ↦ ⟪m, ψ k⟫_ℝ + √(lam k : ℝ) * Z k ω := by
  filter_upwards [ae_summable_sq_mul_gaussianReal hlam hZ] with ω hω
  rw [karhunenLoeve_def, inner_add_left, inner_hilbertSeries_right ψ hω k]

/-- Marginal Gaussian law of each basis coordinate of a Karhunen–Loève series:
`⟪G, ψ k⟫ ~ N(⟪m, ψ k⟫, λ_k)`. -/
theorem karhunenLoeve_hasLaw_inner_basis [MeasurableSpace Ω] {P : Measure Ω}
    (ψ : HilbertBasis ℕ ℝ H) (m : H) {lam : ℕ → ℝ≥0}
    (hlam : Summable (fun k : ℕ ↦ (lam k : ℝ))) {Z : ℕ → Ω → ℝ}
    (hZ : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) (k : ℕ) :
    HasLaw (fun ω ↦ ⟪karhunenLoeve ψ m lam Z ω, ψ k⟫_ℝ)
      (gaussianReal ⟪m, ψ k⟫_ℝ (lam k)) P := by
  have hmul : HasLaw (fun ω ↦ √(lam k : ℝ) * Z k ω) (gaussianReal 0 (lam k)) P := by
    refine ⟨aemeasurable_const.mul (hZ k).aemeasurable, ?_⟩
    have hmap : (P.map fun ω ↦ √(lam k : ℝ) * Z k ω) =
        (P.map (Z k)).map (√(lam k : ℝ) * ·) :=
      (AEMeasurable.map_map_of_aemeasurable (measurable_const_mul _).aemeasurable
        (hZ k).aemeasurable).symm
    rw [hmap, (hZ k).map_eq, gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp [Real.sq_sqrt (lam k).coe_nonneg]
  have hadd : HasLaw (fun ω ↦ ⟪m, ψ k⟫_ℝ + √(lam k : ℝ) * Z k ω)
      (gaussianReal ⟪m, ψ k⟫_ℝ (lam k)) P := by
    refine ⟨aemeasurable_const.add hmul.aemeasurable, ?_⟩
    have hmap : (P.map fun ω ↦ ⟪m, ψ k⟫_ℝ + √(lam k : ℝ) * Z k ω) =
        (P.map fun ω ↦ √(lam k : ℝ) * Z k ω).map (⟪m, ψ k⟫_ℝ + ·) :=
      (AEMeasurable.map_map_of_aemeasurable (measurable_const_add _).aemeasurable
        hmul.aemeasurable).symm
    rw [hmap, hmul.map_eq, gaussianReal_map_const_add, zero_add]
  exact hadd.congr (karhunenLoeve_inner_basis_ae ψ m hlam hZ k)

/-- Mutual independence of the basis coordinates `k ↦ ⟪G, ψ k⟫` of a Karhunen–Loève series. -/
theorem karhunenLoeve_iIndepFun_inner_basis [MeasurableSpace Ω] {P : Measure Ω}
    (ψ : HilbertBasis ℕ ℝ H) (m : H) {lam : ℕ → ℝ≥0}
    (hlam : Summable (fun k : ℕ ↦ (lam k : ℝ))) {Z : ℕ → Ω → ℝ}
    (hind : iIndepFun Z P) (hZ : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) :
    iIndepFun (fun k ω ↦ ⟪karhunenLoeve ψ m lam Z ω, ψ k⟫_ℝ) P := by
  have hind_affine : iIndepFun (fun k ω ↦ ⟪m, ψ k⟫_ℝ + √(lam k : ℝ) * Z k ω) P :=
    hind.comp (fun k z ↦ ⟪m, ψ k⟫_ℝ + √(lam k : ℝ) * z) fun k ↦ by fun_prop
  exact hind_affine.congr fun k ↦ (karhunenLoeve_inner_basis_ae ψ m hlam hZ k).symm

/-- Exact Parseval second moment of a Karhunen–Loève series:
`E[‖G - m‖²] = ∑' k, λ_k`. -/
theorem karhunenLoeve_integral_norm_sub_sq [MeasurableSpace Ω] {P : Measure Ω}
    (ψ : HilbertBasis ℕ ℝ H) (m : H) {lam : ℕ → ℝ≥0}
    (hlam : Summable (fun k : ℕ ↦ (lam k : ℝ))) {Z : ℕ → Ω → ℝ}
    (hZ : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) :
    ∫ ω, ‖karhunenLoeve ψ m lam Z ω - m‖ ^ 2 ∂P = ∑' k : ℕ, (lam k : ℝ) := by
  have hnorm_ae : (fun ω ↦ ‖karhunenLoeve ψ m lam Z ω - m‖ ^ 2) =ᵐ[P]
      fun ω ↦ ∑' k : ℕ, (lam k : ℝ) * Z k ω ^ 2 := by
    filter_upwards [ae_summable_sq_mul_gaussianReal hlam hZ] with ω hω
    rw [karhunenLoeve_def, add_sub_cancel_left, norm_sq_hilbertSeries ψ hω]
    refine tsum_congr fun k ↦ ?_
    rw [mul_pow, Real.sq_sqrt (lam k).coe_nonneg]
  rw [integral_congr_ae hnorm_ae]
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
    have h := (memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := 1) 2 (by simp)).integrable_norm_pow
      two_ne_zero
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hint_term : ∀ k : ℕ, Integrable (fun ω ↦ (lam k : ℝ) * Z k ω ^ 2) P :=
    fun k ↦ ((hZ k).integrable_fun_comp hsq).const_mul _
  have h2 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using integral_sub_pow_two_mul_gaussianReal 0 1 1
  have hterm_int : ∀ k : ℕ, ∫ ω, (lam k : ℝ) * Z k ω ^ 2 ∂P = (lam k : ℝ) := fun k ↦ by
    rw [integral_const_mul, show (fun ω ↦ Z k ω ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ Z k from rfl,
      (hZ k).integral_comp hsq.aestronglyMeasurable, h2, mul_one]
  have hne_top : (∑' k : ℕ, ∫⁻ ω, ‖(lam k : ℝ) * Z k ω ^ 2‖ₑ ∂P) ≠ ⊤ := by
    have hterm_lint : ∀ k : ℕ, ∫⁻ ω, ‖(lam k : ℝ) * Z k ω ^ 2‖ₑ ∂P = ENNReal.ofReal (lam k : ℝ) :=
      fun k ↦ by
        rw [← ofReal_integral_norm_eq_lintegral_eNorm (hint_term k)]
        congr 1
        have hnn : ∀ ω, ‖(lam k : ℝ) * Z k ω ^ 2‖ = (lam k : ℝ) * Z k ω ^ 2 := fun ω ↦
          Real.norm_of_nonneg (mul_nonneg (lam k).coe_nonneg (sq_nonneg _))
        simp_rw [hnn]
        exact hterm_int k
    simp_rw [hterm_lint, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (lam k).coe_nonneg) hlam]
    exact ENNReal.ofReal_ne_top
  rw [integral_tsum (fun k ↦ (hint_term k).aestronglyMeasurable) hne_top]
  exact tsum_congr hterm_int

/-- Quadratic form of a diagonal operator `ψ.diagonal d` on a Hilbert space. -/
@[simp, grind =]
theorem _root_.HilbertBasis.inner_diagonal {ι 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (ψ : HilbertBasis ι 𝕜 E) (d : lp (fun _ : ι ↦ 𝕜) ⊤) (u v : E) :
    ⟪u, ψ.diagonal d v⟫_𝕜 = ∑' i : ι, d i * ⟪u, ψ i⟫_𝕜 * ⟪ψ i, v⟫_𝕜 := by
  rw [← ψ.tsum_inner_mul_inner u (ψ.diagonal d v)]
  refine tsum_congr fun i ↦ ?_
  rw [← ψ.repr_apply_apply (ψ.diagonal d v) i, ψ.repr_diagonal, ψ.repr_apply_apply]
  ring

private lemma summable_lam_mul_inner_sq (ψ : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ≥0}
    (hlam : Summable (fun k : ℕ ↦ (lam k : ℝ))) (u : H) :
    Summable (fun k : ℕ ↦ (lam k : ℝ) * ⟪u, ψ k⟫_ℝ ^ 2) := by
  let M : ℝ := ∑' j : ℕ, (lam j : ℝ)
  have hu_sq : Summable (fun k : ℕ ↦ ⟪u, ψ k⟫_ℝ ^ 2) := by
    simpa only [real_inner_comm (ψ _), ← sq] using ψ.summable_inner_mul_inner u u
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (lam k).coe_nonneg (sq_nonneg _))
    (fun k ↦ mul_le_mul_of_nonneg_right (hlam.le_tsum k fun j _ ↦ (lam j).coe_nonneg)
      (sq_nonneg _))
    (hu_sq.mul_left M)

/-- Marginal Gaussian law of an arbitrary linear functional `⟪G, u⟫` of a Karhunen–Loève
series: `⟪G, u⟫ ~ N(⟪m, u⟫, ∑' k, λ_k ⟪u, ψ_k⟫²)`. -/
theorem karhunenLoeve_hasLaw_inner [MeasurableSpace Ω] {P : Measure Ω}
    (ψ : HilbertBasis ℕ ℝ H) (m : H) {lam : ℕ → ℝ≥0}
    (hlam : Summable (fun k : ℕ ↦ (lam k : ℝ))) {Z : ℕ → Ω → ℝ}
    (hind : iIndepFun Z P) (hZ : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) (u : H) :
    HasLaw (fun ω ↦ ⟪karhunenLoeve ψ m lam Z ω, u⟫_ℝ)
      (gaussianReal ⟪m, u⟫_ℝ
        (Real.toNNReal (∑' k : ℕ, (lam k : ℝ) * ⟪u, ψ k⟫_ℝ ^ 2))) P := by
  have := hind.isProbabilityMeasure
  let v : ℝ≥0 := Real.toNNReal (∑' k : ℕ, (lam k : ℝ) * ⟪u, ψ k⟫_ℝ ^ 2)
  have hv_coe : (v : ℝ) = ∑' k : ℕ, (lam k : ℝ) * ⟪u, ψ k⟫_ℝ ^ 2 :=
    Real.coe_toNNReal _ (tsum_nonneg fun k ↦ mul_nonneg (lam k).coe_nonneg (sq_nonneg _))
  have haesm_G : AEStronglyMeasurable (fun ω ↦ ⟪karhunenLoeve ψ m lam Z ω, u⟫_ℝ) P :=
    (aestronglyMeasurable_karhunenLoeve ψ m lam fun k ↦ (hZ k).aemeasurable).inner
      aestronglyMeasurable_const
  refine ⟨haesm_G.aemeasurable, ?_⟩
  have hprob_map : IsProbabilityMeasure (P.map fun ω ↦ ⟪karhunenLoeve ψ m lam Z ω, u⟫_ℝ) :=
    (Measure.isProbabilityMeasure_map_iff haesm_G.aemeasurable).mpr ‹_›
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  let S : ℕ → Ω → ℝ := fun N ω ↦ ⟪karhunenLoevePartial ψ m lam Z N ω, u⟫_ℝ
  have hchar_S : ∀ N : ℕ,
      (∫ ω, Complex.exp (↑t * ↑(S N ω) * Complex.I) ∂P) =
        Complex.exp (↑t * ↑⟪m, u⟫_ℝ * Complex.I -
          ↑t ^ 2 * ↑(∑ k ∈ Finset.range N, (lam k : ℝ) * ⟪u, ψ k⟫_ℝ ^ 2) / 2) := by
    intro N
    have hS_exp : ∀ ω,
        S N ω = ⟪m, u⟫_ℝ + ∑ k ∈ Finset.range N, √(lam k : ℝ) * ⟪u, ψ k⟫_ℝ * Z k ω := by
      intro ω
      simp only [S, karhunenLoevePartial, inner_add_left, sum_inner, real_inner_smul_left]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_comm (ψ k) u]
      ring
    have hexp_split : (fun ω ↦ Complex.exp (↑t * ↑(S N ω) * Complex.I)) =
        fun ω ↦ Complex.exp (↑t * ↑⟪m, u⟫_ℝ * Complex.I) *
          ∏ i : Fin N,
            Complex.exp (↑(t * √(lam i.val : ℝ) * ⟪u, ψ i.val⟫_ℝ) * ↑(Z i.val ω) * Complex.I) := by
      ext ω
      rw [hS_exp ω, Fin.prod_univ_eq_prod_range
        (fun k ↦ Complex.exp (↑(t * √(lam k : ℝ) * ⟪u, ψ k⟫_ℝ) * ↑(Z k ω) * Complex.I)),
        ← Complex.exp_sum, ← Complex.exp_add]
      congr 1
      push_cast
      rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hexp_split, integral_const_mul]
    have hind_fin : iIndepFun (fun i : Fin N ↦ Z i.val) P :=
      hind.precomp Fin.val_injective
    have hind_exp : iIndepFun (fun (i : Fin N) ω ↦
        Complex.exp (↑(t * √(lam i.val : ℝ) * ⟪u, ψ i.val⟫_ℝ) * ↑(Z i.val ω) * Complex.I)) P := by
      simpa only [Function.comp_def] using hind_fin.comp
        (fun (i : Fin N) (x : ℝ) ↦
          Complex.exp (↑(t * √(lam i.val : ℝ) * ⟪u, ψ i.val⟫_ℝ) * ↑x * Complex.I))
        fun i ↦ by fun_prop
    have haesm_exp : ∀ i : Fin N, AEStronglyMeasurable (fun ω ↦
        Complex.exp (↑(t * √(lam i.val : ℝ) * ⟪u, ψ i.val⟫_ℝ) * ↑(Z i.val ω) * Complex.I)) P := by
      intro i
      have hcont : Continuous (fun x : ℝ ↦
          Complex.exp (↑(t * √(lam i.val : ℝ) * ⟪u, ψ i.val⟫_ℝ) * ↑x * Complex.I)) := by fun_prop
      exact hcont.comp_aestronglyMeasurable (hZ i.val).aemeasurable.aestronglyMeasurable
    have hprod_int : (∫ ω, ∏ i : Fin N,
          Complex.exp (↑(t * √(lam i.val : ℝ) * ⟪u, ψ i.val⟫_ℝ) * ↑(Z i.val ω) * Complex.I) ∂P) =
        ∏ i : Fin N, ∫ ω,
          Complex.exp (↑(t * √(lam i.val : ℝ) * ⟪u, ψ i.val⟫_ℝ) * ↑(Z i.val ω) * Complex.I) ∂P := by
      simpa only [Finset.prod_apply] using hind_exp.integral_prod_eq_prod_integral haesm_exp
    rw [hprod_int]
    have hfac : ∀ k : ℕ,
        (∫ ω, Complex.exp (↑(t * √(lam k : ℝ) * ⟪u, ψ k⟫_ℝ) * ↑(Z k ω) * Complex.I) ∂P) =
          Complex.exp (- ↑t ^ 2 * ↑((lam k : ℝ) * ⟪u, ψ k⟫_ℝ ^ 2) / 2) := by
      intro k
      have hchar : (∫ ω,
          Complex.exp (↑(t * √(lam k : ℝ) * ⟪u, ψ k⟫_ℝ) * ↑(Z k ω) * Complex.I) ∂P) =
          charFun (gaussianReal 0 1) (t * √(lam k : ℝ) * ⟪u, ψ k⟫_ℝ) := by
        have hid : (fun ω ↦ Complex.exp
            (↑(t * √(lam k : ℝ) * ⟪u, ψ k⟫_ℝ) * ↑(Z k ω) * Complex.I)) =
            (fun x : ℝ ↦ Complex.exp
              (↑(t * √(lam k : ℝ) * ⟪u, ψ k⟫_ℝ) * ↑x * Complex.I)) ∘ Z k := rfl
        have hcont : Continuous (fun x : ℝ ↦ Complex.exp
            (↑(t * √(lam k : ℝ) * ⟪u, ψ k⟫_ℝ) * ↑x * Complex.I)) := by fun_prop
        rw [hid, (hZ k).integral_comp hcont.aestronglyMeasurable, charFun_apply_real]
      rw [hchar, charFun_gaussianReal]
      congr 1
      have hsq : (↑√(lam k : ℝ) : ℂ) ^ 2 = ↑(lam k : ℝ) := by
        exact_mod_cast Real.sq_sqrt (lam k).coe_nonneg
      push_cast
      linear_combination - (↑t : ℂ) ^ 2 * (↑⟪u, ψ k⟫_ℝ : ℂ) ^ 2 * hsq / 2
    rw [Fin.prod_univ_eq_prod_range
      (fun k ↦ ∫ ω, Complex.exp (↑(t * √(lam k : ℝ) * ⟪u, ψ k⟫_ℝ) * ↑(Z k ω) * Complex.I) ∂P),
      Finset.prod_congr rfl fun k _ ↦ hfac k, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    push_cast
    rw [← Finset.sum_div, ← Finset.mul_sum]
    ring
  have htend_lhs : Tendsto (fun N : ℕ ↦ ∫ ω, Complex.exp (↑t * ↑(S N ω) * Complex.I) ∂P) atTop
      (𝓝 (charFun (P.map fun ω ↦ ⟪karhunenLoeve ψ m lam Z ω, u⟫_ℝ) t)) := by
    have hchar_G : charFun (P.map fun ω ↦ ⟪karhunenLoeve ψ m lam Z ω, u⟫_ℝ) t =
        ∫ ω, Complex.exp (↑t * ↑⟪karhunenLoeve ψ m lam Z ω, u⟫_ℝ * Complex.I) ∂P := by
      rw [charFun_apply_real, integral_map haesm_G.aemeasurable (by fun_prop)]
    rw [hchar_G]
    have hcont_exp : Continuous (fun x : ℝ ↦ Complex.exp (↑t * ↑x * Complex.I)) := by fun_prop
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ hcont_exp.comp_aestronglyMeasurable
        ((aestronglyMeasurable_karhunenLoevePartial ψ m lam
          (fun k ↦ (hZ k).aemeasurable) N).inner aestronglyMeasurable_const))
      (integrable_const (1 : ℝ))
      (fun N ↦ ae_of_all P fun ω ↦ by
        have hid : (↑t : ℂ) * ↑(S N ω) * Complex.I = ↑(t * S N ω) * Complex.I := by
          push_cast; ring
        rw [hid, Complex.norm_exp_ofReal_mul_I])
      ?_
    filter_upwards [ae_summable_sq_mul_gaussianReal hlam hZ] with ω hω
    have htend_kl : Tendsto (fun N : ℕ ↦ karhunenLoevePartial ψ m lam Z N ω) atTop
        (𝓝 (karhunenLoeve ψ m lam Z ω)) := by
      rw [karhunenLoeve_def]
      simpa [karhunenLoevePartial] using
        tendsto_const_nhds.add (hasSum_hilbertSeries ψ hω).tendsto_sum_nat
    have htend_inner : Tendsto (fun N : ℕ ↦ S N ω) atTop
        (𝓝 ⟪karhunenLoeve ψ m lam Z ω, u⟫_ℝ) :=
      (continuous_id.inner continuous_const).continuousAt.tendsto.comp htend_kl
    exact hcont_exp.continuousAt.tendsto.comp htend_inner
  have htend_rhs : Tendsto (fun N : ℕ ↦ ∫ ω, Complex.exp (↑t * ↑(S N ω) * Complex.I) ∂P) atTop
      (𝓝 (charFun (gaussianReal ⟪m, u⟫_ℝ v) t)) := by
    simp_rw [hchar_S]
    rw [charFun_gaussianReal]
    have hsum_v := summable_lam_mul_inner_sq ψ hlam u
    have hcont : Continuous (fun s : ℝ ↦
        Complex.exp (↑t * ↑⟪m, u⟫_ℝ * Complex.I - ↑t ^ 2 * ↑s / 2)) := by fun_prop
    have htend_s := hcont.continuousAt.tendsto.comp hsum_v.hasSum.tendsto_sum_nat
    have heq_lim : Complex.exp (↑t * ↑⟪m, u⟫_ℝ * Complex.I - ((v : ℝ) : ℂ) * ↑t ^ 2 / 2) =
        Complex.exp (↑t * ↑⟪m, u⟫_ℝ * Complex.I -
          ↑t ^ 2 * ↑(∑' k : ℕ, (lam k : ℝ) * ⟪u, ψ k⟫_ℝ ^ 2) / 2) := by
      congr 1
      rw [hv_coe]
      ring
    rw [heq_lim]
    exact htend_s
  exact tendsto_nhds_unique htend_lhs htend_rhs

/-- Covariance of linear functionals `⟪G, u⟫` and `⟪G, v⟫` under a Karhunen–Loève series equals
`∑' k, λ_k ⟪u, ψ_k⟫ ⟪v, ψ_k⟫`. -/
theorem karhunenLoeve_covariance_inner_eq_tsum [MeasurableSpace Ω] {P : Measure Ω}
    (ψ : HilbertBasis ℕ ℝ H) (m : H) {lam : ℕ → ℝ≥0}
    (hlam : Summable (fun k : ℕ ↦ (lam k : ℝ))) {Z : ℕ → Ω → ℝ}
    (hind : iIndepFun Z P) (hZ : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) (u v : H) :
    cov[fun ω ↦ ⟪karhunenLoeve ψ m lam Z ω, u⟫_ℝ,
        fun ω ↦ ⟪karhunenLoeve ψ m lam Z ω, v⟫_ℝ; P] =
      ∑' k : ℕ, (lam k : ℝ) * ⟪u, ψ k⟫_ℝ * ⟪v, ψ k⟫_ℝ := by
  have := hind.isProbabilityMeasure
  have hvar_eq : ∀ w : H,
      Var[fun ω ↦ ⟪karhunenLoeve ψ m lam Z ω, w⟫_ℝ; P] =
        ∑' k : ℕ, (lam k : ℝ) * ⟪w, ψ k⟫_ℝ ^ 2 := fun w ↦ by
    have hlaw := karhunenLoeve_hasLaw_inner ψ m hlam hind hZ w
    rw [hlaw.variance_eq, variance_id_gaussianReal,
      Real.coe_toNNReal _ (tsum_nonneg fun k ↦ mul_nonneg (lam k).coe_nonneg (sq_nonneg _))]
  have hmem : ∀ w : H, MemLp (fun ω ↦ ⟪karhunenLoeve ψ m lam Z ω, w⟫_ℝ) 2 P := fun w ↦ by
    have hlaw := karhunenLoeve_hasLaw_inner ψ m hlam hind hZ w
    exact hlaw.memLp (memLp_id_gaussianReal' 2 (by simp))
  have hadd_fn : (fun ω ↦ ⟪karhunenLoeve ψ m lam Z ω, u⟫_ℝ) +
      (fun ω ↦ ⟪karhunenLoeve ψ m lam Z ω, v⟫_ℝ) =
      fun ω ↦ ⟪karhunenLoeve ψ m lam Z ω, u + v⟫_ℝ := by
    ext ω
    exact (inner_add_right _ u v).symm
  have hpol := variance_add (hmem u) (hmem v)
  rw [hadd_fn, hvar_eq (u + v), hvar_eq u, hvar_eq v] at hpol
  have hsum_u := summable_lam_mul_inner_sq ψ hlam u
  have hsum_v := summable_lam_mul_inner_sq ψ hlam v
  have hsum_uv := summable_lam_mul_inner_sq ψ hlam (u + v)
  have hsum_cov : Summable (fun k : ℕ ↦ (lam k : ℝ) * ⟪u, ψ k⟫_ℝ * ⟪v, ψ k⟫_ℝ) := by
    have hid : (fun k : ℕ ↦ (lam k : ℝ) * ⟪u, ψ k⟫_ℝ * ⟪v, ψ k⟫_ℝ) =
        fun k : ℕ ↦ (1 / 2 : ℝ) * ((lam k : ℝ) * ⟪u + v, ψ k⟫_ℝ ^ 2 -
          ((lam k : ℝ) * ⟪u, ψ k⟫_ℝ ^ 2 + (lam k : ℝ) * ⟪v, ψ k⟫_ℝ ^ 2)) := by
      ext k
      rw [inner_add_left]
      ring
    rw [hid]
    exact (hsum_uv.sub (hsum_u.add hsum_v)).mul_left (1 / 2 : ℝ)
  have htsum_pol : (∑' k : ℕ, (lam k : ℝ) * ⟪u + v, ψ k⟫_ℝ ^ 2) =
      (∑' k : ℕ, (lam k : ℝ) * ⟪u, ψ k⟫_ℝ ^ 2) +
        2 * (∑' k : ℕ, (lam k : ℝ) * ⟪u, ψ k⟫_ℝ * ⟪v, ψ k⟫_ℝ) +
        (∑' k : ℕ, (lam k : ℝ) * ⟪v, ψ k⟫_ℝ ^ 2) := by
    have hid : (fun k : ℕ ↦ (lam k : ℝ) * ⟪u + v, ψ k⟫_ℝ ^ 2) =
        fun k : ℕ ↦ ((lam k : ℝ) * ⟪u, ψ k⟫_ℝ ^ 2 +
          2 * ((lam k : ℝ) * ⟪u, ψ k⟫_ℝ * ⟪v, ψ k⟫_ℝ)) +
          (lam k : ℝ) * ⟪v, ψ k⟫_ℝ ^ 2 := by
      ext k
      rw [inner_add_left]
      ring
    rw [hid, (hsum_u.add (hsum_cov.mul_left 2)).tsum_add hsum_v,
      hsum_u.tsum_add (hsum_cov.mul_left 2), tsum_mul_left]
  linarith

/-- Covariance of linear functionals `⟪G, u⟫` and `⟪G, v⟫` under a Karhunen–Loève series equals
`⟪u, ψ.diagonal d v⟫` for the diagonal covariance operator `HilbertBasis.diagonal` with
eigenvalues `d k = λ_k`. -/
theorem karhunenLoeve_covariance_inner [MeasurableSpace Ω] {P : Measure Ω}
    (ψ : HilbertBasis ℕ ℝ H) (m : H) {lam : ℕ → ℝ≥0}
    (hlam : Summable (fun k : ℕ ↦ (lam k : ℝ))) {Z : ℕ → Ω → ℝ}
    (hind : iIndepFun Z P) (hZ : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P)
    (d : lp (fun _ : ℕ ↦ ℝ) ⊤) (hd : ∀ k : ℕ, d k = (lam k : ℝ)) (u v : H) :
    cov[fun ω ↦ ⟪karhunenLoeve ψ m lam Z ω, u⟫_ℝ,
        fun ω ↦ ⟪karhunenLoeve ψ m lam Z ω, v⟫_ℝ; P] =
      ⟪u, ψ.diagonal d v⟫_ℝ := by
  rw [karhunenLoeve_covariance_inner_eq_tsum ψ m hlam hind hZ u v, ψ.inner_diagonal]
  exact tsum_congr fun k ↦ by rw [hd k, real_inner_comm (ψ k) v]

end KarhunenLoeve

end ProbabilityTheory
