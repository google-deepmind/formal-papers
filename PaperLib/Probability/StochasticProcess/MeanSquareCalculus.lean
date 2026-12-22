module

public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import PaperLib.Probability.StochasticProcess.StationaryField

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Mean-Square Calculus and Covariance Differentiation for Stationary Processes

This module develops the Hilbert-space (`L²(P)`) differential calculus for real-valued stochastic
processes `X : ℝ → Ω → ℝ`, expectation and covariance differentiation, real weakly stationary
processes with higher-order derivative covariance formulas, and concrete `[Nontrivial]` witnesses:

1. **Mean-Square Differentiability and Higher-Order Regularity**:
   `ProbabilityTheory.HasMSDerivAt`, `ProbabilityTheory.HasMSDeriv`,
   `ProbabilityTheory.IsMSContDiff`, and `ProbabilityTheory.msDeriv`, with Hilbert-space
   equivalences (`hasMSDerivAt_iff_hasDerivAt_toLp`, `isMSContDiff_iff_contDiff_toLp`), a.e.
   uniqueness, algebraic rules, and recursive differentiability of `msDeriv`.
2. **Expectation, Second-Moment, and Covariance Differentiation**:
   Cauchy–Schwarz in `L²(P)` (`integral_abs_le_sqrt_measureReal_mul_sqrt_integral_sq`),
   differentiability of `s ↦ ∫ ω, X s ω ∂P`, `s ↦ ∫ ω, X s ω * Y ω ∂P`, and
   `s ↦ cov[X s, Y; P]`, plus `ContDiff` and `iteratedDeriv` formulas for `msDeriv`.
3. **Weakly Stationary Real Processes and Derivative Covariance**:
   `ProbabilityTheory.IsWeaklyStationaryReal`, bridged bijectively to
   `ProbabilityTheory.IsWeaklyStationaryField`, with symmetry/Cauchy–Schwarz bounds, zero-mean
   positive-order derivatives, and
   `cov[msDeriv P Z k t, msDeriv P Z l t'; P] = (-1) ^ l * iteratedDeriv (k + l) C (t - t')`.
4. **Concrete `[Nontrivial]` Witnesses**:
   Bivariate fair Rademacher harmonic oscillator on `Bool × Bool` (`IsWeaklyStationaryReal`,
   `IsMSContDiff P ⊤`, and `k = 1, l = 1` derivative covariance), and pre-Brownian / canonical
   `BrownianReal.canonicalLaw` non-differentiability for `t > 0`.

## Main declarations

* `ProbabilityTheory.HasMSDerivAt`, `ProbabilityTheory.hasMSDerivAt_def`,
  `ProbabilityTheory.hasMSDerivAt_iff`, `ProbabilityTheory.hasMSDerivAt_iff_hasDerivAt_toLp`,
  `ProbabilityTheory.HasMSDerivAt.ae_eq`, `ProbabilityTheory.hasMSDerivAt_const`,
  `ProbabilityTheory.hasMSDerivAt_add`, `ProbabilityTheory.hasMSDerivAt_smul`,
  `ProbabilityTheory.hasMSDerivAt_neg`, `ProbabilityTheory.hasMSDerivAt_sub`.
* `ProbabilityTheory.HasMSDeriv`, `ProbabilityTheory.hasMSDeriv_iff_differentiableAt_toLp`.
* `ProbabilityTheory.IsMSContDiff`, `ProbabilityTheory.isMSContDiff_iff_contDiff_toLp`,
  `ProbabilityTheory.msDeriv`, `ProbabilityTheory.msDeriv_def`, `ProbabilityTheory.memLp_msDeriv`,
  `ProbabilityTheory.msDeriv_zero_ae_eq`, `ProbabilityTheory.hasMSDerivAt_msDeriv`.
* `ProbabilityTheory.integral_abs_le_sqrt_measureReal_mul_sqrt_integral_sq`,
  `ProbabilityTheory.HasMSDerivAt.hasDerivAt_integral`,
  `ProbabilityTheory.HasMSDerivAt.hasDerivAt_integral_mul`,
  `ProbabilityTheory.HasMSDerivAt.hasDerivAt_covariance`,
  `ProbabilityTheory.IsMSContDiff.hasDerivAt_integral_mul_msDeriv`,
  `ProbabilityTheory.IsMSContDiff.hasDerivAt_covariance_msDeriv`,
  `ProbabilityTheory.IsMSContDiff.iteratedDeriv_integral_mul`,
  `ProbabilityTheory.IsMSContDiff.iteratedDeriv_covariance`.
* `ProbabilityTheory.IsWeaklyStationaryReal`, `ProbabilityTheory.isWeaklyStationaryReal_iff`,
  `ProbabilityTheory.isWeaklyStationaryReal_iff_isWeaklyStationaryField`,
  `ProbabilityTheory.IsWeaklyStationaryReal.cov_sub`,
  `ProbabilityTheory.IsWeaklyStationaryReal.cov_neg`,
  `ProbabilityTheory.IsWeaklyStationaryReal.cov_zero_nonneg`,
  `ProbabilityTheory.IsWeaklyStationaryReal.abs_cov_le`,
  `ProbabilityTheory.IsWeaklyStationaryReal.integral_msDeriv_eq_zero`,
  `ProbabilityTheory.IsWeaklyStationaryReal.covariance_msDeriv_eq`,
  `ProbabilityTheory.IsWeaklyStationaryReal.integral_msDeriv_mul_msDeriv_eq`.
* `ProbabilityTheory.rademacherSignReal`, `ProbabilityTheory.rademacherHarmonicOscillator`,
  `ProbabilityTheory.isWeaklyStationaryReal_rademacherHarmonicOscillator`,
  `ProbabilityTheory.isMSContDiff_rademacherHarmonicOscillator`,
  `ProbabilityTheory.covariance_msDeriv_one_rademacherHarmonicOscillator`,
  `ProbabilityTheory.exists_nontrivial_isWeaklyStationaryReal_isMSContDiff`,
  `ProbabilityTheory.IsPreBrownianReal.not_hasMSDeriv`,
  `ProbabilityTheory.not_hasMSDeriv_brownianCanonicalLaw`.

## References

* Dionissios T. Hristopulos, *Non-Separable Covariance Kernels for Spatiotemporal Gaussian
  Processes Based on a Hybrid Spectral Method and the Harmonic Oscillator*, arXiv:2302.09580
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace ProbabilityTheory

/-! ### 1. Mean-square differentiability and higher-order mean-square derivatives -/

section MeanSquareDeriv

variable {Ω : Type*} [MeasurableSpace Ω]

private noncomputable def lpMk (P : Measure Ω) (f : Ω → ℝ) : Lp ℝ 2 P :=
  let _ := Classical.propDecidable; if hf : MemLp f 2 P then hf.toLp f else 0

private lemma lpMk_of_memLp {P : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 P) :
    lpMk P f = hf.toLp f := by
  rw [lpMk]
  split_ifs with h
  · rfl
  · exact absurd hf h

private lemma coeFn_lpMk {P : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 P) :
    (lpMk P f : Ω → ℝ) =ᵐ[P] f := by
  rw [lpMk_of_memLp hf]; exact hf.coeFn_toLp

private lemma lpMk_eq_of_ae_eq {P : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hfg : f =ᵐ[P] g) : lpMk P f = lpMk P g := by
  have hg : MemLp g 2 P := hf.ae_eq hfg
  rw [lpMk_of_memLp hf, lpMk_of_memLp hg]; exact MemLp.toLp_congr hf hg hfg

private lemma inner_toLp_eq_integral_mul {P : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ ω, f ω * g ω ∂P := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω hωf hωg
  rw [hωf, hωg, RCLike.inner_apply (𝕜 := ℝ), conj_trivial, mul_comm]

private lemma norm_sq_toLp_eq_integral_sq {P : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ‖hf.toLp f‖ ^ 2 = ∫ ω, f ω ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_eq_integral_mul hf hf]; simp_rw [← sq]

private lemma ContinuousLinearMap.iteratedDeriv_comp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {n : ℕ∞} {f : ℝ → E} (hf : ContDiff ℝ n f) {k : ℕ}
    (hk : (k : ℕ∞) ≤ n) (t : ℝ) :
    iteratedDeriv k (fun s ↦ L (f s)) t = L (iteratedDeriv k f t) := by
  have hfc : ContDiffAt ℝ (n : WithTop ℕ∞) f t := hf.contDiffAt
  have hki : (k : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hk
  change iteratedDeriv k (L ∘ f) t = L (iteratedDeriv k f t)
  simp only [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_left hfc hki]; rfl

/-- A process `X : ℝ → Ω → ℝ` is **mean-square differentiable** at `t` with `L²(P)` derivative
`X'` if `X s ∈ L²(P)` near `t`, `X' ∈ L²(P)`, and
`∫ ω, ((X s ω - X t ω) / (s - t) - X' ω) ^ 2 ∂P → 0` as `s → t`, `s ≠ t`. -/
def HasMSDerivAt (P : Measure Ω) (X : ℝ → Ω → ℝ) (X' : Ω → ℝ) (t : ℝ) : Prop :=
  (∀ᶠ s in 𝓝 t, MemLp (X s) 2 P) ∧ MemLp X' 2 P ∧
    Tendsto (fun s : ℝ ↦ ∫ ω, ((X s ω - X t ω) / (s - t) - X' ω) ^ 2 ∂P) (𝓝[≠] t) (𝓝 0)

/-- Definitional expansion of `ProbabilityTheory.HasMSDerivAt`. -/
theorem hasMSDerivAt_def (P : Measure Ω) (X : ℝ → Ω → ℝ) (X' : Ω → ℝ) (t : ℝ) :
    HasMSDerivAt P X X' t =
      ((∀ᶠ s in 𝓝 t, MemLp (X s) 2 P) ∧ MemLp X' 2 P ∧
        Tendsto (fun s : ℝ ↦ ∫ ω, ((X s ω - X t ω) / (s - t) - X' ω) ^ 2 ∂P) (𝓝[≠] t) (𝓝 0)) :=
  rfl

/-- Equivalence characterization of `ProbabilityTheory.HasMSDerivAt`. -/
theorem hasMSDerivAt_iff {P : Measure Ω} {X : ℝ → Ω → ℝ} {X' : Ω → ℝ} {t : ℝ} :
    HasMSDerivAt P X X' t ↔
      (∀ᶠ s in 𝓝 t, MemLp (X s) 2 P) ∧ MemLp X' 2 P ∧
        Tendsto (fun s : ℝ ↦ ∫ ω, ((X s ω - X t ω) / (s - t) - X' ω) ^ 2 ∂P) (𝓝[≠] t) (𝓝 0) :=
  Iff.rfl

namespace HasMSDerivAt

/-- Local `L²(P)` membership near `t` extracted from `HasMSDerivAt P X X' t`. -/
theorem eventually_memLp {P : Measure Ω} {X : ℝ → Ω → ℝ} {X' : Ω → ℝ} {t : ℝ}
    (h : HasMSDerivAt P X X' t) : ∀ᶠ s in 𝓝 t, MemLp (X s) 2 P := h.1

/-- `L²(P)` membership at `t` extracted from `HasMSDerivAt P X X' t`. -/
theorem memLp_eval {P : Measure Ω} {X : ℝ → Ω → ℝ} {X' : Ω → ℝ} {t : ℝ}
    (h : HasMSDerivAt P X X' t) : MemLp (X t) 2 P := h.1.self_of_nhds

/-- `L²(P)` membership of `X'` extracted from `HasMSDerivAt P X X' t`. -/
theorem memLp_deriv {P : Measure Ω} {X : ℝ → Ω → ℝ} {X' : Ω → ℝ} {t : ℝ}
    (h : HasMSDerivAt P X X' t) : MemLp X' 2 P := h.2.1

/-- Mean-square slope convergence extracted from `HasMSDerivAt P X X' t`. -/
theorem tendsto_integral_sq {P : Measure Ω} {X : ℝ → Ω → ℝ} {X' : Ω → ℝ} {t : ℝ}
    (h : HasMSDerivAt P X X' t) :
    Tendsto (fun s : ℝ ↦ ∫ ω, ((X s ω - X t ω) / (s - t) - X' ω) ^ 2 ∂P) (𝓝[≠] t) (𝓝 0) := h.2.2

end HasMSDerivAt

private lemma norm_sq_slope_sub_eq_integral {P : Measure Ω} {X : ℝ → Ω → ℝ} {X' : Ω → ℝ} {t s : ℝ}
    {f : ℝ → Lp ℝ 2 P} (hs : (f s : Ω → ℝ) =ᵐ[P] X s) (ht : (f t : Ω → ℝ) =ᵐ[P] X t)
    (hX' : MemLp X' 2 P) :
    ‖slope f t s - hX'.toLp X'‖ ^ 2 = ∫ ω, ((X s ω - X t ω) / (s - t) - X' ω) ^ 2 ∂P := by
  have hae : ((slope f t s - hX'.toLp X' : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P]
      fun ω ↦ (X s ω - X t ω) / (s - t) - X' ω := by
    filter_upwards [Lp.coeFn_sub (slope f t s) (hX'.toLp X'),
      Lp.coeFn_smul (s - t)⁻¹ (f s - f t), Lp.coeFn_sub (f s) (f t),
      hs, ht, hX'.coeFn_toLp] with ω h1 h2 h3 h4 h5 h6
    simp only [slope_def_module, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 ⊢
    rw [h1, h2, h3, h4, h5, h6, div_eq_inv_mul]
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hae] with ω hω
  rw [hω, RCLike.inner_apply (𝕜 := ℝ), conj_trivial, ← sq]

private lemma tendsto_norm_sq_iff_tendsto_zero {α : Type*} {l : Filter α} {E : Type*}
    [NormedAddCommGroup E] {g : α → E} :
    Tendsto (fun a ↦ ‖g a‖ ^ 2) l (𝓝 0) ↔ Tendsto g l (𝓝 0) := by
  constructor
  · intro h
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt : Tendsto (fun a ↦ √(‖g a‖ ^ 2)) l (𝓝 (√0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp h
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  · intro h; rw [tendsto_zero_iff_norm_tendsto_zero] at h; simpa using (h.pow 2)

/-- **Local Hilbert-space characterization of mean-square differentiability**: if `f : ℝ → Lp ℝ 2 P`
represents `X` almost everywhere near `t` and `X' ∈ L²(P)`, then `HasMSDerivAt P X X' t` holds
iff `HasDerivAt f (hX'.toLp X') t`. -/
theorem hasMSDerivAt_iff_hasDerivAt_of_eventuallyEq {P : Measure Ω} {X : ℝ → Ω → ℝ}
    {X' : Ω → ℝ} {t : ℝ} {f : ℝ → Lp ℝ 2 P} (hf : ∀ᶠ s in 𝓝 t, (f s : Ω → ℝ) =ᵐ[P] X s)
    (hX' : MemLp X' 2 P) :
    HasMSDerivAt P X X' t ↔ HasDerivAt f (hX'.toLp X') t := by
  have hmem : ∀ᶠ s in 𝓝 t, MemLp (X s) 2 P := hf.mono fun s hs ↦ (Lp.memLp (f s)).ae_eq hs
  have hcongr : (fun s : ℝ ↦ ‖slope f t s - hX'.toLp X'‖ ^ 2) =ᶠ[𝓝[≠] t]
      fun s : ℝ ↦ ∫ ω, ((X s ω - X t ω) / (s - t) - X' ω) ^ 2 ∂P :=
    (hf.filter_mono nhdsWithin_le_nhds).mono fun s hs ↦
      norm_sq_slope_sub_eq_integral hs hf.self_of_nhds hX'
  rw [hasMSDerivAt_iff]
  conv_rhs =>
    rw [hasDerivAt_iff_tendsto_slope, ← tendsto_sub_nhds_zero_iff,
      ← tendsto_norm_sq_iff_tendsto_zero]
  rw [tendsto_congr' hcongr]
  exact ⟨fun ⟨_, _, h3⟩ ↦ h3, fun h3 ↦ ⟨hmem, hX', h3⟩⟩

/-- **Hilbert-space characterization of mean-square differentiability**: for globally `L²(P)` `X`,
`HasMSDerivAt P X X' t ↔ HasDerivAt (fun s ↦ (hX s).toLp (X s)) (hX'.toLp X') t`. -/
theorem hasMSDerivAt_iff_hasDerivAt_toLp {P : Measure Ω} {X : ℝ → Ω → ℝ} {X' : Ω → ℝ} {t : ℝ}
    (hX : ∀ s, MemLp (X s) 2 P) (hX' : MemLp X' 2 P) :
    HasMSDerivAt P X X' t ↔ HasDerivAt (fun s ↦ (hX s).toLp (X s)) (hX'.toLp X') t :=
  hasMSDerivAt_iff_hasDerivAt_of_eventuallyEq (.of_forall fun s ↦ (hX s).coeFn_toLp) hX'

/-- Forward Hilbert-space derivative extraction from `HasMSDerivAt P X X' t`. -/
theorem HasMSDerivAt.hasDerivAt_toLp {P : Measure Ω} {X : ℝ → Ω → ℝ} {X' : Ω → ℝ} {t : ℝ}
    (h : HasMSDerivAt P X X' t) (hX : ∀ s, MemLp (X s) 2 P) :
    HasDerivAt (fun s ↦ (hX s).toLp (X s)) (h.memLp_deriv.toLp X') t :=
  (hasMSDerivAt_iff_hasDerivAt_toLp hX h.memLp_deriv).mp h

private lemma HasMSDerivAt.hasDerivAt_lpMk {P : Measure Ω} {X : ℝ → Ω → ℝ} {X' : Ω → ℝ} {t : ℝ}
    (h : HasMSDerivAt P X X' t) :
    HasDerivAt (fun s ↦ lpMk P (X s)) (h.memLp_deriv.toLp X') t :=
  (hasMSDerivAt_iff_hasDerivAt_of_eventuallyEq
    (h.eventually_memLp.mono fun _ hs ↦ coeFn_lpMk hs) h.memLp_deriv).mp h

private lemma hasMSDerivAt_of_hasDerivAt_lpMk {P : Measure Ω} {X : ℝ → Ω → ℝ} {X' : Ω → ℝ} {t : ℝ}
    (hX : ∀ᶠ s in 𝓝 t, MemLp (X s) 2 P) (hX' : MemLp X' 2 P)
    (hd : HasDerivAt (fun s ↦ lpMk P (X s)) (hX'.toLp X') t) :
    HasMSDerivAt P X X' t :=
  (hasMSDerivAt_iff_hasDerivAt_of_eventuallyEq (hX.mono fun _ hs ↦ coeFn_lpMk hs) hX').mpr hd

/-- Local almost-everywhere congruence of mean-square derivatives. -/
theorem HasMSDerivAt.congr_ae {P : Measure Ω} {X Y : ℝ → Ω → ℝ} {X' Y' : Ω → ℝ} {t : ℝ}
    (h : HasMSDerivAt P X X' t) (hXY : ∀ᶠ s in 𝓝 t, X s =ᵐ[P] Y s) (h' : X' =ᵐ[P] Y') :
    HasMSDerivAt P Y Y' t := by
  have hYmem : ∀ᶠ s in 𝓝 t, MemLp (Y s) 2 P :=
    (h.eventually_memLp.and hXY).mono fun _ ⟨h1, h2⟩ ↦ h1.ae_eq h2
  have hY' : MemLp Y' 2 P := h.memLp_deriv.ae_eq h'
  have hcongr : (fun s ↦ lpMk P (X s)) =ᶠ[𝓝 t] fun s ↦ lpMk P (Y s) :=
    (h.eventually_memLp.and hXY).mono fun _ ⟨h1, h2⟩ ↦ lpMk_eq_of_ae_eq h1 h2
  refine hasMSDerivAt_of_hasDerivAt_lpMk hYmem hY' ?_
  rw [← MemLp.toLp_congr h.memLp_deriv hY' h']
  exact h.hasDerivAt_lpMk.congr_of_eventuallyEq hcongr.symm

/-- Almost-everywhere congruence in the derivative argument of `HasMSDerivAt`. -/
theorem HasMSDerivAt.congr_deriv_ae {P : Measure Ω} {X : ℝ → Ω → ℝ} {X' Y' : Ω → ℝ} {t : ℝ}
    (h : HasMSDerivAt P X X' t) (h' : X' =ᵐ[P] Y') : HasMSDerivAt P X Y' t :=
  h.congr_ae (.of_forall fun _ ↦ EventuallyEq.rfl) h'

/-- **Almost-everywhere uniqueness** of the mean-square derivative. -/
theorem HasMSDerivAt.ae_eq {P : Measure Ω} {X : ℝ → Ω → ℝ} {X₁' X₂' : Ω → ℝ} {t : ℝ}
    (h₁ : HasMSDerivAt P X X₁' t) (h₂ : HasMSDerivAt P X X₂' t) : X₁' =ᵐ[P] X₂' :=
  (MemLp.toLp_eq_toLp_iff h₁.memLp_deriv h₂.memLp_deriv).mp
    (h₁.hasDerivAt_lpMk.unique h₂.hasDerivAt_lpMk)

/-- The identically zero process has mean-square derivative `0` under any measure `P`. -/
theorem hasMSDerivAt_zero (P : Measure Ω) (t : ℝ) :
    HasMSDerivAt P (fun _ _ ↦ 0) (fun _ ↦ 0) t := by
  have hm0 : MemLp (fun _ : Ω ↦ (0 : ℝ)) 2 P := MemLp.zero
  refine hasMSDerivAt_of_hasDerivAt_lpMk (.of_forall fun _ ↦ hm0) hm0 ?_
  have h0 : (fun _ : ℝ ↦ lpMk P (fun _ : Ω ↦ (0 : ℝ))) = fun _ ↦ hm0.toLp (fun _ ↦ 0) :=
    funext fun _ ↦ lpMk_of_memLp hm0
  rw [h0]; exact hasDerivAt_const t _

/-- A spatially constant process has mean-square derivative `0` on a finite measure space. -/
theorem hasMSDerivAt_const {P : Measure Ω} [IsFiniteMeasure P] (c : ℝ) (t : ℝ) :
    HasMSDerivAt P (fun _ _ ↦ c) (fun _ ↦ 0) t :=
  hasMSDerivAt_of_hasDerivAt_lpMk (.of_forall fun _ ↦ memLp_const c) MemLp.zero (by
    rw [show MemLp.toLp (fun _ : Ω ↦ (0 : ℝ)) MemLp.zero = (0 : Lp ℝ 2 P) from rfl]
    exact hasDerivAt_const t (lpMk P (fun _ ↦ c)))

/-- Sum rule for `HasMSDerivAt`. -/
theorem HasMSDerivAt.add {P : Measure Ω} {X Y : ℝ → Ω → ℝ} {X' Y' : Ω → ℝ} {t : ℝ}
    (hX : HasMSDerivAt P X X' t) (hY : HasMSDerivAt P Y Y' t) :
    HasMSDerivAt P (fun s ω ↦ X s ω + Y s ω) (fun ω ↦ X' ω + Y' ω) t := by
  have hmem : ∀ᶠ s in 𝓝 t, MemLp (fun ω ↦ X s ω + Y s ω) 2 P :=
    (hX.eventually_memLp.and hY.eventually_memLp).mono fun _ ⟨hx, hy⟩ ↦ hx.add hy
  have hcongr : (fun s ↦ lpMk P (fun ω ↦ X s ω + Y s ω)) =ᶠ[𝓝 t]
      fun s ↦ lpMk P (X s) + lpMk P (Y s) :=
    (hX.eventually_memLp.and hY.eventually_memLp).mono fun s ⟨hx, hy⟩ ↦ by
      have hxy : MemLp (fun ω ↦ X s ω + Y s ω) 2 P := hx.add hy
      dsimp only
      rw [lpMk_of_memLp hxy, lpMk_of_memLp hx, lpMk_of_memLp hy, ← MemLp.toLp_add hx hy]; rfl
  refine hasMSDerivAt_of_hasDerivAt_lpMk hmem (hX.memLp_deriv.add hY.memLp_deriv) ?_
  rw [show (hX.memLp_deriv.add hY.memLp_deriv).toLp (fun ω ↦ X' ω + Y' ω) =
      hX.memLp_deriv.toLp X' + hY.memLp_deriv.toLp Y' from
    MemLp.toLp_add hX.memLp_deriv hY.memLp_deriv]
  exact (hX.hasDerivAt_lpMk.add hY.hasDerivAt_lpMk).congr_of_eventuallyEq hcongr

/-- Sum rule for `HasMSDerivAt`. -/
theorem hasMSDerivAt_add {P : Measure Ω} {X Y : ℝ → Ω → ℝ} {X' Y' : Ω → ℝ} {t : ℝ}
    (hX : HasMSDerivAt P X X' t) (hY : HasMSDerivAt P Y Y' t) :
    HasMSDerivAt P (fun s ω ↦ X s ω + Y s ω) (fun ω ↦ X' ω + Y' ω) t := hX.add hY

/-- Constant scalar multiplication rule for `HasMSDerivAt`. -/
theorem HasMSDerivAt.smul {P : Measure Ω} {X : ℝ → Ω → ℝ} {X' : Ω → ℝ} {t : ℝ} (c : ℝ)
    (hX : HasMSDerivAt P X X' t) :
    HasMSDerivAt P (fun s ω ↦ c * X s ω) (fun ω ↦ c * X' ω) t := by
  have hmem : ∀ᶠ s in 𝓝 t, MemLp (fun ω ↦ c * X s ω) 2 P :=
    hX.eventually_memLp.mono fun _ hx ↦ hx.const_mul c
  have hcongr : (fun s ↦ lpMk P (fun ω ↦ c * X s ω)) =ᶠ[𝓝 t] fun s ↦ c • lpMk P (X s) :=
    hX.eventually_memLp.mono fun s hx ↦ by
      have hcx : MemLp (fun ω ↦ c * X s ω) 2 P := hx.const_mul c
      dsimp only; rw [lpMk_of_memLp hcx, lpMk_of_memLp hx, ← MemLp.toLp_const_smul c hx]; rfl
  refine hasMSDerivAt_of_hasDerivAt_lpMk hmem (hX.memLp_deriv.const_mul c) ?_
  rw [show (hX.memLp_deriv.const_mul c).toLp (fun ω ↦ c * X' ω) = c • hX.memLp_deriv.toLp X' from
    MemLp.toLp_const_smul c hX.memLp_deriv]
  exact (hX.hasDerivAt_lpMk.const_smul c).congr_of_eventuallyEq hcongr

/-- Constant scalar multiplication rule for `HasMSDerivAt`. -/
theorem hasMSDerivAt_smul {P : Measure Ω} {X : ℝ → Ω → ℝ} {X' : Ω → ℝ} {t : ℝ} (c : ℝ)
    (hX : HasMSDerivAt P X X' t) :
    HasMSDerivAt P (fun s ω ↦ c * X s ω) (fun ω ↦ c * X' ω) t := hX.smul c

/-- Negation rule for `HasMSDerivAt`. -/
theorem HasMSDerivAt.neg {P : Measure Ω} {X : ℝ → Ω → ℝ} {X' : Ω → ℝ} {t : ℝ}
    (hX : HasMSDerivAt P X X' t) : HasMSDerivAt P (fun s ω ↦ -X s ω) (fun ω ↦ -X' ω) t := by
  simpa using hX.smul (-1)

/-- Negation rule for `HasMSDerivAt`. -/
theorem hasMSDerivAt_neg {P : Measure Ω} {X : ℝ → Ω → ℝ} {X' : Ω → ℝ} {t : ℝ}
    (hX : HasMSDerivAt P X X' t) : HasMSDerivAt P (fun s ω ↦ -X s ω) (fun ω ↦ -X' ω) t := hX.neg

/-- Difference rule for `HasMSDerivAt`. -/
theorem HasMSDerivAt.sub {P : Measure Ω} {X Y : ℝ → Ω → ℝ} {X' Y' : Ω → ℝ} {t : ℝ}
    (hX : HasMSDerivAt P X X' t) (hY : HasMSDerivAt P Y Y' t) :
    HasMSDerivAt P (fun s ω ↦ X s ω - Y s ω) (fun ω ↦ X' ω - Y' ω) t := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

/-- Difference rule for `HasMSDerivAt`. -/
theorem hasMSDerivAt_sub {P : Measure Ω} {X Y : ℝ → Ω → ℝ} {X' Y' : Ω → ℝ} {t : ℝ}
    (hX : HasMSDerivAt P X X' t) (hY : HasMSDerivAt P Y Y' t) :
    HasMSDerivAt P (fun s ω ↦ X s ω - Y s ω) (fun ω ↦ X' ω - Y' ω) t := hX.sub hY

/-- Mean-square differentiability of `X` at `t` (`∃ X', HasMSDerivAt P X X' t`). -/
def HasMSDeriv (P : Measure Ω) (X : ℝ → Ω → ℝ) (t : ℝ) : Prop := ∃ X', HasMSDerivAt P X X' t

/-- Definitional expansion of `ProbabilityTheory.HasMSDeriv`. -/
theorem hasMSDeriv_def (P : Measure Ω) (X : ℝ → Ω → ℝ) (t : ℝ) :
    HasMSDeriv P X t = ∃ X', HasMSDerivAt P X X' t := rfl

/-- Equivalence characterization of `ProbabilityTheory.HasMSDeriv`. -/
theorem hasMSDeriv_iff {P : Measure Ω} {X : ℝ → Ω → ℝ} {t : ℝ} :
    HasMSDeriv P X t ↔ ∃ X', HasMSDerivAt P X X' t := Iff.rfl

/-- Extraction of `HasMSDeriv` from `HasMSDerivAt`. -/
theorem HasMSDerivAt.hasMSDeriv {P : Measure Ω} {X : ℝ → Ω → ℝ} {X' : Ω → ℝ} {t : ℝ}
    (h : HasMSDerivAt P X X' t) : HasMSDeriv P X t := ⟨X', h⟩

/-- Local `L²(P)` membership around `t` extracted from `HasMSDeriv P X t`. -/
theorem HasMSDeriv.eventually_memLp {P : Measure Ω} {X : ℝ → Ω → ℝ} {t : ℝ}
    (h : HasMSDeriv P X t) : ∀ᶠ s in 𝓝 t, MemLp (X s) 2 P := let ⟨_, h'⟩ := h; h'.eventually_memLp

/-- `L²(P)` membership at `t` extracted from `HasMSDeriv P X t`. -/
theorem HasMSDeriv.memLp_eval {P : Measure Ω} {X : ℝ → Ω → ℝ} {t : ℝ}
    (h : HasMSDeriv P X t) : MemLp (X t) 2 P := let ⟨_, h'⟩ := h; h'.memLp_eval

/-- Local almost-everywhere congruence of `HasMSDeriv`. -/
theorem HasMSDeriv.congr_ae {P : Measure Ω} {X Y : ℝ → Ω → ℝ} {t : ℝ}
    (h : HasMSDeriv P X t) (hXY : ∀ᶠ s in 𝓝 t, X s =ᵐ[P] Y s) : HasMSDeriv P Y t :=
  let ⟨X', h'⟩ := h; ⟨X', h'.congr_ae hXY EventuallyEq.rfl⟩

/-- **Hilbert-space differentiability equivalence**: for globally `L²(P)` `X`,
`HasMSDeriv P X t ↔ DifferentiableAt ℝ (fun s ↦ (hX s).toLp (X s)) t`. -/
theorem hasMSDeriv_iff_differentiableAt_toLp {P : Measure Ω} {X : ℝ → Ω → ℝ} {t : ℝ}
    (hX : ∀ s, MemLp (X s) 2 P) :
    HasMSDeriv P X t ↔ DifferentiableAt ℝ (fun s ↦ (hX s).toLp (X s)) t := by
  constructor
  · rintro ⟨X', hX'⟩; exact (hX'.hasDerivAt_toLp hX).differentiableAt
  · intro hd
    let g' : Lp ℝ 2 P := deriv (fun s ↦ (hX s).toLp (X s)) t
    refine ⟨(g' : Ω → ℝ), (hasMSDerivAt_iff_hasDerivAt_toLp hX (Lp.memLp g')).mpr ?_⟩
    rw [Lp.toLp_coeFn]; exact hd.hasDerivAt

/-- A process `X : ℝ → Ω → ℝ` is **`C^n` in mean square** (`IsMSContDiff P n X`, `n : ℕ∞`) if
there exists a `ContDiff ℝ n` curve `f : ℝ → Lp ℝ 2 P` with `(f t : Ω → ℝ) =ᵐ[P] X t`
for every `t : ℝ`. -/
def IsMSContDiff (P : Measure Ω) (n : ℕ∞) (X : ℝ → Ω → ℝ) : Prop :=
  ∃ f : ℝ → Lp ℝ 2 P, ContDiff ℝ n f ∧ ∀ t : ℝ, (f t : Ω → ℝ) =ᵐ[P] X t

/-- Definitional expansion of `ProbabilityTheory.IsMSContDiff`. -/
theorem isMSContDiff_def (P : Measure Ω) (n : ℕ∞) (X : ℝ → Ω → ℝ) :
    IsMSContDiff P n X = ∃ f : ℝ → Lp ℝ 2 P, ContDiff ℝ n f ∧ ∀ t : ℝ, (f t : Ω → ℝ) =ᵐ[P] X t :=
  rfl

/-- Equivalence characterization of `ProbabilityTheory.IsMSContDiff`. -/
theorem isMSContDiff_iff {P : Measure Ω} {n : ℕ∞} {X : ℝ → Ω → ℝ} :
    IsMSContDiff P n X ↔
      ∃ f : ℝ → Lp ℝ 2 P, ContDiff ℝ n f ∧ ∀ t : ℝ, (f t : Ω → ℝ) =ᵐ[P] X t := Iff.rfl

/-- Every time slice `X t` of a mean-square `C^n` process belongs to `L²(P)`. -/
theorem IsMSContDiff.memLp {P : Measure Ω} {n : ℕ∞} {X : ℝ → Ω → ℝ}
    (hX : IsMSContDiff P n X) (t : ℝ) : MemLp (X t) 2 P :=
  let ⟨f, _, hf⟩ := hX; (Lp.memLp (f t)).ae_eq (hf t)

/-- **Hilbert-space regularity equivalence**: for globally `L²(P)` `X`,
`IsMSContDiff P n X ↔ ContDiff ℝ n (fun t ↦ (hX t).toLp (X t))`. -/
theorem isMSContDiff_iff_contDiff_toLp {P : Measure Ω} {n : ℕ∞} {X : ℝ → Ω → ℝ}
    (hX : ∀ t, MemLp (X t) 2 P) :
    IsMSContDiff P n X ↔ ContDiff ℝ n (fun t ↦ (hX t).toLp (X t)) := by
  constructor
  · rintro ⟨f, hf_cd, hf_ae⟩
    have hfeq : f = fun t ↦ (hX t).toLp (X t) := funext fun t ↦ by
      rw [← Lp.toLp_coeFn (f t) (Lp.memLp (f t))]
      exact MemLp.toLp_congr (Lp.memLp (f t)) (hX t) (hf_ae t)
    exact hfeq ▸ hf_cd
  · intro hcd; exact ⟨fun t ↦ (hX t).toLp (X t), hcd, fun t ↦ (hX t).coeFn_toLp⟩

/-- Order monotonicity for `IsMSContDiff`. -/
theorem IsMSContDiff.of_le {P : Measure Ω} {m n : ℕ∞} {X : ℝ → Ω → ℝ}
    (hX : IsMSContDiff P n X) (hmn : m ≤ n) : IsMSContDiff P m X :=
  let ⟨f, hf, hae⟩ := hX; ⟨f, hf.of_le (by exact_mod_cast hmn), hae⟩

/-- Almost-everywhere congruence for `IsMSContDiff`. -/
theorem IsMSContDiff.congr_ae {P : Measure Ω} {n : ℕ∞} {X Y : ℝ → Ω → ℝ}
    (hX : IsMSContDiff P n X) (hXY : ∀ t, X t =ᵐ[P] Y t) : IsMSContDiff P n Y :=
  let ⟨f, hf, hae⟩ := hX; ⟨f, hf, fun t ↦ (hae t).trans (hXY t)⟩

/-- Constant processes are `IsMSContDiff P n` on any finite measure space. -/
theorem isMSContDiff_const {P : Measure Ω} [IsFiniteMeasure P] (n : ℕ∞) (c : ℝ) :
    IsMSContDiff P n (fun _ _ ↦ c) :=
  (isMSContDiff_iff_contDiff_toLp fun _ ↦ memLp_const c).mpr contDiff_const

/-- Sum of two `IsMSContDiff P n` processes is `IsMSContDiff P n`. -/
theorem IsMSContDiff.add {P : Measure Ω} {n : ℕ∞} {X Y : ℝ → Ω → ℝ}
    (hX : IsMSContDiff P n X) (hY : IsMSContDiff P n Y) :
    IsMSContDiff P n (fun s ω ↦ X s ω + Y s ω) := by
  have hmem : ∀ s, MemLp (fun ω ↦ X s ω + Y s ω) 2 P := fun s ↦ (hX.memLp s).add (hY.memLp s)
  rw [isMSContDiff_iff_contDiff_toLp hmem]
  have heq : (fun s ↦ (hmem s).toLp (fun ω ↦ X s ω + Y s ω)) =
      fun s ↦ (hX.memLp s).toLp (X s) + (hY.memLp s).toLp (Y s) := funext fun s ↦ by
    rw [← MemLp.toLp_add (hX.memLp s) (hY.memLp s)]; rfl
  exact heq ▸ ((isMSContDiff_iff_contDiff_toLp hX.memLp).mp hX).add
    ((isMSContDiff_iff_contDiff_toLp hY.memLp).mp hY)

/-- Constant scalar multiple of an `IsMSContDiff P n` process is `IsMSContDiff P n`. -/
theorem IsMSContDiff.smul {P : Measure Ω} {n : ℕ∞} {X : ℝ → Ω → ℝ} (c : ℝ)
    (hX : IsMSContDiff P n X) : IsMSContDiff P n (fun s ω ↦ c * X s ω) := by
  have hmem : ∀ s, MemLp (fun ω ↦ c * X s ω) 2 P := fun s ↦ (hX.memLp s).const_mul c
  rw [isMSContDiff_iff_contDiff_toLp hmem]
  have heq : (fun s ↦ (hmem s).toLp (fun ω ↦ c * X s ω)) =
      fun s ↦ c • (hX.memLp s).toLp (X s) := funext fun s ↦ by
    rw [← MemLp.toLp_const_smul c (hX.memLp s)]; rfl
  exact heq ▸ ((contDiff_const (c := c)).smul ((isMSContDiff_iff_contDiff_toLp hX.memLp).mp hX))

/-- Negation of an `IsMSContDiff P n` process is `IsMSContDiff P n`. -/
theorem IsMSContDiff.neg {P : Measure Ω} {n : ℕ∞} {X : ℝ → Ω → ℝ} (hX : IsMSContDiff P n X) :
    IsMSContDiff P n (fun s ω ↦ -X s ω) := by simpa using hX.smul (-1)

/-- Difference of two `IsMSContDiff P n` processes is `IsMSContDiff P n`. -/
theorem IsMSContDiff.sub {P : Measure Ω} {n : ℕ∞} {X Y : ℝ → Ω → ℝ}
    (hX : IsMSContDiff P n X) (hY : IsMSContDiff P n Y) :
    IsMSContDiff P n (fun s ω ↦ X s ω - Y s ω) := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

/-- Canonical `k`-th **mean-square derivative** representative of `X : ℝ → Ω → ℝ` at `t : ℝ`,
given by the coercion of `iteratedDeriv k (fun s ↦ (hX s).toLp (X s)) t` when
`∀ s, MemLp (X s) 2 P`, and defaulting to `0` otherwise. -/
noncomputable def msDeriv (P : Measure Ω) (X : ℝ → Ω → ℝ) (k : ℕ) (t : ℝ) : Ω → ℝ :=
  let _ := Classical.propDecidable
  if hX : ∀ s, MemLp (X s) 2 P then ⇑(iteratedDeriv k (fun s ↦ (hX s).toLp (X s)) t)
  else (0 : Ω → ℝ)

/-- Definitional expansion of `ProbabilityTheory.msDeriv`. -/
theorem msDeriv_def (P : Measure Ω) (X : ℝ → Ω → ℝ) (k : ℕ) (t : ℝ)
    [Decidable (∀ s, MemLp (X s) 2 P)] :
    msDeriv P X k t =
      if hX : ∀ s, MemLp (X s) 2 P then ⇑(iteratedDeriv k (fun s ↦ (hX s).toLp (X s)) t)
      else (0 : Ω → ℝ) := by dsimp [msDeriv]; split_ifs <;> rfl

/-- Unfolding `msDeriv` under global `L²(P)` membership. -/
theorem msDeriv_eq_coeFn_iteratedDeriv {P : Measure Ω} {X : ℝ → Ω → ℝ}
    (hX : ∀ s, MemLp (X s) 2 P) (k : ℕ) (t : ℝ) :
    msDeriv P X k t = ⇑(iteratedDeriv k (fun s ↦ (hX s).toLp (X s)) t) := by
  rw [msDeriv]
  split_ifs with h
  · rfl
  · exact absurd hX h

/-- Unfolding `msDeriv` to `0` when global `L²(P)` membership fails. -/
theorem msDeriv_eq_zero_of_not_forall_memLp {P : Measure Ω} {X : ℝ → Ω → ℝ}
    (hX : ¬ ∀ s, MemLp (X s) 2 P) (k : ℕ) (t : ℝ) : msDeriv P X k t = 0 := by
  rw [msDeriv]
  split_ifs with h
  · exact absurd h hX
  · rfl

/-- Unconditional `L²(P)` membership of `msDeriv P X k t`. -/
theorem memLp_msDeriv (P : Measure Ω) (X : ℝ → Ω → ℝ) (k : ℕ) (t : ℝ) :
    MemLp (msDeriv P X k t) 2 P := by
  classical
  by_cases hX : ∀ s, MemLp (X s) 2 P
  · rw [msDeriv_eq_coeFn_iteratedDeriv hX]; exact Lp.memLp _
  · rw [msDeriv_eq_zero_of_not_forall_memLp hX]; exact MemLp.zero

/-- Identifying `(memLp_msDeriv P X k t).toLp (msDeriv P X k t)` with `iteratedDeriv k`. -/
theorem toLp_msDeriv {P : Measure Ω} {X : ℝ → Ω → ℝ} (hX : ∀ s, MemLp (X s) 2 P)
    (k : ℕ) (t : ℝ) :
    (memLp_msDeriv P X k t).toLp (msDeriv P X k t) =
      iteratedDeriv k (fun s ↦ (hX s).toLp (X s)) t := by
  simp_rw [msDeriv_eq_coeFn_iteratedDeriv hX]; exact Lp.toLp_coeFn _ _

/-- Order-zero mean-square derivative coincides with `X t` `P`-almost everywhere. -/
theorem msDeriv_zero_ae_eq {P : Measure Ω} {X : ℝ → Ω → ℝ} (hX : ∀ s, MemLp (X s) 2 P)
    (t : ℝ) : msDeriv P X 0 t =ᵐ[P] X t := by
  rw [msDeriv_eq_coeFn_iteratedDeriv hX, iteratedDeriv_zero]; exact (hX t).coeFn_toLp

/-- Order-zero mean-square derivative of an `IsMSContDiff` process agrees with `X t` a.e. -/
theorem IsMSContDiff.msDeriv_zero_ae_eq {P : Measure Ω} {n : ℕ∞} {X : ℝ → Ω → ℝ}
    (hX : IsMSContDiff P n X) (t : ℝ) : msDeriv P X 0 t =ᵐ[P] X t :=
  ProbabilityTheory.msDeriv_zero_ae_eq hX.memLp t

/-- Order-one mean-square derivative agrees `P`-a.e. with any `HasMSDerivAt` limit `X'`. -/
theorem msDeriv_one_ae_eq_of_hasMSDerivAt {P : Measure Ω} {X : ℝ → Ω → ℝ} {X' : Ω → ℝ} {t : ℝ}
    (hmem : ∀ s, MemLp (X s) 2 P) (hX : HasMSDerivAt P X X' t) : msDeriv P X 1 t =ᵐ[P] X' := by
  rw [msDeriv_eq_coeFn_iteratedDeriv hmem, iteratedDeriv_one, (hX.hasDerivAt_toLp hmem).deriv]
  exact hX.memLp_deriv.coeFn_toLp

/-- Recursive mean-square differentiability of `msDeriv P X k` for `k < n` under
`IsMSContDiff P n X`. -/
theorem hasMSDerivAt_msDeriv {P : Measure Ω} {n : ℕ∞} {X : ℝ → Ω → ℝ}
    (hX : IsMSContDiff P n X) {k : ℕ} (hk : (k : ℕ∞) < n) (t : ℝ) :
    HasMSDerivAt P (msDeriv P X k) (msDeriv P X (k + 1) t) t := by
  have hmem := hX.memLp
  have hcd := (isMSContDiff_iff_contDiff_toLp hmem).mp hX
  have hderiv : HasDerivAt (iteratedDeriv k (fun s ↦ (hmem s).toLp (X s)))
      (iteratedDeriv (k + 1) (fun s ↦ (hmem s).toLp (X s)) t) t := by
    rw [iteratedDeriv_succ]
    exact ((hcd.differentiable_iteratedDeriv k (by exact_mod_cast hk)) t).hasDerivAt
  rw [hasMSDerivAt_iff_hasDerivAt_toLp (fun s ↦ memLp_msDeriv P X k s)
    (memLp_msDeriv P X (k + 1) t)]
  simpa only [toLp_msDeriv hmem] using hderiv

/-- First-order mean-square differentiability of `X` at `t` with derivative `msDeriv P X 1 t`
when `IsMSContDiff P n X` and `0 < n`. -/
theorem IsMSContDiff.hasMSDerivAt {P : Measure Ω} {n : ℕ∞} {X : ℝ → Ω → ℝ}
    (hX : IsMSContDiff P n X) (hn : 0 < n) (t : ℝ) :
    HasMSDerivAt P X (msDeriv P X 1 t) t :=
  (hasMSDerivAt_msDeriv hX hn t).congr_ae
    (.of_forall fun s ↦ hX.msDeriv_zero_ae_eq s) EventuallyEq.rfl

/-- Almost-everywhere congruent processes have identical `msDeriv` representatives. -/
theorem msDeriv_congr_ae {P : Measure Ω} {X Y : ℝ → Ω → ℝ} (hXY : ∀ s, X s =ᵐ[P] Y s)
    (k : ℕ) (t : ℝ) : msDeriv P X k t = msDeriv P Y k t := by
  by_cases hX : ∀ s, MemLp (X s) 2 P
  · have hY : ∀ s, MemLp (Y s) 2 P := fun s ↦ (hX s).ae_eq (hXY s)
    have hfun : (fun s ↦ (hX s).toLp (X s)) = fun s ↦ (hY s).toLp (Y s) :=
      funext fun s ↦ MemLp.toLp_congr (hX s) (hY s) (hXY s)
    rw [msDeriv_eq_coeFn_iteratedDeriv hX, msDeriv_eq_coeFn_iteratedDeriv hY, hfun]
  · have hY : ¬ ∀ s, MemLp (Y s) 2 P := fun h ↦ hX fun s ↦ (h s).ae_eq (hXY s).symm
    rw [msDeriv_eq_zero_of_not_forall_memLp hX, msDeriv_eq_zero_of_not_forall_memLp hY]

/-- Higher-order (`k ≥ 1`) mean-square derivatives of a constant process vanish `P`-a.e. -/
theorem msDeriv_const {P : Measure Ω} [IsFiniteMeasure P] (c : ℝ) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    msDeriv P (fun _ _ ↦ c) k t =ᵐ[P] 0 := by
  have hmem : ∀ _ : ℝ, MemLp (fun _ : Ω ↦ c) 2 P := fun _ ↦ memLp_const c
  rw [msDeriv_eq_coeFn_iteratedDeriv hmem]
  have hconst : (fun s : ℝ ↦ (hmem s).toLp (fun _ ↦ c)) =
      fun _ ↦ (memLp_const c).toLp (fun _ ↦ c) := rfl
  rw [hconst, iteratedDeriv_const]; simp only [show k ≠ 0 by omega, ite_false]
  exact Lp.coeFn_zero ℝ 2 P

end MeanSquareDeriv

/-! ### 2. Expectation, second-moment, and covariance differentiation -/

section MomentDifferentiation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Cauchy–Schwarz bound** in `L²(P)` on a finite measure space:
`∫ ω, |f ω| ∂P ≤ √(P.real univ) * √(∫ ω, f ω ^ 2 ∂P)`. -/
theorem integral_abs_le_sqrt_measureReal_mul_sqrt_integral_sq {P : Measure Ω} [IsFiniteMeasure P]
    {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫ ω, |f ω| ∂P ≤ √(P.real Set.univ) * √(∫ ω, f ω ^ 2 ∂P) := by
  have habs : MemLp (fun ω ↦ |f ω|) 2 P := hf.abs
  let oneLp : Lp ℝ 2 P := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  let absLp : Lp ℝ 2 P := habs.toLp (fun ω ↦ |f ω|)
  have h1 : ‖oneLp‖ = √(P.real Set.univ) := by
    rw [← Real.sqrt_sq (norm_nonneg oneLp)]
    dsimp only [oneLp]; rw [norm_sq_toLp_eq_integral_sq (memLp_const (1 : ℝ))]; simp
  have h2 : ‖absLp‖ = √(∫ ω, f ω ^ 2 ∂P) := by
    rw [← Real.sqrt_sq (norm_nonneg absLp)]
    dsimp only [absLp]; rw [norm_sq_toLp_eq_integral_sq habs]; simp_rw [sq_abs]
  have hint : ∫ ω, |f ω| ∂P = ⟪oneLp, absLp⟫_ℝ := by
    dsimp only [oneLp, absLp]; rw [inner_toLp_eq_integral_mul (memLp_const (1 : ℝ)) habs]; simp
  rw [hint, ← h1, ← h2]
  exact le_trans (le_abs_self _) (abs_real_inner_le_norm oneLp absLp)

/-- Absolute expectation bound `|∫ ω, f ω ∂P| ≤ √(P.real univ) * √(∫ ω, f ω ^ 2 ∂P)` on a
finite measure space. -/
theorem abs_integral_le_sqrt_measureReal_mul_sqrt_integral_sq {P : Measure Ω} [IsFiniteMeasure P]
    {f : Ω → ℝ} (hf : MemLp f 2 P) :
    |∫ ω, f ω ∂P| ≤ √(P.real Set.univ) * √(∫ ω, f ω ^ 2 ∂P) :=
  (abs_integral_le_integral_abs).trans (integral_abs_le_sqrt_measureReal_mul_sqrt_integral_sq hf)

/-- **Product-expectation differentiation**: for `Y ∈ L²(P)` on any measure space,
`HasMSDerivAt P X X' t` implies
`HasDerivAt (fun s ↦ ∫ ω, X s ω * Y ω ∂P) (∫ ω, X' ω * Y ω ∂P) t`. -/
theorem HasMSDerivAt.hasDerivAt_integral_mul {P : Measure Ω} {X : ℝ → Ω → ℝ} {X' : Ω → ℝ}
    {t : ℝ} (hX : HasMSDerivAt P X X' t) {Y : Ω → ℝ} (hY : MemLp Y 2 P) :
    HasDerivAt (fun s ↦ ∫ ω, X s ω * Y ω ∂P) (∫ ω, X' ω * Y ω ∂P) t := by
  let L : Lp ℝ 2 P →L[ℝ] ℝ := innerSL ℝ (hY.toLp Y)
  have hL_eval : ∀ {f : Ω → ℝ} (hf : MemLp f 2 P), L (hf.toLp f) = ∫ ω, f ω * Y ω ∂P := fun hf ↦ by
    dsimp [L]; rw [inner_toLp_eq_integral_mul hY hf]; simp_rw [mul_comm]
  have hd : HasDerivAt (fun s ↦ L (lpMk P (X s))) (L (hX.memLp_deriv.toLp X')) t :=
    L.hasFDerivAt.comp_hasDerivAt t hX.hasDerivAt_lpMk
  rw [hL_eval hX.memLp_deriv] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hX.eventually_memLp] with s hs
  rw [lpMk_of_memLp hs, hL_eval hs]

/-- **Expectation differentiation under mean-square differentiability**: on a finite measure space,
`HasMSDerivAt P X X' t` implies `HasDerivAt (fun s ↦ ∫ ω, X s ω ∂P) (∫ ω, X' ω ∂P) t`. -/
theorem HasMSDerivAt.hasDerivAt_integral {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℝ → Ω → ℝ} {X' : Ω → ℝ} {t : ℝ} (hX : HasMSDerivAt P X X' t) :
    HasDerivAt (fun s ↦ ∫ ω, X s ω ∂P) (∫ ω, X' ω ∂P) t := by
  simpa using hX.hasDerivAt_integral_mul (memLp_const (1 : ℝ))

/-- **Bilinear product-expectation differentiation**: if `X` and `Y` are both mean-square
differentiable at `t`, then `s ↦ ∫ ω, X s ω * Y s ω ∂P` has derivative
`∫ ω, X' ω * Y t ω ∂P + ∫ ω, X t ω * Y' ω ∂P` at `t`. -/
theorem HasMSDerivAt.hasDerivAt_integral_mul_both {P : Measure Ω} {X Y : ℝ → Ω → ℝ}
    {X' Y' : Ω → ℝ} {t : ℝ} (hX : HasMSDerivAt P X X' t) (hY : HasMSDerivAt P Y Y' t) :
    HasDerivAt (fun s ↦ ∫ ω, X s ω * Y s ω ∂P)
      (∫ ω, X' ω * Y t ω ∂P + ∫ ω, X t ω * Y' ω ∂P) t := by
  have hd := hX.hasDerivAt_lpMk.inner ℝ hY.hasDerivAt_lpMk
  rw [lpMk_of_memLp hX.memLp_eval, lpMk_of_memLp hY.memLp_eval,
    inner_toLp_eq_integral_mul hX.memLp_eval hY.memLp_deriv,
    inner_toLp_eq_integral_mul hX.memLp_deriv hY.memLp_eval, add_comm] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hX.eventually_memLp, hY.eventually_memLp] with s hXs hYs
  rw [lpMk_of_memLp hXs, lpMk_of_memLp hYs, inner_toLp_eq_integral_mul hXs hYs]

/-- **Second-moment differentiation**: `HasMSDerivAt P X X' t` implies
`HasDerivAt (fun s ↦ ∫ ω, X s ω ^ 2 ∂P) (2 * ∫ ω, X t ω * X' ω ∂P) t`. -/
theorem HasMSDerivAt.hasDerivAt_integral_sq {P : Measure Ω} {X : ℝ → Ω → ℝ} {X' : Ω → ℝ}
    {t : ℝ} (hX : HasMSDerivAt P X X' t) :
    HasDerivAt (fun s ↦ ∫ ω, X s ω ^ 2 ∂P) (2 * ∫ ω, X t ω * X' ω ∂P) t := by
  have hd := hX.hasDerivAt_integral_mul_both hX
  have hsum : ∫ ω, X' ω * X t ω ∂P + ∫ ω, X t ω * X' ω ∂P = 2 * ∫ ω, X t ω * X' ω ∂P := by
    simp_rw [mul_comm (X' _) (X t _)]; ring
  rw [hsum] at hd; simpa only [sq] using hd

/-- **Covariance differentiation**: on a probability space, for `Y ∈ L²(P)`,
`HasMSDerivAt P X X' t` implies `HasDerivAt (fun s ↦ cov[X s, Y; P]) cov[X', Y; P] t`. -/
theorem HasMSDerivAt.hasDerivAt_covariance {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ → Ω → ℝ} {X' : Ω → ℝ} {t : ℝ} (hX : HasMSDerivAt P X X' t) {Y : Ω → ℝ}
    (hY : MemLp Y 2 P) : HasDerivAt (fun s ↦ cov[X s, Y; P]) cov[X', Y; P] t := by
  have hd := (hX.hasDerivAt_integral_mul hY).sub (hX.hasDerivAt_integral.mul_const (∫ ω, Y ω ∂P))
  have hc' : ∫ ω, X' ω * Y ω ∂P - (∫ ω, X' ω ∂P) * (∫ ω, Y ω ∂P) = cov[X', Y; P] :=
    (covariance_eq_sub hX.memLp_deriv hY).symm
  rw [hc'] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hX.eventually_memLp] with s hs
  exact covariance_eq_sub hs hY

/-- **Right-hand covariance differentiation**: on a probability space, for `Y ∈ L²(P)`,
`HasMSDerivAt P X X' t` implies `HasDerivAt (fun s ↦ cov[Y, X s; P]) cov[Y, X'; P] t`. -/
theorem HasMSDerivAt.hasDerivAt_covariance_right {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ → Ω → ℝ} {X' : Ω → ℝ} {t : ℝ} (hX : HasMSDerivAt P X X' t) {Y : Ω → ℝ}
    (hY : MemLp Y 2 P) : HasDerivAt (fun s ↦ cov[Y, X s; P]) cov[Y, X'; P] t := by
  simpa only [covariance_comm Y] using hX.hasDerivAt_covariance hY

/-- Differentiation of `s ↦ ∫ ω, msDeriv P X k s ω * Y ω ∂P` for `k < n` under
`IsMSContDiff P n X`. -/
theorem IsMSContDiff.hasDerivAt_integral_mul_msDeriv {P : Measure Ω} {n : ℕ∞}
    {X : ℝ → Ω → ℝ} (hX : IsMSContDiff P n X) {k : ℕ} (hk : (k : ℕ∞) < n) {Y : Ω → ℝ}
    (hY : MemLp Y 2 P) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ ω, msDeriv P X k s ω * Y ω ∂P)
      (∫ ω, msDeriv P X (k + 1) t ω * Y ω ∂P) t :=
  (hasMSDerivAt_msDeriv hX hk t).hasDerivAt_integral_mul hY

/-- Differentiation of `s ↦ cov[msDeriv P X k s, Y; P]` for `k < n` under
`IsMSContDiff P n X` on a probability space. -/
theorem IsMSContDiff.hasDerivAt_covariance_msDeriv {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ∞} {X : ℝ → Ω → ℝ} (hX : IsMSContDiff P n X) {k : ℕ} (hk : (k : ℕ∞) < n) {Y : Ω → ℝ}
    (hY : MemLp Y 2 P) (t : ℝ) :
    HasDerivAt (fun s ↦ cov[msDeriv P X k s, Y; P]) cov[msDeriv P X (k + 1) t, Y; P] t :=
  (hasMSDerivAt_msDeriv hX hk t).hasDerivAt_covariance hY

private lemma IsMSContDiff.contDiff_inner_toLp {P : Measure Ω} {n : ℕ∞} {X : ℝ → Ω → ℝ}
    (hX : IsMSContDiff P n X) (v : Lp ℝ 2 P) :
    ContDiff ℝ n (fun s ↦ ⟪v, (hX.memLp s).toLp (X s)⟫_ℝ) :=
  (innerSL ℝ v).contDiff.comp ((isMSContDiff_iff_contDiff_toLp hX.memLp).mp hX)

private lemma IsMSContDiff.iteratedDeriv_inner_toLp {P : Measure Ω} {n : ℕ∞} {X : ℝ → Ω → ℝ}
    (hX : IsMSContDiff P n X) (v : Lp ℝ 2 P) {k : ℕ} (hk : (k : ℕ∞) ≤ n) (t : ℝ) :
    iteratedDeriv k (fun s ↦ ⟪v, (hX.memLp s).toLp (X s)⟫_ℝ) t =
      ⟪v, (memLp_msDeriv P X k t).toLp (msDeriv P X k t)⟫_ℝ := by
  have hcd := (isMSContDiff_iff_contDiff_toLp hX.memLp).mp hX
  have heq : (fun s ↦ ⟪v, (hX.memLp s).toLp (X s)⟫_ℝ) =
      fun s ↦ (innerSL ℝ v) ((hX.memLp s).toLp (X s)) := rfl
  rw [heq, (innerSL ℝ v).iteratedDeriv_comp hcd hk t, ← toLp_msDeriv hX.memLp]; rfl

/-- `ContDiff ℝ n` regularity of `s ↦ ∫ ω, X s ω * Y ω ∂P` for `Y ∈ L²(P)`. -/
theorem IsMSContDiff.contDiff_integral_mul {P : Measure Ω} {n : ℕ∞} {X : ℝ → Ω → ℝ}
    (hX : IsMSContDiff P n X) {Y : Ω → ℝ} (hY : MemLp Y 2 P) :
    ContDiff ℝ n (fun s ↦ ∫ ω, X s ω * Y ω ∂P) := by
  have heq : (fun s ↦ ∫ ω, X s ω * Y ω ∂P) = fun s ↦ ⟪hY.toLp Y, (hX.memLp s).toLp (X s)⟫_ℝ :=
    funext fun s ↦ by rw [inner_toLp_eq_integral_mul hY (hX.memLp s)]; simp_rw [mul_comm]
  exact heq ▸ hX.contDiff_inner_toLp (hY.toLp Y)

/-- `k`-th iterated derivative of `s ↦ ∫ ω, X s ω * Y ω ∂P` for `k ≤ n`. -/
theorem IsMSContDiff.iteratedDeriv_integral_mul {P : Measure Ω} {n : ℕ∞} {X : ℝ → Ω → ℝ}
    (hX : IsMSContDiff P n X) {Y : Ω → ℝ} (hY : MemLp Y 2 P) {k : ℕ} (hk : (k : ℕ∞) ≤ n)
    (t : ℝ) :
    iteratedDeriv k (fun s ↦ ∫ ω, X s ω * Y ω ∂P) t = ∫ ω, msDeriv P X k t ω * Y ω ∂P := by
  have heq : (fun s ↦ ∫ ω, X s ω * Y ω ∂P) = fun s ↦ ⟪hY.toLp Y, (hX.memLp s).toLp (X s)⟫_ℝ :=
    funext fun s ↦ by rw [inner_toLp_eq_integral_mul hY (hX.memLp s)]; simp_rw [mul_comm]
  rw [heq, hX.iteratedDeriv_inner_toLp (hY.toLp Y) hk t,
    inner_toLp_eq_integral_mul hY (memLp_msDeriv P X k t)]
  simp_rw [mul_comm]

/-- `ContDiff ℝ n` regularity of the expectation curve `s ↦ ∫ ω, X s ω ∂P`. -/
theorem IsMSContDiff.contDiff_integral {P : Measure Ω} [IsFiniteMeasure P] {n : ℕ∞}
    {X : ℝ → Ω → ℝ} (hX : IsMSContDiff P n X) : ContDiff ℝ n (fun s ↦ ∫ ω, X s ω ∂P) := by
  simpa using hX.contDiff_integral_mul (memLp_const (1 : ℝ))

/-- `k`-th iterated derivative of `s ↦ ∫ ω, X s ω ∂P` for `k ≤ n`. -/
theorem IsMSContDiff.iteratedDeriv_integral {P : Measure Ω} [IsFiniteMeasure P] {n : ℕ∞}
    {X : ℝ → Ω → ℝ} (hX : IsMSContDiff P n X) {k : ℕ} (hk : (k : ℕ∞) ≤ n) (t : ℝ) :
    iteratedDeriv k (fun s ↦ ∫ ω, X s ω ∂P) t = ∫ ω, msDeriv P X k t ω ∂P := by
  simpa using hX.iteratedDeriv_integral_mul (memLp_const (1 : ℝ)) hk t

private lemma covariance_eq_inner_centered {P : Measure Ω} [IsProbabilityMeasure P]
    {Z' Y : Ω → ℝ} (hZ' : MemLp Z' 2 P) (hY : MemLp Y 2 P) :
    cov[Z', Y; P] =
      ⟪hY.toLp Y - (∫ ω, Y ω ∂P) • (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1),
        hZ'.toLp Z'⟫_ℝ := by
  have hsub : MemLp (fun ω ↦ Y ω - ∫ ω', Y ω' ∂P) 2 P := hY.sub (memLp_const _)
  have hlhs : cov[Z', Y; P] = ∫ ω, (Y ω - ∫ ω', Y ω' ∂P) * Z' ω ∂P := by
    rw [covariance_eq_sub hZ' hY]
    have h1 : Integrable (fun ω ↦ Y ω * Z' ω) P := hY.integrable_mul hZ'
    have h2 : Integrable (fun ω ↦ (∫ ω', Y ω' ∂P) * Z' ω) P :=
      (hZ'.integrable one_le_two).const_mul _
    simp_rw [sub_mul]; rw [integral_sub h1 h2, integral_const_mul]; simp_rw [mul_comm (Y _) (Z' _)]
    simp only [Pi.mul_apply]; ring
  have heq : hY.toLp Y - (∫ ω, Y ω ∂P) • (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1) =
      hsub.toLp (fun ω ↦ Y ω - ∫ ω', Y ω' ∂P) := by
    rw [← MemLp.toLp_const_smul, ← MemLp.toLp_sub]
    exact MemLp.toLp_congr _ hsub (.of_forall fun ω ↦ by simp)
  rw [hlhs, heq, inner_toLp_eq_integral_mul hsub hZ']

/-- `ContDiff ℝ n` regularity of `s ↦ cov[X s, Y; P]` on a probability space for `Y ∈ L²(P)`. -/
theorem IsMSContDiff.contDiff_covariance {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ∞}
    {X : ℝ → Ω → ℝ} (hX : IsMSContDiff P n X) {Y : Ω → ℝ} (hY : MemLp Y 2 P) :
    ContDiff ℝ n (fun s ↦ cov[X s, Y; P]) := by
  let yC : Lp ℝ 2 P := hY.toLp Y - (∫ ω, Y ω ∂P) • (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  have heq : (fun s ↦ cov[X s, Y; P]) = fun s ↦ ⟪yC, (hX.memLp s).toLp (X s)⟫_ℝ :=
    funext fun s ↦ covariance_eq_inner_centered (hX.memLp s) hY
  exact heq ▸ hX.contDiff_inner_toLp yC

/-- `k`-th iterated derivative of `s ↦ cov[X s, Y; P]` for `k ≤ n` on a probability space. -/
theorem IsMSContDiff.iteratedDeriv_covariance {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ∞}
    {X : ℝ → Ω → ℝ} (hX : IsMSContDiff P n X) {Y : Ω → ℝ} (hY : MemLp Y 2 P) {k : ℕ}
    (hk : (k : ℕ∞) ≤ n) (t : ℝ) :
    iteratedDeriv k (fun s ↦ cov[X s, Y; P]) t = cov[msDeriv P X k t, Y; P] := by
  let yC : Lp ℝ 2 P := hY.toLp Y - (∫ ω, Y ω ∂P) • (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  have heq : (fun s ↦ cov[X s, Y; P]) = fun s ↦ ⟪yC, (hX.memLp s).toLp (X s)⟫_ℝ :=
    funext fun s ↦ covariance_eq_inner_centered (hX.memLp s) hY
  rw [heq, hX.iteratedDeriv_inner_toLp yC hk t]
  exact (covariance_eq_inner_centered (memLp_msDeriv P X k t) hY).symm

end MomentDifferentiation

/-! ### 3. Weakly stationary real processes and covariance of derivatives -/

section WeaklyStationaryReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A real-valued stochastic process `Z : ℝ → Ω → ℝ` on `(Ω, P)` is **weakly stationary** with
mean `μ : ℝ` and covariance function `C : ℝ → ℝ` if every `Z t` belongs to `L²(P)`, has
expectation `μ`, and `cov[Z (t + τ), Z t; P] = C τ` for all `t, τ : ℝ`. -/
structure IsWeaklyStationaryReal (P : Measure Ω) (Z : ℝ → Ω → ℝ) (μ : ℝ) (C : ℝ → ℝ) : Prop where
  /-- Every time evaluation `Z t` belongs to `L²(P)`. -/
  memLp_two : ∀ t : ℝ, MemLp (Z t) 2 P
  /-- The expectation is time-invariant and equals `μ`. -/
  integral_eq : ∀ t : ℝ, ∫ ω, Z t ω ∂P = μ
  /-- The lag covariance depends only on the time increment `τ`. -/
  covariance_eq : ∀ t τ : ℝ, cov[Z (t + τ), Z t; P] = C τ

/-- Equivalence characterization of `ProbabilityTheory.IsWeaklyStationaryReal`. -/
theorem isWeaklyStationaryReal_iff {P : Measure Ω} {Z : ℝ → Ω → ℝ} {μ : ℝ} {C : ℝ → ℝ} :
    IsWeaklyStationaryReal P Z μ C ↔
      (∀ t : ℝ, MemLp (Z t) 2 P) ∧ (∀ t : ℝ, ∫ ω, Z t ω ∂P = μ) ∧
        (∀ t τ : ℝ, cov[Z (t + τ), Z t; P] = C τ) :=
  ⟨fun h ↦ ⟨h.memLp_two, h.integral_eq, h.covariance_eq⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

private lemma real_cov_eq_complex_integral {P : Measure Ω} {Z : ℝ → Ω → ℝ} {μ : ℝ}
    (hInt : ∀ t : ℝ, ∫ ω, Z t ω ∂P = μ) (t τ : ℝ) :
    ((cov[Z (t + τ), Z t; P] : ℝ) : ℂ) =
      ∫ ω, ((Z (t + τ) ω : ℂ) - (μ : ℂ)) * starRingEnd ℂ ((Z t ω : ℂ) - (μ : ℂ)) ∂P := by
  have heq : (fun ω ↦ ((Z (t + τ) ω : ℂ) - (μ : ℂ)) * starRingEnd ℂ ((Z t ω : ℂ) - (μ : ℂ))) =
      fun ω ↦ (((Z (t + τ) ω - ∫ ω', Z (t + τ) ω' ∂P) *
        (Z t ω - ∫ ω', Z t ω' ∂P) : ℝ) : ℂ) := by
    ext ω; rw [hInt (t + τ), hInt t]; push_cast; simp only [map_sub, Complex.conj_ofReal]
  rw [heq, integral_complex_ofReal]; rfl

/-- **Bridge between real and multivariate complex weak stationarity**:
`IsWeaklyStationaryReal P Z μ C` holds if and only if the complexified univariate field
`(_ : Unit) t ω ↦ (Z t ω : ℂ)` satisfies `IsWeaklyStationaryField`. -/
theorem isWeaklyStationaryReal_iff_isWeaklyStationaryField {P : Measure Ω} {Z : ℝ → Ω → ℝ}
    {μ : ℝ} {C : ℝ → ℝ} :
    IsWeaklyStationaryReal P Z μ C ↔
      IsWeaklyStationaryField P (fun (_ : Unit) t ω ↦ (Z t ω : ℂ))
        (fun _ ↦ (μ : ℂ)) (fun τ ↦ Matrix.of fun (_ _ : Unit) ↦ (C τ : ℂ)) := by
  rw [isWeaklyStationaryReal_iff, isWeaklyStationaryField_iff]
  constructor
  · rintro ⟨hmem, hint, hcov⟩
    refine ⟨fun _ t ↦ (hmem t).ofReal, fun _ t ↦ ?_, fun _ _ t τ ↦ ?_⟩
    · rw [integral_complex_ofReal, hint t]
    · rw [← real_cov_eq_complex_integral hint t τ, hcov t τ, Matrix.of_apply]
  · rintro ⟨hmem, hint, hcov⟩
    have hint_real : ∀ t : ℝ, ∫ ω, Z t ω ∂P = μ := fun t ↦ by
      have h := hint () t; rw [integral_complex_ofReal] at h; exact Complex.ofReal_injective h
    refine ⟨fun t ↦ ?_, hint_real, fun t τ ↦ ?_⟩
    · simpa [Function.comp_def] using Complex.reCLM.comp_memLp' (hmem () t)
    · have h := hcov () () t τ
      rw [← real_cov_eq_complex_integral hint_real t τ, Matrix.of_apply] at h
      exact Complex.ofReal_injective h

namespace IsWeaklyStationaryReal

variable {P : Measure Ω} {Z : ℝ → Ω → ℝ} {μ : ℝ} {C : ℝ → ℝ}

/-- Converting `IsWeaklyStationaryReal` into `IsWeaklyStationaryField`. -/
theorem toIsWeaklyStationaryField (hZ : IsWeaklyStationaryReal P Z μ C) :
    IsWeaklyStationaryField P (fun (_ : Unit) t ω ↦ (Z t ω : ℂ))
      (fun _ ↦ (μ : ℂ)) (fun τ ↦ Matrix.of fun (_ _ : Unit) ↦ (C τ : ℂ)) :=
  isWeaklyStationaryReal_iff_isWeaklyStationaryField.mp hZ

/-- Recovering `IsWeaklyStationaryReal` from a real-valued `IsWeaklyStationaryField`. -/
theorem of_isWeaklyStationaryField
    (hZ : IsWeaklyStationaryField P (fun (_ : Unit) t ω ↦ (Z t ω : ℂ))
      (fun _ ↦ (μ : ℂ)) (fun τ ↦ Matrix.of fun (_ _ : Unit) ↦ (C τ : ℂ))) :
    IsWeaklyStationaryReal P Z μ C :=
  isWeaklyStationaryReal_iff_isWeaklyStationaryField.mpr hZ

/-- Difference-lag covariance identity `cov[Z t, Z t'; P] = C (t - t')`. -/
theorem cov_sub (hZ : IsWeaklyStationaryReal P Z μ C) (t t' : ℝ) :
    cov[Z t, Z t'; P] = C (t - t') := by
  have h := hZ.covariance_eq t' (t - t'); rwa [add_sub_cancel] at h

/-- Even symmetry of the covariance function: `C (-τ) = C τ`. -/
theorem cov_neg (hZ : IsWeaklyStationaryReal P Z μ C) (τ : ℝ) : C (-τ) = C τ := by
  have h1 := hZ.cov_sub (-τ) 0; have h2 := hZ.cov_sub 0 (-τ)
  rw [sub_zero] at h1; rw [zero_sub, neg_neg] at h2; rw [← h1, ← h2, covariance_comm]

/-- Nonnegativity of lag-zero variance `0 ≤ C 0`. -/
theorem cov_zero_nonneg (hZ : IsWeaklyStationaryReal P Z μ C) : 0 ≤ C 0 := by
  have h := hZ.covariance_eq 0 0; rw [add_zero] at h
  rw [← h, covariance_self (hZ.memLp_two 0).aemeasurable]; exact variance_nonneg _ _

/-- Constant marginal variance `Var[Z t; P] = C 0`. -/
theorem variance_eval (hZ : IsWeaklyStationaryReal P Z μ C) (t : ℝ) : Var[Z t; P] = C 0 := by
  rw [← covariance_self (hZ.memLp_two t).aemeasurable, hZ.cov_sub t t, sub_self]

/-- **Cauchy–Schwarz bound** `|C τ| ≤ C 0` on any finite measure space. -/
theorem abs_cov_le [IsFiniteMeasure P] (hZ : IsWeaklyStationaryReal P Z μ C) (τ : ℝ) :
    |C τ| ≤ C 0 := by
  have h0 : MemLp (fun ω ↦ Z 0 ω - μ) 2 P := (hZ.memLp_two 0).sub (memLp_const μ)
  have hτ : MemLp (fun ω ↦ Z τ ω - μ) 2 P := (hZ.memLp_two τ).sub (memLp_const μ)
  have hcov_τ : C τ = cov[Z τ, Z 0; P] := by rw [hZ.cov_sub τ 0, sub_zero]
  have hdiag (u : ℝ) (hu : MemLp (fun ω ↦ Z u ω - μ) 2 P) :
      ‖hu.toLp (fun ω ↦ Z u ω - μ)‖ = √(C 0) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_toLp_eq_integral_sq hu]
    have hcv : C 0 = cov[Z u, Z u; P] := by rw [hZ.cov_sub u u, sub_self]
    rw [hcv]; simp only [covariance, hZ.integral_eq]; simp_rw [sq]
  have hcτ : C τ = ⟪hτ.toLp (fun ω ↦ Z τ ω - μ), h0.toLp (fun ω ↦ Z 0 ω - μ)⟫_ℝ := by
    rw [inner_toLp_eq_integral_mul hτ h0, hcov_τ]; simp only [covariance, hZ.integral_eq]
  rw [hcτ]
  have hcs := abs_real_inner_le_norm (hτ.toLp (fun ω ↦ Z τ ω - μ)) (h0.toLp (fun ω ↦ Z 0 ω - μ))
  rw [hdiag τ hτ, hdiag 0 h0, Real.mul_self_sqrt hZ.cov_zero_nonneg] at hcs
  exact hcs

/-- Second-moment formula for a centered (`μ = 0`) weakly stationary real process. -/
theorem integral_mul_eq_of_zero (hZ : IsWeaklyStationaryReal P Z 0 C) (t t' : ℝ) :
    ∫ ω, Z t ω * Z t' ω ∂P = C (t - t') := by
  simpa [covariance, hZ.integral_eq] using hZ.cov_sub t t'

/-- Positive-order (`k ≥ 1`) mean-square derivatives of a weakly stationary process have mean `0`
on any finite measure space. -/
theorem integral_msDeriv_eq_zero [IsFiniteMeasure P] (hZ : IsWeaklyStationaryReal P Z μ C)
    {n : ℕ∞} (hDiff : IsMSContDiff P n Z) {k : ℕ} (hk1 : 1 ≤ k) (hkn : (k : ℕ∞) ≤ n)
    (t : ℝ) : ∫ ω, msDeriv P Z k t ω ∂P = 0 := by
  rw [← hDiff.iteratedDeriv_integral hkn t]
  have hconst : (fun s ↦ ∫ ω, Z s ω ∂P) = fun _ ↦ μ := funext hZ.integral_eq
  rw [hconst, iteratedDeriv_const]; simp [show k ≠ 0 by omega]

/-- First-argument derivative covariance formula `cov[msDeriv P Z k t, Z t'; P] =
iteratedDeriv k C (t - t')`. -/
theorem covariance_msDeriv_zero_right [IsProbabilityMeasure P]
    (hZ : IsWeaklyStationaryReal P Z μ C) {n : ℕ∞} (hDiff : IsMSContDiff P n Z)
    {k : ℕ} (hk : (k : ℕ∞) ≤ n) (t t' : ℝ) :
    cov[msDeriv P Z k t, Z t'; P] = iteratedDeriv k C (t - t') := by
  rw [← hDiff.iteratedDeriv_covariance (hZ.memLp_two t') hk t]
  have hcov : (fun s ↦ cov[Z s, Z t'; P]) = fun s ↦ C (s - t') := funext fun s ↦ hZ.cov_sub s t'
  rw [hcov, iteratedDeriv_comp_sub_const]

/-- **Higher-order derivative covariance theorem**: if `Z` is weakly stationary with covariance `C`
and `C^n` in mean square on a probability space, then for all `k, l : ℕ` with `max k l ≤ n` and
all `t, t' : ℝ`,
`cov[msDeriv P Z k t, msDeriv P Z l t'; P] = (-1) ^ l * iteratedDeriv (k + l) C (t - t')`. -/
theorem covariance_msDeriv_eq [IsProbabilityMeasure P] (hZ : IsWeaklyStationaryReal P Z μ C)
    {n : ℕ∞} (hDiff : IsMSContDiff P n Z) {k l : ℕ} (hkl : (max k l : ℕ∞) ≤ n) (t t' : ℝ) :
    cov[msDeriv P Z k t, msDeriv P Z l t'; P] =
      (-1 : ℝ) ^ l * iteratedDeriv (k + l) C (t - t') := by
  have hk : (k : ℕ∞) ≤ n := le_trans (Nat.cast_le.mpr (le_max_left k l)) hkl
  have hl : (l : ℕ∞) ≤ n := le_trans (Nat.cast_le.mpr (le_max_right k l)) hkl
  rw [covariance_comm, ← hDiff.iteratedDeriv_covariance (memLp_msDeriv P Z k t) hl t']
  have hfun : (fun s ↦ cov[Z s, msDeriv P Z k t; P]) = fun s ↦ (iteratedDeriv k C) (t - s) :=
    funext fun s ↦ by rw [covariance_comm, hZ.covariance_msDeriv_zero_right hDiff hk t s]
  rw [hfun, iteratedDeriv_comp_const_sub]; dsimp only; rw [smul_eq_mul]
  congr 1; simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply, add_comm l k]

/-- **Higher-order derivative second-moment formula**: under the hypotheses of
`covariance_msDeriv_eq`, whenever `μ = 0` or `1 ≤ k + l`,
`∫ ω, msDeriv P Z k t ω * msDeriv P Z l t' ω ∂P = (-1) ^ l * iteratedDeriv (k + l) C (t - t')`. -/
theorem integral_msDeriv_mul_msDeriv_eq [IsProbabilityMeasure P]
    (hZ : IsWeaklyStationaryReal P Z μ C) {n : ℕ∞} (hDiff : IsMSContDiff P n Z)
    {k l : ℕ} (hkl : (max k l : ℕ∞) ≤ n) (hzero : μ = 0 ∨ 1 ≤ k + l) (t t' : ℝ) :
    ∫ ω, msDeriv P Z k t ω * msDeriv P Z l t' ω ∂P =
      (-1 : ℝ) ^ l * iteratedDeriv (k + l) C (t - t') := by
  have hk : (k : ℕ∞) ≤ n := le_trans (Nat.cast_le.mpr (le_max_left k l)) hkl
  have hl : (l : ℕ∞) ≤ n := le_trans (Nat.cast_le.mpr (le_max_right k l)) hkl
  rw [← hZ.covariance_msDeriv_eq hDiff hkl t t',
    covariance_eq_sub (memLp_msDeriv P Z k t) (memLp_msDeriv P Z l t')]
  have hprod : (∫ ω, msDeriv P Z k t ω ∂P) * (∫ ω, msDeriv P Z l t' ω ∂P) = 0 := by
    rcases hzero with rfl | hkl_pos
    · have hk0 : ∫ ω, msDeriv P Z k t ω ∂P = 0 := by
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · rw [integral_congr_ae (hDiff.msDeriv_zero_ae_eq t), hZ.integral_eq t]
        · exact hZ.integral_msDeriv_eq_zero hDiff hkpos hk t
      rw [hk0, zero_mul]
    · rcases (by omega : 1 ≤ k ∨ 1 ≤ l) with hk1 | hl1
      · rw [hZ.integral_msDeriv_eq_zero hDiff hk1 hk t, zero_mul]
      · rw [hZ.integral_msDeriv_eq_zero hDiff hl1 hl t', mul_zero]
  change ∫ ω, msDeriv P Z k t ω * msDeriv P Z l t' ω ∂P =
    ∫ ω, (msDeriv P Z k t * msDeriv P Z l t') ω ∂P -
      (∫ ω, msDeriv P Z k t ω ∂P) * (∫ ω, msDeriv P Z l t' ω ∂P)
  rw [hprod, sub_zero]; rfl

end IsWeaklyStationaryReal

end WeaklyStationaryReal

/-! ### 4. Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- Real-valued fair Rademacher sign on `Bool`: `+1` on `true` and `-1` on `false`. -/
def rademacherSignReal (b : Bool) : ℝ := if b then 1 else -1

/-- Definitional expansion of `ProbabilityTheory.rademacherSignReal`. -/
theorem rademacherSignReal_def :
    rademacherSignReal = fun b : Bool ↦ if b then (1 : ℝ) else -1 := rfl

/-- Evaluation of `rademacherSignReal` at `true`. -/
@[simp] theorem rademacherSignReal_true : rademacherSignReal true = 1 := rfl

/-- Evaluation of `rademacherSignReal` at `false`. -/
@[simp] theorem rademacherSignReal_false : rademacherSignReal false = -1 := rfl

/-- Squaring `rademacherSignReal` gives `1`. -/
@[simp] theorem rademacherSignReal_sq (b : Bool) : rademacherSignReal b ^ 2 = 1 := by
  cases b <;> norm_num

private lemma uniformOn_univ_bool_prod_real_singleton (p : Bool × Bool) :
    (uniformOn (Set.univ : Set (Bool × Bool))).real {p} = 1 / 4 := by
  rw [Measure.real, ← Finset.coe_univ, ← Finset.coe_singleton, uniformOn_apply_finset]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_bool]; norm_num

/-- **Bivariate fair Rademacher harmonic oscillator** at angular frequency `ω₀ : ℝ` on
`Bool × Bool`: `Z t (b₁, b₂) = rademacherSignReal b₁ * cos (ω₀ * t) +
rademacherSignReal b₂ * sin (ω₀ * t)`. -/
noncomputable def rademacherHarmonicOscillator (ω₀ : ℝ) (t : ℝ) (p : Bool × Bool) : ℝ :=
  rademacherSignReal p.1 * Real.cos (ω₀ * t) + rademacherSignReal p.2 * Real.sin (ω₀ * t)

/-- Definitional expansion of `ProbabilityTheory.rademacherHarmonicOscillator`. -/
theorem rademacherHarmonicOscillator_def (ω₀ : ℝ) :
    rademacherHarmonicOscillator ω₀ = fun t p ↦
      rademacherSignReal p.1 * Real.cos (ω₀ * t) + rademacherSignReal p.2 * Real.sin (ω₀ * t) := rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.rademacherHarmonicOscillator`. -/
@[grind =]
theorem rademacherHarmonicOscillator_apply (ω₀ t : ℝ) (p : Bool × Bool) :
    rademacherHarmonicOscillator ω₀ t p =
      rademacherSignReal p.1 * Real.cos (ω₀ * t) + rademacherSignReal p.2 * Real.sin (ω₀ * t) := rfl

private lemma integral_uniformOn_bool_prod (f : Bool × Bool → ℝ) :
    ∫ p : Bool × Bool, f p ∂uniformOn Set.univ =
      (1 / 4 : ℝ) * (f (true, true) + f (true, false) + f (false, true) + f (false, false)) := by
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Bool × Bool))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, uniformOn_univ_bool_prod_real_singleton, smul_eq_mul]; ring

/-- **Positive `[Nontrivial]` witness (weak stationarity)**: under `uniformOn Set.univ` on
`Bool × Bool`, `rademacherHarmonicOscillator ω₀` is weakly stationary with mean `0` and
covariance `C τ = Real.cos (ω₀ * τ)`. -/
theorem isWeaklyStationaryReal_rademacherHarmonicOscillator (ω₀ : ℝ) :
    IsWeaklyStationaryReal (uniformOn (Set.univ : Set (Bool × Bool)))
      (rademacherHarmonicOscillator ω₀) 0 (fun τ ↦ Real.cos (ω₀ * τ)) where
  memLp_two t := by
    have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Bool × Bool))) :=
      isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    exact MemLp.of_bound (Measurable.aestronglyMeasurable (measurable_of_finite _)) 2
      (.of_forall fun p ↦ by
        rw [rademacherHarmonicOscillator_apply]
        have h1 : |rademacherSignReal p.1| = 1 := by cases p.1 <;> norm_num
        have h2 : |rademacherSignReal p.2| = 1 := by cases p.2 <;> norm_num
        calc ‖rademacherSignReal p.1 * Real.cos (ω₀ * t) +
              rademacherSignReal p.2 * Real.sin (ω₀ * t)‖
            ≤ ‖rademacherSignReal p.1 * Real.cos (ω₀ * t)‖ +
              ‖rademacherSignReal p.2 * Real.sin (ω₀ * t)‖ := norm_add_le _ _
          _ ≤ 1 * 1 + 1 * 1 := by
              simp only [Real.norm_eq_abs, abs_mul, h1, h2, one_mul]
              exact add_le_add (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
          _ = 2 := by norm_num)
  integral_eq t := by
    rw [integral_uniformOn_bool_prod]
    simp only [rademacherHarmonicOscillator_apply, rademacherSignReal_true,
      rademacherSignReal_false]; ring
  covariance_eq t τ := by
    simp only [covariance]
    have hm (s : ℝ) : ∫ p : Bool × Bool, rademacherHarmonicOscillator ω₀ s p
        ∂uniformOn Set.univ = 0 := by
      rw [integral_uniformOn_bool_prod]; simp [rademacherHarmonicOscillator_apply]; ring
    rw [hm (t + τ), hm t]; simp only [sub_zero]; rw [integral_uniformOn_bool_prod]
    simp only [rademacherHarmonicOscillator_apply, rademacherSignReal_true,
      rademacherSignReal_false]
    have hcos : Real.cos (ω₀ * (t + τ)) * Real.cos (ω₀ * t) +
        Real.sin (ω₀ * (t + τ)) * Real.sin (ω₀ * t) = Real.cos (ω₀ * τ) := by
      rw [← Real.cos_sub]; congr 1; ring
    linarith

/-- **Positive `[Nontrivial]` witness (infinite mean-square smoothness)**:
`rademacherHarmonicOscillator ω₀` is `C^∞` (`IsMSContDiff P ⊤`) in `L²(Bool × Bool)`. -/
theorem isMSContDiff_rademacherHarmonicOscillator (ω₀ : ℝ) :
    IsMSContDiff (uniformOn (Set.univ : Set (Bool × Bool))) ⊤
      (rademacherHarmonicOscillator ω₀) := by
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Bool × Bool))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have he1_mem : MemLp (fun p : Bool × Bool ↦ rademacherSignReal p.1) 2
      (uniformOn (Set.univ : Set (Bool × Bool))) :=
    MemLp.of_bound (Measurable.aestronglyMeasurable (measurable_of_finite _)) 1
      (.of_forall fun p ↦ by cases p.1 <;> simp)
  have he2_mem : MemLp (fun p : Bool × Bool ↦ rademacherSignReal p.2) 2
      (uniformOn (Set.univ : Set (Bool × Bool))) :=
    MemLp.of_bound (Measurable.aestronglyMeasurable (measurable_of_finite _)) 1
      (.of_forall fun p ↦ by cases p.2 <;> simp)
  let e1 : Lp ℝ 2 (uniformOn (Set.univ : Set (Bool × Bool))) := he1_mem.toLp _
  let e2 : Lp ℝ 2 (uniformOn (Set.univ : Set (Bool × Bool))) := he2_mem.toLp _
  have hcos : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ Real.cos (ω₀ * t)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hsin : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ Real.sin (ω₀ * t)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hcd : ContDiff ℝ (⊤ : ℕ∞)
      (fun t : ℝ ↦ Real.cos (ω₀ * t) • e1 + Real.sin (ω₀ * t) • e2) :=
    (hcos.smul (contDiff_const (c := e1))).add (hsin.smul (contDiff_const (c := e2)))
  refine ⟨_, hcd, fun t ↦ ?_⟩
  filter_upwards [Lp.coeFn_add (Real.cos (ω₀ * t) • e1) (Real.sin (ω₀ * t) • e2),
    Lp.coeFn_smul (Real.cos (ω₀ * t)) e1, Lp.coeFn_smul (Real.sin (ω₀ * t)) e2,
    he1_mem.coeFn_toLp, he2_mem.coeFn_toLp] with p hadd hsm1 hsm2 hp1 hp2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsm1 hsm2
  rw [hadd, hsm1, hsm2, hp1, hp2, rademacherHarmonicOscillator_apply, mul_comm (Real.cos _),
    mul_comm (Real.sin _)]

/-- Explicit `k = 1, l = 1` derivative covariance for the Rademacher harmonic oscillator:
`cov[msDeriv P Z 1 t, msDeriv P Z 1 t'; P] = ω₀ ^ 2 * Real.cos (ω₀ * (t - t'))`. -/
theorem covariance_msDeriv_one_rademacherHarmonicOscillator (ω₀ t t' : ℝ) :
    cov[msDeriv (uniformOn (Set.univ : Set (Bool × Bool))) (rademacherHarmonicOscillator ω₀) 1 t,
      msDeriv (uniformOn (Set.univ : Set (Bool × Bool))) (rademacherHarmonicOscillator ω₀) 1 t';
      uniformOn (Set.univ : Set (Bool × Bool))] = ω₀ ^ 2 * Real.cos (ω₀ * (t - t')) := by
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Bool × Bool))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hstat := isWeaklyStationaryReal_rademacherHarmonicOscillator ω₀
  have hcd := isMSContDiff_rademacherHarmonicOscillator ω₀
  rw [hstat.covariance_msDeriv_eq hcd (k := 1) (l := 1) le_top t t']
  have hd1 : deriv (fun τ : ℝ ↦ Real.cos (ω₀ * τ)) = fun τ ↦ -(Real.sin (ω₀ * τ) * ω₀) :=
    funext fun τ ↦ by simpa using (((hasDerivAt_id τ).const_mul ω₀).cos).deriv
  have hd2 : deriv (fun τ : ℝ ↦ -(Real.sin (ω₀ * τ) * ω₀)) =
      fun τ ↦ -(Real.cos (ω₀ * τ) * ω₀ * ω₀) := funext fun τ ↦ by
    simpa [mul_assoc] using ((((hasDerivAt_id τ).const_mul ω₀).sin).mul_const ω₀).neg.deriv
  rw [show (1 + 1 : ℕ) = 2 by rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2]
  dsimp only; ring

/-- **Joint non-vacuity witness**: there exists a `[Nontrivial]` probability space `(Ω, P)`
carrying a centered weakly stationary, `C^∞` mean-square smooth process `Z` with
`C τ = Real.cos τ` and derivative variance `cov[msDeriv P Z 1 0, msDeriv P Z 1 0; P] = 1`. -/
theorem exists_nontrivial_isWeaklyStationaryReal_isMSContDiff :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (Z : ℝ → Ω → ℝ) (C : ℝ → ℝ),
      IsWeaklyStationaryReal P Z 0 C ∧ IsMSContDiff P ⊤ Z ∧ C 0 = 1 ∧
        cov[msDeriv P Z 1 0, msDeriv P Z 1 0; P] = 1 := by
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Bool × Bool))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  refine ⟨Bool × Bool, inferInstance, inferInstance, uniformOn Set.univ, inferInstance,
    rademacherHarmonicOscillator 1, fun τ ↦ Real.cos (1 * τ),
    isWeaklyStationaryReal_rademacherHarmonicOscillator 1,
    isMSContDiff_rademacherHarmonicOscillator 1, by simp, ?_⟩
  simpa using covariance_msDeriv_one_rademacherHarmonicOscillator 1 0 0

/-- **Negative `[Nontrivial]` witness (general pre-Brownian motion)**: any pre-Brownian process
`B : ℝ≥0 → Ω → ℝ` under `P` fails mean-square differentiability at every `t ≥ 0`. -/
theorem IsPreBrownianReal.not_hasMSDeriv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {t : ℝ} (ht : 0 ≤ t) :
    ¬ HasMSDeriv P (fun s ω ↦ B s.toNNReal ω) t := by
  rintro ⟨X', hX'⟩
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  let f : ℝ → Lp ℝ 2 P := fun s ↦
    (hB.isGaussianProcess.hasGaussianLaw_eval s.toNNReal).memLp_two.toLp (fun ω ↦ B s.toNNReal ω)
  have hf_ae : ∀ s : ℝ, (f s : Ω → ℝ) =ᵐ[P] fun ω ↦ B s.toNNReal ω := fun s ↦
    (hB.isGaussianProcess.hasGaussianLaw_eval s.toNNReal).memLp_two.coeFn_toLp
  have hderiv : HasDerivAt f (hX'.memLp_deriv.toLp X') t :=
    (hasMSDerivAt_iff_hasDerivAt_of_eventuallyEq (.of_forall hf_ae) hX'.memLp_deriv).mp hX'
  have htend_norm : Tendsto (fun s : ℝ ↦ ‖slope f t s - hX'.memLp_deriv.toLp X'‖) (𝓝[≠] t) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp
      (tendsto_sub_nhds_zero_iff.mpr (hasDerivAt_iff_tendsto_slope.mp hderiv))
  have hev : ∀ᶠ s in 𝓝[>] t, ‖slope f t s - hX'.memLp_deriv.toLp X'‖ < 1 :=
    (htend_norm.mono_left (nhdsGT_le_nhdsNE t)).eventually (gt_mem_nhds zero_lt_one)
  let M : ℝ := (‖hX'.memLp_deriv.toLp X'‖ + 1) ^ 2 + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨s, hs_lt, hts, hs_lt_add⟩ :=
    (hev.and (Ioo_mem_nhdsGT (lt_add_of_pos_right t (inv_pos.mpr hM_pos)))).exists
  have hslope_lt : ‖slope f t s‖ < ‖hX'.memLp_deriv.toLp X'‖ + 1 := by
    have htri := norm_add_le (slope f t s - hX'.memLp_deriv.toLp X') (hX'.memLp_deriv.toLp X')
    rw [sub_add_cancel] at htri; linarith
  have hslope_sq_lt : ‖slope f t s‖ ^ 2 < M := by
    have h1 := pow_lt_pow_left₀ hslope_lt (norm_nonneg _) two_ne_zero; linarith
  have hdiff_mem : MemLp (fun ω ↦ B s.toNNReal ω - B t.toNNReal ω) 2 P :=
    (hB.isGaussianProcess.hasGaussianLaw_eval s.toNNReal).memLp_two.sub
      (hB.isGaussianProcess.hasGaussianLaw_eval t.toNNReal).memLp_two
  have hslope_mem : MemLp (fun ω ↦ (B s.toNNReal ω - B t.toNNReal ω) / (s - t)) 2 P := by
    have hq : (fun ω ↦ (B s.toNNReal ω - B t.toNNReal ω) / (s - t)) =
        (s - t)⁻¹ • (fun ω ↦ B s.toNNReal ω - B t.toNNReal ω) := by
      ext ω; simp [div_eq_inv_mul]
    exact hq ▸ hdiff_mem.const_smul (s - t)⁻¹
  have hslope_eq : slope f t s = hslope_mem.toLp _ := by
    rw [slope_def_module]; refine Lp.ext ?_
    filter_upwards [Lp.coeFn_smul (s - t)⁻¹ (f s - f t), Lp.coeFn_sub (f s) (f t),
      hf_ae s, hf_ae t, hslope_mem.coeFn_toLp] with ω h1 h2 h3 h4 h5
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h1 h2
    rw [h1, h2, h3, h4, h5, div_eq_inv_mul]
  have hmean_sub : ∫ ω, (B s.toNNReal ω - B t.toNNReal ω) ∂P = 0 := by
    rw [integral_sub (hB.integrable_eval s.toNNReal) (hB.integrable_eval t.toNNReal),
      hB.integral_eval, hB.integral_eval, sub_self]
  have hvar_sub : Var[fun ω ↦ B s.toNNReal ω - B t.toNNReal ω; P] = s - t := by
    change Var[B s.toNNReal - B t.toNNReal; P] = s - t
    rw [variance_sub (hB.isGaussianProcess.hasGaussianLaw_eval s.toNNReal).memLp_two
        (hB.isGaussianProcess.hasGaussianLaw_eval t.toNNReal).memLp_two,
      ← covariance_self (hB.aemeasurable s.toNNReal),
      ← covariance_self (hB.aemeasurable t.toNNReal),
      hB.covariance_eval, hB.covariance_eval, hB.covariance_eval, min_self, min_self,
      min_eq_right (Real.toNNReal_le_toNNReal hts.le),
      Real.coe_toNNReal s (ht.trans hts.le), Real.coe_toNNReal t ht]
    ring
  have hint_sq_sub : ∫ ω, (B s.toNNReal ω - B t.toNNReal ω) ^ 2 ∂P = s - t := by
    have hv := variance_eq_sub hdiff_mem
    simp only [Pi.pow_apply, hmean_sub, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero] at hv
    rw [← hv, hvar_sub]
  have hnorm_sq_eq : ‖slope f t s‖ ^ 2 = (s - t)⁻¹ := by
    rw [hslope_eq, norm_sq_toLp_eq_integral_sq hslope_mem]
    simp_rw [div_eq_mul_inv, mul_pow, mul_comm _ ((s - t)⁻¹ ^ 2), integral_const_mul, hint_sq_sub]
    have hpos : s - t ≠ 0 := sub_ne_zero.mpr hts.ne'
    field_simp [hpos]
  have hM_lt : M < (s - t)⁻¹ := by rw [lt_inv_comm₀ hM_pos (sub_pos.mpr hts)]; linarith
  linarith [hnorm_sq_eq, hslope_sq_lt, hM_lt]

/-- **Negative `[Nontrivial]` witness (canonical coordinate pre-Brownian motion)**:
under `BrownianReal.canonicalLaw` on `ℝ≥0 → ℝ`, the coordinate process `s ↦ (ω ↦ ω s.toNNReal)`
is not mean-square differentiable at any `t > 0`. -/
theorem not_hasMSDeriv_brownianCanonicalLaw {t : ℝ} (ht : 0 < t) :
    ¬ HasMSDeriv BrownianReal.canonicalLaw (fun s (ω : ℝ≥0 → ℝ) ↦ ω s.toNNReal) t :=
  BrownianReal.isPreBrownianReal_eval.not_hasMSDeriv ht.le

end Witnesses

end ProbabilityTheory
