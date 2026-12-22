module

public import PaperLib.Probability.CentralLimitTheorem.CharFunApproximation
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance

/-!
# Convergence of Finite-Dimensional Distributions, Cramér–Wold Device, and Centered White Noise

This module develops finite-dimensional distribution convergence for random fields across
varying probability spaces on canonical `Mathlib` and `PaperLib` carriers under standard
Lean axioms:

1. **Finite-dimensional distribution convergence (`ProbabilityTheory.TendstoInFiniteDimDist`)**:
   convergence in distribution of all finite marginals `(X i (p 0), ..., X i (p (k - 1)))` to
   `(Z (p 0), ..., Z (p (k - 1)))` along a filter `l`, together with single-point marginals,
   domain restriction, continuous mapping, and constant-process convergence.
2. **Cramér–Wold device (`ProbabilityTheory.tendstoInDistribution_pi_iff_forall_linear_sum`,
   `ProbabilityTheory.tendstoInFiniteDimDist_iff_forall_linear_sum`)**:
   along any countably generated filter `l`, convergence in distribution on `Fin k → ℝ` (and
   hence convergence in finite-dimensional distributions for real random fields) is equivalent
   to one-dimensional convergence in distribution of all finite real linear combinations
   `∑ j, c j * X i (p j) ω`.
3. **Centered Gaussian processes (`ProbabilityTheory.IsCenteredGaussianProcess`)**:
   mean-zero real Gaussian processes, characteristic-function determination by the covariance
   function, equality of finite-dimensional laws
   (`ProbabilityTheory.map_fin_eq_of_isCenteredGaussianProcess_cov_eq`), and constant-filter
   `TendstoInFiniteDimDist` uniqueness.
4. **Canonical infinite-product white noise (`ProbabilityTheory.whiteNoiseMeasure`,
   `ProbabilityTheory.whiteNoiseProcess`)**:
   explicit realization on `S → ℝ` via `Measure.infinitePi (fun _ : S ↦ gaussianReal 0 1)` as
   a centered Gaussian process with orthogonal covariance `if s = t then 1 else 0`, together
   with `Bool`-indexed and `Unit`-indexed witnesses.

## Main declarations

* `ProbabilityTheory.TendstoInFiniteDimDist`, `ProbabilityTheory.tendstoInFiniteDimDist_def`,
  `ProbabilityTheory.tendstoInFiniteDimDist_iff`,
  `ProbabilityTheory.TendstoInFiniteDimDist.marginal`,
  `ProbabilityTheory.TendstoInFiniteDimDist.restrict_domain`,
  `ProbabilityTheory.TendstoInFiniteDimDist.continuous_comp`,
  `ProbabilityTheory.tendstoInFiniteDimDist_const`: finite-dimensional distribution convergence.
* `ProbabilityTheory.tendstoInDistribution_pi_iff_forall_linear_sum`,
  `ProbabilityTheory.tendstoInFiniteDimDist_iff_forall_linear_sum`: Cramér–Wold device for
  `Fin k → ℝ` tuples and real random fields.
* `ProbabilityTheory.IsCenteredGaussianProcess`,
  `ProbabilityTheory.isCenteredGaussianProcess_def`,
  `ProbabilityTheory.isCenteredGaussianProcess_iff`,
  `ProbabilityTheory.IsCenteredGaussianProcess.of_integral_eq_zero`,
  `ProbabilityTheory.IsCenteredGaussianProcess.isGaussianProcess`,
  `ProbabilityTheory.IsCenteredGaussianProcess.isProbabilityMeasure`,
  `ProbabilityTheory.IsCenteredGaussianProcess.hasGaussianLaw_eval`,
  `ProbabilityTheory.IsCenteredGaussianProcess.memLp_two`,
  `ProbabilityTheory.IsCenteredGaussianProcess.integrable`,
  `ProbabilityTheory.IsCenteredGaussianProcess.integral_eq_zero`,
  `ProbabilityTheory.IsCenteredGaussianProcess.covariance_eq_integral_mul`,
  `ProbabilityTheory.map_fin_eq_of_isCenteredGaussianProcess_cov_eq`,
  `ProbabilityTheory.tendstoInFiniteDimDist_const_of_isCenteredGaussianProcess_cov_eq`:
  centered Gaussian process API and finite-dimensional uniqueness.
* `ProbabilityTheory.whiteNoiseMeasure`, `ProbabilityTheory.whiteNoiseMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_whiteNoiseMeasure`,
  `ProbabilityTheory.whiteNoiseProcess`, `ProbabilityTheory.whiteNoiseProcess_def`,
  `ProbabilityTheory.whiteNoiseProcess_apply`,
  `ProbabilityTheory.map_eval_whiteNoiseMeasure`, `ProbabilityTheory.hasLaw_whiteNoiseProcess`,
  `ProbabilityTheory.isGaussianProcess_whiteNoise`,
  `ProbabilityTheory.integral_whiteNoiseProcess`,
  `ProbabilityTheory.isCenteredGaussianProcess_whiteNoise`,
  `ProbabilityTheory.iIndepFun_whiteNoise`,
  `ProbabilityTheory.integral_mul_whiteNoise`, `ProbabilityTheory.covariance_whiteNoise`,
  `ProbabilityTheory.exists_tendstoInFiniteDimDist_witness`,
  `ProbabilityTheory.exists_whiteNoise_unit_witness`: canonical white noise and witnesses.

## References

* Amin Radbord, Italo Atzeni, Antti Tölli, *Enhanced Uplink Data Detection for Massive MIMO with
  1-Bit ADCs: Analysis and Joint Detection*, arXiv:2312.04183 (2023) (source licensed under CC
  BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Finite-Dimensional Distribution Convergence -/

section FiniteDimDist

/-- Convergence in finite-dimensional distributions of a family of random fields
`X i : S → Ω i → E` to a limit random field `Z : S → Ω₀ → E` along a filter `l`: every finite
tuple of evaluations `(X i (p 0), ..., X i (p (k - 1)))` converges in distribution to
`(Z (p 0), ..., Z (p (k - 1)))`. -/
def TendstoInFiniteDimDist {ι Ω₀ S E : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] [MeasurableSpace Ω₀]
    [TopologicalSpace E] [MeasurableSpace E] [SecondCountableTopology E]
    [OpensMeasurableSpace E]
    (X : (i : ι) → S → Ω i → E) (l : Filter ι) (Z : S → Ω₀ → E)
    (P : (i : ι) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    (P' : Measure Ω₀) [IsProbabilityMeasure P'] : Prop :=
  ∀ (k : ℕ) (p : Fin k → S),
    TendstoInDistribution (fun i ω j ↦ X i (p j) ω) l (fun ω j ↦ Z (p j) ω) P P'

/-- Definitional unfolding of `ProbabilityTheory.TendstoInFiniteDimDist`. -/
theorem tendstoInFiniteDimDist_def {ι Ω₀ S E : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] [MeasurableSpace Ω₀]
    [TopologicalSpace E] [MeasurableSpace E] [SecondCountableTopology E]
    [OpensMeasurableSpace E]
    (X : (i : ι) → S → Ω i → E) (l : Filter ι) (Z : S → Ω₀ → E)
    (P : (i : ι) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    (P' : Measure Ω₀) [IsProbabilityMeasure P'] :
    TendstoInFiniteDimDist X l Z P P' =
      (∀ (k : ℕ) (p : Fin k → S),
        TendstoInDistribution (fun i ω j ↦ X i (p j) ω) l (fun ω j ↦ Z (p j) ω) P P') := by
  rfl

/-- Characterization of `ProbabilityTheory.TendstoInFiniteDimDist`. -/
@[simp]
theorem tendstoInFiniteDimDist_iff {ι Ω₀ S E : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] [MeasurableSpace Ω₀]
    [TopologicalSpace E] [MeasurableSpace E] [SecondCountableTopology E]
    [OpensMeasurableSpace E]
    (X : (i : ι) → S → Ω i → E) (l : Filter ι) (Z : S → Ω₀ → E)
    (P : (i : ι) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    (P' : Measure Ω₀) [IsProbabilityMeasure P'] :
    TendstoInFiniteDimDist X l Z P P' ↔
      ∀ (k : ℕ) (p : Fin k → S),
        TendstoInDistribution (fun i ω j ↦ X i (p j) ω) l (fun ω j ↦ Z (p j) ω) P P' := by
  rfl

/-- Finite-dimensional distribution convergence implies single-point marginal convergence in
distribution at every index `s : S`. -/
theorem TendstoInFiniteDimDist.marginal {ι Ω₀ S E : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] [MeasurableSpace Ω₀]
    [TopologicalSpace E] [MeasurableSpace E] [SecondCountableTopology E] [BorelSpace E]
    {X : (i : ι) → S → Ω i → E} {l : Filter ι} {Z : S → Ω₀ → E}
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {P' : Measure Ω₀} [IsProbabilityMeasure P']
    (h : TendstoInFiniteDimDist X l Z P P') (s : S) :
    TendstoInDistribution (fun i ω ↦ X i s ω) l (fun ω ↦ Z s ω) P P' :=
  (h 1 (fun _ ↦ s)).continuous_comp (continuous_apply (0 : Fin 1))

/-- Finite-dimensional distribution convergence is preserved under precomposition of the
parameter set by any map `f : S' → S`. -/
theorem TendstoInFiniteDimDist.restrict_domain {ι Ω₀ S S' E : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] [MeasurableSpace Ω₀]
    [TopologicalSpace E] [MeasurableSpace E] [SecondCountableTopology E]
    [OpensMeasurableSpace E]
    {X : (i : ι) → S → Ω i → E} {l : Filter ι} {Z : S → Ω₀ → E}
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {P' : Measure Ω₀} [IsProbabilityMeasure P']
    (h : TendstoInFiniteDimDist X l Z P P') (f : S' → S) :
    TendstoInFiniteDimDist (fun i s' ↦ X i (f s')) l (fun s' ↦ Z (f s')) P P' :=
  fun k p ↦ h k (f ∘ p)

/-- Continuous mapping theorem for finite-dimensional distribution convergence: postcomposing
random fields by a continuous map `g : E → F` preserves `TendstoInFiniteDimDist`. -/
theorem TendstoInFiniteDimDist.continuous_comp {ι Ω₀ S E F : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] [MeasurableSpace Ω₀]
    [TopologicalSpace E] [MeasurableSpace E] [SecondCountableTopology E]
    [OpensMeasurableSpace E]
    [TopologicalSpace F] [MeasurableSpace F] [SecondCountableTopology F] [BorelSpace F]
    {X : (i : ι) → S → Ω i → E} {l : Filter ι} {Z : S → Ω₀ → E}
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {P' : Measure Ω₀} [IsProbabilityMeasure P']
    {g : E → F} (hg : Continuous g) (h : TendstoInFiniteDimDist X l Z P P') :
    TendstoInFiniteDimDist (fun i s ω ↦ g (X i s ω)) l (fun s ω ↦ g (Z s ω)) P P' :=
  fun k p ↦ (h k p).continuous_comp (continuous_pi fun j ↦ hg.comp (continuous_apply j))

/-- A constant sequence of random fields `(fun _ ↦ Z)` converges in finite-dimensional
distributions to `Z` on the same probability space `(Ω₀, P')`. -/
theorem tendstoInFiniteDimDist_const {ι Ω₀ S E : Type*}
    [MeasurableSpace Ω₀] [TopologicalSpace E] [MeasurableSpace E]
    [SecondCountableTopology E] [OpensMeasurableSpace E]
    {Z : S → Ω₀ → E} {l : Filter ι} {P' : Measure Ω₀} [IsProbabilityMeasure P']
    (hZ : ∀ s : S, AEMeasurable (Z s) P') :
    TendstoInFiniteDimDist (fun _ ↦ Z) l Z (fun _ ↦ P') P' := by
  intro k p
  exact MeasureTheory.tendstoInDistribution_const (aemeasurable_pi_iff.mpr fun j ↦ hZ (p j))

end FiniteDimDist

/-! ### 2. Cramér–Wold Device -/

section CramerWold

/-- **Cramér–Wold device on `Fin k → ℝ`**: along any countably generated filter `l`, a family
of `k`-dimensional real random vectors `X i : Ω i → Fin k → ℝ` converges in distribution to `Z`
if and only if every linear combination `∑ j, c j * X i ω j` converges in distribution to
`∑ j, c j * Z ω j`. -/
theorem tendstoInDistribution_pi_iff_forall_linear_sum {ι Ω₀ : Type*} {Ω : ι → Type*}
    {k : ℕ} [∀ i, MeasurableSpace (Ω i)] [MeasurableSpace Ω₀]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {P' : Measure Ω₀} [IsProbabilityMeasure P']
    {l : Filter ι} [l.IsCountablyGenerated]
    {X : (i : ι) → Ω i → Fin k → ℝ} {Z : Ω₀ → Fin k → ℝ}
    (hX : ∀ i, AEMeasurable (X i) (P i)) (hZ : AEMeasurable Z P') :
    TendstoInDistribution X l Z P P' ↔
      ∀ c : Fin k → ℝ,
        TendstoInDistribution (fun i ω ↦ ∑ j : Fin k, c j * X i ω j) l
          (fun ω ↦ ∑ j : Fin k, c j * Z ω j) P P' := by
  constructor
  · intro h c
    have hc : Continuous (fun v : Fin k → ℝ ↦ ∑ j : Fin k, c j * v j) := by fun_prop
    simpa only [Function.comp_def] using h.continuous_comp hc
  · intro h
    let e : EuclideanSpace ℝ (Fin k) ≃L[ℝ] (Fin k → ℝ) :=
      PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)
    have hX_e : ∀ i, AEMeasurable (fun ω ↦ e.symm (X i ω)) (P i) := fun i ↦
      e.symm.continuous.measurable.comp_aemeasurable (hX i)
    have hZ_e : AEMeasurable (fun ω ↦ e.symm (Z ω)) P' :=
      e.symm.continuous.measurable.comp_aemeasurable hZ
    have he_tend :
        TendstoInDistribution (fun i ω ↦ e.symm (X i ω)) l (fun ω ↦ e.symm (Z ω)) P P' := by
      refine (MeasureTheory.tendstoInDistribution_iff_tendsto_charFun_filter hX_e hZ_e).mpr
        fun t ↦ ?_
      have hinner_X (i : ι) (ω : Ω i) :
          ⟪e.symm (X i ω), t⟫ = ∑ j : Fin k, t.ofLp j * X i ω j := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [e, PiLp.coe_symm_continuousLinearEquiv, RCLike.inner_apply, conj_trivial,
          mul_comm]
      have hinner_Z (ω : Ω₀) :
          ⟪e.symm (Z ω), t⟫ = ∑ j : Fin k, t.ofLp j * Z ω j := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [e, PiLp.coe_symm_continuousLinearEquiv, RCLike.inner_apply, conj_trivial,
          mul_comm]
      have hcf_X (i : ι) :
          charFun ((P i).map (fun ω ↦ e.symm (X i ω))) t =
            charFun ((P i).map (fun ω ↦ ∑ j : Fin k, t.ofLp j * X i ω j)) (1 : ℝ) := by
        rw [charFun_map_eq_charFun_map_inner_one (hX_e i) t]
        simp_rw [hinner_X i]
      have hcf_Z :
          charFun (P'.map (fun ω ↦ e.symm (Z ω))) t =
            charFun (P'.map (fun ω ↦ ∑ j : Fin k, t.ofLp j * Z ω j)) (1 : ℝ) := by
        rw [charFun_map_eq_charFun_map_inner_one hZ_e t]
        simp_rw [hinner_Z]
      simp_rw [hcf_X, hcf_Z]
      exact (h t.ofLp).tendsto_charFun_filter (1 : ℝ)
    simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using
      he_tend.continuous_comp e.continuous

/-- **Cramér–Wold device for finite-dimensional distributions**: along any countably generated
filter `l`, a family of real random fields `X i : S → Ω i → ℝ` converges in finite-dimensional
distributions to `Z : S → Ω₀ → ℝ` if and only if every finite linear combination
`∑ j, c j * X i (p j) ω` converges in distribution to `∑ j, c j * Z (p j) ω`. -/
theorem tendstoInFiniteDimDist_iff_forall_linear_sum {ι Ω₀ S : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] [MeasurableSpace Ω₀]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {P' : Measure Ω₀} [IsProbabilityMeasure P']
    {l : Filter ι} [l.IsCountablyGenerated]
    {X : (i : ι) → S → Ω i → ℝ} {Z : S → Ω₀ → ℝ}
    (hX : ∀ i s, AEMeasurable (X i s) (P i)) (hZ : ∀ s, AEMeasurable (Z s) P') :
    TendstoInFiniteDimDist X l Z P P' ↔
      ∀ (k : ℕ) (p : Fin k → S) (c : Fin k → ℝ),
        TendstoInDistribution (fun i ω ↦ ∑ j : Fin k, c j * X i (p j) ω) l
          (fun ω ↦ ∑ j : Fin k, c j * Z (p j) ω) P P' := by
  constructor
  · intro h k p c
    exact (tendstoInDistribution_pi_iff_forall_linear_sum
      (fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ hX i (p j))
      (aemeasurable_pi_iff.mpr fun j ↦ hZ (p j))).1 (h k p) c
  · intro h k p
    exact (tendstoInDistribution_pi_iff_forall_linear_sum
      (fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ hX i (p j))
      (aemeasurable_pi_iff.mpr fun j ↦ hZ (p j))).2 (h k p)

end CramerWold

/-! ### 3. Centered Gaussian Processes and Finite-Dimensional Uniqueness -/

section CenteredGaussianProcess

/-- A real stochastic process `X : S → Ω → ℝ` under `P` is a centered Gaussian process if it
is a Gaussian process and every coordinate `X s` is integrable with mean `∫ ω, X s ω ∂P = 0`. -/
def IsCenteredGaussianProcess {S Ω : Type*} [MeasurableSpace Ω]
    (X : S → Ω → ℝ) (P : Measure Ω) : Prop :=
  IsGaussianProcess X P ∧ ∀ s : S, Integrable (X s) P ∧ ∫ ω, X s ω ∂P = 0

/-- Definitional unfolding of `ProbabilityTheory.IsCenteredGaussianProcess`. -/
theorem isCenteredGaussianProcess_def (S : Type*) {Ω : Type*} [MeasurableSpace Ω] :
    IsCenteredGaussianProcess (S := S) (Ω := Ω) = fun X P ↦
      IsGaussianProcess X P ∧ ∀ s : S, Integrable (X s) P ∧ ∫ ω, X s ω ∂P = 0 := by
  rfl

/-- Characterization of `ProbabilityTheory.IsCenteredGaussianProcess`. -/
@[simp]
theorem isCenteredGaussianProcess_iff {S Ω : Type*} [MeasurableSpace Ω]
    (X : S → Ω → ℝ) (P : Measure Ω) :
    IsCenteredGaussianProcess X P ↔
      IsGaussianProcess X P ∧ ∀ s : S, Integrable (X s) P ∧ ∫ ω, X s ω ∂P = 0 := by
  rfl

/-- Construct a centered Gaussian process from `IsGaussianProcess X P` and vanishing means
`∀ s, ∫ ω, X s ω ∂P = 0` (integrability follows automatically from Gaussianity). -/
theorem IsCenteredGaussianProcess.of_integral_eq_zero {S Ω : Type*} [MeasurableSpace Ω]
    {X : S → Ω → ℝ} {P : Measure Ω} (hX : IsGaussianProcess X P)
    (hmean : ∀ s : S, ∫ ω, X s ω ∂P = 0) :
    IsCenteredGaussianProcess X P :=
  ⟨hX, fun s ↦ ⟨(hX.hasGaussianLaw_eval s).integrable, hmean s⟩⟩

/-- Projection to `ProbabilityTheory.IsGaussianProcess`. -/
theorem IsCenteredGaussianProcess.isGaussianProcess {S Ω : Type*} [MeasurableSpace Ω]
    {X : S → Ω → ℝ} {P : Measure Ω} (hX : IsCenteredGaussianProcess X P) :
    IsGaussianProcess X P :=
  hX.1

/-- The ambient measure `P` of a centered Gaussian process is a probability measure. -/
theorem IsCenteredGaussianProcess.isProbabilityMeasure {S Ω : Type*} [MeasurableSpace Ω]
    {X : S → Ω → ℝ} {P : Measure Ω} (hX : IsCenteredGaussianProcess X P) :
    IsProbabilityMeasure P :=
  hX.1.isProbabilityMeasure

/-- Every coordinate `X s` of a centered Gaussian process has a Gaussian law. -/
theorem IsCenteredGaussianProcess.hasGaussianLaw_eval {S Ω : Type*} [MeasurableSpace Ω]
    {X : S → Ω → ℝ} {P : Measure Ω} (hX : IsCenteredGaussianProcess X P) (s : S) :
    HasGaussianLaw (X s) P :=
  hX.1.hasGaussianLaw_eval s

/-- Every coordinate `X s` of a centered Gaussian process belongs to `L²(P)`. -/
theorem IsCenteredGaussianProcess.memLp_two {S Ω : Type*} [MeasurableSpace Ω]
    {X : S → Ω → ℝ} {P : Measure Ω} (hX : IsCenteredGaussianProcess X P) (s : S) :
    MemLp (X s) 2 P :=
  (hX.hasGaussianLaw_eval s).memLp_two

/-- Every coordinate `X s` of a centered Gaussian process is integrable. -/
theorem IsCenteredGaussianProcess.integrable {S Ω : Type*} [MeasurableSpace Ω]
    {X : S → Ω → ℝ} {P : Measure Ω} (hX : IsCenteredGaussianProcess X P) (s : S) :
    Integrable (X s) P :=
  (hX.2 s).1

/-- Every coordinate `X s` of a centered Gaussian process has mean zero. -/
theorem IsCenteredGaussianProcess.integral_eq_zero {S Ω : Type*} [MeasurableSpace Ω]
    {X : S → Ω → ℝ} {P : Measure Ω} (hX : IsCenteredGaussianProcess X P) (s : S) :
    ∫ ω, X s ω ∂P = 0 :=
  (hX.2 s).2

/-- For a centered Gaussian process, the covariance `cov[X s, X t; P]` equals the product
moment `∫ ω, X s ω * X t ω ∂P`. -/
theorem IsCenteredGaussianProcess.covariance_eq_integral_mul {S Ω : Type*} [MeasurableSpace Ω]
    {X : S → Ω → ℝ} {P : Measure Ω} (hX : IsCenteredGaussianProcess X P) (s t : S) :
    cov[X s, X t; P] = ∫ ω, X s ω * X t ω ∂P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rw [covariance_eq_sub (hX.memLp_two s) (hX.memLp_two t)]
  change (∫ ω, X s ω * X t ω ∂P) - (∫ ω, X s ω ∂P) * (∫ ω, X t ω ∂P) = _
  rw [hX.integral_eq_zero s, hX.integral_eq_zero t, mul_zero, sub_zero]

private lemma hasGaussianLaw_toLp_fin {S Ω : Type*} [MeasurableSpace Ω]
    {X : S → Ω → ℝ} {P : Measure Ω} (hX : IsGaussianProcess X P) {k : ℕ} (p : Fin k → S) :
    HasGaussianLaw (fun ω ↦ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm
      (fun j ↦ X (p j) ω)) P := by
  classical
  let e : EuclideanSpace ℝ (Fin k) ≃L[ℝ] (Fin k → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)
  let I : Finset S := Finset.univ.image p
  let L₀ : (I → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun v j ↦ v ⟨p j, Finset.mem_image_of_mem p (Finset.mem_univ j)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let L : (I → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    e.symm.toContinuousLinearMap.comp L₀.toContinuousLinearMap
  have hcomp : (fun ω ↦ e.symm (fun j ↦ X (p j) ω)) = L ∘ fun ω ↦ I.restrict (X · ω) := by
    funext ω
    ext j
    rfl
  rw [hcomp]
  exact (hX.hasGaussianLaw I).map L

/-- Two centered real Gaussian processes with the same covariance function have identical
finite-dimensional joint distributions on `Fin k → ℝ` for every `p : Fin k → S`. -/
theorem map_fin_eq_of_isCenteredGaussianProcess_cov_eq {S Ω Ω₀ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {X : S → Ω → ℝ} {Z : S → Ω₀ → ℝ} {P : Measure Ω} {P' : Measure Ω₀}
    (hX : IsCenteredGaussianProcess X P) (hZ : IsCenteredGaussianProcess Z P')
    (hcov : ∀ s t : S, cov[X s, X t; P] = cov[Z s, Z t; P'])
    {k : ℕ} (p : Fin k → S) :
    P.map (fun ω (j : Fin k) ↦ X (p j) ω) = P'.map (fun ω (j : Fin k) ↦ Z (p j) ω) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have : IsProbabilityMeasure P' := hZ.isProbabilityMeasure
  let e : EuclideanSpace ℝ (Fin k) ≃L[ℝ] (Fin k → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)
  let Xe : Ω → EuclideanSpace ℝ (Fin k) := fun ω ↦ e.symm (fun j ↦ X (p j) ω)
  let Ze : Ω₀ → EuclideanSpace ℝ (Fin k) := fun ω ↦ e.symm (fun j ↦ Z (p j) ω)
  have hXe_GL : HasGaussianLaw Xe P := hasGaussianLaw_toLp_fin hX.isGaussianProcess p
  have hZe_GL : HasGaussianLaw Ze P' := hasGaussianLaw_toLp_fin hZ.isGaussianProcess p
  have hchar : charFun (P.map Xe) = charFun (P'.map Ze) := by
    funext t
    rw [hXe_GL.charFun_map_eq t, hZe_GL.charFun_map_eq t]
    have hinner_X (ω : Ω) : ⟪t, Xe ω⟫ = ∑ j : Fin k, t.ofLp j * X (p j) ω := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Xe, e, PiLp.coe_symm_continuousLinearEquiv, RCLike.inner_apply, conj_trivial,
        mul_comm]
    have hinner_Z (ω : Ω₀) : ⟪t, Ze ω⟫ = ∑ j : Fin k, t.ofLp j * Z (p j) ω := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Ze, e, PiLp.coe_symm_continuousLinearEquiv, RCLike.inner_apply, conj_trivial,
        mul_comm]
    have hmean_X : P[fun ω ↦ ⟪t, Xe ω⟫] = 0 := by
      simp_rw [hinner_X]
      rw [integral_finsetSum _ fun j _ ↦ (hX.integrable (p j)).const_mul (t.ofLp j)]
      simp_rw [integral_const_mul, hX.integral_eq_zero, mul_zero, Finset.sum_const_zero]
    have hmean_Z : P'[fun ω ↦ ⟪t, Ze ω⟫] = 0 := by
      simp_rw [hinner_Z]
      rw [integral_finsetSum _ fun j _ ↦ (hZ.integrable (p j)).const_mul (t.ofLp j)]
      simp_rw [integral_const_mul, hZ.integral_eq_zero, mul_zero, Finset.sum_const_zero]
    have hvar : Var[fun ω ↦ ⟪t, Xe ω⟫; P] = Var[fun ω ↦ ⟪t, Ze ω⟫; P'] := by
      simp_rw [hinner_X, hinner_Z]
      rw [variance_fun_sum fun j ↦ (hX.memLp_two (p j)).const_mul (t.ofLp j),
        variance_fun_sum fun j ↦ (hZ.memLp_two (p j)).const_mul (t.ofLp j)]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [covariance_const_mul_left, covariance_const_mul_right,
        covariance_const_mul_left, covariance_const_mul_right, hcov (p i) (p j)]
    rw [hmean_X, hmean_Z, hvar]
  have hmap_e : P.map Xe = P'.map Ze := Measure.ext_of_charFun hchar
  have hpush := congrArg (Measure.map e) hmap_e
  rw [AEMeasurable.map_map_of_aemeasurable e.continuous.aemeasurable hXe_GL.aemeasurable,
    AEMeasurable.map_map_of_aemeasurable e.continuous.aemeasurable hZe_GL.aemeasurable] at hpush
  simpa only [Function.comp_def, Xe, Ze, ContinuousLinearEquiv.apply_symm_apply] using hpush

/-- A centered real Gaussian process whose covariance matches a second centered Gaussian process
`Z` converges in finite-dimensional distributions along any filter `l` to `Z`. -/
theorem tendstoInFiniteDimDist_const_of_isCenteredGaussianProcess_cov_eq
    {ι S Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {X : S → Ω → ℝ} {Z : S → Ω₀ → ℝ} {P : Measure Ω} {P' : Measure Ω₀}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (l : Filter ι)
    (hX : IsCenteredGaussianProcess X P) (hZ : IsCenteredGaussianProcess Z P')
    (hcov : ∀ s t : S, cov[X s, X t; P] = cov[Z s, Z t; P']) :
    TendstoInFiniteDimDist (fun _ ↦ X) l Z (fun _ ↦ P) P' := by
  intro k p
  refine ⟨fun _ ↦ aemeasurable_pi_iff.mpr fun j ↦ hX.isGaussianProcess.aemeasurable (p j),
    aemeasurable_pi_iff.mpr fun j ↦ hZ.isGaussianProcess.aemeasurable (p j), ?_⟩
  have hmap := map_fin_eq_of_isCenteredGaussianProcess_cov_eq hX hZ hcov p
  have hprob :
      (P.map (fun ω j ↦ X (p j) ω)).toProbabilityMeasure =
        (P'.map (fun ω j ↦ Z (p j) ω)).toProbabilityMeasure := Subtype.ext hmap
  change Tendsto (β := ProbabilityMeasure (Fin k → ℝ)) _ l _
  simp_rw [hprob]
  exact tendsto_const_nhds

end CenteredGaussianProcess

/-! ### 4. Canonical Infinite-Product Gaussian White Noise -/

section WhiteNoise

/-- The canonical standard real Gaussian white noise probability measure on `S → ℝ`, defined
as the infinite product measure `Measure.infinitePi (fun _ : S ↦ gaussianReal 0 1)`. -/
noncomputable def whiteNoiseMeasure (S : Type*) : Measure (S → ℝ) :=
  Measure.infinitePi fun _ : S ↦ gaussianReal 0 1

/-- Definitional unfolding of `ProbabilityTheory.whiteNoiseMeasure`. -/
theorem whiteNoiseMeasure_def (S : Type*) :
    whiteNoiseMeasure S = Measure.infinitePi (fun _ : S ↦ gaussianReal 0 1) := by
  rfl

/-- `ProbabilityTheory.whiteNoiseMeasure S` is a probability measure for every index type `S`.
-/
instance isProbabilityMeasure_whiteNoiseMeasure (S : Type*) :
    IsProbabilityMeasure (whiteNoiseMeasure S) := by
  rw [whiteNoiseMeasure_def]
  infer_instance

/-- The canonical coordinate white noise stochastic process `(s, ω) ↦ ω s` on `S → ℝ`. -/
def whiteNoiseProcess (S : Type*) : S → (S → ℝ) → ℝ :=
  fun s ω ↦ ω s

/-- Definitional unfolding of `ProbabilityTheory.whiteNoiseProcess`. -/
theorem whiteNoiseProcess_def (S : Type*) :
    whiteNoiseProcess S = fun (s : S) (ω : S → ℝ) ↦ ω s := by
  rfl

/-- Applied evaluation formula for `ProbabilityTheory.whiteNoiseProcess`. -/
@[simp]
theorem whiteNoiseProcess_apply (S : Type*) (s : S) (ω : S → ℝ) :
    whiteNoiseProcess S s ω = ω s := by
  rfl

/-- Each single-coordinate marginal of `ProbabilityTheory.whiteNoiseProcess S` under
`ProbabilityTheory.whiteNoiseMeasure S` is `gaussianReal 0 1`. -/
theorem map_eval_whiteNoiseMeasure (S : Type*) (s : S) :
    (whiteNoiseMeasure S).map (whiteNoiseProcess S s) = gaussianReal 0 1 := by
  have hfun : whiteNoiseProcess S s = fun ω : S → ℝ ↦ ω s := rfl
  rw [whiteNoiseMeasure_def, hfun, Measure.infinitePi_map_eval]

/-- Each coordinate of `ProbabilityTheory.whiteNoiseProcess S` has law `gaussianReal 0 1`. -/
theorem hasLaw_whiteNoiseProcess (S : Type*) (s : S) :
    HasLaw (whiteNoiseProcess S s) (gaussianReal 0 1) (whiteNoiseMeasure S) :=
  ⟨(measurable_pi_apply s).aemeasurable, map_eval_whiteNoiseMeasure S s⟩

/-- `ProbabilityTheory.whiteNoiseProcess S` is a Gaussian process under
`ProbabilityTheory.whiteNoiseMeasure S`. -/
theorem isGaussianProcess_whiteNoise (S : Type*) :
    IsGaussianProcess (whiteNoiseProcess S) (whiteNoiseMeasure S) where
  hasGaussianLaw I := by
    let ν : Measure (I → ℝ) := Measure.pi fun _ : I ↦ gaussianReal 0 1
    have hind : iIndepFun (fun (i : I) (w : I → ℝ) ↦ w i) ν :=
      iIndepFun_pi (μ := fun _ : I ↦ gaussianReal 0 1) (X := fun _ ↦ id)
        (fun _ ↦ aemeasurable_id)
    have hGL_coord : ∀ i : I, HasGaussianLaw (fun w : I → ℝ ↦ w i) ν := fun i ↦
      ⟨(measurable_pi_apply i).aemeasurable,
        (measurePreserving_eval (fun _ : I ↦ gaussianReal 0 1) i).map_eq.symm ▸ inferInstance⟩
    have hGL_id : HasGaussianLaw (fun w : I → ℝ ↦ w) ν := hind.hasGaussianLaw hGL_coord
    have hν : IsGaussian ν := by
      have hmap : IsGaussian (ν.map id) := hGL_id.isGaussian_map
      rwa [Measure.map_id] at hmap
    refine ⟨(Finset.measurable_restrict I).aemeasurable, ?_⟩
    change IsGaussian ((whiteNoiseMeasure S).map I.restrict)
    rw [whiteNoiseMeasure_def, Measure.infinitePi_map_restrict]
    exact hν

/-- Every coordinate of `ProbabilityTheory.whiteNoiseProcess S` has mean zero. -/
theorem integral_whiteNoiseProcess (S : Type*) (s : S) :
    ∫ ω, whiteNoiseProcess S s ω ∂whiteNoiseMeasure S = 0 := by
  have hmap := integral_map (hasLaw_whiteNoiseProcess S s).aemeasurable
    (measurable_id.aestronglyMeasurable :
      AEStronglyMeasurable id ((whiteNoiseMeasure S).map (whiteNoiseProcess S s)))
  dsimp only [id_eq] at hmap
  rw [← hmap, map_eval_whiteNoiseMeasure S s, integral_id_gaussianReal]

/-- `ProbabilityTheory.whiteNoiseProcess S` is a centered Gaussian process under
`ProbabilityTheory.whiteNoiseMeasure S`. -/
theorem isCenteredGaussianProcess_whiteNoise (S : Type*) :
    IsCenteredGaussianProcess (whiteNoiseProcess S) (whiteNoiseMeasure S) :=
  IsCenteredGaussianProcess.of_integral_eq_zero (isGaussianProcess_whiteNoise S)
    (integral_whiteNoiseProcess S)

/-- The coordinates of `ProbabilityTheory.whiteNoiseProcess S` are mutually independent under
`ProbabilityTheory.whiteNoiseMeasure S`. -/
theorem iIndepFun_whiteNoise (S : Type*) :
    iIndepFun (whiteNoiseProcess S) (whiteNoiseMeasure S) := by
  rw [whiteNoiseMeasure_def]
  exact iIndepFun_infinitePi (P := fun _ : S ↦ gaussianReal 0 1) (X := fun _ ↦ id)
    (fun _ ↦ measurable_id)

/-- The covariance kernel of `ProbabilityTheory.whiteNoiseProcess S` is the Kronecker delta
`if s = t then 1 else 0`. -/
theorem covariance_whiteNoise (S : Type*) [DecidableEq S] (s t : S) :
    cov[whiteNoiseProcess S s, whiteNoiseProcess S t; whiteNoiseMeasure S] =
      if s = t then 1 else 0 := by
  by_cases hst : s = t
  · subst hst
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      covariance_self (hasLaw_whiteNoiseProcess S s).aemeasurable,
      (hasLaw_whiteNoiseProcess S s).variance_eq, variance_id_gaussianReal]
    rfl
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hst)]
    have hind : IndepFun (whiteNoiseProcess S s) (whiteNoiseProcess S t)
        (whiteNoiseMeasure S) :=
      (iIndepFun_whiteNoise S).indepFun hst
    exact hind.covariance_eq_zero ((isCenteredGaussianProcess_whiteNoise S).memLp_two s)
      ((isCenteredGaussianProcess_whiteNoise S).memLp_two t)

/-- The product second moment of `ProbabilityTheory.whiteNoiseProcess S` equals
`if s = t then 1 else 0`. -/
theorem integral_mul_whiteNoise (S : Type*) [DecidableEq S] (s t : S) :
    ∫ ω, whiteNoiseProcess S s ω * whiteNoiseProcess S t ω ∂whiteNoiseMeasure S =
      if s = t then 1 else 0 := by
  rw [← (isCenteredGaussianProcess_whiteNoise S).covariance_eq_integral_mul s t,
    covariance_whiteNoise S s t]

/-- Concrete `Unit`-indexed witness for `ProbabilityTheory.whiteNoiseProcess` and
`ProbabilityTheory.whiteNoiseMeasure`. -/
theorem exists_whiteNoise_unit_witness :
    ∃ (P : Measure (Unit → ℝ)) (_ : IsProbabilityMeasure P)
      (Z : Unit → (Unit → ℝ) → ℝ),
      IsCenteredGaussianProcess Z P ∧
      P.map (Z ()) = gaussianReal 0 1 ∧
      cov[Z (), Z (); P] = 1 ∧
      ∫ ω, Z () ω * Z () ω ∂P = 1 :=
  ⟨whiteNoiseMeasure Unit, inferInstance, whiteNoiseProcess Unit,
    isCenteredGaussianProcess_whiteNoise Unit, map_eval_whiteNoiseMeasure Unit (),
    by simpa only [ite_true] using covariance_whiteNoise Unit () (),
    by simpa only [ite_true] using integral_mul_whiteNoise Unit () ()⟩

/-- Concrete `Bool`-indexed witness realizing `ProbabilityTheory.TendstoInFiniteDimDist` on a
two-point white noise process with orthogonal coordinates. -/
theorem exists_tendstoInFiniteDimDist_witness :
    ∃ (P : Measure (Bool → ℝ)) (_ : IsProbabilityMeasure P)
      (Z : Bool → (Bool → ℝ) → ℝ),
      IsCenteredGaussianProcess Z P ∧
      TendstoInFiniteDimDist (fun (_ : ℕ) ↦ Z) atTop Z (fun _ ↦ P) P ∧
      cov[Z true, Z true; P] = 1 ∧
      cov[Z true, Z false; P] = 0 :=
  ⟨whiteNoiseMeasure Bool, inferInstance, whiteNoiseProcess Bool,
    isCenteredGaussianProcess_whiteNoise Bool,
    tendstoInFiniteDimDist_const_of_isCenteredGaussianProcess_cov_eq atTop
      (isCenteredGaussianProcess_whiteNoise Bool) (isCenteredGaussianProcess_whiteNoise Bool)
      (fun _ _ ↦ rfl),
    by simp [covariance_whiteNoise], by simp [covariance_whiteNoise]⟩

end WhiteNoise

end ProbabilityTheory
