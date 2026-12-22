module

public import PaperLib.Probability.Distributions.MonotonePushforward
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Group.Circle

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.WeakDual
import TauCeti.MeasureTheory.MeasurableSpace.Selection
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.RepresentationTheory.Compact.Haar

/-!
# Complex Gaussian Measures, Perfectly Spanning Eigenvectors, and Measurable Selection

This module develops the measure-theoretic and Hilbert-space foundations for Gaussian ergodicity
in linear dynamics: complex symmetric Gaussian random variables, complex Gaussian Borel
probability measures on complex Hilbert spaces and their transport under continuous linear
equivalences, perfectly spanning sets of unimodular eigenvectors, measurable eigenvector field
extraction via Kuratowski–Ryll-Nardzewski selection on weak-* compact metrizable balls, and
concrete positive and negative witnesses (including the weighted backward shift $2B$ on
$\ell^2(\mathbb{N}, \mathbb{C})$).

## Main declarations

- `Dynamics.IsComplexSymmetricGaussian`, `Dynamics.isComplexSymmetricGaussian_iff_indepFun`,
  `Dynamics.isComplexSymmetricGaussian_zero`, `Dynamics.IsComplexSymmetricGaussian.conj`,
  `Dynamics.IsComplexSymmetricGaussian.stdComplexGaussianMeasure`.
- `Dynamics.IsComplexGaussianMeasure`, `Dynamics.isComplexGaussianMeasure_iff_inner_left`,
  `Dynamics.IsComplexGaussianMeasure.map_continuousLinearEquiv`,
  `Dynamics.isOpenPosMeasure_map_continuousLinearEquiv`,
  `Dynamics.measurePreserving_map_continuousLinearEquiv`,
  `Dynamics.ergodic_map_continuousLinearEquiv`.
- `Dynamics.HasPerfectlySpanningUnimodularEigenvectors`,
  `Dynamics.hasPerfectlySpanningUnimodularEigenvectors_iff_nullMeasurableSet`,
  `Dynamics.hasPerfectlySpanningUnimodularEigenvectors_of_forall_dense`,
  `Dynamics.HasPerfectlySpanningUnimodularEigenvectors.of_continuousLinearEquiv`.
- `Dynamics.exists_measurable_eigenvectorFields_of_perfectlySpanning`.
- `Dynamics.not_isComplexSymmetricGaussian_const_one`,
  `Dynamics.not_isComplexSymmetricGaussian_ofReal_gaussianReal`,
  `Dynamics.isComplexGaussianMeasure_stdComplexGaussianMeasure`,
  `Dynamics.not_isComplexGaussianMeasure_dirac_one`,
  `Dynamics.not_hasPerfectlySpanningUnimodularEigenvectors_id`,
  `Dynamics.exists_hasPerfectlySpanningUnimodularEigenvectors`.

## References

* Vincent Béhani, *Linear dynamics of an operator associated to the Collatz map*,
  arXiv:2303.03203 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace Dynamics

/-! ### 1. Complex Symmetric Gaussian Random Variables -/

section ComplexSymmetricGaussian

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A complex-valued random variable $f : \Omega \to \mathbb{C}$ on a measure space $(\Omega, P)$
is complex symmetric Gaussian if $f$ is $P$-a.e. measurable and there exists
$v \in \mathbb{R}_{\ge 0}$ such that $(\mathrm{Re}\,f, \mathrm{Im}\,f)$ has product law
$\mathcal{N}(0, v) \otimes \mathcal{N}(0, v)$. -/
def IsComplexSymmetricGaussian (f : Ω → ℂ) (P : Measure Ω) : Prop :=
  AEMeasurable f P ∧
    ∃ v : NNReal, HasLaw (fun ω ↦ ((f ω).re, (f ω).im))
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) P

/-- Definitional equality for `Dynamics.IsComplexSymmetricGaussian`. -/
lemma isComplexSymmetricGaussian_def (f : Ω → ℂ) (P : Measure Ω) :
    IsComplexSymmetricGaussian f P = (AEMeasurable f P ∧
      ∃ v : NNReal, HasLaw (fun ω ↦ ((f ω).re, (f ω).im))
        ((gaussianReal 0 v).prod (gaussianReal 0 v)) P) := rfl

/-- Equivalence characterizing `Dynamics.IsComplexSymmetricGaussian`. -/
@[simp, grind =]
lemma isComplexSymmetricGaussian_iff {f : Ω → ℂ} {P : Measure Ω} :
    IsComplexSymmetricGaussian f P ↔ AEMeasurable f P ∧
      ∃ v : NNReal, HasLaw (fun ω ↦ ((f ω).re, (f ω).im))
        ((gaussianReal 0 v).prod (gaussianReal 0 v)) P := Iff.rfl

private lemma hasLaw_re_of_prod {f : Ω → ℂ} {P : Measure Ω} {v : NNReal}
    (hlaw : HasLaw (fun ω ↦ ((f ω).re, (f ω).im)) ((gaussianReal 0 v).prod (gaussianReal 0 v)) P) :
    HasLaw (fun ω ↦ (f ω).re) (gaussianReal 0 v) P :=
  (HasLaw.mk (X := (Prod.fst : ℝ × ℝ → ℝ)) measurable_fst.aemeasurable
    (by simp [Measure.map_fst_prod])).fun_comp hlaw

private lemma hasLaw_im_of_prod {f : Ω → ℂ} {P : Measure Ω} {v : NNReal}
    (hlaw : HasLaw (fun ω ↦ ((f ω).re, (f ω).im)) ((gaussianReal 0 v).prod (gaussianReal 0 v)) P) :
    HasLaw (fun ω ↦ (f ω).im) (gaussianReal 0 v) P :=
  (HasLaw.mk (X := (Prod.snd : ℝ × ℝ → ℝ)) measurable_snd.aemeasurable
    (by simp [Measure.map_snd_prod])).fun_comp hlaw

/-- On a probability space $(\Omega, P)$, a complex-valued map $f : \Omega \to \mathbb{C}$ is
complex symmetric Gaussian if and only if $f$ is $P$-a.e. measurable and its real and imaginary
parts are independent centered real Gaussian random variables with equal variance
$v \in \mathbb{R}_{\ge 0}$. -/
theorem isComplexSymmetricGaussian_iff_indepFun {f : Ω → ℂ} {P : Measure Ω}
    [IsProbabilityMeasure P] :
    IsComplexSymmetricGaussian f P ↔
      AEMeasurable f P ∧
        ∃ v : NNReal,
          ProbabilityTheory.IndepFun (fun ω ↦ (f ω).re) (fun ω ↦ (f ω).im) P ∧
            ProbabilityTheory.HasLaw (fun ω ↦ (f ω).re) (ProbabilityTheory.gaussianReal 0 v) P ∧
            ProbabilityTheory.HasLaw (fun ω ↦ (f ω).im) (ProbabilityTheory.gaussianReal 0 v) P := by
  refine ⟨fun ⟨hf, v, hlaw⟩ ↦ ?_, fun ⟨hf, v, hind, hre, him⟩ ↦ ?_⟩
  · have hre := hasLaw_re_of_prod hlaw; have him := hasLaw_im_of_prod hlaw
    refine ⟨hf, v, ?_, hre, him⟩
    rw [indepFun_iff_map_prod_eq_prod_map_map hre.aemeasurable him.aemeasurable,
      hre.map_eq, him.map_eq]
    exact hlaw.map_eq
  · refine ⟨hf, v, hre.aemeasurable.prodMk him.aemeasurable, ?_⟩
    rw [indepFun_iff_map_prod_eq_prod_map_map hre.aemeasurable him.aemeasurable] at hind
    rw [hind, hre.map_eq, him.map_eq]

/-- The zero random variable on any probability space is complex symmetric Gaussian
(with variance $0$). -/
theorem isComplexSymmetricGaussian_zero (P : Measure Ω) [IsProbabilityMeasure P] :
    IsComplexSymmetricGaussian (fun _ : Ω ↦ (0 : ℂ)) P :=
  ⟨aemeasurable_const, 0, aemeasurable_const, by
    simp [gaussianReal_zero_var, Measure.dirac_prod_dirac, Measure.map_const]⟩

/-- Complex conjugation preserves the property of being complex symmetric Gaussian. -/
theorem IsComplexSymmetricGaussian.conj {f : Ω → ℂ} {P : Measure Ω}
    (hf : IsComplexSymmetricGaussian f P) :
    IsComplexSymmetricGaussian (star ∘ f) P := by
  rcases hf with ⟨hf_ae, v, hlaw⟩
  refine ⟨Complex.continuous_conj.measurable.comp_aemeasurable hf_ae, v, ?_⟩
  have hmap : HasLaw (Prod.map (id : ℝ → ℝ) (fun y : ℝ ↦ -y))
      ((gaussianReal 0 v).prod (gaussianReal 0 v))
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) :=
    ⟨(measurable_id.prodMap measurable_neg).aemeasurable, by
      rw [← Measure.map_prod_map _ _ measurable_id measurable_neg, Measure.map_id,
        gaussianReal_map_neg, neg_zero]⟩
  simpa [Function.comp_def] using hmap.fun_comp hlaw

/-- The identity random variable on $\mathbb{C}$ equipped with `stdComplexGaussianMeasure` is
complex symmetric Gaussian (with component variance $1/2$). -/
theorem IsComplexSymmetricGaussian.stdComplexGaussianMeasure :
    IsComplexSymmetricGaussian (id : ℂ → ℂ) ProbabilityTheory.stdComplexGaussianMeasure :=
  ⟨aemeasurable_id, 2⁻¹,
    ⟨(Complex.continuous_re.prodMk Complex.continuous_im).measurable.aemeasurable,
      ProbabilityTheory.map_re_im_stdComplexGaussianMeasure⟩⟩

end ComplexSymmetricGaussian

/-! ### 2. Complex Gaussian Measures on Complex Hilbert Spaces -/

section ComplexGaussianMeasure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [MeasurableSpace H]

/-- A measure $m$ on a complex inner product space $H$ is a complex Gaussian measure if $m$ is a
probability measure and every continuous functional $y \mapsto \langle y, x \rangle_{\mathbb{C}}$
is a complex symmetric Gaussian random variable under $m$. -/
def IsComplexGaussianMeasure (m : Measure H) : Prop :=
  IsProbabilityMeasure m ∧ ∀ x : H, IsComplexSymmetricGaussian (fun y : H ↦ inner ℂ y x) m

/-- Definitional equality for `Dynamics.IsComplexGaussianMeasure`. -/
lemma isComplexGaussianMeasure_def (m : Measure H) :
    IsComplexGaussianMeasure m =
      (IsProbabilityMeasure m ∧
        ∀ x : H, IsComplexSymmetricGaussian (fun y : H ↦ inner ℂ y x) m) := rfl

/-- Equivalence characterizing `Dynamics.IsComplexGaussianMeasure`. -/
@[simp, grind =]
lemma isComplexGaussianMeasure_iff {m : Measure H} :
    IsComplexGaussianMeasure m ↔
      IsProbabilityMeasure m ∧
        ∀ x : H, IsComplexSymmetricGaussian (fun y : H ↦ inner ℂ y x) m := Iff.rfl

/-- A measure $m$ on a complex inner product space $H$ is a complex Gaussian measure if and only
if $m$ is a probability measure and every functional $y \mapsto \langle x, y \rangle_{\mathbb{C}}$
is complex symmetric Gaussian under $m$. -/
theorem isComplexGaussianMeasure_iff_inner_left {m : Measure H} :
    IsComplexGaussianMeasure m ↔
      IsProbabilityMeasure m ∧ ∀ x : H, IsComplexSymmetricGaussian (fun y : H ↦ inner ℂ x y) m := by
  constructor <;> rintro ⟨hm, hinner⟩ <;> refine ⟨hm, fun x ↦ ?_⟩
  · simpa [Function.comp_def, inner_conj_symm] using (hinner x).conj
  · simpa [Function.comp_def, inner_conj_symm] using (hinner x).conj

/-- The pushforward of a complex Gaussian measure on a complex Hilbert space by a continuous
linear equivalence is again a complex Gaussian measure. -/
theorem IsComplexGaussianMeasure.map_continuousLinearEquiv [CompleteSpace H]
    [OpensMeasurableSpace H]
    {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    [MeasurableSpace H'] [BorelSpace H']
    {m : Measure H} (hm : IsComplexGaussianMeasure m) (e : H ≃L[ℂ] H') :
    IsComplexGaussianMeasure (m.map e) := by
  have : IsProbabilityMeasure m := hm.1
  refine ⟨(Measure.isProbabilityMeasure_map_iff e.continuous.measurable.aemeasurable).mpr hm.1,
    fun x' ↦ ?_⟩
  rcases hm.2 (e.toContinuousLinearMap.adjoint x') with ⟨_, v, hlaw⟩
  have hcont : Continuous (fun y' : H' ↦ inner ℂ y' x') := continuous_id.inner continuous_const
  have hmeas_pair : Measurable (fun y' : H' ↦ ((inner ℂ y' x').re, (inner ℂ y' x').im)) :=
    ((Complex.continuous_re.comp hcont).prodMk (Complex.continuous_im.comp hcont)).measurable
  refine ⟨hcont.measurable.aemeasurable, v, hmeas_pair.aemeasurable, ?_⟩
  rw [Measure.map_map hmeas_pair e.continuous.measurable]
  have hcomp : (fun y' : H' ↦ ((inner ℂ y' x').re, (inner ℂ y' x').im)) ∘ e =
      fun y : H ↦ ((inner ℂ y (e.toContinuousLinearMap.adjoint x')).re,
        (inner ℂ y (e.toContinuousLinearMap.adjoint x')).im) := by
    ext y <;> simp [ContinuousLinearMap.adjoint_inner_right]
  rw [hcomp]; exact hlaw.map_eq

end ComplexGaussianMeasure

section ContinuousLinearEquivTransport

variable {𝕜 H H' : Type*} [Semiring 𝕜]
  [AddCommMonoid H] [Module 𝕜 H] [TopologicalSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
  [AddCommMonoid H'] [Module 𝕜 H'] [TopologicalSpace H'] [MeasurableSpace H'] [BorelSpace H']

/-- Pushforward by a continuous linear equivalence preserves full topological support
(`Measure.IsOpenPosMeasure`). -/
theorem isOpenPosMeasure_map_continuousLinearEquiv {m : Measure H} [m.IsOpenPosMeasure]
    (e : H ≃L[𝕜] H') : (m.map e).IsOpenPosMeasure :=
  e.continuous.isOpenPosMeasure_map e.surjective

/-- Pushforward by a continuous linear equivalence conjugates measure-preserving continuous linear
operators to measure-preserving operators. -/
theorem measurePreserving_map_continuousLinearEquiv {m : Measure H}
    {A : H →L[𝕜] H} {S : H' →L[𝕜] H'} (e : H ≃L[𝕜] H')
    (hA : MeasurePreserving A m m) (hconj : ∀ x, e (A x) = S (e x)) :
    MeasurePreserving S (m.map e) (m.map e) :=
  (MeasurePreserving.mk e.continuous.measurable rfl).of_semiconj hA hconj S.continuous.measurable

/-- Pushforward by a continuous linear equivalence conjugates ergodic continuous linear operators
to ergodic operators. -/
theorem ergodic_map_continuousLinearEquiv {m : Measure H}
    {A : H →L[𝕜] H} {S : H' →L[𝕜] H'} (e : H ≃L[𝕜] H')
    (hA : Ergodic A m) (hconj : ∀ x, e (A x) = S (e x)) :
    Ergodic S (m.map e) :=
  (MeasurePreserving.mk e.continuous.measurable rfl).ergodic_of_ergodic_semiconj
    hA S.continuous.measurable hconj

end ContinuousLinearEquivTransport

/-! ### 3. Perfectly Spanning Sets of Unimodular Eigenvectors -/

section PerfectlySpanning

private lemma circle_nhdsWithin_ne_one_neBot : (𝓝[≠] (1 : Circle)).NeBot := by
  let u : ℕ → Circle := fun n ↦ Circle.exp (1 / (n + 2 : ℝ))
  have hne : ∀ n : ℕ, u n ≠ 1 := fun n h ↦ by
    have h1 : (1 : ℝ) / (n + 2 : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hsin : 0 < Real.sin (1 / (n + 2 : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.two_le_pi])
    have him : ((u n : Circle) : ℂ).im = ((1 : Circle) : ℂ).im :=
      congrArg (fun z : Circle ↦ (z : ℂ).im) h
    simp only [u, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
      Complex.ofReal_re, Complex.I_im, mul_one, zero_add, Circle.coe_one, Complex.one_im] at him
    linarith
  have htend_real : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend : Tendsto u atTop (𝓝 (1 : Circle)) := by
    simpa [u, Function.comp_def] using (Circle.exp.continuous.tendsto 0).comp htend_real
  exact (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u htend
    (Eventually.of_forall hne)).neBot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A continuous linear operator $A$ on a complex inner product space $H$ has a perfectly spanning
set of unimodular eigenvectors if there exists an atomless Borel probability measure $\sigma$ on
`Circle` such that for every measurable subset $S \subseteq \mathrm{Circle}$ with $\sigma(S) = 1$,
the eigenvectors of $A$ with eigenvalues in $S$ span a dense linear subspace of $H$. -/
def HasPerfectlySpanningUnimodularEigenvectors (A : H →L[ℂ] H) : Prop :=
  ∃ (σ : Measure Circle), IsProbabilityMeasure σ ∧ NullSingletonClass σ ∧
    ∀ S : Set Circle, MeasurableSet S → σ S = 1 →
      Dense (Submodule.span ℂ {x : H | ∃ μ ∈ S, A x = (μ : ℂ) • x} : Set H)

/-- Definitional equality for `Dynamics.HasPerfectlySpanningUnimodularEigenvectors`. -/
lemma hasPerfectlySpanningUnimodularEigenvectors_def (A : H →L[ℂ] H) :
    HasPerfectlySpanningUnimodularEigenvectors A =
      (∃ (σ : Measure Circle), IsProbabilityMeasure σ ∧ NullSingletonClass σ ∧
        ∀ S : Set Circle, MeasurableSet S → σ S = 1 →
          Dense (Submodule.span ℂ {x : H | ∃ μ ∈ S, A x = (μ : ℂ) • x} : Set H)) := rfl

/-- Equivalence characterizing `Dynamics.HasPerfectlySpanningUnimodularEigenvectors`. -/
@[simp, grind =]
lemma hasPerfectlySpanningUnimodularEigenvectors_iff {A : H →L[ℂ] H} :
    HasPerfectlySpanningUnimodularEigenvectors A ↔
      ∃ (σ : Measure Circle), IsProbabilityMeasure σ ∧ NullSingletonClass σ ∧
        ∀ S : Set Circle, MeasurableSet S → σ S = 1 →
          Dense (Submodule.span ℂ {x : H | ∃ μ ∈ S, A x = (μ : ℂ) • x} : Set H) := Iff.rfl

/-- The perfectly spanning condition is unchanged when full-measure subsets
$S \subseteq \mathrm{Circle}$ are allowed to be merely $\sigma$-null-measurable rather than Borel
measurable. -/
theorem hasPerfectlySpanningUnimodularEigenvectors_iff_nullMeasurableSet {A : H →L[ℂ] H} :
    HasPerfectlySpanningUnimodularEigenvectors A ↔
      ∃ (σ : Measure Circle), IsProbabilityMeasure σ ∧ NullSingletonClass σ ∧
        ∀ S : Set Circle, NullMeasurableSet S σ → σ S = 1 →
          Dense (Submodule.span ℂ {x : H | ∃ μ ∈ S, A x = (μ : ℂ) • x} : Set H) := by
  refine ⟨fun ⟨σ, hprob, hnull, hspan⟩ ↦ ⟨σ, hprob, hnull, fun S hS h1 ↦ ?_⟩,
    fun ⟨σ, hprob, hnull, hspan⟩ ↦ ⟨σ, hprob, hnull, fun S hS ↦ hspan S hS.nullMeasurableSet⟩⟩
  obtain ⟨N, hSN, hN_meas, hN0⟩ :=
    exists_measurable_superset_of_null ((prob_compl_eq_zero_iff₀ hS).mpr h1)
  have hT_sub : Nᶜ ⊆ S := Set.compl_subset_comm.mp hSN
  have hT_one : σ Nᶜ = 1 := (prob_compl_eq_zero_iff hN_meas.compl).mp (by simpa using hN0)
  refine (hspan Nᶜ hN_meas.compl hT_one).mono ?_
  exact Submodule.span_mono (R := ℂ) (fun x ⟨μ, hμ, hAx⟩ ↦ ⟨μ, hT_sub hμ, hAx⟩)

/-- If for every dense subset $D \subseteq \mathrm{Circle}$ the unimodular eigenvectors of $A$ with
eigenvalues in $D$ span a dense subspace of $H$, then $A$ has a perfectly spanning set of
unimodular eigenvectors (witnessed by `TauCeti.haarProb Circle`). -/
theorem hasPerfectlySpanningUnimodularEigenvectors_of_forall_dense {A : H →L[ℂ] H}
    (h : ∀ D : Set Circle, Dense D →
      Dense (Submodule.span ℂ {x : H | ∃ μ ∈ D, A x = (μ : ℂ) • x} : Set H)) :
    HasPerfectlySpanningUnimodularEigenvectors A := by
  have : (𝓝[≠] (1 : Circle)).NeBot := circle_nhdsWithin_ne_one_neBot
  refine ⟨TauCeti.haarProb Circle, inferInstance, inferInstance, fun S hS h1 ↦ h S ?_⟩
  exact Measure.dense_of_ae (μ := TauCeti.haarProb Circle)
    (ae_iff.mpr ((prob_compl_eq_zero_iff hS).mpr h1))

/-- Having a perfectly spanning set of unimodular eigenvectors is invariant under conjugacy by
continuous linear equivalences. -/
theorem HasPerfectlySpanningUnimodularEigenvectors.of_continuousLinearEquiv
    {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    {A : H →L[ℂ] H} {S : H' →L[ℂ] H'}
    (hA : HasPerfectlySpanningUnimodularEigenvectors A) (e : H ≃L[ℂ] H')
    (hconj : ∀ x, e (A x) = S (e x)) :
    HasPerfectlySpanningUnimodularEigenvectors S := by
  rcases hA with ⟨σ, hprob, hnull, hspan⟩
  refine ⟨σ, hprob, hnull, fun T hT h1 ↦ ?_⟩
  refine (e.surjective.denseRange.dense_image e.continuous (hspan T hT h1)).mono ?_
  have hmap : e '' (Submodule.span ℂ {x : H | ∃ μ ∈ T, A x = (μ : ℂ) • x} : Set H) =
      (Submodule.span ℂ (e '' {x : H | ∃ μ ∈ T, A x = (μ : ℂ) • x}) : Set H') := by
    simpa using congrArg (SetLike.coe : Submodule ℂ H' → Set H')
      (Submodule.map_span e.toLinearMap {x : H | ∃ μ ∈ T, A x = (μ : ℂ) • x})
  rw [hmap]
  exact Submodule.span_mono fun _ ⟨x, ⟨μ, hμ, hAx⟩, hy⟩ ↦
    ⟨μ, hμ, by rw [← hy, ← hconj x, hAx, map_smul]⟩

end PerfectlySpanning

/-! ### 4. Measurable Eigenvector Field Extraction -/

section MeasurableEigenvectorSelection

private lemma measurable_of_forall_measurable_inner {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {g : X → H} (hg : ∀ u : H, Measurable fun x ↦ inner ℂ u (g x)) :
    Measurable g := by
  classical
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
  have hw_count : Countable w := by
    have hdisj : Pairwise fun i j : w ↦
        Disjoint (Metric.ball (b i) (1 / 2)) (Metric.ball (b j) (1 / 2)) := by
      intro i j hij; rw [Set.disjoint_left]; intro z hzi hzj
      have hsq : ‖b i - b j‖ ^ 2 = 2 := by
        rw [norm_sub_sq (𝕜 := ℂ), b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hij]
        norm_num
      have h1 : dist (b i) z < 1 / 2 := by simpa [Metric.mem_ball, dist_comm] using hzi
      have h2 : dist z (b j) < 1 / 2 := by simpa [Metric.mem_ball] using hzj
      have hlt : ‖b i - b j‖ < 1 := by
        linarith [dist_triangle (b i) z (b j), dist_eq_norm (b i) (b j)]
      nlinarith [norm_nonneg (b i - b j)]
    exact hdisj.countable_of_isOpen_disjoint (fun _ ↦ Metric.isOpen_ball)
      (fun i ↦ ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
  have : Countable (Finset w) := inferInstance
  refine measurable_of_tendsto_metrizable' (atTop : Filter (Finset w))
    (f := fun s x ↦ ∑ i ∈ s, inner ℂ (b i) (g x) • b i)
    (fun s ↦ Finset.measurable_sum s fun i _ ↦ (hg (b i)).smul measurable_const)
    (tendsto_pi_nhds.mpr fun x ↦ by
      have hsum := b.hasSum_repr (g x); simp only [HasSum, HilbertBasis.repr_apply_apply] at hsum
      exact hsum)

private lemma measurable_dite_zero {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Zero Y] {P : Set X} [DecidablePred (· ∈ P)] (hP : MeasurableSet P) {f : P → Y}
    (hf : Measurable f) :
    Measurable fun x : X ↦ if h : x ∈ P then f ⟨x, h⟩ else 0 := by
  classical
  intro E hE
  have hpre : (fun x : X ↦ if h : x ∈ P then f ⟨x, h⟩ else 0) ⁻¹' E =
      (((↑) : P → X) '' (f ⁻¹' E)) ∪ (if (0 : Y) ∈ E then Pᶜ else ∅) := by
    ext x; by_cases hx : x ∈ P <;> by_cases h0 : (0 : Y) ∈ E <;> simp [hx, h0]
  rw [hpre]
  refine ((MeasurableEmbedding.subtypeVal hP).measurableSet_image.mpr (hf hE)).union ?_
  split_ifs; exacts [hP.compl, MeasurableSet.empty]

private lemma exists_measurable_eigenvectorField_closedBall {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (A : H →L[ℂ] H) (x₀ : H) {r : ℝ} (hr : 0 < r) :
    ∃ g : Circle → H, Measurable g ∧ (∀ μ : Circle, A (g μ) = (μ : ℂ) • g μ) ∧
      (∀ μ : Circle, ‖g μ‖ ≤ ‖x₀‖ + r) ∧
      (∀ μ : Circle, (∃ x ∈ Metric.closedBall x₀ r, A x = (μ : ℂ) • x) →
        g μ ∈ Metric.closedBall x₀ r) := by
  classical
  let ψ : WeakDual ℂ H → H := fun w ↦ (InnerProductSpace.toDual ℂ H).symm w.toStrongDual
  have hψ_inner : ∀ (w : WeakDual ℂ H) (u : H), inner ℂ (ψ w) u = w u := fun w u ↦ by simp [ψ]
  let K : Set (WeakDual ℂ H) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (InnerProductSpace.toDual ℂ H x₀) r
  have hK_cpt : IsCompact K := WeakDual.isCompact_closedBall (InnerProductSpace.toDual ℂ H x₀) r
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_cpt
  have : TopologicalSpace.MetrizableSpace K := WeakDual.metrizable_of_isCompact ℂ H K hK_cpt
  let : MetricSpace K := TopologicalSpace.metrizableSpaceMetric K
  have : CompleteSpace K := completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete
  have : PolishSpace K := inferInstance
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  have hψ_ball : ∀ w : K, ψ w.val ∈ Metric.closedBall x₀ r := fun w ↦ by
    have hw : dist w.val.toStrongDual (InnerProductSpace.toDual ℂ H x₀) ≤ r := w.property
    have hdist : dist (ψ w.val) x₀ = dist w.val.toStrongDual (InnerProductSpace.toDual ℂ H x₀) := by
      simpa [ψ] using (InnerProductSpace.toDual ℂ H).symm.isometry.dist_eq
        w.val.toStrongDual (InnerProductSpace.toDual ℂ H x₀)
    rw [Metric.mem_closedBall, hdist]; exact hw
  let Γ : Set (Circle × K) := {p : Circle × K | A (ψ p.2.val) = (p.1 : ℂ) • ψ p.2.val}
  have hΓ_closed : IsClosed Γ := by
    have hEq : Γ =
        ⋂ u : H, {p : Circle × K | p.2.val (A.adjoint u) = star (p.1 : ℂ) * p.2.val u} := by
      ext ⟨μ, w⟩
      simp only [Γ, Set.mem_ofPred_eq, Set.mem_iInter]
      refine ⟨fun hA u ↦ ?_, fun hall ↦ ext_inner_right ℂ fun u ↦ ?_⟩
      · rw [← hψ_inner w.val (A.adjoint u), ContinuousLinearMap.adjoint_inner_right, hA,
          inner_smul_left, starRingEnd_apply, hψ_inner w.val u]
      · rw [← ContinuousLinearMap.adjoint_inner_right, hψ_inner w.val (A.adjoint u), hall u,
          inner_smul_left, starRingEnd_apply, hψ_inner w.val u]
    rw [hEq]
    refine isClosed_iInter fun u ↦ isClosed_eq
      (WeakDual.continuous_eval (continuous_subtypeVal.comp continuous_snd) (A.adjoint u))
      ((Complex.continuous_conj.comp (continuous_subtypeVal.comp continuous_fst)).mul
        (WeakDual.continuous_eval (continuous_subtypeVal.comp continuous_snd) u))
  let P : Set Circle := Prod.fst '' Γ
  have hP_closed : IsClosed P := (hΓ_closed.isCompact.image continuous_fst).isClosed
  let S : Set (P × K) := (fun q : P × K ↦ (q.1.val, q.2)) ⁻¹' Γ
  have hS_closed : IsClosed S :=
    hΓ_closed.preimage ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨s, hs_meas, hs_mem⟩ := hS_closed.exists_measurable_forall_mem fun μ : P ↦ by
    rcases μ.property with ⟨⟨μ', w⟩, hΓ, rfl⟩
    exact ⟨w, hΓ⟩
  let g : Circle → H := fun μ ↦ if h : μ ∈ P then ψ (s ⟨μ, h⟩).val else 0
  have hg_meas : Measurable g := measurable_of_forall_measurable_inner fun u ↦ by
    have hinner_eq : (fun μ : Circle ↦ inner ℂ u (g μ)) =
        fun μ : Circle ↦ if h : μ ∈ P then star ((s ⟨μ, h⟩).val u) else 0 := by
      ext μ; by_cases h : μ ∈ P
      · simp only [g, h, ↓reduceDIte]; rw [← inner_conj_symm, hψ_inner]; rfl
      · simp [g, h]
    rw [hinner_eq]
    exact measurable_dite_zero hP_closed.measurableSet (f := fun μ : P ↦ star ((s μ).val u))
      (((Complex.continuous_conj.comp
        (WeakDual.continuous_eval continuous_subtypeVal u)).measurable).comp hs_meas)
  refine ⟨g, hg_meas, fun μ ↦ ?_, fun μ ↦ ?_, fun μ ⟨x, hx_ball, hAx⟩ ↦ ?_⟩
  · by_cases h : μ ∈ P
    · simp only [g, h, ↓reduceDIte]; exact hs_mem ⟨μ, h⟩
    · simp [g, h]
  · by_cases h : μ ∈ P
    · have hdist : ‖ψ (s ⟨μ, h⟩).val - x₀‖ ≤ r := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hψ_ball (s ⟨μ, h⟩)
      have htri : ‖ψ (s ⟨μ, h⟩).val‖ ≤ ‖ψ (s ⟨μ, h⟩).val - x₀‖ + ‖x₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (ψ (s ⟨μ, h⟩).val - x₀) x₀
      simp only [g, h, ↓reduceDIte]; linarith
    · simp only [g, h, ↓reduceDIte, norm_zero]; linarith [norm_nonneg x₀]
  · let w : WeakDual ℂ H := StrongDual.toWeakDual (InnerProductSpace.toDual ℂ H x)
    have hwK : w ∈ K := by
      change dist (InnerProductSpace.toDual ℂ H x) (InnerProductSpace.toDual ℂ H x₀) ≤ r
      simpa [Metric.mem_closedBall] using hx_ball
    have hμP : μ ∈ P := ⟨(μ, ⟨w, hwK⟩), by simpa [Γ, ψ, w] using hAx, rfl⟩
    simpa [g, hμP] using hψ_ball (s ⟨μ, hμP⟩)

/-- **Measurable eigenvector field extraction**: let $H$ be a separable complex Hilbert space,
let $A : H \to_L H$ be a continuous linear operator, and let $\sigma$ be a Borel probability
measure on `Circle` such that for every measurable set $S \subseteq \mathrm{Circle}$ with
$\sigma(S) = 1$, the eigenvectors of $A$ with eigenvalues in $S$ span a dense subspace of $H$.
Then there exists a sequence of norm-Borel measurable eigenvector fields
$F : \mathbb{N} \to \mathrm{Circle} \to H$ satisfying $\|F_j(\mu)\| \le 2^{-j}$ and
$A(F_j(\mu)) = \mu \cdot F_j(\mu)$ for all $j, \mu$, such that any $y \in H$ with
$\int_{\mathrm{Circle}} |\langle y, F_j(\mu) \rangle|^2 \, d\sigma(\mu) = 0$ for all $j$ must
vanish. -/
theorem exists_measurable_eigenvectorFields_of_perfectlySpanning
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (A : H →L[ℂ] H) (σ : Measure Circle) [IsProbabilityMeasure σ]
    (hspan : ∀ S : Set Circle, MeasurableSet S → σ S = 1 →
      Dense (Submodule.span ℂ {x : H | ∃ μ ∈ S, A x = (μ : ℂ) • x} : Set H)) :
    ∃ F : ℕ → Circle → H, (∀ j, Measurable (F j)) ∧ (∀ j μ, ‖F j μ‖ ≤ (1 / 2 : ℝ) ^ j) ∧
      (∀ j μ, A (F j μ) = (μ : ℂ) • F j μ) ∧
      (∀ y : H, (∀ j, ∫ μ : Circle, ‖inner ℂ y (F j μ)‖ ^ 2 ∂σ = 0) → y = 0) := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq H
  let rad : ℕ → ℝ := fun n ↦ (1 : ℝ) / (n + 1 : ℝ)
  have hrad_pos : ∀ n : ℕ, 0 < rad n := fun n ↦ by positivity
  choose g hg_meas hg_eig hg_norm hg_ball using fun j : ℕ ↦
    exists_measurable_eigenvectorField_closedBall A (d j.unpair.1) (hrad_pos j.unpair.2)
  let denom : ℕ → ℝ := fun j ↦ ‖d j.unpair.1‖ + rad j.unpair.2
  have hdenom_pos : ∀ j : ℕ, 0 < denom j := fun j ↦
    add_pos_of_nonneg_of_pos (norm_nonneg _) (hrad_pos j.unpair.2)
  let c : ℕ → ℝ := fun j ↦ ((1 / 2 : ℝ) ^ j) / denom j
  have hc_pos : ∀ j : ℕ, 0 < c j := fun j ↦ div_pos (by positivity) (hdenom_pos j)
  let F : ℕ → Circle → H := fun j μ ↦ (c j : ℂ) • g j μ
  have hF_meas : ∀ j, Measurable (F j) := fun j ↦ measurable_const.smul (hg_meas j)
  have hF_norm : ∀ j μ, ‖F j μ‖ ≤ (1 / 2 : ℝ) ^ j := fun j μ ↦ by
    have hnorm_c : ‖(c j : ℂ)‖ = c j := by
      rw [Complex.norm_real, Real.norm_of_nonneg (hc_pos j).le]
    calc
      ‖F j μ‖ = c j * ‖g j μ‖ := by rw [norm_smul, hnorm_c]
      _ ≤ c j * denom j := mul_le_mul_of_nonneg_left (hg_norm j μ) (hc_pos j).le
      _ = (1 / 2 : ℝ) ^ j := div_mul_cancel₀ _ (hdenom_pos j).ne'
  refine ⟨F, hF_meas, hF_norm, fun j μ ↦ ?_, fun y hy ↦ ?_⟩
  · change A ((c j : ℂ) • g j μ) = (μ : ℂ) • ((c j : ℂ) • g j μ)
    rw [map_smul, hg_eig j μ, smul_comm]
  · have hae_zero : ∀ j : ℕ, ∀ᵐ μ ∂σ, inner ℂ y (g j μ) = 0 := fun j ↦ by
      have hint : Integrable (fun μ : Circle ↦ ‖inner ℂ y (F j μ)‖ ^ 2) σ :=
        Integrable.of_bound
          ((((continuous_const.inner continuous_id).norm.pow 2).measurable).comp
            (hF_meas j)).aestronglyMeasurable ((‖y‖ * (1 / 2 : ℝ) ^ j) ^ 2)
          (Eventually.of_forall fun μ ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm y (F j μ)).trans
              (mul_le_mul_of_nonneg_left (hF_norm j μ) (norm_nonneg y))) 2)
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp (hy j)]
        with μ hμ
      have hF0 : inner ℂ y (F j μ) = 0 := norm_eq_zero.mp (by simpa using hμ)
      simp only [F, inner_smul_right, mul_eq_zero] at hF0
      exact hF0.resolve_left (Complex.ofReal_ne_zero.mpr (hc_pos j).ne')
    let N : ℕ → Set Circle := fun j ↦ {μ : Circle | inner ℂ y (g j μ) ≠ 0}
    let S : Set Circle := (⋃ j : ℕ, N j)ᶜ
    have hS_meas : MeasurableSet S := (MeasurableSet.iUnion fun j ↦
      ((continuous_const.inner continuous_id).measurable.comp (hg_meas j))
        (measurableSet_singleton (0 : ℂ)).compl).compl
    have hS_one : σ S = 1 :=
      (prob_compl_eq_zero_iff hS_meas).mp (by simpa [S, N, ae_iff] using hae_zero)
    have hker : {x : H | ∃ μ ∈ S, A x = (μ : ℂ) • x} ⊆ (innerSL ℂ y).ker := by
      rintro x ⟨μ, hμS, hAx⟩; change inner ℂ y x = 0
      refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _))
      have hpos : 0 < ‖y‖ + 1 := by linarith [norm_nonneg y]
      set δ := ε / (‖y‖ + 1)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos (div_pos hε hpos))
      obtain ⟨m, hm⟩ := Metric.mem_closure_range_iff.mp (hd x) (rad n) (hrad_pos n)
      let j := Nat.pair m n
      have hj1 : j.unpair.1 = m := by simp [j]
      have hj2 : j.unpair.2 = n := by simp [j]
      have hg_in : g j μ ∈ Metric.closedBall (d m) (rad n) := by
        simpa [hj1, hj2] using hg_ball j μ
          ⟨x, by rw [hj1, hj2, Metric.mem_closedBall]; exact hm.le, hAx⟩
      have hdist : dist x (g j μ) ≤ δ := by
        have h2 : dist (d m) (g j μ) ≤ rad n := by
          simpa [Metric.mem_closedBall, dist_comm] using hg_in
        have h3 : rad n < δ / 2 := by simpa [rad] using hn
        linarith [dist_triangle x (d m) (g j μ)]
      have hμ_zero : inner ℂ y (g j μ) = 0 := by
        by_contra hne; exact hμS (Set.mem_iUnion.mpr ⟨j, hne⟩)
      have hbd : ‖inner ℂ y x‖ ≤ ‖y‖ * δ := calc
        ‖inner ℂ y x‖ = ‖inner ℂ y (x - g j μ)‖ := by rw [inner_sub_right, hμ_zero, sub_zero]
        _ ≤ ‖y‖ * dist x (g j μ) := by rw [dist_eq_norm]; exact norm_inner_le_norm _ _
        _ ≤ ‖y‖ * δ := mul_le_mul_of_nonneg_left hdist (norm_nonneg y)
      have hle : ‖y‖ * δ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ hpos]; nlinarith [hε, norm_nonneg y]
      linarith
    have huniv : ((innerSL ℂ y).ker : Set H) = Set.univ := Set.eq_univ_of_subset
      ((isClosed_singleton.preimage (innerSL ℂ y).continuous).closure_subset_iff.mpr
        (Submodule.span_le.mpr hker)) (hspan S hS_meas hS_one).closure_eq
    have hy_mem : y ∈ (innerSL ℂ y).ker := by
      change y ∈ ((innerSL ℂ y).ker : Set H); rw [huniv]; trivial
    exact inner_self_eq_zero.mp hy_mem

end MeasurableEigenvectorSelection

/-! ### 5. Concrete Positive and Negative Witnesses -/

section Witnesses

open scoped ComplexOrder

/-- A constant nonzero complex random variable on any probability space is not complex symmetric
Gaussian. -/
theorem not_isComplexSymmetricGaussian_const_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    ¬ IsComplexSymmetricGaussian (fun _ : Ω ↦ (1 : ℂ)) P := fun ⟨_, _, hlaw⟩ ↦ by
  have hint := (hasLaw_re_of_prod hlaw).integral_eq; simp [integral_id_gaussianReal] at hint

/-- A real standard Gaussian random variable viewed in $\mathbb{C}$ via
$(\cdot : \mathbb{R} \to \mathbb{C})$ is not complex symmetric Gaussian, since its real and
imaginary parts have unequal variances ($1 \ne 0$). -/
theorem not_isComplexSymmetricGaussian_ofReal_gaussianReal :
    ¬ IsComplexSymmetricGaussian (fun x : ℝ ↦ (x : ℂ)) (gaussianReal 0 1) := fun ⟨_, v, hlaw⟩ ↦ by
  have h1 : gaussianReal 0 1 = gaussianReal 0 v := by simpa using (hasLaw_re_of_prod hlaw).map_eq
  have h0 : Measure.dirac (0 : ℝ) = gaussianReal 0 v := by
    simpa [Measure.map_const] using (hasLaw_im_of_prod hlaw).map_eq
  have hvar := congrArg (fun μ : Measure ℝ ↦ variance (id : ℝ → ℝ) μ) (h1.trans h0.symm)
  simp [variance_id_gaussianReal] at hvar

/-- The standard circularly symmetric complex Gaussian measure `stdComplexGaussianMeasure` on
$\mathbb{C}$ is a (non-degenerate) complex Gaussian measure. -/
theorem isComplexGaussianMeasure_stdComplexGaussianMeasure :
    IsComplexGaussianMeasure ProbabilityTheory.stdComplexGaussianMeasure := by
  rw [isComplexGaussianMeasure_iff_inner_left]
  refine ⟨inferInstance, fun x ↦ ?_⟩
  have hcont : Continuous (fun y : ℂ ↦ inner ℂ x y) := continuous_const.inner continuous_id
  have hmeas_pair : Measurable (fun y : ℂ ↦ ((inner ℂ x y).re, (inner ℂ x y).im)) :=
    ((Complex.continuous_re.comp hcont).prodMk (Complex.continuous_im.comp hcont)).measurable
  refine ⟨hcont.measurable.aemeasurable, (‖x‖ ^ 2 / 2).toNNReal, hmeas_pair.aemeasurable, ?_⟩
  let L : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ star x
  have haff := TauCeti.Probability.map_affine_properComplexGaussianMeasure
    (0 : Fin 1 → ℂ) (C := (1 : Matrix (Fin 1) (Fin 1) ℂ)) Matrix.PosSemidef.one L 0
  have hC_psd : (L * (1 : Matrix (Fin 1) (Fin 1) ℂ) * L.conjTranspose).PosSemidef := by
    simpa using Matrix.PosSemidef.one.mul_mul_conjTranspose_same L
  have hreim := TauCeti.Probability.map_re_im_sub_eval_properComplexGaussianMeasure
    (0 : Fin 1 → ℂ) hC_psd (0 : Fin 1)
  have hdiag : ((L * L.conjTranspose) 0 0).re = ‖x‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [L, Matrix.mul_apply]
  rw [stdComplexGaussianMeasure_def, Measure.map_map hmeas_pair (measurable_pi_apply 0)]
  have hpoint : ∀ w : Fin 1 → ℂ, inner ℂ x (w 0) = (L.mulVec w + 0) 0 - 0 := fun w ↦ by
    simp [L, Matrix.mulVec, dotProduct, mul_comm]
  have hcomp_eq : ((fun y : ℂ ↦ ((inner ℂ x y).re, (inner ℂ x y).im)) ∘ fun w : Fin 1 → ℂ ↦ w 0) =
      (fun z : Fin 1 → ℂ ↦ ((z 0 - 0).re, (z 0 - 0).im)) ∘ (fun w : Fin 1 → ℂ ↦ L.mulVec w + 0) :=
    by ext w <;> simp only [Function.comp_apply, hpoint w]
  rw [hcomp_eq, ← Measure.map_map (by fun_prop) (by fun_prop), haff]
  simpa [Matrix.mul_one, hdiag] using hreim

/-- The Dirac mass $\delta_1$ on $\mathbb{C}$ is not a complex Gaussian measure. -/
theorem not_isComplexGaussianMeasure_dirac_one :
    ¬ IsComplexGaussianMeasure (Measure.dirac (1 : ℂ)) := fun hm ↦ by
  rcases hm.2 (1 : ℂ) with ⟨_, _, hlaw⟩
  have hint := (hasLaw_re_of_prod hlaw).integral_eq; simp [integral_id_gaussianReal] at hint

/-- The identity operator on $\mathbb{C}$ does not have a perfectly spanning set of unimodular
eigenvectors, since its only unimodular eigenvalue is $1$ and any atomless probability measure
assigns measure $1$ to $\mathrm{Circle} \setminus \{1\}$. -/
theorem not_hasPerfectlySpanningUnimodularEigenvectors_id :
    ¬ HasPerfectlySpanningUnimodularEigenvectors (ContinuousLinearMap.id ℂ ℂ) := by
  rintro ⟨σ, hprob, hnull, hspan⟩
  let S : Set Circle := {(1 : Circle)}ᶜ
  have hS_meas : MeasurableSet S := (measurableSet_singleton (1 : Circle)).compl
  have hS_one : σ S = 1 := (prob_compl_eq_zero_iff hS_meas).mp (by simp [S])
  have hsub : {x : ℂ | ∃ μ ∈ S, ContinuousLinearMap.id ℂ ℂ x = (μ : ℂ) • x} ⊆ {0} := by
    rintro x ⟨μ, hμS, hx⟩
    have h0 : (1 - (μ : ℂ)) * x = 0 := by
      have hx' : x = (μ : ℂ) * x := by simpa using hx
      linear_combination hx'
    exact (mul_eq_zero.mp h0).resolve_left
      (sub_ne_zero.mpr (Ne.symm fun h ↦ hμS (Circle.coe_injective h)))
  have hdense := hspan S hS_meas hS_one
  rw [le_bot_iff.mp (Submodule.span_le.mpr hsub)] at hdense
  have h1mem : (1 : ℂ) ∈ closure ({(0 : ℂ)} : Set ℂ) := by
    change (1 : ℂ) ∈ closure ((⊥ : Submodule ℂ ℂ) : Set ℂ); rw [hdense.closure_eq]; trivial
  rw [isClosed_singleton.closure_eq] at h1mem
  exact one_ne_zero h1mem

private noncomputable def twoMulBackwardShift :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  let f : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    { toFun := fun x ↦ ⟨fun n ↦ 2 * x (n + 1), by
        change Memℓp (fun n ↦ 2 * x (n + 1)) 2; rw [memℓp_gen_iff h2pos]
        refine (((summable_nat_add_iff 1).mpr ((memℓp_gen_iff h2pos).mp (lp.memℓp x))).mul_left
          ((2 : ℝ) ^ (2 : ℝ≥0∞).toReal)).congr fun n ↦ by simp; ring⟩
      map_add' := fun x y ↦ by
        ext n; change 2 * (x (n + 1) + y (n + 1)) = 2 * x (n + 1) + 2 * y (n + 1); ring
      map_smul' := fun c x ↦ by
        ext n; change 2 * (c * x (n + 1)) = c * (2 * x (n + 1)); ring }
  f.mkContinuous 2 fun x ↦ by
    have hsum_x : Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
      simpa using (memℓp_gen_iff h2pos).mp (lp.memℓp x)
    have h1 : ‖f x‖ ^ 2 = ∑' n : ℕ, ‖(2 : ℂ) * x (n + 1)‖ ^ 2 := by
      simpa [f] using lp.norm_rpow_eq_tsum h2pos (f x)
    have h2 : ‖x‖ ^ 2 = ∑' n : ℕ, ‖x n‖ ^ 2 := by simpa using lp.norm_rpow_eq_tsum h2pos x
    have htail : ∑' n : ℕ, ‖x (n + 1)‖ ^ 2 ≤ ∑' n : ℕ, ‖x n‖ ^ 2 := by
      rw [hsum_x.tsum_eq_zero_add]; linarith [sq_nonneg ‖x 0‖]
    have hnorm : ‖f x‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := calc
      ‖f x‖ ^ 2 = ∑' n : ℕ, 4 * ‖x (n + 1)‖ ^ 2 := by rw [h1]; congr 1; ext n; simp; ring
      _ = 4 * ∑' n : ℕ, ‖x (n + 1)‖ ^ 2 := tsum_mul_left
      _ ≤ 4 * ∑' n : ℕ, ‖x n‖ ^ 2 := by linarith
      _ = (2 * ‖x‖) ^ 2 := by rw [← h2]; ring
    nlinarith [norm_nonneg (f x), norm_nonneg x]

/-- Genuine infinite-dimensional positive witness: on the separable complex Hilbert space
$\ell^2(\mathbb{N}, \mathbb{C})$, twice the backward shift has a perfectly spanning set of
unimodular eigenvectors. -/
theorem exists_hasPerfectlySpanningUnimodularEigenvectors :
    ∃ A : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      HasPerfectlySpanningUnimodularEigenvectors A := by
  refine ⟨twoMulBackwardShift,
    hasPerfectlySpanningUnimodularEigenvectors_of_forall_dense fun D hD ↦ ?_⟩
  let eig : Circle → lp (fun _ : ℕ ↦ ℂ) 2 := fun μ ↦
    ⟨fun n ↦ ((μ : ℂ) / 2) ^ n, by
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      refine (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).congr
        fun n ↦ ?_
      have hnorm : ‖((μ : ℂ) / 2) ^ n‖ = (1 / 2 : ℝ) ^ n := by simp [norm_pow, Circle.norm_coe]
      rw [show (2 : ℝ≥0∞).toReal = (2 : ℕ) by norm_num, Real.rpow_natCast, hnorm,
        ← pow_mul, mul_comm, pow_mul]; norm_num⟩
  have heig_eq : ∀ μ : Circle, twoMulBackwardShift (eig μ) = (μ : ℂ) • eig μ := fun μ ↦ by
    ext n; change (2 : ℂ) * ((μ : ℂ) / 2) ^ (n + 1) = (μ : ℂ) * ((μ : ℂ) / 2) ^ n
    rw [pow_succ']; ring
  let V : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    Submodule.span ℂ {x : lp (fun _ : ℕ ↦ ℂ) 2 | ∃ μ ∈ D, twoMulBackwardShift x = (μ : ℂ) • x}
  suffices hbot : Vᗮ = ⊥ by
    have htop : V.topologicalClosure = ⊤ := by
      rw [← Submodule.orthogonal_orthogonal_eq_closure, hbot]; exact Submodule.bot_orthogonal_eq_top
    intro x; change x ∈ (V.topologicalClosure : Set (lp (fun _ : ℕ ↦ ℂ) 2)); rw [htop]; trivial
  rw [Submodule.eq_bot_iff]; intro y hy
  let c : ℕ → ℂ := fun n ↦ star (y n) / (2 : ℂ) ^ n
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : (2 : ℝ≥0∞) ≤ p.radius := ENNReal.le_of_forall_nnreal_lt fun r hr ↦
    FormalMultilinearSeries.le_radius_of_bound p ‖y‖ fun n ↦ by
      have hr2 : (r : ℝ) < 2 := by exact_mod_cast hr
      have hyn : ‖y n‖ ≤ ‖y‖ := lp.norm_apply_le_norm (by norm_num) y n
      have hnorm_p : ‖p n‖ = ‖y n‖ / (2 : ℝ) ^ n := by simp [p, c, norm_pow]
      rw [hnorm_p]
      calc
        ‖y n‖ / (2 : ℝ) ^ n * (r : ℝ) ^ n = ‖y n‖ * ((r : ℝ) / 2) ^ n := by rw [div_pow]; ring
        _ ≤ ‖y‖ * 1 := mul_le_mul hyn (pow_le_one₀ (by positivity) (by linarith))
          (by positivity) (norm_nonneg y)
        _ = ‖y‖ := mul_one _
  have hps : HasFPowerSeriesOnBall p.sum p 0 2 :=
    (p.hasFPowerSeriesOnBall (lt_of_lt_of_le (by norm_num) hrad)).mono (by norm_num) hrad
  have han : AnalyticOnNhd ℂ p.sum (Metric.ball (0 : ℂ) 2) := by
    have hball_eq : Metric.eball (0 : ℂ) 2 = Metric.ball (0 : ℂ) 2 := by
      simpa using Metric.eball_coe (x := (0 : ℂ)) (ε := (2 : ℝ≥0))
    simpa only [hball_eq] using hps.analyticOnNhd
  have hsum_zero : ∀ μ ∈ D, p.sum (μ : ℂ) = 0 := fun μ hμD ↦ by
    have h0 : inner ℂ y (eig μ) = 0 := inner_eq_zero_symm.mp
      ((Submodule.mem_orthogonal V y).mp hy (eig μ) (Submodule.subset_span ⟨μ, hμD, heig_eq μ⟩))
    rw [← h0, lp.inner_eq_tsum]; change FormalMultilinearSeries.ofScalarsSum c (μ : ℂ) = _
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    refine tsum_congr fun n ↦ ?_
    simp only [c, eig, smul_eq_mul, div_pow]
    change (star (y n) / (2 : ℂ) ^ n) * (μ : ℂ) ^ n = ((μ : ℂ) ^ n / (2 : ℂ) ^ n) * star (y n)
    ring
  have hmem_clos : (1 : ℂ) ∈ closure ({z : ℂ | p.sum z = 0} \ {(1 : ℂ)}) := by
    rw [Metric.mem_closure_iff]; intro ε hε
    have : (𝓝[≠] (1 : Circle)).NeBot := circle_nhdsWithin_ne_one_neBot
    have hne : (Metric.ball (1 : Circle) ε ∩ {(1 : Circle)}ᶜ).Nonempty := by
      rw [Set.inter_comm]
      exact Filter.nonempty_of_mem (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds 1 hε))
    obtain ⟨μ, hμU, hμD⟩ :=
      (dense_iff_inter_open.mp hD) _ (Metric.isOpen_ball.sdiff isClosed_singleton) hne
    refine ⟨(μ : ℂ), ⟨hsum_zero μ hμD, fun hEq ↦ hμU.2 (Circle.coe_injective hEq)⟩, ?_⟩
    rw [dist_comm]; exact hμU.1
  have hzero_ball : Set.EqOn p.sum 0 (Metric.ball (0 : ℂ) 2) :=
    han.eqOn_zero_of_preconnected_of_mem_closure (convex_ball (0 : ℂ) 2).isPreconnected
      (by simp [Metric.mem_ball]) hmem_clos
  have hc0 : c = 0 := (FormalMultilinearSeries.ofScalars_series_eq_zero (E := ℂ)).mp
    (hps.hasFPowerSeriesAt.eq_zero_of_eventually
      (Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) (by norm_num)) hzero_ball))
  ext n
  have hstar : star (y n) = 0 :=
    (div_eq_zero_iff.mp (congrFun hc0 n)).resolve_right (pow_ne_zero n two_ne_zero)
  simpa using congrArg star hstar

end Witnesses

end Dynamics
