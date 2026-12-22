/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import PaperLib.Analysis.PositiveDefinite.KernelMeanEmbedding
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import TauCeti.Analysis.Bochner.BochnerTheorem

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.VectorMeasure.Operations
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov

/-!
# Characteristic Kernels, Kernel Mean Embeddings, and Bochner Full-Support Criterion

This module develops the integral strict positive-definiteness (ISPD) theory of bounded measurable
positive-semidefinite kernels on measurable spaces via finite signed measures (`SignedMeasure`),
connecting the kernel double integral $\iint k(x, x')\,\mathrm{d}s(x)\,\mathrm{d}s(x')$ to the
squared Hilbert norm of the Bochner kernel mean embedding in the reproducing kernel Hilbert space
(RKHS), and proving the Sriperumbudur--Gretton--Fukumizu--Sch\"olkopf--Lanckriet full-support
spectral characterization of characteristic translation-invariant kernels on finite-dimensional
real inner-product spaces.

## Main declarations

* `MeasureTheory.SignedMeasure.totalMass`, `MeasureTheory.SignedMeasure.isZeroMass`: total mass
  $s(\mathrm{univ})$ and zero-mass predicate for finite signed measures.
* `MeasureTheory.SignedMeasure.kernelQuadForm`: the kernel quadratic form
  $\iint k(x, x')\,\mathrm{d}s(x)\,\mathrm{d}s(x')$ computed via the Jordan decomposition of `s`.
* `MeasureTheory.SignedMeasure.IsFIspdKernel`, `MeasureTheory.SignedMeasure.IsCharacteristicKernel`,
  `MeasureTheory.SignedMeasure.IsC0UniversalKernel`: integral strict positive-definiteness relative
  to a family of signed measures, characteristic kernels, and $c_0$-universal kernels.
* `MeasureTheory.SignedMeasure.rkhsMeanEmbed`,
  `MeasureTheory.SignedMeasure.kernelQuadForm_eq_norm_rkhsMeanEmbed_sq`,
  `MeasureTheory.SignedMeasure.isFIspdKernel_iff_rkhsMeanEmbed_injective`: Bochner kernel mean
  embedding in any scalar RKHS `H` with kernel `k` and its squared-norm identity.
* `MeasureTheory.SignedMeasure.signedFourierTransform`,
  `MeasureTheory.SignedMeasure.kernelQuadForm_translationInvariant_eq`,
  `MeasureTheory.SignedMeasure.isCharacteristicKernel_translationInvariant_iff_support_eq_univ`:
  spectral quadratic-form identity and full-support characterization of characteristic continuous
  bounded translation-invariant kernels on nontrivial finite-dimensional real inner-product spaces.

## References

* Zoltán Szabó, Bharath K. Sriperumbudur, *Characteristic and Universal Tensor Product Kernels*,
  arXiv:1708.08157 (2018) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory
open scoped Topology FourierTransform ENNReal NNReal InnerProductSpace ComplexOrder

namespace MeasureTheory.SignedMeasure

section BasicDefs

variable {X : Type*} [MeasurableSpace X]

/-- Total mass $s(\mathrm{univ})$ of a finite signed measure `s`. -/
@[expose] def totalMass (s : SignedMeasure X) : ℝ := s Set.univ

lemma totalMass_def (s : SignedMeasure X) : totalMass s = s Set.univ := rfl

@[simp]
lemma totalMass_zero : totalMass (0 : SignedMeasure X) = 0 := by
  simp [totalMass]

@[simp]
lemma totalMass_add (s t : SignedMeasure X) : totalMass (s + t) = totalMass s + totalMass t := by
  simp [totalMass]

@[simp]
lemma totalMass_neg (s : SignedMeasure X) : totalMass (-s) = -totalMass s := by
  simp [totalMass]

@[simp]
lemma totalMass_sub (s t : SignedMeasure X) : totalMass (s - t) = totalMass s - totalMass t := by
  simp [totalMass]

@[simp]
lemma totalMass_smul (c : ℝ) (s : SignedMeasure X) : totalMass (c • s) = c * totalMass s := by
  simp [totalMass]

/-- Predicate asserting that a finite signed measure `s` has zero total mass $s(\mathrm{univ}) = 0$.
-/
def isZeroMass (s : SignedMeasure X) : Prop := totalMass s = 0

lemma isZeroMass_iff (s : SignedMeasure X) : isZeroMass s ↔ s Set.univ = 0 := Iff.rfl

@[simp]
lemma isZeroMass_zero : isZeroMass (0 : SignedMeasure X) := totalMass_zero

lemma isZeroMass_sub_of_probMeasure (P Q : ProbabilityMeasure X) :
    isZeroMass ((P : Measure X).toSignedMeasure - (Q : Measure X).toSignedMeasure) := by
  simp [isZeroMass, totalMass, Measure.toSignedMeasure_apply]

/-- The kernel quadratic form $\iint_{X \times X} k(x, x')\,\mathrm{d}s(x)\,\mathrm{d}s(x')$
for a scalar kernel `k : X → X → ℝ` and a finite signed measure `s`, defined via the Jordan
decomposition $s = s^+ - s^-$. -/
@[expose] noncomputable def kernelQuadForm (k : X → X → ℝ) (s : SignedMeasure X) : ℝ :=
  let j := s.toJordanDecomposition
  (∫ x, ∫ x', k x x' ∂j.posPart ∂j.posPart) -
    (∫ x, ∫ x', k x x' ∂j.negPart ∂j.posPart) -
    (∫ x, ∫ x', k x x' ∂j.posPart ∂j.negPart) +
    (∫ x, ∫ x', k x x' ∂j.negPart ∂j.negPart)

lemma kernelQuadForm_def (k : X → X → ℝ) (s : SignedMeasure X) :
    kernelQuadForm k s =
      let j := s.toJordanDecomposition
      (∫ x, ∫ x', k x x' ∂j.posPart ∂j.posPart) -
        (∫ x, ∫ x', k x x' ∂j.negPart ∂j.posPart) -
        (∫ x, ∫ x', k x x' ∂j.posPart ∂j.negPart) +
        (∫ x, ∫ x', k x x' ∂j.negPart ∂j.negPart) := rfl

@[simp]
lemma kernelQuadForm_zero (k : X → X → ℝ) : kernelQuadForm k (0 : SignedMeasure X) = 0 := by
  simp [kernelQuadForm, SignedMeasure.toJordanDecomposition_zero,
    JordanDecomposition.zero_posPart, JordanDecomposition.zero_negPart]

@[simp]
lemma kernelQuadForm_neg (k : X → X → ℝ) (s : SignedMeasure X) :
    kernelQuadForm k (-s) = kernelQuadForm k s := by
  simp only [kernelQuadForm, SignedMeasure.toJordanDecomposition_neg,
    JordanDecomposition.neg_posPart, JordanDecomposition.neg_negPart]
  ring

private lemma integrable_kernel_of_bounded {k : X → X → ℝ}
    (hmeas : Measurable (Function.uncurry k)) {C : ℝ} (hbdd : ∀ x y, |k x y| ≤ C)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (Function.uncurry k) (μ.prod ν) := by
  refine Integrable.of_bound hmeas.aestronglyMeasurable C ?_
  filter_upwards with p
  exact hbdd p.1 p.2

private lemma integrable_kernel_right {k : X → X → ℝ}
    (hmeas : Measurable (Function.uncurry k)) {C : ℝ} (hbdd : ∀ x y, |k x y| ≤ C)
    (ν : Measure X) [IsFiniteMeasure ν] (x : X) :
    Integrable (fun y ↦ k x y) ν := by
  refine Integrable.of_bound
    (hmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable C ?_
  filter_upwards with y
  exact hbdd x y

private lemma toSignedMeasure_eq_iff {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    μ.toSignedMeasure = ν.toSignedMeasure ↔ μ = ν := by
  constructor
  · intro h
    ext E hE
    have hE' : μ.toSignedMeasure E = ν.toSignedMeasure E := by rw [h]
    simp only [Measure.toSignedMeasure_apply, hE, ↓reduceIte, measureReal_def] at hE'
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ E) (measure_ne_top ν E)).mp hE'
  · rintro rfl
    rfl

/-- Decomposition of the kernel quadratic form on a difference of two finite measures
`μ.toSignedMeasure - ν.toSignedMeasure` into the four double integrals over `μ` and `ν`. -/
theorem kernelQuadForm_toSignedMeasure_sub {k : X → X → ℝ}
    (hmeas : Measurable (Function.uncurry k)) {C : ℝ} (hbdd : ∀ x y, |k x y| ≤ C)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    kernelQuadForm k (μ.toSignedMeasure - ν.toSignedMeasure) =
      (∫ x, ∫ x', k x x' ∂μ ∂μ) - (∫ x, ∫ x', k x x' ∂ν ∂μ) -
      (∫ x, ∫ x', k x x' ∂μ ∂ν) + (∫ x, ∫ x', k x x' ∂ν ∂ν) := by
  set s := μ.toSignedMeasure - ν.toSignedMeasure
  set j := s.toJordanDecomposition
  have hs_eq : j.posPart.toSignedMeasure - j.negPart.toSignedMeasure =
      μ.toSignedMeasure - ν.toSignedMeasure := s.toSignedMeasure_toJordanDecomposition
  have hmeasure_eq : j.posPart + ν = j.negPart + μ := by
    refine toSignedMeasure_eq_iff.mp ?_
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add,
      add_comm j.negPart.toSignedMeasure]
    exact sub_eq_sub_iff_add_eq_add.mp hs_eq
  have hint_right (α β : Measure X) [IsFiniteMeasure α] [IsFiniteMeasure β] :
      Integrable (fun x ↦ ∫ x', k x x' ∂β) α :=
    (integrable_kernel_of_bounded hmeas hbdd α β).integral_prod_left
  have hinner (x : X) :
      (∫ x', k x x' ∂j.posPart) - (∫ x', k x x' ∂j.negPart) =
      (∫ x', k x x' ∂μ) - (∫ x', k x x' ∂ν) := by
    have hsum : (∫ x', k x x' ∂(j.posPart + ν)) = (∫ x', k x x' ∂(j.negPart + μ)) := by
      rw [hmeasure_eq]
    rw [integral_add_measure (integrable_kernel_right hmeas hbdd _ x)
          (integrable_kernel_right hmeas hbdd _ x),
        integral_add_measure (integrable_kernel_right hmeas hbdd _ x)
          (integrable_kernel_right hmeas hbdd _ x)] at hsum
    linarith
  have houter (γ : Measure X) [IsFiniteMeasure γ] :
      (∫ x, ∫ x', k x x' ∂j.posPart ∂γ) - (∫ x, ∫ x', k x x' ∂j.negPart ∂γ) =
      (∫ x, ∫ x', k x x' ∂μ ∂γ) - (∫ x, ∫ x', k x x' ∂ν ∂γ) := by
    rw [← integral_sub (hint_right γ j.posPart) (hint_right γ j.negPart),
      ← integral_sub (hint_right γ μ) (hint_right γ ν)]
    exact integral_congr_ae (ae_of_all _ hinner)
  have houter2 (γ : Measure X) [IsFiniteMeasure γ] :
      (∫ x, ∫ x', k x x' ∂γ ∂j.posPart) - (∫ x, ∫ x', k x x' ∂γ ∂j.negPart) =
      (∫ x, ∫ x', k x x' ∂γ ∂μ) - (∫ x, ∫ x', k x x' ∂γ ∂ν) := by
    have hsum : (∫ x, ∫ x', k x x' ∂γ ∂(j.posPart + ν)) =
        (∫ x, ∫ x', k x x' ∂γ ∂(j.negPart + μ)) := by
      rw [hmeasure_eq]
    rw [integral_add_measure (hint_right _ _) (hint_right _ _),
      integral_add_measure (hint_right _ _) (hint_right _ _)] at hsum
    linarith
  have hj_pos := houter j.posPart
  have hj_neg := houter j.negPart
  have hμ_out := houter2 μ
  have hν_out := houter2 ν
  change (∫ x, ∫ x', k x x' ∂j.posPart ∂j.posPart) -
    (∫ x, ∫ x', k x x' ∂j.negPart ∂j.posPart) -
    (∫ x, ∫ x', k x x' ∂j.posPart ∂j.negPart) +
    (∫ x, ∫ x', k x x' ∂j.negPart ∂j.negPart) = _
  linarith

/-- A kernel `k : X → X → ℝ` is $\mathcal{F}$-integrally strictly positive-definite
($\mathcal{F}$-ispd) for a class $\mathcal{F}$ of finite signed measures if
$\iint k(x, x')\,\mathrm{d}s(x)\,\mathrm{d}s(x') > 0$ for every nonzero $s \in \mathcal{F}$. -/
def IsFIspdKernel (k : X → X → ℝ) (ℱ : Set (SignedMeasure X)) : Prop :=
  ∀ s ∈ ℱ, s ≠ 0 → 0 < kernelQuadForm k s

lemma isFIspdKernel_def (k : X → X → ℝ) (ℱ : Set (SignedMeasure X)) :
    IsFIspdKernel k ℱ ↔ ∀ s ∈ ℱ, s ≠ 0 → 0 < kernelQuadForm k s := Iff.rfl

lemma IsFIspdKernel.mono {k : X → X → ℝ} {ℱ₁ ℱ₂ : Set (SignedMeasure X)}
    (h : IsFIspdKernel k ℱ₂) (hsub : ℱ₁ ⊆ ℱ₂) : IsFIspdKernel k ℱ₁ :=
  fun s hs hne ↦ h s (hsub hs) hne

/-- A kernel `k : X → X → ℝ` is *characteristic* if it is $\mathcal{F}$-ispd for the class
$\{s \in \mathscr{M}_b(X) : s(X) = 0\}$ of zero-mass finite signed measures. -/
def IsCharacteristicKernel (k : X → X → ℝ) : Prop :=
  IsFIspdKernel k {s : SignedMeasure X | isZeroMass s}

lemma isCharacteristicKernel_def (k : X → X → ℝ) :
    IsCharacteristicKernel k ↔
      ∀ s : SignedMeasure X, isZeroMass s → s ≠ 0 → 0 < kernelQuadForm k s :=
  Iff.rfl

/-- A kernel `k : X → X → ℝ` is *$c_0$-universal* in the signed-measure sense (strictly integrally
positive-definite on all finite signed measures) if
$\iint k(x, x')\,\mathrm{d}s(x)\,\mathrm{d}s(x') > 0$ for every nonzero $s \in \mathscr{M}_b(X)$
(distinct from the topological $C_0$-density predicate `PositiveDefinite.IsC0DenseKernel`). -/
def IsC0UniversalKernel (k : X → X → ℝ) : Prop :=
  IsFIspdKernel k Set.univ

lemma isC0UniversalKernel_def (k : X → X → ℝ) :
    IsC0UniversalKernel k ↔ ∀ s : SignedMeasure X, s ≠ 0 → 0 < kernelQuadForm k s := by
  simp [IsC0UniversalKernel, IsFIspdKernel]

lemma IsC0UniversalKernel.isCharacteristicKernel {k : X → X → ℝ}
    (h : IsC0UniversalKernel k) : IsCharacteristicKernel k :=
  h.mono (Set.subset_univ _)

end BasicDefs

section RKHSBridge

variable {X : Type*} [MeasurableSpace X]

/-- Kernel mean embedding $\mu_k(s) \in H$ of a finite signed measure `s` into a real scalar RKHS
`H` with reproducing kernel `k`, factored via `RKHS.meanEmbedding` over the Jordan decomposition
$s = s^+ - s^-$. -/
@[expose] noncomputable def rkhsMeanEmbed (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] (s : SignedMeasure X) : H :=
  let j := s.toJordanDecomposition
  RKHS.meanEmbedding H j.posPart - RKHS.meanEmbedding H j.negPart

lemma rkhsMeanEmbed_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] (s : SignedMeasure X) :
    rkhsMeanEmbed H s =
      let j := s.toJordanDecomposition
      (∫ x, RKHS.kerFun H x 1 ∂j.posPart) - (∫ x, RKHS.kerFun H x 1 ∂j.negPart) := rfl

/-- **RKHS norm-squared identity.** For any bounded kernel `k` represented by a scalar RKHS `H`
whose feature map $x \mapsto k(\cdot, x)$ is strongly measurable, the signed-measure kernel
quadratic form equals the squared Hilbert norm of the Bochner kernel mean embedding:
$\iint k(x, x')\,\mathrm{d}s(x)\,\mathrm{d}s(x') = \|\mu_k(s)\|_H^2$. -/
theorem kernelQuadForm_eq_norm_rkhsMeanEmbed_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ}
    (hker : ∀ x y, RKHS.kernel H x y 1 = k x y)
    (hsm : StronglyMeasurable fun x : X ↦ RKHS.kerFun H x 1)
    {C : ℝ} (hbdd : ∀ x y, |k x y| ≤ C) (s : SignedMeasure X) :
    kernelQuadForm k s = ‖rkhsMeanEmbed H s‖ ^ 2 := by
  set j := s.toJordanDecomposition
  have hsm' : StronglyMeasurable (RKHS.featureMap H) := by
    rw [show RKHS.featureMap H = fun x ↦ RKHS.kerFun H x 1 from funext (RKHS.featureMap_def H)]
    exact hsm
  have hbdd_diag : ∀ x : X, RKHS.kernel H x x 1 ≤ C := fun x ↦ by
    rw [hker x x]
    exact le_trans (le_abs_self _) (hbdd x x)
  have hp : Integrable (RKHS.featureMap H) j.posPart :=
    RKHS.integrable_featureMap_of_bounded hsm' hbdd_diag j.posPart
  have hn : Integrable (RKHS.featureMap H) j.negPart :=
    RKHS.integrable_featureMap_of_bounded hsm' hbdd_diag j.negPart
  have hsymm : ∀ x y : X, k x y = k y x := fun x y ↦ by
    rw [← hker x y, ← hker y x, ← RKHS.featureMap_inner_featureMap,
      ← RKHS.featureMap_inner_featureMap, real_inner_comm]
  have hinner (μ ν : Measure X) (hμ : Integrable (RKHS.featureMap H) μ)
      (hν : Integrable (RKHS.featureMap H) ν) :
      ⟪RKHS.meanEmbedding H μ, RKHS.meanEmbedding H ν⟫_ℝ = ∫ y, ∫ x, k y x ∂μ ∂ν := by
    rw [RKHS.inner_meanEmbedding_eq_double_integral hμ hν]
    refine integral_congr_ae (ae_of_all _ fun y ↦ integral_congr_ae (ae_of_all _ fun x ↦ ?_))
    dsimp only
    rw [hker x y, hsymm x y]
  set u := RKHS.meanEmbedding H j.posPart
  set v := RKHS.meanEmbedding H j.negPart
  change kernelQuadForm k s = ‖u - v‖ ^ 2
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    hinner j.posPart j.posPart hp hp, hinner j.posPart j.negPart hp hn,
    hinner j.negPart j.posPart hn hp, hinner j.negPart j.negPart hn hn, kernelQuadForm_def]
  dsimp only [j]
  ring

/-- Equivalence between `IsFIspdKernel k ℱ` and injectivity of the RKHS kernel mean embedding
`rkhsMeanEmbed H` on `ℱ` (`rkhsMeanEmbed H s = 0 → s = 0` for `s ∈ ℱ`). -/
theorem isFIspdKernel_iff_rkhsMeanEmbed_injective {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ}
    (hker : ∀ x y, RKHS.kernel H x y 1 = k x y)
    (hsm : StronglyMeasurable fun x : X ↦ RKHS.kerFun H x 1)
    {C : ℝ} (hbdd : ∀ x y, |k x y| ≤ C) (ℱ : Set (SignedMeasure X)) :
    IsFIspdKernel k ℱ ↔ ∀ s ∈ ℱ, rkhsMeanEmbed H s = 0 → s = 0 := by
  constructor
  · intro h s hs hzero
    by_contra hne
    have hpos := h s hs hne
    rw [kernelQuadForm_eq_norm_rkhsMeanEmbed_sq hker hsm hbdd s, hzero, norm_zero] at hpos
    linarith
  · intro hinj s hs hne
    rw [kernelQuadForm_eq_norm_rkhsMeanEmbed_sq hker hsm hbdd s]
    have hne0 : rkhsMeanEmbed H s ≠ 0 := fun h0 ↦ hne (hinj s hs h0)
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne0)

end RKHSBridge

section BochnerSupportCriterion

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Fourier--Stieltjes transform $\widehat{s}(q) = \int_V e^{-2\pi i \langle q, x\rangle}\,
\mathrm{d}s(x)$ of a finite signed measure `s` on a finite-dimensional real inner-product space
`V`. -/
@[expose] noncomputable def signedFourierTransform (s : SignedMeasure V) (q : V) : ℂ :=
  let j := s.toJordanDecomposition
  (∫ x, TauCeti.fourierAtom q x ∂j.posPart) - (∫ x, TauCeti.fourierAtom q x ∂j.negPart)

omit [FiniteDimensional ℝ V] [BorelSpace V] in
lemma signedFourierTransform_def (s : SignedMeasure V) (q : V) :
    signedFourierTransform s q =
      let j := s.toJordanDecomposition
      (∫ x, TauCeti.fourierAtom q x ∂j.posPart) - (∫ x, TauCeti.fourierAtom q x ∂j.negPart) := rfl

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private lemma continuous_fourierAtom_prod :
    Continuous fun p : V × V ↦ TauCeti.fourierAtom p.1 p.2 :=
  (TauCeti.contDiff_uncurry_fourierAtom (n := 0)).continuous

omit [FiniteDimensional ℝ V] in
private lemma continuous_signedFourierTransform (s : SignedMeasure V) :
    Continuous (signedFourierTransform s) := by
  unfold signedFourierTransform
  refine Continuous.sub ?_ ?_
  · refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const _) ?_
    · exact fun q ↦ (TauCeti.continuous_fourierAtom q).aestronglyMeasurable
    · exact fun q ↦ ae_of_all _ fun x ↦ by rw [TauCeti.norm_fourierAtom]
    · exact ae_of_all _ fun x ↦
        continuous_fourierAtom_prod.comp (continuous_id.prodMk continuous_const)
  · refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const _) ?_
    · exact fun q ↦ (TauCeti.continuous_fourierAtom q).aestronglyMeasurable
    · exact fun q ↦ ae_of_all _ fun x ↦ by rw [TauCeti.norm_fourierAtom]
    · exact ae_of_all _ fun x ↦
        continuous_fourierAtom_prod.comp (continuous_id.prodMk continuous_const)

private lemma integral_fourierAtom_double_complex (μ ν Λ : Measure V)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure Λ] :
    (∫ x, ∫ y, ∫ q, TauCeti.fourierAtom (x - y) q ∂Λ ∂ν ∂μ) =
      ∫ q, (∫ x, TauCeti.fourierAtom q x ∂μ) * star (∫ y, TauCeti.fourierAtom q y ∂ν) ∂Λ := by
  have hint_prod : Integrable (fun p : (V × V) × V ↦ TauCeti.fourierAtom (p.1.1 - p.1.2) p.2)
      ((μ.prod ν).prod Λ) := by
    refine Integrable.of_bound ?_ 1
      (ae_of_all _ fun p ↦ by rw [TauCeti.norm_fourierAtom])
    have hcont_map : Continuous fun p : (V × V) × V ↦ (p.1.1 - p.1.2, p.2) :=
      ((continuous_fst.comp continuous_fst).sub (continuous_snd.comp continuous_fst)).prodMk
        continuous_snd
    exact (continuous_fourierAtom_prod.comp hcont_map).aestronglyMeasurable
  have hint_yq (x : V) : Integrable (Function.uncurry fun y q : V ↦ TauCeti.fourierAtom (x - y) q)
      (ν.prod Λ) := by
    refine Integrable.of_bound ?_ 1
      (ae_of_all _ fun p ↦ by dsimp only [Function.uncurry]; rw [TauCeti.norm_fourierAtom])
    have heq : (Function.uncurry fun y q : V ↦ TauCeti.fourierAtom (x - y) q) =
        (fun p : V × V ↦ TauCeti.fourierAtom p.1 p.2) ∘ fun p : V × V ↦ (x - p.1, p.2) := rfl
    rw [heq]
    exact (continuous_fourierAtom_prod.comp
      ((continuous_const.sub continuous_fst).prodMk continuous_snd)).aestronglyMeasurable
  have hint_outer_y : Integrable
      (Function.uncurry fun x q : V ↦ ∫ y, TauCeti.fourierAtom (x - y) q ∂ν) (μ.prod Λ) := by
    refine Integrable.of_bound ?_ (ν.real Set.univ) (ae_of_all _ fun p ↦ ?_)
    · refine Continuous.aestronglyMeasurable ?_
      refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const _) ?_
      · intro p
        exact (continuous_fourierAtom_prod.comp
          ((continuous_const.sub continuous_id).prodMk continuous_const)).aestronglyMeasurable
      · intro p
        exact ae_of_all _ fun y ↦ by rw [TauCeti.norm_fourierAtom]
      · exact ae_of_all _ fun y ↦ continuous_fourierAtom_prod.comp
          ((continuous_fst.sub continuous_const).prodMk continuous_snd)
    · calc ‖∫ y, TauCeti.fourierAtom (p.1 - y) p.2 ∂ν‖
          ≤ ∫ y, ‖TauCeti.fourierAtom (p.1 - y) p.2‖ ∂ν := norm_integral_le_integral_norm _
        _ = ∫ _ : V, (1 : ℝ) ∂ν := by simp_rw [TauCeti.norm_fourierAtom]
        _ = ν.real Set.univ := by simp
  calc (∫ x, ∫ y, ∫ q, TauCeti.fourierAtom (x - y) q ∂Λ ∂ν ∂μ)
      = ∫ x, ∫ q, ∫ y, TauCeti.fourierAtom (x - y) q ∂ν ∂Λ ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        exact integral_integral_swap (hint_yq x)
    _ = ∫ q, ∫ x, ∫ y, TauCeti.fourierAtom (x - y) q ∂ν ∂μ ∂Λ :=
        integral_integral_swap hint_outer_y
    _ = ∫ q, (∫ x, TauCeti.fourierAtom q x ∂μ) * star (∫ y, TauCeti.fourierAtom q y ∂ν) ∂Λ := by
        refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
        have hatom_symm (a b : V) : TauCeti.fourierAtom a b = TauCeti.fourierAtom b a := by
          simp only [TauCeti.fourierAtom_apply, real_inner_comm]
        have hsplit (x y : V) : TauCeti.fourierAtom (x - y) q =
            TauCeti.fourierAtom q x * star (TauCeti.fourierAtom q y) := by
          rw [hatom_symm (x - y) q]
          simp only [TauCeti.fourierAtom_apply, RCLike.star_def, ← Complex.exp_conj,
            map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
          rw [← Complex.exp_add]
          congr 1
          rw [inner_sub_left, Complex.ofReal_sub]
          ring
        simp_rw [hsplit, integral_const_mul, integral_mul_const, RCLike.star_def]
        rw [integral_conj]

private lemma posSemidef_ofReal.{u_W} {W : Type u_W} [AddCommGroup W] {ψ : W → ℝ}
    (hpd : Matrix.PosSemidef fun x y : W ↦ ψ (x - y)) :
    Matrix.PosSemidef fun a b : W ↦ (ψ (a - b) : ℂ) := by
  have hsymm : ∀ a b : W, ψ (a - b) = ψ (b - a) := fun a b ↦ by
    simpa only [star_trivial] using hpd.isHermitian.apply b a
  refine (TauCeti.posSemidef_iff_finite_sum.{0, u_W, 0} (R := ℂ)).mpr ⟨?_, ?_⟩
  · intro a b
    simp only [RCLike.star_def, Complex.conj_ofReal]
    exact congrArg Complex.ofReal (hsymm a b)
  · intro ι _ v x
    let xr : ι → ℝ := fun i ↦ (x i).re
    let xi : ι → ℝ := fun i ↦ (x i).im
    have hsum_real (y : ι → ℝ) : 0 ≤ ∑ i, ∑ j, y i * ψ (v i - v j) * y j := by
      simpa only [dotProduct, Matrix.mulVec, Matrix.submatrix, Matrix.of_apply, Pi.star_apply,
        star_trivial, Finset.mul_sum, mul_assoc] using (hpd.submatrix v).dotProduct_mulVec_nonneg y
    have him_zero :
        (∑ i, ∑ j, (xr i * ψ (v i - v j) * xi j - xi i * ψ (v i - v j) * xr j)) = 0 := by
      simp_rw [Finset.sum_sub_distrib]
      rw [sub_eq_zero, Finset.sum_comm (f := fun i j ↦ xi i * ψ (v i - v j) * xr j)]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsymm (v j) (v i)]; ring
    have heq : (∑ i, ∑ j, star (x i) * (ψ (v i - v j) : ℂ) * x j) =
        (((∑ i, ∑ j, xr i * ψ (v i - v j) * xr j) +
          (∑ i, ∑ j, xi i * ψ (v i - v j) * xi j) : ℝ) : ℂ) := by
      have hpt : ∀ i j, star (x i) * (ψ (v i - v j) : ℂ) * x j =
          ((xr i * ψ (v i - v j) * xr j + xi i * ψ (v i - v j) * xi j : ℝ) : ℂ) +
          Complex.I * ((xr i * ψ (v i - v j) * xi j - xi i * ψ (v i - v j) * xr j : ℝ) : ℂ) := by
        intro i j
        apply Complex.ext <;> simp [xr, xi]
        ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum, him_zero,
        Complex.ofReal_zero, mul_zero, add_zero]
      congr 1
      simp_rw [Finset.sum_add_distrib]
    rw [heq, Complex.zero_le_real]
    exact add_nonneg (hsum_real xr) (hsum_real xi)

/-- **Spectral quadratic-form identity.** For a continuous translation-invariant positive
semidefinite kernel $k(x, y) = \psi(x - y)$ on a finite-dimensional real inner-product space `V`,
the kernel quadratic form on any finite signed measure `s` equals the $L^2(\Lambda)$ norm squared
of $\widehat{s}(q) = \int \mathrm{fourierAtom}\,q\,x\,\mathrm{d}s(x)$
with respect to the Bochner spectral measure $\Lambda$. -/
theorem kernelQuadForm_translationInvariant_eq {ψ : V → ℝ}
    (hcont : Continuous ψ) (hpd : Matrix.PosSemidef fun x y : V ↦ ψ (x - y))
    (s : SignedMeasure V) :
    let Λ := TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)
    kernelQuadForm (fun x y ↦ ψ (x - y)) s = ∫ q, ‖signedFourierTransform s q‖ ^ 2 ∂Λ := by
  intro Λ
  have hcontC : Continuous fun z : V ↦ (ψ z : ℂ) := Complex.continuous_ofReal.comp hcont
  have hpdSub : TauCeti.IsPositiveDefiniteSub fun z : V ↦ (ψ z : ℂ) :=
    TauCeti.isPositiveDefiniteSub_iff_posSemidef.mpr (posSemidef_ofReal hpd)
  have hboch : ∀ z : V, (ψ z : ℂ) = ∫ q, TauCeti.fourierAtom z q ∂Λ := fun z ↦
    (TauCeti.integral_fourierAtom_bochnerMeasure hcontC hpdSub z).symm
  have hre (x y : V) : ψ (x - y) = (∫ q, TauCeti.fourierAtom (x - y) q ∂Λ).re := by
    have := congrArg Complex.re (hboch (x - y))
    simpa using this
  set j := s.toJordanDecomposition
  have hterm (μ ν : Measure V) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
      (∫ x, ∫ y, ψ (x - y) ∂ν ∂μ) =
        ((∫ x, ∫ y, ∫ q, TauCeti.fourierAtom (x - y) q ∂Λ ∂ν ∂μ).re) := by
    simp_rw [hre]
    have hint_y (x : V) : Integrable (fun y : V ↦ ∫ q, TauCeti.fourierAtom (x - y) q ∂Λ) ν := by
      refine Integrable.of_bound ?_ (Λ.real Set.univ) (ae_of_all _ fun y ↦ ?_)
      · refine Continuous.aestronglyMeasurable ?_
        refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const _) ?_
        · exact fun y' ↦ (TauCeti.continuous_fourierAtom (x - y')).aestronglyMeasurable
        · exact fun y' ↦ ae_of_all _ fun q ↦ by rw [TauCeti.norm_fourierAtom]
        · exact ae_of_all _ fun q ↦ continuous_fourierAtom_prod.comp
            ((continuous_const.sub continuous_id).prodMk continuous_const)
      · calc ‖∫ q, TauCeti.fourierAtom (x - y) q ∂Λ‖
            ≤ ∫ q, ‖TauCeti.fourierAtom (x - y) q‖ ∂Λ := norm_integral_le_integral_norm _
          _ = ∫ _ : V, (1 : ℝ) ∂Λ := by simp_rw [TauCeti.norm_fourierAtom]
          _ = Λ.real Set.univ := by simp
    have hint_x : Integrable (fun x : V ↦ ∫ y, ∫ q, TauCeti.fourierAtom (x - y) q ∂Λ ∂ν) μ := by
      refine Integrable.of_bound ?_ (ν.real Set.univ * Λ.real Set.univ) (ae_of_all _ fun x ↦ ?_)
      · refine Continuous.aestronglyMeasurable ?_
        refine continuous_of_dominated (bound := fun _ ↦ Λ.real Set.univ) ?_ ?_
          (integrable_const _) ?_
        · exact fun x' ↦ (hint_y x').aestronglyMeasurable
        · exact fun x' ↦ ae_of_all _ fun y ↦ by
            calc ‖∫ q, TauCeti.fourierAtom (x' - y) q ∂Λ‖
                ≤ ∫ q, ‖TauCeti.fourierAtom (x' - y) q‖ ∂Λ := norm_integral_le_integral_norm _
              _ = Λ.real Set.univ := by simp_rw [TauCeti.norm_fourierAtom]; simp
        · exact ae_of_all _ fun y ↦
            continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
              (fun x' ↦ (TauCeti.continuous_fourierAtom (x' - y)).aestronglyMeasurable)
              (fun x' ↦ ae_of_all _ fun q ↦ by rw [TauCeti.norm_fourierAtom])
              (integrable_const _)
              (ae_of_all _ fun q ↦ continuous_fourierAtom_prod.comp
                ((continuous_id.sub continuous_const).prodMk continuous_const))
      · calc ‖∫ y, ∫ q, TauCeti.fourierAtom (x - y) q ∂Λ ∂ν‖
            ≤ ∫ y, ‖∫ q, TauCeti.fourierAtom (x - y) q ∂Λ‖ ∂ν := norm_integral_le_integral_norm _
          _ ≤ ∫ _ : V, Λ.real Set.univ ∂ν := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (integrable_const _) ?_
            exact ae_of_all _ fun y ↦ by
              calc ‖∫ q, TauCeti.fourierAtom (x - y) q ∂Λ‖
                  ≤ ∫ q, ‖TauCeti.fourierAtom (x - y) q‖ ∂Λ := norm_integral_le_integral_norm _
                _ = Λ.real Set.univ := by simp_rw [TauCeti.norm_fourierAtom]; simp
          _ = ν.real Set.univ * Λ.real Set.univ := by simp
    have hswap_re1 (x : V) : (∫ y, (∫ q, TauCeti.fourierAtom (x - y) q ∂Λ).re ∂ν) =
        (∫ y, ∫ q, TauCeti.fourierAtom (x - y) q ∂Λ ∂ν).re := by
      have h := Complex.reCLM.integral_comp_comm (hint_y x)
      simpa only [Complex.reCLM_apply] using h
    simp_rw [hswap_re1]
    have h := Complex.reCLM.integral_comp_comm hint_x
    simpa only [Complex.reCLM_apply] using h
  have hint_q (μ ν : Measure V) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
      Integrable (fun q : V ↦ (∫ x, TauCeti.fourierAtom q x ∂μ) *
        star (∫ y, TauCeti.fourierAtom q y ∂ν)) Λ := by
    refine Integrable.of_bound ?_ (μ.real Set.univ * ν.real Set.univ) (ae_of_all _ fun q ↦ ?_)
    · refine Continuous.aestronglyMeasurable ?_
      have hc (α : Measure V) [IsFiniteMeasure α] :
          Continuous fun q : V ↦ ∫ x, TauCeti.fourierAtom q x ∂α := by
        refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const _) ?_
        · exact fun q' ↦ (TauCeti.continuous_fourierAtom q').aestronglyMeasurable
        · exact fun q' ↦ ae_of_all _ fun x ↦ by rw [TauCeti.norm_fourierAtom]
        · exact ae_of_all _ fun x ↦
            continuous_fourierAtom_prod.comp (continuous_id.prodMk continuous_const)
      exact (hc μ).mul (continuous_star.comp (hc ν))
    · rw [norm_mul, norm_star]
      refine mul_le_mul ?_ ?_ (norm_nonneg _) ENNReal.toReal_nonneg
      · calc ‖∫ x, TauCeti.fourierAtom q x ∂μ‖
            ≤ ∫ x, ‖TauCeti.fourierAtom q x‖ ∂μ := norm_integral_le_integral_norm _
          _ = μ.real Set.univ := by simp_rw [TauCeti.norm_fourierAtom]; simp
      · calc ‖∫ y, TauCeti.fourierAtom q y ∂ν‖
            ≤ ∫ y, ‖TauCeti.fourierAtom q y‖ ∂ν := norm_integral_le_integral_norm _
          _ = ν.real Set.univ := by simp_rw [TauCeti.norm_fourierAtom]; simp
  have hint_q_re (μ ν : Measure V) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
      Integrable (fun q : V ↦ ((∫ x, TauCeti.fourierAtom q x ∂μ) *
        star (∫ y, TauCeti.fourierAtom q y ∂ν)).re) Λ :=
    Complex.reCLM.integrable_comp (hint_q μ ν)
  have hre_int (μ ν : Measure V) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
      (∫ q, (∫ x, TauCeti.fourierAtom q x ∂μ) *
        star (∫ y, TauCeti.fourierAtom q y ∂ν) ∂Λ).re =
      ∫ q, ((∫ x, TauCeti.fourierAtom q x ∂μ) *
        star (∫ y, TauCeti.fourierAtom q y ∂ν)).re ∂Λ := by
    simpa only [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm (hint_q μ ν)).symm
  rw [kernelQuadForm_def]
  dsimp only
  rw [hterm j.posPart j.posPart, hterm j.negPart j.posPart,
    hterm j.posPart j.negPart, hterm j.negPart j.negPart,
    integral_fourierAtom_double_complex, integral_fourierAtom_double_complex,
    integral_fourierAtom_double_complex, integral_fourierAtom_double_complex,
    hre_int j.posPart j.posPart, hre_int j.posPart j.negPart,
    hre_int j.negPart j.posPart, hre_int j.negPart j.negPart]
  have hcomb :
      (∫ q, ((∫ x, TauCeti.fourierAtom q x ∂j.posPart) *
        star (∫ y, TauCeti.fourierAtom q y ∂j.posPart)).re ∂Λ) -
      (∫ q, ((∫ x, TauCeti.fourierAtom q x ∂j.posPart) *
        star (∫ y, TauCeti.fourierAtom q y ∂j.negPart)).re ∂Λ) -
      (∫ q, ((∫ x, TauCeti.fourierAtom q x ∂j.negPart) *
        star (∫ y, TauCeti.fourierAtom q y ∂j.posPart)).re ∂Λ) +
      (∫ q, ((∫ x, TauCeti.fourierAtom q x ∂j.negPart) *
        star (∫ y, TauCeti.fourierAtom q y ∂j.negPart)).re ∂Λ) =
      ∫ q, (((∫ x, TauCeti.fourierAtom q x ∂j.posPart) *
        star (∫ y, TauCeti.fourierAtom q y ∂j.posPart)).re -
        ((∫ x, TauCeti.fourierAtom q x ∂j.posPart) *
        star (∫ y, TauCeti.fourierAtom q y ∂j.negPart)).re -
        ((∫ x, TauCeti.fourierAtom q x ∂j.negPart) *
        star (∫ y, TauCeti.fourierAtom q y ∂j.posPart)).re +
        ((∫ x, TauCeti.fourierAtom q x ∂j.negPart) *
        star (∫ y, TauCeti.fourierAtom q y ∂j.negPart)).re) ∂Λ := by
    have h1 := integral_sub (hint_q_re j.posPart j.posPart) (hint_q_re j.posPart j.negPart)
    have h2 := integral_sub ((hint_q_re j.posPart j.posPart).sub (hint_q_re j.posPart j.negPart))
      (hint_q_re j.negPart j.posPart)
    have h3 := integral_add (((hint_q_re j.posPart j.posPart).sub
      (hint_q_re j.posPart j.negPart)).sub (hint_q_re j.negPart j.posPart))
      (hint_q_re j.negPart j.negPart)
    dsimp only [Pi.sub_apply, Pi.add_apply] at h1 h2 h3
    rw [← h1, ← h2, ← h3]
  rw [hcomb]
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  dsimp only [signedFourierTransform]
  set a := ∫ x, TauCeti.fourierAtom q x ∂j.posPart
  set b := ∫ x, TauCeti.fourierAtom q x ∂j.negPart
  have hnorm : ((‖a - b‖ ^ 2 : ℝ) : ℂ) = (a - b) * star (a - b) := by
    rw [Complex.ofReal_pow, RCLike.star_def, Complex.mul_conj']
  have hre_norm := congrArg Complex.re hnorm
  simp only [Complex.ofReal_re] at hre_norm
  rw [hre_norm]
  have hsub_star : (a - b) * star (a - b) =
      a * star a - a * star b - b * star a + b * star b := by
    rw [star_sub]; ring
  rw [hsub_star]
  simp [Complex.add_re, Complex.sub_re]

private lemma isPositiveDefiniteSub_ofReal_of_posSemidef {W : Type*} [AddCommGroup W] {ψ : W → ℝ}
    (hpd : Matrix.PosSemidef fun x y : W ↦ ψ (x - y)) :
    TauCeti.IsPositiveDefiniteSub fun z : W ↦ (ψ z : ℂ) :=
  TauCeti.isPositiveDefiniteSub_iff_posSemidef.mpr (posSemidef_ofReal hpd)

private lemma bochnerMeasure_map_neg {ψ : V → ℝ}
    (hcont : Continuous ψ) (hpd : Matrix.PosSemidef fun x y : V ↦ ψ (x - y)) :
    (TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)).map Neg.neg =
      TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ) := by
  set F : V → ℂ := fun z ↦ (ψ z : ℂ)
  have hcontC : Continuous F := Complex.continuous_ofReal.comp hcont
  have hpdSub : TauCeti.IsPositiveDefiniteSub F := isPositiveDefiniteSub_ofReal_of_posSemidef hpd
  have hsymm : ∀ z : V, ψ (-z) = ψ z := fun z ↦ by
    have hh := hpd.isHermitian.apply z 0
    simpa using hh
  refine TauCeti.eq_bochnerMeasure _ fun v ↦ ?_
  rw [integral_map measurable_neg.aemeasurable
    (TauCeti.continuous_fourierAtom v).aestronglyMeasurable]
  have hatom : ∀ q : V, TauCeti.fourierAtom v (-q) = TauCeti.fourierAtom (-v) q := fun q ↦ by
    simp only [TauCeti.fourierAtom_apply, inner_neg_right, inner_neg_left]
  simp_rw [hatom]
  rw [TauCeti.integral_fourierAtom_bochnerMeasure hcontC hpdSub (-v)]
  dsimp only [F]
  rw [hsymm v]

private lemma ext_of_signedFourierTransform_eq_zero {s : SignedMeasure V}
    (hft : ∀ q : V, signedFourierTransform s q = 0) : s = 0 := by
  set j := s.toJordanDecomposition
  have hchar : MeasureTheory.charFun j.posPart = MeasureTheory.charFun j.negPart := by
    ext t
    have hq := hft ((-2 * Real.pi)⁻¹ • t)
    dsimp only [signedFourierTransform] at hq
    rw [sub_eq_zero] at hq
    have hconv (μ : Measure V) : MeasureTheory.charFun μ t =
        ∫ x, TauCeti.fourierAtom ((-2 * Real.pi)⁻¹ • t) x ∂μ := by
      rw [MeasureTheory.charFun_apply]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [TauCeti.fourierAtom_apply]
      congr 1
      have hinner : ⟪x, (-2 * Real.pi)⁻¹ • t⟫_ℝ = (-2 * Real.pi)⁻¹ * ⟪x, t⟫_ℝ :=
        inner_smul_right x t (-2 * Real.pi)⁻¹
      rw [hinner]
      have hpi : (-2 * Real.pi : ℂ) * (-2 * Real.pi : ℂ)⁻¹ = 1 :=
        mul_inv_cancel₀ (by norm_num [Real.pi_ne_zero])
      calc (⟪x, t⟫_ℝ : ℂ) * Complex.I
          = (-2 * Real.pi : ℂ) * (-2 * Real.pi : ℂ)⁻¹ * (⟪x, t⟫_ℝ : ℂ) * Complex.I := by
            rw [hpi, one_mul]
        _ = -2 * Real.pi * Complex.I * (((-2 * Real.pi)⁻¹ * ⟪x, t⟫_ℝ : ℝ) : ℂ) := by
            push_cast; ring
    rw [hconv j.posPart, hconv j.negPart, hq]
  have hpos_neg : j.posPart = j.negPart :=
    MeasureTheory.Measure.ext_of_charFun hchar
  have hs_decomp : s = j.posPart.toSignedMeasure - j.negPart.toSignedMeasure :=
    s.toSignedMeasure_toJordanDecomposition.symm
  rw [hs_decomp]
  ext E hE
  simp [hpos_neg]

private noncomputable def realDensitySigned {f : V → ℝ} (hf : Integrable f volume) :
    SignedMeasure V :=
  have : IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
    isFiniteMeasure_withDensity_ofReal hf.2
  have : IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (-f x)) :=
    isFiniteMeasure_withDensity_ofReal hf.neg.2
  (volume.withDensity fun x ↦ ENNReal.ofReal (f x)).toSignedMeasure -
  (volume.withDensity fun x ↦ ENNReal.ofReal (-f x)).toSignedMeasure

omit [FiniteDimensional ℝ V] in
private lemma integrable_norm_signedFourierTransform_sq (s : SignedMeasure V) (Λ : Measure V)
    [IsFiniteMeasure Λ] :
    Integrable (fun q : V ↦ ‖signedFourierTransform s q‖ ^ 2) Λ := by
  set j := s.toJordanDecomposition
  let B : ℝ := j.posPart.real Set.univ + j.negPart.real Set.univ
  refine Integrable.of_bound
    ((continuous_norm.comp (continuous_signedFourierTransform s)).pow 2).aestronglyMeasurable
    (B ^ 2) (ae_of_all _ fun q ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  dsimp only [signedFourierTransform]
  calc ‖(∫ x, TauCeti.fourierAtom q x ∂j.posPart) - (∫ x, TauCeti.fourierAtom q x ∂j.negPart)‖
      ≤ ‖∫ x, TauCeti.fourierAtom q x ∂j.posPart‖ +
        ‖∫ x, TauCeti.fourierAtom q x ∂j.negPart‖ := norm_sub_le _ _
    _ ≤ (∫ x, ‖TauCeti.fourierAtom q x‖ ∂j.posPart) +
        (∫ x, ‖TauCeti.fourierAtom q x‖ ∂j.negPart) :=
        add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _)
    _ = B := by simp_rw [TauCeti.norm_fourierAtom]; simp [B]

private lemma exists_zeroMass_ne_zero_of_support_ne_univ [Nontrivial V]
    {Λ : Measure V} [IsFiniteMeasure Λ] (hΛ_neg : Λ.map Neg.neg = Λ)
    (hsupp : MeasureTheory.Measure.support Λ ≠ Set.univ) :
    ∃ s : SignedMeasure V, isZeroMass s ∧ s ≠ 0 ∧
      ∫ q, ‖signedFourierTransform s q‖ ^ 2 ∂Λ = 0 := by
  have hcompl_ne : (MeasureTheory.Measure.support Λ)ᶜ.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
    exact hsupp hempty
  obtain ⟨q₁, hq₁⟩ := hcompl_ne
  have hcompl_open : IsOpen (MeasureTheory.Measure.support Λ)ᶜ :=
    (MeasureTheory.Measure.isClosed_support).isOpen_compl
  have hdiff_ne : ((MeasureTheory.Measure.support Λ)ᶜ \ ({0} : Set V)).Nonempty := by
    by_cases hq₁0 : q₁ = 0
    · obtain ⟨v, hv⟩ := exists_ne (0 : V)
      obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hcompl_open q₁ hq₁
      let c : ℝ := (r₁ / 2) / ‖v‖
      have hc_ne : c ≠ 0 := div_ne_zero (half_pos hr₁).ne' (norm_ne_zero_iff.mpr hv)
      refine ⟨c • v, hball₁ ?_, smul_ne_zero hc_ne hv⟩
      rw [hq₁0, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]
      exact half_lt_self hr₁
    · exact ⟨q₁, hq₁, hq₁0⟩
  obtain ⟨q₀, hq₀_compl, hq₀_ne⟩ := hdiff_ne
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hcompl_open q₀ hq₀_compl
  let r : ℝ := min r₀ (‖q₀‖ / 2)
  have hr : 0 < r := lt_min hr₀ (half_pos (norm_pos_iff.mpr hq₀_ne))
  have hball_sub : Metric.ball q₀ r ⊆ (MeasureTheory.Measure.support Λ)ᶜ :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball₀
  have hzero_not_mem : (0 : V) ∉ Metric.ball q₀ r := by
    rw [Metric.mem_ball, dist_zero_left]
    have : r ≤ ‖q₀‖ / 2 := min_le_right _ _
    linarith [norm_pos_iff.mpr hq₀_ne]
  let b : ContDiffBump (0 : V) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hb_supp : HasCompactSupport (fun x : V ↦ (b x : ℂ)) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  let η : SchwartzMap V ℂ := hb_supp.toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
  let g : SchwartzMap V ℂ := 𝓕⁻ η
  have hg_fourier : 𝓕 (g : V → ℂ) = (η : V → ℂ) := by
    rw [← SchwartzMap.fourier_coe]
    have hinv : 𝓕 g = η := FourierInvPair.fourier_fourierInv_eq η
    exact congrArg DFunLike.coe hinv
  let modG : V → ℂ := fun x ↦
    Complex.exp (2 * Real.pi * Complex.I * (⟪x, q₀⟫_ℝ : ℂ)) * g x
  have hmodG_int : Integrable modG volume := by
    refine g.integrable.bdd_mul (c := 1) ?_ (ae_of_all _ fun x ↦ ?_)
    · refine Continuous.aestronglyMeasurable ?_
      fun_prop
    · rw [Complex.norm_exp]
      have hre : (2 * Real.pi * Complex.I * (⟪x, q₀⟫_ℝ : ℂ)).re = 0 := by simp
      rw [hre, Real.exp_zero]
  let f₁ : V → ℝ := fun x ↦ (modG x).re
  let f₂ : V → ℝ := fun x ↦ (modG x).im
  have hf₁_int : Integrable f₁ volume := hmodG_int.re
  have hf₂_int : Integrable f₂ volume := hmodG_int.im
  have hb_zero_of_notMem {y : V} (hy : y ∉ Metric.ball (0 : V) r) : b y = 0 := by
    rw [← Function.notMem_support, b.support_eq]
    exact hy
  have hf_fourier_vanish (q : V) (hq : q ∉ Metric.ball q₀ r ∪ Metric.ball (-q₀) r) :
      (∫ x, TauCeti.fourierAtom q x * (f₁ x : ℂ)) = 0 ∧
      (∫ x, TauCeti.fourierAtom q x * (f₂ x : ℂ)) = 0 := by
    have hq1 : q - q₀ ∉ Metric.ball (0 : V) r := by
      intro hm
      apply hq
      left
      simpa [Metric.mem_ball, dist_eq_norm] using hm
    have hq2 : -q - q₀ ∉ Metric.ball (0 : V) r := by
      intro hm
      apply hq
      right
      rw [Metric.mem_ball, dist_eq_norm, sub_zero] at hm
      rw [Metric.mem_ball, dist_eq_norm]
      have heq : q - -q₀ = -(-q - q₀) := by abel
      rw [heq, norm_neg]
      exact hm
    have hη1 : η (q - q₀) = 0 := by
      change (b (q - q₀) : ℂ) = 0
      rw [hb_zero_of_notMem hq1, Complex.ofReal_zero]
    have hη2 : η (-q - q₀) = 0 := by
      change (b (-q - q₀) : ℂ) = 0
      rw [hb_zero_of_notMem hq2, Complex.ofReal_zero]
    have hplus : (∫ x, TauCeti.fourierAtom q x * modG x) = 0 := by
      have heq : (fun x : V ↦ TauCeti.fourierAtom q x * modG x) =
          fun x : V ↦ TauCeti.fourierAtom (q - q₀) x * g x := by
        ext x
        dsimp only [modG]
        rw [← mul_assoc]
        congr 1
        simp only [TauCeti.fourierAtom_apply, ← Complex.exp_add]
        congr 1
        have hinner : ⟪x, q - q₀⟫_ℝ = ⟪x, q⟫_ℝ - ⟪x, q₀⟫_ℝ := inner_sub_right x q q₀
        rw [hinner]
        push_cast; ring
      rw [heq, ← TauCeti.fourier_eq_integral_fourierAtom_mul, hg_fourier, hη1]
    have hminus : (∫ x, TauCeti.fourierAtom q x * star (modG x)) = 0 := by
      have heq : (fun x : V ↦ TauCeti.fourierAtom q x * star (modG x)) =
          fun x : V ↦ star (TauCeti.fourierAtom (-q - q₀) x * g x) := by
        ext x
        have hmod_eq : modG x = star (TauCeti.fourierAtom q₀ x) * g x := by
          dsimp only [modG]
          rw [TauCeti.fourierAtom_apply, RCLike.star_def, ← Complex.exp_conj]
          congr 2
          have h2 : (starRingEnd ℂ) 2 = 2 := map_ofNat (starRingEnd ℂ) 2
          simp only [map_mul, map_neg, h2, Complex.conj_ofReal, Complex.conj_I]
          ring
        have hprod : TauCeti.fourierAtom q x * TauCeti.fourierAtom q₀ x =
            star (TauCeti.fourierAtom (-q - q₀) x) := by
          simp only [TauCeti.fourierAtom_apply, ← Complex.exp_add, RCLike.star_def,
            ← Complex.exp_conj]
          congr 1
          have h2 : (starRingEnd ℂ) 2 = 2 := map_ofNat (starRingEnd ℂ) 2
          simp only [map_mul, map_neg, h2, Complex.conj_ofReal, Complex.conj_I]
          have hinner : ⟪x, -q - q₀⟫_ℝ = -⟪x, q⟫_ℝ - ⟪x, q₀⟫_ℝ := by
            rw [inner_sub_right, inner_neg_right]
          rw [hinner]
          push_cast; ring
        calc TauCeti.fourierAtom q x * star (modG x)
            = TauCeti.fourierAtom q x * (TauCeti.fourierAtom q₀ x * star (g x)) := by
              rw [hmod_eq, star_mul, star_star, mul_comm (star (g x))]
          _ = (TauCeti.fourierAtom q x * TauCeti.fourierAtom q₀ x) * star (g x) := by
              rw [mul_assoc]
          _ = star (TauCeti.fourierAtom (-q - q₀) x * g x) := by
              rw [hprod, star_mul, mul_comm]
      rw [heq]
      simp_rw [RCLike.star_def]
      rw [integral_conj, ← TauCeti.fourier_eq_integral_fourierAtom_mul, hg_fourier, hη2, map_zero]
    have hint_plus : Integrable (fun x : V ↦ TauCeti.fourierAtom q x * modG x) volume :=
      hmodG_int.bdd_mul (c := 1) (TauCeti.continuous_fourierAtom q).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [TauCeti.norm_fourierAtom])
    have hint_minus : Integrable (fun x : V ↦ TauCeti.fourierAtom q x * star (modG x)) volume := by
      have hstar_int : Integrable (fun x : V ↦ star (modG x)) volume :=
        ⟨continuous_star.comp_aestronglyMeasurable hmodG_int.1,
          by simpa [HasFiniteIntegral] using hmodG_int.2⟩
      exact hstar_int.bdd_mul (c := 1) (TauCeti.continuous_fourierAtom q).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [TauCeti.norm_fourierAtom])
    constructor
    · have hdecomp : (fun x : V ↦ TauCeti.fourierAtom q x * (f₁ x : ℂ)) =
          fun x : V ↦ ((2 : ℂ)⁻¹) * (TauCeti.fourierAtom q x * modG x +
            TauCeti.fourierAtom q x * star (modG x)) := by
        ext x
        have hre_eq : ((f₁ x : ℂ)) = ((2 : ℂ)⁻¹) * (modG x + star (modG x)) := by
          dsimp only [f₁]
          apply Complex.ext <;> simp
          ring
        rw [hre_eq]; ring
      rw [hdecomp, integral_const_mul, integral_add hint_plus hint_minus, hplus, hminus, add_zero,
        mul_zero]
    · have hdecomp : (fun x : V ↦ TauCeti.fourierAtom q x * (f₂ x : ℂ)) =
          fun x : V ↦ (-(Complex.I * (2 : ℂ)⁻¹)) * (TauCeti.fourierAtom q x * modG x -
            TauCeti.fourierAtom q x * star (modG x)) := by
        ext x
        have him_eq : ((f₂ x : ℂ)) = (-(Complex.I * (2 : ℂ)⁻¹)) * (modG x - star (modG x)) := by
          dsimp only [f₂]
          apply Complex.ext <;> simp
          ring
        rw [him_eq]; ring
      rw [hdecomp, integral_const_mul, integral_sub hint_plus hint_minus, hplus, hminus, sub_zero,
        mul_zero]
  have hzero_not_union : (0 : V) ∉ Metric.ball q₀ r ∪ Metric.ball (-q₀) r := by
    simp only [Set.mem_union, not_or]
    refine ⟨hzero_not_mem, ?_⟩
    rw [Metric.mem_ball, dist_zero_left, norm_neg]
    have : r ≤ ‖q₀‖ / 2 := min_le_right _ _
    linarith [norm_pos_iff.mpr hq₀_ne]
  have hft_eq {f : V → ℝ} (hf : Integrable f volume) (q : V) :
      signedFourierTransform (realDensitySigned hf) q =
        ∫ x, TauCeti.fourierAtom q x * (f x : ℂ) := by
    let f₀ := hf.1.mk f
    have hf₀_meas : Measurable f₀ := hf.1.stronglyMeasurable_mk.measurable
    have hf₀_ae : f =ᵐ[volume] f₀ := hf.1.ae_eq_mk
    let s := realDensitySigned hf
    set j := s.toJordanDecomposition
    have hs_eq : j.posPart.toSignedMeasure - j.negPart.toSignedMeasure =
        realDensitySigned hf := s.toSignedMeasure_toJordanDecomposition
    have hint_pos_part : IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
      isFiniteMeasure_withDensity_ofReal hf.2
    have hint_neg_part : IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (-f x)) :=
      isFiniteMeasure_withDensity_ofReal hf.neg.2
    have hmeas_eq : j.posPart + (volume.withDensity fun x ↦ ENNReal.ofReal (-f x)) =
        j.negPart + (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
      refine toSignedMeasure_eq_iff.mp ?_
      rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]
      have hs_eq' : j.posPart.toSignedMeasure - j.negPart.toSignedMeasure =
          (volume.withDensity fun x ↦ ENNReal.ofReal (f x)).toSignedMeasure -
          (volume.withDensity fun x ↦ ENNReal.ofReal (-f x)).toSignedMeasure := hs_eq
      rw [add_comm j.negPart.toSignedMeasure]
      exact sub_eq_sub_iff_add_eq_add.mp hs_eq'
    have hint_atom (μ : Measure V) [IsFiniteMeasure μ] :
        Integrable (fun x : V ↦ TauCeti.fourierAtom q x) μ :=
      TauCeti.integrable_fourierAtom μ q
    have hsum : (∫ x, TauCeti.fourierAtom q x ∂(j.posPart +
        volume.withDensity fun x ↦ ENNReal.ofReal (-f x))) =
        (∫ x, TauCeti.fourierAtom q x ∂(j.negPart +
        volume.withDensity fun x ↦ ENNReal.ofReal (f x))) := by
      rw [hmeas_eq]
    rw [integral_add_measure (hint_atom _) (hint_atom _),
      integral_add_measure (hint_atom _) (hint_atom _)] at hsum
    have hsub_j : (∫ x, TauCeti.fourierAtom q x ∂j.posPart) -
        (∫ x, TauCeti.fourierAtom q x ∂j.negPart) =
        (∫ x, TauCeti.fourierAtom q x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (f x))) -
        (∫ x, TauCeti.fourierAtom q x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (-f x))) := by
      linear_combination hsum
    have hwd_pos : (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) =
        (volume.withDensity fun x ↦ (Real.toNNReal (f₀ x) : ℝ≥0∞)) := by
      refine withDensity_congr_ae (hf₀_ae.mono fun x hx ↦ ?_)
      dsimp only
      rw [hx, ENNReal.ofReal]
    have hwd_neg : (volume.withDensity fun x ↦ ENNReal.ofReal (-f x)) =
        (volume.withDensity fun x ↦ (Real.toNNReal ((-f₀) x) : ℝ≥0∞)) := by
      refine withDensity_congr_ae (hf₀_ae.mono fun x hx ↦ ?_)
      dsimp only [Pi.neg_apply]
      rw [hx, ENNReal.ofReal]
    change (∫ x, TauCeti.fourierAtom q x ∂j.posPart) -
      (∫ x, TauCeti.fourierAtom q x ∂j.negPart) = _
    rw [hsub_j, hwd_pos, hwd_neg,
      integral_withDensity_eq_integral_smul hf₀_meas.real_toNNReal (TauCeti.fourierAtom q),
      integral_withDensity_eq_integral_smul hf₀_meas.neg.real_toNNReal (TauCeti.fourierAtom q)]
    have hf₀_int : Integrable f₀ volume := hf.congr hf₀_ae
    have hsmul_int {h : V → ℝ} (hm : Measurable h) (hh : Integrable h volume) :
        Integrable (fun x : V ↦ Real.toNNReal (h x) • TauCeti.fourierAtom q x) volume := by
      have _ := hm
      have hmax_int : Integrable (fun x : V ↦ max (h x) 0) volume := by
        have h_eq : (fun x : V ↦ max (h x) 0) = fun x : V ↦ (h x + |h x|) / 2 := by
          ext x
          by_cases hx0 : 0 ≤ h x
          · rw [max_eq_left hx0, abs_of_nonneg hx0]; ring
          · push Not at hx0
            rw [max_eq_right hx0.le, abs_of_neg hx0]; ring
        rw [h_eq]
        exact (hh.add hh.abs).div_const 2
      have hh_nn : Integrable (fun x : V ↦ (Real.toNNReal (h x) : ℝ)) volume := by
        simpa only [Real.coe_toNNReal'] using hmax_int
      have heq_smul : (fun x : V ↦ Real.toNNReal (h x) • TauCeti.fourierAtom q x) =
          fun x : V ↦ TauCeti.fourierAtom q x * ((Real.toNNReal (h x) : ℝ) : ℂ) := by
        ext x
        rw [NNReal.smul_def, Complex.real_smul, mul_comm]
      rw [heq_smul]
      exact (Complex.ofRealCLM.integrable_comp hh_nn).bdd_mul (c := 1)
        (TauCeti.continuous_fourierAtom q).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [TauCeti.norm_fourierAtom])
    have h1 : Integrable (fun x : V ↦ Real.toNNReal (f₀ x) • TauCeti.fourierAtom q x) volume :=
      hsmul_int hf₀_meas hf₀_int
    have h2 : Integrable (fun x : V ↦ Real.toNNReal ((-f₀) x) • TauCeti.fourierAtom q x) volume :=
      hsmul_int hf₀_meas.neg hf₀_int.neg
    rw [← integral_sub h1 h2]
    refine integral_congr_ae (hf₀_ae.mono fun x hx ↦ ?_)
    dsimp only [Pi.neg_apply]
    rw [NNReal.smul_def, NNReal.smul_def, Complex.real_smul, Complex.real_smul, ← hx]
    by_cases hfx : 0 ≤ f x
    · have hneg : -f x ≤ 0 := neg_nonpos.mpr hfx
      rw [Real.coe_toNNReal _ hfx, Real.toNNReal_of_nonpos hneg, NNReal.coe_zero,
        Complex.ofReal_zero, zero_mul, sub_zero, mul_comm]
    · push Not at hfx
      have hneg : 0 ≤ -f x := neg_nonneg.mpr hfx.le
      rw [Real.toNNReal_of_nonpos hfx.le, NNReal.coe_zero, Complex.ofReal_zero, zero_mul,
        zero_sub, Real.coe_toNNReal _ hneg, Complex.ofReal_neg]
      ring
  have hΛ_ball1 : Λ (Metric.ball q₀ r) = 0 :=
    le_antisymm ((measure_mono hball_sub).trans
      (MeasureTheory.Measure.measure_compl_support).le) (bot_le)
  have hΛ_ball2 : Λ (Metric.ball (-q₀) r) = 0 := by
    rw [← hΛ_neg, Measure.map_apply measurable_neg Metric.isOpen_ball.measurableSet]
    have hpre : Neg.neg ⁻¹' Metric.ball (-q₀) r = Metric.ball q₀ r := by
      ext q
      simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm]
      have : -q - -q₀ = -(q - q₀) := by abel
      rw [this, norm_neg]
    rw [hpre, hΛ_ball1]
  have hquad_zero {f : V → ℝ} (hf : Integrable f volume)
      (hvan : ∀ q ∉ Metric.ball q₀ r ∪ Metric.ball (-q₀) r,
        (∫ x, TauCeti.fourierAtom q x * (f x : ℂ)) = 0) :
      ∫ q, ‖signedFourierTransform (realDensitySigned hf) q‖ ^ 2 ∂Λ = 0 := by
    rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (integrable_norm_signedFourierTransform_sq _ _)]
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {q : V | ¬ ‖signedFourierTransform (realDensitySigned hf) q‖ ^ 2 = 0} ⊆
        Metric.ball q₀ r ∪ Metric.ball (-q₀) r := by
      intro q hq
      by_contra hnot
      apply hq
      rw [hft_eq hf q, hvan q hnot, norm_zero, sq, mul_zero]
    exact measure_mono_null hsub (measure_union_null hΛ_ball1 hΛ_ball2)
  have hzm {f : V → ℝ} (hf : Integrable f volume)
      (hvan : ∀ q ∉ Metric.ball q₀ r ∪ Metric.ball (-q₀) r,
        (∫ x, TauCeti.fourierAtom q x * (f x : ℂ)) = 0) :
      isZeroMass (realDensitySigned hf) := by
    have h0 := hvan 0 hzero_not_union
    simp only [TauCeti.fourierAtom_apply, inner_zero_right, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_mul, integral_complex_ofReal, Complex.ofReal_eq_zero] at h0
    have hint_pos_part : IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
      isFiniteMeasure_withDensity_ofReal hf.2
    have hint_neg_part : IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (-f x)) :=
      isFiniteMeasure_withDensity_ofReal hf.neg.2
    rw [isZeroMass_iff, realDensitySigned]
    have hsub_univ : ((volume.withDensity fun x ↦ ENNReal.ofReal (f x)).toSignedMeasure -
        (volume.withDensity fun x ↦ ENNReal.ofReal (-f x)).toSignedMeasure) Set.univ =
        (volume.withDensity fun x ↦ ENNReal.ofReal (f x)).toSignedMeasure Set.univ -
        (volume.withDensity fun x ↦ ENNReal.ofReal (-f x)).toSignedMeasure Set.univ := rfl
    rw [hsub_univ]
    simp only [Measure.toSignedMeasure_apply, MeasurableSet.univ, ↓reduceIte]
    have hmax_int {h : V → ℝ} (hh : Integrable h volume) :
        Integrable (fun x : V ↦ max (h x) 0) volume := by
      have h_eq : (fun x : V ↦ max (h x) 0) = fun x : V ↦ (h x + |h x|) / 2 := by
        ext x
        by_cases hx0 : 0 ≤ h x
        · rw [max_eq_left hx0, abs_of_nonneg hx0]; ring
        · push Not at hx0
          rw [max_eq_right hx0.le, abs_of_neg hx0]; ring
      rw [h_eq]
      exact (hh.add hh.abs).div_const 2
    have hpos_int : (volume.withDensity fun x ↦ ENNReal.ofReal (f x)).real Set.univ =
        ∫ x, max (f x) 0 := by
      have h_eq : ∫ x, max (f x) 0 = (∫⁻ x, ENNReal.ofReal (max (f x) 0)).toReal :=
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ le_max_right _ _)
          (hmax_int hf).1
      have h_lint : (∫⁻ x, ENNReal.ofReal (max (f x) 0)) = ∫⁻ x, ENNReal.ofReal (f x) :=
        lintegral_congr fun x ↦ by
          by_cases hfx : 0 ≤ f x
          · rw [max_eq_left hfx]
          · push Not at hfx
            rw [max_eq_right hfx.le, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hfx.le]
      rw [measureReal_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        h_eq, h_lint]
    have hneg_int : (volume.withDensity fun x ↦ ENNReal.ofReal (-f x)).real Set.univ =
        ∫ x, max ((-f) x) 0 := by
      have h_eq : ∫ x, max ((-f) x) 0 = (∫⁻ x, ENNReal.ofReal (max ((-f) x) 0)).toReal :=
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ le_max_right _ _)
          (hmax_int hf.neg).1
      have h_lint : (∫⁻ x, ENNReal.ofReal (max ((-f) x) 0)) = ∫⁻ x, ENNReal.ofReal (-f x) :=
        lintegral_congr fun x ↦ by
          dsimp only [Pi.neg_apply]
          by_cases hfx : 0 ≤ -f x
          · rw [max_eq_left hfx]
          · push Not at hfx
            rw [max_eq_right hfx.le, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hfx.le]
      rw [measureReal_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        h_eq, h_lint]
    rw [hpos_int, hneg_int, ← integral_sub (hmax_int hf) (hmax_int hf.neg)]
    have hpt : (fun x : V ↦ max (f x) 0 - max ((-f) x) 0) = f := by
      ext x
      dsimp only [Pi.neg_apply]
      by_cases hfx : 0 ≤ f x
      · simp [max_eq_left hfx, max_eq_right (neg_nonpos.mpr hfx)]
      · push Not at hfx
        simp [max_eq_right hfx.le, max_eq_left (neg_nonneg.mpr hfx.le)]
    simpa only [Pi.sub_apply] using (congrArg (fun g : V → ℝ ↦ ∫ x, g x) hpt).trans h0
  have hae_of_realDensitySigned_eq_zero {f : V → ℝ} (hf : Integrable f volume)
      (hs0 : realDensitySigned hf = 0) : f =ᵐ[volume] 0 := by
    have hint_pos_part : IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
      isFiniteMeasure_withDensity_ofReal hf.2
    have hint_neg_part : IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (-f x)) :=
      isFiniteMeasure_withDensity_ofReal hf.neg.2
    have heq_m : (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) =
        (volume.withDensity fun x ↦ ENNReal.ofReal (-f x)) :=
      toSignedMeasure_eq_iff.mp (sub_eq_zero.mp hs0)
    have hfin_lint : (∫⁻ x : V, ENNReal.ofReal (f x) ∂volume) ≠ ⊤ :=
      ne_of_lt (by simpa [withDensity_apply _ MeasurableSet.univ] using
        measure_lt_top (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) Set.univ)
    have hae_enn := (withDensity_eq_iff
      (ENNReal.measurable_ofReal.comp_aemeasurable hf.1.aemeasurable)
      (ENNReal.measurable_ofReal.comp_aemeasurable hf.neg.1.aemeasurable) hfin_lint).mp heq_m
    filter_upwards [hae_enn] with x hx
    dsimp only [Function.comp_apply, Pi.neg_apply] at hx
    by_cases hfx : 0 ≤ f x
    · have hle : -f x ≤ 0 := neg_nonpos.mpr hfx
      rw [ENNReal.ofReal_of_nonpos hle, ENNReal.ofReal_eq_zero] at hx
      exact le_antisymm hx hfx
    · push Not at hfx
      have hge : 0 ≤ -f x := neg_nonneg.mpr hfx.le
      rw [ENNReal.ofReal_of_nonpos hfx.le, eq_comm, ENNReal.ofReal_eq_zero] at hx
      linarith
  by_cases hs1 : realDensitySigned hf₁_int = 0
  · refine ⟨realDensitySigned hf₂_int, hzm hf₂_int fun q hq ↦ (hf_fourier_vanish q hq).2,
      ?_, hquad_zero hf₂_int fun q hq ↦ (hf_fourier_vanish q hq).2⟩
    intro hs2
    have hf1_ae := hae_of_realDensitySigned_eq_zero hf₁_int hs1
    have hf2_ae := hae_of_realDensitySigned_eq_zero hf₂_int hs2
    have hcont_mod : Continuous modG := by
      dsimp only [modG]
      fun_prop
    have hmod0 : modG =ᵐ[volume] 0 := by
      filter_upwards [hf1_ae, hf2_ae] with x hx1 hx2
      exact Complex.ext hx1 hx2
    have hall : modG = 0 := (Continuous.ae_eq_iff_eq volume hcont_mod continuous_const).mp hmod0
    have hg0 : (g : V → ℂ) = 0 := by
      ext x
      have hx := congrFun hall x
      dsimp only [modG, Pi.zero_apply] at hx
      exact (mul_eq_zero.mp hx).resolve_left (Complex.exp_ne_zero _)
    have hη0 : η 0 = 0 := by
      have h1 := congrFun hg_fourier 0
      rw [TauCeti.fourier_eq_integral_fourierAtom_mul, hg0] at h1
      simpa using h1.symm
    have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr).le)
    change (b 0 : ℂ) = 0 at hη0
    rw [hb0, Complex.ofReal_one] at hη0
    exact one_ne_zero hη0
  · exact ⟨realDensitySigned hf₁_int, hzm hf₁_int fun q hq ↦ (hf_fourier_vanish q hq).1,
      hs1, hquad_zero hf₁_int fun q hq ↦ (hf_fourier_vanish q hq).1⟩

/-- **Sriperumbudur--Gretton--Fukumizu--Sch\"olkopf--Lanckriet full-support theorem.**
On a nontrivial finite-dimensional real inner-product space `V`, a continuous positive
semidefinite translation-invariant kernel $k(x, y) = \psi(x - y)$ is characteristic if and only if
its Bochner spectral measure $\Lambda$ has full topological support $\mathrm{supp}(\Lambda) = V$.
-/
theorem isCharacteristicKernel_translationInvariant_iff_support_eq_univ [Nontrivial V]
    {ψ : V → ℝ} (hcont : Continuous ψ) (hpd : Matrix.PosSemidef fun x y : V ↦ ψ (x - y)) :
    IsCharacteristicKernel (fun x y ↦ ψ (x - y)) ↔
      MeasureTheory.Measure.support (TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)) = Set.univ := by
  set Λ := TauCeti.bochnerMeasure fun z : V ↦ (ψ z : ℂ)
  constructor
  · intro hchar
    by_contra hsupp
    obtain ⟨s, hzm, hsne, hquad⟩ :=
      exists_zeroMass_ne_zero_of_support_ne_univ (bochnerMeasure_map_neg hcont hpd) hsupp
    have hpos := hchar s hzm hsne
    rw [kernelQuadForm_translationInvariant_eq hcont hpd s] at hpos
    linarith
  · intro hsupp s _ hsne
    have hnonneg : 0 ≤ kernelQuadForm (fun x y ↦ ψ (x - y)) s := by
      rw [kernelQuadForm_translationInvariant_eq hcont hpd s]
      exact integral_nonneg fun _ ↦ sq_nonneg _
    refine lt_of_le_of_ne hnonneg ?_
    intro heq
    have hquad0 : ∫ q, ‖signedFourierTransform s q‖ ^ 2 ∂Λ = 0 := by
      rw [← kernelQuadForm_translationInvariant_eq hcont hpd s, ← heq]
    have hae : (fun q ↦ ‖signedFourierTransform s q‖ ^ 2) =ᵐ[Λ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        (integrable_norm_signedFourierTransform_sq s Λ)).mp hquad0
    have hall_zero : ∀ q : V, signedFourierTransform s q = 0 := by
      intro q
      by_contra hne
      let u : Set V := {q' : V | signedFourierTransform s q' ≠ 0}
      have hu_open : IsOpen u :=
        isOpen_ne_fun (continuous_signedFourierTransform s) continuous_const
      have hq_mem : q ∈ MeasureTheory.Measure.support Λ := by
        rw [hsupp]
        exact Set.mem_univ q
      have hu_pos : 0 < Λ u := by
        have hmem := hq_mem
        rw [MeasureTheory.Measure.support_eq_forall_isOpen] at hmem
        exact hmem u hne hu_open
      have hu_sub : u ⊆ {q' : V | ¬ ‖signedFourierTransform s q'‖ ^ 2 = 0} := by
        intro q' hq'
        simp only [Set.mem_ofPred_eq, sq_eq_zero_iff, norm_eq_zero]
        exact hq'
      have hu_zero : Λ u = 0 := measure_mono_null hu_sub (ae_iff.mp hae)
      exact hu_pos.ne' hu_zero
    exact hsne (ext_of_signedFourierTransform_eq_zero hall_zero)

end BochnerSupportCriterion

end MeasureTheory.SignedMeasure
