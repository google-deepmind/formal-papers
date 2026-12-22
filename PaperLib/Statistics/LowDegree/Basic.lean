module

public import PaperLib.Combinatorics.BooleanFunction.HypercontractiveBasis
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import TauCeti.Combinatorics.SimpleGraph.Measurable.Basic
public import TauCeti.Combinatorics.SimpleGraph.Measurable.Realize

import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Finite-Space Low-Degree Projections and Fourier–Walsh Expansions on Simple Graphs

This module develops the Hilbert-space foundation for the low-degree polynomial method on finite
probability spaces $(\Omega, \mu)$ and on finite simple graphs `SimpleGraph V` equipped with the
Erdős–Rényi null measure `SimpleGraph.binomialRandomMeasure V q`:

1. **Finite-space $L^2(\mu)$ projection and variational optimality**: `MeasureTheory.probInner`,
   `MeasureTheory.probNormSq`, `MeasureTheory.probNorm`, `MeasureTheory.likelihoodRatio`,
   `MeasureTheory.probWeightedMap`, and `MeasureTheory.probProj` via isometric embedding into
   `EuclideanSpace ℝ Ω` and `Submodule.starProjection`, together with the projection inner-product
   identity, $1 \le \|L_V\|_\mu$, unique variational optimality
   `MeasureTheory.isGreatest_integral_unitSphere_probProj` (maximizing $\mathbb{E}_\nu[f]$ over
   unit-$L^2(\mu)$ elements $f \in V$, Lemma 1 of Kunisky, Wein, and Bandeira / Hopkins), and
   Parseval norm expansion along finite orthonormal bases.
2. **Graph Fourier–Walsh characters and Parseval formula**: `SimpleGraph.NonDiagPair`, the
   bijection `SimpleGraph.simpleGraphEquivNonDiagSubset`, measure equivalence between
   `SimpleGraph.binomialRandomMeasure V q` and `pBiasedExpect`, the $q$-independent
   coordinate-degree subspace `SimpleGraph.lowDegreeSubspace`, orthonormal basis
   `SimpleGraph.graphChar`, and `SimpleGraph.lowDegreeLikelihoodRatio` with exact Parseval
   identities $\|L_{\le D}\|_{H_0}^2 = 1 + \sum_{1 \le |S| \le D} (\mathbb{E}_{H_1}[\chi_S])^2$,
   $1 \le \|L_{\le D}\|_{H_0}$, and concrete `Fin 2` witnesses.

## Main declarations

- `MeasureTheory.probInner`, `MeasureTheory.probNormSq`, `MeasureTheory.probNorm`,
  `MeasureTheory.likelihoodRatio`, `MeasureTheory.probWeightedMap`, `MeasureTheory.probProj`.
- `MeasureTheory.integral_eq_probInner_probProj`, `MeasureTheory.one_le_probNorm_probProj`,
  `MeasureTheory.integral_le_probNorm_probProj`,
  `MeasureTheory.integral_eq_probNorm_probProj_iff`,
  `MeasureTheory.isGreatest_integral_unitSphere_probProj`,
  `MeasureTheory.probNormSq_probProj_eq_sum_orthonormal`.
- `SimpleGraph.NonDiagPair`, `SimpleGraph.simpleGraphEquivNonDiagSubset`,
  `SimpleGraph.binomialRandomMeasure_real_singleton_eq_pBiasedWeight`,
  `SimpleGraph.integral_binomialRandomMeasure_eq_pBiasedExpect`,
  `SimpleGraph.edgeIndicatorMonomial`, `SimpleGraph.lowDegreeSubspace`, `SimpleGraph.graphChar`,
  `SimpleGraph.lowDegreeLikelihoodRatio`, `SimpleGraph.probNormSq_lowDegreeLikelihoodRatio_eq_sum`,
  `SimpleGraph.probNormSq_lowDegreeLikelihoodRatio_eq_one_add`,
  `SimpleGraph.one_le_probNorm_lowDegreeLikelihoodRatio`,
  `SimpleGraph.probNorm_lowDegreeLikelihoodRatio_self`,
  `SimpleGraph.exists_one_lt_probNorm_lowDegreeLikelihoodRatio`.

## References

* Asaf Rotenberg, Wasim Huleihel, Ofer Shayevitz, *Planted Bipartite Graph Detection*,
  arXiv:2302.03658 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset BigOperators RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Finite-Space $L^2(\mu)$ Inner Product, Projection, and Variational Optimality -/

section FiniteProbHilbert

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Inner product $\langle f, g \rangle_\mu := \mathbb{E}_\mu[f g]$ on a finite space. -/
noncomputable def probInner (μ : Measure Ω) (f g : Ω → ℝ) : ℝ :=
  ∫ ω, f ω * g ω ∂μ

/-- Definitional unfolding of `MeasureTheory.probInner`. -/
lemma probInner_def (μ : Measure Ω) (f g : Ω → ℝ) :
    probInner μ f g = ∫ ω, f ω * g ω ∂μ := rfl

/-- Squared $L^2(\mu)$-norm $\|f\|_\mu^2 := \mathbb{E}_\mu[f^2]$. -/
noncomputable def probNormSq (μ : Measure Ω) (f : Ω → ℝ) : ℝ :=
  probInner μ f f

/-- Definitional unfolding of `MeasureTheory.probNormSq`. -/
lemma probNormSq_def (μ : Measure Ω) (f : Ω → ℝ) :
    probNormSq μ f = probInner μ f f := rfl

/-- $L^2(\mu)$-norm $\|f\|_\mu := \sqrt{\mathbb{E}_\mu[f^2]}$. -/
noncomputable def probNorm (μ : Measure Ω) (f : Ω → ℝ) : ℝ :=
  Real.sqrt (probNormSq μ f)

/-- Definitional unfolding of `MeasureTheory.probNorm`. -/
lemma probNorm_def (μ : Measure Ω) (f : Ω → ℝ) :
    probNorm μ f = Real.sqrt (probNormSq μ f) := rfl

/-- Pointwise likelihood ratio $L(\omega) := \nu(\{\omega\}) / \mu(\{\omega\})$. -/
noncomputable def likelihoodRatio (μ ν : Measure Ω) (ω : Ω) : ℝ :=
  ν.real {ω} / μ.real {ω}

/-- Definitional unfolding of `MeasureTheory.likelihoodRatio`. -/
lemma likelihoodRatio_def (μ ν : Measure Ω) (ω : Ω) :
    likelihoodRatio μ ν ω = ν.real {ω} / μ.real {ω} := rfl

lemma probNormSq_nonneg (μ : Measure Ω) (f : Ω → ℝ) : 0 ≤ probNormSq μ f := by
  rw [probNormSq_def, probInner_def]
  exact integral_nonneg fun ω ↦ mul_self_nonneg (f ω)

lemma probNorm_nonneg (μ : Measure Ω) (f : Ω → ℝ) : 0 ≤ probNorm μ f :=
  Real.sqrt_nonneg _

@[simp]
lemma sq_probNorm (μ : Measure Ω) (f : Ω → ℝ) : (probNorm μ f) ^ 2 = probNormSq μ f :=
  Real.sq_sqrt (probNormSq_nonneg μ f)

lemma probInner_comm (μ : Measure Ω) (f g : Ω → ℝ) :
    probInner μ f g = probInner μ g f := by
  simp only [probInner_def, mul_comm]

@[simp]
lemma probNormSq_one (μ : Measure Ω) [IsProbabilityMeasure μ] :
    probNormSq μ (fun _ ↦ 1) = 1 := by
  rw [probNormSq_def, probInner_def]
  simp

@[simp]
lemma probNorm_one (μ : Measure Ω) [IsProbabilityMeasure μ] :
    probNorm μ (fun _ ↦ 1) = 1 := by
  simp [probNorm_def]

@[simp]
lemma probInner_zero_left (μ : Measure Ω) (g : Ω → ℝ) : probInner μ 0 g = 0 := by
  simp [probInner_def]

@[simp]
lemma probInner_zero_right (μ : Measure Ω) (f : Ω → ℝ) : probInner μ f 0 = 0 := by
  simp [probInner_def]

@[simp]
lemma probNormSq_zero (μ : Measure Ω) : probNormSq μ 0 = 0 := by
  simp [probNormSq_def]

@[simp]
lemma probNorm_zero (μ : Measure Ω) : probNorm μ 0 = 0 := by
  simp [probNorm_def]

lemma probInner_smul_left (μ : Measure Ω) (c : ℝ) (f g : Ω → ℝ) :
    probInner μ (c • f) g = c * probInner μ f g := by
  rw [probInner_def, probInner_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
  simp [Pi.smul_apply, smul_eq_mul, mul_assoc]

lemma probInner_smul_right (μ : Measure Ω) (c : ℝ) (f g : Ω → ℝ) :
    probInner μ f (c • g) = c * probInner μ f g := by
  rw [probInner_comm, probInner_smul_left, probInner_comm]

/-- Isometric linear map $f \mapsto (\sqrt{\mu(\{\omega\})}\, f(\omega))_{\omega \in \Omega}$
into `EuclideanSpace ℝ Ω`. -/
noncomputable def probWeightedMap (μ : Measure Ω) : (Ω → ℝ) →ₗ[ℝ] EuclideanSpace ℝ Ω where
  toFun f := WithLp.toLp 2 (fun ω ↦ Real.sqrt (μ.real {ω}) * f ω)
  map_add' f g := by ext ω; simp [mul_add]
  map_smul' c f := by
    ext ω
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, WithLp.ofLp_smul]
    ring

/-- Definitional evaluation of `MeasureTheory.probWeightedMap`. -/
@[simp]
lemma probWeightedMap_apply (μ : Measure Ω) (f : Ω → ℝ) (ω : Ω) :
    probWeightedMap μ f ω = Real.sqrt (μ.real {ω}) * f ω := rfl

lemma probWeightedMap_injective {μ : Measure Ω} (hμ : ∀ ω, 0 < μ.real {ω}) :
    Function.Injective (probWeightedMap μ) := by
  intro f g hfg
  ext ω
  have hω : probWeightedMap μ f ω = probWeightedMap μ g ω := by rw [hfg]
  simp only [probWeightedMap_apply] at hω
  exact mul_left_cancel₀ (Real.sqrt_pos.mpr (hμ ω)).ne' hω

section FintypeSum

variable [Fintype Ω] [MeasurableSingletonClass Ω]

lemma probInner_eq_sum (μ : Measure Ω) [IsFiniteMeasure μ] (f g : Ω → ℝ) :
    probInner μ f g = ∑ ω : Ω, μ.real {ω} * (f ω * g ω) := by
  rw [probInner_def, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [smul_eq_mul]

lemma probNormSq_eq_sum (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ) :
    probNormSq μ f = ∑ ω : Ω, μ.real {ω} * (f ω) ^ 2 := by
  rw [probNormSq_def, probInner_eq_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [sq]

lemma inner_probWeightedMap (μ : Measure Ω) [IsFiniteMeasure μ] (f g : Ω → ℝ) :
    ⟪probWeightedMap μ f, probWeightedMap μ g⟫ = probInner μ f g := by
  rw [PiLp.inner_apply, probInner_eq_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, probWeightedMap_apply]
  have hsq : Real.sqrt (μ.real {ω}) * Real.sqrt (μ.real {ω}) = μ.real {ω} :=
    Real.mul_self_sqrt measureReal_nonneg
  calc
    Real.sqrt (μ.real {ω}) * g ω * (Real.sqrt (μ.real {ω}) * f ω)
      = (Real.sqrt (μ.real {ω}) * Real.sqrt (μ.real {ω})) * (f ω * g ω) := by ring
    _ = μ.real {ω} * (f ω * g ω) := by rw [hsq]

lemma norm_probWeightedMap (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ) :
    ‖probWeightedMap μ f‖ = probNorm μ f := by
  rw [norm_eq_sqrt_real_inner, inner_probWeightedMap, probNorm_def, probNormSq_def]

end FintypeSum

section FiniteAdd

variable [Finite Ω] [MeasurableSingletonClass Ω]

lemma probInner_add_left (μ : Measure Ω) [IsFiniteMeasure μ] (f₁ f₂ g : Ω → ℝ) :
    probInner μ (f₁ + f₂) g = probInner μ f₁ g + probInner μ f₂ g := by
  let _ := Fintype.ofFinite Ω
  simp only [probInner_eq_sum, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]

lemma probInner_sub_left (μ : Measure Ω) [IsFiniteMeasure μ] (f₁ f₂ g : Ω → ℝ) :
    probInner μ (f₁ - f₂) g = probInner μ f₁ g - probInner μ f₂ g := by
  let _ := Fintype.ofFinite Ω
  simp only [probInner_eq_sum, Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]

lemma probInner_sum_left {ι : Type*} (s : Finset ι) (μ : Measure Ω) [IsFiniteMeasure μ]
    (b : ι → Ω → ℝ) (g : Ω → ℝ) :
    probInner μ (∑ i ∈ s, b i) g = ∑ i ∈ s, probInner μ (b i) g := by
  let _ := Fintype.ofFinite Ω
  simp only [probInner_eq_sum, Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

lemma probInner_likelihoodRatio {μ : Measure Ω} [IsFiniteMeasure μ] (hμ : ∀ ω, 0 < μ.real {ω})
    (ν : Measure Ω) [IsFiniteMeasure ν] (g : Ω → ℝ) :
    probInner μ (likelihoodRatio μ ν) g = ∫ ω, g ω ∂ν := by
  let _ := Fintype.ofFinite Ω
  rw [probInner_eq_sum, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [likelihoodRatio_def, smul_eq_mul]
  field_simp [(hμ ω).ne']

lemma probInner_le_probNorm_mul_probNorm (μ : Measure Ω) [IsFiniteMeasure μ] (f g : Ω → ℝ) :
    probInner μ f g ≤ probNorm μ f * probNorm μ g := by
  let _ := Fintype.ofFinite Ω
  rw [← inner_probWeightedMap, ← norm_probWeightedMap, ← norm_probWeightedMap]
  exact real_inner_le_norm (probWeightedMap μ f) (probWeightedMap μ g)

end FiniteAdd

section FintypeProj

variable [Fintype Ω]

/-- Orthogonal projection onto a linear subspace $V \subseteq (\Omega \to \mathbb{R})$ with
respect to `MeasureTheory.probInner μ`. -/
noncomputable def probProj (μ : Measure Ω) (V : Submodule ℝ (Ω → ℝ)) (f : Ω → ℝ) (ω : Ω) : ℝ :=
  (V.map (probWeightedMap μ)).starProjection (probWeightedMap μ f) ω / Real.sqrt (μ.real {ω})

/-- Definitional unfolding of `MeasureTheory.probProj`. -/
lemma probProj_def (μ : Measure Ω) (V : Submodule ℝ (Ω → ℝ)) (f : Ω → ℝ) (ω : Ω) :
    probProj μ V f ω =
      (V.map (probWeightedMap μ)).starProjection (probWeightedMap μ f) ω /
        Real.sqrt (μ.real {ω}) := rfl

lemma probWeightedMap_probProj {μ : Measure Ω} (hμ : ∀ ω, 0 < μ.real {ω})
    (V : Submodule ℝ (Ω → ℝ)) (f : Ω → ℝ) :
    probWeightedMap μ (probProj μ V f) =
      (V.map (probWeightedMap μ)).starProjection (probWeightedMap μ f) := by
  ext ω
  rw [probWeightedMap_apply, probProj_def,
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hμ ω)).ne']

lemma probProj_mem {μ : Measure Ω} (hμ : ∀ ω, 0 < μ.real {ω})
    (V : Submodule ℝ (Ω → ℝ)) (f : Ω → ℝ) : probProj μ V f ∈ V := by
  rcases Submodule.mem_map.mp (Submodule.starProjection_apply_mem
    (V.map (probWeightedMap μ)) (probWeightedMap μ f)) with ⟨h, hhV, hhp⟩
  have hEq : probProj μ V f = h := by
    apply probWeightedMap_injective hμ
    rw [probWeightedMap_probProj hμ, hhp]
  rwa [hEq]

section FintypeProjMeasure

variable [MeasurableSingletonClass Ω]

lemma probInner_probProj_eq {μ : Measure Ω} [IsFiniteMeasure μ] (hμ : ∀ ω, 0 < μ.real {ω})
    {V : Submodule ℝ (Ω → ℝ)} {g : Ω → ℝ} (hg : g ∈ V) (f : Ω → ℝ) :
    probInner μ (probProj μ V f) g = probInner μ f g := by
  have hzero := (V.map (probWeightedMap μ)).starProjection_inner_eq_zero
    (probWeightedMap μ f) (probWeightedMap μ g) (Submodule.mem_map_of_mem hg)
  rw [inner_sub_left, sub_eq_zero] at hzero
  rw [← inner_probWeightedMap, probWeightedMap_probProj hμ, ← hzero, inner_probWeightedMap]

/-- For every $g \in V$, $\mathbb{E}_\nu[g] = \langle L_V, g \rangle_\mu$, where
$L_V$ is the $L^2(\mu)$-orthogonal projection of $\mathrm{d}\nu / \mathrm{d}\mu$ onto $V$. -/
theorem integral_eq_probInner_probProj {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ : ∀ ω, 0 < μ.real {ω}) (ν : Measure Ω) [IsFiniteMeasure ν]
    {V : Submodule ℝ (Ω → ℝ)} {g : Ω → ℝ} (hg : g ∈ V) :
    ∫ ω, g ω ∂ν = probInner μ (probProj μ V (likelihoodRatio μ ν)) g := by
  rw [← probInner_likelihoodRatio hμ ν g, probInner_probProj_eq hμ hg]

/-- If the constant function $1$ belongs to $V$ and $\mu, \nu$ are probability measures, then
$1 \le \|L_V\|_\mu$. -/
theorem one_le_probNorm_probProj {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hμ : ∀ ω, 0 < μ.real {ω}) (ν : Measure Ω) [IsProbabilityMeasure ν]
    {V : Submodule ℝ (Ω → ℝ)} (h1 : (fun _ ↦ (1 : ℝ)) ∈ V) :
    1 ≤ probNorm μ (probProj μ V (likelihoodRatio μ ν)) := by
  have hInt : (∫ ω, (1 : ℝ) ∂ν) = 1 := by simp
  calc
    (1 : ℝ) = ∫ ω, (1 : ℝ) ∂ν := hInt.symm
    _ = probInner μ (probProj μ V (likelihoodRatio μ ν)) (fun _ ↦ 1) :=
        integral_eq_probInner_probProj hμ ν h1
    _ ≤ probNorm μ (probProj μ V (likelihoodRatio μ ν)) * probNorm μ (fun _ ↦ (1 : ℝ)) :=
        probInner_le_probNorm_mul_probNorm μ _ _
    _ = probNorm μ (probProj μ V (likelihoodRatio μ ν)) := by
        rw [probNorm_one, mul_one]

/-- **Low-degree optimality upper bound**: for every $f \in V$ with $\|f\|_\mu^2 = 1$,
$\mathbb{E}_\nu[f] \le \|L_V\|_\mu$. -/
theorem integral_le_probNorm_probProj {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ : ∀ ω, 0 < μ.real {ω}) (ν : Measure Ω) [IsFiniteMeasure ν]
    {V : Submodule ℝ (Ω → ℝ)} {f : Ω → ℝ} (hfV : f ∈ V) (hfNorm : probNormSq μ f = 1) :
    ∫ ω, f ω ∂ν ≤ probNorm μ (probProj μ V (likelihoodRatio μ ν)) := by
  rw [integral_eq_probInner_probProj hμ ν hfV]
  have hfn : probNorm μ f = 1 := by rw [probNorm_def, hfNorm, Real.sqrt_one]
  calc
    probInner μ (probProj μ V (likelihoodRatio μ ν)) f
      ≤ probNorm μ (probProj μ V (likelihoodRatio μ ν)) * probNorm μ f :=
        probInner_le_probNorm_mul_probNorm μ _ f
    _ = probNorm μ (probProj μ V (likelihoodRatio μ ν)) := by rw [hfn, mul_one]

/-- **Unique maximizer characterization**: when $(1 : \Omega \to \mathbb{R}) \in V$ and
$\mu, \nu$ are probability measures, $f \in V$ with $\|f\|_\mu^2 = 1$ attains
$\mathbb{E}_\nu[f] = \|L_V\|_\mu$ if and only if $f = \|L_V\|_\mu^{-1} \cdot L_V$. -/
theorem integral_eq_probNorm_probProj_iff {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hμ : ∀ ω, 0 < μ.real {ω}) (ν : Measure Ω) [IsProbabilityMeasure ν]
    {V : Submodule ℝ (Ω → ℝ)} (h1 : (fun _ ↦ (1 : ℝ)) ∈ V) {f : Ω → ℝ}
    (hfV : f ∈ V) (hfNorm : probNormSq μ f = 1) :
    ∫ ω, f ω ∂ν = probNorm μ (probProj μ V (likelihoodRatio μ ν)) ↔
      f = (probNorm μ (probProj μ V (likelihoodRatio μ ν)))⁻¹ •
        probProj μ V (likelihoodRatio μ ν) := by
  set LV : Ω → ℝ := probProj μ V (likelihoodRatio μ ν)
  set c : ℝ := probNorm μ LV
  have hcPos : 0 < c := lt_of_lt_of_le zero_lt_one (one_le_probNorm_probProj hμ ν h1)
  have hcNe : c ≠ 0 := hcPos.ne'
  constructor
  · intro hEq
    have hDiffNorm : ‖probWeightedMap μ (f - c⁻¹ • LV)‖ ^ 2 = 0 := by
      have hSub : probWeightedMap μ (f - c⁻¹ • LV) =
          probWeightedMap μ f - c⁻¹ • probWeightedMap μ LV := by
        rw [map_sub, map_smul]
      rw [hSub, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hcPos.le),
        norm_probWeightedMap, norm_probWeightedMap, probNorm_def, hfNorm, Real.sqrt_one, one_pow,
        inv_mul_cancel₀ hcNe, one_pow, inner_smul_right, inner_probWeightedMap, probInner_comm,
        ← integral_eq_probInner_probProj hμ ν hfV, hEq]
      field_simp [hcNe]
      ring
    have hZero : probWeightedMap μ (f - c⁻¹ • LV) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hDiffNorm)
    have hSubZero : f - c⁻¹ • LV = 0 := by
      apply probWeightedMap_injective hμ
      rw [hZero, map_zero]
    exact sub_eq_zero.mp hSubZero
  · intro hfEq
    rw [hfEq]
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
    rw [integral_eq_probInner_probProj hμ ν (probProj_mem hμ V _), ← probNormSq_def, ← sq_probNorm]
    change c⁻¹ * c ^ 2 = c
    field_simp [hcNe]

/-- **Variational optimality identity**: when $1 \in V$, $\|L_V\|_\mu$ is the greatest
value of $\mathbb{E}_\nu[f]$ over all $f \in V$ satisfying $\|f\|_\mu^2 = 1$. -/
theorem isGreatest_integral_unitSphere_probProj {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hμ : ∀ ω, 0 < μ.real {ω}) (ν : Measure Ω) [IsProbabilityMeasure ν]
    {V : Submodule ℝ (Ω → ℝ)} (h1 : (fun _ ↦ (1 : ℝ)) ∈ V) :
    IsGreatest {x : ℝ | ∃ f ∈ V, probNormSq μ f = 1 ∧ ∫ ω, f ω ∂ν = x}
      (probNorm μ (probProj μ V (likelihoodRatio μ ν))) := by
  set LV : Ω → ℝ := probProj μ V (likelihoodRatio μ ν)
  set c : ℝ := probNorm μ LV
  have hcPos : 0 < c := lt_of_lt_of_le zero_lt_one (one_le_probNorm_probProj hμ ν h1)
  have hcNe : c ≠ 0 := hcPos.ne'
  refine ⟨⟨c⁻¹ • LV, V.smul_mem c⁻¹ (probProj_mem hμ V _), ?_, ?_⟩, ?_⟩
  · rw [probNormSq_def, probInner_smul_left, probInner_smul_right, ← probNormSq_def, ← sq_probNorm]
    change c⁻¹ * (c⁻¹ * c ^ 2) = 1
    field_simp [hcNe]
  · simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
    rw [integral_eq_probInner_probProj hμ ν (probProj_mem hμ V _), ← probNormSq_def, ← sq_probNorm]
    change c⁻¹ * c ^ 2 = c
    field_simp [hcNe]
  · rintro _ ⟨f, hfV, hfNorm, rfl⟩
    exact integral_le_probNorm_probProj hμ ν hfV hfNorm

/-- **Parseval formula for subspace projection**: if $\{b_i\}_{i \in \iota}$ is an orthonormal
family spanning $V$ under `probInner μ`, then
$\|P_V h\|_\mu^2 = \sum_i \langle h, b_i \rangle_\mu^2$. -/
theorem probNormSq_probProj_eq_sum_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hμ : ∀ ω, 0 < μ.real {ω})
    {V : Submodule ℝ (Ω → ℝ)} {b : ι → Ω → ℝ} (hSpan : V = Submodule.span ℝ (Set.range b))
    (hOrtho : ∀ i j, probInner μ (b i) (b j) = if i = j then 1 else 0) (h : Ω → ℝ) :
    probNormSq μ (probProj μ V h) = ∑ i : ι, (probInner μ h (b i)) ^ 2 := by
  set P : Ω → ℝ := probProj μ V h
  have hPmem : P ∈ V := probProj_mem hμ V h
  rw [hSpan] at hPmem
  rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hPmem with ⟨c, hc⟩
  have hP_eq : P = ∑ i : ι, c i • b i := by
    rw [← hc]
    exact Finsupp.sum_fintype c (fun i x ↦ x • b i) (fun i ↦ zero_smul ℝ (b i))
  have hbMem : ∀ i : ι, b i ∈ V := fun i ↦ by
    rw [hSpan]; exact Submodule.subset_span ⟨i, rfl⟩
  have hcEq : ∀ i : ι, c i = probInner μ h (b i) := fun i ↦ by
    have hinner : probInner μ P (b i) = probInner μ h (b i) := probInner_probProj_eq hμ (hbMem i) h
    rw [hP_eq, probInner_sum_left] at hinner
    have hsum : (∑ j : ι, probInner μ (c j • b j) (b i)) = c i := by
      simp only [probInner_smul_left, hOrtho, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    exact hsum ▸ hinner
  have hPnorm : probNormSq μ P = ∑ i : ι, (c i) ^ 2 := by
    rw [probNormSq_def]
    conv_lhs => rw [hP_eq]
    rw [probInner_sum_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [probInner_smul_left]
    have hinner2 : probInner μ (b i) (∑ j : ι, c j • b j) = c i := by
      rw [← hP_eq, probInner_comm, probInner_probProj_eq hμ (hbMem i) h, hcEq i]
    rw [hinner2, sq]
  rw [hPnorm]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hcEq i]

end FintypeProjMeasure

end FintypeProj

end FiniteProbHilbert

end MeasureTheory

namespace SimpleGraph

/-! ### 2. Hypercube Bijection, Fourier–Walsh Characters, and Graph Parseval Formula -/

section GraphFourier

open BooleanFunction BooleanFunction.GlobalHypercontractivity MeasureTheory

/-- Unordered pairs of distinct vertices in `V`, i.e., non-diagonal elements of `Sym2 V`. -/
abbrev NonDiagPair (V : Type*) : Type _ := {e : Sym2 V // ¬ e.IsDiag}

lemma card_nonDiagPair {V : Type*} [Fintype V] [DecidableEq V] :
    Fintype.card (NonDiagPair V) = (Fintype.card V).choose 2 :=
  Sym2.card_subtype_not_diag

/-- Canonical equivalence between finite simple graphs on `V` and subsets of non-diagonal pairs
`NonDiagPair V`. -/
noncomputable def simpleGraphEquivNonDiagSubset (V : Type*) [Fintype V] [DecidableEq V] :
    SimpleGraph V ≃ Finset (NonDiagPair V) where
  toFun G := by
    classical exact Finset.univ.filter fun e : NonDiagPair V ↦ e.val ∈ G.edgeSet
  invFun A := fromEdgeSet (Subtype.val '' (A : Set (NonDiagPair V)))
  left_inv G := by
    ext u v
    rw [fromEdgeSet_adj]
    constructor
    · rintro ⟨⟨⟨e, he⟩, hmem, heEq⟩, _⟩
      classical
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rw [← mem_edgeSet, ← heEq]
      exact hmem
    · intro huv
      have hne : u ≠ v := G.ne_of_adj huv
      have hnd : ¬ s(u, v).IsDiag := by simpa using hne
      classical
      refine ⟨⟨⟨s(u, v), hnd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, rfl⟩, hne⟩
  right_inv A := by
    ext e
    classical
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases e with ⟨eVal, hnd⟩
    induction eVal using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa using hnd
      rw [mem_edgeSet, fromEdgeSet_adj]
      constructor
      · rintro ⟨⟨e', he'A, he'Eq⟩, _⟩
        have hSub : e' = ⟨s(u, v), hnd⟩ := Subtype.ext he'Eq
        exact hSub ▸ he'A
      · intro heA
        exact ⟨⟨⟨s(u, v), hnd⟩, heA, rfl⟩, huv⟩

@[simp]
lemma mem_simpleGraphEquivNonDiagSubset_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {e : NonDiagPair V} :
    e ∈ simpleGraphEquivNonDiagSubset V G ↔ e.val ∈ G.edgeSet := by
  classical
  simp [simpleGraphEquivNonDiagSubset]

@[simp]
lemma card_simpleGraphEquivNonDiagSubset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    #(simpleGraphEquivNonDiagSubset V G) = #G.edgeFinset := by
  refine Finset.card_bij (fun e _ ↦ e.val) ?_ ?_ ?_
  · intro e he
    rw [mem_edgeFinset]
    exact mem_simpleGraphEquivNonDiagSubset_iff.mp he
  · intro e₁ _ e₂ _ hEq
    exact Subtype.ext hEq
  · intro e he
    rw [mem_edgeFinset] at he
    have hnd : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet he
    exact ⟨⟨e, hnd⟩, mem_simpleGraphEquivNonDiagSubset_iff.mpr he, rfl⟩

/-- Singleton probability mass under `binomialRandomMeasure V p` equals the $p$-biased hypercube
weight on `Finset (NonDiagPair V)`. -/
theorem binomialRandomMeasure_real_singleton_eq_pBiasedWeight {V : Type*} [Fintype V]
    [DecidableEq V] (p : unitInterval) (G : SimpleGraph V) :
    (binomialRandomMeasure V p).real {G} =
      pBiasedWeight (p : ℝ) (simpleGraphEquivNonDiagSubset V G) := by
  classical
  rw [← inhomogeneousRandomMeasure_const_eq_binomialRandomMeasure V p,
    inhomogeneousRandomMeasure_real_singleton, inhomogeneousWeight_const]
  have hNcard : G.edgeSet.ncard = #(simpleGraphEquivNonDiagSubset V G) := by
    rw [card_simpleGraphEquivNonDiagSubset, ← Set.ncard_coe_finset, coe_edgeFinset]
  rw [hNcard, pBiasedWeight_def, card_nonDiagPair]

/-- Under `binomialRandomMeasure V p`, expectations of functions factored through
`simpleGraphEquivNonDiagSubset V` equal `pBiasedExpect (p : ℝ)`. -/
theorem integral_binomialRandomMeasure_eq_pBiasedExpect {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) (g : Finset (NonDiagPair V) → ℝ) :
    ∫ G, g (simpleGraphEquivNonDiagSubset V G) ∂(binomialRandomMeasure V p) =
      pBiasedExpect (p : ℝ) g := by
  rw [integral_fintype Integrable.of_finite, pBiasedExpect_def]
  refine Fintype.sum_equiv (simpleGraphEquivNonDiagSubset V) _ _ fun G ↦ ?_
  rw [smul_eq_mul, binomialRandomMeasure_real_singleton_eq_pBiasedWeight]

lemma binomialRandomMeasure_real_singleton_pos {V : Type*} [Finite V]
    {p : unitInterval} (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (G : SimpleGraph V) :
    0 < (binomialRandomMeasure V p).real {G} := by
  classical
  let _ := Fintype.ofFinite V
  rw [binomialRandomMeasure_real_singleton_eq_pBiasedWeight]
  exact pBiasedWeight_pos hp _

/-- Edge-indicator monomial $\prod_{e \in S} \mathbf{1}_{e \in G}$ on `SimpleGraph V`. -/
noncomputable def edgeIndicatorMonomial {V : Type*} (S : Finset (NonDiagPair V))
    (G : SimpleGraph V) : ℝ :=
  ∏ e ∈ S, @ite ℝ (e.val ∈ G.edgeSet) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `SimpleGraph.edgeIndicatorMonomial`. -/
lemma edgeIndicatorMonomial_def {V : Type*} (S : Finset (NonDiagPair V)) (G : SimpleGraph V) :
    edgeIndicatorMonomial S G =
      ∏ e ∈ S, @ite ℝ (e.val ∈ G.edgeSet) (Classical.propDecidable _) 1 0 := rfl

@[simp]
lemma edgeIndicatorMonomial_empty {V : Type*} (G : SimpleGraph V) :
    edgeIndicatorMonomial (∅ : Finset (NonDiagPair V)) G = 1 := by
  simp [edgeIndicatorMonomial_def]

@[simp]
lemma edgeIndicatorMonomial_singleton {V : Type*} (e : NonDiagPair V) (G : SimpleGraph V) :
    edgeIndicatorMonomial {e} G =
      @ite ℝ (e.val ∈ G.edgeSet) (Classical.propDecidable _) 1 0 := by
  simp [edgeIndicatorMonomial_def]

lemma edgeIndicatorMonomial_insert {V : Type*} [DecidableEq V] {e : NonDiagPair V}
    {S : Finset (NonDiagPair V)} (he : e ∉ S) (G : SimpleGraph V) :
    edgeIndicatorMonomial (insert e S) G =
      edgeIndicatorMonomial {e} G * edgeIndicatorMonomial S G := by
  rw [edgeIndicatorMonomial_def, Finset.prod_insert he, edgeIndicatorMonomial_singleton,
    edgeIndicatorMonomial_def]

/-- The linear subspace of polynomial functions on `SimpleGraph V` of coordinate degree at most
`D`. Notice this subspace is independent of the edge-density parameter `q`. -/
noncomputable def lowDegreeSubspace (V : Type*) (D : ℕ) :
    Submodule ℝ (SimpleGraph V → ℝ) :=
  Submodule.span ℝ
    ((fun S : Finset (NonDiagPair V) ↦ edgeIndicatorMonomial S) '' {S | S.card ≤ D})

/-- Definitional unfolding of `SimpleGraph.lowDegreeSubspace`. -/
lemma lowDegreeSubspace_def (V : Type*) (D : ℕ) :
    lowDegreeSubspace V D =
      Submodule.span ℝ
        ((fun S : Finset (NonDiagPair V) ↦ edgeIndicatorMonomial S) '' {S | S.card ≤ D}) := rfl

lemma one_mem_lowDegreeSubspace (V : Type*) (D : ℕ) :
    (fun _ : SimpleGraph V ↦ (1 : ℝ)) ∈ lowDegreeSubspace V D := by
  rw [lowDegreeSubspace_def]
  have hFun : (fun _ : SimpleGraph V ↦ (1 : ℝ)) =
      edgeIndicatorMonomial (∅ : Finset (NonDiagPair V)) := by
    ext G; simp
  rw [hFun]
  exact Submodule.subset_span ⟨∅, by simp, rfl⟩

/-- The $p$-biased Fourier–Walsh basis character $\chi_S(G)$ indexed by
`S : Finset (NonDiagPair V)`. -/
noncomputable def graphChar {V : Type*} [Fintype V] [DecidableEq V] (p : ℝ)
    (S : Finset (NonDiagPair V)) (G : SimpleGraph V) : ℝ :=
  pBiasedBasis p S (simpleGraphEquivNonDiagSubset V G)

/-- Definitional unfolding of `SimpleGraph.graphChar`. -/
lemma graphChar_def {V : Type*} [Fintype V] [DecidableEq V] (p : ℝ)
    (S : Finset (NonDiagPair V)) (G : SimpleGraph V) :
    graphChar p S G = pBiasedBasis p S (simpleGraphEquivNonDiagSubset V G) := rfl

@[simp]
lemma graphChar_empty {V : Type*} [Fintype V] [DecidableEq V] (p : ℝ) (G : SimpleGraph V) :
    graphChar p ∅ G = 1 := by
  simp [graphChar_def]

lemma graphChar_eq_prod {V : Type*} [Fintype V] [DecidableEq V] (p : ℝ)
    (S : Finset (NonDiagPair V)) (G : SimpleGraph V) :
    graphChar p S G =
      ∏ e ∈ S, ((@ite ℝ (e.val ∈ G.edgeSet) (Classical.propDecidable _) 1 0 - p) /
        Real.sqrt (p * (1 - p))) := by
  rw [graphChar_def, pBiasedBasis_def]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [pBiasedChar_def]
  by_cases he : e.val ∈ G.edgeSet <;> simp [he]

lemma graphChar_insert {V : Type*} [DecidableEq V] [Fintype V] (p : ℝ)
    {e : NonDiagPair V} {S : Finset (NonDiagPair V)} (he : e ∉ S) (G : SimpleGraph V) :
    graphChar p (insert e S) G = graphChar p {e} G * graphChar p S G := by
  simp only [graphChar_def, pBiasedBasis_insert he, pBiasedBasis_singleton]

lemma graphChar_mem_lowDegreeSubspace {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℝ) {S : Finset (NonDiagPair V)} {D : ℕ} (hSD : S.card ≤ D) :
    graphChar p S ∈ lowDegreeSubspace V D := by
  classical
  set σ : ℝ := Real.sqrt (p * (1 - p))
  have hStepMul : ∀ U : Finset (NonDiagPair V),
      (fun G : SimpleGraph V ↦
        ∏ x ∈ U, ((@ite ℝ (x.val ∈ G.edgeSet) (Classical.propDecidable _) 1 0 - p) / σ)) ∈
        Submodule.span ℝ ((fun R : Finset (NonDiagPair V) ↦ edgeIndicatorMonomial R) ''
          {R | R ⊆ U}) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      have h1 : (fun G : SimpleGraph V ↦
          ∏ x ∈ (∅ : Finset (NonDiagPair V)),
            ((@ite ℝ (x.val ∈ G.edgeSet) (Classical.propDecidable _) 1 0 - p) / σ)) =
          edgeIndicatorMonomial ∅ := by
        ext G; simp
      rw [h1]
      exact Submodule.subset_span ⟨∅, Finset.Subset.refl _, rfl⟩
    | @insert a U haU ihU =>
      rcases (Submodule.mem_span_image_iff_exists_fun ℝ).mp ihU with ⟨t, htU, c, hcEq⟩
      have hSum : (fun G : SimpleGraph V ↦
          ∏ x ∈ insert a U,
            ((@ite ℝ (x.val ∈ G.edgeSet) (Classical.propDecidable _) 1 0 - p) / σ)) =
          (∑ R : t, (c R * σ⁻¹) • edgeIndicatorMonomial (insert a R.val)) -
          (∑ R : t, (c R * (p / σ)) • edgeIndicatorMonomial R.val) := by
        ext G
        have hGc := congrFun hcEq G
        simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hGc ⊢
        rw [Finset.prod_insert haU, ← hGc, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun R _ ↦ ?_
        have hRU : R.val ⊆ U := htU R.property
        have haR : a ∉ R.val := fun h ↦ haU (hRU h)
        rw [edgeIndicatorMonomial_insert haR, edgeIndicatorMonomial_singleton]
        ring
      rw [hSum]
      refine Submodule.sub_mem _ (Submodule.sum_mem _ fun R _ ↦ Submodule.smul_mem _ _ ?_)
        (Submodule.sum_mem _ fun R _ ↦ Submodule.smul_mem _ _ ?_)
      · exact Submodule.subset_span ⟨insert a R.val,
          Finset.insert_subset_insert a (htU R.property), rfl⟩
      · exact Submodule.subset_span ⟨R.val, Finset.Subset.trans (htU R.property)
          (Finset.subset_insert a U), rfl⟩
  have hFun : graphChar p S = fun G ↦
      ∏ e ∈ S, ((@ite ℝ (e.val ∈ G.edgeSet) (Classical.propDecidable _) 1 0 - p) / σ) :=
    funext (graphChar_eq_prod p S)
  rw [hFun]
  exact Submodule.span_mono
    (Set.image_mono (show {R : Finset (NonDiagPair V) | R ⊆ S} ⊆ {R | R.card ≤ D} from
      fun R (hRS : R ⊆ S) ↦ (Finset.card_le_card hRS).trans hSD))
    (hStepMul S)

lemma edgeIndicatorMonomial_mem_span_graphChar {V : Type*} [Fintype V] [DecidableEq V]
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (S : Finset (NonDiagPair V)) :
    edgeIndicatorMonomial S ∈
      Submodule.span ℝ ((fun T : Finset (NonDiagPair V) ↦ graphChar p T) '' {T | T ⊆ S}) := by
  classical
  set σ : ℝ := Real.sqrt (p * (1 - p))
  have hσNe : σ ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hp.1 (sub_pos.mpr hp.2))).ne'
  induction S using Finset.induction_on with
  | empty =>
    have h1 : edgeIndicatorMonomial (∅ : Finset (NonDiagPair V)) = graphChar p ∅ := by
      ext G; simp
    rw [h1]
    exact Submodule.subset_span ⟨∅, Finset.Subset.refl _, rfl⟩
  | @insert e S heS ih =>
    rcases (Submodule.mem_span_image_iff_exists_fun ℝ).mp ih with ⟨t, htS, c, hcEq⟩
    have hOne : ∀ G : SimpleGraph V,
        @ite ℝ (e.val ∈ G.edgeSet) (Classical.propDecidable _) 1 0 =
          σ * graphChar p {e} G + p := fun G ↦ by
      have hσEq : Real.sqrt (p * (1 - p)) = σ := rfl
      rw [graphChar_eq_prod, Finset.prod_singleton, hσEq]
      field_simp [hσNe]
      ring
    have hSum : edgeIndicatorMonomial (insert e S) =
        (∑ T : t, (c T * σ) • graphChar p (insert e T.val)) +
        (∑ T : t, (c T * p) • graphChar p T.val) := by
      ext G
      have hGc := congrFun hcEq G
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hGc ⊢
      rw [edgeIndicatorMonomial_insert heS, edgeIndicatorMonomial_singleton, hOne G, ← hGc,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      have heT : e ∉ T.val := fun h ↦ heS (htS T.property h)
      rw [graphChar_insert p heT]
      ring
    rw [hSum]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun T _ ↦ Submodule.smul_mem _ _ ?_)
      (Submodule.sum_mem _ fun T _ ↦ Submodule.smul_mem _ _ ?_)
    · exact Submodule.subset_span ⟨insert e T.val, Finset.insert_subset_insert e
        (htS T.property), rfl⟩
    · exact Submodule.subset_span ⟨T.val, Finset.Subset.trans (htS T.property)
        (Finset.subset_insert e S),
        rfl⟩

theorem lowDegreeSubspace_eq_span_graphChar {V : Type*} [Fintype V] [DecidableEq V]
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (D : ℕ) :
    lowDegreeSubspace V D =
      Submodule.span ℝ ((fun S : Finset (NonDiagPair V) ↦ graphChar p S) '' {S | S.card ≤ D}) := by
  apply le_antisymm
  · rw [lowDegreeSubspace_def, Submodule.span_le]
    rintro _ ⟨S, hSD, rfl⟩
    exact Submodule.span_mono
      (Set.image_mono (show {T : Finset (NonDiagPair V) | T ⊆ S} ⊆ {T | T.card ≤ D} from
        fun T (hTS : T ⊆ S) ↦ (Finset.card_le_card hTS).trans hSD))
      (edgeIndicatorMonomial_mem_span_graphChar hp S)
  · rw [Submodule.span_le]
    rintro _ ⟨S, hSD, rfl⟩
    exact graphChar_mem_lowDegreeSubspace p hSD

theorem probInner_graphChar {V : Type*} [Fintype V] [DecidableEq V]
    {q : unitInterval} (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (S T : Finset (NonDiagPair V)) :
    probInner (binomialRandomMeasure V q) (graphChar (q : ℝ) S) (graphChar (q : ℝ) T) =
      if S = T then 1 else 0 := by
  let f : Finset (NonDiagPair V) → ℝ := fun A ↦ pBiasedBasis (q : ℝ) S A * pBiasedBasis (q : ℝ) T A
  rw [probInner_def]
  change ∫ G, f (simpleGraphEquivNonDiagSubset V G) ∂(binomialRandomMeasure V q) = _
  rw [integral_binomialRandomMeasure_eq_pBiasedExpect q f]
  exact pBiasedBasis_orthonormal hq S T

/-- The degree-$D$ low-degree likelihood ratio $L_{\le D}$ of `ν` against the Erdős–Rényi null
`binomialRandomMeasure V q`. -/
noncomputable def lowDegreeLikelihoodRatio {V : Type*} [Fintype V] [DecidableEq V]
    (q : unitInterval) (ν : Measure (SimpleGraph V)) (D : ℕ) : SimpleGraph V → ℝ :=
  probProj (binomialRandomMeasure V q) (lowDegreeSubspace V D)
    (likelihoodRatio (binomialRandomMeasure V q) ν)

/-- Definitional unfolding of `SimpleGraph.lowDegreeLikelihoodRatio`. -/
lemma lowDegreeLikelihoodRatio_def {V : Type*} [Fintype V] [DecidableEq V]
    (q : unitInterval) (ν : Measure (SimpleGraph V)) (D : ℕ) :
    lowDegreeLikelihoodRatio q ν D =
      probProj (binomialRandomMeasure V q) (lowDegreeSubspace V D)
        (likelihoodRatio (binomialRandomMeasure V q) ν) := rfl

lemma lowDegreeLikelihoodRatio_mem {V : Type*} [Fintype V] [DecidableEq V]
    {q : unitInterval} (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (ν : Measure (SimpleGraph V)) (D : ℕ) :
    lowDegreeLikelihoodRatio q ν D ∈ lowDegreeSubspace V D :=
  probProj_mem (binomialRandomMeasure_real_singleton_pos hq) _ _

/-- **Low-degree likelihood ratio Parseval formula**: for $q \in (0, 1)$,
$\|L_{\le D}\|_{H_0}^2 = \sum_{|S| \le D} (\mathbb{E}_{H_1}[\chi_S])^2$. -/
theorem probNormSq_lowDegreeLikelihoodRatio_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    {q : unitInterval} (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (ν : Measure (SimpleGraph V)) [IsFiniteMeasure ν] (D : ℕ) :
    probNormSq (binomialRandomMeasure V q) (lowDegreeLikelihoodRatio q ν D) =
      ∑ S ∈ (Finset.univ : Finset (Finset (NonDiagPair V))).filter (fun S ↦ S.card ≤ D),
        (∫ G, graphChar (q : ℝ) S G ∂ν) ^ 2 := by
  let ι := {S : Finset (NonDiagPair V) // S.card ≤ D}
  have hSpan :
      lowDegreeSubspace V D = Submodule.span ℝ (Set.range fun S : ι ↦ graphChar (q : ℝ) S.val) := by
    rw [lowDegreeSubspace_eq_span_graphChar hq D]
    congr 1
    ext f
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, ι]
    exact ⟨fun ⟨S, hS, hEq⟩ ↦ ⟨⟨S, hS⟩, hEq⟩, fun ⟨⟨S, hS⟩, hEq⟩ ↦ ⟨S, hS, hEq⟩⟩
  have hOrtho : ∀ i j : ι,
      probInner (binomialRandomMeasure V q) (graphChar (q : ℝ) i.val) (graphChar (q : ℝ) j.val) =
        if i = j then 1 else 0 := fun i j ↦ by
    rw [probInner_graphChar hq]
    by_cases hEq : i = j
    · subst hEq; simp
    · have hVal : i.val ≠ j.val := fun h ↦ hEq (Subtype.ext h)
      rw [ite_eq_right (fun h ↦ hEq h), ite_eq_right (fun h ↦ hVal h)]
  rw [lowDegreeLikelihoodRatio_def,
    probNormSq_probProj_eq_sum_orthonormal
      (binomialRandomMeasure_real_singleton_pos hq) hSpan hOrtho]
  have hSum : (∑ i : ι,
      (probInner (binomialRandomMeasure V q)
        (likelihoodRatio (binomialRandomMeasure V q) ν) (graphChar (q : ℝ) i.val)) ^ 2) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (NonDiagPair V) ↦ S.card ≤ D),
        (∫ G, graphChar (q : ℝ) S G ∂ν) ^ 2 := by
    refine Finset.sum_bij (fun i _ ↦ i.val) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩
    · intro i₁ _ i₂ _ hEq; exact Subtype.ext hEq
    · intro S hS; exact ⟨⟨S, (Finset.mem_filter.mp hS).2⟩, Finset.mem_univ _, rfl⟩
    · intro i _
      rw [probInner_likelihoodRatio (binomialRandomMeasure_real_singleton_pos hq)]
  exact hSum

/-- **Separated constant-term Parseval formula**:
$\|L_{\le D}\|_{H_0}^2 = 1 + \sum_{1 \le |S| \le D} (\mathbb{E}_{H_1}[\chi_S])^2$. -/
theorem probNormSq_lowDegreeLikelihoodRatio_eq_one_add {V : Type*} [Fintype V] [DecidableEq V]
    {q : unitInterval} (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (ν : Measure (SimpleGraph V)) [IsProbabilityMeasure ν] (D : ℕ) :
    probNormSq (binomialRandomMeasure V q) (lowDegreeLikelihoodRatio q ν D) =
      1 + ∑ S ∈ (Finset.univ : Finset (Finset (NonDiagPair V))).filter
        (fun S ↦ 1 ≤ S.card ∧ S.card ≤ D), (∫ G, graphChar (q : ℝ) S G ∂ν) ^ 2 := by
  rw [probNormSq_lowDegreeLikelihoodRatio_eq_sum hq ν D]
  have hSplit : Finset.univ.filter (fun S : Finset (NonDiagPair V) ↦ S.card ≤ D) =
      insert (∅ : Finset (NonDiagPair V))
        (Finset.univ.filter (fun S : Finset (NonDiagPair V) ↦ 1 ≤ S.card ∧ S.card ≤ D)) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [← Finset.card_eq_zero]
    omega
  rw [hSplit, Finset.sum_insert (by simp)]
  have hEmpty : (∫ G, graphChar (q : ℝ) ∅ G ∂ν) ^ 2 = 1 := by simp
  rw [hEmpty]

/-- For every $q \in (0, 1)$, probability measure $\nu$, and degree $D \in \mathbb{N}$,
$1 \le \|L_{\le D}\|_{H_0}$. -/
theorem one_le_probNorm_lowDegreeLikelihoodRatio {V : Type*} [Fintype V] [DecidableEq V]
    {q : unitInterval} (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (ν : Measure (SimpleGraph V)) [IsProbabilityMeasure ν] (D : ℕ) :
    1 ≤ probNorm (binomialRandomMeasure V q) (lowDegreeLikelihoodRatio q ν D) :=
  one_le_probNorm_probProj (binomialRandomMeasure_real_singleton_pos hq) ν
    (one_mem_lowDegreeSubspace V D)

/-! ### 3. Concrete Non-Vacuity Witnesses -/

/-- Null-equals-alternative witness on arbitrary finite `V`: the low-degree likelihood ratio norm
of `G(V, q)` against itself equals `1`. -/
theorem probNorm_lowDegreeLikelihoodRatio_self {V : Type*} [Fintype V] [DecidableEq V]
    {q : unitInterval} (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (D : ℕ) :
    probNorm (binomialRandomMeasure V q)
      (lowDegreeLikelihoodRatio q (binomialRandomMeasure V q) D) = 1 := by
  rw [probNorm_def, probNormSq_lowDegreeLikelihoodRatio_eq_one_add hq]
  have hZero : ∀ S ∈ Finset.univ.filter (fun S : Finset (NonDiagPair V) ↦ 1 ≤ S.card ∧ S.card ≤ D),
      (∫ G, graphChar (q : ℝ) S G ∂(binomialRandomMeasure V q)) ^ 2 = 0 := by
    intro S hS
    have hSpos : 1 ≤ S.card := (Finset.mem_filter.mp hS).2.1
    have hSne : S ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr (Finset.card_pos.mp hSpos)
    have hMean : ∫ G, graphChar (q : ℝ) S G ∂(binomialRandomMeasure V q) = 0 := by
      have hInt : (∫ G, graphChar (q : ℝ) S G ∂(binomialRandomMeasure V q)) =
          probInner (binomialRandomMeasure V q) (graphChar (q : ℝ) S) (graphChar (q : ℝ) ∅) := by
        simp [probInner_def]
      rw [hInt, probInner_graphChar hq S ∅, ite_eq_right (fun h ↦ hSne h)]
    rw [hMean, sq, mul_zero]
  rw [Finset.sum_eq_zero hZero, add_zero, Real.sqrt_one]

/-- Strict separation witness on `Fin 2`: taking `ν = Measure.dirac ⊤` against `G(Fin 2, 1/2)`
yields `1 < ‖L_{≤ 1}‖`. -/
theorem exists_one_lt_probNorm_lowDegreeLikelihoodRatio :
    ∃ (q : unitInterval) (ν : Measure (SimpleGraph (Fin 2))),
      IsProbabilityMeasure ν ∧ (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
        1 < probNorm (binomialRandomMeasure (Fin 2) q) (lowDegreeLikelihoodRatio q ν 1) := by
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  refine ⟨q, Measure.dirac ⊤, inferInstance, hq, ?_⟩
  rw [probNorm_def, Real.lt_sqrt (by norm_num), one_pow,
    probNormSq_lowDegreeLikelihoodRatio_eq_one_add hq]
  let e₀ : NonDiagPair (Fin 2) := ⟨s(0, 1), by simp⟩
  have he₀ : {e₀} ∈ Finset.univ.filter
      (fun S : Finset (NonDiagPair (Fin 2)) ↦ 1 ≤ S.card ∧ S.card ≤ 1) := by simp
  have hTerm :
      (∫ G, graphChar (q : ℝ) {e₀} G ∂(Measure.dirac (⊤ : SimpleGraph (Fin 2)))) ^ 2 = 1 := by
    rw [integral_dirac]
    have hTop : e₀.val ∈ (⊤ : SimpleGraph (Fin 2)).edgeSet := by simp [e₀]
    rw [graphChar_eq_prod, Finset.prod_singleton]
    simp only [hTop, ↓reduceIte]
    have hqVal : (q : ℝ) = 1 / 2 := rfl
    have hSqrt : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
      have : (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    rw [hqVal, hSqrt]
    norm_num
  have hLe : 1 + (∫ G, graphChar (q : ℝ) {e₀} G ∂(Measure.dirac (⊤ : SimpleGraph (Fin 2)))) ^ 2 ≤
      1 + ∑ S ∈ Finset.univ.filter
        (fun S : Finset (NonDiagPair (Fin 2)) ↦ 1 ≤ S.card ∧ S.card ≤ 1),
        (∫ G, graphChar (q : ℝ) S G ∂(Measure.dirac (⊤ : SimpleGraph (Fin 2)))) ^ 2 := by
    refine add_le_add le_rfl (Finset.single_le_sum (fun S _ ↦ sq_nonneg _) he₀)
  linarith

end GraphFourier

end SimpleGraph
