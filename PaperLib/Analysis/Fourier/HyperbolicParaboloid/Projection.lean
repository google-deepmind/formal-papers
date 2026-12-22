/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.HyperbolicParaboloid.Basic
public import PaperLib.Analysis.HarmonicAnalysis.FourierLocalization
public import PaperLib.Analysis.NonlinearKineticDecoupling.LpDecoupling
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
public import TauCeti.Analysis.Fourier.L2Multiplier.DilationLimit
public import TauCeti.Analysis.Fourier.L2Multiplier.L1
public import TauCeti.Analysis.Fourier.L2Multiplier.Operator
public import TauCeti.Analysis.Fourier.L2Multiplier.SquareIntegrableSymbol
public import TauCeti.MeasureTheory.Function.Lp.Indicator

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Precomposition

/-!
# Sharp Frequency Projections, Affine Pullbacks, and Schwartz Cutoff Approximation

Fourier-analytic infrastructure (proved under standard Lean axioms) on `EuclideanSpace ℝ (Fin d)`
for frequency localization, Plancherel orthogonality over almost-everywhere disjoint partitions,
affine changes of frequency variables, and smooth Schwartz spatial-cutoff approximation:

* `MeasureTheory.HasFourierSupport`: predicate asserting that `𝓕 f` vanishes almost everywhere
  outside `S ⊆ EuclideanSpace ℝ (Fin d)`.
* `MeasureTheory.freqProj`: sharp `L²` Fourier frequency projection onto a measurable set `S`,
  implemented as an `L²` Fourier multiplier with indicator symbol `S.indicator 1`, together with
  its Plancherel partition identities (`freqProj_sum_eq_self`, `norm_sq_eq_sum_freqProj`),
  triangle+Hölder bound (`eLpNorm_le_card_rpow_sum_freqProj`), Fourier-inversion integral
  representation on finite-measure sets (`freqProj_integral_repr`), and Schwartz bridge
  (`freqProj_schwartz_toLp`).
* `MeasureTheory.freqAffinePullback`: continuous linear `L²` operator pulling back frequencies by
  an affine map `ξ ↦ A ξ + b` (`𝓕 (freqAffinePullback A b f) ξ = 𝓕 f (A ξ + b)` a.e.), with
  exact `L^p` Jacobian scaling (`eLpNorm_freqAffinePullback`, `eLpNorm_freqAffinePullback_top`)
  and frequency projection intertwining (`freqProj_freqAffinePullback`).
* `MeasureTheory.exists_schwartz_approx_of_hasFourierSupport`: approximation of any `L² ∩ L^p`
  function (`p ≠ ∞`) with bounded measurable Fourier support `S` by Schwartz functions whose
  Fourier transforms are supported in shrinking neighborhoods
  `closure S + closedBall 0 (k + 1)⁻¹`, converging simultaneously in `L^p` and `L²`.

## Main declarations

* `MeasureTheory.HasFourierSupport`, `MeasureTheory.hasFourierSupport_def`,
  `MeasureTheory.hasFourierSupport_iff`.
* `MeasureTheory.freqProj`, `MeasureTheory.freqProj_def`,
  `MeasureTheory.fourier_freqProj`, `MeasureTheory.fourier_freqProj_ae`,
  `MeasureTheory.hasFourierSupport_freqProj`,
  `MeasureTheory.freqProj_eq_self_of_hasFourierSupport`,
  `MeasureTheory.freqProj_freqProj_eq_inter`, `MeasureTheory.freqProj_comp_comm`,
  `MeasureTheory.freqProj_congr_ae`, `MeasureTheory.freqProj_eq_zero_of_disjoint`,
  `MeasureTheory.freqProj_sub_of_subset`, `MeasureTheory.freqProj_union_of_ae_disjoint`,
  `MeasureTheory.norm_freqProj_le`, `MeasureTheory.freqProj_integral_repr`,
  `MeasureTheory.freqProj_sum_eq_self`, `MeasureTheory.norm_sq_eq_sum_freqProj`,
  `MeasureTheory.eLpNorm_le_card_rpow_sum_freqProj`, `MeasureTheory.freqProj_schwartz_toLp`.
* `MeasureTheory.freqAffinePullback`, `MeasureTheory.coeFn_freqAffinePullback`,
  `MeasureTheory.fourier_freqAffinePullback_ae`, `MeasureTheory.eLpNorm_freqAffinePullback`,
  `MeasureTheory.eLpNorm_freqAffinePullback_top`, `MeasureTheory.freqProj_freqAffinePullback`,
  `MeasureTheory.hasFourierSupport_freqAffinePullback`, `MeasureTheory.freqAffinePullback_symm`.
* `MeasureTheory.exists_schwartz_approx_of_hasFourierSupport`.
* `MeasureTheory.freqProj_univ`, `MeasureTheory.freqProj_empty`,
  `MeasureTheory.freqProj_hpGridCollection_sum`,
  `MeasureTheory.norm_sq_eq_sum_freqProj_hpGridCollection`.

## References

* Changkeun Oh, *On decoupling and restriction estimates*, arXiv:2503.14276 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace Pointwise SchwartzMap Matrix

namespace MeasureTheory

open PaperLib.MeasureTheory

private theorem lp_fourier_injective {d : ℕ} :
    Function.Injective (fun f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ↦
      (𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) :=
  (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).injective

/-! ### Frequency support predicate -/

section FourierSupport

/-- Predicate asserting that the `L²` Fourier transform of `f` vanishes almost everywhere outside
`S ⊆ EuclideanSpace ℝ (Fin d)`. -/
def HasFourierSupport {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) : Prop :=
  ∀ᵐ ξ ∂volume, ξ ∉ S →
    ⇑(𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ξ = 0

theorem hasFourierSupport_def {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    HasFourierSupport S f =
      (∀ᵐ ξ ∂volume, ξ ∉ S →
        ⇑(𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ξ = 0) := by
  unfold HasFourierSupport
  rfl

@[simp, grind =]
theorem hasFourierSupport_iff {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    HasFourierSupport S f ↔
      ∀ᵐ ξ ∂volume, ξ ∉ S →
        ⇑(𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ξ = 0 := by
  rw [hasFourierSupport_def]

/-- Monotonicity of `HasFourierSupport` under set inclusion. -/
theorem HasFourierSupport.mono {d : ℕ} {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hsub : S₁ ⊆ S₂) {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf : HasFourierSupport S₁ f) :
    HasFourierSupport S₂ f := by
  rw [hasFourierSupport_iff] at hf ⊢
  exact hf.mono fun _ hξ hnot ↦ hξ fun hmem ↦ hnot (hsub hmem)

/-- Invariance of `HasFourierSupport` under symmetric differences of Lebesgue measure zero. -/
theorem HasFourierSupport.congr_ae {d : ℕ} {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hdiff : volume (symmDiff S₁ S₂) = 0)
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf : HasFourierSupport S₁ f) :
    HasFourierSupport S₂ f := by
  rw [hasFourierSupport_iff] at hf ⊢
  have hae : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), ξ ∉ symmDiff S₁ S₂ :=
    compl_mem_ae_iff.mpr hdiff
  filter_upwards [hf, hae] with ξ hξ hns hnot
  refine hξ fun hmem ↦ hns (Or.inl ⟨hmem, hnot⟩)

/-- Every set supports the zero function in frequency space. -/
theorem HasFourierSupport.zero {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) :
    HasFourierSupport S (0 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  have h0 : (𝓕 (0 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) : Lp ℂ 2 volume) = 0 :=
    (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).map_zero
  rw [hasFourierSupport_iff, h0]
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))] with ξ hξ _
  rw [hξ, Pi.zero_apply]

/-- Addition preserves frequency support in `S`. -/
theorem HasFourierSupport.add {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf : HasFourierSupport S f) (hg : HasFourierSupport S g) :
    HasFourierSupport S (f + g) := by
  rw [hasFourierSupport_iff] at hf hg ⊢
  filter_upwards [hf, hg, Lp.coeFn_add (𝓕 f : Lp ℂ 2 volume) (𝓕 g : Lp ℂ 2 volume)]
    with ξ hξf hξg hadd hnot
  have h1 : ⇑(𝓕 (f + g) : Lp ℂ 2 volume) ξ =
      ⇑(𝓕 f : Lp ℂ 2 volume) ξ + ⇑(𝓕 g : Lp ℂ 2 volume) ξ := by
    rw [FourierAdd.fourier_add]
    exact hadd
  rw [h1, hξf hnot, hξg hnot, add_zero]

/-- Negation preserves frequency support in `S`. -/
theorem HasFourierSupport.neg {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf : HasFourierSupport S f) :
    HasFourierSupport S (-f) := by
  have hneg : (𝓕 (-f) : Lp ℂ 2 volume) = -(𝓕 f : Lp ℂ 2 volume) :=
    (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).map_neg f
  rw [hasFourierSupport_iff] at hf ⊢
  rw [hneg]
  filter_upwards [hf, Lp.coeFn_neg (𝓕 f : Lp ℂ 2 volume)] with ξ hξf hcoe hnot
  rw [hcoe, Pi.neg_apply, hξf hnot, neg_zero]

/-- Subtraction preserves frequency support in `S`. -/
theorem HasFourierSupport.sub {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf : HasFourierSupport S f) (hg : HasFourierSupport S g) :
    HasFourierSupport S (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- Scalar multiplication preserves frequency support in `S`. -/
theorem HasFourierSupport.smul {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} (c : ℂ)
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf : HasFourierSupport S f) :
    HasFourierSupport S (c • f) := by
  rw [hasFourierSupport_iff] at hf ⊢
  filter_upwards [hf, Lp.coeFn_smul c (𝓕 f : Lp ℂ 2 volume)] with ξ hξf hsmul hnot
  have h1 : ⇑(𝓕 (c • f) : Lp ℂ 2 volume) ξ = c • ⇑(𝓕 f : Lp ℂ 2 volume) ξ := by
    rw [FourierSMul.fourier_smul]
    exact hsmul
  rw [h1, hξf hnot, smul_zero]

/-- Finite sums preserve frequency support in `S`. -/
theorem HasFourierSupport.sum {ι : Type*} {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (s : Finset ι) {f : ι → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf : ∀ i ∈ s, HasFourierSupport S (f i)) :
    HasFourierSupport S (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Any `L²` function with Fourier support inside a Lebesgue-null set vanishes in `L²`. -/
theorem HasFourierSupport.eq_zero_of_measure_zero {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf : HasFourierSupport S f) (hS : volume S = 0) :
    f = 0 := by
  rw [hasFourierSupport_iff] at hf
  have hae : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), ξ ∉ S :=
    compl_mem_ae_iff.mpr hS
  have hF0 : (𝓕 f : Lp ℂ 2 volume) = 0 := by
    refine Lp.ext ?_
    filter_upwards [hf, hae, Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))]
      with ξ hξ hnot hz
    exact (hξ hnot).trans hz.symm
  exact (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).injective
    (hF0.trans (map_zero _).symm)

/-- Every `L²` function trivially has Fourier support in `Set.univ`. -/
theorem hasFourierSupport_univ {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    HasFourierSupport Set.univ f := by
  rw [hasFourierSupport_iff]
  exact Filter.Eventually.of_forall fun _ hnot ↦ absurd (Set.mem_univ _) hnot

/-- A function has Fourier support in `∅` if and only if it is `0` in `L²`. -/
theorem hasFourierSupport_empty_iff {d : ℕ}
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} :
    HasFourierSupport (∅ : Set (EuclideanSpace ℝ (Fin d))) f ↔ f = 0 :=
  ⟨fun hf ↦ hf.eq_zero_of_measure_zero measure_empty, by
    rintro rfl
    exact HasFourierSupport.zero ∅⟩

end FourierSupport

/-! ### Sharp frequency projections -/

section FrequencyProjection

/-- Sharp `L²` Fourier frequency projection onto a measurable set `S ⊆ EuclideanSpace ℝ (Fin d)`,
defined via `Lp.fourierMultiplierCLM` with symbol `TauCeti.linftyIndicator volume ℂ S hS`. -/
def freqProj {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) (hS : MeasurableSet S) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  Lp.fourierMultiplierCLM ℂ (TauCeti.linftyIndicator volume ℂ S hS)

theorem freqProj_def {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) (hS : MeasurableSet S) :
    freqProj S hS = Lp.fourierMultiplierCLM ℂ (TauCeti.linftyIndicator volume ℂ S hS) := by
  unfold freqProj
  rfl

/-- Fourier transform of `freqProj S hS f` as `L^∞ • L²` multiplication. -/
@[simp]
theorem fourier_freqProj {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) (hS : MeasurableSet S)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    𝓕 (freqProj S hS f) =
      (TauCeti.linftyIndicator volume ℂ S hS • 𝓕 f :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  rw [freqProj_def, Lp.fourier_fourierMultiplierCLM]

/-- Almost-everywhere pointwise characterization of the Fourier transform of `freqProj S hS f`. -/
theorem fourier_freqProj_ae {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) (hS : MeasurableSet S)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ⇑(𝓕 (freqProj S hS f) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) =ᵐ[volume]
      S.indicator ⇑(𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  rw [fourier_freqProj]
  exact TauCeti.coeFn_linftyIndicator_smul hS _

/-- The image of `freqProj S hS` always has Fourier support inside `S`. -/
theorem hasFourierSupport_freqProj {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (hS : MeasurableSet S) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    HasFourierSupport S (freqProj S hS f) := by
  rw [hasFourierSupport_iff]
  filter_upwards [fourier_freqProj_ae S hS f] with ξ hξ hnot
  rw [hξ, Set.indicator_of_notMem hnot]

/-- A function with Fourier support in `S` is fixed by `freqProj S hS`. -/
theorem freqProj_eq_self_of_hasFourierSupport {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf : HasFourierSupport S f) :
    freqProj S hS f = f := by
  rw [hasFourierSupport_iff] at hf
  refine lp_fourier_injective (Lp.ext ?_)
  filter_upwards [fourier_freqProj_ae S hS f, hf] with ξ hξ hnot
  rw [hξ]
  by_cases hmem : ξ ∈ S
  · simp [hmem]
  · simp [hmem, hnot hmem]

/-- Equivalence between `HasFourierSupport S f` and invariance under `freqProj S hS`. -/
theorem hasFourierSupport_iff_freqProj_eq {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} :
    HasFourierSupport S f ↔ freqProj S hS f = f :=
  ⟨freqProj_eq_self_of_hasFourierSupport hS, fun h ↦ h ▸ hasFourierSupport_freqProj S hS f⟩

/-- Composition of two sharp frequency projections equals projection onto the intersection. -/
theorem freqProj_freqProj_eq_inter {d : ℕ} (S₁ S₂ : Set (EuclideanSpace ℝ (Fin d)))
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    freqProj S₁ hS₁ (freqProj S₂ hS₂ f) = freqProj (S₁ ∩ S₂) (hS₁.inter hS₂) f := by
  rw [freqProj_def, freqProj_def, freqProj_def,
    Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply]
  congr 2
  refine Lp.ext ?_
  filter_upwards
    [TauCeti.coeFn_linftyIndicator_smul (𝕜 := ℂ) hS₁
      (TauCeti.linftyIndicator (volume : Measure (EuclideanSpace ℝ (Fin d))) ℂ S₂ hS₂),
    TauCeti.coeFn_linftyIndicator (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (R := ℂ) hS₂,
    TauCeti.coeFn_linftyIndicator (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (R := ℂ)
      (hS₁.inter hS₂)] with ξ hmul h₂ h₁₂
  rw [hmul, h₁₂]
  by_cases ha : ξ ∈ S₁ <;> by_cases hb : ξ ∈ S₂ <;> simp [ha, hb, h₂]

/-- Sharp frequency projections are idempotent. -/
@[simp]
theorem freqProj_idem {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) (hS : MeasurableSet S)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    freqProj S hS (freqProj S hS f) = freqProj S hS f := by
  simpa [Set.inter_self] using freqProj_freqProj_eq_inter S S hS hS f

/-- Sharp frequency projections commute with one another as continuous linear maps. -/
theorem freqProj_comp_comm {d : ℕ} (S₁ S₂ : Set (EuclideanSpace ℝ (Fin d)))
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) :
    (freqProj S₁ hS₁).comp (freqProj S₂ hS₂) = (freqProj S₂ hS₂).comp (freqProj S₁ hS₁) := by
  ext1 f
  simp only [ContinuousLinearMap.comp_apply, freqProj_freqProj_eq_inter]
  congr 2
  exact Set.inter_comm S₁ S₂

/-- Frequency projections depend only on the almost-everywhere equivalence class of the set. -/
theorem freqProj_congr_ae {d : ℕ} {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    (hdiff : volume (symmDiff S₁ S₂) = 0) :
    freqProj S₁ hS₁ = freqProj S₂ hS₂ := by
  rw [freqProj_def, freqProj_def]
  congr 1
  exact (TauCeti.linftyIndicator_inj hS₁ hS₂).mpr (ae_eq_set.mpr ⟨
    measure_mono_null Set.subset_union_left hdiff,
    measure_mono_null Set.subset_union_right hdiff⟩)

/-- Projection onto a set almost-everywhere disjoint from `f`'s Fourier support vanishes. -/
theorem freqProj_eq_zero_of_disjoint {d : ℕ} {S E : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf : HasFourierSupport E f) (hdisj : volume (S ∩ E) = 0) :
    freqProj S hS f = 0 := by
  rw [hasFourierSupport_iff] at hf
  refine lp_fourier_injective (Lp.ext ?_)
  have h0 : (𝓕 (0 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) : Lp ℂ 2 volume) = 0 :=
    (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).map_zero
  have hae : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), ξ ∉ S ∩ E :=
    compl_mem_ae_iff.mpr hdisj
  filter_upwards [fourier_freqProj_ae S hS f, hf, hae,
    Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))] with ξ hξ hE hnot hz
  rw [h0, hz, Pi.zero_apply, hξ]
  by_cases hmem : ξ ∈ S
  · have hnE : ξ ∉ E := fun hmemE ↦ hnot ⟨hmem, hmemE⟩
    simp [hmem, hE hnE]
  · simp [hmem]

/-- Difference of nested sharp frequency projections equals projection onto the set difference. -/
theorem freqProj_sub_of_subset {d : ℕ} {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) (hsub : S₁ ⊆ S₂) :
    freqProj (S₂ \ S₁) (hS₂.diff hS₁) = freqProj S₂ hS₂ - freqProj S₁ hS₁ := by
  refine eq_sub_iff_add_eq.mpr ?_
  rw [freqProj_def, freqProj_def, freqProj_def, ← Lp.fourierMultiplierCLM_add,
    ← TauCeti.linftyIndicator_union (hS₂.diff hS₁) hS₁ disjoint_sdiff_self_left]
  congr 1
  simp [Set.sdiff_union_of_subset hsub]

/-- Sharp frequency projection onto an a.e.-disjoint union is the sum of the projections. -/
theorem freqProj_union_of_ae_disjoint {d : ℕ} {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) (hdisj : volume (S₁ ∩ S₂) = 0) :
    freqProj (S₁ ∪ S₂) (hS₁.union hS₂) = freqProj S₁ hS₁ + freqProj S₂ hS₂ := by
  rw [freqProj_def, freqProj_def, freqProj_def, ← Lp.fourierMultiplierCLM_add]
  congr 1
  refine Lp.ext ?_
  have hae : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), ξ ∉ S₁ ∩ S₂ :=
    compl_mem_ae_iff.mpr hdisj
  filter_upwards
    [TauCeti.coeFn_linftyIndicator (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (R := ℂ)
      (hS₁.union hS₂),
    TauCeti.coeFn_linftyIndicator (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (R := ℂ) hS₁,
    TauCeti.coeFn_linftyIndicator (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (R := ℂ) hS₂,
    Lp.coeFn_add (TauCeti.linftyIndicator volume ℂ S₁ hS₁)
      (TauCeti.linftyIndicator volume ℂ S₂ hS₂), hae]
    with ξ hunion h₁ h₂ hadd hnot
  rw [hunion, hadd, Pi.add_apply, h₁, h₂]
  by_cases ha : ξ ∈ S₁ <;> by_cases hb : ξ ∈ S₂
  · exact absurd ⟨ha, hb⟩ hnot
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]

/-- Sharp frequency projections are contractive on `L²`. -/
theorem norm_freqProj_le {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) (hS : MeasurableSet S)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖freqProj S hS f‖ ≤ ‖f‖ := by
  refine (Lp.norm_fourierMultiplierCLM_apply_le _ f).trans ?_
  calc
    ‖TauCeti.linftyIndicator (volume : Measure (EuclideanSpace ℝ (Fin d))) ℂ S hS‖ * ‖f‖
      ≤ 1 * ‖f‖ :=
        mul_le_mul_of_nonneg_right
          ((TauCeti.norm_linftyIndicator_le hS).trans_eq norm_one) (norm_nonneg f)
    _ = ‖f‖ := one_mul _

/-- Operator norm bound `‖freqProj S hS‖ ≤ 1`. -/
theorem opNorm_freqProj_le {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) (hS : MeasurableSet S) :
    ‖freqProj S hS‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun f ↦ (norm_freqProj_le S hS f).trans_eq (one_mul _).symm

/-- Witness: frequency projection onto `Set.univ` is the identity operator. -/
@[simp]
theorem freqProj_univ {d : ℕ} :
    freqProj (Set.univ : Set (EuclideanSpace ℝ (Fin d))) MeasurableSet.univ =
      ContinuousLinearMap.id ℂ _ := by
  ext1 f
  exact freqProj_eq_self_of_hasFourierSupport MeasurableSet.univ (hasFourierSupport_univ f)

/-- Witness: frequency projection onto `∅` is the zero operator. -/
@[simp]
theorem freqProj_empty {d : ℕ} :
    freqProj (∅ : Set (EuclideanSpace ℝ (Fin d))) MeasurableSet.empty = 0 := by
  ext1 f
  exact freqProj_eq_zero_of_disjoint MeasurableSet.empty (hasFourierSupport_univ f) (by simp)

end FrequencyProjection

/-! ### Integral representation, Plancherel orthogonality, and Schwartz bridge -/

section IntegralReprAndPlancherel

/-- On any measurable set of finite Lebesgue measure, `𝓕 f` for `f ∈ L²` is `IntegrableOn`. -/
theorem integrableOn_fourier_of_measure_lt_top {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hSfin : volume S < ∞) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    IntegrableOn ⇑(𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) S volume := by
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hSfin.ne
  exact ((Lp.memLp (𝓕 f : Lp ℂ 2 volume)).restrict S).integrable one_le_two

/-- On any bounded set, `𝓕 f` for `f ∈ L²` is `IntegrableOn`. -/
theorem integrableOn_fourier_of_isBounded {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hSbd : Bornology.IsBounded S) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    IntegrableOn ⇑(𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) S volume :=
  integrableOn_fourier_of_measure_lt_top hSbd.measure_lt_top f

/-- Fourier-inversion integral representation of `freqProj S hS f` when `volume S < ∞`. -/
theorem freqProj_integral_repr {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) (hSfin : volume S < ∞)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∀ᵐ x ∂volume, ⇑(freqProj S hS f) x =
      ∫ ξ in S, 𝐞 ⟪x, ξ⟫ • ⇑(𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ξ := by
  have hint : Integrable (S.indicator ⇑(𝓕 f : Lp ℂ 2 volume)) volume :=
    (integrableOn_fourier_of_measure_lt_top hSfin f).integrable_indicator hS
  let v : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (memLp_one_iff_integrable.mpr hint).toLp (S.indicator ⇑(𝓕 f : Lp ℂ 2 volume))
  have hv_coe : ⇑v =ᵐ[volume] S.indicator ⇑(𝓕 f : Lp ℂ 2 volume) := MemLp.coeFn_toLp _
  have htd : 𝓕 ((freqProj S hS f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
      𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) = (v : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) := by
    rw [Lp.fourier_toTemperedDistribution_eq]
    ext φ
    rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [fourier_freqProj_ae S hS f, hv_coe] with ξ h₁ h₂
    rw [h₁, h₂]
  have hae := Lp.ae_eq_fourierInv_of_fourier_eq htd
  filter_upwards [hae] with x hx
  rw [hx, Real.fourierInv_eq]
  calc
    ∫ ξ, 𝐞 ⟪ξ, x⟫ • ⇑v ξ
      = ∫ ξ, 𝐞 ⟪x, ξ⟫ • S.indicator ⇑(𝓕 f : Lp ℂ 2 volume) ξ := by
        refine integral_congr_ae (hv_coe.mono fun ξ hξ ↦ ?_)
        dsimp only
        rw [hξ, real_inner_comm]
    _ = ∫ ξ, S.indicator (fun ξ ↦ 𝐞 ⟪x, ξ⟫ • ⇑(𝓕 f : Lp ℂ 2 volume) ξ) ξ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
        by_cases hmem : ξ ∈ S <;> simp [hmem]
    _ = ∫ ξ in S, 𝐞 ⟪x, ξ⟫ • ⇑(𝓕 f : Lp ℂ 2 volume) ξ := integral_indicator hS

/-- Fourier-inversion integral representation of `freqProj S hS f` for bounded `S`. -/
theorem freqProj_integral_repr_of_isBounded {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) (hSbd : Bornology.IsBounded S)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∀ᵐ x ∂volume, ⇑(freqProj S hS f) x =
      ∫ ξ in S, 𝐞 ⟪x, ξ⟫ • ⇑(𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ξ :=
  freqProj_integral_repr hS hSbd.measure_lt_top f

/-- Sharp frequency projections onto almost-everywhere disjoint sets are orthogonal in `L²`. -/
theorem inner_freqProj_eq_zero_of_ae_disjoint {d : ℕ} {U₁ U₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hU₁ : MeasurableSet U₁) (hU₂ : MeasurableSet U₂) (hdisj : volume (U₁ ∩ U₂) = 0)
    (f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    inner ℂ (freqProj U₁ hU₁ f) (freqProj U₂ hU₂ g) = 0 := by
  rw [← Lp.inner_fourier_eq, L2.inner_def]
  have hae : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), ξ ∉ U₁ ∩ U₂ :=
    compl_mem_ae_iff.mpr hdisj
  refine integral_eq_zero_of_ae ?_
  filter_upwards [fourier_freqProj_ae U₁ hU₁ f, fourier_freqProj_ae U₂ hU₂ g, hae]
    with ξ h₁ h₂ hnot
  rw [h₁, h₂]
  by_cases ha : ξ ∈ U₁
  · have hb : ξ ∉ U₂ := fun hmem ↦ hnot ⟨ha, hmem⟩
    simp [hb]
  · simp [ha]

/-- Partition-of-unity decomposition for `freqProj` over a finite a.e.-disjoint cover. -/
theorem freqProj_sum_eq_self {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (𝓤 : Finset (Set (EuclideanSpace ℝ (Fin d)))) (hU : ∀ U ∈ 𝓤, MeasurableSet U)
    (hdisj : ∀ U₁ ∈ 𝓤, ∀ U₂ ∈ 𝓤, U₁ ≠ U₂ → volume (U₁ ∩ U₂) = 0)
    (hcov : volume (S \ ⋃ U ∈ 𝓤, U) = 0)
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hf : HasFourierSupport S f) :
    f = ∑ U ∈ 𝓤.attach, freqProj U.val (hU U.val U.property) f := by
  classical
  rw [hasFourierSupport_iff] at hf
  refine lp_fourier_injective ?_
  dsimp only
  have hmap_sum : (𝓕 (∑ U ∈ 𝓤.attach, freqProj U.val (hU U.val U.property) f) : Lp ℂ 2 volume) =
      ∑ U ∈ 𝓤.attach, (𝓕 (freqProj U.val (hU U.val U.property) f) : Lp ℂ 2 volume) :=
    map_sum (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ) _ _
  rw [hmap_sum]
  refine Lp.ext ?_
  have hcov_ae : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ξ ∉ S \ ⋃ U ∈ 𝓤, U := compl_mem_ae_iff.mpr hcov
  have hdisj_ae : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∀ U₁ ∈ 𝓤, ∀ U₂ ∈ 𝓤, U₁ ≠ U₂ → ξ ∉ U₁ ∩ U₂ := by
    refine (ae_ball_iff 𝓤.countable_toSet).mpr fun U₁ h₁ ↦
      (ae_ball_iff 𝓤.countable_toSet).mpr fun U₂ h₂ ↦ ?_
    by_cases hne : U₁ = U₂
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd hne h
    · filter_upwards [compl_mem_ae_iff.mpr (hdisj U₁ h₁ U₂ h₂ hne)] with ξ hnot _
      exact hnot
  have hproj_ae : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∀ U ∈ 𝓤.attach,
        ⇑(𝓕 (freqProj U.val (hU U.val U.property) f) : Lp ℂ 2 volume) ξ =
          U.val.indicator ⇑(𝓕 f : Lp ℂ 2 volume) ξ :=
    (ae_ball_iff 𝓤.attach.countable_toSet).mpr fun U _ ↦ fourier_freqProj_ae U.val
        (hU U.val U.property) f
  filter_upwards [hf, hcov_ae, hdisj_ae, hproj_ae,
    Lp.coeFn_fun_finsetSum 𝓤.attach (fun U ↦ (𝓕 (freqProj U.val
        (hU U.val U.property) f) : Lp ℂ 2 volume))]
    with ξ hξf hξcov hξdisj hξproj hsum
  rw [hsum]
  have hsum_eq : ∑ U ∈ 𝓤.attach, ⇑(𝓕 (freqProj U.val (hU U.val U.property) f) : Lp ℂ 2 volume) ξ =
      ∑ U ∈ 𝓤.attach, U.val.indicator ⇑(𝓕 f : Lp ℂ 2 volume) ξ :=
    Finset.sum_congr rfl fun U hUmem ↦ hξproj U hUmem
  rw [hsum_eq]
  by_cases hmemUnion : ∃ U₀ ∈ 𝓤, ξ ∈ U₀
  · rcases hmemUnion with ⟨U₀, hU₀, hξU₀⟩
    have hsingle : ∑ U ∈ 𝓤.attach, U.val.indicator ⇑(𝓕 f : Lp ℂ 2 volume) ξ =
        U₀.indicator ⇑(𝓕 f : Lp ℂ 2 volume) ξ :=
      Finset.sum_eq_single (⟨U₀, hU₀⟩ : {U // U ∈ 𝓤})
        (fun U _ hne ↦ by
          have hvalne : U.val ≠ U₀ := fun heq ↦ hne (Subtype.ext heq)
          have hnotU : ξ ∉ U.val := fun hξU ↦ hξdisj U.val U.property U₀ hU₀ hvalne ⟨hξU, hξU₀⟩
          exact Set.indicator_of_notMem hnotU _)
        (fun hnotmem ↦ absurd (Finset.mem_attach 𝓤 ⟨U₀, hU₀⟩) hnotmem)
    rw [hsingle, Set.indicator_of_mem hξU₀]
  · push Not at hmemUnion
    have hnotS : ξ ∉ S := fun hξS ↦ hξcov ⟨hξS, by simpa [Set.mem_iUnion] using hmemUnion⟩
    rw [hξf hnotS]
    exact (Finset.sum_eq_zero fun U _ ↦ Set.indicator_of_notMem (hmemUnion U.val U.property) _).symm

/-- Plancherel orthogonality identity over a finite almost-everywhere disjoint frequency cover. -/
theorem norm_sq_eq_sum_freqProj {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (𝓤 : Finset (Set (EuclideanSpace ℝ (Fin d)))) (hU : ∀ U ∈ 𝓤, MeasurableSet U)
    (hdisj : ∀ U₁ ∈ 𝓤, ∀ U₂ ∈ 𝓤, U₁ ≠ U₂ → volume (U₁ ∩ U₂) = 0)
    (hcov : volume (S \ ⋃ U ∈ 𝓤, U) = 0)
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hf : HasFourierSupport S f) :
    ‖f‖ ^ 2 = ∑ U ∈ 𝓤.attach, ‖freqProj U.val (hU U.val U.property) f‖ ^ 2 := by
  have horth : Pairwise fun (U₁ U₂ : {U // U ∈ 𝓤}) ↦
      inner ℂ (freqProj U₁.val (hU U₁.val U₁.property) f) (freqProj U₂.val
          (hU U₂.val U₂.property) f) = 0 := by
    intro U₁ U₂ hne
    exact inner_freqProj_eq_zero_of_ae_disjoint (hU U₁.val U₁.property) (hU U₂.val U₂.property)
      (hdisj U₁.val U₁.property U₂.val U₂.property (fun heq ↦ hne (Subtype.ext heq))) f f
  calc
    ‖f‖ ^ 2 = ‖∑ U ∈ 𝓤.attach, freqProj U.val (hU U.val U.property) f‖ ^ 2 := by
      rw [← freqProj_sum_eq_self 𝓤 hU hdisj hcov hf]
    _ = ∑ U ∈ 𝓤.attach, ‖freqProj U.val (hU U.val U.property) f‖ ^ 2 :=
      TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (horth.set_pairwise _)

/-- General `(ℓ^q, L^p)` triangle+Hölder ceiling over a finite a.e.-disjoint frequency cover. -/
theorem eLpNorm_le_card_rpow_mul_sum_freqProj {d : ℕ} {q p : ℝ≥0∞} (hp : 1 ≤ p)
    (hq1 : 1 ≤ q) (hq_top : q ≠ ∞) {S : Set (EuclideanSpace ℝ (Fin d))}
    (𝓤 : Finset (Set (EuclideanSpace ℝ (Fin d)))) (hU : ∀ U ∈ 𝓤, MeasurableSet U)
    (hdisj : ∀ U₁ ∈ 𝓤, ∀ U₂ ∈ 𝓤, U₁ ≠ U₂ → volume (U₁ ∩ U₂) = 0)
    (hcov : volume (S \ ⋃ U ∈ 𝓤, U) = 0)
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hf : HasFourierSupport S f) :
    eLpNorm ⇑f p volume ≤
      (𝓤.card : ℝ≥0∞) ^ (1 - 1 / q.toReal) *
        (∑ U ∈ 𝓤.attach,
          eLpNorm ⇑(freqProj U.val (hU U.val U.property) f) p volume ^ q.toReal) ^
              (1 / q.toReal) := by
  have hsum_eq := freqProj_sum_eq_self 𝓤 hU hdisj hcov hf
  have hsum_ae : ⇑f =ᵐ[volume]
      ∑ U ∈ 𝓤.attach, ⇑(freqProj U.val (hU U.val U.property) f) := by
    have hcoe := Lp.coeFn_fun_finsetSum 𝓤.attach (fun U ↦ freqProj U.val (hU U.val U.property) f)
    filter_upwards [hcoe] with x hx
    have hfx : ⇑f x = ⇑(∑ U ∈ 𝓤.attach, freqProj U.val (hU U.val U.property) f) x := by
      rw [← hsum_eq]
    rw [hfx, hx, Finset.sum_apply]
  rw [eLpNorm_congr_ae hsum_ae]
  have hbound := eLpNorm_sum_le_card_rpow_mul_finsetLpMixedNorm 𝓤.attach hp hq1 hq_top
    (fun U ↦ ⇑(freqProj U.val (hU U.val U.property) f)) volume
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  rw [Finset.card_attach, finsetLpMixedNorm_of_ne_zero_of_ne_top _ hq0 hq_top] at hbound
  exact hbound

/-- Triangle+Hölder bound (`1 ≤ p`, `p ≠ ∞`) over a finite a.e.-disjoint frequency cover. -/
theorem eLpNorm_le_card_rpow_sum_freqProj {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {S : Set (EuclideanSpace ℝ (Fin d))} (𝓤 : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (hU : ∀ U ∈ 𝓤, MeasurableSet U)
    (hdisj : ∀ U₁ ∈ 𝓤, ∀ U₂ ∈ 𝓤, U₁ ≠ U₂ → volume (U₁ ∩ U₂) = 0)
    (hcov : volume (S \ ⋃ U ∈ 𝓤, U) = 0)
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hf : HasFourierSupport S f) :
    eLpNorm ⇑f p volume ≤
      (𝓤.card : ℝ≥0∞) ^ (1 - 1 / p.toReal) *
        (∑ U ∈ 𝓤.attach,
          eLpNorm ⇑(freqProj U.val (hU U.val U.property) f) p volume ^ p.toReal) ^ (1 / p.toReal) :=
  eLpNorm_le_card_rpow_mul_sum_freqProj hp hp hp_top 𝓤 hU hdisj hcov hf

/-- A Schwartz function whose Fourier `tsupport` lies in `S` has `HasFourierSupport S` and is
fixed by `freqProj S hS` in `L²`. -/
theorem freqProj_schwartz_toLp {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hg : tsupport (𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ)) ⊆ S) :
    HasFourierSupport S (g.toLp 2 volume) ∧
      freqProj S hS (g.toLp 2 volume) = g.toLp 2 volume := by
  have hsupp : HasFourierSupport S (g.toLp 2 volume) := by
    rw [hasFourierSupport_iff, SchwartzMap.toLp_fourier_eq]
    filter_upwards [(𝓕 g).coeFn_toLp (p := 2) two_ne_zero volume] with ξ hξ hnot
    rw [hξ, SchwartzMap.fourier_coe]
    exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hnot (hg hmem)
  exact ⟨hsupp, freqProj_eq_self_of_hasFourierSupport hS hsupp⟩

end IntegralReprAndPlancherel

/-! ### Affine frequency pullbacks -/

section AffinePullback

private theorem det_cleAdjoint_eq {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    (cleAdjoint A).toLinearEquiv.toLinearMap.det = A.toLinearEquiv.toLinearMap.det := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hadj : (cleAdjoint A).toLinearEquiv.toLinearMap =
      LinearMap.adjoint A.toLinearEquiv.toLinearMap := by
    ext x
    rfl
  rw [hadj, ← LinearMap.det_toMatrix b.toBasis, ← LinearMap.det_toMatrix b.toBasis]
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis
      (LinearMap.adjoint A.toLinearEquiv.toLinearMap) =
      (LinearMap.toMatrix b.toBasis b.toBasis A.toLinearEquiv.toLinearMap)ᵀ := by
    rw [LinearMap.toMatrix_adjoint b b]
    ext i j
    simp [Matrix.conjTranspose_apply]
  rw [hmat, Matrix.det_transpose]

private theorem det_cleAdjoint_symm_eq {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ((cleAdjoint A).symm : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin d)).det = (A.toLinearEquiv.toLinearMap.det)⁻¹ := by
  have hcomp : ((cleAdjoint A).symm : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin d)) ∘ₗ (cleAdjoint A).toLinearEquiv.toLinearMap = LinearMap.id := by
    refine LinearMap.ext fun x ↦ ?_
    exact (cleAdjoint A).symm_apply_apply x
  have hmul := congrArg LinearMap.det hcomp
  rw [LinearMap.det_comp, LinearMap.det_id, det_cleAdjoint_eq] at hmul
  exact eq_inv_of_mul_eq_one_left hmul

private theorem map_cleAdjoint_symm_le {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    Measure.map (cleAdjoint A).symm (volume : Measure (EuclideanSpace ℝ (Fin d))) ≤
      ENNReal.ofReal |A.toLinearEquiv.toLinearMap.det| • volume := by
  have hdetB : ((cleAdjoint A).symm : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin d)).det ≠ 0 :=
    ((cleAdjoint A).symm.toLinearEquiv.isUnit_det').ne_zero
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (EuclideanSpace ℝ (Fin d))) hdetB
  rw [show (⇑(cleAdjoint A).symm : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      ⇑((cleAdjoint A).symm : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) from rfl,
    hmap, det_cleAdjoint_symm_eq, inv_inv]

private theorem memLp_freqAffineMod {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ (𝐞 (-⟪x, A.symm b⟫) : ℂ)) ∞ volume := by
  refine memLp_top_of_bound ?_ 1 (Filter.Eventually.of_forall fun x ↦ by simp)
  exact (continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
    (continuous_id.inner continuous_const).neg)).aestronglyMeasurable

private def freqAffineModSymbol {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) :
    Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (memLp_freqAffineMod A b).toLp _

/-- Continuous linear `L²` operator implementing the affine frequency pullback `ξ ↦ A ξ + b`:
in physical space, `x ↦ |det A|⁻¹ * 𝐞 (-⟪x, A⁻¹ b⟫) • f ((A†)⁻¹ x)`. -/
def freqAffinePullback {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  let pre : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    Lp.compOfMapLeSmul ℂ (cleAdjoint A).symm.continuous.aemeasurable
      ENNReal.ofReal_ne_top (map_cleAdjoint_symm_le A)
  let mod : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL volume ∞ 2 2
      (freqAffineModSymbol A b)
  ((|A.toLinearEquiv.toLinearMap.det|⁻¹ : ℝ) : ℂ) • (mod.comp pre)

/-- Almost-everywhere physical-space formula for `freqAffinePullback A b f`. -/
theorem coeFn_freqAffinePullback {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ⇑(freqAffinePullback A b f) =ᵐ[volume]
      fun x ↦ (|A.toLinearEquiv.toLinearMap.det|⁻¹ : ℝ) •
        (𝐞 (-⟪x, A.symm b⟫) • ⇑f ((cleAdjoint A).symm x)) := by
  unfold freqAffinePullback
  dsimp only
  let pre := Lp.compOfMapLeSmul ℂ (cleAdjoint A).symm.continuous.aemeasurable
    ENNReal.ofReal_ne_top (map_cleAdjoint_symm_le A) f
  let mod := (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holder 2
    (freqAffineModSymbol A b) pre
  have hsmul := Lp.coeFn_smul ((|A.toLinearEquiv.toLinearMap.det|⁻¹ : ℝ) : ℂ) mod
  have hmod := (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder (r := 2)
    (freqAffineModSymbol A b) pre
  have hsym : ⇑(freqAffineModSymbol A b) =ᵐ[volume]
      fun x ↦ (𝐞 (-⟪x, A.symm b⟫) : ℂ) := MemLp.coeFn_toLp _
  have hpre := Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ) (cleAdjoint A).symm.continuous.aemeasurable
    ENNReal.ofReal_ne_top (map_cleAdjoint_symm_le A) f
  filter_upwards [hsmul, hmod, hsym, hpre] with x h1 h2 h3 h4
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.holderL_apply_apply]
  change ⇑(((|A.toLinearEquiv.toLinearMap.det|⁻¹ : ℝ) : ℂ) • mod) x = _
  rw [h1, Pi.smul_apply, h2, h3, h4]
  simp [Complex.real_smul, Circle.smul_def]

private theorem map_affine_add_le {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) :
    Measure.map (fun ξ : EuclideanSpace ℝ (Fin d) ↦ A ξ + b) volume ≤
      ENNReal.ofReal |A.toLinearEquiv.toLinearMap.det|⁻¹ • volume := by
  have hdetA : (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).det ≠ 0 :=
    A.toLinearEquiv.isUnit_det'.ne_zero
  have hmapA := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (EuclideanSpace ℝ (Fin d))) hdetA
  have hcomp : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ A ξ + b) = (fun y ↦ y + b) ∘ A := rfl
  have hadd_meas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ y + b) :=
    (continuous_id.add continuous_const).measurable
  rw [hcomp, ← Measure.map_map hadd_meas A.continuous.measurable]
  rw [show (⇑A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      ⇑(A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) from rfl,
    hmapA, Measure.map_smul _ hadd_meas.aemeasurable,
    (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin d))) b).map_eq,
    abs_inv]

/-- Fourier-side pullback law: `𝓕 (freqAffinePullback A b f) ξ = (𝓕 f) (A ξ + b)` a.e. -/
theorem fourier_freqAffinePullback_ae {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ⇑(𝓕 (freqAffinePullback A b f) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
        =ᵐ[volume]
      fun ξ ↦ ⇑(𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (A ξ + b) := by
  have haff_meas : Measurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ A ξ + b) :=
    (A.continuous.add continuous_const).measurable
  let preAffine : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    Lp.compOfMapLeSmul ℂ haff_meas.aemeasurable ENNReal.ofReal_ne_top (map_affine_add_le A b)
  let L₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (FourierTransform.fourierCLM ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))).comp
      (freqAffinePullback A b)
  let L₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    preAffine.comp
      (FourierTransform.fourierCLM ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))))
  have hdense : DenseRange (SchwartzMap.toLpCLM ℂ ℂ 2
      (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have heqCLM : L₁ = L₂ := by
    refine ContinuousLinearMap.ext fun g ↦ ?_
    refine hdense.induction_on g (isClosed_eq L₁.continuous L₂.continuous) fun φ ↦ ?_
    simp only [L₁, L₂, ContinuousLinearMap.comp_apply, FourierTransform.fourierCLM_apply,
      SchwartzMap.toLpCLM_apply]
    let ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
      ((|A.toLinearEquiv.toLinearMap.det|⁻¹ : ℝ) : ℂ) •
        schwartzFreqAffine A.symm (-A.symm b) φ
    have hψ_coe : freqAffinePullback A b (φ.toLp 2 volume) = ψ.toLp 2 volume := by
      refine Lp.ext ?_
      filter_upwards [coeFn_freqAffinePullback A b (φ.toLp 2 volume),
        ψ.coeFn_toLp (p := 2) two_ne_zero volume,
        (QuasiMeasurePreserving.of_map_le_smul (cleAdjoint A).symm.continuous.aemeasurable
          (map_cleAdjoint_symm_le A)).ae_eq_comp (φ.coeFn_toLp (p := 2) two_ne_zero volume)]
        with x h1 h2 h3
      simp only [Function.comp_apply] at h3
      rw [h1, h2, h3]
      simp [ψ, Complex.real_smul, schwartzFreqAffine_apply]
    have hFψ : ∀ ξ, 𝓕 (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ξ =
        𝓕 (φ : EuclideanSpace ℝ (Fin d) → ℂ) (A ξ + b) := by
      intro ξ
      have hdet_pos : 0 < |A.toLinearEquiv.toLinearMap.det| :=
        abs_pos.mpr A.toLinearEquiv.isUnit_det'.ne_zero
      have hdet_adj_inv : |(cleAdjoint A.symm).toLinearEquiv.toLinearMap.det|⁻¹ =
          |A.toLinearEquiv.toLinearMap.det| := by
        rw [det_cleAdjoint_eq]
        have hdet_inv : A.symm.toLinearEquiv.toLinearMap.det =
            (A.toLinearEquiv.toLinearMap.det)⁻¹ := by
          have hcomp : A.symm.toLinearEquiv.toLinearMap ∘ₗ A.toLinearEquiv.toLinearMap =
              LinearMap.id := by
            ext x
            simp
          have hm := congrArg LinearMap.det hcomp
          rw [LinearMap.det_comp, LinearMap.det_id] at hm
          exact eq_inv_of_mul_eq_one_left hm
        rw [hdet_inv, abs_inv, inv_inv]
      have hsm : (ψ : EuclideanSpace ℝ (Fin d) → ℂ) =
          ((|A.toLinearEquiv.toLinearMap.det|⁻¹ : ℝ) : ℂ) •
            (schwartzFreqAffine A.symm (-A.symm b) φ : EuclideanSpace ℝ (Fin d) → ℂ) := rfl
      rw [hsm, Real.fourier_const_smul, Pi.smul_apply, fourier_schwartzFreqAffine,
        hdet_adj_inv]
      simp only [ContinuousLinearEquiv.symm_symm, sub_neg_eq_add, map_add,
        ContinuousLinearEquiv.apply_symm_apply, smul_eq_mul, Complex.real_smul]
      rw [← mul_assoc]
      have hcancel : ((|A.toLinearEquiv.toLinearMap.det|⁻¹ : ℝ) : ℂ) *
          ((|A.toLinearEquiv.toLinearMap.det| : ℝ) : ℂ) = 1 := by
        exact_mod_cast inv_mul_cancel₀ hdet_pos.ne'
      rw [hcancel, one_mul]
    rw [hψ_coe, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
    refine Lp.ext ?_
    have hqmp := QuasiMeasurePreserving.of_map_le_smul haff_meas.aemeasurable
      (map_affine_add_le A b)
    filter_upwards [(𝓕 ψ).coeFn_toLp (p := 2) two_ne_zero volume,
      Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ) haff_meas.aemeasurable ENNReal.ofReal_ne_top
        (map_affine_add_le A b) ((𝓕 φ).toLp 2 volume),
      hqmp.ae_eq_comp ((𝓕 φ).coeFn_toLp (p := 2) two_ne_zero volume)] with ξ h1 h2 h3
    simp only [Function.comp_apply] at h2 h3
    rw [h1, h2, h3, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, hFψ ξ]
  have hfa : (𝓕 (freqAffinePullback A b f) : Lp ℂ 2 volume) =
      preAffine (𝓕 f : Lp ℂ 2 volume) := by
    simpa [L₁, L₂, FourierTransform.fourierCLM_apply] using
      congrFun (congrArg DFunLike.coe heqCLM) f
  rw [hfa]
  exact Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ) haff_meas.aemeasurable ENNReal.ofReal_ne_top
    (map_affine_add_le A b) (𝓕 f : Lp ℂ 2 volume)

/-- Exact `L^p` Jacobian scaling of `freqAffinePullback A b` for every `p : ℝ≥0∞`. -/
theorem eLpNorm_freqAffinePullback {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) {p : ℝ≥0∞}
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    eLpNorm ⇑(freqAffinePullback A b f) p volume =
      ENNReal.ofReal (|A.toLinearEquiv.toLinearMap.det| ^ (-1 + 1 / p.toReal)) *
        eLpNorm ⇑f p volume := by
  have hdet_pos : 0 < |A.toLinearEquiv.toLinearMap.det| :=
    abs_pos.mpr A.toLinearEquiv.isUnit_det'.ne_zero
  have hcomp_m : AEStronglyMeasurable
      (fun x ↦ ⇑f ((cleAdjoint A).symm x)) volume :=
    (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
      (QuasiMeasurePreserving.of_map_le_smul (cleAdjoint A).symm.continuous.aemeasurable
        (map_cleAdjoint_symm_le A))
  have hsmul_m : AEStronglyMeasurable
      (fun x ↦ (|A.toLinearEquiv.toLinearMap.det|⁻¹ : ℝ) •
        ⇑f ((cleAdjoint A).symm x)) volume :=
    hcomp_m.const_smul (|A.toLinearEquiv.toLinearMap.det|⁻¹ : ℝ)
  have hpull_m : AEStronglyMeasurable
      (fun x ↦ (|A.toLinearEquiv.toLinearMap.det|⁻¹ : ℝ) •
        (𝐞 (-⟪x, A.symm b⟫) • ⇑f ((cleAdjoint A).symm x)))
      volume := by
    refine AEStronglyMeasurable.const_smul ?_ (|A.toLinearEquiv.toLinearMap.det|⁻¹ : ℝ)
    exact ((continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
      (continuous_id.inner continuous_const).neg)).aestronglyMeasurable).mul hcomp_m
  rw [eLpNorm_congr_ae (coeFn_freqAffinePullback A b f)]
  have hnorm_eq : eLpNorm
      (fun x ↦ (|A.toLinearEquiv.toLinearMap.det|⁻¹ : ℝ) •
        (𝐞 (-⟪x, A.symm b⟫) • ⇑f ((cleAdjoint A).symm x)))
      p volume =
      eLpNorm (fun x ↦ (|A.toLinearEquiv.toLinearMap.det|⁻¹ : ℝ) •
        ⇑f ((cleAdjoint A).symm x)) p volume := by
    refine eLpNorm_congr_norm_ae hpull_m hsmul_m (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [Circle.norm_smul]
  rw [hnorm_eq]
  change eLpNorm ((|A.toLinearEquiv.toLinearMap.det|⁻¹ : ℝ) •
    (⇑f ∘ (cleAdjoint A).symm)) p volume = _
  rw [eLpNorm_const_smul,
    Measure.eLpNorm_comp_continuousLinearEquiv volume ⇑f (cleAdjoint A).symm p,
    ← mul_assoc]
  rw [det_cleAdjoint_symm_eq, inv_inv, show ‖(|A.toLinearEquiv.toLinearMap.det|⁻¹ : ℝ)‖ₑ =
    ENNReal.ofReal |A.toLinearEquiv.toLinearMap.det|⁻¹ from by
      simp [Real.eNorm_eq_ofReal_abs, abs_of_pos hdet_pos]]
  have h1p : (1 / p).toReal = 1 / p.toReal := by simp
  rw [h1p, ENNReal.ofReal_rpow_of_pos hdet_pos, ← ENNReal.ofReal_mul (by positivity),
    ← Real.rpow_neg_one, ← Real.rpow_add hdet_pos]

/-- Exact `L^∞` Jacobian scaling of `freqAffinePullback A b`. -/
theorem eLpNorm_freqAffinePullback_top {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    eLpNorm ⇑(freqAffinePullback A b f) ∞ volume =
      ENNReal.ofReal |A.toLinearEquiv.toLinearMap.det|⁻¹ * eLpNorm ⇑f ∞ volume := by
  simpa [Real.rpow_neg_one] using eLpNorm_freqAffinePullback A b (p := ∞) f

/-- Intertwining between sharp frequency projections and affine frequency pullbacks. -/
theorem freqProj_freqAffinePullback {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    freqProj ((fun ξ ↦ A ξ + b) ⁻¹' E)
        (hE.preimage (A.continuous.add continuous_const).measurable)
        (freqAffinePullback A b f) =
      freqAffinePullback A b (freqProj E hE f) := by
  refine lp_fourier_injective (Lp.ext ?_)
  have haff_meas : Measurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ A ξ + b) :=
    (A.continuous.add continuous_const).measurable
  have hqmp := QuasiMeasurePreserving.of_map_le_smul haff_meas.aemeasurable (map_affine_add_le A b)
  filter_upwards [fourier_freqProj_ae ((fun ξ ↦ A ξ + b) ⁻¹' E) (hE.preimage haff_meas)
      (freqAffinePullback A b f),
    hqmp.ae_eq_comp (fourier_freqProj_ae E hE f),
    hqmp.ae_eq_comp (fourier_freqAffinePullback_ae A b f),
    fourier_freqAffinePullback_ae A b (freqProj E hE f),
    fourier_freqAffinePullback_ae A b f] with ξ h1 h2 h3 h4 h5
  simp only [Function.comp_apply] at h2 h3
  rw [h1, h4, h2]
  by_cases hmem : A ξ + b ∈ E
  · have hpre : ξ ∈ (fun ξ ↦ A ξ + b) ⁻¹' E := hmem
    rw [Set.indicator_of_mem hpre, Set.indicator_of_mem hmem, h5]
  · have hpre : ξ ∉ (fun ξ ↦ A ξ + b) ⁻¹' E := hmem
    rw [Set.indicator_of_notMem hpre, Set.indicator_of_notMem hmem]

/-- Affine frequency pullback pulls back Fourier support via `(fun ξ ↦ A ξ + b) ⁻¹' S`. -/
theorem hasFourierSupport_freqAffinePullback {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf : HasFourierSupport S f) :
    HasFourierSupport ((fun ξ ↦ A ξ + b) ⁻¹' S) (freqAffinePullback A b f) := by
  rw [hasFourierSupport_iff] at hf ⊢
  have haff_meas : Measurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ A ξ + b) :=
    (A.continuous.add continuous_const).measurable
  have hqmp := QuasiMeasurePreserving.of_map_le_smul haff_meas.aemeasurable (map_affine_add_le A b)
  filter_upwards [fourier_freqAffinePullback_ae A b f, hqmp.ae hf] with ξ h1 h2 hnot
  rw [h1]
  exact h2 hnot

/-- Inversion identity: `freqAffinePullback A.symm (-A.symm b)` is left-inverse to
`freqAffinePullback A b`. -/
theorem freqAffinePullback_symm {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    freqAffinePullback A.symm (-A.symm b) (freqAffinePullback A b f) = f := by
  refine lp_fourier_injective (Lp.ext ?_)
  have haff_meas : Measurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ A.symm ξ + (-A.symm b)) :=
    (A.symm.continuous.add continuous_const).measurable
  have hqmp := QuasiMeasurePreserving.of_map_le_smul haff_meas.aemeasurable
    (map_affine_add_le A.symm (-A.symm b))
  filter_upwards [fourier_freqAffinePullback_ae A.symm (-A.symm b) (freqAffinePullback A b f),
    hqmp.ae_eq_comp (fourier_freqAffinePullback_ae A b f)] with ξ h1 h2
  simp only [Function.comp_apply] at h2
  rw [h1, h2]
  simp [map_add, add_assoc]

end AffinePullback

/-! ### Smooth Schwartz spatial-cutoff approximation -/

section SchwartzApproximation

open scoped ContDiff in
private theorem hasTemperateGrowth_fourierInv_of_bounded_support {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℂ} (hF_int : Integrable F volume)
    (hF_mom : ∀ n : ℕ, Integrable (fun ξ ↦ ‖ξ‖ ^ n * ‖F ξ‖) volume) :
    (𝓕⁻ F).HasTemperateGrowth := by
  have hcont : ContDiff ℝ ∞ (𝓕 F) :=
    Real.contDiff_fourier (N := (⊤ : ℕ∞)) (fun n _ ↦ hF_mom n)
  have hcont_inv : ContDiff ℝ ∞ (𝓕⁻ F) := by
    have heq : 𝓕⁻ F = fun x ↦ 𝓕 F (-x) := by
      ext x
      exact Real.fourierInv_eq_fourier_neg F x
    rw [heq]
    exact hcont.comp contDiff_neg
  refine ⟨hcont_inv, fun n ↦ ⟨0, ∫ ξ, ‖VectorFourier.fourierPowSMulRight (innerSL ℝ) F ξ n‖,
      fun x ↦ ?_⟩⟩
  have heq : 𝓕⁻ F = (𝓕 F) ∘ Neg.neg := by
    ext y
    exact Real.fourierInv_eq_fourier_neg F y
  rw [heq]
  have hnorm_neg : ‖iteratedFDeriv ℝ n ((𝓕 F) ∘ Neg.neg) x‖ =
      ‖iteratedFDeriv ℝ n (𝓕 F) (-x)‖ :=
    (LinearIsometryEquiv.neg ℝ
      (E := EuclideanSpace ℝ (Fin d))).norm_iteratedFDeriv_comp_right (𝓕 F) x n
  rw [hnorm_neg, Real.iteratedFDeriv_fourier (N := (⊤ : ℕ∞)) (fun k _ ↦ hF_mom k)
    hF_int.aestronglyMeasurable le_top]
  simp only [pow_zero, mul_one]
  exact Real.norm_fourier_le_integral_norm _ (-x)

/-- Smooth Schwartz spatial-cutoff approximation for `L² ∩ L^p` functions with bounded measurable
Fourier support (`p ≠ ∞`). -/
theorem exists_schwartz_approx_of_hasFourierSupport {d : ℕ} {p : ℝ≥0∞}
    (hp_top : p ≠ ∞) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hSbd : Bornology.IsBounded S) (hS : MeasurableSet S)
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hfS : HasFourierSupport S f)
    (hfp : MemLp ⇑f p volume) :
    ∃ f_k : ℕ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      (∀ k, tsupport (𝓕 (f_k k : EuclideanSpace ℝ (Fin d) → ℂ)) ⊆
        closure S + Metric.closedBall 0 ((k : ℝ) + 1)⁻¹) ∧
      Tendsto (fun k ↦ eLpNorm ((f_k k : EuclideanSpace ℝ (Fin d) → ℂ) - ⇑f) p volume)
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ eLpNorm ((f_k k : EuclideanSpace ℝ (Fin d) → ℂ) - ⇑f) 2 volume)
        atTop (𝓝 0) := by
  let F : EuclideanSpace ℝ (Fin d) → ℂ := S.indicator ⇑(𝓕 f : Lp ℂ 2 volume)
  have hF_int : Integrable F volume :=
    (integrableOn_fourier_of_isBounded hSbd f).integrable_indicator hS
  obtain ⟨R₀, hR₀⟩ := hSbd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right R₀ 0
  have hSR : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
  have hF_mom : ∀ n : ℕ, Integrable (fun ξ ↦ ‖ξ‖ ^ n * ‖F ξ‖) volume := by
    intro n
    refine (hF_int.norm.const_mul (R ^ n)).mono'
      ((continuous_norm.pow n).aestronglyMeasurable.mul hF_int.aestronglyMeasurable.norm)
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases hmem : ξ ∈ S
    · have hle : ‖ξ‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hSR hmem
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle n) (norm_nonneg _)
    · simp [F, hmem]
  let g : EuclideanSpace ℝ (Fin d) → ℂ := 𝓕⁻ F
  have hg_temp : g.HasTemperateGrowth :=
    hasTemperateGrowth_fourierInv_of_bounded_support hF_int hF_mom
  have hg_ae : ⇑f =ᵐ[volume] g := by
    have hself := freqProj_eq_self_of_hasFourierSupport hS hfS
    have hrepr := freqProj_integral_repr_of_isBounded hS hSbd f
    filter_upwards [hrepr] with x hx
    have hfx : ⇑f x = ⇑(freqProj S hS f) x := by rw [hself]
    rw [hfx, hx]
    calc
      ∫ ξ in S, 𝐞 ⟪x, ξ⟫ • ⇑(𝓕 f : Lp ℂ 2 volume) ξ
        = ∫ ξ, S.indicator (fun ξ ↦ 𝐞 ⟪x, ξ⟫ • ⇑(𝓕 f : Lp ℂ 2 volume) ξ) ξ :=
          (integral_indicator hS).symm
      _ = ∫ ξ, 𝐞 ⟪ξ, x⟫ • F ξ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
          by_cases hmem : ξ ∈ S <;> simp [F, hmem, real_inner_comm]
      _ = g x := (Real.fourierInv_eq F x).symm
  let c₀ : ℂ := (unitLocBump d 0)⁻¹
  have hunit0 : 1 ≤ ‖unitLocBump d (0 : EuclideanSpace ℝ (Fin d))‖ :=
    one_le_norm_unitLocBump (by simp)
  have hunit0_ne : unitLocBump d (0 : EuclideanSpace ℝ (Fin d)) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hunit0
    linarith
  have hc₀_norm : ‖c₀‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hunit0
  let ψ : ℕ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := fun k ↦
    c₀ • locBump (by positivity : 0 < (k : ℝ) + 1) (0 : EuclideanSpace ℝ (Fin d))
  let f_k : ℕ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := fun k ↦
    SchwartzMap.smulLeftCLM ℂ g (ψ k)
  obtain ⟨M, hM_pos, hM⟩ := (unitLocBump d).decay 0 0
  have hM_bound : ∀ k x, ‖f_k k x‖ ≤ M * ‖g x‖ := by
    intro k x
    have hMx : ‖unitLocBump d ((((k : ℝ) + 1)⁻¹) • x)‖ ≤ M := by
      have h := hM ((((k : ℝ) + 1)⁻¹) • x)
      simpa [pow_zero, one_mul, norm_iteratedFDeriv_zero] using h
    have hψx : ‖ψ k x‖ ≤ M := by
      change ‖c₀ * locBump (by positivity : 0 < (k : ℝ) + 1) 0 x‖ ≤ M
      rw [norm_mul, locBump_apply, sub_zero]
      exact (mul_le_mul hc₀_norm hMx (norm_nonneg _) zero_le_one).trans_eq (one_mul M)
    rw [show f_k k x = g x * ψ k x by simp [f_k, SchwartzMap.smulLeftCLM_apply_apply hg_temp],
      norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hψx (norm_nonneg _)
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun k ↦ f_k k x) atTop (𝓝 (⇑f x)) := by
    filter_upwards [hg_ae] with x hx
    rw [hx]
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsm : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • x) atTop
        (𝓝 (0 : EuclideanSpace ℝ (Fin d))) := by
      simpa [zero_smul] using hinv.smul_const x
    have hloc : Tendsto (fun k : ℕ ↦ unitLocBump d (((k : ℝ) + 1)⁻¹ • x)) atTop
        (𝓝 (unitLocBump d 0)) :=
      ((unitLocBump d).continuous.tendsto 0).comp hsm
    have hψ_lim : Tendsto (fun k : ℕ ↦ ψ k x) atTop (𝓝 (1 : ℂ)) := by
      have hmul := (tendsto_const_nhds (x := c₀)).mul hloc
      rw [inv_mul_cancel₀ hunit0_ne] at hmul
      simpa [ψ, locBump_apply, sub_zero] using hmul
    have hfk_eq : (fun k : ℕ ↦ f_k k x) = fun k : ℕ ↦ g x * ψ k x := by
      ext k
      simp [f_k, SchwartzMap.smulLeftCLM_apply_apply hg_temp]
    rw [hfk_eq]
    simpa [mul_one] using (tendsto_const_nhds (x := g x)).mul hψ_lim
  have hdom : ∀ k, ∀ᵐ x ∂volume, ‖f_k k x - ⇑f x‖ₑ ≤ ‖M + 1‖₊ * ‖⇑f x‖ₑ := by
    intro k
    filter_upwards [hg_ae] with x hx
    have hle : ‖f_k k x - ⇑f x‖ ≤ (M + 1) * ‖⇑f x‖ := by
      calc
        ‖f_k k x - ⇑f x‖ ≤ ‖f_k k x‖ + ‖⇑f x‖ := norm_sub_le _ _
        _ ≤ M * ‖g x‖ + ‖⇑f x‖ := add_le_add (hM_bound k x) le_rfl
        _ = (M + 1) * ‖⇑f x‖ := by rw [← hx]; ring
    simpa [eNorm_eq_nnNorm, ← Real.eNorm_of_nonneg (by positivity : 0 ≤ M + 1),
      ENNReal.ofReal_mul (by positivity : 0 ≤ M + 1)] using ENNReal.ofReal_le_ofReal hle
  refine ⟨f_k, ?_, ?_, ?_⟩
  · intro k
    have hRk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hcl : IsClosed (closure S + Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
        ((k : ℝ) + 1)⁻¹) :=
      isClosed_closure.add_right_of_isCompact (isCompact_closedBall 0 _)
    refine closure_minimal (fun ζ hζ ↦ ?_) hcl
    rw [Function.mem_support] at hζ
    by_contra hnot
    apply hζ
    have hf_eq : (f_k k : EuclideanSpace ℝ (Fin d) → ℂ) = fun x ↦ g x * ψ k x := by
      ext x
      simp [f_k, SchwartzMap.smulLeftCLM_apply_apply hg_temp]
    rw [hf_eq, Real.fourier_eq]
    have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (ψ k p.1) • (𝐞 (-⟪p.1, ζ⟫) • (𝐞 ⟪p.1, p.2⟫ • F p.2))) (volume.prod volume) := by
      have hm_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ψ k p.1 * (𝐞 (-⟪p.1, ζ⟫) : ℂ) * (𝐞 ⟪p.1, p.2⟫ : ℂ)) := by
        refine (((ψ k).continuous.comp continuous_fst).mul
          (continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
            (continuous_fst.inner continuous_const).neg))).mul ?_
        exact continuous_subtypeVal.comp
          (Real.continuous_fourierChar.comp (continuous_fst.inner continuous_snd))
      have hm_prod : AEStronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (ψ k p.1) • (𝐞 (-⟪p.1, ζ⟫) • (𝐞 ⟪p.1, p.2⟫ • F p.2))) (volume.prod volume) := by
        have hre : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              (ψ k p.1) • (𝐞 (-⟪p.1, ζ⟫) • (𝐞 ⟪p.1, p.2⟫ • F p.2))) =
            fun p ↦ (ψ k p.1 * (𝐞 (-⟪p.1, ζ⟫) : ℂ) * (𝐞 ⟪p.1, p.2⟫ : ℂ)) * F p.2 := by
          ext p
          simp only [Circle.smul_def, smul_eq_mul]
          ring
        rw [hre]
        exact hm_cont.aestronglyMeasurable.mul hF_int.aestronglyMeasurable.comp_snd
      refine ((ψ k).integrable.norm.mul_prod hF_int.norm).mono' hm_prod
        (Filter.Eventually.of_forall fun p ↦ ?_)
      simp [Circle.norm_smul]
    have hg_eval : ∀ x, g x = ∫ ξ, 𝐞 ⟪x, ξ⟫ • F ξ := fun x ↦ by
      dsimp only [g]
      rw [Real.fourierInv_eq]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [real_inner_comm]
    have hF_eval : (∫ x : EuclideanSpace ℝ (Fin d),
          𝐞 (-⟪x, ζ⟫) • (g x * ψ k x)) =
        ∫ ξ : EuclideanSpace ℝ (Fin d),
          F ξ * 𝓕 (ψ k : EuclideanSpace ℝ (Fin d) → ℂ) (ζ - ξ) := by
      calc
        ∫ x : EuclideanSpace ℝ (Fin d), 𝐞 (-⟪x, ζ⟫) • (g x * ψ k x)
          = ∫ x : EuclideanSpace ℝ (Fin d),
              ∫ ξ : EuclideanSpace ℝ (Fin d),
                (ψ k x) • (𝐞 (-⟪x, ζ⟫) • (𝐞 ⟪x, ξ⟫ • F ξ)) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
            dsimp only
            rw [hg_eval x, mul_comm _ (ψ k x), Circle.smul_def, smul_eq_mul,
              ← integral_const_mul, ← integral_const_mul]
            refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
            dsimp only
            simp only [Circle.smul_def, smul_eq_mul]
            ring
        _ = ∫ ξ : EuclideanSpace ℝ (Fin d),
              ∫ x : EuclideanSpace ℝ (Fin d),
                (ψ k x) • (𝐞 (-⟪x, ζ⟫) • (𝐞 ⟪x, ξ⟫ • F ξ)) :=
            integral_integral_swap hprod_int
        _ = ∫ ξ : EuclideanSpace ℝ (Fin d),
              F ξ * 𝓕 (ψ k : EuclideanSpace ℝ (Fin d) → ℂ) (ζ - ξ) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
            dsimp only
            rw [Real.fourier_eq, ← integral_const_mul]
            refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
            dsimp only
            have hchar : 𝐞 (-⟪x, ζ⟫) • (𝐞 ⟪x, ξ⟫ • F ξ) = 𝐞 (-⟪x, ζ - ξ⟫) • F ξ := by
              rw [smul_smul, ← AddChar.map_add_eq_mul, inner_sub_right, neg_sub,
                sub_eq_add_neg, add_comm]
            rw [hchar]
            simp only [Circle.smul_def, smul_eq_mul]
            ring
    rw [hF_eval]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    by_cases hmem : ξ ∈ S
    · have hnot_ball : ζ - ξ ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((k : ℝ) + 1)⁻¹ :=
        fun hball ↦ hnot ⟨ξ, subset_closure hmem, ζ - ξ, hball, add_sub_cancel ξ ζ⟩
      have hψ_supp : tsupport (𝓕 (ψ k : EuclideanSpace ℝ (Fin d) → ℂ)) ⊆
          Metric.closedBall 0 ((k : ℝ) + 1)⁻¹ := by
        have hsm : (ψ k : EuclideanSpace ℝ (Fin d) → ℂ) =
            c₀ • (locBump hRk 0 : EuclideanSpace ℝ (Fin d) → ℂ) := rfl
        rw [hsm, Real.fourier_const_smul]
        have hpt : (c₀ • 𝓕 (locBump hRk 0 : EuclideanSpace ℝ (Fin d) → ℂ)) =
            fun w ↦ c₀ • 𝓕 (locBump hRk 0 : EuclideanSpace ℝ (Fin d) → ℂ) w := rfl
        rw [hpt]
        exact (tsupport_smul_subset_right _ _).trans (tsupport_fourier_locBump hRk 0)
      have h0 : 𝓕 (ψ k : EuclideanSpace ℝ (Fin d) → ℂ) (ζ - ξ) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem_ts ↦ hnot_ball (hψ_supp hmem_ts)
      simp [h0]
    · simp [F, hmem]
  · exact TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto hp_top
      (Eventually.of_forall fun k ↦ (f_k k).continuous.aestronglyMeasurable) hfp
      (C := ‖M + 1‖₊) (Eventually.of_forall hdom) hlim
  · exact TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto ENNReal.ofNat_ne_top
      (Eventually.of_forall fun k ↦ (f_k k).continuous.aestronglyMeasurable) (Lp.memLp f)
      (C := ‖M + 1‖₊) (Eventually.of_forall hdom) hlim

end SchwartzApproximation

/-! ### Hyperbolic paraboloid partition and non-vacuity witnesses -/

section Witnesses

/-- Witness: decomposition of an `L²` function with Fourier support in `hpNbhd v R⁻¹` into sharp
projections over `hpGridCollection v α R`. -/
theorem freqProj_hpGridCollection_sum {m : ℕ} (v α : Fin m → ℝ) {R : ℝ} (hR : 0 < R)
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))}
    (hf : HasFourierSupport (hpNbhd v R⁻¹) f) :
    f = ∑ θ ∈ (hpGridCollection v α R).attach,
      freqProj θ.val (measurableSet_of_mem_hpGridCollection θ.property) f := by
  refine freqProj_sum_eq_self (hpGridCollection v α R)
    (fun _ hθ ↦ measurableSet_of_mem_hpGridCollection hθ)
    (fun _ h1 _ h2 hne ↦ volume_inter_eq_zero_of_ne_mem_hpGrid h1 h2 hne) ?_ hf
  rw [hpGridCollection_biUnion_eq v α hR, Set.sdiff_self, measure_empty]

/-- Witness: Plancherel identity for `hpGridCollection v α R`. -/
theorem norm_sq_eq_sum_freqProj_hpGridCollection {m : ℕ} (v α : Fin m → ℝ) {R : ℝ}
    (hR : 0 < R) {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))}
    (hf : HasFourierSupport (hpNbhd v R⁻¹) f) :
    ‖f‖ ^ 2 = ∑ θ ∈ (hpGridCollection v α R).attach,
      ‖freqProj θ.val (measurableSet_of_mem_hpGridCollection θ.property) f‖ ^ 2 := by
  refine norm_sq_eq_sum_freqProj (hpGridCollection v α R)
    (fun _ hθ ↦ measurableSet_of_mem_hpGridCollection hθ)
    (fun _ h1 _ h2 hne ↦ volume_inter_eq_zero_of_ne_mem_hpGrid h1 h2 hne) ?_ hf
  rw [hpGridCollection_biUnion_eq v α hR, Set.sdiff_self, measure_empty]

/-- Non-vacuity witness: `unitLocBump d` embeds into `L²` as a nonzero function with Fourier
support inside `Metric.ball 0 1`, fixed by `freqProj (Metric.ball 0 1)`. -/
theorem freqProj_unitLocBump_eq_self (d : ℕ) :
    ((unitLocBump d).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ≠ 0 ∧
      HasFourierSupport (Metric.ball 0 1) ((unitLocBump d).toLp 2 volume) ∧
      freqProj (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) measurableSet_ball
        ((unitLocBump d).toLp 2 volume) = (unitLocBump d).toLp 2 volume := by
  have hne : ((unitLocBump d).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ≠ 0 := by
    intro h0
    have hae : (unitLocBump d : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] 0 := by
      have hcoe := (unitLocBump d).coeFn_toLp (p := 2) two_ne_zero
        (volume : Measure (EuclideanSpace ℝ (Fin d)))
      filter_upwards [hcoe, Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))]
        with x hx hz
      rw [← hx, h0, hz]
    have hcont : Continuous (unitLocBump d : EuclideanSpace ℝ (Fin d) → ℂ) :=
      (unitLocBump d).continuous
    have heq0 := Continuous.ae_eq_iff_eq volume hcont continuous_zero |>.mp hae
    have h1 := one_le_norm_unitLocBump (by simp : ‖(0 : EuclideanSpace ℝ (Fin d))‖ ≤ 1)
    have hz0 := congrFun heq0 0
    rw [hz0] at h1
    norm_num at h1
  have hbridge := freqProj_schwartz_toLp measurableSet_ball (unitLocBump d)
    (tsupport_fourier_unitLocBump d)
  exact ⟨hne, hbridge.1, hbridge.2⟩

end Witnesses

end MeasureTheory

end
