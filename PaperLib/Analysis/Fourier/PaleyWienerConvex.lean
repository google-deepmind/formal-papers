module

public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Fourier.Convolution
public import TauCeti.Analysis.Fourier.LpSpace

import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Integrable
import TauCeti.Analysis.Fourier.Inversion

/-!
# Multi-Dimensional Paley–Wiener Spaces on Convex and Measurable Sets

On a finite-dimensional real inner product space $E$ with Lebesgue measure, the unitary Fourier
transform $(\mathcal{F} f)(\xi) = \int_E e^{-2\pi i \langle x, \xi \rangle} f(x)\,\mathrm{d}x$
extends isometrically to $L^2(E, \mathbb{C})$. For any frequency set $\Omega \subseteq E$:

1. **The Hilbert space $\mathrm{PW}(\Omega) \subseteq L^2(E, \mathbb{C})$**:
   `MeasureTheory.Lp.IsPaleyWienerOn`, closed subspace `MeasureTheory.Lp.paleyWienerSubmodule`,
   orthogonal projection `MeasureTheory.Lp.paleyWienerProj` with
   $\mathcal{F}(P_\Omega f) = \mathbf{1}_\Omega\,\mathcal{F} f$ a.e., unitary equivalence
   `MeasureTheory.Lp.paleyWienerFourierEquiv` with $L^2(\Omega, \mathbb{C})$, a.e.-set invariance,
   conjugated reflection `MeasureTheory.Lp.conjReflect`, and separating witnesses.
2. **The integrable space $\mathrm{PW}^1(\Omega) \subseteq L^1(E, \mathbb{C})$**:
   `MeasureTheory.IsPaleyWienerOne`, convex closure/interior characterizations, convolution
   localization, affine pushforward `MeasureTheory.affineFreqPush`, radial frequency dilation
   `MeasureTheory.radialFreqDilation`, partial Fourier transforms
   `MeasureTheory.partialFourierLeft`/`MeasureTheory.partialFourierRight` with slice inheritance and
   `MeasureTheory.fourierTensorProd`, Schwartz bumps
   `MeasureTheory.exists_schwartz_fourier_one_on_compact`, and separating witnesses.

## Main declarations

* `Convex.interior_closure_eq_interior`, `Convex.interior_ae_eq`, `Convex.closure_ae_eq`,
  `MeasureTheory.Integrable.ae_eq_zero_of_fourier_ae_eq_zero`
* `MeasureTheory.Lp.IsPaleyWienerOn`, `MeasureTheory.Lp.paleyWienerSubmodule`,
  `MeasureTheory.Lp.isClosed_paleyWienerSubmodule`, `MeasureTheory.Lp.paleyWienerProj`,
  `MeasureTheory.Lp.coeFn_fourier_paleyWienerProj`, `MeasureTheory.Lp.paleyWienerFourierEquiv`,
  `MeasureTheory.Lp.conjReflect`, `MeasureTheory.Lp.fourier_conjReflect`
* `MeasureTheory.IsPaleyWienerOne`,
  `MeasureTheory.isPaleyWienerOne_iff_tsupport_subset_closure_of_convex`,
  `MeasureTheory.isPaleyWienerOne_iff_forall_notMem_interior_of_convex`,
  `MeasureTheory.IsPaleyWienerOne.convolution_inter_tsupport`,
  `MeasureTheory.integral_norm_convolution_mul_le`
* `MeasureTheory.affineFreqPush`, `MeasureTheory.radialFreqDilation`,
  `MeasureTheory.partialFourierLeft`, `MeasureTheory.partialFourierRight`,
  `MeasureTheory.fourierTensorProd`, `MeasureTheory.exists_schwartz_fourier_one_on_compact`
* `MeasureTheory.exists_ne_zero_lp_isPaleyWienerOn_ball`,
  `MeasureTheory.exists_not_lp_isPaleyWienerOn_of_isBounded`,
  `MeasureTheory.exists_ne_zero_isPaleyWienerOne_ball`,
  `MeasureTheory.exists_integrable_not_isPaleyWienerOne_of_isBounded`

## References

* Domingos Djinja, Sergei Silvestrov, Alex Behakanira Tumwesigye, *Volterra integral operators
  and general linear integral operators representing polynomial covariance type commutation
  relations on $L_p$ spaces*, arXiv:2305.13603 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Filter Set ContinuousLinearMap
open scoped ContDiff Convolution ENNReal FourierTransform InnerProductSpace Pointwise
  RealInnerProductSpace SchwartzMap Topology

/-! ### 0. Convex Boundary Nullity and `L¹` Fourier Uniqueness -/

namespace Convex

section Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional real normed space, `interior (closure Ω) = interior Ω` for any convex
set `Ω`. -/
theorem interior_closure_eq_interior {Ω : Set E} (hΩ : Convex ℝ Ω) :
    interior (closure Ω) = interior Ω := by
  rcases (interior Ω).eq_empty_or_nonempty with hemp | hne
  · refine Subset.antisymm (fun x hx ↦ ?_) (interior_mono subset_closure)
    have htop := (hΩ.closure.interior_nonempty_iff_affineSpan_eq_top).mp ⟨x, hx⟩
    have hle : affineSpan ℝ (closure Ω) ≤ affineSpan ℝ Ω := affineSpan_le.mpr
      (closure_minimal (subset_affineSpan ℝ Ω) (affineSpan ℝ Ω).isClosed_of_finiteDimensional)
    obtain ⟨y, hy⟩ := (hΩ.interior_nonempty_iff_affineSpan_eq_top).mpr (top_unique (htop ▸ hle))
    exact False.elim (hemp.subset hy)
  · exact hΩ.interior_closure_eq_interior_of_nonempty_interior hne
end Topology

section Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The interior of a convex set equals the set almost everywhere for any additive Haar measure. -/
theorem interior_ae_eq (μ : Measure E) [Measure.IsAddHaarMeasure μ] {Ω : Set E}
    (hΩ : Convex ℝ Ω) : (interior Ω : Set E) =ᵐ[μ] Ω :=
  interior_ae_eq_of_null_frontier (hΩ.addHaar_frontier μ)

/-- The closure of a convex set equals the set almost everywhere for any additive Haar measure. -/
theorem closure_ae_eq (μ : Measure E) [Measure.IsAddHaarMeasure μ] {Ω : Set E}
    (hΩ : Convex ℝ Ω) : (closure Ω : Set E) =ᵐ[μ] Ω :=
  closure_ae_eq_of_null_frontier (hΩ.addHaar_frontier μ)
end Measure

end Convex

namespace MeasureTheory

section FourierUniqueness
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **Uniqueness of the `L¹` Fourier transform.** An integrable function whose Fourier integral
vanishes almost everywhere vanishes almost everywhere. -/
theorem Integrable.ae_eq_zero_of_fourier_ae_eq_zero {f : E → F} (hf : Integrable f volume)
    (h : 𝓕 f =ᵐ[volume] 0) : f =ᵐ[volume] 0 := by
  set u : Lp F 1 (volume : Measure E) := hf.toL1 f
  have hF : 𝓕 (u : 𝓢'(E, F)) = ((0 : Lp F 1 (volume : Measure E)) : 𝓢'(E, F)) := by
    ext φ; rw [Lp.fourier_toTemperedDistribution_apply u hf hf.coeFn_toL1 φ,
      Lp.toTemperedDistribution_zero, zero_apply]
    exact integral_eq_zero_of_ae (h.mono fun _ hξ ↦ by
      dsimp only; rw [hξ, Pi.zero_apply, smul_zero])
  have hu := Lp.ae_eq_fourierInv_of_fourier_eq hF
  have hinv0 : ∀ x : E, 𝓕⁻ (⇑(0 : Lp F 1 (volume : Measure E))) x = 0 := fun x ↦ by
    rw [Real.fourierInv_eq]
    exact integral_eq_zero_of_ae ((Lp.coeFn_zero F 1 (volume : Measure E)).mono fun _ hξ ↦ by
      dsimp only; rw [hξ, Pi.zero_apply, smul_zero])
  filter_upwards [hf.coeFn_toL1, hu] with x hx₁ hx₂; rw [← hx₁, hx₂, hinv0 x, Pi.zero_apply]
end FourierUniqueness

/-! ### 1. The Hilbert Paley–Wiener Space `PW(Ω) ⊆ L²(E, ℂ)` -/

namespace Lp
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `f ∈ L²(E, ℂ)` belongs to `PW(Ω)` if `𝓕 f` vanishes almost everywhere outside `Ω`. -/
def IsPaleyWienerOn (Ω : Set E) (f : Lp ℂ 2 (volume : Measure E)) : Prop :=
  ∀ᵐ ξ ∂volume, ξ ∉ Ω → (𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ = 0

theorem isPaleyWienerOn_def (Ω : Set E) (f : Lp ℂ 2 (volume : Measure E)) :
    IsPaleyWienerOn Ω f = (∀ᵐ ξ ∂volume, ξ ∉ Ω → (𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ = 0) := by
  unfold IsPaleyWienerOn; rfl

theorem isPaleyWienerOn_iff {Ω : Set E} {f : Lp ℂ 2 (volume : Measure E)} :
    IsPaleyWienerOn Ω f ↔ ∀ᵐ ξ ∂volume, ξ ∉ Ω → (𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ = 0 :=
  Iff.rfl

/-- `PW(Ω)` is monotone in the frequency region `Ω`. -/
theorem IsPaleyWienerOn.mono {Ω₁ Ω₂ : Set E} (hΩ : Ω₁ ⊆ Ω₂) {f : Lp ℂ 2 (volume : Measure E)}
    (hf : IsPaleyWienerOn Ω₁ f) : IsPaleyWienerOn Ω₂ f :=
  Filter.Eventually.mono hf fun _ hξ hnot ↦ hξ fun hmem ↦ hnot (hΩ hmem)

@[simp] theorem isPaleyWienerOn_zero (Ω : Set E) :
    IsPaleyWienerOn Ω (0 : Lp ℂ 2 (volume : Measure E)) := by
  rw [isPaleyWienerOn_iff, show (𝓕 (0 : Lp ℂ 2 volume) : Lp ℂ 2 volume) = 0 from map_zero _]
  exact (Lp.coeFn_zero ℂ 2 volume).mono fun _ hξ _ ↦ hξ

/-- `PW(Ω)` is closed under addition. -/
theorem IsPaleyWienerOn.add {Ω : Set E} {f g : Lp ℂ 2 (volume : Measure E)}
    (hf : IsPaleyWienerOn Ω f) (hg : IsPaleyWienerOn Ω g) : IsPaleyWienerOn Ω (f + g) := by
  rw [isPaleyWienerOn_iff, FourierTransform.fourier_add]
  filter_upwards [hf, hg, Lp.coeFn_add (𝓕 f : Lp ℂ 2 volume) (𝓕 g : Lp ℂ 2 volume)] with
    ξ h1 h2 ha hn
  rw [ha, Pi.add_apply, h1 hn, h2 hn, add_zero]

/-- `PW(Ω)` is closed under complex scalar multiplication. -/
theorem IsPaleyWienerOn.smul {Ω : Set E} (c : ℂ) {f : Lp ℂ 2 (volume : Measure E)}
    (hf : IsPaleyWienerOn Ω f) : IsPaleyWienerOn Ω (c • f) := by
  rw [isPaleyWienerOn_iff, FourierTransform.fourier_smul]
  filter_upwards [hf, Lp.coeFn_smul c (𝓕 f : Lp ℂ 2 volume)] with ξ h1 hsm hn
  rw [hsm, Pi.smul_apply, h1 hn, smul_zero]

/-- `PW(Ω)` is closed under negation. -/
theorem IsPaleyWienerOn.neg {Ω : Set E} {f : Lp ℂ 2 (volume : Measure E)}
    (hf : IsPaleyWienerOn Ω f) : IsPaleyWienerOn Ω (-f) := by
  simpa only [neg_one_smul] using hf.smul (-1 : ℂ)

/-- `PW(Ω)` is closed under subtraction. -/
theorem IsPaleyWienerOn.sub {Ω : Set E} {f g : Lp ℂ 2 (volume : Measure E)}
    (hf : IsPaleyWienerOn Ω f) (hg : IsPaleyWienerOn Ω g) : IsPaleyWienerOn Ω (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

@[simp] theorem isPaleyWienerOn_univ (f : Lp ℂ 2 (volume : Measure E)) :
    IsPaleyWienerOn (univ : Set E) f := .of_forall fun _ hnot ↦ False.elim (hnot (mem_univ _))

@[simp] theorem isPaleyWienerOn_empty_iff {f : Lp ℂ 2 (volume : Measure E)} :
    IsPaleyWienerOn (∅ : Set E) f ↔ f = 0 := by
  refine ⟨fun hf ↦ (Lp.fourierTransformₗᵢ E ℂ).injective ?_, fun h ↦ h ▸ isPaleyWienerOn_zero ∅⟩
  rw [map_zero]; refine Lp.ext ?_
  filter_upwards [hf, Lp.coeFn_zero ℂ 2 volume] with ξ hξ h0
  exact (hξ (notMem_empty ξ)).trans h0.symm

/-- Paley–Wiener membership is invariant under `volume`-a.e. equal frequency sets. -/
theorem IsPaleyWienerOn.congr_set {Ω₁ Ω₂ : Set E} (hΩ : Ω₁ =ᵐ[volume] Ω₂)
    {f : Lp ℂ 2 (volume : Measure E)} (hf : IsPaleyWienerOn Ω₁ f) : IsPaleyWienerOn Ω₂ f := by
  filter_upwards [hf, hΩ] with ξ hξ hiff hnot2; exact hξ fun hm1 ↦ hnot2 (hiff.mp hm1)

theorem isPaleyWienerOn_congr_set_iff {Ω₁ Ω₂ : Set E} (hΩ : Ω₁ =ᵐ[volume] Ω₂)
    {f : Lp ℂ 2 (volume : Measure E)} : IsPaleyWienerOn Ω₁ f ↔ IsPaleyWienerOn Ω₂ f :=
  ⟨fun hf ↦ hf.congr_set hΩ, fun hf ↦ hf.congr_set hΩ.symm⟩

theorem isPaleyWienerOn_interior_iff_of_convex {Ω : Set E} (hΩ : Convex ℝ Ω)
    {f : Lp ℂ 2 (volume : Measure E)} : IsPaleyWienerOn (interior Ω) f ↔ IsPaleyWienerOn Ω f :=
  isPaleyWienerOn_congr_set_iff (hΩ.interior_ae_eq volume)

theorem isPaleyWienerOn_closure_iff_of_convex {Ω : Set E} (hΩ : Convex ℝ Ω)
    {f : Lp ℂ 2 (volume : Measure E)} : IsPaleyWienerOn (closure Ω) f ↔ IsPaleyWienerOn Ω f :=
  isPaleyWienerOn_congr_set_iff (hΩ.closure_ae_eq volume)

theorem isPaleyWienerOn_iff_restrict_compl_eq_zero {Ω : Set E}
    {f : Lp ℂ 2 (volume : Measure E)} :
    IsPaleyWienerOn Ω f ↔ LpToLpRestrictCLM E ℂ ℂ (volume : Measure E) 2 Ωᶜ
      (𝓕 f : Lp ℂ 2 (volume : Measure E)) = 0 := by
  set Ff : Lp ℂ 2 volume := 𝓕 f
  have hm : MeasurableSet {ξ : E | Ff ξ = 0} :=
    (Lp.stronglyMeasurable Ff).measurableSet_eq_fun stronglyMeasurable_const
  rw [isPaleyWienerOn_iff, Lp.ext_iff]
  have hzero := Lp.coeFn_zero ℂ 2 (volume.restrict Ωᶜ)
  have hcoe := LpToLpRestrictCLM_coeFn ℂ Ωᶜ Ff
  refine ⟨fun hf ↦ ?_, fun h ↦ (ae_restrict_iff (s := Ωᶜ) hm).mp ?_⟩
  · filter_upwards [hcoe, (ae_restrict_iff hm).mpr hf, hzero] with ξ h1 h2 h3
    exact (h1.trans h2).trans h3.symm
  · filter_upwards [hcoe, h, hzero] with ξ h1 h2 h3; exact h1.symm.trans (h2.trans h3)

/-- The Paley–Wiener space `PW(Ω)` as a complex submodule of `L²(E, ℂ)`. -/
def paleyWienerSubmodule (Ω : Set E) : Submodule ℂ (Lp ℂ 2 (volume : Measure E)) where
  carrier := {f | IsPaleyWienerOn Ω f}
  add_mem' hf hg := hf.add hg
  zero_mem' := isPaleyWienerOn_zero Ω
  smul_mem' c _ hf := hf.smul c

@[simp] theorem mem_paleyWienerSubmodule {Ω : Set E} {f : Lp ℂ 2 (volume : Measure E)} :
    f ∈ paleyWienerSubmodule Ω ↔ IsPaleyWienerOn Ω f := Iff.rfl

/-- Inclusion of Paley–Wiener submodules from set inclusion. -/
theorem paleyWienerSubmodule_mono {Ω₁ Ω₂ : Set E} (hΩ : Ω₁ ⊆ Ω₂) :
    paleyWienerSubmodule Ω₁ ≤ paleyWienerSubmodule Ω₂ := fun _ hf ↦ hf.mono hΩ

@[simp] theorem paleyWienerSubmodule_empty : paleyWienerSubmodule (∅ : Set E) = ⊥ := by
  ext f; simp only [mem_paleyWienerSubmodule, isPaleyWienerOn_empty_iff, Submodule.mem_bot]

@[simp] theorem paleyWienerSubmodule_univ : paleyWienerSubmodule (univ : Set E) = ⊤ := by ext; simp

/-- `PW(Ω₁) = PW(Ω₂)` whenever `Ω₁ =ᵐ[volume] Ω₂`. -/
theorem paleyWienerSubmodule_congr_set {Ω₁ Ω₂ : Set E} (hΩ : Ω₁ =ᵐ[volume] Ω₂) :
    paleyWienerSubmodule Ω₁ = paleyWienerSubmodule Ω₂ :=
  Submodule.ext fun _ ↦ isPaleyWienerOn_congr_set_iff hΩ

/-- For convex `Ω ⊆ E`, `PW(interior Ω) = PW(Ω)`. -/
theorem paleyWienerSubmodule_interior_of_convex {Ω : Set E} (hΩ : Convex ℝ Ω) :
    paleyWienerSubmodule (interior Ω) = paleyWienerSubmodule Ω :=
  paleyWienerSubmodule_congr_set (hΩ.interior_ae_eq volume)

/-- For convex `Ω ⊆ E`, `PW(closure Ω) = PW(Ω)`. -/
theorem paleyWienerSubmodule_closure_of_convex {Ω : Set E} (hΩ : Convex ℝ Ω) :
    paleyWienerSubmodule (closure Ω) = paleyWienerSubmodule Ω :=
  paleyWienerSubmodule_congr_set (hΩ.closure_ae_eq volume)

/-- `PW(Ω)` is the kernel of restriction-to-`Ωᶜ` composed with the `L²` Fourier transform. -/
theorem paleyWienerSubmodule_eq_ker (Ω : Set E) :
    paleyWienerSubmodule Ω = LinearMap.ker
      (((LpToLpRestrictCLM E ℂ ℂ (volume : Measure E) 2 Ωᶜ).comp
        (Lp.fourierTransformₗᵢ E ℂ).toLinearIsometry.toContinuousLinearMap) :
          Lp ℂ 2 (volume : Measure E) →ₗ[ℂ] Lp ℂ 2 (volume.restrict Ωᶜ)) := by
  ext f; exact isPaleyWienerOn_iff_restrict_compl_eq_zero

/-- For any set `Ω ⊆ E`, the Paley–Wiener subspace `PW(Ω)` is closed in `L²(E, ℂ)`. -/
theorem isClosed_paleyWienerSubmodule (Ω : Set E) :
    IsClosed (paleyWienerSubmodule Ω : Set (Lp ℂ 2 (volume : Measure E))) := by
  rw [paleyWienerSubmodule_eq_ker]; exact ContinuousLinearMap.isClosed_ker _

/-- Topological closedness instance on `paleyWienerSubmodule Ω`. -/
instance instIsClosedPaleyWienerSubmodule (Ω : Set E) :
    IsClosed (paleyWienerSubmodule Ω : Set (Lp ℂ 2 (volume : Measure E))) :=
  isClosed_paleyWienerSubmodule Ω

/-- Hilbert-space completeness of `paleyWienerSubmodule Ω`. -/
instance instCompleteSpacePaleyWienerSubmodule (Ω : Set E) :
    CompleteSpace (paleyWienerSubmodule Ω) := (isClosed_paleyWienerSubmodule Ω).completeSpace_coe

/-- Orthogonal projection `P_Ω : L²(E, ℂ) →L[ℂ] L²(E, ℂ)` onto `PW(Ω)`. -/
def paleyWienerProj (Ω : Set E) :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  (paleyWienerSubmodule Ω).starProjection

theorem paleyWienerProj_def (Ω : Set E) :
    paleyWienerProj Ω = (paleyWienerSubmodule Ω).starProjection := by unfold paleyWienerProj; rfl

/-- `paleyWienerProj Ω f` lies in `paleyWienerSubmodule Ω`. -/
theorem paleyWienerProj_mem (Ω : Set E) (f : Lp ℂ 2 (volume : Measure E)) :
    paleyWienerProj Ω f ∈ paleyWienerSubmodule Ω :=
  Submodule.starProjection_apply_mem (paleyWienerSubmodule Ω) f

/-- `paleyWienerProj Ω f` satisfies `IsPaleyWienerOn Ω`. -/
theorem isPaleyWienerOn_paleyWienerProj (Ω : Set E) (f : Lp ℂ 2 (volume : Measure E)) :
    IsPaleyWienerOn Ω (paleyWienerProj Ω f) := paleyWienerProj_mem Ω f

@[simp] theorem paleyWienerProj_eq_self_iff {Ω : Set E} {f : Lp ℂ 2 (volume : Measure E)} :
    paleyWienerProj Ω f = f ↔ IsPaleyWienerOn Ω f :=
  ⟨fun h ↦ h ▸ isPaleyWienerOn_paleyWienerProj Ω f,
    fun hf ↦ Submodule.starProjection_eq_self_iff.mpr hf⟩

@[simp] theorem paleyWienerProj_idem (Ω : Set E) (f : Lp ℂ 2 (volume : Measure E)) :
    paleyWienerProj Ω (paleyWienerProj Ω f) = paleyWienerProj Ω f :=
  paleyWienerProj_eq_self_iff.mpr (isPaleyWienerOn_paleyWienerProj Ω f)

/-- `paleyWienerProj Ω` is norm-nonexpansive on `L²(E, ℂ)`. -/
theorem norm_paleyWienerProj_le (Ω : Set E) (f : Lp ℂ 2 (volume : Measure E)) :
    ‖paleyWienerProj Ω f‖ ≤ ‖f‖ := Submodule.norm_starProjection_apply_le (paleyWienerSubmodule Ω) f

/-- `paleyWienerProj Ω` depends only on the `volume`-a.e. equivalence class of `Ω`. -/
theorem paleyWienerProj_congr_set {Ω₁ Ω₂ : Set E} (hΩ : Ω₁ =ᵐ[volume] Ω₂) :
    paleyWienerProj Ω₁ = paleyWienerProj Ω₂ := by
  refine ContinuousLinearMap.ext fun f ↦ ?_; rw [paleyWienerProj_def, paleyWienerProj_def]
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := paleyWienerSubmodule Ω₂)
    ?_ fun w hw ↦ ?_).symm
  · exact (isPaleyWienerOn_congr_set_iff hΩ).mp (isPaleyWienerOn_paleyWienerProj Ω₁ f)
  · exact Submodule.starProjection_inner_eq_zero f w
      (show w ∈ paleyWienerSubmodule Ω₁ from (isPaleyWienerOn_congr_set_iff hΩ.symm).mp hw)

/-- **Fourier formula for the Paley–Wiener orthogonal projection (null-measurable `Ω`).** -/
theorem coeFn_fourier_paleyWienerProj_of_nullMeasurableSet {Ω : Set E}
    (hΩ : NullMeasurableSet Ω volume) (f : Lp ℂ 2 (volume : Measure E)) :
    ⇑(𝓕 (paleyWienerProj Ω f) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      Ω.indicator ⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) := by
  set Ff : Lp ℂ 2 volume := 𝓕 f
  have hmem : MemLp (Ω.indicator ⇑Ff) 2 volume := MemLp.indicator hΩ (Lp.memLp Ff)
  set ghat : Lp ℂ 2 volume := hmem.toLp (Ω.indicator ⇑Ff)
  set g : Lp ℂ 2 volume := 𝓕⁻ ghat
  have hFg : (𝓕 g : Lp ℂ 2 volume) = ghat := FourierTransform.fourier_fourierInv_eq ghat
  have hg_mem : g ∈ paleyWienerSubmodule Ω := by
    rw [mem_paleyWienerSubmodule, isPaleyWienerOn_iff, hFg]
    filter_upwards [hmem.coeFn_toLp] with ξ hξ hnot; rw [hξ, indicator_of_notMem hnot]
  have horth : ∀ w ∈ paleyWienerSubmodule Ω, ⟪f - g, w⟫_ℂ = 0 := fun w hw ↦ by
    have hFsub : (𝓕 (f - g) : Lp ℂ 2 volume) = Ff - ghat := by
      rw [← hFg]; exact (Lp.fourierTransformₗᵢ E ℂ).map_sub f g
    rw [← Lp.inner_fourier_eq, hFsub, L2.inner_def]; refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_sub Ff ghat, hmem.coeFn_toLp, hw] with ξ hsub hghat hwξ
    by_cases hξ : ξ ∈ Ω
    · rw [hsub, Pi.sub_apply, hghat, indicator_of_mem hξ, sub_self, inner_zero_left, Pi.zero_apply]
    · rw [hwξ hξ, inner_zero_right, Pi.zero_apply]
  rw [paleyWienerProj_def, Submodule.eq_starProjection_of_mem_of_inner_eq_zero hg_mem horth, hFg]
  exact hmem.coeFn_toLp

/-- **Fourier formula for the Paley–Wiener orthogonal projection (measurable `Ω`).** -/
theorem coeFn_fourier_paleyWienerProj {Ω : Set E} (hΩ : MeasurableSet Ω)
    (f : Lp ℂ 2 (volume : Measure E)) :
    ⇑(𝓕 (paleyWienerProj Ω f) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      Ω.indicator ⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) :=
  coeFn_fourier_paleyWienerProj_of_nullMeasurableSet hΩ.nullMeasurableSet f

/-- **Fourier formula for the Paley–Wiener orthogonal projection on a convex set `Ω`.** -/
theorem coeFn_fourier_paleyWienerProj_of_convex {Ω : Set E} (hΩ : Convex ℝ Ω)
    (f : Lp ℂ 2 (volume : Measure E)) :
    ⇑(𝓕 (paleyWienerProj Ω f) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      Ω.indicator ⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) :=
  coeFn_fourier_paleyWienerProj_of_nullMeasurableSet (hΩ.nullMeasurableSet volume) f

private lemma memLp_indicator_of_restrict {Ω : Set E} (hΩ : MeasurableSet Ω)
    (g : Lp ℂ 2 (volume.restrict Ω)) : MemLp (Ω.indicator ⇑g) 2 (volume : Measure E) :=
  (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr (Lp.memLp g)

private lemma fourierInv_indicator_mem {Ω : Set E} (hΩ : MeasurableSet Ω)
    (g : Lp ℂ 2 (volume.restrict Ω)) :
    (𝓕⁻ ((memLp_indicator_of_restrict hΩ g).toLp (Ω.indicator ⇑g)) :
      Lp ℂ 2 (volume : Measure E)) ∈ paleyWienerSubmodule Ω := by
  rw [mem_paleyWienerSubmodule, isPaleyWienerOn_iff, FourierTransform.fourier_fourierInv_eq]
  filter_upwards [(memLp_indicator_of_restrict hΩ g).coeFn_toLp] with ξ hξ hnot
  rw [hξ, indicator_of_notMem hnot]

/-- **Unitary Fourier equivalence `PW(Ω) ≃ₗᵢ[ℂ] L²(Ω, ℂ)`** for measurable `Ω ⊆ E`. -/
def paleyWienerFourierEquiv (Ω : Set E) (hΩ : MeasurableSet Ω) :
    paleyWienerSubmodule Ω ≃ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict Ω) where
  toFun f := LpToLpRestrictCLM E ℂ ℂ volume 2 Ω (𝓕 f.val : Lp ℂ 2 volume)
  map_add' _ _ := by simp only [Submodule.coe_add, FourierTransform.fourier_add, map_add]
  map_smul' _ _ := by
    simp only [SetLike.val_smul, FourierTransform.fourier_smul, map_smul, RingHom.id_apply]
  invFun g := ⟨𝓕⁻ ((memLp_indicator_of_restrict hΩ g).toLp (Ω.indicator ⇑g)),
    fourierInv_indicator_mem hΩ g⟩
  left_inv f := by
    refine Subtype.ext ((Lp.fourierTransformₗᵢ E ℂ).injective ?_)
    set gr := LpToLpRestrictCLM E ℂ ℂ volume 2 Ω (𝓕 f.val : Lp ℂ 2 volume)
    change (𝓕 (𝓕⁻ ((memLp_indicator_of_restrict hΩ gr).toLp (Ω.indicator ⇑gr)) :
      Lp ℂ 2 volume) : Lp ℂ 2 volume) = 𝓕 f.val
    rw [FourierTransform.fourier_fourierInv_eq]; refine Lp.ext ?_
    have hcoe := (ae_restrict_iff' hΩ).mp (LpToLpRestrictCLM_coeFn ℂ Ω (𝓕 f.val : Lp ℂ 2 volume))
    filter_upwards [(memLp_indicator_of_restrict hΩ gr).coeFn_toLp, hcoe,
      f.property] with ξ h1 h2 h3
    rw [h1]; by_cases hξ : ξ ∈ Ω
    · rw [indicator_of_mem hξ, h2 hξ]
    · rw [indicator_of_notMem hξ, h3 hξ]
  right_inv g := by
    refine Lp.ext ?_; set gh := (memLp_indicator_of_restrict hΩ g).toLp (Ω.indicator ⇑g)
    change ⇑(LpToLpRestrictCLM E ℂ ℂ volume 2 Ω (𝓕 (𝓕⁻ gh : Lp ℂ 2 volume) : Lp ℂ 2 volume))
      =ᵐ[volume.restrict Ω] ⇑g
    rw [FourierTransform.fourier_fourierInv_eq]
    filter_upwards [LpToLpRestrictCLM_coeFn ℂ Ω gh,
      ae_restrict_of_ae (memLp_indicator_of_restrict hΩ g).coeFn_toLp,
      ae_restrict_mem hΩ] with ξ h1 h2 h3
    rw [h1, h2, indicator_of_mem h3]
  norm_map' f := by
    set Ff : Lp ℂ 2 volume := 𝓕 f.val
    change ‖LpToLpRestrictCLM E ℂ ℂ volume 2 Ω Ff‖ = ‖f‖
    rw [← Submodule.norm_coe f, ← Lp.norm_fourier_eq f.val, Lp.norm_def, Lp.norm_def]; congr 1
    have hind : ⇑Ff =ᵐ[volume] Ω.indicator ⇑Ff := by
      filter_upwards [f.property] with ξ hξ
      by_cases hm : ξ ∈ Ω
      · rw [indicator_of_mem hm]
      · rw [indicator_of_notMem hm, hξ hm]
    rw [eLpNorm_congr_ae (LpToLpRestrictCLM_coeFn ℂ Ω Ff),
      ← eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet, eLpNorm_congr_ae hind.symm]

/-- Almost-everywhere evaluation of `paleyWienerFourierEquiv Ω hΩ f` on `Ω`. -/
theorem coeFn_paleyWienerFourierEquiv {Ω : Set E} (hΩ : MeasurableSet Ω)
    (f : paleyWienerSubmodule Ω) :
    ⇑(paleyWienerFourierEquiv Ω hΩ f) =ᵐ[volume.restrict Ω]
      ⇑(𝓕 (f : Lp ℂ 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E)) :=
  LpToLpRestrictCLM_coeFn ℂ Ω (𝓕 f.val : Lp ℂ 2 volume)

/-- Almost-everywhere Fourier transform of `(paleyWienerFourierEquiv Ω hΩ).symm g`. -/
theorem coeFn_fourier_paleyWienerFourierEquiv_symm {Ω : Set E} (hΩ : MeasurableSet Ω)
    (g : Lp ℂ 2 (volume.restrict Ω)) :
    ⇑(𝓕 (((paleyWienerFourierEquiv Ω hΩ).symm g : paleyWienerSubmodule Ω) :
        Lp ℂ 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      Ω.indicator ⇑g := by
  have hF : (𝓕 (((paleyWienerFourierEquiv Ω hΩ).symm g : paleyWienerSubmodule Ω) :
      Lp ℂ 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E)) =
        (memLp_indicator_of_restrict hΩ g).toLp (Ω.indicator ⇑g) :=
    FourierTransform.fourier_fourierInv_eq _
  rw [hF]; exact (memLp_indicator_of_restrict hΩ g).coeFn_toLp

private lemma lp_star_zero : star (0 : Lp ℂ 2 (volume : Measure E)) = 0 := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (0 : Lp ℂ 2 volume), Lp.coeFn_zero ℂ 2 volume] with x h1 h2
  rw [h1, Pi.star_apply, h2, Pi.zero_apply, star_zero]

private lemma lp_star_add (f₁ f₂ : Lp ℂ 2 (volume : Measure E)) :
    star (f₁ + f₂) = star f₁ + star f₂ := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (f₁ + f₂), Lp.coeFn_add f₁ f₂, Lp.coeFn_add (star f₁) (star f₂),
    Lp.coeFn_star f₁, Lp.coeFn_star f₂] with x h1 h2 h3 h4 h5
  rw [h1, Pi.star_apply, h2, Pi.add_apply, star_add, h3, Pi.add_apply, h4, h5,
    Pi.star_apply, Pi.star_apply]

private lemma isometry_star_lp :
    Isometry (star : Lp ℂ 2 (volume : Measure E) → Lp ℂ 2 (volume : Measure E)) := by
  refine AddMonoidHomClass.isometry_of_norm (AddMonoidHom.mk' star lp_star_add) fun g ↦ ?_
  rw [AddMonoidHom.mk'_apply, Lp.norm_def, Lp.norm_def]; refine congrArg ENNReal.toReal ?_
  rw [eLpNorm_congr_ae (Lp.coeFn_star g)]
  exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable g).star (Lp.aestronglyMeasurable g)
    (.of_forall fun _ ↦ norm_star _)

private lemma conjReflectAux_involutive (f : Lp ℂ 2 (volume : Measure E)) :
    star (Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg volume)
      (star (Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg volume) f))) = f := by
  refine Lp.ext ?_; have hmp := Measure.measurePreserving_neg (volume : Measure E)
  filter_upwards [Lp.coeFn_star (Lp.compMeasurePreserving Neg.neg hmp
      (star (Lp.compMeasurePreserving Neg.neg hmp f))),
    Lp.coeFn_compMeasurePreserving (star (Lp.compMeasurePreserving Neg.neg hmp f)) hmp,
    hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_star (Lp.compMeasurePreserving Neg.neg hmp f)),
    hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving f hmp)] with t h1 h2 h3 h4
  dsimp only [Function.comp_apply] at h2 h3 h4
  rw [h1, Pi.star_apply, h2, h3, Pi.star_apply, star_star, h4, neg_neg]

/-- **Conjugated reflection `f^*(t) = star (f (-t))` on `L²(E, ℂ)`.** -/
def conjReflect : Lp ℂ 2 (volume : Measure E) ≃ₗᵢ⋆[ℂ] Lp ℂ 2 (volume : Measure E) where
  toFun f := star (Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg volume) f)
  invFun f := star (Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg volume) f)
  map_add' f₁ f₂ := by rw [map_add, lp_star_add]
  map_smul' c f := by
    have hmp := Measure.measurePreserving_neg (volume : Measure E)
    change star (Lp.compMeasurePreservingₗ ℂ Neg.neg hmp (c • f)) = _
    rw [map_smul]; refine Lp.ext ?_
    filter_upwards [Lp.coeFn_star (c • Lp.compMeasurePreservingₗ ℂ Neg.neg hmp f),
      Lp.coeFn_smul c (Lp.compMeasurePreservingₗ ℂ Neg.neg hmp f),
      Lp.coeFn_smul (starRingEnd ℂ c) (star (Lp.compMeasurePreserving Neg.neg hmp f)),
      Lp.coeFn_star (Lp.compMeasurePreserving Neg.neg hmp f)] with x h1 h2 h3 h4
    rw [h1, Pi.star_apply, h2, Pi.smul_apply, star_smul, h3, Pi.smul_apply, h4, Pi.star_apply,
      RCLike.star_def]; rfl
  left_inv := conjReflectAux_involutive
  right_inv := conjReflectAux_involutive
  norm_map' f := (isometry_star_lp.norm_map_of_map_zero lp_star_zero _).trans
    (Lp.norm_compMeasurePreserving f (Measure.measurePreserving_neg volume))

/-- Almost-everywhere pointwise formula `(conjReflect f)(t) = star (f (-t))`. -/
theorem coeFn_conjReflect (f : Lp ℂ 2 (volume : Measure E)) :
    ⇑(conjReflect f) =ᵐ[volume] fun t ↦ star (f (-t)) := by
  have hmp := Measure.measurePreserving_neg (volume : Measure E)
  change ⇑(star (Lp.compMeasurePreserving Neg.neg hmp f)) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_star (Lp.compMeasurePreserving Neg.neg hmp f),
    Lp.coeFn_compMeasurePreserving f hmp] with t h1 h2
  rw [h1, Pi.star_apply, h2, Function.comp_apply]

@[simp] theorem conjReflect_conjReflect (f : Lp ℂ 2 (volume : Measure E)) :
    conjReflect (conjReflect f) = f := conjReflectAux_involutive f

@[simp] theorem conjReflect_symm : (conjReflect (E := E)).symm = conjReflect :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

/-- **Fourier transform of `conjReflect`:** `𝓕 (conjReflect f) = star (𝓕 f)` in `L²(E, ℂ)`. -/
@[simp] theorem fourier_conjReflect (f : Lp ℂ 2 (volume : Measure E)) :
    (𝓕 (conjReflect f) : Lp ℂ 2 (volume : Measure E)) =
      star (𝓕 f : Lp ℂ 2 (volume : Measure E)) := by
  have hcont₁ : Continuous (fun u : Lp ℂ 2 volume ↦ (𝓕 (conjReflect u) : Lp ℂ 2 volume)) :=
    (Lp.fourierTransformₗᵢ E ℂ).continuous.comp conjReflect.continuous
  have hcont₂ : Continuous (fun u : Lp ℂ 2 volume ↦ star (𝓕 u : Lp ℂ 2 volume)) :=
    isometry_star_lp.continuous.comp (Lp.fourierTransformₗᵢ E ℂ).continuous
  have hdense : DenseRange (SchwartzMap.toLpCLM ℝ (E := E) ℂ 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  refine congrFun (hdense.equalizer hcont₁ hcont₂ (funext fun φ ↦ ?_)) f
  dsimp only [Function.comp_apply]; set h : E → ℂ := fun t ↦ star (φ (-t))
  have hh_int : Integrable h volume :=
    (RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.integrable_comp
      ((Measure.measurePreserving_neg (volume : Measure E)).integrable_comp_of_integrable
        (φ.integrable (μ := volume)))
  have hh_mem : MemLp h 2 volume :=
    ((φ.memLp 2 two_ne_zero volume).comp_measurePreserving
      (Measure.measurePreserving_neg volume)).star
  have hcr_eq : conjReflect (SchwartzMap.toLpCLM ℝ (E := E) ℂ 2 volume φ) = hh_mem.toLp h := by
    refine Lp.ext ?_
    filter_upwards [coeFn_conjReflect (φ.toLp 2 volume),
      (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae_eq_comp
        (φ.coeFn_toLp (p := 2) two_ne_zero volume), hh_mem.coeFn_toLp] with t ht1 ht2 ht3
    rw [SchwartzMap.toLpCLM_apply]; exact (ht1.trans (congrArg star ht2)).trans ht3.symm
  have hFh : ∀ ξ : E, 𝓕 h ξ = star (𝓕 (φ : E → ℂ) ξ) := fun ξ ↦ by
    rw [Real.fourier_eq, Real.fourier_eq]
    have hcov := integral_neg_eq_self (μ := (volume : Measure E))
      (fun y : E ↦ 𝐞 (-⟪-y, ξ⟫) • star (φ y))
    simp_rw [neg_neg] at hcov; dsimp only [h]; rw [hcov, RCLike.star_def, ← integral_conj]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    change (𝐞 (-inner ℝ (-y) ξ) : ℂ) * (starRingEnd ℂ) (φ y) =
      (starRingEnd ℂ) ((𝐞 (-inner ℝ y ξ) : ℂ) * φ y)
    rw [map_mul, Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
    exact congrArg (· * (starRingEnd ℂ) (φ y))
      (congrArg Complex.exp (by simp [inner_neg_left, map_ofNat]))
  refine Lp.ext ?_; rw [hcr_eq, SchwartzMap.toLpCLM_apply, SchwartzMap.toLp_fourier_eq]
  filter_upwards [hh_int.coeFn_fourier_toLp hh_mem, Lp.coeFn_star ((𝓕 φ).toLp 2 volume),
    (𝓕 φ).coeFn_toLp (p := 2) two_ne_zero volume] with ξ h1 h2 h3
  rw [h1, hFh ξ, h2, Pi.star_apply, h3, SchwartzMap.fourier_coe]

/-- Almost-everywhere pointwise form of `fourier_conjReflect`. -/
theorem coeFn_fourier_conjReflect (f : Lp ℂ 2 (volume : Measure E)) :
    ⇑(𝓕 (conjReflect f) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      star ⇑(𝓕 f : Lp ℂ 2 (volume : Measure E)) := by
  rw [fourier_conjReflect]; exact Lp.coeFn_star (𝓕 f : Lp ℂ 2 volume)

@[simp] theorem isPaleyWienerOn_conjReflect_iff {Ω : Set E} {f : Lp ℂ 2 (volume : Measure E)} :
    IsPaleyWienerOn Ω (conjReflect f) ↔ IsPaleyWienerOn Ω f := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> rw [isPaleyWienerOn_iff] at h ⊢
  · filter_upwards [h, coeFn_fourier_conjReflect f] with ξ h1 h2 hnot
    exact star_eq_zero.mp ((Pi.star_apply _ _).symm.trans (h2.symm.trans (h1 hnot)))
  · filter_upwards [h, coeFn_fourier_conjReflect f] with ξ h1 h2 hnot
    rw [h2, Pi.star_apply, h1 hnot, star_zero]

theorem conjReflect_mem_paleyWienerSubmodule_iff {Ω : Set E} {f : Lp ℂ 2 (volume : Measure E)} :
    conjReflect f ∈ paleyWienerSubmodule Ω ↔ f ∈ paleyWienerSubmodule Ω :=
  isPaleyWienerOn_conjReflect_iff
end Lp

/-! ### 2. The Integrable Paley–Wiener Space `PW¹(Ω) ⊆ L¹(E, ℂ)` -/

section PaleyWienerOne
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `f : E → ℂ` belongs to `PW¹(Ω)` if `f` is Lebesgue integrable and `𝓕 f = 0` a.e. outside `Ω`. -/
def IsPaleyWienerOne (Ω : Set E) (f : E → ℂ) : Prop :=
  Integrable f volume ∧ ∀ᵐ ξ ∂volume, ξ ∉ Ω → 𝓕 f ξ = 0

theorem isPaleyWienerOne_def (Ω : Set E) (f : E → ℂ) :
    IsPaleyWienerOne Ω f = (Integrable f volume ∧ ∀ᵐ ξ ∂volume, ξ ∉ Ω → 𝓕 f ξ = 0) := by
  unfold IsPaleyWienerOne; rfl

theorem isPaleyWienerOne_iff {Ω : Set E} {f : E → ℂ} :
    IsPaleyWienerOne Ω f ↔ Integrable f volume ∧ ∀ᵐ ξ ∂volume, ξ ∉ Ω → 𝓕 f ξ = 0 := Iff.rfl

/-- Integrability projection for `PW¹(Ω)`. -/
theorem IsPaleyWienerOne.integrable {Ω : Set E} {f : E → ℂ} (hf : IsPaleyWienerOne Ω f) :
    Integrable f volume := hf.1

/-- Almost-everywhere spectral vanishing projection for `PW¹(Ω)`. -/
theorem IsPaleyWienerOne.fourier_eq_zero_ae {Ω : Set E} {f : E → ℂ} (hf : IsPaleyWienerOne Ω f) :
    ∀ᵐ ξ ∂volume, ξ ∉ Ω → 𝓕 f ξ = 0 := hf.2

@[simp] theorem isPaleyWienerOne_zero (Ω : Set E) : IsPaleyWienerOne Ω (0 : E → ℂ) :=
  ⟨integrable_zero E ℂ volume, .of_forall fun _ _ ↦ by simp [Real.fourier_eq]⟩

/-- `PW¹(Ω)` is closed under addition. -/
theorem IsPaleyWienerOne.add {Ω : Set E} {f g : E → ℂ}
    (hf : IsPaleyWienerOne Ω f) (hg : IsPaleyWienerOne Ω g) : IsPaleyWienerOne Ω (f + g) := by
  refine ⟨hf.1.add hg.1, ?_⟩; rw [hf.1.fourier_add hg.1]
  filter_upwards [hf.2, hg.2] with ξ h1 h2 hnot; rw [Pi.add_apply, h1 hnot, h2 hnot, add_zero]

/-- `PW¹(Ω)` is closed under complex scalar multiplication. -/
theorem IsPaleyWienerOne.smul {Ω : Set E} (c : ℂ) {f : E → ℂ}
    (hf : IsPaleyWienerOne Ω f) : IsPaleyWienerOne Ω (c • f) := by
  refine ⟨hf.1.smul c, ?_⟩; rw [Real.fourier_const_smul]
  exact hf.2.mono fun ξ h1 hnot ↦ by rw [Pi.smul_apply, h1 hnot, smul_zero]

/-- `PW¹(Ω)` is closed under negation. -/
theorem IsPaleyWienerOne.neg {Ω : Set E} {f : E → ℂ}
    (hf : IsPaleyWienerOne Ω f) : IsPaleyWienerOne Ω (-f) := by
  simpa only [neg_one_smul] using hf.smul (-1 : ℂ)

/-- `PW¹(Ω)` is closed under subtraction. -/
theorem IsPaleyWienerOne.sub {Ω : Set E} {f g : E → ℂ}
    (hf : IsPaleyWienerOne Ω f) (hg : IsPaleyWienerOne Ω g) : IsPaleyWienerOne Ω (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

/-- `PW¹(Ω)` is monotone in `Ω`. -/
theorem IsPaleyWienerOne.mono {Ω₁ Ω₂ : Set E} (hΩ : Ω₁ ⊆ Ω₂) {f : E → ℂ}
    (hf : IsPaleyWienerOne Ω₁ f) : IsPaleyWienerOne Ω₂ f :=
  ⟨hf.1, hf.2.mono fun _ hξ hnot ↦ hξ fun hm ↦ hnot (hΩ hm)⟩

/-- `PW¹(Ω)` is invariant under `volume`-a.e. equality of functions. -/
theorem IsPaleyWienerOne.congr_ae {Ω : Set E} {f g : E → ℂ} (hfg : f =ᵐ[volume] g)
    (hf : IsPaleyWienerOne Ω f) : IsPaleyWienerOne Ω g := by
  refine ⟨hf.1.congr hfg, hf.2.mono fun ξ hξ hnot ↦ ?_⟩
  rw [Real.fourier_eq, integral_congr_ae (hfg.symm.mono fun _ hx ↦ by rw [hx]), ← Real.fourier_eq,
    hξ hnot]

theorem isPaleyWienerOne_congr_ae_iff {Ω : Set E} {f g : E → ℂ} (hfg : f =ᵐ[volume] g) :
    IsPaleyWienerOne Ω f ↔ IsPaleyWienerOne Ω g :=
  ⟨fun hf ↦ hf.congr_ae hfg, fun hg ↦ hg.congr_ae hfg.symm⟩

/-- `PW¹(Ω)` is invariant under `volume`-a.e. equality of frequency sets. -/
theorem IsPaleyWienerOne.congr_set {Ω₁ Ω₂ : Set E} (hΩ : Ω₁ =ᵐ[volume] Ω₂) {f : E → ℂ}
    (hf : IsPaleyWienerOne Ω₁ f) : IsPaleyWienerOne Ω₂ f :=
  ⟨hf.1, by filter_upwards [hf.2, hΩ] with ξ hξ hiff hnot2; exact hξ fun hm1 ↦ hnot2 (hiff.mp hm1)⟩

theorem isPaleyWienerOne_congr_set_iff {Ω₁ Ω₂ : Set E} (hΩ : Ω₁ =ᵐ[volume] Ω₂) {f : E → ℂ} :
    IsPaleyWienerOne Ω₁ f ↔ IsPaleyWienerOne Ω₂ f :=
  ⟨fun hf ↦ hf.congr_set hΩ, fun hf ↦ hf.congr_set hΩ.symm⟩

/-- Every `f ∈ PW¹(Ω)` on a Lebesgue-null frequency set `Ω` vanishes almost everywhere. -/
theorem IsPaleyWienerOne.ae_eq_zero_of_measure_zero {Ω : Set E} (hΩ : volume Ω = 0) {f : E → ℂ}
    (hf : IsPaleyWienerOne Ω f) : f =ᵐ[volume] 0 := by
  have hcompl : ∀ᵐ ξ ∂volume, ξ ∉ Ω := by
    rw [ae_iff]; convert hΩ using 2; ext ξ; exact Classical.not_not
  exact hf.1.ae_eq_zero_of_fourier_ae_eq_zero ((hf.2.and hcompl).mono fun _ ⟨h1, h2⟩ ↦ h1 h2)

@[simp] theorem isPaleyWienerOne_empty_iff {f : E → ℂ} :
    IsPaleyWienerOne (∅ : Set E) f ↔ f =ᵐ[volume] 0 :=
  ⟨fun hf ↦ hf.ae_eq_zero_of_measure_zero measure_empty,
    fun hf ↦ (isPaleyWienerOne_zero ∅).congr_ae hf.symm⟩

/-- An `L¹ ∩ L²` function in `PW¹(Ω)` projects to `PW(Ω) ⊆ L²(E, ℂ)`. -/
theorem IsPaleyWienerOne.isPaleyWienerOn_toLp {Ω : Set E} {f : E → ℂ}
    (hf : IsPaleyWienerOne Ω f) (hf₂ : MemLp f 2 volume) :
    Lp.IsPaleyWienerOn Ω (hf₂.toLp f) := by
  rw [Lp.isPaleyWienerOn_iff]
  filter_upwards [hf.1.coeFn_fourier_toLp hf₂, hf.2] with ξ h1 h2 hnot; exact h1.trans (h2 hnot)

/-- For any `Ω ⊆ E` (without convexity), `f ∈ PW¹(Ω)` implies `tsupport (𝓕 f) ⊆ closure Ω`. -/
theorem IsPaleyWienerOne.tsupport_fourier_subset_closure {Ω : Set E} {f : E → ℂ}
    (hf : IsPaleyWienerOne Ω f) : tsupport (𝓕 f) ⊆ closure Ω := by
  refine closure_minimal (fun ξ hξ ↦ ?_) isClosed_closure; by_contra hnotcl
  set V : Set E := (closure Ω)ᶜ ∩ Function.support (𝓕 f)
  have hV_open : IsOpen V :=
    (isOpen_compl_iff.mpr isClosed_closure).inter hf.1.continuous_fourier.isOpen_support
  have hV_null : volume V = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hf.2)
    exact fun η hη h ↦ hη.2 (h fun hm ↦ hη.1 (subset_closure hm))
  exact (hV_open.measure_pos volume ⟨ξ, hnotcl, hξ⟩).ne' hV_null

/-- Sufficient condition for `PW¹(Ω)` from `tsupport (𝓕 f) ⊆ Ω`. -/
theorem IsPaleyWienerOne.of_tsupport_fourier_subset {Ω : Set E} {f : E → ℂ}
    (hf : Integrable f volume) (hsupp : tsupport (𝓕 f) ⊆ Ω) : IsPaleyWienerOne Ω f :=
  ⟨hf, .of_forall fun _ hnot ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (hsupp hm)⟩

theorem isPaleyWienerOne_interior_iff_of_convex {Ω : Set E} (hΩ : Convex ℝ Ω) {f : E → ℂ} :
    IsPaleyWienerOne (interior Ω) f ↔ IsPaleyWienerOne Ω f :=
  isPaleyWienerOne_congr_set_iff (hΩ.interior_ae_eq volume)

theorem isPaleyWienerOne_closure_iff_of_convex {Ω : Set E} (hΩ : Convex ℝ Ω) {f : E → ℂ} :
    IsPaleyWienerOne (closure Ω) f ↔ IsPaleyWienerOne Ω f :=
  isPaleyWienerOne_congr_set_iff (hΩ.closure_ae_eq volume)

/-- **Topological-support characterization of `PW¹(Ω)` for convex `Ω`.** -/
theorem isPaleyWienerOne_iff_tsupport_subset_closure_of_convex {Ω : Set E} (hΩ : Convex ℝ Ω)
    {f : E → ℂ} :
    IsPaleyWienerOne Ω f ↔ Integrable f volume ∧ tsupport (𝓕 f) ⊆ closure Ω :=
  ⟨fun hf ↦ ⟨hf.1, hf.tsupport_fourier_subset_closure⟩,
    fun ⟨hf, hsupp⟩ ↦
      (isPaleyWienerOne_closure_iff_of_convex hΩ).mp (.of_tsupport_fourier_subset hf hsupp)⟩

/-- **Pointwise interior characterization of `PW¹(Ω)` for convex `Ω`.** -/
theorem isPaleyWienerOne_iff_forall_notMem_interior_of_convex {Ω : Set E} (hΩ : Convex ℝ Ω)
    {f : E → ℂ} :
    IsPaleyWienerOne Ω f ↔ Integrable f volume ∧ ∀ ξ, ξ ∉ interior Ω → 𝓕 f ξ = 0 := by
  refine ⟨fun hf ↦ ⟨hf.1, fun ξ hnotint ↦ ?_⟩,
    fun ⟨hf, hzero⟩ ↦ (isPaleyWienerOne_interior_iff_of_convex hΩ).mp ⟨hf, .of_forall hzero⟩⟩
  have hsub : Function.support (𝓕 f) ⊆ interior Ω := by
    rw [← hΩ.interior_closure_eq_interior]
    exact interior_maximal ((subset_tsupport (𝓕 f)).trans hf.tsupport_fourier_subset_closure)
      hf.1.continuous_fourier.isOpen_support
  exact Function.notMem_support.mp fun hm ↦ hnotint (hsub hm)

/-- **Young's `L¹` norm bound for complex convolution.** -/
theorem integral_norm_convolution_mul_le {f g : E → ℂ} (hf : Integrable f volume)
    (hg : Integrable g volume) :
    ∫ x, ‖(f ⋆[mul ℂ ℂ] g) x‖ ≤ (∫ x, ‖f x‖) * (∫ x, ‖g x‖) := by
  have hprod : Integrable (fun p : E × E ↦ ‖f p.2‖ * ‖g (p.1 - p.2)‖) (volume.prod volume) :=
    (hf.convolution_integrand (mul ℂ ℂ) hg).norm.congr (.of_forall fun _ ↦ by simp [mul_apply'])
  calc ∫ x, ‖(f ⋆[mul ℂ ℂ] g) x‖
      ≤ ∫ x, ∫ t, ‖f t‖ * ‖g (x - t)‖ :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hprod.integral_prod_left
          (.of_forall fun x ↦ by
            simpa [convolution_def, mul_apply'] using
              norm_integral_le_integral_norm (fun t ↦ f t * g (x - t)))
    _ = ∫ t, ∫ x, ‖f t‖ * ‖g (x - t)‖ := integral_integral_swap hprod
    _ = ∫ t, ‖f t‖ * ∫ y, ‖g y‖ := by
        congr 1 with t; rw [integral_const_mul, integral_sub_right_eq_self (fun y ↦ ‖g y‖) t]
    _ = (∫ x, ‖f x‖) * (∫ x, ‖g x‖) := integral_mul_const _ _

/-- **Convolution frequency localization:** `PW¹(Ω) ⋆ L¹(E) ⊆ PW¹(Ω ∩ tsupport (𝓕 g))`. -/
theorem IsPaleyWienerOne.convolution_inter_tsupport {Ω : Set E} {f g : E → ℂ}
    (hf : IsPaleyWienerOne Ω f) (hg : Integrable g volume) :
    IsPaleyWienerOne (Ω ∩ tsupport (𝓕 g)) (f ⋆[mul ℂ ℂ] g) := by
  refine ⟨hf.1.integrable_convolution (mul ℂ ℂ) hg, hf.2.mono fun ξ hξ hnot ↦ ?_⟩
  rw [Real.fourier_mul_convolution_eq hf.1 hg]
  by_cases hm : ξ ∈ Ω
  · rw [image_eq_zero_of_notMem_tsupport (fun hs ↦ hnot ⟨hm, hs⟩), mul_zero]
  · rw [hξ hm, zero_mul]

/-- Right convolution with an integrable function preserves `PW¹(Ω)`. -/
theorem IsPaleyWienerOne.convolution_right {Ω : Set E} {f g : E → ℂ}
    (hf : IsPaleyWienerOne Ω f) (hg : Integrable g volume) :
    IsPaleyWienerOne Ω (f ⋆[mul ℂ ℂ] g) :=
  (hf.convolution_inter_tsupport hg).mono inter_subset_left

/-- Left convolution with an integrable function preserves `PW¹(Ω)`. -/
theorem IsPaleyWienerOne.convolution_left {Ω : Set E} {f g : E → ℂ}
    (hf : Integrable f volume) (hg : IsPaleyWienerOne Ω g) :
    IsPaleyWienerOne Ω (f ⋆[mul ℂ ℂ] g) := by
  refine ⟨hf.integrable_convolution (mul ℂ ℂ) hg.1, hg.2.mono fun ξ hξ hnot ↦ ?_⟩
  rw [Real.fourier_mul_convolution_eq hf hg.1, hξ hnot, mul_zero]
end PaleyWienerOne

/-! ### 3. Affine Frequency Pushforward and Radial Frequency Dilation -/

section RadialDefs
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Radial frequency dilation toward `2 • z`**, preserving the `L¹` norm. -/
def radialFreqDilation (z : E) (r : ℝ) (f : E → ℂ) (y : E) : ℂ :=
  𝐞 ⟪y, (2 * (1 - r)) • z⟫ • |r ^ Module.finrank ℝ E| • f (r • y)

theorem radialFreqDilation_def (z : E) (r : ℝ) (f : E → ℂ) :
    radialFreqDilation z r f =
      fun y ↦ 𝐞 ⟪y, (2 * (1 - r)) • z⟫ • |r ^ Module.finrank ℝ E| • f (r • y) := by
  unfold radialFreqDilation; rfl

private def radialAffineEquiv (z : E) {r : ℝ} (hr : r ≠ 0) : E ≃ᵃ[ℝ] E where
  toEquiv :=
    { toFun := fun w ↦ r • w + (2 * (1 - r)) • z
      invFun := fun x ↦ r⁻¹ • (x - (2 * (1 - r)) • z)
      left_inv := fun w ↦ by dsimp only; rw [add_sub_cancel_right, inv_smul_smul₀ hr]
      right_inv := fun x ↦ by dsimp only; rw [smul_inv_smul₀ hr, sub_add_cancel] }
  linear := LinearEquiv.smulOfNeZero ℝ E r hr
  map_vadd' p v := by
    change r • (v + p) + (2 * (1 - r)) • z = r • v + (r • p + (2 * (1 - r)) • z)
    rw [smul_add, add_assoc]
end RadialDefs

section AffineDefs
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma adjoint_comp_symm (A : E ≃ₗ[ℝ] E) :
    (ContinuousLinearMap.adjoint A.toLinearMap.toContinuousLinearMap).comp
      (ContinuousLinearMap.adjoint A.symm.toLinearMap.toContinuousLinearMap) =
      ContinuousLinearMap.id ℝ E := by
  rw [← ContinuousLinearMap.adjoint_comp]
  have h : A.symm.toLinearMap.toContinuousLinearMap.comp A.toLinearMap.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ E := by ext v; exact A.symm_apply_apply v
  rw [h, ContinuousLinearMap.adjoint_id]

private def adjointLinearEquiv (A : E ≃ₗ[ℝ] E) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (ContinuousLinearMap.adjoint A.toLinearMap.toContinuousLinearMap)
    (ContinuousLinearMap.adjoint A.symm.toLinearMap.toContinuousLinearMap)
    (adjoint_comp_symm A) (adjoint_comp_symm A.symm)

private lemma det_adjointLinearEquiv (A : E ≃ₗ[ℝ] E) :
    (adjointLinearEquiv A).toLinearEquiv.toLinearMap.det = A.toLinearMap.det := by
  have heq : (adjointLinearEquiv A).toLinearEquiv.toLinearMap =
      LinearMap.adjoint A.toLinearMap := by ext; rfl
  let b := stdOrthonormalBasis ℝ E
  rw [heq, ← LinearMap.det_toMatrix b.toBasis, ← LinearMap.det_toMatrix b.toBasis,
    LinearMap.toMatrix_adjoint, Matrix.det_conjTranspose, star_trivial]

/-- **Affine frequency pushforward:** `∫ ‖affineFreqPush T f‖ = ∫ ‖f‖` and
`𝓕 (affineFreqPush T f) (T ξ) = 𝓕 f ξ` everywhere. -/
def affineFreqPush (T : E ≃ᵃ[ℝ] E) (f : E → ℂ) (x : E) : ℂ :=
  𝐞 ⟪x, T 0⟫ • |T.linear.toLinearMap.det| •
    f (ContinuousLinearMap.adjoint T.linear.toLinearMap.toContinuousLinearMap x)

theorem affineFreqPush_def (T : E ≃ᵃ[ℝ] E) (f : E → ℂ) :
    affineFreqPush T f = fun x ↦ 𝐞 ⟪x, T 0⟫ • |T.linear.toLinearMap.det| •
      f (ContinuousLinearMap.adjoint T.linear.toLinearMap.toContinuousLinearMap x) := by
  unfold affineFreqPush; rfl

private lemma affineFreqPush_radialAffineEquiv (z : E) {r : ℝ} (hr : r ≠ 0) (f : E → ℂ) :
    affineFreqPush (radialAffineEquiv z hr) f = radialFreqDilation z r f := by
  have hT0 : radialAffineEquiv z hr 0 = (2 * (1 - r)) • z := by
    change r • (0 : E) + (2 * (1 - r)) • z = _; rw [smul_zero, zero_add]
  have hTlin : (radialAffineEquiv z hr).linear.toLinearMap = r • LinearMap.id := by ext; rfl
  have hdet : (radialAffineEquiv z hr).linear.toLinearMap.det = r ^ Module.finrank ℝ E := by
    rw [hTlin, LinearMap.det_smul, LinearMap.det_id, mul_one]
  have hadj : ∀ y : E, ContinuousLinearMap.adjoint
      (radialAffineEquiv z hr).linear.toLinearMap.toContinuousLinearMap y = r • y := fun y ↦ by
    refine ext_inner_left ℝ fun u ↦ ?_; rw [ContinuousLinearMap.adjoint_inner_right]
    change inner ℝ ((radialAffineEquiv z hr).linear.toLinearMap u) y = inner ℝ u (r • y)
    rw [hTlin, LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_left,
      real_inner_smul_right]
  ext y; unfold affineFreqPush radialFreqDilation; rw [hT0, hdet, hadj y]
end AffineDefs

section AffineRadialLemmas
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_fourierChar_smul {c : E} {g : E → ℂ} (hg : Integrable g volume) :
    Integrable (fun x : E ↦ 𝐞 ⟪x, c⟫ • g x) volume := by
  rw [show (fun x : E ↦ 𝐞 ⟪x, c⟫ • g x) = fun x ↦ (𝐞 ⟪x, c⟫ : ℂ) * g x from
    funext fun _ ↦ Circle.smul_def _ _]
  exact hg.bdd_mul (c := 1)
    ((continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
      (Continuous.inner (E := E) continuous_id continuous_const))).aestronglyMeasurable)
    (.of_forall fun _ ↦ le_of_eq (Circle.norm_coe _))

@[simp] theorem integral_norm_affineFreqPush (T : E ≃ᵃ[ℝ] E) (f : E → ℂ) :
    ∫ x, ‖affineFreqPush T f x‖ = ∫ x, ‖f x‖ := by
  set B : E ≃L[ℝ] E := adjointLinearEquiv T.linear
  have hdet_ne : T.linear.toLinearMap.det ≠ 0 := T.linear.isUnit_det'.ne_zero
  have hnorm : ∀ x : E, ‖affineFreqPush T f x‖ = |T.linear.toLinearMap.det| * ‖f (B x)‖ :=
    fun x ↦ by
      unfold affineFreqPush; rw [Circle.norm_smul, norm_smul, Real.norm_eq_abs, abs_abs]; rfl
  simp_rw [hnorm, integral_const_mul]
  have hcov := integral_map_equiv (μ := (volume : Measure E)) B.toHomeomorph.toMeasurableEquiv
    (fun y : E ↦ ‖f y‖)
  simp only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph] at hcov
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure E)
    B.toLinearEquiv.isUnit_det'.ne_zero
  simp only [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv] at hmap
  rw [← hcov, hmap, det_adjointLinearEquiv, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, abs_inv, ← mul_assoc,
    mul_inv_cancel₀ (abs_ne_zero.mpr hdet_ne), one_mul]

@[simp] theorem integrable_affineFreqPush_iff (T : E ≃ᵃ[ℝ] E) {f : E → ℂ} :
    Integrable (affineFreqPush T f) volume ↔ Integrable f volume := by
  set B : E ≃L[ℝ] E := adjointLinearEquiv T.linear
  have hemb : MeasurableEmbedding B := B.toHomeomorph.measurableEmbedding
  have hBdet_ne : B.toLinearEquiv.toLinearMap.det ≠ 0 := B.toLinearEquiv.isUnit_det'.ne_zero
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure E) hBdet_ne
  simp only [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv] at hmap
  have hc_pos : 0 < |(B.toLinearEquiv.toLinearMap.det)⁻¹| := abs_pos.mpr (inv_ne_zero hBdet_ne)
  have hcomp_iff : Integrable (f ∘ B) volume ↔ Integrable f volume := by
    rw [← hemb.integrable_map_iff, hmap]
    exact integrable_smul_measure (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top
  set d : ℝ := |T.linear.toLinearMap.det|
  have hd_ne : (d : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr T.linear.isUnit_det'.ne_zero)
  refine ⟨fun h ↦ ?_, fun hf ↦ ?_⟩
  · have h1 := integrable_fourierChar_smul (c := -T 0) h
    have h2 : (fun x : E ↦ 𝐞 ⟪x, -T 0⟫ • affineFreqPush T f x) = (d : ℂ) • (f ∘ B) := by
      ext x; simp only [affineFreqPush, inner_neg_right, smul_smul, ← AddChar.map_add_eq_mul,
        neg_add_cancel, AddChar.map_zero_eq_one, one_smul, Pi.smul_apply, Function.comp_apply,
        Complex.real_smul]; rfl
    rw [h2, integrable_smul_iff hd_ne] at h1; exact hcomp_iff.mp h1
  · have h1 : Integrable ((d : ℂ) • (f ∘ B)) volume := (hcomp_iff.mpr hf).smul (d : ℂ)
    have h2 : affineFreqPush T f = fun x : E ↦ 𝐞 ⟪x, T 0⟫ • ((d : ℂ) • (f ∘ B)) x := by
      ext x; simp only [affineFreqPush, Pi.smul_apply, Function.comp_apply, Complex.real_smul]; rfl
    exact h2 ▸ integrable_fourierChar_smul h1

/-- `affineFreqPush T` preserves Lebesgue integrability. -/
theorem Integrable.affineFreqPush (T : E ≃ᵃ[ℝ] E) {f : E → ℂ} (hf : Integrable f volume) :
    Integrable (MeasureTheory.affineFreqPush T f) volume :=
  (integrable_affineFreqPush_iff T).mpr hf

theorem fourier_affineFreqPush_apply (T : E ≃ᵃ[ℝ] E) (f : E → ℂ) (η : E) :
    𝓕 (affineFreqPush T f) η = 𝓕 f (T.symm η) := by
  set B : E ≃L[ℝ] E := adjointLinearEquiv T.linear
  set d : ℝ := |T.linear.toLinearMap.det|
  have hd_ne : d ≠ 0 := abs_ne_zero.mpr T.linear.isUnit_det'.ne_zero
  have hBsymm_adj : ContinuousLinearMap.adjoint (B.symm : E →L[ℝ] E) =
      T.symm.linear.toLinearMap.toContinuousLinearMap := ContinuousLinearMap.adjoint_adjoint _
  have hTsymm : T.symm.linear (η - T 0) = T.symm η := by
    simpa [vsub_eq_sub] using T.symm.toAffineMap.linear_apply_vsub η (T 0)
  have hrew : affineFreqPush T f = fun x : E ↦ 𝐞 ⟪x, T 0⟫ • ((d : ℂ) • (f ∘ B)) x := by
    ext x; simp only [affineFreqPush, Pi.smul_apply, Function.comp_apply, Complex.real_smul]; rfl
  rw [hrew, TauCeti.fourier_fourierChar_smul, Real.fourier_const_smul, Pi.smul_apply,
    B.fourier_comp, det_adjointLinearEquiv, hBsymm_adj]
  change (d : ℂ) • d⁻¹ • 𝓕 f (T.symm.linear (η - T 0)) = _
  rw [Complex.coe_smul, smul_smul, mul_inv_cancel₀ hd_ne, one_smul, hTsymm]

@[simp] theorem fourier_affineFreqPush_apply_image (T : E ≃ᵃ[ℝ] E) (f : E → ℂ) (ξ : E) :
    𝓕 (affineFreqPush T f) (T ξ) = 𝓕 f ξ := by
  rw [fourier_affineFreqPush_apply, T.symm_apply_apply]

private lemma quasiMeasurePreserving_affineEquiv (T : E ≃ᵃ[ℝ] E) :
    QuasiMeasurePreserving T volume volume := by
  have hdecomp : (T : E → E) = (fun y : E ↦ y + T 0) ∘ T.linear.toLinearMap := by
    ext x
    exact eq_add_of_sub_eq (by simpa [vsub_eq_sub] using (T.toAffineMap.linear_apply_vsub x 0).symm)
  rw [hdecomp]; refine (measurePreserving_add_right volume (T 0)).quasiMeasurePreserving.comp
    ⟨T.linear.toLinearMap.continuous_of_finiteDimensional.measurable.aemeasurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume T.linear.isUnit_det'.ne_zero]
  exact Measure.AbsolutelyContinuous.rfl.smul_left _

/-- `affineFreqPush T` maps `PW¹(Ω)` onto `PW¹(T '' Ω)`. -/
theorem IsPaleyWienerOne.affineFreqPush (T : E ≃ᵃ[ℝ] E) {Ω : Set E} {f : E → ℂ}
    (hf : IsPaleyWienerOne Ω f) : IsPaleyWienerOne (T '' Ω) (MeasureTheory.affineFreqPush T f) := by
  refine ⟨hf.1.affineFreqPush T, ?_⟩
  filter_upwards [(quasiMeasurePreserving_affineEquiv T.symm).ae hf.2] with η hη hnot
  rw [fourier_affineFreqPush_apply]; exact hη fun hm ↦ hnot ⟨T.symm η, hm, T.apply_symm_apply η⟩

@[simp] theorem isPaleyWienerOne_affineFreqPush_iff (T : E ≃ᵃ[ℝ] E) {Ω : Set E} {f : E → ℂ} :
    IsPaleyWienerOne (T '' Ω) (affineFreqPush T f) ↔ IsPaleyWienerOne Ω f := by
  refine ⟨fun h ↦ ⟨(integrable_affineFreqPush_iff T).mp h.1, ?_⟩, fun hf ↦ hf.affineFreqPush T⟩
  filter_upwards [(quasiMeasurePreserving_affineEquiv T).ae h.2] with ξ hξ hnot
  rw [← fourier_affineFreqPush_apply_image T f ξ]
  exact hξ fun ⟨w, hw, heq⟩ ↦ hnot (T.injective heq ▸ hw)

/-- `radialFreqDilation z r` preserves the `L¹` norm for `r ≠ 0`. -/
theorem integral_norm_radialFreqDilation (z : E) {r : ℝ} (hr : r ≠ 0) (f : E → ℂ) :
    ∫ y, ‖radialFreqDilation z r f y‖ = ∫ y, ‖f y‖ := by
  rw [← affineFreqPush_radialAffineEquiv z hr f, integral_norm_affineFreqPush]

theorem integrable_radialFreqDilation_iff {z : E} {r : ℝ} (hr : r ≠ 0) {f : E → ℂ} :
    Integrable (radialFreqDilation z r f) volume ↔ Integrable f volume := by
  rw [← affineFreqPush_radialAffineEquiv z hr f, integrable_affineFreqPush_iff]

/-- `radialFreqDilation z r` preserves integrability for `r ≠ 0`. -/
theorem Integrable.radialFreqDilation (z : E) {r : ℝ} (hr : r ≠ 0) {f : E → ℂ}
    (hf : Integrable f volume) : Integrable (MeasureTheory.radialFreqDilation z r f) volume :=
  (integrable_radialFreqDilation_iff hr).mpr hf

theorem fourier_radialFreqDilation_apply (z : E) {r : ℝ} (hr : r ≠ 0) (f : E → ℂ) (x : E) :
    𝓕 (radialFreqDilation z r f) x = 𝓕 f (r⁻¹ • (x - (2 * (1 - r)) • z)) := by
  rw [← affineFreqPush_radialAffineEquiv z hr f, fourier_affineFreqPush_apply]; rfl

/-- For `r ∈ (0, 1)` and `f ∈ PW¹(2 • Ω)`, `radialFreqDilation z r f` lies in
`PW¹(2 • (r • Ω + (1 - r) • {z}))`. -/
theorem IsPaleyWienerOne.radialFreqDilation (z : E) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {Ω : Set E}
    {f : E → ℂ} (hf : IsPaleyWienerOne ((2 : ℝ) • Ω) f) :
    IsPaleyWienerOne ((2 : ℝ) • (r • Ω + (1 - r) • ({z} : Set E)))
      (MeasureTheory.radialFreqDilation z r f) := by
  have hr0 : r ≠ 0 := hr.1.ne'; rw [← affineFreqPush_radialAffineEquiv z hr0 f]
  refine (hf.affineFreqPush (radialAffineEquiv z hr0)).mono ?_
  rintro _ ⟨u, ⟨w, hw, rfl⟩, rfl⟩
  refine ⟨r • w + (1 - r) • z, add_mem_add (smul_mem_smul_set hw) (smul_mem_smul_set rfl), ?_⟩
  change (2 : ℝ) • (r • w + (1 - r) • z) = r • (2 : ℝ) • w + (2 * (1 - r)) • z
  rw [smul_add, smul_comm r (2 : ℝ) w, mul_smul (2 : ℝ) (1 - r) z]

/-- When `Ω` is convex and `z ∈ Ω`, `radialFreqDilation z r f` remains in `PW¹(2 • Ω)`. -/
theorem IsPaleyWienerOne.radialFreqDilation_self {Ω : Set E} (hΩ : Convex ℝ Ω) {z : E}
    (hz : z ∈ Ω) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {f : E → ℂ}
    (hf : IsPaleyWienerOne ((2 : ℝ) • Ω) f) :
    IsPaleyWienerOne ((2 : ℝ) • Ω) (MeasureTheory.radialFreqDilation z r f) := by
  refine (hf.radialFreqDilation z hr).mono (smul_set_mono ?_)
  rintro _ ⟨_, ⟨w, hw, rfl⟩, _, ⟨u, hu, rfl⟩, rfl⟩; rw [mem_singleton_iff.mp hu]
  exact hΩ hw hz hr.1.le (sub_nonneg.mpr hr.2.le) (add_sub_cancel _ _)

/-- **Pointwise left-limit convergence:** `𝓕 (radialFreqDilation z r f) x → 𝓕 f x` as `r → 1⁻`. -/
theorem tendsto_fourier_radialFreqDilation {z : E} {f : E → ℂ} (hf : Integrable f volume)
    (x : E) :
    Tendsto (fun r : ℝ ↦ 𝓕 (radialFreqDilation z r f) x) (𝓝[<] 1) (𝓝 (𝓕 f x)) := by
  have harg : ContinuousAt (fun r : ℝ ↦ r⁻¹ • (x - (2 * (1 - r)) • z)) 1 :=
    ContinuousAt.smul (continuousAt_inv₀ one_ne_zero) (by fun_prop)
  have hval : 𝓕 f ((1 : ℝ)⁻¹ • (x - (2 * (1 - (1 : ℝ))) • z)) = 𝓕 f x := by simp
  have hlim : Tendsto (fun r : ℝ ↦ 𝓕 f (r⁻¹ • (x - (2 * (1 - r)) • z))) (𝓝[<] 1) (𝓝 (𝓕 f x)) :=
    hval ▸ tendsto_nhdsWithin_of_tendsto_nhds
      ((hf.continuous_fourier.continuousAt.comp harg).tendsto)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact (fourier_radialFreqDilation_apply z hr.1.ne' f x).symm
end AffineRadialLemmas

/-! ### 4. Partial Fourier Transforms, Slice Inheritance, and Tensor Products on `E₁ × E₂` -/

section ProductDefs

/-- **Tensor product `(f₁ ⊗ f₂) (x₁, x₂) = f₁ x₁ * f₂ x₂`** on `WithLp 2 (E₁ × E₂)`. -/
def fourierTensorProd {E₁ E₂ : Type*} (f₁ : E₁ → ℂ) (f₂ : E₂ → ℂ) (x : WithLp 2 (E₁ × E₂)) : ℂ :=
  f₁ x.ofLp.1 * f₂ x.ofLp.2

theorem fourierTensorProd_def {E₁ E₂ : Type*} (f₁ : E₁ → ℂ) (f₂ : E₂ → ℂ) :
    fourierTensorProd f₁ f₂ = fun x : WithLp 2 (E₁ × E₂) ↦ f₁ x.ofLp.1 * f₂ x.ofLp.2 := by
  unfold fourierTensorProd; rfl

@[simp] theorem fourierTensorProd_apply {E₁ E₂ : Type*} (f₁ : E₁ → ℂ) (f₂ : E₂ → ℂ)
    (x : WithLp 2 (E₁ × E₂)) : fourierTensorProd f₁ f₂ x = f₁ x.ofLp.1 * f₂ x.ofLp.2 := by
  unfold fourierTensorProd; rfl

/-- Evaluation of `fourierTensorProd` on `WithLp.toLp 2 (x₁, x₂)`. -/
theorem fourierTensorProd_toLp {E₁ E₂ : Type*} (f₁ : E₁ → ℂ) (f₂ : E₂ → ℂ) (x₁ : E₁) (x₂ : E₂) :
    fourierTensorProd f₁ f₂ (WithLp.toLp 2 (x₁, x₂)) = f₁ x₁ * f₂ x₂ := by
  unfold fourierTensorProd; rfl

/-- **Partial Fourier transform in the first variable** on `WithLp 2 (E₁ × E₂)`. -/
def partialFourierLeft {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
    (f : WithLp 2 (E₁ × E₂) → ℂ) (ξ₁ : E₁) (x₂ : E₂) : ℂ :=
  𝓕 (fun x₁ ↦ f (WithLp.toLp 2 (x₁, x₂))) ξ₁

/-- **Partial Fourier transform in the second variable** on `WithLp 2 (E₁ × E₂)`. -/
def partialFourierRight {E₁ E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    (f : WithLp 2 (E₁ × E₂) → ℂ) (x₁ : E₁) (ξ₂ : E₂) : ℂ :=
  𝓕 (fun x₂ ↦ f (WithLp.toLp 2 (x₁, x₂))) ξ₂

theorem partialFourierLeft_def {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
    (f : WithLp 2 (E₁ × E₂) → ℂ) (ξ₁ : E₁) (x₂ : E₂) :
    partialFourierLeft f ξ₁ x₂ = 𝓕 (fun x₁ ↦ f (WithLp.toLp 2 (x₁, x₂))) ξ₁ := by
  unfold partialFourierLeft; rfl

theorem partialFourierRight_def {E₁ E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    (f : WithLp 2 (E₁ × E₂) → ℂ) (x₁ : E₁) (ξ₂ : E₂) :
    partialFourierRight f x₁ ξ₂ = 𝓕 (fun x₂ ↦ f (WithLp.toLp 2 (x₁, x₂))) ξ₂ := by
  unfold partialFourierRight; rfl

private def swapProdLp {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] :
    WithLp 2 (E₂ × E₁) ≃ₗᵢ[ℝ] WithLp 2 (E₁ × E₂) where
  toFun p := WithLp.toLp 2 p.ofLp.swap
  invFun q := WithLp.toLp 2 q.ofLp.swap
  map_add' _ _ := WithLp.ofLp_injective 2 (Prod.ext rfl rfl)
  map_smul' _ _ := WithLp.ofLp_injective 2 (Prod.ext rfl rfl)
  left_inv p := by cases p; rfl
  right_inv q := by cases q; rfl
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    exact add_comm _ _
end ProductDefs

section ProductLemmas
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂]

private lemma integrable_comp_toLp_iff {F : Type*} [NormedAddCommGroup F]
    {g : WithLp 2 (E₁ × E₂) → F} :
    Integrable (fun p : E₁ × E₂ ↦ g (WithLp.toLp 2 p)) (volume.prod volume) ↔
      Integrable g volume :=
  (WithLp.volume_preserving_toLp E₁ E₂).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (E₁ × E₂)).measurableEmbedding

private lemma integral_comp_toLp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : WithLp 2 (E₁ × E₂) → F) :
    ∫ p : E₁ × E₂, g (WithLp.toLp 2 p) ∂volume.prod volume = ∫ x, g x :=
  (WithLp.volume_preserving_toLp E₁ E₂).integral_comp
    (MeasurableEquiv.toLp 2 (E₁ × E₂)).measurableEmbedding g

private lemma fourier_comp_swapProdLp (f : WithLp 2 (E₁ × E₂) → ℂ) (q : WithLp 2 (E₂ × E₁)) :
    𝓕 (f ∘ (swapProdLp (E₁ := E₁) (E₂ := E₂))) q = 𝓕 f (swapProdLp q) := by
  set S : WithLp 2 (E₂ × E₁) ≃ₗᵢ[ℝ] WithLp 2 (E₁ × E₂) := swapProdLp
  rw [Real.fourier_eq, Real.fourier_eq,
    ← S.measurePreserving.integral_comp S.toHomeomorph.measurableEmbedding
      (fun x : WithLp 2 (E₁ × E₂) ↦ 𝐞 (-inner ℝ x (S q)) • f x)]
  exact integral_congr_ae (.of_forall fun p ↦ by
    dsimp only [Function.comp_apply]; rw [S.inner_map_map])

private lemma integrable_fourierChar_mul_prod {g : E₁ × E₂ → ℂ}
    (hg : Integrable g (volume.prod volume)) (φ : E₁ × E₂ → ℝ) (hφ : Continuous φ) :
    Integrable (fun p : E₁ × E₂ ↦ 𝐞 (φ p) • g p) (volume.prod volume) := by
  rw [show (fun p : E₁ × E₂ ↦ 𝐞 (φ p) • g p) = fun p ↦ (𝐞 (φ p) : ℂ) * g p from
    funext fun _ ↦ Circle.smul_def _ _]
  exact hg.bdd_mul (c := 1)
    ((continuous_subtypeVal.comp (Real.continuous_fourierChar.comp hφ)).aestronglyMeasurable)
    (.of_forall fun _ ↦ le_of_eq (Circle.norm_coe _))

/-- `partialFourierLeft f ξ₁` is integrable whenever `f` is integrable on `E₁ × E₂`. -/
theorem Integrable.partialFourierLeft {f : WithLp 2 (E₁ × E₂) → ℂ} (hf : Integrable f volume)
    (ξ₁ : E₁) : Integrable (MeasureTheory.partialFourierLeft f ξ₁) volume := by
  have hmod := integrable_fourierChar_mul_prod (integrable_comp_toLp_iff.mpr hf)
    (fun p : E₁ × E₂ ↦ -inner ℝ p.1 ξ₁)
    (continuous_neg.comp (Continuous.inner (E := E₁) continuous_fst continuous_const))
  change Integrable (fun x₂ ↦ 𝓕 (fun x₁ ↦ f (WithLp.toLp 2 (x₁, x₂))) ξ₁) volume
  simp_rw [Real.fourier_eq]; exact hmod.integral_prod_right

/-- `x₁ ↦ partialFourierRight f x₁ ξ₂` is integrable whenever `f` is integrable on `E₁ × E₂`. -/
theorem Integrable.partialFourierRight {f : WithLp 2 (E₁ × E₂) → ℂ} (hf : Integrable f volume)
    (ξ₂ : E₂) : Integrable (fun x₁ ↦ MeasureTheory.partialFourierRight f x₁ ξ₂) volume := by
  set S : WithLp 2 (E₂ × E₁) ≃ₗᵢ[ℝ] WithLp 2 (E₁ × E₂) := swapProdLp
  have hfS := (S.measurePreserving.integrable_comp_emb S.toHomeomorph.measurableEmbedding).mpr hf
  have heq : (fun x₁ ↦ MeasureTheory.partialFourierRight f x₁ ξ₂) =
      MeasureTheory.partialFourierLeft (f ∘ S) ξ₂ := by
    ext x₁; unfold MeasureTheory.partialFourierRight MeasureTheory.partialFourierLeft; rfl
  exact heq ▸ hfS.partialFourierLeft ξ₂

/-- `L¹` norm contraction of `partialFourierLeft`. -/
theorem integral_norm_partialFourierLeft_le {f : WithLp 2 (E₁ × E₂) → ℂ}
    (hf : Integrable f volume) (ξ₁ : E₁) :
    ∫ x₂, ‖partialFourierLeft f ξ₁ x₂‖ ≤ ∫ x, ‖f x‖ := by
  have hf₀ := (integrable_comp_toLp_iff.mpr hf).norm
  rw [← integral_comp_toLp (fun x ↦ ‖f x‖), integral_prod_symm _ hf₀]
  refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hf₀.integral_prod_right
    (.of_forall fun x₂ ↦ ?_)
  simpa only [partialFourierLeft, Real.fourier_eq, Circle.norm_smul] using
    norm_integral_le_integral_norm (fun x₁ ↦ 𝐞 (-inner ℝ x₁ ξ₁) • f (WithLp.toLp 2 (x₁, x₂)))

/-- `L¹` norm contraction of `partialFourierRight`. -/
theorem integral_norm_partialFourierRight_le {f : WithLp 2 (E₁ × E₂) → ℂ}
    (hf : Integrable f volume) (ξ₂ : E₂) :
    ∫ x₁, ‖partialFourierRight f x₁ ξ₂‖ ≤ ∫ x, ‖f x‖ := by
  set S : WithLp 2 (E₂ × E₁) ≃ₗᵢ[ℝ] WithLp 2 (E₁ × E₂) := swapProdLp
  have hfS := (S.measurePreserving.integrable_comp_emb S.toHomeomorph.measurableEmbedding).mpr hf
  have hnorm := S.measurePreserving.integral_comp S.toHomeomorph.measurableEmbedding (fun x ↦ ‖f x‖)
  have heq : (fun x₁ ↦ ‖partialFourierRight f x₁ ξ₂‖) =
      fun x₁ ↦ ‖partialFourierLeft (f ∘ S) ξ₂ x₁‖ := by
    ext x₁; unfold partialFourierRight partialFourierLeft; rfl
  simp_rw [heq]; exact (integral_norm_partialFourierLeft_le hfS ξ₂).trans_eq hnorm

/-- **Fubini iterated Fourier transform (left then right).** -/
theorem fourier_eq_fourier_partialFourierLeft {f : WithLp 2 (E₁ × E₂) → ℂ}
    (hf : Integrable f volume) (ξ₁ : E₁) (ξ₂ : E₂) :
    𝓕 f (WithLp.toLp 2 (ξ₁, ξ₂)) = 𝓕 (partialFourierLeft f ξ₁) ξ₂ := by
  have hmod := integrable_fourierChar_mul_prod (integrable_comp_toLp_iff.mpr hf)
    (fun p : E₁ × E₂ ↦ -inner ℝ (WithLp.toLp 2 p) (WithLp.toLp 2 (ξ₁, ξ₂)))
    (continuous_neg.comp (Continuous.inner (E := WithLp 2 (E₁ × E₂))
      (WithLp.prod_continuous_toLp 2 E₁ E₂) continuous_const))
  rw [Real.fourier_eq, ← integral_comp_toLp, integral_prod_symm _ hmod, Real.fourier_eq]
  congr 1 with x₂
  have hc : 𝐞 (-inner ℝ x₂ ξ₂) • partialFourierLeft f ξ₁ x₂ =
      (𝐞 (-inner ℝ x₂ ξ₂) : ℂ) * partialFourierLeft f ξ₁ x₂ := Circle.smul_def _ _
  rw [hc, partialFourierLeft_def, Real.fourier_eq, ← integral_const_mul]; congr 1 with x₁
  rw [WithLp.prod_inner_apply]; dsimp only [WithLp.ofLp_toLp]
  rw [neg_add, add_comm, AddChar.map_add_eq_mul, mul_smul]; exact Circle.smul_def _ _

/-- **Fubini iterated Fourier transform (right then left).** -/
theorem fourier_eq_fourier_partialFourierRight {f : WithLp 2 (E₁ × E₂) → ℂ}
    (hf : Integrable f volume) (ξ₁ : E₁) (ξ₂ : E₂) :
    𝓕 f (WithLp.toLp 2 (ξ₁, ξ₂)) = 𝓕 (fun x₁ ↦ partialFourierRight f x₁ ξ₂) ξ₁ := by
  set S : WithLp 2 (E₂ × E₁) ≃ₗᵢ[ℝ] WithLp 2 (E₁ × E₂) := swapProdLp
  have hfS := (S.measurePreserving.integrable_comp_emb S.toHomeomorph.measurableEmbedding).mpr hf
  have heq : (fun x₁ ↦ partialFourierRight f x₁ ξ₂) = partialFourierLeft (f ∘ S) ξ₂ := by
    ext x₁; unfold partialFourierRight partialFourierLeft; rfl
  rw [heq, ← fourier_eq_fourier_partialFourierLeft hfS ξ₂ ξ₁, fourier_comp_swapProdLp]; rfl

private lemma isPaleyWienerOne_comp_swapProdLp {Ω₁ : Set E₁} {Ω₂ : Set E₂}
    {f : WithLp 2 (E₁ × E₂) → ℂ} (hf : IsPaleyWienerOne (WithLp.ofLp ⁻¹' (Ω₁ ×ˢ Ω₂)) f) :
    IsPaleyWienerOne (WithLp.ofLp ⁻¹' (Ω₂ ×ˢ Ω₁))
      (f ∘ (swapProdLp (E₁ := E₁) (E₂ := E₂))) := by
  set S : WithLp 2 (E₂ × E₁) ≃ₗᵢ[ℝ] WithLp 2 (E₁ × E₂) := swapProdLp
  refine ⟨(S.measurePreserving.integrable_comp_emb S.toHomeomorph.measurableEmbedding).mpr hf.1, ?_⟩
  filter_upwards [S.measurePreserving.quasiMeasurePreserving.ae hf.2] with q hq hnot
  rw [fourier_comp_swapProdLp]; exact hq fun hm ↦ hnot ⟨hm.2, hm.1⟩

/-- Partial Fourier slice inheritance (first variable transformed). -/
theorem IsPaleyWienerOne.partialFourierLeft {Ω₁ : Set E₁} {Ω₂ : Set E₂}
    {f : WithLp 2 (E₁ × E₂) → ℂ} (hf : IsPaleyWienerOne (WithLp.ofLp ⁻¹' (Ω₁ ×ˢ Ω₂)) f) :
    ∀ᵐ ξ₁ ∂volume, IsPaleyWienerOne Ω₂ (MeasureTheory.partialFourierLeft f ξ₁) := by
  filter_upwards [Measure.ae_ae_of_ae_prod
    ((WithLp.volume_preserving_toLp E₁ E₂).quasiMeasurePreserving.ae hf.2)] with ξ₁ hξ₁
  refine ⟨hf.1.partialFourierLeft ξ₁, hξ₁.mono fun ξ₂ hξ₂ hnot₂ ↦ ?_⟩
  rw [← fourier_eq_fourier_partialFourierLeft hf.1 ξ₁ ξ₂]; exact hξ₂ fun hm ↦ hnot₂ hm.2

/-- Partial Fourier slice inheritance (second variable transformed). -/
theorem IsPaleyWienerOne.partialFourierRight {Ω₁ : Set E₁} {Ω₂ : Set E₂}
    {f : WithLp 2 (E₁ × E₂) → ℂ} (hf : IsPaleyWienerOne (WithLp.ofLp ⁻¹' (Ω₁ ×ˢ Ω₂)) f) :
    ∀ᵐ ξ₂ ∂volume, IsPaleyWienerOne Ω₁ (fun x₁ ↦ MeasureTheory.partialFourierRight f x₁ ξ₂) := by
  have heq : ∀ ξ₂ : E₂, (fun x₁ ↦ MeasureTheory.partialFourierRight f x₁ ξ₂) =
      MeasureTheory.partialFourierLeft (f ∘ (swapProdLp (E₁ := E₁) (E₂ := E₂))) ξ₂ := fun _ ↦ by
    ext x₁; unfold MeasureTheory.partialFourierRight MeasureTheory.partialFourierLeft; rfl
  simp_rw [heq]; exact (isPaleyWienerOne_comp_swapProdLp hf).partialFourierLeft

/-- **Spatial slice `PW¹` inheritance (first variable).** -/
theorem IsPaleyWienerOne.slice_left {Ω₁ : Set E₁} {Ω₂ : Set E₂}
    {f : WithLp 2 (E₁ × E₂) → ℂ} (hf : IsPaleyWienerOne (WithLp.ofLp ⁻¹' (Ω₁ ×ˢ Ω₂)) f) :
    ∀ᵐ x₂ ∂volume, IsPaleyWienerOne Ω₁ (fun x₁ ↦ f (WithLp.toLp 2 (x₁, x₂))) := by
  set U₁ : Set E₁ := Prod.fst '' {p : E₁ × E₂ | 𝓕 f (WithLp.toLp 2 p) ≠ 0}
  have hU₁_open : IsOpen U₁ := isOpenMap_fst _
    (hf.1.continuous_fourier.comp (WithLp.prod_continuous_toLp 2 E₁ E₂)).isOpen_support
  have hU₁_diff_null : volume (U₁ \ Ω₁) = 0 := by
    set B := TopologicalSpace.countableBasis E₂
    have hcover : U₁ \ Ω₁ ⊆
        ⋃ b ∈ B, {ξ₁ : E₁ | ξ₁ ∉ Ω₁ ∧ ∀ η₂ ∈ b, 𝓕 f (WithLp.toLp 2 (ξ₁, η₂)) ≠ 0} := by
      rintro ξ₁ ⟨⟨⟨ξ₁', ξ₂⟩, hne, rfl⟩, hnot₁⟩
      obtain ⟨b, hbB, _, hsub⟩ := (TopologicalSpace.isBasis_countableBasis E₂).mem_nhds_iff.mp
        (((hf.1.continuous_fourier.comp ((WithLp.prod_continuous_toLp 2 E₁ E₂).comp
          (Continuous.prodMk_right ξ₁'))).isOpen_support).mem_nhds hne)
      exact mem_biUnion hbB ⟨hnot₁, fun η₂ hη₂ ↦ hsub hη₂⟩
    have hae_swap := Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := (volume : Measure E₂))
        (ν := (volume : Measure E₁))).quasiMeasurePreserving.ae
          ((WithLp.volume_preserving_toLp E₁ E₂).quasiMeasurePreserving.ae hf.2))
    refine measure_mono_null hcover
      ((measure_biUnion_null_iff (TopologicalSpace.countable_countableBasis E₂)).mpr fun b hbB ↦ ?_)
    have hb_pos : 0 < volume b :=
      (TopologicalSpace.isOpen_of_mem_countableBasis hbB).measure_pos volume
        (TopologicalSpace.nonempty_of_mem_countableBasis hbB)
    obtain ⟨η₂, hη₂b, hη₂not⟩ := not_subset.mp (fun hsub : b ⊆ {η₂ : E₂ | ¬ ∀ᵐ ξ₁ ∂volume,
        (ξ₁, η₂) ∉ Ω₁ ×ˢ Ω₂ → 𝓕 f (WithLp.toLp 2 (ξ₁, η₂)) = 0} ↦
      hb_pos.ne' (measure_mono_null hsub (ae_iff.mp hae_swap)))
    refine measure_mono_null ?_ (ae_iff.mp (Classical.not_not.mp hη₂not))
    exact fun ξ₁ hξ₁ h ↦ hξ₁.2 η₂ hη₂b (h fun hm ↦ hξ₁.1 hm.1)
  have hvanish_U₁ : ∀ ξ₁ : E₁, ξ₁ ∉ U₁ → MeasureTheory.partialFourierLeft f ξ₁ =ᵐ[volume] 0 :=
    fun ξ₁ hnotU ↦ (hf.1.partialFourierLeft ξ₁).ae_eq_zero_of_fourier_ae_eq_zero
      (EventuallyEq.of_eq <| funext fun ξ₂ ↦ by
        rw [Pi.zero_apply, ← fourier_eq_fourier_partialFourierLeft hf.1 ξ₁ ξ₂]
        exact Classical.not_not.mp fun hne ↦ hnotU ⟨(ξ₁, ξ₂), hne, rfl⟩)
  set f_m : WithLp 2 (E₁ × E₂) → ℂ := hf.1.1.mk f
  have hf₀ := integrable_comp_toLp_iff.mpr hf.1
  have hslice_eq : ∀ᵐ x₂ ∂volume, (fun x₁ ↦ f (WithLp.toLp 2 (x₁, x₂))) =ᵐ[volume]
      (fun x₁ ↦ f_m (WithLp.toLp 2 (x₁, x₂))) :=
    Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := (volume : Measure E₂))
      (ν := (volume : Measure E₁))).quasiMeasurePreserving.ae
        ((WithLp.volume_preserving_toLp E₁ E₂).quasiMeasurePreserving.ae hf.1.1.ae_eq_mk))
  have hsm_pf : StronglyMeasurable
      (fun p : E₁ × E₂ ↦ MeasureTheory.partialFourierLeft f_m p.1 p.2) := by
    have hcont_char : Continuous (fun q : (E₁ × E₂) × E₁ ↦ (𝐞 (-inner ℝ q.2 q.1.1) : ℂ)) :=
      continuous_subtypeVal.comp (Real.continuous_fourierChar.comp (continuous_neg.comp
        (Continuous.inner (E := E₁) continuous_snd (continuous_fst.comp continuous_fst))))
    simp_rw [MeasureTheory.partialFourierLeft, Real.fourier_eq, Circle.smul_def]
    exact (hcont_char.stronglyMeasurable.mul (hf.1.1.stronglyMeasurable_mk.comp_measurable
      ((WithLp.prod_continuous_toLp 2 E₁ E₂).measurable.comp
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))).integral_prod_right'
  have hm_set : MeasurableSet {p : E₁ × E₂ |
      p.1 ∉ U₁ → MeasureTheory.partialFourierLeft f_m p.1 p.2 = 0} := by
    rw [show {p : E₁ × E₂ | p.1 ∉ U₁ → MeasureTheory.partialFourierLeft f_m p.1 p.2 = 0} =
      {p : E₁ × E₂ | p.1 ∈ U₁} ∪ {p : E₁ × E₂ | MeasureTheory.partialFourierLeft f_m p.1 p.2 = 0}
        by ext p; simp [imp_iff_not_or, Classical.not_not]]
    exact (measurable_fst hU₁_open.measurableSet).union
      (hsm_pf.measurableSet_eq_fun stronglyMeasurable_const)
  have hae_ξ_x : ∀ᵐ ξ₁ ∂volume, ∀ᵐ x₂ ∂volume,
      ξ₁ ∉ U₁ → MeasureTheory.partialFourierLeft f_m ξ₁ x₂ = 0 := .of_forall fun ξ₁ ↦ by
    by_cases hξ₁ : ξ₁ ∈ U₁
    · exact .of_forall fun _ hnot ↦ False.elim (hnot hξ₁)
    · filter_upwards [hvanish_U₁ ξ₁ hξ₁, hslice_eq] with x₂ hx₂ hseq _
      exact (integral_congr_ae (hseq.mono fun _ hx₁ ↦ by rw [hx₁])).symm.trans hx₂
  have hnot_diff : ∀ᵐ ξ₁ ∂volume, ξ₁ ∉ U₁ \ Ω₁ := by
    rw [ae_iff]; convert hU₁_diff_null using 2; ext ξ₁; exact Classical.not_not
  filter_upwards [((integrable_prod_iff' hf₀.aestronglyMeasurable).mp hf₀).1, hslice_eq,
    (Measure.ae_ae_comm hm_set).mp hae_ξ_x] with x₂ hint hseq hξae
  refine ⟨hint, ?_⟩; filter_upwards [hξae, hnot_diff] with ξ₁ h1 h2 hnot₁
  exact (integral_congr_ae (hseq.mono fun _ hx₁ ↦ by rw [hx₁])).trans
    (h1 fun hU ↦ h2 ⟨hU, hnot₁⟩)

/-- **Spatial slice `PW¹` inheritance (second variable).** -/
theorem IsPaleyWienerOne.slice_right {Ω₁ : Set E₁} {Ω₂ : Set E₂}
    {f : WithLp 2 (E₁ × E₂) → ℂ} (hf : IsPaleyWienerOne (WithLp.ofLp ⁻¹' (Ω₁ ×ˢ Ω₂)) f) :
    ∀ᵐ x₁ ∂volume, IsPaleyWienerOne Ω₂ (fun x₂ ↦ f (WithLp.toLp 2 (x₁, x₂))) :=
  (isPaleyWienerOne_comp_swapProdLp hf).slice_left

/-- Tensor product of integrable functions on `E₁` and `E₂` is integrable on `E₁ × E₂`. -/
theorem Integrable.fourierTensorProd {f₁ : E₁ → ℂ} {f₂ : E₂ → ℂ}
    (hf₁ : Integrable f₁ volume) (hf₂ : Integrable f₂ volume) :
    Integrable (MeasureTheory.fourierTensorProd f₁ f₂) volume :=
  integrable_comp_toLp_iff.mp (hf₁.mul_prod hf₂)

/-- **`L¹` norm multiplicativity of `fourierTensorProd`.** -/
theorem integral_norm_fourierTensorProd (f₁ : E₁ → ℂ) (f₂ : E₂ → ℂ) :
    ∫ x, ‖fourierTensorProd f₁ f₂ x‖ = (∫ x₁, ‖f₁ x₁‖) * (∫ x₂, ‖f₂ x₂‖) := by
  rw [← integral_comp_toLp, show (fun p : E₁ × E₂ ↦ ‖fourierTensorProd f₁ f₂ (WithLp.toLp 2 p)‖) =
    fun p ↦ ‖f₁ p.1‖ * ‖f₂ p.2‖ from funext fun _ ↦ norm_mul _ _]
  exact integral_prod_mul (fun x₁ ↦ ‖f₁ x₁‖) (fun x₂ ↦ ‖f₂ x₂‖)

/-- **Fourier transform of `fourierTensorProd`.** -/
@[simp] theorem fourier_fourierTensorProd (f₁ : E₁ → ℂ) (f₂ : E₂ → ℂ) (ξ₁ : E₁) (ξ₂ : E₂) :
    𝓕 (fourierTensorProd f₁ f₂) (WithLp.toLp 2 (ξ₁, ξ₂)) = 𝓕 f₁ ξ₁ * 𝓕 f₂ ξ₂ := by
  rw [Real.fourier_eq, ← integral_comp_toLp, Real.fourier_eq, Real.fourier_eq]
  have hker : ∀ p : E₁ × E₂,
      𝐞 (-inner ℝ (WithLp.toLp 2 p) (WithLp.toLp 2 (ξ₁, ξ₂))) •
        fourierTensorProd f₁ f₂ (WithLp.toLp 2 p) =
          (𝐞 (-inner ℝ p.1 ξ₁) • f₁ p.1) * (𝐞 (-inner ℝ p.2 ξ₂) • f₂ p.2) := fun p ↦ by
    rw [WithLp.prod_inner_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp, neg_add,
      AddChar.map_add_eq_mul, fourierTensorProd_toLp, Circle.smul_def, Circle.smul_def,
      Circle.smul_def, Circle.coe_mul]; ring
  simp_rw [hker]
  exact integral_prod_mul (fun x₁ ↦ 𝐞 (-inner ℝ x₁ ξ₁) • f₁ x₁)
    (fun x₂ ↦ 𝐞 (-inner ℝ x₂ ξ₂) • f₂ x₂)

/-- Tensor products preserve `PW¹`. -/
theorem IsPaleyWienerOne.fourierTensorProd {Ω₁ : Set E₁} {Ω₂ : Set E₂} {f₁ : E₁ → ℂ}
    {f₂ : E₂ → ℂ} (hf₁ : IsPaleyWienerOne Ω₁ f₁) (hf₂ : IsPaleyWienerOne Ω₂ f₂) :
    IsPaleyWienerOne (WithLp.ofLp ⁻¹' (Ω₁ ×ˢ Ω₂)) (MeasureTheory.fourierTensorProd f₁ f₂) := by
  refine ⟨hf₁.1.fourierTensorProd hf₂.1, ?_⟩
  have hae₁ : ∀ᵐ p : E₁ × E₂ ∂volume.prod volume, p.1 ∉ Ω₁ → 𝓕 f₁ p.1 = 0 :=
    Measure.quasiMeasurePreserving_fst.ae hf₁.2
  have hae₂ : ∀ᵐ p : E₁ × E₂ ∂volume.prod volume, p.2 ∉ Ω₂ → 𝓕 f₂ p.2 = 0 :=
    Measure.quasiMeasurePreserving_snd.ae hf₂.2
  filter_upwards [(WithLp.volume_preserving_ofLp E₁ E₂).quasiMeasurePreserving.ae
    (hae₁.and hae₂)] with ξ ⟨h₁, h₂⟩ hnot
  rw [show ξ = WithLp.toLp 2 (ξ.ofLp.1, ξ.ofLp.2) from rfl, fourier_fourierTensorProd]
  by_cases hm₁ : ξ.ofLp.1 ∈ Ω₁
  · rw [h₂ (fun hm₂ ↦ hnot ⟨hm₁, hm₂⟩), mul_zero]
  · rw [h₁ hm₁, zero_mul]
end ProductLemmas

/-! ### 5. Smooth Fourier-Localized Schwartz Bump Functions and Separating Witnesses -/

section BoundedHelper
private lemma exists_notMem_closure_of_isBounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {Ω : Set E} (hΩ : Bornology.IsBounded Ω) :
    ∃ x₀ : E, x₀ ∉ closure Ω := by
  obtain ⟨R, hR⟩ := hΩ.closure.subset_ball (0 : E); obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set t : ℝ := (max R 0 + 1) / ‖v‖
  refine ⟨t • v, fun hmem ↦ ?_⟩
  have hlt : ‖t • v‖ < R := by simpa [dist_zero_right] using Metric.mem_ball.mp (hR hmem)
  have heq : ‖t • v‖ = max R 0 + 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hv_pos.ne']
  linarith [le_max_left R 0]
end BoundedHelper

section BumpWitnesses
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Smooth Fourier-localized Schwartz bump function.** For compact `K ⊆ U` open in `E`, there
exists `φ : 𝓢(E, ℂ)` whose Fourier transform is real and `[0, 1]`-valued everywhere, equals `1` on
`K`, and has `tsupport (𝓕 (φ : E → ℂ)) ⊆ U`. -/
theorem exists_schwartz_fourier_one_on_compact {K U : Set E} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ φ : 𝓢(E, ℂ), (∀ x : E, 0 ≤ (𝓕 (φ : E → ℂ) x).re ∧ (𝓕 (φ : E → ℂ) x).im = 0) ∧
      (∀ x ∈ K, 𝓕 (φ : E → ℂ) x = 1) ∧ (∀ x : E, ‖𝓕 (φ : E → ℂ) x‖ ≤ 1) ∧
      tsupport (𝓕 (φ : E → ℂ)) ⊆ U := by
  obtain ⟨L, hL_comp, hKL_int, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨g, hg_diff, hg_range, hg_supp, hg_one⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior hK.isClosed hKL_int
  set gC : E → ℂ := fun x ↦ (g x : ℂ)
  have hgC_diff : ContDiff ℝ ∞ gC := Complex.ofRealCLM.contDiff.comp hg_diff
  have hgC_supp_eq : Function.support gC = interior L := by ext x; simp [gC, ← hg_supp]
  have hgC_comp : HasCompactSupport gC :=
    HasCompactSupport.of_support_subset_isCompact hL_comp (hgC_supp_eq.trans_subset interior_subset)
  set φ : 𝓢(E, ℂ) := 𝓕⁻ (hgC_comp.toSchwartzMap hgC_diff)
  have hFφ_eq : 𝓕 (φ : E → ℂ) = gC := by
    rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
    ext x; exact HasCompactSupport.toSchwartzMap_toFun hgC_comp hgC_diff x
  refine ⟨φ, fun x ↦ ?_, fun x hx ↦ ?_, fun x ↦ ?_, ?_⟩
  · rw [hFφ_eq]; exact ⟨(hg_range (mem_range_self x)).1, rfl⟩
  · rw [hFφ_eq]; dsimp only [gC]; rw [(hg_one x).mp hx, Complex.ofReal_one]
  · have hmem := hg_range (mem_range_self x)
    rw [hFφ_eq]; dsimp only [gC]; rw [Complex.norm_real, Real.norm_of_nonneg hmem.1]; exact hmem.2
  · rw [hFφ_eq, tsupport, hgC_supp_eq]
    exact (closure_minimal interior_subset hL_comp.isClosed).trans hLU

/-- Positive separating witness for `PW¹(Metric.ball c R)` with `R > 0`. -/
theorem exists_ne_zero_isPaleyWienerOne_ball (c : E) {R : ℝ} (hR : 0 < R) :
    ∃ f : E → ℂ, ¬(f =ᵐ[volume] 0) ∧ IsPaleyWienerOne (Metric.ball c R) f := by
  obtain ⟨φ, _, hK, _, htsupp⟩ := exists_schwartz_fourier_one_on_compact
    (isCompact_singleton (x := c)) Metric.isOpen_ball
    (singleton_subset_iff.mpr (Metric.mem_ball_self hR))
  refine ⟨(φ : E → ℂ), fun hzero ↦ ?_,
    .of_tsupport_fourier_subset (φ.integrable (μ := volume)) htsupp⟩
  have hFc : 𝓕 (φ : E → ℂ) c = 0 := by
    rw [Real.fourier_eq]; exact integral_eq_zero_of_ae (hzero.mono fun _ hx ↦ by simp [hx])
  exact one_ne_zero ((hK c (mem_singleton c)).symm.trans hFc)

/-- Positive separating witness for `PW(Metric.ball c R) ⊆ L²(E, ℂ)` with `R > 0`. -/
theorem exists_ne_zero_lp_isPaleyWienerOn_ball (c : E) {R : ℝ} (hR : 0 < R) :
    ∃ f : Lp ℂ 2 (volume : Measure E), f ≠ 0 ∧ Lp.IsPaleyWienerOn (Metric.ball c R) f := by
  obtain ⟨φ, _, hK, _, htsupp⟩ := exists_schwartz_fourier_one_on_compact
    (isCompact_singleton (x := c)) Metric.isOpen_ball
    (singleton_subset_iff.mpr (Metric.mem_ball_self hR))
  have hφ₂ : MemLp (φ : E → ℂ) 2 volume := φ.memLp 2 two_ne_zero volume
  refine ⟨hφ₂.toLp φ, fun hzero ↦ ?_,
    (IsPaleyWienerOne.of_tsupport_fourier_subset (φ.integrable (μ := volume))
      htsupp).isPaleyWienerOn_toLp hφ₂⟩
  have hae : (φ : E → ℂ) =ᵐ[volume] 0 :=
    hφ₂.coeFn_toLp.symm.trans (hzero ▸ Lp.coeFn_zero ℂ 2 volume)
  have hFc : 𝓕 (φ : E → ℂ) c = 0 := by
    rw [Real.fourier_eq]; exact integral_eq_zero_of_ae (hae.mono fun _ hx ↦ by simp [hx])
  exact one_ne_zero ((hK c (mem_singleton c)).symm.trans hFc)

private lemma exists_schwartz_not_isPaleyWienerOne_of_isBounded [Nontrivial E] {Ω : Set E}
    (hΩ : Bornology.IsBounded Ω) : ∃ φ : 𝓢(E, ℂ), ¬ IsPaleyWienerOne Ω (φ : E → ℂ) := by
  obtain ⟨x₀, hx₀⟩ := exists_notMem_closure_of_isBounded hΩ
  obtain ⟨φ, _, hK, _, _⟩ := exists_schwartz_fourier_one_on_compact
    (isCompact_singleton (x := x₀)) (isOpen_compl_iff.mpr isClosed_closure)
    (singleton_subset_iff.mpr hx₀)
  refine ⟨φ, fun hpw ↦ hx₀ (hpw.tsupport_fourier_subset_closure (subset_tsupport _ ?_))⟩
  rw [Function.mem_support, hK x₀ (mem_singleton x₀)]; exact one_ne_zero

/-- Negative separating witness for `PW¹(Ω)` on nontrivial `E` for bounded `Ω ⊆ E`. -/
theorem exists_integrable_not_isPaleyWienerOne_of_isBounded [Nontrivial E] {Ω : Set E}
    (hΩ : Bornology.IsBounded Ω) :
    ∃ f : E → ℂ, Integrable f volume ∧ ¬ IsPaleyWienerOne Ω f := by
  obtain ⟨φ, hφ⟩ := exists_schwartz_not_isPaleyWienerOne_of_isBounded hΩ
  exact ⟨(φ : E → ℂ), φ.integrable (μ := volume), hφ⟩

/-- Negative separating witness for `PW(Ω) ⊆ L²(E, ℂ)` on nontrivial `E` for bounded `Ω ⊆ E`. -/
theorem exists_not_lp_isPaleyWienerOn_of_isBounded [Nontrivial E] {Ω : Set E}
    (hΩ : Bornology.IsBounded Ω) :
    ∃ f : Lp ℂ 2 (volume : Measure E), ¬ Lp.IsPaleyWienerOn Ω f := by
  obtain ⟨φ, hφ⟩ := exists_schwartz_not_isPaleyWienerOne_of_isBounded hΩ
  have hφ₂ : MemLp (φ : E → ℂ) 2 volume := φ.memLp 2 two_ne_zero volume
  refine ⟨hφ₂.toLp φ, fun hpw ↦ hφ ⟨φ.integrable (μ := volume), ?_⟩⟩
  filter_upwards [(φ.integrable (μ := volume)).coeFn_fourier_toLp hφ₂,
    hpw] with ξ h1 h2 hnot; exact h1.symm.trans (h2 hnot)
end BumpWitnesses

end MeasureTheory
