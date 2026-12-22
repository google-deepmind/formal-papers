module

public import PaperLib.Analysis.TwoEndsFurstenberg.Frostman
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import PaperLib.MeasureTheory.Geometric.FrostmanLemma
import TauCeti.MeasureTheory.MeasurableSpace.Analytic

/-!
# Kernel Energies, Capacities, Riesz Capacity, and Frostman's Theorem

This module develops potential-theoretic kernel energies, difference-kernel energies, equilibrium
energies, and capacities on measurable and extended pseudometric spaces, together with Riesz
energies and Riesz capacities and the full equivalence of Frostman's theorem characterizing the
Hausdorff dimension of analytic sets via positive Riesz capacity.

## Main declarations

- `MeasureTheory.kernelEnergy`, `MeasureTheory.diffKernelEnergy`: double Lebesgue integral
  energy $\iint K(x, y)\,d\mu(y)\,d\mu(x)$ of a nonnegative extended-real kernel `K` (and
  difference kernel `fun x y ↦ K (x - y)`), with monotonicity, scaling, Dirac evaluation, and
  pushforward bounds.
- `MeasureTheory.kernelEquilibriumEnergy`, `MeasureTheory.kernelEnergyCapacity`,
  `MeasureTheory.diffKernelEquilibriumEnergy`, `MeasureTheory.diffKernelEnergyCapacity`:
  infimal energy over Borel probability measures supported on `A` (`μ Aᶜ = 0`) and its reciprocal
  capacity, with monotonicity, positivity characterization
  `MeasureTheory.kernelEnergyCapacity_pos_iff_exists_probabilityMeasure`, and pushforward
  transport under measurable maps and measurable equivalences.
- `MeasureTheory.rieszEnergyKernel`, `MeasureTheory.rieszKernelEnergy`,
  `MeasureTheory.rieszEquilibriumEnergy`, `MeasureTheory.rieszCapacity`: Riesz kernel
  `edist x y ^ (-β)`, Riesz `β`-energy, equilibrium `β`-energy, and Riesz `β`-capacity,
  agreeing with `diffKernelEnergy` / `diffKernelEnergyCapacity` on `NormedAddCommGroup`s,
  together with monotonicity in `β` for positivity (`MeasureTheory.rieszCapacity_pos_of_le`),
  isometry invariance, and anti-Lipschitz bounds.
- `MeasureTheory.ofReal_le_dimH_of_rieszCapacity_pos`,
  `MeasureTheory.rieszCapacity_eq_zero_of_dimH_lt_ofReal`: **Frostman lower bound** on general Borel
  extended metric spaces: every analytic set `A` with `0 < rieszCapacity β A` satisfies
  `ENNReal.ofReal β ≤ dimH A`.
- `MeasureTheory.lintegral_rieszEnergyKernel_le_of_isFrostmanMeasure`,
  `MeasureTheory.IsFrostmanMeasure.rieszKernelEnergy_lt_top`: uniform Riesz potential bound and
  finite Riesz `β`-energy for finite global `γ`-Frostman measures with `0 ≤ β < γ`.
- `MeasureTheory.rieszCapacity_pos_of_ofReal_lt_dimH`,
  `MeasureTheory.dimH_eq_iSup_rieszCapacity_pos`,
  `MeasureTheory.dimH_eq_sSup_rieszCapacity_pos` (plus `IsometryEquiv`, `LinearIsometryEquiv`,
  finite-dimensional `InnerProductSpace`, and `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))` variants
  via `MeasureTheory.lpProdEuclideanEquiv`): **Frostman's Theorem** asserting
  `dimH A = ⨆ (β : ℝ≥0) (_ : 0 < rieszCapacity (β : ℝ) A), (β : ℝ≥0∞)` for every analytic set.
- `MeasureTheory.rieszCapacity_half_unitInterval_euclideanOne_pos`,
  `MeasureTheory.rieszCapacity_unitInterval_euclideanOne_eq_zero`,
  `MeasureTheory.rieszCapacity_one_singleton_zero_euclideanOne`,
  `MeasureTheory.rieszCapacity_prod_segment_pos`,
  `MeasureTheory.rieszCapacity_prod_singleton_zero_eq_zero`: domain-authentic positive, negative,
  and threshold-sharpness witnesses.

## References

* Peter Kern, Leonard Pleschberger, *Parabolic Fractal Geometry of Stable L\'evy Processes with
  Drift*, arXiv:2312.13800 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ENNReal NNReal MeasureTheory

namespace MeasureTheory

/-! ### 1. Kernel Energies, Equilibrium Energies, and Capacities -/

section KernelEnergy

variable {E : Type*} [MeasurableSpace E]

/-- The `K`-energy of a measure `μ` with respect to `K : E → E → ℝ≥0∞`, defined as the
iterated integral `∫⁻ x, ∫⁻ y, K x y ∂μ ∂μ`. -/
noncomputable def kernelEnergy (μ : Measure E) (K : E → E → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, K x y ∂μ ∂μ

/-- Definitional unfolding of `MeasureTheory.kernelEnergy`. -/
lemma kernelEnergy_def (μ : Measure E) (K : E → E → ℝ≥0∞) :
    kernelEnergy μ K = ∫⁻ x, ∫⁻ y, K x y ∂μ ∂μ := rfl

/-- Pointwise domination of kernels implies domination of `kernelEnergy`. -/
theorem kernelEnergy_mono {μ : Measure E} {K₁ K₂ : E → E → ℝ≥0∞}
    (h : ∀ x y, K₁ x y ≤ K₂ x y) : kernelEnergy μ K₁ ≤ kernelEnergy μ K₂ :=
  lintegral_mono fun x ↦ lintegral_mono fun y ↦ h x y

/-- Monotonicity of `kernelEnergy` with respect to the measure `μ ≤ ν`. -/
theorem kernelEnergy_mono_measure {μ ν : Measure E} (hμν : μ ≤ ν) (K : E → E → ℝ≥0∞) :
    kernelEnergy μ K ≤ kernelEnergy ν K :=
  (lintegral_mono' hμν le_rfl).trans (lintegral_mono fun _ ↦ lintegral_mono' hμν le_rfl)

/-- Scaling a measure by a finite scalar `c ≠ ⊤` scales `kernelEnergy` by `c * c`. -/
theorem kernelEnergy_smul_measure (μ : Measure E) (K : E → E → ℝ≥0∞)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    kernelEnergy (c • μ) K = c * c * kernelEnergy μ K := by
  simp only [kernelEnergy_def, lintegral_smul_measure, smul_eq_mul, lintegral_const_mul' _ _ hc,
    mul_assoc]

/-- The `kernelEnergy` of the zero measure vanishes. -/
@[simp]
theorem kernelEnergy_zero_measure (K : E → E → ℝ≥0∞) :
    kernelEnergy (0 : Measure E) K = 0 := by simp [kernelEnergy]

/-- The `kernelEnergy` of the identically zero kernel vanishes. -/
@[simp]
theorem kernelEnergy_zero_kernel (μ : Measure E) :
    kernelEnergy μ (fun _ _ ↦ 0) = 0 := by simp [kernelEnergy]

/-- The `kernelEnergy` of a constant kernel `c` equals `c * μ univ * μ univ`. -/
@[simp]
theorem kernelEnergy_const (μ : Measure E) (c : ℝ≥0∞) :
    kernelEnergy μ (fun _ _ ↦ c) = c * μ univ * μ univ := by simp [kernelEnergy]

/-- On a measurable-singleton space, the `kernelEnergy` of `Measure.dirac x` is `K x x`. -/
@[simp]
theorem kernelEnergy_dirac [MeasurableSingletonClass E] (x : E) (K : E → E → ℝ≥0∞) :
    kernelEnergy (Measure.dirac x) K = K x x := by simp [kernelEnergy, lintegral_dirac]

/-- Pushforward energy inequality under any almost-everywhere measurable map `f : E → F`. -/
theorem kernelEnergy_map_le {F : Type*} [MeasurableSpace F] {μ : Measure E} {f : E → F}
    (hf : AEMeasurable f μ) (K : F → F → ℝ≥0∞) :
    kernelEnergy (μ.map f) K ≤ kernelEnergy μ (fun x y ↦ K (f x) (f y)) :=
  calc kernelEnergy (μ.map f) K
      = ∫⁻ x', ∫⁻ y', K x' y' ∂(μ.map f) ∂(μ.map f) := rfl
    _ ≤ ∫⁻ x, ∫⁻ y', K (f x) y' ∂(μ.map f) ∂μ := lintegral_map_le _ hf
    _ ≤ ∫⁻ x, ∫⁻ y, K (f x) (f y) ∂μ ∂μ := lintegral_mono fun _ ↦ lintegral_map_le _ hf

/-- Exact preservation of `kernelEnergy` under pushforward by a measurable equivalence. -/
@[simp]
theorem kernelEnergy_map_equiv {F : Type*} [MeasurableSpace F] (e : E ≃ᵐ F)
    (μ : Measure E) (K : F → F → ℝ≥0∞) :
    kernelEnergy (μ.map e) K = kernelEnergy μ (fun x y ↦ K (e x) (e y)) := by
  simp only [kernelEnergy_def, lintegral_map_equiv]

end KernelEnergy

section DiffKernelEnergy

variable {E : Type*} [Sub E] [MeasurableSpace E]

/-- Difference-kernel energy of `μ` with respect to `K : E → ℝ≥0∞`. -/
noncomputable def diffKernelEnergy (μ : Measure E) (K : E → ℝ≥0∞) : ℝ≥0∞ :=
  kernelEnergy μ (fun x y ↦ K (x - y))

/-- Definitional unfolding of `MeasureTheory.diffKernelEnergy`. -/
lemma diffKernelEnergy_def (μ : Measure E) (K : E → ℝ≥0∞) :
    diffKernelEnergy μ K = kernelEnergy μ (fun x y ↦ K (x - y)) := rfl

/-- Iterated-integral evaluation of `MeasureTheory.diffKernelEnergy`. -/
lemma diffKernelEnergy_apply (μ : Measure E) (K : E → ℝ≥0∞) :
    diffKernelEnergy μ K = ∫⁻ x, ∫⁻ y, K (x - y) ∂μ ∂μ := rfl

/-- Monotonicity of `diffKernelEnergy` in the kernel `K`. -/
theorem diffKernelEnergy_mono {μ : Measure E} {K₁ K₂ : E → ℝ≥0∞} (h : ∀ z, K₁ z ≤ K₂ z) :
    diffKernelEnergy μ K₁ ≤ diffKernelEnergy μ K₂ :=
  kernelEnergy_mono fun x y ↦ h (x - y)

end DiffKernelEnergy

section DiffKernelDirac

/-- On an additive group with measurable singletons, `diffKernelEnergy (Measure.dirac x) K` equals
`K 0`. -/
@[simp]
theorem diffKernelEnergy_dirac {E : Type*} [AddGroup E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (x : E) (K : E → ℝ≥0∞) :
    diffKernelEnergy (Measure.dirac x) K = K 0 := by simp [diffKernelEnergy]

end DiffKernelDirac

section KernelEquilibriumAndCapacity

variable {E : Type*} [MeasurableSpace E]

/-- Equilibrium `K`-energy of `A : Set E`: infimum of `kernelEnergy (μ : Measure E) K` over
Borel probability measures `μ` with `μ Aᶜ = 0`. -/
noncomputable def kernelEquilibriumEnergy (K : E → E → ℝ≥0∞) (A : Set E) : ℝ≥0∞ :=
  ⨅ (μ : ProbabilityMeasure E) (_ : (μ : Measure E) Aᶜ = 0), kernelEnergy (μ : Measure E) K

/-- Kernel energy capacity of `A : Set E`, defined as `(kernelEquilibriumEnergy K A)⁻¹`. -/
noncomputable def kernelEnergyCapacity (K : E → E → ℝ≥0∞) (A : Set E) : ℝ≥0∞ :=
  (kernelEquilibriumEnergy K A)⁻¹

/-- Definitional unfolding of `MeasureTheory.kernelEquilibriumEnergy`. -/
lemma kernelEquilibriumEnergy_def (K : E → E → ℝ≥0∞) (A : Set E) :
    kernelEquilibriumEnergy K A =
      ⨅ (μ : ProbabilityMeasure E) (_ : (μ : Measure E) Aᶜ = 0), kernelEnergy (μ : Measure E) K :=
  rfl

/-- Definitional unfolding of `MeasureTheory.kernelEnergyCapacity`. -/
lemma kernelEnergyCapacity_def (K : E → E → ℝ≥0∞) (A : Set E) :
    kernelEnergyCapacity K A = (kernelEquilibriumEnergy K A)⁻¹ := rfl

/-- Any probability measure supported on `A` (`μ Aᶜ = 0`) bounds `kernelEquilibriumEnergy K A`
above by its `K`-energy. -/
theorem kernelEquilibriumEnergy_le_of_probabilityMeasure {K : E → E → ℝ≥0∞} {A : Set E}
    {μ : ProbabilityMeasure E} (hμ : (μ : Measure E) Aᶜ = 0) :
    kernelEquilibriumEnergy K A ≤ kernelEnergy (μ : Measure E) K :=
  iInf₂_le μ hμ

/-- Any probability measure supported on `A` (`μ Aᶜ = 0`) bounds `kernelEnergyCapacity K A`
below by `(kernelEnergy μ K)⁻¹`. -/
theorem inv_kernelEnergy_le_kernelEnergyCapacity {K : E → E → ℝ≥0∞} {A : Set E}
    {μ : ProbabilityMeasure E} (hμ : (μ : Measure E) Aᶜ = 0) :
    (kernelEnergy (μ : Measure E) K)⁻¹ ≤ kernelEnergyCapacity K A :=
  ENNReal.inv_le_inv.mpr (kernelEquilibriumEnergy_le_of_probabilityMeasure hμ)

/-- `kernelEquilibriumEnergy` is antitone with respect to set inclusion. -/
theorem kernelEquilibriumEnergy_anti (K : E → E → ℝ≥0∞) {A B : Set E} (hAB : A ⊆ B) :
    kernelEquilibriumEnergy K B ≤ kernelEquilibriumEnergy K A := by
  refine le_iInf₂ fun μ hμA ↦ ?_
  exact kernelEquilibriumEnergy_le_of_probabilityMeasure
    (measure_mono_null (compl_subset_compl.mpr hAB) hμA)

/-- `kernelEnergyCapacity` is monotone with respect to set inclusion. -/
@[gcongr]
theorem kernelEnergyCapacity_mono (K : E → E → ℝ≥0∞) {A B : Set E} (hAB : A ⊆ B) :
    kernelEnergyCapacity K A ≤ kernelEnergyCapacity K B :=
  ENNReal.inv_le_inv.mpr (kernelEquilibriumEnergy_anti K hAB)

/-- `kernelEquilibriumEnergy` is monotone in the kernel `K`. -/
theorem kernelEquilibriumEnergy_mono_kernel {K₁ K₂ : E → E → ℝ≥0∞}
    (hK : ∀ x y, K₁ x y ≤ K₂ x y) (A : Set E) :
    kernelEquilibriumEnergy K₁ A ≤ kernelEquilibriumEnergy K₂ A :=
  iInf₂_mono fun _ _ ↦ kernelEnergy_mono hK

/-- `kernelEnergyCapacity` is antitone in the kernel `K`. -/
theorem kernelEnergyCapacity_anti_kernel {K₁ K₂ : E → E → ℝ≥0∞}
    (hK : ∀ x y, K₁ x y ≤ K₂ x y) (A : Set E) :
    kernelEnergyCapacity K₂ A ≤ kernelEnergyCapacity K₁ A :=
  ENNReal.inv_le_inv.mpr (kernelEquilibriumEnergy_mono_kernel hK A)

/-- The equilibrium energy of the empty set is `⊤`. -/
@[simp]
theorem kernelEquilibriumEnergy_empty (K : E → E → ℝ≥0∞) :
    kernelEquilibriumEnergy K (∅ : Set E) = ⊤ := by
  refine top_unique (le_iInf₂ fun μ hμ ↦ ?_)
  simp at hμ

/-- The kernel energy capacity of the empty set is `0`. -/
@[simp]
theorem kernelEnergyCapacity_empty (K : E → E → ℝ≥0∞) :
    kernelEnergyCapacity K (∅ : Set E) = 0 := by simp [kernelEnergyCapacity]

/-- Finiteness characterization of `kernelEquilibriumEnergy K A`. -/
theorem kernelEquilibriumEnergy_lt_top_iff_exists_probabilityMeasure
    {K : E → E → ℝ≥0∞} {A : Set E} :
    kernelEquilibriumEnergy K A < ⊤ ↔
      ∃ μ : ProbabilityMeasure E, (μ : Measure E) Aᶜ = 0 ∧ kernelEnergy (μ : Measure E) K < ⊤ := by
  simp only [kernelEquilibriumEnergy_def, iInf_lt_iff, exists_prop]

/-- Positivity characterization of `kernelEnergyCapacity K A`: capacity is strictly positive if
and only if `A` supports a Borel probability measure of finite `K`-energy. -/
@[simp, grind =]
theorem kernelEnergyCapacity_pos_iff_exists_probabilityMeasure
    {K : E → E → ℝ≥0∞} {A : Set E} :
    0 < kernelEnergyCapacity K A ↔
      ∃ μ : ProbabilityMeasure E, (μ : Measure E) Aᶜ = 0 ∧ kernelEnergy (μ : Measure E) K < ⊤ := by
  rw [kernelEnergyCapacity_def, ENNReal.inv_pos,
    ← kernelEquilibriumEnergy_lt_top_iff_exists_probabilityMeasure, lt_top_iff_ne_top]

/-- Any nonzero finite measure supported on `A` (`μ Aᶜ = 0`, `0 < μ A`) with finite `K`-energy
witnesses strictly positive `kernelEnergyCapacity K A`. -/
theorem kernelEnergyCapacity_pos_of_exists_measure {K : E → E → ℝ≥0∞} {A : Set E}
    {μ : Measure E} [IsFiniteMeasure μ] (hAc : μ Aᶜ = 0) (hApos : 0 < μ A)
    (hE : kernelEnergy μ K < ⊤) :
    0 < kernelEnergyCapacity K A := by
  have hμ0 : μ univ ≠ 0 := (hApos.trans_le (measure_mono (subset_univ A))).ne'
  have hμtop : μ univ ≠ ⊤ := measure_ne_top μ univ
  let c : ℝ≥0∞ := (μ univ)⁻¹
  have hc_top : c ≠ ⊤ := ENNReal.inv_ne_top.mpr hμ0
  let ν : Measure E := c • μ
  have hprob : IsProbabilityMeasure ν :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hμ0 hμtop]⟩
  refine kernelEnergyCapacity_pos_iff_exists_probabilityMeasure.mpr ⟨⟨ν, hprob⟩, ?_, ?_⟩
  · simp [ν, hAc]
  · change kernelEnergy (c • μ) K < ⊤
    rw [kernelEnergy_smul_measure μ K hc_top]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hc_top.lt_top hc_top.lt_top) hE

/-- If `a ∈ A` and `K a a < ⊤` on a measurable-singleton space, then
`0 < kernelEnergyCapacity K A`. -/
theorem kernelEnergyCapacity_pos_of_mem [MeasurableSingletonClass E] {K : E → E → ℝ≥0∞}
    {A : Set E} {a : E} (ha : a ∈ A) (hK : K a a < ⊤) :
    0 < kernelEnergyCapacity K A := by
  refine kernelEnergyCapacity_pos_iff_exists_probabilityMeasure.mpr
    ⟨⟨Measure.dirac a, Measure.dirac.isProbabilityMeasure⟩, ?_, ?_⟩
  · simp [Measure.dirac_apply, ha]
  · simpa using hK

/-- Transport of `kernelEnergyCapacity` under a measurable map into a set whose pushforward
is null-measurable for every probability measure. -/
theorem kernelEnergyCapacity_map_le_of_nullMeasurable {F : Type*} [MeasurableSpace F]
    {f : E → F} (hf : Measurable f) {A : Set E} {B : Set F}
    (hB : ∀ ν : ProbabilityMeasure F, NullMeasurableSet B (ν : Measure F))
    (hAB : A ⊆ f ⁻¹' B) (K : F → F → ℝ≥0∞) :
    kernelEnergyCapacity (fun x y ↦ K (f x) (f y)) A ≤ kernelEnergyCapacity K B := by
  refine ENNReal.inv_le_inv.mpr (le_iInf₂ fun μ hμA ↦ ?_)
  let ν : ProbabilityMeasure F := μ.map f
  obtain ⟨S, hSBc, hSm, hSae⟩ := (hB ν).compl.exists_measurable_subset_ae_eq
  have hpre_sub : f ⁻¹' S ⊆ Aᶜ := fun _ hx hxA ↦ hSBc hx (hAB hxA)
  have hνBc : (ν : Measure F) Bᶜ = 0 := le_bot_iff.mp <| by
    calc (ν : Measure F) Bᶜ ≤ (ν : Measure F) S := (measure_congr hSae).symm.le
      _ = (μ : Measure E) (f ⁻¹' S) := by
          simp [ν, ProbabilityMeasure.toMeasure_map, Measure.map_apply hf hSm]
      _ ≤ (μ : Measure E) Aᶜ := measure_mono hpre_sub
      _ = 0 := hμA
  exact (kernelEquilibriumEnergy_le_of_probabilityMeasure hνBc).trans
    (kernelEnergy_map_le hf.aemeasurable K)

/-- Transport of `kernelEnergyCapacity` under a measurable map into a measurable target set. -/
theorem kernelEnergyCapacity_map_le_of_measurableSet {F : Type*} [MeasurableSpace F]
    {f : E → F} (hf : Measurable f) {A : Set E} {B : Set F} (hB : MeasurableSet B)
    (hAB : A ⊆ f ⁻¹' B) (K : F → F → ℝ≥0∞) :
    kernelEnergyCapacity (fun x y ↦ K (f x) (f y)) A ≤ kernelEnergyCapacity K B :=
  kernelEnergyCapacity_map_le_of_nullMeasurable hf (fun _ ↦ hB.nullMeasurableSet) hAB K

/-- Transport of `kernelEnergyCapacity` under a measurable map into an analytic target set in a
Hausdorff space with measurable open sets. -/
theorem kernelEnergyCapacity_map_le_of_analyticSet {F : Type*} [TopologicalSpace F] [T2Space F]
    [MeasurableSpace F] [OpensMeasurableSpace F] {f : E → F} (hf : Measurable f)
    {A : Set E} {B : Set F} (hB : AnalyticSet B) (hAB : A ⊆ f ⁻¹' B) (K : F → F → ℝ≥0∞) :
    kernelEnergyCapacity (fun x y ↦ K (f x) (f y)) A ≤ kernelEnergyCapacity K B :=
  kernelEnergyCapacity_map_le_of_nullMeasurable hf (fun ν ↦ hB.nullMeasurableSet (ν : Measure F))
    hAB K

/-- Exact preservation of `kernelEquilibriumEnergy` under a measurable equivalence. -/
theorem kernelEquilibriumEnergy_image_equiv {F : Type*} [MeasurableSpace F] (e : E ≃ᵐ F)
    (K : F → F → ℝ≥0∞) (A : Set E) :
    kernelEquilibriumEnergy K (e '' A) =
      kernelEquilibriumEnergy (fun x y ↦ K (e x) (e y)) A := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun μ hμA ↦ ?_
    let ν : ProbabilityMeasure F := μ.map e
    have hνc : (ν : Measure F) (e '' A)ᶜ = 0 := by
      have hpre : e ⁻¹' (e '' A)ᶜ = Aᶜ := by ext x; simp
      calc (ν : Measure F) (e '' A)ᶜ
          = (μ : Measure E) (e ⁻¹' (e '' A)ᶜ) := by
              simp [ν, ProbabilityMeasure.toMeasure_map, e.measurableEmbedding.map_apply]
        _ = (μ : Measure E) Aᶜ := by rw [hpre]
        _ = 0 := hμA
    exact (kernelEquilibriumEnergy_le_of_probabilityMeasure hνc).trans_eq
      (kernelEnergy_map_equiv e (μ : Measure E) K)
  · refine le_iInf₂ fun ν hνB ↦ ?_
    let μ : ProbabilityMeasure E := ν.map e.symm
    have hμc : (μ : Measure E) Aᶜ = 0 := by
      have hpre : e.symm ⁻¹' Aᶜ = (e '' A)ᶜ := by ext y; simp [e.image_eq_preimage_symm]
      calc (μ : Measure E) Aᶜ
          = (ν : Measure F) (e.symm ⁻¹' Aᶜ) := by
              simp [μ, ProbabilityMeasure.toMeasure_map, e.symm.measurableEmbedding.map_apply]
        _ = (ν : Measure F) (e '' A)ᶜ := by rw [hpre]
        _ = 0 := hνB
    have hE : kernelEnergy (μ : Measure E) (fun x y ↦ K (e x) (e y)) =
        kernelEnergy (ν : Measure F) K := by
      simp [μ, ProbabilityMeasure.toMeasure_map, kernelEnergy_map_equiv]
    exact (kernelEquilibriumEnergy_le_of_probabilityMeasure hμc).trans_eq hE

/-- Exact preservation of `kernelEnergyCapacity` under a measurable equivalence. -/
theorem kernelEnergyCapacity_image_equiv {F : Type*} [MeasurableSpace F] (e : E ≃ᵐ F)
    (K : F → F → ℝ≥0∞) (A : Set E) :
    kernelEnergyCapacity K (e '' A) =
      kernelEnergyCapacity (fun x y ↦ K (e x) (e y)) A := by
  simp [kernelEnergyCapacity, kernelEquilibriumEnergy_image_equiv]

end KernelEquilibriumAndCapacity

section DiffKernelCapacity

variable {E : Type*} [Sub E] [MeasurableSpace E]

/-- Equilibrium energy of `A : Set E` for the difference kernel `(x, y) ↦ K (x - y)`. -/
noncomputable def diffKernelEquilibriumEnergy (K : E → ℝ≥0∞) (A : Set E) : ℝ≥0∞ :=
  kernelEquilibriumEnergy (fun x y ↦ K (x - y)) A

/-- Capacity of `A : Set E` for the difference kernel `(x, y) ↦ K (x - y)`. -/
noncomputable def diffKernelEnergyCapacity (K : E → ℝ≥0∞) (A : Set E) : ℝ≥0∞ :=
  kernelEnergyCapacity (fun x y ↦ K (x - y)) A

/-- Definitional unfolding of `MeasureTheory.diffKernelEquilibriumEnergy`. -/
lemma diffKernelEquilibriumEnergy_def (K : E → ℝ≥0∞) (A : Set E) :
    diffKernelEquilibriumEnergy K A = kernelEquilibriumEnergy (fun x y ↦ K (x - y)) A := rfl

/-- Definitional unfolding of `MeasureTheory.diffKernelEnergyCapacity`. -/
lemma diffKernelEnergyCapacity_def (K : E → ℝ≥0∞) (A : Set E) :
    diffKernelEnergyCapacity K A = kernelEnergyCapacity (fun x y ↦ K (x - y)) A := rfl

/-- Positivity characterization of `MeasureTheory.diffKernelEnergyCapacity`. -/
@[simp, grind =]
theorem diffKernelEnergyCapacity_pos_iff_exists_probabilityMeasure
    {K : E → ℝ≥0∞} {A : Set E} :
    0 < diffKernelEnergyCapacity K A ↔
      ∃ μ : ProbabilityMeasure E, (μ : Measure E) Aᶜ = 0 ∧ diffKernelEnergy (μ : Measure E) K < ⊤ :=
  kernelEnergyCapacity_pos_iff_exists_probabilityMeasure

/-- Monotonicity of `MeasureTheory.diffKernelEnergyCapacity` under set inclusion. -/
@[gcongr]
theorem diffKernelEnergyCapacity_mono (K : E → ℝ≥0∞) {A B : Set E} (hAB : A ⊆ B) :
    diffKernelEnergyCapacity K A ≤ diffKernelEnergyCapacity K B :=
  kernelEnergyCapacity_mono (fun x y ↦ K (x - y)) hAB

/-- The difference-kernel capacity of the empty set is `0`. -/
@[simp]
theorem diffKernelEnergyCapacity_empty (K : E → ℝ≥0∞) :
    diffKernelEnergyCapacity K (∅ : Set E) = 0 :=
  kernelEnergyCapacity_empty (fun x y ↦ K (x - y))

end DiffKernelCapacity

/-! ### 2. Riesz Kernels, Riesz Energies, and Riesz Capacities -/

section RieszDefinitions

variable {E : Type*} [PseudoEMetricSpace E]

/-- The extended-metric Riesz energy kernel `(x, y) ↦ edist x y ^ (-β)` of order `β : ℝ`. -/
noncomputable def rieszEnergyKernel (β : ℝ) (x y : E) : ℝ≥0∞ :=
  edist x y ^ (-β)

/-- Definitional unfolding of `MeasureTheory.rieszEnergyKernel`. -/
lemma rieszEnergyKernel_def (β : ℝ) (x y : E) :
    rieszEnergyKernel β x y = edist x y ^ (-β) := rfl

/-- Pointwise evaluation formula for `MeasureTheory.rieszEnergyKernel`. -/
@[simp, grind =]
lemma rieszEnergyKernel_apply (β : ℝ) (x y : E) :
    rieszEnergyKernel β x y = edist x y ^ (-β) := rfl

/-- Symmetry of `MeasureTheory.rieszEnergyKernel`. -/
theorem rieszEnergyKernel_comm (β : ℝ) (x y : E) :
    rieszEnergyKernel β x y = rieszEnergyKernel β y x := by simp [edist_comm]

/-- At order `β = 0`, `MeasureTheory.rieszEnergyKernel` equals `1` everywhere. -/
theorem rieszEnergyKernel_zero (x y : E) : rieszEnergyKernel 0 x y = 1 := by simp

/-- Diagonal evaluation of `MeasureTheory.rieszEnergyKernel` for `β < 0`. -/
theorem rieszEnergyKernel_self_of_neg {β : ℝ} (hβ : β < 0) (x : E) :
    rieszEnergyKernel β x x = 0 := by simp [ENNReal.zero_rpow_of_pos (neg_pos.mpr hβ)]

/-- Diagonal evaluation of `MeasureTheory.rieszEnergyKernel` for `0 < β`. -/
theorem rieszEnergyKernel_self_of_pos {β : ℝ} (hβ : 0 < β) (x : E) :
    rieszEnergyKernel β x x = ⊤ := by simp [ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hβ)]

end RieszDefinitions

section RieszMetricAndNormed

/-- On a `PseudoMetricSpace`, `rieszEnergyKernel β x y` equals
`ENNReal.ofReal (dist x y) ^ (-β)`. -/
theorem rieszEnergyKernel_eq_ofReal_dist {E : Type*} [PseudoMetricSpace E]
    (β : ℝ) (x y : E) :
    rieszEnergyKernel β x y = ENNReal.ofReal (dist x y) ^ (-β) := by simp [edist_dist]

/-- On a `NormedAddCommGroup`, `rieszEnergyKernel β x y` equals `ENNReal.ofReal ‖x - y‖ ^ (-β)`. -/
theorem rieszEnergyKernel_eq_norm_sub {E : Type*} [NormedAddCommGroup E]
    (β : ℝ) (x y : E) :
    rieszEnergyKernel β x y = ENNReal.ofReal ‖x - y‖ ^ (-β) := by simp [edist_dist, dist_eq_norm]

end RieszMetricAndNormed

section RieszCapacityAPI

variable {E : Type*} [PseudoEMetricSpace E] [MeasurableSpace E]

/-- The Riesz `β`-energy of a measure `μ` on an extended pseudometric measurable space. -/
noncomputable def rieszKernelEnergy (μ : Measure E) (β : ℝ) : ℝ≥0∞ :=
  kernelEnergy μ (rieszEnergyKernel β)

/-- The Riesz equilibrium `β`-energy of a subset `A : Set E`. -/
noncomputable def rieszEquilibriumEnergy (β : ℝ) (A : Set E) : ℝ≥0∞ :=
  kernelEquilibriumEnergy (rieszEnergyKernel β) A

/-- The Riesz `β`-capacity of a subset `A : Set E`. -/
noncomputable def rieszCapacity (β : ℝ) (A : Set E) : ℝ≥0∞ :=
  kernelEnergyCapacity (rieszEnergyKernel β) A

/-- Definitional unfolding of `MeasureTheory.rieszKernelEnergy`. -/
lemma rieszKernelEnergy_def (μ : Measure E) (β : ℝ) :
    rieszKernelEnergy μ β = kernelEnergy μ (rieszEnergyKernel β) := rfl

/-- Iterated-integral evaluation of `MeasureTheory.rieszKernelEnergy`. -/
lemma rieszKernelEnergy_eq_lintegral (μ : Measure E) (β : ℝ) :
    rieszKernelEnergy μ β = ∫⁻ x, ∫⁻ y, edist x y ^ (-β) ∂μ ∂μ := rfl

/-- Definitional unfolding of `MeasureTheory.rieszEquilibriumEnergy`. -/
lemma rieszEquilibriumEnergy_def (β : ℝ) (A : Set E) :
    rieszEquilibriumEnergy β A = kernelEquilibriumEnergy (rieszEnergyKernel β) A := rfl

/-- Definitional unfolding of `MeasureTheory.rieszCapacity`. -/
lemma rieszCapacity_def (β : ℝ) (A : Set E) :
    rieszCapacity β A = kernelEnergyCapacity (rieszEnergyKernel β) A := rfl

/-- `rieszCapacity` is monotone with respect to set inclusion. -/
@[gcongr]
theorem rieszCapacity_mono (β : ℝ) {A B : Set E} (hAB : A ⊆ B) :
    rieszCapacity β A ≤ rieszCapacity β B :=
  kernelEnergyCapacity_mono (rieszEnergyKernel β) hAB

/-- The Riesz `β`-capacity of the empty set is `0`. -/
@[simp]
theorem rieszCapacity_empty (β : ℝ) : rieszCapacity β (∅ : Set E) = 0 :=
  kernelEnergyCapacity_empty (rieszEnergyKernel β)

/-- Positivity characterization of `MeasureTheory.rieszCapacity`. -/
@[simp, grind =]
theorem rieszCapacity_pos_iff_exists_probabilityMeasure {β : ℝ} {A : Set E} :
    0 < rieszCapacity β A ↔
      ∃ μ : ProbabilityMeasure E,
        (μ : Measure E) Aᶜ = 0 ∧ rieszKernelEnergy (μ : Measure E) β < ⊤ :=
  kernelEnergyCapacity_pos_iff_exists_probabilityMeasure

/-- Any nonzero finite measure supported on `A` with finite Riesz `β`-energy witnesses
`0 < rieszCapacity β A`. -/
theorem rieszCapacity_pos_of_exists_measure {β : ℝ} {A : Set E}
    {μ : Measure E} [IsFiniteMeasure μ] (hAc : μ Aᶜ = 0) (hApos : 0 < μ A)
    (hE : rieszKernelEnergy μ β < ⊤) :
    0 < rieszCapacity β A :=
  kernelEnergyCapacity_pos_of_exists_measure hAc hApos hE

/-- For negative order `β < 0`, any nonempty set in a measurable-singleton space has Riesz
`β`-capacity equal to `⊤`. -/
theorem rieszCapacity_of_neg_of_nonempty [MeasurableSingletonClass E] {β : ℝ} (hβ : β < 0)
    {A : Set E} (hA : A.Nonempty) :
    rieszCapacity β A = ⊤ := by
  obtain ⟨a, ha⟩ := hA
  have hle : rieszEquilibriumEnergy β A ≤ 0 := by
    let μ : ProbabilityMeasure E := ⟨Measure.dirac a, Measure.dirac.isProbabilityMeasure⟩
    have hμc : (μ : Measure E) Aᶜ = 0 := by simp [μ, Measure.dirac_apply, ha]
    calc rieszEquilibriumEnergy β A
        ≤ rieszKernelEnergy (μ : Measure E) β :=
          kernelEquilibriumEnergy_le_of_probabilityMeasure hμc
      _ = rieszEnergyKernel β a a := by simp [rieszKernelEnergy, μ]
      _ = 0 := rieszEnergyKernel_self_of_neg hβ a
  have heq0 : rieszEquilibriumEnergy β A = 0 := le_bot_iff.mp hle
  rw [rieszCapacity_def, kernelEnergyCapacity_def, ← rieszEquilibriumEnergy_def, heq0,
    ENNReal.inv_zero]

/-- At order `β = 0`, any nonempty set in a measurable-singleton space has Riesz `0`-capacity
`1`. -/
theorem rieszCapacity_zero_of_nonempty [MeasurableSingletonClass E] {A : Set E} (hA : A.Nonempty) :
    rieszCapacity 0 A = 1 := by
  obtain ⟨a, ha⟩ := hA
  have heq : rieszEquilibriumEnergy 0 A = 1 := by
    refine le_antisymm ?_ (le_iInf₂ fun μ _ ↦ ?_)
    · let μ : ProbabilityMeasure E := ⟨Measure.dirac a, Measure.dirac.isProbabilityMeasure⟩
      have hμc : (μ : Measure E) Aᶜ = 0 := by simp [μ, Measure.dirac_apply, ha]
      calc rieszEquilibriumEnergy 0 A
          ≤ rieszKernelEnergy (μ : Measure E) 0 :=
            kernelEquilibriumEnergy_le_of_probabilityMeasure hμc
        _ = 1 := by simp [rieszKernelEnergy, μ]
    · simp only [kernelEnergy_def, rieszEnergyKernel_apply, neg_zero, ENNReal.rpow_zero,
        lintegral_const, measure_univ, mul_one, le_refl]
  rw [rieszCapacity_def, kernelEnergyCapacity_def, ← rieszEquilibriumEnergy_def, heq,
    inv_one]

/-- On a `PseudoMetricSpace F` with `OpensMeasurableSpace F`, positivity of Riesz capacity is
antitone in `β` (including for unbounded sets). -/
theorem rieszCapacity_pos_of_le {F : Type*} [PseudoMetricSpace F] [MeasurableSpace F]
    [OpensMeasurableSpace F] {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) {A : Set F}
    (hcap : 0 < rieszCapacity β₂ A) :
    0 < rieszCapacity β₁ A := by
  obtain ⟨μ, hμAc, hE2⟩ := rieszCapacity_pos_iff_exists_probabilityMeasure.mp hcap
  obtain ⟨x₀⟩ := μ.nonempty
  have huniv : (⋃ n : ℕ, Metric.closedBall x₀ ((n : ℝ) + 1)) = univ :=
    iUnion_eq_univ_iff.mpr fun x ↦ by
      obtain ⟨n, hn⟩ := exists_nat_ge (dist x x₀)
      exact ⟨n, Metric.mem_closedBall.mpr (by linarith)⟩
  have hball_ex : ∃ n : ℕ, 0 < (μ : Measure F) (Metric.closedBall x₀ ((n : ℝ) + 1)) := by
    by_contra! hall
    have h0 : (μ : Measure F) univ = 0 := by
      rw [← huniv]
      exact measure_iUnion_null fun n ↦ le_bot_iff.mp (hall n)
    simp at h0
  obtain ⟨n, hn_pos⟩ := hball_ex
  let B : Set F := Metric.closedBall x₀ ((n : ℝ) + 1)
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  let ν : Measure F := (μ : Measure F).restrict B
  have hν_fin : IsFiniteMeasure ν := ⟨(Measure.restrict_apply_le _ _).trans_lt (by simp)⟩
  have hνAc : ν Aᶜ = 0 := le_bot_iff.mp ((Measure.restrict_apply_le _ _).trans_eq hμAc)
  have hνA_pos : 0 < ν A := by
    have hB_eq : (μ : Measure F) B = (μ : Measure F) (B ∩ A) := by
      refine le_antisymm ?_ (measure_mono inter_subset_left)
      calc (μ : Measure F) B
          ≤ (μ : Measure F) ((B ∩ A) ∪ Aᶜ) := measure_mono fun y hy ↦ by
              by_cases hyA : y ∈ A <;> [exact Or.inl ⟨hy, hyA⟩; exact Or.inr hyA]
        _ ≤ (μ : Measure F) (B ∩ A) + (μ : Measure F) Aᶜ := measure_union_le _ _
        _ = (μ : Measure F) (B ∩ A) := by rw [hμAc, add_zero]
    rw [Measure.restrict_apply' hB_meas, inter_comm]
    rwa [← hB_eq]
  let D : ℝ≥0∞ := ENNReal.ofReal (2 * ((n : ℝ) + 1))
  have hD_pos : 0 < D := ENNReal.ofReal_pos.mpr (by positivity)
  have hD_top : D ≠ ⊤ := ENNReal.ofReal_ne_top
  have hK_le : ∀ x ∈ B, ∀ y ∈ B,
      edist x y ^ (-β₁) ≤ D ^ (β₂ - β₁) * edist x y ^ (-β₂) := by
    intro x hx y hy
    have hxy_le : edist x y ≤ D := by
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      calc dist x y ≤ dist x x₀ + dist x₀ y := dist_triangle x x₀ y
        _ = dist x x₀ + dist y x₀ := by rw [dist_comm x₀ y]
        _ ≤ ((n : ℝ) + 1) + ((n : ℝ) + 1) :=
            add_le_add (Metric.mem_closedBall.mp hx) (Metric.mem_closedBall.mp hy)
        _ = 2 * ((n : ℝ) + 1) := (two_mul _).symm
    rcases eq_or_ne (edist x y) 0 with h0 | h0
    · rw [h0]
      rcases lt_trichotomy β₁ 0 with h1 | rfl | h1
      · rw [ENNReal.zero_rpow_of_pos (neg_pos.mpr h1)]; exact zero_le
      · simp only [neg_zero, ENNReal.rpow_zero]
        rcases lt_trichotomy β₂ 0 with h2 | rfl | h2
        · exfalso; linarith
        · simp
        · rw [ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr h2),
            ENNReal.mul_top (ENNReal.rpow_pos hD_pos hD_top).ne']
          exact le_top
      · have h2 : 0 < β₂ := h1.trans_le hβ
        rw [ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr h1),
          ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr h2),
          ENNReal.mul_top (ENNReal.rpow_pos hD_pos hD_top).ne']
    · have hxy_top : edist x y ≠ ⊤ := (hxy_le.trans_lt hD_top.lt_top).ne
      have hpow_le : edist x y ^ (β₂ - β₁) ≤ D ^ (β₂ - β₁) :=
        ENNReal.rpow_le_rpow hxy_le (sub_nonneg.mpr hβ)
      calc edist x y ^ (-β₁)
          = edist x y ^ ((β₂ - β₁) + (-β₂)) := by ring_nf
        _ = edist x y ^ (β₂ - β₁) * edist x y ^ (-β₂) := ENNReal.rpow_add _ _ h0 hxy_top
        _ ≤ D ^ (β₂ - β₁) * edist x y ^ (-β₂) := by gcongr
  have hD_pow_top : D ^ (β₂ - β₁) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hβ) hD_top
  have hE1 : rieszKernelEnergy ν β₁ < ⊤ := by
    calc rieszKernelEnergy ν β₁
        = ∫⁻ x in B, ∫⁻ y in B, edist x y ^ (-β₁) ∂μ ∂μ := rfl
      _ ≤ ∫⁻ x in B, ∫⁻ y in B, D ^ (β₂ - β₁) * edist x y ^ (-β₂) ∂μ ∂μ :=
          setLIntegral_mono' hB_meas fun x hx ↦
            setLIntegral_mono' hB_meas fun y hy ↦ hK_le x hx y hy
      _ ≤ ∫⁻ x, ∫⁻ y, D ^ (β₂ - β₁) * edist x y ^ (-β₂) ∂μ ∂μ :=
          (setLIntegral_le_lintegral _ _).trans
            (lintegral_mono fun _ ↦ setLIntegral_le_lintegral _ _)
      _ = D ^ (β₂ - β₁) * rieszKernelEnergy (μ : Measure F) β₂ := by
          simp_rw [lintegral_const_mul' _ _ hD_pow_top]; rfl
      _ < ⊤ := ENNReal.mul_lt_top hD_pow_top.lt_top hE2
  exact rieszCapacity_pos_of_exists_measure hνAc hνA_pos hE1

end RieszCapacityAPI

section RieszNormedAndInvariance

/-- On a `NormedAddCommGroup`, `rieszKernelEnergy μ β` agrees with the difference-kernel energy of
`z ↦ ENNReal.ofReal ‖z‖ ^ (-β)`. -/
theorem rieszKernelEnergy_eq_diffKernelEnergy {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) (β : ℝ) :
    rieszKernelEnergy μ β = diffKernelEnergy μ (fun z ↦ ENNReal.ofReal ‖z‖ ^ (-β)) := by
  rw [rieszKernelEnergy_def, diffKernelEnergy_def]
  congr 1; ext x y
  exact rieszEnergyKernel_eq_norm_sub β x y

/-- On a `NormedAddCommGroup`, `rieszCapacity β A` agrees with the difference-kernel capacity of
`z ↦ ENNReal.ofReal ‖z‖ ^ (-β)`. -/
theorem rieszCapacity_eq_diffKernelEnergyCapacity {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (β : ℝ) (A : Set E) :
    rieszCapacity β A = diffKernelEnergyCapacity (fun z ↦ ENNReal.ofReal ‖z‖ ^ (-β)) A := by
  rw [rieszCapacity_def, diffKernelEnergyCapacity_def]
  congr 1; ext x y
  exact rieszEnergyKernel_eq_norm_sub β x y

/-- On an extended metric space with measurable open sets, every singleton `{x}` has Riesz
`β`-capacity `0` for `β > 0`. -/
theorem rieszCapacity_singleton_eq_zero {E : Type*} [EMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {β : ℝ} (hβ : 0 < β) (x : E) :
    rieszCapacity β ({x} : Set E) = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  by_contra! hpos
  obtain ⟨μ, hμc, hE⟩ := rieszCapacity_pos_iff_exists_probabilityMeasure.mp hpos
  have hμx : (μ : Measure E) {x} = 1 := by
    have h1 := measure_add_measure_compl (μ := (μ : Measure E)) (measurableSet_singleton x)
    rwa [hμc, add_zero, measure_univ] at h1
  have htop : rieszKernelEnergy (μ : Measure E) β = ⊤ := by
    refine top_unique ?_
    calc (⊤ : ℝ≥0∞) = ⊤ * (μ : Measure E) {x} * (μ : Measure E) {x} := by simp [hμx]
      _ = ∫⁻ _ in ({x} : Set E), ∫⁻ _ in ({x} : Set E), (⊤ : ℝ≥0∞) ∂μ ∂μ := by
          simp [mul_assoc]
      _ = ∫⁻ u in ({x} : Set E), ∫⁻ v in ({x} : Set E), edist u v ^ (-β) ∂μ ∂μ := by
          refine setLIntegral_congr_fun (measurableSet_singleton x) fun u hu ↦ ?_
          refine setLIntegral_congr_fun (measurableSet_singleton x) fun v hv ↦ ?_
          rw [mem_singleton_iff.mp hu, mem_singleton_iff.mp hv, edist_self,
            ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hβ)]
      _ ≤ rieszKernelEnergy (μ : Measure E) β :=
          (setLIntegral_le_lintegral _ _).trans
            (lintegral_mono fun _ ↦ setLIntegral_le_lintegral _ _)
  exact hE.ne htop

/-- Exact preservation of `rieszKernelEnergy` under pushforward by an `IsometryEquiv`. -/
theorem rieszKernelEnergy_map_isometryEquiv {E F : Type*} [PseudoEMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [PseudoEMetricSpace F] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ᵢ F) (μ : Measure E) (β : ℝ) :
    rieszKernelEnergy (μ.map e) β = rieszKernelEnergy μ β := by
  let em : E ≃ᵐ F := e.toHomeomorph.toMeasurableEquiv
  have he : (em : E → F) = e := rfl
  rw [rieszKernelEnergy_def, ← he, kernelEnergy_map_equiv]
  simp only [rieszKernelEnergy_def, rieszEnergyKernel_apply, he, e.edist_eq]
  rfl

/-- Exact invariance of `rieszCapacity` under an `IsometryEquiv` in Borel spaces. -/
theorem rieszCapacity_image_isometryEquiv {E F : Type*} [PseudoEMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [PseudoEMetricSpace F] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ᵢ F) (β : ℝ) (A : Set E) :
    rieszCapacity β (e '' A) = rieszCapacity β A := by
  let em : E ≃ᵐ F := e.toHomeomorph.toMeasurableEquiv
  have he : (em : E → F) = e := rfl
  rw [rieszCapacity_def, ← he, kernelEnergyCapacity_image_equiv]
  simp only [rieszCapacity_def, rieszEnergyKernel_apply, he, e.edist_eq]
  rfl

/-- Exact invariance of `rieszCapacity` under a `LinearIsometryEquiv` in Borel normed spaces. -/
theorem rieszCapacity_image_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] (e : E ≃ₗᵢ[ℝ] F) (β : ℝ) (A : Set E) :
    rieszCapacity β (e '' A) = rieszCapacity β A :=
  rieszCapacity_image_isometryEquiv e.toIsometryEquiv β A

/-- Anti-Lipschitz monotonicity bound for `rieszCapacity` into an analytic target set. -/
theorem rieszCapacity_le_of_antilipschitzWith {E F : Type*} [PseudoEMetricSpace E]
    [MeasurableSpace E] [EMetricSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]
    {c : ℝ≥0} (hc : c ≠ 0) {β : ℝ} (hβ : 0 ≤ β) {f : E → F} (hf : Measurable f)
    (hanti : AntilipschitzWith c f) {A : Set E} {B : Set F} (hB : AnalyticSet B)
    (hAB : A ⊆ f ⁻¹' B) :
    rieszCapacity β A ≤ (c : ℝ≥0∞) ^ β * rieszCapacity β B := by
  have hc0 : (0 : ℝ≥0∞) < c := ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)
  have hcpow_pos : (0 : ℝ≥0∞) < (c : ℝ≥0∞) ^ β := ENNReal.rpow_pos hc0 ENNReal.coe_ne_top
  have hcpow_top : (c : ℝ≥0∞) ^ β ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hβ ENNReal.coe_ne_top
  have hK : ∀ x y : E,
      rieszEnergyKernel β (f x) (f y) ≤ (c : ℝ≥0∞) ^ β * rieszEnergyKernel β x y := by
    intro x y
    have hpow : edist x y ^ β ≤ ((c : ℝ≥0∞) * edist (f x) (f y)) ^ β :=
      ENNReal.rpow_le_rpow (hanti x y) hβ
    rw [ENNReal.mul_rpow_of_nonneg _ _ hβ] at hpow
    calc rieszEnergyKernel β (f x) (f y)
        = (edist (f x) (f y) ^ β)⁻¹ := by simp [ENNReal.rpow_neg]
      _ = ((c : ℝ≥0∞) ^ β * ((c : ℝ≥0∞) ^ β)⁻¹) * (edist (f x) (f y) ^ β)⁻¹ := by
          rw [ENNReal.mul_inv_cancel hcpow_pos.ne' hcpow_top, one_mul]
      _ = (c : ℝ≥0∞) ^ β * (((c : ℝ≥0∞) ^ β * edist (f x) (f y) ^ β)⁻¹) := by
          rw [mul_assoc, ENNReal.mul_inv (Or.inl hcpow_pos.ne') (Or.inl hcpow_top)]
      _ ≤ (c : ℝ≥0∞) ^ β * (edist x y ^ β)⁻¹ := by gcongr
      _ = (c : ℝ≥0∞) ^ β * rieszEnergyKernel β x y := by simp [ENNReal.rpow_neg]
  have hcap1 : kernelEnergyCapacity (fun x y ↦ rieszEnergyKernel β (f x) (f y)) A ≤
      rieszCapacity β B :=
    kernelEnergyCapacity_map_le_of_analyticSet hf hB hAB (rieszEnergyKernel β)
  have hE_inv : ((c : ℝ≥0∞) ^ β)⁻¹ *
      kernelEquilibriumEnergy (fun x y ↦ rieszEnergyKernel β (f x) (f y)) A ≤
      rieszEquilibriumEnergy β A := by
    refine le_iInf₂ fun μ hμA ↦ ?_
    have h1 : ((c : ℝ≥0∞) ^ β)⁻¹ *
        kernelEnergy (μ : Measure E) (fun x y ↦ rieszEnergyKernel β (f x) (f y)) ≤
        rieszKernelEnergy (μ : Measure E) β := by
      calc ((c : ℝ≥0∞) ^ β)⁻¹ *
            kernelEnergy (μ : Measure E) (fun x y ↦ rieszEnergyKernel β (f x) (f y))
          ≤ ((c : ℝ≥0∞) ^ β)⁻¹ *
              ∫⁻ x, ∫⁻ y, (c : ℝ≥0∞) ^ β * rieszEnergyKernel β x y ∂μ ∂μ := by
            gcongr; exact kernelEnergy_mono hK
        _ = (((c : ℝ≥0∞) ^ β)⁻¹ * (c : ℝ≥0∞) ^ β) * rieszKernelEnergy (μ : Measure E) β := by
            simp_rw [lintegral_const_mul' _ _ hcpow_top, mul_assoc]; rfl
        _ = rieszKernelEnergy (μ : Measure E) β := by
            rw [ENNReal.inv_mul_cancel hcpow_pos.ne' hcpow_top, one_mul]
    calc ((c : ℝ≥0∞) ^ β)⁻¹ *
          kernelEquilibriumEnergy (fun x y ↦ rieszEnergyKernel β (f x) (f y)) A
        ≤ ((c : ℝ≥0∞) ^ β)⁻¹ *
            kernelEnergy (μ : Measure E) (fun x y ↦ rieszEnergyKernel β (f x) (f y)) :=
          mul_le_mul_right (kernelEquilibriumEnergy_le_of_probabilityMeasure hμA) _
      _ ≤ rieszKernelEnergy (μ : Measure E) β := h1
  have hE_le : kernelEquilibriumEnergy (fun x y ↦ rieszEnergyKernel β (f x) (f y)) A ≤
      (c : ℝ≥0∞) ^ β * rieszEquilibriumEnergy β A := by
    calc kernelEquilibriumEnergy (fun x y ↦ rieszEnergyKernel β (f x) (f y)) A
        = (c : ℝ≥0∞) ^ β * (((c : ℝ≥0∞) ^ β)⁻¹ *
            kernelEquilibriumEnergy (fun x y ↦ rieszEnergyKernel β (f x) (f y)) A) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hcpow_pos.ne' hcpow_top, one_mul]
      _ ≤ (c : ℝ≥0∞) ^ β * rieszEquilibriumEnergy β A := mul_le_mul_right hE_inv _
  have hcap2 : rieszCapacity β A ≤
      (c : ℝ≥0∞) ^ β * kernelEnergyCapacity (fun x y ↦ rieszEnergyKernel β (f x) (f y)) A := by
    have hinv := ENNReal.inv_le_inv.mpr hE_le
    rw [ENNReal.mul_inv (Or.inl hcpow_pos.ne') (Or.inl hcpow_top),
      ← kernelEnergyCapacity_def] at hinv
    have hinv' : ((c : ℝ≥0∞) ^ β)⁻¹ * rieszCapacity β A ≤
        kernelEnergyCapacity (fun x y ↦ rieszEnergyKernel β (f x) (f y)) A := hinv
    calc rieszCapacity β A
        = (c : ℝ≥0∞) ^ β * (((c : ℝ≥0∞) ^ β)⁻¹ * rieszCapacity β A) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hcpow_pos.ne' hcpow_top, one_mul]
      _ ≤ (c : ℝ≥0∞) ^ β * kernelEnergyCapacity (fun x y ↦ rieszEnergyKernel β (f x) (f y)) A :=
          mul_le_mul_right hinv' _
  exact hcap2.trans (mul_le_mul_right hcap1 _)

end RieszNormedAndInvariance

/-! ### 3. Frostman's Theorem -/

section FrostmanLowerBound

/-- **Frostman's theorem (lower bound)** on general Borel extended metric spaces: if `A` is an
analytic set with `0 < rieszCapacity β A`, then `ENNReal.ofReal β ≤ dimH A`. -/
theorem ofReal_le_dimH_of_rieszCapacity_pos
    {E : Type*} [EMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {β : ℝ} {A : Set E} (hA : AnalyticSet A) (hcap : 0 < rieszCapacity β A) :
    ENNReal.ofReal β ≤ dimH A := by
  by_cases hβ : 0 ≤ β
  · obtain ⟨μ, hμAc, hE⟩ := rieszCapacity_pos_iff_exists_probabilityMeasure.mp hcap
    obtain ⟨F, hFA, hF_meas, hF_ae⟩ :=
      (hA.nullMeasurableSet (μ : Measure E)).exists_measurable_subset_ae_eq
    have hμA : (μ : Measure E) A = 1 :=
      le_antisymm ((measure_mono (subset_univ A)).trans_eq measure_univ) <| by
        calc (1 : ℝ≥0∞) = (μ : Measure E) (A ∪ Aᶜ) := by simp
          _ ≤ (μ : Measure E) A + (μ : Measure E) Aᶜ := measure_union_le A Aᶜ
          _ = (μ : Measure E) A := by rw [hμAc, add_zero]
    have hμF : (μ : Measure E) F = 1 := (measure_congr hF_ae).trans hμA
    have hμF0 : (μ : Measure E) F ≠ 0 := by simp [hμF]
    have hμFtop : (μ : Measure E) F ≠ ⊤ := by simp [hμF]
    have hI : ∫⁻ x in F, ∫⁻ y in F, edist x y ^ (-β) ∂(μ : Measure E) ∂(μ : Measure E) < ⊤ :=
      ((setLIntegral_le_lintegral _ _).trans
        (lintegral_mono fun _ ↦ setLIntegral_le_lintegral _ _)).trans_lt hE
    exact (ofReal_le_dimH_of_lintegral_edist_rpow_lt_top hβ hF_meas hμF0 hμFtop hI).trans
      (dimH_mono hFA)
  · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hβ)]
    exact zero_le

/-- Contrapositive of Frostman's lower bound: if `dimH A < ENNReal.ofReal β` for an analytic
set `A`, then `rieszCapacity β A = 0`. -/
theorem rieszCapacity_eq_zero_of_dimH_lt_ofReal
    {E : Type*} [EMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {β : ℝ} {A : Set E} (hA : AnalyticSet A) (hdim : dimH A < ENNReal.ofReal β) :
    rieszCapacity β A = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  by_contra! hpos
  exact hdim.not_ge (ofReal_le_dimH_of_rieszCapacity_pos hA hpos)

end FrostmanLowerBound

section FrostmanEnergyBound

private lemma exists_dyadic_shell_of_edist_le_one {E : Type*} [PseudoEMetricSpace E]
    {x y : E} (hy1 : edist y x ≤ 1) (hy0 : edist y x ≠ 0) :
    ∃ k : ℕ, ((2 : ℝ≥0∞)⁻¹ ^ (k + 1) < edist y x ∧ edist y x ≤ (2 : ℝ≥0∞)⁻¹ ^ k) := by
  have hy_top : edist y x ≠ ⊤ := (hy1.trans_lt ENNReal.one_lt_top).ne
  set d : ℝ := (edist y x).toReal
  have hd_pos : 0 < d := ENNReal.toReal_pos hy0 hy_top
  have hd_le : d ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hy1
  have hex : ∃ m : ℕ, 1 / d < (2 : ℝ) ^ m := pow_unbounded_of_one_lt (1 / d) one_lt_two
  classical
  let m := Nat.find hex
  have hm_spec : 1 / d < (2 : ℝ) ^ m := Nat.find_spec hex
  have hm_ne : m ≠ 0 := fun h0 ↦ by
    rw [h0, pow_zero] at hm_spec
    have : 1 ≤ 1 / d := (one_le_div hd_pos).mpr hd_le
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  have hmin : (2 : ℝ) ^ k ≤ 1 / d := not_lt.mp (Nat.find_min hex (by omega : k < m))
  rw [hk] at hm_spec
  have hd_lo : (2 : ℝ)⁻¹ ^ (k + 1) < d := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) hd_pos]
    simpa [one_div] using hm_spec
  have hd_hi : d ≤ (2 : ℝ)⁻¹ ^ k := by
    rw [inv_pow]
    exact (le_inv_comm₀ (by positivity) hd_pos).mp (by simpa [one_div] using hmin)
  have hofReal : ∀ j : ℕ, ((2 : ℝ≥0∞)⁻¹ ^ j) = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ j) := fun j ↦ by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
      ENNReal.ofReal_ofNat]
  refine ⟨k, ?_, ?_⟩
  · rw [hofReal (k + 1), ← ENNReal.ofReal_toReal hy_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hd_pos).mpr hd_lo
  · rw [hofReal k, ← ENNReal.ofReal_toReal hy_top]
    exact ENNReal.ofReal_le_ofReal hd_hi

private lemma inv_pow_two_rpow_eq (m : ℕ) (r : ℝ) :
    ((2 : ℝ≥0∞)⁻¹ ^ m) ^ r = (ENNReal.ofReal ((2 : ℝ) ^ (-r))) ^ m := by
  have hbase : ((2 : ℝ≥0∞)⁻¹ ^ m) = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ m) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
      ENNReal.ofReal_ofNat]
  rw [hbase, ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_pow (by positivity)]
  congr 1
  rw [inv_pow, Real.inv_rpow (by positivity), Real.rpow_neg zero_le_two, inv_pow]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm (m : ℝ) r,
    Real.rpow_mul zero_le_two, Real.rpow_natCast]

/-- **Uniform Riesz potential bound for Frostman measures**: if `μ` is a global
`(γ, C, ⊤)`-Frostman measure on an opens-measurable extended pseudometric space and `0 ≤ β < γ`,
then every point `x` has Riesz `β`-potential bounded uniformly by
`μ univ + C * 2 ^ β * (1 - ENNReal.ofReal (2 ^ (β - γ)))⁻¹`. -/
theorem lintegral_rieszEnergyKernel_le_of_isFrostmanMeasure
    {E : Type*} [PseudoEMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} {γ β : ℝ} (hβ : 0 ≤ β) (hβγ : β < γ)
    {C : ℝ≥0∞} (hμ : IsFrostmanMeasure μ γ C ⊤) (x : E) :
    ∫⁻ y, rieszEnergyKernel β x y ∂μ ≤
      μ univ + C * (2 : ℝ≥0∞) ^ β * (1 - ENNReal.ofReal ((2 : ℝ) ^ (β - γ)))⁻¹ := by
  have hγ_pos : 0 < γ := hβ.trans_lt hβγ
  let B : Set E := Metric.closedEBall x 1
  have hB_meas : MeasurableSet B := Metric.isClosed_closedEBall.measurableSet
  rw [← lintegral_add_compl (rieszEnergyKernel β x) hB_meas]
  have hout : ∫⁻ y in Bᶜ, rieszEnergyKernel β x y ∂μ ≤ μ univ := by
    calc ∫⁻ y in Bᶜ, rieszEnergyKernel β x y ∂μ
        ≤ ∫⁻ _ in Bᶜ, (1 : ℝ≥0∞) ∂μ := by
          refine setLIntegral_mono' hB_meas.compl fun y hy ↦ ?_
          have hy_ge : 1 ≤ edist x y := by rw [edist_comm]; exact (not_le.mp hy).le
          rw [rieszEnergyKernel_apply, ENNReal.rpow_neg]
          exact ENNReal.inv_le_one.mpr ((ENNReal.one_rpow β).symm.trans_le
            (ENNReal.rpow_le_rpow hy_ge hβ))
      _ = μ Bᶜ := by simp
      _ ≤ μ univ := measure_mono (subset_univ _)
  let B₀ : Set E := Metric.closedEBall x 0
  have hB₀_null : μ B₀ = 0 := by
    have hle := hμ.measure_closedEBall_le x (r := 0) le_top
    rw [ENNReal.zero_rpow_of_pos hγ_pos, mul_zero] at hle
    exact le_bot_iff.mp hle
  let S : ℕ → Set E := fun k ↦
    Metric.closedEBall x ((2 : ℝ≥0∞)⁻¹ ^ k) \ Metric.closedEBall x ((2 : ℝ≥0∞)⁻¹ ^ (k + 1))
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦
    Metric.isClosed_closedEBall.measurableSet.diff Metric.isClosed_closedEBall.measurableSet
  have hcov : B ⊆ B₀ ∪ ⋃ k : ℕ, S k := by
    intro y hy
    rcases eq_or_ne (edist y x) 0 with hy0 | hy0
    · exact Or.inl (by simp [B₀, hy0])
    · obtain ⟨k, hlo, hhi⟩ := exists_dyadic_shell_of_edist_le_one hy hy0
      exact Or.inr (mem_iUnion.mpr ⟨k, hhi, not_le.mpr hlo⟩)
  have hshell : ∀ k : ℕ, ∫⁻ y in S k, rieszEnergyKernel β x y ∂μ ≤
      (C * (2 : ℝ≥0∞) ^ β) * (ENNReal.ofReal ((2 : ℝ) ^ (β - γ))) ^ k := by
    intro k
    have hval : ∀ y ∈ S k, rieszEnergyKernel β x y ≤
        (2 : ℝ≥0∞) ^ β * (ENNReal.ofReal ((2 : ℝ) ^ β)) ^ k := by
      intro y hy
      have hy_gt : (2 : ℝ≥0∞)⁻¹ ^ (k + 1) < edist x y := by
        rw [edist_comm]; exact not_le.mp hy.2
      have hpow_ge : ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) ^ β ≤ edist x y ^ β :=
        ENNReal.rpow_le_rpow hy_gt.le hβ
      have hinv_eq : (((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) ^ β)⁻¹ =
          (2 : ℝ≥0∞) ^ β * (ENNReal.ofReal ((2 : ℝ) ^ β)) ^ k := by
        rw [← ENNReal.rpow_neg, inv_pow_two_rpow_eq, neg_neg, pow_succ',
          ← ENNReal.ofReal_rpow_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
      rw [rieszEnergyKernel_apply, ENNReal.rpow_neg]
      exact (ENNReal.inv_le_inv.mpr hpow_ge).trans_eq hinv_eq
    have hmeas_le : μ (S k) ≤ C * (ENNReal.ofReal ((2 : ℝ) ^ (-γ))) ^ k := by
      refine (measure_mono sdiff_subset).trans ((hμ.measure_closedEBall_le x le_top).trans_eq ?_)
      rw [inv_pow_two_rpow_eq]
    calc ∫⁻ y in S k, rieszEnergyKernel β x y ∂μ
        ≤ ∫⁻ _ in S k, (2 : ℝ≥0∞) ^ β * (ENNReal.ofReal ((2 : ℝ) ^ β)) ^ k ∂μ :=
          setLIntegral_mono' (hS_meas k) hval
      _ = ((2 : ℝ≥0∞) ^ β * (ENNReal.ofReal ((2 : ℝ) ^ β)) ^ k) * μ (S k) :=
          setLIntegral_const (S k) _
      _ ≤ ((2 : ℝ≥0∞) ^ β * (ENNReal.ofReal ((2 : ℝ) ^ β)) ^ k) *
            (C * (ENNReal.ofReal ((2 : ℝ) ^ (-γ))) ^ k) := mul_le_mul_right hmeas_le _
      _ = (C * (2 : ℝ≥0∞) ^ β) *
            (ENNReal.ofReal ((2 : ℝ) ^ β) * ENNReal.ofReal ((2 : ℝ) ^ (-γ))) ^ k := by
          rw [mul_pow]; ring
      _ = (C * (2 : ℝ≥0∞) ^ β) * (ENNReal.ofReal ((2 : ℝ) ^ (β - γ))) ^ k := by
          congr 2
          rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add zero_lt_two, sub_eq_add_neg]
  have hin : ∫⁻ y in B, rieszEnergyKernel β x y ∂μ ≤
      C * (2 : ℝ≥0∞) ^ β * (1 - ENNReal.ofReal ((2 : ℝ) ^ (β - γ)))⁻¹ := by
    calc ∫⁻ y in B, rieszEnergyKernel β x y ∂μ
        ≤ ∫⁻ y in B₀ ∪ ⋃ k : ℕ, S k, rieszEnergyKernel β x y ∂μ := lintegral_mono_set hcov
      _ ≤ ∫⁻ y in B₀, rieszEnergyKernel β x y ∂μ +
            ∫⁻ y in ⋃ k : ℕ, S k, rieszEnergyKernel β x y ∂μ := lintegral_union_le _ _ _
      _ ≤ ∑' k : ℕ, ∫⁻ y in S k, rieszEnergyKernel β x y ∂μ := by
          rw [setLIntegral_measure_zero B₀ _ hB₀_null, zero_add]
          exact lintegral_iUnion_le _ _
      _ ≤ ∑' k : ℕ, (C * (2 : ℝ≥0∞) ^ β) * (ENNReal.ofReal ((2 : ℝ) ^ (β - γ))) ^ k :=
          tsum_le_tsum hshell
      _ = (C * (2 : ℝ≥0∞) ^ β) * (1 - ENNReal.ofReal ((2 : ℝ) ^ (β - γ)))⁻¹ := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  exact (add_le_add hin hout).trans_eq (add_comm _ _)

/-- Any finite global `(γ, C, ⊤)`-Frostman measure has finite Riesz `β`-energy whenever
`0 ≤ β < γ`. -/
theorem IsFrostmanMeasure.rieszKernelEnergy_lt_top
    {E : Type*} [PseudoEMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ]
    {γ β : ℝ} (hβ : 0 ≤ β) (hβγ : β < γ)
    {C : ℝ≥0∞} (hμ : IsFrostmanMeasure μ γ C ⊤) :
    rieszKernelEnergy μ β < ⊤ := by
  let M : ℝ≥0∞ := μ univ + C * (2 : ℝ≥0∞) ^ β * (1 - ENNReal.ofReal ((2 : ℝ) ^ (β - γ)))⁻¹
  have hpow_lt : ENNReal.ofReal ((2 : ℝ) ^ (β - γ)) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hβγ))
  have hinv_top : (1 - ENNReal.ofReal ((2 : ℝ) ^ (β - γ)))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hpow_lt).ne'
  have hM_top : M < ⊤ := ENNReal.add_lt_top.mpr ⟨measure_lt_top μ univ, ENNReal.mul_lt_top
    (ENNReal.mul_lt_top hμ.const_ne_top.lt_top
      (ENNReal.rpow_lt_top_of_nonneg hβ ENNReal.ofNat_ne_top))
    hinv_top.lt_top⟩
  calc rieszKernelEnergy μ β
      ≤ ∫⁻ _ : E, M ∂μ :=
        lintegral_mono (lintegral_rieszEnergyKernel_le_of_isFrostmanMeasure hβ hβγ hμ)
    _ = M * μ univ := lintegral_const M
    _ < ⊤ := ENNReal.mul_lt_top hM_top (measure_lt_top μ univ)

end FrostmanEnergyBound

section FrostmanEquivalence

/-- **Frostman's theorem (converse bound on `EuclideanSpace ℝ (Fin n)`)**: if `A` is analytic and
`ENNReal.ofReal β < dimH A`, then `0 < rieszCapacity β A` (including `β < 0`). -/
theorem rieszCapacity_pos_of_ofReal_lt_dimH {n : ℕ} {β : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : AnalyticSet A) (hdim : ENNReal.ofReal β < dimH A) :
    0 < rieszCapacity β A := by
  by_cases hβ : β < 0
  · have hAne : A.Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty.mp hemp, dimH_empty] at hdim
      exact not_lt_of_ge zero_le hdim
    rw [rieszCapacity_of_neg_of_nonempty hβ hAne]
    exact ENNReal.zero_lt_top
  · have hβ0 : 0 ≤ β := not_lt.mp hβ
    obtain ⟨g, hβg, hgdim⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hdim
    have hg_pos : 0 < (g : ℝ) := by
      exact_mod_cast (zero_le.trans_lt hβg)
    have hβ_lt_g : β < (g : ℝ) := by
      rw [← ENNReal.ofReal_coe_nnreal] at hβg
      exact (ENNReal.ofReal_lt_ofReal_iff hg_pos).mp hβg
    have hH_pos : 0 < μH[(g : ℝ)] A := by
      rw [hausdorffMeasure_of_lt_dimH hgdim]; exact ENNReal.zero_lt_top
    obtain ⟨μ, C, hfin, hμAc, hμApos, hFrost⟩ :=
      exists_frostmanMeasure_of_analyticSet g.coe_nonneg hA hH_pos
    exact rieszCapacity_pos_of_exists_measure hμAc hμApos
      (hFrost.rieszKernelEnergy_lt_top hβ0 hβ_lt_g)

/-- **Frostman's theorem on `EuclideanSpace ℝ (Fin n)` (`iSup` over `ℝ≥0`)**: the Hausdorff
dimension of any analytic set `A` equals
`⨆ (β : ℝ≥0) (_ : 0 < rieszCapacity (β : ℝ) A), (β : ℝ≥0∞)`. -/
theorem dimH_eq_iSup_rieszCapacity_pos {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : AnalyticSet A) :
    dimH A = ⨆ (β : ℝ≥0) (_ : 0 < rieszCapacity (β : ℝ) A), (β : ℝ≥0∞) := by
  refine le_antisymm ?_ (iSup₂_le fun β hβ ↦ ?_)
  · by_contra! hlt
    obtain ⟨β, hsup_lt, hdim_gt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    have hcap : 0 < rieszCapacity (β : ℝ) A :=
      rieszCapacity_pos_of_ofReal_lt_dimH hA (by simpa using hdim_gt)
    exact (le_iSup₂ β hcap).not_gt hsup_lt
  · simpa using ofReal_le_dimH_of_rieszCapacity_pos hA hβ

/-- **Frostman's theorem on `EuclideanSpace ℝ (Fin n)` (`iSup` over `ℝ`)**. -/
theorem dimH_eq_iSup_ofReal_rieszCapacity_pos {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : AnalyticSet A) :
    dimH A = ⨆ (β : ℝ) (_ : 0 < rieszCapacity β A), ENNReal.ofReal β := by
  refine le_antisymm ?_ (iSup₂_le fun _ hβ ↦ ofReal_le_dimH_of_rieszCapacity_pos hA hβ)
  rw [dimH_eq_iSup_rieszCapacity_pos hA]
  refine iSup₂_le fun β hβ ↦ ?_
  simpa using le_iSup₂ (f := fun b (_ : 0 < rieszCapacity b A) ↦ ENNReal.ofReal b) (β : ℝ) hβ

/-- **Frostman's theorem on `EuclideanSpace ℝ (Fin n)` (`sSup` form)**: the Hausdorff dimension
of any analytic set `A` equals `sSup {ENNReal.ofReal β | (β : ℝ) (_ : 0 < rieszCapacity β A)}`. -/
theorem dimH_eq_sSup_rieszCapacity_pos {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : AnalyticSet A) :
    dimH A = sSup {d : ℝ≥0∞ | ∃ β : ℝ, 0 < rieszCapacity β A ∧ ENNReal.ofReal β = d} := by
  rw [dimH_eq_iSup_ofReal_rieszCapacity_pos hA]
  refine le_antisymm (iSup₂_le fun β hβ ↦ le_sSup (a := ENNReal.ofReal β) ⟨β, hβ, rfl⟩) ?_
  exact sSup_le fun _ ⟨β, hβ, hd⟩ ↦
    hd ▸ le_iSup₂ (f := fun b (_ : 0 < rieszCapacity b A) ↦ ENNReal.ofReal b) β hβ

/-- Converse Frostman bound transported along any `IsometryEquiv` to `EuclideanSpace ℝ (Fin n)`. -/
theorem rieszCapacity_pos_of_ofReal_lt_dimH_of_isometryEquiv {E : Type*} {n : ℕ}
    [EMetricSpace E] [MeasurableSpace E] [BorelSpace E] (e : E ≃ᵢ EuclideanSpace ℝ (Fin n))
    {β : ℝ} {A : Set E} (hA : AnalyticSet A) (hdim : ENNReal.ofReal β < dimH A) :
    0 < rieszCapacity β A := by
  rw [← rieszCapacity_image_isometryEquiv e]
  exact rieszCapacity_pos_of_ofReal_lt_dimH (hA.image_of_continuous e.continuous)
    (by simpa [e.dimH_image A] using hdim)

/-- Main Frostman equivalence (`iSup` over `ℝ≥0`) transported along any `IsometryEquiv` to
`EuclideanSpace ℝ (Fin n)`. -/
theorem dimH_eq_iSup_rieszCapacity_pos_of_isometryEquiv {E : Type*} {n : ℕ}
    [EMetricSpace E] [MeasurableSpace E] [BorelSpace E] (e : E ≃ᵢ EuclideanSpace ℝ (Fin n))
    {A : Set E} (hA : AnalyticSet A) :
    dimH A = ⨆ (β : ℝ≥0) (_ : 0 < rieszCapacity (β : ℝ) A), (β : ℝ≥0∞) := by
  have h1 := dimH_eq_iSup_rieszCapacity_pos (hA.image_of_continuous e.continuous)
  simpa [e.dimH_image A, rieszCapacity_image_isometryEquiv e] using h1

/-- Main Frostman equivalence (`sSup` form) transported along any `IsometryEquiv` to
`EuclideanSpace ℝ (Fin n)`. -/
theorem dimH_eq_sSup_rieszCapacity_pos_of_isometryEquiv {E : Type*} {n : ℕ}
    [EMetricSpace E] [MeasurableSpace E] [BorelSpace E] (e : E ≃ᵢ EuclideanSpace ℝ (Fin n))
    {A : Set E} (hA : AnalyticSet A) :
    dimH A = sSup {d : ℝ≥0∞ | ∃ β : ℝ, 0 < rieszCapacity β A ∧ ENNReal.ofReal β = d} := by
  have h1 := dimH_eq_sSup_rieszCapacity_pos (hA.image_of_continuous e.continuous)
  simpa [e.dimH_image A, rieszCapacity_image_isometryEquiv e] using h1

/-- Converse Frostman bound transported along any `LinearIsometryEquiv` to
`EuclideanSpace ℝ (Fin n)`. -/
theorem rieszCapacity_pos_of_ofReal_lt_dimH_of_linearIsometryEquiv {E : Type*} {n : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) {β : ℝ} {A : Set E} (hA : AnalyticSet A)
    (hdim : ENNReal.ofReal β < dimH A) :
    0 < rieszCapacity β A :=
  rieszCapacity_pos_of_ofReal_lt_dimH_of_isometryEquiv e.toIsometryEquiv hA hdim

/-- Main Frostman equivalence (`iSup` over `ℝ≥0`) transported along any `LinearIsometryEquiv` to
`EuclideanSpace ℝ (Fin n)`. -/
theorem dimH_eq_iSup_rieszCapacity_pos_of_linearIsometryEquiv {E : Type*} {n : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) {A : Set E} (hA : AnalyticSet A) :
    dimH A = ⨆ (β : ℝ≥0) (_ : 0 < rieszCapacity (β : ℝ) A), (β : ℝ≥0∞) :=
  dimH_eq_iSup_rieszCapacity_pos_of_isometryEquiv e.toIsometryEquiv hA

/-- Main Frostman equivalence (`sSup` form) transported along any `LinearIsometryEquiv` to
`EuclideanSpace ℝ (Fin n)`. -/
theorem dimH_eq_sSup_rieszCapacity_pos_of_linearIsometryEquiv {E : Type*} {n : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) {A : Set E} (hA : AnalyticSet A) :
    dimH A = sSup {d : ℝ≥0∞ | ∃ β : ℝ, 0 < rieszCapacity β A ∧ ENNReal.ofReal β = d} :=
  dimH_eq_sSup_rieszCapacity_pos_of_isometryEquiv e.toIsometryEquiv hA

/-- Converse Frostman bound on any finite-dimensional real inner product space `E`. -/
theorem rieszCapacity_pos_of_ofReal_lt_dimH_of_innerProductSpace {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {β : ℝ} {A : Set E} (hA : AnalyticSet A)
    (hdim : ENNReal.ofReal β < dimH A) :
    0 < rieszCapacity β A :=
  rieszCapacity_pos_of_ofReal_lt_dimH_of_linearIsometryEquiv
    (stdOrthonormalBasis ℝ E).repr hA hdim

/-- Main Frostman equivalence (`iSup` over `ℝ≥0`) on any finite-dimensional real inner product
space `E`. -/
theorem dimH_eq_iSup_rieszCapacity_pos_of_innerProductSpace {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {A : Set E} (hA : AnalyticSet A) :
    dimH A = ⨆ (β : ℝ≥0) (_ : 0 < rieszCapacity (β : ℝ) A), (β : ℝ≥0∞) :=
  dimH_eq_iSup_rieszCapacity_pos_of_linearIsometryEquiv (stdOrthonormalBasis ℝ E).repr hA

/-- Main Frostman equivalence (`sSup` form) on any finite-dimensional real inner product
space `E`. -/
theorem dimH_eq_sSup_rieszCapacity_pos_of_innerProductSpace {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {A : Set E} (hA : AnalyticSet A) :
    dimH A = sSup {d : ℝ≥0∞ | ∃ β : ℝ, 0 < rieszCapacity β A ∧ ENNReal.ofReal β = d} :=
  dimH_eq_sSup_rieszCapacity_pos_of_linearIsometryEquiv (stdOrthonormalBasis ℝ E).repr hA

/-- Canonical linear isometry equivalence identifying `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))`
with `EuclideanSpace ℝ (Fin (d + 1))` by prepending the real coordinate via `Fin.cons`. -/
noncomputable def lpProdEuclideanEquiv (d : ℕ) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toLinearEquiv :=
    { toFun := fun p ↦ WithLp.toLp 2 (@Fin.cons d (fun _ ↦ ℝ) p.ofLp.1 p.ofLp.2.ofLp)
      map_add' := fun p q ↦ by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
      map_smul' := fun c p ↦ by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
      invFun := fun x ↦ WithLp.toLp 2 (x.ofLp 0, WithLp.toLp 2 (Fin.tail x.ofLp))
      left_inv := fun p ↦ by apply WithLp.ofLp_injective 2; ext <;> simp
      right_inv := fun x ↦ by
        ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [Fin.tail] }
  norm_map' := fun p ↦ by
    let v : EuclideanSpace ℝ (Fin (d + 1)) :=
      WithLp.toLp 2 (@Fin.cons d (fun _ ↦ ℝ) p.ofLp.1 p.ofLp.2.ofLp)
    have hsq : ‖v‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp only [v, Fin.cons_zero, Fin.cons_succ, Real.norm_eq_abs, sq_abs]
      rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    change ‖v‖ = ‖p‖
    nlinarith [norm_nonneg v, norm_nonneg p]

/-- Forward evaluation of `MeasureTheory.lpProdEuclideanEquiv`. -/
@[simp]
theorem lpProdEuclideanEquiv_apply (d : ℕ) (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :
    lpProdEuclideanEquiv d p = WithLp.toLp 2 (@Fin.cons d (fun _ ↦ ℝ) p.ofLp.1 p.ofLp.2.ofLp) :=
  rfl

/-- Inverse evaluation of `MeasureTheory.lpProdEuclideanEquiv`. -/
@[simp]
theorem lpProdEuclideanEquiv_symm_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    (lpProdEuclideanEquiv d).symm x =
      WithLp.toLp 2 (x.ofLp 0, WithLp.toLp 2 (Fin.tail x.ofLp)) := rfl

/-- Converse Frostman bound on `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))`. -/
theorem rieszCapacity_pos_of_ofReal_lt_dimH_prod {d : ℕ} {β : ℝ}
    {A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hA : AnalyticSet A)
    (hdim : ENNReal.ofReal β < dimH A) :
    0 < rieszCapacity β A :=
  rieszCapacity_pos_of_ofReal_lt_dimH_of_linearIsometryEquiv (lpProdEuclideanEquiv d) hA hdim

/-- Main Frostman equivalence (`iSup` over `ℝ≥0`) on `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))`. -/
theorem dimH_eq_iSup_rieszCapacity_pos_prod {d : ℕ}
    {A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hA : AnalyticSet A) :
    dimH A = ⨆ (β : ℝ≥0) (_ : 0 < rieszCapacity (β : ℝ) A), (β : ℝ≥0∞) :=
  dimH_eq_iSup_rieszCapacity_pos_of_linearIsometryEquiv (lpProdEuclideanEquiv d) hA

/-- Main Frostman equivalence (`sSup` form) on `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))`. -/
theorem dimH_eq_sSup_rieszCapacity_pos_prod {d : ℕ}
    {A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hA : AnalyticSet A) :
    dimH A = sSup {d' : ℝ≥0∞ | ∃ β : ℝ, 0 < rieszCapacity β A ∧ ENNReal.ofReal β = d'} :=
  dimH_eq_sSup_rieszCapacity_pos_of_linearIsometryEquiv (lpProdEuclideanEquiv d) hA

end FrostmanEquivalence

/-! ### 4. Concrete `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

private noncomputable def realToEuclideanOne : ℝ → EuclideanSpace ℝ (Fin 1) :=
  fun t ↦ WithLp.toLp 2 (fun _ ↦ t)

private lemma isometry_realToEuclideanOne : Isometry realToEuclideanOne :=
  Isometry.of_dist_eq fun a b ↦ by
    rw [EuclideanSpace.dist_eq]
    simp [realToEuclideanOne, Real.sqrt_sq_eq_abs, Real.dist_eq]

private lemma image_Icc_realToEuclideanOne :
    realToEuclideanOne '' Icc (0 : ℝ) 1 =
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} := by
  ext x
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ht
  · intro hx; exact ⟨x 0, hx, by ext i; rw [Fin.eq_zero i]; rfl⟩

private lemma dimH_unitInterval_euclideanOne :
    dimH {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} = 1 := by
  rw [← image_Icc_realToEuclideanOne, isometry_realToEuclideanOne.dimH_image]
  have hint : (interior (Icc (0 : ℝ) 1)).Nonempty :=
    ⟨1 / 2, by rw [interior_Icc]; exact ⟨by norm_num, by norm_num⟩⟩
  simpa [Module.finrank_self] using Real.dimH_of_nonempty_interior hint

/-- Positive witness on `EuclideanSpace ℝ (Fin 1)`: for every `β < 1`, the compact unit interval
`{x | x 0 ∈ [0, 1]}` has strictly positive Riesz `β`-capacity. -/
theorem rieszCapacity_unitInterval_euclideanOne_pos {β : ℝ} (hβ : β < 1) :
    0 < rieszCapacity β {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} := by
  have hK : IsCompact {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} :=
    image_Icc_realToEuclideanOne ▸ isCompact_Icc.image isometry_realToEuclideanOne.continuous
  have hdim : ENNReal.ofReal β < dimH {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} := by
    rw [dimH_unitInterval_euclideanOne, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hβ
  exact rieszCapacity_pos_of_ofReal_lt_dimH hK.measurableSet.analyticSet hdim

/-- Concrete positive witness on `EuclideanSpace ℝ (Fin 1)`: `0 < rieszCapacity (1 / 2) [0, 1]`. -/
theorem rieszCapacity_half_unitInterval_euclideanOne_pos :
    0 < rieszCapacity (1 / 2) {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} :=
  rieszCapacity_unitInterval_euclideanOne_pos (by norm_num)

/-- Threshold sharpness witness on `EuclideanSpace ℝ (Fin 1)`: for every `β > 1`, the unit
interval `{x | x 0 ∈ [0, 1]}` has Riesz `β`-capacity `0`. -/
theorem rieszCapacity_unitInterval_euclideanOne_eq_zero {β : ℝ} (hβ : 1 < β) :
    rieszCapacity β {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  by_contra! hpos
  have hK : IsCompact {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} :=
    image_Icc_realToEuclideanOne ▸ isCompact_Icc.image isometry_realToEuclideanOne.continuous
  have hle := ofReal_le_dimH_of_rieszCapacity_pos hK.measurableSet.analyticSet hpos
  rw [dimH_unitInterval_euclideanOne, ← ENNReal.ofReal_one] at hle
  have hle' : β ≤ 1 := (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle
  linarith

/-- Negative witness on `EuclideanSpace ℝ (Fin 1)`: the singleton `{0}` has Riesz `1`-capacity
equal to `0`. -/
theorem rieszCapacity_one_singleton_zero_euclideanOne :
    rieszCapacity 1 ({(0 : EuclideanSpace ℝ (Fin 1))} : Set _) = 0 :=
  rieszCapacity_singleton_eq_zero zero_lt_one 0

/-- Positive witness on `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))`: the unit segment
`[0, 1] × {0}` has strictly positive Riesz `(1 / 2)`-capacity. -/
theorem rieszCapacity_prod_segment_pos :
    0 < rieszCapacity (1 / 2)
      {p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)) | p.ofLp.1 ∈ Icc (0 : ℝ) 1 ∧ p.ofLp.2 = 0} := by
  let f : ℝ → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)) := fun t ↦ WithLp.toLp 2 (t, 0)
  have hf_iso : Isometry f := Isometry.of_dist_eq fun a b ↦ by
    rw [dist_eq_norm, Real.dist_eq]
    have hsub : f a - f b = WithLp.toLp 2 (a - b, (0 : EuclideanSpace ℝ (Fin 1))) := by
      apply WithLp.ofLp_injective 2
      simp [f]
    have hsq : ‖f a - f b‖ ^ 2 = |a - b| ^ 2 := by
      rw [hsub, WithLp.prod_norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg (f a - f b), abs_nonneg (a - b)]
  have himg : f '' Icc (0 : ℝ) 1 =
      {p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)) | p.ofLp.1 ∈ Icc (0 : ℝ) 1 ∧ p.ofLp.2 = 0} := by
    ext p
    simp only [mem_image, mem_ofPred_eq, f]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨ht, rfl⟩
    · rintro ⟨hp1, hp2⟩
      refine ⟨p.ofLp.1, hp1, ?_⟩
      apply WithLp.ofLp_injective 2
      exact Prod.ext rfl hp2.symm
  have hK : IsCompact
      {p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)) | p.ofLp.1 ∈ Icc (0 : ℝ) 1 ∧ p.ofLp.2 = 0} :=
    himg ▸ isCompact_Icc.image hf_iso.continuous
  have hdim : dimH
      {p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)) | p.ofLp.1 ∈ Icc (0 : ℝ) 1 ∧ p.ofLp.2 = 0} =
      1 := by
    rw [← himg, hf_iso.dimH_image]
    have hint : (interior (Icc (0 : ℝ) 1)).Nonempty :=
      ⟨1 / 2, by rw [interior_Icc]; exact ⟨by norm_num, by norm_num⟩⟩
    simpa [Module.finrank_self] using Real.dimH_of_nonempty_interior hint
  have hlt : ENNReal.ofReal (1 / 2 : ℝ) < dimH
      {p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)) | p.ofLp.1 ∈ Icc (0 : ℝ) 1 ∧ p.ofLp.2 = 0} := by
    rw [hdim, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  exact rieszCapacity_pos_of_ofReal_lt_dimH_prod hK.measurableSet.analyticSet hlt

/-- Negative witness on `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))`: the singleton `{0}` has
Riesz `1`-capacity equal to `0`. -/
theorem rieszCapacity_prod_singleton_zero_eq_zero :
    rieszCapacity 1 ({(0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)))} : Set _) = 0 :=
  rieszCapacity_singleton_eq_zero zero_lt_one 0

end Witnesses

end MeasureTheory

