/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Commutant
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Eigenspace

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Essential Range and Spectrum of `L²` Multiplication Operators

For a map `f : α → β` from a measurable space `(α, μ)` into a topological space `β`, the essential
range `MeasureTheory.essRange f μ` is the set of points `y : β` every neighborhood of which has
preimage of nonzero `μ`-measure. We develop the topological and measure-theoretic API of
`MeasureTheory.essRange`, connect it to `MeasureTheory.Measure.support` of the pushforward measure
`μ.map f`, establish conull membership and closed-set containment characterizations on
second-countable spaces, and identify the complex algebra spectrum of both `a : Lp ℂ ∞ μ` and the
associated `L²` multiplication operator `MeasureTheory.Lp.multiplicationOperator (E := ℂ) a` on a
sigma-finite measure space with `MeasureTheory.essRange a μ`.

## Main declarations

* `MeasureTheory.essRange`: the essential range `{y : β | ∀ U ∈ 𝓝 y, μ (f ⁻¹' U) ≠ 0}` of `f`
  with respect to `μ`.
* `MeasureTheory.essRange_def`, `MeasureTheory.mem_essRange_iff`,
  `MeasureTheory.notMem_essRange_iff`, `MeasureTheory.mem_essRange_iff_open`,
  `MeasureTheory.notMem_essRange_iff_open`, `MeasureTheory.mem_essRange_iff_ball`,
  `MeasureTheory.notMem_essRange_iff_ball`: neighborhood, open-set, and metric-ball
  characterizations of membership in `MeasureTheory.essRange`.
* `MeasureTheory.essRange_zero`, `MeasureTheory.essRange_congr_ae`,
  `MeasureTheory.isClosed_essRange`, `MeasureTheory.essRange_mono_measure`,
  `MeasureTheory.essRange_subset_of_ae`, `MeasureTheory.essRange_const`: basic properties of
  `MeasureTheory.essRange` valid on arbitrary topological targets.
* `MeasureTheory.essRange_eq_support_map`: identification `essRange f μ = (μ.map f).support` for
  almost-everywhere measurable maps into spaces with measurable open sets.
* `MeasureTheory.ae_mem_essRange`, `MeasureTheory.essRange_subset_iff_ae`,
  `MeasureTheory.essRange_nonempty`, `MeasureTheory.essRange_complex_ofReal`: conull membership,
  closed-set characterization, nonemptiness on nonzero measures, and real-to-complex compatibility.
* `MeasureTheory.Lp.spectrum_Infty_eq_essRange`, `MeasureTheory.Lp.spectrum_Infty_ofReal`,
  `MeasureTheory.Lp.spectrum_Infty_subset_iff_ae`: exact identification of `spectrum ℂ a` for
  `a : Lp ℂ ∞ μ` on arbitrary measure spaces.
* `MeasureTheory.Lp.multiplicationOperatorStarAlgHom`,
  `MeasureTheory.Lp.multiplicationOperatorStarAlgHom_apply`,
  `MeasureTheory.Lp.isometry_multiplicationOperatorStarAlgHom`: the unital `ℂ`-⋆-algebra
  homomorphism upgrading `Lp.multiplicationOperator (E := ℂ)` and its isometric property on
  sigma-finite measure spaces.
* `MeasureTheory.Lp.spectrum_multiplicationOperator`,
  `MeasureTheory.Lp.spectrum_multiplicationOperator_ofReal`,
  `MeasureTheory.Lp.spectrum_multiplicationOperator_subset_iff_ae`: exact spectrum
  `spectrum ℂ (Lp.multiplicationOperator (E := ℂ) a) = essRange a μ` on sigma-finite measure spaces
  and its real-symbol and closed-set corollaries.
* `MeasureTheory.Lp.boolIndicatorSymbol`, `MeasureTheory.Lp.boolIndicatorLinfty`,
  `MeasureTheory.Lp.essRange_boolIndicatorSymbol`,
  `MeasureTheory.Lp.spectrum_multiplicationOperator_boolIndicatorLinfty`,
  `MeasureTheory.Lp.spectrum_multiplicationOperator_one_count_bool`,
  `MeasureTheory.Lp.spectrum_multiplicationOperator_boolIndicatorLinfty_ne_one`: concrete
  two-point and constant-symbol spectral benchmarks on `(Bool, Measure.count)`.

## References

* M. S. Al Ghafri, Y. Estaremi, M. Z. Gashti, *Isometric and Quasi-isometric weighted
  composition operators*, arXiv:2509.16969 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ENNReal Topology

namespace MeasureTheory

section TopologicalSpace

variable {α β : Type*} [MeasurableSpace α] [TopologicalSpace β]

/-- The essential range of `f` with respect to `μ`: the set of points `y` every neighborhood of
which has preimage of nonzero `μ`-measure. -/
def essRange (f : α → β) (μ : Measure α) : Set β :=
  {y : β | ∀ U ∈ 𝓝 y, μ (f ⁻¹' U) ≠ 0}

/-- Definitional unfolding lemma for `MeasureTheory.essRange`. -/
theorem essRange_def (f : α → β) (μ : Measure α) :
    essRange f μ = {y : β | ∀ U ∈ 𝓝 y, μ (f ⁻¹' U) ≠ 0} := by
  rfl

/-- A point `y` lies in `essRange f μ` if and only if every neighborhood of `y` has preimage of
nonzero `μ`-measure. -/
@[simp, grind =]
theorem mem_essRange_iff {f : α → β} {μ : Measure α} {y : β} :
    y ∈ essRange f μ ↔ ∀ U ∈ 𝓝 y, μ (f ⁻¹' U) ≠ 0 := by
  rfl

/-- A point `y` lies outside `essRange f μ` if and only if some neighborhood of `y` has `μ`-null
preimage under `f`. -/
theorem notMem_essRange_iff {f : α → β} {μ : Measure α} {y : β} :
    y ∉ essRange f μ ↔ ∃ U ∈ 𝓝 y, μ (f ⁻¹' U) = 0 := by
  rw [mem_essRange_iff]
  push Not
  rfl

/-- A point `y` lies outside `essRange f μ` if and only if some open neighborhood of `y` has
`μ`-null preimage under `f`. -/
theorem notMem_essRange_iff_open {f : α → β} {μ : Measure α} {y : β} :
    y ∉ essRange f μ ↔ ∃ U, IsOpen U ∧ y ∈ U ∧ μ (f ⁻¹' U) = 0 := by
  rw [notMem_essRange_iff]
  constructor
  · rintro ⟨V, hV, hμV⟩
    obtain ⟨U, hUV, hUopen, hyU⟩ := mem_nhds_iff.mp hV
    exact ⟨U, hUopen, hyU, measure_mono_null (Set.preimage_mono hUV) hμV⟩
  · rintro ⟨U, hUopen, hyU, hμU⟩
    exact ⟨U, hUopen.mem_nhds hyU, hμU⟩

/-- A point `y` lies in `essRange f μ` if and only if every open neighborhood of `y` has preimage
of nonzero `μ`-measure. -/
theorem mem_essRange_iff_open {f : α → β} {μ : Measure α} {y : β} :
    y ∈ essRange f μ ↔ ∀ U, IsOpen U → y ∈ U → μ (f ⁻¹' U) ≠ 0 := by
  rw [← not_iff_not, notMem_essRange_iff_open]
  push Not
  rfl

/-- The essential range with respect to the zero measure is empty. -/
@[simp]
theorem essRange_zero (f : α → β) : essRange f (0 : Measure α) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ↦
    notMem_essRange_iff.mpr ⟨Set.univ, Filter.univ_mem, rfl⟩

/-- Almost-everywhere equal functions have identical essential ranges. -/
theorem essRange_congr_ae {f g : α → β} {μ : Measure α} (hfg : f =ᵐ[μ] g) :
    essRange f μ = essRange g μ := by
  ext y
  simp only [mem_essRange_iff]
  refine forall₂_congr fun U _ ↦ ?_
  have hpre : (f ⁻¹' U : Set α) =ᵐ[μ] g ⁻¹' U :=
    hfg.mono fun x hx ↦ by simp only [Set.mem_preimage, hx]
  rw [measure_congr hpre]

/-- The essential range of any function is closed. -/
theorem isClosed_essRange (f : α → β) (μ : Measure α) : IsClosed (essRange f μ) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro y hy
  obtain ⟨U, hUopen, hyU, hμU⟩ := notMem_essRange_iff_open.mp hy
  exact ⟨U, fun z hz ↦ notMem_essRange_iff_open.mpr ⟨U, hUopen, hz, hμU⟩, hUopen, hyU⟩

/-- Essential range is monotone under absolute continuity of measures. -/
theorem essRange_mono_measure {f : α → β} {μ ν : Measure α} (h : μ ≪ ν) :
    essRange f μ ⊆ essRange f ν :=
  fun _ hy U hU hνU ↦ hy U hU (h hνU)

/-- Any closed set containing `f x` for `μ`-almost every `x` contains `essRange f μ`. -/
theorem essRange_subset_of_ae {f : α → β} {μ : Measure α} {s : Set β} (hs : IsClosed s)
    (h : ∀ᵐ x ∂μ, f x ∈ s) : essRange f μ ⊆ s := by
  intro y hy
  by_contra hys
  have hnull : μ (f ⁻¹' sᶜ) = 0 := ae_iff.mp h
  exact hy sᶜ (hs.isOpen_compl.mem_nhds hys) hnull

/-- In a `T₁` space, the essential range of a constant function with respect to a nonzero measure
is the corresponding singleton. -/
theorem essRange_const {μ : Measure α} [T1Space β] [NeZero μ] (c : β) :
    essRange (fun _ : α ↦ c) μ = {c} := by
  refine Set.Subset.antisymm
    (essRange_subset_of_ae isClosed_singleton (Filter.Eventually.of_forall fun _ ↦ rfl)) ?_
  rw [Set.singleton_subset_iff, mem_essRange_iff]
  intro U hU
  have hpre : (fun _ : α ↦ c) ⁻¹' U = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ Set.mem_preimage.mpr (mem_of_mem_nhds hU)
  rw [hpre]
  exact mt Measure.measure_univ_eq_zero.mp (NeZero.ne μ)

/-- In a second-countable topological space, `f x` belongs to `essRange f μ` for `μ`-almost every
`x`. -/
theorem ae_mem_essRange [SecondCountableTopology β] (f : α → β) (μ : Measure α) :
    ∀ᵐ x ∂μ, f x ∈ essRange f μ := by
  let S : Set (Set β) := {U : Set β | IsOpen U ∧ μ (f ⁻¹' U) = 0}
  have hcompl : (essRange f μ)ᶜ = ⋃₀ S := by
    ext y
    simp only [Set.mem_compl_iff, notMem_essRange_iff_open, Set.mem_sUnion, Set.mem_ofPred_eq, S]
    tauto
  obtain ⟨T, hTc, hTS, hTU⟩ := TopologicalSpace.isOpen_sUnion_countable S fun _ hU ↦ hU.1
  rw [ae_iff]
  change μ (f ⁻¹' (essRange f μ)ᶜ) = 0
  rw [hcompl, ← hTU, Set.preimage_sUnion]
  exact (measure_biUnion_null_iff hTc).mpr fun U hUT ↦ (hTS hUT).2

/-- In a second-countable topological space, `essRange f μ` is contained in a closed set `s` if and
only if `f x ∈ s` for `μ`-almost every `x`. -/
theorem essRange_subset_iff_ae [SecondCountableTopology β] {f : α → β} {μ : Measure α}
    {s : Set β} (hs : IsClosed s) : essRange f μ ⊆ s ↔ ∀ᵐ x ∂μ, f x ∈ s :=
  ⟨fun hsub ↦ (ae_mem_essRange f μ).mono fun _ hx ↦ hsub hx, essRange_subset_of_ae hs⟩

/-- In a second-countable topological space, the essential range with respect to a nonzero measure
is nonempty. -/
theorem essRange_nonempty [SecondCountableTopology β] {μ : Measure α} [NeZero μ] (f : α → β) :
    (essRange f μ).Nonempty := by
  rw [← Set.ne_empty_iff_nonempty]
  intro hempty
  have hae : ∀ᵐ x ∂μ, False := by
    simpa only [hempty, Set.mem_empty_iff_false] using ae_mem_essRange f μ
  have huniv : μ Set.univ = 0 := by
    simpa only [ae_iff, not_false_eq_true, Set.ofPred_true] using hae
  exact NeZero.ne μ (Measure.measure_univ_eq_zero.mp huniv)

end TopologicalSpace

section PseudoMetricSpace

variable {α β : Type*} [MeasurableSpace α] [PseudoMetricSpace β]

/-- In a pseudometric space, `y` lies in `essRange f μ` if and only if every open ball centered at
`y` has preimage of nonzero `μ`-measure. -/
theorem mem_essRange_iff_ball {f : α → β} {μ : Measure α} {y : β} :
    y ∈ essRange f μ ↔ ∀ ε > 0, μ (f ⁻¹' Metric.ball y ε) ≠ 0 := by
  rw [mem_essRange_iff]
  constructor
  · exact fun hy ε hε ↦ hy _ (Metric.ball_mem_nhds y hε)
  · intro hy U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    exact fun hμU ↦ hy ε hε (measure_mono_null (Set.preimage_mono hball) hμU)

/-- In a pseudometric space, `y` lies outside `essRange f μ` if and only if some open ball centered
at `y` has `μ`-null preimage under `f`. -/
theorem notMem_essRange_iff_ball {f : α → β} {μ : Measure α} {y : β} :
    y ∉ essRange f μ ↔ ∃ ε > 0, μ (f ⁻¹' Metric.ball y ε) = 0 := by
  rw [mem_essRange_iff_ball]
  push Not
  rfl

end PseudoMetricSpace

section SupportBridge

variable {α β : Type*} [MeasurableSpace α] [TopologicalSpace β] [MeasurableSpace β]
  [OpensMeasurableSpace β]

/-- For an almost-everywhere measurable function into a topological space with measurable open sets,
the essential range coincides with the support of the pushforward measure `μ.map f`. -/
theorem essRange_eq_support_map {f : α → β} {μ : Measure α} (hf : AEMeasurable f μ) :
    essRange f μ = (μ.map f).support := by
  ext y
  rw [mem_essRange_iff_open, (nhds_basis_opens y).mem_measureSupport]
  constructor
  · rintro hy U ⟨hyU, hU⟩
    rw [Measure.map_apply_of_aemeasurable hf hU.measurableSet, pos_iff_ne_zero]
    exact hy U hU hyU
  · intro hy U hU hyU
    rw [← pos_iff_ne_zero, ← Measure.map_apply_of_aemeasurable hf hU.measurableSet]
    exact hy U ⟨hyU, hU⟩

end SupportBridge

section ComplexOfReal

variable {α : Type*} [MeasurableSpace α]

/-- Coercing a real-valued function `r : α → ℝ` to `ℂ` maps its essential range via
`Complex.ofReal`. -/
theorem essRange_complex_ofReal (r : α → ℝ) (μ : Measure α) :
    essRange (fun x ↦ (r x : ℂ)) μ = Complex.ofReal '' essRange r μ := by
  have hpre : ∀ (t : ℝ) (ε : ℝ),
      (fun x ↦ (r x : ℂ)) ⁻¹' Metric.ball (t : ℂ) ε = r ⁻¹' Metric.ball t ε := by
    intro t ε
    ext x
    simp only [Set.mem_preimage, Metric.mem_ball, Complex.dist_eq, Real.dist_eq,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  ext z
  constructor
  · intro hz
    have hreal : essRange (fun x ↦ (r x : ℂ)) μ ⊆ {w : ℂ | w.im = 0} :=
      essRange_subset_of_ae (isClosed_eq Complex.continuous_im continuous_const)
        (Filter.Eventually.of_forall fun _ ↦ Complex.ofReal_im _)
    have hzim : z.im = 0 := hreal hz
    have hzre : (z.re : ℂ) = z := Complex.ext rfl hzim.symm
    refine ⟨z.re, ?_, hzre⟩
    rw [← hzre, mem_essRange_iff_ball] at hz
    rw [mem_essRange_iff_ball]
    intro ε hε
    simpa only [hpre] using hz ε hε
  · rintro ⟨t, ht, rfl⟩
    rw [mem_essRange_iff_ball] at ht ⊢
    intro ε hε
    simpa only [hpre] using ht ε hε

end ComplexOfReal

namespace Lp

open ContinuousLinearMap

section LinftySpectrum

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The complex algebra spectrum of `a : Lp ℂ ∞ μ` equals its essential range `essRange a μ`, on
any measure space. -/
theorem spectrum_Infty_eq_essRange (a : Lp ℂ ∞ μ) :
    spectrum ℂ a = essRange a μ := by
  ext z
  rw [← not_iff_not, spectrum.notMem_iff, notMem_essRange_iff_ball]
  constructor
  · intro hu
    obtain ⟨u, hu_eq⟩ := hu
    let b : Lp ℂ ∞ μ := ↑u⁻¹
    have hmul_one : (algebraMap ℂ (Lp ℂ ∞ μ) z - a) * b = 1 := by
      rw [← hu_eq]
      exact u.val_inv
    have hae : ∀ᵐ x ∂μ, (z - a x) * b x = 1 ∧ ‖b x‖ ≤ ‖b‖ := by
      filter_upwards [hmul_one ▸ Lp.coeFn_one (E := ℂ) (μ := μ),
        Lp.coeFn_mul (algebraMap ℂ (Lp ℂ ∞ μ) z - a) b,
        Lp.coeFn_sub (algebraMap ℂ (Lp ℂ ∞ μ) z) a,
        Lp.coeFn_algebraMap (R := ℂ) (μ := μ) z,
        Lp.ae_norm_le_norm_top b] with x h1 hmul hsub halg hbnorm
      refine ⟨?_, hbnorm⟩
      have lhs_eq : ((algebraMap ℂ (Lp ℂ ∞ μ) z - a) * b) x = (z - a x) * b x := by
        rw [hmul, Pi.mul_apply, hsub, Pi.sub_apply, halg, Algebra.algebraMap_self_apply]
      rw [← lhs_eq, h1, Pi.one_apply]
    have hpos : 0 < ‖b‖ + 1 := by positivity
    refine ⟨(‖b‖ + 1)⁻¹, inv_pos.mpr hpos, ?_⟩
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae] with x ⟨hx1, hxnorm⟩ hxball
    rw [Set.mem_preimage, Metric.mem_ball, dist_comm, Complex.dist_eq] at hxball
    have h1 : (1 : ℝ) = ‖(z - a x) * b x‖ := by rw [hx1, norm_one]
    have hlt : ‖(z - a x) * b x‖ < 1 := calc
      ‖(z - a x) * b x‖ = ‖z - a x‖ * ‖b x‖ := norm_mul _ _
      _ ≤ ‖z - a x‖ * (‖b‖ + 1) := by
          gcongr
          linarith
      _ < (‖b‖ + 1)⁻¹ * (‖b‖ + 1) := mul_lt_mul_of_pos_right hxball hpos
      _ = 1 := inv_mul_cancel₀ hpos.ne'
    exact lt_irrefl (1 : ℝ) (h1.trans_lt hlt)
  · rintro ⟨ε, hε, hε0⟩
    have hae : ∀ᵐ x ∂μ, ε ≤ ‖z - a x‖ := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hε0] with x hx
      rw [Set.mem_preimage, Metric.mem_ball, dist_comm, Complex.dist_eq, not_lt] at hx
      exact hx
    have hg_meas : AEStronglyMeasurable (fun x ↦ (z - a x)⁻¹) μ :=
      (aestronglyMeasurable_const.sub (Lp.aestronglyMeasurable a)).inv₀
    have hg_mem : MemLp (fun x ↦ (z - a x)⁻¹) ∞ μ := by
      refine memLp_top_of_bound hg_meas ε⁻¹ ?_
      filter_upwards [hae] with x hx
      rw [norm_inv]
      exact inv_anti₀ hε hx
    let b : Lp ℂ ∞ μ := hg_mem.toLp (fun x ↦ (z - a x)⁻¹)
    refine IsUnit.of_mul_eq_one b ?_
    apply Lp.ext
    filter_upwards [Lp.coeFn_mul (algebraMap ℂ (Lp ℂ ∞ μ) z - a) b,
      Lp.coeFn_sub (algebraMap ℂ (Lp ℂ ∞ μ) z) a,
      Lp.coeFn_algebraMap (R := ℂ) (μ := μ) z,
      hg_mem.coeFn_toLp,
      Lp.coeFn_one (E := ℂ) (μ := μ),
      hae] with x hmul hsub halg hb h1 hx
    have hne : z - a x ≠ 0 := norm_pos_iff.mp (hε.trans_le hx)
    rw [hmul, Pi.mul_apply, hsub, Pi.sub_apply, halg, Algebra.algebraMap_self_apply, hb, h1,
      Pi.one_apply, mul_inv_cancel₀ hne]

/-- The spectrum in `Lp ℂ ∞ μ` of an essentially bounded real symbol coerced to `ℂ` is the image of
its real essential range under `Complex.ofReal`. -/
theorem spectrum_Infty_ofReal {r : α → ℝ} (hr : MemLp (fun x ↦ (r x : ℂ)) ∞ μ) :
    spectrum ℂ (hr.toLp (fun x ↦ (r x : ℂ))) = Complex.ofReal '' essRange r μ := by
  rw [spectrum_Infty_eq_essRange, essRange_congr_ae hr.coeFn_toLp, essRange_complex_ofReal]

/-- The spectrum of `a : Lp ℂ ∞ μ` is contained in a closed set `s ⊆ ℂ` if and only if `a x ∈ s`
for `μ`-almost every `x`. -/
theorem spectrum_Infty_subset_iff_ae {a : Lp ℂ ∞ μ} {s : Set ℂ} (hs : IsClosed s) :
    spectrum ℂ a ⊆ s ↔ ∀ᵐ x ∂μ, a x ∈ s := by
  rw [spectrum_Infty_eq_essRange, essRange_subset_iff_ae hs]

end LinftySpectrum

section MultiplicationSpectrum

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The unital `ℂ`-⋆-algebra homomorphism sending a symbol `a : Lp ℂ ∞ μ` to its multiplication
operator `Lp.multiplicationOperator (E := ℂ) a` on `Lp ℂ 2 μ`. -/
def multiplicationOperatorStarAlgHom : Lp ℂ ∞ μ →⋆ₐ[ℂ] (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) where
  toFun := multiplicationOperator (E := ℂ)
  map_one' := by
    rw [← map_one (algebraMap ℂ (Lp ℂ ∞ μ)), multiplicationOperator_algebraMap, one_smul]
    rfl
  map_mul' a b := (multiplicationOperator_comp_multiplicationOperator (E := ℂ) a b).symm
  map_zero' := multiplicationOperator_zero
  map_add' := multiplicationOperator_add
  commutes' c := by
    rw [multiplicationOperator_algebraMap, Algebra.algebraMap_eq_smul_one]
    rfl
  map_star' a := by
    rw [ContinuousLinearMap.star_eq_adjoint, adjoint_multiplicationOperator]

/-- Applying `multiplicationOperatorStarAlgHom` yields `Lp.multiplicationOperator (E := ℂ)`. -/
@[simp]
theorem multiplicationOperatorStarAlgHom_apply (a : Lp ℂ ∞ μ) :
    multiplicationOperatorStarAlgHom a = multiplicationOperator (E := ℂ) a := by
  rfl

/-- On a sigma-finite measure space, `multiplicationOperatorStarAlgHom` is an isometry from
`Lp ℂ ∞ μ` into `Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ`. -/
theorem isometry_multiplicationOperatorStarAlgHom [SigmaFinite μ] :
    Isometry (multiplicationOperatorStarAlgHom (μ := μ)) :=
  AddMonoidHomClass.isometry_of_norm multiplicationOperatorStarAlgHom fun a ↦ by
    simp only [multiplicationOperatorStarAlgHom_apply, norm_multiplicationOperator]

/-- On a sigma-finite measure space, the complex spectrum of the `L²` scalar multiplication operator
`Lp.multiplicationOperator (E := ℂ) a` equals the essential range `essRange a μ`. -/
theorem spectrum_multiplicationOperator [SigmaFinite μ] (a : Lp ℂ ∞ μ) :
    spectrum ℂ (Lp.multiplicationOperator (E := ℂ) (p := 2) a) = essRange a μ := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [← spectrum_Infty_eq_essRange]
    exact AlgHom.spectrum_apply_subset multiplicationOperatorStarAlgHom.toAlgHom a
  · intro z hz
    rw [spectrum.mem_iff]
    intro hu
    obtain ⟨u, hu_eq⟩ := hu
    let B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := ↑u⁻¹
    let c : Lp ℂ ∞ μ := algebraMap ℂ (Lp ℂ ∞ μ) z - a
    have hmc : multiplicationOperator (E := ℂ) (p := 2) c =
        algebraMap ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) z -
          multiplicationOperator (E := ℂ) (p := 2) a := by
      simpa only [multiplicationOperatorStarAlgHom_apply, AlgHomClass.commutes] using
        map_sub multiplicationOperatorStarAlgHom (algebraMap ℂ (Lp ℂ ∞ μ) z) a
    have hleft : ∀ f : Lp ℂ 2 μ, B (multiplicationOperator (E := ℂ) c f) = f := by
      intro f
      have hcomp : B * multiplicationOperator (E := ℂ) c = 1 := by
        rw [hmc, ← hu_eq]
        exact u.inv_val
      exact DFunLike.congr_fun hcomp f
    have hBpos : 0 < ‖B‖ + 1 := by positivity
    set ε : ℝ := (‖B‖ + 1)⁻¹
    have hε : 0 < ε := inv_pos.mpr hBpos
    have hμs : μ (a ⁻¹' Metric.ball z ε) ≠ 0 := mem_essRange_iff_ball.mp hz ε hε
    have hs : MeasurableSet (a ⁻¹' Metric.ball z ε) :=
      (Lp.stronglyMeasurable a).measurable Metric.isOpen_ball.measurableSet
    obtain ⟨t, ht, hts, hμt_pos, hμt_top⟩ :=
      Measure.exists_subset_measure_lt_top hs (pos_iff_ne_zero.mpr hμs)
    let f : Lp ℂ 2 μ := indicatorConstLp 2 ht hμt_top.ne (1 : ℂ)
    have hf_pos : 0 < ‖f‖ := by
      rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul]
      exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hμt_pos.ne' hμt_top.ne) _
    have hcf_le : ‖multiplicationOperator (E := ℂ) c f‖ ≤ ε * ‖f‖ := by
      have hεf : ε * ‖f‖ = ‖(ε : ℂ) • f‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le]
      rw [hεf]
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [multiplicationOperator_ae c f,
        Lp.coeFn_sub (algebraMap ℂ (Lp ℂ ∞ μ) z) a,
        Lp.coeFn_algebraMap (R := ℂ) (μ := μ) z,
        Lp.coeFn_smul (ε : ℂ) f,
        indicatorConstLp_coeFn (μ := μ) (p := 2) (hs := ht) (hμs := hμt_top.ne) (c := (1 : ℂ))]
        with x hmul hsub halg hsmul hind
      rw [hmul, hsub, Pi.sub_apply, halg, Algebra.algebraMap_self_apply, hsmul, Pi.smul_apply,
        hind]
      by_cases hxt : x ∈ t
      · have hxball : a x ∈ Metric.ball z ε := hts hxt
        rw [Metric.mem_ball, dist_comm, Complex.dist_eq] at hxball
        simp only [Set.indicator_of_mem hxt, smul_eq_mul, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hε.le]
        exact hxball.le
      · simp [Set.indicator_of_notMem hxt]
    have hcontra : ‖f‖ < ‖f‖ := calc
      ‖f‖ = ‖B (multiplicationOperator (E := ℂ) c f)‖ := by rw [hleft f]
      _ ≤ ‖B‖ * ‖multiplicationOperator (E := ℂ) c f‖ := B.le_opNorm _
      _ ≤ ‖B‖ * (ε * ‖f‖) := by gcongr
      _ = ‖B‖ * ε * ‖f‖ := by ring
      _ < (‖B‖ + 1) * ε * ‖f‖ := by
          refine mul_lt_mul_of_pos_right ?_ hf_pos
          refine mul_lt_mul_of_pos_right ?_ hε
          linarith
      _ = ‖f‖ := by rw [mul_inv_cancel₀ hBpos.ne', one_mul]
    exact lt_irrefl ‖f‖ hcontra

/-- On a sigma-finite measure space, the spectrum of the `L²` multiplication operator associated to
an essentially bounded real symbol `r : α → ℝ` is `Complex.ofReal '' essRange r μ`. -/
theorem spectrum_multiplicationOperator_ofReal [SigmaFinite μ] {r : α → ℝ}
    (hr : MemLp (fun x ↦ (r x : ℂ)) ∞ μ) :
    spectrum ℂ (Lp.multiplicationOperator (E := ℂ) (p := 2) (hr.toLp (fun x ↦ (r x : ℂ)))) =
      Complex.ofReal '' essRange r μ := by
  rw [spectrum_multiplicationOperator, essRange_congr_ae hr.coeFn_toLp, essRange_complex_ofReal]

/-- On a sigma-finite measure space, the spectrum of `Lp.multiplicationOperator (E := ℂ) (p := 2) a`
is contained in a closed set `s ⊆ ℂ` if and only if `a x ∈ s` for `μ`-almost every `x`. -/
theorem spectrum_multiplicationOperator_subset_iff_ae [SigmaFinite μ] {a : Lp ℂ ∞ μ} {s : Set ℂ}
    (hs : IsClosed s) :
    spectrum ℂ (Lp.multiplicationOperator (E := ℂ) (p := 2) a) ⊆ s ↔ ∀ᵐ x ∂μ, a x ∈ s := by
  rw [spectrum_multiplicationOperator, essRange_subset_iff_ae hs]

end MultiplicationSpectrum

section Benchmarks

/-- Two-valued `{0, 1}` indicator symbol on `Bool`. -/
def boolIndicatorSymbol (b : Bool) : ℂ :=
  if b then 1 else 0

private lemma memLp_boolIndicatorSymbol :
    MemLp boolIndicatorSymbol ∞ (Measure.count : Measure Bool) := by
  refine memLp_top_of_bound Measurable.of_discrete.aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall fun b ↦ by cases b <;> simp [boolIndicatorSymbol]

/-- The `L∞(Measure.count)` class on `Bool` of the `{0, 1}` indicator symbol. -/
def boolIndicatorLinfty : Lp ℂ ∞ (Measure.count : Measure Bool) :=
  memLp_boolIndicatorSymbol.toLp boolIndicatorSymbol

/-- The essential range of `boolIndicatorSymbol` on `(Bool, Measure.count)` is `{0, 1}`. -/
theorem essRange_boolIndicatorSymbol :
    essRange boolIndicatorSymbol (Measure.count : Measure Bool) = {0, 1} := by
  refine Set.Subset.antisymm ?_ ?_
  · refine essRange_subset_of_ae (isClosed_singleton.union isClosed_singleton) ?_
    exact Filter.Eventually.of_forall fun b ↦ by cases b <;> simp [boolIndicatorSymbol]
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rw [mem_essRange_iff]
    intro U hU
    rcases hz with rfl | rfl
    · have hmem : false ∈ boolIndicatorSymbol ⁻¹' U := by
        simpa [boolIndicatorSymbol] using mem_of_mem_nhds hU
      have h1 : (1 : ℝ≥0∞) ≤ (Measure.count : Measure Bool) (boolIndicatorSymbol ⁻¹' U) := by
        rw [← Measure.count_singleton false]
        exact measure_mono (Set.singleton_subset_iff.mpr hmem)
      exact ne_of_gt (zero_lt_one.trans_le h1)
    · have hmem : true ∈ boolIndicatorSymbol ⁻¹' U := by
        simpa [boolIndicatorSymbol] using mem_of_mem_nhds hU
      have h1 : (1 : ℝ≥0∞) ≤ (Measure.count : Measure Bool) (boolIndicatorSymbol ⁻¹' U) := by
        rw [← Measure.count_singleton true]
        exact measure_mono (Set.singleton_subset_iff.mpr hmem)
      exact ne_of_gt (zero_lt_one.trans_le h1)

/-- Positive benchmark: the `L²(Bool, Measure.count)` multiplication operator with symbol
`boolIndicatorLinfty` has two-point spectrum `{0, 1}`. -/
theorem spectrum_multiplicationOperator_boolIndicatorLinfty :
    spectrum ℂ (multiplicationOperator (E := ℂ) (p := 2) boolIndicatorLinfty) = {0, 1} := by
  have hcoe : (boolIndicatorLinfty : Bool → ℂ) =ᵐ[Measure.count] boolIndicatorSymbol :=
    memLp_boolIndicatorSymbol.coeFn_toLp
  rw [spectrum_multiplicationOperator, essRange_congr_ae hcoe, essRange_boolIndicatorSymbol]

/-- Constant-symbol benchmark: the `L²(Bool, Measure.count)` multiplication operator with symbol `1`
has singleton spectrum `{1}`. -/
theorem spectrum_multiplicationOperator_one_count_bool :
    spectrum ℂ
        (multiplicationOperator (E := ℂ) (p := 2) (1 : Lp ℂ ∞ (Measure.count : Measure Bool))) =
      {1} := by
  have : NeZero (Measure.count : Measure Bool) :=
    ⟨by
      intro h0
      have h := Measure.count_singleton true
      rw [h0, FunLike.coe_zero, Pi.zero_apply] at h
      exact zero_ne_one h⟩
  rw [spectrum_multiplicationOperator, essRange_congr_ae Lp.coeFn_one]
  exact essRange_const 1

/-- Negative / separation benchmark: the `{0, 1}` indicator multiplication operator on
`L²(Bool, Measure.count)` has strictly larger spectrum than the constant-`1` multiplication
operator (since `0` lies in the former spectrum and not the latter). -/
theorem spectrum_multiplicationOperator_boolIndicatorLinfty_ne_one :
    spectrum ℂ (multiplicationOperator (E := ℂ) (p := 2) boolIndicatorLinfty) ≠
      spectrum ℂ
        (multiplicationOperator (E := ℂ) (p := 2) (1 : Lp ℂ ∞ (Measure.count : Measure Bool))) := by
  rw [spectrum_multiplicationOperator_boolIndicatorLinfty,
    spectrum_multiplicationOperator_one_count_bool]
  intro h
  have h0 : (0 : ℂ) ∈ ({1} : Set ℂ) := h ▸ Set.mem_insert 0 {1}
  exact zero_ne_one (Set.mem_singleton_iff.mp h0)

end Benchmarks

end Lp

end MeasureTheory
