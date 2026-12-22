module

public import PaperLib.MeasureTheory.Capacity.SetCapacity
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Choquet Integration for Monotone and Submodular Capacities

This module develops real-valued set capacities on measurable spaces and the Choquet integral of
bounded measurable real-valued functions, including Choquet's subadditivity theorem for submodular
capacities, comonotonic additivity, agreement with the Bochner integral for finite measures,
sup-norm Lipschitz continuity, and explicit evaluations for the square-root Lebesgue capacity on
compact real intervals.

## Main declarations

- `MeasureTheory.IsMonotoneCapacity`, `MeasureTheory.IsSubmodularCapacity`: monotone and
  submodular set capacities on measurable sets, with `_def`/`_iff` characterizations, equivalences
  with `MeasureTheory.SetCapacity` (`toSetCapacity`,
  `SetCapacity.isMonotone_iff_isMonotoneCapacity`,
  `SetCapacity.isSubmodular_iff_isSubmodularCapacity`), restriction stability
  (`IsMonotoneCapacity.restrict`, `IsSubmodularCapacity.restrict`), and concave distortions of
  finite measures (`concaveOn_submodular_on`, `isSubmodularCapacity_comp_measureReal`).
- `MeasureTheory.sqrtMeasureCapacity`, `isSubmodularCapacity_sqrtMeasureCapacity`,
  `isSubmodularCapacity_sqrtMeasureCapacity_restrict`: the concave distortion `A ↦ √(μ.real A)`.
- `MeasureTheory.choquetIntegral`, `MeasureTheory.choquetSetIntegral`: the Choquet integral and
  set-restricted Choquet integral.
- `MeasureTheory.choquetIntegral_eq_add_intervalIntegral`, `choquetIntegral_const`,
  `choquetIntegral_zero`, `choquetIntegral_mono`, `choquetIntegral_add_const`,
  `choquetIntegral_smul_of_nonneg`, `choquetIntegral_nonneg`,
  `choquetIntegral_eq_integral_of_nonneg`, `abs_choquetIntegral_sub_le`,
  `choquetIntegral_eq_integral_of_measure`: fundamental identities and inequalities for monotone
  capacities.
- `MeasureTheory.choquetIntegral_add_le`: Choquet's subadditivity theorem for submodular
  capacities.
- `MeasureTheory.choquetIntegral_add_of_comonotone`: comonotonic additivity for monotone
  capacities.
- `MeasureTheory.choquetSetIntegral_const`, `choquetSetIntegral_zero`,
  `choquetSetIntegral_mono`, `choquetSetIntegral_add_const`,
  `choquetSetIntegral_smul_of_nonneg`, `choquetSetIntegral_add_le`,
  `choquetSetIntegral_add_of_comonotone`, `choquetSetIntegral_congr`,
  `choquetSetIntegral_le_of_le`, `le_choquetSetIntegral_of_le`,
  `abs_choquetSetIntegral_sub_le`, `choquetSetIntegral_eq_setIntegral_of_measure`,
  `continuousAt_choquetSetIntegral_of_uniform`: set-restricted Choquet integral API and uniform
  continuity transfer.
- `MeasureTheory.choquetSetIntegral_sqrtVolume_id`,
  `choquetSetIntegral_sqrtVolume_neg_id`, `choquetSetIntegral_sqrtVolume_sq_bounds`: explicit
  formulas and bounds for the square-root Lebesgue capacity on `[a, b]`.

## References

* Sorin G. Gal, Constantin P. Niculescu, *Korovkin type theorems for weakly nonlinear and
  monotone operators*, arXiv:2206.14102 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Set

namespace MeasureTheory

/-! ### Monotone and Submodular Capacities -/

/-- A real-valued set function `ν` on a measurable space is a *monotone capacity* if it vanishes
on `∅` and is order-preserving on measurable sets. -/
@[expose] def IsMonotoneCapacity {α : Type*} [MeasurableSpace α] (ν : Set α → ℝ) : Prop :=
  ν ∅ = 0 ∧ ∀ ⦃A B : Set α⦄, MeasurableSet A → MeasurableSet B → A ⊆ B → ν A ≤ ν B

/-- Definitional unfolding of `MeasureTheory.IsMonotoneCapacity`. -/
theorem isMonotoneCapacity_def {α : Type*} [MeasurableSpace α] (ν : Set α → ℝ) :
    IsMonotoneCapacity ν ↔
      ν ∅ = 0 ∧ ∀ ⦃A B : Set α⦄, MeasurableSet A → MeasurableSet B → A ⊆ B → ν A ≤ ν B :=
  Iff.rfl

/-- Logical characterization of `MeasureTheory.IsMonotoneCapacity`. -/
@[simp, grind =]
theorem isMonotoneCapacity_iff {α : Type*} [MeasurableSpace α] {ν : Set α → ℝ} :
    IsMonotoneCapacity ν ↔
      ν ∅ = 0 ∧ ∀ ⦃A B : Set α⦄, MeasurableSet A → MeasurableSet B → A ⊆ B → ν A ≤ ν B :=
  Iff.rfl

/-- A real-valued set function `ν` on a measurable space is a *submodular capacity* if it is a
monotone capacity satisfying `ν (A ∪ B) + ν (A ∩ B) ≤ ν A + ν B` for all measurable `A, B`. -/
@[expose] def IsSubmodularCapacity {α : Type*} [MeasurableSpace α] (ν : Set α → ℝ) : Prop :=
  IsMonotoneCapacity ν ∧
    ∀ ⦃A B : Set α⦄, MeasurableSet A → MeasurableSet B → ν (A ∪ B) + ν (A ∩ B) ≤ ν A + ν B

/-- Definitional unfolding of `MeasureTheory.IsSubmodularCapacity`. -/
theorem isSubmodularCapacity_def {α : Type*} [MeasurableSpace α] (ν : Set α → ℝ) :
    IsSubmodularCapacity ν ↔
      IsMonotoneCapacity ν ∧
        ∀ ⦃A B : Set α⦄, MeasurableSet A → MeasurableSet B → ν (A ∪ B) + ν (A ∩ B) ≤ ν A + ν B :=
  Iff.rfl

/-- Logical characterization of `MeasureTheory.IsSubmodularCapacity`. -/
@[simp, grind =]
theorem isSubmodularCapacity_iff {α : Type*} [MeasurableSpace α] {ν : Set α → ℝ} :
    IsSubmodularCapacity ν ↔
      IsMonotoneCapacity ν ∧
        ∀ ⦃A B : Set α⦄, MeasurableSet A → MeasurableSet B → ν (A ∪ B) + ν (A ∩ B) ≤ ν A + ν B :=
  Iff.rfl

/-- View `IsMonotoneCapacity ν` as `SetCapacity.IsMonotone ν`. -/
theorem IsMonotoneCapacity.toSetCapacity {α : Type*} [MeasurableSpace α] {ν : Set α → ℝ}
    (hν : IsMonotoneCapacity ν) : SetCapacity.IsMonotone ν :=
  ⟨⟨fun _ hA ↦ by
      simpa only [hν.1] using hν.2 MeasurableSet.empty hA (empty_subset _), hν.1⟩, hν.2⟩

/-- View `IsSubmodularCapacity ν` as `SetCapacity.IsSubmodular ν`. -/
theorem IsSubmodularCapacity.toSetCapacity {α : Type*} [MeasurableSpace α] {ν : Set α → ℝ}
    (hν : IsSubmodularCapacity ν) : SetCapacity.IsSubmodular ν :=
  fun _ _ hA hB ↦ hν.2 hA hB

namespace SetCapacity

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Set Ω → ℝ}

/-- Every `SetCapacity.IsMonotone ν` satisfies `IsMonotoneCapacity ν`. -/
theorem IsMonotone.isMonotoneCapacity (hν : IsMonotone ν) : IsMonotoneCapacity ν :=
  ⟨hν.empty, fun _ _ hA hB hAB ↦ hν.mono hA hB hAB⟩

/-- Equivalence between `SetCapacity.IsMonotone` and `MeasureTheory.IsMonotoneCapacity`. -/
theorem isMonotone_iff_isMonotoneCapacity : IsMonotone ν ↔ IsMonotoneCapacity ν :=
  ⟨IsMonotone.isMonotoneCapacity, IsMonotoneCapacity.toSetCapacity⟩

/-- Combined `SetCapacity.IsMonotone ν` and `SetCapacity.IsSubmodular ν` yield
`IsSubmodularCapacity ν`. -/
theorem IsSubmodular.isSubmodularCapacity (hsub : IsSubmodular ν) (hν : IsMonotone ν) :
    IsSubmodularCapacity ν :=
  ⟨hν.isMonotoneCapacity, fun _ _ hA hB ↦ hsub hA hB⟩

/-- Joint monotonicity and submodularity in `SetCapacity` coincide with `IsSubmodularCapacity`. -/
theorem isSubmodular_iff_isSubmodularCapacity :
    (IsMonotone ν ∧ IsSubmodular ν) ↔ IsSubmodularCapacity ν :=
  ⟨fun ⟨hν, hsub⟩ ↦ hsub.isSubmodularCapacity hν, fun h ↦
    ⟨h.1.toSetCapacity, fun _ _ hA hB ↦ h.2 hA hB⟩⟩

end SetCapacity

section CapacityAPI

variable {α : Type*} [MeasurableSpace α] {ν : Set α → ℝ}

/-- A monotone capacity vanishes on the empty set. -/
theorem IsMonotoneCapacity.map_empty (hν : IsMonotoneCapacity ν) : ν ∅ = 0 := hν.1

/-- Monotonicity of a monotone capacity on measurable sets. -/
theorem IsMonotoneCapacity.mono (hν : IsMonotoneCapacity ν) {A B : Set α}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) : ν A ≤ ν B :=
  hν.2 hA hB hAB

/-- A monotone capacity is nonnegative on measurable sets. -/
theorem IsMonotoneCapacity.nonneg (hν : IsMonotoneCapacity ν) {A : Set α}
    (hA : MeasurableSet A) : 0 ≤ ν A := by
  simpa only [hν.map_empty] using hν.mono MeasurableSet.empty hA (empty_subset A)

/-- Restriction of a monotone capacity to a measurable set `S` is a monotone capacity. -/
theorem IsMonotoneCapacity.restrict (hν : IsMonotoneCapacity ν) {S : Set α}
    (hS : MeasurableSet S) : IsMonotoneCapacity (fun A ↦ ν (A ∩ S)) :=
  ⟨by simp [hν.map_empty], fun _ _ hA hB hAB ↦
    hν.mono (hA.inter hS) (hB.inter hS) (inter_subset_inter_left S hAB)⟩

/-- Every submodular capacity is a monotone capacity. -/
theorem IsSubmodularCapacity.isMonotoneCapacity (hν : IsSubmodularCapacity ν) :
    IsMonotoneCapacity ν := hν.1

/-- Submodularity inequality extracted from `MeasureTheory.IsSubmodularCapacity`. -/
theorem IsSubmodularCapacity.submodular (hν : IsSubmodularCapacity ν) {A B : Set α}
    (hA : MeasurableSet A) (hB : MeasurableSet B) : ν (A ∪ B) + ν (A ∩ B) ≤ ν A + ν B :=
  hν.2 hA hB

/-- Restriction of a submodular capacity to a measurable set `S` is a submodular capacity. -/
theorem IsSubmodularCapacity.restrict (hν : IsSubmodularCapacity ν) {S : Set α}
    (hS : MeasurableSet S) : IsSubmodularCapacity (fun A ↦ ν (A ∩ S)) := by
  refine ⟨hν.isMonotoneCapacity.restrict hS, fun A B hA hB ↦ ?_⟩
  dsimp only
  rw [union_inter_distrib_right,
    show (A ∩ B) ∩ S = (A ∩ S) ∩ (B ∩ S) by ext x; simp; tauto]
  exact hν.submodular (hA.inter hS) (hB.inter hS)

/-- A finite measure viewed as a real-valued set function `μ.real` is a submodular capacity. -/
theorem isSubmodularCapacity_measureReal (μ : Measure α) [IsFiniteMeasure μ] :
    IsSubmodularCapacity μ.real :=
  (SetCapacity.isSubmodular_measureReal μ).isSubmodularCapacity
    (SetCapacity.isMonotone_measureReal μ)

/-- A concave function `φ` on `s : Set ℝ` satisfies `φ w + φ z ≤ φ x + φ y` whenever
`z, w ∈ s`, `z ≤ x`, `z ≤ y`, and `w + z = x + y`. -/
theorem concaveOn_submodular_on {s : Set ℝ} {φ : ℝ → ℝ} (hconc : ConcaveOn ℝ s φ)
    {x y z w : ℝ} (hz : z ∈ s) (hw : w ∈ s) (hxz : z ≤ x) (hyz : z ≤ y) (hsum : w + z = x + y) :
    φ w + φ z ≤ φ x + φ y := by
  have hzw : z ≤ w := by linarith
  by_cases hEq : z = w
  · have hx : x = z := by linarith
    have hy : y = z := by linarith
    rw [← hEq, hx, hy]
  · have hpos : 0 < w - z := sub_pos.mpr (lt_of_le_of_ne hzw hEq)
    have hne : w - z ≠ 0 := hpos.ne'
    let t := (x - z) / (w - z)
    let u := (y - z) / (w - z)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxz) hpos.le
    have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hyz) hpos.le
    have htu : t + u = 1 := by simp only [t, u]; field_simp [hne]; linarith
    have h1 := hconc.2 hw hz ht0 hu0 htu
    have h2 := hconc.2 hw hz hu0 ht0 (by rw [add_comm]; exact htu)
    have hy_eq : y = w + z - x := by linarith
    have hx_comb : t * w + u * z = x := by
      simp only [t, u]; field_simp [hne]; rw [hy_eq]; ring
    have hy_comb : u * w + t * z = y := by
      simp only [t, u]; field_simp [hne]; rw [hy_eq]; ring
    simp only [smul_eq_mul] at h1 h2
    rw [hx_comb] at h1; rw [hy_comb] at h2
    have hadd := add_le_add h1 h2
    have hcoef : t * φ w + u * φ z + (u * φ w + t * φ z) = (t + u) * (φ w + φ z) := by ring
    rw [hcoef, htu, one_mul] at hadd
    exact hadd

/-- A monotone concave distortion vanishing at `0` of a finite measure yields a submodular
capacity. -/
theorem isSubmodularCapacity_comp_measureReal (μ : Measure α) [IsFiniteMeasure μ]
    {φ : ℝ → ℝ} (hconc : ConcaveOn ℝ (Ici 0) φ) (hmono : MonotoneOn φ (Ici 0)) (hφ0 : φ 0 = 0) :
    IsSubmodularCapacity (fun A ↦ φ (μ.real A)) :=
  ⟨⟨by simp [hφ0], fun _ _ _ _ hAB ↦
      hmono measureReal_nonneg measureReal_nonneg (measureReal_mono hAB)⟩,
    fun _ _ _ hB ↦ concaveOn_submodular_on hconc measureReal_nonneg measureReal_nonneg
      (measureReal_mono inter_subset_left) (measureReal_mono inter_subset_right)
      (measureReal_union_add_inter hB)⟩

/-- The square-root distortion `A ↦ √(μ.real A)` of a measure `μ`. -/
@[expose] noncomputable def sqrtMeasureCapacity (μ : Measure α) (A : Set α) : ℝ :=
  Real.sqrt (μ.real A)

/-- Definitional unfolding of `MeasureTheory.sqrtMeasureCapacity`. -/
theorem sqrtMeasureCapacity_def (μ : Measure α) (A : Set α) :
    sqrtMeasureCapacity μ A = Real.sqrt (μ.real A) := rfl

/-- Pointwise evaluation of `MeasureTheory.sqrtMeasureCapacity`. -/
@[simp, grind =]
theorem sqrtMeasureCapacity_apply (μ : Measure α) (A : Set α) :
    sqrtMeasureCapacity μ A = Real.sqrt (μ.real A) := rfl

/-- For a finite measure `μ`, `sqrtMeasureCapacity μ` is a submodular capacity. -/
theorem isSubmodularCapacity_sqrtMeasureCapacity (μ : Measure α) [IsFiniteMeasure μ] :
    IsSubmodularCapacity (sqrtMeasureCapacity μ) :=
  isSubmodularCapacity_comp_measureReal μ Real.strictConcaveOn_sqrt.concaveOn
    (fun _ _ _ _ h ↦ Real.sqrt_le_sqrt h) Real.sqrt_zero

/-- For any measure `μ` and set `S` of finite measure, `sqrtMeasureCapacity (μ.restrict S)` is a
submodular capacity. -/
theorem isSubmodularCapacity_sqrtMeasureCapacity_restrict (μ : Measure α) {S : Set α}
    (hS : μ S ≠ ⊤) : IsSubmodularCapacity (sqrtMeasureCapacity (μ.restrict S)) := by
  have : IsFiniteMeasure (μ.restrict S) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hS.lt_top⟩
  exact isSubmodularCapacity_sqrtMeasureCapacity (μ.restrict S)

end CapacityAPI

/-! ### The Choquet Integral -/

/-- The Choquet integral of `f : α → ℝ` with respect to a set function `ν : Set α → ℝ`:
`(∫ t in (0, ∞), ν {x | t ≤ f x}) + ∫ t in (-∞, 0], (ν {x | t ≤ f x} - ν Set.univ)`. -/
@[expose] noncomputable def choquetIntegral {α : Type*} (ν : Set α → ℝ) (f : α → ℝ) : ℝ :=
  (∫ t in Ioi (0 : ℝ), ν {x | t ≤ f x}) +
    ∫ t in Iic (0 : ℝ), (ν {x | t ≤ f x} - ν univ)

/-- Definitional unfolding of `MeasureTheory.choquetIntegral`. -/
theorem choquetIntegral_def {α : Type*} (ν : Set α → ℝ) (f : α → ℝ) :
    choquetIntegral ν f =
      (∫ t in Ioi (0 : ℝ), ν {x | t ≤ f x}) +
        ∫ t in Iic (0 : ℝ), (ν {x | t ≤ f x} - ν univ) := rfl

/-- The Choquet integral of `f : α → ℝ` over a subset `S : Set α` with respect to `ν`, defined
using the restricted set function `A ↦ ν (A ∩ S)`. -/
@[expose] noncomputable def choquetSetIntegral {α : Type*} (ν : Set α → ℝ) (S : Set α)
    (f : α → ℝ) : ℝ :=
  choquetIntegral (fun A ↦ ν (A ∩ S)) f

/-- Definitional unfolding of `MeasureTheory.choquetSetIntegral`. -/
theorem choquetSetIntegral_def {α : Type*} (ν : Set α → ℝ) (S : Set α) (f : α → ℝ) :
    choquetSetIntegral ν S f = choquetIntegral (fun A ↦ ν (A ∩ S)) f := rfl

private lemma superlevel_eq_univ {α : Type*} {f : α → ℝ} {a t : ℝ} (hfa : ∀ x, a ≤ f x)
    (ht : t ≤ a) : {x : α | t ≤ f x} = univ := by
  ext x; simp [le_trans ht (hfa x)]

private lemma superlevel_eq_empty {α : Type*} {f : α → ℝ} {b t : ℝ} (hfb : ∀ x, f x ≤ b)
    (ht : b < t) : {x : α | t ≤ f x} = ∅ := by
  ext x; simp [not_le.mpr (lt_of_le_of_lt (hfb x) ht)]

section MonotoneChoquet

variable {α : Type*} [MeasurableSpace α] {ν : Set α → ℝ}

private lemma measurableSet_superlevel {f : α → ℝ} (hf : Measurable f) (t : ℝ) :
    MeasurableSet {x : α | t ≤ f x} :=
  measurableSet_le measurable_const hf

private lemma antitone_superlevel_cap (hν : IsMonotoneCapacity ν) {f : α → ℝ} (hf : Measurable f) :
    Antitone (fun t : ℝ ↦ ν {x | t ≤ f x}) := fun _ _ hst ↦
  hν.mono (measurableSet_superlevel hf _) (measurableSet_superlevel hf _) fun _ hx ↦ le_trans hst hx

private lemma intervalIntegrable_superlevel (hν : IsMonotoneCapacity ν) {f : α → ℝ}
    (hf : Measurable f) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ ν {x | t ≤ f x}) volume a b :=
  (antitone_superlevel_cap hν hf).intervalIntegrable

private lemma setIntegral_Ioi_eq_intervalIntegral (hν : IsMonotoneCapacity ν) {f : α → ℝ}
    {b : ℝ} (hb0 : 0 ≤ b) (hfb : ∀ x, f x ≤ b) :
    (∫ t in Ioi (0 : ℝ), ν {x | t ≤ f x}) = ∫ t in (0 : ℝ)..b, ν {x | t ≤ f x} := by
  rw [intervalIntegral.integral_of_le hb0]
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    (measurableSet_Ioi (a := (0 : ℝ))).nullMeasurableSet Ioc_subset_Ioi_self]
  refine Eventually.of_forall fun t ht ↦ ?_
  have hbt : b < t := by
    simp only [Set.mem_sdiff, mem_Ioi, mem_Ioc, not_and, not_le] at ht
    exact ht.2 ht.1
  rw [superlevel_eq_empty hfb hbt, hν.map_empty]

private lemma setIntegral_Ioi_eq_zero_of_le_zero (hν : IsMonotoneCapacity ν) {f : α → ℝ}
    {b : ℝ} (hb0 : b ≤ 0) (hfb : ∀ x, f x ≤ b) :
    (∫ t in Ioi (0 : ℝ), ν {x | t ≤ f x}) = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun _ ht ↦ by
    rw [superlevel_eq_empty hfb (lt_of_le_of_lt hb0 ht), hν.map_empty]

omit [MeasurableSpace α] in
private lemma setIntegral_Iic_eq_intervalIntegral {f : α → ℝ}
    {a : ℝ} (ha0 : a ≤ 0) (hfa : ∀ x, a ≤ f x) :
    (∫ t in Iic (0 : ℝ), (ν {x | t ≤ f x} - ν univ)) =
      ∫ t in a..0, (ν {x | t ≤ f x} - ν univ) := by
  rw [intervalIntegral.integral_of_le ha0]
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    (measurableSet_Iic (a := (0 : ℝ))).nullMeasurableSet
    (Ioc_subset_Iic_self (a := a) (b := (0 : ℝ)))]
  refine Eventually.of_forall fun t ht ↦ ?_
  have hta : t ≤ a := by
    simp only [Set.mem_sdiff, mem_Iic, mem_Ioc, not_and, not_le] at ht
    by_contra hlt
    push Not at hlt
    exact (ht.2 hlt).not_ge ht.1
  rw [superlevel_eq_univ hfa hta, sub_self]

omit [MeasurableSpace α] in
private lemma setIntegral_Iic_eq_zero_of_nonneg {f : α → ℝ} {a : ℝ} (ha0 : 0 ≤ a)
    (hfa : ∀ x, a ≤ f x) :
    (∫ t in Iic (0 : ℝ), (ν {x | t ≤ f x} - ν univ)) = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun _ ht ↦ by
    rw [superlevel_eq_univ hfa (le_trans ht ha0), sub_self]

/-- Shifted interval-integral representation of the Choquet integral: if `a ≤ f x ≤ b` for all `x`
with `a ≤ b`, then `choquetIntegral ν f = a * ν univ + ∫ t in a..b, ν {x | t ≤ f x}`. -/
theorem choquetIntegral_eq_add_intervalIntegral (hν : IsMonotoneCapacity ν) {f : α → ℝ}
    (hf : Measurable f) {a b : ℝ} (hab : a ≤ b) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) :
    choquetIntegral ν f = a * ν univ + ∫ t in a..b, ν {x | t ≤ f x} := by
  rw [choquetIntegral_def]
  have hint : ∀ u v : ℝ, IntervalIntegrable (fun t : ℝ ↦ ν {x | t ≤ f x}) volume u v :=
    intervalIntegrable_superlevel hν hf
  by_cases ha0 : a ≤ 0
  · rw [setIntegral_Iic_eq_intervalIntegral ha0 hfa,
      intervalIntegral.integral_sub (hint a 0) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    by_cases hb0 : 0 ≤ b
    · rw [setIntegral_Ioi_eq_intervalIntegral hν hb0 hfb]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint a 0) (hint 0 b)
      linarith
    · push Not at hb0
      rw [setIntegral_Ioi_eq_zero_of_le_zero hν hb0.le hfb, zero_add]
      have hzero : ∫ t in b..0, ν {x | t ≤ f x} = 0 := by
        rw [intervalIntegral.integral_of_le hb0.le]
        exact setIntegral_eq_zero_of_forall_eq_zero fun _ ht ↦ by
          rw [superlevel_eq_empty hfb ht.1, hν.map_empty]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint a b) (hint b 0)
      linarith
  · push Not at ha0
    rw [setIntegral_Iic_eq_zero_of_nonneg ha0.le hfa, add_zero,
      setIntegral_Ioi_eq_intervalIntegral hν (le_trans ha0.le hab) hfb]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint 0 a) (hint a b)
    have hconst : ∫ t in (0 : ℝ)..a, ν {x | t ≤ f x} = a * ν univ := by
      have heq : EqOn (fun t : ℝ ↦ ν {x | t ≤ f x}) (fun _ ↦ ν univ) (uIcc 0 a) := fun t ht ↦ by
        rw [uIcc_of_le ha0.le] at ht
        dsimp only
        rw [superlevel_eq_univ hfa ht.2]
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul]
    linarith

/-- The Choquet integral of a constant function `c` is `c * ν univ`. -/
theorem choquetIntegral_const (hν : IsMonotoneCapacity ν) (c : ℝ) :
    choquetIntegral ν (fun _ ↦ c) = c * ν univ := by
  have h := choquetIntegral_eq_add_intervalIntegral hν measurable_const le_rfl
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (a := c) (b := c)
  simpa only [intervalIntegral.integral_same, add_zero] using h

/-- The Choquet integral of the zero function is `0`. -/
theorem choquetIntegral_zero (hν : IsMonotoneCapacity ν) : choquetIntegral ν 0 = 0 := by
  change choquetIntegral ν (fun _ ↦ (0 : ℝ)) = 0
  rw [choquetIntegral_const hν 0, zero_mul]

/-- Monotonicity of the Choquet integral on bounded measurable functions. -/
theorem choquetIntegral_mono (hν : IsMonotoneCapacity ν) {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hfb : ∃ M, ∀ x, |f x| ≤ M) (hgb : ∃ M, ∀ x, |g x| ≤ M) (hfg : f ≤ g) :
    choquetIntegral ν f ≤ choquetIntegral ν g := by
  rcases hfb with ⟨Mf, hMf⟩; rcases hgb with ⟨Mg, hMg⟩
  let M : ℝ := max (max Mf Mg) 0
  have hMle : -M ≤ M := by have : 0 ≤ M := le_max_right _ _; linarith
  have hMfM : Mf ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hMgM : Mg ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  rw [choquetIntegral_eq_add_intervalIntegral hν hf hMle
      (fun x ↦ by linarith [(abs_le.mp (hMf x)).1])
      (fun x ↦ by linarith [(abs_le.mp (hMf x)).2]),
    choquetIntegral_eq_add_intervalIntegral hν hg hMle
      (fun x ↦ by linarith [(abs_le.mp (hMg x)).1])
      (fun x ↦ by linarith [(abs_le.mp (hMg x)).2])]
  refine add_le_add_right (intervalIntegral.integral_mono_on hMle
    (intervalIntegrable_superlevel hν hf (-M) M) (intervalIntegrable_superlevel hν hg (-M) M)
    fun t _ ↦ hν.mono (measurableSet_superlevel hf t) (measurableSet_superlevel hg t)
      fun x hx ↦ le_trans hx (hfg x)) _

/-- Translatability (constant additivity) of the Choquet integral. -/
theorem choquetIntegral_add_const (hν : IsMonotoneCapacity ν) {f : α → ℝ}
    (hf : Measurable f) (hfb : ∃ M, ∀ x, |f x| ≤ M) (c : ℝ) :
    choquetIntegral ν (fun x ↦ f x + c) = choquetIntegral ν f + c * ν univ := by
  rcases hfb with ⟨M, hM⟩
  let B : ℝ := max M 0
  have hBle : -B ≤ B := by have : 0 ≤ B := le_max_right _ _; linarith
  have hMB : M ≤ B := le_max_left _ _
  have hfl : ∀ x, -B ≤ f x := fun x ↦ by linarith [(abs_le.mp (hM x)).1]
  have hfu : ∀ x, f x ≤ B := fun x ↦ by linarith [(abs_le.mp (hM x)).2]
  rw [choquetIntegral_eq_add_intervalIntegral hν (f := fun x ↦ f x + c) (hf.add measurable_const)
      (by linarith : -B + c ≤ B + c)
      (fun x ↦ by linarith [hfl x]) (fun x ↦ by linarith [hfu x]),
    choquetIntegral_eq_add_intervalIntegral hν hf hBle hfl hfu]
  have hshift :
      (∫ t in (-B + c)..(B + c), ν {x | t ≤ f x + c}) = ∫ t in (-B)..B, ν {x | t ≤ f x} := by
    rw [← intervalIntegral.integral_comp_add_right (fun t ↦ ν {x | t ≤ f x + c}) c]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      congr 1; ext x; simp
  rw [hshift]; ring

/-- Positive homogeneity of the Choquet integral for nonnegative scalars `0 ≤ c`. -/
theorem choquetIntegral_smul_of_nonneg (hν : IsMonotoneCapacity ν) {f : α → ℝ}
    (hf : Measurable f) (hfb : ∃ M, ∀ x, |f x| ≤ M) {c : ℝ} (hc : 0 ≤ c) :
    choquetIntegral ν (fun x ↦ c * f x) = c * choquetIntegral ν f := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp [choquetIntegral_const hν 0]
  · rcases hfb with ⟨M, hM⟩
    let B : ℝ := max M 0
    have hBle : -B ≤ B := by have : 0 ≤ B := le_max_right _ _; linarith
    have hMB : M ≤ B := le_max_left _ _
    have hfl : ∀ x, -B ≤ f x := fun x ↦ by linarith [(abs_le.mp (hM x)).1]
    have hfu : ∀ x, f x ≤ B := fun x ↦ by linarith [(abs_le.mp (hM x)).2]
    rw [choquetIntegral_eq_add_intervalIntegral hν (f := fun x ↦ c * f x) (measurable_const.mul hf)
        (mul_le_mul_of_nonneg_left hBle hcpos.le)
        (fun x ↦ mul_le_mul_of_nonneg_left (hfl x) hcpos.le)
        (fun x ↦ mul_le_mul_of_nonneg_left (hfu x) hcpos.le),
      choquetIntegral_eq_add_intervalIntegral hν hf hBle hfl hfu]
    have hscale :
        (∫ t in (c * -B)..(c * B), ν {x | t ≤ c * f x}) =
          c * ∫ t in (-B)..B, ν {x | t ≤ f x} := by
      have hcomp := intervalIntegral.smul_integral_comp_mul_left
        (fun t ↦ ν {x | t ≤ c * f x}) c (a := -B) (b := B)
      rw [smul_eq_mul] at hcomp
      rw [← hcomp]
      congr 1
      exact intervalIntegral.integral_congr fun t _ ↦ by
        congr 1; ext x; simp [mul_le_mul_iff_right₀ hcpos]
    rw [hscale]; ring

omit [MeasurableSpace α] in
/-- For a nonnegative function `f ≥ 0`, the negative-part integral vanishes and the Choquet
integral equals `∫ t in Ioi 0, ν {x | t ≤ f x}`. -/
theorem choquetIntegral_eq_integral_of_nonneg {f : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) :
    choquetIntegral ν f = ∫ t in Ioi (0 : ℝ), ν {x | t ≤ f x} := by
  rw [choquetIntegral_def, setIntegral_Iic_eq_zero_of_nonneg le_rfl hf0, add_zero]

/-- Nonnegativity of the Choquet integral for nonnegative measurable functions. -/
theorem choquetIntegral_nonneg (hν : IsMonotoneCapacity ν) {f : α → ℝ}
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) : 0 ≤ choquetIntegral ν f := by
  rw [choquetIntegral_eq_integral_of_nonneg hf0]
  exact setIntegral_nonneg measurableSet_Ioi fun t _ ↦ hν.nonneg (measurableSet_superlevel hf t)

/-- Sup-norm Lipschitz bound for the Choquet integral with respect to a monotone capacity. -/
theorem abs_choquetIntegral_sub_le (hν : IsMonotoneCapacity ν) {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hfb : ∃ M, ∀ x, |f x| ≤ M) (hgb : ∃ M, ∀ x, |g x| ≤ M) {ε : ℝ}
    (hfg : ∀ x, |f x - g x| ≤ ε) :
    |choquetIntegral ν f - choquetIntegral ν g| ≤ ε * ν univ := by
  have hgb_add : ∀ c : ℝ, ∃ M, ∀ x, |g x + c| ≤ M := fun c ↦ by
    rcases hgb with ⟨M, hM⟩
    exact ⟨M + |c|, fun x ↦ le_trans (abs_add_le _ _) (add_le_add (hM x) le_rfl)⟩
  have h1 : choquetIntegral ν f ≤ choquetIntegral ν g + ε * ν univ := by
    rw [← choquetIntegral_add_const hν hg hgb ε]
    exact choquetIntegral_mono hν hf (hg.add measurable_const) hfb (hgb_add ε)
      fun x ↦ by linarith [(abs_le.mp (hfg x)).2]
  have h2 : choquetIntegral ν g - ε * ν univ ≤ choquetIntegral ν f := by
    have hshift : choquetIntegral ν g - ε * ν univ = choquetIntegral ν (fun x ↦ g x + (-ε)) := by
      rw [choquetIntegral_add_const hν hg hgb (-ε)]; ring
    rw [hshift]
    exact choquetIntegral_mono hν (hg.add measurable_const) hf (hgb_add (-ε)) hfb
      fun x ↦ by linarith [(abs_le.mp (hfg x)).1]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For a finite measure `μ`, the Choquet integral with respect to `μ.real` coincides with the
Bochner integral on bounded measurable functions. -/
theorem choquetIntegral_eq_integral_of_measure (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (hfb : ∃ M, ∀ x, |f x| ≤ M) :
    choquetIntegral μ.real f = ∫ x, f x ∂μ := by
  rcases hfb with ⟨M, hM⟩
  let B : ℝ := max M 0
  have hMB : M ≤ B := le_max_left _ _
  have hnn : ∀ x, 0 ≤ f x + B := fun x ↦ by linarith [(abs_le.mp (hM x)).1]
  have hν := (isSubmodularCapacity_measureReal μ).isMonotoneCapacity
  have hshift := choquetIntegral_add_const hν hf ⟨M, hM⟩ B
  have hf_int : Integrable f μ :=
    Integrable.of_bound hf.aestronglyMeasurable B (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact le_trans (hM x) hMB)
  have hlayer : ∫ x, (f x + B) ∂μ = ∫ t in Ioi (0 : ℝ), μ.real {x | t ≤ f x + B} :=
    (hf_int.add (integrable_const B)).integral_eq_integral_meas_le (Eventually.of_forall hnn)
  rw [← choquetIntegral_eq_integral_of_nonneg hnn, hshift,
    integral_add hf_int (integrable_const B), integral_const, smul_eq_mul] at hlayer
  linarith

end MonotoneChoquet

/-! ### Step-Function Approximation, Subadditivity, and Comonotonic Additivity -/

section ChainHelpers

variable {α : Type*}

private def insertChain {m : ℕ} (A : Fin m → Set α) (B : Set α) : Fin (m + 1) → Set α :=
  fun k ↦
    if h0 : k.val = 0 then
      if hm : 0 < m then A ⟨0, hm⟩ ∪ B else B
    else if hm : k.val < m then
      A ⟨k.val, hm⟩ ∪ (A ⟨k.val - 1, by omega⟩ ∩ B)
    else
      A ⟨m - 1, by omega⟩ ∩ B

private lemma insertChain_antitone {m : ℕ} {A : Fin m → Set α} {B : Set α}
    (hAanti : ∀ ⦃i j : Fin m⦄, i ≤ j → A j ⊆ A i) :
    ∀ ⦃i j : Fin (m + 1)⦄, i ≤ j → insertChain A B j ⊆ insertChain A B i := by
  intro i j hij
  have hstep : ∀ k : ℕ, (hk : k + 1 < m + 1) →
      insertChain A B ⟨k + 1, hk⟩ ⊆ insertChain A B ⟨k, by omega⟩ := by
    intro k hk x hx
    unfold insertChain at hx ⊢
    by_cases hk0 : k = 0
    · subst hk0
      have hm : 0 < m := by omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel] at hx
      simp only [↓reduceDIte, hm]
      by_cases h1m : 1 < m
      · simp only [h1m, ↓reduceDIte] at hx
        rcases hx with h1 | ⟨_, hB⟩
        · exact Or.inl (hAanti (show (⟨0, hm⟩ : Fin m) ≤ ⟨1, h1m⟩ by simp) h1)
        · exact Or.inr hB
      · simp only [h1m, ↓reduceDIte] at hx
        exact Or.inr hx.2
    · have hk_lt : k < m := by omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel,
        hk0, hk_lt] at hx ⊢
      by_cases hkm : k + 1 < m
      · simp only [hkm, ↓reduceDIte] at hx
        rcases hx with h1 | ⟨h0, _⟩
        · exact Or.inl (hAanti (show (⟨k, hk_lt⟩ : Fin m) ≤ ⟨k + 1, hkm⟩ by simp) h1)
        · exact Or.inl h0
      · simp only [hkm, ↓reduceDIte] at hx
        exact Or.inl (by simpa only [show m - 1 = k by omega] using hx.1)
  have hind : ∀ d k (hk : k + d < m + 1),
      insertChain A B ⟨k + d, hk⟩ ⊆ insertChain A B ⟨k, by omega⟩ := by
    intro d
    induction d with
    | zero => intro _ _; exact Subset.rfl
    | succ d ih =>
      intro k hk
      exact (hstep (k + d) (by simpa [Nat.add_assoc] using hk)).trans (ih k (by omega))
  have hsub := hind (j.val - i.val) i.val (by omega)
  rwa [show (⟨i.val + (j.val - i.val), by omega⟩ : Fin (m + 1)) =
    j from Fin.ext (Nat.add_sub_of_le hij)]
    at hsub

private lemma insertChain_indicator_sum {m : ℕ} {A : Fin m → Set α} {B : Set α}
    (hAanti : ∀ ⦃i j : Fin m⦄, i ≤ j → A j ⊆ A i) (x : α) :
    (∑ k : Fin (m + 1), (insertChain A B k).indicator (fun _ ↦ (1 : ℝ)) x) =
      (∑ k : Fin m, (A k).indicator (fun _ ↦ (1 : ℝ)) x) +
        B.indicator (fun _ ↦ (1 : ℝ)) x := by
  by_cases hxB : x ∈ B
  · rw [Set.indicator_of_mem hxB]
    have h0 : (insertChain A B 0).indicator (fun _ ↦ (1 : ℝ)) x = 1 := by
      refine Set.indicator_of_mem ?_ _
      unfold insertChain
      simp only [Fin.val_zero, ↓reduceDIte]
      split_ifs
      · exact Or.inr hxB
      · exact hxB
    have hsucc : ∀ k : Fin m,
        (insertChain A B k.succ).indicator (fun _ ↦ (1 : ℝ)) x =
          (A k).indicator (fun _ ↦ (1 : ℝ)) x := fun k ↦ by
      have hmem : x ∈ insertChain A B k.succ ↔ x ∈ A k := by
        unfold insertChain
        simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          Nat.add_sub_cancel]
        split_ifs with hkm
        · exact ⟨fun h ↦ h.elim (fun h1 ↦ hAanti (Nat.le_succ k.val) h1) (fun h0 ↦ h0.1),
            fun hk ↦ Or.inr ⟨hk, hxB⟩⟩
        · have hkm_eq : m - 1 = k.val := by omega
          exact ⟨fun h ↦ by simpa only [hkm_eq] using h.1,
            fun hk ↦ ⟨by simpa only [hkm_eq] using hk, hxB⟩⟩
      by_cases hxk : x ∈ A k
      · rw [Set.indicator_of_mem (hmem.mpr hxk), Set.indicator_of_mem hxk]
      · rw [Set.indicator_of_notMem (mt hmem.mp hxk), Set.indicator_of_notMem hxk]
    rw [Fin.sum_univ_succ, h0]
    simp_rw [hsucc]
    ring
  · rw [Set.indicator_of_notMem hxB, add_zero]
    have hlast : (insertChain A B (Fin.last m)).indicator (fun _ ↦ (1 : ℝ)) x = 0 := by
      refine Set.indicator_of_notMem ?_ _
      unfold insertChain
      simp only [Fin.val_last]
      by_cases hm0 : m = 0
      · simp [hm0, hxB]
      · simp [hm0, hxB]
    have hcast : ∀ k : Fin m,
        (insertChain A B k.castSucc).indicator (fun _ ↦ (1 : ℝ)) x =
          (A k).indicator (fun _ ↦ (1 : ℝ)) x := fun k ↦ by
      have hmem : x ∈ insertChain A B k.castSucc ↔ x ∈ A k := by
        unfold insertChain
        simp only [Fin.val_castSucc]
        by_cases hk0 : k.val = 0
        · have hm : 0 < m := by omega
          simp only [hk0, ↓reduceDIte, hm]
          rw [show (⟨0, hm⟩ : Fin m) = k from Fin.ext hk0.symm]
          simp [hxB]
        · simp [hk0, k.isLt, hxB]
      by_cases hxk : x ∈ A k
      · rw [Set.indicator_of_mem (hmem.mpr hxk), Set.indicator_of_mem hxk]
      · rw [Set.indicator_of_notMem (mt hmem.mp hxk), Set.indicator_of_notMem hxk]
    rw [Fin.sum_univ_castSucc, hlast, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ hcast k

private lemma superlevels_comparable_of_comonotone {f g : α → ℝ}
    (hcom : ∀ s t, 0 ≤ (f s - f t) * (g s - g t)) (a b : ℝ) :
    {x | a ≤ f x} ⊆ {x | b ≤ g x} ∨ {x | b ≤ g x} ⊆ {x | a ≤ f x} := by
  by_contra h
  push Not at h
  rcases Set.not_subset.mp h.1 with ⟨x, hfx, hgx⟩
  rcases Set.not_subset.mp h.2 with ⟨y, hgy, hfy⟩
  simp only [mem_ofPred_eq, not_le] at hfx hgx hfy hgy
  have hprod : (f x - f y) * (g x - g y) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (by linarith)
  linarith [hcom x y]

end ChainHelpers

section SubadditivityAndComonotonic

variable {α : Type*} [MeasurableSpace α] {ν : Set α → ℝ}

private lemma insertChain_measurable {m : ℕ} {A : Fin m → Set α} {B : Set α}
    (hA : ∀ k, MeasurableSet (A k)) (hB : MeasurableSet B) (k : Fin (m + 1)) :
    MeasurableSet (insertChain A B k) := by
  unfold insertChain
  split_ifs
  · exact (hA _).union hB
  · exact hB
  · exact (hA _).union ((hA _).inter hB)
  · exact (hA _).inter hB

private lemma choquetIntegral_chain_sum (hν : IsMonotoneCapacity ν) {m : ℕ}
    {A : Fin m → Set α} (hAmeas : ∀ k, MeasurableSet (A k))
    (hAanti : ∀ ⦃i j : Fin m⦄, i ≤ j → A j ⊆ A i) :
    choquetIntegral ν (fun x ↦ ∑ k : Fin m, (A k).indicator (fun _ ↦ (1 : ℝ)) x) =
      ∑ k : Fin m, ν (A k) := by
  let g : α → ℝ := fun x ↦ ∑ k : Fin m, (A k).indicator (fun _ ↦ (1 : ℝ)) x
  have hg_meas : Measurable g :=
    Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.indicator (hAmeas k)
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦
    Finset.sum_nonneg fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hg_le : ∀ x, g x ≤ (m : ℝ) := fun x ↦ by
    calc g x ≤ ∑ _k : Fin m, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x
      _ = (m : ℝ) := by simp
  rw [choquetIntegral_eq_add_intervalIntegral hν hg_meas (Nat.cast_nonneg m) hg_nn hg_le,
    zero_mul, zero_add]
  have hsum_adj := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ ↦ (k : ℝ)) (n := m)
    (fun k _ ↦ intervalIntegrable_superlevel hν hg_meas _ _)
  simp only [Nat.cast_zero] at hsum_adj
  rw [← hsum_adj, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst : EqOn (fun t : ℝ ↦ ν {x | t ≤ g x}) (fun _ ↦ ν (A k))
      (Ioo (k.val : ℝ) ((k.val + 1 : ℕ) : ℝ)) := by
    intro t ht
    have ht_hi : t < (k.val : ℝ) + 1 := by simpa only [Nat.cast_add, Nat.cast_one] using ht.2
    dsimp only
    congr 1; ext x; simp only [mem_ofPred_eq]
    constructor
    · intro htx
      by_contra hxk
      have hsum_le : g x ≤ (k.val : ℝ) := by
        have hsplit : g x = ∑ j ∈ Finset.Iio k, (A j).indicator (fun _ ↦ (1 : ℝ)) x := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
          simp only [Finset.mem_Iio, not_lt] at hj
          exact Set.indicator_of_notMem (fun hxj ↦ hxk (hAanti hj hxj)) _
        rw [hsplit]
        calc ∑ j ∈ Finset.Iio k, (A j).indicator (fun _ ↦ (1 : ℝ)) x
            ≤ ∑ _j ∈ Finset.Iio k, (1 : ℝ) :=
              Finset.sum_le_sum fun j _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x
          _ = (k.val : ℝ) := by simp [Fin.card_Iio]
      linarith [ht.1]
    · intro hxk
      have hsum_ge : (k.val : ℝ) + 1 ≤ g x := by
        calc (k.val : ℝ) + 1 = ((Finset.Iic k).card : ℝ) := by rw [Fin.card_Iic]; push_cast; rfl
          _ = ∑ _j ∈ Finset.Iic k, (1 : ℝ) := by simp
          _ = ∑ j ∈ Finset.Iic k, (A j).indicator (fun _ ↦ (1 : ℝ)) x :=
              Finset.sum_congr rfl fun j hj ↦
                (Set.indicator_of_mem (hAanti (Finset.mem_Iic.mp hj) hxk)
                  (fun _ ↦ (1 : ℝ))).symm
          _ ≤ g x := Finset.sum_le_univ_sum_of_nonneg fun j ↦
              Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
      linarith
  rw [intervalIntegral.integral_of_le (by push_cast; linarith : (k.val : ℝ) ≤
    ((k.val + 1 : ℕ) : ℝ)),
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_fun measurableSet_Ioo hconst,
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by push_cast; linarith)]
  push_cast; ring

private lemma insertChain_sum_le (hν : IsSubmodularCapacity ν) {m : ℕ}
    {A : Fin m → Set α} {B : Set α} (hAmeas : ∀ k, MeasurableSet (A k))
    (hAanti : ∀ ⦃i j : Fin m⦄, i ≤ j → A j ⊆ A i) (hBmeas : MeasurableSet B) :
    ∑ k : Fin (m + 1), ν (insertChain A B k) ≤ (∑ k : Fin m, ν (A k)) + ν B := by
  cases m with
  | zero => simp [insertChain]
  | succ m =>
    let D : Fin (m + 1) → Set α := fun k ↦
      if hk : k.val = 0 then B else A ⟨k.val - 1, by omega⟩ ∩ B
    have hD0 : D 0 = B := by simp [D]
    have hstep : ∀ k : Fin (m + 1),
        ν (insertChain A B k.castSucc) + ν (A k ∩ B) ≤ ν (A k) + ν (D k) := fun k ↦ by
      by_cases hk0 : k.val = 0
      · have hkeq : k = 0 := Fin.ext hk0
        subst hkeq
        have hC : insertChain A B (0 : Fin (m + 1)).castSucc = A 0 ∪ B := by
          unfold insertChain; simp
        rw [hC, hD0]
        exact hν.submodular (hAmeas 0) hBmeas
      · have hC : insertChain A B k.castSucc = A k ∪ (A ⟨k.val - 1, by omega⟩ ∩ B) := by
          unfold insertChain; simp [hk0, k.isLt]
        have hD : D k = A ⟨k.val - 1, by omega⟩ ∩ B := dite_eq_right_iff.mpr fun h ↦ absurd h hk0
        have hsub : A k ⊆ A ⟨k.val - 1, by omega⟩ :=
          hAanti (show (⟨k.val - 1, by omega⟩ : Fin (m + 1)) ≤ k from Nat.sub_le k.val 1)
        have hinter : A k ∩ (A ⟨k.val - 1, by omega⟩ ∩ B) = A k ∩ B := by
          ext x; exact ⟨fun ⟨hxk, _, hxB⟩ ↦ ⟨hxk, hxB⟩, fun ⟨hxk, hxB⟩ ↦ ⟨hxk, hsub hxk, hxB⟩⟩
        rw [hC, hD, ← hinter]
        exact hν.submodular (hAmeas k) ((hAmeas _).inter hBmeas)
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hstep k
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have hDsum : ∑ k : Fin (m + 1), ν (D k) = ν B + ∑ k : Fin m, ν (A k.castSucc ∩ B) := by
      rw [Fin.sum_univ_succ, hD0]
      exact congrArg (ν B + ·) (Finset.sum_congr rfl fun k _ ↦ by simp [D]; rfl)
    have hAinter : ∑ k : Fin (m + 1), ν (A k ∩ B) =
        (∑ k : Fin m, ν (A k.castSucc ∩ B)) + ν (A (Fin.last m) ∩ B) := Fin.sum_univ_castSucc _
    have hlast : insertChain A B (Fin.last (m + 1)) = A (Fin.last m) ∩ B := by
      unfold insertChain; simp; rfl
    rw [Fin.sum_univ_castSucc, hlast]
    rw [hDsum, hAinter] at hsum
    linarith

omit [MeasurableSpace α] in
private lemma insertChain_sum_eq_of_comparable {m : ℕ}
    {A : Fin m → Set α} {B : Set α}
    (hAanti : ∀ ⦃i j : Fin m⦄, i ≤ j → A j ⊆ A i)
    (hcomp : ∀ k : Fin m, A k ⊆ B ∨ B ⊆ A k) :
    ∑ k : Fin (m + 1), ν (insertChain A B k) = (∑ k : Fin m, ν (A k)) + ν B := by
  cases m with
  | zero => simp [insertChain]
  | succ m =>
    let D : Fin (m + 1) → Set α := fun k ↦
      if hk : k.val = 0 then B else A ⟨k.val - 1, by omega⟩ ∩ B
    have hD0 : D 0 = B := by simp [D]
    have hstep : ∀ k : Fin (m + 1),
        ν (insertChain A B k.castSucc) + ν (A k ∩ B) = ν (A k) + ν (D k) := fun k ↦ by
      by_cases hk0 : k.val = 0
      · have hkeq : k = 0 := Fin.ext hk0
        subst hkeq
        have hC : insertChain A B (0 : Fin (m + 1)).castSucc = A 0 ∪ B := by
          unfold insertChain; simp
        rw [hC, hD0]
        rcases hcomp 0 with hAB | hBA
        · rw [union_eq_right.mpr hAB, inter_eq_left.mpr hAB, add_comm]
        · rw [union_eq_left.mpr hBA, inter_eq_right.mpr hBA]
      · have hC : insertChain A B k.castSucc = A k ∪ (A ⟨k.val - 1, by omega⟩ ∩ B) := by
          unfold insertChain; simp [hk0, k.isLt]
        have hD : D k = A ⟨k.val - 1, by omega⟩ ∩ B := dite_eq_right_iff.mpr fun h ↦ absurd h hk0
        have hsub : A k ⊆ A ⟨k.val - 1, by omega⟩ :=
          hAanti (show (⟨k.val - 1, by omega⟩ : Fin (m + 1)) ≤ k from Nat.sub_le k.val 1)
        have hinter : A k ∩ (A ⟨k.val - 1, by omega⟩ ∩ B) = A k ∩ B := by
          ext x; exact ⟨fun ⟨hxk, _, hxB⟩ ↦ ⟨hxk, hxB⟩, fun ⟨hxk, hxB⟩ ↦ ⟨hxk, hsub hxk, hxB⟩⟩
        rw [hC, hD, ← hinter]
        rcases hcomp k with hAB | hBA
        · have hsub' : A k ⊆ A ⟨k.val - 1, by omega⟩ ∩ B := subset_inter hsub hAB
          rw [union_eq_right.mpr hsub', inter_eq_left.mpr hsub', add_comm]
        · have hsub' : A ⟨k.val - 1, by omega⟩ ∩ B ⊆ A k := inter_subset_right.trans hBA
          rw [union_eq_left.mpr hsub', inter_eq_right.mpr hsub']
    have hsum : ∑ k : Fin (m + 1), (ν (insertChain A B k.castSucc) + ν (A k ∩ B)) =
        ∑ k : Fin (m + 1), (ν (A k) + ν (D k)) :=
      Finset.sum_congr rfl fun k _ ↦ hstep k
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have hDsum : ∑ k : Fin (m + 1), ν (D k) = ν B + ∑ k : Fin m, ν (A k.castSucc ∩ B) := by
      rw [Fin.sum_univ_succ, hD0]
      exact congrArg (ν B + ·) (Finset.sum_congr rfl fun k _ ↦ by simp [D]; rfl)
    have hAinter : ∑ k : Fin (m + 1), ν (A k ∩ B) =
        (∑ k : Fin m, ν (A k.castSucc ∩ B)) + ν (A (Fin.last m) ∩ B) := Fin.sum_univ_castSucc _
    have hlast : insertChain A B (Fin.last (m + 1)) = A (Fin.last m) ∩ B := by
      unfold insertChain; simp; rfl
    rw [Fin.sum_univ_castSucc, hlast]
    rw [hDsum, hAinter] at hsum
    linarith

private lemma choquetIntegral_chain_add_le (hν : IsSubmodularCapacity ν) :
    ∀ {m₁ m₂ : ℕ} {A : Fin m₁ → Set α} {B : Fin m₂ → Set α},
      (∀ k, MeasurableSet (A k)) → (∀ ⦃i j⦄, i ≤ j → A j ⊆ A i) →
      (∀ k, MeasurableSet (B k)) → (∀ ⦃i j⦄, i ≤ j → B j ⊆ B i) →
      choquetIntegral ν
        (fun x ↦ (∑ k : Fin m₁, (A k).indicator (fun _ ↦ (1 : ℝ)) x) +
          ∑ k : Fin m₂, (B k).indicator (fun _ ↦ (1 : ℝ)) x) ≤
        (∑ k : Fin m₁, ν (A k)) + ∑ k : Fin m₂, ν (B k) := by
  intro m₁ m₂
  induction m₂ generalizing m₁ with
  | zero =>
    intro A B hAm hAa _ _
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact le_of_eq (choquetIntegral_chain_sum hν.isMonotoneCapacity hAm hAa)
  | succ m₂ ih =>
    intro A B hAm hAa hBm hBa
    let A' : Fin (m₁ + 1) → Set α := insertChain A (B 0)
    let B' : Fin m₂ → Set α := fun k ↦ B k.succ
    have hfun : (fun x ↦ (∑ k : Fin m₁, (A k).indicator (fun _ ↦ (1 : ℝ)) x) +
        ∑ k : Fin (m₂ + 1), (B k).indicator (fun _ ↦ (1 : ℝ)) x) =
      (fun x ↦ (∑ k : Fin (m₁ + 1), (A' k).indicator (fun _ ↦ (1 : ℝ)) x) +
        ∑ k : Fin m₂, (B' k).indicator (fun _ ↦ (1 : ℝ)) x) := by
      ext x
      rw [Fin.sum_univ_succ, insertChain_indicator_sum hAa x]
      change _ = _ + ∑ k : Fin m₂, (B k.succ).indicator (fun _ ↦ (1 : ℝ)) x
      ring
    rw [hfun]
    have h1 := ih (insertChain_measurable hAm (hBm 0)) (insertChain_antitone hAa)
      (fun k ↦ hBm k.succ) (fun _ _ hij ↦ hBa (Fin.succ_le_succ_iff.mpr hij))
    have h2 := insertChain_sum_le hν hAm hAa (hBm 0)
    have h3 : ∑ k : Fin (m₂ + 1), ν (B k) = ν (B 0) + ∑ k : Fin m₂, ν (B' k) :=
      Fin.sum_univ_succ _
    linarith

private lemma choquetIntegral_chain_add_eq_of_comparable (hν : IsMonotoneCapacity ν) :
    ∀ {m₁ m₂ : ℕ} {A : Fin m₁ → Set α} {B : Fin m₂ → Set α},
      (∀ k, MeasurableSet (A k)) → (∀ ⦃i j⦄, i ≤ j → A j ⊆ A i) →
      (∀ k, MeasurableSet (B k)) → (∀ ⦃i j⦄, i ≤ j → B j ⊆ B i) →
      (∀ i j, A i ⊆ B j ∨ B j ⊆ A i) →
      choquetIntegral ν
        (fun x ↦ (∑ k : Fin m₁, (A k).indicator (fun _ ↦ (1 : ℝ)) x) +
          ∑ k : Fin m₂, (B k).indicator (fun _ ↦ (1 : ℝ)) x) =
        (∑ k : Fin m₁, ν (A k)) + ∑ k : Fin m₂, ν (B k) := by
  intro m₁ m₂
  induction m₂ generalizing m₁ with
  | zero =>
    intro A B hAm hAa _ _ _
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact choquetIntegral_chain_sum hν hAm hAa
  | succ m₂ ih =>
    intro A B hAm hAa hBm hBa hcomp
    let A' : Fin (m₁ + 1) → Set α := insertChain A (B 0)
    let B' : Fin m₂ → Set α := fun k ↦ B k.succ
    have hcomp' : ∀ i j, A' i ⊆ B' j ∨ B' j ⊆ A' i := fun i j ↦ by
      have hBsub : B' j ⊆ B 0 := hBa (Fin.zero_le _)
      unfold A' insertChain
      split_ifs with h0 hm hm2
      · rcases hcomp ⟨0, hm⟩ j.succ with _ | h2
        · exact Or.inr (hBsub.trans subset_union_right)
        · exact Or.inr (h2.trans subset_union_left)
      · exact Or.inr hBsub
      · rcases hcomp ⟨i.val, hm2⟩ j.succ with h1 | h2
        · rcases hcomp ⟨i.val - 1, by omega⟩ j.succ with h3 | h4
          · exact Or.inl (union_subset h1 (inter_subset_left.trans h3))
          · exact Or.inr ((subset_inter h4 hBsub).trans subset_union_right)
        · exact Or.inr (h2.trans subset_union_left)
      · rcases hcomp ⟨m₁ - 1, by omega⟩ j.succ with h3 | h4
        · exact Or.inl (inter_subset_left.trans h3)
        · exact Or.inr (subset_inter h4 hBsub)
    have hfun : (fun x ↦ (∑ k : Fin m₁, (A k).indicator (fun _ ↦ (1 : ℝ)) x) +
        ∑ k : Fin (m₂ + 1), (B k).indicator (fun _ ↦ (1 : ℝ)) x) =
      (fun x ↦ (∑ k : Fin (m₁ + 1), (A' k).indicator (fun _ ↦ (1 : ℝ)) x) +
        ∑ k : Fin m₂, (B' k).indicator (fun _ ↦ (1 : ℝ)) x) := by
      ext x
      rw [Fin.sum_univ_succ, insertChain_indicator_sum hAa x]
      change _ = _ + ∑ k : Fin m₂, (B k.succ).indicator (fun _ ↦ (1 : ℝ)) x
      ring
    rw [hfun, ih (insertChain_measurable hAm (hBm 0)) (insertChain_antitone hAa)
        (fun k ↦ hBm k.succ) (fun _ _ hij ↦ hBa (Fin.succ_le_succ_iff.mpr hij)) hcomp',
      insertChain_sum_eq_of_comparable hAa (fun k ↦ hcomp k 0)]
    have h3 : ∑ k : Fin (m₂ + 1), ν (B k) = ν (B 0) + ∑ k : Fin m₂, ν (B' k) :=
      Fin.sum_univ_succ _
    linarith

private lemma chain_approx_props {f : α → ℝ} (hf : Measurable f)
    {M : ℕ} (hf0 : ∀ x, 0 ≤ f x) (hfM : ∀ x, f x ≤ M) {n : ℕ} (hn : 0 < n) :
    let m := n * M + 1
    let A : Fin m → Set α := fun k ↦ {x | ((k.val + 1 : ℕ) : ℝ) / (n : ℝ) ≤ f x}
    let sf : α → ℝ := fun x ↦ ∑ k : Fin m, (A k).indicator (fun _ ↦ (1 : ℝ)) x
    (∀ k, MeasurableSet (A k)) ∧
    (∀ ⦃i j : Fin m⦄, i ≤ j → A j ⊆ A i) ∧
    Measurable sf ∧
    (∃ C, ∀ x, |sf x| ≤ C) ∧
    (∀ x, (1 / (n : ℝ)) * sf x ≤ f x) ∧
    (∀ x, f x ≤ (1 / (n : ℝ)) * sf x + 1 / (n : ℝ)) := by
  intro m A sf
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hAm : ∀ k, MeasurableSet (A k) := fun k ↦ measurableSet_superlevel hf _
  have hAa : ∀ ⦃i j : Fin m⦄, i ≤ j → A j ⊆ A i := fun i j hij x hx ↦ by
    change ((i.val + 1 : ℕ) : ℝ) / (n : ℝ) ≤ f x
    have hij' : i.val ≤ j.val := hij
    exact le_trans (by gcongr) hx
  have hcard : ∀ x, sf x = (Nat.floor ((n : ℝ) * f x) : ℝ) := fun x ↦ by
    let q : ℕ := Nat.floor ((n : ℝ) * f x)
    have hq_lt : q < m := by
      have hq_le : q ≤ n * M := Nat.floor_le_of_le (by
        have := mul_le_mul_of_nonneg_left (hfM x) hn_pos.le
        simpa [Nat.cast_mul] using this)
      omega
    have hmem : ∀ k : Fin m, x ∈ A k ↔ k.val < q := fun k ↦ by
      simp only [A, mem_ofPred_eq, div_le_iff₀ hn_pos]
      rw [mul_comm (f x) (n : ℝ)]
      exact ⟨fun hk ↦ Nat.lt_of_succ_le (Nat.le_floor (by exact_mod_cast hk)),
        fun hk ↦ le_trans (by exact_mod_cast hk : ((k.val + 1 : ℕ) : ℝ) ≤ (q : ℝ))
          (Nat.floor_le (mul_nonneg hn_pos.le (hf0 x)))⟩
    have hsum : sf x = ∑ _k ∈ Finset.Iio (⟨q, hq_lt⟩ : Fin m), (1 : ℝ) := by
      change ∑ k : Fin m, (A k).indicator (fun _ ↦ (1 : ℝ)) x = _
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.Iio (⟨q, hq_lt⟩ : Fin m)))
        (fun k _ hk ↦ Set.indicator_of_notMem (mt (hmem k).mp (by simpa [Fin.lt_def] using hk)) _)]
      exact Finset.sum_congr rfl fun k hk ↦
        Set.indicator_of_mem ((hmem k).mpr (by simpa [Fin.lt_def] using hk)) _
    rw [hsum, Finset.sum_const, Fin.card_Iio, nsmul_eq_mul, mul_one]
  refine ⟨hAm, hAa,
    Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.indicator (hAm k),
    ⟨m, fun x ↦ by
      rw [abs_of_nonneg (Finset.sum_nonneg fun k _ ↦
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)]
      exact (Finset.sum_le_sum fun k _ ↦
        Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x).trans (by simp)⟩,
    fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [hcard x, one_div, inv_mul_eq_div, div_le_iff₀ hn_pos, mul_comm (f x)]
    exact Nat.floor_le (mul_nonneg hn_pos.le (hf0 x))
  · rw [hcard x, one_div, inv_mul_eq_div, ← one_div, ← add_div, le_div_iff₀ hn_pos, mul_comm (f x)]
    exact (Nat.lt_floor_add_one ((n : ℝ) * f x)).le

omit [MeasurableSpace α] in
private lemma bdd_smul {f : α → ℝ} (hf : ∃ C, ∀ x, |f x| ≤ C) {c : ℝ} (hc : 0 ≤ c) :
    ∃ C, ∀ x, |c * f x| ≤ C := by
  rcases hf with ⟨C, hC⟩
  exact ⟨c * C, fun x ↦ by
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (hC x) hc⟩

omit [MeasurableSpace α] in
private lemma bdd_add_const {f : α → ℝ} (hf : ∃ C, ∀ x, |f x| ≤ C) (c : ℝ) :
    ∃ C, ∀ x, |f x + c| ≤ C := by
  rcases hf with ⟨C, hC⟩
  exact ⟨C + |c|, fun x ↦ le_trans (abs_add_le _ _) (add_le_add (hC x) le_rfl)⟩

omit [MeasurableSpace α] in
private lemma bdd_add {f g : α → ℝ} (hf : ∃ C, ∀ x, |f x| ≤ C) (hg : ∃ C, ∀ x, |g x| ≤ C) :
    ∃ C, ∀ x, |f x + g x| ≤ C := by
  rcases hf with ⟨C1, hC1⟩; rcases hg with ⟨C2, hC2⟩
  exact ⟨C1 + C2, fun x ↦ le_trans (abs_add_le _ _) (add_le_add (hC1 x) (hC2 x))⟩

private lemma le_of_le_add_inv_mul {a b : ℝ} (c : ℝ)
    (h : ∀ n : ℕ, 0 < n → a ≤ b + (2 / (n : ℝ)) * c) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  set δ := a - b
  have hδ : 0 < δ := sub_pos.mpr hlt
  rcases exists_nat_gt (2 * c / δ) with ⟨n, hn⟩
  have hn_pos : 0 < n + 1 := Nat.succ_pos n
  have h1 := h (n + 1) hn_pos
  have hn_cast_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn' : 2 * c / δ < ((n + 1 : ℕ) : ℝ) := lt_trans hn (by push_cast; linarith)
  have h2 : (2 / ((n + 1 : ℕ) : ℝ)) * c < δ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hn_cast_pos]
    linarith [(div_lt_iff₀ hδ).mp hn']
  linarith

private lemma choquetIntegral_add_le_of_nonneg (hν : IsSubmodularCapacity ν) {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfb : ∃ M, ∀ x, |f x| ≤ M) (hgb : ∃ M, ∀ x, |g x| ≤ M) :
    choquetIntegral ν (f + g) ≤ choquetIntegral ν f + choquetIntegral ν g := by
  rcases hfb with ⟨Mf, hMf⟩; rcases hgb with ⟨Mg, hMg⟩
  let M : ℕ := Nat.ceil (max Mf Mg)
  have hfM : ∀ x, f x ≤ M := fun x ↦
    le_trans (le_trans (le_abs_self _) (hMf x)) (le_trans (le_max_left _ _) (Nat.le_ceil _))
  have hgM : ∀ x, g x ≤ M := fun x ↦
    le_trans (le_trans (le_abs_self _) (hMg x)) (le_trans (le_max_right _ _) (Nat.le_ceil _))
  have hνm := hν.isMonotoneCapacity
  refine le_of_le_add_inv_mul (ν univ) fun n hn ↦ ?_
  have hc0 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  let m := n * M + 1
  let A : Fin m → Set α := fun k ↦ {x | ((k.val + 1 : ℕ) : ℝ) / (n : ℝ) ≤ f x}
  let B : Fin m → Set α := fun k ↦ {x | ((k.val + 1 : ℕ) : ℝ) / (n : ℝ) ≤ g x}
  let sf : α → ℝ := fun x ↦ ∑ k : Fin m, (A k).indicator (fun _ ↦ (1 : ℝ)) x
  let sg : α → ℝ := fun x ↦ ∑ k : Fin m, (B k).indicator (fun _ ↦ (1 : ℝ)) x
  rcases chain_approx_props hf hf0 hfM hn with ⟨hAm, hAa, hsf_m, hsf_b, hAle, hAge⟩
  rcases chain_approx_props hg hg0 hgM hn with ⟨hBm, hBa, hsg_m, hsg_b, hBle, hBge⟩
  have hsfg_b := bdd_add hsf_b hsg_b
  have hsc_b := bdd_smul hsfg_b hc0
  have h1 : choquetIntegral ν (f + g) ≤
      choquetIntegral ν (fun x ↦ (1 / (n : ℝ)) * (sf x + sg x) + 2 / (n : ℝ)) :=
    choquetIntegral_mono hνm (hf.add hg)
      ((measurable_const.mul (hsf_m.add hsg_m)).add measurable_const)
      (bdd_add ⟨Mf, hMf⟩ ⟨Mg, hMg⟩) (bdd_add_const hsc_b _) fun x ↦ by
        change f x + g x ≤ (1 / (n : ℝ)) * (sf x + sg x) + 2 / (n : ℝ)
        have hf' : f x ≤ (1 / (n : ℝ)) * sf x + 1 / (n : ℝ) := hAge x
        have hg' : g x ≤ (1 / (n : ℝ)) * sg x + 1 / (n : ℝ) := hBge x
        have hlin : (1 / (n : ℝ)) * sf x + 1 / (n : ℝ) + ((1 / (n : ℝ)) * sg x + 1 / (n : ℝ)) =
            (1 / (n : ℝ)) * (sf x + sg x) + 2 / (n : ℝ) := by ring
        linarith
  have h2 : choquetIntegral ν (fun x ↦ (1 / (n : ℝ)) * (sf x + sg x) + 2 / (n : ℝ)) =
      (1 / (n : ℝ)) * choquetIntegral ν (fun x ↦ sf x + sg x) + (2 / (n : ℝ)) * ν univ := by
    rw [choquetIntegral_add_const hνm (f := fun x ↦ (1 / (n : ℝ)) * (sf x + sg x))
        (measurable_const.mul (hsf_m.add hsg_m)) hsc_b (2 / (n : ℝ)),
      choquetIntegral_smul_of_nonneg hνm (f := fun x ↦ sf x + sg x)
        (hsf_m.add hsg_m) hsfg_b hc0]
  have h3 : choquetIntegral ν (fun x ↦ sf x + sg x) ≤
      choquetIntegral ν sf + choquetIntegral ν sg := by
    rw [choquetIntegral_chain_sum hνm hAm hAa, choquetIntegral_chain_sum hνm hBm hBa]
    exact choquetIntegral_chain_add_le hν hAm hAa hBm hBa
  have h4 : (1 / (n : ℝ)) * choquetIntegral ν sf ≤ choquetIntegral ν f := by
    rw [← choquetIntegral_smul_of_nonneg hνm hsf_m hsf_b hc0]
    exact choquetIntegral_mono hνm (measurable_const.mul hsf_m) hf (bdd_smul hsf_b hc0)
      ⟨Mf, hMf⟩ hAle
  have h5 : (1 / (n : ℝ)) * choquetIntegral ν sg ≤ choquetIntegral ν g := by
    rw [← choquetIntegral_smul_of_nonneg hνm hsg_m hsg_b hc0]
    exact choquetIntegral_mono hνm (measurable_const.mul hsg_m) hg (bdd_smul hsg_b hc0)
      ⟨Mg, hMg⟩ hBle
  have h6 := mul_le_mul_of_nonneg_left h3 hc0
  linarith

/-- **Choquet's subadditivity theorem**: for a submodular capacity `ν` and bounded measurable
functions `f, g : α → ℝ`, `choquetIntegral ν (f + g) ≤ choquetIntegral ν f + choquetIntegral ν g`.
-/
theorem choquetIntegral_add_le (hν : IsSubmodularCapacity ν) {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hfb : ∃ M, ∀ x, |f x| ≤ M) (hgb : ∃ M, ∀ x, |g x| ≤ M) :
    choquetIntegral ν (f + g) ≤ choquetIntegral ν f + choquetIntegral ν g := by
  rcases hfb with ⟨Mf, hMf⟩; rcases hgb with ⟨Mg, hMg⟩
  let C : ℝ := max (max Mf Mg) 0
  have hMfC : Mf ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hMgC : Mg ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hsub := choquetIntegral_add_le_of_nonneg hν (f := fun x ↦ f x + C) (g := fun x ↦ g x + C)
    (hf.add measurable_const) (hg.add measurable_const)
    (fun x ↦ by linarith [(abs_le.mp (hMf x)).1])
    (fun x ↦ by linarith [(abs_le.mp (hMg x)).1])
    (bdd_add_const ⟨Mf, hMf⟩ C) (bdd_add_const ⟨Mg, hMg⟩ C)
  have hνm := hν.isMonotoneCapacity
  have hsum_eq : (fun x ↦ f x + C) + (fun x ↦ g x + C) = fun x ↦ (f + g) x + 2 * C := by
    ext x; simp only [Pi.add_apply]; ring
  rw [hsum_eq, choquetIntegral_add_const hνm (hf.add hg) (bdd_add ⟨Mf, hMf⟩ ⟨Mg, hMg⟩) (2 * C),
    choquetIntegral_add_const hνm hf ⟨Mf, hMf⟩ C,
    choquetIntegral_add_const hνm hg ⟨Mg, hMg⟩ C] at hsub
  linarith

private lemma choquetIntegral_add_of_comonotone_of_nonneg (hν : IsMonotoneCapacity ν)
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfb : ∃ M, ∀ x, |f x| ≤ M) (hgb : ∃ M, ∀ x, |g x| ≤ M)
    (hcom : ∀ s t, 0 ≤ (f s - f t) * (g s - g t)) :
    choquetIntegral ν (f + g) = choquetIntegral ν f + choquetIntegral ν g := by
  rcases hfb with ⟨Mf, hMf⟩; rcases hgb with ⟨Mg, hMg⟩
  let M : ℕ := Nat.ceil (max Mf Mg)
  have hfM : ∀ x, f x ≤ M := fun x ↦
    le_trans (le_trans (le_abs_self _) (hMf x)) (le_trans (le_max_left _ _) (Nat.le_ceil _))
  have hgM : ∀ x, g x ≤ M := fun x ↦
    le_trans (le_trans (le_abs_self _) (hMg x)) (le_trans (le_max_right _ _) (Nat.le_ceil _))
  have hbound : ∀ n : ℕ, 0 < n →
      |choquetIntegral ν (f + g) - (choquetIntegral ν f + choquetIntegral ν g)| ≤
        (2 / (n : ℝ)) * ν univ := fun n hn ↦ by
    have hc0 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    let m := n * M + 1
    let A : Fin m → Set α := fun k ↦ {x | ((k.val + 1 : ℕ) : ℝ) / (n : ℝ) ≤ f x}
    let B : Fin m → Set α := fun k ↦ {x | ((k.val + 1 : ℕ) : ℝ) / (n : ℝ) ≤ g x}
    let sf : α → ℝ := fun x ↦ ∑ k : Fin m, (A k).indicator (fun _ ↦ (1 : ℝ)) x
    let sg : α → ℝ := fun x ↦ ∑ k : Fin m, (B k).indicator (fun _ ↦ (1 : ℝ)) x
    rcases chain_approx_props hf hf0 hfM hn with ⟨hAm, hAa, hsf_m, hsf_b, hAle, hAge⟩
    rcases chain_approx_props hg hg0 hgM hn with ⟨hBm, hBa, hsg_m, hsg_b, hBle, hBge⟩
    have hsfg_b := bdd_add hsf_b hsg_b
    have hsf_sc_b := bdd_smul hsf_b hc0
    have hsg_sc_b := bdd_smul hsg_b hc0
    have hsfg_sc_b := bdd_smul hsfg_b hc0
    have heq_step : choquetIntegral ν (fun x ↦ (1 / (n : ℝ)) * (sf x + sg x)) =
        choquetIntegral ν (fun x ↦ (1 / (n : ℝ)) * sf x) +
          choquetIntegral ν (fun x ↦ (1 / (n : ℝ)) * sg x) := by
      rw [choquetIntegral_smul_of_nonneg hν (f := fun x ↦ sf x + sg x)
          (hsf_m.add hsg_m) hsfg_b hc0,
        choquetIntegral_smul_of_nonneg hν hsf_m hsf_b hc0,
        choquetIntegral_smul_of_nonneg hν hsg_m hsg_b hc0,
        choquetIntegral_chain_add_eq_of_comparable hν hAm hAa hBm hBa
          (fun _ _ ↦ superlevels_comparable_of_comonotone hcom _ _),
        choquetIntegral_chain_sum hν hAm hAa, choquetIntegral_chain_sum hν hBm hBa]
      ring
    have hlo_f : choquetIntegral ν (fun x ↦ (1 / (n : ℝ)) * sf x) ≤ choquetIntegral ν f :=
      choquetIntegral_mono hν (measurable_const.mul hsf_m) hf hsf_sc_b ⟨Mf, hMf⟩ hAle
    have hhi_f : choquetIntegral ν f ≤
        choquetIntegral ν (fun x ↦ (1 / (n : ℝ)) * sf x) + (1 / (n : ℝ)) * ν univ := by
      rw [← choquetIntegral_add_const hν (f := fun x ↦ (1 / (n : ℝ)) * sf x)
        (measurable_const.mul hsf_m) hsf_sc_b (1 / (n : ℝ))]
      exact choquetIntegral_mono hν hf ((measurable_const.mul hsf_m).add measurable_const)
        ⟨Mf, hMf⟩ (bdd_add_const hsf_sc_b _) hAge
    have hlo_g : choquetIntegral ν (fun x ↦ (1 / (n : ℝ)) * sg x) ≤ choquetIntegral ν g :=
      choquetIntegral_mono hν (measurable_const.mul hsg_m) hg hsg_sc_b ⟨Mg, hMg⟩ hBle
    have hhi_g : choquetIntegral ν g ≤
        choquetIntegral ν (fun x ↦ (1 / (n : ℝ)) * sg x) + (1 / (n : ℝ)) * ν univ := by
      rw [← choquetIntegral_add_const hν (f := fun x ↦ (1 / (n : ℝ)) * sg x)
        (measurable_const.mul hsg_m) hsg_sc_b (1 / (n : ℝ))]
      exact choquetIntegral_mono hν hg ((measurable_const.mul hsg_m).add measurable_const)
        ⟨Mg, hMg⟩ (bdd_add_const hsg_sc_b _) hBge
    have hlo_fg : choquetIntegral ν (fun x ↦ (1 / (n : ℝ)) * (sf x + sg x)) ≤
        choquetIntegral ν (f + g) :=
      choquetIntegral_mono hν (measurable_const.mul (hsf_m.add hsg_m)) (hf.add hg)
        hsfg_sc_b (bdd_add ⟨Mf, hMf⟩ ⟨Mg, hMg⟩) fun x ↦ by
          change (1 / (n : ℝ)) * (sf x + sg x) ≤ f x + g x
          have hf' : (1 / (n : ℝ)) * sf x ≤ f x := hAle x
          have hg' : (1 / (n : ℝ)) * sg x ≤ g x := hBle x
          linarith
    have hhi_fg : choquetIntegral ν (f + g) ≤
        choquetIntegral ν (fun x ↦ (1 / (n : ℝ)) * (sf x + sg x)) + (2 / (n : ℝ)) * ν univ := by
      rw [← choquetIntegral_add_const hν (f := fun x ↦ (1 / (n : ℝ)) * (sf x + sg x))
        (measurable_const.mul (hsf_m.add hsg_m)) hsfg_sc_b (2 / (n : ℝ))]
      exact choquetIntegral_mono hν (hf.add hg)
        ((measurable_const.mul (hsf_m.add hsg_m)).add measurable_const)
        (bdd_add ⟨Mf, hMf⟩ ⟨Mg, hMg⟩) (bdd_add_const hsfg_sc_b _) fun x ↦ by
          change f x + g x ≤ (1 / (n : ℝ)) * (sf x + sg x) + 2 / (n : ℝ)
          have hf' : f x ≤ (1 / (n : ℝ)) * sf x + 1 / (n : ℝ) := hAge x
          have hg' : g x ≤ (1 / (n : ℝ)) * sg x + 1 / (n : ℝ) := hBge x
          have hlin : (1 / (n : ℝ)) * sf x + 1 / (n : ℝ) + ((1 / (n : ℝ)) * sg x + 1 / (n : ℝ)) =
              (1 / (n : ℝ)) * (sf x + sg x) + 2 / (n : ℝ) := by ring
          linarith
    have h2n : (2 / (n : ℝ)) * ν univ = (1 / (n : ℝ)) * ν univ + (1 / (n : ℝ)) * ν univ := by ring
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h0 : |choquetIntegral ν (f + g) - (choquetIntegral ν f + choquetIntegral ν g)| ≤ 0 := by
    refine le_of_le_add_inv_mul (ν univ) fun n hn ↦ ?_
    simpa only [zero_add] using hbound n hn
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

/-- **Comonotonic additivity** of the Choquet integral: if `ν` is a monotone capacity and `f, g`
are comonotonic bounded measurable functions, then
`choquetIntegral ν (f + g) = choquetIntegral ν f + choquetIntegral ν g`. -/
theorem choquetIntegral_add_of_comonotone (hν : IsMonotoneCapacity ν) {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hfb : ∃ M, ∀ x, |f x| ≤ M) (hgb : ∃ M, ∀ x, |g x| ≤ M)
    (hcom : ∀ s t, 0 ≤ (f s - f t) * (g s - g t)) :
    choquetIntegral ν (f + g) = choquetIntegral ν f + choquetIntegral ν g := by
  rcases hfb with ⟨Mf, hMf⟩; rcases hgb with ⟨Mg, hMg⟩
  let C : ℝ := max (max Mf Mg) 0
  have hMfC : Mf ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hMgC : Mg ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have heq := choquetIntegral_add_of_comonotone_of_nonneg hν (f := fun x ↦ f x + C)
    (g := fun x ↦ g x + C) (hf.add measurable_const) (hg.add measurable_const)
    (fun x ↦ by linarith [(abs_le.mp (hMf x)).1])
    (fun x ↦ by linarith [(abs_le.mp (hMg x)).1])
    (bdd_add_const ⟨Mf, hMf⟩ C) (bdd_add_const ⟨Mg, hMg⟩ C)
    (fun s t ↦ by simpa only [add_sub_add_right_eq_sub] using hcom s t)
  have hsum_eq : (fun x ↦ f x + C) + (fun x ↦ g x + C) = fun x ↦ (f + g) x + 2 * C := by
    ext x; simp only [Pi.add_apply]; ring
  rw [hsum_eq, choquetIntegral_add_const hν (hf.add hg) (bdd_add ⟨Mf, hMf⟩ ⟨Mg, hMg⟩) (2 * C),
    choquetIntegral_add_const hν hf ⟨Mf, hMf⟩ C,
    choquetIntegral_add_const hν hg ⟨Mg, hMg⟩ C] at heq
  linarith

end SubadditivityAndComonotonic

/-! ### Set-Restricted Choquet Integral and Concrete Evaluations -/

/-- Congruence of `choquetSetIntegral` for functions agreeing on `S`. -/
theorem choquetSetIntegral_congr {α : Type*} {ν : Set α → ℝ} {S : Set α}
    {f g : α → ℝ} (hfg : EqOn f g S) :
    choquetSetIntegral ν S f = choquetSetIntegral ν S g := by
  have hset : ∀ t : ℝ, {x | t ≤ f x} ∩ S = {x | t ≤ g x} ∩ S := fun t ↦ by
    ext x; simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨hx, hS⟩ ↦ ⟨by rwa [← hfg hS], hS⟩, fun ⟨hx, hS⟩ ↦ ⟨by rwa [hfg hS], hS⟩⟩
  simp only [choquetSetIntegral_def, choquetIntegral_def, hset]

section SetChoquet

variable {α : Type*} [MeasurableSpace α] {ν : Set α → ℝ} {S : Set α}

/-- The set-restricted Choquet integral of a constant `c` over a measurable set `S` is `c * ν S`.
-/
theorem choquetSetIntegral_const (hν : IsMonotoneCapacity ν) (hS : MeasurableSet S) (c : ℝ) :
    choquetSetIntegral ν S (fun _ ↦ c) = c * ν S := by
  simpa only [choquetSetIntegral_def, univ_inter] using choquetIntegral_const (hν.restrict hS) c

/-- The set-restricted Choquet integral of `0` over a measurable set `S` is `0`. -/
theorem choquetSetIntegral_zero (hν : IsMonotoneCapacity ν) (hS : MeasurableSet S) :
    choquetSetIntegral ν S 0 = 0 := by
  change choquetSetIntegral ν S (fun _ ↦ (0 : ℝ)) = 0
  rw [choquetSetIntegral_const hν hS 0, zero_mul]

/-- Monotonicity of `choquetSetIntegral` on bounded measurable functions. -/
theorem choquetSetIntegral_mono (hν : IsMonotoneCapacity ν) (hS : MeasurableSet S)
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfb : ∃ M, ∀ x, |f x| ≤ M) (hgb : ∃ M, ∀ x, |g x| ≤ M) (hfg : f ≤ g) :
    choquetSetIntegral ν S f ≤ choquetSetIntegral ν S g :=
  choquetIntegral_mono (hν.restrict hS) hf hg hfb hgb hfg

/-- Translatability of `choquetSetIntegral`. -/
theorem choquetSetIntegral_add_const (hν : IsMonotoneCapacity ν) (hS : MeasurableSet S)
    {f : α → ℝ} (hf : Measurable f) (hfb : ∃ M, ∀ x, |f x| ≤ M) (c : ℝ) :
    choquetSetIntegral ν S (fun x ↦ f x + c) = choquetSetIntegral ν S f + c * ν S := by
  simpa only [choquetSetIntegral_def, univ_inter] using
    choquetIntegral_add_const (hν.restrict hS) hf hfb c

/-- Positive homogeneity of `choquetSetIntegral`. -/
theorem choquetSetIntegral_smul_of_nonneg (hν : IsMonotoneCapacity ν) (hS : MeasurableSet S)
    {f : α → ℝ} (hf : Measurable f) (hfb : ∃ M, ∀ x, |f x| ≤ M) {c : ℝ} (hc : 0 ≤ c) :
    choquetSetIntegral ν S (fun x ↦ c * f x) = c * choquetSetIntegral ν S f :=
  choquetIntegral_smul_of_nonneg (hν.restrict hS) hf hfb hc

/-- Subadditivity of `choquetSetIntegral` for a submodular capacity `ν`. -/
theorem choquetSetIntegral_add_le (hν : IsSubmodularCapacity ν) (hS : MeasurableSet S)
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfb : ∃ M, ∀ x, |f x| ≤ M) (hgb : ∃ M, ∀ x, |g x| ≤ M) :
    choquetSetIntegral ν S (f + g) ≤ choquetSetIntegral ν S f + choquetSetIntegral ν S g :=
  choquetIntegral_add_le (hν.restrict hS) hf hg hfb hgb

/-- Comonotonic additivity of `choquetSetIntegral` for a monotone capacity `ν`. -/
theorem choquetSetIntegral_add_of_comonotone (hν : IsMonotoneCapacity ν) (hS : MeasurableSet S)
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfb : ∃ M, ∀ x, |f x| ≤ M) (hgb : ∃ M, ∀ x, |g x| ≤ M)
    (hcom : ∀ s t, 0 ≤ (f s - f t) * (g s - g t)) :
    choquetSetIntegral ν S (f + g) = choquetSetIntegral ν S f + choquetSetIntegral ν S g :=
  choquetIntegral_add_of_comonotone (hν.restrict hS) hf hg hfb hgb hcom

omit [MeasurableSpace α] in
private lemma bdd_indicator_of_bddOn {f : α → ℝ} (hfb : ∃ B, ∀ x ∈ S, |f x| ≤ B) :
    ∃ B, ∀ x, |S.indicator f x| ≤ B := by
  classical
  rcases hfb with ⟨B, hB⟩
  refine ⟨max B 0, fun x ↦ ?_⟩
  by_cases hx : x ∈ S
  · simp [Set.indicator_of_mem hx, le_trans (hB x hx) (le_max_left _ _)]
  · simp [Set.indicator_of_notMem hx]

/-- Upper bound for `choquetSetIntegral` when `f ≤ M` on `S`. -/
theorem choquetSetIntegral_le_of_le (hν : IsMonotoneCapacity ν) (hS : MeasurableSet S)
    {f : α → ℝ} (hf : Measurable f) {M : ℝ} (hfb : ∃ B, ∀ x ∈ S, |f x| ≤ B)
    (hfM : ∀ x ∈ S, f x ≤ M) :
    choquetSetIntegral ν S f ≤ M * ν S := by
  classical
  let g : α → ℝ := S.indicator f
  let h : α → ℝ := fun x ↦ if x ∈ S then M else g x
  have hg_bdd := bdd_indicator_of_bddOn hfb
  have hh_bdd : ∃ B, ∀ x, |h x| ≤ B := by
    rcases hg_bdd with ⟨B, hB⟩
    refine ⟨max B |M|, fun x ↦ ?_⟩
    by_cases hx : x ∈ S
    · simp [h, hx]
    · simp only [h, hx, ↓reduceIte]; exact le_trans (hB x) (le_max_left _ _)
  calc choquetSetIntegral ν S f
      = choquetSetIntegral ν S g := choquetSetIntegral_congr fun x hx ↦ (indicator_of_mem hx f).symm
    _ ≤ choquetSetIntegral ν S h :=
        choquetSetIntegral_mono hν hS (hf.indicator hS)
          (Measurable.ite hS measurable_const (hf.indicator hS)) hg_bdd hh_bdd fun x ↦ by
            by_cases hx : x ∈ S <;> simp [h, g, hx, hfM]
    _ = choquetSetIntegral ν S (fun _ ↦ M) := choquetSetIntegral_congr fun x hx ↦ by simp [h, hx]
    _ = M * ν S := choquetSetIntegral_const hν hS M

/-- Lower bound for `choquetSetIntegral` when `m ≤ f` on `S`. -/
theorem le_choquetSetIntegral_of_le (hν : IsMonotoneCapacity ν) (hS : MeasurableSet S)
    {f : α → ℝ} (hf : Measurable f) {m : ℝ} (hfb : ∃ B, ∀ x ∈ S, |f x| ≤ B)
    (hfm : ∀ x ∈ S, m ≤ f x) :
    m * ν S ≤ choquetSetIntegral ν S f := by
  classical
  let g : α → ℝ := S.indicator f
  let h : α → ℝ := fun x ↦ if x ∈ S then m else g x
  have hg_bdd := bdd_indicator_of_bddOn hfb
  have hh_bdd : ∃ B, ∀ x, |h x| ≤ B := by
    rcases hg_bdd with ⟨B, hB⟩
    refine ⟨max B |m|, fun x ↦ ?_⟩
    by_cases hx : x ∈ S
    · simp [h, hx]
    · simp only [h, hx, ↓reduceIte]; exact le_trans (hB x) (le_max_left _ _)
  calc m * ν S
      = choquetSetIntegral ν S (fun _ ↦ m) := (choquetSetIntegral_const hν hS m).symm
    _ = choquetSetIntegral ν S h := choquetSetIntegral_congr fun x hx ↦ by simp [h, hx]
    _ ≤ choquetSetIntegral ν S g :=
        choquetSetIntegral_mono hν hS (Measurable.ite hS measurable_const (hf.indicator hS))
          (hf.indicator hS) hh_bdd hg_bdd fun x ↦ by
            by_cases hx : x ∈ S <;> simp [h, g, hx, hfm]
    _ = choquetSetIntegral ν S f := choquetSetIntegral_congr fun x hx ↦ indicator_of_mem hx f

/-- Sup-norm Lipschitz bound for `choquetSetIntegral` using only the bound on `S`. -/
theorem abs_choquetSetIntegral_sub_le (hν : IsMonotoneCapacity ν) (hS : MeasurableSet S)
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfb : ∃ M, ∀ x ∈ S, |f x| ≤ M) (hgb : ∃ M, ∀ x ∈ S, |g x| ≤ M)
    {ε : ℝ} (hfg : ∀ x ∈ S, |f x - g x| ≤ ε) :
    |choquetSetIntegral ν S f - choquetSetIntegral ν S g| ≤ ε * ν S := by
  by_cases hSne : S.Nonempty
  · rcases hSne with ⟨x₀, hx₀⟩
    have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) (hfg x₀ hx₀)
    have hfg' : ∀ x, |S.indicator f x - S.indicator g x| ≤ ε := fun x ↦ by
      by_cases hx : x ∈ S
      · simpa [Set.indicator_of_mem hx] using hfg x hx
      · simp [Set.indicator_of_notMem hx, hε0]
    rw [choquetSetIntegral_congr (fun x hx ↦ (indicator_of_mem hx f).symm),
      choquetSetIntegral_congr (fun x hx ↦ (indicator_of_mem hx g).symm)]
    simpa only [choquetSetIntegral_def, univ_inter] using
      abs_choquetIntegral_sub_le (hν.restrict hS) (hf.indicator hS) (hg.indicator hS)
        (bdd_indicator_of_bddOn hfb) (bdd_indicator_of_bddOn hgb) hfg'
  · have hSempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hSne
    subst hSempty
    simp [choquetSetIntegral_def, choquetIntegral_def, hν.map_empty]

/-- For a measure `μ` and measurable set `S` of finite measure, `choquetSetIntegral μ.real S f`
coincides with the set Bochner integral `∫ x in S, f x ∂μ` on bounded measurable functions. -/
theorem choquetSetIntegral_eq_setIntegral_of_measure (μ : Measure α) {S : Set α}
    (hS : MeasurableSet S) (hSfin : μ S ≠ ⊤) {f : α → ℝ} (hf : Measurable f)
    (hfb : ∃ M, ∀ x, |f x| ≤ M) :
    choquetSetIntegral μ.real S f = ∫ x in S, f x ∂μ := by
  have : IsFiniteMeasure (μ.restrict S) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hSfin.lt_top⟩
  have hcap : (fun A ↦ μ.real (A ∩ S)) = (μ.restrict S).real := by
    ext A; simp [Measure.real, Measure.restrict_apply' hS]
  rw [choquetSetIntegral_def, hcap]
  exact choquetIntegral_eq_integral_of_measure (μ.restrict S) hf hfb

/-- Uniform continuity transfer for a parametric Choquet integral: if `x ↦ F x y` varies
uniformly continuously in `y ∈ S` at `x₀`, then `x ↦ choquetSetIntegral ν S (F x)` is continuous
at `x₀`. -/
theorem continuousAt_choquetSetIntegral_of_uniform {X : Type*} [TopologicalSpace X]
    (hν : IsMonotoneCapacity ν) (hS : MeasurableSet S) {F : X → α → ℝ} {x₀ : X}
    (hmeas : ∀ x, Measurable (F x)) (hbdd : ∀ x, ∃ M, ∀ y ∈ S, |F x y| ≤ M)
    (hunif : ∀ ε > 0, ∀ᶠ x in nhds x₀, ∀ y ∈ S, |F x y - F x₀ y| ≤ ε) :
    ContinuousAt (fun x ↦ choquetSetIntegral ν S (F x)) x₀ := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hνS : 0 ≤ ν S := hν.nonneg hS
  have hpos : 0 < ν S + 1 := by linarith
  filter_upwards [hunif (ε / (2 * (ν S + 1))) (by positivity)] with x hx
  rw [Real.dist_eq]
  calc |choquetSetIntegral ν S (F x) - choquetSetIntegral ν S (F x₀)|
      ≤ (ε / (2 * (ν S + 1))) * ν S :=
        abs_choquetSetIntegral_sub_le hν hS (hmeas x) (hmeas x₀) (hbdd x) (hbdd x₀) hx
    _ < ε := by
        have h1 : (ε / (2 * (ν S + 1))) * ν S ≤ (ε / (2 * (ν S + 1))) * (ν S + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h2 : (ε / (2 * (ν S + 1))) * (ν S + 1) = ε / 2 := by field_simp [hpos.ne']
        linarith

private lemma isMonotoneCapacity_sqrtVolume_inter_Icc (a b : ℝ) :
    IsMonotoneCapacity (fun A ↦ sqrtMeasureCapacity volume (A ∩ Icc a b)) := by
  have hfin : volume (Icc a b) ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have h1 := (isSubmodularCapacity_sqrtMeasureCapacity_restrict volume hfin).isMonotoneCapacity
  have heq : (fun A ↦ sqrtMeasureCapacity volume (A ∩ Icc a b)) =
      sqrtMeasureCapacity (volume.restrict (Icc a b)) := by
    ext A; simp [sqrtMeasureCapacity, Measure.real, Measure.restrict_apply' measurableSet_Icc]
  rwa [heq]

/-- Explicit evaluation of the Choquet integral of `id` over `[a, b]` with respect to
`sqrtMeasureCapacity volume`. -/
theorem choquetSetIntegral_sqrtVolume_id {a b : ℝ} (hab : a ≤ b) :
    choquetSetIntegral (sqrtMeasureCapacity volume) (Icc a b) id =
      a * Real.sqrt (b - a) + (2 / 3 : ℝ) * (b - a) ^ ((3 : ℝ) / 2) := by
  let g : ℝ → ℝ := fun t ↦ max a (min b t)
  have hg_eq : EqOn id g (Icc a b) := fun t ⟨hat, htb⟩ ↦ by
    simp [g, min_eq_right htb, max_eq_right hat]
  rw [choquetSetIntegral_congr hg_eq, choquetSetIntegral_def,
    choquetIntegral_eq_add_intervalIntegral (isMonotoneCapacity_sqrtVolume_inter_Icc a b) (f := g)
      (measurable_const.max (measurable_const.min measurable_id)) hab
      (fun _ ↦ le_max_left _ _) (fun _ ↦ max_le hab (min_le_left _ _)),
    univ_inter, sqrtMeasureCapacity_apply, Real.volume_real_Icc_of_le hab]
  congr 1
  have hcongr : EqOn (fun t : ℝ ↦ sqrtMeasureCapacity volume ({x | t ≤ g x} ∩ Icc a b))
      (fun t : ℝ ↦ (b - t) ^ ((1 : ℝ) / 2)) (uIcc a b) := fun t ht ↦ by
    rw [uIcc_of_le hab] at ht
    have hset : {x | t ≤ g x} ∩ Icc a b = Icc t b := by
      ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc]
      refine ⟨fun ⟨htg, hax, hxb⟩ ↦ ?_, fun ⟨htx, hxb⟩ ↦ ?_⟩
      · rw [show g x = x by simp [g, min_eq_right hxb, max_eq_right hax]] at htg
        exact ⟨htg, hxb⟩
      · have hax := le_trans ht.1 htx
        exact ⟨by rwa [show g x = x by simp [g, min_eq_right hxb, max_eq_right hax]], hax, hxb⟩
    dsimp only
    rw [hset, sqrtMeasureCapacity_apply, Real.volume_real_Icc_of_le ht.2, Real.sqrt_eq_rpow]
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ ((1 : ℝ) / 2)) b, sub_self,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < (1 : ℝ) / 2)),
    Real.zero_rpow (by norm_num : (1 : ℝ) / 2 + 1 ≠ 0), sub_zero]
  norm_num; ring

/-- Explicit evaluation of the Choquet integral of `t ↦ -t` over `[a, b]` with respect to
`sqrtMeasureCapacity volume`. -/
theorem choquetSetIntegral_sqrtVolume_neg_id {a b : ℝ} (hab : a ≤ b) :
    choquetSetIntegral (sqrtMeasureCapacity volume) (Icc a b) (fun t ↦ -t) =
      (-b) * Real.sqrt (b - a) + (2 / 3 : ℝ) * (b - a) ^ ((3 : ℝ) / 2) := by
  let g : ℝ → ℝ := fun t ↦ max (-b) (min (-a) (-t))
  have hg_eq : EqOn (fun t ↦ -t) g (Icc a b) := fun t ⟨hat, htb⟩ ↦ by
    simp [g, min_eq_right (neg_le_neg hat), max_eq_right (neg_le_neg htb)]
  rw [choquetSetIntegral_congr hg_eq, choquetSetIntegral_def,
    choquetIntegral_eq_add_intervalIntegral (isMonotoneCapacity_sqrtVolume_inter_Icc a b) (f := g)
      (measurable_const.max (measurable_const.min measurable_neg)) (neg_le_neg hab)
      (fun _ ↦ le_max_left _ _) (fun _ ↦ max_le (neg_le_neg hab) (min_le_left _ _)),
    univ_inter, sqrtMeasureCapacity_apply, Real.volume_real_Icc_of_le hab]
  congr 1
  have hcongr : EqOn (fun t : ℝ ↦ sqrtMeasureCapacity volume ({x | t ≤ g x} ∩ Icc a b))
      (fun t : ℝ ↦ ((-a) - t) ^ ((1 : ℝ) / 2)) (uIcc (-b) (-a)) := fun t ht ↦ by
    rw [uIcc_of_le (neg_le_neg hab)] at ht
    have hset : {x | t ≤ g x} ∩ Icc a b = Icc a (-t) := by
      ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc]
      refine ⟨fun ⟨htg, hax, hxb⟩ ↦ ?_, fun ⟨hax, hxt⟩ ↦ ?_⟩
      · rw [show g x = -x by
          simp [g, min_eq_right (neg_le_neg hax), max_eq_right (neg_le_neg hxb)]] at htg
        exact ⟨hax, by linarith⟩
      · have hxb : x ≤ b := by linarith [ht.1]
        have hgx : g x = -x := by
          simp [g, min_eq_right (neg_le_neg hax), max_eq_right (neg_le_neg hxb)]
        exact ⟨by rw [hgx]; linarith, hax, hxb⟩
    dsimp only
    rw [hset, sqrtMeasureCapacity_apply, Real.volume_real_Icc_of_le (by linarith [ht.2]),
      Real.sqrt_eq_rpow]
    congr 1; ring
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ ((1 : ℝ) / 2)) (-a), sub_self,
    show -a - -b = b - a by ring,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < (1 : ℝ) / 2)),
    Real.zero_rpow (by norm_num : (1 : ℝ) / 2 + 1 ≠ 0), sub_zero]
  norm_num; ring

/-- Bounds for the Choquet integral of `t ↦ t ^ 2` over `[a, b]` (`0 ≤ a ≤ b`) with respect to
`sqrtMeasureCapacity volume`. -/
theorem choquetSetIntegral_sqrtVolume_sq_bounds {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a ^ 2 * Real.sqrt (b - a) ≤
        choquetSetIntegral (sqrtMeasureCapacity volume) (Icc a b) (fun t ↦ t ^ 2) ∧
      choquetSetIntegral (sqrtMeasureCapacity volume) (Icc a b) (fun t ↦ t ^ 2) ≤
        b ^ 2 * Real.sqrt (b - a) := by
  have hfin : volume (Icc a b) ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hν := (isSubmodularCapacity_sqrtMeasureCapacity_restrict volume hfin).isMonotoneCapacity
  have hcap : ∀ f, choquetSetIntegral (sqrtMeasureCapacity volume) (Icc a b) f =
      choquetSetIntegral (sqrtMeasureCapacity (volume.restrict (Icc a b))) (Icc a b) f := fun f ↦ by
    have h1 : (fun A ↦ sqrtMeasureCapacity volume (A ∩ Icc a b)) =
        (fun A ↦ sqrtMeasureCapacity (volume.restrict (Icc a b)) (A ∩ Icc a b)) := by
      ext A; simp [sqrtMeasureCapacity, Measure.real, Measure.restrict_apply' measurableSet_Icc]
    simp only [choquetSetIntegral_def, h1]
  have hval : sqrtMeasureCapacity (volume.restrict (Icc a b)) (Icc a b) = Real.sqrt (b - a) := by
    simp [sqrtMeasureCapacity, Measure.real, Measure.restrict_apply' measurableSet_Icc,
      Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have hmeas : Measurable (fun t : ℝ ↦ t ^ 2) := measurable_id.pow_const 2
  have hbdd : ∃ M, ∀ t ∈ Icc a b, |t ^ 2| ≤ M := ⟨b ^ 2, fun t ⟨hat, htb⟩ ↦ by
    rw [abs_of_nonneg (sq_nonneg t)]
    exact pow_le_pow_left₀ (le_trans ha hat) htb 2⟩
  rw [hcap]
  refine ⟨?_, ?_⟩
  · simpa only [hval] using le_choquetSetIntegral_of_le hν measurableSet_Icc hmeas hbdd
      fun t ⟨hat, _⟩ ↦ pow_le_pow_left₀ ha hat 2
  · simpa only [hval] using choquetSetIntegral_le_of_le hν measurableSet_Icc hmeas hbdd
      fun t ⟨hat, htb⟩ ↦ pow_le_pow_left₀ (le_trans ha hat) htb 2

end SetChoquet

end MeasureTheory
