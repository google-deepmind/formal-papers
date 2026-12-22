module

public import PaperLib.MeasureTheory.Measure.FinitelyAdditive.Charge
public import PaperLib.MeasureTheory.Function.BoundedBorelMap
public import Mathlib.MeasureTheory.Function.SimpleFunc
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.VectorMeasure.Defs
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import TauCeti.MeasureTheory.Integral.AddContent
public import TauCeti.MeasureTheory.SetAlgebra

import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.VectorMeasure.Operations
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense
import TauCeti.MeasureTheory.Measure.AddContent.Basic

/-!
# Radon–Dunford–Schwartz Integral, Dual Isometry, Measure Bridges, and Weak* Compactness

Develops the canonical bridges between countably additive `BoundedCharge`s and Mathlib's
`Measure` and `SignedMeasure`, the Radon–Dunford–Schwartz integral `BoundedCharge.integral`
and linear isometric isomorphism `BoundedCharge X ≃ₗᵢ[ℝ] StrongDual ℝ (BoundedBorelMap X ℝ)`
(`BoundedCharge.dualEquiv`), compatibility with the Bochner integral (`integral_eq_bochner`),
weak*-ultrafilter limits of bounded sequences of charges (`exists_weakStar_ultrafilter_limit`),
and nontrivial Dirac and ultrafilter witnesses (`ofUltrafilter`).

## Main definitions

- `PaperLib.MeasureTheory.BoundedCharge.ofMeasure`,
  `PaperLib.MeasureTheory.BoundedCharge.toMeasure`,
  `PaperLib.MeasureTheory.BoundedCharge.ofSignedMeasure`,
  `PaperLib.MeasureTheory.BoundedCharge.toSignedMeasure`: canonical bridges between countably
  additive charges and `Measure` / `SignedMeasure`.
- `PaperLib.MeasureTheory.BoundedBorelMap.indicator`,
  `PaperLib.MeasureTheory.SimpleFunc.toBoundedBorelMap`,
  `PaperLib.MeasureTheory.BoundedCharge.toDualCLM`,
  `PaperLib.MeasureTheory.BoundedCharge.integral`,
  `PaperLib.MeasureTheory.BoundedCharge.dualEquiv`: Radon–Dunford–Schwartz integral and dual
  isometry.
- `PaperLib.MeasureTheory.BoundedCharge.ofUltrafilter`: `0`-`1` probability charges from
  ultrafilters.

## Main results

- `PaperLib.MeasureTheory.BoundedCharge.integral_eq_bochner`: compatibility of the Radon charge
  integral with the Bochner integral for nonnegative countably additive charges.
- `PaperLib.MeasureTheory.BoundedCharge.exists_weakStar_ultrafilter_limit`: Banach–Alaoglu weak*
  cluster limits of norm-bounded sequences of charges.

## References

- N. Dunford and J. T. Schwartz, *Linear Operators, Part I: General Theory*, John Wiley & Sons,
  1958, ISBN `0-471-60848-3`.
- K. P. S. Bhaskara Rao and M. Bhaskara Rao, *Theory of Charges: A Study of Finitely Additive
  Measures*, Pure and Applied Mathematics 109, Academic Press, 1983,
  `doi:10.1016/s0079-8169(09)x6004-6`.
- K. Yosida and E. Hewitt, *Finitely Additive Measures*, Trans. Amer. Math. Soc. 72 (1952),
  46–66, `doi:10.1090/s0002-9947-1952-0045194-x`.
- C. D. Aliprantis and K. C. Border, *Infinite Dimensional Analysis*, Springer-Verlag, 2006,
  `doi:10.1007/3-540-29587-9`.
* Alexander Zhdanok, Anna Khuruma, *Decompositions of finitely additive Markov chains and
  invariant measures in discrete space*, arXiv:2105.10418 (2021) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal Function

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

/-! ### 1. Bridges to Mathlib `Measure` and `SignedMeasure` -/

namespace BoundedCharge

section MeasureBridges

variable {X : Type*} [MeasurableSpace X]

/-- Coerce a finite Mathlib `Measure X` into a bounded charge `μ s = ν.real s`. -/
def ofMeasure (ν : Measure X) [IsFiniteMeasure ν] : BoundedCharge X where
  toFun s := ν.toSignedMeasure s
  empty' := ν.toSignedMeasure.empty
  not_measurable' _ hs := ν.toSignedMeasure.not_measurable hs
  union' s t hs ht hst := by
    simp only [Measure.toSignedMeasure_apply_measurable (hs.union ht),
      Measure.toSignedMeasure_apply_measurable hs, Measure.toSignedMeasure_apply_measurable ht]
    exact measureReal_union hst ht
  bounded' := ⟨ν.real Set.univ, fun s hs ↦ by
    rw [Measure.toSignedMeasure_apply_measurable hs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_mono (Set.subset_univ s)⟩

@[simp, grind =] theorem ofMeasure_apply (ν : Measure X) [IsFiniteMeasure ν] {s : Set X}
    (hs : MeasurableSet s) : ofMeasure ν s = ν.real s := by
  rw [ofMeasure]; exact Measure.toSignedMeasure_apply_measurable hs

theorem ofMeasure_nonneg (ν : Measure X) [IsFiniteMeasure ν] : 0 ≤ ofMeasure ν :=
  fun s hs ↦ by rw [ofMeasure_apply ν hs]; exact measureReal_nonneg

theorem isCountablyAdditive_ofMeasure (ν : Measure X) [IsFiniteMeasure ν] :
    (ofMeasure ν).IsCountablyAdditive :=
  (isCountablyAdditive_def _).2 fun _ hf hd ↦ ν.toSignedMeasure.m_iUnion' hf hd

@[simp] theorem norm_ofMeasure (ν : Measure X) [IsFiniteMeasure ν] :
    ‖ofMeasure ν‖ = ν.real Set.univ := by
  rw [norm_eq_apply_univ_of_nonneg (ofMeasure_nonneg ν), ofMeasure_apply ν MeasurableSet.univ]

/-- Construct a Mathlib finite `Measure X` from a nonnegative countably additive bounded charge. -/
def toMeasure (μ : BoundedCharge X) (h0 : 0 ≤ μ) (hca : μ.IsCountablyAdditive) : Measure X :=
  Measure.ofMeasurable (fun s _ ↦ ENNReal.ofReal (μ s)) (by simp) fun f hf hd ↦
    ENNReal.ofReal_tsum_of_nonneg (fun i ↦ nonneg_apply h0 (f i))
        (hca.hasSum hf hd).summable ▸
      congrArg ENNReal.ofReal (hca.hasSum hf hd).tsum_eq.symm

@[simp] theorem toMeasure_apply (μ : BoundedCharge X) (h0 : 0 ≤ μ) (hca : μ.IsCountablyAdditive)
    {s : Set X} (hs : MeasurableSet s) : μ.toMeasure h0 hca s = ENNReal.ofReal (μ s) :=
  Measure.ofMeasurable_apply s hs

/-- Finite measure witness for `μ.toMeasure h0 hca`. -/
instance instIsFiniteMeasure_toMeasure (μ : BoundedCharge X) (h0 : 0 ≤ μ)
    (hca : μ.IsCountablyAdditive) : IsFiniteMeasure (μ.toMeasure h0 hca) :=
  ⟨by rw [toMeasure_apply μ h0 hca MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩

@[simp] theorem toMeasure_real_apply (μ : BoundedCharge X) (h0 : 0 ≤ μ)
    (hca : μ.IsCountablyAdditive) {s : Set X} (hs : MeasurableSet s) :
    (μ.toMeasure h0 hca).real s = μ s := by
  rw [measureReal_def, toMeasure_apply μ h0 hca hs, ENNReal.toReal_ofReal (nonneg_apply h0 s)]

@[simp] theorem ofMeasure_toMeasure (μ : BoundedCharge X) (h0 : 0 ≤ μ)
    (hca : μ.IsCountablyAdditive) : ofMeasure (μ.toMeasure h0 hca) = μ :=
  ext fun s hs ↦ by rw [ofMeasure_apply _ hs, toMeasure_real_apply μ h0 hca hs]

@[simp] theorem toMeasure_ofMeasure (ν : Measure X) [IsFiniteMeasure ν] :
    (ofMeasure ν).toMeasure (ofMeasure_nonneg ν) (isCountablyAdditive_ofMeasure ν) = ν :=
  Measure.ext fun s hs ↦ by rw [toMeasure_apply _ _ _ hs, ofMeasure_apply ν hs, ofReal_measureReal]

/-- Coerce a Mathlib `SignedMeasure X` into a `BoundedCharge X`. -/
def ofSignedMeasure (ν : SignedMeasure X) : BoundedCharge X :=
  ⟨⇑ν, ν.empty, fun _ hs ↦ ν.not_measurable hs,
    fun _ _ hs ht hst ↦ VectorMeasure.of_union hst hs ht,
    ⟨ν.totalVariation.real Set.univ, fun s _ ↦
      (SignedMeasure.norm_le_totalVariation ν s).trans (measureReal_mono (Set.subset_univ s))⟩⟩

@[simp, grind =] theorem ofSignedMeasure_apply (ν : SignedMeasure X) (s : Set X) :
    ofSignedMeasure ν s = ν s := by rw [ofSignedMeasure]; rfl

theorem isCountablyAdditive_ofSignedMeasure (ν : SignedMeasure X) :
    (ofSignedMeasure ν).IsCountablyAdditive :=
  (isCountablyAdditive_def _).2 fun _ hf hd ↦ ν.m_iUnion' hf hd

/-- Convert a countably additive `BoundedCharge X` into a Mathlib `SignedMeasure X`. -/
def toSignedMeasure (μ : BoundedCharge X) (hca : μ.IsCountablyAdditive) : SignedMeasure X :=
  ⟨⇑μ, μ.apply_empty, fun _ hs ↦ μ.apply_not_measurable hs, fun _ hf hd ↦ hca.hasSum hf hd⟩

@[simp, grind =] theorem toSignedMeasure_apply (μ : BoundedCharge X)
    (hca : μ.IsCountablyAdditive) (s : Set X) : μ.toSignedMeasure hca s = μ s := by
  rw [toSignedMeasure]; rfl

@[simp] theorem ofSignedMeasure_toSignedMeasure (μ : BoundedCharge X)
    (hca : μ.IsCountablyAdditive) : ofSignedMeasure (μ.toSignedMeasure hca) = μ :=
  ext fun s _ ↦ by rw [ofSignedMeasure_apply, toSignedMeasure_apply]

@[simp] theorem toSignedMeasure_ofSignedMeasure (ν : SignedMeasure X) :
    (ofSignedMeasure ν).toSignedMeasure (isCountablyAdditive_ofSignedMeasure ν) = ν := by
  ext s _; rw [toSignedMeasure_apply, ofSignedMeasure_apply]

/-- A bounded charge is countably additive iff it agrees on all measurable sets with a
`SignedMeasure X`. -/
theorem isCountablyAdditive_iff_exists_signedMeasure (μ : BoundedCharge X) :
    μ.IsCountablyAdditive ↔ ∃ s : SignedMeasure X, ∀ A, MeasurableSet A → s A = μ A :=
  ⟨fun hμ ↦ ⟨μ.toSignedMeasure hμ, fun _ _ ↦ toSignedMeasure_apply μ hμ _⟩,
    fun ⟨s, hs⟩ ↦ by
      have heq : ofSignedMeasure s = μ := ext hs
      rw [← heq]
      exact isCountablyAdditive_ofSignedMeasure s⟩

end MeasureBridges

end BoundedCharge

/-! ### 2. Indicators and simple functions in `BoundedBorelMap` -/

section RadonIntegral

variable {X : Type*} [MeasurableSpace X]

namespace BoundedBorelMap

open _root_.MeasureTheory.BoundedBorelMap

/-- Indicator function `1_s` of a measurable set `s` as a bounded Borel map. -/
def indicator (s : Set X) (hs : MeasurableSet s) : BoundedBorelMap X ℝ :=
  ofFunction (s.indicator 1) (measurable_const.indicator hs)
    ⟨1, zero_le_one, fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]⟩

@[simp] theorem indicator_apply (s : Set X) (hs : MeasurableSet s) (x : X) :
    indicator s hs x = s.indicator 1 x := by
  rw [indicator]; exact _root_.MeasureTheory.BoundedBorelMap.ofFunction_apply _ _ _ x

theorem indicator_apply_of_mem {s : Set X} (hs : MeasurableSet s) {x : X} (hx : x ∈ s) :
    indicator s hs x = 1 := by simp [hx]

theorem indicator_apply_of_notMem {s : Set X} (hs : MeasurableSet s) {x : X} (hx : x ∉ s) :
    indicator s hs x = 0 := by simp [hx]

@[simp] theorem indicator_empty : indicator (X := X) ∅ MeasurableSet.empty = 0 := by ext x; simp

@[simp] theorem indicator_univ :
    indicator (X := X) Set.univ MeasurableSet.univ = const (1 : ℝ) := by ext x; simp

theorem indicator_union {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hst : Disjoint s t) : indicator (s ∪ t) (hs.union ht) = indicator s hs + indicator t ht := by
  ext x; simp [Set.indicator_union_of_disjoint hst]

theorem indicator_compl (s : Set X) (hs : MeasurableSet s) :
    indicator sᶜ hs.compl = 1 - indicator s hs := by
  ext x; by_cases hx : x ∈ s <;> simp [hx]

theorem norm_indicator_le (s : Set X) (hs : MeasurableSet s) : ‖indicator s hs‖ ≤ 1 :=
  (norm_le zero_le_one).2 fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]

theorem norm_indicator_eq_one {s : Set X} (hs : MeasurableSet s) (hne : s.Nonempty) :
    ‖indicator s hs‖ = 1 :=
  le_antisymm (norm_indicator_le s hs) <| by
    obtain ⟨x, hx⟩ := hne
    simpa [hx] using (indicator s hs).norm_coe_le_norm x

theorem indicator_nonneg (s : Set X) (hs : MeasurableSet s) (x : X) : 0 ≤ indicator s hs x := by
  rw [indicator_apply]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x

end BoundedBorelMap

namespace SimpleFunc

open _root_.MeasureTheory.SimpleFunc

/-- View a real simple function as a bounded Borel map. -/
def toBoundedBorelMap (g : SimpleFunc X ℝ) : BoundedBorelMap X ℝ :=
  _root_.MeasureTheory.BoundedBorelMap.ofFunction g g.measurable <| by
    obtain ⟨M, hM⟩ := (g.map norm).exists_forall_le
    exact ⟨max M 0, le_max_right _ _, fun x ↦ (hM x).trans (le_max_left _ _)⟩

@[simp] theorem toBoundedBorelMap_apply (g : SimpleFunc X ℝ) (x : X) :
    toBoundedBorelMap g x = g x := by
  rw [toBoundedBorelMap, _root_.MeasureTheory.BoundedBorelMap.ofFunction_apply]

@[simp] theorem toBoundedBorelMap_add (f g : SimpleFunc X ℝ) :
    toBoundedBorelMap (f + g) = toBoundedBorelMap f + toBoundedBorelMap g := by ext x; simp

@[simp] theorem toBoundedBorelMap_smul (c : ℝ) (f : SimpleFunc X ℝ) :
    toBoundedBorelMap (c • f) = c • toBoundedBorelMap f := by ext x; simp

/-- The linear inclusion of real simple functions into `BoundedBorelMap X ℝ`. -/
def toBoundedBorelMapLM : SimpleFunc X ℝ →ₗ[ℝ] BoundedBorelMap X ℝ where
  toFun := toBoundedBorelMap
  map_add' := toBoundedBorelMap_add
  map_smul' := toBoundedBorelMap_smul

@[simp] theorem toBoundedBorelMapLM_apply (g : SimpleFunc X ℝ) :
    toBoundedBorelMapLM g = toBoundedBorelMap g := by rw [toBoundedBorelMapLM]; rfl

theorem toBoundedBorelMap_piecewise_const {s : Set X} (hs : MeasurableSet s) (c : ℝ) :
    toBoundedBorelMap (piecewise s hs (const X c) (const X 0)) =
      c • BoundedBorelMap.indicator s hs := by
  ext x; by_cases hx : x ∈ s <;> simp [piecewise_apply, hx]

/-- Real simple functions are uniformly dense in `BoundedBorelMap X ℝ`. -/
theorem denseRange_toBoundedBorelMapLM : DenseRange (toBoundedBorelMapLM (X := X)) := by
  intro f
  have h₀ : (0 : ℝ) ∈ Metric.closedBall 0 ‖f‖ := Metric.mem_closedBall_self (norm_nonneg f)
  have hcoe (g : SimpleFunc X ℝ) : ⇑(toBoundedBorelMapLM g) = ⇑g := funext fun x ↦ by simp
  have htend : Tendsto (fun n ↦ toBoundedBorelMapLM (approxOn f f.measurable _ 0 h₀ n))
      atTop (𝓝 f) := by
    rw [_root_.MeasureTheory.BoundedBorelMap.tendsto_iff_tendstoUniformly]
    simpa only [hcoe] using tendstoUniformly_approxOn f.measurable h₀
      (isCompact_closedBall 0 ‖f‖).totallyBounded
      fun x ↦ subset_closure (by simpa using f.norm_coe_le_norm x)
  exact mem_closure_of_tendsto htend (Eventually.of_forall fun n ↦ Set.mem_range_self _)

end SimpleFunc

/-! ### 3. Radon–Dunford–Schwartz integral and dual isometry -/

namespace BoundedCharge

private lemma abs_integralSimple_le_norm (μ : BoundedCharge X) (g : SimpleFunc X ℝ) :
    |μ.toAddContent.integralSimple isSetRing_measurableSet (fun _ h ↦ h) g| ≤
      ‖μ‖ * ‖SimpleFunc.toBoundedBorelMap g‖ := by
  have hsplit : μ.toAddContent.integralSimple isSetRing_measurableSet (fun _ h ↦ h) g =
      μ.posPart.toAddContent.integralSimple isSetRing_measurableSet (fun _ h ↦ h) g -
        μ.negPart.toAddContent.integralSimple isSetRing_measurableSet (fun _ h ↦ h) g := by
    simp only [AddContent.integralSimple_apply, toAddContent_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hμc : μ (g ⁻¹' {c}) = μ.posPart (g ⁻¹' {c}) - μ.negPart (g ⁻¹' {c}) := by
      conv_lhs => rw [← posPart_sub_negPart μ]
      rw [sub_apply]
    rw [hμc]; ring
  have hbound : ∀ x, |g x| ≤ ‖SimpleFunc.toBoundedBorelMap g‖ := fun x ↦ by
    simpa [Real.norm_eq_abs] using (SimpleFunc.toBoundedBorelMap g).norm_coe_le_norm x
  have hpos := AddContent.abs_integralSimple_le isSetRing_measurableSet (fun _ h ↦ h)
    (fun s _ ↦ by rw [toAddContent_apply]; exact nonneg_apply (posPart_nonneg μ) s) hbound
  have hneg := AddContent.abs_integralSimple_le isSetRing_measurableSet (fun _ h ↦ h)
    (fun s _ ↦ by rw [toAddContent_apply]; exact nonneg_apply (negPart_nonneg μ) s) hbound
  rw [toAddContent_apply] at hpos hneg
  rw [hsplit]
  calc |μ.posPart.toAddContent.integralSimple isSetRing_measurableSet (fun _ h ↦ h) g -
          μ.negPart.toAddContent.integralSimple isSetRing_measurableSet (fun _ h ↦ h) g|
      ≤ ‖SimpleFunc.toBoundedBorelMap g‖ * μ.posPart Set.univ +
          ‖SimpleFunc.toBoundedBorelMap g‖ * μ.negPart Set.univ :=
        (abs_sub _ _).trans (add_le_add hpos hneg)
    _ = ‖μ‖ * ‖SimpleFunc.toBoundedBorelMap g‖ := by
        rw [norm_def, totalVariation_def, add_apply]; ring

/-- The Radon–Dunford–Schwartz integral against `μ` as a continuous linear functional on
`BoundedBorelMap X ℝ`. -/
def toDualCLM (μ : BoundedCharge X) : StrongDual ℝ (BoundedBorelMap X ℝ) :=
  (μ.toAddContent.integralSimple isSetRing_measurableSet fun _ h ↦ h).extendOfNorm
    SimpleFunc.toBoundedBorelMapLM

/-- The Radon–Dunford–Schwartz integral `∫ f dμ` of `f : BoundedBorelMap X ℝ` against `μ`. -/
def integral (μ : BoundedCharge X) (f : BoundedBorelMap X ℝ) : ℝ := μ.toDualCLM f

theorem integral_def (μ : BoundedCharge X) (f : BoundedBorelMap X ℝ) :
    μ.integral f = μ.toDualCLM f := by rw [integral]

/-- Evaluation of `μ.toDualCLM` at `f` is `μ.integral f`. -/
theorem toDualCLM_apply (μ : BoundedCharge X) (f : BoundedBorelMap X ℝ) :
    μ.toDualCLM f = μ.integral f := (integral_def μ f).symm

/-- On a simple function `g`, `μ.integral (SimpleFunc.toBoundedBorelMap g)` equals
`integralSimple`. -/
theorem integral_toBoundedBorelMap (μ : BoundedCharge X) (g : SimpleFunc X ℝ) :
    μ.integral (SimpleFunc.toBoundedBorelMap g) =
      μ.toAddContent.integralSimple isSetRing_measurableSet (fun _ h ↦ h) g := by
  rw [integral_def, toDualCLM]
  exact LinearMap.extendOfNorm_eq SimpleFunc.denseRange_toBoundedBorelMapLM
    ⟨‖μ‖, fun x ↦ by simpa [Real.norm_eq_abs] using abs_integralSimple_le_norm μ x⟩ g

theorem integral_toBoundedBorelMap_eq_sum (μ : BoundedCharge X) (g : SimpleFunc X ℝ) :
    μ.integral (SimpleFunc.toBoundedBorelMap g) = ∑ c ∈ g.range, μ (g ⁻¹' {c}) * c := by
  rw [integral_toBoundedBorelMap, AddContent.integralSimple_apply]
  simp_rw [toAddContent_apply]

@[simp] theorem integral_indicator (μ : BoundedCharge X) {s : Set X} (hs : MeasurableSet s) :
    μ.integral (BoundedBorelMap.indicator s hs) = μ s := by
  have h := μ.integral_toBoundedBorelMap
    (_root_.MeasureTheory.SimpleFunc.piecewise s hs
      (_root_.MeasureTheory.SimpleFunc.const X 1) (_root_.MeasureTheory.SimpleFunc.const X 0))
  rwa [SimpleFunc.toBoundedBorelMap_piecewise_const, one_smul,
    AddContent.integralSimple_piecewise, one_mul, toAddContent_apply] at h

@[simp] theorem integral_const (μ : BoundedCharge X) (c : ℝ) :
    μ.integral (_root_.MeasureTheory.BoundedBorelMap.const c) = c * μ Set.univ := by
  have hconst : _root_.MeasureTheory.BoundedBorelMap.const (X := X) c =
      c • BoundedBorelMap.indicator Set.univ MeasurableSet.univ := by ext x; simp
  rw [hconst, integral_def, map_smul, smul_eq_mul, ← integral_def,
    integral_indicator μ MeasurableSet.univ]

@[simp] theorem integral_one (μ : BoundedCharge X) : μ.integral 1 = μ Set.univ := by
  change μ.integral (_root_.MeasureTheory.BoundedBorelMap.const 1) = μ Set.univ
  rw [integral_const, one_mul]

@[simp] theorem integral_zero (μ : BoundedCharge X) : μ.integral 0 = 0 := map_zero μ.toDualCLM

@[simp] theorem integral_add (μ : BoundedCharge X) (f g : BoundedBorelMap X ℝ) :
    μ.integral (f + g) = μ.integral f + μ.integral g := map_add μ.toDualCLM f g

@[simp] theorem integral_neg (μ : BoundedCharge X) (f : BoundedBorelMap X ℝ) :
    μ.integral (-f) = -μ.integral f := map_neg μ.toDualCLM f

@[simp] theorem integral_sub (μ : BoundedCharge X) (f g : BoundedBorelMap X ℝ) :
    μ.integral (f - g) = μ.integral f - μ.integral g := map_sub μ.toDualCLM f g

@[simp] theorem integral_smul (μ : BoundedCharge X) (c : ℝ) (f : BoundedBorelMap X ℝ) :
    μ.integral (c • f) = c * μ.integral f := by
  rw [integral_def, map_smul, smul_eq_mul, ← integral_def]

private lemma integralSimple_ext_eq (μ : BoundedCharge X)
    (L : StrongDual ℝ (BoundedBorelMap X ℝ))
    (h : ∀ g : SimpleFunc X ℝ, L (SimpleFunc.toBoundedBorelMap g) =
      μ.toAddContent.integralSimple isSetRing_measurableSet (fun _ h ↦ h) g) :
    L = μ.toDualCLM := by
  rw [toDualCLM]
  refine (LinearMap.extendOfNorm_unique SimpleFunc.denseRange_toBoundedBorelMapLM ‖μ‖
    (fun g ↦ by simpa [Real.norm_eq_abs] using abs_integralSimple_le_norm μ g) L ?_).symm
  ext g; exact h g

@[simp] theorem toDualCLM_zero : (0 : BoundedCharge X).toDualCLM = 0 :=
  (integralSimple_ext_eq (0 : BoundedCharge X) 0 fun g ↦ by
    simp [AddContent.integralSimple_apply]).symm

@[simp] theorem toDualCLM_add (μ ν : BoundedCharge X) :
    (μ + ν).toDualCLM = μ.toDualCLM + ν.toDualCLM :=
  (integralSimple_ext_eq (μ + ν) (μ.toDualCLM + ν.toDualCLM) fun g ↦ by
    simp only [add_apply, ← integral_def, integral_toBoundedBorelMap,
      AddContent.integralSimple_apply, toAddContent_apply, add_mul, Finset.sum_add_distrib]).symm

@[simp] theorem toDualCLM_smul (c : ℝ) (μ : BoundedCharge X) :
    (c • μ).toDualCLM = c • μ.toDualCLM :=
  (integralSimple_ext_eq (c • μ) (c • μ.toDualCLM) fun g ↦ by
    simp only [smul_apply, smul_eq_mul, ← integral_def, integral_toBoundedBorelMap,
      AddContent.integralSimple_apply, toAddContent_apply, Finset.mul_sum, mul_assoc]).symm

@[simp] theorem toDualCLM_neg (μ : BoundedCharge X) : (-μ).toDualCLM = -μ.toDualCLM := by
  simpa using toDualCLM_smul (-1) μ

@[simp] theorem toDualCLM_sub (μ ν : BoundedCharge X) :
    (μ - ν).toDualCLM = μ.toDualCLM - ν.toDualCLM := by
  rw [sub_eq_add_neg, toDualCLM_add, toDualCLM_neg, ← sub_eq_add_neg]

@[simp] theorem zero_integral (f : BoundedBorelMap X ℝ) :
    (0 : BoundedCharge X).integral f = 0 := by simp [integral_def]

@[simp] theorem add_integral (μ ν : BoundedCharge X) (f : BoundedBorelMap X ℝ) :
    (μ + ν).integral f = μ.integral f + ν.integral f := by simp [integral_def]

@[simp] theorem neg_integral (μ : BoundedCharge X) (f : BoundedBorelMap X ℝ) :
    (-μ).integral f = -μ.integral f := by simp [integral_def]

@[simp] theorem sub_integral (μ ν : BoundedCharge X) (f : BoundedBorelMap X ℝ) :
    (μ - ν).integral f = μ.integral f - ν.integral f := by simp [integral_def]

@[simp] theorem smul_integral (c : ℝ) (μ : BoundedCharge X) (f : BoundedBorelMap X ℝ) :
    (c • μ).integral f = c * μ.integral f := by simp [integral_def]

/-- Radon integral bound `|μ.integral f| ≤ ‖μ‖ * ‖f‖`. -/
theorem abs_integral_le (μ : BoundedCharge X) (f : BoundedBorelMap X ℝ) :
    |μ.integral f| ≤ ‖μ‖ * ‖f‖ := by
  rw [integral_def, toDualCLM, ← Real.norm_eq_abs]
  exact LinearMap.norm_extendOfNorm_apply_le SimpleFunc.denseRange_toBoundedBorelMapLM ‖μ‖
    (fun g ↦ by rw [Real.norm_eq_abs]; exact abs_integralSimple_le_norm μ g) f

theorem integral_nonneg {μ : BoundedCharge X} (hμ : 0 ≤ μ) {f : BoundedBorelMap X ℝ}
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ μ.integral f := by
  have h₀ : (0 : ℝ) ∈ Set.Icc 0 ‖f‖ := ⟨le_rfl, norm_nonneg f⟩
  have hmem : ∀ x, f x ∈ closure (Set.Icc 0 ‖f‖) := fun x ↦ subset_closure
    ⟨hf x, (le_abs_self (f x)).trans (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x)⟩
  let g : ℕ → SimpleFunc X ℝ :=
    fun n ↦ _root_.MeasureTheory.SimpleFunc.approxOn f f.measurable (Set.Icc 0 ‖f‖) 0 h₀ n
  have hcoe (n : ℕ) : ⇑(SimpleFunc.toBoundedBorelMap (g n)) = ⇑(g n) := funext fun x ↦ by simp
  have hg_tend : Tendsto (fun n ↦ SimpleFunc.toBoundedBorelMap (g n)) atTop (𝓝 f) := by
    rw [_root_.MeasureTheory.BoundedBorelMap.tendsto_iff_tendstoUniformly]
    simpa only [hcoe] using _root_.MeasureTheory.SimpleFunc.tendstoUniformly_approxOn f.measurable
      h₀ isCompact_Icc.totallyBounded hmem
  rw [integral_def]
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds
    ((μ.toDualCLM.continuous.tendsto f).comp hg_tend) fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [← integral_def, integral_toBoundedBorelMap]
  simp only [AddContent.integralSimple_apply, toAddContent_apply]
  refine Finset.sum_nonneg fun c hc ↦ ?_
  obtain ⟨x, rfl⟩ := _root_.MeasureTheory.SimpleFunc.mem_range.1 hc
  exact mul_nonneg (nonneg_apply hμ _)
    (_root_.MeasureTheory.SimpleFunc.approxOn_mem f.measurable h₀ n x).1

theorem integral_mono {μ : BoundedCharge X} (hμ : 0 ≤ μ) {f g : BoundedBorelMap X ℝ}
    (hfg : ∀ x, f x ≤ g x) : μ.integral f ≤ μ.integral g := by
  have hdiff : 0 ≤ μ.integral (g - f) := integral_nonneg hμ fun x ↦ sub_nonneg.2 (hfg x)
  rw [integral_sub] at hdiff; linarith

theorem integral_eq_zero_of_eq_zero_on_univ {μ : BoundedCharge X} {f : BoundedBorelMap X ℝ}
    (hf : ∀ x, f x = 0) : μ.integral f = 0 := by
  have h0 : f = 0 := _root_.MeasureTheory.BoundedBorelMap.ext hf
  rw [h0, integral_zero]

@[simp] theorem norm_toDualCLM (μ : BoundedCharge X) : ‖μ.toDualCLM‖ = ‖μ‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg μ) fun f ↦
    by rw [Real.norm_eq_abs, ← integral_def]; exact abs_integral_le μ f)
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨E, _, hE, hEgt⟩ := exists_measurable_subset_lt_posPart MeasurableSet.univ
    (sub_lt_self (μ.posPart Set.univ) (half_pos hε))
  let f := BoundedBorelMap.indicator E hE - BoundedBorelMap.indicator Eᶜ hE.compl
  have hf_norm : ‖f‖ ≤ 1 := (_root_.MeasureTheory.BoundedBorelMap.norm_le zero_le_one).2 fun x ↦ by
    by_cases hx : x ∈ E <;> simp [f, hx]
  have hf_val : μ.integral f = 2 * μ E - μ Set.univ := by
    rw [show f = BoundedBorelMap.indicator E hE - BoundedBorelMap.indicator Eᶜ hE.compl from rfl,
      integral_sub, integral_indicator μ hE, integral_indicator μ hE.compl, μ.apply_compl hE]; ring
  have hle : μ.integral f ≤ ‖μ.toDualCLM‖ := by
    calc μ.integral f ≤ |μ.integral f| := le_abs_self _
      _ = ‖μ.toDualCLM f‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖μ.toDualCLM‖ * ‖f‖ := μ.toDualCLM.le_opNorm f
      _ ≤ ‖μ.toDualCLM‖ * 1 := mul_le_mul_of_nonneg_left hf_norm (norm_nonneg _)
      _ = ‖μ.toDualCLM‖ := mul_one _
  rw [norm_eq_two_mul_posPart_univ_sub]; linarith

/-- Canonical linear isometry `BoundedCharge X →ₗᵢ[ℝ] StrongDual ℝ (BoundedBorelMap X ℝ)`. -/
def toDual : BoundedCharge X →ₗᵢ[ℝ] StrongDual ℝ (BoundedBorelMap X ℝ) where
  toFun := toDualCLM; map_add' := toDualCLM_add; map_smul' := toDualCLM_smul
  norm_map' := norm_toDualCLM

@[simp] theorem toDual_apply (μ : BoundedCharge X) : toDual μ = μ.toDualCLM := by rw [toDual]; rfl

private def ofDualCLM (φ : StrongDual ℝ (BoundedBorelMap X ℝ)) : BoundedCharge X where
  toFun s := by
    classical exact if hs : MeasurableSet s then φ (BoundedBorelMap.indicator s hs) else 0
  empty' := by simp
  not_measurable' s hs := by classical simp [hs]
  union' s t hs ht hst := by
    classical simp [hs, ht, hs.union ht, BoundedBorelMap.indicator_union hs ht hst, map_add]
  bounded' := ⟨‖φ‖, fun s hs ↦ by
    classical simp only [hs, ↓reduceDIte]
    calc |φ (BoundedBorelMap.indicator s hs)|
        = ‖φ (BoundedBorelMap.indicator s hs)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖φ‖ * ‖BoundedBorelMap.indicator s hs‖ := φ.le_opNorm _
      _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left (BoundedBorelMap.norm_indicator_le s hs)
          (norm_nonneg φ)
      _ = ‖φ‖ := mul_one _⟩

private lemma ofDualCLM_apply (φ : StrongDual ℝ (BoundedBorelMap X ℝ)) {s : Set X}
    (hs : MeasurableSet s) : ofDualCLM φ s = φ (BoundedBorelMap.indicator s hs) := by
  classical simp [ofDualCLM, hs]

private lemma toDualCLM_ofDualCLM (φ : StrongDual ℝ (BoundedBorelMap X ℝ)) :
    (ofDualCLM φ).toDualCLM = φ := by
  refine (integralSimple_ext_eq (ofDualCLM φ) φ fun g ↦ ?_).symm
  induction g using _root_.MeasureTheory.SimpleFunc.induction with
  | @const c s hs =>
    rw [SimpleFunc.toBoundedBorelMap_piecewise_const, map_smul, smul_eq_mul,
      AddContent.integralSimple_piecewise, toAddContent_apply, ofDualCLM_apply φ hs]
  | add _ hf hg => rw [SimpleFunc.toBoundedBorelMap_add, map_add, hf, hg, map_add]

private lemma ofDualCLM_toDualCLM (μ : BoundedCharge X) : ofDualCLM μ.toDualCLM = μ :=
  ext fun s hs ↦ by rw [ofDualCLM_apply μ.toDualCLM hs, ← integral_def, integral_indicator μ hs]

/-- **Radon–Dunford–Schwartz Dual Isometry**: `BoundedCharge X` is linearly isometric to the
Banach dual `StrongDual ℝ (BoundedBorelMap X ℝ)`. -/
def dualEquiv : BoundedCharge X ≃ₗᵢ[ℝ] StrongDual ℝ (BoundedBorelMap X ℝ) where
  __ := toDual; invFun := ofDualCLM; left_inv := ofDualCLM_toDualCLM
  right_inv := toDualCLM_ofDualCLM

@[simp] theorem dualEquiv_apply (μ : BoundedCharge X) (f : BoundedBorelMap X ℝ) :
    dualEquiv μ f = μ.integral f := by rw [dualEquiv]; rfl

@[simp] theorem dualEquiv_symm_apply (φ : StrongDual ℝ (BoundedBorelMap X ℝ)) {s : Set X}
    (hs : MeasurableSet s) : dualEquiv.symm φ s = φ (BoundedBorelMap.indicator s hs) := by
  rw [dualEquiv]; exact ofDualCLM_apply φ hs

/-- Compatibility of the Radon charge integral with the Lebesgue–Bochner integral when `0 ≤ μ` is
countably additive. -/
theorem integral_eq_bochner {μ : BoundedCharge X} (h0 : 0 ≤ μ) (hca : μ.IsCountablyAdditive)
    (f : BoundedBorelMap X ℝ) : μ.integral f = ∫ x, f x ∂(μ.toMeasure h0 hca) := by
  let ν : Measure X := μ.toMeasure h0 hca
  let ψ : StrongDual ℝ (BoundedBorelMap X ℝ) := LinearMap.mkContinuous
    { toFun := fun h ↦ ∫ x, h x ∂ν
      map_add' := fun h₁ h₂ ↦
        _root_.MeasureTheory.integral_add (_root_.MeasureTheory.BoundedBorelMap.integrable h₁ ν)
          (_root_.MeasureTheory.BoundedBorelMap.integrable h₂ ν)
      map_smul' := fun c h ↦ by
        simpa [smul_eq_mul] using _root_.MeasureTheory.integral_smul c (⇑h) (μ := ν) }
    (ν.real Set.univ) fun h ↦ by
      rw [Real.norm_eq_abs, ← Real.norm_eq_abs]
      calc ‖∫ x, h x ∂ν‖ ≤ ∫ x, ‖h x‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ _, ‖h‖ ∂ν := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (integrable_const _) (ae_of_all _ fun x ↦ h.norm_coe_le_norm x)
        _ = ν.real Set.univ * ‖h‖ := by simp
  have hψ_eq : ψ = μ.toDualCLM := by
    refine integralSimple_ext_eq μ ψ fun g ↦ ?_
    induction g using _root_.MeasureTheory.SimpleFunc.induction with
    | @const c s hs =>
      rw [SimpleFunc.toBoundedBorelMap_piecewise_const, map_smul, smul_eq_mul,
        AddContent.integralSimple_piecewise, toAddContent_apply]
      have hψ_ind : ψ (BoundedBorelMap.indicator s hs) = μ s := by
        have hval : ψ (BoundedBorelMap.indicator s hs) =
            ∫ x, (BoundedBorelMap.indicator s hs) x ∂ν := rfl
        have hind : (fun x ↦ (BoundedBorelMap.indicator s hs) x) = s.indicator 1 := by
          funext x; exact BoundedBorelMap.indicator_apply s hs x
        rw [hval, hind, integral_indicator_one hs, toMeasure_real_apply μ h0 hca hs]
      rw [hψ_ind]
    | add _ hf hg => rw [SimpleFunc.toBoundedBorelMap_add, map_add, hf, hg, map_add]
  exact congrArg (fun L : StrongDual ℝ (BoundedBorelMap X ℝ) ↦ L f) hψ_eq.symm

/-- For a finite positive measure `ν`, charge integration against `ofMeasure ν` coincides with
the Lebesgue–Bochner integral. -/
theorem integral_ofMeasure (ν : Measure X) [IsFiniteMeasure ν] (f : BoundedBorelMap X ℝ) :
    (ofMeasure ν).integral f = ∫ x, f x ∂ν := by
  rw [integral_eq_bochner (ofMeasure_nonneg ν) (isCountablyAdditive_ofMeasure ν),
    toMeasure_ofMeasure]

/-- A bounded charge `μ` is nonnegative iff `μ.integral f ≥ 0` for all `f ≥ 0`. -/
theorem integral_nonneg_iff_forall {μ : BoundedCharge X} :
    0 ≤ μ ↔ ∀ f : BoundedBorelMap X ℝ, 0 ≤ f → 0 ≤ μ.integral f := by
  refine ⟨fun hμ f hf ↦ integral_nonneg hμ hf, fun h s hs ↦ ?_⟩
  rw [← integral_indicator μ hs]
  exact h _ fun x ↦ BoundedBorelMap.indicator_nonneg s hs x

/-- **Banach–Alaoglu weak* ultrafilter cluster limit**: every norm-bounded sequence `(μ n)` in
`BoundedCharge X` admits a weak* limit `μ` along a nonprincipal ultrafilter `U : Ultrafilter ℕ`
(namely `Tendsto (fun n ↦ (μ n).integral f) U (𝓝 (μ.integral f))` for every `f`) with
`‖μ‖ ≤ C`. -/
theorem exists_weakStar_ultrafilter_limit (μs : ℕ → BoundedCharge X) {C : ℝ}
    (hC : ∀ n, ‖μs n‖ ≤ C) :
    ∃ (U : Ultrafilter ℕ) (μ : BoundedCharge X),
      (U : Filter ℕ) ≤ atTop ∧ ‖μ‖ ≤ C ∧
        ∀ f : BoundedBorelMap X ℝ,
          Tendsto (fun n ↦ (μs n).integral f) U (𝓝 (μ.integral f)) := by
  let K : Set (WeakDual ℝ (BoundedBorelMap X ℝ)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 C
  have hK : IsCompact K := WeakDual.isCompact_closedBall 0 C
  let φ : ℕ → WeakDual ℝ (BoundedBorelMap X ℝ) := fun n ↦ (μs n).toDualCLM.toWeakDual
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hU_top : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hmem : K ∈ Filter.map φ U := by
    rw [Filter.mem_map]
    exact Filter.univ_mem' fun n ↦ by
      change (μs n).toDualCLM ∈ Metric.closedBall (0 : StrongDual ℝ (BoundedBorelMap X ℝ)) C
      simpa [Metric.mem_closedBall, dist_zero_right] using hC n
  obtain ⟨L, hLK, hL_tend⟩ := hK.ultrafilter_le_nhds (U.map φ) (Filter.le_principal_iff.2 hmem)
  let μ : BoundedCharge X := ofDualCLM L.toStrongDual
  have hμ_dual : μ.toDualCLM = L.toStrongDual := toDualCLM_ofDualCLM L.toStrongDual
  refine ⟨U, μ, hU_top, ?_, fun f ↦ ?_⟩
  · have hnormL : ‖L.toStrongDual‖ ≤ C := by
      simpa [K, Metric.mem_closedBall, dist_zero_right] using hLK
    simpa [← norm_toDualCLM μ, hμ_dual] using hnormL
  · have heval : Continuous fun ψ : WeakDual ℝ (BoundedBorelMap X ℝ) ↦ ψ f :=
      WeakDual.continuous_eval continuous_id f
    have hlim : Tendsto (fun n ↦ (φ n) f) U (𝓝 (L f)) :=
      (heval.continuousAt.tendsto.comp hL_tend)
    simpa [φ, integral_def, hμ_dual] using hlim

end BoundedCharge

end RadonIntegral

/-! ### 4. Nontrivial Dirac and ultrafilter witnesses -/

section Witnesses

namespace BoundedCharge

section DiracWitness

variable {X : Type*} [MeasurableSpace X]

@[simp] theorem integral_dirac (x : X) (f : BoundedBorelMap X ℝ) : (dirac x).integral f = f x := by
  have hof : ofDualCLM (_root_.MeasureTheory.BoundedBorelMap.evalCLM x) = dirac x :=
    ext fun s hs ↦ by
      rw [ofDualCLM_apply _ hs, _root_.MeasureTheory.BoundedBorelMap.evalCLM_apply,
        BoundedBorelMap.indicator_apply, dirac_apply x hs]
  rw [integral_def, ← hof, toDualCLM_ofDualCLM, _root_.MeasureTheory.BoundedBorelMap.evalCLM_apply]

/-- No Dirac charge `dirac x` is purely finitely additive. -/
theorem not_isPurelyFinitelyAdditive_dirac (x : X) : ¬ (dirac x).IsPurelyFinitelyAdditive := by
  intro hpfa
  have h1 := congrArg (fun μ : BoundedCharge X ↦ μ Set.univ)
    (eq_zero_of_isCountablyAdditive_of_isPurelyFinitelyAdditive (isCountablyAdditive_dirac x) hpfa)
  rw [dirac_apply_of_mem x MeasurableSet.univ (Set.mem_univ x), zero_apply] at h1; norm_num at h1

end DiracWitness

section GeneralUltrafilterWitness

variable {X : Type*} [MeasurableSpace X]

/-- The `{0, 1}`-valued finitely additive probability charge induced on an arbitrary measurable
space `(X, Σ)` by an ultrafilter `𝒰` on `X`. -/
def ultrafilterCharge (𝒰 : Ultrafilter X) : BoundedCharge X := by
  classical
  exact ofMeasurable (fun s _ ↦ if s ∈ 𝒰 then 1 else 0) (by simp)
    (fun s t _ _ hdisj ↦ by
      rw [Ultrafilter.union_mem_iff]
      by_cases hsU : s ∈ 𝒰 <;> by_cases htU : t ∈ 𝒰
      · exfalso
        have hinter : s ∩ t ∈ 𝒰 := Filter.inter_mem hsU htU
        rw [hdisj.inter_eq] at hinter
        exact Ultrafilter.empty_notMem hinter
      · simp [hsU, htU]
      · simp [hsU, htU]
      · simp [hsU, htU])
    ⟨1, fun s _ ↦ by split_ifs <;> norm_num⟩

@[simp] theorem ultrafilterCharge_apply_of_mem (𝒰 : Ultrafilter X) {s : Set X}
    (hs : MeasurableSet s) (hsU : s ∈ 𝒰) : ultrafilterCharge 𝒰 s = 1 := by
  classical rw [ultrafilterCharge, ofMeasurable_apply _ _ _ _ hs, ite_eq_left hsU]

@[simp] theorem ultrafilterCharge_apply_of_notMem (𝒰 : Ultrafilter X) {s : Set X}
    (hs : MeasurableSet s) (hsU : s ∉ 𝒰) : ultrafilterCharge 𝒰 s = 0 := by
  classical rw [ultrafilterCharge, ofMeasurable_apply _ _ _ _ hs, ite_eq_right hsU]

theorem ultrafilterCharge_mem_probSimplex (𝒰 : Ultrafilter X) :
    ultrafilterCharge 𝒰 ∈ probSimplex X := by
  rw [mem_probSimplex_iff]
  refine ⟨fun s hs ↦ ?_, ultrafilterCharge_apply_of_mem 𝒰 MeasurableSet.univ Filter.univ_mem⟩
  by_cases hsU : s ∈ 𝒰
  · simp [hs, hsU]
  · simp [hs, hsU]

/-- A non-principal ultrafilter (`Filter.hyperfilter ℕ`) induces a purely finitely additive
probability charge on `ℕ`. -/
theorem ultrafilterCharge_hyperfilter_mem_pfaProbSimplex :
    ultrafilterCharge (Filter.hyperfilter ℕ) ∈ pfaProbSimplex ℕ := by
  have hprob := (mem_probSimplex_iff.mp (ultrafilterCharge_mem_probSimplex (Filter.hyperfilter ℕ)))
  rw [mem_pfaProbSimplex_iff]
  refine ⟨hprob.1, hprob.2, (isPurelyFinitelyAdditive_iff_of_nonneg hprob.1).mpr ?_⟩
  intro lam hlam0 hlam_le hlam_ca
  have hsingle (n : ℕ) : lam {n} = 0 := by
    have hnot : ({n} : Set ℕ) ∉ Filter.hyperfilter ℕ :=
      Filter.notMem_hyperfilter_of_finite (Set.finite_singleton n)
    have hle := hlam_le {n} (measurableSet_singleton n)
    rw [ultrafilterCharge_apply_of_notMem _ (measurableSet_singleton n) hnot] at hle
    exact le_antisymm hle (nonneg_apply hlam0 {n})
  have huniv : (⋃ n : ℕ, ({n} : Set ℕ)) = Set.univ := by ext n; simp
  have hsum := hlam_ca.hasSum (fun n ↦ measurableSet_singleton n)
    (fun i j hij ↦ disjoint_singleton.mpr hij)
  rw [huniv] at hsum
  simp_rw [hsingle] at hsum
  exact (eq_zero_iff_univ_eq_zero_of_nonneg hlam0).mpr (hasSum_zero.unique hsum).symm

end GeneralUltrafilterWitness

section UltrafilterWitness

variable {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]

/-- The `0`-`1` finitely additive probability charge on `(X, ⊤)` induced by an ultrafilter `U`. -/
def ofUltrafilter (U : Ultrafilter X) : BoundedCharge X where
  toFun s := by classical exact if s ∈ U then 1 else 0
  empty' := by classical simp
  not_measurable' _ hs := absurd .of_discrete hs
  union' s t _ _ hst := by
    classical by_cases hs : s ∈ U <;> by_cases ht : t ∈ U
    · exfalso; have hinter : s ∩ t ∈ U := Filter.inter_mem hs ht
      rw [hst.inter_eq] at hinter; exact U.empty_notMem hinter
    all_goals simp [hs, ht]
  bounded' := ⟨1, fun _ _ ↦ by classical split_ifs <;> norm_num⟩

theorem ofUltrafilter_apply (U : Ultrafilter X) (s : Set X) :
    ofUltrafilter U s = by classical exact if s ∈ U then 1 else 0 := by rw [ofUltrafilter]; rfl

@[simp] theorem ofUltrafilter_apply_of_mem (U : Ultrafilter X) {s : Set X} (hs : s ∈ U) :
    ofUltrafilter U s = 1 := by
  classical rw [ofUltrafilter_apply]; exact ite_eq_left hs

@[simp] theorem ofUltrafilter_apply_of_notMem (U : Ultrafilter X) {s : Set X} (hs : s ∉ U) :
    ofUltrafilter U s = 0 := by
  classical rw [ofUltrafilter_apply]; exact ite_eq_right fun h ↦ (hs h).elim

theorem ofUltrafilter_nonneg (U : Ultrafilter X) : 0 ≤ ofUltrafilter U := fun s _ ↦ by
  by_cases hs : s ∈ U <;> simp [hs]

@[simp] theorem ofUltrafilter_univ (U : Ultrafilter X) : ofUltrafilter U Set.univ = 1 :=
  ofUltrafilter_apply_of_mem U Filter.univ_mem

@[simp] theorem norm_ofUltrafilter (U : Ultrafilter X) : ‖ofUltrafilter U‖ = 1 := by
  rw [norm_eq_apply_univ_of_nonneg (ofUltrafilter_nonneg U), ofUltrafilter_univ]

theorem ofUltrafilter_ne_zero (U : Ultrafilter X) : ofUltrafilter U ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun μ : BoundedCharge X ↦ μ Set.univ) h
  rw [ofUltrafilter_univ, zero_apply] at h1; norm_num at h1

/-- If `X` is covered by countably many sets none of which belongs to `U`, then `ofUltrafilter U`
is purely finitely additive. -/
theorem isPurelyFinitelyAdditive_ofUltrafilter_of_iUnion_eq_univ (U : Ultrafilter X)
    {f : ℕ → Set X} (hf_union : (⋃ n, f n) = Set.univ) (hfU : ∀ n, f n ∉ U) :
    (ofUltrafilter U).IsPurelyFinitelyAdditive := by
  refine (isPurelyFinitelyAdditive_iff_of_nonneg (ofUltrafilter_nonneg U)).2
    fun ν hν0 hνle hνca ↦ ?_
  have hg_zero (n : ℕ) : ν (disjointed f n) = 0 := by
    have hle := hνle (disjointed f n) .of_discrete
    have hge := nonneg_apply hν0 (disjointed f n)
    have hU : ofUltrafilter U (disjointed f n) = 0 := ofUltrafilter_apply_of_notMem U
      fun hgU ↦ hfU n (Filter.mem_of_superset hgU (disjointed_subset _ _))
    linarith
  have hsum := hνca.hasSum (fun _ ↦ .of_discrete) (disjoint_disjointed f)
  rw [iUnion_disjointed, hf_union] at hsum; simp_rw [hg_zero] at hsum
  rw [← norm_eq_zero, norm_eq_apply_univ_of_nonneg hν0]; exact hsum.unique hasSum_zero

/-- If every singleton has `({x} : Set X) ∉ U` and `X` is countable, then `ofUltrafilter U` is
purely finitely additive. -/
theorem isPurelyFinitelyAdditive_ofUltrafilter_of_countable [Countable X] (U : Ultrafilter X)
    (hU : ∀ x : X, ({x} : Set X) ∉ U) : (ofUltrafilter U).IsPurelyFinitelyAdditive := by
  rcases isEmpty_or_nonempty X with _ | _
  · have hzero : ofUltrafilter U = 0 := ext fun s _ ↦ by
      rw [Set.eq_empty_of_isEmpty s, apply_empty, apply_empty]
    rw [hzero]; exact isPurelyFinitelyAdditive_zero
  · obtain ⟨e, he⟩ := exists_surjective_nat X
    exact isPurelyFinitelyAdditive_ofUltrafilter_of_iUnion_eq_univ U
      (Set.iUnion_eq_univ_iff.2 fun x ↦ ⟨(he x).choose, (he x).choose_spec.symm⟩) (fun n ↦ hU (e n))

theorem not_isCountablyAdditive_ofUltrafilter_of_iUnion_eq_univ (U : Ultrafilter X)
    {f : ℕ → Set X} (hf_union : (⋃ n, f n) = Set.univ) (hfU : ∀ n, f n ∉ U) :
    ¬ (ofUltrafilter U).IsCountablyAdditive := fun hca ↦
  ofUltrafilter_ne_zero U <| eq_zero_of_isCountablyAdditive_of_isPurelyFinitelyAdditive hca
    (isPurelyFinitelyAdditive_ofUltrafilter_of_iUnion_eq_univ U hf_union hfU)

/-- On `(ℕ, ⊤)`, `Filter.hyperfilter ℕ` induces a purely finitely additive probability charge. -/
theorem isPurelyFinitelyAdditive_ofUltrafilter_hyperfilter_nat :
    (ofUltrafilter (Filter.hyperfilter ℕ)).IsPurelyFinitelyAdditive :=
  isPurelyFinitelyAdditive_ofUltrafilter_of_countable (Filter.hyperfilter ℕ) fun n ↦
    Filter.notMem_hyperfilter_of_finite (Set.finite_singleton n)

theorem not_isCountablyAdditive_ofUltrafilter_hyperfilter_nat :
    ¬ (ofUltrafilter (Filter.hyperfilter ℕ)).IsCountablyAdditive :=
  not_isCountablyAdditive_ofUltrafilter_of_iUnion_eq_univ (Filter.hyperfilter ℕ)
    (Set.iUnion_eq_univ_iff.2 fun n ↦ ⟨n, rfl⟩)
    (fun n ↦ Filter.notMem_hyperfilter_of_finite (Set.finite_singleton n))

/-- Extending any proper filter `F` (`[F.NeBot]`) on `X` to an ultrafilter yields a `0`-`1`
probability charge `μ` assigning mass `1` to every `s ∈ F` and vanishing on every singleton `{x}`
whose complement belongs to `F`. -/
theorem exists_ofUltrafilter_of_filter {F : Filter X} [F.NeBot] :
    ∃ μ : BoundedCharge X, 0 ≤ μ ∧ μ Set.univ = 1 ∧ (∀ s ∈ F, μ s = 1) ∧
      (∀ x : X, ({x} : Set X)ᶜ ∈ F → μ {x} = 0) := by
  let U : Ultrafilter X := Ultrafilter.of F
  refine ⟨ofUltrafilter U, ofUltrafilter_nonneg U, ofUltrafilter_univ U,
    fun s hs ↦ ofUltrafilter_apply_of_mem U (Ultrafilter.of_le F hs), fun x hx ↦ ?_⟩
  refine ofUltrafilter_apply_of_notMem U fun hmem ↦ ?_
  have hc : ({x} : Set X)ᶜ ∈ U := Ultrafilter.of_le F hx
  have hinter : ({x} ∩ ({x} : Set X)ᶜ : Set X) ∈ U := Filter.inter_mem hmem hc
  rw [Set.inter_compl_self] at hinter
  exact U.empty_notMem hinter

end UltrafilterWitness

end BoundedCharge

end Witnesses

end PaperLib.MeasureTheory
