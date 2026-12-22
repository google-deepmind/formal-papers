module

public import PaperLib.Probability.PointProcess.PoissonConfigMeasure
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import TauCeti.Analysis.SpecialFunctions.Exp.Negative

import Mathlib.Probability.Independence.Integration
import TauCeti.Data.ENNReal.Inv
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.RandomMeasure.LaplaceFunctional

/-!
# Positive Exponential Functional and Generating Functionals of Poisson Point Processes

This module develops the multiplicative configuration product functional `PointConfig.tprodPts`,
the positive exponential functional of a Poisson random measure, and the probability, upper, and
reciprocal generating functionals of Poisson point configurations under standard Lean axioms:

1. **Configuration product functional (`ProbabilityTheory.PointConfig.tprodPts`)**: infinite
   product `∏' x : ω.pts, u x.1` over a locally finite point configuration `ω : PointConfig S`,
   exact bridges to `ω.toMeasure` via `ENNReal.expNeg` (for `u ≤ 1`) and `EReal.exp` (for `1 ≤ u`),
   multiplicative inversion duality `(ω.tprodPts u)⁻¹ = ω.tprodPts (fun x ↦ (u x)⁻¹)`, point
   insertion, multiplication, power, monotonicity, and Borel measurability on metric spaces.
2. **Positive exponential functional of a Poisson random measure**: for any Poisson random measure
   `TauCeti.Probability.IsPoissonRandomMeasure P N Λ` and measurable `f : X → ℝ≥0∞`,
   `∫⁻ ω, EReal.exp (∫⁻ x, f x ∂N ω) ∂P = EReal.exp (∫⁻ x, (EReal.exp (f x) - 1) ∂Λ)`,
   valid unconditionally in `ℝ≥0∞` without intensity finiteness or atomlessness restrictions.
3. **Probability, upper, and reciprocal generating functionals on `PointConfig S`**: for
   `poissonConfigMeasure z ν` on a proper Borel metric space with locally finite atomless reference
   measure `ν`, exact formulas in `ℝ≥0∞` for `u ≤ 1`, `1 ≤ g`, `(ω.tprodPts u)⁻¹`, and
   `(ω.tprodPts u)⁻¹ ^ p`, divergence criteria, real-valued Bochner specializations, and explicit
   one-dimensional evaluations and divergence witnesses on `(ℝ, volume)`.

## Main declarations

* `ProbabilityTheory.PointConfig.tprodPts`, `ProbabilityTheory.PointConfig.tprodPts_def`,
  `ProbabilityTheory.PointConfig.tprodPts_apply`, `ProbabilityTheory.PointConfig.tprodPts_empty`,
  `ProbabilityTheory.PointConfig.tprodPts_singleton`, `ProbabilityTheory.PointConfig.tprodPts_one`.
* `ProbabilityTheory.PointConfig.tprodPts_expNeg`,
  `ProbabilityTheory.PointConfig.tprodPts_expNeg_eq_lintegral`,
  `ProbabilityTheory.PointConfig.tprodPts_exp`,
  `ProbabilityTheory.PointConfig.tprodPts_exp_eq_lintegral`,
  `ProbabilityTheory.PointConfig.tprodPts_eq_expNeg_lintegral_of_le_one`,
  `ProbabilityTheory.PointConfig.tprodPts_eq_exp_lintegral_of_one_le`,
  `ProbabilityTheory.PointConfig.tprodPts_inv_of_le_one`,
  `ProbabilityTheory.PointConfig.tprodPts_inv_of_one_le`.
* `ProbabilityTheory.PointConfig.tprodPts_insertPt_of_le_one`,
  `ProbabilityTheory.PointConfig.tprodPts_insertPt_of_one_le`,
  `ProbabilityTheory.PointConfig.tprodPts_insertPt_of_finite`,
  `ProbabilityTheory.PointConfig.tprodPts_mul_of_le_one`,
  `ProbabilityTheory.PointConfig.tprodPts_mul_of_one_le`,
  `ProbabilityTheory.PointConfig.tprodPts_pow_of_le_one`,
  `ProbabilityTheory.PointConfig.tprodPts_pow_of_one_le`,
  `ProbabilityTheory.PointConfig.tprodPts_mono_of_le_one`,
  `ProbabilityTheory.PointConfig.tprodPts_mono_of_one_le`.
* `ProbabilityTheory.measurable_tprodPts_of_le_one`,
  `ProbabilityTheory.measurable_tprodPts_of_one_le`.
* `ProbabilityTheory.lintegral_exp_lintegral_of_isPoissonRandomMeasure`.
* `ProbabilityTheory.lintegral_tprodPts_poissonConfigMeasure_of_le_one`,
  `ProbabilityTheory.lintegral_tprodPts_poissonConfigMeasure_of_one_le`,
  `ProbabilityTheory.lintegral_inv_tprodPts_poissonConfigMeasure_of_le_one`,
  `ProbabilityTheory.lintegral_inv_tprodPts_pow_poissonConfigMeasure_of_le_one`,
  `ProbabilityTheory.lintegral_inv_tprodPts_poissonConfigMeasure_eq_top_iff_of_le_one`,
  `ProbabilityTheory.lintegral_inv_tprodPts_poissonConfigMeasure_eq_top_of_le_one`.
* `ProbabilityTheory.ae_tprodPts_ofReal_ne_zero_poissonConfigMeasure`,
  `ProbabilityTheory.integrable_tprodPts_poissonConfigMeasure`,
  `ProbabilityTheory.integral_tprodPts_poissonConfigMeasure`,
  `ProbabilityTheory.integrable_inv_tprodPts_poissonConfigMeasure`,
  `ProbabilityTheory.integral_inv_tprodPts_poissonConfigMeasure`.
* `ProbabilityTheory.lintegral_tprodPts_Icc_half_poissonConfigMeasure_real`,
  `ProbabilityTheory.integral_inv_tprodPts_Icc_half_poissonConfigMeasure_real`,
  `ProbabilityTheory.lintegral_inv_tprodPts_Ioc_id_poissonConfigMeasure_real_eq_top`.

## References

* Yi Zhong, Wenyi Zhang, Martin Haenggi, *Managing Interference Correlation Through Random
  Medium Access*, arXiv:1304.1851 (2013) (source licensed under CC BY 3.0).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Extended exponential infinite-product and logarithm helpers -/

private theorem hasProd_iSup_prod_of_one_le {ι : Type*} {f : ι → ℝ≥0∞} (h : ∀ i, 1 ≤ f i) :
    HasProd f (⨆ s : Finset ι, ∏ i ∈ s, f i) :=
  tendsto_atTop_iSup (Finset.prod_mono_set_of_one_le h)

private theorem multipliable_of_one_le {ι : Type*} {f : ι → ℝ≥0∞} (h : ∀ i, 1 ≤ f i) :
    Multipliable f :=
  ⟨_, hasProd_iSup_prod_of_one_le h⟩

private theorem tprod_eq_iSup_prod_of_one_le {ι : Type*} {f : ι → ℝ≥0∞} (h : ∀ i, 1 ≤ f i) :
    ∏' i, f i = ⨆ s : Finset ι, ∏ i ∈ s, f i :=
  (hasProd_iSup_prod_of_one_le h).tprod_eq

private theorem ereal_exp_coe_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) :
    EReal.exp (((∑ i ∈ s, a i : ℝ≥0∞) : EReal)) = ∏ i ∈ s, EReal.exp (a i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, EReal.coe_ennreal_add, EReal.exp_add, ih]

private theorem ereal_exp_coe_tsum {ι : Type*} (a : ι → ℝ≥0∞) :
    EReal.exp (((∑' i, a i : ℝ≥0∞) : EReal)) = ∏' i, EReal.exp (a i : EReal) := by
  have hcont : Continuous fun x : ℝ≥0∞ ↦ EReal.exp (x : EReal) :=
    ENNReal.continuous_exp.comp continuous_coe_ennreal_ereal
  have h := hcont.continuousAt.tendsto.comp (CompleteLattice.summable.hasSum (f := a))
  simp only [Function.comp_def, ereal_exp_coe_sum] at h
  exact tendsto_nhds_unique h
    (multipliable_of_one_le fun i ↦ EReal.one_le_exp_iff.mpr (EReal.coe_ennreal_nonneg _)).hasProd

private theorem coe_expNeg_neg_log_toENNReal_of_le_one {a : ℝ≥0∞} (ha : a ≤ 1) :
    (ENNReal.expNeg ((-ENNReal.log a).toENNReal) : ℝ≥0∞) = a := by
  have h0 : (0 : EReal) ≤ -ENNReal.log a := by
    simpa using EReal.neg_le_neg_iff.mpr (ENNReal.log_le_zero_iff.mpr ha)
  rw [ENNReal.coe_expNeg, EReal.coe_toENNReal h0, neg_neg, ENNReal.exp_log]

private theorem ereal_exp_log_toENNReal_of_one_le {a : ℝ≥0∞} (ha : 1 ≤ a) :
    EReal.exp (((ENNReal.log a).toENNReal : ℝ≥0∞) : EReal) = a := by
  have h0 : 0 ≤ ENNReal.log a := ENNReal.zero_le_log_iff.mpr ha
  rw [EReal.coe_toENNReal h0, ENNReal.exp_log]

private theorem measurable_neg_log_toENNReal {X : Type*} [MeasurableSpace X]
    {u : X → ℝ≥0∞} (hu : Measurable u) :
    Measurable fun x ↦ (-ENNReal.log (u x)).toENNReal :=
  EReal.continuous_toENNReal.measurable.comp (continuous_neg.measurable.comp hu.ennreal_log)

private theorem measurable_log_toENNReal {X : Type*} [MeasurableSpace X]
    {u : X → ℝ≥0∞} (hu : Measurable u) :
    Measurable fun x ↦ (ENNReal.log (u x)).toENNReal :=
  EReal.continuous_toENNReal.measurable.comp hu.ennreal_log

private theorem tsum_insert_pts {S : Type*} [Bornology S] (f : S → ℝ≥0∞) {x : S}
    {ω : PointConfig S} (hx : x ∉ ω.pts) :
    (∑' y : (ω.insertPt x).pts, f y.val) = f x + ∑' y : ω.pts, f y.val := by
  have hpts : (ω.insertPt x).pts = {x} ∪ ω.pts := by
    rw [PointConfig.pts_insertPt, singleton_union]
  rw [hpts, Summable.tsum_union_of_disjoint (disjoint_singleton_left.mpr hx)
    CompleteLattice.summable CompleteLattice.summable]
  congr 1
  let e : Unit ≃ ({x} : Set S) :=
    { toFun := fun _ ↦ ⟨x, mem_singleton x⟩
      invFun := fun _ ↦ ()
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ Subtype.ext (mem_singleton_iff.mp y.property).symm }
  rw [← e.tsum_eq]
  simp [e]

/-! ### Configuration product functional (`PointConfig.tprodPts`) -/

namespace PointConfig

section Basic

variable {S : Type*} [Bornology S]

/-- Multiplicative functional `∏_{x ∈ ω.pts} u(x)` of a point configuration `ω : PointConfig S`
and an extended nonnegative test function `u : S → ℝ≥0∞`. -/
noncomputable def tprodPts (u : S → ℝ≥0∞) (ω : PointConfig S) : ℝ≥0∞ :=
  ∏' x : ω.pts, u x.val

/-- Unapplied defining equation for `PointConfig.tprodPts`. -/
theorem tprodPts_def (u : S → ℝ≥0∞) :
    PointConfig.tprodPts u = fun ω : PointConfig S ↦ ∏' x : ω.pts, u x.val := by
  rfl

/-- Pointwise defining equation for `PointConfig.tprodPts`. -/
theorem tprodPts_apply (u : S → ℝ≥0∞) (ω : PointConfig S) :
    ω.tprodPts u = ∏' x : ω.pts, u x.val := by
  rfl

/-- `PointConfig.tprodPts` depends on `u` only through its values on `ω.pts`. -/
theorem tprodPts_congr {u v : S → ℝ≥0∞} {ω : PointConfig S}
    (h : ∀ x ∈ ω.pts, u x = v x) :
    ω.tprodPts u = ω.tprodPts v :=
  tprod_congr fun x ↦ h x.val x.property

/-- The product functional of the empty configuration equals `1`. -/
@[simp, grind =]
theorem tprodPts_empty (u : S → ℝ≥0∞) :
    (empty : PointConfig S).tprodPts u = 1 := by
  have : IsEmpty (empty : PointConfig S).pts := by simp [pts_empty]
  exact tprod_empty

/-- The product functional of a singleton configuration `{x}` evaluates to `u x`. -/
@[simp, grind =]
theorem tprodPts_singleton (u : S → ℝ≥0∞) (x : S) :
    (singleton x).tprodPts u = u x := by
  rw [tprodPts_apply]
  let e : Unit ≃ (singleton x).pts :=
    { toFun := fun _ ↦ ⟨x, by simp⟩
      invFun := fun _ ↦ ()
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ Subtype.ext (by
        have hy : y.val ∈ ({x} : Set S) := pts_singleton x ▸ y.property
        exact (mem_singleton_iff.mp hy).symm) }
  rw [← e.tprod_eq]
  simp [e]

/-- At the unit test function `1`, `PointConfig.tprodPts` evaluates to `1`. -/
@[simp, grind =]
theorem tprodPts_one (ω : PointConfig S) :
    ω.tprodPts 1 = 1 := by
  simp [tprodPts_apply]

/-- Negative-exponential series representation of `PointConfig.tprodPts`. -/
theorem tprodPts_expNeg (f : S → ℝ≥0∞) (ω : PointConfig S) :
    ω.tprodPts (fun x ↦ (ENNReal.expNeg (f x) : ℝ≥0∞)) =
      (ENNReal.expNeg (∑' x : ω.pts, f x.val) : ℝ≥0∞) :=
  (ENNReal.coe_expNeg_tsum fun x : ω.pts ↦ f x.val).symm

/-- Positive-exponential series representation of `PointConfig.tprodPts`. -/
theorem tprodPts_exp (g : S → ℝ≥0∞) (ω : PointConfig S) :
    ω.tprodPts (fun x ↦ EReal.exp (g x : EReal)) =
      EReal.exp (((∑' x : ω.pts, g x.val : ℝ≥0∞) : EReal)) :=
  (ereal_exp_coe_tsum fun x : ω.pts ↦ g x.val).symm

/-- Multiplicative inversion duality of `PointConfig.tprodPts` for tests `u ≤ 1`. -/
theorem tprodPts_inv_of_le_one {u : S → ℝ≥0∞} (ω : PointConfig S) (hle : ∀ x, u x ≤ 1) :
    ω.tprodPts (fun x ↦ (u x)⁻¹) = (ω.tprodPts u)⁻¹ := by
  let f : S → ℝ≥0∞ := fun x ↦ (-ENNReal.log (u x)).toENNReal
  have hu : ∀ x, u x = (ENNReal.expNeg (f x) : ℝ≥0∞) :=
    fun x ↦ (coe_expNeg_neg_log_toENNReal_of_le_one (hle x)).symm
  have hinv : ∀ x, (u x)⁻¹ = EReal.exp (f x : EReal) := by
    intro x
    rw [hu x, ENNReal.coe_expNeg, EReal.exp_neg, inv_inv]
  rw [tprodPts_congr (fun x _ ↦ hinv x), tprodPts_exp,
    tprodPts_congr (fun x _ ↦ hu x), tprodPts_expNeg,
    ENNReal.coe_expNeg, EReal.exp_neg, inv_inv]

/-- Multiplicative inversion duality of `PointConfig.tprodPts` for tests `1 ≤ u`. -/
theorem tprodPts_inv_of_one_le {u : S → ℝ≥0∞} (ω : PointConfig S) (hge : ∀ x, 1 ≤ u x) :
    ω.tprodPts (fun x ↦ (u x)⁻¹) = (ω.tprodPts u)⁻¹ := by
  have hle : ∀ x, (u x)⁻¹ ≤ 1 := fun x ↦ ENNReal.inv_le_one.mpr (hge x)
  have h := ω.tprodPts_inv_of_le_one hle
  simp only [inv_inv] at h
  exact inv_injective (by simpa using h.symm)

/-- Inserting a fresh point factors out `u x` when `u ≤ 1`. -/
theorem tprodPts_insertPt_of_le_one {u : S → ℝ≥0∞} {x : S} {ω : PointConfig S}
    (hle : ∀ y, u y ≤ 1) (hx : x ∉ ω.pts) :
    (ω.insertPt x).tprodPts u = u x * ω.tprodPts u := by
  let f : S → ℝ≥0∞ := fun y ↦ (-ENNReal.log (u y)).toENNReal
  have hu : ∀ y, u y = (ENNReal.expNeg (f y) : ℝ≥0∞) :=
    fun y ↦ (coe_expNeg_neg_log_toENNReal_of_le_one (hle y)).symm
  rw [tprodPts_congr (fun y _ ↦ hu y), tprodPts_expNeg, tsum_insert_pts f hx,
    ENNReal.expNeg_add, ENNReal.coe_mul, ← hu x,
    ← tprodPts_expNeg f ω, ← tprodPts_congr (fun y _ ↦ hu y)]

/-- Inserting a fresh point factors out `u x` when `1 ≤ u`. -/
theorem tprodPts_insertPt_of_one_le {u : S → ℝ≥0∞} {x : S} {ω : PointConfig S}
    (hge : ∀ y, 1 ≤ u y) (hx : x ∉ ω.pts) :
    (ω.insertPt x).tprodPts u = u x * ω.tprodPts u := by
  let g : S → ℝ≥0∞ := fun y ↦ (ENNReal.log (u y)).toENNReal
  have hu : ∀ y, u y = EReal.exp (g y : EReal) :=
    fun y ↦ (ereal_exp_log_toENNReal_of_one_le (hge y)).symm
  rw [tprodPts_congr (fun y _ ↦ hu y), tprodPts_exp, tsum_insert_pts g hx,
    EReal.coe_ennreal_add, EReal.exp_add, ← hu x,
    ← tprodPts_exp g ω, ← tprodPts_congr (fun y _ ↦ hu y)]

/-- Inserting a fresh point into a finite configuration factors out `u x` for any `u`. -/
theorem tprodPts_insertPt_of_finite {u : S → ℝ≥0∞} {x : S} {ω : PointConfig S}
    (hfin : ω.pts.Finite) (hx : x ∉ ω.pts) :
    (ω.insertPt x).tprodPts u = u x * ω.tprodPts u := by
  classical
  have hfin' : (ω.insertPt x).pts.Finite := by
    rw [pts_insertPt]
    exact hfin.insert x
  let _ : Fintype ω.pts := hfin.fintype
  let _ : Fintype (ω.insertPt x).pts := hfin'.fintype
  let e : Option ω.pts ≃ (ω.insertPt x).pts :=
    { toFun := fun o ↦ match o with
        | none => ⟨x, by simp⟩
        | some y => ⟨y.val, by simp [y.property]⟩
      invFun := fun z ↦ if h : z.val = x then none else some ⟨z.val, by
        have hz : z.val = x ∨ z.val ∈ ω.pts := by simpa [pts_insertPt] using z.property
        exact hz.resolve_left h⟩
      left_inv := fun o ↦ by
        cases o with
        | none => simp
        | some y =>
          have hne : y.val ≠ x := fun h ↦ hx (h ▸ y.property)
          simp [hne]
      right_inv := fun z ↦ by
        by_cases h : z.val = x
        · exact Subtype.ext (by simp [h])
        · simp [h] }
  rw [tprodPts_apply, tprodPts_apply, ← e.tprod_eq, tprod_fintype, tprod_fintype,
    Fintype.prod_option]
  rfl

/-- Pointwise multiplication of tests bounded by `1` factors through `PointConfig.tprodPts`. -/
theorem tprodPts_mul_of_le_one {u v : S → ℝ≥0∞} (ω : PointConfig S)
    (hu : ∀ x, u x ≤ 1) (hv : ∀ x, v x ≤ 1) :
    ω.tprodPts (fun x ↦ u x * v x) = ω.tprodPts u * ω.tprodPts v := by
  let f : S → ℝ≥0∞ := fun x ↦ (-ENNReal.log (u x)).toENNReal
  let g : S → ℝ≥0∞ := fun x ↦ (-ENNReal.log (v x)).toENNReal
  have huf : ∀ x, u x = (ENNReal.expNeg (f x) : ℝ≥0∞) :=
    fun x ↦ (coe_expNeg_neg_log_toENNReal_of_le_one (hu x)).symm
  have hvg : ∀ x, v x = (ENNReal.expNeg (g x) : ℝ≥0∞) :=
    fun x ↦ (coe_expNeg_neg_log_toENNReal_of_le_one (hv x)).symm
  have huv : ∀ x, u x * v x = (ENNReal.expNeg (f x + g x) : ℝ≥0∞) := by
    intro x
    rw [huf x, hvg x, ENNReal.expNeg_add, ENNReal.coe_mul]
  rw [tprodPts_congr (fun x _ ↦ huv x), tprodPts_expNeg, tsum_add,
    ENNReal.expNeg_add, ENNReal.coe_mul, ← tprodPts_expNeg f ω, ← tprodPts_expNeg g ω,
    ← tprodPts_congr (fun x _ ↦ huf x), ← tprodPts_congr (fun x _ ↦ hvg x)]

/-- Pointwise multiplication of tests bounded below by `1` factors through
`PointConfig.tprodPts`. -/
theorem tprodPts_mul_of_one_le {u v : S → ℝ≥0∞} (ω : PointConfig S)
    (hu : ∀ x, 1 ≤ u x) (hv : ∀ x, 1 ≤ v x) :
    ω.tprodPts (fun x ↦ u x * v x) = ω.tprodPts u * ω.tprodPts v := by
  let f : S → ℝ≥0∞ := fun x ↦ (ENNReal.log (u x)).toENNReal
  let g : S → ℝ≥0∞ := fun x ↦ (ENNReal.log (v x)).toENNReal
  have huf : ∀ x, u x = EReal.exp (f x : EReal) :=
    fun x ↦ (ereal_exp_log_toENNReal_of_one_le (hu x)).symm
  have hvg : ∀ x, v x = EReal.exp (g x : EReal) :=
    fun x ↦ (ereal_exp_log_toENNReal_of_one_le (hv x)).symm
  have huv : ∀ x, u x * v x = EReal.exp ((f x + g x : ℝ≥0∞) : EReal) := by
    intro x
    rw [huf x, hvg x, EReal.coe_ennreal_add, EReal.exp_add]
  rw [tprodPts_congr (fun x _ ↦ huv x), tprodPts_exp, tsum_add,
    EReal.coe_ennreal_add, EReal.exp_add, ← tprodPts_exp f ω, ← tprodPts_exp g ω,
    ← tprodPts_congr (fun x _ ↦ huf x), ← tprodPts_congr (fun x _ ↦ hvg x)]

/-- Natural-number powers commute with `PointConfig.tprodPts` for tests `u ≤ 1`. -/
theorem tprodPts_pow_of_le_one {u : S → ℝ≥0∞} (ω : PointConfig S)
    (hu : ∀ x, u x ≤ 1) (p : ℕ) :
    ω.tprodPts (fun x ↦ u x ^ p) = (ω.tprodPts u) ^ p := by
  induction p with
  | zero => simp [tprodPts_one, ← Pi.one_def]
  | succ p ih =>
    simp only [pow_succ]
    rw [ω.tprodPts_mul_of_le_one (fun x ↦ pow_le_one₀ zero_le (hu x)) hu, ih]

/-- Natural-number powers commute with `PointConfig.tprodPts` for tests `1 ≤ u`. -/
theorem tprodPts_pow_of_one_le {u : S → ℝ≥0∞} (ω : PointConfig S)
    (hu : ∀ x, 1 ≤ u x) (p : ℕ) :
    ω.tprodPts (fun x ↦ u x ^ p) = (ω.tprodPts u) ^ p := by
  induction p with
  | zero => simp [tprodPts_one, ← Pi.one_def]
  | succ p ih =>
    simp only [pow_succ]
    rw [ω.tprodPts_mul_of_one_le (fun x ↦ one_le_pow₀ (hu x)) hu, ih]

/-- Monotonicity of `PointConfig.tprodPts` on tests bounded above by `1`. -/
theorem tprodPts_mono_of_le_one {u v : S → ℝ≥0∞} (ω : PointConfig S)
    (huv : ∀ x ∈ ω.pts, u x ≤ v x) (hv : ∀ x, v x ≤ 1) :
    ω.tprodPts u ≤ ω.tprodPts v := by
  rw [tprodPts_apply, tprodPts_apply,
    ENNReal.tprod_eq_iInf_prod (fun x : ω.pts ↦ (huv x.val x.property).trans (hv x.val)),
    ENNReal.tprod_eq_iInf_prod (fun x : ω.pts ↦ hv x.val)]
  exact iInf_mono fun s ↦ Finset.prod_le_prod fun x _ ↦ huv x.val x.property

/-- Monotonicity of `PointConfig.tprodPts` on tests bounded below by `1`. -/
theorem tprodPts_mono_of_one_le {u v : S → ℝ≥0∞} (ω : PointConfig S)
    (hu : ∀ x, 1 ≤ u x) (huv : ∀ x ∈ ω.pts, u x ≤ v x) :
    ω.tprodPts u ≤ ω.tprodPts v := by
  rw [tprodPts_apply, tprodPts_apply,
    tprod_eq_iSup_prod_of_one_le (fun x : ω.pts ↦ hu x.val),
    tprod_eq_iSup_prod_of_one_le (fun x : ω.pts ↦ (hu x.val).trans (huv x.val x.property))]
  exact iSup_mono fun s ↦ Finset.prod_le_prod fun x _ ↦ huv x.val x.property

end Basic

section MeasureBridge

variable {S : Type*} [Bornology S] [MeasurableSpace S]

/-- Bridge between `PointConfig.tprodPts` of `ENNReal.expNeg ∘ f` and `ω.toMeasure`. -/
theorem tprodPts_expNeg_eq_lintegral {f : S → ℝ≥0∞} (ω : PointConfig S) (hf : Measurable f) :
    ω.tprodPts (fun x ↦ (ENNReal.expNeg (f x) : ℝ≥0∞)) =
      (ENNReal.expNeg (∫⁻ x, f x ∂ω.toMeasure) : ℝ≥0∞) := by
  rw [tprodPts_expNeg, ω.lintegral_toMeasure hf]

/-- Bridge between `PointConfig.tprodPts` of `EReal.exp ∘ f` and `ω.toMeasure`. -/
theorem tprodPts_exp_eq_lintegral {g : S → ℝ≥0∞} (ω : PointConfig S) (hg : Measurable g) :
    ω.tprodPts (fun x ↦ EReal.exp (g x : EReal)) =
      EReal.exp (((∫⁻ x, g x ∂ω.toMeasure) : EReal)) := by
  rw [tprodPts_exp, ω.lintegral_toMeasure hg]

/-- Representation of `ω.tprodPts u` (`u ≤ 1`) as `ENNReal.expNeg` of a `toMeasure` integral. -/
theorem tprodPts_eq_expNeg_lintegral_of_le_one {u : S → ℝ≥0∞} (ω : PointConfig S)
    (hu : Measurable u) (hle : ∀ x, u x ≤ 1) :
    ω.tprodPts u =
      (ENNReal.expNeg (∫⁻ x, (-ENNReal.log (u x)).toENNReal ∂ω.toMeasure) : ℝ≥0∞) := by
  rw [← ω.tprodPts_expNeg_eq_lintegral (measurable_neg_log_toENNReal hu)]
  exact ω.tprodPts_congr fun x _ ↦ (coe_expNeg_neg_log_toENNReal_of_le_one (hle x)).symm

/-- Representation of `ω.tprodPts u` (`1 ≤ u`) as `EReal.exp` of a `toMeasure` integral. -/
theorem tprodPts_eq_exp_lintegral_of_one_le {u : S → ℝ≥0∞} (ω : PointConfig S)
    (hu : Measurable u) (hge : ∀ x, 1 ≤ u x) :
    ω.tprodPts u =
      EReal.exp (((∫⁻ x, (ENNReal.log (u x)).toENNReal ∂ω.toMeasure) : EReal)) := by
  rw [← ω.tprodPts_exp_eq_lintegral (measurable_log_toENNReal hu)]
  exact ω.tprodPts_congr fun x _ ↦ (ereal_exp_log_toENNReal_of_one_le (hge x)).symm

end MeasureBridge

end PointConfig

/-! ### Measurability of `PointConfig.tprodPts` -/

section Measurability

variable {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]

/-- For a measurable test `u : S → ℝ≥0∞` satisfying `u ≤ 1`, `PointConfig.tprodPts u` is
measurable on `PointConfig S`. -/
theorem measurable_tprodPts_of_le_one {u : S → ℝ≥0∞} (hu : Measurable u)
    (hle : ∀ x, u x ≤ 1) :
    Measurable (PointConfig.tprodPts u) := by
  have heq : PointConfig.tprodPts u = fun ω : PointConfig S ↦
      (ENNReal.expNeg (∫⁻ x, (-ENNReal.log (u x)).toENNReal ∂ω.toMeasure) : ℝ≥0∞) :=
    funext fun ω ↦ ω.tprodPts_eq_expNeg_lintegral_of_le_one hu hle
  rw [heq]
  exact Measure.measurable_expNeg_lintegral PointConfig.measurable_toMeasure
    (measurable_neg_log_toENNReal hu)

/-- For a measurable test `u : S → ℝ≥0∞` satisfying `1 ≤ u`, `PointConfig.tprodPts u` is
measurable on `PointConfig S`. -/
theorem measurable_tprodPts_of_one_le {u : S → ℝ≥0∞} (hu : Measurable u)
    (hge : ∀ x, 1 ≤ u x) :
    Measurable (PointConfig.tprodPts u) := by
  have heq : PointConfig.tprodPts u = fun ω : PointConfig S ↦
      EReal.exp (((∫⁻ x, (ENNReal.log (u x)).toENNReal ∂ω.toMeasure) : EReal)) :=
    funext fun ω ↦ ω.tprodPts_eq_exp_lintegral_of_one_le hu hge
  rw [heq]
  exact EReal.measurable_exp.comp (continuous_coe_ennreal_ereal.measurable.comp
    ((Measure.measurable_lintegral (measurable_log_toENNReal hu)).comp
      PointConfig.measurable_toMeasure))

end Measurability

/-! ### Positive exponential functional of a Poisson random measure -/

section PositiveExponentialFunctional

private theorem lintegral_exp_mul_natCast_poissonMeasure (r : ℝ≥0) (c : ℝ≥0∞) :
    ∫⁻ k : ℕ, EReal.exp (((c * k : ℝ≥0∞) : EReal)) ∂poissonMeasure r =
      EReal.exp ((((r : ℝ≥0∞) * (EReal.exp (c : EReal) - 1) : ℝ≥0∞) : EReal)) := by
  by_cases hr : r = 0
  · subst hr
    simp [TauCeti.Probability.poissonMeasure_zero]
  by_cases hc : c = ∞
  · subst hc
    have hr' : (r : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hr
    have hrhs : EReal.exp ((((r : ℝ≥0∞) * (EReal.exp (∞ : EReal) - 1) : ℝ≥0∞) : EReal)) = ∞ := by
      simp [ENNReal.mul_top hr']
    rw [hrhs]
    apply top_unique
    have h1 : poissonMeasure r {1} ≠ 0 :=
      (TauCeti.Probability.poissonMeasure_singleton_ne_zero_iff r 1).mpr (Or.inl hr)
    calc
      ∞ = EReal.exp (((∞ * (1 : ℕ) : ℝ≥0∞) : EReal)) * poissonMeasure r {1} := by
        simp [ENNReal.top_mul h1]
      _ = ∫⁻ k in ({1} : Set ℕ), EReal.exp (((∞ * k : ℝ≥0∞) : EReal)) ∂poissonMeasure r := by
        rw [lintegral_singleton]
      _ ≤ ∫⁻ k : ℕ, EReal.exp (((∞ * k : ℝ≥0∞) : EReal)) ∂poissonMeasure r :=
        setLIntegral_le_lintegral _ _
  lift c to ℝ≥0 using hc
  have hterm (k : ℕ) :
      EReal.exp ((((c : ℝ≥0∞) * k : ℝ≥0∞) : EReal)) =
        ENNReal.ofReal ((Real.exp c) ^ k) := by
    have hcast : (((c : ℝ≥0∞) * k : ℝ≥0∞) : EReal) = (((c : ℝ) * k : ℝ) : EReal) := by
      norm_cast
    rw [hcast, EReal.exp_coe, mul_comm, Real.exp_natCast_mul]
  simp_rw [hterm]
  rw [TauCeti.Probability.lintegral_ofReal_poissonMeasure (fun _ ↦ by positivity) r
    (TauCeti.Probability.hasSum_pow_poissonMeasure r (Real.exp c))]
  have hexp_ge : (1 : ℝ) ≤ Real.exp c := Real.one_le_exp c.coe_nonneg
  have hexp_c : EReal.exp ((c : ℝ≥0∞) : EReal) - 1 = ENNReal.ofReal (Real.exp c - 1) := by
    have hcc : ((c : ℝ≥0∞) : EReal) = ((c : ℝ) : EReal) := rfl
    rw [hcc, EReal.exp_coe, ← ENNReal.ofReal_one, ENNReal.ofReal_sub _ zero_le_one]
  rw [hexp_c, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg r)]
  have hnn : 0 ≤ (r : ℝ) * (Real.exp c - 1) :=
    mul_nonneg r.coe_nonneg (sub_nonneg.mpr hexp_ge)
  have hcoe : ((ENNReal.ofReal ((r : ℝ) * (Real.exp c - 1)) : ℝ≥0∞) : EReal) =
      (((r : ℝ) * (Real.exp c - 1) : ℝ) : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hnn]
  rw [hcoe, EReal.exp_coe]
  congr 2
  ring

private theorem poisson_exp_simple {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [IsFiniteMeasure Λ]
    (hp : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) (f : SimpleFunc X ℝ≥0∞) :
    ∫⁻ ω, EReal.exp (((∫⁻ x, f x ∂N ω) : EReal)) ∂P =
      EReal.exp (((∫⁻ x, (EReal.exp (f x : EReal) - 1) ∂Λ) : EReal)) := by
  classical
  let e := Fintype.equivFin f.range
  let A (i : f.range) : Set X := f ⁻¹' {i.val}
  have hm (i : f.range) : MeasurableSet (A i) := f.measurableSet_preimage _
  have hi : iIndepFun (fun i : f.range ↦ fun ω ↦ N ω (A i)) P := by
    apply iIndepFun.of_precomp e.symm.surjective
    exact hp.iIndepFun (fun i ↦ hm (e.symm i)) (fun _ ↦ measure_lt_top _ _)
      (fun i j hij ↦ (Set.disjoint_singleton.mpr
        (fun heq ↦ hij (e.symm.injective (Subtype.ext heq)))).preimage f)
  have heval (μ : Measure X) : ∫⁻ x, f x ∂μ = ∑ i : f.range, i.val * μ (A i) := by
    rw [f.lintegral_eq_lintegral, SimpleFunc.lintegral]
    exact (Finset.sum_coe_sort f.range (fun y ↦ y * μ (f ⁻¹' {y}))).symm
  have hmeas_g (c : ℝ≥0∞) : Measurable fun t : ℝ≥0∞ ↦ EReal.exp (((c * t : ℝ≥0∞) : EReal)) :=
    EReal.measurable_exp.comp (continuous_coe_ennreal_ereal.measurable.comp
      (measurable_const.mul measurable_id))
  have htransform (i : f.range) :
      ∫⁻ ω, EReal.exp (((i.val * N ω (A i) : ℝ≥0∞) : EReal)) ∂P =
        EReal.exp (((Λ (A i) * (EReal.exp (i.val : EReal) - 1) : ℝ≥0∞) : EReal)) := by
    rw [(hp.hasLaw (hm i) (measure_lt_top _ _)).lintegral_comp
      (f := fun t ↦ EReal.exp (((i.val * t : ℝ≥0∞) : EReal))) (hmeas_g i.val).aemeasurable,
      lintegral_map (hmeas_g i.val) Measurable.of_discrete,
      lintegral_exp_mul_natCast_poissonMeasure, ENNReal.coe_toNNReal (measure_ne_top _ _)]
  simp_rw [heval, ereal_exp_coe_sum]
  have hmeas (i : f.range) :
      Measurable fun ω ↦ EReal.exp (((i.val * N ω (A i) : ℝ≥0∞) : EReal)) :=
    (hmeas_g i.val).comp ((Measure.measurable_coe (hm i)).comp hp.measurable)
  have hi' : iIndepFun (fun i : f.range ↦ fun ω ↦
      EReal.exp (((i.val * N ω (A i) : ℝ≥0∞) : EReal))) P := by
    simpa only [Function.comp_def] using
      hi.comp (fun i ↦ fun t ↦ EReal.exp (((i.val * t : ℝ≥0∞) : EReal)))
        (fun i ↦ hmeas_g i.val)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hi' hmeas]
  simp_rw [htransform]
  rw [← ereal_exp_coe_sum]
  congr 2
  have hmap := (f.map (fun t : ℝ≥0∞ ↦ EReal.exp (t : EReal) - 1)).lintegral_eq_lintegral Λ
  simp only [SimpleFunc.map_apply] at hmap
  rw [hmap, SimpleFunc.map_lintegral,
    ← Finset.sum_coe_sort f.range (fun t ↦ (EReal.exp (t : EReal) - 1) * Λ (f ⁻¹' {t}))]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private theorem ereal_exp_coe_iSup_nat (a : ℕ → ℝ≥0∞) (ha : Monotone a) :
    EReal.exp (((⨆ n, a n : ℝ≥0∞) : EReal)) = ⨆ n, EReal.exp (a n : EReal) := by
  have hcont : Continuous fun x : ℝ≥0∞ ↦ EReal.exp (x : EReal) :=
    ENNReal.continuous_exp.comp continuous_coe_ennreal_ereal
  have hmono : Monotone fun n ↦ EReal.exp (a n : EReal) :=
    fun _ _ hmn ↦ EReal.exp_monotone (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (ha hmn))
  exact tendsto_nhds_unique
    (hcont.continuousAt.tendsto.comp (tendsto_atTop_iSup ha))
    (tendsto_atTop_iSup hmono)

private theorem ereal_exp_sub_one_iSup_nat (a : ℕ → ℝ≥0∞) (ha : Monotone a) :
    EReal.exp (((⨆ n, a n : ℝ≥0∞) : EReal)) - 1 = ⨆ n, (EReal.exp (a n : EReal) - 1) := by
  have hcont : Continuous fun x : ℝ≥0∞ ↦ EReal.exp (x : EReal) - 1 :=
    (ENNReal.continuous_sub_right 1).comp
      (ENNReal.continuous_exp.comp continuous_coe_ennreal_ereal)
  have hmono : Monotone fun n ↦ EReal.exp (a n : EReal) - 1 := fun _ _ hmn ↦
    tsub_le_tsub_right (EReal.exp_monotone (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (ha hmn))) 1
  exact tendsto_nhds_unique
    (hcont.continuousAt.tendsto.comp (tendsto_atTop_iSup ha))
    (tendsto_atTop_iSup hmono)

private theorem poisson_exp_monotone {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    (hN : Measurable N) {f : ℕ → X → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) (hmono : Monotone f)
    (hformula : ∀ n, ∫⁻ ω, EReal.exp (((∫⁻ x, f n x ∂N ω) : EReal)) ∂P =
      EReal.exp (((∫⁻ x, (EReal.exp (f n x : EReal) - 1) ∂Λ) : EReal))) :
    ∫⁻ ω, EReal.exp (((∫⁻ x, (⨆ n, f n x) ∂N ω) : EReal)) ∂P =
      EReal.exp (((∫⁻ x, (EReal.exp ((⨆ n, f n x : ℝ≥0∞) : EReal) - 1) ∂Λ) : EReal)) := by
  have hlhs_pt (ω : Ω) :
      EReal.exp (((∫⁻ x, (⨆ n, f n x) ∂N ω) : EReal)) =
        ⨆ n, EReal.exp (((∫⁻ x, f n x ∂N ω) : EReal)) := by
    rw [lintegral_iSup hf (fun m n hmn x ↦ hmono hmn x)]
    exact ereal_exp_coe_iSup_nat _ fun m n hmn ↦ lintegral_mono (hmono hmn)
  have hmeas_lhs (n : ℕ) :
      Measurable fun ω ↦ EReal.exp (((∫⁻ x, f n x ∂N ω) : EReal)) :=
    EReal.measurable_exp.comp (continuous_coe_ennreal_ereal.measurable.comp
      ((Measure.measurable_lintegral (hf n)).comp hN))
  have hmono_lhs : Monotone fun n ω ↦ EReal.exp (((∫⁻ x, f n x ∂N ω) : EReal)) :=
    fun m n hmn ω ↦ EReal.exp_monotone
      (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (lintegral_mono (hmono hmn)))
  simp_rw [hlhs_pt]
  rw [lintegral_iSup hmeas_lhs hmono_lhs]
  simp_rw [hformula]
  have hmeas_rhs (n : ℕ) : Measurable fun x ↦ EReal.exp (f n x : EReal) - 1 :=
    (ENNReal.continuous_sub_right 1).measurable.comp
      (EReal.measurable_exp.comp (continuous_coe_ennreal_ereal.measurable.comp (hf n)))
  have hmono_rhs : Monotone fun n x ↦ EReal.exp (f n x : EReal) - 1 :=
    fun m n hmn x ↦ tsub_le_tsub_right
      (EReal.exp_monotone (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hmono hmn x))) 1
  rw [← ereal_exp_coe_iSup_nat _ (fun m n hmn ↦ lintegral_mono (hmono_rhs hmn)),
    ← lintegral_iSup hmeas_rhs hmono_rhs]
  congr 2
  exact lintegral_congr fun x ↦ (ereal_exp_sub_one_iSup_nat (fun n ↦ f n x)
    (fun m n hmn ↦ hmono hmn x)).symm

private theorem poisson_exp_finite {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [IsFiniteMeasure Λ]
    (hp : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, EReal.exp (((∫⁻ x, f x ∂N ω) : EReal)) ∂P =
      EReal.exp (((∫⁻ x, (EReal.exp (f x : EReal) - 1) ∂Λ) : EReal)) := by
  simpa only [SimpleFunc.iSup_eapprox_apply hf] using
    poisson_exp_monotone hp.measurable (fun n ↦ (SimpleFunc.eapprox f n).measurable)
      (SimpleFunc.monotone_eapprox f)
      (fun n ↦ poisson_exp_simple hp (SimpleFunc.eapprox f n))

private theorem poisson_exp_infinite_level {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    (hp : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) {f : X → ℝ≥0∞} (hf : Measurable f)
    {c : ℝ≥0∞} (hc : c ≠ 0) (hΛ : Λ {x | c ≤ f x} = ∞) :
    ∫⁻ ω, EReal.exp (((∫⁻ x, f x ∂N ω) : EReal)) ∂P =
      EReal.exp (((∫⁻ x, (EReal.exp (f x : EReal) - 1) ∂Λ) : EReal)) := by
  let := hp.isProbabilityMeasure
  have hA : MeasurableSet {x | c ≤ f x} := measurableSet_le measurable_const hf
  have hlhs : ∫⁻ ω, EReal.exp (((∫⁻ x, f x ∂N ω) : EReal)) ∂P = ∞ := by
    have hae : (fun ω ↦ EReal.exp (((∫⁻ x, f x ∂N ω) : EReal))) =ᵐ[P] fun _ ↦ ∞ := by
      filter_upwards [hp.ae_eq_top hA hΛ] with ω hω
      have hbound := mul_meas_ge_le_lintegral (μ := N ω) hf c
      simp only [hω, ENNReal.mul_top hc] at hbound
      simp [top_unique hbound]
    rw [lintegral_congr_ae hae]
    simp
  have hc_pos : (0 : EReal) < (c : EReal) :=
    EReal.coe_ennreal_pos.mpr (pos_iff_ne_zero.mpr hc)
  have hexp_gt : 1 < EReal.exp (c : EReal) := EReal.one_lt_exp_iff.mpr hc_pos
  have hbound : (EReal.exp (c : EReal) - 1) * Λ {x | c ≤ f x} ≤
      ∫⁻ x, (EReal.exp (f x : EReal) - 1) ∂Λ := by
    rw [← lintegral_indicator_const hA]
    apply lintegral_mono
    intro x
    by_cases hx : c ≤ f x
    · rw [indicator_of_mem hx]
      exact tsub_le_tsub_right
        (EReal.exp_monotone (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hx)) 1
    · simp [hx]
  rw [hΛ, ENNReal.mul_top (ne_of_gt (tsub_pos_iff_lt.mpr hexp_gt))] at hbound
  simp [hlhs, top_unique hbound]

/-- Positive exponential functional (exponential Campbell theorem) of a Poisson random measure:
for any Poisson random measure `N` with intensity `Λ` and any measurable `f : X → ℝ≥0∞`,
`∫⁻ ω, exp(∫⁻ f d(N ω)) dP = exp(∫⁻ (exp(f) - 1) dΛ)` in `ℝ≥0∞`, valid unconditionally
including when either integral is `∞`. -/
theorem lintegral_exp_lintegral_of_isPoissonRandomMeasure
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    (hp : TauCeti.Probability.IsPoissonRandomMeasure P N Λ)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, EReal.exp (((∫⁻ x, f x ∂N ω) : EReal)) ∂P =
      EReal.exp (((∫⁻ x, (EReal.exp (f x : EReal) - 1) ∂Λ) : EReal)) := by
  classical
  let A (n : ℕ) : Set X := {x | (n + 1 : ℝ≥0∞)⁻¹ ≤ f x}
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_le measurable_const hf
  by_cases hfin : ∀ n, Λ (A n) < ∞
  swap
  · obtain ⟨n, hn⟩ := not_forall.mp hfin
    exact poisson_exp_infinite_level hp hf (by simp) (top_unique (not_lt.mp hn))
  let g (n : ℕ) : X → ℝ≥0∞ := (A n).indicator f
  have hg (n : ℕ) : Measurable (g n) := hf.indicator (hA n)
  rw [← ENNReal.iSup_indicator_inv_natCast_add_one_le f]
  apply poisson_exp_monotone hp.measurable hg
    (ENNReal.monotone_indicator_inv_natCast_add_one_le f)
  intro n
  let : IsFiniteMeasure (Λ.restrict (A n)) := isFiniteMeasure_restrict.mpr (hfin n).ne
  have hn := poisson_exp_finite (hp.restrict (hA n)) hf
  have hlhs (ω : Ω) : ∫⁻ x, g n x ∂N ω = ∫⁻ x, f x ∂(N ω).restrict (A n) :=
    lintegral_indicator (hA n) f
  have hrhs : ∫⁻ x, (EReal.exp (g n x : EReal) - 1) ∂Λ =
      ∫⁻ x, (EReal.exp (f x : EReal) - 1) ∂Λ.restrict (A n) := by
    rw [← lintegral_indicator (hA n)]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ A n <;> simp [g, hx]
  simp_rw [hlhs]
  rw [hrhs]
  exact hn

end PositiveExponentialFunctional

/-! ### Probability, upper, and reciprocal generating functionals on `PointConfig S` -/

section GeneratingFunctionals

variable {S : Type*} [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]
variable (z : ℝ≥0) (ν : Measure S) [IsLocallyFiniteMeasure ν] [NullSingletonClass ν]

/-- Probability generating functional (PGFL) of `poissonConfigMeasure z ν` for measurable
tests `u : S → ℝ≥0∞` satisfying `u ≤ 1`. -/
theorem lintegral_tprodPts_poissonConfigMeasure_of_le_one
    {u : S → ℝ≥0∞} (hu : Measurable u) (hle : ∀ x, u x ≤ 1) :
    ∫⁻ ω, ω.tprodPts u ∂poissonConfigMeasure z ν =
      (ENNReal.expNeg ((z : ℝ≥0∞) * ∫⁻ x, (1 - u x) ∂ν) : ℝ≥0∞) := by
  let f : S → ℝ≥0∞ := fun x ↦ (-ENNReal.log (u x)).toENNReal
  have hf : Measurable f := measurable_neg_log_toENNReal hu
  have huf (x : S) : (ENNReal.expNeg (f x) : ℝ≥0∞) = u x :=
    coe_expNeg_neg_log_toENNReal_of_le_one (hle x)
  have hlhs : ∫⁻ ω, ω.tprodPts u ∂poissonConfigMeasure z ν =
      (poissonConfigMeasure z ν).laplaceFunctional PointConfig.toMeasure f := by
    rw [Measure.laplaceFunctional_def]
    exact lintegral_congr fun ω ↦ ω.tprodPts_eq_expNeg_lintegral_of_le_one hu hle
  rw [hlhs, (isPoissonRandomMeasure_toMeasure_poissonConfigMeasure z ν).laplaceFunctional_eq_expNeg
    hf]
  simp_rw [huf]
  rw [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]

/-- Upper (positive) generating functional of `poissonConfigMeasure z ν` for measurable
tests `g : S → ℝ≥0∞` satisfying `1 ≤ g`. -/
theorem lintegral_tprodPts_poissonConfigMeasure_of_one_le
    {g : S → ℝ≥0∞} (hg : Measurable g) (hge : ∀ x, 1 ≤ g x) :
    ∫⁻ ω, ω.tprodPts g ∂poissonConfigMeasure z ν =
      EReal.exp ((((z : ℝ≥0∞) * ∫⁻ x, (g x - 1) ∂ν : ℝ≥0∞) : EReal)) := by
  let f : S → ℝ≥0∞ := fun x ↦ (ENNReal.log (g x)).toENNReal
  have hf : Measurable f := measurable_log_toENNReal hg
  have hgf (x : S) : EReal.exp (f x : EReal) = g x :=
    ereal_exp_log_toENNReal_of_one_le (hge x)
  have hlhs : ∫⁻ ω, ω.tprodPts g ∂poissonConfigMeasure z ν =
      ∫⁻ ω, EReal.exp (((∫⁻ x, f x ∂ω.toMeasure) : EReal)) ∂poissonConfigMeasure z ν :=
    lintegral_congr fun ω ↦ ω.tprodPts_eq_exp_lintegral_of_one_le hg hge
  rw [hlhs, lintegral_exp_lintegral_of_isPoissonRandomMeasure
    (isPoissonRandomMeasure_toMeasure_poissonConfigMeasure z ν) hf]
  simp_rw [hgf]
  rw [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]

/-- Reciprocal probability generating functional of `poissonConfigMeasure z ν` for measurable
tests `u : S → ℝ≥0∞` satisfying `u ≤ 1`. -/
theorem lintegral_inv_tprodPts_poissonConfigMeasure_of_le_one
    {u : S → ℝ≥0∞} (hu : Measurable u) (hle : ∀ x, u x ≤ 1) :
    ∫⁻ ω, (ω.tprodPts u)⁻¹ ∂poissonConfigMeasure z ν =
      EReal.exp ((((z : ℝ≥0∞) * ∫⁻ x, ((u x)⁻¹ - 1) ∂ν : ℝ≥0∞) : EReal)) := by
  have heq : (fun ω : PointConfig S ↦ (ω.tprodPts u)⁻¹) =
      PointConfig.tprodPts (fun x ↦ (u x)⁻¹) :=
    funext fun ω ↦ (ω.tprodPts_inv_of_le_one hle).symm
  rw [heq]
  exact lintegral_tprodPts_poissonConfigMeasure_of_one_le z ν hu.inv
    fun x ↦ ENNReal.one_le_inv.mpr (hle x)

/-- Integer-power reciprocal probability generating functional of `poissonConfigMeasure z ν` for
measurable tests `u : S → ℝ≥0∞` satisfying `u ≤ 1` and any exponent `p : ℕ`. -/
theorem lintegral_inv_tprodPts_pow_poissonConfigMeasure_of_le_one
    {u : S → ℝ≥0∞} (hu : Measurable u) (hle : ∀ x, u x ≤ 1) (p : ℕ) :
    ∫⁻ ω, (ω.tprodPts u)⁻¹ ^ p ∂poissonConfigMeasure z ν =
      EReal.exp ((((z : ℝ≥0∞) * ∫⁻ x, ((u x)⁻¹ ^ p - 1) ∂ν : ℝ≥0∞) : EReal)) := by
  have heq : (fun ω : PointConfig S ↦ (ω.tprodPts u)⁻¹ ^ p) =
      fun ω ↦ (ω.tprodPts (fun x ↦ u x ^ p))⁻¹ := by
    funext ω
    rw [ω.tprodPts_pow_of_le_one hle p, ENNReal.inv_pow]
  rw [heq, lintegral_inv_tprodPts_poissonConfigMeasure_of_le_one z ν (hu.pow_const p)
    (fun x ↦ pow_le_one₀ zero_le (hle x))]
  simp_rw [← ENNReal.inv_pow]

/-- For positive intensity `0 < z`, the reciprocal generating functional is `∞` if and only if
`∫⁻ x, ((u x)⁻¹ - 1) ∂ν = ∞`. -/
theorem lintegral_inv_tprodPts_poissonConfigMeasure_eq_top_iff_of_le_one
    {z : ℝ≥0} (hz : 0 < z) {u : S → ℝ≥0∞} (hu : Measurable u) (hle : ∀ x, u x ≤ 1) :
    ∫⁻ ω, (ω.tprodPts u)⁻¹ ∂poissonConfigMeasure z ν = ∞ ↔
      ∫⁻ x, ((u x)⁻¹ - 1) ∂ν = ∞ := by
  rw [lintegral_inv_tprodPts_poissonConfigMeasure_of_le_one z ν hu hle,
    EReal.exp_eq_top_iff, EReal.coe_ennreal_eq_top_iff, ENNReal.mul_eq_top]
  have hz0 : (z : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hz.ne'
  simp [hz0]

/-- Divergence of the reciprocal generating functional when `0 < z` and
`∫⁻ x, ((u x)⁻¹ - 1) ∂ν = ∞`. -/
theorem lintegral_inv_tprodPts_poissonConfigMeasure_eq_top_of_le_one
    {z : ℝ≥0} (hz : 0 < z) {u : S → ℝ≥0∞} (hu : Measurable u) (hle : ∀ x, u x ≤ 1)
    (hdiv : ∫⁻ x, ((u x)⁻¹ - 1) ∂ν = ∞) :
    ∫⁻ ω, (ω.tprodPts u)⁻¹ ∂poissonConfigMeasure z ν = ∞ :=
  (lintegral_inv_tprodPts_poissonConfigMeasure_eq_top_iff_of_le_one ν hz hu hle).mpr hdiv

/-! ### Real-valued Bochner specializations -/

omit [NullSingletonClass ν] in
/-- For a measurable test `u : S → ℝ` with `0 ≤ u ≤ 1`, the real-valued product functional
`(ω.tprodPts (ENNReal.ofReal ∘ u)).toReal` is integrable under `poissonConfigMeasure z ν`. -/
theorem integrable_tprodPts_poissonConfigMeasure
    {u : S → ℝ} (hu : Measurable u) (hle : ∀ x, u x ≤ 1) :
    Integrable (fun ω ↦ (ω.tprodPts (fun x ↦ ENNReal.ofReal (u x))).toReal)
      (poissonConfigMeasure z ν) := by
  have hle' (x : S) : ENNReal.ofReal (u x) ≤ 1 := ENNReal.ofReal_le_one.mpr (hle x)
  have hm : Measurable (PointConfig.tprodPts (fun x ↦ ENNReal.ofReal (u x))) :=
    measurable_tprodPts_of_le_one hu.ennreal_ofReal hle'
  refine Integrable.mono' (integrable_const (1 : ℝ)) hm.ennreal_toReal.aestronglyMeasurable ?_
  filter_upwards [] with ω
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have hω : ω.tprodPts (fun x ↦ ENNReal.ofReal (u x)) ≤ 1 := by
    simpa using ω.tprodPts_mono_of_le_one (v := 1) (fun x _ ↦ hle' x) (fun _ ↦ le_rfl)
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hω)

/-- Real-valued Bochner PGFL of `poissonConfigMeasure z ν` for measurable `u : S → ℝ` satisfying
`0 ≤ u ≤ 1` and `Integrable (fun x ↦ 1 - u x) ν`. -/
theorem integral_tprodPts_poissonConfigMeasure
    {u : S → ℝ} (hu : Measurable u) (hnonneg : ∀ x, 0 ≤ u x) (hle : ∀ x, u x ≤ 1)
    (hint : Integrable (fun x ↦ 1 - u x) ν) :
    ∫ ω, (ω.tprodPts (fun x ↦ ENNReal.ofReal (u x))).toReal ∂poissonConfigMeasure z ν =
      Real.exp (-(z : ℝ) * ∫ x, (1 - u x) ∂ν) := by
  have hle' (x : S) : ENNReal.ofReal (u x) ≤ 1 := ENNReal.ofReal_le_one.mpr (hle x)
  have hm : Measurable (PointConfig.tprodPts (fun x ↦ ENNReal.ofReal (u x))) :=
    measurable_tprodPts_of_le_one hu.ennreal_ofReal hle'
  have hlt_top : ∀ᵐ ω ∂poissonConfigMeasure z ν,
      ω.tprodPts (fun x ↦ ENNReal.ofReal (u x)) < ∞ := by
    filter_upwards [] with ω
    exact (ω.tprodPts_mono_of_le_one (v := 1) (fun x _ ↦ hle' x) (fun _ ↦ le_rfl)).trans_lt
      (by simp)
  rw [integral_toReal hm.aemeasurable hlt_top,
    lintegral_tprodPts_poissonConfigMeasure_of_le_one z ν hu.ennreal_ofReal hle']
  have hsub (x : S) : (1 : ℝ≥0∞) - ENNReal.ofReal (u x) = ENNReal.ofReal (1 - u x) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub _ (hnonneg x)]
  simp_rw [hsub]
  have h1u : ∀ x, 0 ≤ 1 - u x := fun x ↦ sub_nonneg.mpr (hle x)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall h1u),
    ENNReal.coe_toReal, ← (ENNReal.ofReal_coe_nnreal (p := z)), ← ENNReal.ofReal_mul z.coe_nonneg]
  have hint_nn : 0 ≤ (z : ℝ) * ∫ x, (1 - u x) ∂ν :=
    mul_nonneg z.coe_nonneg (integral_nonneg h1u)
  rw [ENNReal.ofReal, ENNReal.expNeg_coe, Real.coe_toNNReal _ (Real.exp_nonneg _),
    Real.coe_toNNReal _ hint_nn, neg_mul]

private theorem lintegral_inv_tprodPts_ofReal_eq
    {u : S → ℝ} (hu : Measurable u) (hpos : ∀ x, 0 < u x) (hle : ∀ x, u x ≤ 1)
    (hint : Integrable (fun x ↦ (u x)⁻¹ - 1) ν) :
    ∫⁻ ω, (ω.tprodPts (fun x ↦ ENNReal.ofReal (u x)))⁻¹ ∂poissonConfigMeasure z ν =
      ENNReal.ofReal (Real.exp ((z : ℝ) * ∫ x, ((u x)⁻¹ - 1) ∂ν)) := by
  have hle' (x : S) : ENNReal.ofReal (u x) ≤ 1 := ENNReal.ofReal_le_one.mpr (hle x)
  rw [lintegral_inv_tprodPts_poissonConfigMeasure_of_le_one z ν hu.ennreal_ofReal hle']
  have hsub (x : S) : (ENNReal.ofReal (u x))⁻¹ - 1 = ENNReal.ofReal ((u x)⁻¹ - 1) := by
    rw [← ENNReal.ofReal_inv_of_pos (hpos x), ← ENNReal.ofReal_one,
      ENNReal.ofReal_sub _ zero_le_one]
  simp_rw [hsub]
  have hinv_nn : ∀ x, 0 ≤ (u x)⁻¹ - 1 :=
    fun x ↦ sub_nonneg.mpr ((one_le_inv₀ (hpos x)).mpr (hle x))
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hinv_nn),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul z.coe_nonneg]
  have hprod_nn : 0 ≤ (z : ℝ) * ∫ x, ((u x)⁻¹ - 1) ∂ν :=
    mul_nonneg z.coe_nonneg (integral_nonneg hinv_nn)
  have hcoe : ((ENNReal.ofReal ((z : ℝ) * ∫ x, ((u x)⁻¹ - 1) ∂ν) : ℝ≥0∞) : EReal) =
      (((z : ℝ) * ∫ x, ((u x)⁻¹ - 1) ∂ν : ℝ) : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hprod_nn]
  rw [hcoe, EReal.exp_coe]

/-- When `u : S → ℝ` is measurable with `0 < u ≤ 1` and `(u ·)⁻¹ - 1` is `ν`-integrable,
`ω.tprodPts (ENNReal.ofReal ∘ u)` is almost surely nonzero under `poissonConfigMeasure z ν`. -/
theorem ae_tprodPts_ofReal_ne_zero_poissonConfigMeasure
    {u : S → ℝ} (hu : Measurable u) (hpos : ∀ x, 0 < u x) (hle : ∀ x, u x ≤ 1)
    (hint : Integrable (fun x ↦ (u x)⁻¹ - 1) ν) :
    ∀ᵐ ω ∂poissonConfigMeasure z ν,
      ω.tprodPts (fun x ↦ ENNReal.ofReal (u x)) ≠ 0 := by
  have hle' (x : S) : ENNReal.ofReal (u x) ≤ 1 := ENNReal.ofReal_le_one.mpr (hle x)
  have hm : Measurable fun ω : PointConfig S ↦
      (ω.tprodPts (fun x ↦ ENNReal.ofReal (u x)))⁻¹ :=
    (measurable_tprodPts_of_le_one hu.ennreal_ofReal hle').inv
  have hne : ∫⁻ ω, (ω.tprodPts (fun x ↦ ENNReal.ofReal (u x)))⁻¹ ∂poissonConfigMeasure z ν ≠ ∞ := by
    rw [lintegral_inv_tprodPts_ofReal_eq z ν hu hpos hle hint]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top hm hne] with ω hω
  exact ENNReal.inv_lt_top.mp hω |>.ne'

/-- When `u : S → ℝ` is measurable with `0 < u ≤ 1` and `(u ·)⁻¹ - 1` is `ν`-integrable,
`((ω.tprodPts (ENNReal.ofReal ∘ u))⁻¹).toReal` is integrable under `poissonConfigMeasure z ν`. -/
theorem integrable_inv_tprodPts_poissonConfigMeasure
    {u : S → ℝ} (hu : Measurable u) (hpos : ∀ x, 0 < u x) (hle : ∀ x, u x ≤ 1)
    (hint : Integrable (fun x ↦ (u x)⁻¹ - 1) ν) :
    Integrable (fun ω ↦ ((ω.tprodPts (fun x ↦ ENNReal.ofReal (u x)))⁻¹).toReal)
      (poissonConfigMeasure z ν) := by
  have hle' (x : S) : ENNReal.ofReal (u x) ≤ 1 := ENNReal.ofReal_le_one.mpr (hle x)
  have hm : Measurable fun ω : PointConfig S ↦
      (ω.tprodPts (fun x ↦ ENNReal.ofReal (u x)))⁻¹ :=
    (measurable_tprodPts_of_le_one hu.ennreal_ofReal hle').inv
  have hne : ∫⁻ ω, (ω.tprodPts (fun x ↦ ENNReal.ofReal (u x)))⁻¹ ∂poissonConfigMeasure z ν ≠ ∞ := by
    rw [lintegral_inv_tprodPts_ofReal_eq z ν hu hpos hle hint]
    exact ENNReal.ofReal_ne_top
  exact integrable_toReal_of_lintegral_ne_top hm.aemeasurable hne

/-- Real-valued Bochner reciprocal generating functional of `poissonConfigMeasure z ν`:
when `u : S → ℝ` is measurable with `0 < u ≤ 1` and `(u ·)⁻¹ - 1` is `ν`-integrable,
`∫ ω, ((ω.tprodPts (ENNReal.ofReal ∘ u))⁻¹).toReal dπ^z_ν = exp(z ∫ (u(x)⁻¹ - 1) dν)`. -/
theorem integral_inv_tprodPts_poissonConfigMeasure
    {u : S → ℝ} (hu : Measurable u) (hpos : ∀ x, 0 < u x) (hle : ∀ x, u x ≤ 1)
    (hint : Integrable (fun x ↦ (u x)⁻¹ - 1) ν) :
    ∫ ω, ((ω.tprodPts (fun x ↦ ENNReal.ofReal (u x)))⁻¹).toReal ∂poissonConfigMeasure z ν =
      Real.exp ((z : ℝ) * ∫ x, ((u x)⁻¹ - 1) ∂ν) := by
  have hle' (x : S) : ENNReal.ofReal (u x) ≤ 1 := ENNReal.ofReal_le_one.mpr (hle x)
  have hm : Measurable fun ω : PointConfig S ↦
      (ω.tprodPts (fun x ↦ ENNReal.ofReal (u x)))⁻¹ :=
    (measurable_tprodPts_of_le_one hu.ennreal_ofReal hle').inv
  have hlin := lintegral_inv_tprodPts_ofReal_eq z ν hu hpos hle hint
  have hne : ∫⁻ ω, (ω.tprodPts (fun x ↦ ENNReal.ofReal (u x)))⁻¹ ∂poissonConfigMeasure z ν ≠ ∞ :=
    hlin ▸ ENNReal.ofReal_ne_top
  rw [integral_toReal hm.aemeasurable (ae_lt_top hm hne), hlin,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)]

end GeneratingFunctionals

/-! ### Explicit evaluations and divergence witness on `(ℝ, volume)` -/

section RealWitnesses

/-- On `(ℝ, volume)`, the test equal to `2⁻¹` on `[0, 1]` and `1` elsewhere has PGFL
`ENNReal.expNeg ((z : ℝ≥0∞) / 2)`. -/
theorem lintegral_tprodPts_Icc_half_poissonConfigMeasure_real (z : ℝ≥0) :
    ∫⁻ ω, ω.tprodPts (fun x : ℝ ↦ if x ∈ Icc (0 : ℝ) 1 then (2⁻¹ : ℝ≥0∞) else 1)
        ∂poissonConfigMeasure z (volume : Measure ℝ) =
      (ENNReal.expNeg ((z : ℝ≥0∞) / 2) : ℝ≥0∞) := by
  have hu : Measurable fun x : ℝ ↦ if x ∈ Icc (0 : ℝ) 1 then (2⁻¹ : ℝ≥0∞) else 1 :=
    Measurable.ite measurableSet_Icc measurable_const measurable_const
  have hle (x : ℝ) : (if x ∈ Icc (0 : ℝ) 1 then (2⁻¹ : ℝ≥0∞) else 1) ≤ 1 := by
    split_ifs
    · norm_num
    · exact le_rfl
  rw [lintegral_tprodPts_poissonConfigMeasure_of_le_one z (volume : Measure ℝ) hu hle]
  have hsub : (fun x : ℝ ↦ 1 - (if x ∈ Icc (0 : ℝ) 1 then (2⁻¹ : ℝ≥0∞) else 1)) =
      (Icc (0 : ℝ) 1).indicator (fun _ ↦ (2⁻¹ : ℝ≥0∞)) := by
    funext x
    by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [hx]
  rw [hsub, lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
  congr 2
  simp [div_eq_mul_inv]

/-- On `(ℝ, volume)`, the real test equal to `1 / 2` on `[0, 1]` and `1` elsewhere satisfies all
hypotheses of the Bochner reciprocal PGFL and evaluates to `Real.exp z`. -/
theorem integral_inv_tprodPts_Icc_half_poissonConfigMeasure_real (z : ℝ≥0) :
    ∫ ω, ((ω.tprodPts (fun x : ℝ ↦
        ENNReal.ofReal (if x ∈ Icc (0 : ℝ) 1 then (1 / 2 : ℝ) else 1)))⁻¹).toReal
        ∂poissonConfigMeasure z (volume : Measure ℝ) =
      Real.exp z := by
  let u : ℝ → ℝ := fun x ↦ if x ∈ Icc (0 : ℝ) 1 then (1 / 2 : ℝ) else 1
  have hu : Measurable u := Measurable.ite measurableSet_Icc measurable_const measurable_const
  have hpos (x : ℝ) : 0 < u x := by
    dsimp [u]; split_ifs <;> norm_num
  have hle (x : ℝ) : u x ≤ 1 := by
    dsimp [u]; split_ifs <;> norm_num
  have hsub : (fun x : ℝ ↦ (u x)⁻¹ - 1) = (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) := by
    funext x
    dsimp [u]
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · simp [hx]; norm_num
    · simp [hx]
  have hint : Integrable (fun x : ℝ ↦ (u x)⁻¹ - 1) (volume : Measure ℝ) := by
    rw [hsub, integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (hC := by simp)
  rw [integral_inv_tprodPts_poissonConfigMeasure z (volume : Measure ℝ) hu hpos hle hint,
    hsub, integral_indicator_const _ measurableSet_Icc]
  simp [Real.volume_real_Icc_of_le zero_le_one]

/-- On `(ℝ, volume)` with `0 < z`, the strictly positive test `u(x) = x` on `(0, 1]` and `1`
elsewhere has divergent reciprocal generating functional `∞`. -/
theorem lintegral_inv_tprodPts_Ioc_id_poissonConfigMeasure_real_eq_top
    {z : ℝ≥0} (hz : 0 < z) :
    ∫⁻ ω, (ω.tprodPts (fun x : ℝ ↦
        if x ∈ Ioc (0 : ℝ) 1 then ENNReal.ofReal x else 1))⁻¹
        ∂poissonConfigMeasure z (volume : Measure ℝ) = ∞ := by
  let u : ℝ → ℝ≥0∞ := fun x ↦ if x ∈ Ioc (0 : ℝ) 1 then ENNReal.ofReal x else 1
  have hu : Measurable u :=
    Measurable.ite measurableSet_Ioc ENNReal.measurable_ofReal measurable_const
  have hle (x : ℝ) : u x ≤ 1 := by
    dsimp [u]
    split_ifs with hx
    · exact ENNReal.ofReal_le_one.mpr hx.2
    · exact le_rfl
  refine lintegral_inv_tprodPts_poissonConfigMeasure_eq_top_of_le_one
    (volume : Measure ℝ) hz hu hle (top_unique ?_)
  let J (n : ℕ) : Set ℝ := Ioc ((2 : ℝ)⁻¹ ^ (n + 2)) ((2 : ℝ)⁻¹ ^ (n + 1))
  have hJm (n : ℕ) : MeasurableSet (J n) := measurableSet_Ioc
  have hdisj : Pairwise (Disjoint on J) := by
    intro m n hmn
    wlog hlt : m < n generalizing m n
    · exact (this hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
    refine Set.disjoint_left.mpr fun x hxm hxn ↦ ?_
    have hpow : ((2 : ℝ)⁻¹) ^ (n + 1) ≤ ((2 : ℝ)⁻¹) ^ (m + 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith [hxm.1, hxn.2]
  have hterm (n : ℕ) :
      (4⁻¹ : ℝ≥0∞) ≤ ∫⁻ x in J n, ((u x)⁻¹ - 1) ∂(volume : Measure ℝ) := by
    have hvol : (volume : Measure ℝ) (J n) = (2⁻¹ : ℝ≥0∞) ^ (n + 2) := by
      rw [Real.volume_Ioc]
      have hdiff : ((2 : ℝ)⁻¹) ^ (n + 1) - ((2 : ℝ)⁻¹) ^ (n + 2) = ((2 : ℝ)⁻¹) ^ (n + 2) := by
        ring
      rw [hdiff, ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    have hpt : ∀ x ∈ J n, (2 : ℝ≥0∞) ^ n ≤ (u x)⁻¹ - 1 := by
      intro x hx
      have hx0 : 0 < x := lt_trans (by positivity) hx.1
      have hx1 : x ≤ 1 := hx.2.trans (pow_le_one₀ (by norm_num) (by norm_num))
      have hux : u x = ENNReal.ofReal x := ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx0, hx1⟩ h
      rw [hux, ← ENNReal.ofReal_inv_of_pos hx0, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub x⁻¹ zero_le_one]
      have hxinv : (2 : ℝ) ^ (n + 1) ≤ x⁻¹ := by
        have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
        rw [← inv_inv ((2 : ℝ) ^ (n + 1)), inv_le_inv₀ (inv_pos.mpr hpos2) hx0, ← inv_pow]
        exact hx.2
      have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have hge : (2 : ℝ) ^ n ≤ x⁻¹ - 1 := by
        have h2n : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n + (2 : ℝ) ^ n := by ring
        linarith
      calc
        (2 : ℝ≥0∞) ^ n = ENNReal.ofReal ((2 : ℝ) ^ n) := by
          rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
        _ ≤ ENNReal.ofReal (x⁻¹ - 1) := ENNReal.ofReal_le_ofReal hge
    calc
      (4⁻¹ : ℝ≥0∞) = (2 : ℝ≥0∞) ^ n * (2⁻¹ : ℝ≥0∞) ^ (n + 2) := by
        rw [pow_add, ← mul_assoc, ← mul_pow,
          ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul, sq,
          ← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
        norm_num
      _ = (2 : ℝ≥0∞) ^ n * (volume : Measure ℝ) (J n) := by rw [hvol]
      _ = ∫⁻ _ in J n, (2 : ℝ≥0∞) ^ n ∂(volume : Measure ℝ) :=
        (setLIntegral_const (J n) ((2 : ℝ≥0∞) ^ n)).symm
      _ ≤ ∫⁻ x in J n, ((u x)⁻¹ - 1) ∂(volume : Measure ℝ) :=
        setLIntegral_mono' (hJm n) hpt
  calc
    ∞ = ∑' _ : ℕ, (4⁻¹ : ℝ≥0∞) :=
      (ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)).symm
    _ ≤ ∑' n : ℕ, ∫⁻ x in J n, ((u x)⁻¹ - 1) ∂(volume : Measure ℝ) :=
      tsum_le_tsum hterm
    _ = ∫⁻ x in ⋃ n : ℕ, J n, ((u x)⁻¹ - 1) ∂(volume : Measure ℝ) :=
      (lintegral_iUnion hJm hdisj _).symm
    _ ≤ ∫⁻ x, ((u x)⁻¹ - 1) ∂(volume : Measure ℝ) :=
      setLIntegral_le_lintegral _ _

end RealWitnesses

end ProbabilityTheory
