module

public import PaperLib.MeasureTheory.Measure.FinitelyAdditive.Charge
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.MeasureTheory.Measure.AddContent
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.VectorMeasure.Defs
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TauCeti.MeasureTheory.SetAlgebra

import PaperLib.MeasureTheory.Measure.FinitelyAdditive.Integral
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.MeasureTheory.Measure.AddContent.Basic

/-!
# Bounded Finitely Additive Signed Measures (`ba(X, Σ)`)

Develops the Banach-lattice theory of bounded finitely additive signed measures (`ba(X, Σ)`) on a
measurable space `(X, Σ)` via `PaperLib.MeasureTheory.BoundedAddContent X`, factored onto the
canonical `PaperLib.MeasureTheory.BoundedCharge X` via the linear isometric isomorphism
`PaperLib.MeasureTheory.BoundedAddContent.equivBoundedCharge`.

## Main declarations

- **Core type, constructors, and canonical bridge**: `PaperLib.MeasureTheory.BoundedAddContent`,
  `PaperLib.MeasureTheory.BoundedAddContent.ext`,
  `PaperLib.MeasureTheory.BoundedAddContent.ofUnion`,
  `PaperLib.MeasureTheory.BoundedAddContent.ofMeasurable`,
  `PaperLib.MeasureTheory.BoundedAddContent.toBoundedCharge`,
  `PaperLib.MeasureTheory.BoundedAddContent.ofBoundedCharge`,
  `PaperLib.MeasureTheory.BoundedAddContent.equivBoundedCharge`.
- **Algebraic and ordered-module structure**:
  `PaperLib.MeasureTheory.BoundedAddContent.instAddCommGroup`,
  `PaperLib.MeasureTheory.BoundedAddContent.instModule`,
  `PaperLib.MeasureTheory.BoundedAddContent.instPartialOrder`,
  `PaperLib.MeasureTheory.BoundedAddContent.instIsOrderedAddMonoid`,
  `PaperLib.MeasureTheory.BoundedAddContent.instIsOrderedModule`.
- **Jordan decomposition**: `PaperLib.MeasureTheory.BoundedAddContent.posPart`,
  `PaperLib.MeasureTheory.BoundedAddContent.negPart`,
  `PaperLib.MeasureTheory.BoundedAddContent.totalVar`,
  `PaperLib.MeasureTheory.BoundedAddContent.posPart_sub_negPart`,
  `PaperLib.MeasureTheory.BoundedAddContent.posPart_add_negPart`,
  `PaperLib.MeasureTheory.BoundedAddContent.posPart_eq_self_of_nonneg`,
  `PaperLib.MeasureTheory.BoundedAddContent.negPart_eq_zero_of_nonneg`,
  `PaperLib.MeasureTheory.BoundedAddContent.totalVar_eq_self_of_nonneg`.
- **Total-variation Banach-space structure**:
  `PaperLib.MeasureTheory.BoundedAddContent.instNormedAddCommGroup`,
  `PaperLib.MeasureTheory.BoundedAddContent.instNormedSpace`,
  `PaperLib.MeasureTheory.BoundedAddContent.instCompleteSpace`,
  `PaperLib.MeasureTheory.BoundedAddContent.norm_def`,
  `PaperLib.MeasureTheory.BoundedAddContent.norm_eq_univ_of_nonneg`,
  `PaperLib.MeasureTheory.BoundedAddContent.abs_apply_le_norm`,
  `PaperLib.MeasureTheory.BoundedAddContent.norm_le_two_mul_iSup`.
- **Bochner–Phillips vector lattice**:
  `PaperLib.MeasureTheory.BoundedAddContent.instLattice`,
  `PaperLib.MeasureTheory.BoundedAddContent.instHasSolidNorm`,
  `PaperLib.MeasureTheory.BoundedAddContent.inf_eq_neg_sup_neg`,
  `PaperLib.MeasureTheory.BoundedAddContent.inf_add_sup`,
  `PaperLib.MeasureTheory.BoundedAddContent.posPart_inf_negPart`,
  `PaperLib.MeasureTheory.BoundedAddContent.inf_apply_of_nonneg`,
  `PaperLib.MeasureTheory.BoundedAddContent.inf_eq_zero_iff_of_nonneg`.
- **Countably additive and purely finitely additive measures**:
  `PaperLib.MeasureTheory.BoundedAddContent.IsCountablyAdditive`,
  `PaperLib.MeasureTheory.BoundedAddContent.isCountablyAdditive_iff_tendsto_empty`,
  `PaperLib.MeasureTheory.BoundedAddContent.isCountablyAdditive_of_le_of_nonneg`,
  `PaperLib.MeasureTheory.BoundedAddContent.isCountablyAdditive_iff_exists_signedMeasure`,
  `PaperLib.MeasureTheory.BoundedAddContent.ofMeasure`,
  `PaperLib.MeasureTheory.BoundedAddContent.isCountablyAdditive_ofMeasure`,
  `PaperLib.MeasureTheory.BoundedAddContent.caSubmodule`,
  `PaperLib.MeasureTheory.BoundedAddContent.IsPurelyFinitelyAdditive`,
  `PaperLib.MeasureTheory.BoundedAddContent.isPurelyFinitelyAdditive_iff_of_nonneg`,
  `PaperLib.MeasureTheory.BoundedAddContent.isPurelyFinitelyAdditive_iff_totalVar`,
  `PaperLib.MeasureTheory.BoundedAddContent.isPurelyFinitelyAdditive_of_le_of_nonneg`,
  `PaperLib.MeasureTheory.BoundedAddContent.probSimplex`,
  `PaperLib.MeasureTheory.BoundedAddContent.caProbSimplex`,
  `PaperLib.MeasureTheory.BoundedAddContent.pfaProbSimplex`,
  `PaperLib.MeasureTheory.BoundedAddContent.ultrafilterCharge`.
- **Subset restriction and extension**:
  `PaperLib.MeasureTheory.BoundedAddContent.restrictSet`,
  `PaperLib.MeasureTheory.BoundedAddContent.restrictSubtype`,
  `PaperLib.MeasureTheory.BoundedAddContent.extendSubtype`.

## References

- K. P. S. Bhaskara Rao and M. Bhaskara Rao, *Theory of Charges*, Academic Press, 1983,
  `doi:10.1016/s0079-8169(09)x6004-6`.
- N. Dunford and J. T. Schwartz, *Linear Operators. Part I*, John Wiley & Sons, 1988,
  ISBN `0-471-60848-3`.
- K. Yosida and E. Hewitt, *Finitely additive measures*, Trans. Amer. Math. Soc. **72** (1952),
  46–66, `doi:10.1090/s0002-9947-1952-0045194-x`.
- C. D. Aliprantis and K. C. Border, *Infinite Dimensional Analysis*, Springer, 2006,
  `doi:10.1007/3-540-29587-9`.
* Alexander I. Zhdanok, *General Markov Chains: Cycles of Finitely Additive Measures and
  Classical Cycles of States*, arXiv:2012.04547 (2020) (CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal Function

namespace PaperLib.MeasureTheory

/-- A bounded finitely additive signed measure (`ba(X, Σ)`) on a measurable space `(X, Σ)`,
represented as a real-valued `AddContent` on `{s : Set X | MeasurableSet s}` that is uniformly
bounded on measurable sets and vanishes on non-measurable sets. -/
structure BoundedAddContent (X : Type*) [MeasurableSpace X] extends
    AddContent ℝ {s : Set X | MeasurableSet s} where
  /-- Uniform bound on measurable sets. -/
  bounded' : ∃ C : ℝ, ∀ s, MeasurableSet s → |toFun s| ≤ C
  /-- Convention that non-measurable sets are assigned value `0`. -/
  not_measurable' : ∀ s, ¬ MeasurableSet s → toFun s = 0

namespace BoundedAddContent

section Core

variable {X : Type*} [MeasurableSpace X]

instance instFunLike : FunLike (BoundedAddContent X) (Set X) ℝ where
  coe μ s := μ.toFun s
  coe_injective μ ν h := by
    cases μ with
    | mk toAdd₁ b₁ nm₁ =>
      cases ν with
      | mk toAdd₂ b₂ nm₂ =>
        congr
        exact DFunLike.coe_injective h

@[simp, grind =]
theorem empty (μ : BoundedAddContent X) : μ ∅ = 0 := μ.empty'

@[simp, grind =]
theorem not_measurable (μ : BoundedAddContent X) {s : Set X} (hs : ¬ MeasurableSet s) :
    μ s = 0 :=
  μ.not_measurable' s hs

/-- Two bounded additive contents are equal if and only if they agree on all measurable sets. -/
@[ext]
theorem ext {μ ν : BoundedAddContent X} (h : ∀ s, MeasurableSet s → μ s = ν s) :
    μ = ν := by
  apply DFunLike.ext
  intro s
  by_cases hs : MeasurableSet s
  · exact h s hs
  · rw [μ.not_measurable hs, ν.not_measurable hs]

/-- Construct a `BoundedAddContent X` from a real-valued set function vanishing at `∅` and on
non-measurable sets, additive on disjoint measurable pairs, and bounded on measurable sets. -/
@[expose] def ofUnion (f : Set X → ℝ) (h_empty : f ∅ = 0)
    (h_union : ∀ s t, MeasurableSet s → MeasurableSet t → Disjoint s t → f (s ∪ t) = f s + f t)
    (h_bdd : ∃ C : ℝ, ∀ s, MeasurableSet s → |f s| ≤ C)
    (h_not_meas : ∀ s, ¬ MeasurableSet s → f s = 0) : BoundedAddContent X where
  toAddContent := isSetRing_measurableSet.addContent_of_union f h_empty
    (fun hs ht hdisj ↦ h_union _ _ hs ht hdisj)
  bounded' := h_bdd
  not_measurable' := h_not_meas

@[simp, grind =]
theorem ofUnion_apply (f : Set X → ℝ) (h_empty : f ∅ = 0)
    (h_union : ∀ s t, MeasurableSet s → MeasurableSet t → Disjoint s t → f (s ∪ t) = f s + f t)
    (h_bdd : ∃ C : ℝ, ∀ s, MeasurableSet s → |f s| ≤ C)
    (h_not_meas : ∀ s, ¬ MeasurableSet s → f s = 0) (s : Set X) :
    ofUnion f h_empty h_union h_bdd h_not_meas s = f s := rfl

/-- Finite additivity of a `BoundedAddContent` on disjoint measurable sets. -/
theorem apply_union (μ : BoundedAddContent X) {s t : Set X}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hdisj : Disjoint s t) :
    μ (s ∪ t) = μ s + μ t :=
  addContent_union isSetRing_measurableSet hs ht hdisj

/-- View a `BoundedAddContent X` as a canonical `BoundedCharge X`. -/
@[expose] def toBoundedCharge (μ : BoundedAddContent X) : BoundedCharge X where
  toFun := μ.toFun
  empty' := μ.empty'
  not_measurable' := μ.not_measurable'
  union' _ _ hs ht hdisj := μ.apply_union hs ht hdisj
  bounded' := μ.bounded'

/-- View a canonical `BoundedCharge X` as a `BoundedAddContent X`. -/
@[expose] def ofBoundedCharge (μ : BoundedCharge X) : BoundedAddContent X where
  toAddContent := isSetRing_measurableSet.addContent_of_union μ μ.apply_empty
    fun hs ht hdisj ↦ μ.apply_union hs ht hdisj
  bounded' := μ.bounded'
  not_measurable' := μ.not_measurable'

@[simp, grind =]
theorem toBoundedCharge_apply (μ : BoundedAddContent X) (s : Set X) :
    μ.toBoundedCharge s = μ s := rfl

@[simp, grind =]
theorem ofBoundedCharge_apply (μ : BoundedCharge X) (s : Set X) :
    ofBoundedCharge μ s = μ s := rfl

@[simp]
theorem ofBoundedCharge_toBoundedCharge (μ : BoundedAddContent X) :
    ofBoundedCharge μ.toBoundedCharge = μ :=
  ext fun _ _ ↦ rfl

@[simp]
theorem toBoundedCharge_ofBoundedCharge (μ : BoundedCharge X) :
    (ofBoundedCharge μ).toBoundedCharge = μ :=
  BoundedCharge.ext fun _ _ ↦ rfl

/-- Construct a `BoundedAddContent X` from a function defined on measurable sets, extending it by
`0` to non-measurable sets. -/
def ofMeasurable (f : ∀ s : Set X, MeasurableSet s → ℝ)
    (h_empty : f ∅ MeasurableSet.empty = 0)
    (h_union : ∀ (s t : Set X) (hs : MeasurableSet s) (ht : MeasurableSet t),
      Disjoint s t → f (s ∪ t) (hs.union ht) = f s hs + f t ht)
    (h_bdd : ∃ C : ℝ, ∀ (s : Set X) (hs : MeasurableSet s), |f s hs| ≤ C) :
    BoundedAddContent X :=
  ofBoundedCharge (BoundedCharge.ofMeasurable f h_empty h_union h_bdd)

@[simp, grind =]
theorem ofMeasurable_apply (f : ∀ s : Set X, MeasurableSet s → ℝ)
    (h_empty : f ∅ MeasurableSet.empty = 0)
    (h_union : ∀ (s t : Set X) (hs : MeasurableSet s) (ht : MeasurableSet t),
      Disjoint s t → f (s ∪ t) (hs.union ht) = f s hs + f t ht)
    (h_bdd : ∃ C : ℝ, ∀ (s : Set X) (hs : MeasurableSet s), |f s hs| ≤ C)
    {s : Set X} (hs : MeasurableSet s) :
    ofMeasurable f h_empty h_union h_bdd s = f s hs := by
  rw [ofMeasurable, ofBoundedCharge_apply]
  exact BoundedCharge.ofMeasurable_apply f h_empty h_union h_bdd hs

/-- Finite additivity of a `BoundedAddContent` over an indexed `Finset` of disjoint measurable
sets. -/
theorem apply_biUnion (μ : BoundedAddContent X) {ι : Type*} {I : Finset ι} {f : ι → Set X}
    (hf : ∀ i ∈ I, MeasurableSet (f i)) (hdisj : PairwiseDisjoint ↑I f) :
    μ (⋃ i ∈ I, f i) = ∑ i ∈ I, μ (f i) :=
  μ.toBoundedCharge.apply_biUnion_finset I hf hdisj

/-- Difference formula `μ (t \ s) = μ t - μ s` for nested measurable sets `s ⊆ t`. -/
theorem apply_sdiff_of_subset (μ : BoundedAddContent X) {s t : Set X}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t) :
    μ (t \ s) = μ t - μ s :=
  μ.toBoundedCharge.apply_sdiff hs ht hst

/-- Complement formula `μ sᶜ = μ Set.univ - μ s` for a measurable set `s`. -/
theorem apply_compl (μ : BoundedAddContent X) {s : Set X} (hs : MeasurableSet s) :
    μ sᶜ = μ Set.univ - μ s :=
  μ.toBoundedCharge.apply_compl hs

/-- Uniform bound on `|μ s|` over measurable sets `s`. -/
theorem bounded (μ : BoundedAddContent X) : ∃ C : ℝ, ∀ s, MeasurableSet s → |μ s| ≤ C :=
  μ.bounded'

end Core

/-! ### 1. Algebraic and Ordered-Module Structures -/

section AlgebraOrder

variable {X : Type*} [MeasurableSpace X]

/-- Pointwise additive commutative group structure on `BoundedAddContent X`. -/
instance instAddCommGroup : AddCommGroup (BoundedAddContent X) where
  zero := ofUnion 0 rfl (fun _ _ _ _ _ ↦ by simp) ⟨0, fun _ _ ↦ by simp⟩ (fun _ _ ↦ rfl)
  add μ ν := ofUnion (fun s ↦ μ s + ν s) (by simp)
    (fun s t hs ht hdisj ↦ by
      simp only [μ.apply_union hs ht hdisj, ν.apply_union hs ht hdisj]; ring)
    ⟨μ.bounded.choose + ν.bounded.choose, fun s hs ↦
      (abs_add_le _ _).trans (add_le_add (μ.bounded.choose_spec s hs) (ν.bounded.choose_spec s hs))⟩
    (fun s hs ↦ by simp [hs])
  neg μ := ofUnion (fun s ↦ -μ s) (by simp)
    (fun s t hs ht hdisj ↦ by simp only [μ.apply_union hs ht hdisj]; ring)
    ⟨μ.bounded.choose, fun s hs ↦ by simpa using μ.bounded.choose_spec s hs⟩
    (fun s hs ↦ by simp [hs])
  sub μ ν := ofUnion (fun s ↦ μ s - ν s) (by simp)
    (fun s t hs ht hdisj ↦ by
      simp only [μ.apply_union hs ht hdisj, ν.apply_union hs ht hdisj]; ring)
    ⟨μ.bounded.choose + ν.bounded.choose, fun s hs ↦
      (abs_sub _ _).trans (add_le_add (μ.bounded.choose_spec s hs) (ν.bounded.choose_spec s hs))⟩
    (fun s hs ↦ by simp [hs])
  nsmul n μ := ofUnion (fun s ↦ (n : ℝ) * μ s) (by simp)
    (fun s t hs ht hdisj ↦ by simp only [μ.apply_union hs ht hdisj]; ring)
    ⟨(n : ℝ) * μ.bounded.choose, fun s hs ↦ by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (μ.bounded.choose_spec s hs) (Nat.cast_nonneg n)⟩
    (fun s hs ↦ by simp [hs])
  zsmul z μ := ofUnion (fun s ↦ (z : ℝ) * μ s) (by simp)
    (fun s t hs ht hdisj ↦ by simp only [μ.apply_union hs ht hdisj]; ring)
    ⟨|(z : ℝ)| * μ.bounded.choose, fun s hs ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (μ.bounded.choose_spec s hs) (abs_nonneg _)⟩
    (fun s hs ↦ by simp [hs])
  add_assoc _ _ _ := ext fun _ _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ _ ↦ zero_add _
  add_zero _ := ext fun _ _ ↦ add_zero _
  nsmul_zero _ := ext fun _ _ ↦ by change ((0 : ℕ) : ℝ) * _ = 0; simp
  nsmul_succ n _ := ext fun _ _ ↦ by
    change ((n + 1 : ℕ) : ℝ) * _ = ((n : ℕ) : ℝ) * _ + _; push_cast; ring
  zsmul_zero' _ := ext fun _ _ ↦ by change ((0 : ℤ) : ℝ) * _ = 0; simp
  zsmul_succ' n _ := ext fun _ _ ↦ by
    change ((Int.ofNat n.succ : ℤ) : ℝ) * _ = ((Int.ofNat n : ℤ) : ℝ) * _ + _
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; push_cast; ring
  zsmul_neg' n _ := ext fun _ _ ↦ by
    change ((Int.negSucc n : ℤ) : ℝ) * _ = -(((Int.ofNat n.succ : ℤ) : ℝ) * _)
    rw [Int.ofNat_eq_natCast, Int.cast_negSucc]; push_cast; ring
  neg_add_cancel _ := ext fun _ _ ↦ neg_add_cancel _
  add_comm _ _ := ext fun _ _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ _ ↦ sub_eq_add_neg _ _

/-- Pointwise `ℝ`-module structure on `BoundedAddContent X`. -/
instance instModule : Module ℝ (BoundedAddContent X) where
  smul c μ := ofUnion (fun s ↦ c * μ s) (by simp)
    (fun s t hs ht hdisj ↦ by simp only [μ.apply_union hs ht hdisj]; ring)
    ⟨|c| * μ.bounded.choose, fun s hs ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (μ.bounded.choose_spec s hs) (abs_nonneg c)⟩
    (fun s hs ↦ by simp [hs])
  one_smul _ := ext fun _ _ ↦ one_mul _
  mul_smul _ _ _ := ext fun _ _ ↦ mul_assoc _ _ _
  smul_zero _ := ext fun _ _ ↦ mul_zero _
  smul_add _ _ _ := ext fun _ _ ↦ mul_add _ _ _
  add_smul _ _ _ := ext fun _ _ ↦ add_mul _ _ _
  zero_smul _ := ext fun _ _ ↦ zero_mul _

@[simp, grind =]
theorem zero_apply (s : Set X) : (0 : BoundedAddContent X) s = 0 := rfl

@[simp, grind =]
theorem add_apply (μ ν : BoundedAddContent X) (s : Set X) : (μ + ν) s = μ s + ν s := rfl

@[simp, grind =]
theorem neg_apply (μ : BoundedAddContent X) (s : Set X) : (-μ) s = -μ s := rfl

@[simp, grind =]
theorem sub_apply (μ ν : BoundedAddContent X) (s : Set X) : (μ - ν) s = μ s - ν s := rfl

@[simp, grind =]
theorem smul_apply (c : ℝ) (μ : BoundedAddContent X) (s : Set X) : (c • μ) s = c * μ s := rfl

@[simp, grind =]
theorem finset_sum_apply {ι : Type*} (I : Finset ι) (f : ι → BoundedAddContent X) (s : Set X) :
    (∑ i ∈ I, f i) s = ∑ i ∈ I, f i s := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih => simp [Finset.sum_insert hi, ih]

@[simp]
theorem toBoundedCharge_zero : (0 : BoundedAddContent X).toBoundedCharge = 0 :=
  BoundedCharge.ext fun _ _ ↦ rfl

@[simp]
theorem toBoundedCharge_add (μ ν : BoundedAddContent X) :
    (μ + ν).toBoundedCharge = μ.toBoundedCharge + ν.toBoundedCharge :=
  BoundedCharge.ext fun _ _ ↦ rfl

@[simp]
theorem toBoundedCharge_neg (μ : BoundedAddContent X) :
    (-μ).toBoundedCharge = -μ.toBoundedCharge :=
  BoundedCharge.ext fun _ _ ↦ rfl

@[simp]
theorem toBoundedCharge_sub (μ ν : BoundedAddContent X) :
    (μ - ν).toBoundedCharge = μ.toBoundedCharge - ν.toBoundedCharge :=
  BoundedCharge.ext fun _ _ ↦ rfl

@[simp]
theorem toBoundedCharge_smul (c : ℝ) (μ : BoundedAddContent X) :
    (c • μ).toBoundedCharge = c • μ.toBoundedCharge :=
  BoundedCharge.ext fun _ _ ↦ rfl

@[simp]
theorem ofBoundedCharge_zero : ofBoundedCharge (0 : BoundedCharge X) = 0 :=
  ext fun _ _ ↦ rfl

@[simp]
theorem ofBoundedCharge_add (μ ν : BoundedCharge X) :
    ofBoundedCharge (μ + ν) = ofBoundedCharge μ + ofBoundedCharge ν :=
  ext fun _ _ ↦ rfl

@[simp]
theorem ofBoundedCharge_neg (μ : BoundedCharge X) :
    ofBoundedCharge (-μ) = -ofBoundedCharge μ :=
  ext fun _ _ ↦ rfl

@[simp]
theorem ofBoundedCharge_sub (μ ν : BoundedCharge X) :
    ofBoundedCharge (μ - ν) = ofBoundedCharge μ - ofBoundedCharge ν :=
  ext fun _ _ ↦ rfl

@[simp]
theorem ofBoundedCharge_smul (c : ℝ) (μ : BoundedCharge X) :
    ofBoundedCharge (c • μ) = c • ofBoundedCharge μ :=
  ext fun _ _ ↦ rfl

/-- Setwise partial order `μ ≤ ν ↔ ∀ s, MeasurableSet s → μ s ≤ ν s` on `BoundedAddContent X`. -/
instance instPartialOrder : PartialOrder (BoundedAddContent X) where
  le μ ν := ∀ s, MeasurableSet s → μ s ≤ ν s
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ s hs := (h₁ s hs).trans (h₂ s hs)
  le_antisymm _ _ h₁ h₂ := ext fun s hs ↦ le_antisymm (h₁ s hs) (h₂ s hs)

theorem le_iff {μ ν : BoundedAddContent X} :
    μ ≤ ν ↔ ∀ s, MeasurableSet s → μ s ≤ ν s := Iff.rfl

theorem le_iff' {μ ν : BoundedAddContent X} :
    μ ≤ ν ↔ ∀ s, μ s ≤ ν s :=
  BoundedCharge.le_iff' (μ := μ.toBoundedCharge) (ν := ν.toBoundedCharge)

theorem nonneg_iff {μ : BoundedAddContent X} :
    0 ≤ μ ↔ ∀ s, MeasurableSet s → 0 ≤ μ s := by
  simp only [le_iff, zero_apply]

theorem nonneg_iff' {μ : BoundedAddContent X} :
    0 ≤ μ ↔ ∀ s, 0 ≤ μ s :=
  BoundedCharge.nonneg_iff' (μ := μ.toBoundedCharge)

@[simp]
theorem toBoundedCharge_le_iff {μ ν : BoundedAddContent X} :
    μ.toBoundedCharge ≤ ν.toBoundedCharge ↔ μ ≤ ν := Iff.rfl

@[simp]
theorem ofBoundedCharge_le_iff {μ ν : BoundedCharge X} :
    ofBoundedCharge μ ≤ ofBoundedCharge ν ↔ μ ≤ ν := Iff.rfl

@[simp]
theorem toBoundedCharge_nonneg_iff {μ : BoundedAddContent X} :
    0 ≤ μ.toBoundedCharge ↔ 0 ≤ μ := by
  simp [BoundedCharge.nonneg_iff, nonneg_iff]

@[simp]
theorem ofBoundedCharge_nonneg_iff {μ : BoundedCharge X} :
    0 ≤ ofBoundedCharge μ ↔ 0 ≤ μ := by
  simp [BoundedCharge.nonneg_iff, nonneg_iff]

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (BoundedAddContent X) where
  add_le_add_left _ _ h τ s hs := by
    rw [add_apply, add_apply]; exact add_le_add_left (h s hs) (τ s)

instance instIsOrderedModule : IsOrderedModule ℝ (BoundedAddContent X) where
  smul_le_smul_of_nonneg_left _ hc _ _ h s hs := by
    rw [smul_apply, smul_apply]; exact mul_le_mul_of_nonneg_left (h s hs) hc
  smul_le_smul_of_nonneg_right _ hμ _ _ hc s hs := by
    rw [smul_apply, smul_apply]; exact mul_le_mul_of_nonneg_right hc (nonneg_iff.mp hμ s hs)

/-- A nonnegative `BoundedAddContent` is monotone on measurable sets. -/
theorem mono_of_nonneg {μ : BoundedAddContent X} (hμ : 0 ≤ μ) {s t : Set X}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t) :
    μ s ≤ μ t :=
  μ.toBoundedCharge.mono_of_nonneg (toBoundedCharge_nonneg_iff.mpr hμ) hs ht hst

/-- A nonnegative `BoundedAddContent` is bounded at every set by its value on `Set.univ`. -/
theorem apply_le_univ_of_nonneg {μ : BoundedAddContent X} (hμ : 0 ≤ μ) (s : Set X) :
    μ s ≤ μ Set.univ :=
  μ.toBoundedCharge.apply_le_univ_of_nonneg (toBoundedCharge_nonneg_iff.mpr hμ) s

/-- A nonnegative `BoundedAddContent` vanishes identically if and only if it vanishes on
`Set.univ`. -/
theorem eq_zero_iff_univ_eq_zero_of_nonneg {μ : BoundedAddContent X} (hμ : 0 ≤ μ) :
    μ = 0 ↔ μ Set.univ = 0 := by
  have h := μ.toBoundedCharge.eq_zero_iff_univ_eq_zero_of_nonneg (toBoundedCharge_nonneg_iff.mpr hμ)
  refine ⟨fun h0 ↦ by simp [h0], fun hu ↦ ?_⟩
  have hcz : μ.toBoundedCharge = 0 := h.mpr hu
  exact ofBoundedCharge_toBoundedCharge μ ▸
    (congrArg ofBoundedCharge hcz).trans ofBoundedCharge_zero

end AlgebraOrder

/-! ### 2. Jordan Decomposition -/

section Jordan

variable {X : Type*} [MeasurableSpace X]

/-- The positive variation part `μ⁺` of a bounded additive content `μ`, defined on measurable
sets `A` by `μ⁺(A) = sup { μ(B) | B ⊆ A measurable }`. -/
def posPart (μ : BoundedAddContent X) : BoundedAddContent X :=
  ofBoundedCharge μ.toBoundedCharge.posPart

/-- The negative variation part `μ⁻` of a bounded additive content `μ`, defined as `(-μ)⁺`. -/
def negPart (μ : BoundedAddContent X) : BoundedAddContent X :=
  ofBoundedCharge μ.toBoundedCharge.negPart

/-- The total variation `|μ| = μ⁺ + μ⁻` of a bounded additive content `μ`. -/
def totalVar (μ : BoundedAddContent X) : BoundedAddContent X :=
  ofBoundedCharge μ.toBoundedCharge.totalVariation

@[simp]
theorem toBoundedCharge_posPart (μ : BoundedAddContent X) :
    μ.posPart.toBoundedCharge = μ.toBoundedCharge.posPart :=
  toBoundedCharge_ofBoundedCharge _

@[simp]
theorem toBoundedCharge_negPart (μ : BoundedAddContent X) :
    μ.negPart.toBoundedCharge = μ.toBoundedCharge.negPart :=
  toBoundedCharge_ofBoundedCharge _

@[simp]
theorem toBoundedCharge_totalVar (μ : BoundedAddContent X) :
    μ.totalVar.toBoundedCharge = μ.toBoundedCharge.totalVariation :=
  toBoundedCharge_ofBoundedCharge _

theorem negPart_def (μ : BoundedAddContent X) : μ.negPart = (-μ).posPart := by
  ext s _
  rw [negPart, posPart, ofBoundedCharge_apply, ofBoundedCharge_apply,
    BoundedCharge.negPart_def, toBoundedCharge_neg]

theorem totalVar_def (μ : BoundedAddContent X) : μ.totalVar = μ.posPart + μ.negPart := by
  ext s _
  rw [totalVar, add_apply, posPart, negPart, ofBoundedCharge_apply, ofBoundedCharge_apply,
    ofBoundedCharge_apply, BoundedCharge.totalVariation_def]
  simp

/-- Evaluation of `μ.posPart` on a measurable set `s`. -/
theorem posPart_apply (μ : BoundedAddContent X) {s : Set X} (hs : MeasurableSet s) :
    μ.posPart s = sSup {r : ℝ | ∃ t, MeasurableSet t ∧ t ⊆ s ∧ r = μ t} := by
  rw [posPart, ofBoundedCharge_apply, BoundedCharge.posPart_def _ hs]
  congr 1; ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨t, ⟨hts, ht⟩, heq⟩ ↦ ⟨t, ht, hts, heq.symm⟩,
    fun ⟨t, ht, hts, heq⟩ ↦ ⟨t, ⟨hts, ht⟩, heq.symm⟩⟩

/-- Evaluation of `μ.negPart` on a measurable set `s`. -/
theorem negPart_apply (μ : BoundedAddContent X) {s : Set X} (hs : MeasurableSet s) :
    μ.negPart s = sSup {r : ℝ | ∃ t, MeasurableSet t ∧ t ⊆ s ∧ r = -μ t} := by
  rw [negPart_def, posPart_apply (-μ) hs]
  simp only [neg_apply]

theorem posPart_nonneg (μ : BoundedAddContent X) : 0 ≤ μ.posPart :=
  fun s hs ↦ BoundedCharge.posPart_nonneg μ.toBoundedCharge s hs

theorem negPart_nonneg (μ : BoundedAddContent X) : 0 ≤ μ.negPart :=
  fun s hs ↦ BoundedCharge.negPart_nonneg μ.toBoundedCharge s hs

theorem totalVar_nonneg (μ : BoundedAddContent X) : 0 ≤ μ.totalVar := by
  rw [totalVar_def]
  exact add_nonneg μ.posPart_nonneg μ.negPart_nonneg

@[simp, grind =]
theorem posPart_neg (μ : BoundedAddContent X) : (-μ).posPart = μ.negPart :=
  (negPart_def μ).symm

@[simp, grind =]
theorem negPart_neg (μ : BoundedAddContent X) : (-μ).negPart = μ.posPart := by
  rw [negPart_def, neg_neg]

@[simp, grind =]
theorem totalVar_neg (μ : BoundedAddContent X) : (-μ).totalVar = μ.totalVar := by
  rw [totalVar_def, totalVar_def, posPart_neg, negPart_neg, add_comm]

/-- **Jordan decomposition**: `μ⁺ - μ⁻ = μ`. -/
theorem posPart_sub_negPart (μ : BoundedAddContent X) : μ.posPart - μ.negPart = μ := by
  ext s _
  rw [sub_apply, posPart, negPart, ofBoundedCharge_apply, ofBoundedCharge_apply]
  exact DFunLike.congr_fun μ.toBoundedCharge.posPart_sub_negPart s

/-- Total variation decomposes as `μ⁺ + μ⁻ = |μ|`. -/
theorem posPart_add_negPart (μ : BoundedAddContent X) : μ.posPart + μ.negPart = μ.totalVar :=
  (totalVar_def μ).symm

theorem le_posPart (μ : BoundedAddContent X) : μ ≤ μ.posPart :=
  fun s hs ↦ BoundedCharge.le_posPart μ.toBoundedCharge s hs

theorem neg_le_negPart (μ : BoundedAddContent X) : -μ ≤ μ.negPart := by
  rw [negPart_def]; exact le_posPart (-μ)

/-- Monotonicity of `posPart` against nonnegative upper bounds: if `0 ≤ ν` and `μ ≤ ν`, then
`μ.posPart ≤ ν`. -/
theorem posPart_le_of_le {μ ν : BoundedAddContent X} (hν : 0 ≤ ν) (hμν : μ ≤ ν) :
    μ.posPart ≤ ν :=
  fun s hs ↦ BoundedCharge.posPart_le_of_le (toBoundedCharge_nonneg_iff.mpr hν) hμν s hs

/-- For a nonnegative bounded additive content `μ`, `μ⁺ = μ`. -/
theorem posPart_eq_self_of_nonneg {μ : BoundedAddContent X} (hμ : 0 ≤ μ) :
    μ.posPart = μ :=
  le_antisymm (posPart_le_of_le hμ le_rfl) (le_posPart μ)

/-- For a nonnegative bounded additive content `μ`, `μ⁻ = 0`. -/
theorem negPart_eq_zero_of_nonneg {μ : BoundedAddContent X} (hμ : 0 ≤ μ) :
    μ.negPart = 0 := by
  have h := posPart_sub_negPart μ
  rwa [posPart_eq_self_of_nonneg hμ, sub_eq_self] at h

/-- For a nonnegative bounded additive content `μ`, `|μ| = μ`. -/
theorem totalVar_eq_self_of_nonneg {μ : BoundedAddContent X} (hμ : 0 ≤ μ) :
    μ.totalVar = μ := by
  rw [← posPart_add_negPart, posPart_eq_self_of_nonneg hμ, negPart_eq_zero_of_nonneg hμ, add_zero]

@[simp, grind =]
theorem totalVar_zero : (0 : BoundedAddContent X).totalVar = 0 :=
  totalVar_eq_self_of_nonneg le_rfl

theorem posPart_add_le (μ ν : BoundedAddContent X) :
    (μ + ν).posPart ≤ μ.posPart + ν.posPart :=
  fun s hs ↦ BoundedCharge.posPart_add_le μ.toBoundedCharge ν.toBoundedCharge s hs

theorem totalVar_add_le (μ ν : BoundedAddContent X) :
    (μ + ν).totalVar ≤ μ.totalVar + ν.totalVar :=
  fun s hs ↦ BoundedCharge.totalVariation_add_le μ.toBoundedCharge ν.toBoundedCharge s hs

theorem posPart_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (μ : BoundedAddContent X) :
    (c • μ).posPart = c • μ.posPart := by
  ext s _
  have h := BoundedCharge.posPart_smul_of_nonneg hc μ.toBoundedCharge
  rw [posPart, smul_apply, posPart, ofBoundedCharge_apply, ofBoundedCharge_apply,
    toBoundedCharge_smul]
  exact DFunLike.congr_fun h s

theorem totalVar_smul (c : ℝ) (μ : BoundedAddContent X) :
    (c • μ).totalVar = |c| • μ.totalVar := by
  ext s _
  have h := BoundedCharge.totalVariation_smul c μ.toBoundedCharge
  rw [totalVar, smul_apply, totalVar, ofBoundedCharge_apply, ofBoundedCharge_apply,
    toBoundedCharge_smul]
  exact DFunLike.congr_fun h s

/-- Pointwise bound `|μ s| ≤ μ.totalVar s` for every set `s : Set X`. -/
theorem abs_apply_le_totalVar (μ : BoundedAddContent X) (s : Set X) :
    |μ s| ≤ μ.totalVar s :=
  μ.toBoundedCharge.abs_apply_le_totalVariation s

end Jordan

/-! ### 3. Total-Variation Banach-Space Structure -/

section NormedSpace

variable {X : Type*} [MeasurableSpace X]

/-- A bounded additive content has zero total variation on `Set.univ` iff it is `0`. -/
theorem totalVar_univ_eq_zero_iff {μ : BoundedAddContent X} :
    μ.totalVar Set.univ = 0 ↔ μ = 0 := by
  refine ⟨fun h ↦ ext fun s _ ↦ ?_, fun h ↦ by simp [h]⟩
  rw [zero_apply]
  exact abs_nonpos_iff.mp ((abs_apply_le_totalVar μ s).trans
    ((apply_le_univ_of_nonneg μ.totalVar_nonneg s).trans_eq h))

/-- Total-variation normed additive commutative group structure on `BoundedAddContent X`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (BoundedAddContent X) where
  toAddCommGroup := instAddCommGroup
  norm μ := μ.totalVar Set.univ
  dist μ ν := (-μ + ν).totalVar Set.univ
  dist_self μ := by simp
  dist_comm μ ν := by
    have h : -μ + ν = -(-ν + μ) := by abel
    rw [h, totalVar_neg]
  dist_triangle μ ν τ := by
    have h : -μ + τ = (-μ + ν) + (-ν + τ) := by abel
    rw [h]
    exact (totalVar_add_le (-μ + ν) (-ν + τ) Set.univ MeasurableSet.univ).trans_eq (add_apply _ _ _)
  dist_eq _ _ := rfl
  eq_of_dist_eq_zero {μ ν} h := by
    have h0 : -μ + ν = 0 := totalVar_univ_eq_zero_iff.mp h
    ext s _
    have hs0 := DFunLike.congr_fun h0 s
    rw [add_apply, neg_apply, zero_apply] at hs0
    linarith

/-- Total-variation real normed space structure on `BoundedAddContent X`. -/
instance instNormedSpace : NormedSpace ℝ (BoundedAddContent X) where
  toModule := instModule
  norm_smul_le c μ := by
    change (c • μ).totalVar Set.univ ≤ ‖c‖ * μ.totalVar Set.univ
    rw [totalVar_smul, smul_apply, Real.norm_eq_abs]

theorem norm_def (μ : BoundedAddContent X) : ‖μ‖ = μ.totalVar Set.univ := rfl

@[simp]
theorem norm_toBoundedCharge (μ : BoundedAddContent X) : ‖μ.toBoundedCharge‖ = ‖μ‖ := by
  rw [norm_def, totalVar, ofBoundedCharge_apply, BoundedCharge.norm_def]

@[simp]
theorem norm_ofBoundedCharge (μ : BoundedCharge X) : ‖ofBoundedCharge μ‖ = ‖μ‖ := by
  rw [← norm_toBoundedCharge, toBoundedCharge_ofBoundedCharge]

/-- Canonical linear isometric isomorphism `BoundedAddContent X ≃ₗᵢ[ℝ] BoundedCharge X`. -/
def equivBoundedCharge : BoundedAddContent X ≃ₗᵢ[ℝ] BoundedCharge X where
  toFun := toBoundedCharge
  invFun := ofBoundedCharge
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv := ofBoundedCharge_toBoundedCharge
  right_inv := toBoundedCharge_ofBoundedCharge
  norm_map' μ := norm_toBoundedCharge μ

@[simp, grind =]
theorem equivBoundedCharge_apply (μ : BoundedAddContent X) :
    equivBoundedCharge μ = μ.toBoundedCharge := by
  rw [equivBoundedCharge]; rfl

@[simp, grind =]
theorem equivBoundedCharge_symm_apply (μ : BoundedCharge X) :
    equivBoundedCharge.symm μ = ofBoundedCharge μ := by
  rw [equivBoundedCharge]; rfl

/-- For a nonnegative bounded additive content `μ`, `‖μ‖ = μ Set.univ`. -/
theorem norm_eq_univ_of_nonneg {μ : BoundedAddContent X} (hμ : 0 ≤ μ) :
    ‖μ‖ = μ Set.univ := by
  rw [← norm_toBoundedCharge]
  exact μ.toBoundedCharge.norm_eq_apply_univ_of_nonneg (toBoundedCharge_nonneg_iff.mpr hμ)

/-- Every set evaluation `|μ s|` is bounded by the total-variation norm `‖μ‖`. -/
theorem abs_apply_le_norm (μ : BoundedAddContent X) (s : Set X) : |μ s| ≤ ‖μ‖ := by
  rw [← norm_toBoundedCharge]
  exact μ.toBoundedCharge.abs_apply_le_norm s

/-- Total-variation norm is bounded by twice the supremum of `|μ s|`:
`‖μ‖ ≤ 2 * ⨆ s : Set X, |μ s|`. -/
theorem norm_le_two_mul_iSup (μ : BoundedAddContent X) :
    ‖μ‖ ≤ 2 * ⨆ s : Set X, |μ s| := by
  rw [← norm_toBoundedCharge]
  exact μ.toBoundedCharge.norm_le_two_mul_iSup

/-- `BoundedAddContent X` (`ba(X, Σ)`) is a Banach space under the total-variation norm. -/
instance instCompleteSpace : CompleteSpace (BoundedAddContent X) :=
  equivBoundedCharge.toIsometryEquiv.completeSpace_iff.mpr inferInstance

end NormedSpace

/-! ### 4. Bochner–Phillips Vector Lattice -/

section Lattice

variable {X : Type*} [MeasurableSpace X]

/-- Bochner–Phillips vector-lattice structure on `BoundedAddContent X`, with
`μ ⊔ ν = μ + (ν - μ)⁺` and `μ ⊓ ν = μ - (μ - ν)⁺`. -/
instance instLattice : Lattice (BoundedAddContent X) where
  sup μ ν := ofBoundedCharge (μ.toBoundedCharge ⊔ ν.toBoundedCharge)
  le_sup_left μ ν := fun s hs ↦ by
    rw [ofBoundedCharge_apply]
    exact (le_sup_left : μ.toBoundedCharge ≤ μ.toBoundedCharge ⊔ ν.toBoundedCharge) s hs
  le_sup_right μ ν := fun s hs ↦ by
    rw [ofBoundedCharge_apply]
    exact (le_sup_right : ν.toBoundedCharge ≤ μ.toBoundedCharge ⊔ ν.toBoundedCharge) s hs
  sup_le μ ν τ h₁ h₂ := fun s hs ↦ by
    rw [ofBoundedCharge_apply]
    exact (sup_le (α := BoundedCharge X) (toBoundedCharge_le_iff.mpr h₁)
      (toBoundedCharge_le_iff.mpr h₂)) s hs
  inf μ ν := ofBoundedCharge (μ.toBoundedCharge ⊓ ν.toBoundedCharge)
  inf_le_left μ ν := fun s hs ↦ by
    rw [ofBoundedCharge_apply]
    exact (inf_le_left : μ.toBoundedCharge ⊓ ν.toBoundedCharge ≤ μ.toBoundedCharge) s hs
  inf_le_right μ ν := fun s hs ↦ by
    rw [ofBoundedCharge_apply]
    exact (inf_le_right : μ.toBoundedCharge ⊓ ν.toBoundedCharge ≤ ν.toBoundedCharge) s hs
  le_inf μ ν τ h₁ h₂ := fun s hs ↦ by
    rw [ofBoundedCharge_apply]
    exact (le_inf (α := BoundedCharge X) (toBoundedCharge_le_iff.mpr h₁)
      (toBoundedCharge_le_iff.mpr h₂)) s hs

@[simp]
theorem toBoundedCharge_sup (μ ν : BoundedAddContent X) :
    (μ ⊔ ν).toBoundedCharge = μ.toBoundedCharge ⊔ ν.toBoundedCharge := by
  change (ofBoundedCharge (μ.toBoundedCharge ⊔ ν.toBoundedCharge)).toBoundedCharge = _
  exact toBoundedCharge_ofBoundedCharge _

@[simp]
theorem toBoundedCharge_inf (μ ν : BoundedAddContent X) :
    (μ ⊓ ν).toBoundedCharge = μ.toBoundedCharge ⊓ ν.toBoundedCharge := by
  change (ofBoundedCharge (μ.toBoundedCharge ⊓ ν.toBoundedCharge)).toBoundedCharge = _
  exact toBoundedCharge_ofBoundedCharge _

/-- De Morgan identity `μ ⊓ ν = -((-μ) ⊔ (-ν))` in `BoundedAddContent X`. -/
theorem inf_eq_neg_sup_neg (μ ν : BoundedAddContent X) :
    μ ⊓ ν = -((-μ) ⊔ (-ν)) := by
  ext s _
  have h := BoundedCharge.inf_eq_neg_sup_neg μ.toBoundedCharge ν.toBoundedCharge
  change (μ ⊓ ν).toBoundedCharge s = (-((-μ) ⊔ (-ν))).toBoundedCharge s
  rw [toBoundedCharge_inf, toBoundedCharge_neg, toBoundedCharge_sup, toBoundedCharge_neg,
    toBoundedCharge_neg, h]

/-- Lattice-addition identity `(μ ⊓ ν) + (μ ⊔ ν) = μ + ν`. -/
theorem inf_add_sup (μ ν : BoundedAddContent X) :
    (μ ⊓ ν) + (μ ⊔ ν) = μ + ν := by
  ext s _
  have h := BoundedCharge.inf_add_sup μ.toBoundedCharge ν.toBoundedCharge
  change ((μ ⊓ ν) + (μ ⊔ ν)).toBoundedCharge s = (μ + ν).toBoundedCharge s
  rw [toBoundedCharge_add, toBoundedCharge_inf, toBoundedCharge_sup, toBoundedCharge_add, h]

/-- Positive and negative Jordan parts are lattice-disjoint: `μ⁺ ⊓ μ⁻ = 0`. -/
@[simp, grind =]
theorem posPart_inf_negPart (μ : BoundedAddContent X) :
    μ.posPart ⊓ μ.negPart = 0 := by
  ext s _
  have h := BoundedCharge.posPart_inf_negPart μ.toBoundedCharge
  change (μ.posPart ⊓ μ.negPart).toBoundedCharge s = (0 : BoundedAddContent X).toBoundedCharge s
  rw [toBoundedCharge_inf, toBoundedCharge_posPart, toBoundedCharge_negPart,
    toBoundedCharge_zero, h]

/-- The lattice absolute value `|μ| = μ ⊔ (-μ)` coincides with `μ.totalVar`. -/
theorem abs_eq_totalVar (μ : BoundedAddContent X) : |μ| = μ.totalVar := by
  ext s _
  have h := BoundedCharge.abs_eq_totalVariation μ.toBoundedCharge
  change (μ ⊔ -μ).toBoundedCharge s = μ.totalVar.toBoundedCharge s
  rw [toBoundedCharge_sup, toBoundedCharge_neg, toBoundedCharge_totalVar]
  exact DFunLike.congr_fun h s

/-- The total-variation norm on `BoundedAddContent X` is solid, making `ba(X, Σ)` a Banach
lattice. -/
instance instHasSolidNorm : HasSolidNorm (BoundedAddContent X) where
  solid μ ν h := by
    have huniv : (|μ| : BoundedAddContent X) Set.univ ≤ (|ν| : BoundedAddContent X) Set.univ :=
      le_iff.mp h Set.univ MeasurableSet.univ
    rwa [abs_eq_totalVar μ, abs_eq_totalVar ν] at huniv

/-- Bochner–Phillips infimum formula: for nonnegative `μ, ν` and measurable `E`,
`(μ ⊓ ν) E = inf { μ(C) + ν(E \ C) | C ⊆ E measurable }`. -/
theorem inf_apply_of_nonneg {μ ν : BoundedAddContent X} (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    {E : Set X} (hE : MeasurableSet E) :
    (μ ⊓ ν) E = sInf {r : ℝ | ∃ C, MeasurableSet C ∧ C ⊆ E ∧ r = μ C + ν (E \ C)} := by
  change (μ ⊓ ν).toBoundedCharge E = _
  rw [toBoundedCharge_inf]
  exact BoundedCharge.inf_apply_of_nonneg (toBoundedCharge_nonneg_iff.mpr hμ)
    (toBoundedCharge_nonneg_iff.mpr hν) hE

/-- Two nonnegative bounded additive contents are lattice-orthogonal (`μ ⊓ ν = 0`) if and only if
`(μ ⊓ ν) Set.univ = 0`. -/
theorem inf_eq_zero_iff_of_nonneg {μ ν : BoundedAddContent X} (hμ : 0 ≤ μ) (hν : 0 ≤ ν) :
    μ ⊓ ν = 0 ↔ (μ ⊓ ν) Set.univ = 0 :=
  eq_zero_iff_univ_eq_zero_of_nonneg (le_inf hμ hν)

end Lattice

/-! ### 5. Countably Additive and Purely Finitely Additive Measures -/

section DecompositionSimplices

variable {X : Type*} [MeasurableSpace X]

/-- A bounded additive content `μ` is countably additive (`σ`-additive) if for every pairwise
disjoint sequence `(f n)` of measurable sets, `∑' n, μ (f n)` = `μ (⋃ n, f n)` in the sense of
`HasSum`. -/
def IsCountablyAdditive (μ : BoundedAddContent X) : Prop :=
  ∀ f : ℕ → Set X, (∀ n, MeasurableSet (f n)) → Pairwise (Disjoint on f) →
    HasSum (fun n ↦ μ (f n)) (μ (⋃ n, f n))

theorem isCountablyAdditive_def (μ : BoundedAddContent X) :
    μ.IsCountablyAdditive ↔
      ∀ f : ℕ → Set X, (∀ n, MeasurableSet (f n)) → Pairwise (Disjoint on f) →
        HasSum (fun n ↦ μ (f n)) (μ (⋃ n, f n)) := Iff.rfl

@[simp]
theorem isCountablyAdditive_toBoundedCharge_iff {μ : BoundedAddContent X} :
    μ.toBoundedCharge.IsCountablyAdditive ↔ μ.IsCountablyAdditive := by
  rw [BoundedCharge.isCountablyAdditive_def, isCountablyAdditive_def]
  rfl

@[simp]
theorem isCountablyAdditive_ofBoundedCharge_iff {μ : BoundedCharge X} :
    (ofBoundedCharge μ).IsCountablyAdditive ↔ μ.IsCountablyAdditive := by
  rw [← isCountablyAdditive_toBoundedCharge_iff, toBoundedCharge_ofBoundedCharge]

theorem IsCountablyAdditive.neg {μ : BoundedAddContent X} (hμ : μ.IsCountablyAdditive) :
    (-μ).IsCountablyAdditive :=
  isCountablyAdditive_toBoundedCharge_iff.mp
    (isCountablyAdditive_toBoundedCharge_iff.mpr hμ).neg

/-- A nonnegative bounded additive content `μ` is countably additive if and only if `μ (s n) → 0`
for every decreasing sequence `(s n)` of measurable sets with empty intersection. -/
theorem isCountablyAdditive_iff_tendsto_empty {μ : BoundedAddContent X} (hμ : 0 ≤ μ) :
    μ.IsCountablyAdditive ↔
      ∀ s : ℕ → Set X, (∀ n, MeasurableSet (s n)) → Antitone s → (⋂ n, s n) = ∅ →
        Tendsto (fun n ↦ μ (s n)) atTop (𝓝 0) :=
  isCountablyAdditive_toBoundedCharge_iff.symm.trans
    (BoundedCharge.isCountablyAdditive_iff_tendsto_zero_of_nonneg
      (toBoundedCharge_nonneg_iff.mpr hμ))

/-- Domination preserves countable additivity for nonnegative bounded additive contents: if
`0 ≤ lam ≤ μ` and `μ` is countably additive, then `lam` is countably additive. -/
theorem isCountablyAdditive_of_le_of_nonneg {lam μ : BoundedAddContent X}
    (hlam : 0 ≤ lam) (hle : lam ≤ μ) (hμ : μ.IsCountablyAdditive) :
    lam.IsCountablyAdditive :=
  isCountablyAdditive_toBoundedCharge_iff.mp <|
    BoundedCharge.isCountablyAdditive_of_le_of_nonneg (toBoundedCharge_nonneg_iff.mpr hlam) hle
      (isCountablyAdditive_toBoundedCharge_iff.mpr hμ)

/-- Embed a countably additive `SignedMeasure X` as a `BoundedAddContent X`. -/
def ofSignedMeasure (s : SignedMeasure X) : BoundedAddContent X :=
  ofBoundedCharge (BoundedCharge.ofSignedMeasure s)

@[simp, grind =]
theorem ofSignedMeasure_apply (s : SignedMeasure X) (A : Set X) :
    ofSignedMeasure s A = s A := by
  rw [ofSignedMeasure, ofBoundedCharge_apply, BoundedCharge.ofSignedMeasure_apply]

theorem isCountablyAdditive_ofSignedMeasure (s : SignedMeasure X) :
    (ofSignedMeasure s).IsCountablyAdditive :=
  isCountablyAdditive_ofBoundedCharge_iff.mpr (BoundedCharge.isCountablyAdditive_ofSignedMeasure s)

/-- Upgrade a countably additive `BoundedAddContent X` to a `SignedMeasure X`. -/
def toSignedMeasure (μ : BoundedAddContent X) (hμ : μ.IsCountablyAdditive) : SignedMeasure X :=
  μ.toBoundedCharge.toSignedMeasure (isCountablyAdditive_toBoundedCharge_iff.mpr hμ)

@[simp, grind =]
theorem toSignedMeasure_apply (μ : BoundedAddContent X) (hμ : μ.IsCountablyAdditive) (A : Set X) :
    μ.toSignedMeasure hμ A = μ A :=
  BoundedCharge.toSignedMeasure_apply _ _ A

/-- A bounded additive content is countably additive if and only if it agrees on all measurable
sets with a `SignedMeasure X`. -/
theorem isCountablyAdditive_iff_exists_signedMeasure (μ : BoundedAddContent X) :
    μ.IsCountablyAdditive ↔ ∃ s : SignedMeasure X, ∀ A, MeasurableSet A → s A = μ A :=
  isCountablyAdditive_toBoundedCharge_iff.symm.trans
    μ.toBoundedCharge.isCountablyAdditive_iff_exists_signedMeasure

/-- Coerce a finite positive measure `ν : Measure X` into `BoundedAddContent X`. -/
def ofMeasure (ν : Measure X) [IsFiniteMeasure ν] : BoundedAddContent X :=
  ofBoundedCharge (BoundedCharge.ofMeasure ν)

@[simp, grind =]
theorem ofMeasure_apply (ν : Measure X) [IsFiniteMeasure ν] {s : Set X} (hs : MeasurableSet s) :
    ofMeasure ν s = ν.real s := by
  rw [ofMeasure, ofBoundedCharge_apply, BoundedCharge.ofMeasure_apply ν hs]

theorem ofMeasure_nonneg (ν : Measure X) [IsFiniteMeasure ν] : 0 ≤ ofMeasure ν :=
  ofBoundedCharge_nonneg_iff.mpr (BoundedCharge.ofMeasure_nonneg ν)

@[simp, grind =]
theorem norm_ofMeasure (ν : Measure X) [IsFiniteMeasure ν] :
    ‖ofMeasure ν‖ = ν.real Set.univ := by
  rw [ofMeasure, norm_ofBoundedCharge, BoundedCharge.norm_ofMeasure ν]

/-- Every finite measure defines a countably additive `BoundedAddContent`. -/
theorem isCountablyAdditive_ofMeasure (ν : Measure X) [IsFiniteMeasure ν] :
    (ofMeasure ν).IsCountablyAdditive :=
  isCountablyAdditive_ofBoundedCharge_iff.mpr (BoundedCharge.isCountablyAdditive_ofMeasure ν)

/-- Dirac point mass as a `BoundedAddContent X`. -/
def dirac (x : X) : BoundedAddContent X := ofMeasure (Measure.dirac x)

@[simp]
theorem dirac_apply (x : X) {s : Set X} (hs : MeasurableSet s) :
    dirac x s = s.indicator 1 x := by
  classical
  rw [dirac, ofMeasure_apply (Measure.dirac x) hs, measureReal_def, Measure.dirac_apply' x hs]
  by_cases hx : x ∈ s <;> simp [hx]

/-- If `μ` is countably additive, then `μ.posPart` and `μ.negPart` are also countably additive. -/
theorem IsCountablyAdditive.posPart {μ : BoundedAddContent X} (hμ : μ.IsCountablyAdditive) :
    μ.posPart.IsCountablyAdditive :=
  isCountablyAdditive_ofBoundedCharge_iff.mpr
    (isCountablyAdditive_toBoundedCharge_iff.mpr hμ).posPart

theorem IsCountablyAdditive.negPart {μ : BoundedAddContent X} (hμ : μ.IsCountablyAdditive) :
    μ.negPart.IsCountablyAdditive :=
  isCountablyAdditive_ofBoundedCharge_iff.mpr
    (isCountablyAdditive_toBoundedCharge_iff.mpr hμ).negPart

end DecompositionSimplices

section Simplices

/-- The `ℝ`-submodule `ca(X, Σ)` of countably additive bounded contents. -/
def caSubmodule (X : Type*) [MeasurableSpace X] : Submodule ℝ (BoundedAddContent X) where
  carrier := {μ | μ.IsCountablyAdditive}
  zero_mem' _ _ _ := by simp
  add_mem' {μ ν} hμ hν := by
    change (μ + ν).IsCountablyAdditive
    rw [← isCountablyAdditive_toBoundedCharge_iff, toBoundedCharge_add]
    exact (isCountablyAdditive_toBoundedCharge_iff.mpr hμ).add
      (isCountablyAdditive_toBoundedCharge_iff.mpr hν)
  smul_mem' c μ hμ := by
    change (c • μ).IsCountablyAdditive
    rw [← isCountablyAdditive_toBoundedCharge_iff, toBoundedCharge_smul]
    exact (isCountablyAdditive_toBoundedCharge_iff.mpr hμ).smul

@[simp, grind =]
theorem mem_caSubmodule_iff {X : Type*} [MeasurableSpace X] {μ : BoundedAddContent X} :
    μ ∈ caSubmodule X ↔ μ.IsCountablyAdditive := Iff.rfl

/-- A bounded additive content `μ` is purely finitely additive if every nonnegative countably
additive content dominated by `μ⁺` or by `μ⁻` is `0`. -/
def IsPurelyFinitelyAdditive {X : Type*} [MeasurableSpace X] (μ : BoundedAddContent X) : Prop :=
  (∀ lam : BoundedAddContent X, 0 ≤ lam → lam ≤ μ.posPart → IsCountablyAdditive lam → lam = 0) ∧
    (∀ lam : BoundedAddContent X, 0 ≤ lam → lam ≤ μ.negPart → IsCountablyAdditive lam → lam = 0)

theorem isPurelyFinitelyAdditive_def {X : Type*} [MeasurableSpace X] (μ : BoundedAddContent X) :
    μ.IsPurelyFinitelyAdditive ↔
      (∀ lam : BoundedAddContent X,
        0 ≤ lam → lam ≤ μ.posPart → IsCountablyAdditive lam → lam = 0) ∧
      (∀ lam : BoundedAddContent X,
        0 ≤ lam → lam ≤ μ.negPart → IsCountablyAdditive lam → lam = 0) := Iff.rfl

@[simp]
theorem isPurelyFinitelyAdditive_toBoundedCharge_iff {X : Type*} [MeasurableSpace X]
    {μ : BoundedAddContent X} :
    μ.toBoundedCharge.IsPurelyFinitelyAdditive ↔ μ.IsPurelyFinitelyAdditive := by
  rw [BoundedCharge.isPurelyFinitelyAdditive_def, isPurelyFinitelyAdditive_def]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun lam h0 hle hca ↦ ?_, fun lam h0 hle hca ↦ ?_⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun ν h0 hle hca ↦ ?_, fun ν h0 hle hca ↦ ?_⟩⟩
  · have hle' : lam.toBoundedCharge ≤ μ.toBoundedCharge.posPart := by
      rw [← toBoundedCharge_posPart]; exact hle
    have := h1 lam.toBoundedCharge (toBoundedCharge_nonneg_iff.mpr h0) hle'
      (isCountablyAdditive_toBoundedCharge_iff.mpr hca)
    exact ofBoundedCharge_toBoundedCharge lam ▸
      (congrArg ofBoundedCharge this).trans ofBoundedCharge_zero
  · have hle' : lam.toBoundedCharge ≤ μ.toBoundedCharge.negPart := by
      rw [← toBoundedCharge_negPart]; exact hle
    have := h2 lam.toBoundedCharge (toBoundedCharge_nonneg_iff.mpr h0) hle'
      (isCountablyAdditive_toBoundedCharge_iff.mpr hca)
    exact ofBoundedCharge_toBoundedCharge lam ▸
      (congrArg ofBoundedCharge this).trans ofBoundedCharge_zero
  · have hle' : ofBoundedCharge ν ≤ μ.posPart := fun s hs ↦ by
      rw [ofBoundedCharge_apply, posPart, ofBoundedCharge_apply]; exact hle s hs
    have := h1 (ofBoundedCharge ν) (ofBoundedCharge_nonneg_iff.mpr h0) hle'
      (isCountablyAdditive_ofBoundedCharge_iff.mpr hca)
    exact toBoundedCharge_ofBoundedCharge ν ▸
      (congrArg toBoundedCharge this).trans toBoundedCharge_zero
  · have hle' : ofBoundedCharge ν ≤ μ.negPart := fun s hs ↦ by
      rw [ofBoundedCharge_apply, negPart, ofBoundedCharge_apply]; exact hle s hs
    have := h2 (ofBoundedCharge ν) (ofBoundedCharge_nonneg_iff.mpr h0) hle'
      (isCountablyAdditive_ofBoundedCharge_iff.mpr hca)
    exact toBoundedCharge_ofBoundedCharge ν ▸
      (congrArg toBoundedCharge this).trans toBoundedCharge_zero

@[simp]
theorem isPurelyFinitelyAdditive_ofBoundedCharge_iff {X : Type*} [MeasurableSpace X]
    {μ : BoundedCharge X} :
    (ofBoundedCharge μ).IsPurelyFinitelyAdditive ↔ μ.IsPurelyFinitelyAdditive := by
  rw [← isPurelyFinitelyAdditive_toBoundedCharge_iff, toBoundedCharge_ofBoundedCharge]

/-- For a nonnegative bounded additive content `μ`, `μ` is purely finitely additive if and only if
every nonnegative countably additive content `lam ≤ μ` is `0`. -/
theorem isPurelyFinitelyAdditive_iff_of_nonneg {X : Type*} [MeasurableSpace X]
    {μ : BoundedAddContent X} (hμ : 0 ≤ μ) :
    μ.IsPurelyFinitelyAdditive ↔
      ∀ lam : BoundedAddContent X, 0 ≤ lam → lam ≤ μ → lam.IsCountablyAdditive → lam = 0 := by
  rw [isPurelyFinitelyAdditive_def, posPart_eq_self_of_nonneg hμ, negPart_eq_zero_of_nonneg hμ]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun lam h0 hle _ ↦ le_antisymm hle h0⟩⟩

/-- A bounded additive content `μ` is purely finitely additive if and only if its total variation
`μ.totalVar` is purely finitely additive. -/
theorem isPurelyFinitelyAdditive_iff_totalVar {X : Type*} [MeasurableSpace X]
    (μ : BoundedAddContent X) :
    μ.IsPurelyFinitelyAdditive ↔ μ.totalVar.IsPurelyFinitelyAdditive := by
  rw [← isPurelyFinitelyAdditive_toBoundedCharge_iff,
    ← isPurelyFinitelyAdditive_toBoundedCharge_iff, toBoundedCharge_totalVar]
  exact μ.toBoundedCharge.isPurelyFinitelyAdditive_iff_totalVariation

/-- Domination preserves pure finite additivity for nonnegative bounded additive contents: if
`0 ≤ lam ≤ μ` and `μ` is purely finitely additive, then `lam` is purely finitely additive. -/
theorem isPurelyFinitelyAdditive_of_le_of_nonneg {X : Type*} [MeasurableSpace X]
    {lam μ : BoundedAddContent X} (hlam : 0 ≤ lam) (hle : lam ≤ μ)
    (hμ : μ.IsPurelyFinitelyAdditive) :
    lam.IsPurelyFinitelyAdditive :=
  isPurelyFinitelyAdditive_toBoundedCharge_iff.mp <|
    BoundedCharge.IsPurelyFinitelyAdditive.of_le_of_nonneg (toBoundedCharge_nonneg_iff.mpr hlam)
      hle (isPurelyFinitelyAdditive_toBoundedCharge_iff.mpr hμ)

/-- A bounded additive content that is both countably additive and purely finitely additive is
`0`. -/
theorem eq_zero_of_isCountablyAdditive_of_isPurelyFinitelyAdditive {X : Type*} [MeasurableSpace X]
    {μ : BoundedAddContent X} (hca : μ.IsCountablyAdditive) (hpfa : μ.IsPurelyFinitelyAdditive) :
    μ = 0 := by
  have h0 := BoundedCharge.eq_zero_of_isCountablyAdditive_of_isPurelyFinitelyAdditive
    (isCountablyAdditive_toBoundedCharge_iff.mpr hca)
    (isPurelyFinitelyAdditive_toBoundedCharge_iff.mpr hpfa)
  exact ofBoundedCharge_toBoundedCharge μ ▸ (congrArg ofBoundedCharge h0).trans ofBoundedCharge_zero

/-- The simplex of finitely additive probability measures `{ μ ∈ ba(X, Σ) | 0 ≤ μ ∧ μ(X) = 1 }`. -/
def probSimplex (X : Type*) [MeasurableSpace X] : Set (BoundedAddContent X) :=
  {μ | 0 ≤ μ ∧ μ Set.univ = 1}

/-- The simplex of countably additive probability measures. -/
def caProbSimplex (X : Type*) [MeasurableSpace X] : Set (BoundedAddContent X) :=
  {μ | 0 ≤ μ ∧ μ Set.univ = 1 ∧ μ.IsCountablyAdditive}

/-- The simplex of purely finitely additive probability measures. -/
def pfaProbSimplex (X : Type*) [MeasurableSpace X] : Set (BoundedAddContent X) :=
  {μ | 0 ≤ μ ∧ μ Set.univ = 1 ∧ μ.IsPurelyFinitelyAdditive}

@[grind =]
theorem mem_probSimplex_iff {X : Type*} [MeasurableSpace X] {μ : BoundedAddContent X} :
    μ ∈ probSimplex X ↔ 0 ≤ μ ∧ μ Set.univ = 1 := Iff.rfl

@[grind =]
theorem mem_caProbSimplex_iff {X : Type*} [MeasurableSpace X] {μ : BoundedAddContent X} :
    μ ∈ caProbSimplex X ↔ 0 ≤ μ ∧ μ Set.univ = 1 ∧ μ.IsCountablyAdditive := Iff.rfl

@[grind =]
theorem mem_pfaProbSimplex_iff {X : Type*} [MeasurableSpace X] {μ : BoundedAddContent X} :
    μ ∈ pfaProbSimplex X ↔ 0 ≤ μ ∧ μ Set.univ = 1 ∧ μ.IsPurelyFinitelyAdditive := Iff.rfl

/-- `probSimplex X` is convex. -/
theorem convex_probSimplex (X : Type*) [MeasurableSpace X] : Convex ℝ (probSimplex X) := by
  intro μ hμ ν hν a b ha hb hab
  refine ⟨add_nonneg (smul_nonneg ha hμ.1) (smul_nonneg hb hν.1), ?_⟩
  rw [add_apply, smul_apply, smul_apply, hμ.2, hν.2, mul_one, mul_one, hab]

/-- The `{0, 1}`-valued finitely additive probability measure induced by an ultrafilter `𝒰` on
`X`. -/
def ultrafilterCharge {X : Type*} [MeasurableSpace X] (𝒰 : Ultrafilter X) :
    BoundedAddContent X :=
  ofBoundedCharge (BoundedCharge.ultrafilterCharge 𝒰)

@[simp]
theorem ultrafilterCharge_apply_of_mem {X : Type*} [MeasurableSpace X] (𝒰 : Ultrafilter X)
    {s : Set X} (hs : MeasurableSet s) (hsU : s ∈ 𝒰) :
    ultrafilterCharge 𝒰 s = 1 := by
  rw [ultrafilterCharge, ofBoundedCharge_apply]
  exact BoundedCharge.ultrafilterCharge_apply_of_mem 𝒰 hs hsU

@[simp]
theorem ultrafilterCharge_apply_of_notMem {X : Type*} [MeasurableSpace X] (𝒰 : Ultrafilter X)
    {s : Set X} (hs : MeasurableSet s) (hsU : s ∉ 𝒰) :
    ultrafilterCharge 𝒰 s = 0 := by
  rw [ultrafilterCharge, ofBoundedCharge_apply]
  exact BoundedCharge.ultrafilterCharge_apply_of_notMem 𝒰 hs hsU

theorem ultrafilterCharge_mem_probSimplex {X : Type*} [MeasurableSpace X] (𝒰 : Ultrafilter X) :
    ultrafilterCharge 𝒰 ∈ probSimplex X := by
  have h := BoundedCharge.mem_probSimplex_iff.mp (BoundedCharge.ultrafilterCharge_mem_probSimplex 𝒰)
  exact ⟨ofBoundedCharge_nonneg_iff.mpr h.1, h.2⟩

/-- A non-principal ultrafilter (`Filter.hyperfilter ℕ`) induces a purely finitely additive
probability measure on `ℕ`. -/
theorem ultrafilterCharge_hyperfilter_mem_pfaProbSimplex :
    ultrafilterCharge (Filter.hyperfilter ℕ) ∈ pfaProbSimplex ℕ := by
  have h := BoundedCharge.mem_pfaProbSimplex_iff.mp
    BoundedCharge.ultrafilterCharge_hyperfilter_mem_pfaProbSimplex
  exact ⟨ofBoundedCharge_nonneg_iff.mpr h.1, h.2.1,
    isPurelyFinitelyAdditive_ofBoundedCharge_iff.mpr h.2.2⟩

end Simplices

/-! ### 6. Measurable-Subset Restriction and Extension -/

section RestrictExtend

variable {X : Type*} [MeasurableSpace X]

/-- Restrict a bounded additive content `μ` to a subset `A : Set X` on the same ambient space
(returning `0` if `A` is not measurable). -/
def restrictSet (μ : BoundedAddContent X) (A : Set X) : BoundedAddContent X :=
  ofBoundedCharge (μ.toBoundedCharge.restrictSet A)

@[simp]
theorem toBoundedCharge_restrictSet (μ : BoundedAddContent X) (A : Set X) :
    (μ.restrictSet A).toBoundedCharge = μ.toBoundedCharge.restrictSet A :=
  toBoundedCharge_ofBoundedCharge _

theorem restrictSet_not_measurable (μ : BoundedAddContent X) {A : Set X} (hA : ¬ MeasurableSet A) :
    μ.restrictSet A = 0 := by
  rw [restrictSet, μ.toBoundedCharge.restrictSet_not_measurable hA, ofBoundedCharge_zero]

@[simp, grind =]
theorem restrictSet_apply (μ : BoundedAddContent X) {A s : Set X}
    (hA : MeasurableSet A) (hs : MeasurableSet s) :
    μ.restrictSet A s = μ (s ∩ A) := by
  rw [restrictSet, ofBoundedCharge_apply]
  exact μ.toBoundedCharge.restrictSet_apply hA hs

@[simp, grind =]
theorem restrictSet_apply_univ (μ : BoundedAddContent X) (A : Set X) :
    μ.restrictSet A Set.univ = μ A := by
  rw [restrictSet, ofBoundedCharge_apply]
  exact μ.toBoundedCharge.restrictSet_apply_univ A

theorem restrictSet_eq_self (μ : BoundedAddContent X) {A s : Set X}
    (hA : MeasurableSet A) (hs : MeasurableSet s) (hsA : s ⊆ A) :
    μ.restrictSet A s = μ s := by
  rw [restrictSet, ofBoundedCharge_apply]
  exact μ.toBoundedCharge.restrictSet_eq_self hA hs hsA

theorem restrictSet_nonneg {μ : BoundedAddContent X} (hμ : 0 ≤ μ) (A : Set X) :
    0 ≤ μ.restrictSet A :=
  ofBoundedCharge_nonneg_iff.mpr
    (BoundedCharge.restrictSet_nonneg (toBoundedCharge_nonneg_iff.mpr hμ) A)

theorem restrictSet_posPart (μ : BoundedAddContent X) {A : Set X} (hA : MeasurableSet A) :
    (μ.restrictSet A).posPart = μ.posPart.restrictSet A := by
  ext s _
  have h := μ.toBoundedCharge.restrictSet_posPart hA
  change (μ.restrictSet A).posPart.toBoundedCharge s = (μ.posPart.restrictSet A).toBoundedCharge s
  rw [toBoundedCharge_posPart, toBoundedCharge_restrictSet, toBoundedCharge_restrictSet,
    toBoundedCharge_posPart, h]

theorem restrictSet_negPart (μ : BoundedAddContent X) {A : Set X} (hA : MeasurableSet A) :
    (μ.restrictSet A).negPart = μ.negPart.restrictSet A := by
  ext s _
  have h := μ.toBoundedCharge.restrictSet_negPart hA
  change (μ.restrictSet A).negPart.toBoundedCharge s = (μ.negPart.restrictSet A).toBoundedCharge s
  rw [toBoundedCharge_negPart, toBoundedCharge_restrictSet, toBoundedCharge_restrictSet,
    toBoundedCharge_negPart, h]

theorem restrictSet_totalVar (μ : BoundedAddContent X) {A : Set X} (hA : MeasurableSet A) :
    (μ.restrictSet A).totalVar = μ.totalVar.restrictSet A := by
  ext s _
  have h := μ.toBoundedCharge.restrictSet_totalVariation hA
  change (μ.restrictSet A).totalVar.toBoundedCharge s = (μ.totalVar.restrictSet A).toBoundedCharge s
  rw [toBoundedCharge_totalVar, toBoundedCharge_restrictSet, toBoundedCharge_restrictSet,
    toBoundedCharge_totalVar, h]

theorem norm_restrictSet_eq_totalVar (μ : BoundedAddContent X) {A : Set X}
    (hA : MeasurableSet A) : ‖μ.restrictSet A‖ = μ.totalVar A := by
  rw [← norm_toBoundedCharge, toBoundedCharge_restrictSet, totalVar, ofBoundedCharge_apply]
  exact μ.toBoundedCharge.norm_restrictSet_eq_totalVariation hA

theorem norm_restrictSet_le (μ : BoundedAddContent X) (A : Set X) : ‖μ.restrictSet A‖ ≤ ‖μ‖ := by
  rw [← norm_toBoundedCharge, ← norm_toBoundedCharge, toBoundedCharge_restrictSet]
  exact μ.toBoundedCharge.norm_restrictSet_le A

theorem norm_restrictSet_eq_of_nonneg {μ : BoundedAddContent X} (hμ : 0 ≤ μ) (A : Set X) :
    ‖μ.restrictSet A‖ = μ A := by
  rw [← norm_toBoundedCharge, toBoundedCharge_restrictSet]
  exact BoundedCharge.norm_restrictSet_eq_of_nonneg (toBoundedCharge_nonneg_iff.mpr hμ) A

/-- Restrict a bounded additive content `μ` on `X` to a measurable subset `A : Set X`, yielding
a `BoundedAddContent A` on the subtype `A`. -/
def restrictSubtype (μ : BoundedAddContent X) {A : Set X} (hA : MeasurableSet A) :
    BoundedAddContent A :=
  ofBoundedCharge (μ.toBoundedCharge.restrictSubtype hA)

@[simp]
theorem toBoundedCharge_restrictSubtype (μ : BoundedAddContent X) {A : Set X}
    (hA : MeasurableSet A) :
    (μ.restrictSubtype hA).toBoundedCharge = μ.toBoundedCharge.restrictSubtype hA :=
  toBoundedCharge_ofBoundedCharge _

@[simp, grind =]
theorem restrictSubtype_apply (μ : BoundedAddContent X) {A : Set X} (hA : MeasurableSet A)
    (t : Set A) :
    μ.restrictSubtype hA t = μ (Subtype.val '' t) := by
  rw [restrictSubtype, ofBoundedCharge_apply]
  exact μ.toBoundedCharge.restrictSubtype_apply hA t

theorem restrictSubtype_apply_univ (μ : BoundedAddContent X) {A : Set X} (hA : MeasurableSet A) :
    μ.restrictSubtype hA Set.univ = μ A := by
  rw [restrictSubtype, ofBoundedCharge_apply]
  exact μ.toBoundedCharge.restrictSubtype_apply_univ hA

theorem restrictSubtype_nonneg {μ : BoundedAddContent X} (hμ : 0 ≤ μ) {A : Set X}
    (hA : MeasurableSet A) :
    0 ≤ μ.restrictSubtype hA :=
  ofBoundedCharge_nonneg_iff.mpr
    (BoundedCharge.restrictSubtype_nonneg (toBoundedCharge_nonneg_iff.mpr hμ) hA)

/-- Extend a bounded additive content `ν` on a subset `A : Set X` to `BoundedAddContent X` by
pulling back measurable sets along `Subtype.val : A → X`. -/
def extendSubtype {A : Set X} (ν : BoundedAddContent A) : BoundedAddContent X :=
  ofBoundedCharge (BoundedCharge.extendSubtype ν.toBoundedCharge)

@[simp]
theorem toBoundedCharge_extendSubtype {A : Set X} (ν : BoundedAddContent A) :
    (extendSubtype ν).toBoundedCharge = BoundedCharge.extendSubtype ν.toBoundedCharge :=
  toBoundedCharge_ofBoundedCharge _

@[simp, grind =]
theorem extendSubtype_apply {A : Set X} (ν : BoundedAddContent A) {s : Set X}
    (hs : MeasurableSet s) :
    extendSubtype ν s = ν (Subtype.val ⁻¹' s) := by
  rw [extendSubtype, ofBoundedCharge_apply]
  exact BoundedCharge.extendSubtype_apply ν.toBoundedCharge hs

theorem extendSubtype_apply_univ {A : Set X} (ν : BoundedAddContent A) :
    extendSubtype ν Set.univ = ν Set.univ := by
  rw [extendSubtype, ofBoundedCharge_apply]
  exact BoundedCharge.extendSubtype_apply_univ ν.toBoundedCharge

theorem extendSubtype_nonneg {A : Set X} {ν : BoundedAddContent A} (hν : 0 ≤ ν) :
    0 ≤ extendSubtype ν :=
  ofBoundedCharge_nonneg_iff.mpr
    (BoundedCharge.extendSubtype_nonneg (toBoundedCharge_nonneg_iff.mpr hν))

@[simp, grind =]
theorem extendSubtype_restrictSubtype (μ : BoundedAddContent X) {A : Set X}
    (hA : MeasurableSet A) :
    extendSubtype (μ.restrictSubtype hA) = μ.restrictSet A := by
  ext s _
  have h := μ.toBoundedCharge.extendSubtype_restrictSubtype hA
  change (extendSubtype (μ.restrictSubtype hA)).toBoundedCharge s =
    (μ.restrictSet A).toBoundedCharge s
  rw [toBoundedCharge_extendSubtype, toBoundedCharge_restrictSubtype,
    toBoundedCharge_restrictSet, h]

@[simp, grind =]
theorem restrictSubtype_extendSubtype {A : Set X} (hA : MeasurableSet A)
    (ν : BoundedAddContent A) :
    (extendSubtype ν).restrictSubtype hA = ν := by
  ext t _
  have h := BoundedCharge.restrictSubtype_extendSubtype hA ν.toBoundedCharge
  change ((extendSubtype ν).restrictSubtype hA).toBoundedCharge t = ν.toBoundedCharge t
  rw [toBoundedCharge_restrictSubtype, toBoundedCharge_extendSubtype, h]

/-- Extending a content on a subtype preserves its total-variation norm:
`‖extendSubtype ν‖ = ‖ν‖`. -/
theorem norm_extendSubtype {A : Set X} (ν : BoundedAddContent A) :
    ‖extendSubtype ν‖ = ‖ν‖ := by
  rw [← norm_toBoundedCharge, ← norm_toBoundedCharge, toBoundedCharge_extendSubtype]
  exact BoundedCharge.norm_extendSubtype ν.toBoundedCharge

theorem norm_restrictSubtype_eq_totalVar (μ : BoundedAddContent X) {A : Set X}
    (hA : MeasurableSet A) : ‖μ.restrictSubtype hA‖ = μ.totalVar A := by
  rw [← norm_toBoundedCharge, toBoundedCharge_restrictSubtype, totalVar, ofBoundedCharge_apply]
  exact μ.toBoundedCharge.norm_restrictSubtype_eq_totalVariation hA

theorem norm_restrictSubtype_le (μ : BoundedAddContent X) {A : Set X} (hA : MeasurableSet A) :
    ‖μ.restrictSubtype hA‖ ≤ ‖μ‖ := by
  rw [← norm_toBoundedCharge, ← norm_toBoundedCharge, toBoundedCharge_restrictSubtype]
  exact μ.toBoundedCharge.norm_restrictSubtype_le hA

theorem norm_restrictSubtype_eq_of_nonneg {μ : BoundedAddContent X} (hμ : 0 ≤ μ) {A : Set X}
    (hA : MeasurableSet A) : ‖μ.restrictSubtype hA‖ = μ A := by
  rw [← norm_toBoundedCharge, toBoundedCharge_restrictSubtype]
  exact BoundedCharge.norm_restrictSubtype_eq_of_nonneg (toBoundedCharge_nonneg_iff.mpr hμ) hA

end RestrictExtend

end BoundedAddContent

end PaperLib.MeasureTheory
