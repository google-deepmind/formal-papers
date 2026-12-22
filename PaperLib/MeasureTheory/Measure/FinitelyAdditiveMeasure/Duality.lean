module

public import PaperLib.MeasureTheory.Measure.FinitelyAdditiveMeasure.Basic
public import PaperLib.MeasureTheory.Function.BoundedBorelMap
public import PaperLib.MeasureTheory.Measure.FinitelyAdditive.Integral
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Function.SimpleFunc
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Defs
public import TauCeti.MeasureTheory.Integral.AddContent

import PaperLib.MeasureTheory.Measure.FinitelyAdditive.MarkovKernel

/-!
# Bounded Measurable Functions, Dunford–Schwartz Duality, and Šidak's Existence Theorem

Develops the Banach-algebra wrapper `PaperLib.MeasureTheory.BoundedMeasurableFun X` factored onto
the canonical `_root_.MeasureTheory.BoundedBorelMap X ℝ`, charge integration
(`BoundedAddContent.baIntegral`) and the Dunford–Schwartz isometric isomorphism
`BoundedAddContent.rieszDualEquiv` factored onto `BoundedCharge.dualEquiv`, and the dual Markov
operators (`markovFuncOp`, `markovContentOp`) and Šidak's invariant-probability existence theorem
factored onto `PaperLib.MeasureTheory.FinitelyAdditiveSubMarkovKernel.ofKernel`.

## Main declarations

- **Bounded measurable functions ($B(X, \Sigma)$) and canonical bridge**:
  `PaperLib.MeasureTheory.BoundedMeasurableFun`,
  `PaperLib.MeasureTheory.BoundedMeasurableFun.toBoundedBorelMap`,
  `PaperLib.MeasureTheory.BoundedMeasurableFun.ofBoundedBorelMap`,
  `PaperLib.MeasureTheory.BoundedMeasurableFun.toBoundedBorelMapₗᵢ`,
  `PaperLib.MeasureTheory.BoundedMeasurableFun.instNormedAddCommGroup`,
  `PaperLib.MeasureTheory.BoundedMeasurableFun.instNormedSpace`,
  `PaperLib.MeasureTheory.BoundedMeasurableFun.instCompleteSpace`,
  `PaperLib.MeasureTheory.BoundedMeasurableFun.instCommRing`,
  `PaperLib.MeasureTheory.BoundedMeasurableFun.instAlgebra`,
  `PaperLib.MeasureTheory.BoundedMeasurableFun.indicator`,
  `PaperLib.MeasureTheory.BoundedMeasurableFun.const`,
  `PaperLib.MeasureTheory.BoundedMeasurableFun.ofSimpleFunc`,
  `PaperLib.MeasureTheory.BoundedMeasurableFun.denseRange_ofSimpleFunc`.
- **Charge integration and Dunford–Schwartz duality**:
  `PaperLib.MeasureTheory.BoundedAddContent.baIntegral`,
  `PaperLib.MeasureTheory.BoundedAddContent.baIntegral_ofMeasure`,
  `PaperLib.MeasureTheory.BoundedAddContent.toDual`,
  `PaperLib.MeasureTheory.BoundedAddContent.ofDual`,
  `PaperLib.MeasureTheory.BoundedAddContent.norm_toDual`,
  `PaperLib.MeasureTheory.BoundedAddContent.rieszDualEquiv`.
- **Markov operators and Šidak's existence theorem**:
  `PaperLib.MeasureTheory.BoundedAddContent.markovFuncOp`,
  `PaperLib.MeasureTheory.BoundedAddContent.markovContentOp`,
  `PaperLib.MeasureTheory.BoundedAddContent.baIntegral_markovFuncOp`,
  `PaperLib.MeasureTheory.BoundedAddContent.markovContentOp_ofMeasure`,
  `PaperLib.MeasureTheory.BoundedAddContent.IsCountablyAdditive.markovContentOp`,
  `PaperLib.MeasureTheory.BoundedAddContent.markovProbInvariantSet`,
  `PaperLib.MeasureTheory.BoundedAddContent.nonempty_markovProbInvariantSet`.

## References

- N. Dunford and J. T. Schwartz, *Linear Operators. Part I*, John Wiley & Sons, 1988,
  ISBN `0-471-60848-3`.
- K. P. S. Bhaskara Rao and M. Bhaskara Rao, *Theory of Charges*, Academic Press, 1983,
  `doi:10.1016/s0079-8169(09)x6004-6`.
- C. D. Aliprantis and K. C. Border, *Infinite Dimensional Analysis*, Springer, 2006,
  `doi:10.1007/3-540-29587-9`.
- Z. Šidák, *Integral representations for transition probabilities of Markov chains with a general
  state space*, Czechoslovak Math. J. **12** (1962), 492–522,
  `doi:10.21136/cmj.1962.100535`.
* Alexander I. Zhdanok, *General Markov Chains: Cycles of Finitely Additive Measures and
  Classical Cycles of States*, arXiv:2012.04547 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal Function

namespace PaperLib.MeasureTheory

/-- The real Banach algebra $B(X, \Sigma)$ of uniformly bounded $\Sigma$-measurable functions
$X \to \mathbb{R}$ on a measurable space $(X, \Sigma)$, equipped with pointwise operations and
the supremum norm. -/
structure BoundedMeasurableFun (X : Type*) [MeasurableSpace X] where
  /-- The underlying real-valued function. -/
  toFun : X → ℝ
  /-- Measurability of the underlying function. -/
  measurable' : Measurable toFun
  /-- Uniform bound on `|toFun x|` over `x : X`. -/
  bounded' : ∃ C : ℝ, ∀ x, |toFun x| ≤ C

namespace BoundedMeasurableFun

section Basics

variable {X : Type*} [MeasurableSpace X]

instance instFunLike : FunLike (BoundedMeasurableFun X) X ℝ where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

/-- Two bounded measurable functions are equal iff they agree at every point. -/
@[ext]
theorem ext {f g : BoundedMeasurableFun X} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

@[fun_prop]
protected theorem measurable (f : BoundedMeasurableFun X) : Measurable f :=
  f.measurable'

protected theorem bounded (f : BoundedMeasurableFun X) : ∃ C : ℝ, ∀ x, |f x| ≤ C :=
  f.bounded'

theorem exists_nonneg_bound (f : BoundedMeasurableFun X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C :=
  let ⟨C, hC⟩ := f.bounded'
  ⟨max C 0, le_max_right _ _, fun x ↦ (hC x).trans (le_max_left _ _)⟩

/-- View a `BoundedMeasurableFun X` as a canonical `_root_.MeasureTheory.BoundedBorelMap X ℝ`. -/
@[expose] def toBoundedBorelMap (f : BoundedMeasurableFun X) :
    _root_.MeasureTheory.BoundedBorelMap X ℝ :=
  _root_.MeasureTheory.BoundedBorelMap.ofFunction f.toFun f.measurable' f.exists_nonneg_bound

/-- View a canonical `_root_.MeasureTheory.BoundedBorelMap X ℝ` as a `BoundedMeasurableFun X`. -/
@[expose] def ofBoundedBorelMap (f : _root_.MeasureTheory.BoundedBorelMap X ℝ) :
    BoundedMeasurableFun X :=
  ⟨f, f.measurable, ⟨‖f‖, fun x ↦ f.abs_apply_le_norm x⟩⟩

@[simp, grind =]
theorem toBoundedBorelMap_apply (f : BoundedMeasurableFun X) (x : X) :
    f.toBoundedBorelMap x = f x := by
  rw [toBoundedBorelMap, _root_.MeasureTheory.BoundedBorelMap.ofFunction_apply]
  rfl

@[simp, grind =]
theorem ofBoundedBorelMap_apply (f : _root_.MeasureTheory.BoundedBorelMap X ℝ) (x : X) :
    ofBoundedBorelMap f x = f x := rfl

@[simp]
theorem ofBoundedBorelMap_toBoundedBorelMap (f : BoundedMeasurableFun X) :
    ofBoundedBorelMap f.toBoundedBorelMap = f :=
  ext fun x ↦ by simp

@[simp]
theorem toBoundedBorelMap_ofBoundedBorelMap (f : _root_.MeasureTheory.BoundedBorelMap X ℝ) :
    (ofBoundedBorelMap f).toBoundedBorelMap = f :=
  _root_.MeasureTheory.BoundedBorelMap.ext fun x ↦ by simp

/-- Bundle a measurable function with a uniform bound as a `BoundedMeasurableFun X`. -/
@[expose] def ofFun (f : X → ℝ) (hf : Measurable f) (hbdd : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    BoundedMeasurableFun X :=
  ⟨f, hf, hbdd⟩

@[simp, grind =]
theorem ofFun_apply (f : X → ℝ) (hf : Measurable f)
    (hbdd : ∃ C : ℝ, ∀ x, |f x| ≤ C) (x : X) :
    ofFun f hf hbdd x = f x := rfl

/-- Constant real function as a `BoundedMeasurableFun X`. -/
@[expose] def const (c : ℝ) : BoundedMeasurableFun X where
  toFun := fun _ ↦ c
  measurable' := measurable_const
  bounded' := ⟨|c|, fun _ ↦ le_rfl⟩

@[simp, grind =]
theorem const_apply (c : ℝ) (x : X) : (const c : BoundedMeasurableFun X) x = c := rfl

/-- Indicator function $\mathbf{1}_s$ of a measurable set `s` in `BoundedMeasurableFun X`. -/
def indicator (s : Set X) (hs : MeasurableSet s) : BoundedMeasurableFun X :=
  ofBoundedBorelMap (PaperLib.MeasureTheory.BoundedBorelMap.indicator s hs)

@[simp, grind =]
theorem indicator_apply (s : Set X) (hs : MeasurableSet s) (x : X) :
    indicator s hs x = s.indicator 1 x := by
  rw [indicator, ofBoundedBorelMap_apply,
    PaperLib.MeasureTheory.BoundedBorelMap.indicator_apply]

theorem indicator_apply_of_mem {s : Set X} (hs : MeasurableSet s) {x : X} (hx : x ∈ s) :
    indicator s hs x = 1 := by
  simp [hx]

theorem indicator_apply_of_notMem {s : Set X} (hs : MeasurableSet s) {x : X} (hx : x ∉ s) :
    indicator s hs x = 0 := by
  simp [hx]

@[simp]
theorem toBoundedBorelMap_indicator (s : Set X) (hs : MeasurableSet s) :
    (indicator s hs).toBoundedBorelMap =
      PaperLib.MeasureTheory.BoundedBorelMap.indicator s hs := by
  rw [indicator, toBoundedBorelMap_ofBoundedBorelMap]

@[simp]
theorem toBoundedBorelMap_const (c : ℝ) :
    (const c : BoundedMeasurableFun X).toBoundedBorelMap =
      _root_.MeasureTheory.BoundedBorelMap.const c :=
  _root_.MeasureTheory.BoundedBorelMap.ext fun _ ↦ by simp

end Basics

section Algebra

variable {X : Type*} [MeasurableSpace X]

instance instZero : Zero (BoundedMeasurableFun X) := ⟨const 0⟩

instance instOne : One (BoundedMeasurableFun X) := ⟨const 1⟩

instance instAdd : Add (BoundedMeasurableFun X) where
  add f g :=
    ⟨f + g, f.measurable.add g.measurable,
      ⟨f.bounded.choose + g.bounded.choose, fun x ↦ (abs_add_le _ _).trans
        (add_le_add (f.bounded.choose_spec x) (g.bounded.choose_spec x))⟩⟩

instance instNeg : Neg (BoundedMeasurableFun X) where
  neg f :=
    ⟨-f, f.measurable.neg,
      ⟨f.bounded.choose, fun x ↦ by simpa using f.bounded.choose_spec x⟩⟩

instance instSub : Sub (BoundedMeasurableFun X) where
  sub f g :=
    ⟨f - g, f.measurable.sub g.measurable,
      ⟨f.bounded.choose + g.bounded.choose, fun x ↦ (abs_sub _ _).trans
        (add_le_add (f.bounded.choose_spec x) (g.bounded.choose_spec x))⟩⟩

instance instMul : Mul (BoundedMeasurableFun X) where
  mul f g :=
    ⟨f * g, f.measurable.mul g.measurable,
      ⟨f.exists_nonneg_bound.choose * g.exists_nonneg_bound.choose, fun x ↦ by
        rw [Pi.mul_apply, abs_mul]
        exact mul_le_mul (f.exists_nonneg_bound.choose_spec.2 x)
          (g.exists_nonneg_bound.choose_spec.2 x) (abs_nonneg _)
          f.exists_nonneg_bound.choose_spec.1⟩⟩

instance instSMulNat : SMul ℕ (BoundedMeasurableFun X) where
  smul n f :=
    ⟨fun x ↦ (n : ℝ) * f x, measurable_const.mul f.measurable,
      ⟨(n : ℝ) * f.bounded.choose, fun x ↦ by
        rw [abs_mul, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_left (f.bounded.choose_spec x) (Nat.cast_nonneg n)⟩⟩

instance instSMulInt : SMul ℤ (BoundedMeasurableFun X) where
  smul z f :=
    ⟨fun x ↦ (z : ℝ) * f x, measurable_const.mul f.measurable,
      ⟨|(z : ℝ)| * f.bounded.choose, fun x ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (f.bounded.choose_spec x) (abs_nonneg _)⟩⟩

instance instSMulReal : SMul ℝ (BoundedMeasurableFun X) where
  smul c f :=
    ⟨fun x ↦ c * f x, measurable_const.mul f.measurable,
      ⟨|c| * f.bounded.choose, fun x ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (f.bounded.choose_spec x) (abs_nonneg c)⟩⟩

instance instPowNat : Pow (BoundedMeasurableFun X) ℕ where
  pow f n :=
    ⟨fun x ↦ f x ^ n, f.measurable.pow_const n,
      ⟨f.exists_nonneg_bound.choose ^ n, fun x ↦ by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (f.exists_nonneg_bound.choose_spec.2 x) n⟩⟩

instance instNatCast : NatCast (BoundedMeasurableFun X) := ⟨fun n ↦ const n⟩

instance instIntCast : IntCast (BoundedMeasurableFun X) := ⟨fun z ↦ const z⟩

@[simp, grind =]
theorem zero_apply (x : X) : (0 : BoundedMeasurableFun X) x = 0 := rfl

@[simp, grind =]
theorem one_apply (x : X) : (1 : BoundedMeasurableFun X) x = 1 := rfl

@[simp, grind =]
theorem add_apply (f g : BoundedMeasurableFun X) (x : X) : (f + g) x = f x + g x := rfl

@[simp, grind =]
theorem neg_apply (f : BoundedMeasurableFun X) (x : X) : (-f) x = -f x := rfl

@[simp, grind =]
theorem sub_apply (f g : BoundedMeasurableFun X) (x : X) : (f - g) x = f x - g x := rfl

@[simp, grind =]
theorem mul_apply (f g : BoundedMeasurableFun X) (x : X) : (f * g) x = f x * g x := rfl

@[simp, grind =]
theorem smul_apply (c : ℝ) (f : BoundedMeasurableFun X) (x : X) : (c • f) x = c * f x := rfl

@[simp, grind =]
theorem pow_apply (f : BoundedMeasurableFun X) (n : ℕ) (x : X) : (f ^ n) x = f x ^ n := rfl

instance instCommRing : CommRing (BoundedMeasurableFun X) where
  nsmul := (· • ·)
  zsmul := (· • ·)
  npow n f := f ^ n
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  nsmul_zero _ := ext fun _ ↦ by
    change ((0 : ℕ) : ℝ) * _ = 0
    simp
  nsmul_succ n _ := ext fun _ ↦ by
    change ((n + 1 : ℕ) : ℝ) * _ = ((n : ℕ) : ℝ) * _ + _
    push_cast
    ring
  zsmul_zero' _ := ext fun _ ↦ by
    change ((0 : ℤ) : ℝ) * _ = 0
    simp
  zsmul_succ' n _ := ext fun _ ↦ by
    change ((Int.ofNat n.succ : ℤ) : ℝ) * _ = ((Int.ofNat n : ℤ) : ℝ) * _ + _
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]
    push_cast
    ring
  zsmul_neg' n _ := ext fun _ ↦ by
    change ((Int.negSucc n : ℤ) : ℝ) * _ = -(((Int.ofNat n.succ : ℤ) : ℝ) * _)
    rw [Int.ofNat_eq_natCast, Int.cast_negSucc]
    push_cast
    ring
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _
  left_distrib _ _ _ := ext fun _ ↦ left_distrib _ _ _
  right_distrib _ _ _ := ext fun _ ↦ right_distrib _ _ _
  zero_mul _ := ext fun _ ↦ zero_mul _
  mul_zero _ := ext fun _ ↦ mul_zero _
  mul_assoc _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  one_mul _ := ext fun _ ↦ one_mul _
  mul_one _ := ext fun _ ↦ mul_one _
  npow_zero _ := ext fun _ ↦ pow_zero _
  npow_succ _ _ := ext fun _ ↦ pow_succ _ _
  natCast_zero := ext fun _ ↦ Nat.cast_zero
  natCast_succ n := ext fun _ ↦ Nat.cast_succ n
  intCast_ofNat _ := ext fun _ ↦ Int.cast_natCast _
  intCast_negSucc _ := ext fun _ ↦ Int.cast_negSucc _
  mul_comm _ _ := ext fun _ ↦ mul_comm _ _

instance instAlgebra : Algebra ℝ (BoundedMeasurableFun X) where
  algebraMap :=
    { toFun := const
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl }
  commutes' _ _ := ext fun _ ↦ mul_comm _ _
  smul_def' _ _ := ext fun _ ↦ rfl

@[simp, grind =]
theorem algebraMap_apply (c : ℝ) (x : X) :
    algebraMap ℝ (BoundedMeasurableFun X) c x = c := rfl

theorem algebraMap_eq_const (c : ℝ) :
    algebraMap ℝ (BoundedMeasurableFun X) c = const c := rfl

theorem const_eq_smul_one (c : ℝ) : (const c : BoundedMeasurableFun X) = c • 1 := by
  ext x
  simp

@[simp]
theorem toBoundedBorelMap_zero :
    (0 : BoundedMeasurableFun X).toBoundedBorelMap = 0 :=
  _root_.MeasureTheory.BoundedBorelMap.ext fun _ ↦ by simp

@[simp]
theorem toBoundedBorelMap_one :
    (1 : BoundedMeasurableFun X).toBoundedBorelMap = 1 :=
  _root_.MeasureTheory.BoundedBorelMap.ext fun _ ↦ by simp

@[simp]
theorem toBoundedBorelMap_add (f g : BoundedMeasurableFun X) :
    (f + g).toBoundedBorelMap = f.toBoundedBorelMap + g.toBoundedBorelMap :=
  _root_.MeasureTheory.BoundedBorelMap.ext fun _ ↦ by simp

@[simp]
theorem toBoundedBorelMap_neg (f : BoundedMeasurableFun X) :
    (-f).toBoundedBorelMap = -f.toBoundedBorelMap :=
  _root_.MeasureTheory.BoundedBorelMap.ext fun _ ↦ by simp

@[simp]
theorem toBoundedBorelMap_sub (f g : BoundedMeasurableFun X) :
    (f - g).toBoundedBorelMap = f.toBoundedBorelMap - g.toBoundedBorelMap :=
  _root_.MeasureTheory.BoundedBorelMap.ext fun _ ↦ by simp

@[simp]
theorem toBoundedBorelMap_smul (c : ℝ) (f : BoundedMeasurableFun X) :
    (c • f).toBoundedBorelMap = c • f.toBoundedBorelMap :=
  _root_.MeasureTheory.BoundedBorelMap.ext fun _ ↦ by simp

@[simp, grind =]
theorem finset_sum_apply {ι : Type*} (I : Finset ι) (f : ι → BoundedMeasurableFun X) (x : X) :
    (∑ i ∈ I, f i) x = ∑ i ∈ I, f i x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]

@[simp]
theorem indicator_empty : indicator (∅ : Set X) MeasurableSet.empty = 0 := by
  ext x
  simp

@[simp]
theorem indicator_univ : indicator (Set.univ : Set X) MeasurableSet.univ = 1 := by
  ext x
  simp

theorem indicator_union_of_disjoint {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hdisj : Disjoint s t) :
    indicator (s ∪ t) (hs.union ht) = indicator s hs + indicator t ht := by
  ext x
  simp [Set.indicator_union_of_disjoint hdisj]

theorem indicator_compl (s : Set X) (hs : MeasurableSet s) :
    indicator sᶜ hs.compl = 1 - indicator s hs := by
  ext x
  by_cases hx : x ∈ s <;> simp [hx]

end Algebra

section NormedComplete

variable {X : Type*} [MeasurableSpace X]

instance instNormedAddCommGroup : NormedAddCommGroup (BoundedMeasurableFun X) where
  toAddCommGroup := instCommRing.toAddCommGroup
  norm f := ‖f.toBoundedBorelMap‖
  dist f g := ‖(-f + g).toBoundedBorelMap‖
  dist_self f := by rw [neg_add_cancel, toBoundedBorelMap_zero, norm_zero]
  dist_comm f g := by
    rw [show -f + g = -(-g + f) by abel, toBoundedBorelMap_neg, norm_neg]
  dist_triangle f g h := by
    rw [show -f + h = (-f + g) + (-g + h) by abel, toBoundedBorelMap_add]
    exact norm_add_le _ _
  dist_eq _ _ := rfl
  eq_of_dist_eq_zero {f g} h := by
    have h0 : (-f + g).toBoundedBorelMap = 0 := norm_eq_zero.mp h
    refine ext fun x ↦ ?_
    have hx := DFunLike.congr_fun h0 x
    rw [toBoundedBorelMap_apply, add_apply, neg_apply,
      _root_.MeasureTheory.BoundedBorelMap.zero_apply] at hx
    linarith

theorem norm_toBoundedBorelMap (f : BoundedMeasurableFun X) :
    ‖f.toBoundedBorelMap‖ = ‖f‖ := rfl

@[simp]
theorem norm_ofBoundedBorelMap (f : _root_.MeasureTheory.BoundedBorelMap X ℝ) :
    ‖ofBoundedBorelMap f‖ = ‖f‖ := by
  rw [← norm_toBoundedBorelMap, toBoundedBorelMap_ofBoundedBorelMap]

theorem norm_def (f : BoundedMeasurableFun X) : ‖f‖ = ⨆ x, |f x| := by
  rw [← norm_toBoundedBorelMap, _root_.MeasureTheory.BoundedBorelMap.norm_eq_iSup_norm]
  simp [Real.norm_eq_abs]

theorem norm_eq_sSup (f : BoundedMeasurableFun X) :
    ‖f‖ = sSup (Set.range fun x ↦ |f x|) := by
  rw [← norm_toBoundedBorelMap, _root_.MeasureTheory.BoundedBorelMap.norm_eq_sSup]
  simp

theorem abs_apply_le_norm (f : BoundedMeasurableFun X) (x : X) : |f x| ≤ ‖f‖ := by
  rw [← norm_toBoundedBorelMap, ← toBoundedBorelMap_apply]
  exact f.toBoundedBorelMap.abs_apply_le_norm x

theorem norm_le {f : BoundedMeasurableFun X} {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ x, |f x| ≤ C := by
  rw [← norm_toBoundedBorelMap, _root_.MeasureTheory.BoundedBorelMap.norm_le hC]
  simp_rw [toBoundedBorelMap_apply, Real.norm_eq_abs]

instance instSubsingleton [IsEmpty X] : Subsingleton (BoundedMeasurableFun X) :=
  ⟨fun _ _ ↦ ext isEmptyElim⟩

theorem norm_eq_zero_of_empty [IsEmpty X] (f : BoundedMeasurableFun X) : ‖f‖ = 0 := by
  simp [Subsingleton.elim f 0]

theorem norm_const_le (c : ℝ) : ‖(const c : BoundedMeasurableFun X)‖ ≤ |c| :=
  (norm_le (abs_nonneg c)).2 fun _ ↦ le_rfl

theorem norm_const [Nonempty X] (c : ℝ) : ‖(const c : BoundedMeasurableFun X)‖ = |c| := by
  rw [← norm_toBoundedBorelMap, toBoundedBorelMap_const,
    _root_.MeasureTheory.BoundedBorelMap.norm_const, Real.norm_eq_abs]

theorem norm_indicator_le_one (s : Set X) (hs : MeasurableSet s) : ‖indicator s hs‖ ≤ 1 := by
  rw [← norm_toBoundedBorelMap, toBoundedBorelMap_indicator]
  exact PaperLib.MeasureTheory.BoundedBorelMap.norm_indicator_le s hs

theorem norm_indicator_eq_one {s : Set X} (hs : MeasurableSet s) (hne : s.Nonempty) :
    ‖indicator s hs‖ = 1 := by
  rw [← norm_toBoundedBorelMap, toBoundedBorelMap_indicator]
  exact PaperLib.MeasureTheory.BoundedBorelMap.norm_indicator_eq_one hs hne

instance instNormedSpace : NormedSpace ℝ (BoundedMeasurableFun X) where
  toModule := Algebra.toModule
  norm_smul_le c f := by
    change ‖(c • f).toBoundedBorelMap‖ ≤ ‖c‖ * ‖f.toBoundedBorelMap‖
    rw [toBoundedBorelMap_smul]
    exact norm_smul_le c f.toBoundedBorelMap

/-- Canonical linear isometric isomorphism
`BoundedMeasurableFun X ≃ₗᵢ[ℝ] _root_.MeasureTheory.BoundedBorelMap X ℝ`. -/
def toBoundedBorelMapₗᵢ :
    BoundedMeasurableFun X ≃ₗᵢ[ℝ] _root_.MeasureTheory.BoundedBorelMap X ℝ where
  toFun := toBoundedBorelMap
  invFun := ofBoundedBorelMap
  map_add' := toBoundedBorelMap_add
  map_smul' := toBoundedBorelMap_smul
  left_inv := ofBoundedBorelMap_toBoundedBorelMap
  right_inv := toBoundedBorelMap_ofBoundedBorelMap
  norm_map' := norm_toBoundedBorelMap

@[simp, grind =]
theorem toBoundedBorelMapₗᵢ_apply (f : BoundedMeasurableFun X) :
    toBoundedBorelMapₗᵢ f = f.toBoundedBorelMap := by
  rw [toBoundedBorelMapₗᵢ]; rfl

@[simp, grind =]
theorem toBoundedBorelMapₗᵢ_symm_apply (f : _root_.MeasureTheory.BoundedBorelMap X ℝ) :
    toBoundedBorelMapₗᵢ.symm f = ofBoundedBorelMap f := by
  rw [toBoundedBorelMapₗᵢ]; rfl

theorem tendsto_iff_tendstoUniformly {ι : Type*} {F : ι → BoundedMeasurableFun X}
    {f : BoundedMeasurableFun X} {l : Filter ι} :
    Tendsto F l (𝓝 f) ↔ TendstoUniformly (fun i ↦ ⇑(F i)) f l := by
  rw [toBoundedBorelMapₗᵢ.isometry.tendsto_nhds_iff,
    _root_.MeasureTheory.BoundedBorelMap.tendsto_iff_tendstoUniformly]
  have hF : (fun i ↦ ⇑((toBoundedBorelMapₗᵢ ∘ F) i)) = fun i ↦ ⇑(F i) := by
    funext i x; simp
  have hf : ⇑(toBoundedBorelMapₗᵢ f) = ⇑f := by funext x; simp
  rw [hF, hf]

/-- $B(X, \Sigma)$ is a real Banach space under the supremum norm. -/
instance instCompleteSpace : CompleteSpace (BoundedMeasurableFun X) :=
  toBoundedBorelMapₗᵢ.toIsometryEquiv.completeSpace_iff.mpr inferInstance

end NormedComplete

section OrderIntegrableSimple

variable {X : Type*} [MeasurableSpace X]

instance instPartialOrder : PartialOrder (BoundedMeasurableFun X) :=
  PartialOrder.lift (⇑) DFunLike.coe_injective

theorem le_iff {f g : BoundedMeasurableFun X} : f ≤ g ↔ ∀ x, f x ≤ g x := Iff.rfl

theorem nonneg_iff {f : BoundedMeasurableFun X} : 0 ≤ f ↔ ∀ x, 0 ≤ f x := Iff.rfl

@[simp]
theorem toBoundedBorelMap_le_iff {f g : BoundedMeasurableFun X} :
    f.toBoundedBorelMap ≤ g.toBoundedBorelMap ↔ f ≤ g := by
  simp [_root_.MeasureTheory.BoundedBorelMap.le_iff, le_iff]

@[simp]
theorem toBoundedBorelMap_nonneg_iff {f : BoundedMeasurableFun X} :
    0 ≤ f.toBoundedBorelMap ↔ 0 ≤ f := by
  simp [_root_.MeasureTheory.BoundedBorelMap.nonneg_iff, nonneg_iff]

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (BoundedMeasurableFun X) where
  add_le_add_left _ _ h c x := add_le_add_left (h x) (c x)

instance instIsOrderedModule : IsOrderedModule ℝ (BoundedMeasurableFun X) where
  smul_le_smul_of_nonneg_left _ hc _ _ h x := mul_le_mul_of_nonneg_left (h x) hc
  smul_le_smul_of_nonneg_right _ hf _ _ hc x := mul_le_mul_of_nonneg_right hc (hf x)

/-- Every bounded measurable function is Bochner integrable against any finite measure. -/
theorem integrable (f : BoundedMeasurableFun X) (ν : Measure X) [IsFiniteMeasure ν] :
    Integrable f ν := by
  have hcoe : ⇑f.toBoundedBorelMap = ⇑f := funext (toBoundedBorelMap_apply f)
  simpa [hcoe] using f.toBoundedBorelMap.integrable ν

/-- Embed a real simple function into `BoundedMeasurableFun X`. -/
def ofSimpleFunc : SimpleFunc X ℝ →ₗ[ℝ] BoundedMeasurableFun X where
  toFun g := ofBoundedBorelMap (PaperLib.MeasureTheory.SimpleFunc.toBoundedBorelMap g)
  map_add' _ _ := ext fun _ ↦ by simp
  map_smul' _ _ := ext fun _ ↦ by simp

@[simp, grind =]
theorem ofSimpleFunc_apply (g : SimpleFunc X ℝ) (x : X) : ofSimpleFunc g x = g x := by
  rw [ofSimpleFunc, LinearMap.coe_mk, AddHom.coe_mk, ofBoundedBorelMap_apply,
    PaperLib.MeasureTheory.SimpleFunc.toBoundedBorelMap_apply]

@[simp]
theorem toBoundedBorelMap_ofSimpleFunc (g : SimpleFunc X ℝ) :
    (ofSimpleFunc g).toBoundedBorelMap = PaperLib.MeasureTheory.SimpleFunc.toBoundedBorelMap g :=
  _root_.MeasureTheory.BoundedBorelMap.ext fun _ ↦ by simp

theorem ofSimpleFunc_piecewise_const_zero (s : Set X) (hs : MeasurableSet s) (c : ℝ) :
    ofSimpleFunc (SimpleFunc.piecewise s hs (SimpleFunc.const X c) (SimpleFunc.const X 0)) =
      c • indicator s hs := by
  ext x
  by_cases hx : x ∈ s <;> simp [SimpleFunc.piecewise_apply, hx]

/-- Simple functions are uniformly dense in $B(X, \Sigma)$. -/
theorem denseRange_ofSimpleFunc : DenseRange (ofSimpleFunc (X := X)) := by
  have hcomp : (ofSimpleFunc (X := X) : SimpleFunc X ℝ → BoundedMeasurableFun X) =
      toBoundedBorelMapₗᵢ.symm ∘ PaperLib.MeasureTheory.SimpleFunc.toBoundedBorelMapLM := by
    funext g; ext x; simp
  rw [hcomp]
  exact toBoundedBorelMapₗᵢ.symm.surjective.denseRange.comp
    PaperLib.MeasureTheory.SimpleFunc.denseRange_toBoundedBorelMapLM
    toBoundedBorelMapₗᵢ.symm.continuous

end OrderIntegrableSimple

end BoundedMeasurableFun

/-! ### 1. Charge Integration and Dunford–Schwartz Duality -/

namespace BoundedAddContent

open BoundedMeasurableFun

section ChargeIntegral

variable {X : Type*} [MeasurableSpace X]

/-- Continuous linear functional on $B(X, \Sigma)$ given by Dunford–Schwartz integration against a
bounded finitely additive signed measure $\mu \in \mathrm{ba}(X, \Sigma)$. -/
def toDual (μ : BoundedAddContent X) : StrongDual ℝ (BoundedMeasurableFun X) :=
  μ.toBoundedCharge.toDualCLM.comp
    BoundedMeasurableFun.toBoundedBorelMapₗᵢ.toLinearIsometry.toContinuousLinearMap

/-- Charge (Dunford–Schwartz) integral $\int_X f \, d\mu$ of $f \in B(X, \Sigma)$ with respect to
$\mu \in \mathrm{ba}(X, \Sigma)$. -/
def baIntegral (μ : BoundedAddContent X) (f : BoundedMeasurableFun X) : ℝ :=
  toDual μ f

@[simp, grind =]
theorem toDual_apply (μ : BoundedAddContent X) (f : BoundedMeasurableFun X) :
    toDual μ f = baIntegral μ f := by
  unfold baIntegral
  rfl

theorem baIntegral_eq_integral (μ : BoundedAddContent X) (f : BoundedMeasurableFun X) :
    baIntegral μ f = μ.toBoundedCharge.integral f.toBoundedBorelMap := by
  rw [baIntegral, toDual, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    toBoundedBorelMapₗᵢ_apply, BoundedCharge.toDualCLM_apply]

theorem baIntegral_ofSimpleFunc (μ : BoundedAddContent X) (g : SimpleFunc X ℝ) :
    baIntegral μ (ofSimpleFunc g) =
      μ.toAddContent.integralSimple isSetRing_measurableSet (fun _ hs ↦ hs) g := by
  rw [baIntegral_eq_integral, toBoundedBorelMap_ofSimpleFunc,
    BoundedCharge.integral_toBoundedBorelMap]
  simp only [AddContent.integralSimple_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [BoundedCharge.toAddContent_apply, toBoundedCharge_apply]
  rfl

theorem baIntegral_ofSimpleFunc_eq_sum (μ : BoundedAddContent X) (g : SimpleFunc X ℝ) :
    baIntegral μ (ofSimpleFunc g) = ∑ c ∈ g.range, μ (g ⁻¹' {c}) * c := by
  rw [baIntegral_eq_integral, toBoundedBorelMap_ofSimpleFunc,
    BoundedCharge.integral_toBoundedBorelMap_eq_sum]
  rfl

/-- Total-variation bound $|\int_X f \, d\mu| \le \|\mu\| \|f\|_\infty$. -/
theorem abs_baIntegral_le (μ : BoundedAddContent X) (f : BoundedMeasurableFun X) :
    |baIntegral μ f| ≤ ‖μ‖ * ‖f‖ := by
  rw [baIntegral_eq_integral, ← norm_toBoundedCharge, ← norm_toBoundedBorelMap]
  exact μ.toBoundedCharge.abs_integral_le _

theorem baIntegral_add_right (μ : BoundedAddContent X) (f g : BoundedMeasurableFun X) :
    baIntegral μ (f + g) = baIntegral μ f + baIntegral μ g :=
  (toDual μ).map_add f g

theorem baIntegral_smul_right (μ : BoundedAddContent X) (c : ℝ) (f : BoundedMeasurableFun X) :
    baIntegral μ (c • f) = c * baIntegral μ f :=
  (toDual μ).map_smul c f

theorem baIntegral_sub_right (μ : BoundedAddContent X) (f g : BoundedMeasurableFun X) :
    baIntegral μ (f - g) = baIntegral μ f - baIntegral μ g :=
  (toDual μ).map_sub f g

theorem baIntegral_neg_right (μ : BoundedAddContent X) (f : BoundedMeasurableFun X) :
    baIntegral μ (-f) = -baIntegral μ f :=
  (toDual μ).map_neg f

@[simp]
theorem baIntegral_zero_right (μ : BoundedAddContent X) :
    baIntegral μ 0 = 0 :=
  (toDual μ).map_zero

@[simp, grind =]
theorem baIntegral_indicator (μ : BoundedAddContent X) {s : Set X} (hs : MeasurableSet s) :
    baIntegral μ (indicator s hs) = μ s := by
  rw [baIntegral_eq_integral, toBoundedBorelMap_indicator, BoundedCharge.integral_indicator]
  rfl

@[simp, grind =]
theorem baIntegral_const (μ : BoundedAddContent X) (c : ℝ) :
    baIntegral μ (const c) = c * μ Set.univ := by
  rw [baIntegral_eq_integral, toBoundedBorelMap_const, BoundedCharge.integral_const]
  rfl

@[simp, grind =]
theorem baIntegral_one (μ : BoundedAddContent X) :
    baIntegral μ 1 = μ Set.univ := by
  rw [baIntegral_eq_integral, toBoundedBorelMap_one, BoundedCharge.integral_one]
  rfl

theorem baIntegral_add_left (μ ν : BoundedAddContent X) (f : BoundedMeasurableFun X) :
    baIntegral (μ + ν) f = baIntegral μ f + baIntegral ν f := by
  simp only [baIntegral_eq_integral, toBoundedCharge_add, BoundedCharge.add_integral]

theorem baIntegral_smul_left (c : ℝ) (μ : BoundedAddContent X) (f : BoundedMeasurableFun X) :
    baIntegral (c • μ) f = c * baIntegral μ f := by
  simp only [baIntegral_eq_integral, toBoundedCharge_smul, BoundedCharge.smul_integral]

theorem baIntegral_sub_left (μ ν : BoundedAddContent X) (f : BoundedMeasurableFun X) :
    baIntegral (μ - ν) f = baIntegral μ f - baIntegral ν f := by
  simp only [baIntegral_eq_integral, toBoundedCharge_sub, BoundedCharge.sub_integral]

@[simp]
theorem baIntegral_zero_left (f : BoundedMeasurableFun X) :
    baIntegral (0 : BoundedAddContent X) f = 0 := by
  simp only [baIntegral_eq_integral, toBoundedCharge_zero, BoundedCharge.zero_integral]

theorem baIntegral_nonneg {μ : BoundedAddContent X} (hμ : 0 ≤ μ)
    {f : BoundedMeasurableFun X} (hf : 0 ≤ f) :
    0 ≤ baIntegral μ f := by
  rw [baIntegral_eq_integral]
  exact BoundedCharge.integral_nonneg (toBoundedCharge_nonneg_iff.mpr hμ)
    (toBoundedBorelMap_nonneg_iff.mpr hf)

theorem baIntegral_mono {μ : BoundedAddContent X} (hμ : 0 ≤ μ)
    {f g : BoundedMeasurableFun X} (hfg : f ≤ g) :
    baIntegral μ f ≤ baIntegral μ g := by
  rw [baIntegral_eq_integral, baIntegral_eq_integral]
  exact BoundedCharge.integral_mono (toBoundedCharge_nonneg_iff.mpr hμ)
    (fun x ↦ by simpa using hfg x)

private lemma toBoundedCharge_ofMeasure (ν : Measure X) [IsFiniteMeasure ν] :
    (ofMeasure ν).toBoundedCharge = BoundedCharge.ofMeasure ν :=
  BoundedCharge.ext fun s hs ↦ by
    rw [toBoundedCharge_apply, ofMeasure_apply ν hs, BoundedCharge.ofMeasure_apply ν hs]

/-- For a finite positive measure `ν`, charge integration against `ofMeasure ν` coincides with
the Bochner integral. -/
theorem baIntegral_ofMeasure (ν : Measure X) [IsFiniteMeasure ν] (f : BoundedMeasurableFun X) :
    baIntegral (ofMeasure ν) f = ∫ x, f x ∂ν := by
  rw [baIntegral_eq_integral, toBoundedCharge_ofMeasure, BoundedCharge.integral_ofMeasure]
  exact integral_congr_ae (.of_forall fun x ↦ by simp)

end ChargeIntegral

section RieszDuality

variable {X : Type*} [MeasurableSpace X]

/-- Construct a `BoundedAddContent X` from a continuous linear functional
$\varphi \in B^*(X, \Sigma)$ by evaluating on measurable indicators
$E \mapsto \varphi(\mathbf{1}_E)$. -/
def ofDual (φ : StrongDual ℝ (BoundedMeasurableFun X)) : BoundedAddContent X :=
  ofBoundedCharge (BoundedCharge.dualEquiv.symm
    (φ.comp BoundedMeasurableFun.toBoundedBorelMapₗᵢ.symm.toLinearIsometry.toContinuousLinearMap))

@[simp, grind =]
theorem ofDual_apply (φ : StrongDual ℝ (BoundedMeasurableFun X))
    {s : Set X} (hs : MeasurableSet s) :
    ofDual φ s = φ (BoundedMeasurableFun.indicator s hs) := by
  rw [ofDual, ofBoundedCharge_apply, BoundedCharge.dualEquiv_symm_apply _ hs,
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, toBoundedBorelMapₗᵢ_symm_apply,
    ← toBoundedBorelMap_indicator, ofBoundedBorelMap_toBoundedBorelMap]

@[simp]
theorem ofDual_toDual (μ : BoundedAddContent X) : ofDual (toDual μ) = μ := by
  ext s hs
  rw [ofDual_apply _ hs, toDual_apply, baIntegral_indicator]

@[simp]
theorem toDual_ofDual (φ : StrongDual ℝ (BoundedMeasurableFun X)) :
    toDual (ofDual φ) = φ := by
  ext f
  rw [toDual_apply, baIntegral_eq_integral, ofDual, toBoundedCharge_ofBoundedCharge,
    ← BoundedCharge.dualEquiv_apply, BoundedCharge.dualEquiv.apply_symm_apply,
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, toBoundedBorelMapₗᵢ_symm_apply,
    ofBoundedBorelMap_toBoundedBorelMap]

/-- Operator norm equality $\|\Phi(\mu)\|_{B^*} = \|\mu\|$ in the Dunford–Schwartz duality. -/
theorem norm_toDual (μ : BoundedAddContent X) : ‖toDual μ‖ = ‖μ‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg μ) fun f ↦ ?_) ?_
  · rw [Real.norm_eq_abs, toDual_apply]; exact abs_baIntegral_le μ f
  · rw [← norm_toBoundedCharge, ← BoundedCharge.norm_toDualCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g ↦ ?_
    calc ‖μ.toBoundedCharge.toDualCLM g‖
      _ = ‖toDual μ (ofBoundedBorelMap g)‖ := by
          rw [toDual_apply, baIntegral_eq_integral, toBoundedBorelMap_ofBoundedBorelMap,
            BoundedCharge.toDualCLM_apply]
      _ ≤ ‖toDual μ‖ * ‖ofBoundedBorelMap g‖ := (toDual μ).le_opNorm _
      _ = ‖toDual μ‖ * ‖g‖ := by rw [norm_ofBoundedBorelMap]

@[simp]
theorem norm_ofDual (φ : StrongDual ℝ (BoundedMeasurableFun X)) : ‖ofDual φ‖ = ‖φ‖ := by
  rw [← norm_toDual, toDual_ofDual]

/-- **Dunford–Schwartz isometric duality** $B^*(X, \Sigma) \cong \mathrm{ba}(X, \Sigma)$. -/
def rieszDualEquiv :
    BoundedAddContent X ≃ₗᵢ[ℝ] StrongDual ℝ (BoundedMeasurableFun X) where
  toFun := toDual
  invFun := ofDual
  map_add' μ ν := by
    ext f
    exact baIntegral_add_left μ ν f
  map_smul' c μ := by
    ext f
    exact baIntegral_smul_left c μ f
  left_inv := ofDual_toDual
  right_inv := toDual_ofDual
  norm_map' := norm_toDual

@[simp, grind =]
theorem rieszDualEquiv_apply (μ : BoundedAddContent X) : rieszDualEquiv μ = toDual μ := by
  unfold rieszDualEquiv
  rfl

@[simp, grind =]
theorem rieszDualEquiv_symm_apply (φ : StrongDual ℝ (BoundedMeasurableFun X)) :
    rieszDualEquiv.symm φ = ofDual φ := by
  unfold rieszDualEquiv
  rfl

theorem baIntegral_nonneg_iff_forall {μ : BoundedAddContent X} :
    0 ≤ μ ↔ ∀ f : BoundedMeasurableFun X, 0 ≤ f → 0 ≤ baIntegral μ f := by
  refine ⟨fun hμ f hf ↦ baIntegral_nonneg hμ hf, fun h s hs ↦ ?_⟩
  rw [← baIntegral_indicator μ hs]
  exact h _ fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]

end RieszDuality

/-! ### 2. Dual Markov Operators and Šidak's Existence Theorem -/

section MarkovOperators

variable {X : Type*} [MeasurableSpace X]

/-- Markov operator $T : B(X, \Sigma) \to B(X, \Sigma)$ associated to a Markov transition kernel
`κ`, defined by $(Tf)(x) = \int_X f(y)\,\kappa(x, dy)$. -/
def markovFuncOp (κ : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel κ] :
    BoundedMeasurableFun X →L[ℝ] BoundedMeasurableFun X :=
  BoundedMeasurableFun.toBoundedBorelMapₗᵢ.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((FinitelyAdditiveSubMarkovKernel.ofKernel κ).funcOp.comp
      BoundedMeasurableFun.toBoundedBorelMapₗᵢ.toLinearIsometry.toContinuousLinearMap)

private lemma toBoundedBorelMap_markovFuncOp (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] (f : BoundedMeasurableFun X) :
    (markovFuncOp κ f).toBoundedBorelMap =
      (FinitelyAdditiveSubMarkovKernel.ofKernel κ).funcOp f.toBoundedBorelMap := by
  rw [markovFuncOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.coe_toLinearIsometry,
    toBoundedBorelMapₗᵢ_symm_apply, toBoundedBorelMapₗᵢ_apply,
    toBoundedBorelMap_ofBoundedBorelMap]

@[simp, grind =]
theorem markovFuncOp_apply (κ : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel κ]
    (f : BoundedMeasurableFun X) (x : X) :
    markovFuncOp κ f x = ∫ y, f y ∂(κ x) := by
  rw [← toBoundedBorelMap_apply, toBoundedBorelMap_markovFuncOp,
    FinitelyAdditiveSubMarkovKernel.funcOp_ofKernel_apply]
  exact integral_congr_ae (.of_forall fun y ↦ by simp)

theorem norm_markovFuncOp_le_one (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] :
    ‖markovFuncOp κ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul, ← norm_toBoundedBorelMap]
  calc ‖(markovFuncOp κ f).toBoundedBorelMap‖
    _ = ‖(FinitelyAdditiveSubMarkovKernel.ofKernel κ).funcOp f.toBoundedBorelMap‖ := by
        rw [toBoundedBorelMap_markovFuncOp]
    _ ≤ ‖(FinitelyAdditiveSubMarkovKernel.ofKernel κ).funcOp‖ * ‖f.toBoundedBorelMap‖ :=
        (FinitelyAdditiveSubMarkovKernel.ofKernel κ).funcOp.le_opNorm _
    _ ≤ 1 * ‖f.toBoundedBorelMap‖ := mul_le_mul_of_nonneg_right
        (FinitelyAdditiveSubMarkovKernel.norm_funcOp_le _) (norm_nonneg _)
    _ = ‖f.toBoundedBorelMap‖ := one_mul _

@[simp]
theorem markovFuncOp_one (κ : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel κ] :
    markovFuncOp κ 1 = 1 := by
  ext x
  simp [markovFuncOp_apply]

theorem markovFuncOp_nonneg (κ : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel κ]
    {f : BoundedMeasurableFun X} (hf : 0 ≤ f) :
    0 ≤ markovFuncOp κ f := fun x ↦ by
  rw [markovFuncOp_apply]
  exact integral_nonneg fun y ↦ hf y

theorem markovFuncOp_mono (κ : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel κ]
    {f g : BoundedMeasurableFun X} (hfg : f ≤ g) :
    markovFuncOp κ f ≤ markovFuncOp κ g := fun x ↦ by
  rw [markovFuncOp_apply, markovFuncOp_apply]
  exact integral_mono (f.integrable (κ x)) (g.integrable (κ x)) hfg

theorem markovFuncOp_indicator (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] {s : Set X} (hs : MeasurableSet s) (x : X) :
    markovFuncOp κ (BoundedMeasurableFun.indicator s hs) x = (κ x).real s := by
  rw [← toBoundedBorelMap_apply, toBoundedBorelMap_markovFuncOp, toBoundedBorelMap_indicator,
    FinitelyAdditiveSubMarkovKernel.funcOp_indicator,
    FinitelyAdditiveSubMarkovKernel.toBoundedBorelMap_apply,
    FinitelyAdditiveSubMarkovKernel.ofKernel_apply, BoundedCharge.ofMeasure_apply (κ x) hs]

/-- Dual Markov operator $A = T^* : \mathrm{ba}(X, \Sigma) \to \mathrm{ba}(X, \Sigma)$
associated to a Markov kernel `κ`, given on measurable sets by $(A\mu)(E) = \int_X \kappa(x, E)
\, d\mu(x)$. -/
def markovContentOp (κ : ProbabilityTheory.Kernel X X) [ProbabilityTheory.IsMarkovKernel κ] :
    BoundedAddContent X →L[ℝ] BoundedAddContent X :=
  equivBoundedCharge.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((FinitelyAdditiveSubMarkovKernel.ofKernel κ).chargeOp.comp
      equivBoundedCharge.toLinearIsometry.toContinuousLinearMap)

private lemma toBoundedCharge_markovContentOp (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] (μ : BoundedAddContent X) :
    (markovContentOp κ μ).toBoundedCharge =
      (FinitelyAdditiveSubMarkovKernel.ofKernel κ).chargeOp μ.toBoundedCharge := by
  rw [markovContentOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.coe_toLinearIsometry,
    equivBoundedCharge_symm_apply, equivBoundedCharge_apply, toBoundedCharge_ofBoundedCharge]

@[simp, grind =]
theorem markovContentOp_apply (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] (μ : BoundedAddContent X)
    {s : Set X} (hs : MeasurableSet s) :
    markovContentOp κ μ s =
      baIntegral μ (markovFuncOp κ (BoundedMeasurableFun.indicator s hs)) := by
  rw [← toBoundedCharge_apply, toBoundedCharge_markovContentOp, baIntegral_eq_integral,
    toBoundedBorelMap_markovFuncOp, toBoundedBorelMap_indicator,
    FinitelyAdditiveSubMarkovKernel.chargeOp_apply _ _ hs,
    FinitelyAdditiveSubMarkovKernel.funcOp_indicator]

theorem markovContentOp_nonneg (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] {μ : BoundedAddContent X} (hμ : 0 ≤ μ) :
    0 ≤ markovContentOp κ μ :=
  toBoundedCharge_nonneg_iff.mp <| by
    rw [toBoundedCharge_markovContentOp]
    exact (FinitelyAdditiveSubMarkovKernel.ofKernel κ).chargeOp_nonneg
      (toBoundedCharge_nonneg_iff.mpr hμ)

theorem markovContentOp_apply_univ (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] (μ : BoundedAddContent X) :
    markovContentOp κ μ Set.univ = μ Set.univ := by
  rw [← toBoundedCharge_apply, toBoundedCharge_markovContentOp,
    FinitelyAdditiveSubMarkovKernel.chargeOp_apply_univ_of_isMarkov
      (FinitelyAdditiveSubMarkovKernel.ofKernel_isMarkov κ)]
  rfl

theorem norm_markovContentOp_of_nonneg (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] {μ : BoundedAddContent X} (hμ : 0 ≤ μ) :
    ‖markovContentOp κ μ‖ = ‖μ‖ := by
  rw [norm_eq_univ_of_nonneg (markovContentOp_nonneg κ hμ), markovContentOp_apply_univ,
    norm_eq_univ_of_nonneg hμ]

theorem norm_markovContentOp_le_one (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] :
    ‖markovContentOp κ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun μ ↦ ?_
  rw [one_mul, ← norm_toBoundedCharge, ← norm_toBoundedCharge μ, toBoundedCharge_markovContentOp]
  exact (FinitelyAdditiveSubMarkovKernel.ofKernel κ).norm_chargeOp_apply_le μ.toBoundedCharge

/-- Duality identity $\int_X Tf \, d\mu = \int_X f \, d(A\mu)$. -/
theorem baIntegral_markovFuncOp (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] (μ : BoundedAddContent X)
    (f : BoundedMeasurableFun X) :
    baIntegral μ (markovFuncOp κ f) = baIntegral (markovContentOp κ μ) f := by
  rw [baIntegral_eq_integral, baIntegral_eq_integral, toBoundedBorelMap_markovFuncOp,
    toBoundedCharge_markovContentOp, FinitelyAdditiveSubMarkovKernel.chargeOp_integral]

/-- On a finite measure $\nu$, the dual Markov operator agrees with the Giry-monad mixture
`ν.bind κ`. -/
theorem markovContentOp_ofMeasure (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] (ν : Measure X) [IsFiniteMeasure ν] :
    markovContentOp κ (ofMeasure ν) = ofMeasure (ν.bind κ) := by
  ext s _
  have h := FinitelyAdditiveSubMarkovKernel.chargeOp_ofKernel_ofMeasure κ ν
  change (markovContentOp κ (ofMeasure ν)).toBoundedCharge s =
    (ofMeasure (ν.bind κ)).toBoundedCharge s
  rw [toBoundedCharge_markovContentOp, toBoundedCharge_ofMeasure, toBoundedCharge_ofMeasure, h]

/-- The dual Markov operator preserves countable additivity: $A(\mathrm{ca}(X, \Sigma)) \subseteq
\mathrm{ca}(X, \Sigma)$. -/
theorem IsCountablyAdditive.markovContentOp (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] {μ : BoundedAddContent X}
    (hμ : μ.IsCountablyAdditive) :
    (markovContentOp κ μ).IsCountablyAdditive := by
  rw [← isCountablyAdditive_toBoundedCharge_iff, toBoundedCharge_markovContentOp]
  exact FinitelyAdditiveSubMarkovKernel.isCountablyAdditive_chargeOp
    (FinitelyAdditiveSubMarkovKernel.ofKernel_isCountablyAdditive κ)
    (isCountablyAdditive_toBoundedCharge_iff.mpr hμ)

/-- The set of $A$-invariant finitely additive probability measures for a Markov kernel `κ`. -/
def markovProbInvariantSet (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] : Set (BoundedAddContent X) :=
  {μ ∈ probSimplex X | markovContentOp κ μ = μ}

@[grind =]
theorem mem_markovProbInvariantSet_iff (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] {μ : BoundedAddContent X} :
    μ ∈ markovProbInvariantSet κ ↔ μ ∈ probSimplex X ∧ markovContentOp κ μ = μ := by
  unfold markovProbInvariantSet
  rfl

theorem convex_markovProbInvariantSet (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] :
    Convex ℝ (markovProbInvariantSet κ) := by
  intro μ hμ ν hν a b ha hb hab
  refine ⟨convex_probSimplex X hμ.1 hν.1 ha hb hab, ?_⟩
  rw [map_add, map_smul, map_smul, hμ.2, hν.2]

/-- **Šidak's existence theorem**: every Markov transition kernel on a nonempty measurable space
admits at least one invariant finitely additive probability measure. -/
theorem nonempty_markovProbInvariantSet [Nonempty X] (κ : ProbabilityTheory.Kernel X X)
    [ProbabilityTheory.IsMarkovKernel κ] :
    (markovProbInvariantSet κ).Nonempty := by
  obtain ⟨μ, hμ0, hμ1, hμ_inv⟩ :=
    FinitelyAdditiveSubMarkovKernel.exists_invariant_prob_charge
      (FinitelyAdditiveSubMarkovKernel.ofKernel_isMarkov κ)
  refine ⟨ofBoundedCharge μ, mem_probSimplex_iff.mpr ⟨ofBoundedCharge_nonneg_iff.mpr hμ0, hμ1⟩, ?_⟩
  ext s _
  change (markovContentOp κ (ofBoundedCharge μ)).toBoundedCharge s =
    (ofBoundedCharge μ).toBoundedCharge s
  rw [toBoundedCharge_markovContentOp, toBoundedCharge_ofBoundedCharge, hμ_inv]

end MarkovOperators

end BoundedAddContent

end PaperLib.MeasureTheory
