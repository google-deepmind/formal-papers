module

public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.MeasureTheory.Measure.AddContent

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Module
import TauCeti.MeasureTheory.Measure.AddContent.Basic
import TauCeti.MeasureTheory.SetAlgebra

/-!
# Bounded Finitely Additive Charges, Jordan Decomposition, and Yosida–Hewitt

Develops bounded finitely additive signed measures (`BoundedCharge`) on `(X, Σ)`, Jordan
decomposition and total-variation Banach space structure, countably additive charges and Dirac
charges, and purely finitely additive charges with the Alexandroff–Yosida–Hewitt direct-sum
decomposition `ba(X, Σ) = ca(X, Σ) ⊕ pfa(X, Σ)`.

## Main definitions

- `PaperLib.MeasureTheory.BoundedCharge`: bounded finitely additive signed charges on `(X, Σ)`.
- `PaperLib.MeasureTheory.BoundedCharge.posPart`, `PaperLib.MeasureTheory.BoundedCharge.negPart`,
  `PaperLib.MeasureTheory.BoundedCharge.totalVariation`: Jordan decomposition and total variation.
- `PaperLib.MeasureTheory.BoundedCharge.IsCountablyAdditive`,
  `PaperLib.MeasureTheory.BoundedCharge.caSubmodule`,
  `PaperLib.MeasureTheory.BoundedCharge.dirac`: countably additive charges and Dirac point masses.
- `PaperLib.MeasureTheory.BoundedCharge.IsPurelyFinitelyAdditive`,
  `PaperLib.MeasureTheory.BoundedCharge.pfaSubmodule`,
  `PaperLib.MeasureTheory.BoundedCharge.caPart`,
  `PaperLib.MeasureTheory.BoundedCharge.pfaPart`: purely finitely additive charges and the
  Yosida–Hewitt projection components.

## Main results

- `PaperLib.MeasureTheory.BoundedCharge.instCompleteSpace`: completeness of `ba(X, Σ)` under the
  total-variation norm.
- `PaperLib.MeasureTheory.BoundedCharge.norm_eq_norm_caPart_add_norm_pfaPart`,
  `PaperLib.MeasureTheory.BoundedCharge.isCompl_caSubmodule_pfaSubmodule`: the
  Alexandroff–Yosida–Hewitt `L¹`-direct-sum decomposition `ba(X, Σ) = ca(X, Σ) ⊕ pfa(X, Σ)`.

## References

- K. Yosida and E. Hewitt, *Finitely Additive Measures*, Trans. Amer. Math. Soc. 72 (1952),
  46–66, `doi:10.1090/s0002-9947-1952-0045194-x`.
- K. P. S. Bhaskara Rao and M. Bhaskara Rao, *Theory of Charges: A Study of Finitely Additive
  Measures*, Pure and Applied Mathematics 109, Academic Press, 1983,
  `doi:10.1016/s0079-8169(09)x6004-6`.
- N. Dunford and J. T. Schwartz, *Linear Operators, Part I: General Theory*, John Wiley & Sons,
  1958, ISBN `0-471-60848-3`.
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

/-! ### 1. Bounded charges, basic additivity, and order structure -/

/-- A bounded finitely additive signed measure (bounded charge) on `(X, Σ)`, mapping `∅` and
non-measurable sets to `0`, finitely additive on disjoint measurable sets, and uniformly bounded. -/
structure BoundedCharge (X : Type*) [MeasurableSpace X] where
  /-- The underlying set function `Set X → ℝ`. -/
  toFun : Set X → ℝ
  /-- The empty set has charge `0`. -/
  empty' : toFun ∅ = 0
  /-- Non-measurable sets are mapped to `0`. -/
  not_measurable' : ∀ s, ¬ MeasurableSet s → toFun s = 0
  /-- Finite additivity on disjoint measurable sets. -/
  union' : ∀ s t, MeasurableSet s → MeasurableSet t → Disjoint s t →
    toFun (s ∪ t) = toFun s + toFun t
  /-- Uniform bound on measurable sets. -/
  bounded' : ∃ C : ℝ, ∀ s, MeasurableSet s → |toFun s| ≤ C

namespace BoundedCharge

section Basic

variable {X : Type*} [MeasurableSpace X]

/-- Function coercion viewing a bounded charge as a set function `Set X → ℝ`. -/
instance instFunLike : FunLike (BoundedCharge X) (Set X) ℝ where
  coe := BoundedCharge.toFun
  coe_injective | ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, rfl => rfl

@[simp] theorem coe_mk (f : Set X → ℝ) (h1 h2 h3 h4) :
    ⇑(mk f h1 h2 h3 h4 : BoundedCharge X) = f := by rfl

@[simp, grind =] theorem apply_empty (μ : BoundedCharge X) : μ ∅ = 0 := μ.empty'

@[simp] theorem apply_not_measurable (μ : BoundedCharge X) {s : Set X} (hs : ¬ MeasurableSet s) :
    μ s = 0 := μ.not_measurable' s hs

theorem ext_iff {μ ν : BoundedCharge X} : μ = ν ↔ ∀ s, MeasurableSet s → μ s = ν s :=
  ⟨by rintro rfl _ _; rfl, fun h ↦ DFunLike.ext _ _ fun s ↦ by
    by_cases hs : MeasurableSet s <;>
      [exact h s hs; rw [μ.apply_not_measurable hs, ν.apply_not_measurable hs]]⟩

@[ext] theorem ext {μ ν : BoundedCharge X} (h : ∀ s, MeasurableSet s → μ s = ν s) : μ = ν :=
  ext_iff.2 h

theorem apply_union (μ : BoundedCharge X) {s t : Set X} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hst : Disjoint s t) : μ (s ∪ t) = μ s + μ t := μ.union' s t hs ht hst

/-- Construct a `BoundedCharge X` from a function defined on measurable sets, extending it by `0`
to non-measurable sets. -/
def ofMeasurable (f : ∀ s : Set X, MeasurableSet s → ℝ)
    (h_empty : f ∅ MeasurableSet.empty = 0)
    (h_union : ∀ (s t : Set X) (hs : MeasurableSet s) (ht : MeasurableSet t),
      Disjoint s t → f (s ∪ t) (hs.union ht) = f s hs + f t ht)
    (h_bdd : ∃ C : ℝ, ∀ (s : Set X) (hs : MeasurableSet s), |f s hs| ≤ C) :
    BoundedCharge X := by
  classical
  exact ⟨fun s ↦ if hs : MeasurableSet s then f s hs else 0, by simp [h_empty],
    fun _ hs ↦ dite_eq_right hs,
    fun s t hs ht hdisj ↦ by
      rw [dite_eq_left (hs.union ht), dite_eq_left hs, dite_eq_left ht, h_union s t hs ht hdisj],
    let ⟨C, hC⟩ := h_bdd; ⟨C, fun s hs ↦ by rw [dite_eq_left hs]; exact hC s hs⟩⟩

@[simp, grind =] theorem ofMeasurable_apply (f : ∀ s : Set X, MeasurableSet s → ℝ)
    (h_empty : f ∅ MeasurableSet.empty = 0)
    (h_union : ∀ (s t : Set X) (hs : MeasurableSet s) (ht : MeasurableSet t),
      Disjoint s t → f (s ∪ t) (hs.union ht) = f s hs + f t ht)
    (h_bdd : ∃ C : ℝ, ∀ (s : Set X) (hs : MeasurableSet s), |f s hs| ≤ C)
    {s : Set X} (hs : MeasurableSet s) :
    ofMeasurable f h_empty h_union h_bdd s = f s hs := by
  classical exact dite_eq_left hs

theorem bounded (μ : BoundedCharge X) : ∃ C : ℝ, ∀ s, MeasurableSet s → |μ s| ≤ C := μ.bounded'

/-- A bounded charge admits a nonnegative uniform bound valid on all subsets of `X`. -/
theorem exists_nonneg_bound (μ : BoundedCharge X) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |μ s| ≤ C := by
  obtain ⟨C, hC⟩ := μ.bounded; have hC0 : 0 ≤ C := by simpa using hC ∅ MeasurableSet.empty
  exact ⟨C, hC0, fun s ↦ by by_cases hs : MeasurableSet s <;> simp [hs, hC, hC0]⟩

/-- View a bounded charge as a real-valued additive content on the measurable sets. -/
def toAddContent (μ : BoundedCharge X) : AddContent ℝ {s : Set X | MeasurableSet s} :=
  isSetRing_measurableSet.addContent_of_union μ μ.apply_empty
    fun hs ht hst ↦ μ.apply_union hs ht hst

@[simp, grind =] theorem toAddContent_apply (μ : BoundedCharge X) (s : Set X) :
    μ.toAddContent s = μ s := by rw [toAddContent]; rfl

theorem apply_biUnion_finset {ι : Type*} (μ : BoundedCharge X) (I : Finset ι)
    {f : ι → Set X} (hf : ∀ i ∈ I, MeasurableSet (f i)) (hI : (I : Set ι).PairwiseDisjoint f) :
    μ (⋃ i ∈ I, f i) = ∑ i ∈ I, μ (f i) := by
  simp_rw [← μ.toAddContent_apply]; exact addContent_biUnion_eq isSetRing_measurableSet hf hI

theorem apply_sdiff (μ : BoundedCharge X) {s t : Set X} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hst : s ⊆ t) : μ (t \ s) = μ t - μ s := by
  simp_rw [← μ.toAddContent_apply]
  exact addContent_sdiff_of_subset isSetRing_measurableSet hs ht hst

theorem apply_compl (μ : BoundedCharge X) {s : Set X} (hs : MeasurableSet s) :
    μ sᶜ = μ Set.univ - μ s :=
  compl_eq_univ_sdiff s ▸ μ.apply_sdiff hs MeasurableSet.univ (Set.subset_univ s)

theorem apply_union_add_inter (μ : BoundedCharge X) {s t : Set X} (hs : MeasurableSet s)
    (ht : MeasurableSet t) : μ (s ∪ t) + μ (s ∩ t) = μ s + μ t := by
  simp_rw [← μ.toAddContent_apply]; exact addContent_union_add_inter isSetRing_measurableSet hs ht

/-- The zero bounded charge. -/
instance instZero : Zero (BoundedCharge X) :=
  ⟨⟨0, rfl, fun _ _ ↦ rfl, fun _ _ _ _ _ ↦ (add_zero 0).symm, ⟨0, fun _ _ ↦ by simp⟩⟩⟩

/-- Setwise evaluation lemma instance for `0 : BoundedCharge X`. -/
instance instIsZeroApply : IsZeroApply (BoundedCharge X) where

/-- Default inhabited bounded charge (`0`). -/
instance instInhabited : Inhabited (BoundedCharge X) := ⟨0⟩

/-- Setwise addition of bounded charges. -/
instance instAdd : Add (BoundedCharge X) := ⟨fun μ ν ↦
  ⟨⇑μ + ⇑ν, by simp, fun s hs ↦ by simp [hs],
    fun s t hs ht hst ↦ by simp [μ.apply_union hs ht hst, ν.apply_union hs ht hst]; ring,
    let ⟨C₁, hC₁⟩ := μ.bounded; let ⟨C₂, hC₂⟩ := ν.bounded
    ⟨C₁ + C₂, fun s hs ↦ (abs_add_le _ _).trans (add_le_add (hC₁ s hs) (hC₂ s hs))⟩⟩⟩

/-- Setwise evaluation lemma instance for `+` on `BoundedCharge X`. -/
instance instIsAddApply : IsAddApply (BoundedCharge X) where

/-- Setwise negation of a bounded charge. -/
instance instNeg : Neg (BoundedCharge X) := ⟨fun μ ↦
  ⟨-⇑μ, by simp, fun s hs ↦ by simp [hs],
    fun s t hs ht hst ↦ by simp [μ.apply_union hs ht hst]; ring,
    let ⟨C, hC⟩ := μ.bounded; ⟨C, fun s hs ↦ by simpa using hC s hs⟩⟩⟩

/-- Setwise evaluation lemma instance for `-μ` on `BoundedCharge X`. -/
instance instIsNegApply : IsNegApply (BoundedCharge X) where

/-- Setwise subtraction of bounded charges. -/
instance instSub : Sub (BoundedCharge X) := ⟨fun μ ν ↦
  ⟨⇑μ - ⇑ν, by simp, fun s hs ↦ by simp [hs],
    fun s t hs ht hst ↦ by simp [μ.apply_union hs ht hst, ν.apply_union hs ht hst]; ring,
    let ⟨C₁, hC₁⟩ := μ.bounded; let ⟨C₂, hC₂⟩ := ν.bounded
    ⟨C₁ + C₂, fun s hs ↦ (abs_sub _ _).trans (add_le_add (hC₁ s hs) (hC₂ s hs))⟩⟩⟩

/-- Setwise evaluation lemma instance for `-` on `BoundedCharge X`. -/
instance instIsSubApply : IsSubApply (BoundedCharge X) where

/-- Setwise scalar multiplication on bounded charges. -/
instance instSMul {R : Type*} [Semiring R] [Module R ℝ] [IsScalarTower R ℝ ℝ] :
    SMul R (BoundedCharge X) := ⟨fun r μ ↦
  ⟨r • ⇑μ, by simp, fun s hs ↦ by simp [hs],
    fun s t hs ht hst ↦ by simp [μ.apply_union hs ht hst, smul_add],
    let ⟨C, hC⟩ := μ.bounded; ⟨|r • (1 : ℝ)| * C, fun s hs ↦ by
      rw [Pi.smul_apply, ← smul_one_mul r (μ s), abs_mul]
      exact mul_le_mul_of_nonneg_left (hC s hs) (abs_nonneg _)⟩⟩⟩

/-- Setwise evaluation lemma instance for `•` on `BoundedCharge X`. -/
instance instIsSMulApply {R : Type*} [Semiring R] [Module R ℝ] [IsScalarTower R ℝ ℝ] :
    IsSMulApply R (BoundedCharge X) where

/-- Additive commutative group structure on `BoundedCharge X`. -/
instance instAddCommGroup : AddCommGroup (BoundedCharge X) := fast_instance% FunLike.addCommGroup

/-- Real vector space structure on `BoundedCharge X`. -/
instance instModule : Module ℝ (BoundedCharge X) := fast_instance% FunLike.module

theorem finset_sum_apply {ι : Type*} (I : Finset ι) (μ : ι → BoundedCharge X)
    (s : Set X) : (∑ i ∈ I, μ i) s = ∑ i ∈ I, μ i s := by
  classical induction I using Finset.induction with
  | empty => simp | insert i I hi ih => simp [hi, ih]

/-- Setwise partial order `μ ≤ ν ↔ ∀ s, MeasurableSet s → μ s ≤ ν s`. -/
instance instPartialOrder : PartialOrder (BoundedCharge X) where
  le μ ν := ∀ s, MeasurableSet s → μ s ≤ ν s
  le_refl _ _ _ := le_rfl; le_trans _ _ _ h₁ h₂ s hs := (h₁ s hs).trans (h₂ s hs)
  le_antisymm _ _ h₁ h₂ := ext fun s hs ↦ le_antisymm (h₁ s hs) (h₂ s hs)

theorem le_iff {μ ν : BoundedCharge X} : μ ≤ ν ↔ ∀ s, MeasurableSet s → μ s ≤ ν s := Iff.rfl

theorem le_iff' {μ ν : BoundedCharge X} : μ ≤ ν ↔ ∀ s, μ s ≤ ν s :=
  ⟨fun h s ↦ by
    by_cases hs : MeasurableSet s
    · exact h s hs
    · rw [μ.apply_not_measurable hs, ν.apply_not_measurable hs],
   fun h s _ ↦ h s⟩

theorem nonneg_iff {μ : BoundedCharge X} : 0 ≤ μ ↔ ∀ s, MeasurableSet s → 0 ≤ μ s := Iff.rfl

theorem nonneg_iff' {μ : BoundedCharge X} : 0 ≤ μ ↔ ∀ s, 0 ≤ μ s :=
  ⟨fun h s ↦ by
    by_cases hs : MeasurableSet s
    · exact h s hs
    · rw [μ.apply_not_measurable hs],
   fun h s _ ↦ h s⟩

theorem nonneg_apply {μ : BoundedCharge X} (hμ : 0 ≤ μ) (s : Set X) : 0 ≤ μ s := by
  by_cases hs : MeasurableSet s <;> [simpa using hμ s hs; rw [μ.apply_not_measurable hs]]

theorem apply_le_of_le {μ ν : BoundedCharge X} (h : μ ≤ ν) (s : Set X) : μ s ≤ ν s := by
  by_cases hs : MeasurableSet s <;>
    [exact h s hs; rw [μ.apply_not_measurable hs, ν.apply_not_measurable hs]]

/-- Compatibility of addition with the setwise order on `BoundedCharge X`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (BoundedCharge X) where
  add_le_add_left _ _ h τ s hs := by rw [add_apply, add_apply]; exact add_le_add_left (h s hs) (τ s)

/-- Monotonicity of nonnegative scalar multiplication on `BoundedCharge X`. -/
instance instPosSMulMono : PosSMulMono ℝ (BoundedCharge X) where
  smul_le_smul_of_nonneg_left _ hc _ _ h s hs := by
    simpa [smul_eq_mul] using mul_le_mul_of_nonneg_left (h s hs) hc

/-- Ordered real vector space structure on `BoundedCharge X`. -/
instance instIsOrderedModule : IsOrderedModule ℝ (BoundedCharge X) :=
  IsOrderedModule.of_smul_nonneg fun _ ha _ hμ s hs ↦
    by simpa [smul_eq_mul] using mul_nonneg ha (hμ s hs)

theorem mono_of_nonneg {μ : BoundedCharge X} (hμ : 0 ≤ μ) {s t : Set X} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hst : s ⊆ t) : μ s ≤ μ t := by
  simp_rw [← μ.toAddContent_apply]
  exact addContent_mono_of_nonneg isSetRing_measurableSet
    (fun u _ ↦ by rw [toAddContent_apply]; exact nonneg_apply hμ u) hs ht hst

theorem apply_le_univ_of_nonneg {μ : BoundedCharge X} (hμ : 0 ≤ μ) (s : Set X) :
    μ s ≤ μ Set.univ := by
  by_cases hs : MeasurableSet s
  · exact mono_of_nonneg hμ hs .univ (Set.subset_univ s)
  · rw [μ.apply_not_measurable hs]; exact nonneg_apply hμ Set.univ

theorem eq_zero_iff_univ_eq_zero_of_nonneg {μ : BoundedCharge X} (hμ : 0 ≤ μ) :
    μ = 0 ↔ μ Set.univ = 0 :=
  ⟨fun h ↦ by simp [h], fun h ↦ ext fun s hs ↦
    le_antisymm ((apply_le_univ_of_nonneg hμ s).trans_eq h) (hμ s hs)⟩

end Basic

/-! ### 2. Jordan decomposition and lattice structure -/

section Jordan

variable {X : Type*} [MeasurableSpace X]

private def posPartFun (μ : BoundedCharge X) (s : Set X) : ℝ := by
  classical exact if MeasurableSet s then sSup (μ '' {t : Set X | t ⊆ s ∧ MeasurableSet t}) else 0

private lemma posPartFun_ne (μ : BoundedCharge X) (s : Set X) :
    (μ '' {t : Set X | t ⊆ s ∧ MeasurableSet t}).Nonempty :=
  ⟨0, ∅, ⟨Set.empty_subset s, MeasurableSet.empty⟩, μ.apply_empty⟩

private lemma posPartFun_bdd (μ : BoundedCharge X) (s : Set X) :
    BddAbove (μ '' {t : Set X | t ⊆ s ∧ MeasurableSet t}) :=
  let ⟨C, _, hC⟩ := μ.exists_nonneg_bound
  ⟨C, by rintro _ ⟨t, _, rfl⟩; exact (le_abs_self _).trans (hC t)⟩

private lemma posPartFun_eq (μ : BoundedCharge X) {s : Set X} (hs : MeasurableSet s) :
    posPartFun μ s = sSup (μ '' {t : Set X | t ⊆ s ∧ MeasurableSet t}) := by
  classical simp [posPartFun, hs]

/-- The positive part `μ⁺` of a bounded charge `μ`. -/
def posPart (μ : BoundedCharge X) : BoundedCharge X where
  toFun := posPartFun μ
  empty' := by
    rw [posPartFun_eq μ MeasurableSet.empty]
    exact le_antisymm (csSup_le (posPartFun_ne μ ∅) fun _ ⟨t, ⟨ht, _⟩, heq⟩ ↦ by
      rw [← heq, Set.subset_empty_iff.1 ht, μ.apply_empty])
      (le_csSup (posPartFun_bdd μ ∅) ⟨∅, ⟨.rfl, .empty⟩, μ.apply_empty⟩)
  not_measurable' s hs := by classical simp [posPartFun, hs]
  union' s₁ s₂ hs₁ hs₂ hdis := by
    rw [posPartFun_eq μ (hs₁.union hs₂), posPartFun_eq μ hs₁, posPartFun_eq μ hs₂]
    refine le_antisymm (csSup_le (posPartFun_ne μ (s₁ ∪ s₂)) fun _ ⟨t, ⟨hts, ht⟩, heq⟩ ↦ ?_) ?_
    · rw [← heq, show μ t = μ (t ∩ s₁) + μ (t ∩ s₂) by
        conv_lhs => rw [← show (t ∩ s₁) ∪ (t ∩ s₂) = t by
          rw [← Set.inter_union_distrib_left, Set.inter_eq_left.2 hts]]
        exact μ.apply_union (ht.inter hs₁) (ht.inter hs₂)
          ((hdis.mono_left Set.inter_subset_right).mono_right Set.inter_subset_right)]
      exact add_le_add
        (le_csSup (posPartFun_bdd μ s₁) ⟨t ∩ s₁, ⟨inter_subset_right, ht.inter hs₁⟩, rfl⟩)
        (le_csSup (posPartFun_bdd μ s₂) ⟨t ∩ s₂, ⟨inter_subset_right, ht.inter hs₂⟩, rfl⟩)
    · rw [← le_sub_iff_add_le]; refine csSup_le (posPartFun_ne μ s₁) fun _ ⟨t₁, ⟨ht₁s, ht₁⟩, _⟩ ↦ ?_
      rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
      refine csSup_le (posPartFun_ne μ s₂) fun _ ⟨t₂, ⟨ht₂s, ht₂⟩, _⟩ ↦ ?_
      have h12 := μ.apply_union ht₁ ht₂ ((hdis.mono_left ht₁s).mono_right ht₂s)
      have hle : μ (t₁ ∪ t₂) ≤ sSup (μ '' {t : Set X | t ⊆ s₁ ∪ s₂ ∧ MeasurableSet t}) :=
        le_csSup (posPartFun_bdd μ (s₁ ∪ s₂))
          ⟨t₁ ∪ t₂, ⟨union_subset_union ht₁s ht₂s, ht₁.union ht₂⟩, rfl⟩
      linarith
  bounded' := let ⟨C, _, hC⟩ := μ.exists_nonneg_bound; ⟨C, fun s hs ↦ by
    rw [posPartFun_eq μ hs, abs_of_nonneg (le_csSup (posPartFun_bdd μ s)
      ⟨∅, ⟨Set.empty_subset s, .empty⟩, μ.apply_empty⟩)]
    exact csSup_le (posPartFun_ne μ s) fun _ ⟨t, _, heq⟩ ↦ heq ▸ (le_abs_self _).trans (hC t)⟩

theorem posPart_def (μ : BoundedCharge X) {s : Set X} (hs : MeasurableSet s) :
    μ.posPart s = sSup (μ '' {t : Set X | t ⊆ s ∧ MeasurableSet t}) := posPartFun_eq μ hs

theorem posPart_nonneg (μ : BoundedCharge X) : 0 ≤ μ.posPart := fun s hs ↦ by
  rw [posPart_def μ hs]
  exact le_csSup (posPartFun_bdd μ s) ⟨∅, ⟨empty_subset s, .empty⟩, μ.apply_empty⟩

theorem apply_le_posPart_of_subset (μ : BoundedCharge X) {s t : Set X} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hts : t ⊆ s) : μ t ≤ μ.posPart s := by
  rw [posPart_def μ hs]; exact le_csSup (posPartFun_bdd μ s) ⟨t, ⟨hts, ht⟩, rfl⟩

theorem le_posPart (μ : BoundedCharge X) : μ ≤ μ.posPart :=
  fun _ hs ↦ apply_le_posPart_of_subset μ hs hs Set.Subset.rfl

theorem posPart_apply_le_of_forall {μ : BoundedCharge X} {s : Set X} (hs : MeasurableSet s)
    {c : ℝ} (hc : ∀ t, t ⊆ s → MeasurableSet t → μ t ≤ c) : μ.posPart s ≤ c := by
  rw [posPart_def μ hs]
  exact csSup_le (posPartFun_ne μ s) fun _ ⟨t, ⟨hts, ht⟩, heq⟩ ↦ heq ▸ hc t hts ht

theorem exists_measurable_subset_lt_posPart {μ : BoundedCharge X} {s : Set X}
    (hs : MeasurableSet s) {r : ℝ} (hr : r < μ.posPart s) : ∃ t ⊆ s, MeasurableSet t ∧ r < μ t := by
  rw [posPart_def μ hs] at hr
  obtain ⟨_, ⟨t, ⟨hts, ht⟩, rfl⟩, hrt⟩ := exists_lt_of_lt_csSup (posPartFun_ne μ s) hr
  exact ⟨t, hts, ht, hrt⟩

/-- The negative part `μ⁻` of a bounded charge `μ`, defined as `(-μ).posPart`. -/
def negPart (μ : BoundedCharge X) : BoundedCharge X := (-μ).posPart

theorem negPart_def (μ : BoundedCharge X) : μ.negPart = (-μ).posPart := by rw [negPart]

theorem negPart_nonneg (μ : BoundedCharge X) : 0 ≤ μ.negPart := posPart_nonneg (-μ)

theorem neg_le_negPart (μ : BoundedCharge X) : -μ ≤ μ.negPart := le_posPart (-μ)

/-- Jordan identity `μ.posPart - μ = μ.negPart`. -/
theorem posPart_sub_self (μ : BoundedCharge X) : μ.posPart - μ = μ.negPart := by
  ext s hs; rw [sub_apply, negPart_def]; refine le_antisymm ?_ ?_
  · rw [sub_le_iff_le_add]; refine posPart_apply_le_of_forall hs fun t hts ht ↦ ?_
    have hdiff : (-μ) (s \ t) = μ t - μ s := by rw [neg_apply, μ.apply_sdiff ht hs hts]; ring
    linarith [apply_le_posPart_of_subset (-μ) hs (hs.diff ht) Set.sdiff_subset]
  · refine posPart_apply_le_of_forall hs fun t hts ht ↦ ?_
    have hdiff : μ (s \ t) = μ s + (-μ) t := by rw [μ.apply_sdiff ht hs hts, neg_apply]; ring
    linarith [apply_le_posPart_of_subset μ hs (hs.diff ht) Set.sdiff_subset]

@[simp] theorem posPart_sub_negPart (μ : BoundedCharge X) : μ.posPart - μ.negPart = μ := by
  rw [← posPart_sub_self]; abel

/-- Minimality of the Jordan decomposition: whenever `μ = ν₁ - ν₂` with `0 ≤ ν₁, ν₂`, one has
`μ.posPart ≤ ν₁` and `μ.negPart ≤ ν₂`. -/
theorem posPart_negPart_le_of_sub_eq {μ ν₁ ν₂ : BoundedCharge X} (h₁ : 0 ≤ ν₁) (h₂ : 0 ≤ ν₂)
    (h : ν₁ - ν₂ = μ) : μ.posPart ≤ ν₁ ∧ μ.negPart ≤ ν₂ := by
  have hpos : μ.posPart ≤ ν₁ := fun s hs ↦ posPart_apply_le_of_forall hs fun t hts ht ↦ by
    have hμt : μ t = ν₁ t - ν₂ t := by rw [← h, sub_apply]
    linarith [mono_of_nonneg h₁ ht hs hts, nonneg_apply h₂ t]
  refine ⟨hpos, fun s hs ↦ ?_⟩
  have hneg_s : μ.negPart s = μ.posPart s - μ s := by rw [← posPart_sub_self, sub_apply]
  have hμ_s : μ s = ν₁ s - ν₂ s := by rw [← h, sub_apply]
  linarith [hpos s hs]

theorem posPart_le_of_le {μ ν : BoundedCharge X} (hν : 0 ≤ ν) (hμν : μ ≤ ν) : μ.posPart ≤ ν :=
  (posPart_negPart_le_of_sub_eq hν (sub_nonneg.2 hμν) (sub_sub_cancel ν μ)).1

@[simp] theorem posPart_zero : (0 : BoundedCharge X).posPart = 0 :=
  le_antisymm (posPart_le_of_le le_rfl le_rfl) (posPart_nonneg 0)

@[simp] theorem negPart_zero : (0 : BoundedCharge X).negPart = 0 := by simp [negPart_def]

theorem posPart_of_nonneg {μ : BoundedCharge X} (hμ : 0 ≤ μ) : μ.posPart = μ :=
  le_antisymm (posPart_le_of_le hμ le_rfl) (le_posPart μ)

theorem negPart_of_nonneg {μ : BoundedCharge X} (hμ : 0 ≤ μ) : μ.negPart = 0 := by
  rw [← posPart_sub_self, posPart_of_nonneg hμ, sub_self]

@[simp] theorem posPart_neg (μ : BoundedCharge X) : (-μ).posPart = μ.negPart := (negPart_def μ).symm

@[simp] theorem negPart_neg (μ : BoundedCharge X) : (-μ).negPart = μ.posPart := by
  rw [negPart_def, neg_neg]

theorem posPart_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (μ : BoundedCharge X) :
    (c • μ).posPart = c • μ.posPart := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp
  · refine le_antisymm (posPart_negPart_le_of_sub_eq (smul_nonneg hc (posPart_nonneg μ))
        (smul_nonneg hc (negPart_nonneg μ)) (by rw [← smul_sub, posPart_sub_negPart])).1 ?_
    have hinv : 0 ≤ c⁻¹ := inv_nonneg.2 hc
    have hle := (posPart_negPart_le_of_sub_eq (smul_nonneg hinv (posPart_nonneg (c • μ)))
      (smul_nonneg hinv (negPart_nonneg (c • μ))) (by
        rw [← smul_sub, posPart_sub_negPart, smul_smul, inv_mul_cancel₀ hcpos.ne', one_smul])).1
    simpa [smul_smul, mul_inv_cancel₀ hcpos.ne'] using smul_le_smul_of_nonneg_left hle hc

theorem negPart_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (μ : BoundedCharge X) :
    (c • μ).negPart = c • μ.negPart := by
  rw [negPart_def, ← smul_neg, posPart_smul_of_nonneg hc, ← negPart_def]

theorem posPart_add_le (μ ν : BoundedCharge X) : (μ + ν).posPart ≤ μ.posPart + ν.posPart :=
  (posPart_negPart_le_of_sub_eq (add_nonneg (posPart_nonneg μ) (posPart_nonneg ν))
    (add_nonneg (negPart_nonneg μ) (negPart_nonneg ν))
    (by rw [add_sub_add_comm, posPart_sub_negPart, posPart_sub_negPart])).1

theorem negPart_add_le (μ ν : BoundedCharge X) : (μ + ν).negPart ≤ μ.negPart + ν.negPart := by
  rw [negPart_def, neg_add, negPart_def, negPart_def]; exact posPart_add_le (-μ) (-ν)

/-- Lattice structure on `BoundedCharge X` induced by the setwise partial order and Jordan parts. -/
instance instLattice : Lattice (BoundedCharge X) where
  sup μ ν := μ + (ν - μ).posPart
  le_sup_left _ _ := le_add_of_nonneg_right (posPart_nonneg _)
  le_sup_right μ ν := (add_le_add_right (le_posPart (ν - μ)) μ).trans_eq' (by abel)
  sup_le μ ν τ hμτ hντ := ((posPart_negPart_le_of_sub_eq (sub_nonneg.2 hμτ) (sub_nonneg.2 hντ)
    (by abel : (τ - μ) - (τ - ν) = ν - μ)).1 |> (add_le_add_right · μ)).trans_eq (by abel)
  inf μ ν := μ - (μ - ν).posPart
  inf_le_left _ _ := sub_le_self _ (posPart_nonneg _)
  inf_le_right μ ν := (sub_le_sub_left (le_posPart (μ - ν)) μ).trans_eq (by abel)
  le_inf μ ν τ hμν hμτ := (by abel : μ = ν - (ν - μ)).symm ▸ sub_le_sub_left
    (posPart_negPart_le_of_sub_eq (sub_nonneg.2 hμν) (sub_nonneg.2 hμτ)
      (by abel : (ν - μ) - (τ - μ) = ν - τ)).1 ν

theorem sup_eq_add_posPart_sub (μ ν : BoundedCharge X) : μ ⊔ ν = μ + (ν - μ).posPart := by rfl

theorem inf_eq_neg_sup_neg (μ ν : BoundedCharge X) : μ ⊓ ν = -((-μ) ⊔ (-ν)) := by
  change μ - (μ - ν).posPart = -(-μ + (-ν - -μ).posPart)
  rw [show -ν - -μ = μ - ν by abel]; abel

theorem inf_add_sup (μ ν : BoundedCharge X) : (μ ⊓ ν) + (μ ⊔ ν) = μ + ν := by
  have h1 : (ν - μ).posPart = (μ - ν).negPart := by rw [negPart_def, neg_sub]
  change (μ - (μ - ν).posPart) + (μ + (ν - μ).posPart) = μ + ν
  rw [h1]
  calc (μ - (μ - ν).posPart) + (μ + (μ - ν).negPart)
      = μ + μ - ((μ - ν).posPart - (μ - ν).negPart) := by abel
    _ = μ + ν := by rw [posPart_sub_negPart]; abel

@[simp, grind =] theorem posPart_inf_negPart (μ : BoundedCharge X) :
    μ.posPart ⊓ μ.negPart = 0 := by
  change μ.posPart - (μ.posPart - μ.negPart).posPart = 0; rw [posPart_sub_negPart, sub_self]

/-- Bochner–Phillips infimum formula: for nonnegative `μ, ν` and measurable `E`,
`(μ ⊓ ν) E = sInf {r | ∃ C, MeasurableSet C ∧ C ⊆ E ∧ r = μ C + ν (E \ C)}`. -/
theorem inf_apply_of_nonneg {μ ν : BoundedCharge X} (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    {E : Set X} (hE : MeasurableSet E) :
    (μ ⊓ ν) E = sInf {r : ℝ | ∃ C, MeasurableSet C ∧ C ⊆ E ∧ r = μ C + ν (E \ C)} := by
  let S : Set ℝ := {r : ℝ | ∃ C, MeasurableSet C ∧ C ⊆ E ∧ r = μ C + ν (E \ C)}
  have hS_ne : S.Nonempty := ⟨ν E, ∅, .empty, Set.empty_subset E, by simp⟩
  have hS_bdd : BddBelow S := ⟨0, by
    rintro r ⟨C, hC, _, rfl⟩; exact add_nonneg (hμ C hC) (hν (E \ C) (hE.diff hC))⟩
  change (μ - (μ - ν).posPart) E = sInf S
  rw [sub_apply, posPart_def (μ - ν) hE]
  refine le_antisymm ?_ ?_
  · refine le_csInf hS_ne ?_
    rintro r ⟨C, hC, hCE, rfl⟩
    have hle : (μ - ν) (E \ C) ≤ sSup ((μ - ν) '' {t : Set X | t ⊆ E ∧ MeasurableSet t}) :=
      le_csSup (posPartFun_bdd (μ - ν) E) ⟨E \ C, ⟨Set.sdiff_subset, hE.diff hC⟩, rfl⟩
    rw [sub_apply, μ.apply_sdiff hC hE hCE] at hle; linarith
  · rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    refine csSup_le (posPartFun_ne (μ - ν) E) ?_
    rintro _ ⟨D, ⟨hDE, hD⟩, rfl⟩
    have hle : sInf S ≤ μ (E \ D) + ν (E \ (E \ D)) :=
      csInf_le hS_bdd ⟨E \ D, hE.diff hD, Set.sdiff_subset, rfl⟩
    rw [μ.apply_sdiff hD hE hDE, sdiff_sdiff_eq_self hDE] at hle; rw [sub_apply]; linarith

theorem inf_eq_zero_iff_of_nonneg {μ ν : BoundedCharge X} (hμ : 0 ≤ μ) (hν : 0 ≤ ν) :
    μ ⊓ ν = 0 ↔ (μ ⊓ ν) Set.univ = 0 :=
  eq_zero_iff_univ_eq_zero_of_nonneg (le_inf hμ hν)

/-- The total variation charge `|μ| := μ.posPart + μ.negPart`. -/
def totalVariation (μ : BoundedCharge X) : BoundedCharge X := μ.posPart + μ.negPart

theorem totalVariation_def (μ : BoundedCharge X) :
    μ.totalVariation = μ.posPart + μ.negPart := by rw [totalVariation]

theorem posPart_add_negPart (μ : BoundedCharge X) : μ.posPart + μ.negPart = μ.totalVariation :=
  (totalVariation_def μ).symm

/-- The lattice absolute value `|μ| = μ ⊔ (-μ)` coincides with `μ.totalVariation`. -/
theorem abs_eq_totalVariation (μ : BoundedCharge X) : |μ| = μ.totalVariation := by
  have h : -μ - μ = (2 : ℝ) • (-μ) := ext fun s _ ↦ by simp [two_mul]; ring
  change μ + (-μ - μ).posPart = μ.totalVariation
  rw [h, posPart_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← negPart_def]
  exact ext fun s _ ↦ by
    have hsub : μ.posPart s - μ.negPart s = μ s := DFunLike.congr_fun (posPart_sub_negPart μ) s
    rw [add_apply, smul_apply, smul_eq_mul, totalVariation_def, add_apply]; linarith

theorem totalVariation_nonneg (μ : BoundedCharge X) : 0 ≤ μ.totalVariation :=
  totalVariation_def μ ▸ add_nonneg (posPart_nonneg μ) (negPart_nonneg μ)

theorem totalVariation_apply_eq_two_mul_posPart_sub (μ : BoundedCharge X) (s : Set X) :
    μ.totalVariation s = 2 * μ.posPart s - μ s := by
  have h : μ.negPart s = μ.posPart s - μ s := by rw [← posPart_sub_self, sub_apply]
  rw [totalVariation_def, add_apply, h]; ring

/-- Pointwise bound `|μ s| ≤ μ.totalVariation s` valid on all subsets of `X`. -/
theorem abs_apply_le_totalVariation (μ : BoundedCharge X) (s : Set X) :
    |μ s| ≤ μ.totalVariation s := by
  have hμ : μ s = μ.posPart s - μ.negPart s := by
    conv_lhs => rw [← posPart_sub_negPart μ]; rw [sub_apply]
  rw [hμ, totalVariation_def, add_apply]
  exact (abs_sub _ _).trans_eq (by
    rw [abs_of_nonneg (nonneg_apply (posPart_nonneg μ) s),
      abs_of_nonneg (nonneg_apply (negPart_nonneg μ) s)])

theorem totalVariation_of_nonneg {μ : BoundedCharge X} (hμ : 0 ≤ μ) : μ.totalVariation = μ := by
  rw [totalVariation_def, posPart_of_nonneg hμ, negPart_of_nonneg hμ, add_zero]

@[simp] theorem totalVariation_zero : (0 : BoundedCharge X).totalVariation = 0 := by
  simp [totalVariation_def]

@[simp] theorem totalVariation_neg (μ : BoundedCharge X) :
    (-μ).totalVariation = μ.totalVariation := by
  rw [totalVariation_def, posPart_neg, negPart_neg, totalVariation_def, add_comm]

theorem totalVariation_add_le (μ ν : BoundedCharge X) :
    (μ + ν).totalVariation ≤ μ.totalVariation + ν.totalVariation := by
  simp only [totalVariation_def]
  exact (add_le_add (posPart_add_le μ ν) (negPart_add_le μ ν)).trans_eq (by abel)

theorem totalVariation_smul (c : ℝ) (μ : BoundedCharge X) :
    (c • μ).totalVariation = |c| • μ.totalVariation := by
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc, totalVariation_def, posPart_smul_of_nonneg hc,
      negPart_smul_of_nonneg hc, ← smul_add, ← totalVariation_def]
  · have hnc : 0 ≤ -c := neg_nonneg.2 hc
    rw [abs_of_nonpos hc, ← neg_smul_neg c μ, totalVariation_def, posPart_smul_of_nonneg hnc,
      negPart_smul_of_nonneg hnc, posPart_neg, negPart_neg, add_comm, ← smul_add,
      ← totalVariation_def]

@[simp] theorem totalVariation_eq_zero_iff (μ : BoundedCharge X) : μ.totalVariation = 0 ↔ μ = 0 :=
  ⟨fun h ↦ ext fun s _ ↦ abs_nonpos_iff.1 <| by
    simpa [h] using abs_apply_le_totalVariation μ s, fun h ↦ by simp [h]⟩

theorem totalVariation_le_two_mul_bound {μ : BoundedCharge X} {C : ℝ}
    (hC : ∀ s, MeasurableSet s → |μ s| ≤ C) (s : Set X) : μ.totalVariation s ≤ 2 * C := by
  by_cases hs : MeasurableSet s
  · have hpos := posPart_apply_le_of_forall hs fun t _ ht ↦ (le_abs_self _).trans (hC t ht)
    have hneg : μ.negPart s ≤ C := by
      rw [negPart_def]; exact posPart_apply_le_of_forall hs fun t _ ht ↦ by
        rw [neg_apply]; exact (neg_le_abs _).trans (hC t ht)
    rw [totalVariation_def, add_apply]; linarith
  · rw [μ.totalVariation.apply_not_measurable hs]
    linarith [show 0 ≤ C by simpa using hC ∅ MeasurableSet.empty]

end Jordan

/-! ### 3. Total-variation norm and Banach-space completeness -/

section Banach

variable {X : Type*} [MeasurableSpace X]

/-- Total-variation norm `‖μ‖ := |μ| Set.univ` on `BoundedCharge X`. -/
instance instNorm : Norm (BoundedCharge X) where norm μ := μ.totalVariation Set.univ

theorem norm_def (μ : BoundedCharge X) : ‖μ‖ = μ.totalVariation Set.univ := by rfl

/-- Normed additive commutative group structure on `BoundedCharge X`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (BoundedCharge X) where
  dist μ ν := ‖μ - ν‖
  dist_self μ := by simp [norm_def]
  dist_comm μ ν := by rw [norm_def, norm_def, ← neg_sub μ ν, totalVariation_neg]
  dist_triangle μ ν τ := by
    rw [norm_def, norm_def, norm_def, show μ - τ = (μ - ν) + (ν - τ) by abel]
    exact le_trans (totalVariation_add_le (μ - ν) (ν - τ) Set.univ MeasurableSet.univ) (by simp)
  eq_of_dist_eq_zero {μ ν} h := sub_eq_zero.1 <| ext fun s _ ↦ abs_nonpos_iff.1 <| by
    have hle := (abs_apply_le_totalVariation (μ - ν) s).trans
      (apply_le_univ_of_nonneg (totalVariation_nonneg (μ - ν)) s)
    rwa [← norm_def, h] at hle
  dist_eq μ ν := by
    rw [norm_def, norm_def, show -μ + ν = -(μ - ν) by abel, totalVariation_neg]

/-- Real normed vector space structure on `BoundedCharge X`. -/
instance instNormedSpace : NormedSpace ℝ (BoundedCharge X) where
  norm_smul_le c μ := by
    rw [norm_def, totalVariation_smul, smul_apply, smul_eq_mul, Real.norm_eq_abs, norm_def]

theorem norm_eq_apply_univ_of_nonneg {μ : BoundedCharge X} (hμ : 0 ≤ μ) : ‖μ‖ = μ Set.univ := by
  rw [norm_def, totalVariation_of_nonneg hμ]

theorem abs_apply_le_norm (μ : BoundedCharge X) (s : Set X) : |μ s| ≤ ‖μ‖ :=
  (abs_apply_le_totalVariation μ s).trans
    ((apply_le_univ_of_nonneg (totalVariation_nonneg μ) s).trans_eq (norm_def μ).symm)

theorem norm_le_two_mul_of_forall_abs_le {μ : BoundedCharge X} {C : ℝ}
    (hC : ∀ s, MeasurableSet s → |μ s| ≤ C) : ‖μ‖ ≤ 2 * C :=
  (norm_def μ).symm ▸ totalVariation_le_two_mul_bound hC Set.univ

theorem norm_le_two_mul_iSup (μ : BoundedCharge X) : ‖μ‖ ≤ 2 * ⨆ s : Set X, |μ s| :=
  norm_le_two_mul_of_forall_abs_le fun s _ ↦
    le_ciSup ⟨‖μ‖, by rintro _ ⟨t, rfl⟩; exact abs_apply_le_norm μ t⟩ s

/-- The total-variation norm on `BoundedCharge X` is solid, making `ba(X, Σ)` a Banach lattice. -/
instance instHasSolidNorm : HasSolidNorm (BoundedCharge X) where
  solid μ ν h := by
    have huniv : |μ| Set.univ ≤ |ν| Set.univ := h Set.univ MeasurableSet.univ
    rwa [abs_eq_totalVariation μ, abs_eq_totalVariation ν] at huniv

theorem norm_eq_two_mul_posPart_univ_sub (μ : BoundedCharge X) :
    ‖μ‖ = 2 * μ.posPart Set.univ - μ Set.univ := by
  rw [norm_def, totalVariation_apply_eq_two_mul_posPart_sub]

/-- `BoundedCharge X` is a Banach space under the total-variation norm. -/
instance instCompleteSpace : CompleteSpace (BoundedCharge X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hlim (s : Set X) : ∃ l : ℝ, Tendsto (fun n ↦ u n s) atTop (𝓝 l) :=
    cauchySeq_tendsto_of_complete <| Metric.cauchySeq_iff.2 fun ε hε ↦
      let ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
      ⟨N, fun m hm n hn ↦ by
        rw [Real.dist_eq, ← sub_apply]; exact (abs_apply_le_norm (u m - u n) s).trans_lt
          (by simpa [dist_eq_norm] using hN m hm n hn)⟩
  let μFun (s : Set X) : ℝ := (hlim s).choose
  have hμFun (s : Set X) : Tendsto (fun n ↦ u n s) atTop (𝓝 (μFun s)) := (hlim s).choose_spec
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.1 hu 1 one_pos
  have hbdd : ∀ s, MeasurableSet s → |μFun s| ≤ ‖u N₁‖ + 1 := fun s _ ↦
    le_of_tendsto (hμFun s).abs <| by
      filter_upwards [eventually_ge_atTop N₁] with m hm
      have hd : |u m s - u N₁ s| < 1 := by
        rw [← sub_apply]; exact (abs_apply_le_norm (u m - u N₁) s).trans_lt
          (by simpa [dist_eq_norm] using hN₁ m hm N₁ le_rfl)
      linarith [abs_sub_abs_le_abs_sub (u m s) (u N₁ s), abs_apply_le_norm (u N₁) s]
  let μ : BoundedCharge X :=
    ⟨μFun, tendsto_nhds_unique (hμFun ∅) (by simp),
      fun s hs ↦ tendsto_nhds_unique (hμFun s) (by simp [fun n ↦ (u n).apply_not_measurable hs]),
      fun s t hs ht hst ↦ tendsto_nhds_unique (hμFun (s ∪ t)) <| by
        simpa [fun n ↦ (u n).apply_union hs ht hst] using (hμFun s).add (hμFun t),
      ⟨‖u N₁‖ + 1, hbdd⟩⟩
  refine ⟨μ, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hpos_le : (μ - u n).posPart Set.univ ≤ (ε / 2 + (μ - u n) Set.univ) / 2 := by
    refine posPart_apply_le_of_forall MeasurableSet.univ fun E _ hE ↦ ?_
    have hev : ∀ᶠ m in atTop, 2 * (u m - u n) E - (u m - u n) Set.univ ≤ ε / 2 := by
      filter_upwards [eventually_ge_atTop N] with m hm
      have hcompl : (u m - u n) E - (u m - u n) Eᶜ =
          2 * (u m - u n) E - (u m - u n) Set.univ := by rw [(u m - u n).apply_compl hE]; ring
      have htv : |(u m - u n) E - (u m - u n) Eᶜ| ≤ ‖u m - u n‖ :=
        (abs_sub _ _).trans <| (add_le_add (abs_apply_le_totalVariation _ E)
          (abs_apply_le_totalVariation _ Eᶜ)).trans_eq <| by
            rw [norm_def, ← (u m - u n).totalVariation.apply_union hE hE.compl
              disjoint_compl_right, Set.union_compl_self]
      linarith [(le_abs_self _).trans htv, hcompl,
        show ‖u m - u n‖ < ε / 2 by simpa [dist_eq_norm] using hN m hm n hn]
    have htend : Tendsto (fun m ↦ 2 * (u m - u n) E - (u m - u n) Set.univ) atTop
        (𝓝 (2 * (μ - u n) E - (μ - u n) Set.univ)) := by
      have hμ_ev (s : Set X) : μ s = μFun s := by rfl
      simpa [sub_apply, hμ_ev] using
        ((tendsto_const_nhds.mul ((hμFun E).sub tendsto_const_nhds)).sub
          ((hμFun Set.univ).sub tendsto_const_nhds))
    linarith [le_of_tendsto htend hev]
  rw [dist_eq_norm, ← neg_sub μ (u n), norm_neg, norm_eq_two_mul_posPart_univ_sub]; linarith

end Banach

/-! ### 4. Countable additivity and bridges to measures and signed measures -/

section CountablyAdditive

variable {X : Type*} [MeasurableSpace X]

/-- A bounded charge `μ` is countably additive (`μ ∈ ca(X, Σ)`) if `∑' n, μ (f n)` converges to
`μ (⋃ n, f n)` for every pairwise disjoint sequence `(f n)` of measurable sets. -/
def IsCountablyAdditive (μ : BoundedCharge X) : Prop :=
  ∀ f : ℕ → Set X, (∀ n, MeasurableSet (f n)) → Pairwise (Disjoint on f) →
    HasSum (fun n ↦ μ (f n)) (μ (⋃ n, f n))

theorem isCountablyAdditive_def (μ : BoundedCharge X) :
    μ.IsCountablyAdditive ↔ ∀ f : ℕ → Set X, (∀ n, MeasurableSet (f n)) →
      Pairwise (Disjoint on f) → HasSum (fun n ↦ μ (f n)) (μ (⋃ n, f n)) := Iff.rfl

theorem IsCountablyAdditive.hasSum {μ : BoundedCharge X} (hμ : μ.IsCountablyAdditive)
    {f : ℕ → Set X} (hf : ∀ n, MeasurableSet (f n)) (hd : Pairwise (Disjoint on f)) :
    HasSum (fun n ↦ μ (f n)) (μ (⋃ n, f n)) := hμ f hf hd

theorem isCountablyAdditive_zero : (0 : BoundedCharge X).IsCountablyAdditive :=
  fun _ _ _ ↦ by simp [hasSum_zero]

theorem IsCountablyAdditive.add {μ ν : BoundedCharge X} (hμ : μ.IsCountablyAdditive)
    (hν : ν.IsCountablyAdditive) : (μ + ν).IsCountablyAdditive :=
  fun f hf hd ↦ by simpa using (hμ f hf hd).add (hν f hf hd)

theorem IsCountablyAdditive.neg {μ : BoundedCharge X} (hμ : μ.IsCountablyAdditive) :
    (-μ).IsCountablyAdditive := fun f hf hd ↦ by simpa using (hμ f hf hd).neg

theorem IsCountablyAdditive.sub {μ ν : BoundedCharge X} (hμ : μ.IsCountablyAdditive)
    (hν : ν.IsCountablyAdditive) : (μ - ν).IsCountablyAdditive :=
  fun f hf hd ↦ by simpa using (hμ f hf hd).sub (hν f hf hd)

theorem IsCountablyAdditive.smul {c : ℝ} {μ : BoundedCharge X} (hμ : μ.IsCountablyAdditive) :
    (c • μ).IsCountablyAdditive := fun f hf hd ↦ by
  simpa using HasSum.const_smul c (hμ f hf hd)

variable (X) in
/-- The real subspace `ca(X, Σ)` of countably additive bounded charges on `(X, Σ)`. -/
def caSubmodule : Submodule ℝ (BoundedCharge X) where
  carrier := {μ | μ.IsCountablyAdditive}
  zero_mem' := isCountablyAdditive_zero; add_mem' hμ hν := hμ.add hν
  smul_mem' _ _ hμ := hμ.smul

theorem caSubmodule_def :
    (caSubmodule X : Set (BoundedCharge X)) = {μ | μ.IsCountablyAdditive} := by rfl

@[simp, grind =] theorem mem_caSubmodule {μ : BoundedCharge X} :
    μ ∈ caSubmodule X ↔ μ.IsCountablyAdditive := by rfl

private lemma sum_abs_le_norm (μ : BoundedCharge X) {f : ℕ → Set X}
    (hf : ∀ n, MeasurableSet (f n)) (hd : Pairwise (Disjoint on f)) (F : Finset ℕ) :
    ∑ n ∈ F, |μ (f n)| ≤ ‖μ‖ :=
  (Finset.sum_le_sum fun n _ ↦ abs_apply_le_totalVariation μ (f n)).trans_eq
    (μ.totalVariation.apply_biUnion_finset F (fun n _ ↦ hf n) (hd.set_pairwise _)).symm |>.trans
    ((apply_le_univ_of_nonneg (totalVariation_nonneg μ) _).trans_eq (norm_def μ).symm)

/-- Absolute values of a bounded charge on disjoint measurable sets are summable. -/
theorem summable_abs_of_disjoint (μ : BoundedCharge X) {f : ℕ → Set X}
    (hf : ∀ n, MeasurableSet (f n)) (hd : Pairwise (Disjoint on f)) :
    Summable fun n ↦ |μ (f n)| :=
  summable_of_sum_le (c := ‖μ‖) (fun _ ↦ abs_nonneg _) (sum_abs_le_norm μ hf hd)

private lemma isClosed_caSubmodule_tail (u : ℕ → BoundedCharge X) (μ : BoundedCharge X)
    {f : ℕ → Set X} (hf : ∀ n, MeasurableSet (f n)) (hd : Pairwise (Disjoint on f)) (k n : ℕ)
    {ε : ℝ} (hk_norm : ‖μ - u k‖ < ε / 3)
    (hk_n : |∑ i ∈ Finset.range n, u k (f i) - u k (⋃ i, f i)| < ε / 3) :
    |∑ i ∈ Finset.range n, μ (f i) - μ (⋃ i, f i)| < ε := by
  have hfin : |∑ i ∈ Finset.range n, μ (f i) - ∑ i ∈ Finset.range n, u k (f i)| ≤ ‖μ - u k‖ := by
    have heq : (∑ i ∈ Finset.range n, (μ (f i) - u k (f i))) =
        ∑ i ∈ Finset.range n, (μ - u k) (f i) :=
      Finset.sum_congr rfl fun i _ ↦ (sub_apply _ _ _).symm
    rw [← Finset.sum_sub_distrib, heq]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_abs_le_norm (μ - u k) hf hd _)
  have huniv : |u k (⋃ i, f i) - μ (⋃ i, f i)| ≤ ‖μ - u k‖ := by
    rw [abs_sub_comm, ← sub_apply]; exact abs_apply_le_norm (μ - u k) _
  linarith [abs_sub_le (∑ i ∈ Finset.range n, μ (f i)) (∑ i ∈ Finset.range n, u k (f i))
    (μ (⋃ i, f i)), abs_sub_le (∑ i ∈ Finset.range n, u k (f i)) (u k (⋃ i, f i)) (μ (⋃ i, f i))]

/-- `caSubmodule X` is norm-closed in `BoundedCharge X`. -/
theorem isClosed_caSubmodule : IsClosed (caSubmodule X : Set (BoundedCharge X)) := by
  refine IsSeqClosed.isClosed fun u μ hu_mem hu_tend f hf hd ↦ ?_
  rw [hasSum_iff_tendsto_nat_of_summable_norm (summable_abs_of_disjoint μ hf hd)]
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  have hnorm : Tendsto (fun n ↦ ‖μ - u n‖) atTop (𝓝 0) :=
    Metric.tendsto_atTop.2 fun δ hδ ↦
      let ⟨K, hK⟩ := Metric.tendsto_atTop.1 (tendsto_iff_norm_sub_tendsto_zero.1 hu_tend) δ hδ
      ⟨K, fun n hn ↦ by simpa [Real.dist_eq, norm_sub_rev] using hK n hn⟩
  obtain ⟨k, hk⟩ := eventually_atTop.1 (hnorm.eventually (gt_mem_nhds (by positivity : 0 < ε / 3)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((hu_mem k) f hf hd).tendsto_sum_nat.eventually
    (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 3)))
  exact ⟨N, fun n hn ↦ by
    rw [Real.dist_eq]; exact isClosed_caSubmodule_tail u μ hf hd k n (hk k le_rfl)
      (by simpa [Real.dist_eq] using hN n hn)⟩

theorem tendsto_iUnion_of_isCountablyAdditive {μ : BoundedCharge X} (hμ : μ.IsCountablyAdditive)
    {s : ℕ → Set X} (hm : Monotone s) (hs : ∀ n, MeasurableSet (s n)) :
    Tendsto (fun n ↦ μ (s n)) atTop (𝓝 (μ (⋃ n, s n))) := by
  have hsum : HasSum (fun n ↦ μ (disjointed s n)) (μ (⋃ n, s n)) :=
    iUnion_disjointed (f := s) ▸ hμ _ (MeasurableSet.disjointed hs) (disjoint_disjointed s)
  have hpart (n : ℕ) : μ (s n) = ∑ i ∈ Finset.range (n + 1), μ (disjointed s i) := by
    rw [← μ.apply_biUnion_finset (Finset.range (n + 1)) (fun i _ ↦ MeasurableSet.disjointed hs i)
      ((disjoint_disjointed s).set_pairwise _), biUnion_range_succ_disjointed, hm.partialSups_eq]
  simpa only [Function.comp_def, ← hpart] using hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

theorem tendsto_iInter_of_isCountablyAdditive {μ : BoundedCharge X} (hμ : μ.IsCountablyAdditive)
    {s : ℕ → Set X} (hm : Antitone s) (hs : ∀ n, MeasurableSet (s n)) :
    Tendsto (fun n ↦ μ (s n)) atTop (𝓝 (μ (⋂ n, s n))) := by
  have hI (n : ℕ) : μ (s n) = μ Set.univ - μ (s n)ᶜ := by rw [μ.apply_compl (hs n)]; ring
  have hJ : μ (⋂ n, s n) = μ Set.univ - μ (⋃ n, (s n)ᶜ) := by
    rw [← Set.compl_iInter, μ.apply_compl (MeasurableSet.iInter hs)]; ring
  simp_rw [hI, hJ]; exact tendsto_const_nhds.sub (tendsto_iUnion_of_isCountablyAdditive hμ
    (fun _ _ h ↦ Set.compl_subset_compl.2 (hm h)) (fun n ↦ (hs n).compl))

theorem tendsto_zero_of_isCountablyAdditive {μ : BoundedCharge X} (hμ : μ.IsCountablyAdditive)
    {s : ℕ → Set X} (hm : Antitone s) (hs : ∀ n, MeasurableSet (s n)) (h0 : (⋂ n, s n) = ∅) :
    Tendsto (fun n ↦ μ (s n)) atTop (𝓝 0) := by
  simpa [h0] using tendsto_iInter_of_isCountablyAdditive hμ hm hs

/-- A nonnegative bounded charge is countably additive iff it is continuous from above at `∅`. -/
theorem isCountablyAdditive_iff_tendsto_zero_of_nonneg {μ : BoundedCharge X} (hμ : 0 ≤ μ) :
    μ.IsCountablyAdditive ↔ ∀ s : ℕ → Set X, (∀ n, MeasurableSet (s n)) → Antitone s →
      (⋂ n, s n) = ∅ → Tendsto (fun n ↦ μ (s n)) atTop (𝓝 0) := by
  refine ⟨fun h _ hs hm h0 ↦ tendsto_zero_of_isCountablyAdditive h hm hs h0, fun h f hf hd ↦ ?_⟩
  refine hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ nonneg_apply hμ (f n)) _ |>.2 ?_
  let b : ℕ → Set X := fun n ↦ (⋃ k, f k) \ (⋃ k ∈ Finset.range n, f k)
  have hb_empty : (⋂ n, b n) = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ by
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (Set.mem_iInter.1 hx 0).1
    exact (Set.mem_iInter.1 hx (k + 1)).2
      (Set.mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_self k)) hk)
  have hb_eq (n : ℕ) : μ (⋃ k, f k) - μ (b n) = ∑ k ∈ Finset.range n, μ (f k) := by
    rw [μ.apply_sdiff (Finset.measurableSet_biUnion _ fun k _ ↦ hf k) (MeasurableSet.iUnion hf)
      (Set.iUnion₂_subset fun k _ ↦ Set.subset_iUnion f k),
      μ.apply_biUnion_finset (Finset.range n) (fun k _ ↦ hf k) (hd.set_pairwise _)]; ring
  simpa [hb_eq] using (tendsto_const_nhds (x := μ (⋃ k, f k))).sub
    (h b (fun n ↦ (MeasurableSet.iUnion hf).diff (Finset.measurableSet_biUnion _ fun k _ ↦ hf k))
      (fun _ _ hmn _ hx ↦ ⟨hx.1, fun hxm ↦ hx.2
        (Set.biUnion_mono (Finset.range_mono hmn) (fun _ _ ↦ le_rfl) hxm)⟩) hb_empty)

/-- Squeeze lemma: a nonnegative charge dominated by a countably additive charge is countably
additive. -/
theorem isCountablyAdditive_of_le_of_nonneg {ν μ : BoundedCharge X} (hν : 0 ≤ ν) (hνμ : ν ≤ μ)
    (hμ : μ.IsCountablyAdditive) : ν.IsCountablyAdditive :=
  (isCountablyAdditive_iff_tendsto_zero_of_nonneg hν).2 fun s hs hm h0 ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_zero_of_isCountablyAdditive hμ hm hs h0) (fun n ↦ nonneg_apply hν (s n))
      (fun n ↦ hνμ (s n) (hs n))

/-- The positive part of a countably additive bounded charge is countably additive. -/
theorem IsCountablyAdditive.posPart {μ : BoundedCharge X} (hμ : μ.IsCountablyAdditive) :
    μ.posPart.IsCountablyAdditive := by
  refine (isCountablyAdditive_iff_tendsto_zero_of_nonneg (posPart_nonneg μ)).2
    fun A hA hA_anti hA_empty ↦ Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨B, hBA, hB_meas, hB_gt⟩ := exists_measurable_subset_lt_posPart (hA 0)
    (sub_lt_self (μ.posPart (A 0)) (half_pos hε))
  have htend : Tendsto (fun m ↦ μ (B ∩ A m)) atTop (𝓝 0) := tendsto_zero_of_isCountablyAdditive hμ
    (fun _ _ hij ↦ Set.inter_subset_inter_right B (hA_anti hij)) (fun m ↦ hB_meas.inter (hA m))
    (by rw [← Set.inter_iInter, hA_empty, Set.inter_empty])
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htend (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm ↦ ?_⟩
  have hsplit : μ.posPart (A 0) = μ.posPart (A 0 \ A m) + μ.posPart (A m) := by
    rw [← μ.posPart.apply_union ((hA 0).diff (hA m)) (hA m) disjoint_sdiff_self_left,
      Set.sdiff_union_of_subset (hA_anti (Nat.zero_le m))]
  have hB_pos := apply_le_posPart_of_subset μ ((hA 0).diff (hA m)) (hB_meas.diff (hA m))
    (Set.sdiff_subset_sdiff_left hBA)
  have hB_eq : μ (B \ A m) = μ B - μ (B ∩ A m) := by
    rw [show B \ A m = B \ (B ∩ A m) by ext x; simp,
      μ.apply_sdiff (hB_meas.inter (hA m)) hB_meas Set.inter_subset_left]
  have hm_lt : μ (B ∩ A m) < ε / 2 :=
    (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN m hm)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (nonneg_apply (posPart_nonneg μ) (A m))]; linarith

theorem IsCountablyAdditive.negPart {μ : BoundedCharge X} (hμ : μ.IsCountablyAdditive) :
    μ.negPart.IsCountablyAdditive := hμ.neg.posPart

theorem IsCountablyAdditive.totalVariation {μ : BoundedCharge X} (hμ : μ.IsCountablyAdditive) :
    μ.totalVariation.IsCountablyAdditive := totalVariation_def μ ▸ hμ.posPart.add hμ.negPart

/-- The Dirac point-mass charge at `x : X`, valid on any measurable space `(X, Σ)`. -/
def dirac (x : X) : BoundedCharge X where
  toFun s := by classical exact if MeasurableSet s ∧ x ∈ s then 1 else 0
  empty' := by simp
  not_measurable' s hs := by classical simp [hs]
  union' s t hs ht hst := by
    classical by_cases hxs : x ∈ s <;> by_cases hxt : x ∈ t
    · exact False.elim (hst.le_bot ⟨hxs, hxt⟩)
    all_goals simp [hs, ht, hs.union ht, hxs, hxt]
  bounded' := ⟨1, fun s _ ↦ by classical split_ifs <;> norm_num⟩

@[simp] theorem dirac_apply_of_mem (x : X) {s : Set X} (hs : MeasurableSet s) (hx : x ∈ s) :
    dirac x s = 1 := by classical rw [dirac]; exact ite_eq_left ⟨hs, hx⟩

@[simp] theorem dirac_apply_of_notMem (x : X) {s : Set X} (hx : x ∉ s) : dirac x s = 0 := by
  classical rw [dirac]; exact ite_eq_right fun h ↦ hx h.2

@[simp] theorem dirac_apply (x : X) {s : Set X} (hs : MeasurableSet s) :
    dirac x s = s.indicator 1 x := by
  by_cases hx : x ∈ s <;> simp [hs, hx]

theorem dirac_nonneg (x : X) : 0 ≤ dirac x := fun s hs ↦ by
  rw [dirac_apply x hs]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x

@[simp] theorem norm_dirac (x : X) : ‖dirac x‖ = 1 := by
  rw [norm_eq_apply_univ_of_nonneg (dirac_nonneg x),
    dirac_apply_of_mem x MeasurableSet.univ (Set.mem_univ x)]

/-- Every Dirac charge is countably additive. -/
theorem isCountablyAdditive_dirac (x : X) : (dirac x).IsCountablyAdditive := by
  intro f hf hd
  by_cases hx : x ∈ ⋃ n, f n
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
    rw [dirac_apply_of_mem x (MeasurableSet.iUnion hf) hx]
    have hsingle : (fun n ↦ dirac x (f n)) = fun n ↦ if n = k then (1 : ℝ) else 0 := by
      ext n
      split_ifs with hn
      · exact dirac_apply_of_mem x (hf n) (hn ▸ hk)
      · exact dirac_apply_of_notMem x fun hxn ↦ (hd hn).le_bot ⟨hxn, hk⟩
    exact hsingle ▸ hasSum_ite_eq k 1
  · have hx' : ∀ n, dirac x (f n) = 0 :=
      fun n ↦ dirac_apply_of_notMem x fun hxn ↦ hx (Set.mem_iUnion.2 ⟨n, hxn⟩)
    simp [dirac_apply_of_notMem x hx, hx', hasSum_zero]

end CountablyAdditive

/-! ### 5. Purely finitely additive charges and Alexandroff–Yosida–Hewitt decomposition -/

section YosidaHewitt

variable {X : Type*} [MeasurableSpace X]

/-- A bounded charge `μ` is purely finitely additive (`μ ∈ pfa(X, Σ)`) if the only nonnegative
countably additive charge dominated by `μ.posPart` or by `μ.negPart` is `0`. -/
def IsPurelyFinitelyAdditive (μ : BoundedCharge X) : Prop :=
  (∀ ν : BoundedCharge X, 0 ≤ ν → ν ≤ μ.posPart → ν.IsCountablyAdditive → ν = 0) ∧
    (∀ ν : BoundedCharge X, 0 ≤ ν → ν ≤ μ.negPart → ν.IsCountablyAdditive → ν = 0)

theorem isPurelyFinitelyAdditive_def (μ : BoundedCharge X) :
    μ.IsPurelyFinitelyAdditive ↔
      (∀ ν : BoundedCharge X, 0 ≤ ν → ν ≤ μ.posPart → ν.IsCountablyAdditive → ν = 0) ∧
        (∀ ν : BoundedCharge X, 0 ≤ ν → ν ≤ μ.negPart → ν.IsCountablyAdditive → ν = 0) :=
  Iff.rfl

/-- For a nonnegative bounded charge `μ`, pure finite additivity reduces to having no nonzero
countably additive minorant `0 ≤ ν ≤ μ`. -/
theorem isPurelyFinitelyAdditive_iff_of_nonneg {μ : BoundedCharge X} (hμ : 0 ≤ μ) :
    μ.IsPurelyFinitelyAdditive ↔
      ∀ ν : BoundedCharge X, 0 ≤ ν → ν ≤ μ → ν.IsCountablyAdditive → ν = 0 := by
  rw [isPurelyFinitelyAdditive_def, posPart_of_nonneg hμ, negPart_of_nonneg hμ]
  exact ⟨fun h ν hν0 hνμ hca ↦ h.1 ν hν0 hνμ hca,
    fun h ↦ ⟨h, fun ν hν0 hνle _ ↦ le_antisymm hνle hν0⟩⟩

theorem isPurelyFinitelyAdditive_zero : (0 : BoundedCharge X).IsPurelyFinitelyAdditive :=
  (isPurelyFinitelyAdditive_iff_of_nonneg le_rfl).2 fun _ hν0 hνle _ ↦ le_antisymm hνle hν0

theorem IsPurelyFinitelyAdditive.neg {μ : BoundedCharge X} (hμ : μ.IsPurelyFinitelyAdditive) :
    (-μ).IsPurelyFinitelyAdditive := ⟨by simpa using hμ.2, by simpa using hμ.1⟩

theorem IsPurelyFinitelyAdditive.of_le_of_nonneg {μ ν : BoundedCharge X} (hμ : 0 ≤ μ)
    (hμν : μ ≤ ν) (hν : ν.IsPurelyFinitelyAdditive) : μ.IsPurelyFinitelyAdditive :=
  (isPurelyFinitelyAdditive_iff_of_nonneg hμ).2 fun η hη0 hημ hca ↦
    (isPurelyFinitelyAdditive_iff_of_nonneg (hμ.trans hμν)).1 hν η hη0 (hημ.trans hμν) hca

private lemma pfa_smul_nonneg_aux {a : ℝ} (ha : 0 < a) {τ η : BoundedCharge X}
    (h : ∀ ν, 0 ≤ ν → ν ≤ τ → ν.IsCountablyAdditive → ν = 0) (hη0 : 0 ≤ η)
    (hηle : η ≤ a • τ) (hca : η.IsCountablyAdditive) : η = 0 := by
  have hinv : 0 ≤ a⁻¹ := inv_nonneg.2 ha.le
  have hle : a⁻¹ • η ≤ τ := by
    simpa [smul_smul, inv_mul_cancel₀ ha.ne'] using smul_le_smul_of_nonneg_left hηle hinv
  simpa [smul_smul, mul_inv_cancel₀ ha.ne'] using
    congrArg (a • ·) (h (a⁻¹ • η) (smul_nonneg hinv hη0) hle hca.smul)

theorem IsPurelyFinitelyAdditive.smul {c : ℝ} {μ : BoundedCharge X}
    (hμ : μ.IsPurelyFinitelyAdditive) : (c • μ).IsPurelyFinitelyAdditive := by
  have hnonneg {a : ℝ} (ha : 0 ≤ a) {η : BoundedCharge X} (hη : η.IsPurelyFinitelyAdditive) :
      (a • η).IsPurelyFinitelyAdditive :=
    ha.eq_or_lt.elim (fun h0 ↦ h0 ▸ (zero_smul ℝ η).symm ▸ isPurelyFinitelyAdditive_zero)
      fun hapos ↦ ⟨fun _ hν0 hνle hca ↦
        pfa_smul_nonneg_aux hapos hη.1 hν0 ((posPart_smul_of_nonneg ha η) ▸ hνle) hca,
        fun _ hν0 hνle hca ↦
          pfa_smul_nonneg_aux hapos hη.2 hν0 ((negPart_smul_of_nonneg ha η) ▸ hνle) hca⟩
  exact (le_total 0 c).elim (hnonneg · hμ) fun hc ↦ by
    simpa [neg_smul_neg] using hnonneg (neg_nonneg.2 hc) hμ.neg

private lemma isPurelyFinitelyAdditive_add_of_nonneg {μ₁ μ₂ : BoundedCharge X}
    (hμ₁0 : 0 ≤ μ₁) (hμ₂0 : 0 ≤ μ₂) (hμ₁ : μ₁.IsPurelyFinitelyAdditive)
    (hμ₂ : μ₂.IsPurelyFinitelyAdditive) : (μ₁ + μ₂).IsPurelyFinitelyAdditive := by
  refine (isPurelyFinitelyAdditive_iff_of_nonneg (add_nonneg hμ₁0 hμ₂0)).2 fun η hη0 hηle hca ↦ ?_
  have hpos_zero : (η - μ₂).posPart = 0 :=
    (isPurelyFinitelyAdditive_iff_of_nonneg hμ₁0).1 hμ₁ _ (posPart_nonneg _)
      (posPart_negPart_le_of_sub_eq hμ₁0 (sub_nonneg.2 hηle)
        (by abel : μ₁ - (μ₁ + μ₂ - η) = η - μ₂)).1
      (isCountablyAdditive_of_le_of_nonneg (posPart_nonneg _)
        (posPart_negPart_le_of_sub_eq hη0 hμ₂0 rfl).1 hca)
  exact (isPurelyFinitelyAdditive_iff_of_nonneg hμ₂0).1 hμ₂ η hη0
    (sub_nonpos.1 ((le_posPart (η - μ₂)).trans_eq hpos_zero)) hca

theorem IsPurelyFinitelyAdditive.add {μ₁ μ₂ : BoundedCharge X}
    (hμ₁ : μ₁.IsPurelyFinitelyAdditive) (hμ₂ : μ₂.IsPurelyFinitelyAdditive) :
    (μ₁ + μ₂).IsPurelyFinitelyAdditive :=
  ⟨(isPurelyFinitelyAdditive_iff_of_nonneg (posPart_nonneg _)).1 <|
    .of_le_of_nonneg (posPart_nonneg _) (posPart_add_le μ₁ μ₂)
      (isPurelyFinitelyAdditive_add_of_nonneg (posPart_nonneg μ₁) (posPart_nonneg μ₂)
        ((isPurelyFinitelyAdditive_iff_of_nonneg (posPart_nonneg μ₁)).2 hμ₁.1)
        ((isPurelyFinitelyAdditive_iff_of_nonneg (posPart_nonneg μ₂)).2 hμ₂.1)),
   (isPurelyFinitelyAdditive_iff_of_nonneg (negPart_nonneg _)).1 <|
    .of_le_of_nonneg (negPart_nonneg _) (negPart_add_le μ₁ μ₂)
      (isPurelyFinitelyAdditive_add_of_nonneg (negPart_nonneg μ₁) (negPart_nonneg μ₂)
        ((isPurelyFinitelyAdditive_iff_of_nonneg (negPart_nonneg μ₁)).2 hμ₁.2)
        ((isPurelyFinitelyAdditive_iff_of_nonneg (negPart_nonneg μ₂)).2 hμ₂.2))⟩

theorem IsPurelyFinitelyAdditive.sub {μ₁ μ₂ : BoundedCharge X}
    (hμ₁ : μ₁.IsPurelyFinitelyAdditive) (hμ₂ : μ₂.IsPurelyFinitelyAdditive) :
    (μ₁ - μ₂).IsPurelyFinitelyAdditive := by rw [sub_eq_add_neg]; exact hμ₁.add hμ₂.neg

variable (X) in
/-- The real subspace `pfa(X, Σ)` of purely finitely additive bounded charges on `(X, Σ)`. -/
def pfaSubmodule : Submodule ℝ (BoundedCharge X) where
  carrier := {μ | μ.IsPurelyFinitelyAdditive}
  zero_mem' := isPurelyFinitelyAdditive_zero; add_mem' hμ hν := hμ.add hν
  smul_mem' _ _ hμ := hμ.smul

theorem pfaSubmodule_def :
    (pfaSubmodule X : Set (BoundedCharge X)) = {μ | μ.IsPurelyFinitelyAdditive} := by rfl

@[simp, grind =] theorem mem_pfaSubmodule {μ : BoundedCharge X} :
    μ ∈ pfaSubmodule X ↔ μ.IsPurelyFinitelyAdditive := by rfl

theorem isPurelyFinitelyAdditive_iff_totalVariation (μ : BoundedCharge X) :
    μ.IsPurelyFinitelyAdditive ↔ μ.totalVariation.IsPurelyFinitelyAdditive := by
  rw [isPurelyFinitelyAdditive_iff_of_nonneg (totalVariation_nonneg μ), totalVariation_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun ν hν0 hνpos hca ↦ h ν hν0
    (hνpos.trans (le_add_of_nonneg_right (negPart_nonneg μ))) hca,
    fun ν hν0 hνneg hca ↦ h ν hν0 (hνneg.trans (le_add_of_nonneg_left (posPart_nonneg μ))) hca⟩⟩
  have h1 := (isPurelyFinitelyAdditive_iff_of_nonneg (posPart_nonneg μ)).2 h.1
  have h2 := (isPurelyFinitelyAdditive_iff_of_nonneg (negPart_nonneg μ)).2 h.2
  exact (isPurelyFinitelyAdditive_iff_of_nonneg (add_nonneg (posPart_nonneg μ)
    (negPart_nonneg μ))).1 (h1.add h2)

/-- The simplex of finitely additive probability charges `{ μ ∈ ba(X, Σ) | 0 ≤ μ ∧ μ(X) = 1 }`. -/
def probSimplex (X : Type*) [MeasurableSpace X] : Set (BoundedCharge X) :=
  {μ | 0 ≤ μ ∧ μ Set.univ = 1}

/-- The simplex of countably additive probability charges. -/
def caProbSimplex (X : Type*) [MeasurableSpace X] : Set (BoundedCharge X) :=
  {μ | 0 ≤ μ ∧ μ Set.univ = 1 ∧ μ.IsCountablyAdditive}

/-- The simplex of purely finitely additive probability charges. -/
def pfaProbSimplex (X : Type*) [MeasurableSpace X] : Set (BoundedCharge X) :=
  {μ | 0 ≤ μ ∧ μ Set.univ = 1 ∧ μ.IsPurelyFinitelyAdditive}

@[grind =] theorem mem_probSimplex_iff {μ : BoundedCharge X} :
    μ ∈ probSimplex X ↔ 0 ≤ μ ∧ μ Set.univ = 1 := Iff.rfl

@[grind =] theorem mem_caProbSimplex_iff {μ : BoundedCharge X} :
    μ ∈ caProbSimplex X ↔ 0 ≤ μ ∧ μ Set.univ = 1 ∧ μ.IsCountablyAdditive := Iff.rfl

@[grind =] theorem mem_pfaProbSimplex_iff {μ : BoundedCharge X} :
    μ ∈ pfaProbSimplex X ↔ 0 ≤ μ ∧ μ Set.univ = 1 ∧ μ.IsPurelyFinitelyAdditive := Iff.rfl

/-- `probSimplex X` is convex. -/
theorem convex_probSimplex (X : Type*) [MeasurableSpace X] : Convex ℝ (probSimplex X) := by
  rintro μ ⟨hμ0, hμ1⟩ ν ⟨hν0, hν1⟩ a b ha hb hab
  exact ⟨add_nonneg (smul_nonneg ha hμ0) (smul_nonneg hb hν0), by
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hμ1, hν1, mul_one, mul_one,
      hab]⟩

/-- Only `0` is both countably additive and purely finitely additive. -/
theorem eq_zero_of_isCountablyAdditive_of_isPurelyFinitelyAdditive {μ : BoundedCharge X}
    (hca : μ.IsCountablyAdditive) (hpfa : μ.IsPurelyFinitelyAdditive) : μ = 0 := by
  rw [← posPart_sub_negPart μ, hpfa.1 μ.posPart (posPart_nonneg μ) le_rfl hca.posPart,
    hpfa.2 μ.negPart (negPart_nonneg μ) le_rfl hca.negPart, sub_zero]

private lemma apply_singleton_eq_zero_of_nonneg {ν : BoundedCharge X} (hν0 : 0 ≤ ν)
    (hpfa : ν.IsPurelyFinitelyAdditive) {x : X} (hx : MeasurableSet ({x} : Set X)) : ν {x} = 0 := by
  have hη_le : ν {x} • dirac x ≤ ν := fun s hs ↦ by
    rw [smul_apply, smul_eq_mul, dirac_apply x hs]
    by_cases hxs : x ∈ s
    · simpa [hxs] using mono_of_nonneg hν0 hx hs (Set.singleton_subset_iff.2 hxs)
    · simpa [hxs] using nonneg_apply hν0 s
  have h0 := (isPurelyFinitelyAdditive_iff_of_nonneg hν0).1 hpfa (ν {x} • dirac x)
    (smul_nonneg (nonneg_apply hν0 {x}) (dirac_nonneg x)) hη_le (isCountablyAdditive_dirac x).smul
  simpa [dirac_apply_of_mem x hx (Set.mem_singleton x)] using
    congrArg (fun τ : BoundedCharge X ↦ τ {x}) h0

/-- Any purely finitely additive charge vanishes on every measurable singleton. -/
theorem IsPurelyFinitelyAdditive.apply_singleton_eq_zero {μ : BoundedCharge X}
    (hpfa : μ.IsPurelyFinitelyAdditive) {x : X} (hx : MeasurableSet ({x} : Set X)) : μ {x} = 0 := by
  rw [← posPart_sub_negPart μ, sub_apply,
    apply_singleton_eq_zero_of_nonneg (posPart_nonneg μ)
      ((isPurelyFinitelyAdditive_iff_of_nonneg (posPart_nonneg μ)).2 hpfa.1) hx,
    apply_singleton_eq_zero_of_nonneg (negPart_nonneg μ)
      ((isPurelyFinitelyAdditive_iff_of_nonneg (negPart_nonneg μ)).2 hpfa.2) hx, sub_zero]

private lemma caPartNonneg_exists (μ : BoundedCharge X) (hμ : 0 ≤ μ) :
    ∃ c : BoundedCharge X, 0 ≤ c ∧ c ≤ μ ∧ c.IsCountablyAdditive ∧
      (μ - c).IsPurelyFinitelyAdditive := by
  classical
  let S : Set (BoundedCharge X) := {η | 0 ≤ η ∧ η ≤ μ ∧ η.IsCountablyAdditive}
  let vals : Set ℝ := {r | ∃ η ∈ S, η Set.univ = r}
  have h0_mem : (0 : ℝ) ∈ vals := ⟨0, ⟨le_rfl, hμ, isCountablyAdditive_zero⟩, rfl⟩
  have hbdd : BddAbove vals := ⟨μ Set.univ, by rintro _ ⟨η, hη, rfl⟩; exact hη.2.1 Set.univ .univ⟩
  obtain ⟨r, _, hr_tend, hr_mem⟩ := exists_seq_tendsto_sSup ⟨0, h0_mem⟩ hbdd
  let lam : ℕ → BoundedCharge X := fun n ↦ (hr_mem n).choose
  have hlamS (n : ℕ) : lam n ∈ S := (hr_mem n).choose_spec.1
  let nu : ℕ → BoundedCharge X := Nat.rec (lam 0) fun n acc ↦ acc ⊔ lam (n + 1)
  have hnuS : ∀ n, nu n ∈ S := fun n ↦ by
    induction n with
    | zero => exact hlamS 0
    | succ n ih =>
      refine ⟨ih.1.trans le_sup_left, sup_le ih.2.1 (hlamS (n + 1)).2.1, ?_⟩
      change (nu n ⊔ lam (n + 1)).IsCountablyAdditive; rw [sup_eq_add_posPart_sub]
      exact ih.2.2.add ((hlamS (n + 1)).2.2.sub ih.2.2).posPart
  have hnu_mono : Monotone nu := monotone_nat_of_le_succ fun _ ↦ le_sup_left
  have hnu_tend : Tendsto (fun n ↦ nu n Set.univ) atTop (𝓝 (sSup vals)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hr_tend tendsto_const_nhds
      (fun n ↦ by
        rw [← (hr_mem n).choose_spec.2]
        exact (Nat.casesOn n le_rfl fun _ ↦ le_sup_right : lam n ≤ nu n) Set.univ .univ)
      (fun n ↦ le_csSup hbdd ⟨nu n, hnuS n, rfl⟩)
  have hnu_cauchy : CauchySeq nu := Metric.cauchySeq_iff.2 fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hnu_tend.cauchySeq ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rcases le_total n m with hnm | hmn
    · rw [dist_eq_norm, norm_eq_apply_univ_of_nonneg (sub_nonneg.2 (hnu_mono hnm)), sub_apply]
      exact (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN m hm n hn)
    · rw [dist_comm, dist_eq_norm, norm_eq_apply_univ_of_nonneg (sub_nonneg.2 (hnu_mono hmn)),
        sub_apply]
      exact (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN n hn m hm)
  obtain ⟨c, hc_tend⟩ := cauchySeq_tendsto_of_complete hnu_cauchy
  have hc_pt (s : Set X) : Tendsto (fun n ↦ nu n s) atTop (𝓝 (c s)) :=
    Metric.tendsto_atTop.2 fun ε hε ↦ let ⟨N, hN⟩ := Metric.tendsto_atTop.1 hc_tend ε hε
      ⟨N, fun n hn ↦ by
        rw [Real.dist_eq, ← sub_apply]
        exact (abs_apply_le_norm (nu n - c) s).trans_lt (by simpa [dist_eq_norm] using hN n hn)⟩
  have hc0 : 0 ≤ c := fun s _ ↦ by
    rw [zero_apply]; exact le_of_tendsto_of_tendsto' tendsto_const_nhds (hc_pt s)
      fun n ↦ nonneg_apply (hnuS n).1 s
  have hcμ : c ≤ μ := fun s hs ↦
    le_of_tendsto (hc_pt s) (Eventually.of_forall fun n ↦ (hnuS n).2.1 s hs)
  have hc_ca : c.IsCountablyAdditive :=
    isClosed_caSubmodule.mem_of_tendsto hc_tend (Eventually.of_forall fun n ↦ (hnuS n).2.2)
  have hc_univ : c Set.univ = sSup vals := tendsto_nhds_unique (hc_pt Set.univ) hnu_tend
  refine ⟨c, hc0, hcμ, hc_ca, (isPurelyFinitelyAdditive_iff_of_nonneg (sub_nonneg.2 hcμ)).2
    fun η hη0 hηle hηca ↦ ?_⟩
  have hsum_le : c Set.univ + η Set.univ ≤ sSup vals := by
    simpa [add_apply] using
      le_csSup hbdd ⟨c + η, ⟨add_nonneg hc0 hη0, add_le_of_le_sub_left hηle, hc_ca.add hηca⟩, rfl⟩
  rw [← norm_eq_zero, norm_eq_apply_univ_of_nonneg hη0]
  exact le_antisymm (by linarith) (nonneg_apply hη0 Set.univ)

private def caPartNonneg (μ : BoundedCharge X) (hμ : 0 ≤ μ) : BoundedCharge X :=
  (caPartNonneg_exists μ hμ).choose

private lemma caPartNonneg_spec (μ : BoundedCharge X) (hμ : 0 ≤ μ) :
    0 ≤ caPartNonneg μ hμ ∧ caPartNonneg μ hμ ≤ μ ∧ (caPartNonneg μ hμ).IsCountablyAdditive ∧
      (μ - caPartNonneg μ hμ).IsPurelyFinitelyAdditive := (caPartNonneg_exists μ hμ).choose_spec

/-- The countably additive part `μ.caPart` in the Alexandroff–Yosida–Hewitt decomposition of `μ`. -/
def caPart (μ : BoundedCharge X) : BoundedCharge X :=
  caPartNonneg μ.posPart (posPart_nonneg μ) - caPartNonneg μ.negPart (negPart_nonneg μ)

/-- The purely finitely additive part `μ.pfaPart := μ - μ.caPart`. -/
def pfaPart (μ : BoundedCharge X) : BoundedCharge X := μ - μ.caPart

/-- The countably additive Yosida–Hewitt component `μ.caPart` is countably additive. -/
theorem isCountablyAdditive_caPart (μ : BoundedCharge X) : μ.caPart.IsCountablyAdditive := by
  rw [caPart]; exact (caPartNonneg_spec μ.posPart (posPart_nonneg μ)).2.2.1.sub
    (caPartNonneg_spec μ.negPart (negPart_nonneg μ)).2.2.1

/-- The purely finitely additive Yosida–Hewitt component `μ.pfaPart` is purely finitely additive. -/
theorem isPurelyFinitelyAdditive_pfaPart (μ : BoundedCharge X) :
    μ.pfaPart.IsPurelyFinitelyAdditive := by
  have hsplit : μ.pfaPart = (μ.posPart - caPartNonneg μ.posPart (posPart_nonneg μ)) -
      (μ.negPart - caPartNonneg μ.negPart (negPart_nonneg μ)) := by
    rw [pfaPart, caPart]; conv_lhs => lhs; rw [← posPart_sub_negPart μ]
    abel
  rw [hsplit]; exact (caPartNonneg_spec μ.posPart (posPart_nonneg μ)).2.2.2.sub
    (caPartNonneg_spec μ.negPart (negPart_nonneg μ)).2.2.2

@[simp] theorem caPart_add_pfaPart (μ : BoundedCharge X) : μ.caPart + μ.pfaPart = μ := by
  rw [pfaPart, add_sub_cancel]

/-- Uniqueness of the Alexandroff–Yosida–Hewitt decomposition. -/
theorem eq_caPart_and_pfaPart {μ μ₁ μ₂ : BoundedCharge X} (hsum : μ₁ + μ₂ = μ)
    (h₁ : μ₁.IsCountablyAdditive) (h₂ : μ₂.IsPurelyFinitelyAdditive) :
    μ₁ = μ.caPart ∧ μ₂ = μ.pfaPart := by
  have hdiff_pfa : (μ₁ - μ.caPart).IsPurelyFinitelyAdditive := by
    have heq : μ₁ - μ.caPart = μ.pfaPart - μ₂ := by
      have htot := hsum.trans (caPart_add_pfaPart μ).symm
      calc μ₁ - μ.caPart = (μ₁ + μ₂) - μ.caPart - μ₂ := by abel
        _ = (μ.caPart + μ.pfaPart) - μ.caPart - μ₂ := by rw [htot]
        _ = μ.pfaPart - μ₂ := by abel
    rw [heq]; exact (isPurelyFinitelyAdditive_pfaPart μ).sub h₂
  have hca : μ₁ = μ.caPart := sub_eq_zero.1 <|
    eq_zero_of_isCountablyAdditive_of_isPurelyFinitelyAdditive
      (h₁.sub (isCountablyAdditive_caPart μ)) hdiff_pfa
  refine ⟨hca, add_left_cancel (a := μ.caPart) ?_⟩
  calc μ.caPart + μ₂ = μ₁ + μ₂ := by rw [hca]
    _ = μ := hsum
    _ = μ.caPart + μ.pfaPart := (caPart_add_pfaPart μ).symm

theorem caPart_nonneg_of_nonneg {μ : BoundedCharge X} (hμ : 0 ≤ μ) : 0 ≤ μ.caPart :=
  (eq_caPart_and_pfaPart (add_sub_cancel (caPartNonneg μ hμ) μ) (caPartNonneg_spec μ hμ).2.2.1
    (caPartNonneg_spec μ hμ).2.2.2).1 ▸ (caPartNonneg_spec μ hμ).1

theorem pfaPart_nonneg_of_nonneg {μ : BoundedCharge X} (hμ : 0 ≤ μ) : 0 ≤ μ.pfaPart :=
  (eq_caPart_and_pfaPart (add_sub_cancel (caPartNonneg μ hμ) μ) (caPartNonneg_spec μ hμ).2.2.1
    (caPartNonneg_spec μ hμ).2.2.2).2 ▸ sub_nonneg.2 (caPartNonneg_spec μ hμ).2.1

theorem caPart_le_of_nonneg {μ : BoundedCharge X} (hμ : 0 ≤ μ) : μ.caPart ≤ μ :=
  (le_add_of_nonneg_right (pfaPart_nonneg_of_nonneg hμ)).trans_eq (caPart_add_pfaPart μ)

theorem pfaPart_le_of_nonneg {μ : BoundedCharge X} (hμ : 0 ≤ μ) : μ.pfaPart ≤ μ :=
  (le_add_of_nonneg_left (caPart_nonneg_of_nonneg hμ)).trans_eq (caPart_add_pfaPart μ)

@[simp] theorem caPart_zero : (0 : BoundedCharge X).caPart = 0 :=
  ((eq_caPart_and_pfaPart (add_zero 0) isCountablyAdditive_zero
    isPurelyFinitelyAdditive_zero).1).symm

@[simp] theorem pfaPart_zero : (0 : BoundedCharge X).pfaPart = 0 := by simp [pfaPart]

theorem caPart_eq_self_of_isCountablyAdditive {μ : BoundedCharge X} (hμ : μ.IsCountablyAdditive) :
    μ.caPart = μ := ((eq_caPart_and_pfaPart (add_zero μ) hμ isPurelyFinitelyAdditive_zero).1).symm

theorem pfaPart_eq_zero_of_isCountablyAdditive {μ : BoundedCharge X} (hμ : μ.IsCountablyAdditive) :
    μ.pfaPart = 0 := ((eq_caPart_and_pfaPart (add_zero μ) hμ isPurelyFinitelyAdditive_zero).2).symm

theorem caPart_eq_zero_of_isPurelyFinitelyAdditive {μ : BoundedCharge X}
    (hμ : μ.IsPurelyFinitelyAdditive) : μ.caPart = 0 :=
  ((eq_caPart_and_pfaPart (zero_add μ) isCountablyAdditive_zero hμ).1).symm

theorem pfaPart_eq_self_of_isPurelyFinitelyAdditive {μ : BoundedCharge X}
    (hμ : μ.IsPurelyFinitelyAdditive) : μ.pfaPart = μ :=
  ((eq_caPart_and_pfaPart (zero_add μ) isCountablyAdditive_zero hμ).2).symm

@[simp] theorem caPart_add (μ ν : BoundedCharge X) : (μ + ν).caPart = μ.caPart + ν.caPart :=
  ((eq_caPart_and_pfaPart (by calc (μ.caPart + ν.caPart) + (μ.pfaPart + ν.pfaPart)
      = (μ.caPart + μ.pfaPart) + (ν.caPart + ν.pfaPart) := by abel
    _ = μ + ν := by simp) ((isCountablyAdditive_caPart μ).add (isCountablyAdditive_caPart ν))
    ((isPurelyFinitelyAdditive_pfaPart μ).add (isPurelyFinitelyAdditive_pfaPart ν))).1).symm

@[simp] theorem pfaPart_add (μ ν : BoundedCharge X) :
    (μ + ν).pfaPart = μ.pfaPart + ν.pfaPart := by rw [pfaPart, caPart_add, pfaPart, pfaPart]; abel

@[simp] theorem caPart_smul (c : ℝ) (μ : BoundedCharge X) : (c • μ).caPart = c • μ.caPart :=
  (eq_caPart_and_pfaPart (by rw [← smul_add, caPart_add_pfaPart])
    (isCountablyAdditive_caPart μ).smul (isPurelyFinitelyAdditive_pfaPart μ).smul).1.symm

@[simp] theorem pfaPart_smul (c : ℝ) (μ : BoundedCharge X) :
    (c • μ).pfaPart = c • μ.pfaPart := by rw [pfaPart, caPart_smul, pfaPart, smul_sub]

@[simp] theorem caPart_neg (μ : BoundedCharge X) : (-μ).caPart = -μ.caPart := by
  simpa using caPart_smul (-1) μ
@[simp] theorem pfaPart_neg (μ : BoundedCharge X) : (-μ).pfaPart = -μ.pfaPart := by
  simpa using pfaPart_smul (-1) μ
@[simp] theorem caPart_sub (μ ν : BoundedCharge X) : (μ - ν).caPart = μ.caPart - ν.caPart := by
  rw [sub_eq_add_neg, caPart_add, caPart_neg, ← sub_eq_add_neg]
@[simp] theorem pfaPart_sub (μ ν : BoundedCharge X) : (μ - ν).pfaPart = μ.pfaPart - ν.pfaPart := by
  rw [sub_eq_add_neg, pfaPart_add, pfaPart_neg, ← sub_eq_add_neg]
@[simp] theorem caPart_caPart (μ : BoundedCharge X) : μ.caPart.caPart = μ.caPart :=
  caPart_eq_self_of_isCountablyAdditive (isCountablyAdditive_caPart μ)
@[simp] theorem pfaPart_pfaPart (μ : BoundedCharge X) : μ.pfaPart.pfaPart = μ.pfaPart :=
  pfaPart_eq_self_of_isPurelyFinitelyAdditive (isPurelyFinitelyAdditive_pfaPart μ)
@[simp] theorem caPart_pfaPart (μ : BoundedCharge X) : μ.pfaPart.caPart = 0 :=
  caPart_eq_zero_of_isPurelyFinitelyAdditive (isPurelyFinitelyAdditive_pfaPart μ)
@[simp] theorem pfaPart_caPart (μ : BoundedCharge X) : μ.caPart.pfaPart = 0 :=
  pfaPart_eq_zero_of_isCountablyAdditive (isCountablyAdditive_caPart μ)

/-- Compatibility of Jordan positive parts with the Yosida–Hewitt decomposition. -/
theorem posPart_eq_posPart_caPart_add_posPart_pfaPart (μ : BoundedCharge X) :
    μ.posPart = μ.caPart.posPart + μ.pfaPart.posPart := by
  refine le_antisymm ?_ ?_
  · have hsub : (μ.caPart.posPart + μ.pfaPart.posPart) -
        (μ.caPart.negPart + μ.pfaPart.negPart) = μ := by
      rw [add_sub_add_comm, posPart_sub_negPart, posPart_sub_negPart, caPart_add_pfaPart]
    exact (posPart_negPart_le_of_sub_eq (add_nonneg (posPart_nonneg _) (posPart_nonneg _))
      (add_nonneg (negPart_nonneg _) (negPart_nonneg _)) hsub).1
  · have h1 := (posPart_negPart_le_of_sub_eq (caPart_nonneg_of_nonneg (posPart_nonneg μ))
      (caPart_nonneg_of_nonneg (negPart_nonneg μ)) (by rw [← caPart_sub, posPart_sub_negPart])).1
    have h2 := (posPart_negPart_le_of_sub_eq (pfaPart_nonneg_of_nonneg (posPart_nonneg μ))
      (pfaPart_nonneg_of_nonneg (negPart_nonneg μ)) (by rw [← pfaPart_sub, posPart_sub_negPart])).1
    exact (add_le_add h1 h2).trans_eq (caPart_add_pfaPart μ.posPart)

theorem negPart_eq_negPart_caPart_add_negPart_pfaPart (μ : BoundedCharge X) :
    μ.negPart = μ.caPart.negPart + μ.pfaPart.negPart := by
  simpa only [negPart_def, caPart_neg, pfaPart_neg] using
    posPart_eq_posPart_caPart_add_posPart_pfaPart (-μ)

theorem totalVariation_eq_totalVariation_caPart_add_totalVariation_pfaPart (μ : BoundedCharge X) :
    μ.totalVariation = μ.caPart.totalVariation + μ.pfaPart.totalVariation := by
  simp only [totalVariation_def]
  rw [posPart_eq_posPart_caPart_add_posPart_pfaPart μ,
    negPart_eq_negPart_caPart_add_negPart_pfaPart μ]; abel

/-- `L`-projection norm additivity: `‖μ‖ = ‖μ.caPart‖ + ‖μ.pfaPart‖`. -/
theorem norm_eq_norm_caPart_add_norm_pfaPart (μ : BoundedCharge X) :
    ‖μ‖ = ‖μ.caPart‖ + ‖μ.pfaPart‖ := by
  rw [norm_def, norm_def, norm_def,
    totalVariation_eq_totalVariation_caPart_add_totalVariation_pfaPart μ, add_apply]

theorem norm_caPart_le (μ : BoundedCharge X) : ‖μ.caPart‖ ≤ ‖μ‖ :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans_eq (norm_eq_norm_caPart_add_norm_pfaPart μ).symm

theorem norm_pfaPart_le (μ : BoundedCharge X) : ‖μ.pfaPart‖ ≤ ‖μ‖ :=
  (le_add_of_nonneg_left (norm_nonneg _)).trans_eq (norm_eq_norm_caPart_add_norm_pfaPart μ).symm

/-- `pfaSubmodule X` is norm-closed in `BoundedCharge X`. -/
theorem isClosed_pfaSubmodule : IsClosed (pfaSubmodule X : Set (BoundedCharge X)) := by
  refine IsSeqClosed.isClosed fun u μ hu_mem hu_tend ↦ ?_
  have hnorm_tend : Tendsto (fun n ↦ ‖μ - u n‖) atTop (𝓝 0) := by
    simpa [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.1 hu_tend
  have hca_le (n : ℕ) : ‖μ.caPart‖ ≤ ‖μ - u n‖ := by
    rw [show μ.caPart = (μ - u n).caPart by
      simp [caPart_eq_zero_of_isPurelyFinitelyAdditive (hu_mem n)]]
    exact norm_caPart_le (μ - u n)
  have hca0 : μ.caPart = 0 := norm_eq_zero.1 <| le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds hnorm_tend hca_le) (norm_nonneg _)
  rw [← caPart_add_pfaPart μ, hca0, zero_add]; exact isPurelyFinitelyAdditive_pfaPart μ

/-- `caSubmodule X` and `pfaSubmodule X` are complementary closed subspaces. -/
theorem isCompl_caSubmodule_pfaSubmodule : IsCompl (caSubmodule X) (pfaSubmodule X) :=
  ⟨disjoint_iff.2 <| (Submodule.eq_bot_iff _).2 fun _ hμ ↦
    eq_zero_of_isCountablyAdditive_of_isPurelyFinitelyAdditive hμ.1 hμ.2,
  codisjoint_iff.2 <| Submodule.eq_top_iff'.2 fun μ ↦
    caPart_add_pfaPart μ ▸ Submodule.add_mem_sup (mem_caSubmodule.2 (isCountablyAdditive_caPart μ))
      (mem_pfaSubmodule.2 (isPurelyFinitelyAdditive_pfaPart μ))⟩

end YosidaHewitt

/-! ### 6. Measurable-subset restriction and extension -/

section RestrictExtend

variable {X : Type*} [MeasurableSpace X]

/-- Restrict a bounded charge `μ` to a subset `A : Set X` on the same ambient space (returning `0`
if `A` is not measurable). -/
def restrictSet (μ : BoundedCharge X) (A : Set X) : BoundedCharge X := by
  classical
  exact if hA : MeasurableSet A then
    ofMeasurable (fun s _ ↦ μ (s ∩ A)) (by simp)
      (fun s t hs ht hd ↦ by
        rw [union_inter_distrib_right,
          μ.apply_union (hs.inter hA) (ht.inter hA) (hd.mono inter_subset_left inter_subset_left)])
      ⟨μ.bounded.choose, fun s hs ↦ μ.bounded.choose_spec _ (hs.inter hA)⟩
  else 0

theorem restrictSet_not_measurable (μ : BoundedCharge X) {A : Set X} (hA : ¬ MeasurableSet A) :
    μ.restrictSet A = 0 := by classical exact dite_eq_right hA
@[simp, grind =] theorem restrictSet_apply (μ : BoundedCharge X) {A s : Set X}
    (hA : MeasurableSet A) (hs : MeasurableSet s) : μ.restrictSet A s = μ (s ∩ A) := by
  classical rw [restrictSet, dite_eq_left hA, ofMeasurable_apply _ _ _ _ hs]
@[simp, grind =] theorem restrictSet_apply_univ (μ : BoundedCharge X) (A : Set X) :
    μ.restrictSet A Set.univ = μ A := by
  by_cases hA : MeasurableSet A
  · rw [restrictSet_apply μ hA .univ, univ_inter]
  · rw [restrictSet_not_measurable μ hA, zero_apply, μ.apply_not_measurable hA]
theorem restrictSet_eq_self (μ : BoundedCharge X) {A s : Set X} (hA : MeasurableSet A)
    (hs : MeasurableSet s) (hsA : s ⊆ A) : μ.restrictSet A s = μ s := by
  rw [restrictSet_apply μ hA hs, inter_eq_left.2 hsA]
theorem restrictSet_nonneg {μ : BoundedCharge X} (hμ : 0 ≤ μ) (A : Set X) :
    0 ≤ μ.restrictSet A := by
  by_cases hA : MeasurableSet A
  · exact fun s hs ↦ by rw [restrictSet_apply μ hA hs]; exact hμ (s ∩ A) (hs.inter hA)
  · rw [restrictSet_not_measurable μ hA]
theorem restrictSet_posPart (μ : BoundedCharge X) {A : Set X} (hA : MeasurableSet A) :
    (μ.restrictSet A).posPart = μ.posPart.restrictSet A := by
  refine le_antisymm (fun s hs ↦ ?_) (fun s hs ↦ ?_)
  · rw [restrictSet_apply μ.posPart hA hs]
    exact posPart_apply_le_of_forall hs fun t hts ht ↦ by
      rw [restrictSet_apply μ hA ht]
      exact apply_le_posPart_of_subset μ (hs.inter hA) (ht.inter hA) (inter_subset_inter_left A hts)
  · rw [restrictSet_apply μ.posPart hA hs]
    exact posPart_apply_le_of_forall (hs.inter hA) fun t htA ht ↦ by
      rw [← restrictSet_eq_self μ hA ht (htA.trans inter_subset_right)]
      exact apply_le_posPart_of_subset (μ.restrictSet A) hs ht (htA.trans inter_subset_left)
theorem restrictSet_negPart (μ : BoundedCharge X) {A : Set X} (hA : MeasurableSet A) :
    (μ.restrictSet A).negPart = μ.negPart.restrictSet A := by
  have hneg : -(μ.restrictSet A) = (-μ).restrictSet A := ext fun s hs ↦ by
    rw [neg_apply, restrictSet_apply μ hA hs, restrictSet_apply (-μ) hA hs, neg_apply]
  rw [negPart_def, hneg, restrictSet_posPart (-μ) hA, ← negPart_def]
theorem restrictSet_totalVariation (μ : BoundedCharge X) {A : Set X} (hA : MeasurableSet A) :
    (μ.restrictSet A).totalVariation = μ.totalVariation.restrictSet A := ext fun s hs ↦ by
  rw [totalVariation_def, add_apply, restrictSet_posPart μ hA, restrictSet_negPart μ hA,
    restrictSet_apply μ.posPart hA hs, restrictSet_apply μ.negPart hA hs,
    restrictSet_apply μ.totalVariation hA hs, totalVariation_def, add_apply]
theorem norm_restrictSet_eq_totalVariation (μ : BoundedCharge X) {A : Set X}
    (hA : MeasurableSet A) : ‖μ.restrictSet A‖ = μ.totalVariation A := by
  rw [norm_def, restrictSet_totalVariation μ hA, restrictSet_apply_univ]
theorem norm_restrictSet_le (μ : BoundedCharge X) (A : Set X) : ‖μ.restrictSet A‖ ≤ ‖μ‖ := by
  by_cases hA : MeasurableSet A
  · rw [norm_restrictSet_eq_totalVariation μ hA, norm_def]
    exact apply_le_univ_of_nonneg μ.totalVariation_nonneg A
  · rw [restrictSet_not_measurable μ hA]; simp
theorem norm_restrictSet_eq_of_nonneg {μ : BoundedCharge X} (hμ : 0 ≤ μ) (A : Set X) :
    ‖μ.restrictSet A‖ = μ A := by
  rw [norm_eq_apply_univ_of_nonneg (restrictSet_nonneg hμ A), restrictSet_apply_univ]

/-- Restrict a bounded charge `μ` on `X` to a measurable subset `A : Set X`, yielding a
`BoundedCharge A` on the subtype `A`. -/
def restrictSubtype (μ : BoundedCharge X) {A : Set X} (hA : MeasurableSet A) :
    BoundedCharge A where
  toFun t := μ (Subtype.val '' t)
  empty' := by simp
  not_measurable' _ ht := μ.apply_not_measurable fun himg ↦ ht (.of_subtype_image himg)
  union' s t hs ht hdisj := by
    rw [image_union]
    exact μ.apply_union (hA.subtype_image hs) (hA.subtype_image ht)
      (disjoint_image_of_injective Subtype.val_injective hdisj)
  bounded' := ⟨μ.bounded.choose, fun t ht ↦ μ.bounded.choose_spec _ (hA.subtype_image ht)⟩

@[simp, grind =] theorem restrictSubtype_apply (μ : BoundedCharge X) {A : Set X}
    (hA : MeasurableSet A) (t : Set A) : μ.restrictSubtype hA t = μ (Subtype.val '' t) := by
  rw [restrictSubtype]; rfl
theorem restrictSubtype_apply_univ (μ : BoundedCharge X) {A : Set X} (hA : MeasurableSet A) :
    μ.restrictSubtype hA Set.univ = μ A := by rw [restrictSubtype_apply, Subtype.coe_image_univ]
theorem restrictSubtype_nonneg {μ : BoundedCharge X} (hμ : 0 ≤ μ) {A : Set X}
    (hA : MeasurableSet A) : 0 ≤ μ.restrictSubtype hA := fun t ht ↦ by
  rw [restrictSubtype_apply]; exact hμ _ (hA.subtype_image ht)

/-- Extend a bounded charge `ν` on a subset `A : Set X` to `BoundedCharge X` by pulling back
measurable sets along `Subtype.val : A → X`. -/
def extendSubtype {A : Set X} (ν : BoundedCharge A) : BoundedCharge X :=
  ofMeasurable (fun s _ ↦ ν (Subtype.val ⁻¹' s)) (by simp)
    (fun s t hs ht hd ↦ by
      rw [preimage_union]
      exact ν.apply_union (hs.preimage measurable_subtypeVal) (ht.preimage measurable_subtypeVal)
        (hd.preimage Subtype.val))
    ⟨ν.bounded.choose, fun s hs ↦ ν.bounded.choose_spec _ (hs.preimage measurable_subtypeVal)⟩

@[simp, grind =] theorem extendSubtype_apply {A : Set X} (ν : BoundedCharge A) {s : Set X}
    (hs : MeasurableSet s) : extendSubtype ν s = ν (Subtype.val ⁻¹' s) := by
  rw [extendSubtype, ofMeasurable_apply _ _ _ _ hs]
theorem extendSubtype_apply_univ {A : Set X} (ν : BoundedCharge A) :
    extendSubtype ν Set.univ = ν Set.univ := by rw [extendSubtype_apply ν .univ, preimage_univ]
theorem extendSubtype_nonneg {A : Set X} {ν : BoundedCharge A} (hν : 0 ≤ ν) :
    0 ≤ extendSubtype ν := fun s hs ↦ by
  rw [extendSubtype_apply ν hs]; exact hν _ (hs.preimage measurable_subtypeVal)
@[simp, grind =] theorem extendSubtype_restrictSubtype (μ : BoundedCharge X) {A : Set X}
    (hA : MeasurableSet A) : extendSubtype (μ.restrictSubtype hA) = μ.restrictSet A :=
  ext fun s hs ↦ by
    rw [extendSubtype_apply _ hs, restrictSubtype_apply, restrictSet_apply μ hA hs,
      Subtype.image_preimage_coe, inter_comm]
@[simp, grind =] theorem restrictSubtype_extendSubtype {A : Set X} (hA : MeasurableSet A)
    (ν : BoundedCharge A) : (extendSubtype ν).restrictSubtype hA = ν :=
  ext fun t ht ↦ by
    rw [restrictSubtype_apply, extendSubtype_apply ν (hA.subtype_image ht),
      preimage_image_eq t Subtype.val_injective]

private lemma extendSubtype_posPart {A : Set X} (ν : BoundedCharge A) :
    (extendSubtype ν).posPart = extendSubtype ν.posPart := by
  refine le_antisymm (fun s hs ↦ ?_) (fun s hs ↦ ?_)
  · rw [extendSubtype_apply ν.posPart hs]
    exact posPart_apply_le_of_forall hs fun t hts ht ↦ by
      rw [extendSubtype_apply ν ht]
      exact apply_le_posPart_of_subset ν (hs.preimage measurable_subtypeVal)
        (ht.preimage measurable_subtypeVal) (preimage_mono hts)
  · rw [extendSubtype_apply ν.posPart hs]
    refine posPart_apply_le_of_forall (hs.preimage measurable_subtypeVal) fun u hus hu ↦ ?_
    obtain ⟨B, hB, rfl⟩ := hu
    have hpre : (Subtype.val ⁻¹' (B ∩ s) : Set A) = Subtype.val ⁻¹' B :=
      Set.ext fun x ↦ ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, hus hx⟩⟩
    rw [← hpre, ← extendSubtype_apply ν (hB.inter hs)]
    exact apply_le_posPart_of_subset (extendSubtype ν) hs (hB.inter hs) inter_subset_right

/-- Extending a charge on a subtype preserves its total-variation norm:
`‖extendSubtype ν‖ = ‖ν‖`. -/
theorem norm_extendSubtype {A : Set X} (ν : BoundedCharge A) : ‖extendSubtype ν‖ = ‖ν‖ := by
  have hneg : extendSubtype (-ν) = -extendSubtype ν :=
    ext fun s hs ↦ by simp [extendSubtype_apply _ hs]
  have hpos := DFunLike.congr_fun (extendSubtype_posPart ν) Set.univ
  have hneg_part := DFunLike.congr_fun (extendSubtype_posPart (-ν)) Set.univ
  rw [hneg] at hneg_part
  rw [norm_def, totalVariation_def, add_apply, hpos, ← posPart_neg (extendSubtype ν), hneg_part,
    extendSubtype_apply_univ, extendSubtype_apply_univ, ← negPart_def, ← add_apply,
    ← totalVariation_def, ← norm_def]

theorem norm_restrictSubtype_eq_totalVariation (μ : BoundedCharge X) {A : Set X}
    (hA : MeasurableSet A) : ‖μ.restrictSubtype hA‖ = μ.totalVariation A := by
  rw [← norm_extendSubtype, extendSubtype_restrictSubtype μ hA,
    norm_restrictSet_eq_totalVariation μ hA]
theorem norm_restrictSubtype_le (μ : BoundedCharge X) {A : Set X} (hA : MeasurableSet A) :
    ‖μ.restrictSubtype hA‖ ≤ ‖μ‖ := by
  rw [← norm_extendSubtype, extendSubtype_restrictSubtype μ hA]; exact norm_restrictSet_le μ A
theorem norm_restrictSubtype_eq_of_nonneg {μ : BoundedCharge X} (hμ : 0 ≤ μ) {A : Set X}
    (hA : MeasurableSet A) : ‖μ.restrictSubtype hA‖ = μ A := by
  rw [norm_eq_apply_univ_of_nonneg (restrictSubtype_nonneg hμ hA), restrictSubtype_apply_univ]

end RestrictExtend

end BoundedCharge

end PaperLib.MeasureTheory
