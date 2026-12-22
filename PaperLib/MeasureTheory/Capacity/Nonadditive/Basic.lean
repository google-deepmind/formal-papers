module

public import Mathlib.Algebra.Order.Group.Indicator
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Fin

/-!
# Nonadditive Monotone Set Measures and Survival Functions

This module develops reusable foundations for `ℝ≥0`-valued monotone set measures (finite
nonadditive capacities) on arbitrary types and finite conditional suprema and survival functions
under standard Lean axioms.

## Main definitions

- `PaperLib.MeasureTheory.MonotoneMeasure`: bundled `ℝ≥0`-valued monotone set function vanishing on
  `∅`, equipped with `FunLike`, `PartialOrder`, `OrderBot`, `AddCommMonoid`, and `Module ℝ≥0`
  instances, plus set restriction `PaperLib.MeasureTheory.MonotoneMeasure.restrict`.
- `PaperLib.MeasureTheory.MonotoneMeasure.IsPositive`,
  `PaperLib.MeasureTheory.MonotoneMeasure.IsNormalized`,
  `PaperLib.MeasureTheory.MonotoneMeasure.IsStrictlyMonotoneOn`,
  `PaperLib.MeasureTheory.MonotoneMeasure.nullSets`: positivity, normalization, strict monotonicity
  (injectivity on a set family), and strong null sets `{N | ∀ E, μ (E ∪ N) = μ E}`.
- `PaperLib.MeasureTheory.MonotoneMeasure.weakest`,
  `PaperLib.MeasureTheory.MonotoneMeasure.counting`,
  `PaperLib.MeasureTheory.MonotoneMeasure.binary`,
  `PaperLib.MeasureTheory.MonotoneMeasure.normalizedBinary`: canonical monotone set measures,
  including the dyadic binary capacity and its normalization on `Fin n`.
- `PaperLib.MeasureTheory.setMax`: conditional supremum `sSup (x '' E)` of `x : α → ℝ≥0` over
  `E : Set α` on a finite type `α`.
- `PaperLib.MeasureTheory.MonotoneMeasure.survivalFun`: standard decumulative survival function
  `t ↦ μ {i | t < x i}`.

## Main results

- `PaperLib.MeasureTheory.MonotoneMeasure.isStrictlyMonotoneOn_univ_binary`,
  `PaperLib.MeasureTheory.MonotoneMeasure.isNormalized_normalizedBinary`,
  `PaperLib.MeasureTheory.MonotoneMeasure.isStrictlyMonotoneOn_univ_normalizedBinary`: strict
  monotonicity and normalization of the dyadic binary capacities on `Set.univ`.
- `PaperLib.MeasureTheory.MonotoneMeasure.survivalFun_antitone`,
  `PaperLib.MeasureTheory.MonotoneMeasure.survivalFun_restrict_eq_survivalFun_indicator`,
  `PaperLib.MeasureTheory.MonotoneMeasure.survivalFun_eq_sInf_compl`: order properties,
  restriction-indicator identity, and dual complement-infimum representation of the survival
  function over sublevel sets `{F | setMax F x ≤ t}`.

## References

- G. Choquet, *Theory of capacities*, Annales de l'Institut Fourier, 1954,
  `doi:10.5802/aif.53`.
- D. Denneberg, *Non-Additive Measure and Integral*, Kluwer Academic Publishers, 1994,
  `doi:10.1007/978-94-017-2434-0`.
- M. Grabisch, *Set Functions, Games and Capacities in Decision Making*, Springer, 2016,
  `doi:10.1007/978-3-319-30690-2`.
* Stanislav Basarik, Jana Borzová, Lenka Halčinová, *Survival functions versus conditional
  aggregation-based survival functions on discrete space*, arXiv:2103.05627 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Set
open scoped NNReal

namespace PaperLib.MeasureTheory

/-! ### 1. Bundled Monotone Set Measures -/

/-- A *monotone set measure* (or finite nonadditive capacity) on `α` is an `ℝ≥0`-valued set
function vanishing on `∅` and monotone with respect to set inclusion. -/
@[ext]
structure MonotoneMeasure (α : Type*) where
  /-- Underlying `ℝ≥0`-valued set function. -/
  toFun : Set α → ℝ≥0
  /-- Vanishing on the empty set (`μ ∅ = 0`). -/
  empty' : toFun ∅ = 0
  /-- Set-inclusion monotonicity (`s ⊆ t → μ s ≤ μ t`). -/
  mono' : Monotone toFun

namespace MonotoneMeasure

section Basic

variable {α : Type*}

/-- Coercion of a `MonotoneMeasure α` to a function `Set α → ℝ≥0`. -/
instance instFunLike : FunLike (MonotoneMeasure α) (Set α) ℝ≥0 where
  coe := MonotoneMeasure.toFun
  coe_injective
    | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

@[simp]
lemma toFun_eq_coe (μ : MonotoneMeasure α) : μ.toFun = μ := rfl

@[simp]
lemma coe_mk (f : Set α → ℝ≥0) (h₀ : f ∅ = 0) (hm : Monotone f) :
    ⇑(⟨f, h₀, hm⟩ : MonotoneMeasure α) = f := rfl

@[simp, grind =]
lemma mk_apply (f : Set α → ℝ≥0) (h₀ : f ∅ = 0) (hm : Monotone f) (s : Set α) :
    (⟨f, h₀, hm⟩ : MonotoneMeasure α) s = f s := rfl

/-- Pointwise characterization of equality of monotone set measures. -/
lemma ext_apply_iff {μ ν : MonotoneMeasure α} : μ = ν ↔ ∀ s, μ s = ν s := DFunLike.ext_iff

/-- Every monotone set measure assigns mass `0` to `∅`. -/
@[simp, grind =]
lemma apply_empty (μ : MonotoneMeasure α) : μ ∅ = 0 := μ.empty'

/-- A monotone set measure is monotone on `Set α`. -/
lemma mono (μ : MonotoneMeasure α) : Monotone μ := μ.mono'

/-- Pointwise monotonicity of a monotone set measure with respect to set inclusion. -/
@[gcongr]
lemma apply_mono (μ : MonotoneMeasure α) {s t : Set α} (h : s ⊆ t) : μ s ≤ μ t := μ.mono' h

/-- Every subset has mass at most `μ Set.univ`. -/
lemma apply_le_univ (μ : MonotoneMeasure α) (s : Set α) : μ s ≤ μ Set.univ :=
  μ.apply_mono (subset_univ s)

/-- Pointwise partial order on `MonotoneMeasure α`. -/
instance instPartialOrder : PartialOrder (MonotoneMeasure α) :=
  PartialOrder.lift DFunLike.coe DFunLike.coe_injective

lemma le_def {μ ν : MonotoneMeasure α} : μ ≤ ν ↔ ∀ s, μ s ≤ ν s := Iff.rfl

/-- The identically zero monotone set measure on `α`. -/
instance instZero : Zero (MonotoneMeasure α) :=
  ⟨⟨0, rfl, monotone_const⟩⟩

/-- `MonotoneMeasure α` is inhabited by `0`. -/
instance instInhabited : Inhabited (MonotoneMeasure α) := ⟨0⟩

@[simp, grind =]
lemma zero_apply (s : Set α) : (0 : MonotoneMeasure α) s = 0 := rfl

@[simp, norm_cast, grind =]
lemma coe_zero : ⇑(0 : MonotoneMeasure α) = 0 := rfl

/-- `0` is the bottom monotone set measure on `α`. -/
instance instOrderBot : OrderBot (MonotoneMeasure α) where
  bot := 0
  bot_le _ _ := zero_le

@[simp]
lemma bot_eq_zero : (⊥ : MonotoneMeasure α) = 0 := rfl

/-- Pointwise sum of two monotone set measures. -/
instance instAdd : Add (MonotoneMeasure α) :=
  ⟨fun μ ν ↦ ⟨fun s ↦ μ s + ν s, by simp, μ.mono.add ν.mono⟩⟩

@[simp, grind =]
lemma add_apply (μ ν : MonotoneMeasure α) (s : Set α) : (μ + ν) s = μ s + ν s := rfl

@[simp, norm_cast, grind =]
lemma coe_add (μ ν : MonotoneMeasure α) : ⇑(μ + ν) = ⇑μ + ⇑ν := rfl

/-- Pointwise `ℝ≥0`-scalar multiplication on `MonotoneMeasure α`. -/
instance instSMulNNReal : SMul ℝ≥0 (MonotoneMeasure α) :=
  ⟨fun c μ ↦ ⟨fun s ↦ c • μ s, by simp,
    fun _ _ h ↦ mul_le_mul_of_nonneg_left (μ.mono h) c.val_nonneg⟩⟩

@[simp, grind =]
lemma smul_apply (c : ℝ≥0) (μ : MonotoneMeasure α) (s : Set α) : (c • μ) s = c • μ s := rfl

@[simp, norm_cast, grind =]
lemma coe_smul (c : ℝ≥0) (μ : MonotoneMeasure α) : ⇑(c • μ) = c • ⇑μ := rfl

/-- Pointwise `ℕ`-scalar multiplication on `MonotoneMeasure α`. -/
instance instSMulNat : SMul ℕ (MonotoneMeasure α) :=
  ⟨fun n μ ↦ ⟨fun s ↦ n • μ s, by simp, fun _ _ h ↦ nsmul_le_nsmul_right (μ.mono h) n⟩⟩

@[simp, grind =]
lemma nsmul_apply (n : ℕ) (μ : MonotoneMeasure α) (s : Set α) : (n • μ) s = n • μ s := rfl

@[simp, norm_cast]
lemma coe_nsmul (n : ℕ) (μ : MonotoneMeasure α) : ⇑(n • μ) = n • ⇑μ := rfl

/-- Pointwise `AddCommMonoid` structure on `MonotoneMeasure α`. -/
instance instAddCommMonoid : AddCommMonoid (MonotoneMeasure α) :=
  DFunLike.coe_injective.addCommMonoid DFunLike.coe coe_zero coe_add fun _ _ ↦ rfl

/-- Pointwise `Module ℝ≥0` structure on `MonotoneMeasure α`. -/
instance instModuleNNReal : Module ℝ≥0 (MonotoneMeasure α) :=
  Function.Injective.module ℝ≥0 ⟨⟨DFunLike.coe, coe_zero⟩, coe_add⟩ DFunLike.coe_injective coe_smul

@[simp, grind =]
lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → MonotoneMeasure α) (E : Set α) :
    (∑ i ∈ s, f i) E = ∑ i ∈ s, f i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Restriction of a monotone set measure `μ` to a subset `B : Set α`, sending `E ↦ μ (E ∩ B)`. -/
def restrict (μ : MonotoneMeasure α) (B : Set α) : MonotoneMeasure α where
  toFun E := μ (E ∩ B)
  empty' := by simp
  mono' _ _ h := μ.apply_mono (inter_subset_inter_left B h)

/-- Definitional unfolding of `MonotoneMeasure.restrict`. -/
lemma restrict_def (μ : MonotoneMeasure α) (B : Set α) :
    μ.restrict B = ⟨fun E ↦ μ (E ∩ B), by simp, fun _ _ h ↦ μ.apply_mono (by gcongr)⟩ := by rfl

@[simp, grind =]
lemma restrict_apply (μ : MonotoneMeasure α) (B E : Set α) : μ.restrict B E = μ (E ∩ B) := by rfl

@[simp]
lemma restrict_univ (μ : MonotoneMeasure α) : μ.restrict Set.univ = μ := by
  ext E; simp

@[simp]
lemma restrict_empty (μ : MonotoneMeasure α) : μ.restrict ∅ = 0 := by
  ext E; simp

end Basic

/-! ### 2. Predicates, Strong Null Sets, and Canonical Examples -/

section PredicatesAndExamples

variable {α : Type*}

/-- A monotone set measure `μ` is *positive* if `0 < μ Set.univ`. -/
def IsPositive (μ : MonotoneMeasure α) : Prop := 0 < μ Set.univ

/-- Definitional unfolding of `MonotoneMeasure.IsPositive`. -/
lemma isPositive_def (μ : MonotoneMeasure α) : μ.IsPositive ↔ 0 < μ Set.univ := Iff.rfl

@[simp, grind =]
lemma isPositive_iff {μ : MonotoneMeasure α} : μ.IsPositive ↔ 0 < μ Set.univ := Iff.rfl

/-- Any type carrying a positive monotone set measure is nonempty. -/
lemma IsPositive.nonempty {μ : MonotoneMeasure α} (h : μ.IsPositive) : Nonempty α := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have huniv : (Set.univ : Set α) = ∅ := eq_empty_of_forall_notMem fun x _ ↦ isEmptyElim x
  exact absurd (huniv ▸ h.ne : (0 : ℝ≥0) ≠ μ ∅) (by simp)

/-- A monotone set measure `μ` is *normalized* if `μ Set.univ = 1`. -/
def IsNormalized (μ : MonotoneMeasure α) : Prop := μ Set.univ = 1

/-- Definitional unfolding of `MonotoneMeasure.IsNormalized`. -/
lemma isNormalized_def (μ : MonotoneMeasure α) : μ.IsNormalized ↔ μ Set.univ = 1 := Iff.rfl

@[simp, grind =]
lemma isNormalized_iff {μ : MonotoneMeasure α} : μ.IsNormalized ↔ μ Set.univ = 1 := Iff.rfl

/-- Every normalized monotone set measure is positive. -/
lemma IsNormalized.isPositive {μ : MonotoneMeasure α} (h : μ.IsNormalized) : μ.IsPositive := by
  rw [isPositive_iff, h]
  exact zero_lt_one

/-- A monotone set measure `μ` is *strictly monotone on* a set family `𝒮 ⊆ Set α` when `μ` is
injective on `𝒮` (`Set.InjOn μ 𝒮`), so distinct members of `𝒮` have distinct masses and strict
inclusions in `𝒮` yield strict inequalities. -/
def IsStrictlyMonotoneOn (μ : MonotoneMeasure α) (𝒮 : Set (Set α)) : Prop := Set.InjOn μ 𝒮

/-- Definitional unfolding of `MonotoneMeasure.IsStrictlyMonotoneOn`. -/
lemma isStrictlyMonotoneOn_def (μ : MonotoneMeasure α) (𝒮 : Set (Set α)) :
    μ.IsStrictlyMonotoneOn 𝒮 ↔ Set.InjOn μ 𝒮 := Iff.rfl

/-- Pointwise characterization of `MonotoneMeasure.IsStrictlyMonotoneOn`. -/
lemma isStrictlyMonotoneOn_iff {μ : MonotoneMeasure α} {𝒮 : Set (Set α)} :
    μ.IsStrictlyMonotoneOn 𝒮 ↔ ∀ ⦃s⦄, s ∈ 𝒮 → ∀ ⦃t⦄, t ∈ 𝒮 → μ s = μ t → s = t := Iff.rfl

/-- `MonotoneMeasure.IsStrictlyMonotoneOn` is downward closed with respect to the set family. -/
lemma IsStrictlyMonotoneOn.mono {μ : MonotoneMeasure α} {𝒮 𝒯 : Set (Set α)}
    (h : μ.IsStrictlyMonotoneOn 𝒯) (h𝒮𝒯 : 𝒮 ⊆ 𝒯) : μ.IsStrictlyMonotoneOn 𝒮 :=
  Set.InjOn.mono h𝒮𝒯 h

/-- If `μ` is strictly monotone on `𝒮`, then strict inclusion `s ⊂ t` in `𝒮` implies `μ s < μ t`. -/
lemma IsStrictlyMonotoneOn.lt_of_ssubset {μ : MonotoneMeasure α} {𝒮 : Set (Set α)} {s t : Set α}
    (h : μ.IsStrictlyMonotoneOn 𝒮) (hs : s ∈ 𝒮) (ht : t ∈ 𝒮) (hst : s ⊂ t) : μ s < μ t :=
  lt_of_le_of_ne (μ.apply_mono hst.subset) fun heq ↦ hst.ne (h hs ht heq)

/-- If `μ` is strictly monotone on `𝒮`, then `μ` satisfies `StrictMonoOn μ 𝒮`. -/
lemma IsStrictlyMonotoneOn.strictMonoOn {μ : MonotoneMeasure α} {𝒮 : Set (Set α)}
    (h : μ.IsStrictlyMonotoneOn 𝒮) : StrictMonoOn μ 𝒮 :=
  fun _ hs _ ht hst ↦ h.lt_of_ssubset hs ht hst

/-- The family of (strong) *null sets* of a monotone set measure `μ`, consisting of sets `N`
satisfying `μ (E ∪ N) = μ E` for all `E : Set α`. -/
def nullSets (μ : MonotoneMeasure α) : Set (Set α) := {N | ∀ E, μ (E ∪ N) = μ E}

/-- Definitional unfolding of `MonotoneMeasure.nullSets`. -/
lemma nullSets_def (μ : MonotoneMeasure α) : μ.nullSets = {N | ∀ E, μ (E ∪ N) = μ E} := by rfl

@[grind =]
lemma mem_nullSets_iff {μ : MonotoneMeasure α} {N : Set α} :
    N ∈ μ.nullSets ↔ ∀ E, μ (E ∪ N) = μ E := Iff.rfl

/-- The empty set is always a strong null set of `μ`. -/
@[simp]
lemma empty_mem_nullSets (μ : MonotoneMeasure α) : ∅ ∈ μ.nullSets := by
  simp [mem_nullSets_iff]

/-- Any subset of a strong null set of `μ` is again a strong null set of `μ`. -/
lemma mem_nullSets_of_subset {μ : MonotoneMeasure α} {M N : Set α}
    (hMN : M ⊆ N) (hN : N ∈ μ.nullSets) : M ∈ μ.nullSets := by
  rw [mem_nullSets_iff] at hN ⊢
  intro E
  exact le_antisymm ((μ.apply_mono (union_subset_union_right E hMN)).trans_eq (hN E))
    (μ.apply_mono subset_union_left)

/-- Binary unions of strong null sets of `μ` are strong null sets of `μ`. -/
lemma union_mem_nullSets {μ : MonotoneMeasure α} {M N : Set α}
    (hM : M ∈ μ.nullSets) (hN : N ∈ μ.nullSets) : M ∪ N ∈ μ.nullSets := by
  rw [mem_nullSets_iff] at hM hN ⊢
  intro E
  rw [← union_assoc, hN (E ∪ M), hM E]

/-- Finite `Finset`-indexed unions of strong null sets of `μ` belong to `μ.nullSets`. -/
lemma biUnion_mem_nullSets {ι : Type*} (s : Finset ι) {A : ι → Set α} {μ : MonotoneMeasure α}
    (hA : ∀ i ∈ s, A i ∈ μ.nullSets) : (⋃ i ∈ s, A i) ∈ μ.nullSets := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact union_mem_nullSets (hA i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hA j (Finset.mem_insert_of_mem hj))

/-- Finite indexed unions of strong null sets of `μ` belong to `μ.nullSets`. -/
lemma iUnion_mem_nullSets {ι : Type*} [Finite ι] {A : ι → Set α} {μ : MonotoneMeasure α}
    (hA : ∀ i, A i ∈ μ.nullSets) : (⋃ i, A i) ∈ μ.nullSets := by
  cases nonempty_fintype ι
  simpa using biUnion_mem_nullSets Finset.univ fun i _ ↦ hA i

/-- Every strong null set of `μ` has mass `0`. -/
lemma apply_eq_zero_of_mem_nullSets {μ : MonotoneMeasure α} {N : Set α}
    (hN : N ∈ μ.nullSets) : μ N = 0 := by
  have h := mem_nullSets_iff.mp hN ∅
  simpa using h

/-- The *weakest* monotone set measure agreeing with `μ` on `Set.univ`, assigning `μ Set.univ`
to `Set.univ` and `0` to every proper subset. Works unconditionally on every `α : Type*`. -/
noncomputable def weakest (μ : MonotoneMeasure α) : MonotoneMeasure α where
  toFun E := by classical exact if E = Set.univ then μ Set.univ else 0
  empty' := by
    classical
    split_ifs with h
    · rw [← h, μ.apply_empty]
    · rfl
  mono' E F hEF := by
    classical
    dsimp only
    split_ifs with hE hF
    · exact le_rfl
    · exact False.elim (hF (eq_univ_of_univ_subset (hE ▸ hEF)))
    · exact zero_le
    · exact le_rfl

/-- Pointwise evaluation of `MonotoneMeasure.weakest`. -/
lemma weakest_apply (μ : MonotoneMeasure α) (E : Set α) [Decidable (E = Set.univ)] :
    μ.weakest E = if E = Set.univ then μ Set.univ else 0 :=
  ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

@[simp]
lemma weakest_univ (μ : MonotoneMeasure α) : μ.weakest Set.univ = μ Set.univ := by
  classical
  rw [weakest_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- `MonotoneMeasure.weakest` vanishes on every proper subset `E ≠ Set.univ`. -/
lemma weakest_of_ne_univ (μ : MonotoneMeasure α) {E : Set α} (hE : E ≠ Set.univ) :
    μ.weakest E = 0 := by
  classical
  rw [weakest_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hE]

/-- `μ.weakest` is pointwise dominated by `μ`. -/
lemma weakest_le (μ : MonotoneMeasure α) : μ.weakest ≤ μ := by
  intro E
  by_cases hE : E = Set.univ
  · subst hE; simp
  · rw [weakest_of_ne_univ μ hE]
    exact zero_le

/-- `μ.weakest` is positive if and only if `μ` is positive. -/
lemma isPositive_weakest_iff (μ : MonotoneMeasure α) :
    μ.weakest.IsPositive ↔ μ.IsPositive := by
  simp [IsPositive]

/-- The *counting* monotone set measure `E ↦ (E.ncard : ℝ≥0)` on a finite type `α`. -/
noncomputable def counting (α : Type*) [Finite α] : MonotoneMeasure α where
  toFun E := (E.ncard : ℝ≥0)
  empty' := by simp
  mono' _ F hEF := Nat.cast_le.mpr (Set.ncard_le_ncard hEF F.toFinite)

@[simp, grind =]
lemma counting_apply [Finite α] (E : Set α) : counting α E = (E.ncard : ℝ≥0) := by rfl

/-- On a nonempty finite type `α`, `MonotoneMeasure.counting α` is positive. -/
lemma isPositive_counting (α : Type*) [Finite α] [Nonempty α] : (counting α).IsPositive := by
  rw [isPositive_iff, counting_apply, Nat.cast_pos]
  exact (Set.ncard_pos Set.univ.toFinite).mpr Set.univ_nonempty

private lemma nat_sum_range_two_pow_add_one (m : ℕ) :
    (∑ j ∈ Finset.range m, 2 ^ j) + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_right_comm, ih, pow_succ]
    ring

private lemma finset_sum_two_pow_injective (n : ℕ) :
    Function.Injective (fun s : Finset (Fin n) ↦ ∑ i ∈ s, 2 ^ (i : ℕ)) := by
  have hlt : ∀ {s t : Finset (Fin n)} (m : Fin n),
      m ∈ s → m ∉ t → (∀ i : Fin n, m < i → (i ∈ s ↔ i ∈ t)) →
      ∑ i ∈ t, 2 ^ (i : ℕ) < ∑ i ∈ s, 2 ^ (i : ℕ) := by
    intro s t m hms hmt hgt
    have hsplit : ∀ u : Finset (Fin n),
        ∑ i ∈ u, 2 ^ (i : ℕ) =
          (∑ i ∈ u with i ≤ m, 2 ^ (i : ℕ)) + ∑ i ∈ u with m < i, 2 ^ (i : ℕ) := by
      intro u
      rw [← Finset.sum_union]
      · congr 1
        ext i
        simp only [Finset.mem_union, Finset.mem_filter]
        exact ⟨fun hi ↦ (le_or_gt i m).elim (fun h ↦ Or.inl ⟨hi, h⟩) (fun h ↦ Or.inr ⟨hi, h⟩),
          fun h ↦ h.elim And.left And.left⟩
      · exact Finset.disjoint_filter.mpr fun _ _ hle hlt' ↦ not_lt_of_ge hle hlt'
    have hhigh : Finset.filter (m < ·) s = Finset.filter (m < ·) t := by
      ext i
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨his, hmi⟩ ↦ ⟨(hgt i hmi).mp his, hmi⟩,
        fun ⟨hit, hmi⟩ ↦ ⟨(hgt i hmi).mpr hit, hmi⟩⟩
    have ht_le : ∑ i ∈ t with i ≤ m, 2 ^ (i : ℕ) < 2 ^ (m : ℕ) := by
      have himg : Finset.image Fin.val (Finset.filter (· ≤ m) t) ⊆ Finset.range (m : ℕ) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
        rcases Finset.mem_filter.mp hi with ⟨hit, him⟩
        exact Finset.mem_range.mpr (lt_of_le_of_ne him fun heq ↦ hmt (Fin.ext heq ▸ hit))
      calc ∑ i ∈ t with i ≤ m, 2 ^ (i : ℕ)
          = ∑ j ∈ Finset.image Fin.val (Finset.filter (· ≤ m) t), 2 ^ j := by
            rw [Finset.sum_image fun _ _ _ _ h ↦ Fin.ext h]
        _ ≤ ∑ j ∈ Finset.range (m : ℕ), 2 ^ j :=
            Finset.sum_le_sum_of_subset himg
        _ < 2 ^ (m : ℕ) := by
            have hgeom := nat_sum_range_two_pow_add_one (m : ℕ)
            omega
    have hs_ge : 2 ^ (m : ℕ) ≤ ∑ i ∈ s with i ≤ m, 2 ^ (i : ℕ) :=
      Finset.single_le_sum (f := fun i : Fin n ↦ 2 ^ (i : ℕ))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨hms, le_rfl⟩)
    rw [hsplit t, hsplit s, hhigh]
    exact Nat.add_lt_add_right (ht_le.trans_le hs_ge) _
  intro s t hsum
  by_contra hne
  have hsd_ne : (symmDiff s t).Nonempty :=
    Finset.ne_empty_iff_nonempty.mp (symmDiff_eq_bot.not.mpr hne)
  let m : Fin n := (symmDiff s t).max' hsd_ne
  have hm_mem : m ∈ symmDiff s t := Finset.max'_mem (symmDiff s t) hsd_ne
  have hgt : ∀ i : Fin n, m < i → (i ∈ s ↔ i ∈ t) := by
    intro i hmi
    by_contra hiff
    have hi_sd : i ∈ symmDiff s t := by
      rw [Finset.mem_symmDiff]
      tauto
    exact not_le_of_gt hmi (Finset.le_max' (symmDiff s t) i hi_sd)
  rw [Finset.mem_symmDiff] at hm_mem
  rcases hm_mem with ⟨hms, hmt⟩ | ⟨hmt, hms⟩
  · exact (hlt m hms hmt hgt).ne hsum.symm
  · exact (hlt m hmt hms fun i hmi ↦ (hgt i hmi).symm).ne hsum

/-- The dyadic *binary* monotone set measure on `Fin n`, assigning `∑ i ∈ E, 2 ^ i` to
`E : Set (Fin n)`. Every distinct subset of `Fin n` receives a distinct dyadic value. -/
noncomputable def binary (n : ℕ) : MonotoneMeasure (Fin n) where
  toFun E := by classical exact ∑ i : Fin n, if i ∈ E then (2 : ℝ≥0) ^ (i : ℕ) else 0
  empty' := by simp
  mono' E F hEF := by
    classical
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs with hE hF
    · exact le_rfl
    · exact False.elim (hF (hEF hE))
    · exact zero_le
    · exact le_rfl

/-- Pointwise evaluation of `MonotoneMeasure.binary`. -/
lemma binary_apply (n : ℕ) (E : Set (Fin n)) [DecidablePred (· ∈ E)] :
    binary n E = ∑ i : Fin n, if i ∈ E then (2 : ℝ≥0) ^ (i : ℕ) else 0 :=
  show (∑ i : Fin n, @ite ℝ≥0 (i ∈ E) (Classical.propDecidable _) ((2 : ℝ≥0) ^ (i : ℕ)) 0) = _ from
    Finset.sum_congr rfl fun _ _ ↦ ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Evaluation of `MonotoneMeasure.binary` in terms of `Set.indicator`. -/
lemma binary_apply_indicator (n : ℕ) (E : Set (Fin n)) :
    binary n E = ∑ i : Fin n, E.indicator (fun j : Fin n ↦ (2 : ℝ≥0) ^ (j : ℕ)) i := by
  classical
  rw [binary_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Set.indicator_apply]

/-- Total mass of `MonotoneMeasure.binary n` on `Set.univ` equals `2 ^ n - 1`. -/
@[simp]
lemma binary_univ (n : ℕ) : binary n Set.univ = (2 : ℝ≥0) ^ n - 1 := by
  classical
  rw [binary_apply]
  simp only [Set.mem_univ, ↓reduceIte]
  have hsum : (∑ i : Fin n, (2 : ℝ≥0) ^ (i : ℕ)) + 1 = (2 : ℝ≥0) ^ n := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (2 : ℝ≥0) ^ j) n]
    exact_mod_cast nat_sum_range_two_pow_add_one n
  exact eq_tsub_of_add_eq hsum

/-- `MonotoneMeasure.binary n` is strictly monotone (injective) on the entire power set
`Set.univ : Set (Set (Fin n))`. -/
theorem isStrictlyMonotoneOn_univ_binary (n : ℕ) :
    (binary n).IsStrictlyMonotoneOn Set.univ := by
  classical
  intro E _ F _ hEF
  have hcast : ∀ S : Set (Fin n),
      binary n S = ((∑ i ∈ S.toFinset, 2 ^ (i : ℕ) : ℕ) : ℝ≥0) := by
    intro S
    rw [binary_apply, ← Finset.sum_filter]
    push_cast
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp
  rw [hcast E, hcast F, Nat.cast_inj] at hEF
  exact Set.toFinset_inj.mp (finset_sum_two_pow_injective n hEF)

/-- For `n ≠ 0`, `MonotoneMeasure.binary n` is positive. -/
lemma isPositive_binary (n : ℕ) [NeZero n] : (binary n).IsPositive := by
  rw [isPositive_iff, binary_univ]
  have hn : 1 ≤ n := NeZero.one_le
  have hgt : (1 : ℝ≥0) < (2 : ℝ≥0) ^ n := by
    calc (1 : ℝ≥0) < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  exact tsub_pos_of_lt hgt

/-- Normalized dyadic *binary* capacity on `Fin n` (`n ≠ 0`), rescaling `binary n` by the inverse
of the nonzero total mass `binary n Set.univ = (2 : ℝ≥0) ^ n - 1`. -/
noncomputable def normalizedBinary (n : ℕ) [NeZero n] : MonotoneMeasure (Fin n) :=
  (((Units.mk0 (binary n Set.univ) (isPositive_binary n).ne')⁻¹ : ℝ≥0ˣ) : ℝ≥0) • binary n

/-- Unfolding formula for `MonotoneMeasure.normalizedBinary`. -/
lemma normalizedBinary_def (n : ℕ) [NeZero n] :
    normalizedBinary n = (binary n Set.univ)⁻¹ • binary n := by
  rw [normalizedBinary, Units.val_inv_eq_inv_val, Units.val_mk0]

/-- Pointwise evaluation of `MonotoneMeasure.normalizedBinary`. -/
lemma normalizedBinary_apply (n : ℕ) [NeZero n] (E : Set (Fin n)) :
    normalizedBinary n E = binary n E / ((2 : ℝ≥0) ^ n - 1) := by
  rw [normalizedBinary_def, smul_apply, smul_eq_mul, binary_univ, div_eq_inv_mul]

/-- `MonotoneMeasure.normalizedBinary n` is normalized (`normalizedBinary n Set.univ = 1`). -/
theorem isNormalized_normalizedBinary (n : ℕ) [NeZero n] :
    (normalizedBinary n).IsNormalized := by
  rw [isNormalized_iff, normalizedBinary_def, smul_apply, smul_eq_mul]
  exact inv_mul_cancel₀ (isPositive_binary n).ne'

/-- `MonotoneMeasure.normalizedBinary n` is strictly monotone (injective) on `Set.univ`. -/
theorem isStrictlyMonotoneOn_univ_normalizedBinary (n : ℕ) [NeZero n] :
    (normalizedBinary n).IsStrictlyMonotoneOn Set.univ := by
  intro E hE F hF hEF
  rw [normalizedBinary_def, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul] at hEF
  have hinv_ne : (binary n Set.univ)⁻¹ ≠ 0 := inv_ne_zero (isPositive_binary n).ne'
  exact isStrictlyMonotoneOn_univ_binary n hE hF (mul_left_cancel₀ hinv_ne hEF)

end PredicatesAndExamples

end MonotoneMeasure

/-! ### 3. Finite Conditional Supremum `setMax` and Standard Survival Function `survivalFun` -/

section SetMax

/-- Conditional supremum `sSup (x '' E)` of `x : α → ℝ≥0` over `E : Set α` on a finite type `α`
(computed via the finite supremum over `E.toFinite.toFinset`), defaulting to `0` on `∅`. -/
noncomputable def setMax {α : Type*} [Finite α] (E : Set α) (x : α → ℝ≥0) : ℝ≥0 :=
  E.toFinite.toFinset.sup x

variable {α : Type*} [Finite α]

/-- Characterization of `PaperLib.MeasureTheory.setMax` as `sSup (x '' E)`. -/
lemma setMax_def (E : Set α) (x : α → ℝ≥0) : setMax E x = sSup (x '' E) := by
  refine le_antisymm
    (Finset.sup_le fun i hi ↦
      le_csSup (E.toFinite.image x).bddAbove (mem_image_of_mem x (E.toFinite.mem_toFinset.mp hi)))
    ((csSup_le_iff' (E.toFinite.image x).bddAbove).mpr ?_)
  rintro _ ⟨i, hi, rfl⟩
  exact Finset.le_sup (E.toFinite.mem_toFinset.mpr hi)

@[simp, grind =]
lemma setMax_empty (x : α → ℝ≥0) : setMax (∅ : Set α) x = 0 := by
  simp [setMax_def]

@[simp, grind =]
lemma setMax_zero (E : Set α) : setMax E (0 : α → ℝ≥0) = 0 := by
  rcases E.eq_empty_or_nonempty with rfl | hne
  · simp
  · rw [setMax_def, show (0 : α → ℝ≥0) '' E = {0} from hne.image_const 0, csSup_singleton]

@[simp, grind =]
lemma setMax_singleton (i : α) (x : α → ℝ≥0) : setMax ({i} : Set α) x = x i := by
  simp [setMax_def]

/-- Pointwise upper-bound property `x i ≤ setMax E x` for `i ∈ E`. -/
lemma le_setMax {E : Set α} {x : α → ℝ≥0} {i : α} (hi : i ∈ E) : x i ≤ setMax E x :=
  Finset.le_sup (E.toFinite.mem_toFinset.mpr hi)

/-- Universal characterization `setMax E x ≤ t ↔ ∀ i ∈ E, x i ≤ t`. -/
lemma setMax_le_iff {E : Set α} {x : α → ℝ≥0} {t : ℝ≥0} :
    setMax E x ≤ t ↔ ∀ i ∈ E, x i ≤ t := by
  rw [setMax_def, csSup_le_iff' (E.toFinite.image x).bddAbove]
  simp

/-- Existential characterization `t < setMax E x ↔ ∃ i ∈ E, t < x i`. -/
lemma lt_setMax_iff {E : Set α} {x : α → ℝ≥0} {t : ℝ≥0} :
    t < setMax E x ↔ ∃ i ∈ E, t < x i := by
  rw [setMax_def, lt_csSup_iff' (E.toFinite.image x).bddAbove]
  simp

/-- Set-monotonicity of `PaperLib.MeasureTheory.setMax`. -/
@[gcongr]
lemma setMax_mono_set {E F : Set α} (hEF : E ⊆ F) (x : α → ℝ≥0) :
    setMax E x ≤ setMax F x :=
  setMax_le_iff.mpr fun _ hi ↦ le_setMax (hEF hi)

/-- Function-monotonicity of `PaperLib.MeasureTheory.setMax`. -/
@[gcongr]
lemma setMax_mono_fun (E : Set α) {x y : α → ℝ≥0} (hxy : x ≤ y) :
    setMax E x ≤ setMax E y :=
  setMax_le_iff.mpr fun i hi ↦ (hxy i).trans (le_setMax hi)

/-- Congruence of `PaperLib.MeasureTheory.setMax` under set equality and pointwise agreement on
`E`. -/
lemma setMax_congr {E F : Set α} (hEF : E = F) {x y : α → ℝ≥0} (hxy : Set.EqOn x y E) :
    setMax E x = setMax F y := by
  subst hEF
  simp only [setMax_def, image_congr hxy]

@[simp]
lemma setMax_indicator_self (E : Set α) (x : α → ℝ≥0) :
    setMax E (E.indicator x) = setMax E x :=
  setMax_congr rfl fun _ hi ↦ indicator_of_mem hi x

@[simp]
lemma setMax_indicator_compl_eq_zero (E : Set α) (y : α → ℝ≥0) :
    setMax E (Eᶜ.indicator y) = 0 :=
  (setMax_congr rfl fun _ hi ↦ indicator_of_notMem (notMem_compl_iff.mpr hi) y).trans
    (setMax_zero E)

/-- Binary-union law `setMax (E ∪ F) x = max (setMax E x) (setMax F x)`. -/
lemma setMax_union (E F : Set α) (x : α → ℝ≥0) :
    setMax (E ∪ F) x = max (setMax E x) (setMax F x) := by
  rw [setMax_def, setMax_def, setMax_def, image_union,
    csSup_union' (E.toFinite.image x).bddAbove (F.toFinite.image x).bddAbove]

/-- Attainment of `setMax E x` on any nonempty subset `E` of a finite type `α`. -/
lemma exists_mem_eq_setMax {E : Set α} (hE : E.Nonempty) (x : α → ℝ≥0) :
    ∃ i ∈ E, setMax E x = x i := by
  have hs : E.toFinite.toFinset.Nonempty := (E.toFinite.toFinset_nonempty).mpr hE
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image E.toFinite.toFinset x hs
  have hiE : i ∈ E := E.toFinite.mem_toFinset.mp hi
  exact ⟨i, hiE, le_antisymm
    (setMax_le_iff.mpr fun j hj ↦ hmax j (E.toFinite.mem_toFinset.mpr hj)) (le_setMax hiE)⟩

end SetMax

namespace MonotoneMeasure

section SurvivalFun

variable {α : Type*}

/-- Standard decumulative *survival function* `t ↦ μ {i | t < x i}` of `x : α → ℝ≥0` with
respect to a monotone set measure `μ`. -/
def survivalFun (μ : MonotoneMeasure α) (x : α → ℝ≥0) (t : ℝ≥0) : ℝ≥0 :=
  μ {i | t < x i}

/-- Function-level unfolding of `MonotoneMeasure.survivalFun`. -/
lemma survivalFun_def (μ : MonotoneMeasure α) (x : α → ℝ≥0) :
    μ.survivalFun x = fun t ↦ μ {i | t < x i} := by rfl

/-- Pointwise evaluation of `MonotoneMeasure.survivalFun`. -/
lemma survivalFun_apply (μ : MonotoneMeasure α) (x : α → ℝ≥0) (t : ℝ≥0) :
    μ.survivalFun x t = μ {i | t < x i} := by rfl

@[simp, grind =]
lemma survivalFun_zero (μ : MonotoneMeasure α) (t : ℝ≥0) :
    μ.survivalFun 0 t = 0 := by
  simp [survivalFun_apply]

@[simp]
lemma zero_survivalFun (x : α → ℝ≥0) (t : ℝ≥0) :
    (0 : MonotoneMeasure α).survivalFun x t = 0 := by rfl

/-- The survival function of `x` with respect to `μ.restrict B` coincides with the survival
function of `B.indicator x` with respect to `μ`. -/
@[simp]
lemma survivalFun_restrict_eq_survivalFun_indicator (μ : MonotoneMeasure α) (B : Set α)
    (x : α → ℝ≥0) (t : ℝ≥0) :
    (μ.restrict B).survivalFun x t = μ.survivalFun (B.indicator x) t := by
  rw [survivalFun_apply, restrict_apply, survivalFun_apply]
  congr 1
  ext i
  by_cases hi : i ∈ B <;> simp [hi]

/-- Threshold antitonicity of `MonotoneMeasure.survivalFun`. -/
lemma survivalFun_antitone (μ : MonotoneMeasure α) (x : α → ℝ≥0) :
    Antitone (μ.survivalFun x) :=
  fun _ _ hst ↦ μ.apply_mono fun _ hi ↦ hst.trans_lt hi

/-- Integrand monotonicity of `MonotoneMeasure.survivalFun`. -/
@[gcongr]
lemma survivalFun_mono_fun (μ : MonotoneMeasure α) {x y : α → ℝ≥0} (hxy : x ≤ y) (t : ℝ≥0) :
    μ.survivalFun x t ≤ μ.survivalFun y t :=
  μ.apply_mono fun i hi ↦ hi.trans_le (hxy i)

/-- Measure monotonicity of `MonotoneMeasure.survivalFun`. -/
@[gcongr]
lemma survivalFun_mono_measure {μ ν : MonotoneMeasure α} (hμν : μ ≤ ν) (x : α → ℝ≥0) (t : ℝ≥0) :
    μ.survivalFun x t ≤ ν.survivalFun x t :=
  hμν {i | t < x i}

/-- For `t ≥ setMax Set.univ x` on a finite type `α`, `μ.survivalFun x t = 0`. -/
lemma survivalFun_eq_zero_of_setMax_univ_le [Finite α] (μ : MonotoneMeasure α) {x : α → ℝ≥0}
    {t : ℝ≥0} (ht : setMax Set.univ x ≤ t) : μ.survivalFun x t = 0 := by
  rw [survivalFun_apply, show {i : α | t < x i} = ∅ by
    ext i
    simp [(le_setMax (mem_univ i)).trans ht], apply_empty]

/-- Complement upper bound: whenever `setMax E x ≤ t`, `μ.survivalFun x t ≤ μ Eᶜ`. -/
lemma survivalFun_le_apply_compl_of_setMax_le [Finite α] (μ : MonotoneMeasure α) {E : Set α}
    {x : α → ℝ≥0} {t : ℝ≥0} (hE : setMax E x ≤ t) : μ.survivalFun x t ≤ μ Eᶜ := by
  refine μ.apply_mono fun i (hi : t < x i) hiE ↦ ?_
  exact not_le_of_gt hi ((le_setMax hiE).trans hE)

/-- Dual complement-minimum representation of the survival function on a finite type `α`:
`μ.survivalFun x t` equals the infimum of `μ Eᶜ` over all sets `E` satisfying `setMax E x ≤ t`. -/
theorem survivalFun_eq_sInf_compl [Finite α] (μ : MonotoneMeasure α) (x : α → ℝ≥0) (t : ℝ≥0) :
    μ.survivalFun x t = sInf {μ Eᶜ | E ∈ {F : Set α | setMax F x ≤ t}} := by
  let S : Set ℝ≥0 := {μ Eᶜ | E ∈ {F : Set α | setMax F x ≤ t}}
  let F₀ : Set α := {i | x i ≤ t}
  have hF₀ : setMax F₀ x ≤ t := setMax_le_iff.mpr fun _ hi ↦ hi
  have hcompl : F₀ᶜ = {i | t < x i} := by ext i; simp [F₀]
  have hmem : μ F₀ᶜ ∈ S := ⟨F₀, hF₀, rfl⟩
  refine le_antisymm ?_ ?_
  · refine (le_csInf_iff' ⟨μ F₀ᶜ, hmem⟩).mpr ?_
    rintro _ ⟨E, hE, rfl⟩
    exact μ.survivalFun_le_apply_compl_of_setMax_le hE
  · calc sInf S ≤ μ F₀ᶜ := csInf_le' hmem
      _ = μ.survivalFun x t := by rw [hcompl, survivalFun_apply]

end SurvivalFun

end MonotoneMeasure

end PaperLib.MeasureTheory
