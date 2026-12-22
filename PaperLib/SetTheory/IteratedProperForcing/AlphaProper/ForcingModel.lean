module

public import PaperLib.SetTheory.IteratedProperForcing.AlphaProper.HereditarySubmodel
public import PaperLib.SetTheory.Forcing.BooleanValued
public import PaperLib.SetTheory.IteratedProperForcing.ModelProper
public import PaperLib.SetTheory.IteratedProperForcing.ProperPoset

import Mathlib.ModelTheory.ElementarySubstructures

/-!
# Top-Free Forcing Preorders, Strong Generic Conditions, and Properness

This module develops top-free set-theoretic forcing preorders `(pSet, leSet)` over `ZFSet.{u}`
together with strong genericity, genericity, strong properness, properness, ambient bridges to
`Forcing.IsProper` and `ZFClass.IsModelProper`, and a Boolean-valued ordinal-set name helper for
forcing clubs in $\omega_1$:

1. **Top-free forcing preorders and condition carriers (`IsZFPreorder`, `ForcingCond`)**:
   `ZFSet.IsZFPreorder`, its derivation from `ZFSet.IsZFForcingPoset`, and the subtype wrapper
   `ZFSet.ForcingCond` carrying
   `[Fact (IsZFPreorder pSet leSet)] : Preorder (ForcingCond pSet leSet)`.
2. **Density, openness, predensity, and club helpers**:
   `ZFSet.IsZFDenseOpen`, `ZFSet.IsZFPredenseBelow`, monotonicity and bridge lemmas to
   `Forcing.IsDense`, `IsLowerSet`, and `Forcing.IsPredenseBelow` on `ForcingCond pSet leSet`, the
   large-enough regular cardinal predicate `ZFSet.IsLargeEnoughRegCard` (`H_ lam` membership of
   `pSet`, `leSet`, `powerset pSet`, and `ℵ₁ < lam`), and the two-parameter Skolem club
   `ZFSet.exists_club_countable_isWOElemSubmodelIn_mem₂`.
3. **Strong genericity, genericity, strong properness, and properness**:
   `ZFSet.IsZFStrongGeneric`, `ZFSet.IsZFGenericCond`, elementarity descent
   `ZFSet.IsZFStrongGeneric.isZFGenericCond` over `(H_ lam, ∈)`, `ZFSet.IsZFStrongProper`,
   `ZFSet.IsZFProper`, `ZFSet.IsZFStrongProper.isZFProper`, and ambient bridges
   `ZFSet.IsZFProper.isProper`, `ZFSet.IsZFProper.preserves_uncountable`, and
   `ZFSet.IsZFProper.isModelProper_univ`.
4. **Boolean-valued ordinal-set name helper**:
   `ZFSet.bvOrdSetName` and `ZFSet.toRegularOpen_le_bvMem_bvOrdSetName_iff`.
5. **Positive and negative witnesses**:
   the trivial 1-element forcing `({∅}, {pair ∅ ∅})`, the top-free 2-element discrete forcing
   `({∅, {∅}}, {pair ∅ ∅, pair {∅} {∅}})`, and the non-reflexive counterexample
   `({∅, {∅}}, {pair ∅ ∅})`.

## Main declarations

* `ZFSet.IsZFPreorder`, `ZFSet.isZFPreorder_def`, `ZFSet.isZFPreorder_iff`,
  `ZFSet.IsZFForcingPoset.isZFPreorder`, `ZFSet.ForcingCond`, `ZFSet.ForcingCond.ext_val`,
  `ZFSet.instPreorderForcingCond`, `ZFSet.ForcingCond.le_iff`, `ZFSet.ForcingCond.compat_iff`.
* `ZFSet.IsZFDenseOpen`, `ZFSet.IsZFPredenseBelow`,
  `ZFSet.IsZFPreorder.isZFPredenseBelow_mono_cond`, `ZFSet.isZFPredenseBelow_mono`,
  `ZFSet.isZFDenseOpen_iff_forcingCond`, `ZFSet.isZFDenseOpen_sep_forcingCond`,
  `ZFSet.isZFPredenseBelow_iff_forcingCond`.
* `ZFSet.IsLargeEnoughRegCard`, `ZFSet.IsLargeEnoughRegCard.mem_hereditarilyLt`,
  `ZFSet.IsLargeEnoughRegCard.prod_mem_hereditarilyLt`,
  `ZFSet.IsLargeEnoughRegCard.powerset_mem_hereditarilyLt`,
  `ZFSet.IsLargeEnoughRegCard.aleph_one_lt`, `ZFSet.exists_isLargeEnoughRegCard`,
  `ZFSet.exists_isLargeEnoughRegCard_ge`, `ZFSet.exists_club_countable_isWOElemSubmodelIn_mem₂`.
* `ZFSet.IsZFStrongGeneric`, `ZFSet.IsZFGenericCond`,
  `ZFSet.IsZFPreorder.isZFGenericCond_mono_cond`, `ZFSet.IsZFStrongGeneric.isZFGenericCond`,
  `ZFSet.IsZFStrongProper`, `ZFSet.IsZFProper`, `ZFSet.IsZFStrongProper.isZFProper`,
  `ZFSet.IsZFProper.isProper`, `ZFSet.IsZFProper.preserves_uncountable`,
  `ZFSet.IsZFProper.isModelProper_univ`.
* `ZFSet.bvOrdSetName`, `ZFSet.bvMem_checkZF_bvOrdSetName_of_lt`,
  `ZFSet.toRegularOpen_le_bvMem_bvOrdSetName_iff`.
* `ZFSet.isZFPreorder_trivial`, `ZFSet.isZFStrongProper_trivial`, `ZFSet.isZFProper_trivial`,
  `ZFSet.discreteTwoPoset`, `ZFSet.discreteTwoLe`, `ZFSet.isZFPreorder_discreteTwo`,
  `ZFSet.isZFStrongProper_discreteTwo`, `ZFSet.not_isZFForcingPoset_discreteTwo`,
  `ZFSet.not_isZFPreorder_missing_refl`.

## References

* Mohammad Golshani, Rouholah Hoseini Naveh, *Adding Abraham clubs and $\alpha$-properness*,
  arXiv:2409.09697 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

open scoped Cardinal Ordinal
open FirstOrder FirstOrder.Language

namespace ZFSet

/-! ### 1. Top-Free Forcing Preorders and Condition Carriers -/

section PreorderAndCond

/-- Predicate asserting that `(pSet, leSet)` is a top-free set-theoretic forcing preorder
(`leSet ⊆ pSet × pSet`, reflexive, and transitive on `pSet`), where `pair q p ∈ leSet` means `q`
extends `p`. -/
def IsZFPreorder (pSet leSet : ZFSet.{u}) : Prop :=
  leSet ⊆ pSet.prod pSet ∧
  (∀ p ∈ pSet, pair p p ∈ leSet) ∧
  ∀ p ∈ pSet, ∀ q ∈ pSet, ∀ r ∈ pSet,
    pair p q ∈ leSet → pair q r ∈ leSet → pair p r ∈ leSet

/-- Definitional unfolding of `ZFSet.IsZFPreorder`. -/
theorem isZFPreorder_def (pSet leSet : ZFSet.{u}) :
    IsZFPreorder pSet leSet =
      (leSet ⊆ pSet.prod pSet ∧
        (∀ p ∈ pSet, pair p p ∈ leSet) ∧
        ∀ p ∈ pSet, ∀ q ∈ pSet, ∀ r ∈ pSet,
          pair p q ∈ leSet → pair q r ∈ leSet → pair p r ∈ leSet) :=
  rfl

/-- Characterization of `ZFSet.IsZFPreorder`. -/
@[simp, grind =]
theorem isZFPreorder_iff {pSet leSet : ZFSet.{u}} :
    IsZFPreorder pSet leSet ↔
      leSet ⊆ pSet.prod pSet ∧
      (∀ p ∈ pSet, pair p p ∈ leSet) ∧
      ∀ p ∈ pSet, ∀ q ∈ pSet, ∀ r ∈ pSet,
        pair p q ∈ leSet → pair q r ∈ leSet → pair p r ∈ leSet :=
  Iff.rfl

/-- Every set-theoretic forcing poset with greatest element (`ZFSet.IsZFForcingPoset`) defines a
top-free forcing preorder `ZFSet.IsZFPreorder`. -/
theorem IsZFForcingPoset.isZFPreorder {pSet leSet one : ZFSet.{u}}
    (hP : IsZFForcingPoset pSet leSet one) : IsZFPreorder pSet leSet :=
  ⟨hP.2.1, hP.2.2.1, hP.2.2.2.1⟩

/-- Carrier type of forcing conditions in `(pSet, leSet)`. -/
@[ext]
structure ForcingCond (pSet leSet : ZFSet.{u}) : Type (u + 1) where
  /-- The underlying ZFC set representing the forcing condition. -/
  val : ZFSet.{u}
  /-- Membership witness `val ∈ pSet`. -/
  mem : val ∈ pSet

/-- Extensionality by `val` for `ZFSet.ForcingCond`. -/
theorem ForcingCond.ext_val {pSet leSet : ZFSet.{u}} {p q : ForcingCond pSet leSet}
    (h : p.val = q.val) : p = q :=
  ForcingCond.ext h

/-- `Preorder` instance on `ForcingCond pSet leSet` induced by `Fact (IsZFPreorder pSet leSet)`,
where `q ≤ p` means `ZFSet.pair q.val p.val ∈ leSet`. -/
instance instPreorderForcingCond (pSet leSet : ZFSet.{u}) [hP : Fact (IsZFPreorder pSet leSet)] :
    Preorder (ForcingCond pSet leSet) where
  le q p := pair q.val p.val ∈ leSet
  le_refl p := hP.out.2.1 p.val p.mem
  le_trans r q p hrq hqp := hP.out.2.2 r.val r.mem q.val q.mem p.val p.mem hrq hqp

/-- Characterization of the preorder relation `q ≤ p` on `ForcingCond pSet leSet`. -/
@[simp, grind =]
theorem ForcingCond.le_iff {pSet leSet : ZFSet.{u}} [Fact (IsZFPreorder pSet leSet)]
    {q p : ForcingCond pSet leSet} :
    q ≤ p ↔ pair q.val p.val ∈ leSet :=
  Iff.rfl

/-- Characterization of forcing compatibility `Forcing.Compat p q` on `ForcingCond pSet leSet`. -/
theorem ForcingCond.compat_iff {pSet leSet : ZFSet.{u}} [Fact (IsZFPreorder pSet leSet)]
    {p q : ForcingCond pSet leSet} :
    Forcing.Compat p q ↔ ∃ r ∈ pSet, pair r p.val ∈ leSet ∧ pair r q.val ∈ leSet := by
  rw [Forcing.compat_iff]
  exact ⟨fun ⟨r, hrp, hrq⟩ ↦ ⟨r.val, r.mem, hrp, hrq⟩,
    fun ⟨r, hr, hrp, hrq⟩ ↦ ⟨⟨r, hr⟩, hrp, hrq⟩⟩

end PreorderAndCond

/-! ### 2. Density, Openness, Predensity, and Club Helpers -/

section DensePredenseAndClubs

/-- `D` is dense open in `(pSet, leSet)` if `D ⊆ pSet`, every condition in `pSet` has an extension
in `D`, and `D` is closed under extensions in `pSet`. -/
def IsZFDenseOpen (pSet leSet D : ZFSet.{u}) : Prop :=
  D ⊆ pSet ∧
  (∀ p ∈ pSet, ∃ d ∈ D, pair d p ∈ leSet) ∧
  ∀ d ∈ D, ∀ q ∈ pSet, pair q d ∈ leSet → q ∈ D

/-- Definitional unfolding of `ZFSet.IsZFDenseOpen`. -/
theorem isZFDenseOpen_def (pSet leSet D : ZFSet.{u}) :
    IsZFDenseOpen pSet leSet D =
      (D ⊆ pSet ∧
        (∀ p ∈ pSet, ∃ d ∈ D, pair d p ∈ leSet) ∧
        ∀ d ∈ D, ∀ q ∈ pSet, pair q d ∈ leSet → q ∈ D) :=
  rfl

/-- Characterization of `ZFSet.IsZFDenseOpen`. -/
@[simp, grind =]
theorem isZFDenseOpen_iff {pSet leSet D : ZFSet.{u}} :
    IsZFDenseOpen pSet leSet D ↔
      D ⊆ pSet ∧
      (∀ p ∈ pSet, ∃ d ∈ D, pair d p ∈ leSet) ∧
      ∀ d ∈ D, ∀ q ∈ pSet, pair q d ∈ leSet → q ∈ D :=
  Iff.rfl

/-- `S` is predense below `q` in `(pSet, leSet)` if every extension `r ∈ pSet` of `q` is
compatible in `pSet` with some condition `s ∈ S ∩ pSet`. -/
def IsZFPredenseBelow (pSet leSet q S : ZFSet.{u}) : Prop :=
  ∀ r ∈ pSet, pair r q ∈ leSet →
    ∃ s ∈ S, s ∈ pSet ∧ ∃ t ∈ pSet, pair t r ∈ leSet ∧ pair t s ∈ leSet

/-- Definitional unfolding of `ZFSet.IsZFPredenseBelow`. -/
theorem isZFPredenseBelow_def (pSet leSet q S : ZFSet.{u}) :
    IsZFPredenseBelow pSet leSet q S =
      (∀ r ∈ pSet, pair r q ∈ leSet →
        ∃ s ∈ S, s ∈ pSet ∧ ∃ t ∈ pSet, pair t r ∈ leSet ∧ pair t s ∈ leSet) :=
  rfl

/-- Characterization of `ZFSet.IsZFPredenseBelow`. -/
@[simp, grind =]
theorem isZFPredenseBelow_iff {pSet leSet q S : ZFSet.{u}} :
    IsZFPredenseBelow pSet leSet q S ↔
      ∀ r ∈ pSet, pair r q ∈ leSet →
        ∃ s ∈ S, s ∈ pSet ∧ ∃ t ∈ pSet, pair t r ∈ leSet ∧ pair t s ∈ leSet :=
  Iff.rfl

/-- Strengthening the base condition preserves `IsZFPredenseBelow`. -/
theorem IsZFPreorder.isZFPredenseBelow_mono_cond {pSet leSet q q' S : ZFSet.{u}}
    (hP : IsZFPreorder pSet leSet) (hle : pair q' q ∈ leSet)
    (hpred : IsZFPredenseBelow pSet leSet q S) :
    IsZFPredenseBelow pSet leSet q' S := by
  obtain ⟨hq', hq⟩ := pair_mem_prod.mp (hP.1 hle)
  exact fun r hr hle' ↦ hpred r hr (hP.2.2 r hr q' hq' q hq hle' hle)

/-- Predensity below `q` is upward monotone under subset inclusion `S ⊆ T`. -/
theorem isZFPredenseBelow_mono {pSet leSet q S T : ZFSet.{u}} (hST : S ⊆ T)
    (hS : IsZFPredenseBelow pSet leSet q S) :
    IsZFPredenseBelow pSet leSet q T := fun r hr hrq ↦
  let ⟨s, hsS, hsP, t, htP, htr, hts⟩ := hS r hr hrq
  ⟨s, hST hsS, hsP, t, htP, htr, hts⟩

/-- Bridge between `IsZFDenseOpen` and `Forcing.IsDense ∧ IsLowerSet` on
`ForcingCond pSet leSet`. -/
theorem isZFDenseOpen_iff_forcingCond {pSet leSet D : ZFSet.{u}}
    [Fact (IsZFPreorder pSet leSet)] (hD : D ⊆ pSet) :
    IsZFDenseOpen pSet leSet D ↔
      Forcing.IsDense {p : ForcingCond pSet leSet | p.val ∈ D} ∧
      IsLowerSet {p : ForcingCond pSet leSet | p.val ∈ D} := by
  rw [isZFDenseOpen_iff, Forcing.isDense_iff]
  refine ⟨fun ⟨_, hden, hlow⟩ ↦ ⟨fun p ↦ ?_, fun _ _ hle hd ↦ ?_⟩,
    fun ⟨hden, hlow⟩ ↦ ⟨hD, fun p hp ↦ ?_, fun d hd q hq hqd ↦ ?_⟩⟩
  · obtain ⟨d, hdD, hdp⟩ := hden p.val p.mem
    exact ⟨⟨d, hD hdD⟩, hdp, hdD⟩
  · exact hlow _ hd _ ‹ForcingCond pSet leSet›.mem hle
  · obtain ⟨d, hdp, hdD⟩ := hden ⟨p, hp⟩
    exact ⟨d.val, hdD, hdp⟩
  · exact @hlow ⟨d, hD hd⟩ ⟨q, hq⟩ hqd hd

/-- Forward projection of `IsZFDenseOpen` to `Forcing.IsDense` on `ForcingCond pSet leSet`. -/
theorem IsZFDenseOpen.isDense_forcingCond {pSet leSet D : ZFSet.{u}}
    [Fact (IsZFPreorder pSet leSet)] (hD : IsZFDenseOpen pSet leSet D) :
    Forcing.IsDense {p : ForcingCond pSet leSet | p.val ∈ D} :=
  ((isZFDenseOpen_iff_forcingCond hD.1).mp hD).1

/-- Forward projection of `IsZFDenseOpen` to `IsLowerSet` on `ForcingCond pSet leSet`. -/
theorem IsZFDenseOpen.isLowerSet_forcingCond {pSet leSet D : ZFSet.{u}}
    [Fact (IsZFPreorder pSet leSet)] (hD : IsZFDenseOpen pSet leSet D) :
    IsLowerSet {p : ForcingCond pSet leSet | p.val ∈ D} :=
  ((isZFDenseOpen_iff_forcingCond hD.1).mp hD).2

/-- Every dense lower set `S : Set (ForcingCond pSet leSet)` defines a `ZFSet` dense open subset of
`(pSet, leSet)`. -/
theorem isZFDenseOpen_sep_forcingCond {pSet leSet : ZFSet.{u}} [Fact (IsZFPreorder pSet leSet)]
    {S : Set (ForcingCond pSet leSet)} (hden : Forcing.IsDense S) (hlow : IsLowerSet S) :
    IsZFDenseOpen pSet leSet
      (pSet.sep fun x ↦ ∃ hx : x ∈ pSet, (⟨x, hx⟩ : ForcingCond pSet leSet) ∈ S) := by
  have hmem_iff : ∀ p : ForcingCond pSet leSet,
      p.val ∈ pSet.sep (fun x ↦ ∃ hx : x ∈ pSet, (⟨x, hx⟩ : ForcingCond pSet leSet) ∈ S) ↔
      p ∈ S := fun p ↦ by
    rw [ZFSet.mem_sep]
    exact ⟨fun ⟨_, _, hpS⟩ ↦ hpS, fun hpS ↦ ⟨p.mem, p.mem, hpS⟩⟩
  refine (isZFDenseOpen_iff_forcingCond ZFSet.sep_subset).mpr ⟨?_, ?_⟩
  · rw [Forcing.isDense_iff]
    intro p
    obtain ⟨q, hqp, hqS⟩ := Forcing.isDense_iff.mp hden p
    exact ⟨q, hqp, (hmem_iff q).mpr hqS⟩
  · intro p q hqp hp
    exact (hmem_iff q).mpr (hlow hqp ((hmem_iff p).mp hp))

/-- Equivalence between `IsZFPredenseBelow` and `Forcing.IsPredenseBelow` on
`ForcingCond pSet leSet`. -/
theorem isZFPredenseBelow_iff_forcingCond {pSet leSet : ZFSet.{u}}
    [Fact (IsZFPreorder pSet leSet)] {q : ForcingCond pSet leSet} {S : ZFSet.{u}} :
    IsZFPredenseBelow pSet leSet q.val S ↔
      Forcing.IsPredenseBelow q {s : ForcingCond pSet leSet | s.val ∈ S} := by
  rw [isZFPredenseBelow_iff, Forcing.isPredenseBelow_iff]
  refine ⟨fun h r hrq ↦ ?_, fun h r hr hrq ↦ ?_⟩
  · obtain ⟨s, hsS, hsP, t, htP, htr, hts⟩ := h r.val r.mem hrq
    exact ⟨⟨s, hsP⟩, hsS, ForcingCond.compat_iff.mpr ⟨t, htP, htr, hts⟩⟩
  · obtain ⟨s, hsS, hrs⟩ := h ⟨r, hr⟩ hrq
    obtain ⟨t, htP, htr, hts⟩ := ForcingCond.compat_iff.mp hrs
    exact ⟨s.val, hsS, s.mem, t, htP, htr, hts⟩

/-- Regular cardinal `lam` sufficiently large relative to `pSet`, namely `lam.IsRegular` and
`(2 ^ pSet.transitiveClosure.card).succ < lam`. -/
def IsLargeEnoughRegCard (pSet : ZFSet.{u}) (lam : Cardinal.{u}) : Prop :=
  lam.IsRegular ∧ Order.succ ((2 : Cardinal.{u}) ^ pSet.transitiveClosure.card) < lam

/-- Definitional unfolding of `ZFSet.IsLargeEnoughRegCard`. -/
theorem isLargeEnoughRegCard_def (pSet : ZFSet.{u}) (lam : Cardinal.{u}) :
    IsLargeEnoughRegCard pSet lam =
      (lam.IsRegular ∧ Order.succ ((2 : Cardinal.{u}) ^ pSet.transitiveClosure.card) < lam) :=
  rfl

/-- Characterization of `ZFSet.IsLargeEnoughRegCard`. -/
@[simp, grind =]
theorem isLargeEnoughRegCard_iff {pSet : ZFSet.{u}} {lam : Cardinal.{u}} :
    IsLargeEnoughRegCard pSet lam ↔
      lam.IsRegular ∧ Order.succ ((2 : Cardinal.{u}) ^ pSet.transitiveClosure.card) < lam :=
  Iff.rfl

/-- When `IsLargeEnoughRegCard pSet lam`, the poset domain `pSet` belongs to `H_ lam`. -/
theorem IsLargeEnoughRegCard.mem_hereditarilyLt {pSet : ZFSet.{u}} {lam : Cardinal.{u}}
    (h : IsLargeEnoughRegCard pSet lam) : pSet ∈ H_ lam := by
  rw [mem_hereditarilyLt_iff]
  exact (Cardinal.cantor _).trans ((Order.lt_succ _).trans h.2)

/-- When `IsLargeEnoughRegCard pSet lam` and `leSet ⊆ pSet.prod pSet`, `leSet ∈ H_ lam`. -/
theorem IsLargeEnoughRegCard.prod_mem_hereditarilyLt {pSet leSet : ZFSet.{u}} {lam : Cardinal.{u}}
    (h : IsLargeEnoughRegCard pSet lam) (hle : leSet ⊆ pSet.prod pSet) :
    leSet ∈ H_ lam :=
  mem_hereditarilyLt_of_subset hle
    (ZFSet.prod_mem_hereditarilyLt h.1.aleph0_le h.mem_hereditarilyLt h.mem_hereditarilyLt)

/-- When `IsLargeEnoughRegCard pSet lam`, `powerset pSet ∈ H_ lam`. -/
theorem IsLargeEnoughRegCard.powerset_mem_hereditarilyLt {pSet : ZFSet.{u}} {lam : Cardinal.{u}}
    (h : IsLargeEnoughRegCard pSet lam) : powerset pSet ∈ H_ lam := by
  rw [mem_hereditarilyLt_iff, transitiveClosure_powerset]
  have hpow : (powerset pSet).card < lam := by
    rw [card_powerset]
    have hle : (2 : Cardinal.{u}) ^ pSet.card ≤ (2 : Cardinal.{u}) ^ pSet.transitiveClosure.card :=
      Cardinal.power_le_power_left two_ne_zero (card_mono (subset_transitiveClosure pSet))
    exact hle.trans_lt ((Order.lt_succ _).trans h.2)
  exact card_union_le.trans_lt
    (Cardinal.add_lt_of_lt h.1.aleph0_le hpow (mem_hereditarilyLt_iff.mp h.mem_hereditarilyLt))

/-- When `pSet.transitiveClosure` is infinite, every large enough regular cardinal satisfies
`ℵ₁ < lam`. -/
theorem IsLargeEnoughRegCard.aleph_one_lt {pSet : ZFSet.{u}} {lam : Cardinal.{u}}
    (h : IsLargeEnoughRegCard pSet lam) (hinf : Cardinal.aleph0 ≤ pSet.transitiveClosure.card) :
    Cardinal.aleph 1 < lam := by
  have hlt : Cardinal.aleph0 < (2 : Cardinal.{u}) ^ pSet.transitiveClosure.card :=
    hinf.trans_lt (Cardinal.cantor _)
  have hle : Cardinal.aleph 1 ≤ (2 : Cardinal.{u}) ^ pSet.transitiveClosure.card := by
    rw [← Cardinal.succ_aleph0]
    exact Order.succ_le_of_lt hlt
  exact hle.trans_lt ((Order.lt_succ _).trans h.2)

/-- For every `pSet : ZFSet.{u}` and cardinal `μ`, there exists a regular cardinal `lam ≥ μ`
satisfying `IsLargeEnoughRegCard pSet lam`. -/
theorem exists_isLargeEnoughRegCard_ge (pSet : ZFSet.{u}) (μ : Cardinal.{u}) :
    ∃ lam : Cardinal.{u}, μ ≤ lam ∧ IsLargeEnoughRegCard pSet lam := by
  let κ : Cardinal.{u} :=
    max μ (max Cardinal.aleph0 (Order.succ ((2 : Cardinal.{u}) ^ pSet.transitiveClosure.card)))
  refine ⟨Order.succ κ, le_trans (le_max_left _ _) (Order.le_succ κ),
    Cardinal.isRegular_succ (le_trans (le_max_left _ _) (le_max_right _ _)), ?_⟩
  exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) (Order.lt_succ κ)

/-- Every `pSet : ZFSet.{u}` admits a large enough regular cardinal `lam` satisfying
`IsLargeEnoughRegCard pSet lam`. -/
theorem exists_isLargeEnoughRegCard (pSet : ZFSet.{u}) :
    ∃ lam : Cardinal.{u}, IsLargeEnoughRegCard pSet lam :=
  let ⟨lam, _, hlam⟩ := exists_isLargeEnoughRegCard_ge pSet 0
  ⟨lam, hlam⟩

/-- For any `lam > 0`, relation `wo` on `H_ lam`, and parameters `a, b ∈ H_ lam`, there exists a
club `𝒞` in `Set.CountableSubset (HCarrier lam wo)` whose elements represent countable elementary
submodels `N ≺ (H_ lam, ∈, wo)` containing both `a` and `b`. -/
theorem exists_club_countable_isWOElemSubmodelIn_mem₂ {lam : Cardinal.{u}} (hlam : 0 < lam)
    (wo : ↥(H_ lam) → ↥(H_ lam) → Prop) {a b : ZFSet.{u}} (ha : a ∈ H_ lam) (hb : b ∈ H_ lam) :
    ∃ 𝒞 : Set (Set.CountableSubset (HCarrier lam wo)),
      Set.CountableSubset.IsClub 𝒞 ∧
      ∀ Z ∈ 𝒞, let N : ZFSet.{u} := ZFSet.range fun x : Z ↦ x.val.val
        N.card ≤ ℵ₀ ∧ IsWOElemSubmodelIn lam wo N ∧ a ∈ N ∧ b ∈ N ∧
        ∀ x : HCarrier lam wo, x.val ∈ N ↔ x ∈ Z := by
  obtain ⟨𝒞₀, h𝒞₀_club, h𝒞₀_sub⟩ := exists_club_countable_isWOElemSubmodelIn hlam wo
  let z₀ : Set.CountableSubset (HCarrier lam wo) :=
    Set.CountableSubset.singleton ⟨a, ha⟩ ⊔ Set.CountableSubset.singleton ⟨b, hb⟩
  refine ⟨𝒞₀ ∩ Set.Ici z₀, h𝒞₀_club.inter (Set.CountableSubset.isClub_Ici z₀), fun Z hZ ↦ ?_⟩
  obtain ⟨hcard, hElem, hmem_iff⟩ := h𝒞₀_sub Z hZ.1
  have haZ : (⟨a, ha⟩ : HCarrier lam wo) ∈ Z :=
    hZ.2 (Set.CountableSubset.mem_sup_iff.mpr
      (.inl (Set.CountableSubset.mem_singleton_iff.mpr rfl)))
  have hbZ : (⟨b, hb⟩ : HCarrier lam wo) ∈ Z :=
    hZ.2 (Set.CountableSubset.mem_sup_iff.mpr
      (.inr (Set.CountableSubset.mem_singleton_iff.mpr rfl)))
  exact ⟨hcard, hElem, (hmem_iff ⟨a, ha⟩).mpr haZ, (hmem_iff ⟨b, hb⟩).mpr hbZ, hmem_iff⟩

end DensePredenseAndClubs

/-! ### 3. Strong Genericity, Genericity, Strong Properness, and Properness -/

section GenericityAndProperness

/-- `q` is strongly `(N, pSet, leSet)`-generic if `q ∈ pSet` and every dense open subset `D` of the
restricted poset `(pSet ∩ N, leSet ∩ (N × N))` is predense below `q` in `(pSet, leSet)`. -/
def IsZFStrongGeneric (pSet leSet N q : ZFSet.{u}) : Prop :=
  q ∈ pSet ∧
  ∀ D : ZFSet.{u}, IsZFDenseOpen (pSet ∩ N) (leSet ∩ (N.prod N)) D →
    IsZFPredenseBelow pSet leSet q D

/-- Definitional unfolding of `ZFSet.IsZFStrongGeneric`. -/
theorem isZFStrongGeneric_def (pSet leSet N q : ZFSet.{u}) :
    IsZFStrongGeneric pSet leSet N q =
      (q ∈ pSet ∧
        ∀ D : ZFSet.{u}, IsZFDenseOpen (pSet ∩ N) (leSet ∩ (N.prod N)) D →
          IsZFPredenseBelow pSet leSet q D) :=
  rfl

/-- Characterization of `ZFSet.IsZFStrongGeneric`. -/
@[simp, grind =]
theorem isZFStrongGeneric_iff {pSet leSet N q : ZFSet.{u}} :
    IsZFStrongGeneric pSet leSet N q ↔
      q ∈ pSet ∧
      ∀ D : ZFSet.{u}, IsZFDenseOpen (pSet ∩ N) (leSet ∩ (N.prod N)) D →
        IsZFPredenseBelow pSet leSet q D :=
  Iff.rfl

/-- `q` is `(N, pSet, leSet)`-generic if `q ∈ pSet` and for every dense open `D ∈ N` of
`(pSet, leSet)`, `D ∩ N` is predense below `q` in `(pSet, leSet)`. -/
def IsZFGenericCond (pSet leSet N q : ZFSet.{u}) : Prop :=
  q ∈ pSet ∧
  ∀ D ∈ N, IsZFDenseOpen pSet leSet D → IsZFPredenseBelow pSet leSet q (D ∩ N)

/-- Definitional unfolding of `ZFSet.IsZFGenericCond`. -/
theorem isZFGenericCond_def (pSet leSet N q : ZFSet.{u}) :
    IsZFGenericCond pSet leSet N q =
      (q ∈ pSet ∧
        ∀ D ∈ N, IsZFDenseOpen pSet leSet D → IsZFPredenseBelow pSet leSet q (D ∩ N)) :=
  rfl

/-- Characterization of `ZFSet.IsZFGenericCond`. -/
@[simp, grind =]
theorem isZFGenericCond_iff {pSet leSet N q : ZFSet.{u}} :
    IsZFGenericCond pSet leSet N q ↔
      q ∈ pSet ∧
      ∀ D ∈ N, IsZFDenseOpen pSet leSet D → IsZFPredenseBelow pSet leSet q (D ∩ N) :=
  Iff.rfl

/-- Strengthening `q' ≤ q` preserves strong `(N, pSet, leSet)`-genericity. -/
theorem IsZFPreorder.isZFStrongGeneric_mono_cond {pSet leSet N q q' : ZFSet.{u}}
    (hP : IsZFPreorder pSet leSet) (hle : pair q' q ∈ leSet)
    (hsg : IsZFStrongGeneric pSet leSet N q) :
    IsZFStrongGeneric pSet leSet N q' :=
  ⟨(pair_mem_prod.mp (hP.1 hle)).1,
    fun D hD ↦ hP.isZFPredenseBelow_mono_cond hle (hsg.2 D hD)⟩

/-- Strengthening `q' ≤ q` preserves `(N, pSet, leSet)`-genericity. -/
theorem IsZFPreorder.isZFGenericCond_mono_cond {pSet leSet N q q' : ZFSet.{u}}
    (hP : IsZFPreorder pSet leSet) (hle : pair q' q ∈ leSet)
    (hgen : IsZFGenericCond pSet leSet N q) :
    IsZFGenericCond pSet leSet N q' :=
  ⟨(pair_mem_prod.mp (hP.1 hle)).1,
    fun D hDN hD ↦ hP.isZFPredenseBelow_mono_cond hle (hgen.2 D hDN hD)⟩

private abbrev fMemVar {n : ℕ} (k : Fin n) : Language.setTheory.Term (Empty ⊕ Fin n) :=
  Term.var (Sum.inr k)

private def fMemRel {n : ℕ} (i j : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  setTheory.memSymb.boundedFormula₂ (fMemVar i) (fMemVar j)

private def fEqVar {n : ℕ} (i j : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  (fMemVar i).bdEqual (fMemVar j)

private lemma realize_fMemRel_H {κ : Cardinal.{u}} (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i j : Fin n) :
    (fMemRel i j).Realize v xs ↔ (xs i).val ∈ (xs j).val := by
  simp only [fMemRel, BoundedFormula.realize_rel₂, fMemVar]
  rfl

private lemma realize_fEqVar_H {κ : Cardinal.{u}} (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i j : Fin n) :
    (fEqVar i j).Realize v xs ↔ (xs i).val = (xs j).val := by
  simp only [fEqVar, fMemVar, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr,
    Subtype.ext_iff]

private def fIsUpairRel {n : ℕ} (i j k : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  ∀' ((fMemRel (Fin.last n) k.castSucc) ⇔
    (fEqVar (Fin.last n) i.castSucc ⊔ fEqVar (Fin.last n) j.castSucc))

private lemma realize_fIsUpairRel {κ : Cardinal.{u}} (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i j k : Fin n) :
    (fIsUpairRel i j k).Realize v xs ↔ (xs k).val = {(xs i).val, (xs j).val} := by
  have htr : ZFSet.IsTransitiveClass (H_ κ : Set ZFSet.{u}) :=
    (isTransitive_hereditarilyLt κ).isTransitiveClass
  simp only [fIsUpairRel, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, realize_fMemRel_H, realize_fEqVar_H, Fin.snoc_last,
    Fin.snoc_castSucc]
  have h1 := ZFSet.IsTransitiveClass.forall_mem_iff_eq_or_eq_iff_eq_pair
    (M := (H_ κ : Set ZFSet.{u}))
    (mem_toSubstructure_iff.mp (xs i).property) (mem_toSubstructure_iff.mp (xs j).property)
    (mem_toSubstructure_iff.mp (xs k).property)
  rw [← h1]
  exact ⟨fun h w hw ↦ h ⟨w, mem_toSubstructure_iff.mpr hw⟩,
    fun h w ↦ h w.val (mem_toSubstructure_iff.mp w.property)⟩

private def fIsPairRel {n : ℕ} (i j k : Fin n) : Language.setTheory.BoundedFormula Empty n :=
  ∃' ∃' ((fIsUpairRel i.castSucc.castSucc i.castSucc.castSucc (Fin.last n).castSucc) ⊓
    (fIsUpairRel i.castSucc.castSucc j.castSucc.castSucc (Fin.last (n + 1))) ⊓
    (fIsUpairRel (Fin.last n).castSucc (Fin.last (n + 1)) k.castSucc.castSucc))

private lemma realize_fIsPairRel {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (v : Empty → ↥((H_ κ).toSubstructure))
    {n : ℕ} (xs : Fin n → ↥((H_ κ).toSubstructure)) (i j k : Fin n) :
    (fIsPairRel i j k).Realize v xs ↔ (xs k).val = ZFSet.pair (xs i).val (xs j).val := by
  simp only [fIsPairRel, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_fIsUpairRel, Fin.snoc_castSucc, Fin.snoc_last]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, hk⟩
    rw [hk, ha, hb, ZFSet.pair_eq_singleton]
    rfl
  · intro hk
    have hi : (xs i).val ∈ H_ κ := mem_toSubstructure_iff.mp (xs i).property
    have hj : (xs j).val ∈ H_ κ := mem_toSubstructure_iff.mp (xs j).property
    refine ⟨⟨{(xs i).val}, mem_toSubstructure_iff.mpr (singleton_mem_hereditarilyLt hκ hi)⟩,
      ⟨{(xs i).val, (xs j).val}, mem_toSubstructure_iff.mpr (upair_mem_hereditarilyLt hκ hi hj)⟩,
      ⟨?_, rfl⟩, ?_⟩
    · simp [ZFSet.pair_eq_singleton]
    · simp [hk, ZFSet.pair]

/-- Elementarity descent from strong `(N, pSet, leSet)`-genericity to `(N, pSet, leSet)`-genericity
over `(H_ lam, ∈)`. -/
theorem IsZFStrongGeneric.isZFGenericCond {pSet leSet N q : ZFSet.{u}}
    {lam : Cardinal.{u}} (hlam : lam.IsRegular)
    (hN : IsElemSubmodelIn lam N) (hpN : pSet ∈ N) (hleN : leSet ∈ N)
    (hsg : IsZFStrongGeneric pSet leSet N q) :
    IsZFGenericCond pSet leSet N q := by
  refine ⟨hsg.1, fun D hDN hD ↦ hsg.2 (D ∩ N) ⟨?_, fun p hp ↦ ?_, fun d hd r hr hrd ↦ ?_⟩⟩
  · intro z hz
    obtain ⟨hzD, hzN⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨hD.1 hzD, hzN⟩
  · obtain ⟨hpP, hp_in_N⟩ := mem_inter.mp hp
    obtain ⟨d, hdD, hdp⟩ := hD.2.1 p hpP
    have hdP : d ∈ pSet := hD.1 hdD
    have htr : ZFSet.IsTransitiveClass (H_ lam : Set ZFSet.{u}) :=
      (isTransitive_hereditarilyLt lam).isTransitiveClass
    have hdH : d ∈ H_ lam := htr.mem_of_mem (hN.1 hpN) hdP
    have hdpH : pair d p ∈ H_ lam :=
      kuratowskiPair_mem_hereditarilyLt hlam.aleph0_le hdH (hN.1 hp_in_N)
    let E : Language.setTheory.ElementarySubstructure ↥((H_ lam).toSubstructure) :=
      ⟨hereditarilySubstructure lam N, hN.2⟩
    let xsE : Fin 4 → E :=
      ![⟨⟨pSet, mem_toSubstructure_iff.mpr (hN.1 hpN)⟩, hpN⟩,
        ⟨⟨leSet, mem_toSubstructure_iff.mpr (hN.1 hleN)⟩, hleN⟩,
        ⟨⟨D, mem_toSubstructure_iff.mpr (hN.1 hDN)⟩, hDN⟩,
        ⟨⟨p, mem_toSubstructure_iff.mpr (hN.1 hp_in_N)⟩, hp_in_N⟩]
    let ψ : Language.setTheory.BoundedFormula Empty (4 + 1) :=
      fMemRel 4 0 ⊓ fMemRel 4 2 ⊓ ∃' (fIsPairRel 4 3 5 ⊓ fMemRel 5 1)
    have hreal : ψ.Realize Empty.elim
        (Fin.snoc (E.subtype ∘ xsE) ⟨d, mem_toSubstructure_iff.mpr hdH⟩) := by
      simp only [ψ, BoundedFormula.realize_inf, BoundedFormula.realize_ex, realize_fMemRel_H,
        realize_fIsPairRel hlam.aleph0_le]
      exact ⟨⟨hdP, hdD⟩, ⟨pair d p, mem_toSubstructure_iff.mpr hdpH⟩, rfl, hdp⟩
    have hexE : ψ.ex.Realize (E.subtype ∘ Empty.elim) (E.subtype ∘ xsE) :=
      BoundedFormula.realize_ex.mpr ⟨⟨d, mem_toSubstructure_iff.mpr hdH⟩, by
        rw [Subsingleton.elim (E.subtype ∘ Empty.elim) Empty.elim]
        exact hreal⟩
    obtain ⟨c, hc⟩ :=
      BoundedFormula.realize_ex.mp ((E.subtype.map_boundedFormula ψ.ex Empty.elim xsE).mp hexE)
    have hc' := (E.subtype.map_boundedFormula ψ Empty.elim (Fin.snoc xsE c)).mpr hc
    rw [Fin.comp_snoc, Subsingleton.elim (E.subtype ∘ Empty.elim) Empty.elim] at hc'
    simp only [ψ, BoundedFormula.realize_inf, BoundedFormula.realize_ex, realize_fMemRel_H,
      realize_fIsPairRel hlam.aleph0_le] at hc'
    obtain ⟨⟨_, hcD⟩, w, hweq, hwle⟩ := hc'
    have hcle : pair c.val.val p ∈ leSet := hweq ▸ hwle
    exact ⟨c.val.val, mem_inter.mpr ⟨hcD, c.property⟩,
      mem_inter.mpr ⟨hcle, pair_mem_prod.mpr ⟨c.property, hp_in_N⟩⟩⟩
  · obtain ⟨hdD, _⟩ := mem_inter.mp hd
    obtain ⟨hrP, hrN⟩ := mem_inter.mp hr
    obtain ⟨hrd_le, _⟩ := mem_inter.mp hrd
    exact mem_inter.mpr ⟨hD.2.2 d hdD r hrP hrd_le, hrN⟩

/-- `(pSet, leSet)` is strongly proper if for every large enough regular cardinal `lam` and binary
relation `wo` on `H_ lam`, club many countable elementary submodels `N ≺ (H_ lam, ∈, wo)`
containing `pSet` and `leSet` admit strongly `(N, pSet, leSet)`-generic extensions for all
`p ∈ pSet ∩ N`. -/
def IsZFStrongProper (pSet leSet : ZFSet.{u}) : Prop :=
  ∀ (lam : Cardinal.{u}) (wo : ↥(H_ lam) → ↥(H_ lam) → Prop),
    IsLargeEnoughRegCard pSet lam →
    ∃ 𝒞 : Set (Set.CountableSubset (HCarrier lam wo)),
      Set.CountableSubset.IsClub 𝒞 ∧
      ∀ Z ∈ 𝒞, let N : ZFSet.{u} := ZFSet.range fun x : Z ↦ x.val.val
        IsWOElemSubmodelIn lam wo N ∧ pSet ∈ N ∧ leSet ∈ N ∧
        ∀ p ∈ pSet, p ∈ N → ∃ q, pair q p ∈ leSet ∧ IsZFStrongGeneric pSet leSet N q

/-- Definitional unfolding of `ZFSet.IsZFStrongProper`. -/
theorem isZFStrongProper_def (pSet leSet : ZFSet.{u}) :
    IsZFStrongProper pSet leSet =
      (∀ (lam : Cardinal.{u}) (wo : ↥(H_ lam) → ↥(H_ lam) → Prop),
        IsLargeEnoughRegCard pSet lam →
        ∃ 𝒞 : Set (Set.CountableSubset (HCarrier lam wo)),
          Set.CountableSubset.IsClub 𝒞 ∧
          ∀ Z ∈ 𝒞, let N : ZFSet.{u} := ZFSet.range fun x : Z ↦ x.val.val
            IsWOElemSubmodelIn lam wo N ∧ pSet ∈ N ∧ leSet ∈ N ∧
            ∀ p ∈ pSet, p ∈ N → ∃ q, pair q p ∈ leSet ∧ IsZFStrongGeneric pSet leSet N q) :=
  rfl

/-- Characterization of `ZFSet.IsZFStrongProper`. -/
@[simp, grind =]
theorem isZFStrongProper_iff {pSet leSet : ZFSet.{u}} :
    IsZFStrongProper pSet leSet ↔
      ∀ (lam : Cardinal.{u}) (wo : ↥(H_ lam) → ↥(H_ lam) → Prop),
        IsLargeEnoughRegCard pSet lam →
        ∃ 𝒞 : Set (Set.CountableSubset (HCarrier lam wo)),
          Set.CountableSubset.IsClub 𝒞 ∧
          ∀ Z ∈ 𝒞, let N : ZFSet.{u} := ZFSet.range fun x : Z ↦ x.val.val
            IsWOElemSubmodelIn lam wo N ∧ pSet ∈ N ∧ leSet ∈ N ∧
            ∀ p ∈ pSet, p ∈ N → ∃ q, pair q p ∈ leSet ∧ IsZFStrongGeneric pSet leSet N q :=
  Iff.rfl

/-- `(pSet, leSet)` is proper if for every large enough regular cardinal `lam` and binary relation
`wo` on `H_ lam`, club many countable elementary submodels `N ≺ (H_ lam, ∈, wo)` containing `pSet`
and `leSet` admit `(N, pSet, leSet)`-generic extensions for all `p ∈ pSet ∩ N`. -/
def IsZFProper (pSet leSet : ZFSet.{u}) : Prop :=
  ∀ (lam : Cardinal.{u}) (wo : ↥(H_ lam) → ↥(H_ lam) → Prop),
    IsLargeEnoughRegCard pSet lam →
    ∃ 𝒞 : Set (Set.CountableSubset (HCarrier lam wo)),
      Set.CountableSubset.IsClub 𝒞 ∧
      ∀ Z ∈ 𝒞, let N : ZFSet.{u} := ZFSet.range fun x : Z ↦ x.val.val
        IsWOElemSubmodelIn lam wo N ∧ pSet ∈ N ∧ leSet ∈ N ∧
        ∀ p ∈ pSet, p ∈ N → ∃ q, pair q p ∈ leSet ∧ IsZFGenericCond pSet leSet N q

/-- Definitional unfolding of `ZFSet.IsZFProper`. -/
theorem isZFProper_def (pSet leSet : ZFSet.{u}) :
    IsZFProper pSet leSet =
      (∀ (lam : Cardinal.{u}) (wo : ↥(H_ lam) → ↥(H_ lam) → Prop),
        IsLargeEnoughRegCard pSet lam →
        ∃ 𝒞 : Set (Set.CountableSubset (HCarrier lam wo)),
          Set.CountableSubset.IsClub 𝒞 ∧
          ∀ Z ∈ 𝒞, let N : ZFSet.{u} := ZFSet.range fun x : Z ↦ x.val.val
            IsWOElemSubmodelIn lam wo N ∧ pSet ∈ N ∧ leSet ∈ N ∧
            ∀ p ∈ pSet, p ∈ N → ∃ q, pair q p ∈ leSet ∧ IsZFGenericCond pSet leSet N q) :=
  rfl

/-- Characterization of `ZFSet.IsZFProper`. -/
@[simp, grind =]
theorem isZFProper_iff {pSet leSet : ZFSet.{u}} :
    IsZFProper pSet leSet ↔
      ∀ (lam : Cardinal.{u}) (wo : ↥(H_ lam) → ↥(H_ lam) → Prop),
        IsLargeEnoughRegCard pSet lam →
        ∃ 𝒞 : Set (Set.CountableSubset (HCarrier lam wo)),
          Set.CountableSubset.IsClub 𝒞 ∧
          ∀ Z ∈ 𝒞, let N : ZFSet.{u} := ZFSet.range fun x : Z ↦ x.val.val
            IsWOElemSubmodelIn lam wo N ∧ pSet ∈ N ∧ leSet ∈ N ∧
            ∀ p ∈ pSet, p ∈ N → ∃ q, pair q p ∈ leSet ∧ IsZFGenericCond pSet leSet N q :=
  Iff.rfl

/-- Every strongly proper forcing `(pSet, leSet)` is proper. -/
theorem IsZFStrongProper.isZFProper {pSet leSet : ZFSet.{u}}
    (hsp : IsZFStrongProper pSet leSet) : IsZFProper pSet leSet := by
  intro lam wo hlam
  obtain ⟨𝒞, h𝒞_club, h𝒞⟩ := hsp lam wo hlam
  refine ⟨𝒞, h𝒞_club, fun Z hZ ↦ ?_⟩
  obtain ⟨hN_wo, hpN, hleN, hgen⟩ := h𝒞 Z hZ
  refine ⟨hN_wo, hpN, hleN, fun p hpP hpN' ↦ ?_⟩
  obtain ⟨q, hqp, hsg⟩ := hgen p hpP hpN'
  exact ⟨q, hqp, hsg.isZFGenericCond hlam.1 hN_wo.isElemSubmodelIn hpN hleN⟩

private lemma exists_list_map_eq_of_forall_mem_map_aux {α : Type*} {β : Type*} {φ : α → β}
    {Z : Set.CountableSubset α} :
    ∀ u : List β, (∀ x ∈ u, x ∈ Set.CountableSubset.map φ Z) →
      ∃ w : List α, (∀ a ∈ w, a ∈ Z) ∧ w.map φ = u
  | [], _ => ⟨[], by simp, rfl⟩
  | x :: xs, hu => by
    obtain ⟨a, haZ, rfl⟩ := Set.CountableSubset.mem_map_iff.mp (hu x List.mem_cons_self)
    obtain ⟨w, hwZ, hwmap⟩ :=
      exists_list_map_eq_of_forall_mem_map_aux xs fun y hy ↦ hu y (List.mem_cons_of_mem (φ a) hy)
    exact ⟨a :: w, List.forall_mem_cons.mpr ⟨haZ, hwZ⟩, congrArg (φ a :: ·) hwmap⟩

/-- Ambient forcing bridge: every `IsZFProper` preorder `(pSet, leSet)` satisfies
`Forcing.IsProper (ForcingCond pSet leSet)`. -/
theorem IsZFProper.isProper {pSet leSet : ZFSet.{u}} [Fact (IsZFPreorder pSet leSet)]
    (hProp : IsZFProper pSet leSet) : Forcing.IsProper (ForcingCond pSet leSet) := by
  constructor
  intro I D hd hlow
  obtain ⟨lam, hlam⟩ := exists_isLargeEnoughRegCard pSet
  let wo : ↥(H_ lam) → ↥(H_ lam) → Prop := fun _ _ ↦ False
  obtain ⟨𝒞₀, h𝒞₀_club, h𝒞₀⟩ := hProp lam wo hlam
  obtain ⟨h, hh𝒞₀⟩ := Set.CountableSubset.exists_skolemClosedSet_subset_of_isClub h𝒞₀_club
  have hpH : pSet ∈ H_ lam := hlam.mem_hereditarilyLt
  have htr : (H_ lam).IsTransitive := isTransitive_hereditarilyLt lam
  let D_set : I → ZFSet.{u} := fun i ↦
    pSet.sep fun x ↦ ∃ hx : x ∈ pSet, (⟨x, hx⟩ : ForcingCond pSet leSet) ∈ D i
  have hD_open : ∀ i : I, IsZFDenseOpen pSet leSet (D_set i) := fun i ↦
    isZFDenseOpen_sep_forcingCond (hd i) (hlow i)
  have hD_mem_H : ∀ i : I, D_set i ∈ H_ lam := fun i ↦
    mem_hereditarilyLt_of_subset ZFSet.sep_subset hpH
  have hP_mem_H : ∀ p : ForcingCond pSet leSet, p.val ∈ H_ lam := fun p ↦
    htr.mem_trans p.mem hpH
  let φ : I ⊕ ForcingCond pSet leSet → HCarrier lam wo := fun
    | Sum.inl i => ⟨D_set i, hD_mem_H i⟩
    | Sum.inr p => ⟨p.val, hP_mem_H p⟩
  let pullP (Y : Set.CountableSubset (HCarrier lam wo)) :
      Set.CountableSubset (ForcingCond pSet leSet) :=
    ⟨{p : ForcingCond pSet leSet | (⟨p.val, hP_mem_H p⟩ : HCarrier lam wo) ∈ Y},
      (Set.CountableSubset.countable_coe Y).preimage fun p₁ p₂ heq ↦
        ForcingCond.ext (congrArg HCarrier.val heq)⟩
  let g : List (I ⊕ ForcingCond pSet leSet) →
      Set.CountableSubset (I ⊕ ForcingCond pSet leSet) := fun u ↦
    Set.CountableSubset.map Sum.inr
      (pullP (Set.CountableSubset.skolemClosure h
        (Set.CountableSubset.map φ (Set.CountableSubset.ofList u))))
  refine ⟨Set.CountableSubset.skolemClosedSet g, Set.CountableSubset.isClub_skolemClosedSet g,
    fun Z hZ p hpZ ↦ ?_⟩
  let Y : Set.CountableSubset (HCarrier lam wo) :=
    Set.CountableSubset.skolemClosure h (Set.CountableSubset.map φ Z)
  have hY_mem : Y ∈ 𝒞₀ := hh𝒞₀ (Set.CountableSubset.skolemClosure_mem_skolemClosedSet h _)
  let N : ZFSet.{u} := ZFSet.range fun x : Y ↦ x.val.val
  obtain ⟨_, _, _, hgen⟩ := h𝒞₀ Y hY_mem
  have hp_mem_Y : (⟨p.val, hP_mem_H p⟩ : HCarrier lam wo) ∈ Y :=
    Set.CountableSubset.le_skolemClosure h _ (Set.CountableSubset.mem_map_iff.mpr
      ⟨Sum.inr p, hpZ, rfl⟩)
  have hpN : p.val ∈ N := ZFSet.mem_range.mpr ⟨⟨⟨p.val, hP_mem_H p⟩, hp_mem_Y⟩, rfl⟩
  obtain ⟨q, hqp, hq_gen⟩ := hgen p.val p.mem hpN
  refine ⟨⟨q, hq_gen.1⟩, hqp, ?_⟩
  rintro _ ⟨i, hiZ, rfl⟩
  have hDi_mem_Y : (⟨D_set i, hD_mem_H i⟩ : HCarrier lam wo) ∈ Y :=
    Set.CountableSubset.le_skolemClosure h _ (Set.CountableSubset.mem_map_iff.mpr
      ⟨Sum.inl i, hiZ, rfl⟩)
  have hDi_mem_N : D_set i ∈ N :=
    ZFSet.mem_range.mpr ⟨⟨⟨D_set i, hD_mem_H i⟩, hDi_mem_Y⟩, rfl⟩
  have hpred : IsZFPredenseBelow pSet leSet q (D_set i ∩ N) :=
    hq_gen.2 (D_set i) hDi_mem_N (hD_open i)
  rw [Forcing.isMasterFor_def, Forcing.isPredenseBelow_iff]
  intro r hrq
  obtain ⟨s, hs_inter, hsP, t, htP, htr_le, hts_le⟩ := hpred r.val r.mem hrq
  obtain ⟨hsD, hsN⟩ := ZFSet.mem_inter.mp hs_inter
  obtain ⟨_, _, hsDi⟩ := ZFSet.mem_sep.mp hsD
  have hs_in_S : (⟨s, hsP⟩ : ForcingCond pSet leSet) ∈ D i := hsDi
  obtain ⟨y, hy⟩ := ZFSet.mem_range.mp hsN
  have hyEq : y.val = ⟨s, hP_mem_H ⟨s, hsP⟩⟩ := HCarrier.ext hy
  have hs_in_Y : (⟨s, hP_mem_H ⟨s, hsP⟩⟩ : HCarrier lam wo) ∈ Y := hyEq ▸ y.property
  have hs_in_Z : Sum.inr (⟨s, hsP⟩ : ForcingCond pSet leSet) ∈ Z := by
    rcases Set.CountableSubset.mem_skolemClosure_iff.mp hs_in_Y with hmap | ⟨u, hu, hsu⟩
    · obtain ⟨a, haZ, haEq⟩ := Set.CountableSubset.mem_map_iff.mp hmap
      refine hZ [a] (by simpa using haZ) ?_
      refine Set.CountableSubset.mem_map_iff.mpr ⟨⟨s, hsP⟩, ?_, rfl⟩
      change (⟨s, hP_mem_H ⟨s, hsP⟩⟩ : HCarrier lam wo) ∈
        Set.CountableSubset.skolemClosure h
          (Set.CountableSubset.map φ (Set.CountableSubset.ofList [a]))
      rw [← haEq]
      exact Set.CountableSubset.le_skolemClosure h _ (Set.CountableSubset.mem_map_iff.mpr
        ⟨a, Set.CountableSubset.mem_ofList_iff.mpr List.mem_cons_self, rfl⟩)
    · obtain ⟨w, hwZ, rfl⟩ := exists_list_map_eq_of_forall_mem_map_aux u hu
      refine hZ w hwZ ?_
      refine Set.CountableSubset.mem_map_iff.mpr ⟨⟨s, hsP⟩, ?_, rfl⟩
      change (⟨s, hP_mem_H ⟨s, hsP⟩⟩ : HCarrier lam wo) ∈
        Set.CountableSubset.skolemClosure h
          (Set.CountableSubset.map φ (Set.CountableSubset.ofList w))
      rwa [Set.CountableSubset.map_ofList]
  exact ⟨⟨s, hsP⟩, ⟨hs_in_S, hs_in_Z⟩,
    ForcingCond.compat_iff.mpr ⟨t, htP, htr_le, hts_le⟩⟩

/-- **Non-Collapse of Uncountable Cardinals**: in any `IsZFProper` forcing preorder `(pSet, leSet)`,
no single-valued densely deciding relation `R : ZFSet → ℕ → X → Prop` forces a surjection onto
`[Uncountable X]`. -/
theorem IsZFProper.preserves_uncountable {pSet leSet : ZFSet.{u}}
    (hP : IsZFPreorder pSet leSet) (hProp : IsZFProper pSet leSet)
    {X : Type v} [Uncountable X] (R : ZFSet.{u} → ℕ → X → Prop)
    (hsingle : ∀ ⦃p₁ p₂ : ZFSet.{u}⦄, p₁ ∈ pSet → p₂ ∈ pSet →
      ∀ ⦃n : ℕ⦄ ⦃x₁ x₂ : X⦄, R p₁ n x₁ → R p₂ n x₂ → x₁ ≠ x₂ →
      ¬ ∃ t ∈ pSet, pair t p₁ ∈ leSet ∧ pair t p₂ ∈ leSet)
    (hdense : ∀ (n : ℕ), ∀ p ∈ pSet, ∃ q ∈ pSet, pair q p ∈ leSet ∧ ∃ x : X, R q n x)
    {p : ZFSet.{u}} (hp : p ∈ pSet) :
    ∃ q ∈ pSet, pair q p ∈ leSet ∧ ∃ xStar : X,
      ∀ r ∈ pSet, pair r q ∈ leSet → ∀ (n : ℕ), ¬ R r n xStar := by
  let _ : Fact (IsZFPreorder pSet leSet) := ⟨hP⟩
  let _ : Forcing.IsProper (ForcingCond pSet leSet) := hProp.isProper
  let R' : ForcingCond pSet leSet → ℕ → X → Prop := fun c n x ↦ R c.val n x
  have hsingle' : ∀ ⦃p₁ p₂ : ForcingCond pSet leSet⦄ ⦃n : ℕ⦄ ⦃x₁ x₂ : X⦄,
      R' p₁ n x₁ → R' p₂ n x₂ → x₁ ≠ x₂ → ¬ Forcing.Compat p₁ p₂ := by
    intro p₁ p₂ n x₁ x₂ h1 h2 hne hc
    exact hsingle p₁.mem p₂.mem h1 h2 hne (ForcingCond.compat_iff.mp hc)
  have hdense' : ∀ (n : ℕ) (c : ForcingCond pSet leSet), ∃ q ≤ c, ∃ x : X, R' q n x := by
    intro n c
    obtain ⟨q, hqP, hqc, x, hx⟩ := hdense n c.val c.mem
    exact ⟨⟨q, hqP⟩, hqc, x, hx⟩
  obtain ⟨q, hqp, xStar, hx⟩ :=
    Forcing.IsProper.exists_not_rel_of_uncountable R' hsingle' hdense' ⟨p, hp⟩
  exact ⟨q.val, q.mem, hqp, xStar, fun r hrP hrq n ↦ hx ⟨r, hrP⟩ hrq n⟩

/-- Every `IsZFProper` forcing poset `(pSet, leSet, one)` is internally proper in `Set.univ`
(`ZFClass.IsModelProper (Set.univ : ZFClass.{u}) pSet leSet one`). -/
theorem IsZFProper.isModelProper_univ {pSet leSet one : ZFSet.{u}}
    (hP : IsZFForcingPoset pSet leSet one) (hProp : IsZFProper pSet leSet) :
    ZFClass.IsModelProper (Set.univ : ZFClass.{u}) pSet leSet one := by
  classical
  let _ : Fact (IsZFPreorder pSet leSet) := ⟨hP.isZFPreorder⟩
  have hPropP : Forcing.IsProper (ForcingCond pSet leSet) := hProp.isProper
  refine ZFClass.isModelProper_iff.mpr ⟨hP, trivial, trivial, trivial, ?_⟩
  intro H _ hHtr hpH _ _
  let P := ForcingCond pSet leSet
  let I := ↥(H.sep (ZFClass.IsModelDenseSubset pSet leSet))
  let down : I → Set P := fun d ↦ {q : P | ∃ x ∈ d.val, pair q.val x ∈ leSet}
  have hdown_dense : ∀ d : I, Forcing.IsDense (down d) := fun d ↦
    Forcing.isDense_iff.mpr fun p ↦ by
      have hd_spec := (ZFSet.mem_sep.mp d.property).2
      obtain ⟨x, hxd, hxp⟩ := hd_spec.2 p.val p.mem
      have hxP : x ∈ pSet := hd_spec.1 hxd
      exact ⟨⟨x, hxP⟩, hxp, x, hxd, hP.2.2.1 x hxP⟩
  have hdown_low : ∀ d : I, IsLowerSet (down d) := fun d q r hrq ⟨x, hxd, hqx⟩ ↦
    ⟨x, hxd, hP.2.2.2.1 r.val r.mem q.val q.mem x ((ZFSet.mem_sep.mp d.property).2.1 hxd) hrq hqx⟩
  obtain ⟨𝒞₀, h𝒞₀_club, h𝒞₀_master⟩ := hPropP.exists_club_master I down hdown_dense hdown_low
  obtain ⟨h₀, hh₀𝒞₀⟩ := Set.CountableSubset.exists_skolemClosedSet_subset_of_isClub h𝒞₀_club
  let φ : I ⊕ P → ↥H := fun
    | Sum.inl d => ⟨d.val, (ZFSet.mem_sep.mp d.property).1⟩
    | Sum.inr p => ⟨p.val, hHtr.mem_trans p.mem hpH⟩
  let toIP (X : Set.CountableSubset ↥H) : Set.CountableSubset (I ⊕ P) :=
    ⟨{a : I ⊕ P | φ a ∈ X}, by
      have h1 : ({d : I | φ (Sum.inl d) ∈ X}).Countable :=
        (Set.CountableSubset.countable_coe X).preimage fun d₁ d₂ heq ↦
          Subtype.ext (congrArg (Subtype.val : ↥H → ZFSet.{u}) heq)
      have h2 : ({p : P | φ (Sum.inr p) ∈ X}).Countable :=
        (Set.CountableSubset.countable_coe X).preimage fun p₁ p₂ heq ↦
          ForcingCond.ext (congrArg (Subtype.val : ↥H → ZFSet.{u}) heq)
      have hEq : {a : I ⊕ P | φ a ∈ X} =
          (Sum.inl '' {d : I | φ (Sum.inl d) ∈ X}) ∪
            (Sum.inr '' {p : P | φ (Sum.inr p) ∈ X}) := by
        ext a
        cases a with
        | inl d => simp
        | inr p => simp
      rw [hEq]
      exact (h1.image Sum.inl).union (h2.image Sum.inr)⟩
  let witSub : List ↥H → Set.CountableSubset ↥H
    | [x, y] =>
      if h1 : ZFClass.IsModelDenseSubset pSet leSet x.val then
        if h2 : ∃ hyP : y.val ∈ pSet,
            (⟨y.val, hyP⟩ : P) ∈ down ⟨x.val, ZFSet.mem_sep.mpr ⟨x.property, h1⟩⟩ then
          Set.CountableSubset.singleton ⟨Classical.choose h2.2,
            hHtr.mem_trans (Classical.choose_spec h2.2).1 x.property⟩
        else ⊥
      else ⊥
    | _ => ⊥
  let h_H : List ↥H → Set.CountableSubset ↥H := fun u ↦
    witSub u ⊔ Set.CountableSubset.map φ
      (Set.CountableSubset.skolemClosure h₀ (toIP (Set.CountableSubset.ofList u)))
  have hX_toIP : ∀ {X : Set.CountableSubset ↥H},
      X ∈ Set.CountableSubset.skolemClosedSet h_H →
      toIP X ∈ Set.CountableSubset.skolemClosedSet h₀ := by
    intro X hX w hw
    let u : List ↥H := w.map φ
    have huX : ∀ y ∈ u, y ∈ X := fun y hy ↦ by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
      exact hw a ha
    have hw_sub : Set.CountableSubset.ofList w ≤ toIP (Set.CountableSubset.ofList u) := fun a ha ↦
      Set.CountableSubset.mem_ofList_iff.mpr (List.mem_map.mpr
        ⟨a, Set.CountableSubset.mem_ofList_iff.mp ha, rfl⟩)
    have hw_mem_cl : ∀ a ∈ w, a ∈ Set.CountableSubset.skolemClosure h₀
        (toIP (Set.CountableSubset.ofList u)) := fun a ha ↦
      (Set.CountableSubset.le_skolemClosure h₀ _).trans
        (Set.CountableSubset.skolemClosure_mono h₀ hw_sub)
        (Set.CountableSubset.mem_ofList_iff.mpr ha)
    have hcl_sub : h₀ w ≤ Set.CountableSubset.skolemClosure h₀
        (toIP (Set.CountableSubset.ofList u)) :=
      Set.CountableSubset.skolemClosure_mem_skolemClosedSet h₀ _ w hw_mem_cl
    intro b hb
    have hφb : φ b ∈ h_H u :=
      (_root_.le_sup_right : _ ≤ h_H u)
        (Set.CountableSubset.mem_map_iff.mpr ⟨b, hcl_sub hb, rfl⟩)
    exact hX u huX hφb
  have hX_wit : ∀ {X : Set.CountableSubset ↥H},
      X ∈ Set.CountableSubset.skolemClosedSet h_H →
      ∀ (d : I) (s : P), ⟨d.val, (ZFSet.mem_sep.mp d.property).1⟩ ∈ X →
        ⟨s.val, hHtr.mem_trans s.mem hpH⟩ ∈ X →
        ∀ hs : s ∈ down d, ∃ w ∈ d.val,
          ∃ hwH : w ∈ H, (⟨w, hwH⟩ : ↥H) ∈ X ∧ pair s.val w ∈ leSet := by
    intro X hX d s hdX hsX hs_down
    let x : ↥H := ⟨d.val, (ZFSet.mem_sep.mp d.property).1⟩
    let y : ↥H := ⟨s.val, hHtr.mem_trans s.mem hpH⟩
    have h1 : ZFClass.IsModelDenseSubset pSet leSet x.val := (ZFSet.mem_sep.mp d.property).2
    have h2 : ∃ hyP : y.val ∈ pSet,
        (⟨y.val, hyP⟩ : P) ∈ down ⟨x.val, ZFSet.mem_sep.mpr ⟨x.property, h1⟩⟩ :=
      ⟨s.mem, hs_down⟩
    have hu : ∀ z ∈ [x, y], z ∈ X := fun z hz ↦ by
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hdX
      · rw [List.mem_singleton.mp hz']; exact hsX
    have hwH : Classical.choose h2.2 ∈ H :=
      hHtr.mem_trans (Classical.choose_spec h2.2).1 x.property
    have hw_mem : (⟨Classical.choose h2.2, hwH⟩ : ↥H) ∈ X := by
      have hsub := (_root_.le_sup_left : witSub [x, y] ≤ h_H [x, y]).trans (hX [x, y] hu)
      have hsing : witSub [x, y] =
          Set.CountableSubset.singleton ⟨Classical.choose h2.2, hwH⟩ := by
        dsimp only [witSub]
        rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
      rw [hsing, Set.CountableSubset.singleton_le_iff] at hsub
      exact hsub
    exact ⟨Classical.choose h2.2, (Classical.choose_spec h2.2).1, hwH, hw_mem,
      (Classical.choose_spec h2.2).2⟩
  let toSet (Z : Set.CountableSubset ↥H) : ZFSet.{u} := ZFSet.range fun x : Z ↦ x.val.val
  have htoSet_sub : ∀ Z : Set.CountableSubset ↥H, toSet Z ⊆ H := fun Z z hz ↦ by
    obtain ⟨x, rfl⟩ := ZFSet.mem_range.mp hz
    exact x.val.property
  have htoSet_cnt : ∀ Z : Set.CountableSubset ↥H, (toSet Z).card ≤ ℵ₀ := fun Z ↦ by
    have hZset : (toSet Z : Set ZFSet.{u}) = Set.range fun x : Z ↦ x.val.val := by
      ext y; simp [toSet]
    have : Countable (toSet Z) := (hZset ▸ Set.countable_range fun x : Z ↦ x.val.val).to_subtype
    have hmk : #↥(toSet Z : Set ZFSet.{u}) = Cardinal.lift.{u + 1, u} (toSet Z).card :=
      ZFSet.cardinalMk_coe_sort
    rw [← Cardinal.lift_le.{u + 1, u}, ← hmk, Cardinal.lift_aleph0]
    exact Cardinal.mk_le_aleph0_iff.mpr this
  have hmem_toSet : ∀ (Z : Set.CountableSubset ↥H) (x : ↥H), x.val ∈ toSet Z ↔ x ∈ Z :=
    fun Z x ↦ by
      simp only [toSet, ZFSet.mem_range]
      exact ⟨fun ⟨y, hy⟩ ↦ Subtype.ext hy.symm ▸ y.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  let C : ZFSet.{u} := H.powerset.sep fun X ↦
    ∃ Z ∈ Set.CountableSubset.skolemClosedSet h_H, X = toSet Z
  refine ⟨C, trivial, fun X hX ↦ ?_, fun Y _ hYH hYcnt ↦ ?_, fun f _ hfFunc hfMono ↦ ?_,
      fun X hX p hpX hpP ↦ ?_⟩
  · obtain ⟨hXP, Z, _, rfl⟩ := ZFSet.mem_sep.mp hX
    exact ⟨ZFSet.mem_powerset.mp hXP,
      ZFClass.isModelCountable_univ_iff.mpr (htoSet_cnt Z)⟩
  · have hYle : Y.card ≤ ℵ₀ := ZFClass.isModelCountable_univ_iff.mp hYcnt
    have hY_cnt : (Y : Set ZFSet.{u}).Countable := by
      have hmk : #↥(Y : Set ZFSet.{u}) = Cardinal.lift.{u + 1, u} Y.card :=
        ZFSet.cardinalMk_coe_sort
      refine Set.countable_coe_iff.mp (Cardinal.mk_le_aleph0_iff.mp ?_)
      rw [hmk, ← Cardinal.lift_aleph0.{u + 1, u}]
      exact Cardinal.lift_le.mpr hYle
    let Y_cs : Set.CountableSubset ↥H :=
      ⟨{x : ↥H | x.val ∈ Y}, hY_cnt.preimage Subtype.val_injective⟩
    let Z : Set.CountableSubset ↥H := Set.CountableSubset.skolemClosure h_H Y_cs
    refine ⟨toSet Z, ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr (htoSet_sub Z), Z,
      Set.CountableSubset.skolemClosure_mem_skolemClosedSet h_H Y_cs, rfl⟩, fun y hyY ↦ ?_⟩
    exact (hmem_toSet Z ⟨y, hYH hyY⟩).mpr
      (Set.CountableSubset.le_skolemClosure h_H Y_cs hyY)
  · have hfDom : ZFSet.pfaDm f = Ordinal.omega0.toZFSet :=
      (ZFSet.isFunc_iff_partialFunc.mp hfFunc).2.1
    let Xn (n : ℕ) : ZFSet.{u} := ZFSet.zfApp f (n : Ordinal.{u}).toZFSet
    have hXn_pair (n : ℕ) : ZFSet.pair (n : Ordinal.{u}).toZFSet (Xn n) ∈ f :=
      ZFSet.pair_zfApp_mem
        (hfDom.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n))
    have hXn_C (n : ℕ) : Xn n ∈ C := (ZFSet.pair_mem_prod.mp (hfFunc.1 (hXn_pair n))).2
    choose Zn hZn_closed hZn_eq using fun n : ℕ ↦ (ZFSet.mem_sep.mp (hXn_C n)).2
    have hZn_mono : Monotone Zn := monotone_nat_of_le_succ fun n x hx ↦ by
      have hsub : Xn n ⊆ Xn (n + 1) :=
        hfMono n (n + 1) (Nat.le_succ n) _ _ (hXn_pair n) (hXn_pair (n + 1))
      rw [← hmem_toSet (Zn (n + 1)) x, ← hZn_eq (n + 1)]
      exact hsub (by rw [hZn_eq n]; exact (hmem_toSet (Zn n) x).mpr hx)
    let Zsup : Set.CountableSubset ↥H := Set.CountableSubset.omegaSup Zn
    have hZsup_closed : Zsup ∈ Set.CountableSubset.skolemClosedSet h_H :=
      (Set.CountableSubset.isClub_skolemClosedSet h_H).isOmegaChainClosed Zn hZn_mono hZn_closed
    have hUeq : H.sep (fun z ↦ ∃ n : ℕ, ∃ X,
        ZFSet.pair (n : Ordinal.{u}).toZFSet X ∈ f ∧ z ∈ X) = toSet Zsup := by
      ext z
      rw [ZFSet.mem_sep]
      constructor
      · rintro ⟨hzH, n, X, hnX, hzX⟩
        have hXeq : X = Xn n :=
          (ZFSet.zfApp_eq_of_pair_mem hfFunc.isZFPartialFunc hnX).symm
        rw [hXeq, hZn_eq n] at hzX
        exact (hmem_toSet Zsup ⟨z, hzH⟩).mpr
          (Set.CountableSubset.mem_omegaSup_iff.mpr
            ⟨n, (hmem_toSet (Zn n) ⟨z, hzH⟩).mp hzX⟩)
      · intro hz
        have hzH : z ∈ H := htoSet_sub Zsup hz
        obtain ⟨n, hzn⟩ := Set.CountableSubset.mem_omegaSup_iff.mp
          ((hmem_toSet Zsup ⟨z, hzH⟩).mp hz)
        have hzXn : z ∈ Xn n := by
          rw [hZn_eq n]
          exact (hmem_toSet (Zn n) ⟨z, hzH⟩).mpr hzn
        exact ⟨hzH, n, Xn n, hXn_pair n, hzXn⟩
    rw [hUeq]
    exact ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr (htoSet_sub Zsup), Zsup, hZsup_closed, rfl⟩
  · obtain ⟨_, Z, hZ_closed, rfl⟩ := ZFSet.mem_sep.mp hX
    have hZ_𝒞₀ : toIP Z ∈ 𝒞₀ := hh₀𝒞₀ (hX_toIP hZ_closed)
    have hp_in_Z : (⟨p, hHtr.mem_trans hpP hpH⟩ : ↥H) ∈ Z :=
      (hmem_toSet Z ⟨p, hHtr.mem_trans hpP hpH⟩).mp hpX
    have hp_in_toIP : Sum.inr (⟨p, hpP⟩ : P) ∈ toIP Z := hp_in_Z
    obtain ⟨q, hqp, hmaster⟩ := h𝒞₀_master (toIP Z) hZ_𝒞₀ ⟨p, hpP⟩ hp_in_toIP
    refine ⟨q.val, q.mem, hqp, fun D hDX hD r hr hrq ↦ ?_⟩
    have hDH : D ∈ H := htoSet_sub Z hDX
    let d : I := ⟨D, ZFSet.mem_sep.mpr ⟨hDH, hD⟩⟩
    have hd_in_Z : (⟨D, hDH⟩ : ↥H) ∈ Z := (hmem_toSet Z ⟨D, hDH⟩).mp hDX
    have hd_in_toIP : Sum.inl d ∈ toIP Z := hd_in_Z
    obtain ⟨s, ⟨hs_down, hs_in_toIP⟩, hrs⟩ :=
      hmaster (down d) ⟨d, hd_in_toIP, rfl⟩ ⟨r, hr⟩ hrq
    obtain ⟨t, htP, htr_le, hts_le⟩ := ForcingCond.compat_iff.mp hrs
    have hs_in_Z : (⟨s.val, hHtr.mem_trans s.mem hpH⟩ : ↥H) ∈ Z := hs_in_toIP
    obtain ⟨w, hwD, hwH, hwZ, hsw⟩ := hX_wit hZ_closed d s hd_in_Z hs_in_Z hs_down
    have hwX : w ∈ toSet Z := (hmem_toSet Z ⟨w, hwH⟩).mpr hwZ
    exact ⟨w, hwD, hwX, t, htP, htr_le, hP.2.2.2.1 t htP s.val s.mem w (hD.1 hwD) hts_le hsw⟩

end GenericityAndProperness

/-! ### 4. Boolean-Valued Ordinal-Set Name Helper -/

section BVOrdSetName

/-- Canonical `RegularOpenAlgebra P`-valued name $\dot{C}$ of a subset of $\alpha$ given a
witness-set family `witness : Set.Iio α → Set P`. -/
noncomputable def bvOrdSetName {P : Type v} [Preorder P] {α : Ordinal.{u}}
    (witness : Set.Iio α → Set P) :
    Forcing.BVSet.{u, v} (Forcing.RegularOpenAlgebra P) :=
  Forcing.BVSet.mk α.ToType
    (fun i ↦ Forcing.BVSet.checkZF (Ordinal.ToType.mk.symm i).val.toZFSet)
    (fun i ↦ ⨆ s ∈ witness (Ordinal.ToType.mk.symm i), Forcing.toRegularOpen s)

/-- Definitional unfolding of `ZFSet.bvOrdSetName`. -/
theorem bvOrdSetName_def {P : Type v} [Preorder P] {α : Ordinal.{u}}
    (witness : Set.Iio α → Set P) :
    bvOrdSetName witness =
      Forcing.BVSet.mk α.ToType
        (fun i ↦ Forcing.BVSet.checkZF (Ordinal.ToType.mk.symm i).val.toZFSet)
        (fun i ↦ ⨆ s ∈ witness (Ordinal.ToType.mk.symm i), Forcing.toRegularOpen s) :=
  rfl

/-- Boolean membership value $\llbracket \check{\gamma} \in \dot{C} \rrbracket$ for `γ < α`
simplifies to the regular-open supremum over `witness ⟨γ, hγ⟩`. -/
theorem bvMem_checkZF_bvOrdSetName_of_lt {P : Type v} [Preorder P] {α : Ordinal.{u}}
    (witness : Set.Iio α → Set P) {γ : Ordinal.{u}} (hγ : γ < α) :
    Forcing.BVSet.bvMem (Forcing.BVSet.checkZF γ.toZFSet) (bvOrdSetName witness) =
      ⨆ s ∈ witness ⟨γ, hγ⟩, Forcing.toRegularOpen s := by
  rw [bvOrdSetName_def, Forcing.BVSet.bvMem_mk]
  let i₀ : α.ToType := Ordinal.ToType.mk ⟨γ, hγ⟩
  refine le_antisymm (iSup_le fun i ↦ ?_) ?_
  · by_cases hi : i = i₀
    · subst hi
      have hsymm : Ordinal.ToType.mk.symm i₀ = ⟨γ, hγ⟩ :=
        Ordinal.ToType.mk.symm_apply_apply ⟨γ, hγ⟩
      rw [hsymm]
      exact inf_le_left
    · have hne_sub : Ordinal.ToType.mk.symm i ≠ ⟨γ, hγ⟩ := fun heq ↦
        hi (Ordinal.ToType.mk.symm.injective
          (heq.trans (Ordinal.ToType.mk.symm_apply_apply ⟨γ, hγ⟩).symm))
      have hne_ord : (Ordinal.ToType.mk.symm i).val ≠ γ := fun heq ↦
        hne_sub (Subtype.ext heq)
      have hne_zf : γ.toZFSet ≠ (Ordinal.ToType.mk.symm i).val.toZFSet := fun heq ↦
        hne_ord (Ordinal.toZFSet_injective heq.symm)
      rw [Forcing.BVSet.bvEq_checkZF_of_ne hne_zf, inf_bot_eq]
      exact bot_le
  · refine le_iSup_of_le i₀ ?_
    have hsymm : Ordinal.ToType.mk.symm i₀ = ⟨γ, hγ⟩ :=
      Ordinal.ToType.mk.symm_apply_apply ⟨γ, hγ⟩
    rw [hsymm, Forcing.BVSet.bvEq_checkZF_of_eq rfl, inf_top_eq]

/-- Boolean membership value $\llbracket \check{\gamma} \in \dot{C} \rrbracket$ vanishes whenever
`¬ γ < α`. -/
theorem bvMem_checkZF_bvOrdSetName_of_not_lt {P : Type v} [Preorder P] {α : Ordinal.{u}}
    (witness : Set.Iio α → Set P) {γ : Ordinal.{u}} (hγ : ¬ γ < α) :
    Forcing.BVSet.bvMem (Forcing.BVSet.checkZF γ.toZFSet) (bvOrdSetName witness) = ⊥ := by
  rw [bvOrdSetName_def, Forcing.BVSet.bvMem_mk, ← le_bot_iff]
  refine iSup_le fun i ↦ ?_
  have hne_ord : γ ≠ (Ordinal.ToType.mk.symm i).val := fun heq ↦
    hγ (heq ▸ (Ordinal.ToType.mk.symm i).property)
  have hne_zf : γ.toZFSet ≠ (Ordinal.ToType.mk.symm i).val.toZFSet := fun heq ↦
    hne_ord (Ordinal.toZFSet_injective heq)
  rw [Forcing.BVSet.bvEq_checkZF_of_ne hne_zf, inf_bot_eq]

/-- Forcing characterization: `q ⊩ \check{\gamma} ∈ \dot{C}` iff `witness ⟨γ, hγ⟩` is predense
below `q`. -/
theorem toRegularOpen_le_bvMem_bvOrdSetName_iff {P : Type v} [Preorder P] {α : Ordinal.{u}}
    (witness : Set.Iio α → Set P) (q : P) {γ : Ordinal.{u}} (hγ : γ < α) :
    Forcing.toRegularOpen q ≤
        Forcing.BVSet.bvMem (Forcing.BVSet.checkZF γ.toZFSet) (bvOrdSetName witness) ↔
      Forcing.IsPredenseBelow q (witness ⟨γ, hγ⟩) := by
  rw [bvMem_checkZF_bvOrdSetName_of_lt witness hγ,
    Forcing.isPredenseBelow_iff_toRegularOpen_le_biSup]

end BVOrdSetName

/-! ### 5. Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: the trivial 1-element poset `({∅}, {pair ∅ ∅})` is a forcing preorder. -/
theorem isZFPreorder_trivial : IsZFPreorder ({∅} : ZFSet.{u}) {pair ∅ ∅} :=
  isZFForcingPoset_trivial.isZFPreorder

/-- Positive witness: the trivial 1-element poset `({∅}, {pair ∅ ∅})` is strongly proper. -/
theorem isZFStrongProper_trivial : IsZFStrongProper ({∅} : ZFSet.{u}) {pair ∅ ∅} := by
  intro lam wo hlam
  obtain ⟨𝒞, h𝒞_club, h𝒞⟩ := exists_club_countable_isWOElemSubmodelIn_mem₂ hlam.1.pos wo
    hlam.mem_hereditarilyLt (hlam.prod_mem_hereditarilyLt isZFPreorder_trivial.1)
  refine ⟨𝒞, h𝒞_club, fun Z hZ ↦ ?_⟩
  obtain ⟨_, hN_wo, hpN, hleN, _⟩ := h𝒞 Z hZ
  have h0N : (∅ : ZFSet.{u}) ∈ ZFSet.range fun x : Z ↦ x.val.val :=
    hN_wo.isElemSubmodelIn.empty_mem hlam.1.pos
  refine ⟨hN_wo, hpN, hleN, fun p hp _ ↦ ?_⟩
  rw [mem_singleton.mp hp]
  refine ⟨∅, mem_singleton.mpr rfl, mem_singleton.mpr rfl, fun D hD ↦ ?_⟩
  obtain ⟨d, hdD, hdp⟩ := hD.2.1 ∅ (mem_inter.mpr ⟨mem_singleton.mpr rfl, h0N⟩)
  have hd0 : d = ∅ := mem_singleton.mp (mem_inter.mp (hD.1 hdD)).1
  intro r hr hr0
  rw [mem_singleton.mp hr]
  exact ⟨d, hdD, mem_singleton.mpr hd0, ∅, mem_singleton.mpr rfl, mem_singleton.mpr rfl,
    hd0 ▸ mem_singleton.mpr rfl⟩

/-- Positive witness: the trivial 1-element poset `({∅}, {pair ∅ ∅})` is proper. -/
theorem isZFProper_trivial : IsZFProper ({∅} : ZFSet.{u}) {pair ∅ ∅} :=
  isZFStrongProper_trivial.isZFProper

/-- The 2-element discrete forcing domain `{∅, {∅}}`. -/
noncomputable def discreteTwoPoset : ZFSet.{u} :=
  ({∅, {(∅ : ZFSet.{u})}} : ZFSet.{u})

/-- The diagonal ordering `{⟨∅, ∅⟩, ⟨{∅}, {∅}⟩}` on `discreteTwoPoset`. -/
noncomputable def discreteTwoLe : ZFSet.{u} :=
  ({pair ∅ ∅, pair {(∅ : ZFSet.{u})} {∅}} : ZFSet.{u})

private lemma singleton_empty_ne_empty : ({(∅ : ZFSet.{u})} : ZFSet.{u}) ≠ ∅ := by
  intro h
  have hmem : (∅ : ZFSet.{u}) ∈ ({(∅ : ZFSet.{u})} : ZFSet.{u}) := mem_singleton.mpr rfl
  rw [h] at hmem
  exact notMem_empty ∅ hmem

/-- Positive witness: `(discreteTwoPoset, discreteTwoLe)` is a top-free forcing preorder. -/
theorem isZFPreorder_discreteTwo :
    IsZFPreorder (discreteTwoPoset.{u}) (discreteTwoLe.{u}) := by
  refine ⟨fun w hw ↦ ?_, fun p hp ↦ ?_, fun p _ q _ r _ hpq hqr ↦ ?_⟩
  · rcases mem_insert_iff.mp hw with rfl | hw
    · exact pair_mem_prod.mpr ⟨mem_insert_iff.mpr (.inl rfl), mem_insert_iff.mpr (.inl rfl)⟩
    · rw [mem_singleton.mp hw]
      exact pair_mem_prod.mpr
        ⟨mem_insert_iff.mpr (.inr (mem_singleton.mpr rfl)),
          mem_insert_iff.mpr (.inr (mem_singleton.mpr rfl))⟩
  · rcases mem_insert_iff.mp hp with rfl | hp
    · exact mem_insert_iff.mpr (.inl rfl)
    · rw [mem_singleton.mp hp]
      exact mem_insert_iff.mpr (.inr (mem_singleton.mpr rfl))
  · rcases mem_insert_iff.mp hpq with hpq | hpq
    · obtain ⟨rfl, rfl⟩ := pair_injective hpq
      rcases mem_insert_iff.mp hqr with hqr | hqr
      · exact mem_insert_iff.mpr (.inl hqr)
      · obtain ⟨h01, _⟩ := pair_injective (mem_singleton.mp hqr)
        exact absurd h01 singleton_empty_ne_empty.symm
    · obtain ⟨rfl, rfl⟩ := pair_injective (mem_singleton.mp hpq)
      rcases mem_insert_iff.mp hqr with hqr | hqr
      · obtain ⟨h10, _⟩ := pair_injective hqr
        exact absurd h10 singleton_empty_ne_empty
      · exact mem_insert_iff.mpr (.inr hqr)

/-- Positive witness: `(discreteTwoPoset, discreteTwoLe)` is strongly proper (and hence proper). -/
theorem isZFStrongProper_discreteTwo :
    IsZFStrongProper (discreteTwoPoset.{u}) (discreteTwoLe.{u}) := by
  intro lam wo hlam
  obtain ⟨𝒞, h𝒞_club, h𝒞⟩ := exists_club_countable_isWOElemSubmodelIn_mem₂ hlam.1.pos wo
    hlam.mem_hereditarilyLt (hlam.prod_mem_hereditarilyLt isZFPreorder_discreteTwo.1)
  refine ⟨𝒞, h𝒞_club, fun Z hZ ↦ ?_⟩
  obtain ⟨_, hN_wo, hpN, hleN, _⟩ := h𝒞 Z hZ
  refine ⟨hN_wo, hpN, hleN, fun p hpP hp_in_N ↦ ?_⟩
  refine ⟨p, isZFPreorder_discreteTwo.2.1 p hpP, hpP, fun D hD ↦ ?_⟩
  obtain ⟨d, hdD, hdp⟩ := hD.2.1 p (mem_inter.mpr ⟨hpP, hp_in_N⟩)
  have hdp_le : pair d p ∈ discreteTwoLe.{u} := (mem_inter.mp hdp).1
  have hdp_eq : d = p := by
    rcases mem_insert_iff.mp hdp_le with h | h
    · obtain ⟨rfl, rfl⟩ := pair_injective h; rfl
    · obtain ⟨rfl, rfl⟩ := pair_injective (mem_singleton.mp h); rfl
  intro r hrP hrp
  have hrp_eq : r = p := by
    rcases mem_insert_iff.mp hrp with h | h
    · obtain ⟨rfl, rfl⟩ := pair_injective h; rfl
    · obtain ⟨rfl, rfl⟩ := pair_injective (mem_singleton.mp h); rfl
  exact ⟨d, hdD, hdp_eq ▸ hpP, p, hpP, hrp_eq ▸ isZFPreorder_discreteTwo.2.1 p hpP,
    hdp_eq ▸ isZFPreorder_discreteTwo.2.1 p hpP⟩

/-- Positive witness: `(discreteTwoPoset, discreteTwoLe)` is proper. -/
theorem isZFProper_discreteTwo :
    IsZFProper (discreteTwoPoset.{u}) (discreteTwoLe.{u}) :=
  isZFStrongProper_discreteTwo.isZFProper

/-- Negative top-element witness: the top-free 2-element discrete preorder
`(discreteTwoPoset, discreteTwoLe)` fails `ZFSet.IsZFForcingPoset` for every candidate top element
`one : ZFSet.{u}`. -/
theorem not_isZFForcingPoset_discreteTwo (one : ZFSet.{u}) :
    ¬ IsZFForcingPoset (discreteTwoPoset.{u}) (discreteTwoLe.{u}) one := by
  intro hP
  have h0 := hP.2.2.2.2 ∅ (mem_insert_iff.mpr (.inl rfl))
  have h1 := hP.2.2.2.2 {(∅ : ZFSet.{u})} (mem_insert_iff.mpr (.inr (mem_singleton.mpr rfl)))
  have hone : one = ∅ := by
    rcases mem_insert_iff.mp h0 with h | h
    · exact (pair_injective h).2
    · exact absurd (pair_injective (mem_singleton.mp h)).1 singleton_empty_ne_empty.symm
  rw [hone] at h1
  rcases mem_insert_iff.mp h1 with h | h
  · exact singleton_empty_ne_empty (pair_injective h).1
  · exact singleton_empty_ne_empty.symm (pair_injective (mem_singleton.mp h)).2

/-- Negative preorder witness: `({∅, {∅}}, {pair ∅ ∅})` fails `ZFSet.IsZFPreorder` because
reflexivity fails at `{∅}`. -/
theorem not_isZFPreorder_missing_refl :
    ¬ IsZFPreorder ({∅, {(∅ : ZFSet.{u})}} : ZFSet.{u}) {pair ∅ ∅} := by
  intro hP
  have h := hP.2.1 {(∅ : ZFSet.{u})} (mem_insert_iff.mpr (.inr (mem_singleton.mpr rfl)))
  exact singleton_empty_ne_empty (pair_injective (mem_singleton.mp h)).1

end Witnesses

end ZFSet
