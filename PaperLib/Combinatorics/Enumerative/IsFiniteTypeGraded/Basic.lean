module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Order.Grade
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# Finite-Type Graded Posets, Upper Homogeneous Posets, and Rank/Characteristic Generating Functions

This module develops the foundational theory of finite-type `ℕ`-graded posets, upper homogeneous
(upho) posets, and their rank and characteristic generating functions directly on Mathlib's
canonical `GradeOrder ℕ`, `IncidenceAlgebra`, `Polynomial`, and `PowerSeries` carriers:

- **Rank levels and finite-type gradings**: rank levels `Order.rankLevel`, finite-type `ℕ`-graded
  preorders `Order.IsFiniteTypeGraded`, finite level finsets `Order.rankLevelFinset`, finiteness of
  closed intervals and principal order ideals, noncomputable `LocallyFiniteOrder` and
  `LocallyFiniteOrderBot` constructors, and characterization of the rank-`0` level `{⊥}` for
  `GradeMinOrder ℕ` partial orders with `OrderBot`.
- **Upper homogeneous (upho) posets and grade shifts**: upper homogeneity `Order.IsUpho` (every
  principal order filter `Set.Ici p` is order-isomorphic to `P`), existence and uniqueness of a
  minimum element in nonempty upho partial orders, infinitude of nontrivial upho partial orders,
  grade-difference invariance along order isomorphisms (`Order.grade_map_add_eq`,
  `Order.grade_map_eq`), the inherited grading `Order.gradeOrderIci` on `Set.Ici p`, and
  principal-filter level bijection and sum identities.
- **Generating functions and characteristic polynomials**: the rank generating function
  `Order.rankGenFun`, characteristic generating function `Order.charGenFun`, and finite graded
  characteristic polynomial `Order.gradedCharPoly`, together with coefficient formulas, constant
  terms, unit criteria in `R⟦X⟧`, ring-homomorphism functoriality, and order-isomorphism
  invariance.
- **Concrete witnesses**: level cardinality of `ℕ` and non-upho separation on `Bool`.

## Main declarations

- `Order.rankLevel`, `Order.IsFiniteTypeGraded`, `Order.rankLevelFinset`,
  `Order.finite_Icc_of_isFiniteTypeGraded`, `Order.finite_Iic_of_isFiniteTypeGraded`,
  `Order.locallyFiniteOrderOfFiniteTypeGraded`, `Order.locallyFiniteOrderBotOfFiniteTypeGraded`,
  `Order.rankLevel_zero_eq_singleton_bot`, `Order.rankLevelFinset_zero_eq_singleton_bot`.
- `Order.IsUpho`, `Order.IsUpho.exists_orderIso_Ici`, `Order.IsUpho.exists_isBot`,
  `Order.IsUpho.existsUnique_isBot`, `Order.IsUpho.infinite`, `Order.grade_map_add_eq`,
  `Order.grade_map_eq`, `Order.gradeOrderIci`, `Order.gradeOrderIci_grade`,
  `Order.IsUpho.grade_orderIso_Ici`, `Order.IsUpho.grade_orderIso_Ici_symm`,
  `Order.IsUpho.sum_filter_le_rankLevelFinset_eq`,
  `Order.IsUpho.card_filter_le_rankLevelFinset_eq`.
- `Order.rankGenFun`, `Order.coeff_rankGenFun`, `Order.constantCoeff_rankGenFun_eq_one`,
  `Order.isUnit_rankGenFun`, `Order.map_rankGenFun`.
- `Order.charGenFun`, `Order.coeff_charGenFun`, `Order.constantCoeff_charGenFun_eq_one`,
  `Order.isUnit_charGenFun`, `Order.map_charGenFun`.
- `Order.gradedCharPoly`, `Order.coeff_gradedCharPoly`,
  `Order.toPowerSeries_gradedCharPoly_eq_charGenFun`.
- `Order.rankGenFun_eq_of_orderIso`, `Order.charGenFun_eq_of_orderIso`,
  `Order.gradedCharPoly_eq_of_orderIso`, `Order.card_rankLevelFinset_nat`, `Order.not_isUpho_bool`.

## References

* Sam Hopkins, *A note on M\"{o}bius functions of upho posets*, arXiv:2202.12103 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace Order

open Finset PowerSeries

/-! ### 1. Rank levels and finite-type `ℕ`-graded posets -/

section RankLevel

/-- The `i`-th rank level `{p : P | grade ℕ p = i}` of an `ℕ`-graded preorder `P`. -/
@[expose]
def rankLevel (P : Type*) [Preorder P] [GradeOrder ℕ P] (i : ℕ) : Set P :=
  {p : P | grade ℕ p = i}

/-- An `ℕ`-graded preorder `P` has *finite type* if every rank level `{p : P | grade ℕ p = i}`
is finite. -/
class IsFiniteTypeGraded (P : Type*) [Preorder P] [GradeOrder ℕ P] : Prop where
  /-- Every rank level of `P` is finite. -/
  finite_rankLevel : ∀ i : ℕ, (rankLevel P i).Finite

/-- The `i`-th rank level of a finite-type `ℕ`-graded preorder `P`, bundled as a `Finset P`. -/
noncomputable def rankLevelFinset (P : Type*) [Preorder P] [GradeOrder ℕ P]
    [IsFiniteTypeGraded P] (i : ℕ) : Finset P :=
  (IsFiniteTypeGraded.finite_rankLevel (P := P) i).toFinset

variable {P : Type*} [Preorder P] [GradeOrder ℕ P]

/-- Definitional unfolding of `rankLevel`. -/
theorem rankLevel_def (i : ℕ) : rankLevel P i = {p : P | grade ℕ p = i} := by rfl

/-- Membership characterization for `rankLevel`. -/
@[simp, grind =]
theorem mem_rankLevel {i : ℕ} {p : P} : p ∈ rankLevel P i ↔ grade ℕ p = i := by rfl

/-- Characterization of `IsFiniteTypeGraded` by finiteness of all rank levels. -/
theorem isFiniteTypeGraded_iff :
    IsFiniteTypeGraded P ↔ ∀ i : ℕ, (rankLevel P i).Finite :=
  ⟨fun h ↦ h.finite_rankLevel, fun h ↦ ⟨h⟩⟩

/-- Every finite `ℕ`-graded preorder has finite type. -/
instance instIsFiniteTypeGradedOfFinite [Finite P] : IsFiniteTypeGraded P :=
  ⟨fun i ↦ Set.toFinite (rankLevel P i)⟩

/-- `ℕ` under its standard grading `grade ℕ n = n` has finite type. -/
instance instIsFiniteTypeGradedNat : IsFiniteTypeGraded ℕ :=
  ⟨fun i ↦ by
    have hEq : rankLevel ℕ i = {i} := by
      ext n
      simp
    rw [hEq]
    exact Set.finite_singleton i⟩

/-- Definitional unfolding of `rankLevelFinset`. -/
theorem rankLevelFinset_def [IsFiniteTypeGraded P] (i : ℕ) :
    rankLevelFinset P i = (IsFiniteTypeGraded.finite_rankLevel (P := P) i).toFinset := by rfl

/-- Membership characterization for `rankLevelFinset`. -/
@[simp, grind =]
theorem mem_rankLevelFinset [IsFiniteTypeGraded P] {i : ℕ} {p : P} :
    p ∈ rankLevelFinset P i ↔ grade ℕ p = i := by
  rw [rankLevelFinset_def, Set.Finite.mem_toFinset, mem_rankLevel]

/-- Coercion of `rankLevelFinset` to `Set P` recovers `rankLevel`. -/
@[simp]
theorem coe_rankLevelFinset [IsFiniteTypeGraded P] (i : ℕ) :
    (rankLevelFinset P i : Set P) = rankLevel P i := by
  ext p
  simp

end RankLevel

section FiniteIntervals

variable {P : Type*} [PartialOrder P] [GradeOrder ℕ P]

/-- Every closed interval `Set.Icc a b` in a finite-type `ℕ`-graded partial order is finite. -/
theorem finite_Icc_of_isFiniteTypeGraded [IsFiniteTypeGraded P] (a b : P) :
    (Set.Icc a b).Finite := by
  have hsub : Set.Icc a b ⊆ ⋃ i ∈ Finset.Icc (grade ℕ a) (grade ℕ b), rankLevel P i := by
    intro x hx
    refine Set.mem_biUnion ?_ (mem_rankLevel.mpr rfl)
    exact Finset.mem_Icc.mpr ⟨grade_mono hx.1, grade_mono hx.2⟩
  exact ((Finset.Icc (grade ℕ a) (grade ℕ b)).finite_toSet.biUnion fun i _ ↦
    IsFiniteTypeGraded.finite_rankLevel (P := P) i).subset hsub

/-- Every principal order ideal `Set.Iic b` in a finite-type `ℕ`-graded partial order is finite. -/
theorem finite_Iic_of_isFiniteTypeGraded [IsFiniteTypeGraded P] (b : P) :
    (Set.Iic b).Finite := by
  have hsub : Set.Iic b ⊆ ⋃ i ∈ Finset.Iic (grade ℕ b), rankLevel P i := by
    intro x hx
    refine Set.mem_biUnion ?_ (mem_rankLevel.mpr rfl)
    exact Finset.mem_Iic.mpr (grade_mono hx)
  exact ((Finset.Iic (grade ℕ b)).finite_toSet.biUnion fun i _ ↦
    IsFiniteTypeGraded.finite_rankLevel (P := P) i).subset hsub

/-- Noncomputable `LocallyFiniteOrder` constructor for a finite-type `ℕ`-graded partial order.
Not registered as a global instance to avoid diamonds with existing `LocallyFiniteOrder`
instances. -/
@[expose, instance_reducible]
noncomputable def locallyFiniteOrderOfFiniteTypeGraded [IsFiniteTypeGraded P] :
    LocallyFiniteOrder P :=
  LocallyFiniteOrder.ofFiniteIcc (finite_Icc_of_isFiniteTypeGraded (P := P))

/-- Noncomputable `LocallyFiniteOrderBot` constructor for a finite-type `ℕ`-graded partial order.
Not registered as a global instance to avoid diamonds with existing `LocallyFiniteOrderBot`
instances. -/
@[expose, instance_reducible]
noncomputable def locallyFiniteOrderBotOfFiniteTypeGraded [IsFiniteTypeGraded P] :
    LocallyFiniteOrderBot P :=
  @LocallyFiniteOrderBot.ofIic' P _ (Classical.decRel _)
    (fun b ↦ (finite_Iic_of_isFiniteTypeGraded (P := P) b).toFinset)
    (fun b x ↦ by rw [Set.Finite.mem_toFinset, Set.mem_Iic])

end FiniteIntervals

section RankLevelZero

variable {P : Type*} [PartialOrder P] [OrderBot P] [GradeMinOrder ℕ P]

/-- In an `ℕ`-graded partial order with minimum `⊥` and `GradeMinOrder`, the rank-`0` level is the
singleton `{⊥}`. -/
@[simp]
theorem rankLevel_zero_eq_singleton_bot : rankLevel P 0 = {⊥} := by
  ext p
  simp only [mem_rankLevel, Set.mem_singleton_iff]
  constructor
  · intro hp
    by_contra hne
    have hlt : (⊥ : P) < p := bot_lt_iff_ne_bot.mpr hne
    have hgr : grade ℕ (⊥ : P) < grade ℕ p := grade_strictMono hlt
    rw [grade_bot, bot_eq_zero, hp] at hgr
    exact Nat.not_lt_zero 0 hgr
  · rintro rfl
    rw [grade_bot, bot_eq_zero]

/-- In a finite-type `ℕ`-graded partial order with minimum `⊥` and `GradeMinOrder`, the rank-`0`
level finset is `{⊥}`. -/
@[simp]
theorem rankLevelFinset_zero_eq_singleton_bot [IsFiniteTypeGraded P] :
    rankLevelFinset P 0 = {⊥} := by
  ext p
  rw [mem_rankLevelFinset, Finset.mem_singleton, ← mem_rankLevel, rankLevel_zero_eq_singleton_bot,
    Set.mem_singleton_iff]

end RankLevelZero

/-! ### 2. Upper homogeneous (upho) posets and grade shifts -/

section Upho

/-- A preorder `P` is *upper homogeneous* (*upho*) if every principal order filter `Set.Ici p`
is order-isomorphic to `P`. -/
class IsUpho (P : Type*) [Preorder P] : Prop where
  /-- Every principal order filter `Set.Ici p` is order-isomorphic to `P`. -/
  nonempty_orderIso_Ici : ∀ p : P, Nonempty (Set.Ici p ≃o P)

/-- Characterization of `IsUpho` by existence of order isomorphisms `Set.Ici p ≃o P`. -/
theorem isUpho_iff {P : Type*} [Preorder P] :
    IsUpho P ↔ ∀ p : P, Nonempty (Set.Ici p ≃o P) :=
  ⟨fun h ↦ h.nonempty_orderIso_Ici, fun h ↦ ⟨h⟩⟩

/-- Extract an order isomorphism `Set.Ici p ≃o P` from `IsUpho P`. -/
theorem IsUpho.exists_orderIso_Ici {P : Type*} [Preorder P] [IsUpho P] (p : P) :
    Nonempty (Set.Ici p ≃o P) :=
  IsUpho.nonempty_orderIso_Ici (P := P) p

/-- Every nonempty upho partial order has a minimum element. -/
theorem IsUpho.exists_isBot {P : Type*} [PartialOrder P] [Nonempty P] [IsUpho P] :
    ∃ b : P, IsBot b := by
  obtain ⟨p⟩ := ‹Nonempty P›
  obtain ⟨e⟩ := IsUpho.nonempty_orderIso_Ici (P := P) p
  refine ⟨e ⟨p, le_rfl⟩, fun y ↦ ?_⟩
  have hle : (⟨p, le_rfl⟩ : Set.Ici p) ≤ e.symm y := (e.symm y).property
  simpa using e.monotone hle

/-- Every nonempty upho partial order has a unique minimum element. -/
theorem IsUpho.existsUnique_isBot {P : Type*} [PartialOrder P] [Nonempty P] [IsUpho P] :
    ∃! b : P, IsBot b := by
  obtain ⟨b, hb⟩ := IsUpho.exists_isBot (P := P)
  exact ⟨b, hb, fun b' hb' ↦ le_antisymm (hb' b) (hb b')⟩

/-- Every upho partial order with more than one element is infinite. -/
theorem IsUpho.infinite {P : Type*} [PartialOrder P] [Nontrivial P] [IsUpho P] :
    Infinite P := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  classical
  let _ : Fintype P := Fintype.ofFinite P
  obtain ⟨b, hb⟩ := IsUpho.exists_isBot (P := P)
  obtain ⟨p, hp⟩ := exists_ne b
  obtain ⟨e⟩ := IsUpho.nonempty_orderIso_Ici (P := P) p
  have hcard : Fintype.card (Set.Ici p) = Fintype.card P := Fintype.card_congr e.toEquiv
  have hlt : Fintype.card (Set.Ici p) < Fintype.card P := by
    have hss : (Finset.univ.filter fun x : P ↦ p ≤ x) ⊂ Finset.univ := by
      refine Finset.ssubset_univ_iff.mpr fun hEq ↦ hp ?_
      have hbmem : b ∈ Finset.univ.filter (fun x : P ↦ p ≤ x) := by
        rw [hEq]
        exact Finset.mem_univ b
      exact le_antisymm (Finset.mem_filter.mp hbmem).2 (hb p)
    have hcard_eq : Fintype.card (Set.Ici p) = (Finset.univ.filter fun x : P ↦ p ≤ x).card := by
      simp [Set.mem_Ici, Fintype.card_subtype]
    rw [hcard_eq]
    exact Finset.card_lt_card hss
  exact (ne_of_lt hlt) hcard

/-- `ℕ` is upper homogeneous via `q ↦ q - p` on `Set.Ici p`. -/
instance instIsUphoNat : IsUpho ℕ where
  nonempty_orderIso_Ici p :=
    ⟨{ toFun := fun q ↦ q.val - p
       invFun := fun k ↦ ⟨p + k, Nat.le_add_right p k⟩
       left_inv := fun q ↦ Subtype.ext (Nat.add_sub_of_le q.property)
       right_inv := fun k ↦ Nat.add_sub_cancel_left p k
       map_rel_iff' := fun {q₁ q₂} ↦ by
         have h₁ : p ≤ q₁.val := q₁.property
         have h₂ : p ≤ q₂.val := q₂.property
         change q₁.val - p ≤ q₂.val - p ↔ q₁.val ≤ q₂.val
         omega }⟩

end Upho

section GradeIso

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- Every order isomorphism `e : P ≃o Q` between `ℕ`-graded partial orders preserves grade
differences on comparable pairs: `grade ℕ (e y) + grade ℕ x = grade ℕ (e x) + grade ℕ y` whenever
`x ≤ y`. -/
theorem grade_map_add_eq [GradeOrder ℕ P] [GradeOrder ℕ Q] (e : P ≃o Q)
    {x y : P} (hxy : x ≤ y) :
    grade ℕ (e y) + grade ℕ x = grade ℕ (e x) + grade ℕ y := by
  induction hn : grade ℕ y - grade ℕ x using Nat.strong_induction_on generalizing x y with
  | ind n ih =>
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · omega
    · by_cases hcov : x ⋖ y
      · have hP : grade ℕ x + 1 = grade ℕ y := Nat.covBy_iff_add_one_eq.mp (hcov.grade ℕ)
        have hcovQ : e x ⋖ e y := by
          refine ⟨e.strictMono hcov.lt, fun z hxz hzy ↦ hcov.2 (c := e.symm z) ?_ ?_⟩
          · simpa using e.symm.strictMono hxz
          · simpa using e.symm.strictMono hzy
        have hQ : grade ℕ (e x) + 1 = grade ℕ (e y) :=
          Nat.covBy_iff_add_one_eq.mp (hcovQ.grade ℕ)
        omega
      · obtain ⟨z, hxz, hzy⟩ := exists_lt_lt_of_not_covBy hlt hcov
        have hgx : grade ℕ x < grade ℕ z := grade_strictMono hxz
        have hgz : grade ℕ z < grade ℕ y := grade_strictMono hzy
        have h1 : grade ℕ (e z) + grade ℕ x = grade ℕ (e x) + grade ℕ z :=
          ih (grade ℕ z - grade ℕ x) (by omega) hxz.le rfl
        have h2 : grade ℕ (e y) + grade ℕ z = grade ℕ (e z) + grade ℕ y :=
          ih (grade ℕ y - grade ℕ z) (by omega) hzy.le rfl
        omega

/-- Every order isomorphism `e : P ≃o Q` between `ℕ`-graded partial orders with minimum elements
and `GradeMinOrder` preserves grades identically. -/
theorem grade_map_eq [OrderBot P] [OrderBot Q] [GradeMinOrder ℕ P] [GradeMinOrder ℕ Q]
    (e : P ≃o Q) (x : P) :
    grade ℕ (e x) = grade ℕ x := by
  have h := grade_map_add_eq e (bot_le : (⊥ : P) ≤ x)
  rw [OrderIso.map_bot, grade_bot, grade_bot, bot_eq_zero] at h
  omega

end GradeIso

section GradeShift

variable {P : Type*} [PartialOrder P]

/-- The inherited `ℕ`-grading on a principal order filter `Set.Ici p` of an `ℕ`-graded partial
order `P`, given by the ambient grade `q ↦ grade ℕ (q : P)`. -/
@[expose, instance_reducible]
def gradeOrderIci [GradeOrder ℕ P] (p : P) : GradeOrder ℕ (Set.Ici p) where
  grade q := grade ℕ (q : P)
  grade_strictMono _ _ h := grade_strictMono h
  covBy_grade a b h := by
    have hcov : (a : P) ⋖ (b : P) := by
      refine ⟨h.lt, fun c hac hcb ↦ ?_⟩
      exact h.2 (c := ⟨c, a.property.trans hac.le⟩) hac hcb
    exact hcov.grade ℕ

/-- The `ℕ`-grade on `Set.Ici p` defined by `gradeOrderIci` equals the ambient grade in `P`. -/
theorem gradeOrderIci_grade [GradeOrder ℕ P] (p : P) (q : Set.Ici p) :
    @grade ℕ (Set.Ici p) _ _ (gradeOrderIci p) q = grade ℕ (q : P) := rfl

/-- Along any order isomorphism `e : Set.Ici p ≃o P` in a `GradeMinOrder ℕ P`, the ambient grade
of `q ∈ Set.Ici p` shifts by `grade ℕ p`: `grade ℕ (q : P) = grade ℕ p + grade ℕ (e q)`. -/
theorem IsUpho.grade_orderIso_Ici [GradeMinOrder ℕ P] {p : P} (e : Set.Ici p ≃o P)
    (q : Set.Ici p) :
    grade ℕ (q : P) = grade ℕ p + grade ℕ (e q) := by
  let _ : GradeOrder ℕ (Set.Ici p) := gradeOrderIci p
  have hmin : IsMin (e ⟨p, le_rfl⟩) := by
    intro y _
    have hle : (⟨p, le_rfl⟩ : Set.Ici p) ≤ e.symm y := (e.symm y).property
    simpa using e.monotone hle
  have h0 : grade ℕ (e ⟨p, le_rfl⟩) = 0 := by
    simpa [bot_eq_zero] using (hmin.grade ℕ).eq_bot
  have hshift := grade_map_add_eq e (x := (⟨p, le_rfl⟩ : Set.Ici p)) (y := q) q.property
  rw [gradeOrderIci_grade, gradeOrderIci_grade, h0, zero_add] at hshift
  dsimp only at hshift
  omega

/-- Inverse form of the upho grade shift: for `e : Set.Ici p ≃o P`,
`grade ℕ (e.symm y : P) = grade ℕ p + grade ℕ y`. -/
theorem IsUpho.grade_orderIso_Ici_symm [GradeMinOrder ℕ P] {p : P} (e : Set.Ici p ≃o P) (y : P) :
    grade ℕ (e.symm y : P) = grade ℕ p + grade ℕ y := by
  simpa using IsUpho.grade_orderIso_Ici e (e.symm y)

/-- In a finite-type `ℕ`-graded partial order with `GradeMinOrder`, any order isomorphism
`e : Set.Ici p ≃o P` induces a sum identity between elements above `p` at grade `grade ℕ p + k`
and all elements of grade `k`. -/
theorem IsUpho.sum_filter_le_rankLevelFinset_eq {M : Type*} [AddCommMonoid M]
    [DecidableLE P] [GradeMinOrder ℕ P] [IsFiniteTypeGraded P] {p : P} (e : Set.Ici p ≃o P) (k : ℕ)
    (f : P → M) :
    ∑ q ∈ (rankLevelFinset P (grade ℕ p + k)).filter (p ≤ ·), f q =
      ∑ y ∈ rankLevelFinset P k, f (e.symm y : P) := by
  refine Finset.sum_bij (fun q hq ↦ e ⟨q, (Finset.mem_filter.mp hq).2⟩) ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨hq_gr, hqp⟩ := Finset.mem_filter.mp hq
    rw [mem_rankLevelFinset] at hq_gr ⊢
    have hshift := IsUpho.grade_orderIso_Ici e ⟨q, hqp⟩
    dsimp only at hshift
    omega
  · intro q₁ _ q₂ _ hEq
    exact congrArg Subtype.val (e.injective hEq)
  · intro y hy
    have hpy : p ≤ (e.symm y : P) := Set.mem_Ici.mp (e.symm y).property
    refine ⟨(e.symm y : P), Finset.mem_filter.mpr ⟨?_, hpy⟩, ?_⟩
    · rw [mem_rankLevelFinset, IsUpho.grade_orderIso_Ici_symm, mem_rankLevelFinset.mp hy]
    · exact e.apply_symm_apply y
  · intro q hq
    have hqp : p ≤ q := (Finset.mem_filter.mp hq).2
    have hsymm : e.symm (e ⟨q, hqp⟩) = ⟨q, hqp⟩ := e.symm_apply_apply ⟨q, hqp⟩
    rw [hsymm]

/-- In a finite-type `ℕ`-graded upho partial order with `GradeMinOrder`, the number of elements
above `p` of grade `grade ℕ p + k` equals the cardinality of the `k`-th rank level. -/
theorem IsUpho.card_filter_le_rankLevelFinset_eq [DecidableLE P] [GradeMinOrder ℕ P]
    [IsFiniteTypeGraded P] [IsUpho P] (p : P) (k : ℕ) :
    ((rankLevelFinset P (grade ℕ p + k)).filter (p ≤ ·)).card = (rankLevelFinset P k).card := by
  obtain ⟨e⟩ := IsUpho.nonempty_orderIso_Ici (P := P) p
  have h := IsUpho.sum_filter_le_rankLevelFinset_eq e k (fun _ ↦ (1 : ℕ))
  simpa using h

end GradeShift

/-! ### 3. Rank generating function, characteristic generating function, and polynomial -/

section RankGenFun

variable {R S P : Type*}

/-- The rank generating function $F_P(x) = \sum_{i \ge 0} \#P_i \, x^i \in R⟦X⟧$ of a finite-type
`ℕ`-graded preorder `P`. -/
noncomputable def rankGenFun (R : Type*) [Semiring R] (P : Type*) [Preorder P] [GradeOrder ℕ P]
    [IsFiniteTypeGraded P] : R⟦X⟧ :=
  PowerSeries.mk fun i ↦ ((rankLevelFinset P i).card : R)

/-- Definitional unfolding of `rankGenFun`. -/
theorem rankGenFun_def [Semiring R] [Preorder P] [GradeOrder ℕ P] [IsFiniteTypeGraded P] :
    rankGenFun R P = PowerSeries.mk fun i ↦ ((rankLevelFinset P i).card : R) := by rfl

/-- Coefficient evaluation of `rankGenFun`. -/
@[simp, grind =]
theorem coeff_rankGenFun [Semiring R] [Preorder P] [GradeOrder ℕ P] [IsFiniteTypeGraded P]
    (i : ℕ) :
    PowerSeries.coeff i (rankGenFun R P) = ((rankLevelFinset P i).card : R) := by
  rw [rankGenFun_def, PowerSeries.coeff_mk]

/-- Constant coefficient of `rankGenFun`. -/
@[simp]
theorem constantCoeff_rankGenFun [Semiring R] [Preorder P] [GradeOrder ℕ P]
    [IsFiniteTypeGraded P] :
    PowerSeries.constantCoeff (rankGenFun R P) = ((rankLevelFinset P 0).card : R) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_rankGenFun]

/-- For a finite-type `ℕ`-graded partial order with minimum `⊥` and `GradeMinOrder`, the constant
term of `rankGenFun R P` is `1`. -/
theorem constantCoeff_rankGenFun_eq_one [Semiring R] [PartialOrder P] [OrderBot P]
    [GradeMinOrder ℕ P] [IsFiniteTypeGraded P] :
    PowerSeries.constantCoeff (rankGenFun R P) = 1 := by
  rw [constantCoeff_rankGenFun, rankLevelFinset_zero_eq_singleton_bot, Finset.card_singleton,
    Nat.cast_one]

/-- Over a ring `R`, the rank generating function of a finite-type `ℕ`-graded partial order with
minimum `⊥` and `GradeMinOrder` is a unit in `R⟦X⟧`. -/
theorem isUnit_rankGenFun [Ring R] [PartialOrder P] [OrderBot P] [GradeMinOrder ℕ P]
    [IsFiniteTypeGraded P] :
    IsUnit (rankGenFun R P) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_rankGenFun_eq_one]
  exact isUnit_one

/-- Ring-homomorphism functoriality of `rankGenFun`. -/
@[simp]
theorem map_rankGenFun [Semiring R] [Semiring S] [Preorder P] [GradeOrder ℕ P]
    [IsFiniteTypeGraded P] (f : R →+* S) :
    PowerSeries.map f (rankGenFun R P) = rankGenFun S P := by
  ext i
  rw [PowerSeries.coeff_map, coeff_rankGenFun, coeff_rankGenFun, map_natCast]

end RankGenFun

section CharGenFun

variable {R S P : Type*}

/-- The characteristic generating function
$\chi_P(x) = \sum_{i \ge 0} \bigl(\sum_{p \in P_i} \mu(\hat{0}, p)\bigr) x^i \in R⟦X⟧$
of a locally finite, finite-type `ℕ`-graded partial order `P` with minimum element `⊥`. -/
noncomputable def charGenFun (R : Type*) [Ring R] (P : Type*) [PartialOrder P] [OrderBot P]
    [LocallyFiniteOrder P] [GradeOrder ℕ P] [IsFiniteTypeGraded P] : R⟦X⟧ := by
  classical
  exact PowerSeries.mk fun i ↦ ∑ p ∈ rankLevelFinset P i, IncidenceAlgebra.mu R (⊥ : P) p

/-- Definitional unfolding of `charGenFun`. -/
theorem charGenFun_def [Ring R] [PartialOrder P] [OrderBot P] [LocallyFiniteOrder P]
    [GradeOrder ℕ P] [IsFiniteTypeGraded P] :
    charGenFun R P =
      PowerSeries.mk fun i ↦
        ∑ p ∈ rankLevelFinset P i,
          @IncidenceAlgebra.mu R P _ _ _ _ (Classical.decEq P) (⊥ : P) p := by
  rfl

/-- Coefficient evaluation of `charGenFun R P` for any `[DecidableEq P]` instance. -/
@[simp, grind =]
theorem coeff_charGenFun [Ring R] [PartialOrder P] [OrderBot P] [LocallyFiniteOrder P]
    [DecidableEq P] [GradeOrder ℕ P] [IsFiniteTypeGraded P] (i : ℕ) :
    PowerSeries.coeff i (charGenFun R P) =
      ∑ p ∈ rankLevelFinset P i, IncidenceAlgebra.mu R (⊥ : P) p := by
  rw [charGenFun_def, PowerSeries.coeff_mk]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hdec : Classical.decEq P = ‹DecidableEq P› := Subsingleton.elim _ _
  rw [hdec]

/-- For a locally finite, finite-type `ℕ`-graded partial order with minimum `⊥` and `GradeMinOrder`,
the constant term of `charGenFun R P` is `1`. -/
@[simp]
theorem constantCoeff_charGenFun_eq_one [Ring R] [PartialOrder P] [OrderBot P]
    [LocallyFiniteOrder P] [GradeMinOrder ℕ P] [IsFiniteTypeGraded P] :
    PowerSeries.constantCoeff (charGenFun R P) = 1 := by
  classical
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_charGenFun,
    rankLevelFinset_zero_eq_singleton_bot, Finset.sum_singleton, IncidenceAlgebra.mu_self]

/-- The characteristic generating function of a locally finite, finite-type `ℕ`-graded partial
order with minimum `⊥` and `GradeMinOrder` is a unit in `R⟦X⟧`. -/
theorem isUnit_charGenFun [Ring R] [PartialOrder P] [OrderBot P] [LocallyFiniteOrder P]
    [GradeMinOrder ℕ P] [IsFiniteTypeGraded P] :
    IsUnit (charGenFun R P) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_charGenFun_eq_one]
  exact isUnit_one

/-- Ring-homomorphism functoriality of `charGenFun`. -/
@[simp]
theorem map_charGenFun [Ring R] [Ring S] [PartialOrder P] [OrderBot P] [LocallyFiniteOrder P]
    [GradeOrder ℕ P] [IsFiniteTypeGraded P] (f : R →+* S) :
    PowerSeries.map f (charGenFun R P) = charGenFun S P := by
  classical
  ext i
  rw [PowerSeries.coeff_map, coeff_charGenFun, coeff_charGenFun, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  exact IncidenceAlgebra.map_mu f (map_one f) (⊥ : P) p

end CharGenFun

section GradedCharPoly

variable {R P : Type*}

/-- The characteristic polynomial $\chi_P(x) = \sum_{p \in P} \mu(\hat{0}, p) x^{\rho(p)} \in R[X]$
of a finite locally finite `ℕ`-graded partial order `P` with minimum element `⊥`. -/
noncomputable def gradedCharPoly (R : Type*) [Ring R] (P : Type*) [PartialOrder P] [OrderBot P]
    [LocallyFiniteOrder P] [Fintype P] [GradeOrder ℕ P] : Polynomial R := by
  classical
  exact ∑ p : P, Polynomial.C (IncidenceAlgebra.mu R (⊥ : P) p) * Polynomial.X ^ (grade ℕ p)

/-- Definitional unfolding of `gradedCharPoly`. -/
theorem gradedCharPoly_def [Ring R] [PartialOrder P] [OrderBot P] [LocallyFiniteOrder P]
    [Fintype P] [GradeOrder ℕ P] :
    gradedCharPoly R P =
      ∑ p : P,
        Polynomial.C (@IncidenceAlgebra.mu R P _ _ _ _ (Classical.decEq P) (⊥ : P) p) *
          Polynomial.X ^ (grade ℕ p) := by
  rfl

/-- Coefficient evaluation of `gradedCharPoly R P`. -/
@[simp, grind =]
theorem coeff_gradedCharPoly [Ring R] [PartialOrder P] [OrderBot P] [LocallyFiniteOrder P]
    [Fintype P] [DecidableEq P] [GradeOrder ℕ P] (i : ℕ) :
    (gradedCharPoly R P).coeff i =
      ∑ p ∈ rankLevelFinset P i, IncidenceAlgebra.mu R (⊥ : P) p := by
  rw [gradedCharPoly_def, Polynomial.finsetSum_coeff]
  have hdec : Classical.decEq P = ‹DecidableEq P› := Subsingleton.elim _ _
  have hterm : ∀ p : P,
      (Polynomial.C (@IncidenceAlgebra.mu R P _ _ _ _ (Classical.decEq P) (⊥ : P) p) *
        Polynomial.X ^ (grade ℕ p)).coeff i =
      if grade ℕ p = i then IncidenceAlgebra.mu R (⊥ : P) p else 0 := by
    intro p
    rw [hdec, Polynomial.coeff_C_mul_X_pow]
    simp only [eq_comm]
  simp_rw [hterm, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext p
  simp

/-- Viewing the characteristic polynomial `gradedCharPoly R P` as a formal power series recovers
`charGenFun R P`. -/
@[simp]
theorem toPowerSeries_gradedCharPoly_eq_charGenFun [Ring R] [PartialOrder P] [OrderBot P]
    [LocallyFiniteOrder P] [Fintype P] [GradeOrder ℕ P] :
    (gradedCharPoly R P : R⟦X⟧) = charGenFun R P := by
  classical
  ext i
  rw [Polynomial.coeff_coe, coeff_gradedCharPoly, coeff_charGenFun]

end GradedCharPoly

section GenFunIso

variable {R P Q : Type*}

/-- Order-isomorphism invariance of `rankGenFun` between `GradeMinOrder ℕ` partial orders
with minimum elements. -/
theorem rankGenFun_eq_of_orderIso [Semiring R] [PartialOrder P] [OrderBot P] [GradeMinOrder ℕ P]
    [IsFiniteTypeGraded P] [PartialOrder Q] [OrderBot Q] [GradeMinOrder ℕ Q]
    [IsFiniteTypeGraded Q] (e : P ≃o Q) :
    rankGenFun R P = rankGenFun R Q := by
  ext i
  rw [coeff_rankGenFun, coeff_rankGenFun]
  congr 1
  refine Finset.card_bij (fun p _ ↦ e p) ?_ ?_ ?_
  · intro p hp
    rw [mem_rankLevelFinset, grade_map_eq, mem_rankLevelFinset.mp hp]
  · intro p₁ _ p₂ _ hEq
    exact e.injective hEq
  · intro q hq
    refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
    rw [mem_rankLevelFinset, grade_map_eq, mem_rankLevelFinset.mp hq]

/-- Order-isomorphism invariance of `charGenFun` between locally finite, finite-type
`GradeMinOrder ℕ` partial orders with minimum elements. -/
theorem charGenFun_eq_of_orderIso [Ring R] [PartialOrder P] [OrderBot P] [LocallyFiniteOrder P]
    [GradeMinOrder ℕ P] [IsFiniteTypeGraded P] [PartialOrder Q] [OrderBot Q]
    [LocallyFiniteOrder Q] [GradeMinOrder ℕ Q] [IsFiniteTypeGraded Q] (e : P ≃o Q) :
    charGenFun R P = charGenFun R Q := by
  classical
  ext i
  rw [coeff_charGenFun, coeff_charGenFun]
  refine Finset.sum_bij (fun p _ ↦ e p) ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_rankLevelFinset, grade_map_eq, mem_rankLevelFinset.mp hp]
  · intro p₁ _ p₂ _ hEq
    exact e.injective hEq
  · intro q hq
    refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
    rw [mem_rankLevelFinset, grade_map_eq, mem_rankLevelFinset.mp hq]
  · intro p _
    rw [← e.map_bot, e.mu_map]

/-- Order-isomorphism invariance of `gradedCharPoly` between finite locally finite
`GradeMinOrder ℕ` partial orders with minimum elements. -/
theorem gradedCharPoly_eq_of_orderIso [Ring R] [PartialOrder P] [OrderBot P] [LocallyFiniteOrder P]
    [Fintype P] [GradeMinOrder ℕ P] [PartialOrder Q] [OrderBot Q] [LocallyFiniteOrder Q]
    [Fintype Q] [GradeMinOrder ℕ Q] (e : P ≃o Q) :
    gradedCharPoly R P = gradedCharPoly R Q := by
  apply Polynomial.coe_injective R
  rw [toPowerSeries_gradedCharPoly_eq_charGenFun, toPowerSeries_gradedCharPoly_eq_charGenFun]
  exact charGenFun_eq_of_orderIso e

end GenFunIso

/-! ### 4. Concrete witnesses and separation -/

section Witnesses

/-- Every rank level of `ℕ` under its standard grading has cardinality `1`. -/
theorem card_rankLevelFinset_nat (i : ℕ) : (rankLevelFinset ℕ i).card = 1 := by
  have hEq : rankLevelFinset ℕ i = {i} := by
    ext n
    simp
  rw [hEq, Finset.card_singleton]

/-- `Bool` is a finite nontrivial partial order and therefore is not upper homogeneous, witnessing
strict separation between `IsFiniteTypeGraded` and `IsUpho`. -/
theorem not_isUpho_bool : ¬ IsUpho Bool := by
  intro h
  have hinf : Infinite Bool := IsUpho.infinite (P := Bool)
  exact not_finite Bool

end Witnesses

end Order
