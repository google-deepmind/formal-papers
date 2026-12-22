module

public import PaperLib.SetTheory.Combinatorics.SquarePrinciple.ParameterizedSquare

import PaperLib.SetTheory.FineStructureDeterminacy.JensenGCH
import PaperLib.SetTheory.FineStructureDeterminacy.JensenSquare
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-!
# Mahlo Cardinals, Relativized Mahlo Cardinals, and Devlin's Square Criterion

This module develops the theory (under standard Lean axioms) of ambient weakly Mahlo and Mahlo
cardinals, relativized inner-model weakly Mahlo and Mahlo cardinals inside classes
`M : ZFClass.{u}`, and Devlin's fine-structural theorem deducing that $\kappa^+$ is Mahlo in
Gödel's constructible universe $L$ whenever Jensen's square principle $\Box_\kappa$ fails:

1. **Regular initial ordinals, weakly Mahlo cardinals, and Mahlo cardinals**:
   `PaperLib.Ordinal.IsRegularInitial`, `PaperLib.Cardinal.IsWeaklyMahlo`, and
   `PaperLib.Cardinal.IsMahlo`, establishing that every weakly Mahlo cardinal is a limit cardinal,
   every Mahlo cardinal is strongly inaccessible and a stationary limit of strongly inaccessible
   cardinals, and refuting `IsWeaklyMahlo` and `IsMahlo` on `0`, finite cardinals, `ℵ₀`, successor
   cardinals `Order.succ μ`, `ℵ₁`, and singular cardinals. (Existence of a weakly Mahlo or Mahlo
   cardinal is a large-cardinal hypothesis strictly stronger in consistency strength than
   $\mathrm{ZFC}$, so no unconditional positive witness for `IsWeaklyMahlo` or `IsMahlo` is
   provable in $\mathrm{ZFC}$, while unconditional positive and negative witnesses are proved for
   `PaperLib.Ordinal.IsRegularInitial`.)
2. **Relativized inner-model weakly Mahlo and Mahlo cardinals
   (`PaperLib.ZFClass.IsInnerModelWeaklyMahlo`, `PaperLib.ZFClass.IsInnerModelMahlo`)**: exact
   bridges to `Set.univ` (`isInnerModelWeaklyMahlo_univ_iff`, `isInnerModelMahlo_univ_iff`),
   downward absoluteness of weakly Mahlo cardinals to inner models
   (`IsInnerModelWeaklyMahlo.of_subset`), automatic upgrade from weakly Mahlo to Mahlo under
   `M.SatisfiesGCH` (`IsInnerModelWeaklyMahlo.isInnerModelMahlo_of_satisfiesGCH`), and equivalence
   in $L$ (`isInnerModelMahlo_constructibleClass_iff_isInnerModelWeaklyMahlo`).
3. **Bounded coherent small clubs and Devlin's theorem**:
   - `PaperLib.Cardinal.exists_coherent_clubs_le`: every ordinal `δ < (Order.succ κ).ord`
     (`ℵ₀ ≤ κ`) carries a coherent system of clubs of order type `≤ κ.ord` on all limit ordinals
     `γ ≤ δ`.
   - `PaperLib.ZFSet.not_isInnerModelWeaklyMahlo_constructibleClass_imp_hasSquare` and its
     contrapositives `PaperLib.ZFSet.isInnerModelWeaklyMahlo_constructibleClass_of_not_hasSquare`,
     `PaperLib.ZFSet.isInnerModelMahlo_constructibleClass_of_not_hasSquare`, and
     `PaperLib.ZFSet.isInnerModelMahlo_constructibleClass_aleph_two_of_not_hasSquare_aleph_one`:
     for every infinite cardinal `κ`, if $\Box_\kappa$ fails in $V$, then $(\kappa^+)^V$ is Mahlo
     in $L$ (in particular, $\neg \Box_{\aleph_1} \implies \omega_2^V$ is Mahlo in $L$).

## Main declarations
* `PaperLib.Ordinal.IsRegularInitial`, `PaperLib.Ordinal.isRegularInitial_ord_iff`,
  `PaperLib.Ordinal.isRegularInitial_omega0`, `PaperLib.Ordinal.isRegularInitial_omega_add_one`,
  `PaperLib.Ordinal.not_isRegularInitial_zero`, `PaperLib.Ordinal.not_isRegularInitial_add_one`.
* `PaperLib.Cardinal.IsWeaklyMahlo`, `PaperLib.Cardinal.IsWeaklyMahlo.isSuccLimit`,
  `PaperLib.Cardinal.not_isWeaklyMahlo_zero`, `PaperLib.Cardinal.not_isWeaklyMahlo_natCast`,
  `PaperLib.Cardinal.not_isWeaklyMahlo_aleph0`, `PaperLib.Cardinal.not_isWeaklyMahlo_succ`,
  `PaperLib.Cardinal.not_isWeaklyMahlo_aleph_one`,
  `PaperLib.Cardinal.not_isWeaklyMahlo_of_isSingular`.
* `PaperLib.Cardinal.IsMahlo`, `PaperLib.Cardinal.IsMahlo.isInaccessible`,
  `PaperLib.Cardinal.IsMahlo.isStationary_isInaccessible`, `PaperLib.Cardinal.not_isMahlo_zero`,
  `PaperLib.Cardinal.not_isMahlo_natCast`, `PaperLib.Cardinal.not_isMahlo_aleph0`,
  `PaperLib.Cardinal.not_isMahlo_succ`, `PaperLib.Cardinal.not_isMahlo_aleph_one`,
  `PaperLib.Cardinal.not_isMahlo_of_isSingular`.
* `PaperLib.ZFClass.isInnerModelRegularCardinal_of_subset`,
  `PaperLib.ZFClass.isInnerModelRegularCardinal_ord_of_isRegular`,
  `PaperLib.ZFClass.IsInnerModelWeaklyMahlo`, `PaperLib.ZFClass.isInnerModelWeaklyMahlo_univ_iff`,
  `PaperLib.ZFClass.IsInnerModelWeaklyMahlo.of_subset`,
  `PaperLib.ZFClass.IsInnerModelWeaklyMahlo.innerModelOrdSucc_lt`,
  `PaperLib.ZFClass.not_isInnerModelWeaklyMahlo_zero`,
  `PaperLib.ZFClass.not_isInnerModelWeaklyMahlo_omega0`,
  `PaperLib.ZFClass.not_isInnerModelWeaklyMahlo_innerModelOrdSucc`,
  `PaperLib.ZFClass.IsInnerModelMahlo`, `PaperLib.ZFClass.isInnerModelMahlo_univ_iff`,
  `PaperLib.ZFClass.IsInnerModelWeaklyMahlo.isInnerModelMahlo_of_satisfiesGCH`,
  `PaperLib.ZFClass.isInnerModelMahlo_iff_isInnerModelWeaklyMahlo_of_satisfiesGCH`,
  `PaperLib.ZFClass.isInnerModelMahlo_constructibleClass_iff_isInnerModelWeaklyMahlo`,
  `PaperLib.Cardinal.IsWeaklyMahlo.isInnerModelMahlo_constructibleClass`,
  `PaperLib.ZFClass.not_isInnerModelMahlo_zero`, `PaperLib.ZFClass.not_isInnerModelMahlo_omega0`,
  `PaperLib.ZFClass.not_isInnerModelMahlo_innerModelOrdSucc`.
* `PaperLib.Cardinal.exists_coherent_clubs_le`,
  `PaperLib.ZFSet.not_isInnerModelWeaklyMahlo_constructibleClass_imp_hasSquare`,
  `PaperLib.ZFSet.isInnerModelWeaklyMahlo_constructibleClass_of_not_hasSquare`,
  `PaperLib.ZFSet.isInnerModelMahlo_constructibleClass_of_not_hasSquare`,
  `PaperLib.ZFSet.isInnerModelMahlo_constructibleClass_aleph_two_of_not_hasSquare_aleph_one`,
  `PaperLib.ZFSet.isInnerModelMahlo_constructibleClass_omega_two_of_not_hasSquare_aleph_one`.
## References
* Lorenzo Notaro, *Ladders and Squares*, arXiv:2505.00414 (2025) (CC BY 4.0). -/

public section

universe u

open scoped Cardinal Ordinal
open Order

/-! ### 1. Regular Initial Ordinals and Ambient Weakly Mahlo / Mahlo Cardinals -/

namespace PaperLib.Ordinal

open _root_.Ordinal

/-- An ordinal `ξ` is a *regular initial ordinal* if `ξ` is the initial ordinal of its cardinality
(`ξ = ξ.card.ord`) and `ξ.card` is a regular cardinal. -/
def IsRegularInitial (ξ : Ordinal.{u}) : Prop :=
  ξ = ξ.card.ord ∧ ξ.card.IsRegular

theorem isRegularInitial_def (ξ : Ordinal.{u}) :
    IsRegularInitial ξ = (ξ = ξ.card.ord ∧ ξ.card.IsRegular) := by
  unfold IsRegularInitial; rfl

@[grind =]
theorem isRegularInitial_iff {ξ : Ordinal.{u}} :
    IsRegularInitial ξ ↔ ξ = ξ.card.ord ∧ ξ.card.IsRegular := by
  rw [isRegularInitial_def]

/-- `κ.ord` is a regular initial ordinal if and only if `κ` is regular. -/
@[simp]
theorem isRegularInitial_ord_iff {κ : Cardinal.{u}} :
    IsRegularInitial κ.ord ↔ κ.IsRegular := by
  simp [isRegularInitial_iff]

/-- Positive witness: `ω` (`Ordinal.omega0`) is a regular initial ordinal. -/
theorem isRegularInitial_omega0 : IsRegularInitial (Ordinal.omega0 : Ordinal.{u}) := by
  rw [← Cardinal.ord_aleph0, isRegularInitial_ord_iff]
  exact Cardinal.isRegular_aleph0

/-- Positive witness: every successor initial ordinal `ω_{o + 1}` is a regular initial ordinal. -/
theorem isRegularInitial_omega_add_one (o : Ordinal.{u}) :
    IsRegularInitial (Ordinal.omega (o + 1)) := by
  rw [← Cardinal.ord_aleph, isRegularInitial_ord_iff]
  exact Cardinal.isRegular_aleph_add_one o

/-- Negative witness: `0` is not a regular initial ordinal. -/
theorem not_isRegularInitial_zero : ¬ IsRegularInitial (0 : Ordinal.{u}) := by
  intro h
  exact (isRegularInitial_iff.mp h).2.ne_zero (by simp)

/-- Negative witness: no successor ordinal `ξ + 1` is a regular initial ordinal. -/
theorem not_isRegularInitial_add_one (ξ : Ordinal.{u}) : ¬ IsRegularInitial (ξ + 1) := by
  intro h
  obtain ⟨hEq, hReg⟩ := isRegularInitial_iff.mp h
  have hlim : Order.IsSuccLimit (ξ + 1).card.ord := Cardinal.isSuccLimit_ord hReg.aleph0_le
  rw [← hEq] at hlim
  exact (hlim.add_one_lt (lt_add_one ξ)).ne' rfl

end PaperLib.Ordinal

namespace PaperLib.Cardinal

open _root_.Cardinal PaperLib.Ordinal

/-- Exact equivalence between `IsClub` on `α.ToType` and cofinality + limit-point closedness of a
bounded set `S ⊆ Set.Iio α` of ordinals. -/
private lemma isClub_toType_iff_ordinal_club {α : Ordinal.{u}} {S : Set Ordinal.{u}}
    (hS : S ⊆ Set.Iio α) :
    IsClub {x : α.ToType | ((Ordinal.ToType.mk (o := α)).symm x).val ∈ S} ↔
      (∀ ξ < α, ∃ η ∈ S, ξ ≤ η) ∧
      (∀ β < α, Ordinal.IsLimitPoint S β → β ∈ S) := by
  let e := (Ordinal.ToType.mk (o := α)).symm
  let C : Set α.ToType := {x : α.ToType | (e x).val ∈ S}
  refine ⟨fun hC ↦ ⟨fun ξ hξ ↦ ?_, fun β hβα hLim ↦ ?_⟩, fun ⟨hunb, hcl⟩ ↦ ?_⟩
  · obtain ⟨y, hyC, hle⟩ := hC.isCofinal (e.symm ⟨ξ, Set.mem_Iio.mpr hξ⟩)
    refine ⟨(e y).val, hyC, ?_⟩
    have hle' := Subtype.coe_le_coe.mpr (e.le_iff_le.mpr hle)
    simpa [e] using hle'
  · obtain ⟨hβ0, hβacc⟩ := Ordinal.isLimitPoint_iff.mp hLim
    let b : α.ToType := e.symm ⟨β, Set.mem_Iio.mpr hβα⟩
    let d : Set α.ToType := C ∩ Set.Iio b
    obtain ⟨η₀, hη₀S, _, hη₀β⟩ := hβacc 0 hβ0
    have hd_ne : d.Nonempty := by
      refine ⟨e.symm ⟨η₀, Set.mem_Iio.mpr (hη₀β.trans hβα)⟩, ?_, ?_⟩
      · change (e (e.symm ⟨η₀, Set.mem_Iio.mpr (hη₀β.trans hβα)⟩)).val ∈ S
        simpa using hη₀S
      · rw [Set.mem_Iio, ← e.lt_iff_lt, ← Subtype.coe_lt_coe]
        simpa [b] using hη₀β
    have hd_lub : IsLUB d b := by
      refine ⟨fun y hy ↦ (Set.mem_Iio.mp hy.2).le, fun u hu ↦ ?_⟩
      by_contra hlt
      have hub : u < b := lt_of_not_ge hlt
      have hξβ : (e u).val < β := by
        have h1 := Subtype.coe_lt_coe.mpr (e.lt_iff_lt.mpr hub)
        simpa [b] using h1
      obtain ⟨η, hηS, hξη, hηβ⟩ := hβacc (e u).val hξβ
      let y : α.ToType := e.symm ⟨η, Set.mem_Iio.mpr (hηβ.trans hβα)⟩
      have hy_mem : y ∈ d := by
        refine ⟨?_, ?_⟩
        · change (e y).val ∈ S
          simpa [y] using hηS
        · rw [Set.mem_Iio, ← e.lt_iff_lt, ← Subtype.coe_lt_coe]
          simpa [y, b] using hηβ
      have huy : u < y := by
        rw [← e.lt_iff_lt, ← Subtype.coe_lt_coe]
        simpa [y] using hξη
      exact (hu hy_mem).not_gt huy
    have hbC : b ∈ C := hC.isLUB_mem Set.inter_subset_left hd_ne hd_lub
    change (e b).val ∈ S at hbC
    simpa [b] using hbC
  · refine ⟨dirSupClosed_iff_of_linearOrder.mpr fun d hd_sub ⟨y₀, hy₀⟩ b hb_lub ↦ ?_,
      fun x ↦ ?_⟩
    · by_cases hbd : b ∈ d
      · exact hd_sub hbd
      · set β : Ordinal.{u} := (e b).val
        have hβα : β < α := Set.mem_Iio.mp (e b).property
        have hy₀_lt : y₀ < b := lt_of_le_of_ne (hb_lub.1 hy₀) fun hEq ↦ hbd (hEq ▸ hy₀)
        have hβ0 : 0 < β :=
          lt_of_le_of_lt zero_le (Subtype.coe_lt_coe.mpr (e.lt_iff_lt.mpr hy₀_lt))
        have hLim : Ordinal.IsLimitPoint S β := Ordinal.isLimitPoint_iff.mpr ⟨hβ0, fun ξ hξβ ↦ by
          let u : α.ToType := e.symm ⟨ξ, Set.mem_Iio.mpr (hξβ.trans hβα)⟩
          have hub : u < b := by
            rw [← e.lt_iff_lt, ← Subtype.coe_lt_coe]
            simpa [u, β] using hξβ
          have hnot_ub : ¬ u ∈ upperBounds d := fun hu ↦ hub.not_ge (hb_lub.2 hu)
          rw [mem_upperBounds] at hnot_ub
          push Not at hnot_ub
          obtain ⟨y, hyd, huy⟩ := hnot_ub
          have hyb : y < b := lt_of_le_of_ne (hb_lub.1 hyd) fun hEq ↦ hbd (hEq ▸ hyd)
          refine ⟨(e y).val, hd_sub hyd, ?_, Subtype.coe_lt_coe.mpr (e.lt_iff_lt.mpr hyb)⟩
          have h1 := Subtype.coe_lt_coe.mpr (e.lt_iff_lt.mpr huy)
          simpa [u] using h1⟩
        exact hcl β hβα hLim
    · obtain ⟨η, hηS, hle⟩ := hunb (e x).val (Set.mem_Iio.mp (e x).property)
      let y : α.ToType := e.symm ⟨η, hS hηS⟩
      have hyC : y ∈ C := by
        change (e y).val ∈ S
        simpa [y] using hηS
      refine ⟨y, hyC, ?_⟩
      rw [← e.le_iff_le, ← Subtype.coe_le_coe]
      simpa [y] using hle

/-- A cardinal `κ` is *weakly Mahlo* if `κ` is uncountable (`ℵ₀ < κ`), regular, and the set of
regular initial ordinals below `κ.ord` is stationary in `κ.ord.ToType`. -/
def IsWeaklyMahlo (κ : Cardinal.{u}) : Prop :=
  ℵ₀ < κ ∧ κ.IsRegular ∧
    IsStationary
      {x : κ.ord.ToType | IsRegularInitial ((Ordinal.ToType.mk (o := κ.ord)).symm x).val}

theorem isWeaklyMahlo_def (κ : Cardinal.{u}) :
    IsWeaklyMahlo κ =
      (ℵ₀ < κ ∧ κ.IsRegular ∧
        IsStationary
          {x : κ.ord.ToType | IsRegularInitial ((Ordinal.ToType.mk (o := κ.ord)).symm x).val}) := by
  unfold IsWeaklyMahlo; rfl

@[grind =]
theorem isWeaklyMahlo_iff {κ : Cardinal.{u}} :
    IsWeaklyMahlo κ ↔
      ℵ₀ < κ ∧ κ.IsRegular ∧
        IsStationary
          {x : κ.ord.ToType | IsRegularInitial ((Ordinal.ToType.mk (o := κ.ord)).symm x).val} := by
  rw [isWeaklyMahlo_def]

/-- Weakly Mahlo cardinals are uncountable (`ℵ₀ < κ`). -/
theorem IsWeaklyMahlo.aleph0_lt {κ : Cardinal.{u}} (h : IsWeaklyMahlo κ) : ℵ₀ < κ :=
  (isWeaklyMahlo_iff.mp h).1

/-- Weakly Mahlo cardinals are regular. -/
theorem IsWeaklyMahlo.isRegular {κ : Cardinal.{u}} (h : IsWeaklyMahlo κ) : κ.IsRegular :=
  (isWeaklyMahlo_iff.mp h).2.1

/-- The regular initial ordinals below a weakly Mahlo cardinal `κ` form a stationary set in
`κ.ord.ToType`. -/
theorem IsWeaklyMahlo.isStationary {κ : Cardinal.{u}} (h : IsWeaklyMahlo κ) :
    IsStationary
      {x : κ.ord.ToType | IsRegularInitial ((Ordinal.ToType.mk (o := κ.ord)).symm x).val} :=
  (isWeaklyMahlo_iff.mp h).2.2

/-- Every weakly Mahlo cardinal is a limit cardinal (`Order.IsSuccLimit κ`). -/
theorem IsWeaklyMahlo.isSuccLimit {κ : Cardinal.{u}} (h : IsWeaklyMahlo κ) :
    Order.IsSuccLimit κ := by
  rw [Cardinal.isSuccLimit_iff]
  refine ⟨(aleph0_pos.trans h.aleph0_lt).ne', Order.isSuccPrelimit_iff_succ_lt.mpr fun μ hμ ↦ ?_⟩
  rcases (Order.succ_le_of_lt hμ).eq_or_lt with hEq | hlt
  · exfalso
    have hlim : Order.IsSuccLimit κ.ord := isSuccLimit_ord h.aleph0_lt.le
    have h1 : μ.ord + 1 < κ.ord := hlim.add_one_lt (ord_lt_ord.mpr hμ)
    let a : κ.ord.ToType := Ordinal.ToType.mk ⟨μ.ord + 1, Set.mem_Iio.mpr h1⟩
    obtain ⟨x, hxReg, hax⟩ := h.isStationary (isClub_Ici a)
    set ξ : Ordinal.{u} := ((Ordinal.ToType.mk (o := κ.ord)).symm x).val
    have hξlt : ξ < κ.ord := Set.mem_Iio.mp ((Ordinal.ToType.mk (o := κ.ord)).symm x).property
    have ha_le : μ.ord + 1 ≤ ξ := by
      have hle := Subtype.coe_le_coe.mpr ((Ordinal.ToType.mk (o := κ.ord)).symm.le_iff_le.mpr hax)
      simpa [a, ξ] using hle
    obtain ⟨hξInit, _⟩ := isRegularInitial_iff.mp hxReg
    have hcard1 : μ < ξ.card := by
      rw [← ord_lt_ord, ← hξInit]
      exact (lt_add_one μ.ord).trans_le ha_le
    have hcard2 : ξ.card < Order.succ μ := by
      rw [hEq]
      exact lt_ord.mp hξlt
    exact (Order.succ_le_of_lt hcard1).not_gt hcard2
  · exact hlt

/-- Negative witness: `0` is not weakly Mahlo. -/
theorem not_isWeaklyMahlo_zero : ¬ IsWeaklyMahlo (0 : Cardinal.{u}) :=
  fun h ↦ (aleph0_pos.trans h.aleph0_lt).false

/-- Negative witness: no finite cardinal `(n : Cardinal)` is weakly Mahlo. -/
theorem not_isWeaklyMahlo_natCast (n : ℕ) : ¬ IsWeaklyMahlo (n : Cardinal.{u}) :=
  fun h ↦ (natCast_lt_aleph0.trans h.aleph0_lt).false

/-- Negative witness: `ℵ₀` is not weakly Mahlo. -/
theorem not_isWeaklyMahlo_aleph0 : ¬ IsWeaklyMahlo (ℵ₀ : Cardinal.{u}) :=
  fun h ↦ h.aleph0_lt.false

/-- Negative witness: no successor cardinal `Order.succ μ` is weakly Mahlo. -/
theorem not_isWeaklyMahlo_succ (μ : Cardinal.{u}) : ¬ IsWeaklyMahlo (Order.succ μ) :=
  fun h ↦ Order.not_isSuccLimit_succ μ h.isSuccLimit

/-- Negative witness: `ℵ₁` is not weakly Mahlo. -/
theorem not_isWeaklyMahlo_aleph_one : ¬ IsWeaklyMahlo (ℵ₁ : Cardinal.{u}) :=
  succ_aleph0 ▸ not_isWeaklyMahlo_succ ℵ₀

/-- Negative witness: no singular cardinal is weakly Mahlo. -/
theorem not_isWeaklyMahlo_of_isSingular {κ : Cardinal.{u}} (hκ : κ.IsSingular) :
    ¬ IsWeaklyMahlo κ :=
  fun h ↦ hκ.not_isRegular h.isRegular

/-- A cardinal `κ` is *(strongly) Mahlo* if `κ` is a strong limit cardinal and weakly Mahlo. -/
def IsMahlo (κ : Cardinal.{u}) : Prop :=
  κ.IsStrongLimit ∧ IsWeaklyMahlo κ

theorem isMahlo_def (κ : Cardinal.{u}) :
    IsMahlo κ = (κ.IsStrongLimit ∧ IsWeaklyMahlo κ) := by
  unfold IsMahlo; rfl

@[grind =]
theorem isMahlo_iff {κ : Cardinal.{u}} :
    IsMahlo κ ↔ κ.IsStrongLimit ∧ IsWeaklyMahlo κ := by
  rw [isMahlo_def]

/-- Strongly Mahlo cardinals are strong limit cardinals. -/
theorem IsMahlo.isStrongLimit {κ : Cardinal.{u}} (h : IsMahlo κ) : κ.IsStrongLimit :=
  (isMahlo_iff.mp h).1

/-- Strongly Mahlo cardinals are weakly Mahlo. -/
theorem IsMahlo.isWeaklyMahlo {κ : Cardinal.{u}} (h : IsMahlo κ) : IsWeaklyMahlo κ :=
  (isMahlo_iff.mp h).2

/-- Strongly Mahlo cardinals are uncountable (`ℵ₀ < κ`). -/
theorem IsMahlo.aleph0_lt {κ : Cardinal.{u}} (h : IsMahlo κ) : ℵ₀ < κ := h.isWeaklyMahlo.aleph0_lt

/-- Strongly Mahlo cardinals are regular. -/
theorem IsMahlo.isRegular {κ : Cardinal.{u}} (h : IsMahlo κ) : κ.IsRegular :=
  h.isWeaklyMahlo.isRegular

/-- Every Mahlo cardinal is strongly inaccessible (`Cardinal.IsInaccessible`). -/
theorem IsMahlo.isInaccessible {κ : Cardinal.{u}} (h : IsMahlo κ) : κ.IsInaccessible :=
  ⟨h.aleph0_lt, h.isRegular.le_cof_ord, h.isStrongLimit.isStrongPrelimit⟩

/-- Every Mahlo cardinal `κ` is a stationary limit of strongly inaccessible initial ordinals below
`κ.ord`. -/
theorem IsMahlo.isStationary_isInaccessible {κ : Cardinal.{u}} (h : IsMahlo κ) :
    IsStationary {x : κ.ord.ToType |
      let ξ := ((Ordinal.ToType.mk (o := κ.ord)).symm x).val
      ξ = ξ.card.ord ∧ ξ.card.IsInaccessible} := by
  intro C hC
  have hcof_ne : Order.cof κ.ord.ToType ≠ ℵ₀ := by
    rw [Ordinal.cof_toType, h.isRegular.cof_ord]
    exact h.aleph0_lt.ne'
  have : IsRegularCardinalOrder κ.ord.ToType :=
    ⟨by rw [Ordinal.type_toType, Ordinal.cof_toType, h.isRegular.cof_ord]⟩
  let step : κ.ord.ToType → κ.ord.ToType := fun y ↦
    let β := ((Ordinal.ToType.mk (o := κ.ord)).symm y).val
    have hβ : β.card < κ :=
      lt_ord.mp (Set.mem_Iio.mp ((Ordinal.ToType.mk (o := κ.ord)).symm y).property)
    have hpow : Order.succ ((2 : Cardinal.{u}) ^ β.card) < κ :=
      h.isStrongLimit.isSuccLimit.succ_lt (h.isStrongLimit.isStrongPrelimit hβ)
    Ordinal.ToType.mk ⟨(Order.succ ((2 : Cardinal.{u}) ^ β.card)).ord,
      Set.mem_Iio.mpr (ord_lt_ord.mpr hpow)⟩
  have hDiag : IsClub {x : κ.ord.ToType | ∀ y < x, x ∈ Set.Ici (step y)} :=
    IsClub.diag hcof_ne (fun y ↦ isClub_Ici (step y))
  have hω1_lt : ω₁ < κ.ord := by
    rw [← ord_aleph, ord_lt_ord, ← succ_aleph0]
    exact h.isStrongLimit.isSuccLimit.succ_lt h.aleph0_lt
  let a1 : κ.ord.ToType := Ordinal.ToType.mk ⟨ω₁, Set.mem_Iio.mpr hω1_lt⟩
  have hAll : IsClub ((C ∩ Set.Ici a1) ∩ {x : κ.ord.ToType | ∀ y < x, x ∈ Set.Ici (step y)}) :=
    (hC.inter_Ici a1).inter hcof_ne hDiag
  obtain ⟨x, hxReg, ⟨⟨hxC, hx1⟩, hxDiag⟩⟩ := h.isWeaklyMahlo.isStationary hAll
  refine ⟨x, ?_, hxC⟩
  obtain ⟨hξInit, hξReg⟩ := isRegularInitial_iff.mp hxReg
  set ξ : Ordinal.{u} := ((Ordinal.ToType.mk (o := κ.ord)).symm x).val
  have hω1_le_ξ : ω₁ ≤ ξ := by
    have hle := Subtype.coe_le_coe.mpr ((Ordinal.ToType.mk (o := κ.ord)).symm.le_iff_le.mpr hx1)
    simpa [a1, ξ] using hle
  have hunc : ℵ₀ < ξ.card := by
    rw [← aleph_one_le_iff, ← ord_le_ord, ord_aleph, ← hξInit]
    exact hω1_le_ξ
  refine ⟨hξInit, hunc, hξReg.le_cof_ord, fun μ hμ ↦ ?_⟩
  have hμ_ord_lt : μ.ord < ξ := by
    rw [hξInit, ord_lt_ord]
    exact hμ
  have hxlt : ξ < κ.ord := Set.mem_Iio.mp ((Ordinal.ToType.mk (o := κ.ord)).symm x).property
  let y : κ.ord.ToType := Ordinal.ToType.mk ⟨μ.ord, Set.mem_Iio.mpr (hμ_ord_lt.trans hxlt)⟩
  have hyx : y < x := by
    rw [← (Ordinal.ToType.mk (o := κ.ord)).symm.lt_iff_lt, ← Subtype.coe_lt_coe]
    simpa [y, ξ] using hμ_ord_lt
  have hstep_le : step y ≤ x := hxDiag y hyx
  have hord_le : (Order.succ ((2 : Cardinal.{u}) ^ μ.ord.card)).ord ≤ ξ := by
    have hle := Subtype.coe_le_coe.mpr
      ((Ordinal.ToType.mk (o := κ.ord)).symm.le_iff_le.mpr hstep_le)
    simpa [step, y, ξ] using hle
  rw [card_ord, hξInit, ord_le_ord, Order.succ_le_iff] at hord_le
  exact hord_le

/-- Negative witness: `0` is not Mahlo. -/
theorem not_isMahlo_zero : ¬ IsMahlo (0 : Cardinal.{u}) :=
  fun h ↦ not_isWeaklyMahlo_zero h.isWeaklyMahlo

/-- Negative witness: no finite cardinal is Mahlo. -/
theorem not_isMahlo_natCast (n : ℕ) : ¬ IsMahlo (n : Cardinal.{u}) :=
  fun h ↦ not_isWeaklyMahlo_natCast n h.isWeaklyMahlo

/-- Negative witness: `ℵ₀` is not Mahlo. -/
theorem not_isMahlo_aleph0 : ¬ IsMahlo (ℵ₀ : Cardinal.{u}) :=
  fun h ↦ not_isWeaklyMahlo_aleph0 h.isWeaklyMahlo

/-- Negative witness: no successor cardinal is Mahlo. -/
theorem not_isMahlo_succ (μ : Cardinal.{u}) : ¬ IsMahlo (Order.succ μ) :=
  fun h ↦ not_isWeaklyMahlo_succ μ h.isWeaklyMahlo

/-- Negative witness: `ℵ₁` is not Mahlo. -/
theorem not_isMahlo_aleph_one : ¬ IsMahlo (ℵ₁ : Cardinal.{u}) :=
  fun h ↦ not_isWeaklyMahlo_aleph_one h.isWeaklyMahlo

/-- Negative witness: no singular cardinal is Mahlo. -/
theorem not_isMahlo_of_isSingular {κ : Cardinal.{u}} (hκ : κ.IsSingular) : ¬ IsMahlo κ :=
  fun h ↦ not_isWeaklyMahlo_of_isSingular hκ h.isWeaklyMahlo

end PaperLib.Cardinal

/-! ### 2. Relativized Inner-Model Weakly Mahlo and Mahlo Cardinals -/

namespace PaperLib.ZFClass

open _root_.ZFClass PaperLib.Ordinal PaperLib.Cardinal

/-- Downward absoluteness of `IsInnerModelRegularCardinal` along subclass inclusions `M ⊆ N`. -/
theorem isInnerModelRegularCardinal_of_subset {M N : ZFClass.{u}} {α : Ordinal.{u}}
    (hsub : ∀ x, x ∈ M → x ∈ N) (hmem : α.toZFSet ∈ M)
    (hN : N.IsInnerModelRegularCardinal α) :
    M.IsInnerModelRegularCardinal α := by
  rw [isInnerModelRegularCardinal_iff, isInnerModelCardinal_iff] at hN ⊢
  refine ⟨hN.1, ⟨hmem, fun β hβ ⟨f, hfM, hf⟩ ↦ hN.2.1.2 β hβ ⟨f, hsub f hfM, hf⟩⟩,
    fun γ hγ ⟨f, hfM, hf⟩ ↦ hN.2.2 γ hγ ⟨f, hsub f hfM, hf⟩⟩

/-- Every regular cardinal `μ` in $V$ whose initial ordinal `μ.ord.toZFSet` belongs to `M` is an
`M`-regular cardinal. -/
theorem isInnerModelRegularCardinal_ord_of_isRegular {M : ZFClass.{u}} {μ : Cardinal.{u}}
    (hμ : μ.IsRegular) (hmem : μ.ord.toZFSet ∈ M) :
    M.IsInnerModelRegularCardinal μ.ord :=
  isInnerModelRegularCardinal_of_subset (N := Set.univ) (fun _ _ ↦ trivial) hmem
    (isInnerModelRegularCardinal_univ_iff.mpr
      ⟨congrArg Cardinal.ord (Cardinal.card_ord μ).symm, (Cardinal.card_ord μ).symm ▸ hμ⟩)

/-- `IsInnerModelWeaklyMahlo M κ` asserts that `κ` is weakly Mahlo inside the class `M`:
`ω < κ`, `κ` is an `M`-regular cardinal, and every club subset `c ∈ M` of `κ.toZFSet` contains the
von Neumann ordinal `ξ.toZFSet` of some `M`-regular cardinal `ξ < κ`. -/
def IsInnerModelWeaklyMahlo (M : ZFClass.{u}) (κ : Ordinal.{u}) : Prop :=
  Ordinal.omega0 < κ ∧
  M.IsInnerModelRegularCardinal κ ∧
  ∀ c ∈ M, c ⊆ κ.toZFSet →
    (∀ ξ < κ, ∃ η < κ, ξ ≤ η ∧ η.toZFSet ∈ c) →
    (∀ β < κ, Ordinal.IsLimitPoint {ξ : Ordinal.{u} | ξ.toZFSet ∈ c} β → β.toZFSet ∈ c) →
    ∃ ξ < κ, ξ.toZFSet ∈ c ∧ M.IsInnerModelRegularCardinal ξ

theorem isInnerModelWeaklyMahlo_def (M : ZFClass.{u}) (κ : Ordinal.{u}) :
    IsInnerModelWeaklyMahlo M κ =
      (Ordinal.omega0 < κ ∧
        M.IsInnerModelRegularCardinal κ ∧
        ∀ c ∈ M, c ⊆ κ.toZFSet →
          (∀ ξ < κ, ∃ η < κ, ξ ≤ η ∧ η.toZFSet ∈ c) →
          (∀ β < κ, Ordinal.IsLimitPoint {ξ : Ordinal.{u} | ξ.toZFSet ∈ c} β → β.toZFSet ∈ c) →
          ∃ ξ < κ, ξ.toZFSet ∈ c ∧ M.IsInnerModelRegularCardinal ξ) := by
  unfold IsInnerModelWeaklyMahlo; rfl

@[grind =]
theorem isInnerModelWeaklyMahlo_iff {M : ZFClass.{u}} {κ : Ordinal.{u}} :
    IsInnerModelWeaklyMahlo M κ ↔
      Ordinal.omega0 < κ ∧
      M.IsInnerModelRegularCardinal κ ∧
      ∀ c ∈ M, c ⊆ κ.toZFSet →
        (∀ ξ < κ, ∃ η < κ, ξ ≤ η ∧ η.toZFSet ∈ c) →
        (∀ β < κ, Ordinal.IsLimitPoint {ξ : Ordinal.{u} | ξ.toZFSet ∈ c} β → β.toZFSet ∈ c) →
        ∃ ξ < κ, ξ.toZFSet ∈ c ∧ M.IsInnerModelRegularCardinal ξ := by
  rw [isInnerModelWeaklyMahlo_def]

/-- Exact bridge: `IsInnerModelWeaklyMahlo Set.univ κ.ord` coincides with `IsWeaklyMahlo κ`. -/
@[simp]
theorem isInnerModelWeaklyMahlo_univ_iff {κ : Cardinal.{u}} :
    IsInnerModelWeaklyMahlo (Set.univ : ZFClass.{u}) κ.ord ↔ IsWeaklyMahlo κ := by
  rw [isInnerModelWeaklyMahlo_iff, isInnerModelRegularCardinal_univ_iff, Cardinal.card_ord,
    isWeaklyMahlo_iff, ← Cardinal.ord_aleph0, Cardinal.ord_lt_ord]
  refine ⟨fun ⟨h1, ⟨_, h2⟩, hstat⟩ ↦ ⟨h1, h2, fun C hC ↦ ?_⟩,
    fun ⟨h1, h2, hstat⟩ ↦ ⟨h1, ⟨rfl, h2⟩, fun c _ hc_sub hc_unb hc_cl ↦ ?_⟩⟩
  · let e := (Ordinal.ToType.mk (o := κ.ord)).symm
    let S : Set Ordinal.{u} :=
      {ξ : Ordinal.{u} | ∃ h : ξ ∈ Set.Iio κ.ord, e.symm ⟨ξ, h⟩ ∈ C}
    have hS_sub : S ⊆ Set.Iio κ.ord := fun _ ⟨h, _⟩ ↦ h
    have hC_eq : {x : κ.ord.ToType | (e x).val ∈ S} = C := by
      ext x
      change (∃ h : (e x).val ∈ Set.Iio κ.ord, e.symm ⟨(e x).val, h⟩ ∈ C) ↔ x ∈ C
      refine ⟨fun ⟨h, hx⟩ ↦ ?_, fun hx ↦ ⟨(e x).property, ?_⟩⟩
      · have heq : (⟨(e x).val, h⟩ : Set.Iio κ.ord) = e x := Subtype.ext rfl
        rw [heq, e.symm_apply_apply] at hx
        exact hx
      · rw [Subtype.eta, e.symm_apply_apply]
        exact hx
    have hClubS := (PaperLib.Cardinal.isClub_toType_iff_ordinal_club hS_sub).mp (hC_eq.symm ▸ hC)
    let c : ZFSet.{u} := κ.ord.toZFSet.sep (fun z ↦ z.rank ∈ S)
    have hc_mem_iff : ∀ ξ : Ordinal.{u}, ξ.toZFSet ∈ c ↔ ξ ∈ S := fun ξ ↦ by
      simp only [c, ZFSet.mem_sep, Ordinal.toZFSet_mem_toZFSet_iff, Ordinal.rank_toZFSet]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨Set.mem_Iio.mp (hS_sub h), h⟩⟩
    have hc_set : {ξ : Ordinal.{u} | ξ.toZFSet ∈ c} = S := Set.ext hc_mem_iff
    obtain ⟨ξ, _, hξc, hξreg⟩ := hstat c trivial (fun _ hz ↦ (ZFSet.mem_sep.mp hz).1)
      (fun ξ hξ ↦ let ⟨η, hηS, hle⟩ := hClubS.1 ξ hξ
        ⟨η, Set.mem_Iio.mp (hS_sub hηS), hle, (hc_mem_iff η).mpr hηS⟩)
      (fun β hβ hLim ↦ (hc_mem_iff β).mpr (hClubS.2 β hβ (hc_set ▸ hLim)))
    obtain ⟨hξlt', hxC⟩ := (hc_mem_iff ξ).mp hξc
    refine ⟨e.symm ⟨ξ, hξlt'⟩, ?_, hxC⟩
    rw [isInnerModelRegularCardinal_univ_iff] at hξreg
    change IsRegularInitial ((Ordinal.ToType.mk (o := κ.ord)).symm (e.symm ⟨ξ, hξlt'⟩)).val
    simpa [e, isRegularInitial_iff] using hξreg
  · let S : Set Ordinal.{u} := {ξ : Ordinal.{u} | ξ.toZFSet ∈ c}
    have hS_sub : S ⊆ Set.Iio κ.ord := fun ξ hξ ↦
      Set.mem_Iio.mpr (Ordinal.toZFSet_mem_toZFSet_iff.mp (hc_sub hξ))
    have hC : IsClub {x : κ.ord.ToType | ((Ordinal.ToType.mk (o := κ.ord)).symm x).val ∈ S} :=
      (PaperLib.Cardinal.isClub_toType_iff_ordinal_club hS_sub).mpr
        ⟨fun ξ hξ ↦ let ⟨η, _, hle, hηc⟩ := hc_unb ξ hξ; ⟨η, hηc, hle⟩, hc_cl⟩
    obtain ⟨x, hxReg, hxC⟩ := hstat hC
    set ξ : Ordinal.{u} := ((Ordinal.ToType.mk (o := κ.ord)).symm x).val
    have hξlt : ξ < κ.ord := Set.mem_Iio.mp ((Ordinal.ToType.mk (o := κ.ord)).symm x).property
    exact ⟨ξ, hξlt, hxC, isInnerModelRegularCardinal_univ_iff.mpr
      (isRegularInitial_iff.mp hxReg)⟩

/-- Downward absoluteness of `IsInnerModelWeaklyMahlo` to any subclass `M ⊆ N` containing all von
Neumann ordinals. -/
theorem IsInnerModelWeaklyMahlo.of_subset {M N : ZFClass.{u}} {κ : Ordinal.{u}}
    (hsub : ∀ x, x ∈ M → x ∈ N) (hord : ∀ α : Ordinal.{u}, α.toZFSet ∈ M)
    (hN : IsInnerModelWeaklyMahlo N κ) :
    IsInnerModelWeaklyMahlo M κ := by
  rw [isInnerModelWeaklyMahlo_iff] at hN ⊢
  refine ⟨hN.1, isInnerModelRegularCardinal_of_subset hsub (hord κ) hN.2.1,
    fun c hcM hc_sub hc_unb hc_cl ↦ ?_⟩
  obtain ⟨ξ, hξlt, hξc, hξreg⟩ := hN.2.2 c (hsub c hcM) hc_sub hc_unb hc_cl
  exact ⟨ξ, hξlt, hξc, isInnerModelRegularCardinal_of_subset hsub (hord ξ) hξreg⟩

/-- Inside any inner model `M` of $\mathrm{ZFC}$, a weakly Mahlo cardinal `κ` in `M` is an `M`-limit
cardinal: for every `θ < κ`, `M.innerModelOrdSucc θ < κ`. -/
theorem IsInnerModelWeaklyMahlo.innerModelOrdSucc_lt {M : ZFClass.{u}} {κ θ : Ordinal.{u}}
    (hM : M.IsInnerModelZFC) (hWM : IsInnerModelWeaklyMahlo M κ) (hθ : θ < κ) :
    M.innerModelOrdSucc θ < κ := by
  let htr := hM.isInnerModel.isTransitiveClass
  let hord := hM.isInnerModel.toZFSet_mem
  obtain ⟨hωκ, hκreg, hstat⟩ := isInnerModelWeaklyMahlo_iff.mp hWM
  have hκcard : M.IsInnerModelCardinal κ := (isInnerModelRegularCardinal_iff.mp hκreg).2.1
  have hκlim : Order.IsSuccLimit κ :=
    PaperLib.ZFClass.IsInnerModelZFC.isSuccLimit_of_isInnerModelCardinal hM hωκ.le hκcard
  have hle : M.innerModelOrdSucc θ ≤ κ :=
    innerModelOrdSucc_le_of_isInnerModelCardinal hord hθ hκcard
  rcases hle.lt_or_eq with hlt | hEq
  · exact hlt
  · exfalso
    let c : ZFSet.{u} := κ.toZFSet.sep (fun z ↦ z ∉ (θ + 1).toZFSet)
    have hcM : c ∈ M :=
      (IsClassDefinable.of_mem_const 0 ⟨(θ + 1).toZFSet, hord (θ + 1)⟩).not.sep_mem
        htr hM.isInnerModel.satisfiesComprehension (hord κ)
    have hc_mem : ∀ η : Ordinal.{u}, η.toZFSet ∈ c ↔ η < κ ∧ θ + 1 ≤ η := fun η ↦ by
      rw [ZFSet.mem_sep, Ordinal.toZFSet_mem_toZFSet_iff, Ordinal.toZFSet_mem_toZFSet_iff, not_lt]
    have hθ1 : θ + 1 < κ := hκlim.add_one_lt hθ
    obtain ⟨ξ, hξκ, hξc, hξreg⟩ := hstat c hcM (fun _ hz ↦ (ZFSet.mem_sep.mp hz).1)
      (fun ξ hξ ↦ ⟨max ξ (θ + 1), max_lt hξ hθ1, le_max_left _ _,
        (hc_mem _).mpr ⟨max_lt hξ hθ1, le_max_right _ _⟩⟩)
      (fun β hβ hLim ↦ by
        obtain ⟨hβ0, hβacc⟩ := Ordinal.isLimitPoint_iff.mp hLim
        obtain ⟨η₀, hη₀, _, hη₀β⟩ := hβacc 0 hβ0
        exact (hc_mem β).mpr ⟨hβ, ((hc_mem η₀).mp hη₀).2.trans hη₀β.le⟩)
    have hθ_lt_ξ : θ < ξ := (lt_add_one θ).trans_le ((hc_mem ξ).mp hξc).2
    have hξcard : M.IsInnerModelCardinal ξ := (isInnerModelRegularCardinal_iff.mp hξreg).2.1
    have hsucc_le : M.innerModelOrdSucc θ ≤ ξ :=
      innerModelOrdSucc_le_of_isInnerModelCardinal hord hθ_lt_ξ hξcard
    rw [hEq] at hsucc_le
    exact hsucc_le.not_gt hξκ

/-- Negative witness: `0` is not weakly Mahlo in any class `M`. -/
theorem not_isInnerModelWeaklyMahlo_zero (M : ZFClass.{u}) : ¬ IsInnerModelWeaklyMahlo M 0 :=
  fun h ↦ (Ordinal.omega0_pos.trans (isInnerModelWeaklyMahlo_iff.mp h).1).false

/-- Negative witness: `ω` is not weakly Mahlo in any class `M`. -/
theorem not_isInnerModelWeaklyMahlo_omega0 (M : ZFClass.{u}) :
    ¬ IsInnerModelWeaklyMahlo M Ordinal.omega0 :=
  fun h ↦ (isInnerModelWeaklyMahlo_iff.mp h).1.false

/-- Negative witness: no inner-model successor cardinal `M.innerModelOrdSucc θ` is weakly Mahlo in
an inner model `M` of $\mathrm{ZFC}$. -/
theorem not_isInnerModelWeaklyMahlo_innerModelOrdSucc {M : ZFClass.{u}} (hM : M.IsInnerModelZFC)
    (θ : Ordinal.{u}) : ¬ IsInnerModelWeaklyMahlo M (M.innerModelOrdSucc θ) :=
  fun hWM ↦ (hWM.innerModelOrdSucc_lt hM
    (lt_innerModelOrdSucc_of_forall_ord hM.isInnerModel.toZFSet_mem θ)).false

/-- `IsInnerModelMahlo M κ` asserts that `κ` is (strongly) Mahlo inside `M`: `κ` is weakly Mahlo in
`M` and `κ` is a strong limit in `M` (for every `α < κ`, `M` contains no injection of `κ.toZFSet`
into the `M`-powerset `α.toZFSet.powerset.sep (· ∈ M)`). -/
def IsInnerModelMahlo (M : ZFClass.{u}) (κ : Ordinal.{u}) : Prop :=
  IsInnerModelWeaklyMahlo M κ ∧
  ∀ α < κ, ¬ ∃ f ∈ M, ZFSet.IsZFInjection κ.toZFSet (α.toZFSet.powerset.sep (· ∈ M)) f

theorem isInnerModelMahlo_def (M : ZFClass.{u}) (κ : Ordinal.{u}) :
    IsInnerModelMahlo M κ =
      (IsInnerModelWeaklyMahlo M κ ∧
        ∀ α < κ, ¬ ∃ f ∈ M,
          ZFSet.IsZFInjection κ.toZFSet (α.toZFSet.powerset.sep (· ∈ M)) f) := by
  unfold IsInnerModelMahlo; rfl

@[grind =]
theorem isInnerModelMahlo_iff {M : ZFClass.{u}} {κ : Ordinal.{u}} :
    IsInnerModelMahlo M κ ↔
      IsInnerModelWeaklyMahlo M κ ∧
      ∀ α < κ, ¬ ∃ f ∈ M,
        ZFSet.IsZFInjection κ.toZFSet (α.toZFSet.powerset.sep (· ∈ M)) f := by
  rw [isInnerModelMahlo_def]

private lemma exists_isZFInjection_of_card_le {x y : ZFSet.{u}} (hle : x.card ≤ y.card) :
    ∃ f : ZFSet.{u}, ZFSet.IsZFInjection x y f := by
  have hmk : #(Shrink.{u} x) ≤ #(Shrink.{u} y) := by
    apply Cardinal.lift_le.{u + 1, u}.mp
    rw [Cardinal.lift_mk_shrink'', Cardinal.lift_mk_shrink'', ZFSet.cardinalMk_coe_sort,
      ZFSet.cardinalMk_coe_sort]
    exact Cardinal.lift_le.mpr hle
  obtain ⟨ι⟩ := (Cardinal.le_def (Shrink.{u} x) (Shrink.{u} y)).mp hmk
  let g : x → y := fun a ↦ (equivShrink.{u} y).symm (ι (equivShrink.{u} x a))
  have hg : Function.Injective g :=
    (equivShrink.{u} y).symm.injective.comp (ι.injective.comp (equivShrink.{u} x).injective)
  let f : ZFSet.{u} := ZFSet.iUnion fun a : x ↦ {ZFSet.pair a.val (g a).val}
  have hmem : ∀ u v, ZFSet.pair u v ∈ f ↔ ∃ ha : u ∈ x, v = (g ⟨u, ha⟩).val := fun u v ↦ by
    simp only [f, ZFSet.mem_iUnion, ZFSet.mem_singleton]
    exact ⟨fun ⟨a, hEq⟩ ↦ let ⟨h1, h2⟩ := ZFSet.pair_injective hEq
      ⟨h1 ▸ a.property, h2.trans (congrArg (fun z : x ↦ (g z).val) (Subtype.ext h1.symm))⟩,
      fun ⟨ha, hv⟩ ↦ ⟨⟨u, ha⟩, hv ▸ rfl⟩⟩
  refine ⟨f, ⟨fun p hp ↦ ?_, fun u hu ↦ ⟨(g ⟨u, hu⟩).val, (hmem u _).mpr ⟨hu, rfl⟩,
      fun v hv ↦ ((hmem u v).mp hv).2⟩⟩,
    fun u₁ _ u₂ _ v h1 h2 ↦ ?_⟩
  · simp only [f, ZFSet.mem_iUnion, ZFSet.mem_singleton] at hp
    obtain ⟨a, rfl⟩ := hp
    exact ZFSet.pair_mem_prod.mpr ⟨a.property, (g a).property⟩
  · have hv1 := ((hmem u₁ v).mp h1).2
    have hv2 := ((hmem u₂ v).mp h2).2
    exact congrArg (fun z : x ↦ z.val) (hg (Subtype.ext (hv1.symm.trans hv2)))

/-- Exact bridge: `IsInnerModelMahlo Set.univ κ.ord` coincides with `IsMahlo κ`. -/
@[simp]
theorem isInnerModelMahlo_univ_iff {κ : Cardinal.{u}} :
    IsInnerModelMahlo (Set.univ : ZFClass.{u}) κ.ord ↔ IsMahlo κ := by
  rw [isInnerModelMahlo_iff, isInnerModelWeaklyMahlo_univ_iff, isMahlo_iff]
  have hsep : ∀ α : Ordinal.{u},
      α.toZFSet.powerset.sep (· ∈ (Set.univ : ZFClass.{u})) = α.toZFSet.powerset := fun α ↦ by
    ext z; simp [ZFSet.mem_sep]
  refine ⟨fun ⟨hWM, hSL⟩ ↦ ⟨⟨(Cardinal.aleph0_pos.trans hWM.aleph0_lt).ne', fun μ hμ ↦ ?_⟩, hWM⟩,
    fun ⟨hSL, hWM⟩ ↦ ⟨hWM, fun α hα ⟨f, _, hf⟩ ↦ ?_⟩⟩
  · by_contra hge
    have hcard : κ.ord.toZFSet.card ≤ (μ.ord.toZFSet.powerset).card := by
      rw [Ordinal.card_toZFSet, Cardinal.card_ord, ZFSet.card_powerset, Ordinal.card_toZFSet,
        Cardinal.card_ord]
      exact not_lt.mp hge
    obtain ⟨f, hf⟩ := exists_isZFInjection_of_card_le hcard
    exact hSL μ.ord (Cardinal.ord_lt_ord.mpr hμ) ⟨f, trivial, (hsep μ.ord).symm ▸ hf⟩
  · rw [hsep α] at hf
    have hle := ZFSet.card_le_of_isZFInjection hf
    rw [Ordinal.card_toZFSet, Cardinal.card_ord, ZFSet.card_powerset, Ordinal.card_toZFSet] at hle
    exact (hSL.isStrongPrelimit (Cardinal.lt_ord.mp hα)).not_ge hle

/-- **Weakly Mahlo Upgrades to Mahlo under $\mathrm{GCH}$**: in any inner model `M` of
$\mathrm{ZFC}$ satisfying `M.SatisfiesGCH`, every weakly Mahlo cardinal in `M` is strongly Mahlo
in `M`. -/
theorem IsInnerModelWeaklyMahlo.isInnerModelMahlo_of_satisfiesGCH {M : ZFClass.{u}}
    {κ : Ordinal.{u}} (hM : M.IsInnerModelZFC) (hGCH : M.SatisfiesGCH)
    (hWM : IsInnerModelWeaklyMahlo M κ) :
    IsInnerModelMahlo M κ := by
  let hord := hM.isInnerModel.toZFSet_mem
  obtain ⟨hωκ, hκreg, _⟩ := isInnerModelWeaklyMahlo_iff.mp hWM
  have hκcard : M.IsInnerModelCardinal κ := (isInnerModelRegularCardinal_iff.mp hκreg).2.1
  refine isInnerModelMahlo_iff.mpr ⟨hWM, fun α hα ⟨f, hfM, hf⟩ ↦ ?_⟩
  let α' : Ordinal.{u} := max Ordinal.omega0 α
  let γ : Ordinal.{u} := M.innerModelOrdSucc α'
  have hγlt : γ < κ := hWM.innerModelOrdSucc_lt hM (max_lt hωκ hα)
  let γ' : Ordinal.{u} := M.innerModelOrdSucc γ
  have hγ'lt : γ' < κ := hWM.innerModelOrdSucc_lt hM hγlt
  have hωγ : Ordinal.omega0 ≤ γ :=
    (le_max_left Ordinal.omega0 α).trans (lt_innerModelOrdSucc_of_forall_ord hord α').le
  have hγcard : M.IsInnerModelCardinal γ :=
    isInnerModelCardinal_innerModelOrdSucc_of_forall_ord hord α'
  obtain ⟨g, hgM, hg⟩ := satisfiesGCH_iff.mp hGCH γ hωγ hγcard
  let Pγ : ZFSet.{u} := γ.toZFSet.powerset.sep (· ∈ M)
  have hPγM : Pγ ∈ M := hM.isInnerModel.isZFModel.satisfiesPowerset _ (hord γ)
  have hα_le_γ : α ≤ γ :=
    (le_max_right Ordinal.omega0 α).trans (lt_innerModelOrdSucc_of_forall_ord hord α').le
  have hPsub : α.toZFSet.powerset.sep (· ∈ M) ⊆ Pγ := fun z hz ↦ by
    obtain ⟨hz1, hz2⟩ := ZFSet.mem_sep.mp hz
    refine ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr fun w hw ↦ ?_, hz2⟩
    obtain ⟨ξ, hξα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (ZFSet.mem_powerset.mp hz1 hw)
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hξα.trans_le hα_le_γ)
  have hf' : ZFSet.IsZFInjection κ.toZFSet Pγ f :=
    ⟨⟨fun p hp ↦ let ⟨u, hu, v, hv, hpEq⟩ := ZFSet.mem_prod.mp (hf.1.1 hp)
      hpEq ▸ ZFSet.pair_mem_prod.mpr ⟨hu, hPsub hv⟩, hf.1.2⟩, hf.2⟩
  have hcompM : ZFSet.zfComp κ.toZFSet γ'.toZFSet f g ∈ M :=
    hM.zfComp_mem (hord κ) hPγM (hord γ') hfM hgM hf'.1.1
  have hcompInj :
      ZFSet.IsZFInjection κ.toZFSet γ'.toZFSet (ZFSet.zfComp κ.toZFSet γ'.toZFSet f g) :=
    ZFSet.zfComp_isZFInjection hf' hg.isZFInjection
  exact PaperLib.ZFClass.IsInnerModelZFC.not_exists_isZFInjection_of_isInnerModelCardinal
    hM hκcard hγ'lt ⟨_, hcompM, hcompInj⟩

/-- Under `M.SatisfiesGCH`, `IsInnerModelMahlo M κ` and `IsInnerModelWeaklyMahlo M κ` are
equivalent inside any inner model `M` of $\mathrm{ZFC}$. -/
theorem isInnerModelMahlo_iff_isInnerModelWeaklyMahlo_of_satisfiesGCH {M : ZFClass.{u}}
    {κ : Ordinal.{u}} (hM : M.IsInnerModelZFC) (hGCH : M.SatisfiesGCH) :
    IsInnerModelMahlo M κ ↔ IsInnerModelWeaklyMahlo M κ :=
  ⟨fun h ↦ (isInnerModelMahlo_iff.mp h).1,
    fun h ↦ h.isInnerModelMahlo_of_satisfiesGCH hM hGCH⟩

/-- In Gödel's constructible universe $L$, being strongly Mahlo (`IsInnerModelMahlo`) and being
weakly Mahlo (`IsInnerModelWeaklyMahlo`) are equivalent for every ordinal `κ`. -/
theorem isInnerModelMahlo_constructibleClass_iff_isInnerModelWeaklyMahlo {κ : Ordinal.{u}} :
    IsInnerModelMahlo ZFSet.constructibleClass.{u} κ ↔
      IsInnerModelWeaklyMahlo ZFSet.constructibleClass.{u} κ :=
  isInnerModelMahlo_iff_isInnerModelWeaklyMahlo_of_satisfiesGCH
    ZFSet.isInnerModelZFC_constructibleClass_aux ZFSet.satisfiesGCH_constructibleClass_aux

/-- Negative witness: `0` is not Mahlo in any class `M`. -/
theorem not_isInnerModelMahlo_zero (M : ZFClass.{u}) : ¬ IsInnerModelMahlo M 0 :=
  fun h ↦ not_isInnerModelWeaklyMahlo_zero M (isInnerModelMahlo_iff.mp h).1

/-- Negative witness: `ω` is not Mahlo in any class `M`. -/
theorem not_isInnerModelMahlo_omega0 (M : ZFClass.{u}) :
    ¬ IsInnerModelMahlo M Ordinal.omega0 :=
  fun h ↦ not_isInnerModelWeaklyMahlo_omega0 M (isInnerModelMahlo_iff.mp h).1

/-- Negative witness: no inner-model successor cardinal `M.innerModelOrdSucc θ` is Mahlo in an inner
model `M` of $\mathrm{ZFC}$. -/
theorem not_isInnerModelMahlo_innerModelOrdSucc {M : ZFClass.{u}} (hM : M.IsInnerModelZFC)
    (θ : Ordinal.{u}) : ¬ IsInnerModelMahlo M (M.innerModelOrdSucc θ) :=
  fun h ↦ not_isInnerModelWeaklyMahlo_innerModelOrdSucc hM θ (isInnerModelMahlo_iff.mp h).1

end PaperLib.ZFClass

/-! ### 3. Bounded Coherent Small Clubs and Devlin's Mahlo Criterion -/

namespace PaperLib.Cardinal

open _root_.Cardinal PaperLib.Ordinal PaperLib.ZFClass

/-- Every weakly Mahlo cardinal `κ` in $V$ is strongly Mahlo inside Gödel's constructible universe
$L$ (`ZFSet.constructibleClass`). -/
theorem IsWeaklyMahlo.isInnerModelMahlo_constructibleClass {κ : Cardinal.{u}}
    (h : IsWeaklyMahlo κ) :
    IsInnerModelMahlo ZFSet.constructibleClass.{u} κ.ord :=
  isInnerModelMahlo_constructibleClass_iff_isInnerModelWeaklyMahlo.mpr
    ((isInnerModelWeaklyMahlo_univ_iff.mpr h).of_subset
      (fun _ _ ↦ trivial) ZFSet.toZFSet_mem_constructibleClass)

private lemma type_le_of_subset {S T : Set Ordinal.{u}} (h : S ⊆ T) :
    Ordinal.type (· < · : S → S → Prop) ≤ Ordinal.type (· < · : T → T → Prop) :=
  Ordinal.type_le_iff'.mpr
    ⟨⟨⟨fun x ↦ ⟨x.val, h x.property⟩, fun _ _ hEq ↦ Subtype.ext (congrArg (fun z : T ↦ z.val) hEq)⟩,
      Iff.rfl⟩⟩

private lemma isLimitPoint_mono {S T : Set Ordinal.{u}} (h : S ⊆ T) {β : Ordinal.{u}}
    (hLim : Ordinal.IsLimitPoint S β) : Ordinal.IsLimitPoint T β := by
  obtain ⟨h0, hacc⟩ := Ordinal.isLimitPoint_iff.mp hLim
  exact Ordinal.isLimitPoint_iff.mpr
    ⟨h0, fun ξ hξ ↦ let ⟨η, hη, h1, h2⟩ := hacc ξ hξ; ⟨η, h hη, h1, h2⟩⟩

private lemma isLimitPoint_insert_zero_iff {S : Set Ordinal.{u}} {β : Ordinal.{u}} :
    Ordinal.IsLimitPoint (insert 0 S) β ↔ Ordinal.IsLimitPoint S β := by
  refine ⟨fun hLim ↦ ?_, isLimitPoint_mono (Set.subset_insert 0 S)⟩
  obtain ⟨h0, hacc⟩ := Ordinal.isLimitPoint_iff.mp hLim
  refine Ordinal.isLimitPoint_iff.mpr ⟨h0, fun ξ hξ ↦ ?_⟩
  obtain ⟨η, hη, hξη, hηβ⟩ := hacc ξ hξ
  rcases Set.mem_insert_iff.mp hη with rfl | hηS
  · exact (not_lt_of_ge zero_le hξη).elim
  · exact ⟨η, hηS, hξη, hηβ⟩

private lemma type_insert_zero_le_of_omega0_le {S : Set Ordinal.{u}} {μ : Ordinal.{u}}
    (hω : Ordinal.omega0 ≤ μ)
    (hS : Ordinal.type (· < · : S → S → Prop) ≤ Ordinal.lift.{u + 1} μ) :
    Ordinal.type (· < · : ↥(insert (0 : Ordinal.{u}) S) → _ → Prop) ≤ Ordinal.lift.{u + 1} μ := by
  by_cases h0 : (0 : Ordinal.{u}) ∈ S
  · have hEq : insert (0 : Ordinal.{u}) S = S := Set.insert_eq_of_mem h0
    rw [hEq]
    exact hS
  · let T := ↥(insert (0 : Ordinal.{u}) S)
    let U1 := ULift.{u + 1} Unit
    let r0 : U1 → U1 → Prop := emptyRelation
    let SumRel : U1 ⊕ S → U1 ⊕ S → Prop := Sum.Lex r0 (· < · : S → S → Prop)
    let φ : T → U1 ⊕ S := fun x ↦ by
      classical
      exact if hx : x.val = 0 then Sum.inl ⟨()⟩
        else Sum.inr ⟨x.val, (Set.mem_insert_iff.mp x.property).resolve_left hx⟩
    have hφInj : Function.Injective φ := by
      intro x y hEq
      dsimp only [φ] at hEq
      split_ifs at hEq with hx hy
      · exact Subtype.ext (hx.trans hy.symm)
      · exact Subtype.ext (congrArg (fun z : S ↦ z.val) (Sum.inr.inj hEq))
    have hφRel : ∀ x y : T, SumRel (φ x) (φ y) ↔ x < y := by
      intro x y
      by_cases hx : x.val = 0 <;> by_cases hy : y.val = 0 <;>
        simp only [φ, hx, hy, ↓reduceDIte, SumRel]
      · refine ⟨fun h ↦ by cases h; rename_i h'; exact h'.elim, fun hlt ↦ ?_⟩
        change x.val < y.val at hlt
        rw [hx, hy] at hlt
        exact (lt_irrefl (0 : Ordinal.{u}) hlt).elim
      · refine ⟨fun _ ↦ ?_, fun _ ↦ Sum.Lex.sep _ _⟩
        change x.val < y.val
        rw [hx]
        exact pos_iff_ne_zero.mpr hy
      · refine ⟨fun h ↦ (Sum.lex_inr_inl h).elim, fun hlt ↦ ?_⟩
        change x.val < y.val at hlt
        rw [hy] at hlt
        exact (not_lt_of_ge zero_le hlt).elim
      · simp only [Sum.lex_inr_inr]
        rfl
    have hEmb : (· < · : T → T → Prop) ↪r SumRel := ⟨⟨φ, hφInj⟩, hφRel _ _⟩
    have hSumType : Ordinal.type SumRel = 1 + Ordinal.type (· < · : S → S → Prop) := by
      rw [Ordinal.type_sum_lex r0 (· < · : S → S → Prop)]
      simp [r0, U1]
    calc Ordinal.type (· < · : T → T → Prop)
      _ ≤ Ordinal.type SumRel := Ordinal.type_le_iff'.mpr ⟨hEmb⟩
      _ = 1 + Ordinal.type (· < · : S → S → Prop) := hSumType
      _ ≤ 1 + Ordinal.lift.{u + 1} μ := add_le_add_right hS 1
      _ = Ordinal.lift.{u + 1} (1 + μ) := by simp
      _ = Ordinal.lift.{u + 1} μ := by rw [Ordinal.one_add_of_omega0_le hω]

/-- Interval-partition helper for a subset `D` containing `0`: for any limit ordinal `γ` that is
not a limit point of `D`, `d := sSup (D ∩ Set.Iio γ) < γ`, and when `u := sInf {x ∈ D | γ ≤ x}` is
attained in `D`, no element of `D` lies in `(d, u)`, so every `β ∈ (d, γ)` shares the same `d` and
`u` and is not a limit point of `D`. -/
private lemma interval_partition_step {D : Set Ordinal.{u}} {γ : Ordinal.{u}}
    (h0D : 0 ∈ D) (hγlim : Order.IsSuccLimit γ) (hnot : ¬ Ordinal.IsLimitPoint D γ)
    (hne : {x ∈ D | γ ≤ x}.Nonempty) :
    let d := sSup (D ∩ Set.Iio γ)
    let u := sInf {x ∈ D | γ ≤ x}
    d < γ ∧ u ∈ D ∧ γ ≤ u ∧
      ∀ β, d < β → β < γ →
        ¬ Ordinal.IsLimitPoint D β ∧
        sSup (D ∩ Set.Iio β) = d ∧
        sInf {x ∈ D | β ≤ x} = u := by
  have hbdd : BddAbove (D ∩ Set.Iio γ) := ⟨γ, fun _ hx ↦ (Set.mem_Iio.mp hx.2).le⟩
  have hne_d : (D ∩ Set.Iio γ).Nonempty := ⟨0, h0D, Set.mem_Iio.mpr hγlim.pos⟩
  have hd_le : sSup (D ∩ Set.Iio γ) ≤ γ := csSup_le hne_d fun _ hx ↦ (Set.mem_Iio.mp hx.2).le
  have hd_lt : sSup (D ∩ Set.Iio γ) < γ := lt_of_le_of_ne hd_le fun hEq ↦ hnot
    (Ordinal.isLimitPoint_iff.mpr ⟨hγlim.pos, fun ξ hξ ↦ by
      have hnot_ub : ¬ ξ ∈ upperBounds (D ∩ Set.Iio γ) := fun hub ↦
        (hEq ▸ hξ).not_ge (csSup_le hne_d hub)
      rw [mem_upperBounds] at hnot_ub
      push Not at hnot_ub
      obtain ⟨η, ⟨hηD, hηγ⟩, hξη⟩ := hnot_ub
      exact ⟨η, hηD, hξη, Set.mem_Iio.mp hηγ⟩⟩)
  obtain ⟨huD, hγu⟩ := csInf_mem hne
  have hgap : ∀ x ∈ D, x < sInf {x ∈ D | γ ≤ x} → x ≤ sSup (D ∩ Set.Iio γ) := fun x hxD hxu ↦ by
    have hxγ : x < γ := lt_of_not_ge fun hγx ↦ hxu.not_ge (csInf_le' ⟨hxD, hγx⟩)
    exact le_csSup hbdd ⟨hxD, Set.mem_Iio.mpr hxγ⟩
  refine ⟨hd_lt, huD, hγu, fun β hdβ hβγ ↦ ?_⟩
  have hInterEq : D ∩ Set.Iio β = D ∩ Set.Iio γ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iio]
    exact ⟨fun ⟨hxD, hxβ⟩ ↦ ⟨hxD, hxβ.trans hβγ⟩,
      fun ⟨hxD, hxγ⟩ ↦ ⟨hxD, (hgap x hxD (hxγ.trans_le hγu)).trans_lt hdβ⟩⟩
  have hnotβ : ¬ Ordinal.IsLimitPoint D β := fun hLimβ ↦ by
    obtain ⟨_, hacc⟩ := Ordinal.isLimitPoint_iff.mp hLimβ
    obtain ⟨η, hηD, hdη, hηβ⟩ := hacc _ hdβ
    exact hdη.not_ge (hgap η hηD ((hηβ.trans hβγ).trans_le hγu))
  have hUpperEq : {x ∈ D | β ≤ x} = {x ∈ D | γ ≤ x} := by
    ext x
    change (x ∈ D ∧ β ≤ x) ↔ (x ∈ D ∧ γ ≤ x)
    refine ⟨fun ⟨hxD, hβx⟩ ↦ ⟨hxD, ?_⟩, fun ⟨hxD, hγx⟩ ↦ ⟨hxD, hβγ.le.trans hγx⟩⟩
    by_contra hlt
    exact (hdβ.trans_le hβx).not_ge (hgap x hxD ((not_le.mp hlt).trans_le hγu))
  exact ⟨hnotβ, congrArg sSup hInterEq, congrArg sInf hUpperEq⟩

/-- **Bounded Coherent Small Clubs below `(Order.succ κ).ord`**: for every infinite cardinal `κ` and
every ordinal `δ < (Order.succ κ).ord`, there exists `B : Ordinal.{u} → Set Ordinal.{u}` assigning
to every limit ordinal `γ ≤ δ` a closed unbounded subset `B γ ⊆ Set.Iio γ` of order type at most
`κ.ord` coherent at all limit points `β < γ`. -/
theorem exists_coherent_clubs_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {δ : Ordinal.{u}}
    (hδ : δ < (Order.succ κ).ord) :
    ∃ B : Ordinal.{u} → Set Ordinal.{u},
      ∀ γ ≤ δ, Order.IsSuccLimit γ →
        B γ ⊆ Set.Iio γ ∧
        (∀ ξ < γ, ∃ η ∈ B γ, ξ ≤ η) ∧
        (∀ β < γ, Ordinal.IsLimitPoint (B γ) β → β ∈ B γ) ∧
        Ordinal.type (· < · : B γ → B γ → Prop) ≤ Ordinal.lift.{u + 1} κ.ord ∧
        ∀ β < γ, Ordinal.IsLimitPoint (B γ) β → B β = B γ ∩ Set.Iio β := by
  classical
  let Motive : Ordinal.{u} → Prop := fun x ↦ x < (Order.succ κ).ord →
    ∃ B : Ordinal.{u} → Set Ordinal.{u},
      ∀ γ ≤ x, Order.IsSuccLimit γ →
        B γ ⊆ Set.Iio γ ∧
        (∀ ξ < γ, ∃ η ∈ B γ, ξ ≤ η) ∧
        (∀ β < γ, Ordinal.IsLimitPoint (B γ) β → β ∈ B γ) ∧
        Ordinal.type (· < · : B γ → B γ → Prop) ≤ Ordinal.lift.{u + 1} κ.ord ∧
        ∀ β < γ, Ordinal.IsLimitPoint (B γ) β → B β = B γ ∩ Set.Iio β
  refine WellFoundedLT.induction (motive := Motive) δ (fun δ ih hδ ↦ ?_) hδ
  rcases Ordinal.zero_or_succ_or_isSuccLimit δ with rfl | ⟨δ₀, hEq⟩ | hδlim
  · exact ⟨fun _ ↦ ∅, fun γ hγ0 hlim ↦ (hlim.ne_bot (nonpos_iff_eq_zero.mp hγ0)).elim⟩
  · have hδ₀lt : δ₀ < δ := hEq ▸ Order.lt_succ δ₀
    obtain ⟨B₀, hB₀⟩ := ih δ₀ hδ₀lt (hδ₀lt.trans hδ)
    refine ⟨B₀, fun γ hγδ hγlim ↦ hB₀ γ ?_ hγlim⟩
    rw [← hEq] at hγδ
    exact Order.le_of_lt_succ (lt_of_le_of_ne hγδ fun hEq' ↦
      Order.not_isSuccLimit_succ δ₀ (hEq' ▸ hγlim))
  · obtain ⟨D₀, hD₀sub, hD₀unb, hD₀cl, hD₀otp, _⟩ := Ordinal.exists_club_subset_Iio_ord_cof hδlim
    let D : Set Ordinal.{u} := insert 0 D₀
    have h0D : (0 : Ordinal.{u}) ∈ D := Set.mem_insert 0 D₀
    have hDsub : ∀ x ∈ D, x < δ := fun x hx ↦
      (Set.mem_insert_iff.mp hx).elim (fun h ↦ h ▸ hδlim.pos) (fun h ↦ Set.mem_Iio.mp (hD₀sub h))
    have hDunb : ∀ ξ < δ, ∃ η ∈ D, ξ ≤ η := fun ξ hξ ↦
      let ⟨η, hη, hle⟩ := hD₀unb ξ hξ; ⟨η, Set.mem_insert_of_mem 0 hη, hle⟩
    have hDcl : ∀ β < δ, Ordinal.IsLimitPoint D β → β ∈ D := fun β hβ hLim ↦
      Set.mem_insert_of_mem 0 (hD₀cl β hβ (isLimitPoint_insert_zero_iff.mp hLim))
    have hcof_le_κ : δ.cof.ord ≤ κ.ord :=
      ord_le_ord.mpr ((Ordinal.cof_le_card δ).trans (Order.le_of_lt_succ (lt_ord.mp hδ)))
    have hωκ : Ordinal.omega0 ≤ κ.ord := by rw [← ord_aleph0, ord_le_ord]; exact hκ
    have hDotp : Ordinal.type (· < · : D → D → Prop) ≤ Ordinal.lift.{u + 1} κ.ord :=
      type_insert_zero_le_of_omega0_le hωκ (hD₀otp.trans_le (Ordinal.lift_le.mpr hcof_le_κ))
    let d : Ordinal.{u} → Ordinal.{u} := fun γ ↦ sSup (D ∩ Set.Iio γ)
    let u : Ordinal.{u} → Ordinal.{u} := fun γ ↦ sInf {x ∈ D | γ ≤ x}
    have hne_u : ∀ {γ : Ordinal.{u}}, γ ≤ δ → ¬ Ordinal.IsLimitPoint D γ →
        {x ∈ D | γ ≤ x}.Nonempty := fun {γ} hγδ hnot ↦ by
      have hγlt : γ < δ := lt_of_le_of_ne hγδ fun hEq ↦ hnot
        (hEq ▸ Ordinal.isLimitPoint_iff.mpr ⟨hδlim.pos, fun ξ hξ ↦
          let ⟨η, hη, hle⟩ := hDunb (ξ + 1) (hδlim.add_one_lt hξ)
          ⟨η, hη, (lt_add_one ξ).trans_le hle, hDsub η hη⟩⟩)
      obtain ⟨η, hηD, hγη⟩ := hDunb γ hγlt
      exact ⟨η, hηD, hγη⟩
    let ihSys : Ordinal.{u} → Ordinal.{u} → Set Ordinal.{u} := fun x ↦
      if hx : x < δ then Classical.choose (ih x hx (hx.trans hδ)) else fun _ ↦ ∅
    let B : Ordinal.{u} → Set Ordinal.{u} := fun γ ↦
      if Ordinal.IsLimitPoint D γ then D ∩ Set.Iio γ else ihSys (u γ) γ ∩ Set.Ioi (d γ)
    refine ⟨B, fun γ hγδ hγlim ↦ ?_⟩
    by_cases hL : Ordinal.IsLimitPoint D γ
    · have hBγ : B γ = D ∩ Set.Iio γ := by simp only [B, hL, ↓reduceIte]
      rw [hBγ]
      obtain ⟨_, hLacc⟩ := Ordinal.isLimitPoint_iff.mp hL
      refine ⟨fun _ hx ↦ hx.2,
        fun ξ hξ ↦ let ⟨η, hηD, hξη, hηγ⟩ := hLacc ξ hξ
          ⟨η, ⟨hηD, Set.mem_Iio.mpr hηγ⟩, hξη.le⟩,
        fun β hβγ hβlim ↦ ⟨hDcl β (hβγ.trans_le hγδ)
          (isLimitPoint_mono Set.inter_subset_left hβlim), Set.mem_Iio.mpr hβγ⟩,
        (type_le_of_subset Set.inter_subset_left).trans hDotp,
        fun β hβγ hβlim ↦ ?_⟩
      have hLimD : Ordinal.IsLimitPoint D β := isLimitPoint_mono Set.inter_subset_left hβlim
      have hBβ : B β = D ∩ Set.Iio β := by simp only [B, hLimD, ↓reduceIte]
      rw [hBβ]
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iio]
      exact ⟨fun ⟨hxD, hxβ⟩ ↦ ⟨⟨hxD, hxβ.trans hβγ⟩, hxβ⟩, fun ⟨⟨hxD, _⟩, hxβ⟩ ↦ ⟨hxD, hxβ⟩⟩
    · obtain ⟨hdlt, huD, hγu, hInv⟩ := interval_partition_step h0D hγlim hL (hne_u hγδ hL)
      have huδ : u γ < δ := hDsub (u γ) huD
      have hih_eq : ihSys (u γ) = Classical.choose (ih (u γ) huδ (huδ.trans hδ)) := by
        simp only [ihSys, huδ, ↓reduceDIte]
      obtain ⟨hBusub, hBuunb, hBucl, hBuotp, hBucoh⟩ :=
        hih_eq ▸ Classical.choose_spec (ih (u γ) huδ (huδ.trans hδ)) γ hγu hγlim
      have hBγ : B γ = ihSys (u γ) γ ∩ Set.Ioi (d γ) := by simp only [B, hL, ↓reduceIte]
      rw [hBγ]
      refine ⟨fun _ hx ↦ hBusub hx.1, ?_, ?_,
        (type_le_of_subset Set.inter_subset_left).trans hBuotp, ?_⟩
      · intro ξ hξ
        obtain ⟨η, hηBu, hle⟩ := hBuunb (max ξ (d γ + 1)) (max_lt hξ (hγlim.add_one_lt hdlt))
        exact ⟨η, ⟨hηBu, Set.mem_Ioi.mpr ((lt_add_one (d γ)).trans_le
          ((le_max_right _ _).trans hle))⟩, (le_max_left _ _).trans hle⟩
      · intro β hβγ hβlim
        obtain ⟨hβ0, hβacc⟩ := Ordinal.isLimitPoint_iff.mp hβlim
        obtain ⟨η₀, hη₀, _, hη₀β⟩ := hβacc 0 hβ0
        exact ⟨hBucl β hβγ (isLimitPoint_mono Set.inter_subset_left hβlim),
          Set.mem_Ioi.mpr ((Set.mem_Ioi.mp hη₀.2).trans hη₀β)⟩
      · intro β hβγ hβlim
        obtain ⟨hβ0, hβacc⟩ := Ordinal.isLimitPoint_iff.mp hβlim
        obtain ⟨η₀, hη₀, _, hη₀β⟩ := hβacc 0 hβ0
        have hdβ : d γ < β := (Set.mem_Ioi.mp hη₀.2).trans hη₀β
        obtain ⟨hnotβ, hdEq, huEq⟩ := hInv β hdβ hβγ
        have hBβ : B β = ihSys (u γ) β ∩ Set.Ioi (d γ) := by
          simp only [B, hnotβ, ↓reduceIte, d, u, hdEq, huEq]
        rw [hBβ, hBucoh β hβγ (isLimitPoint_mono Set.inter_subset_left hβlim)]
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioi]; tauto

end PaperLib.Cardinal

namespace PaperLib.ZFSet

open _root_.ZFSet PaperLib.ZFClass

/-- If `α` is multiplicatively indecomposable and not regular in $L$, then `α` is singularized at
some successor Jensen level `jensen (β' + 1)`. -/
private lemma exists_not_isRegularInJensen_succ_of_not_isInnerModelRegular
    {α : Ordinal.{u}} (hM : Ordinal.IsMultIndec α)
    (hNotReg : ¬ constructibleClass.{u}.IsInnerModelRegularCardinal α) :
    ∃ β' : Ordinal.{u}, ¬ IsRegularInJensen α (β' + 1) := by
  have hωα : Ordinal.omega0 ≤ α := hM.1.le
  have hex_cof : ∃ γ < α, ∃ f ∈ constructibleClass.{u},
      IsFunc γ.toZFSet α.toZFSet f ∧
      ∀ b ∈ α.toZFSet, ∃ a ∈ γ.toZFSet, ∃ c ∈ α.toZFSet, pair a c ∈ f ∧ (b = c ∨ b ∈ c) := by
    by_cases hCard : constructibleClass.{u}.IsInnerModelCardinal α
    · by_contra hno
      exact hNotReg (ZFClass.isInnerModelRegularCardinal_iff.mpr
        ⟨hωα, hCard, fun γ hγ ⟨f, hfL, hfF, hfC⟩ ↦ hno ⟨γ, hγ, f, hfL, hfF, hfC⟩⟩)
    · rw [ZFClass.isInnerModelCardinal_iff] at hCard
      push Not at hCard
      obtain ⟨γ, hγα, f, hfL, hfBij⟩ := hCard (toZFSet_mem_constructibleClass α)
      obtain ⟨hfFunc, _, hfSurj⟩ := isZFBijection_iff.mp hfBij
      exact ⟨γ, hγα, f, hfL, hfFunc,
        fun b hb ↦ let ⟨a, ha, hp⟩ := hfSurj b hb; ⟨a, ha, b, hb, hp, Or.inl rfl⟩⟩
  obtain ⟨γ, hγα, f, hfL, hfFunc, hfCof⟩ := hex_cof
  obtain ⟨β', hfβ'⟩ := mem_jensenClass_iff.mp (constructibleClass_eq_jensenClass_aux ▸ hfL)
  refine ⟨β', fun hRegJ ↦ hRegJ γ.toZFSet
    (toZFSet_mem_jensen_iff.mpr (hM.omega0_mul_eq.symm ▸ hγα))
    f (jensen_subset_of_le (Order.le_succ β') hfβ')
    ⟨fun x hx _ _ _ _ hp1 hp2 ↦ (hfFunc.2 x hx).unique hp1 hp2,
      fun ξ hξ ↦ let ⟨x, hx, ζ, hζ, hp, hle⟩ := hfCof ξ hξ; ⟨x, hx, ζ, hζ, hle, hp⟩⟩⟩

/-- Every ordinal `< (Order.succ κ).ord` (`ℵ₀ ≤ κ`) is strictly bounded by a multiplicatively
indecomposable ordinal `< (Order.succ κ).ord`. -/
private lemma exists_multIndec_gt_lt_ord_succ {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    {ξ : Ordinal.{u}} (hξ : ξ < (Order.succ κ).ord) :
    ∃ m < (Order.succ κ).ord, ξ < m ∧ Ordinal.IsMultIndec m := by
  have hinf : ℵ₀ ≤ Order.succ κ := hκ.trans (Order.le_succ κ)
  have hlim : Order.IsSuccLimit (Order.succ κ).ord := Cardinal.isSuccLimit_ord hinf
  have hωlt : Ordinal.omega0 < (Order.succ κ).ord := by
    rw [← Cardinal.ord_aleph0, Cardinal.ord_lt_ord]; exact hκ.trans_lt (Order.lt_succ κ)
  have hP : Ordinal.IsPrincipal (· ^ ·) (Order.succ κ).ord := Ordinal.isPrincipal_opow_ord hinf
  let m : Ordinal.{u} := Ordinal.omega0 ^ (Ordinal.omega0 ^ (ξ + 1))
  have hm_lt : m < (Order.succ κ).ord := hP hωlt (hP hωlt (hlim.add_one_lt hξ))
  have hξ_lt_m : ξ < m :=
    (lt_add_one ξ).trans_le ((Ordinal.right_le_opow _ Ordinal.one_lt_omega0).trans
      (Ordinal.right_le_opow _ Ordinal.one_lt_omega0))
  exact ⟨m, hm_lt, hξ_lt_m,
    Ordinal.isMultIndec_iff_exists_opow_opow.mpr ⟨ξ + 1, Order.bot_lt_succ ξ, rfl⟩⟩

/-- At any ordinal `α` of countable cofinality (`α.cof = ℵ₀`) that is a limit point of `G`, there
exists a strictly increasing `ℕ`-sequence in `G ∩ Set.Iio α` cofinal in `α`. -/
private lemma exists_cofinal_nat_seq_in_set {G : Set Ordinal.{u}} {α : Ordinal.{u}}
    (hcof : α.cof = ℵ₀) (hLim : Ordinal.IsLimitPoint G α) :
    ∃ g : ℕ → Ordinal.{u}, StrictMono g ∧ (∀ n, g n < α ∧ g n ∈ G) ∧ ∀ ξ < α, ∃ n, ξ ≤ g n := by
  classical
  obtain ⟨f, hf⟩ := Ordinal.exists_isFundamentalSeq (hcof ▸ Cardinal.ord_aleph0)
  obtain ⟨_, hacc⟩ := Ordinal.isLimitPoint_iff.mp hLim
  have hStep : ∀ ξ < α, ∃ η, η < α ∧ η ∈ G ∧ ξ < η := fun ξ hξ ↦
    let ⟨η, hηG, hξη, hηα⟩ := hacc ξ hξ; ⟨η, hηα, hηG, hξη⟩
  let fNat : ℕ → Ordinal.{u} := fun k ↦
    (f ⟨(k : Ordinal.{u}), Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 k)⟩).val
  have hfNat_lt : ∀ k, fNat k < α := fun k ↦
    Set.mem_Iio.mp (f ⟨(k : Ordinal.{u}), Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 k)⟩).property
  let g0 : {η : Ordinal.{u} // η < α ∧ η ∈ G} :=
    let p := hStep (fNat 0) (hfNat_lt 0)
    ⟨Classical.choose p, (Classical.choose_spec p).1, (Classical.choose_spec p).2.1⟩
  let gStep : ℕ → {η : Ordinal.{u} // η < α ∧ η ∈ G} → {η : Ordinal.{u} // η < α ∧ η ∈ G} :=
    fun n prev ↦
      let p := hStep (max prev.val (fNat (n + 1))) (max_lt prev.property.1 (hfNat_lt (n + 1)))
      ⟨Classical.choose p, (Classical.choose_spec p).1, (Classical.choose_spec p).2.1⟩
  let gAux := Nat.rec (motive := fun _ ↦ {η : Ordinal.{u} // η < α ∧ η ∈ G}) g0 gStep
  let g : ℕ → Ordinal.{u} := fun n ↦ (gAux n).val
  have hg_lt_succ : ∀ n, g n < g (n + 1) := fun n ↦
    (le_max_left _ _).trans_lt (Classical.choose_spec
      (hStep (max (gAux n).val (fNat (n + 1))) (max_lt (gAux n).property.1 (hfNat_lt (n + 1))))).2.2
  have hg_ge_f : ∀ n : ℕ, fNat n ≤ g n := fun n ↦ by
    cases n with
    | zero => exact (Classical.choose_spec (hStep (fNat 0) (hfNat_lt 0))).2.2.le
    | succ m =>
      exact ((le_max_right _ _).trans_lt (Classical.choose_spec (hStep
        (max (gAux m).val (fNat (m + 1))) (max_lt (gAux m).property.1 (hfNat_lt (m + 1))))).2.2).le
  refine ⟨g, strictMono_nat_of_lt_succ hg_lt_succ, fun n ↦ (gAux n).property, fun ξ hξ ↦ ?_⟩
  obtain ⟨_, ⟨i, rfl⟩, hle⟩ := hf.isCofinal_range ⟨ξ, Set.mem_Iio.mpr hξ⟩
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp (Set.mem_Iio.mp i.property)
  rw [show i = ⟨(n : Ordinal.{u}), Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 n)⟩ from
    Subtype.ext hn] at hle
  exact ⟨n, (show ξ ≤ fNat n from hle).trans (hg_ge_f n)⟩

/-- Inside any unbounded subset `A ⊆ (Order.succ κ).ord` (`ℵ₀ ≤ κ`), every ordinal
`ξ < (Order.succ κ).ord` is dominated by a multiplicatively indecomposable limit point `η` of `A`
with `κ.ord < η < (Order.succ κ).ord`. -/
private lemma exists_multIndec_limitPoint_in_club {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    {A : Set Ordinal.{u}}
    (hA_unb : ∀ ξ < (Order.succ κ).ord, ∃ a < (Order.succ κ).ord, ξ ≤ a ∧ a ∈ A)
    {ξ : Ordinal.{u}} (hξ : ξ < (Order.succ κ).ord) :
    ∃ η : Ordinal.{u}, κ.ord < η ∧ η < (Order.succ κ).ord ∧
      Ordinal.IsLimitPoint A η ∧ Ordinal.IsMultIndec η ∧ ξ ≤ η := by
  classical
  have hLam_reg_V : (Order.succ κ).IsRegular := Cardinal.isRegular_succ hκ
  have hLam_lim : Order.IsSuccLimit (Order.succ κ).ord :=
    Cardinal.isSuccLimit_ord hLam_reg_V.aleph0_le
  have hκ_lt_Lam : κ.ord < (Order.succ κ).ord := Cardinal.ord_lt_ord.mpr (Order.lt_succ κ)
  have hStep : ∀ ζ < (Order.succ κ).ord,
      ∃ a ∈ A, ∃ m < (Order.succ κ).ord, ζ < a ∧ a < m ∧ Ordinal.IsMultIndec m := fun ζ hζ ↦ by
    obtain ⟨a, haLam, hζ1a, haA⟩ := hA_unb (ζ + 1) (hLam_lim.add_one_lt hζ)
    obtain ⟨m, hmLam, ham, hmM⟩ := exists_multIndec_gt_lt_ord_succ hκ haLam
    exact ⟨a, haA, m, hmLam, (lt_add_one ζ).trans_le hζ1a, ham, hmM⟩
  let s : ℕ → {z : Ordinal.{u} // z < (Order.succ κ).ord} :=
    Nat.rec (motive := fun _ ↦ {z : Ordinal.{u} // z < (Order.succ κ).ord})
      ⟨max ξ (κ.ord + 1), max_lt hξ (hLam_lim.add_one_lt hκ_lt_Lam)⟩
      (fun _ prev ↦
        let p := hStep prev.val prev.property
        let q := Classical.choose_spec p
        ⟨Classical.choose q.2, (Classical.choose_spec q.2).1⟩)
  let aSeq : ℕ → Ordinal.{u} := fun n ↦ Classical.choose (hStep (s n).val (s n).property)
  have ha_spec : ∀ n, aSeq n ∈ A ∧ (s n).val < aSeq n ∧ aSeq n < (s (n + 1)).val ∧
      Ordinal.IsMultIndec (s (n + 1)).val := fun n ↦ by
    have p_spec := Classical.choose_spec (hStep (s n).val (s n).property)
    have q_spec := Classical.choose_spec p_spec.2
    exact ⟨p_spec.1, q_spec.2.1, q_spec.2.2.1, q_spec.2.2.2⟩
  have hs_strict : StrictMono (fun n : ℕ ↦ (s n).val) :=
    strictMono_nat_of_lt_succ fun n ↦ (ha_spec n).2.1.trans (ha_spec n).2.2.1
  let η : Ordinal.{u} := ⨆ k : ULift.{u} ℕ, (s k.down).val
  have hη_lt_Lam : η < (Order.succ κ).ord := by
    refine Ordinal.iSup_lt_of_lt_cof ?_ (fun k ↦ (s k.down).property)
    rw [hLam_reg_V.cof_ord, Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
    exact hκ.trans_lt (Order.lt_succ κ)
  have hs_le_η : ∀ n : ℕ, (s n).val ≤ η :=
    fun n ↦ Ordinal.le_iSup (fun k : ULift.{u} ℕ ↦ (s k.down).val) (ULift.up n)
  have hη_pos : 0 < η :=
    zero_le.trans_lt ((ha_spec 0).2.1.trans_le ((ha_spec 0).2.2.1.le.trans (hs_le_η 1)))
  have hlt : ∀ δ < η, ∃ n : ℕ, δ < (s n).val := fun δ hδη ↦ by
    have hnot : ¬ η ≤ δ := hδη.not_ge
    rw [Ordinal.iSup_le_iff] at hnot; push Not at hnot
    obtain ⟨⟨n⟩, hn⟩ := hnot; exact ⟨n, hn⟩
  have hLimA : Ordinal.IsLimitPoint A η := Ordinal.isLimitPoint_iff.mpr ⟨hη_pos, fun δ hδη ↦
    let ⟨n, hn⟩ := hlt δ hδη
    ⟨aSeq n, (ha_spec n).1, hn.trans (ha_spec n).2.1, (ha_spec n).2.2.1.trans_le (hs_le_η (n + 1))⟩⟩
  let MSet : Set Ordinal.{u} := {z : Ordinal.{u} | Ordinal.IsMultIndec z}
  have hLimM : Ordinal.IsLimitPoint MSet η := Ordinal.isLimitPoint_iff.mpr ⟨hη_pos, fun δ hδη ↦
    let ⟨n, hn⟩ := hlt δ hδη
    ⟨(s (n + 1)).val, (ha_spec n).2.2.2, hn.trans (hs_strict (Nat.lt_succ_self n)),
      (hs_strict (Nat.lt_succ_self (n + 1))).trans_le (hs_le_η (n + 2))⟩⟩
  exact ⟨η, ((lt_add_one κ.ord).trans_le (le_max_right ξ (κ.ord + 1))).trans_le (hs_le_η 0),
    hη_lt_Lam, hLimA, (Ordinal.isMultIndecLim_of_isLimitPoint (fun _ hz ↦ hz) hLimM).1,
    (le_max_left ξ (κ.ord + 1)).trans (hs_le_η 0)⟩

/-- When `(Order.succ κ).ord` is not weakly Mahlo in $L$ (`ℵ₀ ≤ κ`), there is a closed unbounded
subset `G ⊆ (κ.ord, (Order.succ κ).ord)` of multiplicatively indecomposable ordinals none of which
is a regular cardinal in $L$. -/
private lemma exists_indec_club_avoiding_innerRegular {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hnot : ¬ IsInnerModelWeaklyMahlo constructibleClass.{u} (Order.succ κ).ord) :
    ∃ G : Set Ordinal.{u},
      (∀ η ∈ G, κ.ord < η) ∧ (∀ η ∈ G, η < (Order.succ κ).ord) ∧
      (∀ η ∈ G, Ordinal.IsMultIndec η) ∧ (∀ ξ < (Order.succ κ).ord, ∃ η ∈ G, ξ ≤ η) ∧
      (∀ β < (Order.succ κ).ord, Ordinal.IsLimitPoint G β → β ∈ G) ∧
      ∀ η ∈ G, ¬ constructibleClass.{u}.IsInnerModelRegularCardinal η := by
  have hωLam : Ordinal.omega0 < (Order.succ κ).ord :=
    ((Cardinal.ord_aleph0.symm ▸ Cardinal.ord_le_ord.mpr hκ)).trans_lt
      (Cardinal.ord_lt_ord.mpr (Order.lt_succ κ))
  have hLam_reg_L : constructibleClass.{u}.IsInnerModelRegularCardinal (Order.succ κ).ord :=
    ZFClass.isInnerModelRegularCardinal_ord_of_isRegular (Cardinal.isRegular_succ hκ)
      (toZFSet_mem_constructibleClass _)
  rw [ZFClass.isInnerModelWeaklyMahlo_iff] at hnot
  push Not at hnot
  obtain ⟨c, _, _, hc_unb, hc_cl, hc_noreg⟩ := hnot hωLam hLam_reg_L
  let A : Set Ordinal.{u} := {ξ : Ordinal.{u} | ξ < (Order.succ κ).ord ∧ ξ.toZFSet ∈ c}
  have hA_mem : ∀ {ξ : Ordinal.{u}}, ξ ∈ A ↔ ξ < (Order.succ κ).ord ∧ ξ.toZFSet ∈ c :=
    fun {_} ↦ Iff.rfl
  have hA_cl : ∀ β < (Order.succ κ).ord, Ordinal.IsLimitPoint A β → β ∈ A := fun β hβ hLim ↦
    ⟨hβ, hc_cl β hβ (Cardinal.isLimitPoint_mono (fun _ hη ↦ (hA_mem.mp hη).2) hLim)⟩
  let G : Set Ordinal.{u} := {η : Ordinal.{u} |
    κ.ord < η ∧ η < (Order.succ κ).ord ∧ Ordinal.IsLimitPoint A η ∧ Ordinal.IsMultIndec η}
  have hG_mem : ∀ {η : Ordinal.{u}}, η ∈ G ↔
      κ.ord < η ∧ η < (Order.succ κ).ord ∧ Ordinal.IsLimitPoint A η ∧ Ordinal.IsMultIndec η :=
    fun {_} ↦ Iff.rfl
  have hG_sub_A : G ⊆ A := fun η hη ↦ hA_cl η (hG_mem.mp hη).2.1 (hG_mem.mp hη).2.2.1
  refine ⟨G, fun _ hη ↦ (hG_mem.mp hη).1, fun _ hη ↦ (hG_mem.mp hη).2.1,
    fun _ hη ↦ (hG_mem.mp hη).2.2.2, ?_, ?_,
    fun η hη ↦ hc_noreg η (hG_mem.mp hη).2.1 (hA_mem.mp (hG_sub_A hη)).2⟩
  · intro ξ hξ
    obtain ⟨η, h1, h2, h3, h4, h5⟩ := exists_multIndec_limitPoint_in_club hκ
      (fun ζ hζ ↦ let ⟨a, ha1, ha2, ha3⟩ := hc_unb ζ hζ; ⟨a, ha1, ha2, hA_mem.mpr ⟨ha1, ha3⟩⟩) hξ
    exact ⟨η, hG_mem.mpr ⟨h1, h2, h3, h4⟩, h5⟩
  · intro β hβ hLim
    obtain ⟨hβ0, hacc⟩ := Ordinal.isLimitPoint_iff.mp hLim
    obtain ⟨η₀, hη₀, _, hη₀β⟩ := hacc 0 hβ0
    exact hG_mem.mpr ⟨(hG_mem.mp hη₀).1.trans hη₀β, hβ, Cardinal.isLimitPoint_mono hG_sub_A hLim,
      (Ordinal.isMultIndecLim_of_isLimitPoint (fun _ hη ↦ (hG_mem.mp hη).2.2.2) hLim).1⟩

private def devlinUnbSq (G : Set Ordinal.{u}) (α : Ordinal.{u}) : Prop :=
  ∀ ξ < α, ∃ η ∈ squareClub α ∩ G, ξ ≤ η

private lemma devlin_cof_aleph0_of_not_unbSq {κ : Cardinal.{u}} {G : Set Ordinal.{u}}
    (hG_indec : ∀ η ∈ G, Ordinal.IsMultIndec η)
    (hG_cl : ∀ β < (Order.succ κ).ord, Ordinal.IsLimitPoint G β → β ∈ G)
    (hG_noreg : ∀ η ∈ G, ¬ constructibleClass.{u}.IsInnerModelRegularCardinal η)
    {α : Ordinal.{u}} (hαLam : α < (Order.succ κ).ord)
    (hLimG : Ordinal.IsLimitPoint G α) (hNotUnb : ¬ devlinUnbSq G α) : α.cof = ℵ₀ := by
  have hML : Ordinal.IsMultIndecLim α := Ordinal.isMultIndecLim_of_isLimitPoint hG_indec hLimG
  obtain ⟨hSqSub, _, hSqUnb, hSqCl, _, _⟩ := squareClub_spec hML
    (exists_not_isRegularInJensen_succ_of_not_isInnerModelRegular hML.1
      (hG_noreg α (hG_cl α hαLam hLimG)))
  by_contra hcof_ne
  have hcof_toType : Order.cof α.ToType ≠ ℵ₀ := by rwa [Ordinal.cof_toType]
  have hC1 : IsClub {x : α.ToType | ((Ordinal.ToType.mk (o := α)).symm x).val ∈ squareClub α} :=
    (Cardinal.isClub_toType_iff_ordinal_club hSqSub).mpr ⟨hSqUnb, hSqCl⟩
  obtain ⟨_, hGacc⟩ := Ordinal.isLimitPoint_iff.mp hLimG
  have hC2 : IsClub {x : α.ToType |
      ((Ordinal.ToType.mk (o := α)).symm x).val ∈ G ∩ Set.Iio α} :=
    (Cardinal.isClub_toType_iff_ordinal_club Set.inter_subset_right).mpr
      ⟨fun ξ hξ ↦ let ⟨η, hηG, hξη, hηα⟩ := hGacc ξ hξ
        ⟨η, ⟨hηG, Set.mem_Iio.mpr hηα⟩, hξη.le⟩,
        fun β hβα hLimβ ↦ ⟨hG_cl β (hβα.trans hαLam)
          (Cardinal.isLimitPoint_mono Set.inter_subset_left hLimβ), Set.mem_Iio.mpr hβα⟩⟩
  refine hNotUnb fun ξ hξ ↦ ?_
  obtain ⟨y, ⟨hy1, hy2⟩, hle⟩ :=
    (hC1.inter hcof_toType hC2).isCofinal (Ordinal.ToType.mk ⟨ξ, Set.mem_Iio.mpr hξ⟩)
  exact ⟨((Ordinal.ToType.mk (o := α)).symm y).val, ⟨hy1, hy2.1⟩,
    by simpa using Subtype.coe_le_coe.mpr ((Ordinal.ToType.mk (o := α)).symm.le_iff_le.mpr hle)⟩

private noncomputable def devlinEI (κ : Cardinal.{u}) (G : Set Ordinal.{u})
    (α : Ordinal.{u}) : Set Ordinal.{u} := by
  classical
  exact if devlinUnbSq G α ∧ α < (Order.succ κ).ord ∧ Ordinal.IsLimitPoint G α then
    squareClub α ∩ G
  else if h : ¬ devlinUnbSq G α ∧ Ordinal.IsLimitPoint G α ∧ α.cof = ℵ₀ then
    Set.range (Classical.choose (exists_cofinal_nat_seq_in_set h.2.2 h.2.1))
  else ∅

private lemma devlinEI_of_unbSq {κ : Cardinal.{u}} {G : Set Ordinal.{u}} {α : Ordinal.{u}}
    (hαLam : α < (Order.succ κ).ord) (hLimG : Ordinal.IsLimitPoint G α)
    (hU : devlinUnbSq G α) : devlinEI κ G α = squareClub α ∩ G := by
  unfold devlinEI; split_ifs with h1
  · rfl
  all_goals exact absurd ⟨hU, hαLam, hLimG⟩ h1

private lemma devlinEI_of_not_unbSq {κ : Cardinal.{u}} {G : Set Ordinal.{u}} {α : Ordinal.{u}}
    (hLimG : Ordinal.IsLimitPoint G α) (hU : ¬ devlinUnbSq G α) (hcof : α.cof = ℵ₀) :
    devlinEI κ G α = Set.range (Classical.choose (exists_cofinal_nat_seq_in_set hcof hLimG)) := by
  unfold devlinEI; split_ifs with h1 h2
  · exact absurd h1.1 hU
  · rfl
  · exact absurd ⟨hU, hLimG, hcof⟩ h2

private lemma devlin_ei_spec {κ : Cardinal.{u}} {G : Set Ordinal.{u}}
    (hG_indec : ∀ η ∈ G, Ordinal.IsMultIndec η)
    (hG_cl : ∀ β < (Order.succ κ).ord, Ordinal.IsLimitPoint G β → β ∈ G)
    (hG_noreg : ∀ η ∈ G, ¬ constructibleClass.{u}.IsInnerModelRegularCardinal η)
    {α : Ordinal.{u}} (hαLam : α < (Order.succ κ).ord) (hLimG : Ordinal.IsLimitPoint G α) :
    devlinEI κ G α ⊆ G ∩ Set.Iio α ∧
    (∀ ξ < α, ∃ η ∈ devlinEI κ G α, ξ ≤ η) ∧
    (∀ β < α, Ordinal.IsLimitPoint (devlinEI κ G α) β → β ∈ devlinEI κ G α) ∧
    Ordinal.type (· < · : devlinEI κ G α → devlinEI κ G α → Prop) < Ordinal.lift.{u + 1} α ∧
    ∃ τ < α, ∀ β < α, τ < β → Ordinal.IsLimitPoint (devlinEI κ G α) β →
      devlinEI κ G β = devlinEI κ G α ∩ Set.Iio β := by
  have hML : Ordinal.IsMultIndecLim α := Ordinal.isMultIndecLim_of_isLimitPoint hG_indec hLimG
  by_cases hU : devlinUnbSq G α
  · obtain ⟨hSqSub, _, _, hSqCl, hSqOtp, τ, hτα, hSqCoh⟩ := squareClub_spec hML
      (exists_not_isRegularInJensen_succ_of_not_isInnerModelRegular hML.1
        (hG_noreg α (hG_cl α hαLam hLimG)))
    rw [devlinEI_of_unbSq hαLam hLimG hU]
    refine ⟨fun _ hx ↦ ⟨hx.2, hSqSub hx.1⟩, hU,
      fun β hβα hLimβ ↦ ⟨hSqCl β hβα (Cardinal.isLimitPoint_mono Set.inter_subset_left hLimβ),
        hG_cl β (hβα.trans hαLam) (Cardinal.isLimitPoint_mono Set.inter_subset_right hLimβ)⟩,
      (Cardinal.type_le_of_subset Set.inter_subset_left).trans_lt hSqOtp,
      τ, hτα, fun β hβα hτβ hLimβ ↦ ?_⟩
    obtain ⟨_, hβacc⟩ := Ordinal.isLimitPoint_iff.mp hLimβ
    have hSqβEq : squareClub β = squareClub α ∩ Set.Iio β :=
      hSqCoh β hβα hτβ (Cardinal.isLimitPoint_mono Set.inter_subset_left hLimβ)
    have hUnbβ : devlinUnbSq G β := fun ξ hξ ↦
      let ⟨η, ⟨hηSq, hηG⟩, hξη, hηβ⟩ := hβacc ξ hξ
      ⟨η, ⟨hSqβEq ▸ ⟨hηSq, Set.mem_Iio.mpr hηβ⟩, hηG⟩, hξη.le⟩
    rw [devlinEI_of_unbSq (hβα.trans hαLam)
      (Cardinal.isLimitPoint_mono Set.inter_subset_right hLimβ) hUnbβ, hSqβEq]
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iio]; tauto
  · have hcof : α.cof = ℵ₀ :=
      devlin_cof_aleph0_of_not_unbSq hG_indec hG_cl hG_noreg hαLam hLimG hU
    set p := exists_cofinal_nat_seq_in_set hcof hLimG
    obtain ⟨hgStrict, hgMem, hgCof⟩ := Classical.choose_spec p
    rw [devlinEI_of_not_unbSq hLimG hU hcof]
    have hSpec := natSeqClub_spec hML.1.1 hgStrict
      (fun n ↦ ⟨(hgMem n).1, hG_indec _ (hgMem n).2⟩) hgCof
    refine ⟨by rintro _ ⟨n, rfl⟩; exact ⟨(hgMem n).2, Set.mem_Iio.mpr (hgMem n).1⟩,
      hSpec.2.2.1, fun β hβα hLimβ ↦ (hSpec.2.2.2.1 β hβα hLimβ).elim,
      hSpec.2.2.2.2, 0, Ordinal.omega0_pos.trans hML.1.1,
      fun β hβα _ hLimβ ↦ (hSpec.2.2.2.1 β hβα hLimβ).elim⟩

private noncomputable def devlinBad (κ : Cardinal.{u}) (G : Set Ordinal.{u}) (α : Ordinal.{u}) :
    Set Ordinal.{u} :=
  {β : Ordinal.{u} | β < α ∧ κ.ord < β ∧ Ordinal.IsLimitPoint (devlinEI κ G α) β ∧
    devlinEI κ G β ≠ devlinEI κ G α ∩ Set.Iio β}

private noncomputable def devlinDI (κ : Cardinal.{u}) (G : Set Ordinal.{u}) (α : Ordinal.{u}) :
    Set Ordinal.{u} := devlinEI κ G α ∩ Set.Ioi (sSup (devlinBad κ G α))

private lemma devlin_di_spec {κ : Cardinal.{u}} {G : Set Ordinal.{u}}
    (hG_indec : ∀ η ∈ G, Ordinal.IsMultIndec η)
    (hG_cl : ∀ β < (Order.succ κ).ord, Ordinal.IsLimitPoint G β → β ∈ G)
    (hG_noreg : ∀ η ∈ G, ¬ constructibleClass.{u}.IsInnerModelRegularCardinal η)
    {α : Ordinal.{u}} (hαLam : α < (Order.succ κ).ord) (hLimG : Ordinal.IsLimitPoint G α) :
    devlinDI κ G α ⊆ Set.Iio α ∧
    (κ.ord < α → Order.IsSuccLimit α → ∀ ξ < α, ∃ η ∈ devlinDI κ G α, ξ ≤ η) ∧
    (∀ β < α, Ordinal.IsLimitPoint (devlinDI κ G α) β → β ∈ devlinDI κ G α) ∧
    Ordinal.type (· < · : devlinDI κ G α → devlinDI κ G α → Prop) < Ordinal.lift.{u + 1} α ∧
    ∀ β < α, κ.ord < β → Ordinal.IsLimitPoint (devlinDI κ G α) β →
      Ordinal.IsLimitPoint G β ∧ devlinDI κ G β = devlinDI κ G α ∩ Set.Iio β := by
  have hEI := devlin_ei_spec hG_indec hG_cl hG_noreg hαLam hLimG
  have hBad_bdd : ∀ γ : Ordinal.{u}, BddAbove (devlinBad κ G γ) :=
    fun γ ↦ ⟨γ, fun _ hx ↦ hx.1.le⟩
  have hb_lt_of_lim : ∀ {β}, Ordinal.IsLimitPoint (devlinDI κ G α) β →
      sSup (devlinBad κ G α) < β := fun hLim ↦
    let ⟨hβ0, hβacc⟩ := Ordinal.isLimitPoint_iff.mp hLim
    let ⟨_, hη₀, _, hη₀β⟩ := hβacc 0 hβ0
    (Set.mem_Ioi.mp hη₀.2).trans hη₀β
  refine ⟨fun _ hη ↦ (hEI.1 hη.1).2, ?_, ?_,
    (Cardinal.type_le_of_subset Set.inter_subset_left).trans_lt hEI.2.2.2.1, ?_⟩
  · intro h1 h3 ξ hξ
    obtain ⟨τ, hτα, hCoh⟩ := hEI.2.2.2.2
    have hb_lt : sSup (devlinBad κ G α) < α := by
      refine (csSup_le' fun β hβ ↦ ?_).trans_lt (max_lt h1 hτα)
      by_contra hgt
      exact hβ.2.2.2 (hCoh β hβ.1 ((le_max_right _ _).trans_lt (lt_of_not_ge hgt)) hβ.2.2.1)
    obtain ⟨η, hηE, hle⟩ := hEI.2.1 (max ξ (sSup (devlinBad κ G α) + 1))
      (max_lt hξ (h3.add_one_lt hb_lt))
    exact ⟨η, ⟨hηE, Set.mem_Ioi.mpr ((lt_add_one _).trans_le ((le_max_right _ _).trans hle))⟩,
      (le_max_left _ _).trans hle⟩
  · intro β hβα hLim
    exact ⟨hEI.2.2.1 β hβα (Cardinal.isLimitPoint_mono Set.inter_subset_left hLim),
      Set.mem_Ioi.mpr (hb_lt_of_lim hLim)⟩
  · intro β hβα hκβ hLim
    have hbα_lt_β : sSup (devlinBad κ G α) < β := hb_lt_of_lim hLim
    refine ⟨Cardinal.isLimitPoint_mono (fun _ (h : _ ∈ devlinEI κ G α ∩ _) ↦
      (hEI.1 h.1).1) hLim, ?_⟩
    have hEIβEq : devlinEI κ G β = devlinEI κ G α ∩ Set.Iio β := by
      by_contra hne
      exact hbα_lt_β.not_ge (le_csSup (hBad_bdd α)
        ⟨hβα, hκβ, Cardinal.isLimitPoint_mono Set.inter_subset_left hLim, hne⟩)
    have hLimIff : ∀ {γ : Ordinal.{u}}, γ < β →
        (Ordinal.IsLimitPoint (devlinEI κ G α ∩ Set.Iio β) γ ↔
          Ordinal.IsLimitPoint (devlinEI κ G α) γ) := fun hγβ ↦
      ⟨Cardinal.isLimitPoint_mono Set.inter_subset_left, fun hLγ ↦ by
        obtain ⟨h0, ha⟩ := Ordinal.isLimitPoint_iff.mp hLγ
        exact Ordinal.isLimitPoint_iff.mpr ⟨h0, fun ξ hξ ↦
          let ⟨η, hη, h1', h2'⟩ := ha ξ hξ
          ⟨η, ⟨hη, Set.mem_Iio.mpr (h2'.trans hγβ)⟩, h1', h2'⟩⟩⟩
    have hInterAssoc : ∀ {γ : Ordinal.{u}}, γ < β →
        (devlinEI κ G α ∩ Set.Iio β) ∩ Set.Iio γ = devlinEI κ G α ∩ Set.Iio γ := fun hγβ ↦ by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iio]
      exact ⟨fun ⟨⟨hxE, _⟩, hxγ⟩ ↦ ⟨hxE, hxγ⟩, fun ⟨hxE, hxγ⟩ ↦ ⟨⟨hxE, hxγ.trans hγβ⟩, hxγ⟩⟩
    have hBadEq : devlinBad κ G β = devlinBad κ G α := by
      ext γ
      refine ⟨fun ⟨hγβ, hκγ, hLimγ, hne⟩ ↦ ⟨hγβ.trans hβα, hκγ,
          (hLimIff hγβ).mp (hEIβEq ▸ hLimγ),
          fun hEqγ ↦ hne (by rw [hEIβEq, hInterAssoc hγβ]; exact hEqγ)⟩, fun hγBad ↦ ?_⟩
      have hγβ : γ < β := (le_csSup (hBad_bdd α) hγBad).trans_lt hbα_lt_β
      exact ⟨hγβ, hγBad.2.1, hEIβEq.symm ▸ (hLimIff hγβ).mpr hγBad.2.2.1,
        fun hEqγ ↦ hγBad.2.2.2 (by rw [← hInterAssoc hγβ, ← hEIβEq]; exact hEqγ)⟩
    rw [show devlinDI κ G β = devlinEI κ G β ∩ Set.Ioi (sSup (devlinBad κ G β)) from rfl,
      hEIβEq, congrArg sSup hBadEq]
    ext x; simp only [devlinDI, Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioi]; tauto

private lemma devlin_interval_regime_ok {κ : Cardinal.{u}} {G : Set Ordinal.{u}}
    (hG_sub : ∀ η ∈ G, η < (Order.succ κ).ord)
    (hG_unb : ∀ ξ < (Order.succ κ).ord, ∃ η ∈ G, ξ ≤ η)
    (bSys : Ordinal.{u} → Ordinal.{u} → Set Ordinal.{u})
    (hbSys : ∀ {δ : Ordinal.{u}}, δ < (Order.succ κ).ord →
      ∀ γ ≤ δ, Order.IsSuccLimit γ →
        bSys δ γ ⊆ Set.Iio γ ∧ (∀ ξ < γ, ∃ η ∈ bSys δ γ, ξ ≤ η) ∧
        (∀ β < γ, Ordinal.IsLimitPoint (bSys δ γ) β → β ∈ bSys δ γ) ∧
        Ordinal.type (· < · : bSys δ γ → bSys δ γ → Prop) ≤ Ordinal.lift.{u + 1} κ.ord ∧
        ∀ β < γ, Ordinal.IsLimitPoint (bSys δ γ) β → bSys δ β = bSys δ γ ∩ Set.Iio β)
    {α : Ordinal.{u}} (h2 : α < (Order.succ κ).ord) (h3 : Order.IsSuccLimit α)
    (hnotG : ¬ Ordinal.IsLimitPoint G α) :
    let D0 : Set Ordinal.{u} := insert 0 G
    let d0 : Ordinal.{u} → Ordinal.{u} := fun x ↦ sSup (D0 ∩ Set.Iio x)
    let u0 : Ordinal.{u} → Ordinal.{u} := fun x ↦ sInf {z ∈ D0 | x ≤ z}
    let C : Set Ordinal.{u} := bSys (u0 α) α ∩ Set.Ioi (d0 α)
    C ⊆ Set.Iio α ∧ (∀ ξ < α, ∃ η ∈ C, ξ ≤ η) ∧
    (∀ β < α, Ordinal.IsLimitPoint C β → β ∈ C) ∧
    Ordinal.type (· < · : C → C → Prop) ≤ Ordinal.lift.{u + 1} κ.ord ∧
    ∀ β < α, Ordinal.IsLimitPoint C β →
      ¬ Ordinal.IsLimitPoint G β ∧ bSys (u0 β) β ∩ Set.Ioi (d0 β) = C ∩ Set.Iio β := by
  intro D0 d0 u0 C
  have hne_u0 : {x ∈ D0 | α ≤ x}.Nonempty :=
    let ⟨η, hηG, hαη⟩ := hG_unb α h2; ⟨η, Set.mem_insert_of_mem 0 hηG, hαη⟩
  obtain ⟨hdlt, huD0, hαu, hInv0⟩ := Cardinal.interval_partition_step (Set.mem_insert 0 G) h3
    (mt Cardinal.isLimitPoint_insert_zero_iff.mp hnotG) hne_u0
  have huLam : u0 α < (Order.succ κ).ord := (Set.mem_insert_iff.mp huD0).elim
    (fun h ↦ by rw [show u0 α = 0 from h]; exact h3.pos.trans h2) (fun h ↦ hG_sub _ h)
  obtain ⟨hSub, hUnb, hCl, hOtp, hCoh⟩ := hbSys huLam α hαu h3
  have hd_lt_of_lim : ∀ {β}, Ordinal.IsLimitPoint C β → d0 α < β := fun hLim ↦
    let ⟨hβ0, hβacc⟩ := Ordinal.isLimitPoint_iff.mp hLim
    let ⟨_, hη₀, _, hη₀β⟩ := hβacc 0 hβ0
    (Set.mem_Ioi.mp hη₀.2).trans hη₀β
  refine ⟨fun _ hη ↦ hSub hη.1, ?_, ?_,
    (Cardinal.type_le_of_subset Set.inter_subset_left).trans hOtp, ?_⟩
  · intro ξ hξ
    obtain ⟨η, hηB, hle⟩ := hUnb (max ξ (d0 α + 1)) (max_lt hξ (h3.add_one_lt hdlt))
    exact ⟨η, ⟨hηB, Set.mem_Ioi.mpr ((lt_add_one (d0 α)).trans_le ((le_max_right _ _).trans hle))⟩,
      (le_max_left _ _).trans hle⟩
  · intro β hβα hLim
    exact ⟨hCl β hβα (Cardinal.isLimitPoint_mono Set.inter_subset_left hLim),
      Set.mem_Ioi.mpr (hd_lt_of_lim hLim)⟩
  · intro β hβα hLim
    obtain ⟨hnotD0β, hdEq, huEq⟩ := hInv0 β (hd_lt_of_lim hLim) hβα
    refine ⟨mt Cardinal.isLimitPoint_insert_zero_iff.mpr hnotD0β, ?_⟩
    change bSys (u0 β) β ∩ Set.Ioi (d0 β) = (bSys (u0 α) α ∩ Set.Ioi (d0 α)) ∩ Set.Iio β
    rw [show u0 β = u0 α from huEq, show d0 β = d0 α from hdEq,
      hCoh β hβα (Cardinal.isLimitPoint_mono Set.inter_subset_left hLim)]
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioi]; tauto

/-- **Devlin's Square Criterion (Direct Form)**: for every infinite cardinal `κ`, if
`(Order.succ κ).ord` is not weakly Mahlo inside Gödel's constructible universe $L$, then
`Cardinal.HasSquare κ` holds in $V$. -/
theorem not_isInnerModelWeaklyMahlo_constructibleClass_imp_hasSquare
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hnot : ¬ IsInnerModelWeaklyMahlo constructibleClass.{u} (Order.succ κ).ord) :
    Cardinal.HasSquare κ := by
  classical
  obtain ⟨G, _, hG_sub, hG_indec, hG_unb, hG_cl, hG_noreg⟩ :=
    exists_indec_club_avoiding_innerRegular hκ hnot
  let D0 : Set Ordinal.{u} := insert 0 G
  let d0 : Ordinal.{u} → Ordinal.{u} := fun α ↦ sSup (D0 ∩ Set.Iio α)
  let u0 : Ordinal.{u} → Ordinal.{u} := fun α ↦ sInf {x ∈ D0 | α ≤ x}
  let bSys : Ordinal.{u} → Ordinal.{u} → Set Ordinal.{u} := fun δ ↦
    if hδ : δ < (Order.succ κ).ord then Classical.choose (Cardinal.exists_coherent_clubs_le hκ hδ)
    else fun _ ↦ ∅
  have hbSys : ∀ {δ : Ordinal.{u}}, δ < (Order.succ κ).ord →
      ∀ γ ≤ δ, Order.IsSuccLimit γ →
        bSys δ γ ⊆ Set.Iio γ ∧ (∀ ξ < γ, ∃ η ∈ bSys δ γ, ξ ≤ η) ∧
        (∀ β < γ, Ordinal.IsLimitPoint (bSys δ γ) β → β ∈ bSys δ γ) ∧
        Ordinal.type (· < · : bSys δ γ → bSys δ γ → Prop) ≤ Ordinal.lift.{u + 1} κ.ord ∧
        ∀ β < γ, Ordinal.IsLimitPoint (bSys δ γ) β → bSys δ β = bSys δ γ ∩ Set.Iio β :=
    fun {δ} hδ γ hγδ hγlim ↦ by
      rw [show bSys δ = Classical.choose (Cardinal.exists_coherent_clubs_le hκ hδ) by
        simp only [bSys, hδ, ↓reduceDIte]]
      exact Classical.choose_spec (Cardinal.exists_coherent_clubs_le hκ hδ) γ hγδ hγlim
  let hDI := fun {α} h2 hLG ↦ devlin_di_spec hG_indec hG_cl hG_noreg (α := α) h2 hLG
  let hInt := fun {α} h2 h3 hLG ↦
    devlin_interval_regime_ok hG_sub hG_unb bSys hbSys (α := α) h2 h3 hLG
  let D : Ordinal.{u} → Set Ordinal.{u} := fun α ↦
    if Ordinal.IsLimitPoint G α then devlinDI κ G α else bSys (u0 α) α ∩ Set.Ioi (d0 α)
  have hD_pos : ∀ {α}, Ordinal.IsLimitPoint G α → D α = devlinDI κ G α :=
    fun h ↦ by simp only [D, h, ↓reduceIte]
  have hD_neg : ∀ {α}, ¬ Ordinal.IsLimitPoint G α → D α = bSys (u0 α) α ∩ Set.Ioi (d0 α) :=
    fun h ↦ by simp only [D, h, ↓reduceIte]
  refine Cardinal.hasSquare_of_exists_small_coherent_clubs D ?_ ?_ ?_ ?_ ?_
  · intro α _ h2 h3
    by_cases hLG : Ordinal.IsLimitPoint G α
    · rw [hD_pos hLG]; exact (hDI h2 hLG).1
    · rw [hD_neg hLG]; exact (hInt h2 h3 hLG).1
  · intro α h1 h2 h3 ξ hξ
    by_cases hLG : Ordinal.IsLimitPoint G α
    · rw [hD_pos hLG]; exact (hDI h2 hLG).2.1 h1 h3 ξ hξ
    · rw [hD_neg hLG]; exact (hInt h2 h3 hLG).2.1 ξ hξ
  · intro α _ h2 h3 β hβα hLim
    by_cases hLG : Ordinal.IsLimitPoint G α
    · rw [hD_pos hLG] at hLim ⊢; exact (hDI h2 hLG).2.2.1 β hβα hLim
    · rw [hD_neg hLG] at hLim ⊢; exact (hInt h2 h3 hLG).2.2.1 β hβα hLim
  · intro α h1 h2 h3
    by_cases hLG : Ordinal.IsLimitPoint G α
    · rw [hD_pos hLG]; exact (hDI h2 hLG).2.2.2.1
    · rw [hD_neg hLG]; exact (hInt h2 h3 hLG).2.2.2.1.trans_lt (Ordinal.lift_lt.mpr h1)
  · intro α _ h2 h3 β hβα hκβ hLim
    by_cases hLG : Ordinal.IsLimitPoint G α
    · rw [hD_pos hLG] at hLim ⊢
      obtain ⟨hLGβ, hEq⟩ := (hDI h2 hLG).2.2.2.2 β hβα hκβ hLim
      rwa [hD_pos hLGβ]
    · rw [hD_neg hLG] at hLim ⊢
      obtain ⟨hnotβ, hEq⟩ := (hInt h2 h3 hLG).2.2.2.2 β hβα hLim
      rwa [hD_neg hnotβ]

/-- **Devlin's Theorem (Weakly Mahlo Contrapositive)**: for every infinite cardinal `κ`, if
Jensen's square principle $\Box_\kappa$ fails in $V$, then `(Order.succ κ).ord` is weakly Mahlo in
Gödel's constructible universe $L$. -/
theorem isInnerModelWeaklyMahlo_constructibleClass_of_not_hasSquare
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (h : ¬ Cardinal.HasSquare κ) :
    IsInnerModelWeaklyMahlo constructibleClass.{u} (Order.succ κ).ord := by
  by_contra hnot
  exact h (not_isInnerModelWeaklyMahlo_constructibleClass_imp_hasSquare hκ hnot)

/-- **Devlin's Theorem (Mahlo Contrapositive)**: for every infinite cardinal `κ`, if Jensen's
square principle $\Box_\kappa$ fails in $V$, then `(Order.succ κ).ord` is strongly Mahlo in Gödel's
constructible universe $L$. -/
theorem isInnerModelMahlo_constructibleClass_of_not_hasSquare
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (h : ¬ Cardinal.HasSquare κ) :
    IsInnerModelMahlo constructibleClass.{u} (Order.succ κ).ord :=
  isInnerModelMahlo_constructibleClass_iff_isInnerModelWeaklyMahlo.mpr
    (isInnerModelWeaklyMahlo_constructibleClass_of_not_hasSquare hκ h)

/-- **Specialization to $\aleph_1$**: if $\Box_{\aleph_1}$ fails, then $\aleph_2$ (`(aleph 2).ord`)
is strongly Mahlo in Gödel's constructible universe $L$. -/
theorem isInnerModelMahlo_constructibleClass_aleph_two_of_not_hasSquare_aleph_one
    (h : ¬ Cardinal.HasSquare (ℵ₁ : Cardinal.{u})) :
    IsInnerModelMahlo constructibleClass.{u} (Cardinal.aleph 2).ord := by
  have hsucc : Order.succ (ℵ₁ : Cardinal.{u}) = Cardinal.aleph 2 := by
    rw [show (ℵ₁ : Cardinal.{u}) = Cardinal.aleph 1 from rfl, Cardinal.succ_aleph]
    norm_num
  rw [← hsucc]
  exact isInnerModelMahlo_constructibleClass_of_not_hasSquare (Cardinal.aleph0_le_aleph 1) h

/-- Ordinal-notation form of
`isInnerModelMahlo_constructibleClass_aleph_two_of_not_hasSquare_aleph_one`: if $\Box_{\aleph_1}$
fails, then `Ordinal.omega 2` ($\omega_2$) is strongly Mahlo in $L$. -/
theorem isInnerModelMahlo_constructibleClass_omega_two_of_not_hasSquare_aleph_one
    (h : ¬ Cardinal.HasSquare (ℵ₁ : Cardinal.{u})) :
    IsInnerModelMahlo constructibleClass.{u} (Ordinal.omega 2) := by
  rw [← Cardinal.ord_aleph 2]
  exact isInnerModelMahlo_constructibleClass_aleph_two_of_not_hasSquare_aleph_one h

end PaperLib.ZFSet
