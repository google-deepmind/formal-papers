/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Pcf.CharacteristicFunctions
public import PaperLib.SetTheory.Pcf.ShelahClaim14

import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Shelah Ch. IX, Claim 1.6 and Unconditional Discharge of PCF Covering under `SSH`

Under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), this module completes the
proof of Shelah's PCF covering theorem at countable cofinality under Shelah's Strong Hypothesis
(`Cardinal.ShelahStrongHypothesis`) for **all** uncountable cardinals `τ > ℵ₀` with
`τ.ord.cof = ℵ₀`, including `ℵ`-fixed points `τ = ℵ_τ`:

1. **Shelah Ch. IX, Claim 1.6 (`not_exists_hasUnboundedRegObstacle_of_ssh`)**:
   Under `SSH` and the inductive countable-covering hypothesis below `lam` (`ℵ₁ < lam`), no
   countable set `Λ ⊆ lam.ord.ToType` of limit-cardinal indices of cofinality `> ℵ₁` can be an
   unbounded regressive obstacle (`HasUnboundedRegObstacle lam Λ`). Applying Lemma 24
   (`isPcfGenerator_clubMinSup_eq`) along an `ω₁`-chain on the progressive family
   `a i := (cardIdx i.1).ord.cof > ℵ₁` produces a finite PCF-generator decomposition at `χ_{ω₁}`,
   reducing to limits of cofinality `ℵ₁` and feeding directly into Shelah Ch. IX, Claim 1.7
   (`hasRegDomFamilyOn_tail_union_of_cof_aleph_one`).
2. **Full Unconditional Discharge (`cof_countableSubsetPoset_le_succ_of_ssh`)**:
   Combining `cof_countableSubsetPoset_le_succ_of_hasRegDomFamilyOn` with Claims 1.4 and 1.6 by
   transfinite induction yields `Order.cof (CountableSubsetPoset τ.ord.ToType) ≤ Order.succ τ`
   under `SSH` for every cardinal `τ`.

## References

* S. Shelah, *Cardinal Arithmetic* (1994), Oxford Logic Guides 29, Oxford University Press,
  Chapter IX, §1 (Claims 1.4, 1.6, 1.7, Conclusion 1.8) and Chapter II, §5 (Theorem 5.4,
  Conclusion 5.5).
* S. Shelah, *Advances in cardinal arithmetic*, in *Finite and Infinite Combinatorics in Sets
  and Logic* (Banff, 1991), NATO ASI Ser. C 411, Kluwer, 1993, pp. 355–383.
-/

public section

open Cardinal Function Order Ordinal Set
open SetTheory.WadgeMeasurablePcfGen

universe u

namespace PaperLib.SetTheory.Pcf

/-! ### Private order and cardinal helpers -/

section Helpers

private lemma nonempty_toType {κ : Cardinal.{u}} (hκ : 0 < κ) : Nonempty κ.ord.ToType :=
  Cardinal.mk_ne_zero_iff.mp ((mk_ord_toType κ).symm ▸ hκ.ne')

private lemma exists_gt_of_card_lt {α : Type u} {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (f : α → κ.ord.ToType) (hα : #α < κ) : ∃ u : κ.ord.ToType, ∀ x : α, f x < u := by
  have : Nonempty κ.ord.ToType := nonempty_toType hκ.pos
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hκ.aleph0_le
  have hnc : ¬ IsCofinal (Set.range f) := fun hcof ↦ by
    have hle := Order.cof_le hcof
    rw [Ordinal.cof_toType, hκ.cof_ord] at hle
    exact hle.not_gt (Cardinal.mk_range_le.trans_lt hα)
  rw [IsCofinal, not_forall] at hnc
  obtain ⟨u, hu⟩ := hnc
  exact ⟨u, fun x ↦ lt_of_not_ge fun hle ↦ hu ⟨f x, Set.mem_range_self x, hle⟩⟩

private lemma exists_isLUB_of_bddAbove {α : Type*} [LinearOrder α] [WellFoundedLT α]
    {S : Set α} (hbdd : BddAbove S) : ∃ u : α, IsLUB S u := by
  obtain ⟨u, hu_ub, hu_min⟩ := wellFounded_lt.has_min (upperBounds S) hbdd
  exact ⟨u, hu_ub, fun v hv ↦ le_of_not_gt (hu_min v hv)⟩

private noncomputable def wfSup {α : Type*} [LinearOrder α] [WellFoundedLT α] [Nonempty α]
    (S : Set α) : α := by
  classical
  exact if h : BddAbove S then Classical.choose (exists_isLUB_of_bddAbove h)
    else Classical.arbitrary α

private lemma isLUB_wfSup {α : Type*} [LinearOrder α] [WellFoundedLT α] [Nonempty α]
    {S : Set α} (hbdd : BddAbove S) : IsLUB S (wfSup S) := by
  classical
  rw [wfSup, dite_eq_left_of_eq_true (eq_true hbdd)]
  exact Classical.choose_spec (exists_isLUB_of_bddAbove hbdd)

private noncomputable def regBound0 {lam : Cardinal.{u}} (x : lam.ord.ToType) :
    lam.ord.ToType := by
  classical
  exact if h : ∃ u < x, True then Classical.choose h else x

private lemma regBound0_lt {lam : Cardinal.{u}} {x : lam.ord.ToType} (hx : IsRegIdx x) :
    regBound0 x < x := by
  classical
  have hex : ∃ u < x, True := by
    obtain ⟨u, hux, _⟩ := exists_lt_of_isRegIdx hx (fun y : PEmpty.{u + 1} ↦ PEmpty.elim y)
      (by simp [hx.2.1.pos]) (fun y ↦ PEmpty.elim y)
    exact ⟨u, hux, trivial⟩
  rw [regBound0, dite_eq_left_of_eq_true (eq_true hex)]
  exact (Classical.choose_spec hex).1

private lemma cardIdx_lt_of_ord_eq {lam : Cardinal.{u}} {x y : lam.ord.ToType}
    (hx : (cardIdx x).ord = Ordinal.typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop) x)
    (hyx : y < x) : cardIdx y < cardIdx x := by
  have h1 : Ordinal.typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop) y < (cardIdx x).ord :=
    hx.symm ▸ (Ordinal.typein_lt_typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop)).mpr hyx
  have h2 := Cardinal.lt_ord.mp h1
  rwa [Ordinal.card_typein] at h2

private lemma exists_immSucc {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (x : κ.ord.ToType) :
    ∃ y : κ.ord.ToType, x < y ∧ ∀ z : κ.ord.ToType, z < y → z ≤ x := by
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hκ
  have hne : (Set.Ioi x).Nonempty := exists_gt x
  obtain ⟨y, hyx, hymin⟩ := wellFounded_lt.has_min (Set.Ioi x) hne
  exact ⟨y, hyx, fun z hzy ↦ le_of_not_gt fun hxz ↦ hymin z hxz hzy⟩

private lemma exists_immPred {α : Type*} [LinearOrder α]
    {x : α} (hne : (Set.Iio x).Nonempty) (hnlim : ¬ Order.IsSuccLimit x) :
    ∃ p : α, p < x ∧ ∀ z < x, z ≤ p := by
  have hnotmin : ¬ IsMin x := fun hmin ↦ by
    obtain ⟨a, ha⟩ := hne
    exact ha.not_ge (hmin ha.le)
  have hnpre : ¬ Order.IsSuccPrelimit x := fun hpre ↦ hnlim ⟨hnotmin, hpre⟩
  rw [Order.IsSuccPrelimit] at hnpre
  push Not at hnpre
  obtain ⟨p, hcov⟩ := hnpre
  exact ⟨p, hcov.1, fun z hzx ↦ le_of_not_gt fun hpz ↦ hcov.2 hpz hzx⟩

private lemma mk_Iio_aleph_one_le_aleph0 (j : (ℵ₁ : Cardinal.{u}).ord.ToType) :
    #(Set.Iio j) ≤ ℵ₀ := Order.le_of_lt_succ (by
  rw [Cardinal.succ_aleph0]
  exact (Cardinal.mk_Iio_lt j (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
    (mk_ord_toType ℵ₁))


end Helpers


section Claim16

private lemma lt_of_forall_lt_of_mem_pcfSet {ι : Type u} {a : ι → Cardinal.{u}}
    {κ σ : Cardinal.{u}} (hκ_lt : ∀ i, κ < a i) (ha_reg : ∀ i, (a i).IsRegular)
    (hσ : σ ∈ pcfSet a) : κ < σ := by
  obtain ⟨U, hU⟩ := mem_pcfSet_iff.mp hσ
  obtain ⟨_, _, f, _, hf_cof⟩ := hasUltrafilterTrueCofinality_iff.mp hU
  by_contra! hσ_le
  have hbd : ∀ i : ι, ∃ u : (a i).ord.ToType, ∀ α : σ.ord.ToType, f α i < u := fun i ↦
    exists_gt_of_card_lt (ha_reg i) (fun α ↦ f α i)
      ((mk_ord_toType σ).trans_lt (hσ_le.trans_lt (hκ_lt i)))
  choose g hg using hbd
  obtain ⟨α, hα⟩ := hf_cof g
  have hmem : {i : ι | g i < f α i} ∈ U := by
    have h1 := Order.Ideal.idealLt_iff.mp hα
    rw [mem_ultrafilterDualIdeal_iff] at h1
    exact U.sets_of_superset h1 fun i hi ↦ not_not.mp hi
  obtain ⟨i, hi⟩ := U.nonempty_of_mem hmem
  exact (hg i α).not_gt hi

private lemma exists_continuous_cardIdx_cofinal {lam : Cardinal.{u}} {x : lam.ord.ToType}
    (hx : IsHighCofLimitIdx x) :
    ∃ h : ((cardIdx x).ord.cof).ord.ToType → lam.ord.ToType,
      StrictMono h ∧
      (∀ ξ, h ξ < x) ∧
      (∀ y < x, ∃ ξ, y < h ξ) ∧
      (∀ ξ, (Set.Iio ξ).Nonempty → Order.IsSuccLimit ξ →
        IsLUB (Set.range fun η : Set.Iio ξ ↦ h η.val) (h ξ)) ∧
      (∀ ξ, (cardIdx (h ξ)).ord =
        Ordinal.typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop) (h ξ)) ∧
      (∀ ξ, ℵ₁ < cardIdx (h ξ)) := by
  classical
  let κ := cardIdx x
  let α := κ.ord.cof
  have hκ_lt : κ < lam := cardIdx_lt x
  have hκ_lim : Order.IsSuccLimit κ := hx.2.1
  have hα_gt : ℵ₁ < α := hx.2.2
  have hκ_gt : ℵ₁ < κ := hα_gt.trans_le (Ordinal.cof_ord_le κ)
  have hα_reg : α.IsRegular := Cardinal.isRegular_cof (Cardinal.isSuccLimit_ord
    (Cardinal.aleph0_lt_aleph_one.trans hκ_gt).le)
  have htype_x : Ordinal.type (· < · : Set.Iio x → Set.Iio x → Prop) = κ.ord := by
    rw [hx.1]
    exact Ordinal.type_Iio_lt x
  have hcof_x : Order.cof (Set.Iio x) = α := by
    rw [← Ordinal.cof_type (Set.Iio x), htype_x]
  obtain ⟨C, hC_cof, hC_card⟩ := Order.exists_cof_eq (Set.Iio x)
  have hC_mk : #C = #α.ord.ToType := by rw [hC_card, hcof_x, mk_ord_toType]
  obtain ⟨eC⟩ := Cardinal.eq.mp hC_mk.symm
  have hlam_ne : Nonempty lam.ord.ToType :=
    nonempty_toType (Cardinal.aleph0_pos.trans
      ((Cardinal.aleph0_lt_aleph_one.trans hκ_gt).trans hκ_lt))
  -- Initial index `z₀ < x` for `Order.succ ℵ₁`.
  have hsucc₁_lt_κ : Order.succ (ℵ₁ : Cardinal.{u}) < κ := hκ_lim.succ_lt hκ_gt
  obtain ⟨z₀, hz₀_ord, hz₀_card⟩ := exists_idx_of_card_lt (hsucc₁_lt_κ.trans hκ_lt)
  have hz₀_lt_x : z₀ < x := by
    rw [← Ordinal.typein_lt_typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop),
      hz₀_ord, ← hx.1]
    exact Cardinal.ord_lt_ord.mpr hsucc₁_lt_κ
  -- Helper: given `u < x`, the initial-ordinal index of `Order.succ (cardIdx u)` is in `(u, x)`.
  have hnextCard_ex : ∀ u : lam.ord.ToType, u < x →
      ∃ v : lam.ord.ToType, u < v ∧ v < x ∧
        (cardIdx v).ord = Ordinal.typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop) v ∧
        cardIdx v = Order.succ (cardIdx u) := fun u hux ↦ by
    have hsu_lt : Order.succ (cardIdx u) < κ := hκ_lim.succ_lt (cardIdx_lt_of_ord_eq hx.1 hux)
    obtain ⟨v, hv_ord, hv_card⟩ := exists_idx_of_card_lt (hsu_lt.trans hκ_lt)
    have huv : u < v := by
      rw [← Ordinal.typein_lt_typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop), hv_ord,
        Cardinal.lt_ord, Ordinal.card_typein]
      exact Order.lt_succ (cardIdx u)
    have hvx : v < x := by
      rw [← Ordinal.typein_lt_typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop),
        hv_ord, ← hx.1]
      exact Cardinal.ord_lt_ord.mpr hsu_lt
    exact ⟨v, huv, hvx, hv_card.symm ▸ hv_ord.symm, hv_card⟩
  -- Build `h` by well-founded recursion on `ξ : α.ord.ToType`.
  let stepH : ∀ ξ : α.ord.ToType, (∀ η < ξ, lam.ord.ToType) → lam.ord.ToType := fun ξ ih ↦
    if hmin : IsMin ξ then z₀
    else if hlim : Order.IsSuccLimit ξ then
      wfSup (Set.range fun η : Set.Iio ξ ↦ ih η.val η.property)
    else
      have hne : (Set.Iio ξ).Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty] at h
        exact hmin fun z _ ↦ le_of_not_gt fun hlt ↦ Set.notMem_empty z (h ▸ hlt)
      let ξ₀ := Classical.choose (exists_immPred hne hlim)
      have hξ₀ : ξ₀ < ξ := (Classical.choose_spec (exists_immPred hne hlim)).1
      let u := max (ih ξ₀ hξ₀) (eC ξ₀).val.val
      if hu : u < x then Classical.choose (hnextCard_ex u hu) else z₀
  let h : α.ord.ToType → lam.ord.ToType := WellFounded.fix wellFounded_lt stepH
  have hh_eq : ∀ ξ, h ξ = stepH ξ (fun η _ ↦ h η) := fun ξ ↦
    WellFounded.fix_eq wellFounded_lt stepH ξ
  -- Prove simultaneously by WF induction on `ξ`: `h ξ < x`, `ord = typein`, `ℵ₁ < cardIdx`,
  -- and strict monotonicity below `ξ`.
  have hmain : ∀ ξ : α.ord.ToType,
      h ξ < x ∧
      ((cardIdx (h ξ)).ord =
        Ordinal.typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop) (h ξ)) ∧
      ℵ₁ < cardIdx (h ξ) ∧
      (∀ η < ξ, h η < h ξ) ∧
      ((Set.Iio ξ).Nonempty → Order.IsSuccLimit ξ →
        IsLUB (Set.range fun η : Set.Iio ξ ↦ h η.val) (h ξ)) := by
    intro ξ
    induction ξ using WellFoundedLT.induction with
    | ind ξ ih =>
      by_cases hmin : IsMin ξ
      · have heq : h ξ = z₀ := by
          rw [hh_eq]; dsimp only [stepH]; rw [dite_eq_left_of_eq_true (eq_true hmin)]
        rw [heq]
        refine ⟨hz₀_lt_x, hz₀_card.symm ▸ hz₀_ord.symm, hz₀_card ▸ Order.lt_succ ℵ₁,
          fun η hη ↦ False.elim (hη.not_ge (hmin hη.le)),
          fun _ hlim ↦ False.elim (hlim.not_isMin hmin)⟩
      · by_cases hlim : Order.IsSuccLimit ξ
        · have heq : h ξ = wfSup (Set.range fun η : Set.Iio ξ ↦ h η.val) := by
            rw [hh_eq]; dsimp only [stepH]
            rw [dite_eq_right_of_eq_false (eq_false hmin),
              dite_eq_left_of_eq_true (eq_true hlim)]
          have hbdd_x : ∃ w < x, ∀ η : Set.Iio ξ, h η.val < w := by
            let g' : Set.Iio ξ → Set.Iio x := fun η ↦ ⟨h η.val, (ih η.val η.property).1⟩
            have hcard_lt : #(Set.range g') < Order.cof (Set.Iio x) := by
              rw [hcof_x]
              exact Cardinal.mk_range_le.trans_lt
                ((Cardinal.mk_Iio_lt ξ (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
                  (mk_ord_toType α))
            have hnc : ¬ IsCofinal (Set.range g') := fun hc ↦ (Order.cof_le hc).not_gt hcard_lt
            rw [IsCofinal, not_forall] at hnc
            obtain ⟨w, hw⟩ := hnc
            exact ⟨w.val, w.property, fun η ↦ lt_of_not_ge fun hle ↦ hw ⟨g' η, Set.mem_range_self
                η, hle⟩⟩
          obtain ⟨w, hwx, hw_gt⟩ := hbdd_x
          have hbdd : BddAbove (Set.range fun η : Set.Iio ξ ↦ h η.val) :=
            ⟨w, by rintro _ ⟨η, rfl⟩; exact (hw_gt η).le⟩
          have hlub : IsLUB (Set.range fun η : Set.Iio ξ ↦ h η.val) (h ξ) := by
            rw [heq]; exact isLUB_wfSup hbdd
          have hh_lt_x : h ξ < x := (hlub.2 (by rintro _ ⟨η, rfl⟩; exact (hw_gt η).le)).trans_lt hwx
          have hstrict : ∀ η < ξ, h η < h ξ := fun η hηξ ↦ by
            obtain ⟨η', hηη', hη'ξ⟩ : ∃ η', η < η' ∧ η' < ξ := by
              by_contra! hall
              exact hlim.isSuccPrelimit η ⟨hηξ, fun z hηz hzξ ↦ (hall z hηz).not_gt hzξ⟩
            exact ((ih η' hη'ξ).2.2.2.1 η hηη').trans_le
              (hlub.1 (Set.mem_range_self (⟨η', hη'ξ⟩ : Set.Iio ξ)))
          have hne_ξ : (Set.Iio ξ).Nonempty := by
            by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
            exact hmin fun z _ ↦ le_of_not_gt fun hlt ↦ Set.notMem_empty z (h ▸ hlt)
          obtain ⟨η₀, hη₀⟩ := hne_ξ
          have hℵ₁_lt : ℵ₁ < cardIdx (h ξ) :=
            (ih η₀ hη₀).2.2.1.trans_le (cardIdx_mono (hstrict η₀ hη₀).le)
          have hord_eq : (cardIdx (h ξ)).ord =
              Ordinal.typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop) (h ξ) := by
            refine le_antisymm ?_ ?_
            · have hc : (Ordinal.typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop)
                  (h ξ)).card = cardIdx (h ξ) := by rw [Ordinal.card_typein]; rfl
              exact hc ▸ Cardinal.ord_card_le _
            · by_contra! hlt
              obtain ⟨v, hv_ord, hv_card⟩ := exists_idx_of_card_lt (cardIdx_lt (h ξ))
              have hv_lt : v < h ξ :=
                (Ordinal.typein_lt_typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop)).mp
                  (hv_ord.symm ▸ hlt)
              have hex_η : ∃ η : Set.Iio ξ, v < h η.val := by
                by_contra! hall
                exact hv_lt.not_ge (hlub.2 (by rintro _ ⟨η, rfl⟩; exact hall η))
              obtain ⟨⟨η, hηξ⟩, hvη⟩ := hex_η
              obtain ⟨η', hηη', hη'ξ⟩ : ∃ η', η < η' ∧ η' < ξ := by
                by_contra! hall
                exact hlim.isSuccPrelimit η ⟨hηξ, fun z hηz hzξ ↦ (hall z hηz).not_gt hzξ⟩
              have h1 : cardIdx (h ξ) ≤ cardIdx (h η) := hv_card ▸ cardIdx_mono hvη.le
              have h2 : cardIdx (h η) < cardIdx (h η') :=
                cardIdx_lt_of_ord_eq (ih η' hη'ξ).2.1 ((ih η' hη'ξ).2.2.2.1 η hηη')
              have h3 : cardIdx (h η') ≤ cardIdx (h ξ) := cardIdx_mono (hstrict η' hη'ξ).le
              exact (h1.trans_lt (h2.trans_le h3)).false
          exact ⟨hh_lt_x, hord_eq, hℵ₁_lt, hstrict, fun _ _ ↦ hlub⟩
        · have hne_ξ : (Set.Iio ξ).Nonempty := by
            by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
            exact hmin fun z _ ↦ le_of_not_gt fun hlt ↦ Set.notMem_empty z (h ▸ hlt)
          let ξ₀ := Classical.choose (exists_immPred hne_ξ hlim)
          have hξ₀_lt : ξ₀ < ξ := (Classical.choose_spec (exists_immPred hne_ξ hlim)).1
          have hξ₀_max : ∀ η < ξ, η ≤ ξ₀ := (Classical.choose_spec (exists_immPred hne_ξ hlim)).2
          let u := max (h ξ₀) (eC ξ₀).val.val
          have hu_lt : u < x := max_lt (ih ξ₀ hξ₀_lt).1 (eC ξ₀).val.property
          have heq : h ξ = Classical.choose (hnextCard_ex u hu_lt) := by
            rw [hh_eq]; dsimp only [stepH]
            rw [dite_eq_right_of_eq_false (eq_false hmin),
              dite_eq_right_of_eq_false (eq_false hlim),
              dite_eq_left_of_eq_true (eq_true hu_lt)]
          have hspec := Classical.choose_spec (hnextCard_ex u hu_lt)
          rw [← heq] at hspec
          have hξ₀_lt_hξ : h ξ₀ < h ξ := (le_max_left _ _).trans_lt hspec.1
          have hstrict : ∀ η < ξ, h η < h ξ := fun η hηξ ↦ by
            rcases (hξ₀_max η hηξ).eq_or_lt with rfl | hηξ₀
            · exact hξ₀_lt_hξ
            · exact ((ih ξ₀ hξ₀_lt).2.2.2.1 η hηξ₀).trans hξ₀_lt_hξ
          exact ⟨hspec.2.1, hspec.2.2.1,
            (ih ξ₀ hξ₀_lt).2.2.1.trans_le (cardIdx_mono hξ₀_lt_hξ.le), hstrict,
            fun _ hl ↦ False.elim (hlim hl)⟩
  -- Verify cofinality of `h` below `x`.
  have hh_cof : ∀ y < x, ∃ ξ, y < h ξ := fun y hyx ↦ by
    obtain ⟨c, hcC, hyc⟩ := hC_cof ⟨y, hyx⟩
    let ξ₀ : α.ord.ToType := eC.symm ⟨c, hcC⟩
    obtain ⟨ξ, hξ₀ξ, hξ₀_max⟩ := exists_immSucc hα_reg.aleph0_le ξ₀
    have hmin : ¬ IsMin ξ := fun hm ↦ hξ₀ξ.not_ge (hm hξ₀ξ.le)
    have hlim : ¬ Order.IsSuccLimit ξ := fun hl ↦
      hl.isSuccPrelimit ξ₀ ⟨hξ₀ξ, fun z h1 h2 ↦ (hξ₀_max z h2).not_gt h1⟩
    have hne_ξ : (Set.Iio ξ).Nonempty := ⟨ξ₀, hξ₀ξ⟩
    have hpred_eq : Classical.choose (exists_immPred hne_ξ hlim) = ξ₀ := by
      have hs := Classical.choose_spec (exists_immPred hne_ξ hlim)
      exact le_antisymm (hξ₀_max _ hs.1) (hs.2 ξ₀ hξ₀ξ)
    let u := max (h ξ₀) (eC ξ₀).val.val
    have hu_lt : u < x := max_lt (hmain ξ₀).1 (eC ξ₀).val.property
    have hh_ξ : h ξ = Classical.choose (hnextCard_ex u hu_lt) := by
      rw [hh_eq]; dsimp only [stepH]
      rw [dite_eq_right_of_eq_false (eq_false hmin),
        dite_eq_right_of_eq_false (eq_false hlim)]
      simp only [hpred_eq, u, hu_lt, ↓reduceDIte]
    have hspec := Classical.choose_spec (hnextCard_ex u hu_lt)
    refine ⟨ξ, ?_⟩
    have h1 : y ≤ (eC ξ₀).val.val := by
      have : (eC ξ₀).val = c := congrArg Subtype.val (eC.apply_symm_apply ⟨c, hcC⟩)
      rw [this]; exact hyc
    exact h1.trans_lt ((le_max_right _ _).trans_lt (hh_ξ ▸ hspec.1))
  exact ⟨h, fun η ξ hlt ↦ (hmain ξ).2.2.2.1 η hlt, fun ξ ↦ (hmain ξ).1, hh_cof,
    fun ξ hne hl ↦ (hmain ξ).2.2.2.2 hne hl, fun ξ ↦ (hmain ξ).2.1, fun ξ ↦ (hmain ξ).2.2.1⟩

private lemma cof_ord_cardIdx_eq_aleph_one_of_cof_Iio
    {lam α : Cardinal.{u}} {h : α.ord.ToType → lam.ord.ToType}
    (hh_mono : StrictMono h)
    (hh_cont : ∀ ξ, (Set.Iio ξ).Nonempty → Order.IsSuccLimit ξ →
      IsLUB (Set.range fun η : Set.Iio ξ ↦ h η.val) (h ξ))
    (hh_ord : ∀ ξ, (cardIdx (h ξ)).ord =
      Ordinal.typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop) (h ξ))
    {ξ : α.ord.ToType} (hcof : Order.cof (Set.Iio ξ) = ℵ₁) :
    (cardIdx (h ξ)).ord.cof = ℵ₁ := by
  have hne : (Set.Iio ξ).Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    have : IsEmpty (Set.Iio ξ) := Set.isEmpty_coe_sort.mpr h
    have hc0 : Order.cof (Set.Iio ξ) = 0 := by simp
    exact Cardinal.isRegular_aleph_one.ne_zero (hcof.symm.trans hc0)
  have hlim : Order.IsSuccLimit ξ := by
    by_contra hnlim
    obtain ⟨p, hpξ, hpmax⟩ := exists_immPred hne hnlim
    have htop : IsCofinal ({(⟨p, hpξ⟩ : Set.Iio ξ)} : Set (Set.Iio ξ)) := fun y ↦
      ⟨⟨p, hpξ⟩, Set.mem_singleton _, hpmax y.val y.property⟩
    have hle : Order.cof (Set.Iio ξ) ≤ 1 := (Order.cof_le htop).trans (by simp)
    rw [hcof] at hle
    exact (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_aleph_one).not_ge hle
  have hlub : IsLUB (Set.range fun η : Set.Iio ξ ↦ h η.val) (h ξ) := hh_cont ξ hne hlim
  let f : Set.Iio ξ → Set.Iio (h ξ) := fun η ↦ ⟨h η.val, hh_mono η.property⟩
  have hf_mono : StrictMono f := fun η₁ η₂ hlt ↦ hh_mono hlt
  have hf_cof : IsCofinal (Set.range f) := fun y ↦ by
    by_contra! hall
    have hub : ∀ z ∈ Set.range (fun η : Set.Iio ξ ↦ h η.val), z ≤ y.val := by
      rintro _ ⟨η, rfl⟩
      exact le_of_not_gt fun hlt ↦ (hall (f η) (Set.mem_range_self η)).not_ge hlt.le
    exact y.property.not_ge (hlub.2 hub)
  have hcof_eq : Order.cof (Set.Iio (h ξ)) = Order.cof (Set.Iio ξ) :=
    (Order.cof_congr_of_strictMono hf_mono hf_cof).symm
  have htype : Ordinal.type (· < · : Set.Iio (h ξ) → Set.Iio (h ξ) → Prop) =
      (cardIdx (h ξ)).ord := by
    rw [hh_ord ξ]
    exact Ordinal.type_Iio_lt (h ξ)
  rw [← htype, Ordinal.cof_type, hcof_eq, hcof]

private noncomputable def maxList {lam : Cardinal.{u}} :
    List (lam.ord.ToType → lam.ord.ToType) → lam.ord.ToType → lam.ord.ToType
  | [], x => regBound0 x
  | f :: fs, x => max (f x) (maxList fs x)

private lemma maxList_reg {lam : Cardinal.{u}} (fs : List (lam.ord.ToType → lam.ord.ToType))
    (hfs : ∀ f ∈ fs, ∀ x, IsRegIdx x → f x < x) (x : lam.ord.ToType) (hx : IsRegIdx x) :
    maxList fs x < x := by
  induction fs with
  | nil => exact regBound0_lt hx
  | cons f fs ih =>
    exact max_lt (hfs f List.mem_cons_self x hx)
      (ih (fun g hg ↦ hfs g (List.mem_cons_of_mem f hg)))

private lemma le_maxList {lam : Cardinal.{u}} {fs : List (lam.ord.ToType → lam.ord.ToType)}
    {f : lam.ord.ToType → lam.ord.ToType} (hf : f ∈ fs) (x : lam.ord.ToType) :
    f x ≤ maxList fs x := by
  induction fs with
  | nil => exact False.elim (List.not_mem_nil hf)
  | cons g gs ih =>
    rcases List.mem_cons.mp hf with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

private structure Claim16State {ι PcfIdx : Type u} (a : ι → Cardinal.{u})
    (dec : PcfIdx → Cardinal.{u}) where
  χ : ∀ i : ι, (a i).ord.ToType
  η : ∀ σ : Cardinal.{u}, σ ∈ pcfSet a → σ.ord.ToType
  S : Set (Set ι)
  P : Set PcfIdx
  hS_lt : #S < ℵ₁
  hP_lt : #P < ℵ₁
  hP_sub : ∀ p ∈ P, dec p ∈ pcfSet a

private lemma exists_shift_aleph_one (k₀ : (ℵ₁ : Cardinal.{u}).ord.ToType) :
    ∃ shift : (ℵ₁ : Cardinal.{u}).ord.ToType → (ℵ₁ : Cardinal.{u}).ord.ToType,
      StrictMono shift ∧
      (∀ x, k₀ ≤ shift x) ∧
      (∀ k, ∃ x, k ≤ shift x) ∧
      (∀ x, (Set.Iio x).Nonempty → Order.IsSuccLimit x →
        IsLUB (Set.range fun y : Set.Iio x ↦ shift y.val) (shift x)) := by
  classical
  have hne₁ : Nonempty (ℵ₁ : Cardinal.{u}).ord.ToType :=
    nonempty_toType Cardinal.isRegular_aleph_one.pos
  let stepS : ∀ x : (ℵ₁ : Cardinal.{u}).ord.ToType,
      (∀ y < x, (ℵ₁ : Cardinal.{u}).ord.ToType) → (ℵ₁ : Cardinal.{u}).ord.ToType := fun x ih ↦
    if hmin : IsMin x then k₀
    else if hlim : Order.IsSuccLimit x then
      wfSup (Set.range fun y : Set.Iio x ↦ ih y.val y.property)
    else
      have hne : (Set.Iio x).Nonempty := by
        by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
        exact hmin fun z _ ↦ le_of_not_gt fun hlt ↦ Set.notMem_empty z (h ▸ hlt)
      let x₀ := Classical.choose (exists_immPred hne hlim)
      have hx₀ : x₀ < x := (Classical.choose_spec (exists_immPred hne hlim)).1
      Classical.choose (exists_immSucc Cardinal.isRegular_aleph_one.aleph0_le (ih x₀ hx₀))
  let shift := WellFounded.fix wellFounded_lt stepS
  have hshift_eq : ∀ x, shift x = stepS x (fun y _ ↦ shift y) := fun x ↦
    WellFounded.fix_eq wellFounded_lt stepS x
  have hmain : ∀ x : (ℵ₁ : Cardinal.{u}).ord.ToType,
      k₀ ≤ shift x ∧ x ≤ shift x ∧ (∀ y < x, shift y < shift x) ∧
      ((Set.Iio x).Nonempty → Order.IsSuccLimit x →
        IsLUB (Set.range fun y : Set.Iio x ↦ shift y.val) (shift x)) := by
    intro x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      by_cases hmin : IsMin x
      · have heq : shift x = k₀ := by
          rw [hshift_eq]; dsimp only [stepS]; rw [dite_eq_left_of_eq_true (eq_true hmin)]
        rw [heq]
        refine ⟨le_rfl, ?_, fun y hy ↦ False.elim (hy.not_ge (hmin hy.le)),
          fun _ hl ↦ False.elim (hl.not_isMin hmin)⟩
        exact le_of_not_gt fun hlt ↦ hlt.not_ge (hmin hlt.le)
      · by_cases hlim : Order.IsSuccLimit x
        · have heq : shift x = wfSup (Set.range fun y : Set.Iio x ↦ shift y.val) := by
            rw [hshift_eq]; dsimp only [stepS]
            rw [dite_eq_right_of_eq_false (eq_false hmin),
              dite_eq_left_of_eq_true (eq_true hlim)]
          obtain ⟨u, hu⟩ := exists_gt_of_card_lt Cardinal.isRegular_aleph_one
            (fun y : Set.Iio x ↦ shift y.val)
            ((mk_Iio_aleph_one_le_aleph0 x).trans_lt Cardinal.aleph0_lt_aleph_one)
          have hlub : IsLUB (Set.range fun y : Set.Iio x ↦ shift y.val) (shift x) := by
            rw [heq]; exact isLUB_wfSup ⟨u, by rintro _ ⟨y, rfl⟩; exact (hu y).le⟩
          have hstrict : ∀ y < x, shift y < shift x := fun y hyx ↦ by
            obtain ⟨y', hyy', hy'x⟩ : ∃ y', y < y' ∧ y' < x := by
              by_contra! hall
              exact hlim.isSuccPrelimit y ⟨hyx, fun z h1 h2 ↦ (hall z h1).not_gt h2⟩
            exact ((ih y' hy'x).2.2.1 y hyy').trans_le
              (hlub.1 (Set.mem_range_self (⟨y', hy'x⟩ : Set.Iio x)))
          have hne_x : (Set.Iio x).Nonempty := by
            by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
            exact hmin fun z _ ↦ le_of_not_gt fun hlt ↦ Set.notMem_empty z (h ▸ hlt)
          obtain ⟨y₀, hy₀⟩ := hne_x
          have hx_le : x ≤ shift x := le_of_not_gt fun hlt ↦
            (ih (shift x) hlt).2.1.not_gt (hstrict (shift x) hlt)
          exact ⟨(ih y₀ hy₀).1.trans (hstrict y₀ hy₀).le, hx_le, hstrict, fun _ _ ↦ hlub⟩
        · have hne_x : (Set.Iio x).Nonempty := by
            by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
            exact hmin fun z _ ↦ le_of_not_gt fun hlt ↦ Set.notMem_empty z (h ▸ hlt)
          let x₀ := Classical.choose (exists_immPred hne_x hlim)
          have hx₀_lt : x₀ < x := (Classical.choose_spec (exists_immPred hne_x hlim)).1
          have hx₀_max : ∀ y < x, y ≤ x₀ := (Classical.choose_spec (exists_immPred hne_x hlim)).2
          have heq : shift x = Classical.choose
              (exists_immSucc Cardinal.isRegular_aleph_one.aleph0_le (shift x₀)) := by
            rw [hshift_eq]; dsimp only [stepS]
            rw [dite_eq_right_of_eq_false (eq_false hmin),
              dite_eq_right_of_eq_false (eq_false hlim)]
          have hgt : shift x₀ < shift x := by
            rw [heq]
            exact (Classical.choose_spec
              (exists_immSucc Cardinal.isRegular_aleph_one.aleph0_le (shift x₀))).1
          have hstrict : ∀ y < x, shift y < shift x := fun y hyx ↦ by
            rcases (hx₀_max y hyx).eq_or_lt with rfl | hyx₀
            · exact hgt
            · exact ((ih x₀ hx₀_lt).2.2.1 y hyx₀).trans hgt
          have hx_le : x ≤ shift x := le_of_not_gt fun hlt ↦
            (hgt.not_ge ((ih x₀ hx₀_lt).2.1.trans' (hx₀_max (shift x) hlt)))
          exact ⟨(ih x₀ hx₀_lt).1.trans hgt.le, hx_le, hstrict, fun _ hl ↦ False.elim (hlim hl)⟩
  exact ⟨shift, fun x y hlt ↦ (hmain y).2.2.1 x hlt, fun x ↦ (hmain x).1,
    fun k ↦ ⟨k, (hmain k).2.1⟩, fun x hne hl ↦ (hmain x).2.2.2 hne hl⟩

private lemma exists_max_pcfSetOn_of_isProgressiveRegularFamily {ι : Type u}
    {a : ι → Cardinal.{u}} (ha : IsProgressiveRegularFamily a) (t : Set ι) (ht : t.Nonempty) :
    ∃ ν : Cardinal.{u}, ν ∈ pcfSetOn a t ∧ ∀ ρ ∈ pcfSetOn a t, ρ ≤ ν := by
  classical
  let B : ∀ ρ : Cardinal.{u}, ρ ∈ pcfSet a → Set ι := fun ρ hρ ↦
    Classical.choose (exists_isPcfGenerator_of_isProgressiveRegularFamily ha hρ)
  have hB : ∀ ρ (hρ : ρ ∈ pcfSet a), IsPcfGenerator a ρ (B ρ hρ) := fun ρ hρ ↦
    Classical.choose_spec (exists_isPcfGenerator_of_isProgressiveRegularFamily ha hρ)
  obtain ⟨F, hF_mem, hF_cov⟩ :=
    exists_finset_generator_cover_of_isProgressiveRegularFamily ha B hB t
  have hF_ne : F.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := ht
    obtain ⟨ρ, _, hρF, _⟩ := hF_cov i₀ hi₀
    exact ⟨ρ, hρF⟩
  refine ⟨F.max' hF_ne, hF_mem _ (Finset.max'_mem F hF_ne), fun ρ hρ ↦ ?_⟩
  obtain ⟨U, htU, hU⟩ := mem_pcfSetOn_iff.mp hρ
  have hfin_union : ∀ G : Finset Cardinal.{u},
      (⋃ μ ∈ G, if hμ : μ ∈ pcfSet a then B μ hμ else ∅) ∈ U →
      ∃ μ ∈ G, (if hμ : μ ∈ pcfSet a then B μ hμ else ∅) ∈ U := by
    intro G
    induction G using Finset.induction with
    | empty =>
      intro hmem
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty] at hmem
      exact False.elim (U.empty_notMem hmem)
    | @insert μ₀ G hni ih =>
      intro hmem
      have heq : (⋃ μ ∈ insert μ₀ G, if hμ : μ ∈ pcfSet a then B μ hμ else ∅) =
          (if hμ : μ₀ ∈ pcfSet a then B μ₀ hμ else ∅) ∪
            (⋃ μ ∈ G, if hμ : μ ∈ pcfSet a then B μ hμ else ∅) := by
        ext i; simp only [Finset.mem_insert, Set.mem_iUnion, Set.mem_union]
        exact ⟨fun ⟨μ, hμ, hi⟩ ↦ hμ.elim (fun e ↦ Or.inl (e ▸ hi)) (fun hG ↦ Or.inr ⟨μ, hG, hi⟩),
          fun h ↦ h.elim (fun hi ↦ ⟨μ₀, Or.inl rfl, hi⟩)
            (fun ⟨μ, hG, hi⟩ ↦ ⟨μ, Or.inr hG, hi⟩)⟩
      rcases Ultrafilter.union_mem_iff.mp (heq ▸ hmem) with h1 | h2
      · exact ⟨μ₀, Finset.mem_insert_self _ _, h1⟩
      · obtain ⟨μ, hμG, hμU⟩ := ih h2
        exact ⟨μ, Finset.mem_insert_of_mem hμG, hμU⟩
  have hcov_U : (⋃ μ ∈ F, if hμ : μ ∈ pcfSet a then B μ hμ else ∅) ∈ U :=
    U.sets_of_superset htU fun i hi ↦ by
      obtain ⟨μ, hμ, hμF, hiB⟩ := hF_cov i hi
      refine Set.mem_iUnion.mpr ⟨μ, Set.mem_iUnion.mpr ⟨hμF, ?_⟩⟩
      rw [dite_eq_left_of_eq_true (eq_true hμ)]; exact hiB
  obtain ⟨μ, hμF, hBU⟩ := hfin_union F hcov_U
  have hμ : μ ∈ pcfSet a := pcfSetOn_univ a ▸ pcfSetOn_mono (Set.subset_univ t) (hF_mem μ hμF)
  rw [dite_eq_left_of_eq_true (eq_true hμ)] at hBU
  have hle_μ : ρ ≤ μ :=
    mem_pcfLeIdeal_iff_pcfSetOn.mp (hB μ hμ).mem_pcfLeIdeal ρ (mem_pcfSetOn_iff.mpr ⟨U, hBU, hU⟩)
  exact hle_μ.trans (Finset.le_max' F μ hμF)

/-- **Shelah, *Cardinal Arithmetic*, Chapter IX, Claim 1.6**: under
`Cardinal.ShelahStrongHypothesis` and the inductive countable-covering hypothesis below `lam`
(`ℵ₁ < lam`), no countable set `Λ ⊆ lam.ord.ToType` of high-cofinality limit-cardinal indices can
be an unbounded regressive obstacle for `lam`. -/
theorem not_exists_hasUnboundedRegObstacle_of_ssh
    (hssh : Cardinal.ShelahStrongHypothesis.{u}) {lam : Cardinal.{u}}
    (hlam_gt : ℵ₁ < lam)
    (hrec : ∀ ν < lam,
      Order.cof (PaperLib.Order.CountableSubsetPoset ν.ord.ToType) ≤ Order.succ ν)
    {Λ : Set lam.ord.ToType} (hobs : HasUnboundedRegObstacle lam Λ) : False := by
  classical
  have hlam_ne : Nonempty lam.ord.ToType :=
    nonempty_toType (Cardinal.aleph0_pos.trans (Cardinal.aleph0_lt_aleph_one.trans hlam_gt))
  have hlam_succ_inf : ℵ₀ ≤ Order.succ lam :=
    (Cardinal.aleph0_lt_aleph_one.trans (hlam_gt.trans (Order.lt_succ lam))).le
  have hne₁ : Nonempty (ℵ₁ : Cardinal.{u}).ord.ToType :=
    nonempty_toType Cardinal.isRegular_aleph_one.pos
  -- Step 1: `Λ` must be nonempty.
  have hΛ_ne : Λ.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have : IsEmpty Λ := Set.isEmpty_coe_sort.mpr hne
    refine hobs.2.2 isEmptyElim isEmptyElim ⟨{regBound0}, ?_, ?_, ?_⟩
    · rw [Cardinal.mk_singleton]
      exact Cardinal.one_le_iff_pos.mpr (zero_le.trans_lt (Order.lt_succ lam))
    · rintro _ rfl x hx; exact regBound0_lt hx
    · intro S _ hS _ _
      refine ⟨regBound0, Set.mem_singleton _, Classical.arbitrary _, fun x hxS _ _ ↦ ?_⟩
      have hx' := hS hxS
      rw [Set.iUnion_of_empty] at hx'
      exact False.elim hx'
  -- Step 2: Progressive regular family `a i := (cardIdx i.1).ord.cof > ℵ₁` on `ι := Λ`.
  let ι : Type u := Λ
  have : Nonempty ι := hΛ_ne.to_subtype
  let a : ι → Cardinal.{u} := fun i ↦ (cardIdx i.val).ord.cof
  have hι_cnt : #ι ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr hobs.1.to_subtype
  have hι_lt : #ι < ℵ₁ := hι_cnt.trans_lt Cardinal.aleph0_lt_aleph_one
  have ha_gt₁ : ∀ i : ι, ℵ₁ < a i := fun i ↦ (hobs.2.1 i.val i.property).2.2
  have ha_reg : ∀ i : ι, (a i).IsRegular := fun i ↦ by
    have hgt : ℵ₀ < cardIdx i.val :=
      (Cardinal.aleph0_lt_aleph_one.trans (ha_gt₁ i)).trans_le (Ordinal.cof_ord_le _)
    exact Cardinal.isRegular_cof (Cardinal.isSuccLimit_ord hgt.le)
  have ha_lt_lam : ∀ i : ι, a i < lam := fun i ↦ (Ordinal.cof_ord_le _).trans_lt (cardIdx_lt i.val)
  have ha : IsProgressiveRegularFamily a :=
    isProgressiveRegularFamily_iff.mpr fun i ↦ ⟨ha_reg i, hι_lt.trans (ha_gt₁ i)⟩
  have hpcf_le_succ : ∀ σ ∈ pcfSet a, σ ≤ Order.succ lam := fun σ hσ ↦
    le_succ_of_mem_pcfSet_of_ssh_of_countable hssh hι_cnt
      (fun i ↦ ⟨ha_reg i, Cardinal.aleph0_lt_aleph_one.trans (ha_gt₁ i), (ha_lt_lam i).le⟩) hσ
  have hpcf_gt₁ : ∀ σ ∈ pcfSet a, ℵ₁ < σ := fun σ hσ ↦
    lt_of_forall_lt_of_mem_pcfSet ha_gt₁ ha_reg hσ
  -- Step 3: Continuous cardinal-index cofinal maps `h i : (a i).ord.ToType → lam.ord.ToType`.
  choose h hh_mono hh_lt hh_cof hh_cont hh_ord hh_gt₁ using
    fun i : ι ↦ exists_continuous_cardIdx_cofinal (hobs.2.1 i.val i.property)
  -- Step 4: Universe-safe encoding of `pcfSet a` into `PcfIdx := Option m.ord.ToType`.
  obtain ⟨m, hm_mem, hm_max⟩ :=
    exists_max_pcfSetOn_of_isProgressiveRegularFamily ha Set.univ Set.univ_nonempty
  rw [pcfSetOn_univ] at hm_mem hm_max
  have hm_le_succ : m ≤ Order.succ lam := hpcf_le_succ m hm_mem
  let PcfIdx : Type u := Option m.ord.ToType
  have hPcfIdx_le : #PcfIdx ≤ Order.succ lam := by
    rw [Cardinal.mk_option, mk_ord_toType]
    exact (add_le_add_left hm_le_succ 1).trans_eq
      (Cardinal.add_eq_left hlam_succ_inf (Cardinal.one_lt_aleph0.le.trans hlam_succ_inf))
  let enc : ∀ σ : Cardinal.{u}, σ ∈ pcfSet a → PcfIdx := fun σ hσ ↦
    if hlt : σ < m then
      some (Classical.choose (Ordinal.typein_surj
        (· < · : m.ord.ToType → m.ord.ToType → Prop)
        (by rw [Ordinal.type_toType]; exact Cardinal.ord_lt_ord.mpr hlt)))
    else none
  let dec : PcfIdx → Cardinal.{u} := fun p ↦
    match p with
    | none => m
    | some x => (Ordinal.typein (· < · : m.ord.ToType → m.ord.ToType → Prop) x).card
  have hdec_enc : ∀ σ (hσ : σ ∈ pcfSet a), dec (enc σ hσ) = σ := fun σ hσ ↦ by
    dsimp only [enc]
    split_ifs with hlt
    · dsimp only [dec]
      rw [Classical.choose_spec (Ordinal.typein_surj
        (· < · : m.ord.ToType → m.ord.ToType → Prop)
        (by rw [Ordinal.type_toType]; exact Cardinal.ord_lt_ord.mpr hlt)), Cardinal.card_ord]
    · dsimp only [dec]
      exact le_antisymm (not_lt.mp hlt) (hm_max σ hσ)
  -- Step 5: Generators `B_a`, scales `f_a`, and `fStarGen ℵ₁`-bounds `g_a` for all `σ ∈ pcfSet a`.
  have hgen_ex : ∀ σ : Cardinal.{u}, σ ∈ pcfSet a →
      ∃ (B : Set ι) (f : σ.ord.ToType → ∀ i, (a i).ord.ToType) (g : ∀ i, (a i).ord.ToType),
        IsPcfGenerator a σ B ∧
        IsScaleOn a (pcfLtIdeal a σ) B σ f ∧
        ∀ α : σ.ord.ToType, (pcfLeIdeal a σ).IdealLt (fStarGen ℵ₁ f α) g := fun σ hσ ↦ by
    obtain ⟨B, hB⟩ := exists_isPcfGenerator_of_isProgressiveRegularFamily ha hσ
    have hscale_or := exists_isScaleOn_of_mem_pcfLeIdeal_of_isProgressiveRegularFamily
      ha hσ hB.mem_pcfLeIdeal
    obtain ⟨f, hf⟩ := hscale_or.resolve_left (not_mem_pcfLtIdeal_of_isPcfGenerator ha hσ hB)
    obtain ⟨g, hg⟩ := pcfLeIdeal_bounded_of_isProgressiveRegularFamily ha σ
      (by rw [mk_ord_toType]) (fun α : σ.ord.ToType ↦ fStarGen ℵ₁ f α)
    exact ⟨B, f, g, hB, hf, hg⟩
  let B_a : ∀ σ, σ ∈ pcfSet a → Set ι := fun σ hσ ↦ Classical.choose (hgen_ex σ hσ)
  let f_a : ∀ σ, σ ∈ pcfSet a → σ.ord.ToType → ∀ i, (a i).ord.ToType := fun σ hσ ↦
    Classical.choose (Classical.choose_spec (hgen_ex σ hσ))
  let g_a : ∀ σ, σ ∈ pcfSet a → ∀ i, (a i).ord.ToType := fun σ hσ ↦
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hgen_ex σ hσ)))
  have hB_a : ∀ σ (hσ : σ ∈ pcfSet a), IsPcfGenerator a σ (B_a σ hσ) := fun σ hσ ↦
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hgen_ex σ hσ)))).1
  have hf_a : ∀ σ (hσ : σ ∈ pcfSet a),
      IsScaleOn a (pcfLtIdeal a σ) (B_a σ hσ) σ (f_a σ hσ) := fun σ hσ ↦
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hgen_ex σ hσ)))).2.1
  have hg_a : ∀ σ (hσ : σ ∈ pcfSet a) (α : σ.ord.ToType),
      (pcfLeIdeal a σ).IdealLt (fStarGen ℵ₁ (f_a σ hσ) α) (g_a σ hσ) := fun σ hσ ↦
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hgen_ex σ hσ)))).2.2
  -- Step 6: Apply Shelah Ch. IX, Claim 1.7 to every `(p : PcfIdx, α : (dec p).ord.ToType)` where
  -- `dec p ∈ pcfSet a`, and form the finite-max-closed dominating pool `ℱ_M` of size `≤ lam⁺`.
  let T_cf : ∀ (p : PcfIdx) (_ : dec p ∈ pcfSet a), (dec p).ord.ToType → Set ι :=
    fun p hp α ↦ {i : ι | Order.cof (Set.Iio (fStarGen ℵ₁ (f_a (dec p) hp) α i)) = ℵ₁}
  let L_cf : ∀ (p : PcfIdx) (hp : dec p ∈ pcfSet a) (α : (dec p).ord.ToType),
      T_cf p hp α → Cardinal.{u} :=
    fun p hp α i ↦ cardIdx (h i.val (fStarGen ℵ₁ (f_a (dec p) hp) α i.val))
  have h17_ex : ∀ (p : PcfIdx) (hp : dec p ∈ pcfSet a) (α : (dec p).ord.ToType),
      ∃ (β : T_cf p hp α → Cardinal.{u}), (∀ i, β i < L_cf p hp α i) ∧
        HasRegDomFamilyOn lam
          (⋃ i : T_cf p hp α, {y : lam.ord.ToType | β i ≤ cardIdx y ∧ cardIdx y < L_cf p hp α i})
          (Order.succ lam) := fun p hp α ↦
    hasRegDomFamilyOn_tail_union_of_cof_aleph_one hssh hlam_gt hrec
      ((Cardinal.mk_set_le _).trans hι_cnt) fun i ↦
        ⟨hh_gt₁ i.val _, cardIdx_lt _,
          cof_ord_cardIdx_eq_aleph_one_of_cof_Iio (hh_mono i.val) (hh_cont i.val)
              (hh_ord i.val) i.property⟩
  let β_17 : ∀ (p : PcfIdx) (hp : dec p ∈ pcfSet a) (α : (dec p).ord.ToType),
      T_cf p hp α → Cardinal.{u} := fun p hp α ↦ Classical.choose (h17_ex p hp α)
  let ℱ_17 : ∀ (p : PcfIdx) (hp : dec p ∈ pcfSet a) (α : (dec p).ord.ToType),
      Set (lam.ord.ToType → lam.ord.ToType) :=
    fun p hp α ↦ Classical.choose (Classical.choose_spec (h17_ex p hp α)).2
  have hβ_17_lt : ∀ p hp α i, β_17 p hp α i < L_cf p hp α i := fun p hp α ↦
    (Classical.choose_spec (h17_ex p hp α)).1
  have hℱ_17_spec : ∀ p hp α,
      #(ℱ_17 p hp α) ≤ Order.succ lam ∧
      (∀ f ∈ ℱ_17 p hp α, ∀ x, IsRegIdx x → f x < x) ∧
      ∀ (S : Set lam.ord.ToType) (g : lam.ord.ToType → lam.ord.ToType),
        S ⊆ (⋃ i : T_cf p hp α,
          {y : lam.ord.ToType | β_17 p hp α i ≤ cardIdx y ∧ cardIdx y < L_cf p hp α i}) →
        S.Countable → (∀ x ∈ S, IsRegIdx x → g x < x) →
        ∃ f ∈ ℱ_17 p hp α, ∃ b : lam.ord.ToType, ∀ x ∈ S, b ≤ x → IsRegIdx x → g x < f x :=
    fun p hp α ↦ Classical.choose_spec (Classical.choose_spec (h17_ex p hp α)).2
  let ℱ_raw : Set (lam.ord.ToType → lam.ord.ToType) :=
    ⋃ (p : PcfIdx) (α : (dec p).ord.ToType), if hp : dec p ∈ pcfSet a then ℱ_17 p hp α else ∅
  have hℱ_raw_card : #ℱ_raw ≤ Order.succ lam := by
    have hinner : ∀ p : PcfIdx,
        #(⋃ α : (dec p).ord.ToType, if hp : dec p ∈ pcfSet a then ℱ_17 p hp α else ∅) ≤
          Order.succ lam := fun p ↦ by
      by_cases hp : dec p ∈ pcfSet a
      · calc #(⋃ α : (dec p).ord.ToType, if hp' : dec p ∈ pcfSet a then ℱ_17 p hp' α else ∅)
            ≤ Cardinal.sum (fun α : (dec p).ord.ToType ↦
                #(if hp' : dec p ∈ pcfSet a then ℱ_17 p hp' α else ∅ : Set _)) :=
              Cardinal.mk_iUnion_le_sum_mk
          _ ≤ #((dec p).ord.ToType) * ⨆ α : (dec p).ord.ToType,
                #(if hp' : dec p ∈ pcfSet a then ℱ_17 p hp' α else ∅ : Set _) :=
              Cardinal.sum_le_mk_mul_iSup _
          _ ≤ Order.succ lam * Order.succ lam := mul_le_mul'
              ((mk_ord_toType _).trans_le (hpcf_le_succ _ hp))
              (ciSup_le' fun α ↦ by
                rw [dite_eq_left_of_eq_true (eq_true hp)]; exact (hℱ_17_spec p hp α).1)
          _ = Order.succ lam := Cardinal.mul_eq_self hlam_succ_inf
      · have hem : (⋃ α : (dec p).ord.ToType,
            if hp' : dec p ∈ pcfSet a then ℱ_17 p hp' α else ∅) = ∅ := by
          ext f; simp [hp]
        rw [hem]; simp
    calc #ℱ_raw
        ≤ Cardinal.sum (fun p : PcfIdx ↦
            #(⋃ α : (dec p).ord.ToType, if hp : dec p ∈ pcfSet a then ℱ_17 p hp α else ∅)) :=
          Cardinal.mk_iUnion_le_sum_mk
      _ ≤ #PcfIdx * ⨆ p : PcfIdx,
            #(⋃ α : (dec p).ord.ToType, if hp : dec p ∈ pcfSet a then ℱ_17 p hp α else ∅) :=
          Cardinal.sum_le_mk_mul_iSup _
      _ ≤ Order.succ lam * Order.succ lam := mul_le_mul' hPcfIdx_le (ciSup_le' hinner)
      _ = Order.succ lam := Cardinal.mul_eq_self hlam_succ_inf
  have hℱ_raw_reg : ∀ f ∈ ℱ_raw, ∀ x, IsRegIdx x → f x < x := fun f hf x hx ↦ by
    obtain ⟨p, hp'⟩ := Set.mem_iUnion.mp hf
    obtain ⟨α, hα'⟩ := Set.mem_iUnion.mp hp'
    by_cases hp : dec p ∈ pcfSet a
    · rw [dite_eq_left_of_eq_true (eq_true hp)] at hα'
      exact (hℱ_17_spec p hp α).2.1 f hα' x hx
    · rw [dite_eq_right_of_eq_false (eq_false hp)] at hα'
      exact False.elim hα'
  let ℱ_M : Set (lam.ord.ToType → lam.ord.ToType) :=
    Set.range (fun fs : List ℱ_raw ↦ maxList (fs.map Subtype.val))
  have hℱ_M_card : #ℱ_M ≤ Order.succ lam :=
    Cardinal.mk_range_le.trans
      ((Cardinal.mk_list_le_max _).trans (max_le hlam_succ_inf hℱ_raw_card))
  have hℱ_M_reg : ∀ f ∈ ℱ_M, ∀ x, IsRegIdx x → f x < x := by
    rintro _ ⟨fs, rfl⟩ x hx
    exact maxList_reg _ (fun g hg ↦ by
      obtain ⟨g', _, rfl⟩ := List.mem_map.mp hg
      exact hℱ_raw_reg g'.val g'.property) x hx
  -- Step 7: For every `χ : ∀ i, (a i).ord.ToType`, extract a bad pair `(badSet χ, badFun χ)`
  -- missed by `ℱ_M` on `⋃ i, [h i (χ i), i.1)`.
  have hbad_ex : ∀ χ : ∀ i : ι, (a i).ord.ToType,
      ∃ (S : Set lam.ord.ToType) (g : lam.ord.ToType → lam.ord.ToType),
        S ⊆ (⋃ i : ι, {y : lam.ord.ToType | h i (χ i) ≤ y ∧ y < i.val}) ∧
        S.Countable ∧ (∀ y ∈ S, IsRegIdx y → g y < y) ∧
        ∀ f ∈ ℱ_M, ∀ b : lam.ord.ToType, ∃ y ∈ S, b ≤ y ∧ IsRegIdx y ∧ ¬ g y < f y := fun χ ↦ by
    have hnot := hobs.2.2 (fun i ↦ h i (χ i)) (fun i ↦ hh_lt i (χ i))
    have hnot' : ¬ ∀ (S : Set lam.ord.ToType) (g : lam.ord.ToType → lam.ord.ToType),
        S ⊆ (⋃ i : ι, {y : lam.ord.ToType | h i (χ i) ≤ y ∧ y < i.val}) → S.Countable →
        (∀ y ∈ S, IsRegIdx y → g y < y) →
        ∃ f ∈ ℱ_M, ∃ b : lam.ord.ToType, ∀ y ∈ S, b ≤ y → IsRegIdx y → g y < f y := fun hall ↦
      hnot ⟨ℱ_M, hℱ_M_card, hℱ_M_reg, hall⟩
    push Not at hnot'
    obtain ⟨S, g, hSsub, hScnt, hg, hmiss⟩ := hnot'
    exact ⟨S, g, hSsub, hScnt, hg, fun f hf b ↦ by
      obtain ⟨y, hyS, hby, hyreg, hle⟩ := hmiss f hf b
      exact ⟨y, hyS, hby, hyreg, hle.not_gt⟩⟩
  let badSet : (∀ i : ι, (a i).ord.ToType) → Set lam.ord.ToType :=
    fun χ ↦ Classical.choose (hbad_ex χ)
  let badFun : (∀ i : ι, (a i).ord.ToType) → lam.ord.ToType → lam.ord.ToType :=
    fun χ ↦ Classical.choose (Classical.choose_spec (hbad_ex χ))
  have hbad_spec : ∀ χ,
      badSet χ ⊆ (⋃ i : ι, {y : lam.ord.ToType | h i (χ i) ≤ y ∧ y < i.val}) ∧
      (badSet χ).Countable ∧
      (∀ y ∈ badSet χ, IsRegIdx y → badFun χ y < y) ∧
      ∀ f ∈ ℱ_M, ∀ b : lam.ord.ToType,
        ∃ y ∈ badSet χ, b ≤ y ∧ IsRegIdx y ∧ ¬ badFun χ y < f y :=
    fun χ ↦ Classical.choose_spec (Classical.choose_spec (hbad_ex χ))
  -- Step 8: Build the continuous strictly increasing `ω₁`-chain `seq : ω₁ → Claim16State`.
  have hne_a : ∀ i : ι, Nonempty (a i).ord.ToType := fun i ↦ nonempty_toType (ha_reg i).pos
  have hne_pcf : ∀ σ, σ ∈ pcfSet a → Nonempty σ.ord.ToType := fun σ hσ ↦
    nonempty_toType (isRegular_of_mem_pcfSet hσ).pos
  have hnomax_pcf : ∀ σ, σ ∈ pcfSet a → NoMaxOrder σ.ord.ToType := fun σ hσ ↦
    Cardinal.noMaxOrder (isRegular_of_mem_pcfSet hσ).aleph0_le
  -- Successor helper: given a previous state and the history `ih` on `Set.Iio ζ` (with immediate
  -- predecessor `ζ₀ < ζ`), construct the next `Claim16State`.
  have hsucc_ex : ∀ (ζ : (ℵ₁ : Cardinal.{u}).ord.ToType) (ζ₀ : (ℵ₁ : Cardinal.{u}).ord.ToType)
      (hζ₀ : ζ₀ < ζ) (prev : ∀ r < ζ, Claim16State a dec),
      ∃ st : Claim16State a dec,
        (∀ i, (prev ζ₀ hζ₀).χ i < st.χ i) ∧
        (∀ p (hp : p ∈ (prev ζ₀ hζ₀).P) (i : ι),
          g_a (dec p) ((prev ζ₀ hζ₀).hP_sub p hp) i < st.χ i ∧
          f_a (dec p) ((prev ζ₀ hζ₀).hP_sub p hp)
            ((prev ζ₀ hζ₀).η (dec p) ((prev ζ₀ hζ₀).hP_sub p hp)) i < st.χ i) ∧
        (∀ i : ι, ∀ y ∈ badSet (prev ζ₀ hζ₀).χ, y < i.val → y < h i (st.χ i)) ∧
        (∀ σ (hσ : σ ∈ pcfSet a), (prev ζ₀ hζ₀).η σ hσ < st.η σ hσ) ∧
        (∀ σ (hσ : σ ∈ pcfSet a), enc σ hσ ∈ (prev ζ₀ hζ₀).P →
          ∃ β < st.η σ hσ,
            {i : ι | i ∈ B_a σ hσ ∧ ¬ (prev ζ₀ hζ₀).χ i < f_a σ hσ β i} ∈ pcfLtIdeal a σ) ∧
        (prev ζ₀ hζ₀).S ⊆ st.S ∧
        (∀ t ∈ (prev ζ₀ hζ₀).S, ∀ (m j : Set.Iio ζ),
          ∀ p (hp : p ∈ (prev ζ₀ hζ₀).P),
            {i : ι | i ∈ t ∧ ¬ (prev m.val m.property).χ i <
              f_a (dec p) ((prev ζ₀ hζ₀).hP_sub p hp)
                ((prev j.val j.property).η (dec p) ((prev ζ₀ hζ₀).hP_sub p hp)) i} ∈ st.S) ∧
        (prev ζ₀ hζ₀).P ⊆ st.P ∧
        (∀ t ∈ st.S, ∀ σ (hσ : σ ∈ pcfSet a),
          (σ ∈ pcfSetOn a t ∧ ∀ ρ ∈ pcfSetOn a t, ρ ≤ σ) → enc σ hσ ∈ st.P) := by
    intro ζ ζ₀ hζ₀ prev
    let s₀ := prev ζ₀ hζ₀
    -- 8a. Next `χ`: beat `s₀.χ i`, `g_a`, `f_a (s₀.η)`, and `badSet s₀.χ`.
    have hχ_ex : ∀ i : ι, ∃ u : (a i).ord.ToType,
        s₀.χ i < u ∧
        (∀ p (hp : p ∈ s₀.P),
          g_a (dec p) (s₀.hP_sub p hp) i < u ∧
          f_a (dec p) (s₀.hP_sub p hp) (s₀.η (dec p) (s₀.hP_sub p hp)) i < u) ∧
        (∀ y ∈ badSet s₀.χ, y < i.val → y < h i u) := fun i ↦ by
      obtain ⟨u₁, hu₁⟩ := exists_gt_of_card_lt (ha_reg i)
        (fun p : s₀.P ↦ g_a (dec p.val) (s₀.hP_sub p.val p.property) i) (s₀.hP_lt.trans (ha_gt₁ i))
      obtain ⟨u₂, hu₂⟩ := exists_gt_of_card_lt (ha_reg i)
        (fun p : s₀.P ↦ f_a (dec p.val) (s₀.hP_sub p.val p.property) (s₀.η (dec p.val)
            (s₀.hP_sub p.val p.property)) i)
        (s₀.hP_lt.trans (ha_gt₁ i))
      let Bi : Set lam.ord.ToType := {y ∈ badSet s₀.χ | y < i.val}
      have hBi_lt : #Bi < a i :=
        (Cardinal.mk_le_aleph0_iff.mpr
          (((hbad_spec s₀.χ).2.1.mono
            (show Bi ⊆ badSet s₀.χ from fun _ h ↦ h.1)).to_subtype)).trans_lt
            (Cardinal.aleph0_lt_aleph_one.trans (ha_gt₁ i))
      obtain ⟨u₃, hu₃⟩ := exists_gt_of_card_lt (ha_reg i)
        (fun y : Bi ↦ Classical.choose (hh_cof i y.val y.property.2)) hBi_lt
      have hnomax_ai : NoMaxOrder (a i).ord.ToType := Cardinal.noMaxOrder (ha_reg i).aleph0_le
      obtain ⟨u, hu⟩ := exists_gt (max (max (s₀.χ i) u₁) (max u₂ u₃))
      refine ⟨u, ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hu, fun p hp ↦
        ⟨(hu₁ ⟨p, hp⟩).trans_le (((le_max_right _ _).trans (le_max_left _ _)).trans hu.le),
         (hu₂ ⟨p, hp⟩).trans_le (((le_max_left _ _).trans (le_max_right _ _)).trans hu.le)⟩,
        fun y hy hyi ↦ ?_⟩
      have h1 : y < h i (Classical.choose (hh_cof i y hyi)) :=
        Classical.choose_spec (hh_cof i y hyi)
      have h2 : Classical.choose (hh_cof i y hyi) < u :=
        (hu₃ ⟨y, hy, hyi⟩).trans_le (((le_max_right _ _).trans (le_max_right _ _)).trans hu.le)
      exact h1.trans (hh_mono i h2)
    choose χ' hχ'_gt hχ'_pf hχ'_bad using hχ_ex
    -- 8b. Next `η`: strictly increase, and beat scale witness for `enc σ hσ ∈ s₀.P`.
    have hη_ex : ∀ σ (hσ : σ ∈ pcfSet a), ∃ v : σ.ord.ToType,
        s₀.η σ hσ < v ∧
        (enc σ hσ ∈ s₀.P → ∃ β < v,
          {i : ι | i ∈ B_a σ hσ ∧ ¬ s₀.χ i < f_a σ hσ β i} ∈ pcfLtIdeal a σ) := fun σ hσ ↦ by
      have := hnomax_pcf σ hσ
      by_cases hmem : enc σ hσ ∈ s₀.P
      · obtain ⟨β, hβ⟩ := (isScaleOn_iff.mp (hf_a σ hσ)).2 s₀.χ
        obtain ⟨v, hv⟩ := exists_gt (max (s₀.η σ hσ) β)
        exact ⟨v, (le_max_left _ _).trans_lt hv,
          fun _ ↦ ⟨β, (le_max_right _ _).trans_lt hv, hβ⟩⟩
      · obtain ⟨v, hv⟩ := exists_gt (s₀.η σ hσ)
        exact ⟨v, hv, fun h ↦ False.elim (hmem h)⟩
    let η' : ∀ σ, σ ∈ pcfSet a → σ.ord.ToType := fun σ hσ ↦ Classical.choose (hη_ex σ hσ)
    -- 8c. Next `S`: close under `t \ {i | χ_m i < f_p (η_j) i}`.
    let S_add : Set (Set ι) := Set.range
      (fun q : s₀.S × Set.Iio ζ × Set.Iio ζ × s₀.P ↦
        {i : ι | i ∈ q.1.val ∧ ¬ (prev q.2.1.val q.2.1.property).χ i <
          f_a (dec q.2.2.2.val) (s₀.hP_sub q.2.2.2.val q.2.2.2.property)
            ((prev q.2.2.1.val q.2.2.1.property).η (dec q.2.2.2.val)
                (s₀.hP_sub q.2.2.2.val q.2.2.2.property)) i})
    let S' : Set (Set ι) := s₀.S ∪ S_add
    have hIio_lt : #(Set.Iio ζ) < ℵ₁ :=
      (mk_Iio_aleph_one_le_aleph0 ζ).trans_lt Cardinal.aleph0_lt_aleph_one
    have hS_add_lt : #S_add < ℵ₁ := by
      refine Cardinal.mk_range_le.trans_lt ?_
      simp only [Cardinal.mk_prod, Cardinal.lift_id]
      exact Cardinal.mul_lt_of_lt Cardinal.isRegular_aleph_one.aleph0_le s₀.hS_lt
        (Cardinal.mul_lt_of_lt Cardinal.isRegular_aleph_one.aleph0_le hIio_lt
          (Cardinal.mul_lt_of_lt Cardinal.isRegular_aleph_one.aleph0_le hIio_lt s₀.hP_lt))
    have hS'_lt : #S' < ℵ₁ := (Cardinal.mk_union_le _ _).trans_lt
      (Cardinal.add_lt_of_lt Cardinal.isRegular_aleph_one.aleph0_le s₀.hS_lt hS_add_lt)
    -- 8d. Next `P`: add `enc (max pcfOn a t)` for every nonempty `t ∈ S'`.
    let P_add : Set PcfIdx := Set.range
      (fun t : {t : S' // t.val.Nonempty} ↦
        let σ := Classical.choose
            (exists_max_pcfSetOn_of_isProgressiveRegularFamily ha t.val.val t.property)
        have hσ : σ ∈ pcfSet a := pcfSetOn_univ a ▸ pcfSetOn_mono (Set.subset_univ t.val.val)
          (Classical.choose_spec
            (exists_max_pcfSetOn_of_isProgressiveRegularFamily ha t.val.val t.property)).1
        enc σ hσ)
    let P' : Set PcfIdx := s₀.P ∪ P_add
    have hP'_lt : #P' < ℵ₁ := by
      have hP_add_lt : #P_add < ℵ₁ :=
        Cardinal.mk_range_le.trans_lt ((Cardinal.mk_subtype_le _).trans_lt hS'_lt)
      exact (Cardinal.mk_union_le _ _).trans_lt
        (Cardinal.add_lt_of_lt Cardinal.isRegular_aleph_one.aleph0_le s₀.hP_lt hP_add_lt)
    have hP'_sub : ∀ p ∈ P', dec p ∈ pcfSet a := by
      rintro p (hp | ⟨t, rfl⟩)
      · exact s₀.hP_sub p hp
      · dsimp only
        have hσ_mem : Classical.choose
            (exists_max_pcfSetOn_of_isProgressiveRegularFamily ha t.val.val t.property) ∈
            pcfSet a :=
          pcfSetOn_univ a ▸ pcfSetOn_mono (Set.subset_univ t.val.val)
            (Classical.choose_spec
              (exists_max_pcfSetOn_of_isProgressiveRegularFamily ha t.val.val t.property)).1
        rw [hdec_enc _ hσ_mem]
        exact hσ_mem
    refine ⟨⟨χ', η', S', P', hS'_lt, hP'_lt, hP'_sub⟩, hχ'_gt, fun p hp i ↦ hχ'_pf i p hp,
      hχ'_bad,
      fun σ hσ ↦ (Classical.choose_spec (hη_ex σ hσ)).1,
      fun σ hσ ↦ (Classical.choose_spec (hη_ex σ hσ)).2,
      Set.subset_union_left, ?_, Set.subset_union_left, ?_⟩
    · intro t ht m j p hp
      exact Or.inr ⟨(⟨t, ht⟩, m, j, ⟨p, hp⟩), rfl⟩
    · intro t ht σ hσ ⟨hσ_mem, hσ_max⟩
      have htne : t.Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty] at h
        rw [h] at hσ_mem
        obtain ⟨U, hU_t, _⟩ := mem_pcfSetOn_iff.mp hσ_mem
        exact U.empty_notMem hU_t
      refine Or.inr ⟨⟨⟨t, ht⟩, htne⟩, ?_⟩
      dsimp only
      have hmax_spec := Classical.choose_spec
        (exists_max_pcfSetOn_of_isProgressiveRegularFamily ha t htne)
      have heq : Classical.choose (exists_max_pcfSetOn_of_isProgressiveRegularFamily ha t htne) =
          σ := le_antisymm (hσ_max _ hmax_spec.1) (hmax_spec.2 σ hσ_mem)
      have hcongr_enc : ∀ (σ₁ σ₂ : Cardinal.{u}) (h : σ₁ = σ₂) (h₁ : σ₁ ∈ pcfSet a)
          (h₂ : σ₂ ∈ pcfSet a), enc σ₁ h₁ = enc σ₂ h₂ := by rintro σ₁ σ₂ rfl _ _; rfl
      exact hcongr_enc _ _ heq (pcfSetOn_univ a ▸ pcfSetOn_mono (Set.subset_univ t) hmax_spec.1) hσ
  -- Assemble `seq : ω₁ → Claim16State a dec` via `WellFounded.fix`.
  let stepChain : ∀ ζ : (ℵ₁ : Cardinal.{u}).ord.ToType,
      (∀ r < ζ, Claim16State a dec) → Claim16State a dec := fun ζ ih ↦
    if hmin : IsMin ζ then
      ⟨fun i ↦ Classical.choice (hne_a i),
       fun σ hσ ↦ Classical.choice (hne_pcf σ hσ),
       {Set.univ}, {enc m hm_mem},
       by rw [Cardinal.mk_singleton]
          exact Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_aleph_one,
       by rw [Cardinal.mk_singleton]
          exact Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_aleph_one,
       by rintro _ rfl; rw [hdec_enc _ hm_mem]; exact hm_mem⟩
    else if hlim : Order.IsSuccLimit ζ then
      let S_lim := ⋃ r : Set.Iio ζ, (ih r.val r.property).S
      let P_lim := ⋃ r : Set.Iio ζ, (ih r.val r.property).P
      have hIio_le : #(Set.Iio ζ) ≤ ℵ₀ := mk_Iio_aleph_one_le_aleph0 ζ
      have hS_lim : #S_lim < ℵ₁ := by
        have hle : #S_lim ≤ ℵ₀ := by
          calc #S_lim ≤ Cardinal.sum (fun r : Set.Iio ζ ↦ #((ih r.val r.property).S)) :=
                Cardinal.mk_iUnion_le_sum_mk
            _ ≤ #(Set.Iio ζ) * ⨆ r : Set.Iio ζ, #((ih r.val r.property).S) :=
                Cardinal.sum_le_mk_mul_iSup _
            _ ≤ ℵ₀ * ℵ₀ := mul_le_mul' hIio_le (ciSup_le' fun r ↦ Order.le_of_lt_succ
                (Cardinal.succ_aleph0.symm ▸ (ih r.val r.property).hS_lt))
            _ = ℵ₀ := Cardinal.mul_eq_self le_rfl
        exact hle.trans_lt Cardinal.aleph0_lt_aleph_one
      have hP_lim : #P_lim < ℵ₁ := by
        have hle : #P_lim ≤ ℵ₀ := by
          calc #P_lim ≤ Cardinal.sum (fun r : Set.Iio ζ ↦ #((ih r.val r.property).P)) :=
                Cardinal.mk_iUnion_le_sum_mk
            _ ≤ #(Set.Iio ζ) * ⨆ r : Set.Iio ζ, #((ih r.val r.property).P) :=
                Cardinal.sum_le_mk_mul_iSup _
            _ ≤ ℵ₀ * ℵ₀ := mul_le_mul' hIio_le (ciSup_le' fun r ↦ Order.le_of_lt_succ
                (Cardinal.succ_aleph0.symm ▸ (ih r.val r.property).hP_lt))
            _ = ℵ₀ := Cardinal.mul_eq_self le_rfl
        exact hle.trans_lt Cardinal.aleph0_lt_aleph_one
      ⟨fun i ↦ @wfSup _ _ _ (hne_a i) (Set.range fun r : Set.Iio ζ ↦ (ih r.val r.property).χ i),
       fun σ hσ ↦ @wfSup _ _ _ (hne_pcf σ hσ)
         (Set.range fun r : Set.Iio ζ ↦ (ih r.val r.property).η σ hσ),
       S_lim, P_lim, hS_lim, hP_lim, fun p hp ↦ by
         obtain ⟨r, hpr⟩ := Set.mem_iUnion.mp hp
         exact (ih r.val r.property).hP_sub p hpr⟩
    else
      have hne : (Set.Iio ζ).Nonempty := by
        by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
        exact hmin fun z _ ↦ le_of_not_gt fun hlt ↦ Set.notMem_empty z (h ▸ hlt)
      let ζ₀ := Classical.choose (exists_immPred hne hlim)
      have hζ₀ : ζ₀ < ζ := (Classical.choose_spec (exists_immPred hne hlim)).1
      Classical.choose (hsucc_ex ζ ζ₀ hζ₀ ih)
  let seq : (ℵ₁ : Cardinal.{u}).ord.ToType → Claim16State a dec :=
    WellFounded.fix wellFounded_lt stepChain
  have hseq_eq : ∀ ζ, seq ζ = stepChain ζ (fun r _ ↦ seq r) := fun ζ ↦
    WellFounded.fix_eq wellFounded_lt stepChain ζ
  -- Step 9: Monotonicity, strict monotonicity, continuity, and successor properties of `seq`.
  have hseq_props : ∀ ζ : (ℵ₁ : Cardinal.{u}).ord.ToType,
      (∀ r < ζ, (∀ i, (seq r).χ i < (seq ζ).χ i) ∧
        (∀ σ (hσ : σ ∈ pcfSet a), (seq r).η σ hσ < (seq ζ).η σ hσ) ∧
        (seq r).S ⊆ (seq ζ).S ∧ (seq r).P ⊆ (seq ζ).P) ∧
      ((Set.Iio ζ).Nonempty → Order.IsSuccLimit ζ →
        (∀ i, IsLUB (Set.range fun r : Set.Iio ζ ↦ (seq r.val).χ i) ((seq ζ).χ i)) ∧
        (∀ σ (hσ : σ ∈ pcfSet a),
          IsLUB (Set.range fun r : Set.Iio ζ ↦ (seq r.val).η σ hσ) ((seq ζ).η σ hσ))) := by
    intro ζ
    induction ζ using WellFoundedLT.induction with
    | ind ζ ih =>
      by_cases hmin : IsMin ζ
      · exact ⟨fun r hr ↦ False.elim (hr.not_ge (hmin hr.le)),
          fun _ hl ↦ False.elim (hl.not_isMin hmin)⟩
      · by_cases hlim : Order.IsSuccLimit ζ
        · have hχ_lub : ∀ i, IsLUB (Set.range fun r : Set.Iio ζ ↦ (seq r.val).χ i) ((seq ζ).χ i) :=
            fun i ↦ by
              rw [hseq_eq]; dsimp only [stepChain]
              rw [dite_eq_right_of_eq_false (eq_false hmin),
                dite_eq_left_of_eq_true (eq_true hlim)]
              obtain ⟨u, hu⟩ := exists_gt_of_card_lt (ha_reg i)
                (fun r : Set.Iio ζ ↦ (seq r.val).χ i)
                ((mk_Iio_aleph_one_le_aleph0 ζ).trans_lt
                  (Cardinal.aleph0_lt_aleph_one.trans (ha_gt₁ i)))
              exact @isLUB_wfSup _ _ _ (hne_a i) _ ⟨u, by rintro _ ⟨r, rfl⟩; exact (hu r).le⟩
          have hη_lub : ∀ σ (hσ : σ ∈ pcfSet a),
              IsLUB (Set.range fun r : Set.Iio ζ ↦ (seq r.val).η σ hσ) ((seq ζ).η σ hσ) :=
            fun σ hσ ↦ by
              rw [hseq_eq]; dsimp only [stepChain]
              rw [dite_eq_right_of_eq_false (eq_false hmin),
                dite_eq_left_of_eq_true (eq_true hlim)]
              obtain ⟨u, hu⟩ := exists_gt_of_card_lt (isRegular_of_mem_pcfSet hσ)
                (fun r : Set.Iio ζ ↦ (seq r.val).η σ hσ)
                ((mk_Iio_aleph_one_le_aleph0 ζ).trans_lt
                  (Cardinal.aleph0_lt_aleph_one.trans (hpcf_gt₁ σ hσ)))
              exact @isLUB_wfSup _ _ _ (hne_pcf σ hσ) _ ⟨u, by rintro _ ⟨r, rfl⟩; exact (hu r).le⟩
          refine ⟨fun r hr ↦ ?_, fun _ _ ↦ ⟨hχ_lub, hη_lub⟩⟩
          obtain ⟨r', hrr', hr'ζ⟩ : ∃ r', r < r' ∧ r' < ζ := by
            by_contra! hall
            exact hlim.isSuccPrelimit r ⟨hr, fun z h1 h2 ↦ (hall z h1).not_gt h2⟩
          refine ⟨fun i ↦ ((ih r' hr'ζ).1 r hrr').1 i |>.trans_le
              ((hχ_lub i).1 (Set.mem_range_self (⟨r', hr'ζ⟩ : Set.Iio ζ))),
            fun σ hσ ↦ ((ih r' hr'ζ).1 r hrr').2.1 σ hσ |>.trans_le
              ((hη_lub σ hσ).1 (Set.mem_range_self (⟨r', hr'ζ⟩ : Set.Iio ζ))), ?_, ?_⟩
          · intro t ht
            rw [hseq_eq]; dsimp only [stepChain]
            rw [dite_eq_right_of_eq_false (eq_false hmin),
              dite_eq_left_of_eq_true (eq_true hlim)]
            exact Set.mem_iUnion.mpr ⟨⟨r, hr⟩, ht⟩
          · intro p hp
            rw [hseq_eq]; dsimp only [stepChain]
            rw [dite_eq_right_of_eq_false (eq_false hmin),
              dite_eq_left_of_eq_true (eq_true hlim)]
            exact Set.mem_iUnion.mpr ⟨⟨r, hr⟩, hp⟩
        · have hne : (Set.Iio ζ).Nonempty := by
            by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
            exact hmin fun z _ ↦ le_of_not_gt fun hlt ↦ Set.notMem_empty z (h ▸ hlt)
          let ζ₀ := Classical.choose (exists_immPred hne hlim)
          have hζ₀ : ζ₀ < ζ := (Classical.choose_spec (exists_immPred hne hlim)).1
          have hζ₀_max : ∀ r < ζ, r ≤ ζ₀ := (Classical.choose_spec (exists_immPred hne hlim)).2
          have heq : seq ζ = Classical.choose (hsucc_ex ζ ζ₀ hζ₀ (fun r _ ↦ seq r)) := by
            rw [hseq_eq]; dsimp only [stepChain]
            rw [dite_eq_right_of_eq_false (eq_false hmin),
              dite_eq_right_of_eq_false (eq_false hlim)]
          have hsp := Classical.choose_spec (hsucc_ex ζ ζ₀ hζ₀ (fun r _ ↦ seq r))
          rw [← heq] at hsp
          refine ⟨fun r hr ↦ ?_, fun _ hl ↦ False.elim (hlim hl)⟩
          rcases (hζ₀_max r hr).eq_or_lt with rfl | hrζ₀
          · exact ⟨hsp.1, hsp.2.2.2.1, hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.1⟩
          · have hp := (ih ζ₀ hζ₀).1 r hrζ₀
            exact ⟨fun i ↦ (hp.1 i).trans (hsp.1 i),
              fun σ hσ ↦ (hp.2.1 σ hσ).trans (hsp.2.2.2.1 σ hσ),
              hp.2.2.1.trans hsp.2.2.2.2.2.1,
              hp.2.2.2.trans hsp.2.2.2.2.2.2.2.1⟩
  have hχ_strict : ∀ i, StrictMono (fun ζ ↦ (seq ζ).χ i) := fun i r ζ h ↦ ((hseq_props ζ).1 r h).1 i
  have hη_strict : ∀ σ (hσ : σ ∈ pcfSet a), StrictMono (fun ζ ↦ (seq ζ).η σ hσ) :=
    fun σ hσ r ζ h ↦ ((hseq_props ζ).1 r h).2.1 σ hσ
  have hS_mono : Monotone (fun ζ ↦ (seq ζ).S) := fun r ζ h ↦
    h.eq_or_lt.elim (fun e ↦ e ▸ Set.Subset.rfl) (fun hlt ↦ ((hseq_props ζ).1 r hlt).2.2.1)
  have hP_mono : Monotone (fun ζ ↦ (seq ζ).P) := fun r ζ h ↦
    h.eq_or_lt.elim (fun e ↦ e ▸ Set.Subset.rfl) (fun hlt ↦ ((hseq_props ζ).1 r hlt).2.2.2)
  have hseq_succ : ∀ ζ₀ : (ℵ₁ : Cardinal.{u}).ord.ToType,
      ∃ ζ : (ℵ₁ : Cardinal.{u}).ord.ToType, ζ₀ < ζ ∧
        (∀ p (hp : p ∈ (seq ζ₀).P) (i : ι),
          g_a (dec p) ((seq ζ₀).hP_sub p hp) i < (seq ζ).χ i ∧
          f_a (dec p) ((seq ζ₀).hP_sub p hp)
            ((seq ζ₀).η (dec p) ((seq ζ₀).hP_sub p hp)) i < (seq ζ).χ i) ∧
        (∀ i : ι, ∀ y ∈ badSet (seq ζ₀).χ, y < i.val → y < h i ((seq ζ).χ i)) ∧
        (∀ σ (hσ : σ ∈ pcfSet a), enc σ hσ ∈ (seq ζ₀).P →
          ∃ β < (seq ζ).η σ hσ,
            {i : ι | i ∈ B_a σ hσ ∧ ¬ (seq ζ₀).χ i < f_a σ hσ β i} ∈ pcfLtIdeal a σ) ∧
        (∀ t ∈ (seq ζ₀).S, ∀ (m j : Set.Iio ζ),
          ∀ p (hp : p ∈ (seq ζ₀).P),
            {i : ι | i ∈ t ∧ ¬ (seq m.val).χ i <
              f_a (dec p) ((seq ζ₀).hP_sub p hp)
                ((seq j.val).η (dec p) ((seq ζ₀).hP_sub p hp)) i} ∈ (seq ζ).S) ∧
        (∀ t ∈ (seq ζ).S, ∀ σ (hσ : σ ∈ pcfSet a),
          (σ ∈ pcfSetOn a t ∧ ∀ ρ ∈ pcfSetOn a t, ρ ≤ σ) → enc σ hσ ∈ (seq ζ).P) := by
    intro ζ₀
    obtain ⟨ζ, hζ₀ζ, hζ₀_max⟩ := exists_immSucc Cardinal.isRegular_aleph_one.aleph0_le ζ₀
    have hmin : ¬ IsMin ζ := fun hm ↦ hζ₀ζ.not_ge (hm hζ₀ζ.le)
    have hlim : ¬ Order.IsSuccLimit ζ := fun hl ↦
      hl.isSuccPrelimit ζ₀ ⟨hζ₀ζ, fun z h1 h2 ↦ (hζ₀_max z h2).not_gt h1⟩
    have hne : (Set.Iio ζ).Nonempty := ⟨ζ₀, hζ₀ζ⟩
    have hpred_eq : Classical.choose (exists_immPred hne hlim) = ζ₀ := by
      have hs := Classical.choose_spec (exists_immPred hne hlim)
      exact le_antisymm (hζ₀_max _ hs.1) (hs.2 ζ₀ hζ₀ζ)
    have hspec := Classical.choose_spec (hsucc_ex ζ ζ₀ hζ₀ζ (fun r _ ↦ seq r))
    have heq : seq ζ = Classical.choose (hsucc_ex ζ ζ₀ hζ₀ζ (fun r _ ↦ seq r)) := by
      rw [hseq_eq]; dsimp only [stepChain]
      rw [dite_eq_right_of_eq_false (eq_false hmin),
        dite_eq_right_of_eq_false (eq_false hlim)]
      have hcongr_ch : ∀ (a₁ a₂ : (ℵ₁ : Cardinal.{u}).ord.ToType) (hab : a₁ = a₂)
          (h₁ : a₁ < ζ) (h₂ : a₂ < ζ),
          Classical.choose (hsucc_ex ζ a₁ h₁ (fun r _ ↦ seq r)) =
          Classical.choose (hsucc_ex ζ a₂ h₂ (fun r _ ↦ seq r)) := by
        rintro a₁ a₂ rfl _ _; rfl
      exact hcongr_ch _ _ hpred_eq (Classical.choose_spec (exists_immPred hne hlim)).1 hζ₀ζ
    rw [← heq] at hspec
    exact ⟨ζ, hζ₀ζ, hspec.2.1, hspec.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2.2.1,
      hspec.2.2.2.2.2.2.2.2⟩
  -- Step 10: Limit functions `χ_δ` and `η_δ` at `δ = ℵ₁`.
  let χ_δ : ∀ i : ι, (a i).ord.ToType :=
    fun i ↦ @wfSup _ _ _ (hne_a i) (Set.range fun ζ ↦ (seq ζ).χ i)
  let η_δ : ∀ σ, σ ∈ pcfSet a → σ.ord.ToType :=
    fun σ hσ ↦ @wfSup _ _ _ (hne_pcf σ hσ) (Set.range fun ζ ↦ (seq ζ).η σ hσ)
  have hχ_δ_lub : ∀ i, IsLUB (Set.range fun ζ ↦ (seq ζ).χ i) (χ_δ i) := fun i ↦ by
    obtain ⟨u, hu⟩ := exists_gt_of_card_lt (ha_reg i) (fun ζ ↦ (seq ζ).χ i)
      ((mk_ord_toType ℵ₁).trans_lt (ha_gt₁ i))
    exact @isLUB_wfSup _ _ _ (hne_a i) _ ⟨u, by rintro _ ⟨ζ, rfl⟩; exact (hu ζ).le⟩
  have hη_δ_lub : ∀ σ (hσ : σ ∈ pcfSet a),
      IsLUB (Set.range fun ζ ↦ (seq ζ).η σ hσ) (η_δ σ hσ) := fun σ hσ ↦ by
    obtain ⟨u, hu⟩ := exists_gt_of_card_lt (isRegular_of_mem_pcfSet hσ) (fun ζ ↦ (seq ζ).η σ hσ)
      ((mk_ord_toType ℵ₁).trans_lt (hpcf_gt₁ σ hσ))
    exact @isLUB_wfSup _ _ _ (hne_pcf σ hσ) _ ⟨u, by rintro _ ⟨ζ, rfl⟩; exact (hu ζ).le⟩
  have hχ_δ_cof : ∀ i, Order.cof (Set.Iio (χ_δ i)) = ℵ₁ := fun i ↦
    (isClub_range_of_strictMono_continuous Cardinal.isRegular_aleph_one (hχ_strict i)
      (fun ζ hne hl ↦ ((hseq_props ζ).2 hne hl).1 i) (hχ_δ_lub i)).2.1
  have hχ_lt_δ : ∀ ζ i, (seq ζ).χ i < χ_δ i := fun ζ i ↦
    (isClub_range_of_strictMono_continuous Cardinal.isRegular_aleph_one (hχ_strict i)
      (fun k hne hl ↦ ((hseq_props k).2 hne hl).1 i) (hχ_δ_lub i)).1 ζ
  -- Step 11: Lemma 24 instantiated for every `σ ∈ pcfSet a` appearing in `(seq k₀).P`.
  have hL24 : ∀ σ (hσ : σ ∈ pcfSet a) (k₀ : (ℵ₁ : Cardinal.{u}).ord.ToType),
      enc σ hσ ∈ (seq k₀).P →
      Order.cof (Set.Iio (η_δ σ hσ)) = ℵ₁ ∧
      ∃ m j : (ℵ₁ : Cardinal.{u}).ord.ToType, k₀ ≤ m ∧ m < j ∧
        {i : ι | (seq m).χ i < f_a σ hσ ((seq j).η σ hσ) i} ⊆
          {i : ι | clubMinSup (f_a σ hσ) (η_δ σ hσ) i = χ_δ i} ∧
        IsPcfGenerator a σ {i : ι | (seq m).χ i < f_a σ hσ ((seq j).η σ hσ) i} := by
    intro σ hσ k₀ hk₀
    obtain ⟨shift, hs_strict, hs_ge, hs_cof, hs_cont⟩ := exists_shift_aleph_one k₀
    have hχ_lub' : ∀ i, IsLUB (Set.range fun x ↦ (seq (shift x)).χ i) (χ_δ i) := fun i ↦
      ⟨by rintro _ ⟨x, rfl⟩; exact (hχ_δ_lub i).1 (Set.mem_range_self _),
       fun u hu ↦ (hχ_δ_lub i).2 (by
         rintro _ ⟨k, rfl⟩
         obtain ⟨x, hx⟩ := hs_cof k
         exact ((hχ_strict i).monotone hx).trans (hu (Set.mem_range_self x)))⟩
    have hη_lub' : IsLUB (Set.range fun x ↦ (seq (shift x)).η σ hσ) (η_δ σ hσ) :=
      ⟨by rintro _ ⟨x, rfl⟩; exact (hη_δ_lub σ hσ).1 (Set.mem_range_self _),
       fun u hu ↦ (hη_δ_lub σ hσ).2 (by
         rintro _ ⟨k, rfl⟩
         obtain ⟨x, hx⟩ := hs_cof k
         exact ((hη_strict σ hσ).monotone hx).trans (hu (Set.mem_range_self x)))⟩
    have hη_cont' : ∀ x, (Set.Iio x).Nonempty → Order.IsSuccLimit x →
        IsLUB (Set.range fun y : Set.Iio x ↦ (seq (shift y.val)).η σ hσ)
          ((seq (shift x)).η σ hσ) := by
      intro x hne hl
      have hslub := hs_cont x hne hl
      have hsne : (Set.Iio (shift x)).Nonempty := by
        obtain ⟨y, hy⟩ := hne; exact ⟨shift y, hs_strict hy⟩
      have hslim : Order.IsSuccLimit (shift x) := by
        refine ⟨fun hm ↦ ?_, fun b hcov ↦ ?_⟩
        · obtain ⟨y, hy⟩ := hne; exact (hs_strict hy).not_ge (hm (hs_strict hy).le)
        · have hex : ∃ y : Set.Iio x, b < shift y.val := by
            by_contra! hall
            exact hcov.1.not_ge (hslub.2 (by rintro _ ⟨y, rfl⟩; exact hall y))
          obtain ⟨⟨y, hyx⟩, hby⟩ := hex
          exact hcov.2 hby (hs_strict hyx)
      have hlim_seq := ((hseq_props (shift x)).2 hsne hslim).2 σ hσ
      refine ⟨by rintro _ ⟨y, rfl⟩; exact (hη_strict σ hσ (hs_strict y.property)).le, fun u hu ↦ ?_⟩
      refine hlim_seq.2 ?_
      rintro _ ⟨⟨r, hr⟩, rfl⟩
      have hex : ∃ y : Set.Iio x, r < shift y.val := by
        by_contra! hall
        exact hr.not_ge (hslub.2 (by rintro _ ⟨y, rfl⟩; exact hall y))
      obtain ⟨y, hry⟩ := hex
      exact (hη_strict σ hσ hry).le.trans (hu (Set.mem_range_self y))
    have h24 := isPcfGenerator_clubMinSup_eq ha Cardinal.isRegular_aleph_one
      Cardinal.aleph0_lt_aleph_one hι_lt ha_gt₁ hσ (hB_a σ hσ) (hf_a σ hσ) (hg_a σ hσ)
      (fun x₁ x₂ hle i ↦ (hχ_strict i).monotone (hs_strict.monotone hle)) hχ_lub'
      ((hη_strict σ hσ).comp hs_strict) hη_cont' hη_lub'
      (fun i ↦ by
        obtain ⟨k₁, hk₀k₁, hsp⟩ := hseq_succ k₀
        have h1 := (hsp.1 (enc σ hσ) hk₀ i).1
        have hcongr : ∀ (τ : Cardinal.{u}) (hτeq : τ = σ) (hτ : τ ∈ pcfSet a),
            g_a τ hτ i = g_a σ hσ i := by rintro τ rfl _; rfl
        rw [hcongr _ (hdec_enc σ hσ) ((seq k₀).hP_sub (enc σ hσ) hk₀)] at h1
        exact h1.trans_le ((hχ_δ_lub i).1 (Set.mem_range_self k₁)))
      (fun x ↦ by
        obtain ⟨k', hsk', hsp⟩ := hseq_succ (shift x)
        obtain ⟨x', hx'⟩ := hs_cof k'
        have hxx' : x < x' := hs_strict.lt_iff_lt.mp (hsk'.trans_le hx')
        have hmem_sx : enc σ hσ ∈ (seq (shift x)).P := hP_mono (hs_ge x) hk₀
        refine ⟨x', hxx', fun i ↦ ?_⟩
        have h1 := (hsp.1 (enc σ hσ) hmem_sx i).2
        have hcongr : ∀ (τ : Cardinal.{u}) (hτeq : τ = σ) (hτ : τ ∈ pcfSet a),
            f_a τ hτ ((seq (shift x)).η τ hτ) i = f_a σ hσ ((seq (shift x)).η σ hσ) i := by
          rintro τ rfl _; rfl
        rw [hcongr _ (hdec_enc σ hσ) ((seq (shift x)).hP_sub (enc σ hσ) hmem_sx)] at h1
        exact h1.trans_le ((hχ_strict i).monotone hx'))
      (fun x ↦ by
        obtain ⟨k', hsk', hsp⟩ := hseq_succ (shift x)
        obtain ⟨x', hx'⟩ := hs_cof k'
        have hxx' : x < x' := hs_strict.lt_iff_lt.mp (hsk'.trans_le hx')
        have hmem_sx : enc σ hσ ∈ (seq (shift x)).P := hP_mono (hs_ge x) hk₀
        obtain ⟨β, hβ_lt, hβ_dom⟩ := hsp.2.2.1 σ hσ hmem_sx
        exact ⟨x', β, hxx', hβ_lt.trans_le ((hη_strict σ hσ).monotone hx'), hβ_dom⟩)
    obtain ⟨x₀, hx₀⟩ := h24.2.2.2
    obtain ⟨xj, hx₀j, hsub, hgen⟩ := hx₀ x₀ le_rfl
    exact ⟨h24.1, shift x₀, shift xj, hs_ge x₀, hs_strict hx₀j, hsub, hgen⟩
  -- Step 12: Finite PCF-generator decomposition covering `Set.univ : Set ι` by WF induction.
  have hdecomp : ∀ (n : Cardinal.{u}) (t : Set ι) (k_t : (ℵ₁ : Cardinal.{u}).ord.ToType),
      t ∈ (seq k_t).S → (∀ ρ ∈ pcfSetOn a t, ρ ≤ n) →
      ∃ L : List (Set ι × PcfIdx),
        (∀ q ∈ L, dec q.2 ∈ pcfSet a) ∧
        (∀ i ∈ t, ∃ q ∈ L, i ∈ q.1) ∧
        (∀ q ∈ L, ∀ (hq : dec q.2 ∈ pcfSet a), ∀ i ∈ q.1,
          fStarGen ℵ₁ (f_a (dec q.2) hq) (η_δ (dec q.2) hq) i = χ_δ i) := by
    intro n
    induction n using WellFoundedLT.induction with
    | ind n ih =>
      intro t k_t ht hmax_le
      by_cases hte : t = ∅
      · exact ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h),
          fun _ h ↦ False.elim (by rw [hte] at h; exact h),
          fun _ h ↦ False.elim (List.not_mem_nil h)⟩
      · obtain ⟨τ, hτ_mem, hτ_max⟩ :=
          exists_max_pcfSetOn_of_isProgressiveRegularFamily ha t (Set.ne_empty_iff_nonempty.mp hte)
        have hτ_le : τ ≤ n := hmax_le τ hτ_mem
        have hτa : τ ∈ pcfSet a := pcfSetOn_univ a ▸ pcfSetOn_mono (Set.subset_univ t) hτ_mem
        obtain ⟨k₁, hk_t_k₁, hsp₁⟩ := hseq_succ k_t
        have ht₁ : t ∈ (seq k₁).S := hS_mono hk_t_k₁.le ht
        have hτ₁ : enc τ hτa ∈ (seq k₁).P := hsp₁.2.2.2.2 t ht₁ τ hτa ⟨hτ_mem, hτ_max⟩
        obtain ⟨hcof_τ, m_idx, j_idx, hk₁m, hmj, hG_sub, hG_gen⟩ := hL24 τ hτa k₁ hτ₁
        let G : Set ι := {i : ι | (seq m_idx).χ i < f_a τ hτa ((seq j_idx).η τ hτa) i}
        let t' : Set ι := {i : ι | i ∈ t ∧ ¬ (seq m_idx).χ i < f_a τ hτa ((seq j_idx).η τ hτa) i}
        obtain ⟨k₂, hjk₂, hsp₂⟩ := hseq_succ j_idx
        have ht_j : t ∈ (seq j_idx).S := hS_mono (hk₁m.trans hmj.le) ht₁
        have hτ_j : enc τ hτa ∈ (seq j_idx).P := hP_mono (hk₁m.trans hmj.le) hτ₁
        have ht'_mem : t' ∈ (seq k₂).S := by
          have h1 := hsp₂.2.2.2.1 t ht_j ⟨m_idx, hmj.trans hjk₂⟩ ⟨j_idx, hjk₂⟩ (enc τ hτa) hτ_j
          have hcongr : ∀ (σ : Cardinal.{u}) (hσeq : σ = τ) (hσ : σ ∈ pcfSet a) (i : ι),
              f_a σ hσ ((seq j_idx).η σ hσ) i = f_a τ hτa ((seq j_idx).η τ hτa) i := by
            rintro σ rfl _ _; rfl
          have hset_eq : {i : ι | i ∈ t ∧ ¬ (seq m_idx).χ i <
              f_a (dec (enc τ hτa)) ((seq j_idx).hP_sub (enc τ hτa) hτ_j)
                ((seq j_idx).η (dec (enc τ hτa))
                  ((seq j_idx).hP_sub (enc τ hτa) hτ_j)) i} = t' := by
            ext i; simp only [t', Set.mem_ofPred_eq, hcongr _ (hdec_enc τ hτa) _ i]
          exact hset_eq ▸ h1
        have ht'_lt_id : t' ∈ pcfLtIdeal a τ := by
          have ht_le : t ∈ pcfLeIdeal a τ := mem_pcfLeIdeal_iff_pcfSetOn.mpr hτ_max
          obtain ⟨C, hC_lt, ht_sub⟩ := hG_gen.mem_pcfLeIdeal_iff.mp ht_le
          exact (pcfLtIdeal a τ).lower
            (fun i ⟨hit, hinG⟩ ↦ (ht_sub hit).resolve_right hinG) hC_lt
        have heval_G : ∀ (hq : dec (enc τ hτa) ∈ pcfSet a) (i : ι), i ∈ G →
            fStarGen ℵ₁ (f_a (dec (enc τ hτa)) hq) (η_δ (dec (enc τ hτa)) hq) i = χ_δ i := by
          intro hq i hiG
          have hcongr : ∀ (σ : Cardinal.{u}) (hσeq : σ = τ) (hσ : σ ∈ pcfSet a),
              fStarGen ℵ₁ (f_a σ hσ) (η_δ σ hσ) i = fStarGen ℵ₁ (f_a τ hτa) (η_δ τ hτa) i := by
            rintro σ rfl _; rfl
          rw [hcongr _ (hdec_enc τ hτa) hq, fStarGen_eq_clubMinSup _ hcof_τ]
          exact hG_sub hiG
        by_cases ht'e : t' = ∅
        · refine ⟨[(t ∩ G, enc τ hτa)], ?_, ?_, ?_⟩
          · rintro q hq; rw [List.mem_singleton] at hq; subst hq; rw [hdec_enc _ hτa]; exact hτa
          · intro i hit
            have hiG : i ∈ G := by
              by_contra hnot; exact Set.notMem_empty i (ht'e ▸ (⟨hit, hnot⟩ : i ∈ t'))
            exact ⟨(t ∩ G, enc τ hτa), List.mem_singleton_self _, ⟨hit, hiG⟩⟩
          · intro q hq hdecq i hiq
            rw [List.mem_singleton] at hq; subst hq
            exact heval_G hdecq i hiq.2
        · obtain ⟨n', hn'_mem, hn'_max⟩ :=
            exists_max_pcfSetOn_of_isProgressiveRegularFamily ha t'
              (Set.ne_empty_iff_nonempty.mp ht'e)
          have hn'_lt : n' < n :=
            (mem_pcfLtIdeal_iff_pcfSetOn.mp ht'_lt_id n' hn'_mem).trans_le hτ_le
          obtain ⟨L', hL'_pcf, hL'_cov, hL'_eq⟩ := ih n' hn'_lt t' k₂ ht'_mem hn'_max
          refine ⟨(t ∩ G, enc τ hτa) :: L', ?_, ?_, ?_⟩
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq'
            · rw [hdec_enc _ hτa]; exact hτa
            · exact hL'_pcf q hq'
          · intro i hit
            by_cases hiG : i ∈ G
            · exact ⟨(t ∩ G, enc τ hτa), List.mem_cons_self, ⟨hit, hiG⟩⟩
            · obtain ⟨q, hqL', hiq⟩ := hL'_cov i ⟨hit, hiG⟩
              exact ⟨q, List.mem_cons_of_mem _ hqL', hiq⟩
          · intro q hq hdecq i hiq
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact heval_G hdecq i hiq.2
            · exact hL'_eq q hq' hdecq i hiq
  -- Instantiate decomposition on `t = Set.univ ∈ (seq k_min).S`.
  obtain ⟨k_min, _, hk_min⟩ :=
    wellFounded_lt.has_min (Set.univ : Set (ℵ₁ : Cardinal.{u}).ord.ToType)
    Set.univ_nonempty
  have hk_min_isMin : IsMin k_min := fun z _ ↦ le_of_not_gt (hk_min z (Set.mem_univ z))
  have huniv_mem : (Set.univ : Set ι) ∈ (seq k_min).S := by
    rw [hseq_eq]; dsimp only [stepChain]
    rw [dite_eq_left_of_eq_true (eq_true hk_min_isMin)]
    exact Set.mem_singleton _
  obtain ⟨L, hL_pcf, hL_cov, hL_eq⟩ :=
    hdecomp m Set.univ k_min huniv_mem (fun ρ hρ ↦ hm_max ρ (pcfSetOn_univ a ▸ hρ))
  -- Step 13: Push `ζ* < ω₁` past all `β_17` lower bounds across the finitely many `q ∈ L` and
  -- countably many `i ∈ q.1`, then dominate `(badSet (seq ζ*).χ, badFun (seq ζ*).χ)` by a finite
  -- maximum in `ℱ_M` — contradiction!
  have hζ_pair_ex : ∀ (r : Fin L.length) (i : ι),
      ∃ ζ : (ℵ₁ : Cardinal.{u}).ord.ToType,
        i ∈ (L.get r).1 →
          ∀ (hp : dec (L.get r).2 ∈ pcfSet a)
            (hiT : i ∈ T_cf (L.get r).2 hp (η_δ (dec (L.get r).2) hp)),
            β_17 (L.get r).2 hp (η_δ (dec (L.get r).2) hp) ⟨i, hiT⟩ ≤
              cardIdx (h i ((seq ζ).χ i)) := fun r i ↦ by
    by_cases hiq : i ∈ (L.get r).1
    · have hp : dec (L.get r).2 ∈ pcfSet a := hL_pcf (L.get r) (List.get_mem L r)
      have heq_f : fStarGen ℵ₁ (f_a (dec (L.get r).2) hp) (η_δ (dec (L.get r).2) hp) i = χ_δ i :=
        hL_eq (L.get r) (List.get_mem L r) hp i hiq
      have hiT : i ∈ T_cf (L.get r).2 hp (η_δ (dec (L.get r).2) hp) := by
        change Order.cof (Set.Iio (fStarGen ℵ₁ _ _ i)) = ℵ₁
        rw [heq_f]; exact hχ_δ_cof i
      have hβ_lt : β_17 (L.get r).2 hp (η_δ (dec (L.get r).2) hp) ⟨i, hiT⟩ <
          cardIdx (h i (χ_δ i)) := by
        have h1 := hβ_17_lt (L.get r).2 hp (η_δ (dec (L.get r).2) hp) ⟨i, hiT⟩
        dsimp only [L_cf] at h1
        rwa [heq_f] at h1
      obtain ⟨μ, hμ_ord, hμ_card⟩ := exists_idx_of_card_lt (hβ_lt.trans (cardIdx_lt _))
      have hμ_lt_h : μ < h i (χ_δ i) := by
        rw [← Ordinal.typein_lt_typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop), hμ_ord,
          ← hh_ord i (χ_δ i)]
        exact Cardinal.ord_lt_ord.mpr hβ_lt
      -- `h i (χ_δ i) = LUB {h i ((seq ζ).χ i) | ζ < ω₁}` by continuity of `h i` at limit `χ_δ i`.
      have hχ_lim : Order.IsSuccLimit (χ_δ i) := by
        by_contra hnlim
        have hne_i : (Set.Iio (χ_δ i)).Nonempty :=
          ⟨(seq k_min).χ i, hχ_lt_δ k_min i⟩
        obtain ⟨p₀, hp₀, hp₀_max⟩ := exists_immPred hne_i hnlim
        have htop : IsCofinal ({(⟨p₀, hp₀⟩ : Set.Iio (χ_δ i))} : Set (Set.Iio (χ_δ i))) :=
          fun y ↦ ⟨⟨p₀, hp₀⟩, Set.mem_singleton _, hp₀_max y.val y.property⟩
        have hle := (Order.cof_le htop).trans
          (by simp : #({(⟨p₀, hp₀⟩ : Set.Iio (χ_δ i))} : Set _) ≤ 1)
        rw [hχ_δ_cof i] at hle
        exact (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_aleph_one).not_ge hle
      have hlub_hi := hh_cont i (χ_δ i) ⟨(seq k_min).χ i, hχ_lt_δ k_min i⟩ hχ_lim
      have hex_ξ : ∃ ξ : Set.Iio (χ_δ i), μ < h i ξ.val := by
        by_contra! hall
        exact hμ_lt_h.not_ge (hlub_hi.2 (by rintro _ ⟨ξ, rfl⟩; exact hall ξ))
      obtain ⟨⟨ξ, hξlt⟩, hμξ⟩ := hex_ξ
      have hex_ζ : ∃ ζ : (ℵ₁ : Cardinal.{u}).ord.ToType, ξ < (seq ζ).χ i := by
        by_contra! hall
        exact hξlt.not_ge ((hχ_δ_lub i).2 (by rintro _ ⟨ζ, rfl⟩; exact hall ζ))
      obtain ⟨ζ, hξζ⟩ := hex_ζ
      refine ⟨ζ, fun _ hp' hiT' ↦ ?_⟩
      exact hμ_card ▸ cardIdx_mono (hμξ.trans (hh_mono i hξζ)).le
    · exact ⟨k_min, fun h ↦ False.elim (hiq h)⟩
  choose ζOf hζOf using hζ_pair_ex
  have hpair_lt : #(ULift.{u} (Fin L.length) × ι) < ℵ₁ := by
    rw [Cardinal.mk_prod, Cardinal.mk_uLift, Cardinal.mk_fintype, Fintype.card_fin,
      Cardinal.lift_natCast, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.mul_lt_of_lt Cardinal.isRegular_aleph_one.aleph0_le
      ((Cardinal.natCast_lt_aleph0 (n := L.length)).trans Cardinal.aleph0_lt_aleph_one) hι_lt
  obtain ⟨ζstar, hζstar⟩ := exists_gt_of_card_lt Cardinal.isRegular_aleph_one
    (fun p : ULift.{u} (Fin L.length) × ι ↦ ζOf p.1.down p.2) hpair_lt
  obtain ⟨ζ₁, _, hsp_ζstar⟩ := hseq_succ ζstar
  -- Now cover `badSet (seq ζstar).χ` by the `L`-indexed Claim 1.7 tail regions.
  let A_r : Fin L.length → Set lam.ord.ToType := fun r ↦
    let p := (L.get r).2
    have hp : dec p ∈ pcfSet a := hL_pcf (L.get r) (List.get_mem L r)
    ⋃ i : T_cf p hp (η_δ (dec p) hp),
      {y : lam.ord.ToType | β_17 p hp (η_δ (dec p) hp) i ≤ cardIdx y ∧
        cardIdx y < L_cf p hp (η_δ (dec p) hp) i}
  have hbad_cov : badSet (seq ζstar).χ ⊆ ⋃ r : Fin L.length, A_r r := by
    intro y hy
    obtain ⟨i, hle_y, hy_lt_i⟩ := Set.mem_iUnion.mp ((hbad_spec (seq ζstar).χ).1 hy)
    obtain ⟨q, hqL, hiq⟩ := hL_cov i (Set.mem_univ i)
    obtain ⟨r, hr_eq⟩ := List.mem_iff_get.mp hqL
    have hi_r : i ∈ (L.get r).1 := hr_eq ▸ hiq
    have hp : dec (L.get r).2 ∈ pcfSet a := hL_pcf (L.get r) (List.get_mem L r)
    have heq_f : fStarGen ℵ₁ (f_a (dec (L.get r).2) hp) (η_δ (dec (L.get r).2) hp) i = χ_δ i :=
      hL_eq (L.get r) (List.get_mem L r) hp i hi_r
    have hiT : i ∈ T_cf (L.get r).2 hp (η_δ (dec (L.get r).2) hp) := by
      change Order.cof (Set.Iio (fStarGen ℵ₁ _ _ i)) = ℵ₁
      rw [heq_f]; exact hχ_δ_cof i
    refine Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨⟨i, hiT⟩, ?_, ?_⟩⟩
    · have h1 := hζOf r i hi_r hp hiT
      have h2 : (seq (ζOf r i)).χ i ≤ (seq ζstar).χ i :=
        (hχ_strict i).monotone (hζstar (ULift.up r, i)).le
      exact h1.trans ((cardIdx_mono (hh_mono i |>.monotone h2)).trans (cardIdx_mono hle_y))
    · have hy_lt_hζ₁ : y < h i ((seq ζ₁).χ i) := hsp_ζstar.2.1 i y hy hy_lt_i
      have hy_lt_hδ : y < h i (χ_δ i) := hy_lt_hζ₁.trans (hh_mono i (hχ_lt_δ ζ₁ i))
      have hcard_lt : cardIdx y < cardIdx (h i (χ_δ i)) :=
        cardIdx_lt_of_ord_eq (hh_ord i (χ_δ i)) hy_lt_hδ
      dsimp only [L_cf]
      rwa [heq_f]
  -- For each `r : Fin L.length`, extract `f_r ∈ ℱ_raw` and `b_r` dominating `badFun` on `A_r r`.
  have hf_r_ex : ∀ r : Fin L.length,
      ∃ (f : lam.ord.ToType → lam.ord.ToType) (b : lam.ord.ToType),
        f ∈ ℱ_raw ∧ ∀ y ∈ badSet (seq ζstar).χ, y ∈ A_r r → b ≤ y → IsRegIdx y →
          badFun (seq ζstar).χ y < f y := fun r ↦ by
    have hp : dec (L.get r).2 ∈ pcfSet a := hL_pcf (L.get r) (List.get_mem L r)
    obtain ⟨f, hf_mem, b, hb⟩ :=
      (hℱ_17_spec (L.get r).2 hp (η_δ (dec (L.get r).2) hp)).2.2
        (badSet (seq ζstar).χ ∩ A_r r) (badFun (seq ζstar).χ) Set.inter_subset_right
        ((hbad_spec (seq ζstar).χ).2.1.mono Set.inter_subset_left)
        (fun y hy hreg ↦ (hbad_spec (seq ζstar).χ).2.2.1 y hy.1 hreg)
    have hf_raw : f ∈ ℱ_raw := by
      refine Set.mem_iUnion.mpr ⟨(L.get r).2,
        Set.mem_iUnion.mpr ⟨η_δ (dec (L.get r).2) hp, ?_⟩⟩
      rw [dite_eq_left_of_eq_true (eq_true hp)]
      exact hf_mem
    exact ⟨f, b, hf_raw, fun y hyS hyA hby hreg ↦ hb y ⟨hyS, hyA⟩ hby hreg⟩
  choose f_r b_r hf_r_raw hb_r using hf_r_ex
  let fs : List ℱ_raw := List.ofFn (fun r : Fin L.length ↦ ⟨f_r r, hf_r_raw r⟩)
  let f_comb : lam.ord.ToType → lam.ord.ToType := maxList (fs.map Subtype.val)
  have hf_comb_mem : f_comb ∈ ℱ_M := ⟨fs, rfl⟩
  let b_comb : lam.ord.ToType :=
    List.foldr max (Classical.arbitrary lam.ord.ToType) (List.ofFn b_r)
  have hb_comb_ge : ∀ r : Fin L.length, b_r r ≤ b_comb := fun r ↦ by
    have hmem : b_r r ∈ List.ofFn b_r := List.mem_ofFn.mpr ⟨r, rfl⟩
    have hfold : ∀ (l : List lam.ord.ToType) (z₀ x : lam.ord.ToType),
        x ∈ l → x ≤ List.foldr max z₀ l := by
      intro l z₀ x hx
      induction l with
      | nil => exact False.elim (List.not_mem_nil hx)
      | cons a l ih =>
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_max_left _ _
        · exact (ih hx').trans (le_max_right _ _)
    exact hfold _ _ _ hmem
  -- Apply `hbad_spec` to `(f_comb, b_comb)` to obtain the final contradiction!
  obtain ⟨y, hy_bad, hb_y, hy_reg, hnotlt⟩ :=
    (hbad_spec (seq ζstar).χ).2.2.2 f_comb hf_comb_mem b_comb
  obtain ⟨r, hy_Ar⟩ := Set.mem_iUnion.mp (hbad_cov hy_bad)
  have hlt1 : badFun (seq ζstar).χ y < f_r r y :=
    hb_r r y hy_bad hy_Ar ((hb_comb_ge r).trans hb_y) hy_reg
  have hfr_in : f_r r ∈ fs.map Subtype.val := by
    refine List.mem_map.mpr ⟨⟨f_r r, hf_r_raw r⟩, ?_, rfl⟩
    exact List.mem_ofFn.mpr ⟨r, rfl⟩
  exact hnotlt (hlt1.trans_le (le_maxList hfr_in y))

end Claim16

/-! ### Section 4: Unconditional PCF covering discharge under `SSH` -/

section Discharge

/-- **Shelah's PCF Covering Theorem at Countable Cofinality under `SSH`** (Shelah 1994,
*Cardinal Arithmetic*, Ch. II Theorem 5.4 & Conclusion 5.5, Ch. IX §1 Claims 1.4–1.8):
under `Cardinal.ShelahStrongHypothesis`, every uncountable cardinal `τ > ℵ₀` of countable
cofinality `τ.ord.cof = ℵ₀` satisfies
`Order.cof (PaperLib.Order.CountableSubsetPoset τ.ord.ToType) ≤ Order.succ τ`. -/
theorem cof_countableSubsetPoset_le_succ_of_ssh
    (hssh : Cardinal.ShelahStrongHypothesis.{u}) (τ : Cardinal.{u}) :
    Order.cof (PaperLib.Order.CountableSubsetPoset τ.ord.ToType) ≤ Order.succ τ := by
  have hall : ∀ ν : Cardinal.{u},
      Order.cof (PaperLib.Order.CountableSubsetPoset ν.ord.ToType) ≤ Order.succ ν := by
    intro ν
    induction ν using WellFoundedLT.induction with
    | ind ν ih =>
      by_cases hcnt : ν ≤ ℵ₀
      · have : Countable ν.ord.ToType :=
          Cardinal.mk_le_aleph0_iff.mp ((mk_ord_toType ν).trans_le hcnt)
        rw [Cardinal.cof_countableSubsetPoset_of_countable]
        exact Cardinal.one_le_iff_pos.mpr (zero_le.trans_lt (Order.lt_succ ν))
      · have hν_gt : ℵ₀ < ν := lt_of_not_ge hcnt
        by_cases hcof_ν : ℵ₀ < ν.ord.cof
        · rw [Cardinal.cof_countableSubsetPoset_eq_of_aleph0_lt_cof_ord hcof_ν ih]
          exact Order.le_succ ν
        · have hν_cof : ν.ord.cof = ℵ₀ := le_antisymm (not_lt.mp hcof_ν) (by
            rw [← Ordinal.cof_toType]
            have : Nonempty ν.ord.ToType := nonempty_toType (Cardinal.aleph0_pos.trans hν_gt)
            have : NoMaxOrder ν.ord.ToType := Cardinal.noMaxOrder hν_gt.le
            exact Order.aleph0_le_cof)
          have hℵ₁_lt_ν : ℵ₁ < ν := (Cardinal.aleph_one_le_iff.mpr hν_gt).lt_of_ne fun heq ↦
            Cardinal.aleph0_lt_aleph_one.ne
              (hν_cof.symm.trans (heq ▸ Cardinal.isRegular_aleph_one.cof_ord))
          have hdom : HasRegDomFamilyOn ν Set.univ (Order.succ ν) := by
            by_contra hnot
            obtain ⟨Λ, hobs⟩ :=
              exists_hasUnboundedRegObstacle_of_not_hasRegDomFamilyOn hssh hν_gt hν_cof hnot
            exact not_exists_hasUnboundedRegObstacle_of_ssh hssh hℵ₁_lt_ν ih hobs
          exact cof_countableSubsetPoset_le_succ_of_hasRegDomFamilyOn hν_gt hν_cof ih hdom
  exact hall τ

end Discharge

end PaperLib.SetTheory.Pcf
