/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Pcf.ProgressiveTransitivity

import PaperLib.SetTheory.Cardinal.ClubFilter
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Progressive PCF Club-Min Suprema and Characteristic-Function Generators (Lemma 24)

Under standard Lean axioms, this module develops the elementary (zero-$V_\rho$, zero-submodel)
characteristic-function machinery for progressive PCF theory (following S. Shelah, *Cardinal
Arithmetic*, Chapters II and VIII, and S. Jackson's PCF lecture notes, Lemma 24):

1. **Club subsets of size `≤ δ` and club-min suprema (`clubMinSup`, `fStarGen`)**:
   Every well-founded linear order of regular cofinality `δ` contains a club of cardinality `≤ δ`
   (`exists_isClub_card_le`), so for any scale `f : lam.ord.ToType → ∀ i, (a i).ord.ToType` with
   `∀ i, δ < a i` and any `η` with `Order.cof (Set.Iio η) = δ`, the coordinatewise club-min
   supremum `clubMinSup f η i` is well-defined and witnessed simultaneously across all `i : ι` on
   a single club whenever `#ι < δ` and `ℵ₀ < δ`.
2. **Characteristic-function generators (Lemma 24)**:
   Along any continuous strictly increasing `δ`-chain `(χ_k, η_k)` (with limits `χ_δ, η_δ`)
   satisfying the three elementary bounding/dominating conditions for a generator `B` and scale
   `f`, `clubMinSup f η_δ ≤ χ_δ` pointwise, `B' := {i | clubMinSup f η_δ i = χ_δ i}` is a PCF
   generator for `lam`, and every tail level set `{i | χ_m i < f (η_j) i}` is a generator
   contained in `B'` (`isPcfGenerator_clubMinSup_eq`).

## References

* S. Shelah, *Cardinal Arithmetic* (1994), Oxford Logic Guides 29, Oxford University Press,
  Chapter II and Chapter VIII.
* S. Jackson, *Notes on pcf Theory* (unpublished lecture notes), Lemma 24.
-/

public section

open Cardinal Function Order Ordinal Set
open SetTheory.WadgeMeasurablePcfGen

universe u

namespace PaperLib.SetTheory.Pcf

section ClubMinSup

variable {ι : Type u}

private lemma nonempty_toType {κ : Cardinal.{u}} (hκ : 0 < κ) : Nonempty κ.ord.ToType :=
  Cardinal.mk_ne_zero_iff.mp ((mk_ord_toType κ).symm ▸ hκ.ne')

private lemma mk_Iio_toType_lt {κ : Cardinal.{u}} (x : κ.ord.ToType) : #(Set.Iio x) < κ :=
  (Cardinal.mk_Iio_lt x (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq (mk_ord_toType κ)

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

private lemma exists_ge_of_card_lt {α : Type u} {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (f : α → κ.ord.ToType) (hα : #α < κ) : ∃ u : κ.ord.ToType, ∀ x : α, f x ≤ u := by
  obtain ⟨u, hu⟩ := exists_gt_of_card_lt hκ f hα
  exact ⟨u, fun x ↦ (hu x).le⟩

private lemma exists_isLUB_of_bddAbove {α : Type u} [LinearOrder α] [WellFoundedLT α]
    {S : Set α} (hbdd : BddAbove S) : ∃ u : α, IsLUB S u := by
  obtain ⟨u, hu_ub, hu_min⟩ := wellFounded_lt.has_min (upperBounds S) hbdd
  exact ⟨u, hu_ub, fun v hv ↦ le_of_not_gt (hu_min v hv)⟩

private lemma exists_succ_in_toType {κ : Cardinal.{u}} (hκ : κ.IsRegular) (x : κ.ord.ToType) :
    ∃ y : κ.ord.ToType, x < y ∧ ∀ z : κ.ord.ToType, z < y → z ≤ x := by
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hκ.aleph0_le
  obtain ⟨y, hxy, hy_min⟩ := wellFounded_lt.has_min (Set.Ioi x) (exists_gt x)
  exact ⟨y, hxy, fun z hzy ↦ le_of_not_gt fun hxz ↦ hy_min z hxz hzy⟩

/-- Every well-founded linear order `α` of regular cofinality `δ` contains a club subset of
cardinality `≤ δ`. -/
theorem exists_isClub_card_le {α : Type u} [LinearOrder α] [WellFoundedLT α]
    {δ : Cardinal.{u}} (hδ : δ.IsRegular) (hcof : Order.cof α = δ) :
    ∃ C : Set α, IsClub C ∧ #C ≤ δ := by
  classical
  have hα_ne : Nonempty α := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h0 : Order.cof α = 0 := by
      refine le_antisymm ?_ zero_le
      have h1 : IsCofinal (∅ : Set α) := fun x ↦ False.elim (hne.false x)
      exact (Order.cof_le h1).trans_eq (Cardinal.mk_eq_zero _)
    exact hδ.ne_zero (hcof.symm.trans h0)
  have hα_nomax : NoMaxOrder α := by
    refine ⟨fun x ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    have h1 : IsCofinal ({x} : Set α) := fun y ↦ ⟨x, Set.mem_singleton x, hnot y⟩
    have hle : Order.cof α ≤ 1 := (Order.cof_le h1).trans_eq (Cardinal.mk_singleton x)
    exact (Cardinal.one_lt_aleph0.trans_le hδ.aleph0_le).not_ge (hcof ▸ hle)
  obtain ⟨D, hDcof, hDcard⟩ := Order.exists_cof_eq α
  have hDmk : #D = #δ.ord.ToType := by rw [hDcard, hcof, mk_ord_toType]
  obtain ⟨eD⟩ := Cardinal.eq.mp hDmk.symm
  have hstep_ex : ∀ (x : δ.ord.ToType) (prev : ∀ y < x, α),
      ∃ u : α,
        ((Set.Iio x).Nonempty → Order.IsSuccLimit x →
          IsLUB (Set.range fun y : Set.Iio x ↦ prev y.val y.property) u) ∧
        (¬ ((Set.Iio x).Nonempty ∧ Order.IsSuccLimit x) →
          (∀ y : Set.Iic x, (eD y.val).val < u) ∧ ∀ y (hyx : y < x), prev y hyx < u) := by
    intro x prev
    have hbdd_prev : BddAbove (Set.range fun y : Set.Iio x ↦ prev y.val y.property) := by
      have hnc : ¬ IsCofinal (Set.range fun y : Set.Iio x ↦ prev y.val y.property) := fun hc ↦
        (hcof ▸ Order.cof_le hc).not_gt (Cardinal.mk_range_le.trans_lt (mk_Iio_toType_lt x))
      rw [IsCofinal, not_forall] at hnc
      obtain ⟨v, hv⟩ := hnc
      exact ⟨v, by
        rintro _ ⟨y, rfl⟩
        exact le_of_not_ge fun hle ↦ hv ⟨prev y.val y.property, Set.mem_range_self y, hle⟩⟩
    by_cases hlim : (Set.Iio x).Nonempty ∧ Order.IsSuccLimit x
    · obtain ⟨u, hu⟩ := exists_isLUB_of_bddAbove hbdd_prev
      exact ⟨u, fun _ _ ↦ hu, fun h ↦ False.elim (h hlim)⟩
    · have hIic_lt : #(Set.Iic x) < δ := by
        have hsub : Set.Iic x = insert x (Set.Iio x) := by
          ext y; simp only [Set.mem_Iic, Set.mem_insert_iff, Set.mem_Iio, le_iff_eq_or_lt]
        rw [hsub]
        calc #(insert x (Set.Iio x) : Set δ.ord.ToType) ≤ #(Set.Iio x) + 1 :=
              Cardinal.mk_insert_le
          _ < δ := Cardinal.add_lt_of_lt hδ.aleph0_le (mk_Iio_toType_lt x)
              (Cardinal.one_lt_aleph0.trans_le hδ.aleph0_le)
      have hbdd_D : BddAbove (Set.range fun y : Set.Iic x ↦ (eD y.val).val) := by
        have hnc : ¬ IsCofinal (Set.range fun y : Set.Iic x ↦ (eD y.val).val) := fun hc ↦
          (hcof ▸ Order.cof_le hc).not_gt (Cardinal.mk_range_le.trans_lt hIic_lt)
        rw [IsCofinal, not_forall] at hnc
        obtain ⟨v, hv⟩ := hnc
        exact ⟨v, by
          rintro _ ⟨y, rfl⟩
          exact le_of_not_ge fun hle ↦ hv ⟨(eD y.val).val, Set.mem_range_self y, hle⟩⟩
      obtain ⟨v₁, hv₁⟩ := hbdd_prev
      obtain ⟨v₂, hv₂⟩ := hbdd_D
      obtain ⟨u, hu⟩ := exists_gt (max v₁ v₂)
      exact ⟨u, fun h1 h2 ↦ False.elim (hlim ⟨h1, h2⟩), fun _ ↦
        ⟨fun y ↦ ((hv₂ (Set.mem_range_self y)).trans (le_max_right _ _)).trans_lt hu,
          fun y hyx ↦
            ((hv₁ (Set.mem_range_self ⟨y, hyx⟩)).trans (le_max_left _ _)).trans_lt hu⟩⟩
  let stepE : ∀ x : δ.ord.ToType, (∀ y < x, α) → α := fun x ih ↦ Classical.choose (hstep_ex x ih)
  let e : δ.ord.ToType → α := WellFounded.fix wellFounded_lt stepE
  have he_spec : ∀ x : δ.ord.ToType,
      ((Set.Iio x).Nonempty → Order.IsSuccLimit x →
        IsLUB (Set.range fun y : Set.Iio x ↦ e y.val) (e x)) ∧
      (¬ ((Set.Iio x).Nonempty ∧ Order.IsSuccLimit x) →
        (∀ y : Set.Iic x, (eD y.val).val < e x) ∧ ∀ y < x, e y < e x) := fun x ↦ by
    have hfix : e x = stepE x (fun y _ ↦ e y) := WellFounded.fix_eq wellFounded_lt stepE x
    rw [hfix]
    exact Classical.choose_spec (hstep_ex x (fun y _ ↦ e y))
  have he_strict : StrictMono e := by
    intro x y hxy
    by_cases hlim : (Set.Iio y).Nonempty ∧ Order.IsSuccLimit y
    · obtain ⟨z, hxz, hzy⟩ := (Order.isLimitElement_iff_isSuccLimit.mpr hlim.2).2 x hxy
      obtain ⟨w, hxw, hw_min⟩ := exists_succ_in_toType hδ x
      have hwy : w < y :=
        lt_of_le_of_lt (le_of_not_gt fun hzw ↦ (hw_min z hzw).not_gt hxz) hzy
      have hwnlim : ¬ ((Set.Iio w).Nonempty ∧ Order.IsSuccLimit w) := fun ⟨_, hwlim⟩ ↦ by
        obtain ⟨v, hxv, hvw⟩ := (Order.isLimitElement_iff_isSuccLimit.mpr hwlim).2 x hxw
        exact (hw_min v hvw).not_gt hxv
      have hxw_lt : e x < e w := ((he_spec w).2 hwnlim).2 x hxw
      have hwy_le : e w ≤ e y :=
        ((he_spec y).1 hlim.1 hlim.2).1 (Set.mem_range_self (⟨w, hwy⟩ : Set.Iio y))
      exact hxw_lt.trans_le hwy_le
    · exact ((he_spec y).2 hlim).2 x hxy
  have he_cof : IsCofinal (Set.range e) := fun a ↦ by
    obtain ⟨d, hdD, had⟩ := hDcof a
    let x := eD.symm ⟨d, hdD⟩
    have hx_eq : (eD x).val = d := by simp [x]
    obtain ⟨y, hxy, hy_min⟩ := exists_succ_in_toType hδ x
    have hynlim : ¬ ((Set.Iio y).Nonempty ∧ Order.IsSuccLimit y) := fun ⟨_, hylim⟩ ↦ by
      obtain ⟨z, hxz, hzy⟩ := (Order.isLimitElement_iff_isSuccLimit.mpr hylim).2 x hxy
      exact (hy_min z hzy).not_gt hxz
    have hlt : d < e y := hx_eq ▸ ((he_spec y).2 hynlim).1 ⟨x, hxy.le⟩
    exact ⟨e y, Set.mem_range_self y, had.trans hlt.le⟩
  refine ⟨Set.range e, ⟨?_, he_cof⟩, Cardinal.mk_range_le.trans_eq (mk_ord_toType δ)⟩
  rw [dirSupClosed_iff_of_linearOrder]
  intro t ht htne u hulub
  let s : Set δ.ord.ToType := e ⁻¹' t
  have hsne : s.Nonempty := by
    obtain ⟨a, hat⟩ := htne
    obtain ⟨x, rfl⟩ := ht hat
    exact ⟨x, hat⟩
  have hsbdd : BddAbove s := by
    obtain ⟨a, hae, hua⟩ := he_cof u
    obtain ⟨x_top, rfl⟩ := hae
    exact ⟨x_top, fun y hy ↦ he_strict.le_iff_le.mp ((hulub.1 hy).trans hua)⟩
  obtain ⟨x, hxlub⟩ := exists_isLUB_of_bddAbove hsbdd
  have hux : e x = u := by
    by_cases hmem : x ∈ s
    · refine le_antisymm (hulub.1 hmem) (hulub.2 fun a hat ↦ ?_)
      obtain ⟨y, rfl⟩ := ht hat
      exact he_strict.monotone (hxlub.1 hat)
    · have hxlim : (Set.Iio x).Nonempty ∧ Order.IsSuccLimit x := by
        obtain ⟨y₀, hy₀⟩ := hsne
        have hy₀x : y₀ < x := (hxlub.1 hy₀).lt_of_ne fun heq ↦ hmem (heq ▸ hy₀)
        refine ⟨⟨y₀, hy₀x⟩, Order.isLimitElement_iff_isSuccLimit.mp ⟨⟨y₀, hy₀x⟩, fun z hzx ↦ ?_⟩⟩
        by_contra hnot
        push Not at hnot
        have hzub : z ∈ upperBounds s := fun y hy ↦
          le_of_not_gt fun hzy ↦ (hnot y hzy).not_gt
            (lt_of_le_of_ne (hxlub.1 hy) fun heq ↦ hmem (heq ▸ hy))
        exact hzx.not_ge (hxlub.2 hzub)
      have hexlub := (he_spec x).1 hxlim.1 hxlim.2
      refine le_antisymm (hexlub.2 ?_) (hulub.2 fun a hat ↦ ?_)
      · rintro _ ⟨⟨y, hyx⟩, rfl⟩
        have hnotub : ¬ y ∈ upperBounds s := fun hub ↦ hyx.not_ge (hxlub.2 hub)
        rw [upperBounds, Set.mem_ofPred_eq, not_forall] at hnotub
        obtain ⟨z, hz⟩ := hnotub
        push Not at hz
        exact (he_strict hz.2).le.trans (hulub.1 hz.1)
      · obtain ⟨y, rfl⟩ := ht hat
        have hyx : y < x := (hxlub.1 hat).lt_of_ne fun heq ↦ hmem (heq ▸ hat)
        exact hexlub.1 (Set.mem_range_self (⟨y, hyx⟩ : Set.Iio x))
  exact hux ▸ Set.mem_range_self x

/-- Club-min supremum of `f : lam.ord.ToType → ∀ i, (a i).ord.ToType` at an index `η` with
`Order.cof (Set.Iio η) = δ`, defined coordinatewise as the least `u < a i` bounding `f α i` on
some club `C ⊆ Set.Iio η`. -/
noncomputable def clubMinSup {a : ι → Cardinal.{u}} {lam : Cardinal.{u}}
    (f : lam.ord.ToType → ∀ i, (a i).ord.ToType) (η : lam.ord.ToType) (i : ι) :
    (a i).ord.ToType := by
  classical
  exact if h : {u : (a i).ord.ToType |
      ∃ C : Set (Set.Iio η), IsClub C ∧ ∀ α ∈ C, f α.val i ≤ u}.Nonempty then
    wellFounded_lt.min {u : (a i).ord.ToType |
      ∃ C : Set (Set.Iio η), IsClub C ∧ ∀ α ∈ C, f α.val i ≤ u} h
  else f η i

private lemma clubMinSup_set_nonempty {a : ι → Cardinal.{u}} {δ lam : Cardinal.{u}}
    (hδ : δ.IsRegular) (ha_reg : ∀ i, (a i).IsRegular) (hδ_lt : ∀ i, δ < a i)
    (f : lam.ord.ToType → ∀ i, (a i).ord.ToType) {η : lam.ord.ToType}
    (hcof : Order.cof (Set.Iio η) = δ) (i : ι) :
    {u : (a i).ord.ToType |
      ∃ C : Set (Set.Iio η), IsClub C ∧ ∀ α ∈ C, f α.val i ≤ u}.Nonempty := by
  obtain ⟨C, hC_club, hC_card⟩ := exists_isClub_card_le hδ hcof
  obtain ⟨u, hu⟩ := exists_ge_of_card_lt (ha_reg i) (fun α : C ↦ f α.val.val i)
    (hC_card.trans_lt (hδ_lt i))
  exact ⟨u, C, hC_club, fun α hα ↦ hu ⟨α, hα⟩⟩

/-- Upper bound property of `clubMinSup`: if `f α i ≤ u` on a club `C ⊆ Set.Iio η`, then
`clubMinSup f η i ≤ u`. -/
theorem clubMinSup_le_of_isClub {a : ι → Cardinal.{u}} {δ lam : Cardinal.{u}}
    (hδ : δ.IsRegular) (ha_reg : ∀ i, (a i).IsRegular) (hδ_lt : ∀ i, δ < a i)
    (f : lam.ord.ToType → ∀ i, (a i).ord.ToType) {η : lam.ord.ToType}
    (hcof : Order.cof (Set.Iio η) = δ) (i : ι)
    {C : Set (Set.Iio η)} (hC : IsClub C) {u : (a i).ord.ToType}
    (hu : ∀ α ∈ C, f α.val i ≤ u) :
    clubMinSup f η i ≤ u := by
  classical
  have hne := clubMinSup_set_nonempty hδ ha_reg hδ_lt f hcof i
  simp only [clubMinSup, hne, ↓reduceDIte]
  exact le_of_not_gt (wellFounded_lt.not_lt_min
    {v : (a i).ord.ToType | ∃ C' : Set (Set.Iio η), IsClub C' ∧ ∀ α ∈ C', f α.val i ≤ v}
    ⟨C, hC, hu⟩)

/-- Simultaneous club witness for `clubMinSup` when `#ι < δ` and `ℵ₀ < δ`. -/
theorem exists_isClub_forall_le_clubMinSup {a : ι → Cardinal.{u}} {δ lam : Cardinal.{u}}
    (hδ : δ.IsRegular) (hδ_unc : ℵ₀ < δ) (hι_lt : #ι < δ)
    (ha_reg : ∀ i, (a i).IsRegular) (hδ_lt : ∀ i, δ < a i)
    (f : lam.ord.ToType → ∀ i, (a i).ord.ToType) {η : lam.ord.ToType}
    (hcof : Order.cof (Set.Iio η) = δ) :
    ∃ C : Set (Set.Iio η), IsClub C ∧ ∀ α ∈ C, ∀ i : ι, f α.val i ≤ clubMinSup f η i := by
  classical
  have hmem_i : ∀ i : ι, ∃ C : Set (Set.Iio η), IsClub C ∧ ∀ α ∈ C, f α.val i ≤ clubMinSup f η i :=
    fun i ↦ by
      have hne := clubMinSup_set_nonempty hδ ha_reg hδ_lt f hcof i
      have hmin := wellFounded_lt.min_mem
        {u : (a i).ord.ToType | ∃ C : Set (Set.Iio η), IsClub C ∧ ∀ α ∈ C, f α.val i ≤ u} hne
      simp only [clubMinSup, hne, ↓reduceDIte]
      exact hmin
  choose C_i hC_club hC_le using hmem_i
  have hcof_ne : Order.cof (Set.Iio η) ≠ ℵ₀ := hcof ▸ hδ_unc.ne'
  have hrange_lt : #(Set.range C_i) < Order.cof (Set.Iio η) :=
    Cardinal.mk_range_le.trans_lt (hcof ▸ hι_lt)
  have hclub : IsClub (⋂₀ Set.range C_i) :=
    IsClub.sInter hcof_ne hrange_lt (by rintro _ ⟨i, rfl⟩; exact hC_club i)
  refine ⟨⋂₀ Set.range C_i, hclub, fun α hα i ↦ hC_le i α (hα (C_i i) (Set.mem_range_self i))⟩

/-- Total extension of `clubMinSup` to all `α : lam.ord.ToType`: uses `clubMinSup` when
`Order.cof (Set.Iio α) = δ` and falls back to `f α` otherwise. -/
noncomputable def fStarGen {a : ι → Cardinal.{u}} {lam : Cardinal.{u}} (δ : Cardinal.{u})
    (f : lam.ord.ToType → ∀ i, (a i).ord.ToType) (α : lam.ord.ToType) (i : ι) :
    (a i).ord.ToType := by
  classical
  exact if Order.cof (Set.Iio α) = δ then clubMinSup f α i else f α i

/-- At any index `α` of cofinality `δ`, `fStarGen δ f α` agrees with `clubMinSup f α`. -/
theorem fStarGen_eq_clubMinSup {a : ι → Cardinal.{u}} {lam : Cardinal.{u}} {δ : Cardinal.{u}}
    (f : lam.ord.ToType → ∀ i, (a i).ord.ToType) {α : lam.ord.ToType}
    (hcof : Order.cof (Set.Iio α) = δ) (i : ι) :
    fStarGen δ f α i = clubMinSup f α i := by
  classical
  simp only [fStarGen, hcof, ↓reduceIte]

/-- A strictly increasing continuous `δ`-sequence `η : δ.ord.ToType → α` with least upper bound
`η_δ` witnesses `Order.cof (Set.Iio η_δ) = δ` and has a club range in `Set.Iio η_δ`. -/
theorem isClub_range_of_strictMono_continuous {α : Type u} [LinearOrder α]
    {δ : Cardinal.{u}} (hδ : δ.IsRegular) {η : δ.ord.ToType → α}
    (hη_strict : StrictMono η)
    (hη_cont : ∀ k : δ.ord.ToType, (Set.Iio k).Nonempty → Order.IsSuccLimit k →
      IsLUB (Set.range fun j : Set.Iio k ↦ η j.val) (η k))
    {η_δ : α} (hη_lub : IsLUB (Set.range η) η_δ) :
    ∃ hlt : ∀ k : δ.ord.ToType, η k < η_δ,
      Order.cof (Set.Iio η_δ) = δ ∧
      IsClub (Set.range fun k : δ.ord.ToType ↦ (⟨η k, hlt k⟩ : Set.Iio η_δ)) := by
  have hlt : ∀ k : δ.ord.ToType, η k < η_δ := fun k ↦ by
    obtain ⟨k', hkk', _⟩ := exists_succ_in_toType hδ k
    exact (hη_strict hkk').trans_le (hη_lub.1 (Set.mem_range_self k'))
  let e : δ.ord.ToType → Set.Iio η_δ := fun k ↦ ⟨η k, hlt k⟩
  have he_strict : StrictMono e := fun _ _ h ↦ hη_strict h
  have he_cof : IsCofinal (Set.range e) := fun ⟨y, hy⟩ ↦ by
    have hnotub : ¬ y ∈ upperBounds (Set.range η) := fun hub ↦ hy.not_ge (hη_lub.2 hub)
    rw [upperBounds, Set.mem_ofPred_eq] at hnotub
    push Not at hnotub
    obtain ⟨_, ⟨k, rfl⟩, hlt_y⟩ := hnotub
    exact ⟨e k, Set.mem_range_self k, hlt_y.le⟩
  have hcof_eq : Order.cof (Set.Iio η_δ) = δ := by
    refine le_antisymm ?_ ?_
    · exact (Order.cof_le he_cof).trans (Cardinal.mk_range_le.trans_eq (mk_ord_toType δ))
    · rw [Order.le_cof_iff]
      intro S hScof
      by_contra! hSlt
      have hex_k : ∀ s : S, ∃ k : δ.ord.ToType, s.val ≤ e k := fun s ↦ by
        obtain ⟨_, ⟨k, rfl⟩, hle⟩ := he_cof s.val
        exact ⟨k, hle⟩
      choose k hk using hex_k
      obtain ⟨k_top, hk_top⟩ := exists_gt_of_card_lt hδ k hSlt
      obtain ⟨s, hsS, hle⟩ := hScof (e k_top)
      have h1 : e k_top ≤ e (k ⟨s, hsS⟩) := hle.trans (hk ⟨s, hsS⟩)
      exact (hk_top ⟨s, hsS⟩).not_ge (he_strict.le_iff_le.mp h1)
  have hclub : IsClub (Set.range e) := by
    refine ⟨?_, he_cof⟩
    rw [dirSupClosed_iff_of_linearOrder]
    intro t ht htne ⟨u, hu⟩ hulub
    let s : Set δ.ord.ToType := e ⁻¹' t
    have hsne : s.Nonempty := by
      obtain ⟨a, hat⟩ := htne
      obtain ⟨k, rfl⟩ := ht hat
      exact ⟨k, hat⟩
    have hsbdd : BddAbove s := by
      obtain ⟨a, hae, hua⟩ := he_cof ⟨u, hu⟩
      obtain ⟨k_top, rfl⟩ := hae
      exact ⟨k_top, fun j hj ↦ he_strict.le_iff_le.mp ((hulub.1 hj).trans hua)⟩
    obtain ⟨k, hklub⟩ := exists_isLUB_of_bddAbove hsbdd
    have heq : e k = ⟨u, hu⟩ := by
      by_cases hmem : k ∈ s
      · refine le_antisymm (hulub.1 hmem) (hulub.2 fun a hat ↦ ?_)
        obtain ⟨j, rfl⟩ := ht hat
        exact he_strict.monotone (hklub.1 hat)
      · have hklim : (Set.Iio k).Nonempty ∧ Order.IsSuccLimit k := by
          obtain ⟨j₀, hj₀⟩ := hsne
          have hj₀k : j₀ < k := (hklub.1 hj₀).lt_of_ne fun heq ↦ hmem (heq ▸ hj₀)
          refine ⟨⟨j₀, hj₀k⟩, Order.isLimitElement_iff_isSuccLimit.mp ⟨⟨j₀, hj₀k⟩, fun z hzk ↦ ?_⟩⟩
          by_contra hnot
          push Not at hnot
          have hzub : z ∈ upperBounds s := fun j hj ↦
            le_of_not_gt fun hzj ↦ (hnot j hzj).not_gt
              (lt_of_le_of_ne (hklub.1 hj) fun heq ↦ hmem (heq ▸ hj))
          exact hzk.not_ge (hklub.2 hzub)
        have hkl := hη_cont k hklim.1 hklim.2
        apply Subtype.ext
        refine le_antisymm (hkl.2 ?_) ?_
        · rintro _ ⟨⟨j, hjk⟩, rfl⟩
          have hnotub : ¬ j ∈ upperBounds s := fun hub ↦ hjk.not_ge (hklub.2 hub)
          rw [upperBounds, Set.mem_ofPred_eq, not_forall] at hnotub
          obtain ⟨z, hz⟩ := hnotub
          push Not at hz
          exact (hη_strict hz.2).le.trans (hulub.1 hz.1)
        · have hle' : (⟨u, hu⟩ : Set.Iio η_δ) ≤ e k := hulub.2 fun a hat ↦ by
            obtain ⟨j, rfl⟩ := ht hat
            have hjk : j < k := (hklub.1 hat).lt_of_ne fun heq ↦ hmem (heq ▸ hat)
            exact hkl.1 (Set.mem_range_self (⟨j, hjk⟩ : Set.Iio k))
          exact hle'
    exact heq ▸ Set.mem_range_self k
  exact ⟨hlt, hcof_eq, hclub⟩

end ClubMinSup

/-! ### Section 2: Characteristic-function generators (Lemma 24) -/

section Lemma24

variable {ι : Type u}

/-- **Characteristic-function generator theorem (Lemma 24)**: let `a : ι → Cardinal.{u}` be
progressive with `#ι < δ < a i` (`δ` regular, `ℵ₀ < δ`), let `lam ∈ pcfSet a` with generator `B`
and `lam`-scale `f` on `B` mod `pcfLtIdeal a lam`, and let `g_bd` bound `{fStarGen δ f α}` mod
`pcfLeIdeal a lam`. Given a continuous strictly increasing `δ`-chain `(χ_k, η_k)` (with limits
`χ_δ, η_δ`) starting above `g_bd` such that `f (η_k) < χ_{k+1}` pointwise and each `χ_k` is
dominated on `B` mod `pcfLtIdeal a lam` by `f β` for some `β < η_{k+1}`:
1. `Order.cof (Set.Iio η_δ) = δ`;
2. `clubMinSup f η_δ i ≤ χ_δ i` for all `i : ι`;
3. `B' := {i | clubMinSup f η_δ i = χ_δ i}` is a PCF generator for `lam`;
4. For sufficiently large `m < δ` and some `j > m`, `{i | χ m i < f (η j) i}` is contained in
   `B'` and is a PCF generator for `lam`. -/
theorem isPcfGenerator_clubMinSup_eq {a : ι → Cardinal.{u}} (ha : IsProgressiveRegularFamily a)
    {δ : Cardinal.{u}} (hδ : δ.IsRegular) (hδ_unc : ℵ₀ < δ) (hι_lt : #ι < δ)
    (hδ_lt_a : ∀ i, δ < a i)
    {lam : Cardinal.{u}} (_hlam : lam ∈ pcfSet a)
    {B : Set ι} (hB : IsPcfGenerator a lam B)
    {f : lam.ord.ToType → ∀ i, (a i).ord.ToType}
    (hf : IsScaleOn a (pcfLtIdeal a lam) B lam f)
    {g_bd : ∀ i, (a i).ord.ToType}
    (hg_bd : ∀ α : lam.ord.ToType, (pcfLeIdeal a lam).IdealLt (fStarGen δ f α) g_bd)
    {χ : δ.ord.ToType → ∀ i, (a i).ord.ToType}
    {χ_δ : ∀ i, (a i).ord.ToType}
    (hχ_mono : ∀ ⦃k₁ k₂ : δ.ord.ToType⦄, k₁ ≤ k₂ → ∀ i, χ k₁ i ≤ χ k₂ i)
    (hχ_lub : ∀ i, IsLUB (Set.range fun k ↦ χ k i) (χ_δ i))
    {η : δ.ord.ToType → lam.ord.ToType}
    {η_δ : lam.ord.ToType}
    (hη_strict : StrictMono η)
    (hη_cont : ∀ k : δ.ord.ToType, (Set.Iio k).Nonempty → Order.IsSuccLimit k →
      IsLUB (Set.range fun j : Set.Iio k ↦ η j.val) (η k))
    (hη_lub : IsLUB (Set.range η) η_δ)
    (h_above_g : ∀ i, g_bd i < χ_δ i)
    (h_step_f : ∀ k : δ.ord.ToType, ∃ k' : δ.ord.ToType, k < k' ∧ ∀ i, f (η k) i < χ k' i)
    (h_step_dom : ∀ k : δ.ord.ToType, ∃ (k' : δ.ord.ToType) (β : lam.ord.ToType),
      k < k' ∧ β < η k' ∧ {i : ι | i ∈ B ∧ ¬ χ k i < f β i} ∈ pcfLtIdeal a lam) :
    Order.cof (Set.Iio η_δ) = δ ∧
    (∀ i, clubMinSup f η_δ i ≤ χ_δ i) ∧
    IsPcfGenerator a lam {i : ι | clubMinSup f η_δ i = χ_δ i} ∧
    (∃ k₀ : δ.ord.ToType, ∀ m : δ.ord.ToType, k₀ ≤ m →
      ∃ j : δ.ord.ToType, m < j ∧
        {i : ι | χ m i < f (η j) i} ⊆ {i : ι | clubMinSup f η_δ i = χ_δ i} ∧
        IsPcfGenerator a lam {i : ι | χ m i < f (η j) i}) := by
  classical
  obtain ⟨hη_lt, hcof_η, hclub_η⟩ :=
    isClub_range_of_strictMono_continuous hδ hη_strict hη_cont hη_lub
  let B' : Set ι := {i : ι | clubMinSup f η_δ i = χ_δ i}
  -- 1. Pointwise bound `clubMinSup f η_δ i ≤ χ_δ i`.
  have hle : ∀ i, clubMinSup f η_δ i ≤ χ_δ i := fun i ↦ by
    refine clubMinSup_le_of_isClub hδ ha.isRegular hδ_lt_a f hcof_η i hclub_η ?_
    rintro _ ⟨k, rfl⟩
    obtain ⟨k', _, hk'⟩ := h_step_f k
    exact (hk' i).le.trans ((hχ_lub i).1 (Set.mem_range_self k'))
  -- 2. Single club `C ⊆ Set.Iio η_δ` where `f α i ≤ clubMinSup f η_δ i` for all `i`.
  obtain ⟨C, hC_club, hC_le⟩ :=
    exists_isClub_forall_le_clubMinSup hδ hδ_unc hι_lt ha.isRegular hδ_lt_a f hcof_η
  -- 3. `B' \ B ∈ pcfLtIdeal a lam` (using `g_bd`).
  have hB'_diff_B : B' \ B ∈ pcfLtIdeal a lam := by
    have h1 := Order.Ideal.idealLt_iff.mp (hg_bd η_δ)
    obtain ⟨E, hE_lt, h1_sub⟩ := hB.mem_pcfLeIdeal_iff.mp h1
    refine (pcfLtIdeal a lam).lower (fun i ⟨hiB', hniB⟩ ↦ ?_) hE_lt
    have hnot : ¬ fStarGen δ f η_δ i < g_bd i := by
      rw [fStarGen_eq_clubMinSup f hcof_η i, hiB']
      exact (h_above_g i).not_gt
    exact (h1_sub hnot).resolve_right hniB
  -- 4. Every `i ∉ B'` has `clubMinSup f η_δ i < χ k_i i` for some `k_i < δ`.
  have hlt_k : ∀ i : ι, i ∉ B' → ∃ k : δ.ord.ToType, clubMinSup f η_δ i < χ k i := fun i hni ↦ by
    have hstrict : clubMinSup f η_δ i < χ_δ i := (hle i).lt_of_ne hni
    by_contra! hall
    exact hstrict.not_ge ((hχ_lub i).2 (by rintro _ ⟨k, rfl⟩; exact hall k))
  have : Nonempty δ.ord.ToType := nonempty_toType hδ.pos
  let kOf : ι → δ.ord.ToType := fun i ↦
    if h : i ∉ B' then Classical.choose (hlt_k i h) else Classical.arbitrary _
  obtain ⟨k₀, hk₀⟩ := exists_gt_of_card_lt hδ kOf hι_lt
  have hlt_k₀ : ∀ i, i ∉ B' → clubMinSup f η_δ i < χ k₀ i := fun i hni ↦ by
    have h1 : clubMinSup f η_δ i < χ (kOf i) i := by
      simp only [kOf, hni]
      exact Classical.choose_spec (hlt_k i hni)
    exact h1.trans_le (hχ_mono (hk₀ i).le i)
  -- 5. `B \ B' ∈ pcfLtIdeal a lam`.
  have hB_diff_B' : B \ B' ∈ pcfLtIdeal a lam := by
    obtain ⟨k', β, _, hβη, hβ_dom⟩ := h_step_dom k₀
    obtain ⟨α, hαC, hβα⟩ := hC_club.isCofinal ⟨η k', hη_lt k'⟩
    have hβα_lt : β < α.val := hβη.trans_le hβα
    have hinc := (isScaleOn_iff.mp hf).1 hβα_lt
    have hsub : B \ B' ⊆
        {i : ι | i ∈ B ∧ ¬ χ k₀ i < f β i} ∪ {i : ι | i ∈ B ∧ ¬ f β i < f α.val i} := by
      rintro i ⟨hiB, hniB'⟩
      by_cases h1 : χ k₀ i < f β i
      · refine Or.inr ⟨hiB, fun h2 ↦ ?_⟩
        exact (hlt_k₀ i hniB').not_ge ((h1.trans h2).le.trans (hC_le α hαC i))
      · exact Or.inl ⟨hiB, h1⟩
    exact (pcfLtIdeal a lam).lower hsub ((pcfLtIdeal a lam).sup_mem hβ_dom hinc)
  -- 6. Therefore `IsPcfGenerator a lam B'`.
  have hB'_gen : IsPcfGenerator a lam B' := by
    have hB'_le : B' ∈ pcfLeIdeal a lam := by
      have hsub : B' ⊆ B ∪ (B' \ B) := fun i hi ↦ by
        by_cases h : i ∈ B; exacts [Or.inl h, Or.inr ⟨hi, h⟩]
      exact (pcfLeIdeal a lam).lower hsub ((pcfLeIdeal a lam).sup_mem hB.mem_pcfLeIdeal
        (pcfLtIdeal_le_pcfLeIdeal a lam hB'_diff_B))
    rw [isPcfGenerator_iff]
    refine le_antisymm ?_ (sup_le (pcfLtIdeal_le_pcfLeIdeal a lam)
      (Order.Ideal.principal_le_iff.mpr hB'_le))
    intro X hX
    obtain ⟨E, hE_lt, hX_sub⟩ := hB.mem_pcfLeIdeal_iff.mp hX
    rw [Order.Ideal.mem_sup]
    refine ⟨E ∪ (B \ B'), (pcfLtIdeal a lam).sup_mem hE_lt hB_diff_B',
      B', Order.Ideal.mem_principal_self, fun i hiX ↦ ?_⟩
    rcases hX_sub hiX with hiE | hiB
    · exact Or.inl (Or.inl hiE)
    · by_cases hiB' : i ∈ B'
      · exact Or.inr hiB'
      · exact Or.inl (Or.inr ⟨hiB, hiB'⟩)
  -- 7. For every `m ≥ k₀`, find `j > m` with `η j ∈ C` and `G := {i | χ m i < f (η j) i}` a
  -- generator contained in `B'`.
  refine ⟨hcof_η, hle, hB'_gen, k₀, fun m hm ↦ ?_⟩
  obtain ⟨k', β, hmk', hβη, hβ_dom⟩ := h_step_dom m
  have hcof_ne : Order.cof (Set.Iio η_δ) ≠ ℵ₀ := hcof_η ▸ hδ_unc.ne'
  have hC_inter : IsClub (C ∩ Set.range fun k : δ.ord.ToType ↦ (⟨η k, hη_lt k⟩ : Set.Iio η_δ)) :=
    hC_club.inter hcof_ne hclub_η
  obtain ⟨α, ⟨hαC, ⟨j, hj_eq⟩⟩, hle_α⟩ := hC_inter.isCofinal ⟨η k', hη_lt k'⟩
  have hkj : k' ≤ j := hη_strict.le_iff_le.mp (show η k' ≤ η j from by
    have : (⟨η k', hη_lt k'⟩ : Set.Iio η_δ) ≤ α := hle_α
    rw [← hj_eq] at this; exact this)
  have hmj : m < j := hmk'.trans_le hkj
  have hβj : β < η j := hβη.trans_le (hη_strict.monotone hkj)
  let G : Set ι := {i : ι | χ m i < f (η j) i}
  have hG_sub : G ⊆ B' := fun i hiG ↦ by
    by_contra hniB'
    have h1 : clubMinSup f η_δ i < χ m i := (hlt_k₀ i hniB').trans_le (hχ_mono hm i)
    have h2 : f (η j) i ≤ clubMinSup f η_δ i := by
      have := hC_le α hαC i
      have heq1 : α.val = η j := congrArg Subtype.val hj_eq.symm
      rwa [heq1] at this
    exact (h1.trans hiG).not_ge h2
  have hB_diff_G : B \ G ∈ pcfLtIdeal a lam := by
    have hinc := (isScaleOn_iff.mp hf).1 hβj
    have hsub : B \ G ⊆
        {i : ι | i ∈ B ∧ ¬ χ m i < f β i} ∪ {i : ι | i ∈ B ∧ ¬ f β i < f (η j) i} := by
      rintro i ⟨hiB, hniG⟩
      by_cases h1 : χ m i < f β i
      · exact Or.inr ⟨hiB, fun h2 ↦ hniG (h1.trans h2)⟩
      · exact Or.inl ⟨hiB, h1⟩
    exact (pcfLtIdeal a lam).lower hsub ((pcfLtIdeal a lam).sup_mem hβ_dom hinc)
  have hG_gen : IsPcfGenerator a lam G := by
    have hG_le : G ∈ pcfLeIdeal a lam := (pcfLeIdeal a lam).lower hG_sub hB'_gen.mem_pcfLeIdeal
    rw [isPcfGenerator_iff]
    refine le_antisymm ?_ (sup_le (pcfLtIdeal_le_pcfLeIdeal a lam)
      (Order.Ideal.principal_le_iff.mpr hG_le))
    intro X hX
    obtain ⟨E, hE_lt, hX_sub⟩ := hB.mem_pcfLeIdeal_iff.mp hX
    rw [Order.Ideal.mem_sup]
    refine ⟨E ∪ (B \ G), (pcfLtIdeal a lam).sup_mem hE_lt hB_diff_G,
      G, Order.Ideal.mem_principal_self, fun i hiX ↦ ?_⟩
    rcases hX_sub hiX with hiE | hiB
    · exact Or.inl (Or.inl hiE)
    · by_cases hiG : i ∈ G
      · exact Or.inr hiG
      · exact Or.inl (Or.inr ⟨hiB, hiG⟩)
  exact ⟨j, hmj, hG_sub, hG_gen⟩

end Lemma24

end PaperLib.SetTheory.Pcf
