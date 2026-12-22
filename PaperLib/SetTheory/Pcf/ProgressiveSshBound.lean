/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Pcf.SmoothGenerators
public import PaperLib.SetTheory.Pcf.SkolemReduction

import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Regular-Interval SSH Bounds and Non-Fixed-Point Covering Discharge

Under standard Lean axioms, this module combines `PaperLib.SetTheory.Pcf.SmoothGenerators`
(`[Sh:430, Claim 6.7]`) with `PaperLib.SetTheory.Pcf.SkolemReduction` to prove:

1. **Regular-interval PCF bound under `SSH`**:
   Under `Cardinal.ShelahStrongHypothesis`, for every infinite `θ` and every `μ` whose interval
   `RegInterval θ μ` of regular cardinals in `(θ, μ]` has cardinality `≤ θ`, every element of
   `pcfSet (fun x : RegInterval θ μ ↦ cardIdx x.1)` is `≤ Order.succ μ`
   (`le_succ_of_mem_pcfSet_regInterval_of_ssh`), and hence
   `Order.cof (∀ x : RegInterval θ μ, (cardIdx x.1).ord.ToType) ≤ Order.succ μ`
   (`cof_pi_regInterval_le_succ_of_ssh`).
2. **All non-fixed-point inductive steps and full discharge below the first `ℵ`-fixed point**:
   Under `SSH`, every non-fixed-point cardinal `τ < Cardinal.aleph τ.ord` of countable cofinality
   satisfies the inductive covering step
   `Order.cof (CountableSubsetPoset τ.ord.ToType) ≤ Order.succ τ`
   (`cof_countableSubsetPoset_le_succ_of_ssh_of_lt_aleph_step`), unconditionally discharging
   `Order.cof (CountableSubsetPoset τ.ord.ToType) ≤ Order.succ τ` for every cardinal `τ` below
   the first `ℵ`-fixed point (`cof_countableSubsetPoset_le_succ_of_ssh_of_forall_lt_aleph`).

## References

* S. Shelah, *Cardinal Arithmetic* (1994), Oxford Logic Guides 29, Oxford University Press,
  Chapter II and Chapter IX, §1.
* S. Shelah, *Further cardinal arithmetic* (`[Sh:430]`), Israel J. Math. 95 (1996), 61–114.
* U. Abraham and M. Magidor, *Cardinal Arithmetic*, Handbook of Set Theory (2010), 1149–1227.
-/

public section

open Cardinal Function Order Ordinal Set
open SetTheory.WadgeMeasurablePcfGen

universe u

namespace PaperLib.SetTheory.Pcf

/-! ### Section 1: Regular-interval PCF bound under `SSH` -/

section RegularIntervalSshBound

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

private lemma isProper_ultrafilterDualIdeal {ι : Type u} (U : Ultrafilter ι) :
    (ultrafilterDualIdeal U).IsProper :=
  ⟨fun h ↦ U.empty_notMem (by
    have h1 : (Set.univ : Set ι) ∈ (ultrafilterDualIdeal U : Set (Set ι)) := h.symm ▸ Set.mem_univ _
    have h2 : (Set.univ : Set ι) ∈ ultrafilterDualIdeal U := h1
    rwa [mem_ultrafilterDualIdeal_iff, Set.compl_univ] at h2)⟩

private lemma pcfSetOn_subtype_eq {ι : Type u} {a : ι → Cardinal.{u}} (ha_pos : ∀ i, 0 < a i)
    (S : Set ι) (T : Set S) :
    pcfSetOn (fun i : S ↦ a i.val) T = pcfSetOn a (Subtype.val '' T) := by
  classical
  have : ∀ i, Nonempty (a i).ord.ToType := fun i ↦ nonempty_toType (ha_pos i)
  ext μ
  constructor
  · intro hμ
    obtain ⟨U, hTU, hU⟩ := mem_pcfSetOn_iff.mp hμ
    rw [mem_pcfSetOn_iff]
    refine ⟨U.map Subtype.val, ?_, ?_⟩
    · change Subtype.val ⁻¹' (Subtype.val '' T) ∈ U
      rwa [Set.preimage_image_eq T Subtype.val_injective]
    · rw [hasUltrafilterTrueCofinality_iff]
      obtain ⟨_, hreg, f, hinc, hcof⟩ := hasUltrafilterTrueCofinality_iff.mp hU
      refine ⟨isProper_ultrafilterDualIdeal _,
        hreg, fun α i ↦ if h : i ∈ S then f α ⟨i, h⟩ else Classical.arbitrary _,
        fun α β hαβ ↦ ?_, fun g ↦ ?_⟩
      · have h1 := hinc hαβ
        rw [Order.Ideal.idealLt_iff, mem_ultrafilterDualIdeal_iff] at h1 ⊢
        change Subtype.val ⁻¹' _ ∈ U
        refine U.sets_of_superset h1 fun ⟨i, hi⟩ hnot ↦ ?_
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hnot
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, hi, ↓reduceDIte]
        exact hnot
      · obtain ⟨α, hα⟩ := hcof (fun i : S ↦ g i.val)
        refine ⟨α, ?_⟩
        rw [Order.Ideal.idealLt_iff, mem_ultrafilterDualIdeal_iff] at hα ⊢
        change Subtype.val ⁻¹' _ ∈ U
        refine U.sets_of_superset hα fun ⟨i, hi⟩ hnot ↦ ?_
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hnot
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, hi, ↓reduceDIte]
        exact hnot
  · intro hμ
    obtain ⟨U, hTU, hU⟩ := mem_pcfSetOn_iff.mp hμ
    have hSU : S ∈ U := U.sets_of_superset hTU (Set.image_subset_range Subtype.val T |>.trans
      (by rintro _ ⟨⟨i, hi⟩, rfl⟩; exact hi))
    let V : Ultrafilter S := Ultrafilter.ofComplNotMemIff
      { sets := {R : Set S | Subtype.val '' R ∈ U}
        univ_sets := by change Subtype.val '' Set.univ ∈ U; rwa [Subtype.coe_image_univ]
        sets_of_superset := fun hR hsub ↦ U.sets_of_superset hR (Set.image_mono hsub)
        inter_sets := fun hR₁ hR₂ ↦ by
          change Subtype.val '' (_ ∩ _) ∈ U
          rw [Set.image_inter Subtype.val_injective]
          exact U.inter_sets hR₁ hR₂ }
      (fun R ↦ by
        change Subtype.val '' Rᶜ ∉ U ↔ Subtype.val '' R ∈ U
        have hcomp : Subtype.val '' Rᶜ = S \ Subtype.val '' R := by
          ext i
          simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_sdiff, Subtype.exists]
          exact ⟨fun ⟨y, hy, hnt, hxy⟩ ↦ hxy ▸ ⟨hy, fun ⟨z, hz, hzt, hzy⟩ ↦
              hnt (by subst hzy; exact hzt)⟩,
            fun ⟨hi, hni⟩ ↦ ⟨i, hi, fun h ↦ hni ⟨i, hi, h, rfl⟩, rfl⟩⟩
        rw [hcomp, Set.sdiff_eq]
        exact ⟨fun h ↦ by_contra fun hnot ↦
            h (U.inter_sets hSU (Ultrafilter.compl_mem_iff_notMem.mpr hnot)),
          fun ht hI ↦ Ultrafilter.compl_mem_iff_notMem.mp
            (U.sets_of_superset hI Set.inter_subset_right) ht⟩)
    rw [mem_pcfSetOn_iff]
    refine ⟨V, hTU, ?_⟩
    rw [hasUltrafilterTrueCofinality_iff]
    obtain ⟨_, hreg, f, hinc, hcof⟩ := hasUltrafilterTrueCofinality_iff.mp hU
    refine ⟨isProper_ultrafilterDualIdeal _,
      hreg, fun α i ↦ f α i.val, fun α β hαβ ↦ ?_, fun g ↦ ?_⟩
    · have h1 := hinc hαβ
      rw [Order.Ideal.idealLt_iff, mem_ultrafilterDualIdeal_iff] at h1 ⊢
      change Subtype.val '' _ ∈ U
      refine U.sets_of_superset (U.inter_sets hSU h1) fun i ⟨hiS, hi1⟩ ↦ ?_
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hi1
      exact ⟨⟨i, hiS⟩, by simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] using hi1, rfl⟩
    · obtain ⟨α, hα⟩ := hcof (fun i ↦ if h : i ∈ S then g ⟨i, h⟩ else Classical.arbitrary _)
      refine ⟨α, ?_⟩
      rw [Order.Ideal.idealLt_iff, mem_ultrafilterDualIdeal_iff] at hα ⊢
      change Subtype.val '' _ ∈ U
      refine U.sets_of_superset (U.inter_sets hSU hα) fun i ⟨hiS, hi1⟩ ↦ ?_
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, hiS, ↓reduceDIte] at hi1
      exact ⟨⟨i, hiS⟩, by simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] using hi1, rfl⟩

private lemma lt_of_forall_lt_of_mem_pcfSetOn {ι : Type u} {a : ι → Cardinal.{u}}
    (ha_reg : ∀ i, (a i).IsRegular) {S : Set ι} {θ lam : Cardinal.{u}}
    (hθ : ∀ i ∈ S, θ < a i) (hlam : lam ∈ pcfSetOn a S) : θ < lam := by
  obtain ⟨U, hSU, hU⟩ := mem_pcfSetOn_iff.mp hlam
  by_contra! hle
  obtain ⟨_, _, f, _, hcof⟩ := hasUltrafilterTrueCofinality_iff.mp hU
  have hex : ∀ i : ι, ∃ u : (a i).ord.ToType,
      i ∈ S → ∀ α : lam.ord.ToType, f α i < u := fun i ↦ by
    by_cases hi : i ∈ S
    · obtain ⟨u, hu⟩ := exists_gt_of_card_lt (ha_reg i) (fun α ↦ f α i)
        ((mk_ord_toType lam).trans_lt (hle.trans_lt (hθ i hi)))
      exact ⟨u, fun _ ↦ hu⟩
    · exact ⟨@Classical.arbitrary _ (nonempty_toType (ha_reg i).pos), fun h ↦ False.elim (hi h)⟩
  choose g hg using hex
  obtain ⟨α, hα⟩ := hcof g
  rw [Order.Ideal.idealLt_iff, mem_ultrafilterDualIdeal_iff] at hα
  obtain ⟨i, hiS, hiα⟩ := U.nonempty_of_mem (U.inter_sets hSU hα)
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hiα
  exact (hg i hiS α).not_gt hiα

/-- Indices in `(Order.succ μ).ord.ToType` representing regular cardinals in `(θ, μ]`. -/
@[expose] def RegInterval (θ μ : Cardinal.{u}) : Type u :=
  {x : (Order.succ μ).ord.ToType // IsRegIdx x ∧ θ < cardIdx x}

/-- Definitional unfolding of `RegInterval`. -/
theorem regInterval_def (θ μ : Cardinal.{u}) :
    RegInterval θ μ = {x : (Order.succ μ).ord.ToType // IsRegIdx x ∧ θ < cardIdx x} :=
  rfl

private lemma cardIdx_regInterval_injective {θ μ : Cardinal.{u}} :
    Function.Injective (fun x : RegInterval θ μ ↦ cardIdx x.val) := by
  intro x y hxy
  dsimp only at hxy
  apply Subtype.ext
  have ht : Ordinal.typein (· < · : (Order.succ μ).ord.ToType → (Order.succ μ).ord.ToType → Prop)
      x.val =
      Ordinal.typein (· < · : (Order.succ μ).ord.ToType → (Order.succ μ).ord.ToType → Prop)
      y.val := by
    rw [← x.property.1.1, ← y.property.1.1, hxy]
  exact (Ordinal.typein_inj _).mp ht

private lemma cardIdx_regInterval_le {θ μ : Cardinal.{u}} (x : RegInterval θ μ) :
    cardIdx x.val ≤ μ :=
  Order.le_of_lt_succ (cardIdx_lt x.val)

private lemma exists_regInterval_of_isRegular {θ μ κ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ)
    (hκ_reg : κ.IsRegular) (hθκ : θ < κ) (hκμ : κ ≤ μ) :
    ∃ x : RegInterval θ μ, cardIdx x.val = κ := by
  obtain ⟨x, hx_type, hx_card⟩ := exists_idx_of_card_lt (Order.lt_succ_of_le hκμ)
  refine ⟨⟨x, ⟨?_, hx_card ▸ hκ_reg, hx_card ▸ hθ.trans_lt hθκ⟩, hx_card ▸ hθκ⟩, hx_card⟩
  rw [hx_card, hx_type]

private lemma pcfSet_map_injective {α β : Type u} {f : β → Cardinal.{u}}
    (hf_pos : ∀ y, 0 < f y) {e : α → β} (he_inj : Function.Injective e) :
    pcfSet (f ∘ e) ⊆ pcfSet f := by
  intro μ hμ
  rw [← pcfSetOn_univ] at hμ ⊢
  obtain ⟨U, _, hU⟩ := mem_pcfSetOn_iff.mp hμ
  rw [mem_pcfSetOn_iff]
  refine ⟨U.map e, Filter.univ_mem, ?_⟩
  have : ∀ y, Nonempty (f y).ord.ToType := fun y ↦ nonempty_toType (hf_pos y)
  rw [hasUltrafilterTrueCofinality_iff] at hU ⊢
  obtain ⟨_, hreg, g, hinc, hcof⟩ := hU
  classical
  refine ⟨isProper_ultrafilterDualIdeal _,
    hreg, fun γ y ↦ if h : ∃ x, e x = y then
      (Classical.choose_spec h ▸ g γ (Classical.choose h) : (f y).ord.ToType)
      else Classical.arbitrary _,
    fun γ₁ γ₂ hγ ↦ ?_, fun h ↦ ?_⟩
  · have h1 := hinc hγ
    rw [Order.Ideal.idealLt_iff, mem_ultrafilterDualIdeal_iff] at h1 ⊢
    change e ⁻¹' _ ∈ U
    refine U.sets_of_superset h1 fun x hx ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hx
    have hex : ∃ x', e x' = e x := ⟨x, rfl⟩
    have hch : Classical.choose hex = x := he_inj (Classical.choose_spec hex)
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, hex, ↓reduceDIte]
    have hcast : ∀ (x' : α) (heq : e x' = e x) (γ : μ.ord.ToType),
        (heq ▸ g γ x' : (f (e x)).ord.ToType) = g γ x := by
      intro x' heq γ
      have hxx : x' = x := he_inj heq
      subst hxx
      rfl
    rw [hcast _ _ γ₁, hcast _ _ γ₂]
    exact hx
  · obtain ⟨γ, hγ⟩ := hcof (fun x ↦ h (e x))
    refine ⟨γ, ?_⟩
    rw [Order.Ideal.idealLt_iff, mem_ultrafilterDualIdeal_iff] at hγ ⊢
    change e ⁻¹' _ ∈ U
    refine U.sets_of_superset hγ fun x hx ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hx
    have hex : ∃ x', e x' = e x := ⟨x, rfl⟩
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, hex, ↓reduceDIte]
    have hcast : ∀ (x' : α) (heq : e x' = e x),
        (heq ▸ g γ x' : (f (e x)).ord.ToType) = g γ x := by
      intro x' heq
      have hxx : x' = x := he_inj heq
      subst hxx
      rfl
    rw [hcast _ _]
    exact hx

private lemma regInterval_embed {θ ν μ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) (hνμ : ν ≤ μ) :
    ∃ e : RegInterval θ ν → RegInterval θ μ,
      Function.Injective e ∧ ∀ x, cardIdx (e x).val = cardIdx x.val := by
  choose e he using fun x : RegInterval θ ν ↦
    exists_regInterval_of_isRegular hθ x.property.1.2.1 x.property.2
        ((cardIdx_regInterval_le x).trans hνμ)
  exact ⟨e, fun x y hxy ↦ cardIdx_regInterval_injective ((he x).symm.trans
    ((congrArg (fun z : RegInterval θ μ ↦ cardIdx z.val) hxy).trans (he y))), he⟩

private lemma isTrueCofinality_restrict_of_mem {ι : Type u} {a : ι → Cardinal.{u}}
    {U : Ultrafilter ι} {κ : Cardinal.{u}} (hU : HasUltrafilterTrueCofinality a U κ)
    {S : Set ι} (hS : S ∈ U) (ha_pos : ∀ i, 0 < a i) :
    ∃ (J : Order.Ideal (Set S)),
      (∀ t : Set S, t ∈ J ↔ (Subtype.val '' t)ᶜ ∈ U) ∧
      Cardinal.IsTrueCofinality J (fun i : S ↦ (a i.val).ord.ToType) κ := by
  classical
  have : ∀ i, Nonempty (a i).ord.ToType := fun i ↦ nonempty_toType (ha_pos i)
  let V : Ultrafilter S := Ultrafilter.ofComplNotMemIff
    { sets := {t : Set S | Subtype.val '' t ∈ U}
      univ_sets := by change Subtype.val '' Set.univ ∈ U; rwa [Subtype.coe_image_univ]
      sets_of_superset := fun hR hsub ↦ U.sets_of_superset hR (Set.image_mono hsub)
      inter_sets := fun hR₁ hR₂ ↦ by
        change Subtype.val '' (_ ∩ _) ∈ U
        rw [Set.image_inter Subtype.val_injective]
        exact U.inter_sets hR₁ hR₂ }
    (fun t ↦ by
      change Subtype.val '' tᶜ ∉ U ↔ Subtype.val '' t ∈ U
      have hcomp : Subtype.val '' tᶜ = S \ Subtype.val '' t := by
        ext x
        simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_sdiff, Subtype.exists]
        exact ⟨fun ⟨y, hy, hnt, hxy⟩ ↦ hxy ▸ ⟨hy, fun ⟨z, hz, hzt, hzy⟩ ↦
            hnt (by subst hzy; exact hzt)⟩,
          fun ⟨hx, hnx⟩ ↦ ⟨x, hx, fun h ↦ hnx ⟨x, hx, h, rfl⟩, rfl⟩⟩
      rw [hcomp, Set.sdiff_eq]
      exact ⟨fun h ↦ by_contra fun hnot ↦
          h (U.inter_sets hS (Ultrafilter.compl_mem_iff_notMem.mpr hnot)),
        fun ht hI ↦ Ultrafilter.compl_mem_iff_notMem.mp
          (U.sets_of_superset hI Set.inter_subset_right) ht⟩)
  refine ⟨ultrafilterDualIdeal V, fun t ↦ by
    rw [mem_ultrafilterDualIdeal_iff]
    change Subtype.val '' tᶜ ∈ U ↔ (Subtype.val '' t)ᶜ ∈ U
    have hcomp : Subtype.val '' tᶜ = S \ Subtype.val '' t := by
      ext x
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_sdiff, Subtype.exists]
      exact ⟨fun ⟨y, hy, hnt, hxy⟩ ↦ hxy ▸ ⟨hy, fun ⟨z, hz, hzt, hzy⟩ ↦
          hnt (by subst hzy; exact hzt)⟩,
        fun ⟨hx, hnx⟩ ↦ ⟨x, hx, fun h ↦ hnx ⟨x, hx, h, rfl⟩, rfl⟩⟩
    rw [hcomp, Set.sdiff_eq]
    exact ⟨fun h ↦ U.sets_of_superset h Set.inter_subset_right,
      fun h ↦ U.inter_sets hS h⟩, ?_⟩
  obtain ⟨_, hreg, f, hinc, hcof⟩ := hasUltrafilterTrueCofinality_iff.mp hU
  refine ⟨isProper_ultrafilterDualIdeal _,
    hreg, fun α i ↦ f α i.val, fun α β hαβ ↦ ?_, fun g ↦ ?_⟩
  · have h1 := hinc hαβ
    rw [Order.Ideal.idealLt_iff, mem_ultrafilterDualIdeal_iff] at h1 ⊢
    change Subtype.val '' _ ∈ U
    refine U.sets_of_superset (U.inter_sets hS h1) fun i ⟨hiS, hi1⟩ ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hi1
    exact ⟨⟨i, hiS⟩, by simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] using hi1, rfl⟩
  · obtain ⟨α, hα⟩ := hcof (fun i ↦ if h : i ∈ S then g ⟨i, h⟩ else Classical.arbitrary _)
    refine ⟨α, ?_⟩
    rw [Order.Ideal.idealLt_iff, mem_ultrafilterDualIdeal_iff] at hα ⊢
    change Subtype.val '' _ ∈ U
    refine U.sets_of_superset (U.inter_sets hS hα) fun i ⟨hiS, hi1⟩ ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, hiS, ↓reduceDIte] at hi1
    exact ⟨⟨i, hiS⟩, by simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] using hi1, rfl⟩

private lemma le_pseudoPower_of_witness {μ κ : Cardinal.{u}} (hμ : μ.IsSingular)
    {S : Type u} {b : S → Cardinal.{u}} {J : Order.Ideal (Set S)}
    (hS_cof : #S ≤ μ.ord.cof) (hS_lt : #S < μ)
    (hb : ∀ i, (b i).IsRegular ∧ b i < μ)
    (hlim : ∀ ν < μ, {i : S | b i ≤ ν} ∈ J)
    (htcf : Cardinal.IsTrueCofinality J (fun i ↦ (b i).ord.ToType) κ) :
    κ ≤ Cardinal.pseudoPower μ := by
  rw [Cardinal.pseudoPower_def]
  have hbdd : BddAbove {κ' : Cardinal.{u} |
      ∃ (ι' : Type u) (a' : ι' → Cardinal.{u}) (J' : Order.Ideal (Set ι')),
        #ι' ≤ μ.ord.cof ∧ #ι' < μ ∧
        (∀ i, (a' i).IsRegular ∧ a' i < μ) ∧
        (∀ ν < μ, {i : ι' | a' i ≤ ν} ∈ J') ∧
        Cardinal.IsTrueCofinality J' (fun i ↦ (a' i).ord.ToType) κ'} := by
    refine ⟨μ ^ μ.ord.cof, ?_⟩
    rintro κ' ⟨ι', a', J', hι', _, ha', _, htcf'⟩
    have h1 : κ' ≤ #(∀ i : ι', (a' i).ord.ToType) := by
      simpa only [Cardinal.lift_id] using htcf'.le_cardinal_pi
    have hprod : #(∀ i : ι', (a' i).ord.ToType) = Cardinal.prod a' := by
      rw [Cardinal.mk_pi]; simp only [mk_ord_toType]
    have hle_pow : Cardinal.prod a' ≤ μ ^ #ι' := by
      calc Cardinal.prod a' ≤ Cardinal.prod (fun _ : ι' ↦ μ) :=
            Cardinal.prod_le_prod a' (fun _ ↦ μ) fun i ↦ (ha' i).2.le
        _ = μ ^ #ι' := by simp only [Cardinal.prod_const, Cardinal.lift_id]
    exact h1.trans (hprod.trans_le (hle_pow.trans (Cardinal.power_le_power_left hμ.pos.ne' hι')))
  exact le_csSup hbdd ⟨S, b, J, hS_cof, hS_lt, hb, hlim, htcf⟩

/-- **Regular-interval PCF bound under `SSH`**: under `Cardinal.ShelahStrongHypothesis`, for every
infinite `θ` and every `μ` with `#(RegInterval θ μ) ≤ θ`, every element of
`pcfSet (fun x : RegInterval θ μ ↦ cardIdx x.1)` is `≤ Order.succ μ`. -/
theorem le_succ_of_mem_pcfSet_regInterval_of_ssh
    (hssh : Cardinal.ShelahStrongHypothesis.{u})
    {θ μ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) (hcard : #(RegInterval θ μ) ≤ θ)
    {lam : Cardinal.{u}} (hlam : lam ∈ pcfSet (fun x : RegInterval θ μ ↦ cardIdx x.val)) :
    lam ≤ Order.succ μ := by
  classical
  induction μ using WellFoundedLT.induction generalizing lam with
  | ind μ ih =>
    let a : RegInterval θ μ → Cardinal.{u} := fun x ↦ cardIdx x.val
    have ha_reg : ∀ x, (a x).IsRegular := fun x ↦ x.property.1.2.1
    have ha_pos : ∀ x, 0 < a x := fun x ↦ (ha_reg x).pos
    have ha_gt : ∀ x, θ < a x := fun x ↦ x.property.2
    have ha_le : ∀ x, a x ≤ μ := fun x ↦ cardIdx_regInterval_le x
    by_cases hμθ : μ ≤ θ
    · obtain ⟨U, _⟩ := mem_pcfSet_iff.mp hlam
      obtain ⟨x⟩ := U.nonempty_of_mem U.univ_sets
      exact False.elim ((ha_gt x).not_ge ((ha_le x).trans hμθ))
    · have hθ_lt_μ : θ < μ := lt_of_not_ge hμθ
      -- Helper: for any subset `S` of `RegInterval θ μ` of size `≤ μ.ord.cof` with `μ` singular,
      -- every `ε ∈ pcfSetOn a S` satisfies `ε ≤ Order.succ μ`.
      have hsmall_subset_bd : ∀ (hμ_sing : μ.IsSingular) (S : Set (RegInterval θ μ)),
          #S ≤ μ.ord.cof → (∀ x ∈ S, a x < μ) →
          ∀ ε ∈ pcfSetOn a S, ε ≤ Order.succ μ := fun hμ_sing S hS_card hS_lt ε hε ↦ by
        obtain ⟨U, hSU, hU⟩ := mem_pcfSetOn_iff.mp hε
        let M : Set Cardinal.{u} := {ν : Cardinal.{u} | ∃ X ∈ U, X ⊆ S ∧ ∀ x ∈ X, a x ≤ ν}
        have hM_ne : M.Nonempty := ⟨μ, S, hSU, Set.Subset.rfl, fun x hx ↦ (hS_lt x hx).le⟩
        obtain ⟨ν, ⟨X, hXU, hXS, hX_le⟩, hν_min⟩ := wellFounded_lt.has_min M hM_ne
        have hν_le_μ : ν ≤ μ := le_of_not_gt fun hgt ↦ hν_min μ ⟨S, hSU, Set.Subset.rfl,
          fun x hx ↦ (hS_lt x hx).le⟩ hgt
        rcases hν_le_μ.lt_or_eq with hν_lt | hν_eq
        · obtain ⟨e_νμ, he_inj, _⟩ := regInterval_embed hθ hν_lt.le
          have hν_card : #(RegInterval θ ν) ≤ θ := (Cardinal.mk_le_of_injective he_inj).trans hcard
          choose f_emb hf_emb using fun x : X ↦
            exists_regInterval_of_isRegular hθ (ha_reg x.val) (ha_gt x.val) (hX_le x.val x.property)
          have hf_inj : Function.Injective f_emb := fun x y hxy ↦
            Subtype.ext (cardIdx_regInterval_injective ((hf_emb x).symm.trans
              ((congrArg (fun z : RegInterval θ ν ↦ cardIdx z.val) hxy).trans (hf_emb y))))
          have hε_sub : ε ∈ pcfSet (fun x : X ↦ a x.val) := by
            rw [← pcfSetOn_univ, pcfSetOn_subtype_eq ha_pos X Set.univ, Subtype.coe_image_univ]
            exact mem_pcfSetOn_iff.mpr ⟨U, hXU, hU⟩
          have hε_ν : ε ∈ pcfSet (fun z : RegInterval θ ν ↦ cardIdx z.val) := by
            have heq : (fun x : X ↦ a x.val) = (fun z : RegInterval θ ν ↦ cardIdx z.val) ∘ f_emb :=
              funext fun x ↦ (hf_emb x).symm
            rw [heq] at hε_sub
            exact pcfSet_map_injective (fun z ↦ z.property.1.2.1.pos) hf_inj hε_sub
          exact (ih ν hν_lt hν_card hε_ν).trans (Order.succ_le_succ hν_lt.le)
        · subst hν_eq
          obtain ⟨J, hJ_iff, htcf⟩ := isTrueCofinality_restrict_of_mem hU hXU ha_pos
          have hX_le_cof : #X ≤ ν.ord.cof := (Cardinal.mk_le_mk_of_subset hXS).trans hS_card
          have hlim : ∀ ρ < ν, {x : X | a x.val ≤ ρ} ∈ J := fun ρ hρ ↦ by
            rw [hJ_iff]
            by_contra hnot
            have hmem : Subtype.val '' {x : X | a x.val ≤ ρ} ∈ U :=
              Ultrafilter.compl_notMem_iff.mp hnot
            refine hν_min ρ ⟨_, hmem, ?_, ?_⟩ hρ
            · rintro _ ⟨⟨x, hxX⟩, _, rfl⟩; exact hXS hxX
            · rintro _ ⟨⟨x, _⟩, hxρ, rfl⟩; exact hxρ
          have hε_le : ε ≤ Cardinal.pseudoPower ν :=
            le_pseudoPower_of_witness hμ_sing hX_le_cof
              (hX_le_cof.trans_lt hμ_sing.cof_ord_lt)
              (fun x ↦ ⟨ha_reg x.val, hS_lt x.val (hXS x.property)⟩) hlim htcf
          rwa [hssh.pseudoPower_eq hμ_sing] at hε_le
      by_cases hμ_sing : μ.IsSingular
      · -- Singular `μ > θ`: smooth generators on `RegInterval θ (Order.succ μ)`.
        let η : Cardinal.{u} := μ.ord.cof
        have hη_inf : ℵ₀ ≤ η := by
          dsimp only [η]
          rw [← Ordinal.cof_toType]
          have : Nonempty μ.ord.ToType := nonempty_toType hμ_sing.pos
          have : NoMaxOrder μ.ord.ToType := Cardinal.noMaxOrder hμ_sing.aleph0_le
          exact Order.aleph0_le_cof
        have hμ_lim : Order.IsSuccLimit μ := hμ_sing.isSuccLimit
        have hR_lt : ∀ x : RegInterval θ μ, a x < μ := fun x ↦
          (ha_le x).lt_of_ne fun heq ↦ hμ_sing.not_isRegular (heq ▸ ha_reg x)
        let Rplus := RegInterval θ (Order.succ μ)
        let aPlus : Rplus → Cardinal.{u} := fun x ↦ cardIdx x.val
        have hRplus_card : #Rplus ≤ θ := by
          let S_lt : Set Rplus := {x : Rplus | aPlus x ≤ μ}
          let S_eq : Set Rplus := {x : Rplus | aPlus x = Order.succ μ}
          have hunion : (Set.univ : Set Rplus) = S_lt ∪ S_eq := by
            ext x
            simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff, S_lt, S_eq]
            have hle : aPlus x ≤ Order.succ μ := cardIdx_regInterval_le x
            rcases hle.eq_or_lt with h1 | h1
            · exact Or.inr h1
            · exact Or.inl (Order.le_of_lt_succ h1)
          choose g_lt hg_lt using fun x : S_lt ↦
            exists_regInterval_of_isRegular hθ x.val.property.1.2.1 x.val.property.2 x.property
          have hg_inj : Function.Injective g_lt := fun x y hxy ↦
            Subtype.ext (cardIdx_regInterval_injective ((hg_lt x).symm.trans
              ((congrArg (fun z : RegInterval θ μ ↦ cardIdx z.val) hxy).trans (hg_lt y))))
          have hS_lt_le : #S_lt ≤ θ := (Cardinal.mk_le_of_injective hg_inj).trans hcard
          have hS_eq_le : #S_eq ≤ 1 := by
            rw [Cardinal.le_one_iff_subsingleton]
            exact ⟨fun x y ↦ Subtype.ext (cardIdx_regInterval_injective
                (x.property.trans y.property.symm))⟩
          calc #Rplus = #(Set.univ : Set Rplus) := (Cardinal.mk_univ (α := Rplus)).symm
            _ = #↑(S_lt ∪ S_eq) := by rw [hunion]
            _ ≤ #S_lt + #S_eq := Cardinal.mk_union_le S_lt S_eq
            _ ≤ θ + 1 := add_le_add hS_lt_le hS_eq_le
            _ = θ := Cardinal.add_eq_left hθ (Cardinal.one_le_aleph0.trans hθ)
        have haPlus_prog : IsProgressiveRegularFamily aPlus :=
          isProgressiveRegularFamily_iff.mpr fun x ↦ ⟨x.property.1.2.1, hRplus_card.trans_lt
              x.property.2⟩
        obtain ⟨B, hB_gen, hB_smooth⟩ :=
          exists_smooth_isPcfGenerator_of_isProgressiveRegularFamily haPlus_prog
            cardIdx_regInterval_injective
        -- Pick a cofinal sequence `μSeq : η.ord.ToType → Cardinal.{u}` below `μ`.
        obtain ⟨S_cof, hScof, hScard⟩ := Order.exists_cof_eq μ.ord.ToType
        have hSmk : #S_cof = #η.ord.ToType := by
          rw [hScard, Ordinal.cof_toType, mk_ord_toType]
        obtain ⟨e_cof⟩ := Cardinal.eq.mp hSmk.symm
        let μSeq : η.ord.ToType → Cardinal.{u} := fun ξ ↦ cardIdx (e_cof ξ).val
        have hμSeq_lt : ∀ ξ, μSeq ξ < μ := fun ξ ↦ cardIdx_lt (e_cof ξ).val
        have hμSeq_cof : ∀ κ < μ, ∃ ξ, κ ≤ μSeq ξ := fun κ hκ ↦ by
          obtain ⟨x, _, hx_card⟩ := exists_idx_of_card_lt hκ
          obtain ⟨y, hyS, hxy⟩ := hScof x
          refine ⟨e_cof.symm ⟨y, hyS⟩, ?_⟩
          have h1 : (e_cof (e_cof.symm ⟨y, hyS⟩)).val = y :=
            congrArg Subtype.val (e_cof.apply_symm_apply _)
          dsimp only [μSeq]; rw [h1, ← hx_card]
          exact cardIdx_mono hxy
        -- Embed `RegInterval θ μ` into `Rplus` as `R_sub := {x : Rplus | aPlus x < μ}`.
        let R_sub : Set Rplus := {x : Rplus | aPlus x < μ}
        let A : η.ord.ToType → Set Rplus := fun ξ ↦ {x : Rplus | aPlus x ≤ μSeq ξ}
        have hR_sub_eq : R_sub = ⋃ ξ : η.ord.ToType, A ξ := by
          ext x
          simp only [R_sub, A, Set.mem_ofPred_eq, Set.mem_iUnion]
          exact ⟨fun hx ↦ hμSeq_cof (aPlus x) hx, fun ⟨ξ, hξ⟩ ↦ hξ.trans_lt (hμSeq_lt ξ)⟩
        let B_all : ∀ ρ, ρ ∈ pcfSet aPlus → Set Rplus := fun ρ hρ ↦
          if h : ∃ y : Rplus, aPlus y = ρ then B (Classical.choose h)
          else Classical.choose (exists_isPcfGenerator_of_isProgressiveRegularFamily haPlus_prog hρ)
        have hB_all_gen : ∀ ρ (hρ : ρ ∈ pcfSet aPlus), IsPcfGenerator aPlus ρ (B_all ρ hρ) := by
          intro ρ hρ
          dsimp only [B_all]
          by_cases hex : ∃ y : Rplus, aPlus y = ρ
          · rw [dite_eq_left_of_eq_true (eq_true hex)]
            exact Eq.mp (congrArg (fun r ↦ IsPcfGenerator aPlus r _) (Classical.choose_spec hex))
              (hB_gen (Classical.choose hex))
          · simp only [hex, ↓reduceDIte]
            exact Classical.choose_spec
              (exists_isPcfGenerator_of_isProgressiveRegularFamily haPlus_prog hρ)
        -- For each `ξ`, cover `A ξ` by a finite subset `F ξ ⊆ R_sub`.
        have hF_ex : ∀ ξ : η.ord.ToType, ∃ F : Finset Rplus,
            (∀ y ∈ F, y ∈ R_sub) ∧ A ξ ⊆ ⋃ y ∈ F, B y := fun ξ ↦ by
          have hA_pcf : ∀ ρ ∈ pcfSetOn aPlus (A ξ), ∃ y : Rplus, y ∈ R_sub ∧ aPlus y = ρ := by
            intro ρ hρ
            have hρ_reg : ρ.IsRegular :=
              isRegular_of_mem_pcfSet (pcfSetOn_univ aPlus ▸ pcfSetOn_mono (Set.subset_univ _) hρ)
            have hρ_gt : θ < ρ := lt_of_forall_lt_of_mem_pcfSetOn (fun x ↦ x.property.1.2.1)
              (fun x _ ↦ x.property.2) hρ
            obtain ⟨e_ξ, he_inj, _⟩ := regInterval_embed hθ (hμSeq_lt ξ).le
            have hξ_card : #(RegInterval θ (μSeq ξ)) ≤ θ :=
              (Cardinal.mk_le_of_injective he_inj).trans hcard
            choose g_ξ hg_ξ using fun x : A ξ ↦
              exists_regInterval_of_isRegular hθ x.val.property.1.2.1 x.val.property.2
                (show cardIdx x.val.val ≤ μSeq ξ from x.property)
            have hg_inj : Function.Injective g_ξ := fun x y hxy ↦
              Subtype.ext (cardIdx_regInterval_injective ((hg_ξ x).symm.trans
                ((congrArg (fun z : RegInterval θ (μSeq ξ) ↦ cardIdx z.val) hxy).trans (hg_ξ y))))
            have hρ_sub : ρ ∈ pcfSet (fun x : A ξ ↦ aPlus x.val) := by
              rw [← pcfSetOn_univ, pcfSetOn_subtype_eq haPlus_prog.pos (A ξ) Set.univ,
                Subtype.coe_image_univ]
              exact hρ
            have hρ_in_ξ : ρ ∈ pcfSet (fun z : RegInterval θ (μSeq ξ) ↦ cardIdx z.val) := by
              have heq : (fun x : A ξ ↦ aPlus x.val) =
                  (fun z : RegInterval θ (μSeq ξ) ↦ cardIdx z.val) ∘ g_ξ :=
                funext fun x ↦ (hg_ξ x).symm
              rw [heq] at hρ_sub
              exact pcfSet_map_injective (fun z ↦ z.property.1.2.1.pos) hg_inj hρ_sub
            have hρ_lt_μ : ρ < μ :=
              (ih (μSeq ξ) (hμSeq_lt ξ) hξ_card hρ_in_ξ).trans_lt (hμ_lim.succ_lt (hμSeq_lt ξ))
            obtain ⟨y, hy⟩ := exists_regInterval_of_isRegular hθ hρ_reg hρ_gt
              (hρ_lt_μ.le.trans (Order.le_succ μ))
            exact ⟨y, show cardIdx y.val < μ from hy.symm ▸ hρ_lt_μ, hy⟩
          obtain ⟨F_card, hF_sub, hA_cov⟩ :=
            exists_finset_generator_cover_of_isProgressiveRegularFamily haPlus_prog B_all hB_all_gen
              (A ξ)
          let pickY : Cardinal.{u} → Option Rplus := fun ρ ↦
            if h : ∃ y : Rplus, aPlus y = ρ then some (Classical.choose h) else none
          let F : Finset Rplus := F_card.biUnion fun ρ ↦
            match pickY ρ with
            | some y => {y}
            | none => ∅
          refine ⟨F, fun y hyF ↦ ?_, fun x hxA ↦ ?_⟩
          · obtain ⟨ρ, hρF, hyρ⟩ := Finset.mem_biUnion.mp hyF
            obtain ⟨y', hy'sub, hy'eq⟩ := hA_pcf ρ (hF_sub ρ hρF)
            have hex : ∃ z : Rplus, aPlus z = ρ := ⟨y', hy'eq⟩
            have hpy : pickY ρ = some (Classical.choose hex) := by
              simp only [pickY, hex, ↓reduceDIte]
            rw [hpy] at hyρ
            have hyeq : y = Classical.choose hex := Finset.mem_singleton.mp hyρ
            have hch : Classical.choose hex = y' :=
              cardIdx_regInterval_injective ((Classical.choose_spec hex).trans hy'eq.symm)
            exact (hyeq.trans hch) ▸ hy'sub
          · obtain ⟨ρ, hρ_mem, hρF, hxB⟩ := hA_cov x hxA
            obtain ⟨y', _, hy'eq⟩ := hA_pcf ρ (hF_sub ρ hρF)
            have hex : ∃ z : Rplus, aPlus z = ρ := ⟨y', hy'eq⟩
            have hB_eq : B_all ρ hρ_mem = B (Classical.choose hex) := by
              simp only [B_all, hex, ↓reduceDIte]
            rw [hB_eq] at hxB
            refine Set.mem_iUnion₂.mpr ⟨Classical.choose hex, ?_, hxB⟩
            refine Finset.mem_biUnion.mpr ⟨ρ, hρF, ?_⟩
            have hpy : pickY ρ = some (Classical.choose hex) := by
              simp only [pickY, hex, ↓reduceDIte]
            rw [hpy]
            exact Finset.mem_singleton_self _
        choose F hF_sub hF_cov using hF_ex
        -- Set `C := ⋃ ξ, F ξ ⊆ R_sub` (`#C ≤ η`), cover `C` by a finite `D ⊆ Rplus`.
        let C : Set Rplus := ⋃ ξ : η.ord.ToType, (F ξ : Set Rplus)
        have hC_sub : C ⊆ R_sub := fun y hy ↦ by
          obtain ⟨ξ, hξ⟩ := Set.mem_iUnion.mp hy
          exact hF_sub ξ y hξ
        have hC_card : #C ≤ η := by
          have h1 : #C ≤ Cardinal.sum fun ξ : η.ord.ToType ↦ #(F ξ : Set Rplus) :=
            Cardinal.mk_iUnion_le_sum_mk
          refine h1.trans ((Cardinal.sum_le_mk_mul_iSup _).trans ?_)
          have hsup : (⨆ ξ : η.ord.ToType, #(F ξ : Set Rplus)) ≤ ℵ₀ :=
            ciSup_le' fun ξ ↦ (mk_lt_aleph0 (F ξ)).le
          calc #η.ord.ToType * ⨆ ξ : η.ord.ToType, #(F ξ : Set Rplus)
              ≤ η * ℵ₀ := mul_le_mul' (mk_ord_toType η).le hsup
            _ = η := Cardinal.mul_eq_left hη_inf hη_inf (Cardinal.aleph0_pos.ne')
        have hC_pcf : ∀ ε ∈ pcfSetOn aPlus C, ∃ z : Rplus, aPlus z = ε := fun ε hε ↦ by
          have hε_reg : ε.IsRegular :=
            isRegular_of_mem_pcfSet (pcfSetOn_univ aPlus ▸ pcfSetOn_mono (Set.subset_univ _) hε)
          have hε_gt : θ < ε := lt_of_forall_lt_of_mem_pcfSetOn (fun x ↦ x.property.1.2.1)
            (fun x _ ↦ x.property.2) hε
          choose g_C hg_C using fun y : C ↦
            exists_regInterval_of_isRegular hθ y.val.property.1.2.1 y.val.property.2
                (hC_sub y.property).le
          have hg_inj : Function.Injective g_C := fun x y hxy ↦
            Subtype.ext (cardIdx_regInterval_injective ((hg_C x).symm.trans
              ((congrArg (fun z : RegInterval θ μ ↦ cardIdx z.val) hxy).trans (hg_C y))))
          let C' : Set (RegInterval θ μ) := Set.range g_C
          have hC'_card : #C' ≤ η := Cardinal.mk_range_le.trans hC_card
          have hε_sub : ε ∈ pcfSetOn a C' := by
            have h1 : ε ∈ pcfSet (fun y : C ↦ aPlus y.val) := by
              rw [← pcfSetOn_univ, pcfSetOn_subtype_eq haPlus_prog.pos C Set.univ,
                Subtype.coe_image_univ]
              exact hε
            have heq : (fun y : C ↦ aPlus y.val) = (fun z : C' ↦ a z.val) ∘
                (fun y : C ↦ (⟨g_C y, Set.mem_range_self y⟩ : C')) :=
              funext fun y ↦ (hg_C y).symm
            rw [heq] at h1
            have h2 := pcfSet_map_injective (fun z : C' ↦ ha_pos z.val)
              (fun _ _ h ↦ hg_inj (congrArg Subtype.val h)) h1
            rwa [← pcfSetOn_univ, pcfSetOn_subtype_eq ha_pos C' Set.univ,
              Subtype.coe_image_univ] at h2
          have hε_le : ε ≤ Order.succ μ :=
            hsmall_subset_bd hμ_sing C' hC'_card (fun z _ ↦ hR_lt z) ε hε_sub
          exact exists_regInterval_of_isRegular hθ hε_reg hε_gt hε_le
        obtain ⟨D_card, hD_sub, hC_cov⟩ :=
          exists_finset_generator_cover_of_isProgressiveRegularFamily haPlus_prog B_all hB_all_gen C
        -- Smoothness: `R_sub ⊆ ⋃ ε ∈ D_card, B_fin ε ∈ pcfLeIdeal aPlus (Order.succ μ)`.
        let B_fin : Cardinal.{u} → Set Rplus := fun ε ↦
          if h : ε ∈ pcfSet aPlus then B_all ε h else ∅
        have hRsub_cov : R_sub ⊆ ⋃ ε ∈ D_card, B_fin ε := by
          intro x hxR
          obtain ⟨ξ, hxA⟩ := Set.mem_iUnion.mp (hR_sub_eq ▸ hxR)
          obtain ⟨y, hyF, hxy⟩ := Set.mem_iUnion₂.mp (hF_cov ξ hxA)
          have hyC : y ∈ C := Set.mem_iUnion.mpr ⟨ξ, hyF⟩
          obtain ⟨ε, hε_mem, hεD, hyB⟩ := hC_cov y hyC
          obtain ⟨z', hz'⟩ := hC_pcf ε (hD_sub ε hεD)
          have hex : ∃ z : Rplus, aPlus z = ε := ⟨z', hz'⟩
          have hBeq : B_all ε hε_mem = B (Classical.choose hex) := by
            simp only [B_all, hex, ↓reduceDIte]
          rw [hBeq] at hyB
          refine Set.mem_iUnion₂.mpr ⟨ε, hεD, ?_⟩
          simp only [B_fin, hε_mem, ↓reduceDIte, hBeq]
          exact hB_smooth (Classical.choose hex) y hyB hxy
        have hRsub_le : R_sub ∈ pcfLeIdeal aPlus (Order.succ μ) := by
          have hunion_mem : ∀ s : Finset Cardinal.{u}, (∀ ε ∈ s, ε ∈ pcfSetOn aPlus C) →
              (⋃ ε ∈ s, B_fin ε) ∈ pcfLeIdeal aPlus (Order.succ μ) := by
            intro s
            induction s using Finset.induction_on with
            | empty =>
              intro _
              simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
              exact (pcfLeIdeal aPlus (Order.succ μ)).bot_mem
            | @insert ε s _ ihs =>
              intro hs
              rw [Finset.set_biUnion_insert]
              refine (pcfLeIdeal aPlus (Order.succ μ)).sup_mem ?_
                (ihs fun ρ hρ ↦ hs ρ (Finset.mem_insert_of_mem hρ))
              have hεC : ε ∈ pcfSetOn aPlus C := hs ε (Finset.mem_insert_self ε s)
              have hε_mem : ε ∈ pcfSet aPlus :=
                pcfSetOn_univ aPlus ▸ pcfSetOn_mono (Set.subset_univ _) hεC
              obtain ⟨z, hz⟩ := hC_pcf ε hεC
              have hε_le : ε ≤ Order.succ μ := hz ▸ cardIdx_regInterval_le z
              have hB_le : B_fin ε ∈ pcfLeIdeal aPlus ε := by
                simp only [B_fin, hε_mem, ↓reduceDIte]
                exact (hB_all_gen ε hε_mem).mem_pcfLeIdeal
              rw [mem_pcfLeIdeal_iff_pcfSetOn] at hB_le ⊢
              exact fun ρ hρ ↦ (hB_le ρ hρ).trans hε_le
          exact (pcfLeIdeal aPlus (Order.succ μ)).lower hRsub_cov (hunion_mem D_card hD_sub)
        -- Embed `RegInterval θ μ` into `R_sub ⊆ Rplus`.
        obtain ⟨e_sub, he_inj, he_card⟩ := regInterval_embed hθ (Order.le_succ μ)
        have hlam_Rsub : lam ∈ pcfSetOn aPlus R_sub := by
          let e' : RegInterval θ μ → R_sub := fun x ↦
            ⟨e_sub x, show cardIdx (e_sub x).val < μ from (he_card x).symm ▸ hR_lt x⟩
          have h1 : lam ∈ pcfSet ((fun z : R_sub ↦ aPlus z.val) ∘ e') := by
            have heq : (fun z : R_sub ↦ aPlus z.val) ∘ e' = a := funext he_card
            rwa [heq]
          have h2 : lam ∈ pcfSet (fun z : R_sub ↦ aPlus z.val) :=
            pcfSet_map_injective (fun z : R_sub ↦ z.val.property.1.2.1.pos)
              (fun _ _ h ↦ he_inj (congrArg Subtype.val h)) h1
          rwa [← pcfSetOn_univ, pcfSetOn_subtype_eq haPlus_prog.pos R_sub Set.univ,
            Subtype.coe_image_univ] at h2
        exact mem_pcfLeIdeal_iff_pcfSetOn.mp hRsub_le lam hlam_Rsub
      · -- Regular `μ > θ`: split `RegInterval θ μ` into `{a x = μ}` and `{a x < μ}`.
        have hμ_reg : μ.IsRegular :=
          Cardinal.IsRegular.of_not_isSingular (hθ.trans hθ_lt_μ.le) hμ_sing
        obtain ⟨U, hU⟩ := mem_pcfSet_iff.mp hlam
        let S_eq : Set (RegInterval θ μ) := {x | a x = μ}
        let S_lt : Set (RegInterval θ μ) := {x | a x < μ}
        have hpart : (Set.univ : Set (RegInterval θ μ)) = S_eq ∪ S_lt := by
          ext x
          simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff, S_eq, S_lt]
          exact (ha_le x).eq_or_lt
        rcases Ultrafilter.union_mem_iff.mp (hpart ▸ U.univ_sets) with hEq | hLt
        · have hlam_eq : lam = μ := hU.unique (hasUltrafilterTrueCofinality_eq_const ha_pos
            hμ_reg (hcard.trans_lt hθ_lt_μ) hEq)
          exact hlam_eq.trans_le (Order.le_succ μ)
        · let ν : Cardinal.{u} := ⨆ x : S_lt, a x.val
          have hν_lt : ν < μ := by
            refine Cardinal.iSup_lt_of_lt_cof_ord ?_ fun x ↦ x.property
            rw [hμ_reg.cof_ord]
            exact ((Cardinal.mk_set_le S_lt).trans hcard).trans_lt hθ_lt_μ
          obtain ⟨e_νμ, he_inj, _⟩ := regInterval_embed hθ hν_lt.le
          have hν_card : #(RegInterval θ ν) ≤ θ := (Cardinal.mk_le_of_injective he_inj).trans hcard
          choose f_emb hf_emb using fun x : S_lt ↦
            exists_regInterval_of_isRegular hθ (ha_reg x.val) (ha_gt x.val)
              (le_ciSup (f := fun z : S_lt ↦ a z.val) Cardinal.bddAbove_of_small x)
          have hf_inj : Function.Injective f_emb := fun x y hxy ↦
            Subtype.ext (cardIdx_regInterval_injective ((hf_emb x).symm.trans
              ((congrArg (fun z : RegInterval θ ν ↦ cardIdx z.val) hxy).trans (hf_emb y))))
          have hlam_sub : lam ∈ pcfSet (fun x : S_lt ↦ a x.val) := by
            rw [← pcfSetOn_univ, pcfSetOn_subtype_eq ha_pos S_lt Set.univ, Subtype.coe_image_univ]
            exact mem_pcfSetOn_iff.mpr ⟨U, hLt, hU⟩
          have hlam_ν : lam ∈ pcfSet (fun z : RegInterval θ ν ↦ cardIdx z.val) := by
            have heq : (fun x : S_lt ↦ a x.val) =
                (fun z : RegInterval θ ν ↦ cardIdx z.val) ∘ f_emb :=
              funext fun x ↦ (hf_emb x).symm
            rw [heq] at hlam_sub
            exact pcfSet_map_injective (fun z ↦ z.property.1.2.1.pos) hf_inj hlam_sub
          exact (ih ν hν_lt hν_card hlam_ν).trans (Order.succ_le_succ hν_lt.le)

/-- Under `Cardinal.ShelahStrongHypothesis`, for every infinite `θ` and every `μ` with
`#(RegInterval θ μ) ≤ θ`, the product of all regular cardinals in `(θ, μ]` has cofinality
`≤ Order.succ μ`. -/
theorem cof_pi_regInterval_le_succ_of_ssh
    (hssh : Cardinal.ShelahStrongHypothesis.{u})
    {θ μ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) (hcard : #(RegInterval θ μ) ≤ θ) :
    Order.cof (∀ x : RegInterval θ μ, (cardIdx x.val).ord.ToType) ≤ Order.succ μ := by
  by_cases hne : Nonempty (RegInterval θ μ)
  · have hprog : IsProgressiveRegularFamily (fun x : RegInterval θ μ ↦ cardIdx x.val) :=
      isProgressiveRegularFamily_iff.mpr fun x ↦ ⟨x.property.1.2.1, hcard.trans_lt x.property.2⟩
    obtain ⟨m, hm⟩ := exists_isGreatest_pcfSet_of_isProgressiveRegularFamily hprog
    rw [cof_pi_eq_max_pcfSet_of_isProgressiveRegularFamily hprog hm]
    exact le_succ_of_mem_pcfSet_regInterval_of_ssh hssh hθ hcard hm.1
  · have : IsEmpty (RegInterval θ μ) := not_nonempty_iff.mp hne
    have : Unique (∀ x : RegInterval θ μ, (cardIdx x.val).ord.ToType) :=
      ⟨⟨fun x ↦ False.elim (IsEmpty.false x)⟩, fun _ ↦ funext fun x ↦ False.elim (IsEmpty.false x)⟩
    have hcof : Order.cof (∀ x : RegInterval θ μ, (cardIdx x.val).ord.ToType) ≤ 1 := by
      refine (Order.cof_le (s := Set.univ) fun f ↦ ⟨f, Set.mem_univ f, le_rfl⟩).trans ?_
      rw [Cardinal.mk_univ, Cardinal.mk_eq_one]
    exact hcof.trans (Cardinal.one_le_iff_ne_zero.mpr (Order.lt_succ_of_le zero_le).ne')

end RegularIntervalSshBound

/-! ### Section 2: Non-fixed-point SSH covering discharge (`τ < ℵ_τ`) -/

section NonFixedPointDischarge

private lemma exists_aleph_eq_of_aleph0_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ∃ α : Ordinal.{u}, Cardinal.aleph α = κ := by
  have hmem : κ ∈ Set.range Cardinal.aleph := by
    rw [Cardinal.range_aleph]
    exact hκ
  exact hmem

private lemma regInterval_card_le_of_aleph_eq {α : Ordinal.{u}} {θ : Cardinal.{u}}
    (hθ : ℵ₀ ≤ θ) (hα : α.card ≤ θ) :
    #(RegInterval θ (Cardinal.aleph α)) ≤ θ := by
  let enc : RegInterval θ (Cardinal.aleph α) → Option α.ToType := fun x ↦
    let β := Classical.choose (exists_aleph_eq_of_aleph0_le x.property.1.2.1.aleph0_le)
    if h : β < α then some (Ordinal.ToType.mk ⟨β, h⟩) else none
  have henc_inj : Function.Injective enc := by
    intro x y hxy
    have hx_eq : Cardinal.aleph (Classical.choose
        (exists_aleph_eq_of_aleph0_le x.property.1.2.1.aleph0_le)) = cardIdx x.val :=
      Classical.choose_spec (exists_aleph_eq_of_aleph0_le x.property.1.2.1.aleph0_le)
    have hy_eq : Cardinal.aleph (Classical.choose
        (exists_aleph_eq_of_aleph0_le y.property.1.2.1.aleph0_le)) = cardIdx y.val :=
      Classical.choose_spec (exists_aleph_eq_of_aleph0_le y.property.1.2.1.aleph0_le)
    have hx_le : Classical.choose (exists_aleph_eq_of_aleph0_le x.property.1.2.1.aleph0_le) ≤ α :=
      Cardinal.aleph_le_aleph.mp (hx_eq.trans_le (cardIdx_regInterval_le x))
    have hy_le : Classical.choose (exists_aleph_eq_of_aleph0_le y.property.1.2.1.aleph0_le) ≤ α :=
      Cardinal.aleph_le_aleph.mp (hy_eq.trans_le (cardIdx_regInterval_le y))
    dsimp only [enc] at hxy
    by_cases hxlt : Classical.choose (exists_aleph_eq_of_aleph0_le x.property.1.2.1.aleph0_le) < α
    · by_cases hylt : Classical.choose (exists_aleph_eq_of_aleph0_le y.property.1.2.1.aleph0_le) < α
      · simp only [hxlt, hylt, ↓reduceDIte, Option.some.injEq] at hxy
        have hβ : Classical.choose (exists_aleph_eq_of_aleph0_le x.property.1.2.1.aleph0_le) =
            Classical.choose (exists_aleph_eq_of_aleph0_le y.property.1.2.1.aleph0_le) :=
          congrArg (fun z : Set.Iio α ↦ z.val) (Ordinal.ToType.mk.injective hxy)
        exact cardIdx_regInterval_injective
          (hx_eq.symm.trans ((congrArg Cardinal.aleph hβ).trans hy_eq))
      · simp only [hxlt, hylt, ↓reduceDIte] at hxy
        exact False.elim (Option.some_ne_none _ hxy)
    · by_cases hylt : Classical.choose (exists_aleph_eq_of_aleph0_le y.property.1.2.1.aleph0_le) < α
      · simp only [hxlt, hylt, ↓reduceDIte] at hxy
        exact False.elim (Option.some_ne_none _ hxy.symm)
      · have hxα : Classical.choose (exists_aleph_eq_of_aleph0_le x.property.1.2.1.aleph0_le) = α :=
          le_antisymm hx_le (le_of_not_gt hxlt)
        have hyα : Classical.choose (exists_aleph_eq_of_aleph0_le y.property.1.2.1.aleph0_le) = α :=
          le_antisymm hy_le (le_of_not_gt hylt)
        exact cardIdx_regInterval_injective
          (hx_eq.symm.trans ((congrArg Cardinal.aleph (hxα.trans hyα.symm)).trans hy_eq))
  calc #(RegInterval θ (Cardinal.aleph α))
      ≤ #(Option α.ToType) := Cardinal.mk_le_of_injective henc_inj
    _ = #α.ToType + 1 := by rw [Cardinal.mk_option, add_comm]
    _ = α.card + 1 := by rw [Cardinal.mk_toType]
    _ ≤ θ + 1 := add_le_add hα le_rfl
    _ = θ := Cardinal.add_eq_left hθ (Cardinal.one_le_aleph0.trans hθ)

/-- **Inductive covering step for every non-fixed-point cardinal `τ < ℵ_τ` under `SSH`**:
if `τ` is an uncountable cardinal of countable cofinality with `τ < Cardinal.aleph τ.ord` and
every `μ < τ` satisfies `Order.cof (CountableSubsetPoset μ.ord.ToType) ≤ Order.succ μ`, then
`Order.cof (CountableSubsetPoset τ.ord.ToType) ≤ Order.succ τ`. -/
theorem cof_countableSubsetPoset_le_succ_of_ssh_of_lt_aleph_step
    (hssh : Cardinal.ShelahStrongHypothesis.{u})
    {τ : Cardinal.{u}} (hτ_gt : ℵ₀ < τ) (hτ_cof : τ.ord.cof = ℵ₀)
    (hτ_nfp : τ < Cardinal.aleph τ.ord)
    (hih : ∀ μ < τ,
      Order.cof (PaperLib.Order.CountableSubsetPoset μ.ord.ToType) ≤ Order.succ μ) :
    Order.cof (PaperLib.Order.CountableSubsetPoset τ.ord.ToType) ≤ Order.succ τ := by
  classical
  obtain ⟨α, hα⟩ := exists_aleph_eq_of_aleph0_le hτ_gt.le
  have hα_lt : α < τ.ord := Cardinal.aleph_lt_aleph.mp (hα.trans_lt hτ_nfp)
  have hα_card_lt : α.card < τ := Cardinal.lt_ord.mp hα_lt
  let θ : Cardinal.{u} := max ℵ₀ α.card
  have hθ_inf : ℵ₀ ≤ θ := le_max_left _ _
  have hθ_lt_τ : θ < τ := max_lt hτ_gt hα_card_lt
  have hR_card : #(RegInterval θ τ) ≤ θ :=
    hα ▸ regInterval_card_le_of_aleph_eq hθ_inf (le_max_right _ _)
  have hcof_pi : Order.cof (∀ x : RegInterval θ τ, (cardIdx x.val).ord.ToType) ≤ Order.succ τ :=
    cof_pi_regInterval_le_succ_of_ssh hssh hθ_inf hR_card
  obtain ⟨𝒢, h𝒢_cof, h𝒢_card⟩ := Order.exists_cof_eq
    (∀ x : RegInterval θ τ, (cardIdx x.val).ord.ToType)
  have h𝒢_le : #𝒢 ≤ Order.succ τ := h𝒢_card.trans_le hcof_pi
  have hτ_lim : Order.IsSuccLimit τ := by
    have hsing : τ.IsSingular := ⟨hτ_gt.le, (hτ_cof.trans_lt hτ_gt).ne⟩
    exact hsing.isSuccLimit
  have hθ_succ_lt : Order.succ θ < τ := hτ_lim.succ_lt hθ_lt_τ
  obtain ⟨b, _, hb_card⟩ := exists_idx_of_card_lt hθ_succ_lt
  have hτ_ne : Nonempty τ.ord.ToType := nonempty_toType (Cardinal.aleph0_pos.trans hτ_gt)
  obtain ⟨z₀⟩ := hτ_ne
  let liftF : (∀ x : RegInterval θ τ, (cardIdx x.val).ord.ToType) →
      (τ.ord.ToType → τ.ord.ToType) := fun g x ↦
    if hx : IsRegIdx x ∧ θ < cardIdx x then
      let y : RegInterval θ τ :=
        Classical.choose (exists_regInterval_of_isRegular hθ_inf hx.1.2.1 hx.2 (cardIdx_lt x).le)
      have hy_eq : cardIdx y.val = cardIdx x :=
        Classical.choose_spec
          (exists_regInterval_of_isRegular hθ_inf hx.1.2.1 hx.2 (cardIdx_lt x).le)
      have hord_lt : (Ordinal.ToType.toOrd (g y)).val <
          Ordinal.typein (· < · : τ.ord.ToType → τ.ord.ToType → Prop) x := by
        rw [← hx.1.1, ← hy_eq]
        exact (Ordinal.ToType.toOrd (g y)).property
      Classical.choose (Ordinal.typein_surj (· < · : τ.ord.ToType → τ.ord.ToType → Prop)
        (hord_lt.trans (Ordinal.typein_lt_type _ x)))
    else if hlt : ∃ u < x, True then Classical.choose hlt else z₀
  have hlift_typein : ∀ g x (hx : IsRegIdx x ∧ θ < cardIdx x),
      Ordinal.typein (· < · : τ.ord.ToType → τ.ord.ToType → Prop) (liftF g x) =
        (Ordinal.ToType.toOrd (g (Classical.choose
          (exists_regInterval_of_isRegular hθ_inf hx.1.2.1 hx.2 (cardIdx_lt x).le)))).val := by
    intro g x hx
    dsimp only [liftF]
    rw [dite_eq_left_of_eq_true (eq_true hx)]
    exact Classical.choose_spec (Ordinal.typein_surj (· < · : τ.ord.ToType → τ.ord.ToType → Prop)
      (((Ordinal.ToType.toOrd (g (Classical.choose
          (exists_regInterval_of_isRegular hθ_inf hx.1.2.1 hx.2
              (cardIdx_lt x).le)))).property.trans_eq
        (by rw [Classical.choose_spec
          (exists_regInterval_of_isRegular hθ_inf hx.1.2.1 hx.2 (cardIdx_lt x).le), hx.1.1])).trans
        (Ordinal.typein_lt_type _ x)))
  have hlift_reg : ∀ g x, IsRegIdx x → liftF g x < x := fun g x hx ↦ by
    by_cases hθx : θ < cardIdx x
    · have hcond : IsRegIdx x ∧ θ < cardIdx x := ⟨hx, hθx⟩
      rw [← Ordinal.typein_lt_typein (· < · : τ.ord.ToType → τ.ord.ToType → Prop)]
      rw [hlift_typein g x hcond]
      have hy_eq : cardIdx (Classical.choose
          (exists_regInterval_of_isRegular hθ_inf hx.2.1 hθx (cardIdx_lt x).le)).val = cardIdx x :=
        Classical.choose_spec
          (exists_regInterval_of_isRegular hθ_inf hx.2.1 hθx (cardIdx_lt x).le)
      exact (Ordinal.ToType.toOrd _).property.trans_eq (by rw [hy_eq, hx.1])
    · have hcond : ¬ (IsRegIdx x ∧ θ < cardIdx x) := fun h ↦ hθx h.2
      dsimp only [liftF]
      rw [dite_eq_right_of_eq_false (eq_false hcond)]
      have hne : ∃ u < x, True := by
        have hIio : Nonempty (Set.Iio x) := Cardinal.mk_ne_zero_iff.mp hx.2.1.pos.ne'
        obtain ⟨⟨u, hu⟩⟩ := hIio
        exact ⟨u, hu, trivial⟩
      rw [dite_eq_left_of_eq_true (eq_true hne)]
      exact (Classical.choose_spec hne).1
  have hregdom : HasRegDomFamilyOn τ Set.univ (Order.succ τ) := by
    refine ⟨liftF '' 𝒢, Cardinal.mk_image_le.trans h𝒢_le, ?_, ?_⟩
    · rintro _ ⟨g, _, rfl⟩ x hx; exact hlift_reg g x hx
    · intro S h _ _ hreg
      let h' : ∀ y : RegInterval θ τ, (cardIdx y.val).ord.ToType := fun y ↦
        if hy : cardIdx y.val < τ then
          let x := Classical.choose (exists_idx_of_card_lt hy)
          if hxS : x ∈ S ∧ IsRegIdx x then
            let hx_spec := Classical.choose_spec (exists_idx_of_card_lt hy)
            have hlt : Ordinal.typein (· < · : τ.ord.ToType → τ.ord.ToType → Prop) (h x) <
                (cardIdx y.val).ord := by
              rw [← hx_spec.2, hxS.2.1]
              exact (Ordinal.typein_lt_typein _).mpr (hreg x hxS.1 hxS.2)
            Ordinal.ToType.mk ⟨Ordinal.typein (· < · : τ.ord.ToType → τ.ord.ToType → Prop) (h x),
              hlt⟩
          else @Classical.arbitrary _ (nonempty_toType y.property.1.2.1.pos)
        else @Classical.arbitrary _ (nonempty_toType y.property.1.2.1.pos)
      have hsucc' : ∀ y : RegInterval θ τ, ∃ u : (cardIdx y.val).ord.ToType, h' y < u := fun y ↦ by
        have : NoMaxOrder (cardIdx y.val).ord.ToType :=
            Cardinal.noMaxOrder y.property.1.2.1.aleph0_le
        exact exists_gt (h' y)
      choose h'' hh'' using hsucc'
      obtain ⟨g, hg𝒢, hle_g⟩ := h𝒢_cof h''
      refine ⟨liftF g, ⟨g, hg𝒢, rfl⟩, b, fun x hxS hbx hxreg ↦ ?_⟩
      have hθx : θ < cardIdx x :=
        (Order.lt_succ θ).trans_le (hb_card ▸ cardIdx_mono hbx)
      have hcond : IsRegIdx x ∧ θ < cardIdx x := ⟨hxreg, hθx⟩
      let y : RegInterval θ τ :=
        Classical.choose (exists_regInterval_of_isRegular hθ_inf hxreg.2.1 hθx (cardIdx_lt x).le)
      have hy_eq : cardIdx y.val = cardIdx x :=
        Classical.choose_spec
          (exists_regInterval_of_isRegular hθ_inf hxreg.2.1 hθx (cardIdx_lt x).le)
      have hy_lt_τ : cardIdx y.val < τ := hy_eq ▸ cardIdx_lt x
      have hx_eq : Classical.choose (exists_idx_of_card_lt hy_lt_τ) = x := by
        have hsp := Classical.choose_spec (exists_idx_of_card_lt hy_lt_τ)
        exact (Ordinal.typein_inj _).mp (hsp.1.trans (hy_eq ▸ hxreg.1))
      have hlt_ord : Ordinal.typein (· < · : τ.ord.ToType → τ.ord.ToType → Prop) (h x) <
          (Ordinal.ToType.toOrd (g y)).val := by
        have h1 : h' y < g y := (hh'' y).trans_le (hle_g y)
        have h1_ord : (Ordinal.ToType.toOrd (h' y)).val < (Ordinal.ToType.toOrd (g y)).val :=
          Ordinal.ToType.mk.symm.strictMono h1
        have hh'_eq : (Ordinal.ToType.toOrd (h' y)).val =
            Ordinal.typein (· < · : τ.ord.ToType → τ.ord.ToType → Prop) (h x) := by
          dsimp only [h']
          rw [dite_eq_left_of_eq_true (eq_true hy_lt_τ)]
          have hcond2 : Classical.choose (exists_idx_of_card_lt hy_lt_τ) ∈ S ∧
              IsRegIdx (Classical.choose (exists_idx_of_card_lt hy_lt_τ)) := by
            rw [hx_eq]; exact ⟨hxS, hxreg⟩
          rw [dite_eq_left_of_eq_true (eq_true hcond2),
            show Ordinal.ToType.toOrd (Ordinal.ToType.mk _) = _ from
              Ordinal.ToType.mk.symm_apply_apply _]
          simp only [hx_eq]
        rwa [hh'_eq] at h1_ord
      rw [← Ordinal.typein_lt_typein (· < · : τ.ord.ToType → τ.ord.ToType → Prop)]
      rw [hlift_typein g x hcond]
      exact hlt_ord
  exact cof_countableSubsetPoset_le_succ_of_hasRegDomFamilyOn hτ_gt hτ_cof hih hregdom

/-- **Unconditional SSH covering discharge below the first `ℵ`-fixed point**:
under `Cardinal.ShelahStrongHypothesis`, every cardinal `τ` with `∀ ν ≤ τ, ν < Cardinal.aleph ν.ord`
satisfies `Order.cof (CountableSubsetPoset τ.ord.ToType) ≤ Order.succ τ`. -/
theorem cof_countableSubsetPoset_le_succ_of_ssh_of_forall_lt_aleph
    (hssh : Cardinal.ShelahStrongHypothesis.{u})
    {τ : Cardinal.{u}} (hτ : ∀ ν ≤ τ, ν < Cardinal.aleph ν.ord) :
    Order.cof (PaperLib.Order.CountableSubsetPoset τ.ord.ToType) ≤ Order.succ τ := by
  induction τ using WellFoundedLT.induction with
  | ind τ ih =>
    by_cases hle : τ ≤ ℵ₀
    · have : Countable τ.ord.ToType :=
        Cardinal.mk_le_aleph0_iff.mp ((mk_ord_toType τ).trans_le hle)
      have hcof : Order.cof (PaperLib.Order.CountableSubsetPoset τ.ord.ToType) ≤ 1 := by
        refine (Order.cof_le (s := {⟨Set.univ, Set.countable_univ⟩}) fun A ↦
          ⟨⟨Set.univ, Set.countable_univ⟩, Set.mem_singleton _, fun _ _ ↦ Set.mem_univ _⟩).trans ?_
        exact (Cardinal.mk_singleton _).le
      exact hcof.trans (Cardinal.one_le_iff_ne_zero.mpr (Order.lt_succ_of_le zero_le).ne')
    · have hτ_gt : ℵ₀ < τ := lt_of_not_ge hle
      by_cases hsucc : ∃ ν, τ = Order.succ ν
      · obtain ⟨ν, rfl⟩ := hsucc
        have hν_le : Order.cof (PaperLib.Order.CountableSubsetPoset ν.ord.ToType) ≤ Order.succ ν :=
          ih ν (Order.lt_succ ν) (fun ρ hρ ↦ hτ ρ (hρ.trans (Order.le_succ ν)))
        have hν_ge : ℵ₀ ≤ ν := Order.le_of_lt_succ (by
          by_contra! hlt
          exact hτ_gt.not_ge hlt)
        rw [Cardinal.cof_countableSubsetPoset_succ_of_le hν_ge hν_le]
        exact Order.le_succ (Order.succ ν)
      · by_cases hcof : ℵ₀ < τ.ord.cof
        · rw [Cardinal.cof_countableSubsetPoset_eq_of_aleph0_lt_cof_ord hcof
            (fun μ hμ ↦ ih μ hμ (fun ρ hρ ↦ hτ ρ (hρ.trans hμ.le)))]
          exact Order.le_succ τ
        · have hτ_cof : τ.ord.cof = ℵ₀ := le_antisymm (not_lt.mp hcof) (by
            rw [← Ordinal.cof_toType]
            have : Nonempty τ.ord.ToType := nonempty_toType (Cardinal.aleph0_pos.trans hτ_gt)
            have : NoMaxOrder τ.ord.ToType := Cardinal.noMaxOrder hτ_gt.le
            exact Order.aleph0_le_cof)
          exact cof_countableSubsetPoset_le_succ_of_ssh_of_lt_aleph_step hssh hτ_gt hτ_cof
            (hτ τ le_rfl) (fun μ hμ ↦ ih μ hμ (fun ρ hρ ↦ hτ ρ (hρ.trans hμ.le)))

end NonFixedPointDischarge

end PaperLib.SetTheory.Pcf
