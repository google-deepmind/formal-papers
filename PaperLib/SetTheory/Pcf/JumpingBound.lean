/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Pcf.CharacteristicFunctions

import PaperLib.SetTheory.Cardinal.ClubFilter
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Progressive PCF Jumping Bound (Lemmas 26–27)

Under standard Lean axioms, this module builds on `PaperLib.SetTheory.Pcf.CharacteristicFunctions`
and `PaperLib.SetTheory.Pcf.ProgressiveTransitivity` to prove Shelah's `#ι⁺`-jumping bound
(following S. Shelah, *Cardinal Arithmetic*, Chapters II and VIII, and S. Jackson's PCF lecture
notes, Lemmas 26–27):

Using `isPcfGenerator_clubMinSup_eq` along a coupled `δ = #ι⁺⁺`-chain simultaneously on `a` and
all initial segments `c_ξ := lamSeq ↾ Set.Iio ξ` (`ξ < #ι⁺`), we obtain finite `fStar`
decompositions on each `c_ξ` and prove that there is no sequence
`lamSeq : (Order.succ #ι).ord.ToType → Cardinal.{u}` in `pcfSet a` satisfying
`∀ ξ, ∀ μ ∈ pcfSet (lamSeq ↾ Set.Iio ξ), μ < lamSeq ξ`
(`not_exists_strictly_jumping_pcf_seq`).

## References

* S. Shelah, *Cardinal Arithmetic* (1994), Oxford Logic Guides 29, Oxford University Press,
  Chapter II and Chapter VIII.
* S. Jackson, *Notes on pcf Theory* (unpublished lecture notes), Lemmas 26–27.
-/

public section

open Cardinal Function Order Ordinal Set
open SetTheory.WadgeMeasurablePcfGen

universe u

namespace PaperLib.SetTheory.Pcf
section JumpingBound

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

private noncomputable def wfSup {α : Type u} [LinearOrder α] [WellFoundedLT α]
    [Nonempty α] (S : Set α) : α := by
  classical
  exact if h : BddAbove S then Classical.choose (exists_isLUB_of_bddAbove h)
    else Classical.arbitrary α

private lemma isLUB_wfSup {α : Type u} [LinearOrder α] [WellFoundedLT α]
    [Nonempty α] {S : Set α} (hbdd : BddAbove S) : IsLUB S (wfSup S) := by
  classical
  simp only [wfSup, hbdd, ↓reduceDIte]
  exact Classical.choose_spec (exists_isLUB_of_bddAbove hbdd)

private lemma exists_succ_in_toType {κ : Cardinal.{u}} (hκ : κ.IsRegular) (x : κ.ord.ToType) :
    ∃ y : κ.ord.ToType, x < y ∧ ∀ z : κ.ord.ToType, z < y → z ≤ x := by
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hκ.aleph0_le
  obtain ⟨y, hxy, hy_min⟩ := wellFounded_lt.has_min (Set.Ioi x) (exists_gt x)
  exact ⟨y, hxy, fun z hzy ↦ le_of_not_gt fun hxz ↦ hy_min z hxz hzy⟩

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
      refine ⟨isProper_ultrafilterDualIdeal _, hU.isRegular, ?_⟩
      obtain ⟨_, _, f, hf_inc, hf_cof⟩ := hasUltrafilterTrueCofinality_iff.mp hU
      let f' : μ.ord.ToType → ∀ i, (a i).ord.ToType := fun α i ↦
        if hi : i ∈ S then f α ⟨i, hi⟩ else Classical.arbitrary (a i).ord.ToType
      refine ⟨f', fun α β hαβ ↦ ?_, fun g ↦ ?_⟩
      · rw [Order.Ideal.idealLt_iff, mem_ultrafilterDualIdeal_iff]
        have h1 := mem_ultrafilterDualIdeal_iff.mp (Order.Ideal.idealLt_iff.mp (hf_inc hαβ))
        refine U.sets_of_superset h1 fun i hi ↦ ?_
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hi ⊢
        simp only [f', i.property, ↓reduceDIte]
        exact hi
      · obtain ⟨α, hα⟩ := hf_cof (fun i : S ↦ g i.val)
        refine ⟨α, ?_⟩
        rw [Order.Ideal.idealLt_iff, mem_ultrafilterDualIdeal_iff]
        have h1 := mem_ultrafilterDualIdeal_iff.mp (Order.Ideal.idealLt_iff.mp hα)
        refine U.sets_of_superset h1 fun i hi ↦ ?_
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hi ⊢
        simp only [f', i.property, ↓reduceDIte]
        exact hi
  · intro hμ
    obtain ⟨U, hTU, hU⟩ := mem_pcfSetOn_iff.mp hμ
    have hSU : S ∈ U := U.sets_of_superset hTU (by rintro _ ⟨x, _, rfl⟩; exact x.property)
    rw [mem_pcfSetOn_iff]
    let U₂ : Ultrafilter S := Ultrafilter.ofComplNotMemIff
      { sets := {R : Set S | Subtype.val '' R ∈ U}
        univ_sets := by
          change Subtype.val '' (Set.univ : Set S) ∈ U
          rwa [Subtype.coe_image_univ]
        sets_of_superset := fun hR₁ hsub ↦ U.sets_of_superset hR₁ (Set.image_mono hsub)
        inter_sets := fun hR₁ hR₂ ↦ by
          change Subtype.val '' (_ ∩ _) ∈ U
          rw [Set.image_inter Subtype.val_injective]
          exact U.inter_sets hR₁ hR₂ }
      (fun R ↦ by
        change Subtype.val '' Rᶜ ∉ U ↔ Subtype.val '' R ∈ U
        have hcompl : Subtype.val '' Rᶜ = S \ Subtype.val '' R := by
          ext x
          simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_sdiff, Subtype.exists]
          exact ⟨fun ⟨y, hy, hny, hxy⟩ ↦ hxy ▸ ⟨hy, fun ⟨z, hz, hzr, hzy⟩ ↦
              hny (by subst hzy; exact hzr)⟩,
            fun ⟨hx, hnx⟩ ↦ ⟨x, hx, fun h ↦ hnx ⟨x, hx, h, rfl⟩, rfl⟩⟩
        rw [hcompl, Set.sdiff_eq]
        refine ⟨fun h ↦ by_contra fun hnot ↦
            h (U.inter_sets hSU (Ultrafilter.compl_mem_iff_notMem.mpr hnot)),
          fun hR hI ↦ Ultrafilter.compl_mem_iff_notMem.mp
            (U.sets_of_superset hI Set.inter_subset_right) hR⟩)
    refine ⟨U₂, hTU, ?_⟩
    rw [hasUltrafilterTrueCofinality_iff]
    refine ⟨isProper_ultrafilterDualIdeal _, hU.isRegular, ?_⟩
    obtain ⟨_, _, f, hf_inc, hf_cof⟩ := hasUltrafilterTrueCofinality_iff.mp hU
    refine ⟨fun α i ↦ f α i.val, fun α β hαβ ↦ ?_, fun g ↦ ?_⟩
    · rw [Order.Ideal.idealLt_iff, mem_ultrafilterDualIdeal_iff]
      change Subtype.val '' {i : S | ¬ f α i.val < f β i.val}ᶜ ∈ U
      have h1 := mem_ultrafilterDualIdeal_iff.mp (Order.Ideal.idealLt_iff.mp (hf_inc hαβ))
      refine U.sets_of_superset (U.inter_sets hSU h1) fun x ⟨hxS, hlt⟩ ↦ ⟨⟨x, hxS⟩, ?_, rfl⟩
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hlt ⊢
      exact hlt
    · let g' : ∀ i : ι, (a i).ord.ToType := fun i ↦
        if hi : i ∈ S then g ⟨i, hi⟩ else Classical.arbitrary (a i).ord.ToType
      obtain ⟨α, hα⟩ := hf_cof g'
      refine ⟨α, ?_⟩
      rw [Order.Ideal.idealLt_iff, mem_ultrafilterDualIdeal_iff]
      change Subtype.val '' {i : S | ¬ g i < f α i.val}ᶜ ∈ U
      have h1 := mem_ultrafilterDualIdeal_iff.mp (Order.Ideal.idealLt_iff.mp hα)
      refine U.sets_of_superset (U.inter_sets hSU h1) fun x ⟨hxS, hlt⟩ ↦ ⟨⟨x, hxS⟩, ?_, rfl⟩
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hlt ⊢
      simpa only [g', hxS, ↓reduceDIte] using hlt

private lemma pcfSet_map_injective {α β : Type u} {f : β → Cardinal.{u}}
    (hf_pos : ∀ y, 0 < f y) {e : α → β} (he : Function.Injective e) :
    pcfSet (f ∘ e) ⊆ pcfSet f := by
  classical
  have : ∀ y, Nonempty (f y).ord.ToType := fun y ↦ nonempty_toType (hf_pos y)
  intro μ hμ
  obtain ⟨U, hU⟩ := mem_pcfSet_iff.mp hμ
  obtain ⟨_, hμ_reg, g, hg_inc, hg_cof⟩ := hasUltrafilterTrueCofinality_iff.mp hU
  let liftVal : ∀ {y₁ y₂ : β}, y₁ = y₂ → (f y₁).ord.ToType → (f y₂).ord.ToType :=
    fun h v ↦ h ▸ v
  let g' : μ.ord.ToType → ∀ y : β, (f y).ord.ToType := fun γ y ↦
    if h : ∃ x : α, e x = y then liftVal (Classical.choose_spec h) (g γ (Classical.choose h))
    else Classical.arbitrary _
  have hg'_eq : ∀ γ x, g' γ (e x) = g γ x := fun γ x ↦ by
    have hex : ∃ x' : α, e x' = e x := ⟨x, rfl⟩
    simp only [g', hex, ↓reduceDIte]
    have haux : ∀ (x' : α) (hx' : e x' = e x), liftVal hx' (g γ x') = g γ x := fun x' hx' ↦ by
      have hxx : x' = x := he hx'
      subst hxx
      rfl
    exact haux (Classical.choose hex) (Classical.choose_spec hex)
  rw [mem_pcfSet_iff]
  refine ⟨U.map e, hasUltrafilterTrueCofinality_iff.mpr
    ⟨isProper_ultrafilterDualIdeal _, hμ_reg, g', fun γ₁ γ₂ hγ ↦ ?_, fun h ↦ ?_⟩⟩
  · rw [Order.Ideal.idealLt_iff, mem_ultrafilterDualIdeal_iff]
    have h1 := mem_ultrafilterDualIdeal_iff.mp (Order.Ideal.idealLt_iff.mp (hg_inc hγ))
    refine U.sets_of_superset h1 fun x hx ↦ ?_
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hx ⊢
    rw [hg'_eq γ₁ x, hg'_eq γ₂ x]
    exact hx
  · obtain ⟨γ, hγ⟩ := hg_cof (fun x : α ↦ h (e x))
    refine ⟨γ, ?_⟩
    rw [Order.Ideal.idealLt_iff, mem_ultrafilterDualIdeal_iff]
    have h1 := mem_ultrafilterDualIdeal_iff.mp (Order.Ideal.idealLt_iff.mp hγ)
    refine U.sets_of_superset h1 fun x hx ↦ ?_
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hx ⊢
    rw [hg'_eq γ x]
    exact hx

private lemma card_lt_of_forall_lt_a {ι : Type u} {a : ι → Cardinal.{u}}
    (ha_reg : ∀ i, (a i).IsRegular) {δ : Cardinal.{u}} (hδ : ∀ i, δ < a i)
    {μ : Cardinal.{u}} (hμ : μ ∈ pcfSet a) : δ < μ := by
  by_contra! hle
  obtain ⟨U, hU⟩ := mem_pcfSet_iff.mp hμ
  obtain ⟨hJ, _, f, _, hf_cof⟩ := hasUltrafilterTrueCofinality_iff.mp hU
  have hbd : ∀ i, ∃ u : (a i).ord.ToType, ∀ x : μ.ord.ToType, f x i < u := fun i ↦
    exists_gt_of_card_lt (ha_reg i) (fun x ↦ f x i)
      ((mk_ord_toType μ).trans_lt (hle.trans_lt (hδ i)))
  choose g hg using hbd
  obtain ⟨x, hx⟩ := hf_cof g
  exact (hx.trans ((ultrafilterDualIdeal U).idealLt_of_lt fun i ↦ hg i x)).irrefl hJ g

/-- Core jumping bound when `∀ i, Order.succ (Order.succ #ι) < a i` (Lemmas 26–27). -/
private lemma not_exists_strictly_jumping_pcf_seq_of_two_succ_lt {ι : Type u}
    {a : ι → Cardinal.{u}} (ha : IsProgressiveRegularFamily a) (hinf : ℵ₀ ≤ #ι)
    (hδ_lt_a : ∀ i, Order.succ (Order.succ #ι) < a i)
    (lamSeq : (Order.succ #ι).ord.ToType → Cardinal.{u})
    (hmem : ∀ ξ, lamSeq ξ ∈ pcfSet a)
    (hjump : ∀ ξ, ∀ μ ∈ pcfSet (fun ζ : Set.Iio ξ ↦ lamSeq ζ.val), μ < lamSeq ξ) : False := by
  classical
  let θ : Cardinal.{u} := Order.succ #ι
  let δ : Cardinal.{u} := Order.succ θ
  have hθ_reg : θ.IsRegular := Cardinal.isRegular_succ hinf
  have hδ_reg : δ.IsRegular := Cardinal.isRegular_succ hθ_reg.aleph0_le
  have hδ_unc : ℵ₀ < δ := (hinf.trans (Order.le_succ #ι)).trans_lt (Order.lt_succ θ)
  have hι_lt_δ : #ι < δ := (Order.lt_succ #ι).trans (Order.lt_succ θ)
  have hθ_lt_δ : θ < δ := Order.lt_succ θ
  have : Nonempty δ.ord.ToType := nonempty_toType hδ_reg.pos
  have : ∀ i, Nonempty (a i).ord.ToType := fun i ↦ nonempty_toType (ha.pos i)
  have hι_ne : Nonempty ι := Cardinal.mk_ne_zero_iff.mp (Cardinal.aleph0_pos.trans_le hinf).ne'
  have hδ_lt_pcf : ∀ ρ ∈ pcfSet a, δ < ρ := fun _ hρ ↦
    card_lt_of_forall_lt_a ha.isRegular hδ_lt_a hρ
  -- Universe-safe encoding of `pcfSet a` inside `PcfIdx := Option m.ord.ToType : Type u`.
  obtain ⟨m, hm_mem, hm_max⟩ := exists_isGreatest_pcfSet_of_isProgressiveRegularFamily ha
  let PcfIdx : Type u := Option m.ord.ToType
  let enc : ∀ ρ : Cardinal.{u}, ρ ∈ pcfSet a → PcfIdx := fun ρ hρ ↦
    if h : ρ < m then some (Ordinal.ToType.mk ⟨ρ.ord, Cardinal.ord_lt_ord.mpr h⟩) else none
  let dec : PcfIdx → Cardinal.{u} := fun p ↦
    match p with
    | some x => (Ordinal.ToType.toOrd x).val.card
    | none => m
  have hdec_enc : ∀ ρ (hρ : ρ ∈ pcfSet a), dec (enc ρ hρ) = ρ := fun ρ hρ ↦ by
    dsimp only [enc, dec]
    split_ifs with hlt
    · simp only [OrderIso.symm_apply_apply, Cardinal.card_ord]
    · exact ((hm_max hρ).eq_or_lt.resolve_right hlt).symm
  -- Step 1: Fix generators, scales, and `fStarGen` bounds for all `ρ ∈ pcfSet a`.
  have hgen_a : ∀ ρ (hρ : ρ ∈ pcfSet a),
      ∃ (B : Set ι) (f : ρ.ord.ToType → ∀ i, (a i).ord.ToType) (g : ∀ i, (a i).ord.ToType),
        IsPcfGenerator a ρ B ∧
        IsScaleOn a (pcfLtIdeal a ρ) B ρ f ∧
        ∀ α : ρ.ord.ToType, (pcfLeIdeal a ρ).IdealLt (fStarGen δ f α) g := fun ρ hρ ↦ by
    obtain ⟨B, hB⟩ := exists_isPcfGenerator_of_isProgressiveRegularFamily ha hρ
    rcases exists_isScaleOn_of_mem_pcfLeIdeal_of_isProgressiveRegularFamily ha hρ
      hB.mem_pcfLeIdeal with hlt | ⟨f, hf⟩
    · exact False.elim (not_mem_pcfLtIdeal_of_isPcfGenerator ha hρ hB hlt)
    · obtain ⟨g, hg⟩ := pcfLeIdeal_bounded_of_isProgressiveRegularFamily ha ρ
        (mk_ord_toType ρ).le (fStarGen δ f)
      exact ⟨B, f, g, hB, hf, hg⟩
  choose B_a f_a g_a hB_a hf_a hg_a using hgen_a
  -- Step 2: For each `ξ : θ.ord.ToType`, set up `c ξ := lamSeq ↾ Set.Iio ξ`.
  let c : ∀ ξ : θ.ord.ToType, Set.Iio ξ → Cardinal.{u} := fun _ ζ ↦ lamSeq ζ.val
  have hc_card : ∀ ξ : θ.ord.ToType, #(Set.Iio ξ) ≤ #ι := fun ξ ↦
    Order.le_of_lt_succ (mk_Iio_toType_lt ξ)
  have hc_prog : ∀ ξ : θ.ord.ToType, IsProgressiveRegularFamily (c ξ) := fun ξ ↦
    isProgressiveRegularFamily_iff.mpr fun ζ ↦
      ⟨isRegular_of_mem_pcfSet (hmem ζ.val),
        (hc_card ξ).trans_lt (ha.card_lt_of_mem_pcfSet (hmem ζ.val))⟩
  have hc_ne : ∀ ξ (ζ : Set.Iio ξ), Nonempty (c ξ ζ).ord.ToType := fun ξ ζ ↦
    nonempty_toType ((hc_prog ξ).pos ζ)
  have hc_pcf_sub : ∀ ξ : θ.ord.ToType, pcfSet (c ξ) ⊆ pcfSet a := fun ξ ↦
    pcfSet_subset_of_subset_pcfSet_of_card_lt ha (fun ζ ↦ hmem ζ.val)
      (fun i ↦ (hc_card ξ).trans_lt (ha.card_lt i))
  have hc_δ_lt : ∀ ξ (ζ : Set.Iio ξ), δ < c ξ ζ := fun _ ζ ↦ hδ_lt_pcf _ (hmem ζ.val)
  have hgen_c : ∀ (ξ : θ.ord.ToType) (ρ : Cardinal.{u}) (hρ : ρ ∈ pcfSet (c ξ)),
      ∃ (B : Set (Set.Iio ξ))
        (f : ρ.ord.ToType → ∀ ζ : Set.Iio ξ, (c ξ ζ).ord.ToType)
        (g : ∀ ζ : Set.Iio ξ, (c ξ ζ).ord.ToType),
        IsPcfGenerator (c ξ) ρ B ∧
        IsScaleOn (c ξ) (pcfLtIdeal (c ξ) ρ) B ρ f ∧
        ∀ α : ρ.ord.ToType, (pcfLeIdeal (c ξ) ρ).IdealLt (fStarGen δ f α) g := fun ξ ρ hρ ↦ by
    obtain ⟨B, hB⟩ := exists_isPcfGenerator_of_isProgressiveRegularFamily (hc_prog ξ) hρ
    rcases exists_isScaleOn_of_mem_pcfLeIdeal_of_isProgressiveRegularFamily (hc_prog ξ) hρ
      hB.mem_pcfLeIdeal with hlt | ⟨f, hf⟩
    · exact False.elim (not_mem_pcfLtIdeal_of_isPcfGenerator (hc_prog ξ) hρ hB hlt)
    · obtain ⟨g, hg⟩ := pcfLeIdeal_bounded_of_isProgressiveRegularFamily (hc_prog ξ) ρ
        (mk_ord_toType ρ).le (fStarGen δ f)
      exact ⟨B, f, g, hB, hf, hg⟩
  choose B_c f_c g_c hB_c hf_c hg_c using hgen_c
  have hlam_strict : StrictMono lamSeq := fun ζ ξ hζξ ↦ by
    have hmem_c : lamSeq ζ ∈ pcfSet (c ξ) :=
      mem_pcfSet_iff.mpr ⟨pure ⟨ζ, hζξ⟩,
        hasUltrafilterTrueCofinality_pure (hc_prog ξ).pos ((hc_prog ξ).isRegular ⟨ζ, hζξ⟩)⟩
    exact hjump ξ (lamSeq ζ) hmem_c
  -- Step 3: Universe-safe finite decomposition specs `Spec ξ : Type u` and uniform `βTuple ξ L`.
  let gEval (ξ : θ.ord.ToType) (F : ∀ ζ : Set.Iio ξ, (c ξ ζ).ord.ToType) (i : ι) :
      (a i).ord.ToType :=
    Classical.choose (exists_ge_of_card_lt (ha.isRegular i)
      (fun ζ : Set.Iio ξ ↦ fStarGen δ (f_a (lamSeq ζ.val) (hmem ζ.val)) (F ζ) i)
      ((hc_card ξ).trans_lt (ha.card_lt i)))
  have hgEval_ge : ∀ ξ F (ζ : Set.Iio ξ) i,
      fStarGen δ (f_a (lamSeq ζ.val) (hmem ζ.val)) (F ζ) i ≤ gEval ξ F i := fun ξ F ζ i ↦
    Classical.choose_spec (exists_ge_of_card_lt (ha.isRegular i)
      (fun ζ' : Set.Iio ξ ↦ fStarGen δ (f_a (lamSeq ζ'.val) (hmem ζ'.val)) (F ζ') i)
      ((hc_card ξ).trans_lt (ha.card_lt i))) ζ
  let Spec (ξ : θ.ord.ToType) : Type u := List (Set (Set.Iio ξ) × PcfIdx)
  let evalTuple (ξ : θ.ord.ToType) (L : Spec ξ)
      (αs : ∀ r : Fin L.length, (dec (L.get r).2).ord.ToType) (ζ : Set.Iio ξ) :
      (c ξ ζ).ord.ToType :=
    let hits : Finset (Fin L.length) := Finset.univ.filter fun r ↦ ζ ∈ (L.get r).1
    if hne : hits.Nonempty then
      let r := hits.max' hne
      if hρ : dec (L.get r).2 ∈ pcfSet (c ξ) then
        fStarGen δ (f_c ξ (dec (L.get r).2) hρ) (αs r) ζ
      else @Classical.arbitrary _ (hc_ne ξ ζ)
    else @Classical.arbitrary _ (hc_ne ξ ζ)
  have hβ_tuple_ex : ∀ (ξ : θ.ord.ToType) (L : Spec ξ),
      ∃ β₀ : (lamSeq ξ).ord.ToType,
        (∀ p ∈ L, dec p.2 ∈ pcfSet (c ξ)) →
        ∀ αs : ∀ r : Fin L.length, (dec (L.get r).2).ord.ToType,
          ∃ β < β₀,
            {i : ι | i ∈ B_a (lamSeq ξ) (hmem ξ) ∧
              ¬ gEval ξ (evalTuple ξ L αs) i < f_a (lamSeq ξ) (hmem ξ) β i} ∈
            pcfLtIdeal a (lamSeq ξ) := fun ξ L ↦ by
    have hξ_ne : Nonempty (lamSeq ξ).ord.ToType :=
      nonempty_toType (isRegular_of_mem_pcfSet (hmem ξ)).pos
    by_cases hvalid : ∀ p ∈ L, dec p.2 ∈ pcfSet (c ξ)
    · choose βOf hβOf using fun αs : ∀ r : Fin L.length, (dec (L.get r).2).ord.ToType ↦
        (isScaleOn_iff.mp (hf_a (lamSeq ξ) (hmem ξ))).2 (gEval ξ (evalTuple ξ L αs))
      have hcard_lt : #(∀ r : Fin L.length, (dec (L.get r).2).ord.ToType) < lamSeq ξ := by
        by_cases hlen : L.length = 0
        · have hem : IsEmpty (Fin L.length) := by rw [hlen]; infer_instance
          have : Unique (∀ r : Fin L.length, (dec (L.get r).2).ord.ToType) :=
            ⟨⟨fun r ↦ False.elim (hem.false r)⟩, fun _ ↦ funext fun r ↦ False.elim (hem.false r)⟩
          rw [Cardinal.mk_eq_one]
          exact Cardinal.one_lt_aleph0.trans_le (isRegular_of_mem_pcfSet (hmem ξ)).aleph0_le
        · have hprod : #(∀ r : Fin L.length, (dec (L.get r).2).ord.ToType) =
              Cardinal.prod (fun r : Fin L.length ↦ dec (L.get r).2) := by
            rw [Cardinal.mk_pi]; simp only [mk_ord_toType]
          rw [hprod]
          have hne : (Finset.univ : Finset (Fin L.length)).Nonempty :=
            ⟨⟨0, Nat.pos_of_ne_zero hlen⟩, Finset.mem_univ _⟩
          let M : Cardinal.{u} := Finset.univ.sup' hne fun r : Fin L.length ↦ dec (L.get r).2
          have hM_lt : M < lamSeq ξ := by
            rw [Finset.sup'_lt_iff]
            intro r _
            exact hjump ξ (dec (L.get r).2) (hvalid (L.get r) (List.get_mem L r))
          have hM_inf : ℵ₀ ≤ M := by
            obtain ⟨r₀, hr₀⟩ := hne
            exact (isRegular_of_mem_pcfSet
              (hc_pcf_sub ξ (hvalid (L.get r₀) (List.get_mem L r₀)))).aleph0_le.trans
              (Finset.le_sup' (fun r : Fin L.length ↦ dec (L.get r).2) hr₀)
          have hle_pow : Cardinal.prod (fun r : Fin L.length ↦ dec (L.get r).2) ≤ M ^ L.length := by
            calc Cardinal.prod (fun r : Fin L.length ↦ dec (L.get r).2)
                ≤ Cardinal.prod (fun _ : Fin L.length ↦ M) :=
                  Cardinal.prod_le_prod _ _ fun r ↦
                    Finset.le_sup' (fun r' : Fin L.length ↦ dec (L.get r').2) (Finset.mem_univ r)
              _ = M ^ (Cardinal.lift.{u, 0} #(Fin L.length)) := by
                  rw [Cardinal.prod_const, Cardinal.lift_uzero]
              _ = M ^ (L.length : Cardinal.{u}) := by
                  simp only [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast]
              _ = M ^ L.length := Cardinal.power_natCast M L.length
          exact (hle_pow.trans_eq
            (Cardinal.power_nat_eq hM_inf (Nat.one_le_iff_ne_zero.mpr hlen))).trans_lt hM_lt
      obtain ⟨β₀, hβ₀⟩ := exists_gt_of_card_lt (isRegular_of_mem_pcfSet (hmem ξ)) βOf hcard_lt
      exact ⟨β₀, fun _ αs ↦ ⟨βOf αs, hβ₀ αs, hβOf αs⟩⟩
    · exact ⟨@Classical.arbitrary _ hξ_ne, fun h ↦ False.elim (hvalid h)⟩
  choose βTuple hβTuple using hβ_tuple_ex
  have hmax_c : ∀ (ξ : θ.ord.ToType) (t : Set (Set.Iio ξ)), t.Nonempty →
      ∃ ν : Cardinal.{u}, IsGreatest (pcfSetOn (c ξ) t) ν := fun ξ t ht ↦ by
    have : Nonempty t := ht.to_subtype
    have hat : IsProgressiveRegularFamily (fun ζ : t ↦ c ξ ζ.val) :=
      isProgressiveRegularFamily_iff.mpr fun ζ ↦
        ⟨(hc_prog ξ).isRegular ζ.val, (Cardinal.mk_set_le t).trans_lt ((hc_prog ξ).card_lt ζ.val)⟩
    obtain ⟨ν, hν⟩ := exists_isGreatest_pcfSet_of_isProgressiveRegularFamily hat
    have heq : pcfSet (fun ζ : t ↦ c ξ ζ.val) = pcfSetOn (c ξ) t := by
      rw [← pcfSetOn_univ, pcfSetOn_subtype_eq (hc_prog ξ).pos t Set.univ, Subtype.coe_image_univ]
    exact ⟨ν, heq ▸ hν⟩
  -- Step 4: Construct the coupled `δ`-chain by well-founded recursion on `k : δ.ord.ToType`.
  let castOrd : ∀ {μ₁ μ₂ : Cardinal.{u}}, μ₁ = μ₂ → μ₁.ord.ToType → μ₂.ord.ToType :=
    fun h x ↦ h ▸ x
  let State := {st : (∀ i, (a i).ord.ToType) ×
      (∀ ρ : Cardinal.{u}, ρ ∈ pcfSet a → ρ.ord.ToType) ×
      (∀ ξ : θ.ord.ToType, Set (Set (Set.Iio ξ))) ×
      Set PcfIdx //
      (∀ ξ, #(st.2.2.1 ξ) < δ) ∧ (∀ p ∈ st.2.2.2, dec p ∈ pcfSet a) ∧ #st.2.2.2 < δ}
  have hρ_ne : ∀ ρ (hρ : ρ ∈ pcfSet a), Nonempty ρ.ord.ToType := fun _ hρ ↦
    nonempty_toType (isRegular_of_mem_pcfSet hρ).pos
  let S₀ : ∀ ξ : θ.ord.ToType, Set (Set (Set.Iio ξ)) := fun _ ↦ {Set.univ}
  let Λ₀ : Set PcfIdx :=
    Set.range (fun ξ : θ.ord.ToType ↦ enc (lamSeq ξ) (hmem ξ)) ∪
    {p : PcfIdx | ∃ ξ, ∃ h : dec p ∈ pcfSet a,
      p = enc (dec p) h ∧ IsGreatest (pcfSetOn (c ξ) Set.univ) (dec p)}
  have hΛ₀_sub : ∀ p ∈ Λ₀, dec p ∈ pcfSet a := by
    rintro p (⟨ξ, rfl⟩ | ⟨_, h, _, _⟩)
    · rw [hdec_enc (lamSeq ξ) (hmem ξ)]; exact hmem ξ
    · exact h
  have hΛ₀_card : #Λ₀ < δ := by
    have h1 : #(Set.range fun ξ : θ.ord.ToType ↦ enc (lamSeq ξ) (hmem ξ)) < δ :=
      Cardinal.mk_range_le.trans_lt ((mk_ord_toType θ).trans_lt hθ_lt_δ)
    have h2 : #{p : PcfIdx | ∃ ξ, ∃ h : dec p ∈ pcfSet a,
        p = enc (dec p) h ∧ IsGreatest (pcfSetOn (c ξ) Set.univ) (dec p)} < δ := by
      let φ : θ.ord.ToType → PcfIdx := fun ξ ↦
        if h : (Set.univ : Set (Set.Iio ξ)).Nonempty then
          let ν := Classical.choose (hmax_c ξ Set.univ h)
          have hν : ν ∈ pcfSet a :=
            hc_pcf_sub ξ (pcfSetOn_univ (c ξ) ▸ (Classical.choose_spec (hmax_c ξ Set.univ h)).1)
          enc ν hν
        else none
      have hsub : {p : PcfIdx | ∃ ξ, ∃ h : dec p ∈ pcfSet a,
          p = enc (dec p) h ∧ IsGreatest (pcfSetOn (c ξ) Set.univ) (dec p)} ⊆ Set.range φ := by
        rintro p ⟨ξ, hp_a, hp_eq, hgr⟩
        refine ⟨ξ, ?_⟩
        have hne : (Set.univ : Set (Set.Iio ξ)).Nonempty := by
          obtain ⟨U, _, _⟩ := mem_pcfSetOn_iff.mp hgr.1
          exact U.nonempty_of_mem U.univ_sets
        simp only [φ, hne, ↓reduceDIte]
        have heq : Classical.choose (hmax_c ξ Set.univ hne) = dec p :=
          (Classical.choose_spec (hmax_c ξ Set.univ hne)).unique hgr
        rw [hp_eq]
        simp only [heq]
      exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt
        (Cardinal.mk_range_le.trans_lt ((mk_ord_toType θ).trans_lt hθ_lt_δ))
    exact (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hδ_reg.aleph0_le h1 h2)
  let baseState : State :=
    ⟨(fun i ↦ Classical.arbitrary (a i).ord.ToType,
      fun ρ hρ ↦ @Classical.arbitrary _ (hρ_ne ρ hρ),
      S₀, Λ₀),
      fun _ ↦ by rw [Cardinal.mk_singleton]; exact Cardinal.one_lt_aleph0.trans hδ_unc,
      hΛ₀_sub, hΛ₀_card⟩
  -- Successor state builder:
  have hsucc_state : ∀ (k : δ.ord.ToType) (prev : ∀ r < k, State) (k₀ : δ.ord.ToType)
      (hk₀ : k₀ < k),
      ∃ st : State,
        (∀ i, (prev k₀ hk₀).val.1 i < st.val.1 i) ∧
        (∀ i, ∀ p (hp : p ∈ (prev k₀ hk₀).val.2.2.2),
          g_a (dec p) ((prev k₀ hk₀).property.2.1 p hp) i < st.val.1 i ∧
          f_a (dec p) ((prev k₀ hk₀).property.2.1 p hp)
            ((prev k₀ hk₀).val.2.1 (dec p) ((prev k₀ hk₀).property.2.1 p hp)) i < st.val.1 i) ∧
        (∀ ρ (hρ : ρ ∈ pcfSet a), (prev k₀ hk₀).val.2.1 ρ hρ ≤ st.val.2.1 ρ hρ) ∧
        (∀ ρ (hρ : ρ ∈ pcfSet a), enc ρ hρ ∈ (prev k₀ hk₀).val.2.2.2 →
          (prev k₀ hk₀).val.2.1 ρ hρ < st.val.2.1 ρ hρ ∧
          (∃ β < st.val.2.1 ρ hρ,
            {i : ι | i ∈ B_a ρ hρ ∧ ¬ (prev k₀ hk₀).val.1 i < f_a ρ hρ β i} ∈
              pcfLtIdeal a ρ) ∧
          (∀ (ξ : θ.ord.ToType) (ζ : Set.Iio ξ) (heq : lamSeq ζ.val = ρ)
              (p : PcfIdx) (hp : p ∈ (prev k₀ hk₀).val.2.2.2) (hpc : dec p ∈ pcfSet (c ξ)),
            g_c ξ (dec p) hpc ζ < castOrd heq.symm (st.val.2.1 ρ hρ) ∧
            f_c ξ (dec p) hpc ((prev k₀ hk₀).val.2.1 (dec p) ((prev k₀ hk₀).property.2.1 p hp)) ζ <
              castOrd heq.symm (st.val.2.1 ρ hρ)) ∧
          (∀ (ξ : θ.ord.ToType) (hρc : ρ ∈ pcfSet (c ξ)),
            ∃ β < st.val.2.1 ρ hρ,
              {ζ : Set.Iio ξ | ζ ∈ B_c ξ ρ hρc ∧
                ¬ (prev k₀ hk₀).val.2.1 (lamSeq ζ.val) (hmem ζ.val) < f_c ξ ρ hρc β ζ} ∈
              pcfLtIdeal (c ξ) ρ) ∧
          (∀ (ξ : θ.ord.ToType) (heq : lamSeq ξ = ρ) (L : Spec ξ),
            (∀ q ∈ L, q.1 ∈ (prev k₀ hk₀).val.2.2.1 ξ ∧ q.2 ∈ (prev k₀ hk₀).val.2.2.2) →
            βTuple ξ L < heq.symm ▸ st.val.2.1 ρ hρ)) ∧
        (∀ ξ, (prev k₀ hk₀).val.2.2.1 ξ ⊆ st.val.2.2.1 ξ) ∧
        (∀ ξ, ∀ t ∈ (prev k₀ hk₀).val.2.2.1 ξ, ∀ (m : Set.Iio k) (j : Set.Iio k)
            (p : PcfIdx) (hp : p ∈ (prev k₀ hk₀).val.2.2.2) (hpc : dec p ∈ pcfSet (c ξ)),
          {ζ : Set.Iio ξ | ζ ∈ t ∧
            ¬ (prev m.val m.property).val.2.1 (lamSeq ζ.val) (hmem ζ.val) <
              f_c ξ (dec p) hpc ((prev j.val j.property).val.2.1 (dec p)
                  ((prev k₀ hk₀).property.2.1 p hp)) ζ} ∈
            st.val.2.2.1 ξ) ∧
        (prev k₀ hk₀).val.2.2.2 ⊆ st.val.2.2.2 ∧
        (∀ ξ, ∀ t ∈ st.val.2.2.1 ξ, ∀ (τ : Cardinal.{u}) (hτ : τ ∈ pcfSet a),
          IsGreatest (pcfSetOn (c ξ) t) τ → enc τ hτ ∈ st.val.2.2.2) := by
    intro k prev k₀ hk₀
    let st₀ := prev k₀ hk₀
    let Λ₀' : Set PcfIdx := st₀.val.2.2.2
    have hΛ₀'_sub := st₀.property.2.1
    have hΛ₀'_card := st₀.property.2.2
    -- 1. Build `χ'`.
    have hχ'_ex : ∀ i : ι, ∃ u : (a i).ord.ToType,
        st₀.val.1 i < u ∧
        ∀ p (hp : p ∈ Λ₀'),
          g_a (dec p) (hΛ₀'_sub p hp) i < u ∧
          f_a (dec p) (hΛ₀'_sub p hp) (st₀.val.2.1 (dec p) (hΛ₀'_sub p hp)) i < u := fun i ↦ by
      let idx : Type u := PUnit ⊕ Λ₀' ⊕ Λ₀'
      let vals : idx → (a i).ord.ToType := fun x ↦
        match x with
        | Sum.inl PUnit.unit => st₀.val.1 i
        | Sum.inr (Sum.inl p) => g_a (dec p.val) (hΛ₀'_sub p.val p.property) i
        | Sum.inr (Sum.inr p) =>
            f_a (dec p.val) (hΛ₀'_sub p.val p.property) (st₀.val.2.1 (dec p.val)
                (hΛ₀'_sub p.val p.property)) i
      have hcard : #idx < a i := by
        have h1 : #idx = 1 + (#Λ₀' + #Λ₀') := by
          simp only [idx, Cardinal.mk_sum, Cardinal.mk_punit, Cardinal.lift_id]
        rw [h1]
        exact (Cardinal.add_lt_of_lt hδ_reg.aleph0_le (Cardinal.one_lt_aleph0.trans hδ_unc)
          (Cardinal.add_lt_of_lt hδ_reg.aleph0_le hΛ₀'_card hΛ₀'_card)).trans (hδ_lt_a i)
      obtain ⟨u, hu⟩ := exists_gt_of_card_lt (ha.isRegular i) vals hcard
      exact ⟨u, hu (Sum.inl PUnit.unit), fun p hp ↦
        ⟨hu (Sum.inr (Sum.inl ⟨p, hp⟩)), hu (Sum.inr (Sum.inr ⟨p, hp⟩))⟩⟩
    choose χ' hχ'_gt hχ'_bd using hχ'_ex
    -- 2. Build `η'`.
    have hη'_ex : ∀ ρ (hρ : ρ ∈ pcfSet a), ∃ u : ρ.ord.ToType,
        st₀.val.2.1 ρ hρ ≤ u ∧
        (enc ρ hρ ∈ Λ₀' →
          st₀.val.2.1 ρ hρ < u ∧
          (∃ β < u,
            {i : ι | i ∈ B_a ρ hρ ∧ ¬ st₀.val.1 i < f_a ρ hρ β i} ∈ pcfLtIdeal a ρ) ∧
          (∀ (ξ : θ.ord.ToType) (ζ : Set.Iio ξ) (heq : lamSeq ζ.val = ρ)
              (p : PcfIdx) (hp : p ∈ Λ₀') (hpc : dec p ∈ pcfSet (c ξ)),
            g_c ξ (dec p) hpc ζ < castOrd heq.symm u ∧
            f_c ξ (dec p) hpc (st₀.val.2.1 (dec p) (hΛ₀'_sub p hp)) ζ < castOrd heq.symm u) ∧
          (∀ (ξ : θ.ord.ToType) (hρc : ρ ∈ pcfSet (c ξ)),
            ∃ β < u,
              {ζ : Set.Iio ξ | ζ ∈ B_c ξ ρ hρc ∧
                ¬ st₀.val.2.1 (lamSeq ζ.val) (hmem ζ.val) < f_c ξ ρ hρc β ζ} ∈
              pcfLtIdeal (c ξ) ρ) ∧
          (∀ (ξ : θ.ord.ToType) (heq : lamSeq ξ = ρ) (L : Spec ξ),
            (∀ q ∈ L, q.1 ∈ st₀.val.2.2.1 ξ ∧ q.2 ∈ Λ₀') →
            βTuple ξ L < heq.symm ▸ u)) := fun ρ hρ ↦ by
      by_cases hρΛ : enc ρ hρ ∈ Λ₀'
      · have hρ_reg : ρ.IsRegular := isRegular_of_mem_pcfSet hρ
        have hδ_lt_ρ : δ < ρ := hδ_lt_pcf ρ hρ
        have hρ_ne' : Nonempty ρ.ord.ToType := hρ_ne ρ hρ
        obtain ⟨β_a, hβ_a⟩ := (isScaleOn_iff.mp (hf_a ρ hρ)).2 st₀.val.1
        let T_B : Type u := (Σ ξ : θ.ord.ToType, {ζ : Set.Iio ξ // lamSeq ζ.val = ρ}) × Λ₀'
        have hTB_card : #T_B < δ := by
          have h1 : #(Σ ξ : θ.ord.ToType, {ζ : Set.Iio ξ // lamSeq ζ.val = ρ}) < δ := by
            rw [Cardinal.mk_sigma]
            refine (Cardinal.sum_le_mk_mul_iSup _).trans_lt ?_
            have hle_iSup : ⨆ ξ : θ.ord.ToType, #{ζ : Set.Iio ξ // lamSeq ζ.val = ρ} ≤ #ι :=
              ciSup_le' fun ξ ↦ (Cardinal.mk_subtype_le _).trans (hc_card ξ)
            exact (mul_le_mul' (mk_ord_toType θ).le hle_iSup).trans_lt
              (Cardinal.mul_lt_of_lt hδ_reg.aleph0_le hθ_lt_δ hι_lt_δ)
          rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
          exact Cardinal.mul_lt_of_lt hδ_reg.aleph0_le h1 hΛ₀'_card
        let valB₁ : T_B → ρ.ord.ToType := fun ⟨⟨ξ, ⟨ζ, heq⟩⟩, ⟨p, _⟩⟩ ↦
          if hpc : dec p ∈ pcfSet (c ξ) then castOrd heq (g_c ξ (dec p) hpc ζ)
          else @Classical.arbitrary _ hρ_ne'
        let valB₂ : T_B → ρ.ord.ToType := fun ⟨⟨ξ, ⟨ζ, heq⟩⟩, ⟨p, hp⟩⟩ ↦
          if hpc : dec p ∈ pcfSet (c ξ) then
            castOrd heq (f_c ξ (dec p) hpc (st₀.val.2.1 (dec p) (hΛ₀'_sub p hp)) ζ)
          else @Classical.arbitrary _ hρ_ne'
        let valC : θ.ord.ToType → ρ.ord.ToType := fun ξ ↦
          if hρc : ρ ∈ pcfSet (c ξ) then
            Classical.choose ((isScaleOn_iff.mp (hf_c ξ ρ hρc)).2
              (fun ζ : Set.Iio ξ ↦ st₀.val.2.1 (lamSeq ζ.val) (hmem ζ.val)))
          else @Classical.arbitrary _ hρ_ne'
        let T_D : Type u :=
          Σ q : {ξ : θ.ord.ToType // lamSeq ξ = ρ}, List (st₀.val.2.2.1 q.val × Λ₀')
        have hTD_card : #T_D < δ := by
          have hsub_le : #{ξ : θ.ord.ToType // lamSeq ξ = ρ} ≤ 1 := by
            rw [Cardinal.le_one_iff_subsingleton]
            exact ⟨fun x y ↦ Subtype.ext (hlam_strict.injective (x.property.trans y.property.symm))⟩
          rw [Cardinal.mk_sigma]
          refine (Cardinal.sum_le_mk_mul_iSup _).trans_lt ?_
          have hsup_lt : ⨆ q : {ξ : θ.ord.ToType // lamSeq ξ = ρ},
              #(List (st₀.val.2.2.1 q.val × Λ₀')) < δ := by
            by_cases hex : Nonempty {ξ : θ.ord.ToType // lamSeq ξ = ρ}
            · obtain ⟨q₀⟩ := hex
              have hle : (⨆ q : {ξ : θ.ord.ToType // lamSeq ξ = ρ},
                  #(List (st₀.val.2.2.1 q.val × Λ₀'))) ≤ #(List (st₀.val.2.2.1 q₀.val × Λ₀')) :=
                ciSup_le' fun q ↦ by
                  have hq : q = q₀ :=
                      Subtype.ext (hlam_strict.injective (q.property.trans q₀.property.symm))
                  rw [hq]
              refine hle.trans_lt ?_
              have hpair_lt : #(st₀.val.2.2.1 q₀.val × Λ₀') < δ := by
                rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
                exact Cardinal.mul_lt_of_lt hδ_reg.aleph0_le (st₀.property.1 q₀.val) hΛ₀'_card
              exact (Cardinal.mk_list_le_max _).trans_lt (max_lt hδ_unc hpair_lt)
            · have : IsEmpty {ξ : θ.ord.ToType // lamSeq ξ = ρ} := not_nonempty_iff.mp hex
              rw [iSup_of_empty]
              exact hδ_reg.pos
          exact (mul_le_mul' hsub_le le_rfl).trans_lt
            (Cardinal.mul_lt_of_lt hδ_reg.aleph0_le (Cardinal.one_lt_aleph0.trans hδ_unc) hsup_lt)
        let liftSpec (q : {ξ : θ.ord.ToType // lamSeq ξ = ρ})
            (L : List (st₀.val.2.2.1 q.val × Λ₀')) : Spec q.val :=
          L.map fun x ↦ (x.1.val, x.2.val)
        let valD : T_D → ρ.ord.ToType :=
            fun x ↦ castOrd x.1.property (βTuple x.1.val (liftSpec x.1 x.2))
        let All : Type u := ULift Bool ⊕ T_B ⊕ T_B ⊕ θ.ord.ToType ⊕ T_D
        let vals : All → ρ.ord.ToType := fun x ↦
          match x with
          | Sum.inl (ULift.up false) => st₀.val.2.1 ρ hρ
          | Sum.inl (ULift.up true) => β_a
          | Sum.inr (Sum.inl x) => valB₁ x
          | Sum.inr (Sum.inr (Sum.inl x)) => valB₂ x
          | Sum.inr (Sum.inr (Sum.inr (Sum.inl ξ))) => valC ξ
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr x))) => valD x
        have hAll_lt : #All < ρ := by
          have hbool : #(ULift.{u} Bool) = 2 := by simp
          have h1 : #All = 2 + (#T_B + (#T_B + (θ + #T_D))) := by
            simp only [All, Cardinal.mk_sum, hbool, mk_ord_toType, Cardinal.lift_id]
          rw [h1]
          have h2 : (2 : Cardinal.{u}) < δ := (Cardinal.natCast_lt_aleph0 (n := 2)).trans hδ_unc
          exact (Cardinal.add_lt_of_lt hδ_reg.aleph0_le h2
            (Cardinal.add_lt_of_lt hδ_reg.aleph0_le hTB_card
              (Cardinal.add_lt_of_lt hδ_reg.aleph0_le hTB_card
                (Cardinal.add_lt_of_lt hδ_reg.aleph0_le hθ_lt_δ hTD_card)))).trans hδ_lt_ρ
        obtain ⟨u, hu⟩ := exists_gt_of_card_lt hρ_reg vals hAll_lt
        refine ⟨u, (hu (Sum.inl (ULift.up false))).le, fun _ ↦ ⟨hu (Sum.inl (ULift.up false)),
          ⟨β_a, hu (Sum.inl (ULift.up true)), hβ_a⟩, ?_, ?_, ?_⟩⟩
        · intro ξ ζ heq p hp hpc
          have h1 := hu (Sum.inr (Sum.inl ⟨⟨ξ, ⟨ζ, heq⟩⟩, ⟨p, hp⟩⟩))
          have h2 := hu (Sum.inr (Sum.inr (Sum.inl ⟨⟨ξ, ⟨ζ, heq⟩⟩, ⟨p, hp⟩⟩)))
          dsimp only [vals, valB₁, valB₂] at h1 h2
          simp only [hpc, ↓reduceDIte] at h1 h2
          subst heq
          exact ⟨h1, h2⟩
        · intro ξ hρc
          have h1 := hu (Sum.inr (Sum.inr (Sum.inr (Sum.inl ξ))))
          dsimp only [vals, valC] at h1
          simp only [hρc, ↓reduceDIte] at h1
          exact ⟨_, h1, Classical.choose_spec ((isScaleOn_iff.mp (hf_c ξ ρ hρc)).2
            (fun ζ : Set.Iio ξ ↦ st₀.val.2.1 (lamSeq ζ.val) (hmem ζ.val)))⟩
        · intro ξ heq L hL
          let L' : List (st₀.val.2.2.1 ξ × Λ₀') :=
            L.attach.map fun ⟨x, hx⟩ ↦ (⟨x.1, (hL x hx).1⟩, ⟨x.2, (hL x hx).2⟩)
          have hL'_eq : liftSpec ⟨ξ, heq⟩ L' = L := by
            apply List.ext_getElem
            · simp [liftSpec, L']
            · intro idx h1 h2
              simp [liftSpec, L']
          have h1 := hu (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨⟨ξ, heq⟩, L'⟩))))
          dsimp only [vals, valD] at h1
          rw [hL'_eq] at h1
          subst heq
          exact h1
      · exact ⟨st₀.val.2.1 ρ hρ, le_rfl, fun h ↦ False.elim (hρΛ h)⟩
    choose η' hη'_le hη'_spec using hη'_ex
    -- 3. Build `S'` and `Λ'`.
    let S' : ∀ ξ : θ.ord.ToType, Set (Set (Set.Iio ξ)) := fun ξ ↦
      st₀.val.2.2.1 ξ ∪
      Set.range fun q : st₀.val.2.2.1 ξ × Set.Iio k × Set.Iio k ×
          {p : PcfIdx // p ∈ Λ₀' ∧ dec p ∈ pcfSet (c ξ)} ↦
        {ζ : Set.Iio ξ | ζ ∈ q.1.val ∧
          ¬ (prev q.2.1.val q.2.1.property).val.2.1 (lamSeq ζ.val) (hmem ζ.val) <
            f_c ξ (dec q.2.2.2.val) q.2.2.2.property.2
              ((prev q.2.2.1.val q.2.2.1.property).val.2.1 (dec q.2.2.2.val)
                  (hΛ₀'_sub q.2.2.2.val q.2.2.2.property.1))
              ζ}
    have hS'_card : ∀ ξ : θ.ord.ToType, #(S' ξ) < δ := fun ξ ↦ by
      refine (Cardinal.mk_union_le _ _).trans_lt
        (Cardinal.add_lt_of_lt hδ_reg.aleph0_le (st₀.property.1 ξ) ?_)
      refine Cardinal.mk_range_le.trans_lt ?_
      have hp_lt : #{p : PcfIdx // p ∈ Λ₀' ∧ dec p ∈ pcfSet (c ξ)} < δ :=
        (Cardinal.mk_le_of_injective
          (f := fun x : {p : PcfIdx // p ∈ Λ₀' ∧
              dec p ∈ pcfSet (c ξ)} ↦ (⟨x.val, x.property.1⟩ : Λ₀'))
          fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)).trans_lt hΛ₀'_card
      simp only [Cardinal.mk_prod, Cardinal.lift_id]
      exact Cardinal.mul_lt_of_lt hδ_reg.aleph0_le (st₀.property.1 ξ)
        (Cardinal.mul_lt_of_lt hδ_reg.aleph0_le (mk_Iio_toType_lt k)
          (Cardinal.mul_lt_of_lt hδ_reg.aleph0_le (mk_Iio_toType_lt k) hp_lt))
    let Λ' : Set PcfIdx :=
      Λ₀' ∪ {p : PcfIdx | ∃ ξ, ∃ t ∈ S' ξ, ∃ h : dec p ∈ pcfSet a,
        p = enc (dec p) h ∧ IsGreatest (pcfSetOn (c ξ) t) (dec p)}
    have hΛ'_sub : ∀ p ∈ Λ', dec p ∈ pcfSet a := by
      rintro p (hp | ⟨_, _, _, h, _, _⟩)
      · exact hΛ₀'_sub p hp
      · exact h
    have hΛ'_card : #Λ' < δ := by
      refine (Cardinal.mk_union_le _ _).trans_lt
        (Cardinal.add_lt_of_lt hδ_reg.aleph0_le hΛ₀'_card ?_)
      let φ : (Σ ξ : θ.ord.ToType, S' ξ) → PcfIdx := fun ⟨ξ, t⟩ ↦
        if h : t.val.Nonempty then
          let ν := Classical.choose (hmax_c ξ t.val h)
          have hν : ν ∈ pcfSet a :=
            hc_pcf_sub ξ (pcfSetOn_univ (c ξ) ▸
              pcfSetOn_mono (Set.subset_univ t.val) (Classical.choose_spec (hmax_c ξ t.val h)).1)
          enc ν hν
        else none
      have hsub : {p : PcfIdx | ∃ ξ, ∃ t ∈ S' ξ, ∃ h : dec p ∈ pcfSet a,
          p = enc (dec p) h ∧ IsGreatest (pcfSetOn (c ξ) t) (dec p)} ⊆ Set.range φ := by
        rintro p ⟨ξ, t, ht, hp_a, hp_eq, hgr⟩
        refine ⟨⟨ξ, ⟨t, ht⟩⟩, ?_⟩
        have hne : t.Nonempty := by
          obtain ⟨U, hUt, _⟩ := mem_pcfSetOn_iff.mp hgr.1
          exact U.nonempty_of_mem hUt
        simp only [φ, hne, ↓reduceDIte]
        have heq : Classical.choose (hmax_c ξ t hne) = dec p :=
          (Classical.choose_spec (hmax_c ξ t hne)).unique hgr
        rw [hp_eq]
        simp only [heq]
      refine (Cardinal.mk_le_mk_of_subset hsub).trans_lt (Cardinal.mk_range_le.trans_lt ?_)
      rw [Cardinal.mk_sigma]
      exact Cardinal.sum_lt_lift_of_isRegular (by simpa only [Cardinal.lift_id] using hδ_reg)
        (by rw [Cardinal.lift_id, mk_ord_toType]; exact hθ_lt_δ)
        (fun ξ ↦ hS'_card ξ)
    refine ⟨⟨(χ', η', S', Λ'), hS'_card, hΛ'_sub, hΛ'_card⟩,
      hχ'_gt, hχ'_bd, hη'_le, hη'_spec,
      fun _ ↦ Set.subset_union_left,
      fun ξ t ht m j p hp hpc ↦ Or.inr ⟨(⟨t, ht⟩, m, j, ⟨p, hp, hpc⟩), rfl⟩,
      Set.subset_union_left,
      fun ξ t ht τ hτ hgr ↦ ?_⟩
    have hdec : dec (enc τ hτ) = τ := hdec_enc τ hτ
    exact Or.inr ⟨ξ, t, ht, hdec.symm ▸ hτ, by simp only [hdec], hdec.symm ▸ hgr⟩
  -- Define `step` and `seq := WellFounded.fix wellFounded_lt step`.
  let step : ∀ k : δ.ord.ToType, (∀ r < k, State) → State := fun k ih ↦
    if hne : (Set.Iio k).Nonempty then
      if hlim : Order.IsSuccLimit k then
        let χ_lim : ∀ i, (a i).ord.ToType := fun i ↦
          wfSup (Set.range fun r : Set.Iio k ↦ (ih r.val r.property).val.1 i)
        let η_lim : ∀ ρ (hρ : ρ ∈ pcfSet a), ρ.ord.ToType := fun ρ hρ ↦
          @wfSup _ _ _ (hρ_ne ρ hρ) (Set.range fun r : Set.Iio k ↦
              (ih r.val r.property).val.2.1 ρ hρ)
        let S_lim : ∀ ξ : θ.ord.ToType, Set (Set (Set.Iio ξ)) := fun ξ ↦
          ⋃ r : Set.Iio k, (ih r.val r.property).val.2.2.1 ξ
        let Λ_lim : Set PcfIdx := ⋃ r : Set.Iio k, (ih r.val r.property).val.2.2.2
        have hS_lim_card : ∀ ξ, #(S_lim ξ) < δ := fun ξ ↦
          (Cardinal.mk_iUnion_le_sum_mk).trans_lt
            (Cardinal.sum_lt_lift_of_isRegular (by simpa only [Cardinal.lift_id] using hδ_reg)
              (by rw [Cardinal.lift_id]; exact mk_Iio_toType_lt k)
              (fun r ↦ (ih r.val r.property).property.1 ξ))
        have hΛ_lim_sub : ∀ p ∈ Λ_lim, dec p ∈ pcfSet a := by
          rintro p hp
          obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hp
          exact (ih r.val r.property).property.2.1 p hr
        have hΛ_lim_card : #Λ_lim < δ :=
          (Cardinal.mk_iUnion_le_sum_mk).trans_lt
            (Cardinal.sum_lt_lift_of_isRegular (by simpa only [Cardinal.lift_id] using hδ_reg)
              (by rw [Cardinal.lift_id]; exact mk_Iio_toType_lt k)
              (fun r ↦ (ih r.val r.property).property.2.2))
        ⟨(χ_lim, η_lim, S_lim, Λ_lim), hS_lim_card, hΛ_lim_sub, hΛ_lim_card⟩
      else
        have hmax : ∃ k₀ < k, ∀ r < k, r ≤ k₀ := by
          by_contra! hall
          exact hlim (Order.isLimitElement_iff_isSuccLimit.mp ⟨hne, fun x hx ↦ by
            obtain ⟨y, hyk, hxy⟩ := hall x hx
            exact ⟨y, hxy, hyk⟩⟩)
        Classical.choose (hsucc_state k ih (Classical.choose hmax) (Classical.choose_spec hmax).1)
    else baseState
  let seq : δ.ord.ToType → State := WellFounded.fix wellFounded_lt step
  have hseq_eq : ∀ k, seq k = step k (fun r _ ↦ seq r) := fun k ↦
    WellFounded.fix_eq wellFounded_lt step k
  have hseq_lim : ∀ k : δ.ord.ToType, (Set.Iio k).Nonempty → Order.IsSuccLimit k →
      (∀ i, IsLUB (Set.range fun r : Set.Iio k ↦ (seq r.val).val.1 i) ((seq k).val.1 i)) ∧
      (∀ ρ (hρ : ρ ∈ pcfSet a),
        IsLUB (Set.range fun r : Set.Iio k ↦ (seq r.val).val.2.1 ρ hρ) ((seq k).val.2.1 ρ hρ)) ∧
      (∀ ξ, (seq k).val.2.2.1 ξ = ⋃ r : Set.Iio k, (seq r.val).val.2.2.1 ξ) ∧
      (seq k).val.2.2.2 = ⋃ r : Set.Iio k, (seq r.val).val.2.2.2 := fun k hne hlim ↦ by
    have hbdd_χ : ∀ i, BddAbove (Set.range fun r : Set.Iio k ↦ (seq r.val).val.1 i) := fun i ↦ by
      obtain ⟨u, hu⟩ := exists_ge_of_card_lt (ha.isRegular i)
        (fun r : Set.Iio k ↦ (seq r.val).val.1 i) ((mk_Iio_toType_lt k).trans (hδ_lt_a i))
      exact ⟨u, by rintro _ ⟨r, rfl⟩; exact hu r⟩
    have hbdd_η : ∀ ρ (hρ : ρ ∈ pcfSet a),
        BddAbove (Set.range fun r : Set.Iio k ↦ (seq r.val).val.2.1 ρ hρ) := fun ρ hρ ↦ by
      obtain ⟨u, hu⟩ := exists_ge_of_card_lt (isRegular_of_mem_pcfSet hρ)
        (fun r : Set.Iio k ↦ (seq r.val).val.2.1 ρ hρ) ((mk_Iio_toType_lt k).trans (hδ_lt_pcf ρ hρ))
      exact ⟨u, by rintro _ ⟨r, rfl⟩; exact hu r⟩
    refine ⟨fun i ↦ ?_, fun ρ hρ ↦ ?_, fun ξ ↦ ?_, ?_⟩
    · rw [hseq_eq k]; dsimp only [step]; simp only [hne, hlim, ↓reduceDIte]
      exact isLUB_wfSup (hbdd_χ i)
    · rw [hseq_eq k]; dsimp only [step]; simp only [hne, hlim, ↓reduceDIte]
      exact @isLUB_wfSup _ _ _ (hρ_ne ρ hρ) _ (hbdd_η ρ hρ)
    · rw [hseq_eq k]; dsimp only [step]; simp only [hne, hlim, ↓reduceDIte]
    · rw [hseq_eq k]; dsimp only [step]; simp only [hne, hlim, ↓reduceDIte]
  have hseq_succ : ∀ k : δ.ord.ToType, ∃ k' : δ.ord.ToType,
      k < k' ∧ (∀ r < k', r ≤ k) ∧
      (∀ i, (seq k).val.1 i < (seq k').val.1 i) ∧
      (∀ i, ∀ p (hp : p ∈ (seq k).val.2.2.2),
        g_a (dec p) ((seq k).property.2.1 p hp) i < (seq k').val.1 i ∧
        f_a (dec p) ((seq k).property.2.1 p hp)
          ((seq k).val.2.1 (dec p) ((seq k).property.2.1 p hp)) i < (seq k').val.1 i) ∧
      (∀ ρ (hρ : ρ ∈ pcfSet a), (seq k).val.2.1 ρ hρ ≤ (seq k').val.2.1 ρ hρ) ∧
      (∀ ρ (hρ : ρ ∈ pcfSet a), enc ρ hρ ∈ (seq k).val.2.2.2 →
        (seq k).val.2.1 ρ hρ < (seq k').val.2.1 ρ hρ ∧
        (∃ β < (seq k').val.2.1 ρ hρ,
          {i : ι | i ∈ B_a ρ hρ ∧ ¬ (seq k).val.1 i < f_a ρ hρ β i} ∈ pcfLtIdeal a ρ) ∧
        (∀ (ξ : θ.ord.ToType) (ζ : Set.Iio ξ) (heq : lamSeq ζ.val = ρ)
            (p : PcfIdx) (hp : p ∈ (seq k).val.2.2.2) (hpc : dec p ∈ pcfSet (c ξ)),
          g_c ξ (dec p) hpc ζ < castOrd heq.symm ((seq k').val.2.1 ρ hρ) ∧
          f_c ξ (dec p) hpc ((seq k).val.2.1 (dec p) ((seq k).property.2.1 p hp)) ζ <
            castOrd heq.symm ((seq k').val.2.1 ρ hρ)) ∧
        (∀ (ξ : θ.ord.ToType) (hρc : ρ ∈ pcfSet (c ξ)),
          ∃ β < (seq k').val.2.1 ρ hρ,
            {ζ : Set.Iio ξ | ζ ∈ B_c ξ ρ hρc ∧
              ¬ (seq k).val.2.1 (lamSeq ζ.val) (hmem ζ.val) < f_c ξ ρ hρc β ζ} ∈
            pcfLtIdeal (c ξ) ρ) ∧
        (∀ (ξ : θ.ord.ToType) (heq : lamSeq ξ = ρ) (L : Spec ξ),
          (∀ q ∈ L, q.1 ∈ (seq k).val.2.2.1 ξ ∧ q.2 ∈ (seq k).val.2.2.2) →
          βTuple ξ L < heq.symm ▸ (seq k').val.2.1 ρ hρ)) ∧
      (∀ ξ, (seq k).val.2.2.1 ξ ⊆ (seq k').val.2.2.1 ξ) ∧
      (∀ ξ, ∀ t ∈ (seq k).val.2.2.1 ξ, ∀ (m : Set.Iio k') (j : Set.Iio k')
          (p : PcfIdx) (hp : p ∈ (seq k).val.2.2.2) (hpc : dec p ∈ pcfSet (c ξ)),
        {ζ : Set.Iio ξ | ζ ∈ t ∧
          ¬ (seq m.val).val.2.1 (lamSeq ζ.val) (hmem ζ.val) <
            f_c ξ (dec p) hpc ((seq j.val).val.2.1 (dec p) ((seq k).property.2.1 p hp)) ζ} ∈
          (seq k').val.2.2.1 ξ) ∧
      (seq k).val.2.2.2 ⊆ (seq k').val.2.2.2 ∧
      (∀ ξ, ∀ t ∈ (seq k').val.2.2.1 ξ, ∀ (τ : Cardinal.{u}) (hτ : τ ∈ pcfSet a),
        IsGreatest (pcfSetOn (c ξ) t) τ → enc τ hτ ∈ (seq k').val.2.2.2) := fun k ↦ by
    obtain ⟨k', hkk', hk'_max⟩ := exists_succ_in_toType hδ_reg k
    have hne' : (Set.Iio k').Nonempty := ⟨k, hkk'⟩
    have hnotlim' : ¬ Order.IsSuccLimit k' := fun hlim' ↦ by
      obtain ⟨y, hky, hyk'⟩ := (Order.isLimitElement_iff_isSuccLimit.mpr hlim').2 k hkk'
      exact (hk'_max y hyk').not_gt hky
    have hmax_ex : ∃ k₀ < k', ∀ r < k', r ≤ k₀ := ⟨k, hkk', hk'_max⟩
    have heq_k : Classical.choose hmax_ex = k :=
      le_antisymm (hk'_max _ (Classical.choose_spec hmax_ex).1)
        ((Classical.choose_spec hmax_ex).2 k hkk')
    have hseqk' : seq k' = Classical.choose
        (hsucc_state k' (fun r _ ↦ seq r) (Classical.choose hmax_ex)
          (Classical.choose_spec hmax_ex).1) := by
      rw [hseq_eq k']; dsimp only [step]; simp only [hne', hnotlim', ↓reduceDIte]
    have hspec := Classical.choose_spec
      (hsucc_state k' (fun r _ ↦ seq r) (Classical.choose hmax_ex)
        (Classical.choose_spec hmax_ex).1)
    rw [← hseqk'] at hspec
    refine ⟨k', hkk', hk'_max, ?_⟩
    generalize Classical.choose hmax_ex = x at hspec heq_k
    subst heq_k
    exact hspec
  have hmono : ∀ ⦃k₁ k₂ : δ.ord.ToType⦄, k₁ ≤ k₂ →
      (∀ i, (seq k₁).val.1 i ≤ (seq k₂).val.1 i) ∧
      (∀ ρ (hρ : ρ ∈ pcfSet a), (seq k₁).val.2.1 ρ hρ ≤ (seq k₂).val.2.1 ρ hρ) ∧
      (∀ ξ, (seq k₁).val.2.2.1 ξ ⊆ (seq k₂).val.2.2.1 ξ) ∧
      (seq k₁).val.2.2.2 ⊆ (seq k₂).val.2.2.2 := by
    intro k₁ k₂ hle
    induction k₂ using WellFoundedLT.induction with
    | ind k₂ ih₂ =>
      rcases hle.eq_or_lt with rfl | hlt
      · exact ⟨fun _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ ↦ Set.Subset.rfl, Set.Subset.rfl⟩
      · have hne₂ : (Set.Iio k₂).Nonempty := ⟨k₁, hlt⟩
        by_cases hlim₂ : Order.IsSuccLimit k₂
        · obtain ⟨hL1, hL2, hL3, hL4⟩ := hseq_lim k₂ hne₂ hlim₂
          refine ⟨fun i ↦ (hL1 i).1 (Set.mem_range_self (⟨k₁, hlt⟩ : Set.Iio k₂)),
            fun ρ hρ ↦ (hL2 ρ hρ).1 (Set.mem_range_self (⟨k₁, hlt⟩ : Set.Iio k₂)),
            fun ξ ↦ hL3 ξ ▸
              Set.subset_iUnion (fun r : Set.Iio k₂ ↦ (seq r.val).val.2.2.1 ξ) ⟨k₁, hlt⟩,
            hL4 ▸ Set.subset_iUnion (fun r : Set.Iio k₂ ↦ (seq r.val).val.2.2.2) ⟨k₁, hlt⟩⟩
        · have hmax : ∃ k₀ < k₂, ∀ r < k₂, r ≤ k₀ := by
            by_contra! hall
            exact hlim₂ (Order.isLimitElement_iff_isSuccLimit.mp ⟨hne₂, fun x hx ↦ by
              obtain ⟨y, hyk, hxy⟩ := hall x hx
              exact ⟨y, hxy, hyk⟩⟩)
          obtain ⟨k₀, hk₀_lt, hk₀_max⟩ := hmax
          obtain ⟨h1, h2, h3, h4⟩ := ih₂ k₀ hk₀_lt (hk₀_max k₁ hlt)
          obtain ⟨k', hkk', hk'_max, hsp⟩ := hseq_succ k₀
          have hk'eq : k' = k₂ := le_antisymm
            (by by_contra hgt; exact (hk'_max k₂ (not_le.mp hgt)).not_gt hk₀_lt)
            (by by_contra hgt; exact (hk₀_max k' (not_le.mp hgt)).not_gt hkk')
          subst hk'eq
          exact ⟨fun i ↦ (h1 i).trans (hsp.1 i).le,
            fun ρ hρ ↦ (h2 ρ hρ).trans (hsp.2.2.1 ρ hρ),
            fun ξ ↦ (h3 ξ).trans (hsp.2.2.2.2.1 ξ),
            h4.trans hsp.2.2.2.2.2.2.1⟩
  obtain ⟨k_zero, _, hk_zero_min⟩ :=
    wellFounded_lt.has_min (Set.univ : Set δ.ord.ToType) Set.univ_nonempty
  have hseq_zero : seq k_zero = baseState := by
    rw [hseq_eq k_zero]
    dsimp only [step]
    have hne : ¬ (Set.Iio k_zero).Nonempty := fun ⟨r, hr⟩ ↦ hk_zero_min r (Set.mem_univ r) hr
    simp only [hne, ↓reduceDIte]
  have hbase_le : ∀ k : δ.ord.ToType, k_zero ≤ k := fun k ↦
    le_of_not_gt (hk_zero_min k (Set.mem_univ k))
  -- Step 5: Limit functions `χ_δ`, `η_δ`, and tail re-indexing `htail_iso`.
  have hbdd_χ_all : ∀ i, BddAbove (Set.range fun k : δ.ord.ToType ↦ (seq k).val.1 i) := fun i ↦ by
    obtain ⟨u, hu⟩ := exists_ge_of_card_lt (ha.isRegular i)
      (fun k : δ.ord.ToType ↦ (seq k).val.1 i) ((mk_ord_toType δ).trans_lt (hδ_lt_a i))
    exact ⟨u, by rintro _ ⟨k, rfl⟩; exact hu k⟩
  have hbdd_η_all : ∀ ρ (hρ : ρ ∈ pcfSet a),
      BddAbove (Set.range fun k : δ.ord.ToType ↦ (seq k).val.2.1 ρ hρ) := fun ρ hρ ↦ by
    obtain ⟨u, hu⟩ := exists_ge_of_card_lt (isRegular_of_mem_pcfSet hρ)
      (fun k : δ.ord.ToType ↦ (seq k).val.2.1 ρ hρ) ((mk_ord_toType δ).trans_lt (hδ_lt_pcf ρ hρ))
    exact ⟨u, by rintro _ ⟨k, rfl⟩; exact hu k⟩
  let χ_δ : ∀ i, (a i).ord.ToType :=
      fun i ↦ wfSup (Set.range fun k : δ.ord.ToType ↦ (seq k).val.1 i)
  have hχ_δ_lub : ∀ i, IsLUB (Set.range fun k : δ.ord.ToType ↦ (seq k).val.1 i) (χ_δ i) := fun i ↦
    isLUB_wfSup (hbdd_χ_all i)
  let η_δ : ∀ ρ (hρ : ρ ∈ pcfSet a), ρ.ord.ToType := fun ρ hρ ↦
    @wfSup _ _ _ (hρ_ne ρ hρ) (Set.range fun k : δ.ord.ToType ↦ (seq k).val.2.1 ρ hρ)
  have hη_δ_lub : ∀ ρ (hρ : ρ ∈ pcfSet a),
      IsLUB (Set.range fun k : δ.ord.ToType ↦ (seq k).val.2.1 ρ hρ) (η_δ ρ hρ) := fun ρ hρ ↦
    @isLUB_wfSup _ _ _ (hρ_ne ρ hρ) _ (hbdd_η_all ρ hρ)
  have htail_iso : ∀ k₀ : δ.ord.ToType,
      ∃ shift : δ.ord.ToType → δ.ord.ToType,
        StrictMono shift ∧
        (∀ x, k₀ ≤ shift x) ∧
        (∀ k, ∃ x, k ≤ shift x) ∧
        (∀ x, (Set.Iio x).Nonempty → Order.IsSuccLimit x →
          IsLUB (Set.range fun y : Set.Iio x ↦ shift y.val) (shift x)) := fun k₀ ↦ by
    have hstep_s : ∀ (x : δ.ord.ToType) (prev : ∀ y < x, δ.ord.ToType),
        ∃ u : δ.ord.ToType,
          ((Set.Iio x).Nonempty → Order.IsSuccLimit x →
            IsLUB (Set.range fun y : Set.Iio x ↦ prev y.val y.property) u) ∧
          (¬ ((Set.Iio x).Nonempty ∧ Order.IsSuccLimit x) →
            k₀ ≤ u ∧ x ≤ u ∧ ∀ y (hyx : y < x), prev y hyx < u) := fun x prev ↦ by
      have hbdd : BddAbove (Set.range fun y : Set.Iio x ↦ prev y.val y.property) := by
        obtain ⟨v, hv⟩ := exists_ge_of_card_lt hδ_reg (fun y : Set.Iio x ↦ prev y.val y.property)
          (mk_Iio_toType_lt x)
        exact ⟨v, by rintro _ ⟨y, rfl⟩; exact hv y⟩
      by_cases hlim : (Set.Iio x).Nonempty ∧ Order.IsSuccLimit x
      · obtain ⟨u, hu⟩ := exists_isLUB_of_bddAbove hbdd
        exact ⟨u, fun _ _ ↦ hu, fun h ↦ False.elim (h hlim)⟩
      · obtain ⟨v, hv⟩ := hbdd
        have : NoMaxOrder δ.ord.ToType := Cardinal.noMaxOrder hδ_reg.aleph0_le
        obtain ⟨u, hu⟩ := exists_gt (max (max k₀ x) v)
        exact ⟨u, fun h1 h2 ↦ False.elim (hlim ⟨h1, h2⟩), fun _ ↦
          ⟨((le_max_left k₀ x).trans (le_max_left _ _)).trans hu.le,
            ((le_max_right k₀ x).trans (le_max_left _ _)).trans hu.le,
            fun y hyx ↦ ((hv (Set.mem_range_self ⟨y, hyx⟩)).trans (le_max_right _ _)).trans_lt hu⟩⟩
    let stepS : ∀ x : δ.ord.ToType, (∀ y < x, δ.ord.ToType) → δ.ord.ToType :=
      fun x ih ↦ Classical.choose (hstep_s x ih)
    let shift : δ.ord.ToType → δ.ord.ToType := WellFounded.fix wellFounded_lt stepS
    have hs_spec : ∀ x : δ.ord.ToType,
        ((Set.Iio x).Nonempty → Order.IsSuccLimit x →
          IsLUB (Set.range fun y : Set.Iio x ↦ shift y.val) (shift x)) ∧
        (¬ ((Set.Iio x).Nonempty ∧ Order.IsSuccLimit x) →
          k₀ ≤ shift x ∧ x ≤ shift x ∧ ∀ y < x, shift y < shift x) := fun x ↦ by
      have hfix : shift x = stepS x (fun y _ ↦ shift y) :=
        WellFounded.fix_eq wellFounded_lt stepS x
      rw [hfix]
      exact Classical.choose_spec (hstep_s x (fun y _ ↦ shift y))
    have hs_strict : StrictMono shift := by
      intro x y hxy
      by_cases hlim : (Set.Iio y).Nonempty ∧ Order.IsSuccLimit y
      · obtain ⟨z, hxz, hzy⟩ := (Order.isLimitElement_iff_isSuccLimit.mpr hlim.2).2 x hxy
        obtain ⟨w, hxw, hw_min⟩ := exists_succ_in_toType hδ_reg x
        have hwy : w < y :=
          lt_of_le_of_lt (le_of_not_gt fun hzw ↦ (hw_min z hzw).not_gt hxz) hzy
        have hwnlim : ¬ ((Set.Iio w).Nonempty ∧ Order.IsSuccLimit w) := fun ⟨_, hwlim⟩ ↦ by
          obtain ⟨v, hxv, hvw⟩ := (Order.isLimitElement_iff_isSuccLimit.mpr hwlim).2 x hxw
          exact (hw_min v hvw).not_gt hxv
        exact (((hs_spec w).2 hwnlim).2.2 x hxw).trans_le
          (((hs_spec y).1 hlim.1 hlim.2).1 (Set.mem_range_self (⟨w, hwy⟩ : Set.Iio y)))
      · exact ((hs_spec y).2 hlim).2.2 x hxy
    have hs_ge_k₀ : ∀ x, k₀ ≤ shift x := fun x ↦ by
      have h0 : k₀ ≤ shift k_zero := ((hs_spec k_zero).2 (fun ⟨⟨r, hr⟩, _⟩ ↦
        hk_zero_min r (Set.mem_univ r) hr)).1
      exact h0.trans (hs_strict.monotone (hbase_le x))
    have hs_cof : ∀ k, ∃ x, k ≤ shift x := fun k ↦ by
      obtain ⟨y, hky, hy_min⟩ := exists_succ_in_toType hδ_reg k
      have hynlim : ¬ ((Set.Iio y).Nonempty ∧ Order.IsSuccLimit y) := fun ⟨_, hylim⟩ ↦ by
        obtain ⟨z, hkz, hzy⟩ := (Order.isLimitElement_iff_isSuccLimit.mpr hylim).2 k hky
        exact (hy_min z hzy).not_gt hkz
      exact ⟨y, hky.le.trans ((hs_spec y).2 hynlim).2.1⟩
    exact ⟨shift, hs_strict, hs_ge_k₀, hs_cof, fun x h1 h2 ↦ (hs_spec x).1 h1 h2⟩
  have hη_chain_props : ∀ (ρ : Cardinal.{u}) (hρ : ρ ∈ pcfSet a) (k₀ : δ.ord.ToType),
      enc ρ hρ ∈ (seq k₀).val.2.2.2 →
      ∃ shift : δ.ord.ToType → δ.ord.ToType,
        StrictMono shift ∧ (∀ x, k₀ ≤ shift x) ∧ (∀ k, ∃ x, k ≤ shift x) ∧
        StrictMono (fun x ↦ (seq (shift x)).val.2.1 ρ hρ) ∧
        (∀ x, (Set.Iio x).Nonempty → Order.IsSuccLimit x →
          IsLUB (Set.range fun y : Set.Iio x ↦ (seq (shift y.val)).val.2.1 ρ hρ)
            ((seq (shift x)).val.2.1 ρ hρ)) ∧
        IsLUB (Set.range fun x ↦ (seq (shift x)).val.2.1 ρ hρ) (η_δ ρ hρ) := fun ρ hρ k₀ hρk₀ ↦ by
    obtain ⟨shift, hs_strict, hs_ge, hs_cof, hs_cont⟩ := htail_iso k₀
    have hstrict_η : StrictMono (fun x ↦ (seq (shift x)).val.2.1 ρ hρ) := fun x y hxy ↦ by
      obtain ⟨k', hsk', hk'_max, hsp⟩ := hseq_succ (shift x)
      have hρ_sx : enc ρ hρ ∈ (seq (shift x)).val.2.2.2 := (hmono (hs_ge x)).2.2.2 hρk₀
      have hlt1 : (seq (shift x)).val.2.1 ρ hρ < (seq k').val.2.1 ρ hρ :=
        (hsp.2.2.2.1 ρ hρ hρ_sx).1
      have hle2 : k' ≤ shift y := by
        by_contra hgt
        exact (hk'_max (shift y) (not_le.mp hgt)).not_gt (hs_strict hxy)
      exact hlt1.trans_le ((hmono hle2).2.1 ρ hρ)
    have hcont_η : ∀ x, (Set.Iio x).Nonempty → Order.IsSuccLimit x →
        IsLUB (Set.range fun y : Set.Iio x ↦ (seq (shift y.val)).val.2.1 ρ hρ)
          ((seq (shift x)).val.2.1 ρ hρ) := fun x hne hlim ↦ by
      have hslub := hs_cont x hne hlim
      have hne_sx : (Set.Iio (shift x)).Nonempty := by
        obtain ⟨y, hyx⟩ := hne
        exact ⟨shift y, hs_strict hyx⟩
      have hlim_sx : Order.IsSuccLimit (shift x) :=
        Order.isLimitElement_iff_isSuccLimit.mp ⟨hne_sx, fun r hr ↦ by
          have hnotub : ¬ r ∈ upperBounds (Set.range fun y : Set.Iio x ↦ shift y.val) :=
            fun hub ↦ hr.not_ge (hslub.2 hub)
          rw [upperBounds, Set.mem_ofPred_eq] at hnotub
          push Not at hnotub
          obtain ⟨_, ⟨y, rfl⟩, hlt_r⟩ := hnotub
          exact ⟨shift y.val, hlt_r, hs_strict y.property⟩⟩
      have hL := (hseq_lim (shift x) hne_sx hlim_sx).2.1 ρ hρ
      refine ⟨?_, fun u hu ↦ hL.2 ?_⟩
      · rintro _ ⟨y, rfl⟩
        exact (hmono (hs_strict y.property).le).2.1 ρ hρ
      · rintro _ ⟨⟨r, hr⟩, rfl⟩
        have hnotub : ¬ r ∈ upperBounds (Set.range fun y : Set.Iio x ↦ shift y.val) :=
          fun hub ↦ hr.not_ge (hslub.2 hub)
        rw [upperBounds, Set.mem_ofPred_eq] at hnotub
        push Not at hnotub
        obtain ⟨_, ⟨y, rfl⟩, hlt_r⟩ := hnotub
        exact ((hmono hlt_r.le).2.1 ρ hρ).trans (hu (Set.mem_range_self y))
    have hlub_η : IsLUB (Set.range fun x ↦ (seq (shift x)).val.2.1 ρ hρ) (η_δ ρ hρ) := by
      refine ⟨?_, fun u hu ↦ (hη_δ_lub ρ hρ).2 ?_⟩
      · rintro _ ⟨x, rfl⟩
        exact (hη_δ_lub ρ hρ).1 (Set.mem_range_self (shift x))
      · rintro _ ⟨k, rfl⟩
        obtain ⟨x, hkx⟩ := hs_cof k
        exact ((hmono hkx).2.1 ρ hρ).trans (hu (Set.mem_range_self x))
    exact ⟨shift, hs_strict, hs_ge, hs_cof, hstrict_η, hcont_η, hlub_η⟩
  -- Step 6: Lemma 24 on `a` for every `lamSeq ξ`.
  let b_gen : θ.ord.ToType → Set ι := fun ξ ↦
    {i : ι | clubMinSup (f_a (lamSeq ξ) (hmem ξ)) (η_δ (lamSeq ξ) (hmem ξ)) i = χ_δ i}
  have hb_gen_props : ∀ ξ : θ.ord.ToType,
      Order.cof (Set.Iio (η_δ (lamSeq ξ) (hmem ξ))) = δ ∧
      (∀ i, clubMinSup (f_a (lamSeq ξ) (hmem ξ)) (η_δ (lamSeq ξ) (hmem ξ)) i ≤ χ_δ i) ∧
      IsPcfGenerator a (lamSeq ξ) (b_gen ξ) := fun ξ ↦ by
    have hρk₀ : enc (lamSeq ξ) (hmem ξ) ∈ (seq k_zero).val.2.2.2 := by
      rw [hseq_zero]; exact Or.inl (Set.mem_range_self ξ)
    obtain ⟨shift, hs_strict, hs_ge, hs_cof, hη_strict, hη_cont, hη_lub⟩ :=
      hη_chain_props (lamSeq ξ) (hmem ξ) k_zero hρk₀
    have hχ_lub_s : ∀ i, IsLUB (Set.range fun x ↦ (seq (shift x)).val.1 i) (χ_δ i) := fun i ↦ by
      refine ⟨?_, fun u hu ↦ (hχ_δ_lub i).2 ?_⟩
      · rintro _ ⟨x, rfl⟩; exact (hχ_δ_lub i).1 (Set.mem_range_self (shift x))
      · rintro _ ⟨k, rfl⟩
        obtain ⟨x, hkx⟩ := hs_cof k
        exact ((hmono hkx).1 i).trans (hu (Set.mem_range_self x))
    have hdec_ξ : dec (enc (lamSeq ξ) (hmem ξ)) = lamSeq ξ := hdec_enc (lamSeq ξ) (hmem ξ)
    have hcongr_ga : ∀ (ρ₁ ρ₂ : Cardinal.{u}) (_ : ρ₁ = ρ₂) (h₁ : ρ₁ ∈ pcfSet a)
        (h₂ : ρ₂ ∈ pcfSet a) (i : ι), g_a ρ₁ h₁ i = g_a ρ₂ h₂ i := by
      rintro _ _ rfl _ _ _; rfl
    have hcongr_fa : ∀ (ρ₁ ρ₂ : Cardinal.{u}) (_ : ρ₁ = ρ₂) (h₁ : ρ₁ ∈ pcfSet a)
        (h₂ : ρ₂ ∈ pcfSet a) (k : δ.ord.ToType) (i : ι),
        f_a ρ₁ h₁ ((seq k).val.2.1 ρ₁ h₁) i = f_a ρ₂ h₂ ((seq k).val.2.1 ρ₂ h₂) i := by
      rintro _ _ rfl _ _ _ _; rfl
    have h1 := isPcfGenerator_clubMinSup_eq ha hδ_reg hδ_unc hι_lt_δ hδ_lt_a (hmem ξ)
      (hB_a (lamSeq ξ) (hmem ξ)) (hf_a (lamSeq ξ) (hmem ξ)) (hg_a (lamSeq ξ) (hmem ξ))
      (fun x₁ x₂ hx i ↦ (hmono (hs_strict.monotone hx)).1 i) hχ_lub_s
      hη_strict hη_cont hη_lub
      (fun i ↦ by
        obtain ⟨k', _, _, hsp⟩ := hseq_succ k_zero
        have hg1 := (hsp.2.1 i (enc (lamSeq ξ) (hmem ξ)) hρk₀).1
        rw [hcongr_ga _ _ hdec_ξ _ (hmem ξ) i] at hg1
        exact hg1.trans_le ((hχ_δ_lub i).1 (Set.mem_range_self k')))
      (fun x ↦ by
        obtain ⟨k', hsk', _, hsp⟩ := hseq_succ (shift x)
        obtain ⟨x', hx'⟩ := hs_cof k'
        have hxx' : x < x' := hs_strict.lt_iff_lt.mp (hsk'.trans_le hx')
        have hρ_sx : enc (lamSeq ξ) (hmem ξ) ∈ (seq (shift x)).val.2.2.2 :=
          (hmono (hs_ge x)).2.2.2 hρk₀
        refine ⟨x', hxx', fun i ↦ ?_⟩
        have hf1 := (hsp.2.1 i (enc (lamSeq ξ) (hmem ξ)) hρ_sx).2
        rw [hcongr_fa _ _ hdec_ξ _ (hmem ξ) (shift x) i] at hf1
        exact hf1.trans_le ((hmono hx').1 i))
      (fun x ↦ by
        obtain ⟨k', hsk', _, hsp⟩ := hseq_succ (shift x)
        obtain ⟨x', hx'⟩ := hs_cof k'
        have hxx' : x < x' := hs_strict.lt_iff_lt.mp (hsk'.trans_le hx')
        have hρ_sx : enc (lamSeq ξ) (hmem ξ) ∈ (seq (shift x)).val.2.2.2 :=
          (hmono (hs_ge x)).2.2.2 hρk₀
        obtain ⟨β, hβ_lt, hβ_dom⟩ := (hsp.2.2.2.1 (lamSeq ξ) (hmem ξ) hρ_sx).2.1
        exact ⟨x', β, hxx', hβ_lt.trans_le ((hmono hx').2.1 (lamSeq ξ) (hmem ξ)), hβ_dom⟩)
    exact ⟨h1.1, h1.2.1, h1.2.2.1⟩
  -- Step 7: Lemma 26 on `c ξ` for fixed `ξ : θ.ord.ToType`.
  have hdecomp : ∀ ξ : θ.ord.ToType,
      ∃ (L : Spec ξ) (k_L : δ.ord.ToType),
        (∀ q ∈ L, dec q.2 ∈ pcfSet (c ξ) ∧ q.1 ∈ (seq k_L).val.2.2.1 ξ ∧
          q.2 ∈ (seq k_L).val.2.2.2) ∧
        ∀ (hvalid : ∀ q ∈ L, dec q.2 ∈ pcfSet (c ξ)) (ζ : Set.Iio ξ),
          evalTuple ξ L (fun r ↦ η_δ (dec (L.get r).2)
            (hc_pcf_sub ξ (hvalid (L.get r) (List.get_mem L r)))) ζ =
            η_δ (lamSeq ζ.val) (hmem ζ.val) := fun ξ ↦ by
    have hcongr_gc : ∀ (ρ₁ ρ₂ : Cardinal.{u}) (_ : ρ₁ = ρ₂) (h₁ : ρ₁ ∈ pcfSet (c ξ))
        (h₂ : ρ₂ ∈ pcfSet (c ξ)) (ζ : Set.Iio ξ), g_c ξ ρ₁ h₁ ζ = g_c ξ ρ₂ h₂ ζ := by
      rintro _ _ rfl _ _ _; rfl
    have hcongr_fc : ∀ (ρ₁ ρ₂ : Cardinal.{u}) (_ : ρ₁ = ρ₂) (h₁ : ρ₁ ∈ pcfSet (c ξ))
        (h₂ : ρ₂ ∈ pcfSet (c ξ)) (k : δ.ord.ToType) (ζ : Set.Iio ξ),
        f_c ξ ρ₁ h₁ ((seq k).val.2.1 ρ₁ (hc_pcf_sub ξ h₁)) ζ =
        f_c ξ ρ₂ h₂ ((seq k).val.2.1 ρ₂ (hc_pcf_sub ξ h₂)) ζ := by
      rintro _ _ rfl _ _ _ _; rfl
    have hL24_c : ∀ (τ : Cardinal.{u}) (hτc : τ ∈ pcfSet (c ξ)) (k₀ : δ.ord.ToType),
        enc τ (hc_pcf_sub ξ hτc) ∈ (seq k₀).val.2.2.2 →
        Order.cof (Set.Iio (η_δ τ (hc_pcf_sub ξ hτc))) = δ ∧
        ∃ (m j : δ.ord.ToType), k₀ ≤ m ∧ m < j ∧
          {ζ : Set.Iio ξ | (seq m).val.2.1 (lamSeq ζ.val) (hmem ζ.val) <
              f_c ξ τ hτc ((seq j).val.2.1 τ (hc_pcf_sub ξ hτc)) ζ} ⊆
            {ζ : Set.Iio ξ | clubMinSup (f_c ξ τ hτc) (η_δ τ (hc_pcf_sub ξ hτc)) ζ =
              η_δ (lamSeq ζ.val) (hmem ζ.val)} ∧
          IsPcfGenerator (c ξ) τ
            {ζ : Set.Iio ξ | (seq m).val.2.1 (lamSeq ζ.val) (hmem ζ.val) <
              f_c ξ τ hτc ((seq j).val.2.1 τ (hc_pcf_sub ξ hτc)) ζ} := fun τ hτc k₀ hτk₀ ↦ by
      have hτa : τ ∈ pcfSet a := hc_pcf_sub ξ hτc
      have hdec_τ : dec (enc τ hτa) = τ := hdec_enc τ hτa
      obtain ⟨shift, hs_strict, hs_ge, hs_cof, hη_strict, hη_cont, hη_lub⟩ :=
        hη_chain_props τ hτa k₀ hτk₀
      have hχc_lub : ∀ ζ : Set.Iio ξ,
          IsLUB (Set.range fun x ↦ (seq (shift x)).val.2.1 (lamSeq ζ.val) (hmem ζ.val))
            (η_δ (lamSeq ζ.val) (hmem ζ.val)) := fun ζ ↦ by
        refine ⟨?_, fun u hu ↦ (hη_δ_lub (lamSeq ζ.val) (hmem ζ.val)).2 ?_⟩
        · rintro _ ⟨x, rfl⟩
          exact (hη_δ_lub (lamSeq ζ.val) (hmem ζ.val)).1 (Set.mem_range_self (shift x))
        · rintro _ ⟨k, rfl⟩
          obtain ⟨x, hkx⟩ := hs_cof k
          exact ((hmono hkx).2.1 (lamSeq ζ.val) (hmem ζ.val)).trans (hu (Set.mem_range_self x))
      have h24 := isPcfGenerator_clubMinSup_eq (hc_prog ξ) hδ_reg hδ_unc
        ((hc_card ξ).trans_lt hι_lt_δ) (hc_δ_lt ξ) hτc
        (hB_c ξ τ hτc) (hf_c ξ τ hτc) (hg_c ξ τ hτc)
        (fun x₁ x₂ hx ζ ↦ (hmono (hs_strict.monotone hx)).2.1 (lamSeq ζ.val) (hmem ζ.val)) hχc_lub
        hη_strict hη_cont hη_lub
        (fun ζ ↦ by
          obtain ⟨k', _, _, hsp⟩ := hseq_succ k₀
          have hζΛ : enc (lamSeq ζ.val) (hmem ζ.val) ∈ (seq k₀).val.2.2.2 :=
            (hmono (hbase_le k₀)).2.2.2 (by rw [hseq_zero]; exact Or.inl (Set.mem_range_self ζ.val))
          have h1 := ((hsp.2.2.2.1 (lamSeq ζ.val) (hmem ζ.val) hζΛ).2.2.1 ξ ζ rfl
            (enc τ hτa) hτk₀ (hdec_τ.symm ▸ hτc)).1
          rw [hcongr_gc _ _ hdec_τ _ hτc ζ] at h1
          exact h1.trans_le ((hη_δ_lub (lamSeq ζ.val) (hmem ζ.val)).1 (Set.mem_range_self k')))
        (fun x ↦ by
          obtain ⟨k', hsk', _, hsp⟩ := hseq_succ (shift x)
          obtain ⟨x', hx'⟩ := hs_cof k'
          have hxx' : x < x' := hs_strict.lt_iff_lt.mp (hsk'.trans_le hx')
          have hτ_sx : enc τ hτa ∈ (seq (shift x)).val.2.2.2 := (hmono (hs_ge x)).2.2.2 hτk₀
          refine ⟨x', hxx', fun ζ ↦ ?_⟩
          have hζΛ : enc (lamSeq ζ.val) (hmem ζ.val) ∈ (seq (shift x)).val.2.2.2 :=
            (hmono (hbase_le (shift x))).2.2.2 (by
              rw [hseq_zero]; exact Or.inl (Set.mem_range_self ζ.val))
          have h1 := ((hsp.2.2.2.1 (lamSeq ζ.val) (hmem ζ.val) hζΛ).2.2.1 ξ ζ rfl
            (enc τ hτa) hτ_sx (hdec_τ.symm ▸ hτc)).2
          rw [hcongr_fc _ _ hdec_τ _ hτc (shift x) ζ] at h1
          exact h1.trans_le ((hmono hx').2.1 (lamSeq ζ.val) (hmem ζ.val)))
        (fun x ↦ by
          obtain ⟨k', hsk', _, hsp⟩ := hseq_succ (shift x)
          obtain ⟨x', hx'⟩ := hs_cof k'
          have hxx' : x < x' := hs_strict.lt_iff_lt.mp (hsk'.trans_le hx')
          have hτ_sx : enc τ hτa ∈ (seq (shift x)).val.2.2.2 := (hmono (hs_ge x)).2.2.2 hτk₀
          obtain ⟨β, hβ_lt, hβ_dom⟩ := (hsp.2.2.2.1 τ hτa hτ_sx).2.2.2.1 ξ hτc
          exact ⟨x', β, hxx', hβ_lt.trans_le ((hmono hx').2.1 τ hτa), hβ_dom⟩)
      obtain ⟨x₀, hx₀⟩ := h24.2.2.2
      obtain ⟨x_j, hx₀j, hsub, hgen⟩ := hx₀ x₀ le_rfl
      exact ⟨h24.1, shift x₀, shift x_j, hs_ge x₀, hs_strict hx₀j, hsub, hgen⟩
    have haux : ∀ (n : Cardinal.{u}) (t : Set (Set.Iio ξ)) (k_t : δ.ord.ToType),
        t ∈ (seq k_t).val.2.2.1 ξ → (∀ ρ ∈ pcfSetOn (c ξ) t, ρ ≤ n) →
        ∃ (L : Spec ξ) (k_L : δ.ord.ToType),
          (∀ q ∈ L, q.1 ⊆ t ∧ dec q.2 ∈ pcfSet (c ξ) ∧
            q.1 ∈ (seq k_L).val.2.2.1 ξ ∧ q.2 ∈ (seq k_L).val.2.2.2) ∧
          (∀ ζ ∈ t, ∃ r : Fin L.length, ζ ∈ (L.get r).1) ∧
          ∀ (hvalid : ∀ q ∈ L, dec q.2 ∈ pcfSet (c ξ)) (ζ : Set.Iio ξ), ζ ∈ t →
            evalTuple ξ L (fun r ↦ η_δ (dec (L.get r).2)
              (hc_pcf_sub ξ (hvalid (L.get r) (List.get_mem L r)))) ζ =
              η_δ (lamSeq ζ.val) (hmem ζ.val) := by
      intro n
      induction n using WellFoundedLT.induction with
      | ind n ih =>
        intro t k_t ht hmax_le
        by_cases hte : t = ∅
        · exact ⟨[], k_t, fun _ h ↦ False.elim (List.not_mem_nil h),
            fun _ h ↦ False.elim (by rw [hte] at h; exact h),
            fun _ _ h ↦ False.elim (by rw [hte] at h; exact h)⟩
        · obtain ⟨τ, hτ_mem, hτ_max⟩ := hmax_c ξ t (Set.ne_empty_iff_nonempty.mp hte)
          have hτ_le : τ ≤ n := hmax_le τ hτ_mem
          have hτc : τ ∈ pcfSet (c ξ) :=
            pcfSetOn_univ (c ξ) ▸ pcfSetOn_mono (Set.subset_univ t) hτ_mem
          have hτa : τ ∈ pcfSet a := hc_pcf_sub ξ hτc
          have hdec_τ : dec (enc τ hτa) = τ := hdec_enc τ hτa
          obtain ⟨k₁, _, _, hsp₁⟩ := hseq_succ k_t
          have ht₁ : t ∈ (seq k₁).val.2.2.1 ξ := hsp₁.2.2.2.2.1 ξ ht
          have hτ₁ : enc τ hτa ∈ (seq k₁).val.2.2.2 :=
            hsp₁.2.2.2.2.2.2.2 ξ t ht₁ τ hτa ⟨hτ_mem, hτ_max⟩
          obtain ⟨hcof_τ, m, j, hk₁m, hmj, hG_sub, hG_gen⟩ := hL24_c τ hτc k₁ hτ₁
          let G : Set (Set.Iio ξ) := {ζ : Set.Iio ξ | (seq m).val.2.1 (lamSeq ζ.val) (hmem ζ.val) <
            f_c ξ τ hτc ((seq j).val.2.1 τ hτa) ζ}
          let t' : Set (Set.Iio ξ) := {ζ : Set.Iio ξ | ζ ∈ t ∧
            ¬ (seq m).val.2.1 (lamSeq ζ.val) (hmem ζ.val) < f_c ξ τ hτc ((seq j).val.2.1 τ hτa) ζ}
          obtain ⟨k₂, hjk₂, _, hsp₂⟩ := hseq_succ j
          have ht_j : t ∈ (seq j).val.2.2.1 ξ := (hmono (hk₁m.trans hmj.le)).2.2.1 ξ ht₁
          have hτ_j : enc τ hτa ∈ (seq j).val.2.2.2 := (hmono (hk₁m.trans hmj.le)).2.2.2 hτ₁
          have ht'_mem : t' ∈ (seq k₂).val.2.2.1 ξ := by
            have h1 := hsp₂.2.2.2.2.2.1 ξ t ht_j ⟨m, hmj.trans hjk₂⟩ ⟨j, hjk₂⟩
              (enc τ hτa) hτ_j (hdec_τ.symm ▸ hτc)
            have hset_eq : {ζ : Set.Iio ξ | ζ ∈ t ∧
                ¬ (seq m).val.2.1 (lamSeq ζ.val) (hmem ζ.val) <
                  f_c ξ (dec (enc τ hτa)) (hdec_τ.symm ▸ hτc)
                    ((seq j).val.2.1 (dec (enc τ hτa)) ((seq j).property.2.1
                        (enc τ hτa) hτ_j)) ζ} = t' := by
              ext ζ
              simp only [t', Set.mem_ofPred_eq, hcongr_fc _ _ hdec_τ (hdec_τ.symm ▸ hτc) hτc j ζ]
            exact hset_eq ▸ h1
          have ht'_lt_id : t' ∈ pcfLtIdeal (c ξ) τ := by
            have ht_le : t ∈ pcfLeIdeal (c ξ) τ := mem_pcfLeIdeal_iff_pcfSetOn.mpr hτ_max
            obtain ⟨C, hC_lt, ht_sub⟩ := hG_gen.mem_pcfLeIdeal_iff.mp ht_le
            exact (pcfLtIdeal (c ξ) τ).lower
              (fun ζ ⟨hζt, hζnG⟩ ↦ (ht_sub hζt).resolve_right hζnG) hC_lt
          -- Helper: evaluating `fStarGen` at an index `r` whose `dec` equals `τ`.
          have heval_at_τ : ∀ (p_τ : PcfIdx) (hp_eq : dec p_τ = τ) (hp_c : dec p_τ ∈ pcfSet (c ξ))
              (ζ : Set.Iio ξ), ζ ∈ G →
              fStarGen δ (f_c ξ (dec p_τ) hp_c) (η_δ (dec p_τ) (hc_pcf_sub ξ hp_c)) ζ =
                η_δ (lamSeq ζ.val) (hmem ζ.val) := fun p_τ hp_eq hp_c ζ hζG ↦ by
            revert hp_c
            rw [hp_eq]
            intro hp_c
            rw [fStarGen_eq_clubMinSup _ hcof_τ]
            exact hG_sub hζG
          by_cases ht'e : t' = ∅
          · let L : Spec ξ := [(t, enc τ hτa)]
            refine ⟨L, k₂, ?_, ?_, ?_⟩
            · intro q hq
              rw [List.mem_singleton] at hq
              subst hq
              exact ⟨Set.Subset.rfl, hdec_τ.symm ▸ hτc,
                (hmono hjk₂.le).2.2.1 ξ ht_j, (hmono hjk₂.le).2.2.2 hτ_j⟩
            · intro ζ hζt
              exact ⟨⟨0, by simp [L]⟩, hζt⟩
            · intro hvalid ζ hζt
              have hζG : ζ ∈ G := by
                by_contra hnot
                exact Set.notMem_empty ζ (ht'e ▸ (⟨hζt, hnot⟩ : ζ ∈ t'))
              dsimp only [evalTuple]
              have hne : (Finset.univ.filter fun r : Fin L.length ↦ ζ ∈ (L.get r).1).Nonempty :=
                ⟨⟨0, by simp [L]⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hζt⟩⟩
              rw [dite_eq_left_of_eq_true (eq_true hne)]
              let r₀ := (Finset.univ.filter fun r : Fin L.length ↦ ζ ∈ (L.get r).1).max' hne
              have hr0 : r₀ = ⟨0, by simp [L]⟩ :=
                Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ r₀.isLt))
              have hρ0 : dec (L.get r₀).2 ∈ pcfSet (c ξ) := hvalid (L.get r₀) (List.get_mem L r₀)
              rw [dite_eq_left_of_eq_true (eq_true hρ0)]
              have hdec0 : dec (L.get r₀).2 = τ := by rw [hr0]; exact hdec_τ
              exact heval_at_τ (L.get r₀).2 hdec0 hρ0 ζ hζG
          · obtain ⟨n', hn'_mem, hn'_max⟩ := hmax_c ξ t' (Set.ne_empty_iff_nonempty.mp ht'e)
            have hn'_lt : n' < n :=
              (mem_pcfLtIdeal_iff_pcfSetOn.mp ht'_lt_id n' hn'_mem).trans_le hτ_le
            obtain ⟨L', k_L', hL'_mem, hL'_cov, hL'_eq⟩ := ih n' hn'_lt t' k₂ ht'_mem hn'_max
            let k_top := max k₂ k_L'
            let L : Spec ξ := (t, enc τ hτa) :: L'
            refine ⟨L, k_top, ?_, ?_, ?_⟩
            · intro q hq
              rcases List.mem_cons.mp hq with rfl | hq'
              · exact ⟨Set.Subset.rfl, hdec_τ.symm ▸ hτc,
                  (hmono (hjk₂.le.trans (le_max_left _ _))).2.2.1 ξ ht_j,
                  (hmono (hjk₂.le.trans (le_max_left _ _))).2.2.2 hτ_j⟩
              · obtain ⟨hsub, hpc, hS, hΛ⟩ := hL'_mem q hq'
                exact ⟨hsub.trans fun _ h ↦ h.1, hpc,
                  (hmono (le_max_right _ _)).2.2.1 ξ hS,
                  (hmono (le_max_right _ _)).2.2.2 hΛ⟩
            · intro ζ hζt
              exact ⟨⟨0, Nat.zero_lt_succ _⟩, hζt⟩
            · intro hvalid ζ hζt
              by_cases hζt' : ζ ∈ t'
              · obtain ⟨r₀, hr₀⟩ := hL'_cov ζ hζt'
                have hneL : (Finset.univ.filter fun r : Fin L.length ↦ ζ ∈ (L.get r).1).Nonempty :=
                  ⟨r₀.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀⟩⟩
                have hneL' :
                    (Finset.univ.filter fun r : Fin L'.length ↦ ζ ∈ (L'.get r).1).Nonempty :=
                  ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀⟩⟩
                let r_max := (Finset.univ.filter fun r : Fin L.length ↦ ζ ∈ (L.get r).1).max' hneL
                let r'_max :=
                  (Finset.univ.filter fun r : Fin L'.length ↦ ζ ∈ (L'.get r).1).max' hneL'
                have hreq : r_max = r'_max.succ := by
                  apply le_antisymm
                  · refine Finset.max'_le _ _ _ fun r hr ↦ ?_
                    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨q, rfl⟩
                    · exact Fin.zero_le _
                    · have hq : q ∈ Finset.univ.filter fun r : Fin L'.length ↦ ζ ∈ (L'.get r).1 :=
                        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
                      exact Fin.succ_le_succ_iff.mpr (Finset.le_max' _ q hq)
                  · exact Finset.le_max' _ r'_max.succ
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                        (Finset.mem_filter.mp (Finset.max'_mem _ hneL')).2⟩)
                have hvalid' : ∀ q ∈ L', dec q.2 ∈ pcfSet (c ξ) :=
                  fun q hq ↦ hvalid q (List.mem_cons_of_mem _ hq)
                have hprev := hL'_eq hvalid' ζ hζt'
                dsimp only [evalTuple] at hprev ⊢
                rw [dite_eq_left_of_eq_true (eq_true hneL)]
                rw [dite_eq_left_of_eq_true (eq_true hneL')] at hprev
                have hρ_max : dec (L.get r_max).2 ∈ pcfSet (c ξ) :=
                  hvalid (L.get r_max) (List.get_mem L r_max)
                have hρ'_max : dec (L'.get r'_max).2 ∈ pcfSet (c ξ) :=
                  hvalid' (L'.get r'_max) (List.get_mem L' r'_max)
                rw [dite_eq_left_of_eq_true (eq_true hρ_max)]
                rw [dite_eq_left_of_eq_true (eq_true hρ'_max)] at hprev
                have heq_p : (L.get r_max).2 = (L'.get r'_max).2 := by rw [hreq]; rfl
                have hcongr : ∀ (p₁ p₂ : PcfIdx) (hp : p₁ = p₂)
                    (h₁ : dec p₁ ∈ pcfSet (c ξ)) (h₂ : dec p₂ ∈ pcfSet (c ξ)),
                    fStarGen δ (f_c ξ (dec p₁) h₁) (η_δ (dec p₁) (hc_pcf_sub ξ h₁)) ζ =
                    fStarGen δ (f_c ξ (dec p₂) h₂) (η_δ (dec p₂) (hc_pcf_sub ξ h₂)) ζ := by
                  rintro p₁ p₂ rfl _ _; rfl
                exact (hcongr _ _ heq_p hρ_max hρ'_max).trans hprev
              · have hζG : ζ ∈ G := by
                  by_contra hnot; exact hζt' ⟨hζt, hnot⟩
                have hneL : (Finset.univ.filter fun r : Fin L.length ↦ ζ ∈ (L.get r).1).Nonempty :=
                  ⟨⟨0, Nat.zero_lt_succ _⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hζt⟩⟩
                let r_max := (Finset.univ.filter fun r : Fin L.length ↦ ζ ∈ (L.get r).1).max' hneL
                have hr0 : r_max = ⟨0, Nat.zero_lt_succ _⟩ := by
                  apply le_antisymm
                  · refine Finset.max'_le _ _ _ fun r hr ↦ ?_
                    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨q, rfl⟩
                    · exact le_rfl
                    · have hmem' : ζ ∈ (L'.get q).1 := (Finset.mem_filter.mp hr).2
                      exact False.elim (hζt' ((hL'_mem (L'.get q) (List.get_mem L' q)).1 hmem'))
                  · exact Fin.zero_le _
                dsimp only [evalTuple]
                rw [dite_eq_left_of_eq_true (eq_true hneL)]
                have hρ0 : dec (L.get r_max).2 ∈ pcfSet (c ξ) :=
                  hvalid (L.get r_max) (List.get_mem L r_max)
                rw [dite_eq_left_of_eq_true (eq_true hρ0)]
                have hdec0 : dec (L.get r_max).2 = τ := by rw [hr0]; exact hdec_τ
                exact heval_at_τ (L.get r_max).2 hdec0 hρ0 ζ hζG
    by_cases huniv : (Set.univ : Set (Set.Iio ξ)).Nonempty
    · obtain ⟨m', _, hm'_max⟩ := hmax_c ξ Set.univ huniv
      have hmem0 : (Set.univ : Set (Set.Iio ξ)) ∈ (seq k_zero).val.2.2.1 ξ := by
        rw [hseq_zero]; exact Set.mem_singleton _
      obtain ⟨L, k_L, hL_mem, _, hL_eq⟩ := haux m' Set.univ k_zero hmem0 hm'_max
      exact ⟨L, k_L, fun q hq ↦ ⟨(hL_mem q hq).2.1, (hL_mem q hq).2.2.1, (hL_mem q hq).2.2.2⟩,
        fun hvalid ζ ↦ hL_eq hvalid ζ (Set.mem_univ ζ)⟩
    · exact ⟨[], k_zero, fun _ h ↦ False.elim (List.not_mem_nil h),
        fun _ ζ ↦ False.elim (huniv ⟨ζ, Set.mem_univ ζ⟩)⟩
  -- Step 8: Show `b_gen ξ \ ⋃_{ζ < ξ} b_gen ζ` is nonempty for EVERY `ξ : θ.ord.ToType`!
  have hnew_elem : ∀ ξ : θ.ord.ToType, ∃ i : ι, i ∈ b_gen ξ ∧ ∀ ζ < ξ, i ∉ b_gen ζ := fun ξ ↦ by
    obtain ⟨L, k_L, hL_mem, hL_eq⟩ := hdecomp ξ
    have hL_valid : ∀ q ∈ L, dec q.2 ∈ pcfSet (c ξ) := fun q hq ↦ (hL_mem q hq).1
    obtain ⟨k', _, _, hsp⟩ := hseq_succ k_L
    have hξΛ : enc (lamSeq ξ) (hmem ξ) ∈ (seq k_L).val.2.2.2 := (hmono (hbase_le k_L)).2.2.2 (by
      rw [hseq_zero]; exact Or.inl (Set.mem_range_self ξ))
    have hβ₀_lt : βTuple ξ L < (seq k').val.2.1 (lamSeq ξ) (hmem ξ) :=
      (hsp.2.2.2.1 (lamSeq ξ) (hmem ξ) hξΛ).2.2.2.2 ξ rfl L
        (fun q hq ↦ ⟨(hL_mem q hq).2.1, (hL_mem q hq).2.2⟩)
    let αs : ∀ r : Fin L.length, (dec (L.get r).2).ord.ToType :=
      fun r ↦ η_δ (dec (L.get r).2) (hc_pcf_sub ξ (hL_valid (L.get r) (List.get_mem L r)))
    obtain ⟨β, hβ_lt, hβ_dom⟩ := hβTuple ξ L hL_valid αs
    have hβ_lt_δ : β < η_δ (lamSeq ξ) (hmem ξ) :=
      (hβ_lt.trans hβ₀_lt).trans_le ((hη_δ_lub (lamSeq ξ) (hmem ξ)).1 (Set.mem_range_self k'))
    obtain ⟨C, hC_club, hC_le⟩ := exists_isClub_forall_le_clubMinSup hδ_reg hδ_unc hι_lt_δ
      ha.isRegular hδ_lt_a (f_a (lamSeq ξ) (hmem ξ)) (hb_gen_props ξ).1
    have hβ'_ex : ∃ β' : Set.Iio (η_δ (lamSeq ξ) (hmem ξ)), β < β'.val := by
      have hnotub : ¬ β ∈ upperBounds (Set.range fun k : δ.ord.ToType ↦
          (seq k).val.2.1 (lamSeq ξ) (hmem ξ)) :=
        fun hub ↦ hβ_lt_δ.not_ge ((hη_δ_lub (lamSeq ξ) (hmem ξ)).2 hub)
      rw [upperBounds, Set.mem_ofPred_eq] at hnotub
      push Not at hnotub
      obtain ⟨_, ⟨k₁, rfl⟩, hlt_β⟩ := hnotub
      obtain ⟨k₂, _, _, hsp₂⟩ := hseq_succ k₁
      have hξk₁ : enc (lamSeq ξ) (hmem ξ) ∈ (seq k₁).val.2.2.2 := (hmono (hbase_le k₁)).2.2.2 (by
        rw [hseq_zero]; exact Or.inl (Set.mem_range_self ξ))
      exact ⟨⟨(seq k₁).val.2.1 (lamSeq ξ) (hmem ξ),
        (hsp₂.2.2.2.1 (lamSeq ξ) (hmem ξ) hξk₁).1.trans_le
          ((hη_δ_lub (lamSeq ξ) (hmem ξ)).1 (Set.mem_range_self k₂))⟩, hlt_β⟩
    obtain ⟨β', hββ'⟩ := hβ'_ex
    obtain ⟨α₁, hα₁C, hβ'α₁⟩ := hC_club.isCofinal β'
    have hβα₁ : β < α₁.val := hββ'.trans_le hβ'α₁
    have hinc := (isScaleOn_iff.mp (hf_a (lamSeq ξ) (hmem ξ))).1 hβα₁
    have hdiff_lt : b_gen ξ \ B_a (lamSeq ξ) (hmem ξ) ∈ pcfLtIdeal a (lamSeq ξ) := by
      have hsym := (hb_gen_props ξ).2.2.symmDiff_mem_pcfLtIdeal (hB_a (lamSeq ξ) (hmem ξ))
      rw [symmDiff_def] at hsym
      exact (pcfLtIdeal a (lamSeq ξ)).lower Set.subset_union_left hsym
    let bad : Set ι :=
      (b_gen ξ \ B_a (lamSeq ξ) (hmem ξ)) ∪
      ({i : ι | i ∈ B_a (lamSeq ξ) (hmem ξ) ∧
        ¬ gEval ξ (evalTuple ξ L αs) i < f_a (lamSeq ξ) (hmem ξ) β i} ∪
      {i : ι | i ∈ B_a (lamSeq ξ) (hmem ξ) ∧
        ¬ f_a (lamSeq ξ) (hmem ξ) β i < f_a (lamSeq ξ) (hmem ξ) α₁.val i})
    have hbad_lt : bad ∈ pcfLtIdeal a (lamSeq ξ) :=
      (pcfLtIdeal a (lamSeq ξ)).sup_mem hdiff_lt ((pcfLtIdeal a (lamSeq ξ)).sup_mem hβ_dom hinc)
    have hne : (b_gen ξ \ bad).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
      exact not_mem_pcfLtIdeal_of_isPcfGenerator ha (hmem ξ) (hb_gen_props ξ).2.2
        ((pcfLtIdeal a (lamSeq ξ)).lower hemp hbad_lt)
    obtain ⟨i, hi_b, hi_nbad⟩ := hne
    have hi_Ba : i ∈ B_a (lamSeq ξ) (hmem ξ) := by_contra fun h ↦ hi_nbad (Or.inl ⟨hi_b, h⟩)
    have h1 : gEval ξ (evalTuple ξ L αs) i < f_a (lamSeq ξ) (hmem ξ) β i :=
      by_contra fun h ↦ hi_nbad (Or.inr (Or.inl ⟨hi_Ba, h⟩))
    have h2 : f_a (lamSeq ξ) (hmem ξ) β i < f_a (lamSeq ξ) (hmem ξ) α₁.val i :=
      by_contra fun h ↦ hi_nbad (Or.inr (Or.inr ⟨hi_Ba, h⟩))
    have hg_lt : gEval ξ (evalTuple ξ L αs) i < χ_δ i :=
      (h1.trans h2).trans_le ((hC_le α₁ hα₁C i).trans_eq hi_b)
    refine ⟨i, hi_b, fun ζ hζξ hi_bζ ↦ ?_⟩
    have hle_g := hgEval_ge ξ (evalTuple ξ L αs) ⟨ζ, hζξ⟩ i
    rw [hL_eq hL_valid ⟨ζ, hζξ⟩, fStarGen_eq_clubMinSup _ (hb_gen_props ζ).1] at hle_g
    exact hg_lt.not_ge (hi_bζ.symm.trans_le hle_g)
  choose pick hpick_in hpick_new using hnew_elem
  have hpick_inj : Function.Injective pick := fun ξ₁ ξ₂ heq ↦ by
    rcases lt_trichotomy ξ₁ ξ₂ with hlt | rfl | hgt
    · exact False.elim (hpick_new ξ₂ ξ₁ hlt (heq ▸ hpick_in ξ₁))
    · rfl
    · exact False.elim (hpick_new ξ₁ ξ₂ hgt (heq.symm ▸ hpick_in ξ₂))
  exact (Order.lt_succ #ι).not_ge
    ((mk_ord_toType θ).symm.trans_le (Cardinal.mk_le_of_injective hpick_inj))

/-- **Shelah's Jumping Bound (Lemma 27)**: for any progressive regular family
`a : ι → Cardinal.{u}`, there is no sequence `lamSeq : (Order.succ #ι).ord.ToType → Cardinal.{u}`
in `pcfSet a` such that `∀ ξ, ∀ μ ∈ pcfSet (lamSeq ↾ Set.Iio ξ), μ < lamSeq ξ`. -/
theorem not_exists_strictly_jumping_pcf_seq {ι : Type u} {a : ι → Cardinal.{u}}
    (ha : IsProgressiveRegularFamily a)
    (lamSeq : (Order.succ #ι).ord.ToType → Cardinal.{u})
    (hmem : ∀ ξ, lamSeq ξ ∈ pcfSet a)
    (hjump : ∀ ξ, ∀ μ ∈ pcfSet (fun ζ : Set.Iio ξ ↦ lamSeq ζ.val), μ < lamSeq ξ) : False := by
  classical
  have hlam_strict : StrictMono lamSeq := fun ζ ξ hζξ ↦ by
    have hreg : (lamSeq ζ).IsRegular := isRegular_of_mem_pcfSet (hmem ζ)
    have hmem_c : lamSeq ζ ∈ pcfSet (fun x : Set.Iio ξ ↦ lamSeq x.val) :=
      mem_pcfSet_iff.mpr ⟨pure ⟨ζ, hζξ⟩,
        hasUltrafilterTrueCofinality_pure
          (fun x : Set.Iio ξ ↦ (isRegular_of_mem_pcfSet (hmem x.val)).pos) hreg⟩
    exact hjump ξ (lamSeq ζ) hmem_c
  by_cases hfin : #ι < ℵ₀
  · have : Finite ι := mk_lt_aleph0_iff.mp hfin
    have hex_i : ∀ ξ, ∃ i : ι, a i = lamSeq ξ := fun ξ ↦ by
      obtain ⟨U, hU⟩ := mem_pcfSet_iff.mp (hmem ξ)
      obtain ⟨i, rfl⟩ := Ultrafilter.eq_pure_of_finite U
      exact ⟨i, (hU.unique (hasUltrafilterTrueCofinality_pure ha.pos (ha.isRegular i))).symm⟩
    choose idx hidx using hex_i
    have hidx_inj : Function.Injective idx := fun _ _ h ↦
      hlam_strict.injective ((hidx _).symm.trans ((congrArg a h).trans (hidx _)))
    have hle : Order.succ #ι ≤ #ι :=
      (mk_ord_toType (Order.succ #ι)).symm.trans_le (Cardinal.mk_le_of_injective hidx_inj)
    exact (Order.lt_succ #ι).not_ge hle
  · have hinf : ℵ₀ ≤ #ι := not_lt.mp hfin
    let θ : Cardinal.{u} := Order.succ #ι
    let δ : Cardinal.{u} := Order.succ θ
    have hθ_reg : θ.IsRegular := Cardinal.isRegular_succ hinf
    have hδ_reg : δ.IsRegular := Cardinal.isRegular_succ hθ_reg.aleph0_le
    let S_big : Set ι := {i : ι | δ < a i}
    have hsmall_pcf : ∀ μ ∈ pcfSetOn a S_bigᶜ, μ ≤ δ := fun μ hμ ↦ by
      obtain ⟨U, hTU, hU⟩ := mem_pcfSetOn_iff.mp hμ
      have hsub : S_bigᶜ ⊆ {i : ι | a i = θ} ∪ {i : ι | a i = δ} := fun i hi ↦
        (Order.succ_le_of_lt (ha.card_lt i)).eq_or_lt.imp Eq.symm fun h1 ↦
          le_antisymm (not_lt.mp hi) (Order.succ_le_of_lt h1)
      rcases Ultrafilter.union_mem_iff.mp (U.sets_of_superset hTU hsub) with h1 | h2
      · exact (hU.unique (hasUltrafilterTrueCofinality_eq_const ha.pos hθ_reg
          (Order.lt_succ #ι) h1)).trans_le (Order.le_succ θ)
      · exact (hU.unique (hasUltrafilterTrueCofinality_eq_const ha.pos hδ_reg
          ((Order.lt_succ #ι).trans (Order.lt_succ θ)) h2)).le
    have : Nonempty θ.ord.ToType := nonempty_toType hθ_reg.pos
    have : NoMaxOrder θ.ord.ToType := Cardinal.noMaxOrder hθ_reg.aleph0_le
    obtain ⟨ξ₀⟩ := ‹Nonempty θ.ord.ToType›
    obtain ⟨ξ₁, h01⟩ := exists_gt ξ₀; obtain ⟨ξ₂, h12⟩ := exists_gt ξ₁
    have hξ₂_gt : ∀ ξ, ξ₂ ≤ ξ → δ < lamSeq ξ := fun ξ hle ↦
      ((Order.succ_le_of_lt ((Order.succ_le_of_lt
        (ha.card_lt_of_mem_pcfSet (hmem ξ₀))).trans_lt (hlam_strict h01))).trans_lt
        (hlam_strict h12)).trans_le (hlam_strict.monotone hle)
    have hstep_s : ∀ (x : θ.ord.ToType) (prev : ∀ y < x, θ.ord.ToType),
        ∃ u : θ.ord.ToType, ξ₂ ≤ u ∧ ∀ y (hyx : y < x), prev y hyx < u := fun x prev ↦ by
      obtain ⟨v, hv⟩ := exists_gt_of_card_lt hθ_reg (fun y : Set.Iio x ↦ prev y.val y.property)
        (mk_Iio_toType_lt x)
      exact ⟨max ξ₂ v, le_max_left _ _, fun y hyx ↦ (hv ⟨y, hyx⟩).trans_le (le_max_right _ _)⟩
    let stepS : ∀ x : θ.ord.ToType, (∀ y < x, θ.ord.ToType) → θ.ord.ToType :=
      fun x ih ↦ Classical.choose (hstep_s x ih)
    let shift : θ.ord.ToType → θ.ord.ToType := WellFounded.fix wellFounded_lt stepS
    have hs_spec : ∀ x : θ.ord.ToType, ξ₂ ≤ shift x ∧ ∀ y < x, shift y < shift x := fun x ↦ by
      have hfix : shift x = stepS x (fun y _ ↦ shift y) :=
        WellFounded.fix_eq wellFounded_lt stepS x
      rw [hfix]
      exact Classical.choose_spec (hstep_s x (fun y _ ↦ shift y))
    have hs_strict : StrictMono shift := fun x y hxy ↦ (hs_spec y).2 x hxy
    let a_big : S_big → Cardinal.{u} := fun i ↦ a i.val
    have ha_big : IsProgressiveRegularFamily a_big :=
      isProgressiveRegularFamily_iff.mpr fun i ↦
        ⟨ha.isRegular i.val, (Cardinal.mk_set_le S_big).trans_lt (ha.card_lt i.val)⟩
    have hpcf_big : pcfSet a_big = pcfSetOn a S_big := by
      rw [← pcfSetOn_univ, pcfSetOn_subtype_eq ha.pos S_big Set.univ, Subtype.coe_image_univ]
    have hmem_big : ∀ x : θ.ord.ToType, lamSeq (shift x) ∈ pcfSet a_big := fun x ↦ by
      rw [hpcf_big]
      have h1 : lamSeq (shift x) ∈ pcfSetOn a (S_bigᶜ ∪ S_big) := by
        rw [Set.compl_union_self, pcfSetOn_univ]; exact hmem (shift x)
      rw [pcfSetOn_union] at h1
      exact h1.resolve_left fun hsm ↦
        (hξ₂_gt (shift x) (hs_spec x).1).not_ge (hsmall_pcf _ hsm)
    have hjump_big : ∀ x : θ.ord.ToType,
        ∀ μ ∈ pcfSet (fun y : Set.Iio x ↦ lamSeq (shift y.val)), μ < lamSeq (shift x) :=
      fun x μ hμ ↦ hjump (shift x) μ (pcfSet_map_injective
        (f := fun z : Set.Iio (shift x) ↦ lamSeq z.val)
        (fun z ↦ (isRegular_of_mem_pcfSet (hmem z.val)).pos)
        (e := fun y : Set.Iio x ↦ (⟨shift y.val, hs_strict y.property⟩ : Set.Iio (shift x)))
        (fun _ _ h ↦ Subtype.ext (hs_strict.injective (congrArg Subtype.val h))) hμ)
    by_cases hfin_big : #S_big < ℵ₀
    · have : Finite S_big := mk_lt_aleph0_iff.mp hfin_big
      have hex_i : ∀ x : θ.ord.ToType, ∃ i : S_big, a_big i = lamSeq (shift x) := fun x ↦ by
        obtain ⟨U, hU⟩ := mem_pcfSet_iff.mp (hmem_big x)
        obtain ⟨i, rfl⟩ := Ultrafilter.eq_pure_of_finite U
        exact ⟨i, (hU.unique (hasUltrafilterTrueCofinality_pure ha_big.pos
          (ha_big.isRegular i))).symm⟩
      choose idx hidx using hex_i
      have hidx_inj : Function.Injective idx := fun _ _ h ↦
        hs_strict.injective (hlam_strict.injective
          ((hidx _).symm.trans ((congrArg a_big h).trans (hidx _))))
      have hle : θ ≤ #S_big :=
        (mk_ord_toType θ).symm.trans_le (Cardinal.mk_le_of_injective hidx_inj)
      exact (hfin_big.trans_le (hinf.trans (Order.le_succ #ι))).not_ge hle
    · have hinf_big : ℵ₀ ≤ #S_big := not_lt.mp hfin_big
      have hδ_big : ∀ i : S_big, Order.succ (Order.succ #S_big) < a_big i := fun i ↦
        (Order.succ_le_succ (Order.succ_le_succ (Cardinal.mk_set_le S_big))).trans_lt i.property
      have hθ_le : Order.succ #S_big ≤ θ := Order.succ_le_succ (Cardinal.mk_set_le S_big)
      let embθ : (Order.succ #S_big).ord.ToType → θ.ord.ToType := fun x ↦
        Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd x).val,
          (Ordinal.ToType.toOrd x).property.trans_le (Cardinal.ord_le_ord.mpr hθ_le)⟩
      have hembθ_strict : StrictMono embθ := fun _ _ hxy ↦
        Ordinal.ToType.mk.strictMono (Ordinal.ToType.mk.symm.strictMono hxy)
      exact not_exists_strictly_jumping_pcf_seq_of_two_succ_lt ha_big hinf_big hδ_big
        (fun x ↦ lamSeq (shift (embθ x))) (fun x ↦ hmem_big (embθ x)) fun x μ hμ ↦
        hjump_big (embθ x) μ (pcfSet_map_injective
          (f := fun z : Set.Iio (embθ x) ↦ lamSeq (shift z.val))
          (fun z ↦ (isRegular_of_mem_pcfSet (hmem (shift z.val))).pos)
          (e := fun y : Set.Iio x ↦ (⟨embθ y.val, hembθ_strict y.property⟩ : Set.Iio (embθ x)))
          (fun _ _ h ↦ Subtype.ext (hembθ_strict.injective (congrArg Subtype.val h))) hμ)

end JumpingBound
end PaperLib.SetTheory.Pcf
