/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Pcf.JumpingBound

import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Shelah's Progressive PCF Localization Theorem (Theorem 30)

Under standard Lean axioms, this module builds on `PaperLib.SetTheory.Pcf.JumpingBound` and
`PaperLib.SetTheory.Pcf.ProgressiveTransitivity` to prove Shelah's PCF Localization Theorem
(following S. Shelah, *Cardinal Arithmetic*, Chapters II and VIII, and S. Jackson's PCF lecture
notes, Theorem 30):

If `a : ι → Cardinal.{u}` is a progressive regular family and `b : κ → Cardinal.{u}` is an
injective family in `pcfSet a` bounded below every weakly inaccessible cardinal, then every
`lam ∈ pcfSet b` is witnessed on a subset `c : Set κ` with `#c ≤ #ι`
(`exists_subset_card_le_mem_pcfSetOn_of_subset_pcfSet`).

## References

* S. Shelah, *Cardinal Arithmetic* (1994), Oxford Logic Guides 29, Oxford University Press,
  Chapter II and Chapter VIII.
* S. Jackson, *Notes on pcf Theory* (unpublished lecture notes), Theorem 30.
-/

public section

open Cardinal Function Order Ordinal Set
open SetTheory.WadgeMeasurablePcfGen

universe u

namespace PaperLib.SetTheory.Pcf

section Localization

private lemma nonempty_toType {κ : Cardinal.{u}} (hκ : 0 < κ) : Nonempty κ.ord.ToType :=
  Cardinal.mk_ne_zero_iff.mp ((mk_ord_toType κ).symm ▸ hκ.ne')

private lemma mk_Iio_toType_lt {κ : Cardinal.{u}} (x : κ.ord.ToType) : #(Set.Iio x) < κ :=
  (Cardinal.mk_Iio_lt x (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq (mk_ord_toType κ)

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

/-- **Shelah's PCF Localization Theorem (Theorem 30)**: let `a : ι → Cardinal.{u}` be progressive
and let `b : κ → Cardinal.{u}` be an injective family in `pcfSet a` that is bounded below every
weakly inaccessible cardinal. Then for every `lam ∈ pcfSet b`, there exists a subset `c : Set κ`
with `#c ≤ #ι` such that `lam ∈ pcfSetOn b c`. -/
theorem exists_subset_card_le_mem_pcfSetOn_of_subset_pcfSet {ι κ : Type u}
    {a : ι → Cardinal.{u}} (ha : IsProgressiveRegularFamily a)
    {b : κ → Cardinal.{u}} (hb_inj : Function.Injective b) (hb_mem : ∀ j, b j ∈ pcfSet a)
    (hb_inacc : ∀ δ : Cardinal.{u}, δ.IsRegular → Order.IsSuccLimit δ →
      ∃ ν < δ, ∀ j, b j < δ → b j ≤ ν)
    {lam : Cardinal.{u}} (hlam : lam ∈ pcfSet b) :
    ∃ c : Set κ, #c ≤ #ι ∧ lam ∈ pcfSetOn b c := by
  classical
  have hb_sub : pcfSet b ⊆ pcfSet a :=
    pcfSet_subset_of_subset_pcfSet_of_bdd_inaccessible ha hb_inj hb_mem hb_inacc
  have hb_reg : ∀ j, (b j).IsRegular := fun j ↦ isRegular_of_mem_pcfSet (hb_mem j)
  have hι_ne : Nonempty ι := by
    obtain ⟨U, _⟩ := mem_pcfSet_iff.mp (hb_sub hlam)
    obtain ⟨i, _⟩ := U.nonempty_of_mem U.univ_sets
    exact ⟨i⟩
  by_cases hfin : #ι < ℵ₀
  · have : Finite ι := Cardinal.mk_lt_aleph0_iff.mp hfin
    have hex_i : ∀ j : κ, ∃ i : ι, a i = b j := fun j ↦ by
      obtain ⟨U, hU⟩ := mem_pcfSet_iff.mp (hb_mem j)
      obtain ⟨i, rfl⟩ := Ultrafilter.eq_pure_of_finite U
      exact ⟨i, (hU.unique (hasUltrafilterTrueCofinality_pure ha.pos (ha.isRegular i))).symm⟩
    choose idx hidx using hex_i
    have : Finite κ := Finite.of_injective idx fun _ _ h ↦
      hb_inj ((hidx _).symm.trans ((congrArg a h).trans (hidx _)))
    obtain ⟨U, hU⟩ := mem_pcfSet_iff.mp hlam
    obtain ⟨j₀, rfl⟩ := Ultrafilter.eq_pure_of_finite U
    have heq : lam = b j₀ :=
      hU.unique (hasUltrafilterTrueCofinality_pure (fun j ↦ (hb_reg j).pos) (hb_reg j₀))
    refine ⟨{j₀}, ?_, mem_pcfSetOn_iff.mpr ⟨pure j₀, Set.mem_singleton j₀, heq ▸
      hasUltrafilterTrueCofinality_pure (fun j ↦ (hb_reg j).pos) (hb_reg j₀)⟩⟩
    rw [Cardinal.mk_singleton]
    exact Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr hι_ne)
  · have hinf : ℵ₀ ≤ #ι := not_lt.mp hfin
    choose B_a hB_a using fun ρ (hρ : ρ ∈ pcfSet a) ↦
      exists_isPcfGenerator_of_isProgressiveRegularFamily ha hρ
    let bStar : ∀ ρ : Cardinal.{u}, ρ ∈ pcfSet a → Set κ :=
      fun ρ hρ ↦ {j : κ | b j ∈ pcfSetOn a (B_a ρ hρ)}
    have hbStar_gen : ∀ ρ (hρ : ρ ∈ pcfSet a), IsPcfGenerator b ρ (bStar ρ hρ) := fun ρ hρ ↦
      isPcfGenerator_pullback_of_subset_pcfSet ha hb_inj hb_mem hb_inacc B_a hB_a hρ
    have hmain : ∀ (ν : Cardinal.{u}) (S : Set κ), ν ∈ pcfSetOn b S →
        ∃ c : Set κ, c ⊆ S ∧ #c ≤ #ι ∧ ν ∈ pcfSetOn b c := by
      intro ν
      induction ν using WellFoundedLT.induction with
      | ind ν ih =>
        intro S hνS
        have hν_b : ν ∈ pcfSet b := pcfSetOn_univ b ▸ pcfSetOn_mono (Set.subset_univ S) hνS
        have hν_a : ν ∈ pcfSet a := hb_sub hν_b
        let S₁ : Set κ := S ∩ bStar ν hν_a
        have hνS₁ : ν ∈ pcfSetOn b S₁ := by
          obtain ⟨U, hSU, hU⟩ := mem_pcfSetOn_iff.mp hνS
          obtain ⟨ν', _, hν'_U, _, hU'⟩ :=
            hasUltrafilterTrueCofinality_pullback_eq_min ha hb_inj hb_mem hb_inacc B_a hB_a U
          have heq : ν = ν' := hU.unique hU'
          have hmem_bStar : bStar ν hν_a ∈ U := by subst heq; exact hν'_U
          exact mem_pcfSetOn_iff.mpr ⟨U, U.inter_sets hSU hmem_bStar, hU⟩
        have hS₁_le : ∀ μ ∈ pcfSetOn b S₁, μ ≤ ν := fun μ hμ ↦
          mem_pcfLeIdeal_iff_pcfSetOn.mp (hbStar_gen ν hν_a).mem_pcfLeIdeal μ
            (pcfSetOn_mono Set.inter_subset_right hμ)
        -- Universe-safe `belowSup T := sup (pcfSetOn b T ∩ Iio ν)` indexed over `ν.ord.ToType`.
        let belowSup : Set κ → Cardinal.{u} := fun T ↦
          ⨆ x : ν.ord.ToType,
            if (Ordinal.ToType.toOrd x).val.card ∈ pcfSetOn b T then
              (Ordinal.ToType.toOrd x).val.card
            else 0
        have hle_belowSup : ∀ (T : Set κ) (μ : Cardinal.{u}),
            μ ∈ pcfSetOn b T → μ < ν → μ ≤ belowSup T := fun T μ hμT hμν ↦ by
          let x : ν.ord.ToType := Ordinal.ToType.mk ⟨μ.ord, Cardinal.ord_lt_ord.mpr hμν⟩
          have hx_card : (Ordinal.ToType.toOrd x).val.card = μ := by
            simp only [x, OrderIso.symm_apply_apply, Cardinal.card_ord]
          have hval : (if (Ordinal.ToType.toOrd x).val.card ∈ pcfSetOn b T then
              (Ordinal.ToType.toOrd x).val.card else 0) = μ := by
            simp only [hx_card, hμT, ↓reduceIte]
          exact hval ▸ le_ciSup (Cardinal.bddAbove_of_small) x
        have hbelowSup_le : ∀ (T : Set κ) (ρ : Cardinal.{u}),
            (∀ μ ∈ pcfSetOn b T, μ < ν → μ ≤ ρ) → belowSup T ≤ ρ := fun T ρ hle ↦
          ciSup_le' fun x ↦ by
            split_ifs with hmem
            · have hlt : (Ordinal.ToType.toOrd x).val.card < ν := by
                by_contra! hge
                exact (Ordinal.ToType.toOrd x).property.not_ge (Cardinal.ord_le.mpr hge)
              exact hle _ hmem hlt
            · exact zero_le
        have hmin_ne :
            {ρ : Cardinal.{u} | ∃ T ⊆ S₁, ν ∈ pcfSetOn b T ∧ belowSup T = ρ}.Nonempty :=
          ⟨belowSup S₁, S₁, Set.Subset.rfl, hνS₁, rfl⟩
        set ν' : Cardinal.{u} := wellFounded_lt.min
          {ρ : Cardinal.{u} | ∃ T ⊆ S₁, ν ∈ pcfSetOn b T ∧ belowSup T = ρ} hmin_ne
        have hmin_mem := wellFounded_lt.min_mem
          {ρ : Cardinal.{u} | ∃ T ⊆ S₁, ν ∈ pcfSetOn b T ∧ belowSup T = ρ} hmin_ne
        obtain ⟨S₂, hS₂_sub, hνS₂, hS₂_sup⟩ : ∃ T ⊆ S₁, ν ∈ pcfSetOn b T ∧ belowSup T = ν' :=
          hmin_mem
        have hν'_min : ∀ T ⊆ S₁, ν ∈ pcfSetOn b T → ν' ≤ belowSup T := fun T hT hνT ↦
          le_of_not_gt (wellFounded_lt.not_lt_min
            {ρ : Cardinal.{u} | ∃ T ⊆ S₁, ν ∈ pcfSetOn b T ∧ belowSup T = ρ}
            ⟨T, hT, hνT, rfl⟩)
        have hν'_le_ν : ν' ≤ ν := hS₂_sup ▸ hbelowSup_le S₂ ν (fun _ _ hlt ↦ hlt.le)
        -- Remove `bStar ν'` if `ν' < ν` and `ν' ∈ pcfSetOn b S₂`.
        have hS₃_clean : ∃ S₃ ⊆ S₁, ν ∈ pcfSetOn b S₃ ∧ belowSup S₃ = ν' ∧
            (∀ μ ∈ pcfSetOn b S₃, μ < ν → μ < ν') := by
          by_cases hrem : ν' < ν ∧ ν' ∈ pcfSetOn b S₂
          · have hν'_a : ν' ∈ pcfSet a :=
              hb_sub (pcfSetOn_univ b ▸ pcfSetOn_mono (Set.subset_univ S₂) hrem.2)
            let S₃ : Set κ := S₂ \ bStar ν' hν'_a
            have hS₃_sub : S₃ ⊆ S₁ := Set.sdiff_subset.trans hS₂_sub
            have hνS₃ : ν ∈ pcfSetOn b S₃ := by
              have hpart : S₂ = (S₂ ∩ bStar ν' hν'_a) ∪ S₃ := by
                ext j; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, S₃]
                by_cases h : j ∈ bStar ν' hν'_a <;> tauto
              have h1 : ν ∈ pcfSetOn b ((S₂ ∩ bStar ν' hν'_a) ∪ S₃) := hpart ▸ hνS₂
              rw [pcfSetOn_union] at h1
              refine h1.resolve_left fun hleft ↦ hrem.1.not_ge ?_
              exact mem_pcfLeIdeal_iff_pcfSetOn.mp (hbStar_gen ν' hν'_a).mem_pcfLeIdeal ν
                (pcfSetOn_mono Set.inter_subset_right hleft)
            have hsup₃ : belowSup S₃ = ν' := by
              refine le_antisymm ?_ (hν'_min S₃ hS₃_sub hνS₃)
              exact hbelowSup_le S₃ ν' fun μ hμS₃ hμlt ↦
                hS₂_sup ▸ hle_belowSup S₂ μ (pcfSetOn_mono Set.sdiff_subset hμS₃) hμlt
            have hnot_ν' : ν' ∉ pcfSetOn b S₃ := fun hmem' ↦ by
              obtain ⟨U, hU₃, hU⟩ := mem_pcfSetOn_iff.mp hmem'
              obtain ⟨ρ', _, hρ'_U, _, hU'⟩ :=
                hasUltrafilterTrueCofinality_pullback_eq_min ha hb_inj hb_mem hb_inacc B_a hB_a U
              have heq : ν' = ρ' := hU.unique hU'
              have hmem_bS : bStar ν' hν'_a ∈ U := by subst heq; exact hρ'_U
              exact U.empty_notMem (by
                have hempty : S₃ ∩ bStar ν' hν'_a = ∅ := Set.sdiff_inter_self
                exact hempty ▸ U.inter_sets hU₃ hmem_bS)
            refine ⟨S₃, hS₃_sub, hνS₃, hsup₃, fun μ hμS₃ hμlt ↦ ?_⟩
            have hle : μ ≤ ν' := hsup₃ ▸ hle_belowSup S₃ μ hμS₃ hμlt
            exact hle.lt_of_ne fun heq ↦ hnot_ν' (heq ▸ hμS₃)
          · refine ⟨S₂, hS₂_sub, hνS₂, hS₂_sup, fun μ hμS₂ hμlt ↦ ?_⟩
            have hle : μ ≤ ν' := hS₂_sup ▸ hle_belowSup S₂ μ hμS₂ hμlt
            refine hle.lt_of_ne fun heq ↦ ?_
            rcases hν'_le_ν.lt_or_eq with hlt | heq'
            · exact hrem ⟨hlt, heq ▸ hμS₂⟩
            · exact hμlt.ne (heq.trans heq')
        obtain ⟨S₃, hS₃_sub, hνS₃, hsup₃, hlt_ν'⟩ := hS₃_clean
        by_cases hν'0 : ν' = 0
        · obtain ⟨U, hU₃, _⟩ := mem_pcfSetOn_iff.mp hνS₃
          obtain ⟨j₀, hj₀⟩ := U.nonempty_of_mem hU₃
          have hbj₀_mem : b j₀ ∈ pcfSetOn b S₃ := mem_pcfSetOn_iff.mpr
            ⟨pure j₀, hj₀, hasUltrafilterTrueCofinality_pure (fun j ↦ (hb_reg j).pos) (hb_reg j₀)⟩
          have hbj₀_eq : b j₀ = ν :=
            (hS₁_le (b j₀) (pcfSetOn_mono hS₃_sub hbj₀_mem)).eq_or_lt.resolve_right
              fun hlt ↦ not_lt_zero (hν'0 ▸ hlt_ν' (b j₀) hbj₀_mem hlt)
          refine ⟨{j₀}, Set.singleton_subset_iff.mpr (hS₃_sub hj₀).1, ?_, ?_⟩
          · rw [Cardinal.mk_singleton]; exact Cardinal.one_lt_aleph0.le.trans hinf
          · exact hbj₀_eq ▸ mem_pcfSetOn_iff.mpr ⟨pure j₀, Set.mem_singleton j₀,
              hasUltrafilterTrueCofinality_pure (fun j ↦ (hb_reg j).pos) (hb_reg j₀)⟩
        · have hcof_below : ∀ ρ < ν', ∃ μ ∈ pcfSetOn b S₃, ρ < μ ∧ μ < ν' := fun ρ hρ ↦ by
            by_contra! hall
            have hle : belowSup S₃ ≤ ρ := hbelowSup_le S₃ ρ fun μ hμS₃ hμlt ↦
              le_of_not_gt fun hρμ ↦ (hall μ hμS₃ hρμ).not_gt (hlt_ν' μ hμS₃ hμlt)
            exact hρ.not_ge (hsup₃ ▸ hle)
          let θ : Cardinal.{u} := Order.succ #ι
          let step : ∀ ξ : θ.ord.ToType, (∀ ζ < ξ, Option Cardinal.{u}) → Option Cardinal.{u} :=
            fun ξ prev ↦
              if hall : ∀ ζ (hζξ : ζ < ξ), (prev ζ hζξ).isSome then
                let f_prev : Set.Iio ξ → Cardinal.{u} := fun ζ ↦
                  (prev ζ.val ζ.property).get (hall ζ.val ζ.property)
                if hlt : ∃ ρ < ν', ∀ μ ∈ pcfSet f_prev, μ ≤ ρ then
                  some (Classical.choose (hcof_below (Classical.choose hlt)
                    (Classical.choose_spec hlt).1))
                else none
              else none
          let seq : θ.ord.ToType → Option Cardinal.{u} := WellFounded.fix wellFounded_lt step
          have hseq_eq : ∀ ξ, seq ξ = step ξ (fun ζ _ ↦ seq ζ) := fun ξ ↦
            WellFounded.fix_eq wellFounded_lt step ξ
          have hstops : ∃ ξ : θ.ord.ToType, (seq ξ).isNone := by
            by_contra! hall
            have hsome : ∀ ξ, (seq ξ).isSome := fun ξ ↦ by
              cases h : seq ξ with
              | none => exact False.elim (by simpa [h] using hall ξ)
              | some _ => rfl
            let lamSeq : θ.ord.ToType → Cardinal.{u} := fun ξ ↦ (seq ξ).get (hsome ξ)
            have hlam_spec : ∀ ξ : θ.ord.ToType,
                lamSeq ξ ∈ pcfSetOn b S₃ ∧ lamSeq ξ < ν' ∧
                ∀ μ ∈ pcfSet (fun ζ : Set.Iio ξ ↦ lamSeq ζ.val), μ < lamSeq ξ := fun ξ ↦ by
              have heq := hseq_eq ξ
              dsimp only [step] at heq
              have hall_ξ : ∀ ζ (hζξ : ζ < ξ), (seq ζ).isSome := fun ζ _ ↦ hsome ζ
              rw [dite_eq_left_of_eq_true (eq_true hall_ξ)] at heq
              by_cases hlt : ∃ ρ < ν',
                  ∀ μ ∈ pcfSet
                    (fun ζ : Set.Iio ξ ↦ (seq ζ.val).get (hall_ξ ζ.val ζ.property)),
                    μ ≤ ρ
              · rw [dite_eq_left_of_eq_true (eq_true hlt)] at heq
                have hval : lamSeq ξ = Classical.choose
                    (hcof_below (Classical.choose hlt) (Classical.choose_spec hlt).1) := by
                  simp only [lamSeq, heq, Option.get_some]
                have hsp := Classical.choose_spec
                  (hcof_below (Classical.choose hlt) (Classical.choose_spec hlt).1)
                refine ⟨hval ▸ hsp.1, hval ▸ hsp.2.2, fun μ hμ ↦ ?_⟩
                exact ((Classical.choose_spec hlt).2 μ hμ).trans_lt (hval ▸ hsp.2.1)
              · rw [dite_eq_right_of_eq_false (eq_false hlt)] at heq
                exact False.elim (by
                  have := hsome ξ; rw [heq] at this; exact Bool.false_ne_true this)
            exact not_exists_strictly_jumping_pcf_seq ha lamSeq
              (fun ξ ↦ hb_sub (pcfSetOn_univ b ▸ pcfSetOn_mono (Set.subset_univ S₃)
                (hlam_spec ξ).1))
              (fun ξ ↦ (hlam_spec ξ).2.2)
          obtain ⟨ξ₀, hξ₀_none, hξ₀_min⟩ :=
            wellFounded_lt.has_min {ξ : θ.ord.ToType | (seq ξ).isNone} hstops
          have hall_lt : ∀ ζ (hζ : ζ < ξ₀), (seq ζ).isSome := fun ζ hζ ↦ by
            have hnot : ¬ (seq ζ).isNone := fun h ↦ hξ₀_min ζ h hζ
            cases h : seq ζ with
            | none => exact False.elim (hnot (by simp [h]))
            | some _ => rfl
          let prev : Set.Iio ξ₀ → Cardinal.{u} := fun ζ ↦
            (seq ζ.val).get (hall_lt ζ.val ζ.property)
          have hprev_spec : ∀ ζ : Set.Iio ξ₀, prev ζ ∈ pcfSetOn b S₃ ∧ prev ζ < ν' := fun ζ ↦ by
            have heq := hseq_eq ζ.val
            dsimp only [step] at heq
            have hall_ζ : ∀ z (hz : z < ζ.val), (seq z).isSome :=
              fun z hz ↦ hall_lt z (hz.trans ζ.property)
            rw [dite_eq_left_of_eq_true (eq_true hall_ζ)] at heq
            by_cases hlt : ∃ ρ < ν',
                ∀ μ ∈ pcfSet
                  (fun z : Set.Iio ζ.val ↦ (seq z.val).get (hall_ζ z.val z.property)),
                  μ ≤ ρ
            · rw [dite_eq_left_of_eq_true (eq_true hlt)] at heq
              have hval : prev ζ = Classical.choose
                  (hcof_below (Classical.choose hlt) (Classical.choose_spec hlt).1) := by
                simp only [prev, heq, Option.get_some]
              have hsp := Classical.choose_spec
                (hcof_below (Classical.choose hlt) (Classical.choose_spec hlt).1)
              exact ⟨hval ▸ hsp.1, hval ▸ hsp.2.2⟩
            · rw [dite_eq_right_of_eq_false (eq_false hlt)] at heq
              exact False.elim (by
                have := hall_lt ζ.val ζ.property; rw [heq] at this; exact Bool.false_ne_true this)
          have hnot_bdd : ¬ ∃ ρ < ν', ∀ μ ∈ pcfSet prev, μ ≤ ρ := by
            intro hlt
            have heq := hseq_eq ξ₀
            dsimp only [step] at heq
            rw [dite_eq_left_of_eq_true (eq_true hall_lt),
              dite_eq_left_of_eq_true (eq_true hlt)] at heq
            change (seq ξ₀).isNone = true at hξ₀_none
            rw [heq] at hξ₀_none
            exact Bool.false_ne_true hξ₀_none
          have hprev_ne : Nonempty (Set.Iio ξ₀) := by
            by_contra hne
            have : IsEmpty (Set.Iio ξ₀) := not_nonempty_iff.mp hne
            refine hnot_bdd ⟨0, pos_iff_ne_zero.mpr hν'0, fun μ hμ ↦ ?_⟩
            obtain ⟨U, _⟩ := mem_pcfSet_iff.mp hμ
            exact False.elim (IsEmpty.false (U.nonempty_of_mem U.univ_sets).some)
          have hprev_card : #(Set.Iio ξ₀) ≤ #ι := Order.le_of_lt_succ (mk_Iio_toType_lt ξ₀)
          have hprev_prog : IsProgressiveRegularFamily prev :=
            isProgressiveRegularFamily_iff.mpr fun ζ ↦
              ⟨isRegular_of_mem_pcfSet (hb_sub (pcfSetOn_univ b ▸ pcfSetOn_mono (Set.subset_univ S₃)
                (hprev_spec ζ).1)),
                hprev_card.trans_lt (ha.card_lt_of_mem_pcfSet
                  (hb_sub (pcfSetOn_univ b ▸ pcfSetOn_mono (Set.subset_univ S₃)
                    (hprev_spec ζ).1)))⟩
          obtain ⟨μ_max, hμ_max_mem, hμ_max_ge⟩ :=
            exists_isGreatest_pcfSet_of_isProgressiveRegularFamily hprev_prog
          have hν'_le_max : ν' ≤ μ_max := by
            by_contra! hlt
            exact hnot_bdd ⟨μ_max, hlt, hμ_max_ge⟩
          choose c_ζ hc_ζ_sub hc_ζ_card hc_ζ_mem using fun ζ : Set.Iio ξ₀ ↦
            ih (prev ζ) ((hprev_spec ζ).2.trans_le hν'_le_ν) S₃ (hprev_spec ζ).1
          let c : Set κ := ⋃ ζ : Set.Iio ξ₀, c_ζ ζ
          have hc_sub_S₃ : c ⊆ S₃ := Set.iUnion_subset hc_ζ_sub
          have hc_card : #c ≤ #ι := by
            calc #c ≤ #(Set.Iio ξ₀) * ⨆ ζ : Set.Iio ξ₀, #(c_ζ ζ) := Cardinal.mk_iUnion_le _
              _ ≤ #ι * #ι := mul_le_mul' hprev_card (ciSup_le' hc_ζ_card)
              _ = #ι := Cardinal.mul_eq_self hinf
          let b_c : c → Cardinal.{u} := fun j ↦ b j.val
          have hb_c_prog : IsProgressiveRegularFamily b_c :=
            isProgressiveRegularFamily_iff.mpr fun j ↦
              ⟨hb_reg j.val, hc_card.trans_lt (ha.card_lt_of_mem_pcfSet (hb_mem j.val))⟩
          have hpcf_bc : pcfSet b_c = pcfSetOn b c := by
            rw [← pcfSetOn_univ, pcfSetOn_subtype_eq (fun j ↦ (hb_reg j).pos) c Set.univ,
              Subtype.coe_image_univ]
          have hprev_in_bc : ∀ ζ : Set.Iio ξ₀, prev ζ ∈ pcfSet b_c := fun ζ ↦ by
            rw [hpcf_bc]
            exact pcfSetOn_mono (Set.subset_iUnion c_ζ ζ) (hc_ζ_mem ζ)
          have hμ_in_c : μ_max ∈ pcfSetOn b c := by
            rw [← hpcf_bc]
            exact pcfSet_subset_of_subset_pcfSet_of_card_lt hb_c_prog hprev_in_bc
              (fun j ↦ hprev_card.trans_lt (ha.card_lt_of_mem_pcfSet (hb_mem j.val))) hμ_max_mem
          have hμ_in_S₃ : μ_max ∈ pcfSetOn b S₃ := pcfSetOn_mono hc_sub_S₃ hμ_in_c
          have hμ_le_ν : μ_max ≤ ν := hS₁_le μ_max (pcfSetOn_mono hS₃_sub hμ_in_S₃)
          have hμ_eq_ν : μ_max = ν := hμ_le_ν.eq_or_lt.resolve_right fun hlt ↦
            (hlt_ν' μ_max hμ_in_S₃ hlt).not_ge hν'_le_max
          exact ⟨c, hc_sub_S₃.trans (hS₃_sub.trans Set.inter_subset_left), hc_card,
            hμ_eq_ν ▸ hμ_in_c⟩
    obtain ⟨c, _, hc_card, hc_mem⟩ := hmain lam Set.univ (pcfSetOn_univ b ▸ hlam)
    exact ⟨c, hc_card, hc_mem⟩

end Localization

end PaperLib.SetTheory.Pcf
