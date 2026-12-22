/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Pcf.ProgressiveGenerators

import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Progressive PCF Transitivity and Pullback Generators

Under standard Lean axioms, this module builds on `PaperLib.SetTheory.Pcf.ProgressiveGenerators`
to establish full-generality progressive ideal boundedness, finite generator covers, pointwise
cofinal scales, and Shelah's PCF Transitivity and Pullback Generator Theorems (following S. Shelah,
*Cardinal Arithmetic*, Chapter II, and S. Jackson's PCF lecture notes, Lemmas 28–29):

1. **Full progressive ideal boundedness & finite generator covers**:
   For every progressive regular family `a : ι → Cardinal.{u}` (with no extra lower bound beyond
   `#ι < a i`), `pcfLtIdeal a lam` is `< lam`-bounded and `pcfLeIdeal a lam` is `≤ lam`-bounded
   (`pcfLtIdeal_bounded_of_isProgressiveRegularFamily`,
   `pcfLeIdeal_bounded_of_isProgressiveRegularFamily`), every subset `S ⊆ ι` is covered by finitely
   many generators from `pcfSetOn a S`
   (`exists_finset_generator_cover_of_isProgressiveRegularFamily`),
   and `lam = max pcf(a)` carries a `lam`-scale on `Set.univ` modulo `pcfLtIdeal a lam` that is
   simultaneously pointwise cofinal in `∀ i, (a i).ord.ToType`
   (`exists_cofinal_isScaleOn_of_isGreatest`).
2. **Small-subset transitivity (Lemma 28)**:
   If `a` is progressive and `b : κ → Cardinal.{u}` satisfies `∀ j, b j ∈ pcfSet a` and
   `∀ i, #κ < a i`, then `pcfSet b ⊆ pcfSet a` (`pcfSet_subset_of_subset_pcfSet_of_card_lt`).
3. **General transitivity and pullback generators (Lemma 29)**:
   If `a` is progressive and `b : κ → Cardinal.{u}` is an injective family in `pcfSet a` that is
   bounded below every weakly inaccessible cardinal `δ`, then for any generating sequence
   `B ρ` (`ρ ∈ pcfSet a`) for `a`, the pullback sets `bStar ρ = {j | b j ∈ pcfSetOn a (B ρ)}`
   determine `tcf(∏ b / U)` as `min {ρ ∈ pcfSet a | bStar ρ ∈ U}` for every ultrafilter `U` on `κ`
   (`hasUltrafilterTrueCofinality_pullback_eq_min`), yielding both `pcfSet b ⊆ pcfSet a`
   (`pcfSet_subset_of_subset_pcfSet_of_bdd_inaccessible`) and `IsPcfGenerator b lam (bStar lam)`
   (`isPcfGenerator_pullback_of_subset_pcfSet`).

## References

* S. Shelah, *Cardinal Arithmetic* (1994), Oxford Logic Guides 29, Oxford University Press,
  Chapter II and Chapter VIII.
* U. Abraham and M. Magidor, *Cardinal Arithmetic*, Handbook of Set Theory (2010), 1149–1227.
-/

public section

open Cardinal Function Order Ordinal Set
open SetTheory.WadgeMeasurablePcfGen

universe u

namespace PaperLib.SetTheory.Pcf

/-! ### Section 1: Full progressive boundedness, finite generator covers, and cofinal scales -/

section BoundednessAndCovers

variable {ι : Type u}

private lemma nonempty_toType {κ : Cardinal.{u}} (hκ : 0 < κ) : Nonempty κ.ord.ToType :=
  Cardinal.mk_ne_zero_iff.mp ((mk_ord_toType κ).symm ▸ hκ.ne')

private lemma idealLt_ultrafilterDualIdeal_iff {α : ι → Type*} [∀ i, LT (α i)]
    {U : Ultrafilter ι} {f g : ∀ i, α i} :
    (ultrafilterDualIdeal U).IdealLt f g ↔ {i : ι | f i < g i} ∈ U := by
  rw [Order.Ideal.idealLt_iff, mem_ultrafilterDualIdeal_iff]
  rw [show {i : ι | ¬ f i < g i}ᶜ = {i : ι | f i < g i} by
    ext i; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]]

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

private lemma pcfSetOn_subtype_eq {a : ι → Cardinal.{u}} (ha_pos : ∀ i, 0 < a i)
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
      · rw [idealLt_ultrafilterDualIdeal_iff]
        have h1 := idealLt_ultrafilterDualIdeal_iff.mp (hf_inc hαβ)
        exact U.sets_of_superset h1 fun i hi ↦ by
          change f' α i.val < f' β i.val
          simp only [f', i.property, ↓reduceDIte]
          exact hi
      · obtain ⟨α, hα⟩ := hf_cof (fun i : S ↦ g i.val)
        refine ⟨α, ?_⟩
        rw [idealLt_ultrafilterDualIdeal_iff]
        have h1 := idealLt_ultrafilterDualIdeal_iff.mp hα
        exact U.sets_of_superset h1 fun i hi ↦ by
          change g i.val < f' α i.val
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
    · rw [idealLt_ultrafilterDualIdeal_iff]
      change Subtype.val '' {i : S | f α i.val < f β i.val} ∈ U
      have h1 := idealLt_ultrafilterDualIdeal_iff.mp (hf_inc hαβ)
      exact U.sets_of_superset (U.inter_sets hSU h1) fun x ⟨hxS, hlt⟩ ↦ ⟨⟨x, hxS⟩, hlt, rfl⟩
    · let g' : ∀ i : ι, (a i).ord.ToType := fun i ↦
        if hi : i ∈ S then g ⟨i, hi⟩ else Classical.arbitrary (a i).ord.ToType
      obtain ⟨α, hα⟩ := hf_cof g'
      refine ⟨α, ?_⟩
      rw [idealLt_ultrafilterDualIdeal_iff]
      change Subtype.val '' {i : S | g i < f α i.val} ∈ U
      have h1 := idealLt_ultrafilterDualIdeal_iff.mp hα
      exact U.sets_of_superset (U.inter_sets hSU h1) fun x ⟨hxS, hlt⟩ ↦ by
        refine ⟨⟨x, hxS⟩, ?_, rfl⟩
        change g' x < f α x at hlt
        change g ⟨x, hxS⟩ < f α x
        simpa only [g', hxS, ↓reduceDIte] using hlt

/-- Full-generality `< lam`-boundedness of `pcfLtIdeal a lam` for any progressive regular family
`a : ι → Cardinal.{u}` (without any extra lower bound beyond `#ι < a i`). -/
theorem pcfLtIdeal_bounded_of_isProgressiveRegularFamily {a : ι → Cardinal.{u}}
    (ha : IsProgressiveRegularFamily a) (lam : Cardinal.{u})
    {α : Type u} (hα : #α < lam) (F : α → ∀ i, (a i).ord.ToType) :
    ∃ g : ∀ i, (a i).ord.ToType, ∀ x : α, (pcfLtIdeal a lam).IdealLt (F x) g := by
  classical
  have : ∀ i, Nonempty (a i).ord.ToType := fun i ↦ nonempty_toType (ha.pos i)
  let θ : Cardinal.{u} := max ℵ₀ (Order.succ #ι)
  let S_small : Set ι := {i : ι | a i ≤ θ}
  let S_big : Set ι := S_smallᶜ
  -- On `S_big`, every coordinate exceeds `max ℵ₀ (Order.succ #S_big)`, so `pcfLtIdeal_bounded`
  -- applies.
  have ha_big_min : ∀ i : S_big, max ℵ₀ (Order.succ #S_big) < a i.val := fun i ↦
    (max_le_max_left ℵ₀ (Order.succ_le_succ (Cardinal.mk_set_le S_big))).trans_lt
      (lt_of_not_ge i.property)
  obtain ⟨g_big, hg_big⟩ := pcfLtIdeal_bounded (fun i : S_big ↦ ha.isRegular i.val) ha_big_min lam
    hα (fun x (i : S_big) ↦ F x i.val)
  -- On `S_small`, every coordinate is `≤ θ`; either `a i ≥ lam` (pointwise bound) or `a i < lam`.
  have hsmall_bound : ∃ g_small : ∀ i : S_small, (a i.val).ord.ToType,
      ∀ x : α, {i : ι | ∃ hi : i ∈ S_small, ¬ F x i < g_small ⟨i, hi⟩} ∈ pcfLtIdeal a lam := by
    let g_small : ∀ i : S_small, (a i.val).ord.ToType := fun i ↦
      if h : lam ≤ a i.val then
        Classical.choose (exists_gt_of_card_lt (ha.isRegular i.val) (fun x ↦ F x i.val)
            (hα.trans_le h))
      else Classical.arbitrary (a i.val).ord.ToType
    refine ⟨g_small, fun x ↦ ?_⟩
    rw [mem_pcfLtIdeal_iff_pcfSetOn]
    intro μ hμ
    have hsub : {i : ι | ∃ hi : i ∈ S_small, ¬ F x i < g_small ⟨i, hi⟩} ⊆ {i : ι | a i < lam} := by
      rintro i ⟨hiS, hnot⟩
      change a i < lam
      by_contra! hge
      dsimp only [g_small] at hnot
      simp only [hge, ↓reduceDIte] at hnot
      exact hnot (Classical.choose_spec (exists_gt_of_card_lt (ha.isRegular i)
        (fun y ↦ F y i) (hα.trans_le hge)) x)
    have hμ' : μ ∈ pcfSetOn a {i : ι | a i < lam ∧ a i ≤ θ} := by
      refine pcfSetOn_mono ?_ hμ
      rintro i ⟨hiS, hnot⟩
      exact ⟨hsub ⟨hiS, hnot⟩, hiS⟩
    -- Every `i ∈ {i | a i < lam ∧ a i ≤ θ}` satisfies `a i = θ` (if `ℵ₀ ≤ #ι`) or `a i = ℵ₀`.
    obtain ⟨U, hTU, hU⟩ := mem_pcfSetOn_iff.mp hμ'
    by_cases hfin : #ι < ℵ₀
    · have hconst : ∀ i ∈ {i : ι | a i < lam ∧ a i ≤ θ}, a i = ℵ₀ := fun i hi ↦ by
        have hθ : θ = ℵ₀ := max_eq_left (Order.succ_le_of_lt hfin)
        exact le_antisymm (hθ ▸ hi.2) (ha.isRegular i).aleph0_le
      have hne : ({i : ι | a i < lam ∧ a i ≤ θ}).Nonempty := U.nonempty_of_mem hTU
      obtain ⟨i₀, hi₀⟩ := hne
      have hμ_eq : μ = ℵ₀ := hU.unique (hasUltrafilterTrueCofinality_eq_const ha.pos
        Cardinal.isRegular_aleph0 hfin (U.sets_of_superset hTU fun i hi ↦ hconst i hi))
      exact hμ_eq.trans_lt (hconst i₀ hi₀ ▸ hi₀.1)
    · have hinf : ℵ₀ ≤ #ι := not_lt.mp hfin
      have hθ : θ = Order.succ #ι := max_eq_right (hinf.trans (Order.le_succ #ι))
      have hconst : ∀ i ∈ {i : ι | a i < lam ∧ a i ≤ θ}, a i = Order.succ #ι := fun i hi ↦
        le_antisymm (hθ ▸ hi.2) (Order.succ_le_of_lt (ha.card_lt i))
      obtain ⟨i₀, hi₀⟩ := U.nonempty_of_mem hTU
      have hμ_eq : μ = Order.succ #ι := hU.unique (hasUltrafilterTrueCofinality_eq_const ha.pos
        (Cardinal.isRegular_succ hinf) (Order.lt_succ #ι)
        (U.sets_of_superset hTU fun i hi ↦ hconst i hi))
      exact hμ_eq.trans_lt (hconst i₀ hi₀ ▸ hi₀.1)
  obtain ⟨g_small, hg_small⟩ := hsmall_bound
  let g : ∀ i, (a i).ord.ToType := fun i ↦
    if hi : i ∈ S_small then g_small ⟨i, hi⟩ else g_big ⟨i, hi⟩
  refine ⟨g, fun x ↦ ?_⟩
  rw [Order.Ideal.idealLt_iff]
  have hbig_mem : Subtype.val '' {i : S_big | ¬ F x i.val < g_big i} ∈ pcfLtIdeal a lam := by
    rw [mem_pcfLtIdeal_iff_pcfSetOn, ← pcfSetOn_subtype_eq ha.pos S_big]
    exact mem_pcfLtIdeal_iff_pcfSetOn.mp (Order.Ideal.idealLt_iff.mp (hg_big x))
  have hsub : {i : ι | ¬ F x i < g i} ⊆
      {i : ι | ∃ hi : i ∈ S_small, ¬ F x i < g_small ⟨i, hi⟩} ∪
      (Subtype.val '' {i : S_big | ¬ F x i.val < g_big i}) := by
    intro i hi
    change ¬ F x i < g i at hi
    by_cases hiS : i ∈ S_small
    · exact Or.inl ⟨hiS, by simpa only [g, hiS, ↓reduceDIte] using hi⟩
    · refine Or.inr ⟨⟨i, hiS⟩, ?_, rfl⟩
      change ¬ F x i < g_big ⟨i, hiS⟩
      simpa only [g, hiS, ↓reduceDIte] using hi
  exact (pcfLtIdeal a lam).lower hsub ((pcfLtIdeal a lam).sup_mem (hg_small x) hbig_mem)

/-- Full-generality `≤ lam`-boundedness of `pcfLeIdeal a lam` for any progressive regular family
`a : ι → Cardinal.{u}`. -/
theorem pcfLeIdeal_bounded_of_isProgressiveRegularFamily {a : ι → Cardinal.{u}}
    (ha : IsProgressiveRegularFamily a) (lam : Cardinal.{u})
    {α : Type u} (hα : #α ≤ lam) (F : α → ∀ i, (a i).ord.ToType) :
    ∃ g : ∀ i, (a i).ord.ToType, ∀ x : α, (pcfLeIdeal a lam).IdealLt (F x) g := by
  obtain ⟨g, hg⟩ := pcfLtIdeal_bounded_of_isProgressiveRegularFamily ha (Order.succ lam)
    (hα.trans_lt (Order.lt_succ lam)) F
  refine ⟨g, fun x ↦ (hg x).mono fun S hS ↦ ?_⟩
  rw [mem_pcfLeIdeal_iff_pcfSetOn]
  intro μ hμ
  exact Order.le_of_lt_succ (mem_pcfLtIdeal_iff_pcfSetOn.mp hS μ hμ)

/-- Every subset `S ⊆ ι` of a progressive regular family `a` is covered by finitely many generators
from `pcfSetOn a S`. -/
theorem exists_finset_generator_cover_of_isProgressiveRegularFamily {a : ι → Cardinal.{u}}
    (ha : IsProgressiveRegularFamily a) (B : ∀ ρ : Cardinal.{u}, ρ ∈ pcfSet a → Set ι)
    (hB : ∀ ρ (hρ : ρ ∈ pcfSet a), IsPcfGenerator a ρ (B ρ hρ)) (S : Set ι) :
    ∃ F : Finset Cardinal.{u},
      (∀ ρ ∈ F, ρ ∈ pcfSetOn a S) ∧
      ∀ i ∈ S, ∃ ρ, ∃ hρ : ρ ∈ pcfSet a, ρ ∈ F ∧ i ∈ B ρ hρ := by
  classical
  have hmax_on : ∀ t : Set ι, t.Nonempty → ∃ ν : Cardinal.{u}, IsGreatest (pcfSetOn a t) ν :=
    fun t ht ↦ by
      have : Nonempty t := ht.to_subtype
      have hat : IsProgressiveRegularFamily (fun i : t ↦ a i.val) :=
        isProgressiveRegularFamily_iff.mpr fun i ↦
          ⟨ha.isRegular i.val, (Cardinal.mk_set_le t).trans_lt (ha.card_lt i.val)⟩
      obtain ⟨ν, hν⟩ := exists_isGreatest_pcfSet_of_isProgressiveRegularFamily hat
      have heq : pcfSet (fun i : t ↦ a i.val) = pcfSetOn a t := by
        rw [← pcfSetOn_univ, pcfSetOn_subtype_eq ha.pos t Set.univ, Subtype.coe_image_univ]
      exact ⟨ν, heq ▸ hν⟩
  have haux : ∀ (n : Cardinal.{u}) (t : Set ι), (∀ κ ∈ pcfSetOn a t, κ ≤ n) →
      ∃ F : Finset Cardinal.{u},
        (∀ ρ ∈ F, ρ ∈ pcfSetOn a t) ∧
        ∀ i ∈ t, ∃ ρ, ∃ hρ : ρ ∈ pcfSet a, ρ ∈ F ∧ i ∈ B ρ hρ := by
    intro n
    induction n using WellFoundedLT.induction with
    | ind n ih =>
      intro t ht
      by_cases hte : t = ∅
      · exact ⟨∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h),
          fun _ hi ↦ False.elim (by rw [hte] at hi; exact hi)⟩
      · obtain ⟨ν, hν_mem, hν_max⟩ := hmax_on t (Set.ne_empty_iff_nonempty.mp hte)
        have hν_le : ν ≤ n := ht ν hν_mem
        have hν_pcf : ν ∈ pcfSet a := pcfSetOn_univ a ▸ pcfSetOn_mono (Set.subset_univ t) hν_mem
        have ht_le : t ∈ pcfLeIdeal a ν := mem_pcfLeIdeal_iff_pcfSetOn.mpr hν_max
        obtain ⟨C, hC_lt, ht_sub⟩ := (hB ν hν_pcf).mem_pcfLeIdeal_iff.mp ht_le
        let t' : Set ι := t \ B ν hν_pcf
        have ht'_lt : t' ∈ pcfLtIdeal a ν :=
          (pcfLtIdeal a ν).lower (fun i ⟨hit, hniB⟩ ↦ (ht_sub hit).resolve_right hniB) hC_lt
        by_cases ht'e : t' = ∅
        · refine ⟨{ν}, fun ρ hρ ↦ (Finset.mem_singleton.mp hρ) ▸ hν_mem, fun i hit ↦ ?_⟩
          refine ⟨ν, hν_pcf, Finset.mem_singleton_self ν, ?_⟩
          by_contra hniB
          exact absurd (ht'e ▸ (⟨hit, hniB⟩ : i ∈ t')) (Set.notMem_empty i)
        · obtain ⟨n', hn'_mem, hn'_max⟩ := hmax_on t' (Set.ne_empty_iff_nonempty.mp ht'e)
          have hn'_lt : n' < n :=
            (mem_pcfLtIdeal_iff_pcfSetOn.mp ht'_lt n' hn'_mem).trans_le hν_le
          obtain ⟨F', hF'_mem, hF'_cov⟩ := ih n' hn'_lt t' hn'_max
          refine ⟨insert ν F', fun ρ hρ ↦ ?_, fun i hit ↦ ?_⟩
          · rcases Finset.mem_insert.mp hρ with rfl | hρ'
            · exact hν_mem
            · exact pcfSetOn_mono Set.sdiff_subset (hF'_mem ρ hρ')
          · by_cases hiB : i ∈ B ν hν_pcf
            · exact ⟨ν, hν_pcf, Finset.mem_insert_self _ _, hiB⟩
            · obtain ⟨ρ, hρ_pcf, hρF', hiBρ⟩ := hF'_cov i ⟨hit, hiB⟩
              exact ⟨ρ, hρ_pcf, Finset.mem_insert_of_mem hρF', hiBρ⟩
  by_cases hSe : S = ∅
  · exact ⟨∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h),
      fun _ hi ↦ False.elim (by rw [hSe] at hi; exact hi)⟩
  · obtain ⟨m, _, hm_max⟩ := hmax_on S (Set.ne_empty_iff_nonempty.mp hSe)
    exact haux m S hm_max

/-- For a progressive regular family `a`, every PCF generator `B` for `lam` belongs to every
ultrafilter `U` with true cofinality `lam`. -/
theorem mem_ultrafilter_of_isPcfGenerator {a : ι → Cardinal.{u}}
    (ha : IsProgressiveRegularFamily a) {lam : Cardinal.{u}} {B : Set ι}
    (hB : IsPcfGenerator a lam B) {U : Ultrafilter ι}
    (hU : HasUltrafilterTrueCofinality a U lam) : B ∈ U := by
  classical
  choose B_all hB_all using fun ρ (hρ : ρ ∈ pcfSet a) ↦
    exists_isPcfGenerator_of_isProgressiveRegularFamily ha hρ
  obtain ⟨F_cov, _, hF_cov⟩ :=
    exists_finset_generator_cover_of_isProgressiveRegularFamily ha B_all hB_all Set.univ
  have hS_ne : {ρ : Cardinal.{u} | ∃ hρ : ρ ∈ pcfSet a, B_all ρ hρ ∈ U}.Nonempty := by
    have hfin : Finite {ρ // ρ ∈ F_cov ∧ ρ ∈ pcfSet a} :=
      Finite.of_injective (fun ρ : {ρ // ρ ∈ F_cov ∧
          ρ ∈ pcfSet a} ↦ (⟨ρ.val, ρ.property.1⟩ : F_cov))
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hcompl : ∀ ρ : {ρ // ρ ∈ F_cov ∧ ρ ∈ pcfSet a}, (B_all ρ.val ρ.property.2)ᶜ ∈ U := fun ρ ↦
      Ultrafilter.compl_mem_iff_notMem.mpr fun hmem ↦
        Set.notMem_empty ρ.val (hne ▸ (⟨ρ.property.2, hmem⟩ : ρ.val ∈ {ρ | ∃ hρ, B_all ρ hρ ∈ U}))
    obtain ⟨i, hiC⟩ := U.nonempty_of_mem (Filter.iInter_mem.mpr hcompl)
    obtain ⟨ρ, hρ_pcf, hρF, hiB⟩ := hF_cov i (Set.mem_univ i)
    exact Set.mem_iInter.mp hiC ⟨ρ, hρF, hρ_pcf⟩ hiB
  set ρ₀ : Cardinal.{u} := wellFounded_lt.min
    {ρ : Cardinal.{u} | ∃ hρ : ρ ∈ pcfSet a, B_all ρ hρ ∈ U} hS_ne
  obtain ⟨hρ₀_pcf, hρ₀_U⟩ := wellFounded_lt.min_mem
    {ρ : Cardinal.{u} | ∃ hρ : ρ ∈ pcfSet a, B_all ρ hρ ∈ U} hS_ne
  have hρ₀_min : ∀ (ρ : Cardinal.{u}) (hρ : ρ ∈ pcfSet a), ρ < ρ₀ → B_all ρ hρ ∉ U :=
    fun ρ hρ hlt hmem ↦ wellFounded_lt.not_lt_min
      {ρ : Cardinal.{u} | ∃ hρ : ρ ∈ pcfSet a, B_all ρ hρ ∈ U} ⟨hρ, hmem⟩ hlt
  have hlt_le_U : pcfLtIdeal a ρ₀ ≤ ultrafilterDualIdeal U := by
    intro C hC
    rw [mem_ultrafilterDualIdeal_iff_notMem]
    intro hCU
    obtain ⟨FC, hFC_mem, hFC_cov⟩ :=
      exists_finset_generator_cover_of_isProgressiveRegularFamily ha B_all hB_all C
    have hfin : Finite {ρ // ρ ∈ FC ∧ ρ ∈ pcfSet a} :=
      Finite.of_injective (fun ρ : {ρ // ρ ∈ FC ∧ ρ ∈ pcfSet a} ↦ (⟨ρ.val, ρ.property.1⟩ : FC))
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
    have hcompl : ∀ ρ : {ρ // ρ ∈ FC ∧ ρ ∈ pcfSet a}, (B_all ρ.val ρ.property.2)ᶜ ∈ U := fun ρ ↦
      Ultrafilter.compl_mem_iff_notMem.mpr
        (hρ₀_min ρ.val ρ.property.2 (mem_pcfLtIdeal_iff_pcfSetOn.mp hC ρ.val
            (hFC_mem ρ.val ρ.property.1)))
    obtain ⟨i, hiC, hiI⟩ := U.nonempty_of_mem (U.inter_sets hCU (Filter.iInter_mem.mpr hcompl))
    obtain ⟨ρ, hρ_pcf, hρFC, hiB⟩ := hFC_cov i hiC
    exact Set.mem_iInter.mp hiI ⟨ρ, hρFC, hρ_pcf⟩ hiB
  have hBρ₀_not_lt : B_all ρ₀ hρ₀_pcf ∉ pcfLtIdeal a ρ₀ := fun hlt ↦
    (mem_ultrafilterDualIdeal_iff_notMem.mp (hlt_le_U hlt)) hρ₀_U
  rcases exists_isScaleOn_of_mem_pcfLeIdeal_of_isProgressiveRegularFamily ha hρ₀_pcf
      (hB_all ρ₀ hρ₀_pcf).mem_pcfLeIdeal with hlt | ⟨f, hf⟩
  · exact False.elim (hBρ₀_not_lt hlt)
  · have hU_ρ₀ : HasUltrafilterTrueCofinality a U ρ₀ := by
      rw [hasUltrafilterTrueCofinality_iff]
      refine ⟨isProper_ultrafilterDualIdeal U, isRegular_of_mem_pcfSet hρ₀_pcf, f,
        fun α β hαβ ↦ ?_, fun g ↦ ?_⟩
      · rw [idealLt_ultrafilterDualIdeal_iff]
        have hbad : {i : ι | i ∈ B_all ρ₀ hρ₀_pcf ∧ ¬ f α i < f β i}ᶜ ∈ U :=
          mem_ultrafilterDualIdeal_iff.mp (hlt_le_U ((isScaleOn_iff.mp hf).1 hαβ))
        refine U.sets_of_superset (U.inter_sets hρ₀_U hbad) fun i ⟨hiB, hnbad⟩ ↦ ?_
        by_contra hnot
        exact hnbad ⟨hiB, hnot⟩
      · obtain ⟨α, hα⟩ := (isScaleOn_iff.mp hf).2 g
        refine ⟨α, ?_⟩
        rw [idealLt_ultrafilterDualIdeal_iff]
        have hbad : {i : ι | i ∈ B_all ρ₀ hρ₀_pcf ∧ ¬ g i < f α i}ᶜ ∈ U :=
          mem_ultrafilterDualIdeal_iff.mp (hlt_le_U hα)
        refine U.sets_of_superset (U.inter_sets hρ₀_U hbad) fun i ⟨hiB, hnbad⟩ ↦ ?_
        by_contra hnot
        exact hnbad ⟨hiB, hnot⟩
    have heq : lam = ρ₀ := hU.unique hU_ρ₀
    exact hB.mem_ultrafilter_of_exists_mem_pcfLeIdeal hU
      ⟨B_all ρ₀ hρ₀_pcf, hρ₀_U, heq ▸ (hB_all ρ₀ hρ₀_pcf).mem_pcfLeIdeal⟩

/-- For a progressive regular family `a` and `lam ∈ pcfSet a`, no PCF generator for `lam` lies in
`pcfLtIdeal a lam`. -/
theorem not_mem_pcfLtIdeal_of_isPcfGenerator {a : ι → Cardinal.{u}}
    (ha : IsProgressiveRegularFamily a) {lam : Cardinal.{u}} (hlam : lam ∈ pcfSet a)
    {B : Set ι} (hB : IsPcfGenerator a lam B) : B ∉ pcfLtIdeal a lam := by
  intro hBlt
  obtain ⟨U, hU⟩ := mem_pcfSet_iff.mp hlam
  have hBU : B ∈ U := mem_ultrafilter_of_isPcfGenerator ha hB hU
  exact lt_irrefl lam (mem_pcfLtIdeal_iff_pcfSetOn.mp hBlt lam (mem_pcfSetOn_iff.mpr ⟨U, hBU, hU⟩))

/-- For a nonempty progressive regular family `a` with `lam = max pcf(a)`, there exists a
`lam`-scale `f` on `Set.univ` modulo `pcfLtIdeal a lam` that is also pointwise cofinal in
`∀ i, (a i).ord.ToType`. -/
theorem exists_cofinal_isScaleOn_of_isGreatest [Nonempty ι] {a : ι → Cardinal.{u}}
    (ha : IsProgressiveRegularFamily a) {lam : Cardinal.{u}} (hlam : IsGreatest (pcfSet a) lam) :
    ∃ f : lam.ord.ToType → ∀ i, (a i).ord.ToType,
      IsScaleOn a (pcfLtIdeal a lam) Set.univ lam f ∧
      ∀ g : ∀ i, (a i).ord.ToType, ∃ α : lam.ord.ToType, ∀ i, g i < f α i := by
  classical
  have hlam_reg : lam.IsRegular := isRegular_of_mem_pcfSet hlam.1
  have hcof_eq : Order.cof (∀ i, (a i).ord.ToType) = lam :=
    cof_pi_eq_max_pcfSet_of_isProgressiveRegularFamily ha hlam
  obtain ⟨ℱ, hℱ_cof, hℱ_card⟩ := Order.exists_cof_eq (∀ i, (a i).ord.ToType)
  have hℱ_mk : #ℱ = #lam.ord.ToType := by rw [hℱ_card, hcof_eq, mk_ord_toType]
  obtain ⟨eℱ⟩ := Cardinal.eq.mp hℱ_mk.symm
  have hnomax_a : ∀ i, NoMaxOrder (a i).ord.ToType := fun i ↦
    Cardinal.noMaxOrder (ha.isRegular i).aleph0_le
  have hstep_ex : ∀ (α : lam.ord.ToType) (prev : ∀ β < α, ∀ i, (a i).ord.ToType),
      ∃ u : ∀ i, (a i).ord.ToType,
        (∀ i, (eℱ α).val i < u i) ∧
        ∀ β (hβα : β < α), (pcfLtIdeal a lam).IdealLt (prev β hβα) u := fun α prev ↦ by
    have hcard_lt : #(Set.Iio α) < lam :=
      (Cardinal.mk_Iio_lt α (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
        (mk_ord_toType lam)
    obtain ⟨u₁, hu₁⟩ := pcfLtIdeal_bounded_of_isProgressiveRegularFamily ha lam hcard_lt
      (fun β : Set.Iio α ↦ prev β.val β.property)
    choose u₂ hu₂ using fun i ↦ exists_gt (max ((eℱ α).val i) (u₁ i))
    refine ⟨u₂, fun i ↦ (le_max_left _ _).trans_lt (hu₂ i), fun β hβα ↦
      (hu₁ ⟨β, hβα⟩).trans_idealLe ((pcfLtIdeal a lam).idealLe_of_le fun i ↦
        ((le_max_right _ _).trans_lt (hu₂ i)).le)⟩
  let stepF : ∀ α : lam.ord.ToType,
      (∀ β < α, ∀ i, (a i).ord.ToType) → ∀ i, (a i).ord.ToType :=
    fun α ih ↦ Classical.choose (hstep_ex α ih)
  let f : lam.ord.ToType → ∀ i, (a i).ord.ToType := WellFounded.fix wellFounded_lt stepF
  have hf_spec : ∀ α : lam.ord.ToType,
      (∀ i, (eℱ α).val i < f α i) ∧
      ∀ β < α, (pcfLtIdeal a lam).IdealLt (f β) (f α) := fun α ↦ by
    have hfix : f α = stepF α (fun β _ ↦ f β) := WellFounded.fix_eq wellFounded_lt stepF α
    rw [hfix]
    exact Classical.choose_spec (hstep_ex α (fun β _ ↦ f β))
  have hpt_cof : ∀ g : ∀ i, (a i).ord.ToType, ∃ α : lam.ord.ToType, ∀ i, g i < f α i := fun g ↦ by
    obtain ⟨h, hhmem, hgh⟩ := hℱ_cof g
    let α := eℱ.symm ⟨h, hhmem⟩
    have hα_eq : (eℱ α).val = h := by simp [α]
    exact ⟨α, fun i ↦ (hgh i).trans_lt (hα_eq ▸ (hf_spec α).1 i)⟩
  refine ⟨f, isScaleOn_iff.mpr ⟨fun α β hαβ ↦ ?_, fun g ↦ ?_⟩, hpt_cof⟩
  · have hlt := Order.Ideal.idealLt_iff.mp ((hf_spec β).2 α hαβ)
    exact (pcfLtIdeal a lam).lower (fun _ h ↦ h.2) hlt
  · obtain ⟨α, hα⟩ := hpt_cof g
    refine ⟨α, ?_⟩
    have hempty : {i : ι | i ∈ Set.univ ∧ ¬ g i < f α i} = ∅ :=
      Set.eq_empty_of_forall_notMem fun i hi ↦ hi.2 (hα i)
    rw [hempty]
    exact (pcfLtIdeal a lam).bot_mem

end BoundednessAndCovers

/-! ### Section 2: Small-subset PCF transitivity (Lemma 28) -/

section SmallTransitivity

/-- **Shelah's PCF Transitivity (small-subset version, Lemma 28)**: if `a : ι → Cardinal.{u}` is
progressive and `b : κ → Cardinal.{u}` takes values in `pcfSet a` with `#κ < a i` for all `i`,
then `pcfSet b ⊆ pcfSet a`. -/
theorem pcfSet_subset_of_subset_pcfSet_of_card_lt {ι κ : Type u}
    {a : ι → Cardinal.{u}} (ha : IsProgressiveRegularFamily a)
    {b : κ → Cardinal.{u}} (hb_mem : ∀ j, b j ∈ pcfSet a) (hb_lt : ∀ i, #κ < a i) :
    pcfSet b ⊆ pcfSet a := by
  classical
  intro lam hlam
  obtain ⟨U, hU⟩ := mem_pcfSet_iff.mp hlam
  have hlam_reg : lam.IsRegular := hU.isRegular
  -- `b` is progressive: `b j ∈ pcfSet a` and `#κ < a i` for all `i` implies `#κ < b j`.
  have hb_reg : ∀ j, (b j).IsRegular := fun j ↦ isRegular_of_mem_pcfSet (hb_mem j)
  have hb_prog : IsProgressiveRegularFamily b := by
    refine isProgressiveRegularFamily_iff.mpr fun j ↦ ⟨hb_reg j, ?_⟩
    by_contra! hle
    -- If `b j ≤ #κ`, then `∀ i, b j < a i`, impossible since `b j ∈ pcfSet a`!
    obtain ⟨V, hV⟩ := mem_pcfSet_iff.mp (hb_mem j)
    obtain ⟨hJV, _, f, hf_inc, hf_cof⟩ := hasUltrafilterTrueCofinality_iff.mp hV
    have hbd : ∀ i, ∃ u : (a i).ord.ToType, ∀ x : (b j).ord.ToType, f x i < u := fun i ↦
      exists_gt_of_card_lt (ha.isRegular i) (fun x ↦ f x i)
        ((mk_ord_toType (b j)).trans_lt (hle.trans_lt (hb_lt i)))
    choose g hg using hbd
    obtain ⟨x, hx⟩ := hf_cof g
    exact (hx.trans ((ultrafilterDualIdeal V).idealLt_of_lt fun i ↦ hg i x)).irrefl hJV g
  -- Pick a generator `B j` and a `(b j)`-scale `f_j` on `B j` mod `pcfLtIdeal a (b j)`.
  have hscale_j : ∀ j : κ, ∃ (B : Set ι) (f : (b j).ord.ToType → ∀ i, (a i).ord.ToType),
      IsPcfGenerator a (b j) B ∧ IsScaleOn a (pcfLtIdeal a (b j)) B (b j) f := fun j ↦ by
    obtain ⟨B, hB⟩ := exists_isPcfGenerator_of_isProgressiveRegularFamily ha (hb_mem j)
    rcases exists_isScaleOn_of_mem_pcfLeIdeal_of_isProgressiveRegularFamily ha (hb_mem j)
      hB.mem_pcfLeIdeal with hBlt | ⟨f, hf⟩
    · exact False.elim (not_mem_pcfLtIdeal_of_isPcfGenerator ha (hb_mem j) hB hBlt)
    · exact ⟨B, f, hB, hf⟩
  choose B f_j hB hf_j using hscale_j
  -- Also pick a `lam`-scale `g` on `κ` mod `U`.
  obtain ⟨_, _, g, _, hg_cof⟩ := hasUltrafilterTrueCofinality_iff.mp hU
  -- For `h : ∏ b`, define `hStar i := ptSup (f_j j (h j) i)` (well-defined since `#κ < a i`).
  have hstar_ex : ∀ h : ∀ j, (b j).ord.ToType, ∀ i,
      ∃ u : (a i).ord.ToType, ∀ j, f_j j (h j) i < u := fun h i ↦
    exists_gt_of_card_lt (ha.isRegular i) (fun j ↦ f_j j (h j) i) (hb_lt i)
  let star : (∀ j, (b j).ord.ToType) → ∀ i, (a i).ord.ToType :=
    fun h i ↦ Classical.choose (hstar_ex h i)
  have hstar_gt : ∀ h j i, f_j j (h j) i < star h i := fun h j i ↦
    Classical.choose_spec (hstar_ex h i) j
  -- Define the proper ideal `J` on `ι`: `S ∈ J ↔ {j : κ | S ∩ B j ∈ pcfLtIdeal a (b j)} ∈ U`.
  let J : Order.Ideal (Set ι) :=
    { carrier := {S : Set ι | {j : κ | S ∩ B j ∈ pcfLtIdeal a (b j)} ∈ U}
      lower' := fun S T hST hT ↦
        U.sets_of_superset hT fun j hj ↦
          (pcfLtIdeal a (b j)).lower (Set.inter_subset_inter_left (B j) hST) hj
      nonempty' := ⟨∅, by
        change {j : κ | ∅ ∩ B j ∈ pcfLtIdeal a (b j)} ∈ U
        have heq : {j : κ | ∅ ∩ B j ∈ pcfLtIdeal a (b j)} = Set.univ := by
          ext j; simp only [Set.empty_inter, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          exact (pcfLtIdeal a (b j)).bot_mem
        rw [heq]; exact U.univ_sets⟩
      directed' := fun S hS T hT ↦
        ⟨S ∪ T, U.sets_of_superset (U.inter_sets hS hT) fun j ⟨hjS, hjT⟩ ↦ by
          change (S ∪ T) ∩ B j ∈ pcfLtIdeal a (b j)
          rw [Set.union_inter_distrib_right]
          exact (pcfLtIdeal a (b j)).sup_mem hjS hjT,
          Set.subset_union_left, Set.subset_union_right⟩ }
  have hJ_proper : J.IsProper := by
    rw [Order.Ideal.isProper_iff_top_notMem]
    intro htop
    have hmem : {j : κ | (Set.univ : Set ι) ∩ B j ∈ pcfLtIdeal a (b j)} ∈ U := htop
    obtain ⟨j, hj⟩ := U.nonempty_of_mem hmem
    change (Set.univ : Set ι) ∩ B j ∈ pcfLtIdeal a (b j) at hj
    rw [Set.univ_inter] at hj
    exact not_mem_pcfLtIdeal_of_isPcfGenerator ha (hb_mem j) (hB j) hj
  -- For any `p : ∏ a`, there exists `ξ < lam` such that every `γ ≥ ξ` satisfies
  -- `J.IdealLt p (star (g γ))`.
  obtain ⟨_, _, g, hg_inc, hg_cof⟩ := hasUltrafilterTrueCofinality_iff.mp hU
  have hstar_cof_tail : ∀ p : ∀ i, (a i).ord.ToType,
      ∃ ξ : lam.ord.ToType, ∀ γ : lam.ord.ToType, ξ ≤ γ → J.IdealLt p (star (g γ)) := fun p ↦ by
    choose r hr using fun j ↦ (isScaleOn_iff.mp (hf_j j)).2 p
    obtain ⟨ξ, hξ⟩ := hg_cof r
    refine ⟨ξ, fun γ hξγ ↦ ?_⟩
    have hlt_U : (ultrafilterDualIdeal U).IdealLt r (g γ) := by
      rcases hξγ.eq_or_lt with rfl | hlt
      · exact hξ
      · exact hξ.trans (hg_inc hlt)
    rw [Order.Ideal.idealLt_iff]
    change {j : κ | {i : ι | ¬ p i < star (g γ) i} ∩ B j ∈ pcfLtIdeal a (b j)} ∈ U
    have hγU := idealLt_ultrafilterDualIdeal_iff.mp hlt_U
    refine U.sets_of_superset hγU fun j hj ↦ ?_
    have hinc := (isScaleOn_iff.mp (hf_j j)).1 hj
    have hsub : {i : ι | ¬ p i < star (g γ) i} ∩ B j ⊆
        {i : ι | i ∈ B j ∧ ¬ p i < f_j j (r j) i} ∪
        {i : ι | i ∈ B j ∧ ¬ f_j j (r j) i < f_j j (g γ j) i} := by
      rintro i ⟨hnot, hiB⟩
      by_cases h1 : p i < f_j j (r j) i
      · exact Or.inr ⟨hiB, fun h2 ↦ hnot (h1.trans (h2.trans (hstar_gt (g γ) j i)))⟩
      · exact Or.inl ⟨hiB, h1⟩
    exact (pcfLtIdeal a (b j)).lower hsub ((pcfLtIdeal a (b j)).sup_mem (hr j) hinc)
  -- Thin `{star (g α)}` to a `<_J`-strictly increasing cofinal sequence of length `lam`.
  have hthin_ex : ∀ (α : lam.ord.ToType) (prev : ∀ β < α, lam.ord.ToType),
      ∃ γ : lam.ord.ToType, α ≤ γ ∧
        ∀ β (hβα : β < α), J.IdealLt (star (g (prev β hβα))) (star (g γ)) := by
    intro α prev
    choose ξ hξ using fun β : Set.Iio α ↦ hstar_cof_tail (star (g (prev β.val β.property)))
    have hcard_lt : #(Set.Iio α) < lam :=
      (Cardinal.mk_Iio_lt α (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
        (mk_ord_toType lam)
    obtain ⟨u, hu⟩ := exists_gt_of_card_lt hlam_reg ξ hcard_lt
    exact ⟨max α u, le_max_left α u, fun β hβα ↦
      hξ ⟨β, hβα⟩ (max α u) ((hu ⟨β, hβα⟩).le.trans (le_max_right α u))⟩
  let stepIdx : ∀ α : lam.ord.ToType, (∀ β < α, lam.ord.ToType) → lam.ord.ToType :=
    fun α ih ↦ Classical.choose (hthin_ex α ih)
  let idx : lam.ord.ToType → lam.ord.ToType := WellFounded.fix wellFounded_lt stepIdx
  have hidx_spec : ∀ α : lam.ord.ToType,
      α ≤ idx α ∧ ∀ β < α, J.IdealLt (star (g (idx β))) (star (g (idx α))) := fun α ↦ by
    have hfix : idx α = stepIdx α (fun β _ ↦ idx β) := WellFounded.fix_eq wellFounded_lt stepIdx α
    rw [hfix]
    exact Classical.choose_spec (hthin_ex α (fun β _ ↦ idx β))
  -- Extend `J` to an ultrafilter `W` on `ι`; `{star (g (idx α))}` witnesses `tcf = lam`.
  obtain ⟨M, hJM, hMmax⟩ := hJ_proper.exists_le_maximal
  have hM_proper : M.IsProper := hMmax.toIsProper
  let W : Ultrafilter ι := Ultrafilter.ofComplNotMemIff
    { sets := {S : Set ι | Sᶜ ∈ M}
      univ_sets := by change (Set.univ : Set ι)ᶜ ∈ M; rw [Set.compl_univ]; exact M.bot_mem
      sets_of_superset := fun hR hsub ↦ M.lower (Set.compl_subset_compl.mpr hsub) hR
      inter_sets := fun hR₁ hR₂ ↦ by
        change (_ ∩ _)ᶜ ∈ M; rw [Set.compl_inter]; exact M.sup_mem hR₁ hR₂ }
    (fun S ↦ by
      change (Sᶜᶜ ∈ M → False) ↔ Sᶜ ∈ M
      rw [compl_compl]
      refine ⟨fun hnot ↦ ?_, fun hSc hS ↦ hM_proper.top_notMem (by
        have huniv : S ∪ Sᶜ = ⊤ := Set.union_compl_self S
        exact huniv ▸ M.sup_mem hS hSc)⟩
      by_contra hnc
      have htop : ((M ⊔ Order.Ideal.principal S : Order.Ideal (Set ι)) : Set (Set ι)) = Set.univ :=
        hMmax.maximal_proper (Order.Ideal.lt_sup_principal_of_notMem hnot)
      have huniv : (Set.univ : Set ι) ∈ M ⊔ Order.Ideal.principal S := by
        rw [← SetLike.mem_coe, htop]; exact Set.mem_univ _
      rcases Order.Ideal.mem_sup.mp huniv with ⟨A, hAM, B, hBpr, hsub⟩
      rw [Order.Ideal.mem_principal] at hBpr
      exact hnc (M.lower
        (fun i hi ↦ (hsub (Set.mem_univ i)).resolve_right fun hiB ↦ hi (hBpr hiB)) hAM))
  have hJM_W : J ≤ ultrafilterDualIdeal W := fun S hS ↦ by
    rw [mem_ultrafilterDualIdeal_iff]
    change Sᶜᶜ ∈ M
    rw [compl_compl]
    exact hJM hS
  rw [mem_pcfSet_iff]
  refine ⟨W, hasUltrafilterTrueCofinality_iff.mpr
    ⟨isProper_ultrafilterDualIdeal W, hlam_reg, fun α ↦ star (g (idx α)),
      fun α β hαβ ↦ ((hidx_spec β).2 α hαβ).mono hJM_W, fun p ↦ ?_⟩⟩
  obtain ⟨ξ, hξ⟩ := hstar_cof_tail p
  exact ⟨ξ, (hξ (idx ξ) (hidx_spec ξ).1).mono hJM_W⟩

end SmallTransitivity

/-! ### Section 3: General transitivity and pullback generators (Lemma 29) -/

section GeneralTransitivity

private lemma exists_cofinal_lt_of_isSingular {δ : Cardinal.{u}} (hδ : δ.IsSingular)
    {θ : Cardinal.{u}} (hθ : θ < δ) :
    ∃ γ : δ.ord.cof.ord.ToType → Cardinal.{u},
      (∀ i, θ < γ i ∧ γ i < δ) ∧ ⨆ i, γ i = δ := by
  classical
  obtain ⟨C, hCcof, hCcard⟩ := Order.exists_cof_eq δ.ord.ToType
  have hCmk : #C = #δ.ord.cof.ord.ToType := by rw [hCcard, Ordinal.cof_toType, mk_ord_toType]
  obtain ⟨eC⟩ := Cardinal.eq.mp hCmk.symm
  let γ : δ.ord.cof.ord.ToType → Cardinal.{u} := fun i ↦ max (Order.succ θ) #(Set.Iio (eC i).val)
  have hγ_lt : ∀ i, θ < γ i ∧ γ i < δ := fun i ↦
    ⟨(Order.lt_succ θ).trans_le (le_max_left _ _),
      max_lt (hδ.isSuccLimit.succ_lt hθ)
        ((Cardinal.mk_Iio_lt (eC i).val (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
          (mk_ord_toType δ))⟩
  have hγ_sup : ⨆ i, γ i = δ := by
    refine le_antisymm (ciSup_le' fun i ↦ (hγ_lt i).2.le) ?_
    by_contra! hlt
    obtain ⟨x, hx⟩ := Ordinal.typein_surj (· < · : δ.ord.ToType → δ.ord.ToType → Prop)
      (by rw [Ordinal.type_toType]; exact Cardinal.ord_lt_ord.mpr (hδ.isSuccLimit.succ_lt hlt))
    obtain ⟨c, hcC, hxc⟩ := hCcof x
    let i := eC.symm ⟨c, hcC⟩
    have hi_eq : (eC i).val = c := by simp [i]
    have hcard_x : #(Set.Iio x) = Order.succ (⨆ j, γ j) := by
      rw [← Cardinal.card_ord (Order.succ (⨆ j, γ j)), ← hx, Ordinal.card_typein]; rfl
    have hle : Order.succ (⨆ j, γ j) ≤ γ i := by
      have hsub : Set.Iio x ⊆ Set.Iio (eC i).val := fun z hz ↦
        (Set.mem_Iio.mp hz).trans_le (hi_eq.symm ▸ hxc)
      exact hcard_x.symm.trans_le ((Cardinal.mk_le_mk_of_subset hsub).trans (le_max_right _ _))
    exact (Order.lt_succ _).not_ge (hle.trans (le_ciSup Cardinal.bddAbove_of_small i))
  exact ⟨γ, hγ_lt, hγ_sup⟩

/-- **Shelah's Transitivity & Pullback Generator Claim (Lemma 29)**: let `a : ι → Cardinal.{u}` be
progressive, let `b : κ → Cardinal.{u}` be an injective family taking values in `pcfSet a` that is
bounded below every weakly inaccessible cardinal, and let `B ρ hρ` (`ρ ∈ pcfSet a`) be a generating
sequence for `a`. Setting `bStar ρ hρ := {j : κ | b j ∈ pcfSetOn a (B ρ hρ)}`, for every
ultrafilter `U` on `κ`, the set `{ρ ∈ pcfSet a | bStar ρ hρ ∈ U}` is nonempty and its minimum `lam`
satisfies `HasUltrafilterTrueCofinality b U lam`. -/
theorem hasUltrafilterTrueCofinality_pullback_eq_min {ι κ : Type u}
    {a : ι → Cardinal.{u}} (ha : IsProgressiveRegularFamily a)
    {b : κ → Cardinal.{u}} (hb_inj : Function.Injective b) (hb_mem : ∀ j, b j ∈ pcfSet a)
    (hb_inacc : ∀ δ : Cardinal.{u}, δ.IsRegular → Order.IsSuccLimit δ →
      ∃ ν < δ, ∀ j, b j < δ → b j ≤ ν)
    (B : ∀ ρ : Cardinal.{u}, ρ ∈ pcfSet a → Set ι)
    (hB : ∀ ρ (hρ : ρ ∈ pcfSet a), IsPcfGenerator a ρ (B ρ hρ))
    (U : Ultrafilter κ) :
    ∃ (lam : Cardinal.{u}) (hlam : lam ∈ pcfSet a),
      {j : κ | b j ∈ pcfSetOn a (B lam hlam)} ∈ U ∧
      (∀ (ρ : Cardinal.{u}) (hρ : ρ ∈ pcfSet a), ρ < lam →
        {j : κ | b j ∈ pcfSetOn a (B ρ hρ)} ∉ U) ∧
      HasUltrafilterTrueCofinality b U lam := by
  classical
  let bStar : ∀ ρ : Cardinal.{u}, ρ ∈ pcfSet a → Set κ :=
    fun ρ hρ ↦ {j : κ | b j ∈ pcfSetOn a (B ρ hρ)}
  -- Show `{ρ | ∃ hρ, bStar ρ hρ ∈ U}` is nonempty via a finite generator cover of `Set.univ`.
  obtain ⟨F_cov, _, hF_cov⟩ :=
    exists_finset_generator_cover_of_isProgressiveRegularFamily ha B hB Set.univ
  have hcov_univ : (Set.univ : Set κ) ⊆ ⋃ ρ : {ρ // ρ ∈ F_cov ∧ ρ ∈ pcfSet a},
      bStar ρ.val ρ.property.2 := by
    intro j _
    obtain ⟨V, hV⟩ := mem_pcfSet_iff.mp (hb_mem j)
    have huniv_i : (Set.univ : Set ι) = ⋃ ρ : {ρ // ρ ∈ F_cov ∧
        ρ ∈ pcfSet a}, B ρ.val ρ.property.2 := by
      ext i
      simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
      obtain ⟨ρ, hρ_pcf, hρF, hiB⟩ := hF_cov i (Set.mem_univ i)
      exact ⟨⟨ρ, hρF, hρ_pcf⟩, hiB⟩
    have hfin : Finite {ρ // ρ ∈ F_cov ∧ ρ ∈ pcfSet a} :=
      Finite.of_injective (fun ρ : {ρ // ρ ∈ F_cov ∧
          ρ ∈ pcfSet a} ↦ (⟨ρ.val, ρ.property.1⟩ : F_cov))
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
    have hV_ex : ∃ ρ : {ρ // ρ ∈ F_cov ∧ ρ ∈ pcfSet a}, B ρ.val ρ.property.2 ∈ V := by
      have hunion_mem : (⋃ ρ : {ρ // ρ ∈ F_cov ∧ ρ ∈ pcfSet a}, B ρ.val ρ.property.2) ∈ V :=
        huniv_i ▸ V.univ_sets
      by_contra! hall
      have hcompl : ∀ ρ : {ρ // ρ ∈ F_cov ∧ ρ ∈ pcfSet a}, (B ρ.val ρ.property.2)ᶜ ∈ V :=
        fun ρ ↦ Ultrafilter.compl_mem_iff_notMem.mpr (hall ρ)
      have hinter : (⋂ ρ : {ρ // ρ ∈ F_cov ∧ ρ ∈ pcfSet a}, (B ρ.val ρ.property.2)ᶜ) ∈ V :=
        Filter.iInter_mem.mpr hcompl
      have hempty : (⋃ ρ : {ρ // ρ ∈ F_cov ∧ ρ ∈ pcfSet a}, B ρ.val ρ.property.2) ∩
          (⋂ ρ : {ρ // ρ ∈ F_cov ∧ ρ ∈ pcfSet a}, (B ρ.val ρ.property.2)ᶜ) = ∅ := by
        rw [← Set.compl_iUnion]; exact Set.inter_compl_self _
      exact V.empty_notMem (hempty ▸ V.inter_sets hunion_mem hinter)
    obtain ⟨ρ, hρV⟩ := hV_ex
    exact Set.mem_iUnion.mpr ⟨ρ, mem_pcfSetOn_iff.mpr ⟨V, hρV, hV⟩⟩
  have hS_ne : {ρ : Cardinal.{u} | ∃ hρ : ρ ∈ pcfSet a, bStar ρ hρ ∈ U}.Nonempty := by
    have hfin : Finite {ρ // ρ ∈ F_cov ∧ ρ ∈ pcfSet a} :=
      Finite.of_injective (fun ρ : {ρ // ρ ∈ F_cov ∧
          ρ ∈ pcfSet a} ↦ (⟨ρ.val, ρ.property.1⟩ : F_cov))
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hcompl : ∀ ρ : {ρ // ρ ∈ F_cov ∧ ρ ∈ pcfSet a}, (bStar ρ.val ρ.property.2)ᶜ ∈ U := fun ρ ↦
      Ultrafilter.compl_mem_iff_notMem.mpr fun hmem ↦
        Set.notMem_empty ρ.val (hne ▸ (⟨ρ.property.2, hmem⟩ : ρ.val ∈ {ρ | ∃ hρ, bStar ρ hρ ∈ U}))
    have hinter : (⋂ ρ : {ρ // ρ ∈ F_cov ∧ ρ ∈ pcfSet a}, (bStar ρ.val ρ.property.2)ᶜ) ∈ U :=
      Filter.iInter_mem.mpr hcompl
    have hunion : (⋃ ρ : {ρ // ρ ∈ F_cov ∧ ρ ∈ pcfSet a}, bStar ρ.val ρ.property.2) ∈ U :=
      U.sets_of_superset U.univ_sets hcov_univ
    have hempty : (⋃ ρ : {ρ // ρ ∈ F_cov ∧ ρ ∈ pcfSet a}, bStar ρ.val ρ.property.2) ∩
        (⋂ ρ : {ρ // ρ ∈ F_cov ∧ ρ ∈ pcfSet a}, (bStar ρ.val ρ.property.2)ᶜ) = ∅ := by
      rw [← Set.compl_iUnion]; exact Set.inter_compl_self _
    exact U.empty_notMem (hempty ▸ U.inter_sets hunion hinter)
  set lam : Cardinal.{u} := wellFounded_lt.min
    {ρ : Cardinal.{u} | ∃ hρ : ρ ∈ pcfSet a, bStar ρ hρ ∈ U} hS_ne
  obtain ⟨hlam_pcf, hlam_U⟩ := wellFounded_lt.min_mem
    {ρ : Cardinal.{u} | ∃ hρ : ρ ∈ pcfSet a, bStar ρ hρ ∈ U} hS_ne
  have hlam_min : ∀ (ρ : Cardinal.{u}) (hρ : ρ ∈ pcfSet a), ρ < lam → bStar ρ hρ ∉ U :=
    fun ρ hρ hlt hmem ↦ wellFounded_lt.not_lt_min
      {ρ : Cardinal.{u} | ∃ hρ : ρ ∈ pcfSet a, bStar ρ hρ ∈ U} ⟨hρ, hmem⟩ hlt
  have hlam_reg : lam.IsRegular := isRegular_of_mem_pcfSet hlam_pcf
  refine ⟨lam, hlam_pcf, hlam_U, hlam_min, ?_⟩
  -- Restrict `a` to `S₀ := B lam hlam_pcf` so `lam = max pcf(a ↾ S₀)`.
  let S₀ : Set ι := B lam hlam_pcf
  have hS₀_ne : S₀.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    exact not_mem_pcfLtIdeal_of_isPcfGenerator ha hlam_pcf (hB lam hlam_pcf)
      (by change S₀ ∈ pcfLtIdeal a lam; rw [hne]; exact (pcfLtIdeal a lam).bot_mem)
  have : Nonempty S₀ := hS₀_ne.to_subtype
  let a₀ : S₀ → Cardinal.{u} := fun i ↦ a i.val
  have ha₀ : IsProgressiveRegularFamily a₀ :=
    isProgressiveRegularFamily_iff.mpr fun i ↦
      ⟨ha.isRegular i.val, (Cardinal.mk_set_le S₀).trans_lt (ha.card_lt i.val)⟩
  have hpcf_a₀ : pcfSet a₀ = pcfSetOn a S₀ := by
    rw [← pcfSetOn_univ, pcfSetOn_subtype_eq ha.pos S₀ Set.univ, Subtype.coe_image_univ]
  have hlam_max_a₀ : IsGreatest (pcfSet a₀) lam := by
    rw [hpcf_a₀]
    refine ⟨?_, mem_pcfLeIdeal_iff_pcfSetOn.mp (hB lam hlam_pcf).mem_pcfLeIdeal⟩
    by_contra hnot
    have hlt : S₀ ∈ pcfLtIdeal a lam := by
      rw [mem_pcfLtIdeal_iff_pcfSetOn]
      intro μ hμ
      exact (mem_pcfLeIdeal_iff_pcfSetOn.mp (hB lam hlam_pcf).mem_pcfLeIdeal μ hμ).lt_of_ne
        fun heq ↦ hnot (heq ▸ hμ)
    exact not_mem_pcfLtIdeal_of_isPcfGenerator ha hlam_pcf (hB lam hlam_pcf) hlt
  obtain ⟨fLam, hfLam_scale, hfLam_pt⟩ :=
    exists_cofinal_isScaleOn_of_isGreatest ha₀ hlam_max_a₀
  have hgen₀ : ∀ ρ (hρ : ρ ∈ pcfSet a₀),
      ∃ (B₀ : Set S₀) (f₀ : ρ.ord.ToType → ∀ i : S₀, (a₀ i).ord.ToType),
        IsPcfGenerator a₀ ρ B₀ ∧ IsScaleOn a₀ (pcfLtIdeal a₀ ρ) B₀ ρ f₀ := fun ρ hρ ↦ by
    obtain ⟨B₀, hB₀⟩ := exists_isPcfGenerator_of_isProgressiveRegularFamily ha₀ hρ
    rcases exists_isScaleOn_of_mem_pcfLeIdeal_of_isProgressiveRegularFamily ha₀ hρ
      hB₀.mem_pcfLeIdeal with hlt | ⟨f₀, hf₀⟩
    · exact False.elim (not_mem_pcfLtIdeal_of_isPcfGenerator ha₀ hρ hB₀ hlt)
    · exact ⟨B₀, f₀, hB₀, hf₀⟩
  choose B₀ f₀ hB₀ hf₀ using hgen₀
  have hb_reg : ∀ j, (b j).IsRegular := fun j ↦ isRegular_of_mem_pcfSet (hb_mem j)
  have : ∀ j, Nonempty (b j).ord.ToType := fun j ↦ nonempty_toType (hb_reg j).pos
  have hproj_ex : ∀ (f : ∀ i : S₀, (a₀ i).ord.ToType) (j : κ) (hj : j ∈ bStar lam hlam_pcf),
      ∃ γ : (b j).ord.ToType,
        {i : S₀ | i ∈ B₀ (b j) (hpcf_a₀.symm ▸ hj) ∧ ¬ f i < f₀ (b j) (hpcf_a₀.symm ▸ hj) γ i} ∈
          pcfLtIdeal a₀ (b j) := fun f j hj ↦
    (isScaleOn_iff.mp (hf₀ (b j) (hpcf_a₀.symm ▸ hj))).2 f
  let proj : (∀ i : S₀, (a₀ i).ord.ToType) → ∀ j : κ, (b j).ord.ToType := fun f j ↦
    if hj : j ∈ bStar lam hlam_pcf then
      wellFounded_lt.min {γ : (b j).ord.ToType |
        {i : S₀ | i ∈ B₀ (b j) (hpcf_a₀.symm ▸ hj) ∧ ¬ f i < f₀ (b j) (hpcf_a₀.symm ▸ hj) γ i} ∈
          pcfLtIdeal a₀ (b j)} (hproj_ex f j hj)
    else Classical.arbitrary (b j).ord.ToType
  have hproj_mem : ∀ f j (hj : j ∈ bStar lam hlam_pcf),
      {i : S₀ | i ∈ B₀ (b j) (hpcf_a₀.symm ▸ hj) ∧
        ¬ f i < f₀ (b j) (hpcf_a₀.symm ▸ hj) (proj f j) i} ∈ pcfLtIdeal a₀ (b j) := fun f j hj ↦ by
    dsimp only [proj]; simp only [hj, ↓reduceDIte]
    exact wellFounded_lt.min_mem
      {γ : (b j).ord.ToType |
        {i : S₀ | i ∈ B₀ (b j) (hpcf_a₀.symm ▸ hj) ∧
          ¬ f i < f₀ (b j) (hpcf_a₀.symm ▸ hj) γ i} ∈ pcfLtIdeal a₀ (b j)}
      (hproj_ex f j hj)
  have hproj_le_on : ∀ {f₁ f₂ : ∀ i : S₀, (a₀ i).ord.ToType} {j : κ}
      (hj : j ∈ bStar lam hlam_pcf),
      {i : S₀ | i ∈ B₀ (b j) (hpcf_a₀.symm ▸ hj) ∧ ¬ f₁ i ≤ f₂ i} ∈ pcfLtIdeal a₀ (b j) →
      proj f₁ j ≤ proj f₂ j := by
    intro f₁ f₂ j hj hle
    have hmem₂ := hproj_mem f₂ j hj
    have hmem₁ : {i : S₀ | i ∈ B₀ (b j) (hpcf_a₀.symm ▸ hj) ∧
        ¬ f₁ i < f₀ (b j) (hpcf_a₀.symm ▸ hj) (proj f₂ j) i} ∈ pcfLtIdeal a₀ (b j) := by
      have hsub : {i : S₀ | i ∈ B₀ (b j) (hpcf_a₀.symm ▸ hj) ∧
            ¬ f₁ i < f₀ (b j) (hpcf_a₀.symm ▸ hj) (proj f₂ j) i} ⊆
          {i : S₀ | i ∈ B₀ (b j) (hpcf_a₀.symm ▸ hj) ∧ ¬ f₁ i ≤ f₂ i} ∪
          {i : S₀ | i ∈ B₀ (b j) (hpcf_a₀.symm ▸ hj) ∧
            ¬ f₂ i < f₀ (b j) (hpcf_a₀.symm ▸ hj) (proj f₂ j) i} := by
        rintro i ⟨hiB, hnot⟩
        by_cases h1 : f₁ i ≤ f₂ i
        · exact Or.inr ⟨hiB, fun h2 ↦ hnot (h1.trans_lt h2)⟩
        · exact Or.inl ⟨hiB, h1⟩
      exact (pcfLtIdeal a₀ (b j)).lower hsub ((pcfLtIdeal a₀ (b j)).sup_mem hle hmem₂)
    conv_lhs => dsimp only [proj]; simp only [hj, ↓reduceDIte]
    exact le_of_not_gt (wellFounded_lt.not_lt_min
      {γ : (b j).ord.ToType |
        {i : S₀ | i ∈ B₀ (b j) (hpcf_a₀.symm ▸ hj) ∧
          ¬ f₁ i < f₀ (b j) (hpcf_a₀.symm ▸ hj) γ i} ∈ pcfLtIdeal a₀ (b j)} hmem₁)
  have hproj_le_of_le : ∀ {f₁ f₂ : ∀ i : S₀, (a₀ i).ord.ToType} {j : κ}
      (hj : j ∈ bStar lam hlam_pcf), (∀ i, f₁ i ≤ f₂ i) → proj f₁ j ≤ proj f₂ j :=
    fun {f₁ f₂ j} hj hle ↦ hproj_le_on hj (by
      have hempty : {i : S₀ | i ∈ B₀ (b j) (hpcf_a₀.symm ▸ hj) ∧ ¬ f₁ i ≤ f₂ i} = ∅ :=
        Set.eq_empty_of_forall_notMem fun i hi ↦ hi.2 (hle i)
      rw [hempty]; exact (pcfLtIdeal a₀ (b j)).bot_mem)
  let g : lam.ord.ToType → ∀ j : κ, (b j).ord.ToType := fun α ↦ proj (fLam α)
  -- Step 1: `g` is weakly `<_U`-monotone (`α < β → g α ≤_U g β`).
  have hg_mono_U : ∀ ⦃α β : lam.ord.ToType⦄, α < β →
      (ultrafilterDualIdeal U).IdealLe (g α) (g β) := by
    intro α β hαβ
    have hE_lt : {i : S₀ | ¬ fLam α i < fLam β i} ∈ pcfLtIdeal a₀ lam := by
      have h1 := (isScaleOn_iff.mp hfLam_scale).1 hαβ
      have hsub : {i : S₀ | ¬ fLam α i < fLam β i} ⊆
          {i : S₀ | i ∈ (Set.univ : Set S₀) ∧ ¬ fLam α i < fLam β i} :=
        fun i hi ↦ ⟨Set.mem_univ i, hi⟩
      exact (pcfLtIdeal a₀ lam).lower hsub h1
    let E : Set ι := Subtype.val '' {i : S₀ | ¬ fLam α i < fLam β i}
    have hE_pcf_lt : ∀ ρ ∈ pcfSetOn a E, ρ < lam := by
      rw [← pcfSetOn_subtype_eq ha.pos S₀]
      exact mem_pcfLtIdeal_iff_pcfSetOn.mp hE_lt
    obtain ⟨FE, hFE_mem, hFE_cov⟩ :=
      exists_finset_generator_cover_of_isProgressiveRegularFamily ha B hB E
    have hFE_notU : ∀ ρ : {ρ // ρ ∈ FE ∧ ρ ∈ pcfSet a}, (bStar ρ.val ρ.property.2)ᶜ ∈ U := fun ρ ↦
      Ultrafilter.compl_mem_iff_notMem.mpr (hlam_min ρ.val ρ.property.2 (hE_pcf_lt ρ.val
          (hFE_mem ρ.val ρ.property.1)))
    have hfin : Finite {ρ // ρ ∈ FE ∧ ρ ∈ pcfSet a} :=
      Finite.of_injective (fun ρ : {ρ // ρ ∈ FE ∧ ρ ∈ pcfSet a} ↦ (⟨ρ.val, ρ.property.1⟩ : FE))
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
    have hgood_U : (bStar lam hlam_pcf ∩
        ⋂ ρ : {ρ // ρ ∈ FE ∧ ρ ∈ pcfSet a}, (bStar ρ.val ρ.property.2)ᶜ) ∈ U :=
      U.inter_sets hlam_U (Filter.iInter_mem.mpr hFE_notU)
    rw [Order.Ideal.idealLe_iff, mem_ultrafilterDualIdeal_iff]
    refine U.sets_of_superset hgood_U fun j ⟨hj_lam, hj_not⟩ ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
    refine hproj_le_on hj_lam ?_
    rw [mem_pcfLtIdeal_iff_pcfSetOn]
    intro μ hμ
    have hsub₁ : {i : S₀ | i ∈ B₀ (b j) (hpcf_a₀.symm ▸ hj_lam) ∧ ¬ fLam α i ≤ fLam β i} ⊆
        B₀ (b j) (hpcf_a₀.symm ▸ hj_lam) := fun _ h ↦ h.1
    have hμ_le : μ ≤ b j :=
      mem_pcfLeIdeal_iff_pcfSetOn.mp (hB₀ (b j) (hpcf_a₀.symm ▸ hj_lam)).mem_pcfLeIdeal μ
        (pcfSetOn_mono hsub₁ hμ)
    refine hμ_le.lt_of_ne fun heq ↦ ?_
    have hsub₂ : {i : S₀ | i ∈ B₀ (b j) (hpcf_a₀.symm ▸ hj_lam) ∧ ¬ fLam α i ≤ fLam β i} ⊆
        {i : S₀ | ¬ fLam α i < fLam β i} := fun _ h hlt ↦ h.2 hlt.le
    have hμE : b j ∈ pcfSetOn a E := by
      rw [← pcfSetOn_subtype_eq ha.pos S₀, ← heq]
      exact pcfSetOn_mono hsub₂ hμ
    obtain ⟨V, hVE, hV⟩ := mem_pcfSetOn_iff.mp hμE
    have hcompl : ∀ ρ : {ρ // ρ ∈ FE ∧ ρ ∈ pcfSet a}, (B ρ.val ρ.property.2)ᶜ ∈ V := fun ρ ↦
      Ultrafilter.compl_mem_iff_notMem.mpr fun hmem ↦
        Set.mem_iInter.mp hj_not ρ (mem_pcfSetOn_iff.mpr ⟨V, hmem, hV⟩)
    obtain ⟨i, hiE, hiC⟩ := V.nonempty_of_mem (V.inter_sets hVE (Filter.iInter_mem.mpr hcompl))
    obtain ⟨ρ, hρ_pcf, hρFE, hiB⟩ := hFE_cov i hiE
    exact Set.mem_iInter.mp hiC ⟨ρ, hρFE, hρ_pcf⟩ hiB
  -- Step 2: Pointwise cofinality of `g` on `bStar lam hlam_pcf` by induction on `δ`.
  have hg_cof_on : ∀ (target : ∀ j : κ, (b j).ord.ToType) (δ : Cardinal.{u}),
      ∃ α : lam.ord.ToType, ∀ j ∈ bStar lam hlam_pcf, b j ≤ δ → target j < g α j := by
    intro target δ
    induction δ using WellFoundedLT.induction with
    | ind δ ih =>
      -- Helper: dominate the single coordinate `b j₀ = δ` (if one exists in `bStar lam hlam_pcf`).
      have hsingle : ∃ α₁ : lam.ord.ToType,
          ∀ j ∈ bStar lam hlam_pcf, b j = δ → target j < g α₁ j := by
        by_cases hex : ∃ j₀ ∈ bStar lam hlam_pcf, b j₀ = δ
        · obtain ⟨j₀, hj₀_lam, hj₀_eq⟩ := hex
          obtain ⟨α₁, hα₁⟩ := hfLam_pt (f₀ (b j₀) (hpcf_a₀.symm ▸ hj₀_lam) (target j₀))
          refine ⟨α₁, fun j hj_lam hjeq ↦ ?_⟩
          have hjj₀ : j = j₀ := hb_inj (hjeq.trans hj₀_eq.symm)
          subst hjj₀
          by_contra! hle
          have hmem := hproj_mem (fLam α₁) j hj_lam
          have hbot : B₀ (b j) (hpcf_a₀.symm ▸ hj_lam) ∈ pcfLtIdeal a₀ (b j) := by
            rcases hle.eq_or_lt with heq | hlt
            · refine (pcfLtIdeal a₀ (b j)).lower ?_ hmem
              intro i hiB
              exact ⟨hiB, fun h1 ↦ (hα₁ i).not_gt (heq ▸ h1)⟩
            · have hinc := (isScaleOn_iff.mp (hf₀ (b j) (hpcf_a₀.symm ▸ hj_lam))).1 hlt
              refine (pcfLtIdeal a₀ (b j)).lower ?_ ((pcfLtIdeal a₀ (b j)).sup_mem hmem hinc)
              intro i hiB
              by_cases h1 : fLam α₁ i < f₀ (b j) (hpcf_a₀.symm ▸ hj_lam) (g α₁ j) i
              · exact Or.inr ⟨hiB, fun h2 ↦ (hα₁ i).not_gt (h1.trans h2)⟩
              · exact Or.inl ⟨hiB, h1⟩
          exact not_mem_pcfLtIdeal_of_isPcfGenerator ha₀ (hpcf_a₀.symm ▸ hj_lam)
            (hB₀ (b j) (hpcf_a₀.symm ▸ hj_lam)) hbot
        · push Not at hex
          have : Nonempty lam.ord.ToType := nonempty_toType hlam_reg.pos
          exact ⟨Classical.arbitrary _, fun j hj hjeq ↦ False.elim (hex j hj hjeq)⟩
      -- Helper: combine two indices `α₀, α₁` into a single `α` dominating both pointwise.
      have hcombine : ∀ α₀ α₁ : lam.ord.ToType,
          ∃ α : lam.ord.ToType, (∀ i, fLam α₀ i ≤ fLam α i) ∧ (∀ i, fLam α₁ i ≤ fLam α i) :=
        fun α₀ α₁ ↦ by
          obtain ⟨α, hα⟩ := hfLam_pt (fun i ↦ max (fLam α₀ i) (fLam α₁ i))
          exact ⟨α, fun i ↦ (le_max_left _ _).trans (hα i).le,
            fun i ↦ (le_max_right _ _).trans (hα i).le⟩
      by_cases hsing : δ.IsSingular
      · -- Case III: `δ` is singular, `η := δ.ord.cof < δ`.
        let η : Cardinal.{u} := δ.ord.cof
        have hη_lt : η < δ := hsing.cof_ord_lt
        obtain ⟨γ, hγ_lt, hγ_sup⟩ := exists_cofinal_lt_of_isSingular hsing hη_lt
        have hη_ne : Nonempty η.ord.ToType := nonempty_toType (by
          change 0 < δ.ord.cof
          rw [← Ordinal.cof_toType]
          have : Nonempty δ.ord.ToType := nonempty_toType hsing.pos
          have : NoMaxOrder δ.ord.ToType := Cardinal.noMaxOrder hsing.aleph0_le
          exact Cardinal.aleph0_pos.trans_le Order.aleph0_le_cof)
        let i₀ : η.ord.ToType := Classical.arbitrary _
        obtain ⟨β₁, hβ₁⟩ := ih (γ i₀) (hγ_lt i₀).2
        choose αSeq hαSeq using fun i : η.ord.ToType ↦ ih (γ i) (hγ_lt i).2
        obtain ⟨h, hh⟩ := pcfLeIdeal_bounded_of_isProgressiveRegularFamily ha₀ η
          (mk_ord_toType η).le (fun i : η.ord.ToType ↦ fLam (αSeq i))
        obtain ⟨β₂, hβ₂⟩ := hfLam_pt h
        obtain ⟨β, hβ_ge1, hβ_ge2⟩ := hcombine β₁ β₂
        refine ⟨β, fun j hj_lam hbj_le ↦ ?_⟩
        have hbj_lt : b j < δ := hbj_le.lt_of_ne fun heq ↦ hsing.not_isRegular (heq ▸ hb_reg j)
        by_cases hlow : b j ≤ γ i₀
        · exact (hβ₁ j hj_lam hlow).trans_le (hproj_le_of_le hj_lam hβ_ge1)
        · have hbj_gt : γ i₀ < b j := lt_of_not_ge hlow
          have hη_lt_bj : η < b j := (hγ_lt i₀).1.trans hbj_gt
          have hex_i : ∃ i : η.ord.ToType, b j ≤ γ i := by
            by_contra! hall
            exact hbj_lt.not_ge (hγ_sup ▸ ciSup_le' fun i ↦ (hall i).le)
          obtain ⟨i, hbj_γi⟩ := hex_i
          have hle_ideal : (pcfLtIdeal a₀ (b j)).IdealLe (fLam (αSeq i)) (fLam β) := by
            have h1 : (pcfLtIdeal a₀ (b j)).IdealLt (fLam (αSeq i)) h :=
              (hh i).mono fun S hS ↦ by
                rw [mem_pcfLtIdeal_iff_pcfSetOn]
                intro μ hμ
                exact (mem_pcfLeIdeal_iff_pcfSetOn.mp hS μ hμ).trans_lt hη_lt_bj
            exact (h1.trans_idealLe ((pcfLtIdeal a₀ (b j)).idealLe_of_le
              fun k ↦ (hβ₂ k).le.trans (hβ_ge2 k))).idealLe
          have hge_proj : g (αSeq i) j ≤ g β j :=
            hproj_le_on hj_lam ((pcfLtIdeal a₀ (b j)).lower (fun _ h ↦ h.2) hle_ideal)
          exact (hαSeq i j hj_lam hbj_γi).trans_le hge_proj
      · -- Non-singular `δ`: finite, successor, or weakly inaccessible.
        by_cases hfin : δ < ℵ₀
        · have : Nonempty lam.ord.ToType := nonempty_toType hlam_reg.pos
          exact ⟨Classical.arbitrary _, fun j _ hle ↦
            False.elim ((hb_reg j).aleph0_le.not_gt (hle.trans_lt hfin))⟩
        · have hδ_reg : δ.IsRegular := Cardinal.IsRegular.of_not_isSingular (not_lt.mp hfin) hsing
          have hpred_ex : ∃ ν < δ, ∀ j, b j < δ → b j ≤ ν := by
            by_cases hlim : Order.IsSuccLimit δ
            · exact hb_inacc δ hδ_reg hlim
            · have hnotp : ¬ Order.IsSuccPrelimit δ := fun hp ↦
                hlim ⟨fun hmin ↦ hδ_reg.ne_zero (le_antisymm (hmin zero_le) zero_le), hp⟩
              have hex : ∃ ν < δ, ∀ ρ < δ, ρ ≤ ν := by
                by_contra! hall
                refine hnotp fun ν hcov ↦ ?_
                obtain ⟨ρ, hρδ, hνρ⟩ := hall ν hcov.1
                exact hcov.2 hνρ hρδ
              obtain ⟨ν, hνδ, hνmax⟩ := hex
              exact ⟨ν, hνδ, fun j hj ↦ hνmax (b j) hj⟩
          obtain ⟨ν, hνδ, hν_bd⟩ := hpred_ex
          obtain ⟨α₀, hα₀⟩ := ih ν hνδ
          obtain ⟨α₁, hα₁⟩ := hsingle
          obtain ⟨α, hα_ge0, hα_ge1⟩ := hcombine α₀ α₁
          refine ⟨α, fun j hj_lam hbj_le ↦ ?_⟩
          rcases hbj_le.lt_or_eq with hlt | heq
          · exact (hα₀ j hj_lam (hν_bd j hlt)).trans_le (hproj_le_of_le hj_lam hα_ge0)
          · exact (hα₁ j hj_lam heq).trans_le (hproj_le_of_le hj_lam hα_ge1)
  -- Step 3: `g` is cofinal modulo `U`; thin `g` to a strictly `<_U`-increasing `lam`-scale!
  have hg_cof_U : ∀ target : ∀ j : κ, (b j).ord.ToType,
      ∃ α : lam.ord.ToType, (ultrafilterDualIdeal U).IdealLt target (g α) := fun target ↦ by
    obtain ⟨α, hα⟩ := hg_cof_on target lam
    refine ⟨α, ?_⟩
    rw [idealLt_ultrafilterDualIdeal_iff]
    refine U.sets_of_superset hlam_U fun j hj_lam ↦ ?_
    exact hα j hj_lam (mem_pcfLeIdeal_iff_pcfSetOn.mp (hB lam hlam_pcf).mem_pcfLeIdeal (b j) hj_lam)
  have hthin_ex : ∀ (α : lam.ord.ToType) (prev : ∀ β < α, lam.ord.ToType),
      ∃ γ : lam.ord.ToType, α ≤ γ ∧
        ∀ β (hβα : β < α), (ultrafilterDualIdeal U).IdealLt (g (prev β hβα)) (g γ) := by
    intro α prev
    have hcard_lt : #(Set.Iio α) < lam :=
      (Cardinal.mk_Iio_lt α (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
        (mk_ord_toType lam)
    obtain ⟨u, hu⟩ :=
        exists_gt_of_card_lt hlam_reg (fun β : Set.Iio α ↦ prev β.val β.property) hcard_lt
    obtain ⟨ξ, hξ⟩ := hg_cof_U (g u)
    let hγ := max α (max u ξ)
    have hle_u : ∀ β : Set.Iio α, (ultrafilterDualIdeal U).IdealLe (g (prev β.val β.property))
        (g u) :=
      fun β ↦ hg_mono_U (hu β)
    have hle_ξ : (ultrafilterDualIdeal U).IdealLe (g ξ) (g hγ) := by
      rcases (le_max_right u ξ |>.trans (le_max_right α _)).eq_or_lt with heq | hlt
      · exact heq ▸ (ultrafilterDualIdeal U).idealLe_refl _
      · exact hg_mono_U hlt
    exact ⟨hγ, le_max_left _ _, fun β hβα ↦ (hle_u ⟨β, hβα⟩).trans_idealLt (hξ.trans_idealLe hle_ξ)⟩
  let stepIdx : ∀ α : lam.ord.ToType, (∀ β < α, lam.ord.ToType) → lam.ord.ToType :=
    fun α ih ↦ Classical.choose (hthin_ex α ih)
  let idx : lam.ord.ToType → lam.ord.ToType := WellFounded.fix wellFounded_lt stepIdx
  have hidx_spec : ∀ α : lam.ord.ToType,
      α ≤ idx α ∧ ∀ β < α, (ultrafilterDualIdeal U).IdealLt (g (idx β)) (g (idx α)) := fun α ↦ by
    have hfix : idx α = stepIdx α (fun β _ ↦ idx β) := WellFounded.fix_eq wellFounded_lt stepIdx α
    rw [hfix]
    exact Classical.choose_spec (hthin_ex α (fun β _ ↦ idx β))
  rw [hasUltrafilterTrueCofinality_iff]
  refine ⟨isProper_ultrafilterDualIdeal U, hlam_reg, fun α ↦ g (idx α),
    fun α β hαβ ↦ (hidx_spec β).2 α hαβ, fun target ↦ ?_⟩
  obtain ⟨ξ, hξ⟩ := hg_cof_U target
  refine ⟨ξ, ?_⟩
  rcases (hidx_spec ξ).1.eq_or_lt with heq | hlt
  · dsimp only; rw [← heq]; exact hξ
  · exact hξ.trans_idealLe (hg_mono_U hlt)

/-- **Shelah's PCF Transitivity Theorem (Lemma 29)**: if `a : ι → Cardinal.{u}` is progressive and
`b : κ → Cardinal.{u}` is an injective family in `pcfSet a` that is bounded below every weakly
inaccessible cardinal, then `pcfSet b ⊆ pcfSet a`. -/
theorem pcfSet_subset_of_subset_pcfSet_of_bdd_inaccessible {ι κ : Type u}
    {a : ι → Cardinal.{u}} (ha : IsProgressiveRegularFamily a)
    {b : κ → Cardinal.{u}} (hb_inj : Function.Injective b) (hb_mem : ∀ j, b j ∈ pcfSet a)
    (hb_inacc : ∀ δ : Cardinal.{u}, δ.IsRegular → Order.IsSuccLimit δ →
      ∃ ν < δ, ∀ j, b j < δ → b j ≤ ν) :
    pcfSet b ⊆ pcfSet a := by
  classical
  choose B hB using fun ρ (hρ : ρ ∈ pcfSet a) ↦
    exists_isPcfGenerator_of_isProgressiveRegularFamily ha hρ
  intro lam hlam
  obtain ⟨U, hU⟩ := mem_pcfSet_iff.mp hlam
  obtain ⟨lam', hlam'_pcf, _, _, hU'⟩ :=
    hasUltrafilterTrueCofinality_pullback_eq_min ha hb_inj hb_mem hb_inacc B hB U
  have heq : lam = lam' := hU.unique hU'
  exact heq ▸ hlam'_pcf

/-- **Shelah's Pullback Generator Theorem (Lemma 29)**: under the hypotheses of Lemma 29, for any
generating sequence `B ρ hρ` for `a` and any `lam ∈ pcfSet a`, the pullback set
`{j : κ | b j ∈ pcfSetOn a (B lam hlam)}` is a PCF generator for `lam` in `b`. -/
theorem isPcfGenerator_pullback_of_subset_pcfSet {ι κ : Type u}
    {a : ι → Cardinal.{u}} (ha : IsProgressiveRegularFamily a)
    {b : κ → Cardinal.{u}} (hb_inj : Function.Injective b) (hb_mem : ∀ j, b j ∈ pcfSet a)
    (hb_inacc : ∀ δ : Cardinal.{u}, δ.IsRegular → Order.IsSuccLimit δ →
      ∃ ν < δ, ∀ j, b j < δ → b j ≤ ν)
    (B : ∀ ρ : Cardinal.{u}, ρ ∈ pcfSet a → Set ι)
    (hB : ∀ ρ (hρ : ρ ∈ pcfSet a), IsPcfGenerator a ρ (B ρ hρ))
    {lam : Cardinal.{u}} (hlam_a : lam ∈ pcfSet a) :
    IsPcfGenerator b lam {j : κ | b j ∈ pcfSetOn a (B lam hlam_a)} := by
  let bStar : ∀ ρ : Cardinal.{u}, ρ ∈ pcfSet a → Set κ :=
    fun ρ hρ ↦ {j : κ | b j ∈ pcfSetOn a (B ρ hρ)}
  have hbStar_le : bStar lam hlam_a ∈ pcfLeIdeal b lam := by
    rw [mem_pcfLeIdeal_iff_pcfSetOn]
    intro μ hμ
    obtain ⟨U, hUmem, hU⟩ := mem_pcfSetOn_iff.mp hμ
    obtain ⟨lam', _, _, hmin, hU'⟩ :=
      hasUltrafilterTrueCofinality_pullback_eq_min ha hb_inj hb_mem hb_inacc B hB U
    have heq : μ = lam' := hU.unique hU'
    rw [heq]
    by_contra! hlt
    exact hmin lam hlam_a hlt hUmem
  rw [isPcfGenerator_iff]
  refine le_antisymm ?_ (sup_le (pcfLtIdeal_le_pcfLeIdeal b lam)
    (Order.Ideal.principal_le_iff.mpr hbStar_le))
  intro C hC
  rw [Order.Ideal.mem_sup]
  refine ⟨C \ bStar lam hlam_a, ?_, bStar lam hlam_a, Order.Ideal.mem_principal_self,
    fun j hj ↦ by by_cases h : j ∈ bStar lam hlam_a; exacts [Or.inr h, Or.inl ⟨hj, h⟩]⟩
  rw [mem_pcfLtIdeal_iff_pcfSetOn]
  intro μ hμ
  obtain ⟨U, hUmem, hU⟩ := mem_pcfSetOn_iff.mp hμ
  have hCU : C ∈ U := U.sets_of_superset hUmem Set.sdiff_subset
  have hnot_bStar : bStar lam hlam_a ∉ U := fun hmem ↦
    U.empty_notMem (by
      have hempty : (C \ bStar lam hlam_a) ∩ bStar lam hlam_a = ∅ := Set.sdiff_inter_self
      exact hempty ▸ U.inter_sets hUmem hmem)
  have hμ_le : μ ≤ lam :=
    mem_pcfLeIdeal_iff_pcfSetOn.mp hC μ (mem_pcfSetOn_iff.mpr ⟨U, hCU, hU⟩)
  refine hμ_le.lt_of_ne fun heq ↦ ?_
  obtain ⟨lam', hlam'_a, hlam'_U, _, hU'⟩ :=
    hasUltrafilterTrueCofinality_pullback_eq_min ha hb_inj hb_mem hb_inacc B hB U
  have heq' : lam = lam' := heq.symm.trans (hU.unique hU')
  exact hnot_bStar (by subst heq'; exact hlam'_U)

end GeneralTransitivity

end PaperLib.SetTheory.Pcf
