/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Pcf.CharacteristicFunctions

import PaperLib.SetTheory.Cardinal.ClubFilter
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Smooth PCF Generators (`[Sh:430, Claim 6.7]`)

Under standard Lean axioms, this module builds on `PaperLib.SetTheory.Pcf.CharacteristicFunctions`
and `PaperLib.SetTheory.Pcf.ProgressiveTransitivity` to prove Shelah's Smooth Generator Theorem:

Every injective progressive regular family `a : ι → Cardinal.{u}` admits a smooth generating
sequence `B : ι → Set ι` such that `IsPcfGenerator a (a x) (B x)` for every `x : ι` and
`y ∈ B x → B y ⊆ B x` (`exists_smooth_isPcfGenerator_of_isProgressiveRegularFamily`).

The proof is completely elementary (avoiding `$H(\chi)$` and elementary submodels): after separating
the at most two coordinates `≤ #ι⁺⁺`, we run a `δ = #ι⁺⁺`-chain coupled with the `ω`-step
transitive closure of the characteristic-function generators from `isPcfGenerator_clubMinSup_eq`.

## References

* S. Shelah, *Further cardinal arithmetic* (`[Sh:430]`), Israel J. Math. 95 (1996), 61–114,
  Claim 6.7.
* S. Shelah, *Cardinal Arithmetic* (1994), Oxford Logic Guides 29, Oxford University Press,
  Chapter II and Chapter VIII.
* U. Abraham and M. Magidor, *Cardinal Arithmetic*, Handbook of Set Theory (2010), 1149–1227.
-/

public section

open Cardinal Function Order Ordinal Set
open SetTheory.WadgeMeasurablePcfGen

universe u

namespace PaperLib.SetTheory.Pcf

section SmoothGenerators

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

private lemma hasUltrafilterTrueCofinality_pure {ι : Type u} {a : ι → Cardinal.{u}}
    (ha_pos : ∀ i, 0 < a i) {i₀ : ι} (hreg : (a i₀).IsRegular) :
    HasUltrafilterTrueCofinality a (pure i₀) (a i₀) := by
  classical
  have : ∀ i, Nonempty (a i).ord.ToType := fun i ↦ nonempty_toType (ha_pos i)
  have : NoMaxOrder (a i₀).ord.ToType := Cardinal.noMaxOrder hreg.aleph0_le
  rw [hasUltrafilterTrueCofinality_iff]
  refine ⟨isProper_ultrafilterDualIdeal _,
    hreg, fun (α : (a i₀).ord.ToType) i ↦ if h : i = i₀ then h ▸ α else Classical.arbitrary _,
    fun α β hαβ ↦ ?_, fun g ↦ ?_⟩
  · rw [Order.Ideal.idealLt_iff, mem_ultrafilterDualIdeal_iff, Ultrafilter.mem_pure]
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, ↓reduceDIte]
    exact hαβ
  · obtain ⟨α, hα⟩ := exists_gt (g i₀)
    refine ⟨α, ?_⟩
    rw [Order.Ideal.idealLt_iff, mem_ultrafilterDualIdeal_iff, Ultrafilter.mem_pure]
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, ↓reduceDIte]
    exact hα

private lemma exists_smooth_isPcfGenerator_of_two_succ_lt {ι : Type u} {a : ι → Cardinal.{u}}
    (ha : IsProgressiveRegularFamily a) (hinf : ℵ₀ ≤ #ι)
    (hδ_lt_a : ∀ i, Order.succ (Order.succ #ι) < a i) :
    ∃ B : ι → Set ι,
      (∀ x : ι, IsPcfGenerator a (a x) (B x)) ∧
      (∀ x y : ι, y ∈ B x → B y ⊆ B x) := by
  classical
  let θ : Cardinal.{u} := Order.succ #ι
  let δ : Cardinal.{u} := Order.succ θ
  have hθ_reg : θ.IsRegular := Cardinal.isRegular_succ hinf
  have hδ_reg : δ.IsRegular := Cardinal.isRegular_succ hθ_reg.aleph0_le
  have hδ_unc : ℵ₀ < δ := hinf.trans_lt ((Order.lt_succ #ι).trans (Order.lt_succ θ))
  have hι_lt_δ : #ι < δ := (Order.lt_succ #ι).trans (Order.lt_succ θ)
  have : Nonempty δ.ord.ToType := nonempty_toType hδ_reg.pos
  have : ∀ i, Nonempty (a i).ord.ToType := fun i ↦ nonempty_toType (ha.pos i)
  have ha_mem : ∀ x : ι, a x ∈ pcfSet a := fun x ↦
    mem_pcfSet_iff.mpr ⟨pure x, hasUltrafilterTrueCofinality_pure ha.pos (ha.isRegular x)⟩
  -- Pick base generators `B₀ x`, scales `f x`, and `fStarGen` bounds `g₀ x`.
  choose B₀ hB₀ using fun x : ι ↦
    exists_isPcfGenerator_of_isProgressiveRegularFamily ha (ha_mem x)
  choose f hf using fun x : ι ↦
    (exists_isScaleOn_of_mem_pcfLeIdeal_of_isProgressiveRegularFamily ha (ha_mem x)
      (hB₀ x).mem_pcfLeIdeal).resolve_left (not_mem_pcfLtIdeal_of_isPcfGenerator ha (ha_mem x)
        (hB₀ x))
  choose g₀ hg₀ using fun x : ι ↦
    pcfLeIdeal_bounded_of_isProgressiveRegularFamily ha (a x) (mk_ord_toType (a x)).le
      (fStarGen δ (f x))
  -- Transitive closure `bClos b₀` and extended characteristic functions `FClos b₀`.
  let bIter (b₀ : ι → Set ι) : ℕ → ι → Set ι :=
    Nat.rec b₀ fun _ prev x ↦ prev x ∪ ⋃ z ∈ prev x, b₀ z
  let bClos (b₀ : ι → Set ι) (x : ι) : Set ι := ⋃ n : ℕ, bIter b₀ n x
  have hbClos_trans : ∀ (b₀ : ι → Set ι) (x y : ι), y ∈ bClos b₀ x → bClos b₀ y ⊆ bClos b₀ x := by
    intro b₀ x y hy
    obtain ⟨n, hyn⟩ := Set.mem_iUnion.mp hy
    have haux : ∀ m : ℕ, ∀ z ∈ bIter b₀ m y, z ∈ bIter b₀ (n + m + 1) x := by
      intro m
      induction m with
      | zero =>
        intro z hz
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨y, hyn, hz⟩)
      | succ m ih =>
        intro z hz
        rcases hz with hzm | hstep
        · rw [show n + (m + 1) + 1 = (n + m + 1) + 1 by omega]
          exact Or.inl (ih z hzm)
        · obtain ⟨w, hwm, hzw⟩ := Set.mem_iUnion₂.mp hstep
          rw [show n + (m + 1) + 1 = (n + m + 1) + 1 by omega]
          exact Or.inr (Set.mem_iUnion₂.mpr ⟨w, ih w hwm, hzw⟩)
    intro z hz
    obtain ⟨m, hzm⟩ := Set.mem_iUnion.mp hz
    exact Set.mem_iUnion.mpr ⟨n + m + 1, haux m z hzm⟩
  let FIter (b₀ : ι → Set ι) :
      ℕ → ∀ x : ι, (a x).ord.ToType → ∀ y : ι, (a y).ord.ToType :=
    Nat.rec (motive := fun _ ↦ ∀ x : ι, (a x).ord.ToType → ∀ y : ι, (a y).ord.ToType)
      (fun x α y ↦ fStarGen δ (f x) α y) fun n prev x α y ↦
      @ite _ (y ∈ bIter b₀ n x) (Classical.propDecidable _) (prev x α y)
        (@dite _ (∃ z, z ∈ bIter b₀ n x ∧ y ∈ b₀ z) (Classical.propDecidable _)
          (fun h ↦ fStarGen δ (f (Classical.choose h)) (prev x α (Classical.choose h)) y)
          (fun _ ↦ prev x α y))
  let FClos (b₀ : ι → Set ι) (x : ι) (α : (a x).ord.ToType) (y : ι) : (a y).ord.ToType :=
    @dite _ (∃ n : ℕ, y ∈ bIter b₀ n x) (Classical.propDecidable _)
      (fun h ↦ FIter b₀ (@Nat.find _ (fun _ ↦ Classical.propDecidable _) h) x α y)
      (fun _ ↦ fStarGen δ (f x) α y)
  have hFClos_eq : ∀ (b₀ : ι → Set ι) (χ_δ : ∀ y, (a y).ord.ToType),
      (∀ x, ∀ y ∈ b₀ x, fStarGen δ (f x) (χ_δ x) y = χ_δ y) →
      ∀ x, ∀ y ∈ bClos b₀ x, FClos b₀ x (χ_δ x) y = χ_δ y := by
    intro b₀ χ_δ hbase
    have hiter : ∀ n x, ∀ y ∈ bIter b₀ n x, FIter b₀ n x (χ_δ x) y = χ_δ y := by
      intro n
      induction n with
      | zero => exact hbase
      | succ n ih =>
        intro x y hy
        have hstep_eq : FIter b₀ (n + 1) x (χ_δ x) y =
            @ite _ (y ∈ bIter b₀ n x) (Classical.propDecidable _) (FIter b₀ n x (χ_δ x) y)
              (@dite _ (∃ z, z ∈ bIter b₀ n x ∧ y ∈ b₀ z) (Classical.propDecidable _)
                (fun h ↦ fStarGen δ (f (Classical.choose h))
                  (FIter b₀ n x (χ_δ x) (Classical.choose h)) y)
                (fun _ ↦ FIter b₀ n x (χ_δ x) y)) := rfl
        rw [hstep_eq]
        rcases Classical.em (y ∈ bIter b₀ n x) with hyn | hyn
        · rw [(@ite_eq_left_iff _ (y ∈ bIter b₀ n x) (Classical.propDecidable _) _ _).mpr
            fun h ↦ False.elim (h hyn)]
          exact ih x y hyn
        · have hex : ∃ z, z ∈ bIter b₀ n x ∧ y ∈ b₀ z := by
            rcases hy with h1 | h2
            · exact False.elim (hyn h1)
            · obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.mp h2
              exact ⟨z, hz, hyz⟩
          rw [(@ite_eq_right_iff _ (y ∈ bIter b₀ n x) (Classical.propDecidable _) _ _).mpr
            fun h ↦ False.elim (hyn h)]
          rw [dite_eq_left_of_eq_true (eq_true hex)]
          rw [ih x _ (Classical.choose_spec hex).1]
          exact hbase _ y (Classical.choose_spec hex).2
    intro x y hy
    have hex : ∃ n : ℕ, y ∈ bIter b₀ n x := Set.mem_iUnion.mp hy
    dsimp only [FClos]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact hiter (@Nat.find _ (fun _ ↦ Classical.propDecidable _) hex) x y
      (@Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) hex)
  choose gClos hgClos using fun (b₀ : ι → Set ι) (x : ι) ↦
    pcfLeIdeal_bounded_of_isProgressiveRegularFamily ha (a x) (mk_ord_toType (a x)).le
      (FClos b₀ x)
  -- Construct the `δ`-chain `χ : δ.ord.ToType → ∀ y, (a y).ord.ToType`.
  have hsucc_ex : ∀ (k : δ.ord.ToType) (prev : ∀ r < k, ∀ y, (a y).ord.ToType)
      (k₀ : δ.ord.ToType) (hk₀ : k₀ < k),
      ∃ u : ∀ y, (a y).ord.ToType,
        (∀ y, prev k₀ hk₀ y < u y) ∧
        (∀ y x, g₀ x y < u y) ∧
        (∀ y x, f x (prev k₀ hk₀ x) y < u y) ∧
        (∀ y, ∃ β < u y,
          {z : ι | z ∈ B₀ y ∧ ¬ prev k₀ hk₀ z < f y β z} ∈ pcfLtIdeal a (a y)) ∧
        (∀ y (m : Set.Iio k₀) (x : ι),
          gClos (fun x' ↦ {z | prev m.val (m.property.trans hk₀) z < f x' (prev k₀ hk₀ x') z}) x y <
            u y) := fun k prev k₀ hk₀ ↦ by
    have hcoord : ∀ y : ι, ∃ uy : (a y).ord.ToType,
        prev k₀ hk₀ y < uy ∧
        (∀ x, g₀ x y < uy) ∧
        (∀ x, f x (prev k₀ hk₀ x) y < uy) ∧
        (∃ β < uy, {z : ι | z ∈ B₀ y ∧ ¬ prev k₀ hk₀ z < f y β z} ∈ pcfLtIdeal a (a y)) ∧
        (∀ (m : Set.Iio k₀) (x : ι),
          gClos (fun x' ↦ {z | prev m.val (m.property.trans hk₀) z < f x' (prev k₀ hk₀ x') z}) x y <
            uy) := fun y ↦ by
      obtain ⟨β_y, hβ_y⟩ := (isScaleOn_iff.mp (hf y)).2 (prev k₀ hk₀)
      let idx : Type u := ULift Bool ⊕ ι ⊕ ι ⊕ (Set.Iio k₀ × ι)
      let vals : idx → (a y).ord.ToType := fun q ↦
        match q with
        | Sum.inl (ULift.up false) => prev k₀ hk₀ y
        | Sum.inl (ULift.up true) => β_y
        | Sum.inr (Sum.inl x) => g₀ x y
        | Sum.inr (Sum.inr (Sum.inl x)) => f x (prev k₀ hk₀ x) y
        | Sum.inr (Sum.inr (Sum.inr ⟨m, x⟩)) =>
            gClos (fun x' ↦ {z | prev m.val (m.property.trans hk₀) z < f x' (prev k₀ hk₀ x') z}) x y
      have hcard : #idx < a y := by
        have hbool : #(ULift.{u} Bool) = 2 := by simp
        have hprod : #(Set.Iio k₀ × ι) < δ := by
          rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
          exact Cardinal.mul_lt_of_lt hδ_reg.aleph0_le (mk_Iio_toType_lt k₀) hι_lt_δ
        have h1 : #idx = 2 + (#ι + (#ι + #(Set.Iio k₀ × ι))) := by
          simp only [idx, Cardinal.mk_sum, hbool, Cardinal.lift_id]
        rw [h1]
        have h2 : (2 : Cardinal.{u}) < δ := (Cardinal.natCast_lt_aleph0 (n := 2)).trans hδ_unc
        exact (Cardinal.add_lt_of_lt hδ_reg.aleph0_le h2
          (Cardinal.add_lt_of_lt hδ_reg.aleph0_le hι_lt_δ
            (Cardinal.add_lt_of_lt hδ_reg.aleph0_le hι_lt_δ hprod))).trans (hδ_lt_a y)
      obtain ⟨uy, huy⟩ := exists_gt_of_card_lt (ha.isRegular y) vals hcard
      exact ⟨uy, huy (Sum.inl (ULift.up false)),
        fun x ↦ huy (Sum.inr (Sum.inl x)),
        fun x ↦ huy (Sum.inr (Sum.inr (Sum.inl x))),
        ⟨β_y, huy (Sum.inl (ULift.up true)), hβ_y⟩,
        fun m x ↦ huy (Sum.inr (Sum.inr (Sum.inr ⟨m, x⟩)))⟩
    choose u hu1 hu2 hu3 hu4 hu5 using hcoord
    exact ⟨u, hu1, hu2, hu3, hu4, hu5⟩
  let step : ∀ k : δ.ord.ToType, (∀ r < k, ∀ y, (a y).ord.ToType) → ∀ y, (a y).ord.ToType :=
    fun k ih ↦
      if hne : (Set.Iio k).Nonempty then
        if hlim : Order.IsSuccLimit k then
          fun y ↦ wfSup (Set.range fun r : Set.Iio k ↦ ih r.val r.property y)
        else
          have hmax : ∃ k₀ < k, ∀ r < k, r ≤ k₀ := by
            by_contra! hall
            exact hlim (Order.isLimitElement_iff_isSuccLimit.mp ⟨hne,
              fun x hx ↦ let ⟨y, hyk, hxy⟩ := hall x hx; ⟨y, hxy, hyk⟩⟩)
          Classical.choose (hsucc_ex k ih (Classical.choose hmax) (Classical.choose_spec hmax).1)
      else fun _ ↦ Classical.arbitrary _
  let χ : δ.ord.ToType → ∀ y, (a y).ord.ToType := WellFounded.fix wellFounded_lt step
  have hχ_eq : ∀ k, χ k = step k (fun r _ ↦ χ r) := fun k ↦ WellFounded.fix_eq wellFounded_lt step k
  have hχ_lim : ∀ k : δ.ord.ToType, (Set.Iio k).Nonempty → Order.IsSuccLimit k →
      ∀ y, IsLUB (Set.range fun r : Set.Iio k ↦ χ r.val y) (χ k y) := fun k hne hlim y ↦ by
    have hbdd : BddAbove (Set.range fun r : Set.Iio k ↦ χ r.val y) := by
      obtain ⟨u, hu⟩ := exists_ge_of_card_lt (ha.isRegular y)
        (fun r : Set.Iio k ↦ χ r.val y) ((mk_Iio_toType_lt k).trans (hδ_lt_a y))
      exact ⟨u, by rintro _ ⟨r, rfl⟩; exact hu r⟩
    rw [hχ_eq k]; dsimp only [step]; simp only [hne, hlim, ↓reduceDIte]
    exact isLUB_wfSup hbdd
  have hχ_succ : ∀ k : δ.ord.ToType, ∃ k' : δ.ord.ToType,
      k < k' ∧ (∀ r < k', r ≤ k) ∧
      (∀ y, χ k y < χ k' y) ∧
      (∀ y x, g₀ x y < χ k' y) ∧
      (∀ y x, f x (χ k x) y < χ k' y) ∧
      (∀ y, ∃ β < χ k' y,
        {z : ι | z ∈ B₀ y ∧ ¬ χ k z < f y β z} ∈ pcfLtIdeal a (a y)) ∧
      (∀ y (m : Set.Iio k) (x : ι),
        gClos (fun x' ↦ {z | χ m.val z < f x' (χ k x') z}) x y < χ k' y) := fun k ↦ by
    obtain ⟨k', hkk', hk'_max⟩ := exists_succ_in_toType hδ_reg k
    have hne' : (Set.Iio k').Nonempty := ⟨k, hkk'⟩
    have hnotlim' : ¬ Order.IsSuccLimit k' := fun hlim' ↦ by
      obtain ⟨y, hky, hyk'⟩ := (Order.isLimitElement_iff_isSuccLimit.mpr hlim').2 k hkk'
      exact (hk'_max y hyk').not_gt hky
    have hmax_ex : ∃ k₀ < k', ∀ r < k', r ≤ k₀ := ⟨k, hkk', hk'_max⟩
    have heq_k : Classical.choose hmax_ex = k :=
      le_antisymm (hk'_max _ (Classical.choose_spec hmax_ex).1)
        ((Classical.choose_spec hmax_ex).2 k hkk')
    have hχk' : χ k' = Classical.choose
        (hsucc_ex k' (fun r _ ↦ χ r) (Classical.choose hmax_ex)
          (Classical.choose_spec hmax_ex).1) := by
      rw [hχ_eq k']; dsimp only [step]; simp only [hne', hnotlim', ↓reduceDIte]
    have hspec := Classical.choose_spec
      (hsucc_ex k' (fun r _ ↦ χ r) (Classical.choose hmax_ex) (Classical.choose_spec hmax_ex).1)
    rw [← hχk'] at hspec
    refine ⟨k', hkk', hk'_max, ?_⟩
    generalize Classical.choose hmax_ex = k₀ at hspec heq_k
    subst heq_k
    exact hspec
  have hχ_strict : ∀ ⦃k₁ k₂ : δ.ord.ToType⦄, k₁ < k₂ → ∀ y, χ k₁ y < χ k₂ y := by
    intro k₁ k₂ hlt
    induction k₂ using WellFoundedLT.induction with
    | ind k₂ ih₂ =>
      have hne₂ : (Set.Iio k₂).Nonempty := ⟨k₁, hlt⟩
      by_cases hlim₂ : Order.IsSuccLimit k₂
      · obtain ⟨k', hk₁k', hk'_max⟩ := exists_succ_in_toType hδ_reg k₁
        have hk'k₂ : k' < k₂ := by
          obtain ⟨z, hk₁z, hzk₂⟩ := (Order.isLimitElement_iff_isSuccLimit.mpr hlim₂).2 k₁ hlt
          exact (le_of_not_gt fun hlt' ↦ hk₁z.not_ge (hk'_max z hlt')).trans_lt hzk₂
        intro y
        exact (ih₂ k' hk'k₂ hk₁k' y).trans_le
          ((hχ_lim k₂ hne₂ hlim₂ y).1 (Set.mem_range_self (⟨k', hk'k₂⟩ : Set.Iio k₂)))
      · have hmax : ∃ k₀ < k₂, ∀ r < k₂, r ≤ k₀ := by
          by_contra! hall
          exact hlim₂ (Order.isLimitElement_iff_isSuccLimit.mp ⟨hne₂,
            fun x hx ↦ let ⟨y, hyk, hxy⟩ := hall x hx; ⟨y, hxy, hyk⟩⟩)
        obtain ⟨k₀, hk₀k₂, hk₀_max⟩ := hmax
        obtain ⟨k', hk₀k', hk'_max, hsp⟩ := hχ_succ k₀
        have hk'eq : k' = k₂ := le_antisymm
          (le_of_not_gt fun h2 ↦ hk₀k₂.not_ge (hk'_max k₂ h2))
          (le_of_not_gt fun h2 ↦ hk₀k'.not_ge (hk₀_max k' h2))
        subst hk'eq
        intro y
        rcases (hk₀_max k₁ hlt).eq_or_lt with rfl | hk₁k₀
        · exact hsp.1 y
        · exact (ih₂ k₀ hk₀k' hk₁k₀ y).trans (hsp.1 y)
  have hχ_mono : ∀ ⦃k₁ k₂ : δ.ord.ToType⦄, k₁ ≤ k₂ → ∀ y, χ k₁ y ≤ χ k₂ y := fun k₁ k₂ hle y ↦
    hle.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) (fun h ↦ (hχ_strict h y).le)
  have hχ_bdd : ∀ y, BddAbove (Set.range fun k ↦ χ k y) := fun y ↦ by
    obtain ⟨u, hu⟩ := exists_ge_of_card_lt (ha.isRegular y) (fun k ↦ χ k y)
      ((mk_ord_toType δ).trans_lt (hδ_lt_a y))
    exact ⟨u, by rintro _ ⟨k, rfl⟩; exact hu k⟩
  let χ_δ : ∀ y, (a y).ord.ToType := fun y ↦ wfSup (Set.range fun k ↦ χ k y)
  have hχ_δ_lub : ∀ y, IsLUB (Set.range fun k ↦ χ k y) (χ_δ y) := fun y ↦ isLUB_wfSup (hχ_bdd y)
  -- Apply Lemma 24 simultaneously to every `x : ι` with `η k = χ k x`.
  have hL24 : ∀ x : ι,
      Order.cof (Set.Iio (χ_δ x)) = δ ∧
      (∀ y, clubMinSup (f x) (χ_δ x) y ≤ χ_δ y) ∧
      IsPcfGenerator a (a x) {y : ι | clubMinSup (f x) (χ_δ x) y = χ_δ y} := fun x ↦ by
    have h24 := isPcfGenerator_clubMinSup_eq ha hδ_reg hδ_unc hι_lt_δ hδ_lt_a (ha_mem x)
      (hB₀ x) (hf x) (hg₀ x) hχ_mono hχ_δ_lub
      (fun _ _ h ↦ hχ_strict h x) (fun k hne hlim ↦ hχ_lim k hne hlim x) (hχ_δ_lub x)
      (fun y ↦ by
        obtain ⟨k', _, _, hsp⟩ := hχ_succ (Classical.arbitrary _)
        exact (hsp.2.1 y x).trans_le ((hχ_δ_lub y).1 (Set.mem_range_self k')))
      (fun k ↦ by
        obtain ⟨k', hkk', _, hsp⟩ := hχ_succ k
        exact ⟨k', hkk', fun y ↦ hsp.2.2.1 y x⟩)
      (fun k ↦ by
        obtain ⟨k', hkk', _, hsp⟩ := hχ_succ k
        obtain ⟨β, hβ, hdom⟩ := hsp.2.2.2.1 x
        exact ⟨k', β, hkk', hβ, hdom⟩)
    exact ⟨h24.1, h24.2.1, h24.2.2.1⟩
  -- For each `x : ι`, pull back the club `C_x` to a club `D x ⊆ δ.ord.ToType` and pick `k₀ x`.
  have hD_ex : ∀ x : ι, ∃ (D : Set δ.ord.ToType) (k₀ : δ.ord.ToType),
      IsClub D ∧
      (∀ k ∈ D, ∀ y, f x (χ k x) y ≤ clubMinSup (f x) (χ_δ x) y) ∧
      (∀ y, clubMinSup (f x) (χ_δ x) y ≠ χ_δ y → clubMinSup (f x) (χ_δ x) y < χ k₀ y) := by
    intro x
    obtain ⟨hcof_x, hle_x, _⟩ := hL24 x
    obtain ⟨C, hC_club, hC_le⟩ :=
      exists_isClub_forall_le_clubMinSup hδ_reg hδ_unc hι_lt_δ ha.isRegular hδ_lt_a (f x) hcof_x
    obtain ⟨hlt_x, _, hclub_e⟩ := isClub_range_of_strictMono_continuous hδ_reg
      (fun _ _ h ↦ hχ_strict h x) (fun k hne hlim ↦ hχ_lim k hne hlim x) (hχ_δ_lub x)
    let e : δ.ord.ToType → Set.Iio (χ_δ x) := fun k ↦ ⟨χ k x, hlt_x k⟩
    have he_strict : StrictMono e := fun _ _ h ↦ hχ_strict h x
    let D : Set δ.ord.ToType := e ⁻¹' C
    have hD_club : IsClub D := by
      refine ⟨?_, ?_⟩
      · rw [dirSupClosed_iff_of_linearOrder]
        intro S hS hSne k hklub
        by_cases hkS : k ∈ S
        · exact hS hkS
        · have hklim : (Set.Iio k).Nonempty ∧ Order.IsSuccLimit k := by
            obtain ⟨s₀, hs₀⟩ := hSne
            have hs₀k : s₀ < k := (hklub.1 hs₀).lt_of_ne fun heq ↦ hkS (heq ▸ hs₀)
            refine ⟨⟨s₀, hs₀k⟩,
              Order.isLimitElement_iff_isSuccLimit.mp ⟨⟨s₀, hs₀k⟩, fun z hzk ↦ ?_⟩⟩
            by_contra! hall
            have hzub : z ∈ upperBounds S := fun s hs ↦
              le_of_not_gt fun hzs ↦ (hall s hzs).not_gt
                ((hklub.1 hs).lt_of_ne fun heq ↦ hkS (heq ▸ hs))
            exact hzk.not_ge (hklub.2 hzub)
          have hlub_e : IsLUB (e '' S) (e k) := by
            refine ⟨by rintro _ ⟨s, hs, rfl⟩; exact he_strict.monotone (hklub.1 hs),
              fun ⟨u, hu⟩ hub ↦ ?_⟩
            change χ k x ≤ u
            refine (hχ_lim k hklim.1 hklim.2 x).2 ?_
            rintro _ ⟨⟨r, hrk⟩, rfl⟩
            have hnotub : ¬ r ∈ upperBounds S := fun h ↦ hrk.not_ge (hklub.2 h)
            rw [upperBounds, Set.mem_ofPred_eq, not_forall] at hnotub
            obtain ⟨s, hs⟩ := hnotub
            push Not at hs
            exact (hχ_strict hs.2 x).le.trans (hub ⟨s, hs.1, rfl⟩)
          exact hC_club.dirSupClosed (Set.image_subset_iff.mpr hS) (hSne.image e)
              (.of_linearOrder _) hlub_e
      · intro k
        have hcof_ne : Order.cof (Set.Iio (χ_δ x)) ≠ ℵ₀ := hcof_x ▸ hδ_unc.ne'
        obtain ⟨α, ⟨hαC, ⟨j, hj_eq⟩⟩, hle_α⟩ := (hC_club.inter hcof_ne hclub_e).isCofinal (e k)
        have hj_eq' : e j = α := hj_eq
        refine ⟨j, ?_, he_strict.le_iff_le.mp (hj_eq'.symm ▸ hle_α)⟩
        change e j ∈ C
        exact hj_eq'.symm ▸ hαC
    have hlt_y : ∀ y : ι, clubMinSup (f x) (χ_δ x) y ≠ χ_δ y →
        ∃ k : δ.ord.ToType, clubMinSup (f x) (χ_δ x) y < χ k y := fun y hne ↦ by
      have hstrict : clubMinSup (f x) (χ_δ x) y < χ_δ y := (hle_x y).lt_of_ne hne
      by_contra! hall
      exact hstrict.not_ge ((hχ_δ_lub y).2 (by rintro _ ⟨k, rfl⟩; exact hall k))
    let kOf : ι → δ.ord.ToType := fun y ↦
      if h : clubMinSup (f x) (χ_δ x) y ≠ χ_δ y then Classical.choose (hlt_y y h)
      else Classical.arbitrary _
    obtain ⟨k₀, hk₀⟩ := exists_gt_of_card_lt hδ_reg kOf hι_lt_δ
    refine ⟨D, k₀, hD_club, fun k hkD y ↦ hC_le (e k) hkD y, fun y hne ↦ ?_⟩
    have h1 : clubMinSup (f x) (χ_δ x) y < χ (kOf y) y := by
      dsimp only [kOf]
      rw [dite_eq_left_of_eq_true (eq_true hne)]
      exact Classical.choose_spec (hlt_y y hne)
    exact h1.trans_le (hχ_mono (hk₀ y).le y)
  choose D k₀ hD_club hD_le hk₀_lt using hD_ex
  -- Intersect the `< δ` clubs `D x` and pick a single `(m, j)` working for ALL `x : ι`.
  obtain ⟨m, hm⟩ := exists_gt_of_card_lt hδ_reg k₀ hι_lt_δ
  obtain ⟨k', hmk', _, hsp_m⟩ := hχ_succ m
  have hcof_δ : Order.cof δ.ord.ToType = δ := by rw [Ordinal.cof_toType, hδ_reg.cof_ord]
  have hcof_δ_ne : Order.cof δ.ord.ToType ≠ ℵ₀ := by rw [hcof_δ]; exact hδ_unc.ne'
  have hD_inter : IsClub (⋂₀ Set.range D) :=
    IsClub.sInter hcof_δ_ne
      ((Cardinal.mk_range_le.trans_lt hι_lt_δ).trans_eq hcof_δ.symm)
      (by rintro _ ⟨x, rfl⟩; exact hD_club x)
  obtain ⟨j, hjD, hk'j⟩ := hD_inter.isCofinal k'
  have hmj : m < j := hmk'.trans_le hk'j
  let b₀ : ι → Set ι := fun x ↦ {y : ι | χ m y < f x (χ j x) y}
  let B : ι → Set ι := bClos b₀
  have hb₀_sub_B' : ∀ x, ∀ y ∈ b₀ x, clubMinSup (f x) (χ_δ x) y = χ_δ y := fun x y hy ↦ by
    by_contra hne
    have h1 : clubMinSup (f x) (χ_δ x) y < χ m y :=
      (hk₀_lt x y hne).trans_le (hχ_mono (hm x).le y)
    have h2 : f x (χ j x) y ≤ clubMinSup (f x) (χ_δ x) y :=
      hD_le x j (hjD (D x) (Set.mem_range_self x)) y
    exact (h1.trans hy).not_ge h2
  have hb₀_fStar : ∀ x, ∀ y ∈ b₀ x, fStarGen δ (f x) (χ_δ x) y = χ_δ y := fun x y hy ↦ by
    rw [fStarGen_eq_clubMinSup _ (hL24 x).1]
    exact hb₀_sub_B' x y hy
  refine ⟨B, fun x ↦ ?_, fun x y hy ↦ hbClos_trans b₀ x y hy⟩
  have hB_le : B x ∈ pcfLeIdeal a (a x) := by
    obtain ⟨j', _, _, hsp_j⟩ := hχ_succ j
    have hg_bd := Order.Ideal.idealLt_iff.mp (hgClos b₀ x (χ_δ x))
    refine (pcfLeIdeal a (a x)).lower (fun y hyB ↦ ?_) hg_bd
    simp only [Set.mem_ofPred_eq]
    rw [hFClos_eq b₀ χ_δ hb₀_fStar x y hyB]
    have hlt : gClos b₀ x y < χ_δ y :=
      (hsp_j.2.2.2.2 y ⟨m, hmj⟩ x).trans_le ((hχ_δ_lub y).1 (Set.mem_range_self j'))
    exact hlt.not_gt
  have hB₀_diff : B₀ x \ B x ∈ pcfLtIdeal a (a x) := by
    obtain ⟨β, hβ_lt, hβ_dom⟩ := hsp_m.2.2.2.1 x
    have hβj : β < χ j x := hβ_lt.trans_le (hχ_mono hk'j x)
    have hinc := (isScaleOn_iff.mp (hf x)).1 hβj
    have hsub : B₀ x \ B x ⊆
        {y : ι | y ∈ B₀ x ∧ ¬ χ m y < f x β y} ∪
        {y : ι | y ∈ B₀ x ∧ ¬ f x β y < f x (χ j x) y} := by
      rintro y ⟨hyB₀, hnyB⟩
      have hnyb₀ : ¬ χ m y < f x (χ j x) y := fun h ↦ hnyB (Set.mem_iUnion.mpr ⟨0, h⟩)
      by_cases h1 : χ m y < f x β y
      · exact Or.inr ⟨hyB₀, fun h2 ↦ hnyb₀ (h1.trans h2)⟩
      · exact Or.inl ⟨hyB₀, h1⟩
    exact (pcfLtIdeal a (a x)).lower hsub ((pcfLtIdeal a (a x)).sup_mem hβ_dom hinc)
  rw [isPcfGenerator_iff]
  refine le_antisymm ?_ (sup_le (pcfLtIdeal_le_pcfLeIdeal a (a x))
    (Order.Ideal.principal_le_iff.mpr hB_le))
  intro X hX
  obtain ⟨E, hE_lt, hX_sub⟩ := (hB₀ x).mem_pcfLeIdeal_iff.mp hX
  rw [Order.Ideal.mem_sup]
  refine ⟨E ∪ (B₀ x \ B x), (pcfLtIdeal a (a x)).sup_mem hE_lt hB₀_diff,
    B x, Order.Ideal.mem_principal_self, fun y hyX ↦ ?_⟩
  rcases hX_sub hyX with hyE | hyB₀
  · exact Or.inl (Or.inl hyE)
  · by_cases hyB : y ∈ B x
    · exact Or.inr hyB
    · exact Or.inl (Or.inr ⟨hyB₀, hyB⟩)

/-- **Smooth PCF generators (`[Sh:430, Claim 6.7]`)**: every injective progressive regular family
`a : ι → Cardinal.{u}` admits a smooth generating sequence `B : ι → Set ι` satisfying
`IsPcfGenerator a (a x) (B x)` for all `x : ι` and `y ∈ B x → B y ⊆ B x`. -/
theorem exists_smooth_isPcfGenerator_of_isProgressiveRegularFamily {ι : Type u}
    {a : ι → Cardinal.{u}} (ha : IsProgressiveRegularFamily a) (ha_inj : Function.Injective a) :
    ∃ B : ι → Set ι,
      (∀ x : ι, IsPcfGenerator a (a x) (B x)) ∧
      (∀ x y : ι, y ∈ B x → B y ⊆ B x) := by
  classical
  by_cases hfin : #ι < ℵ₀
  · have : Finite ι := mk_lt_aleph0_iff.mp hfin
    refine ⟨fun x ↦ {x}, fun x ↦ ?_, fun x y hy ↦ by rw [Set.mem_singleton_iff.mp hy]⟩
    have hx_le : ({x} : Set ι) ∈ pcfLeIdeal a (a x) := by
      rw [mem_pcfLeIdeal_iff_pcfSetOn]
      intro μ hμ
      obtain ⟨U, hU_mem, hU⟩ := mem_pcfSetOn_iff.mp hμ
      obtain ⟨y, rfl⟩ := Ultrafilter.eq_pure_of_finite U
      have hyx : y = x := Set.mem_singleton_iff.mp hU_mem
      subst hyx
      exact (hU.unique (hasUltrafilterTrueCofinality_pure ha.pos (ha.isRegular y))).le
    rw [isPcfGenerator_iff]
    refine le_antisymm ?_ (sup_le (pcfLtIdeal_le_pcfLeIdeal a (a x))
      (Order.Ideal.principal_le_iff.mpr hx_le))
    intro X hX
    rw [Order.Ideal.mem_sup]
    refine ⟨X \ {x}, ?_, {x}, Order.Ideal.mem_principal_self, fun y hyX ↦ by
      by_cases hyx : y = x; exacts [Or.inr hyx, Or.inl ⟨hyX, hyx⟩]⟩
    rw [mem_pcfLtIdeal_iff_pcfSetOn]
    intro μ hμ
    obtain ⟨U, hU_mem, hU⟩ := mem_pcfSetOn_iff.mp hμ
    obtain ⟨y, rfl⟩ := Ultrafilter.eq_pure_of_finite U
    have hμeq : μ = a y := hU.unique (hasUltrafilterTrueCofinality_pure ha.pos (ha.isRegular y))
    have hle : a y ≤ a x := mem_pcfLeIdeal_iff_pcfSetOn.mp hX (a y)
      (mem_pcfSetOn_iff.mpr ⟨pure y, hU_mem.1,
        hasUltrafilterTrueCofinality_pure ha.pos (ha.isRegular y)⟩)
    have hne : a y ≠ a x := fun h ↦ hU_mem.2 (ha_inj h)
    exact hμeq ▸ hle.lt_of_ne hne
  · have hinf : ℵ₀ ≤ #ι := not_lt.mp hfin
    let θ : Cardinal.{u} := Order.succ #ι
    let δ : Cardinal.{u} := Order.succ θ
    have hθ_reg : θ.IsRegular := Cardinal.isRegular_succ hinf
    have hδ_reg : δ.IsRegular := Cardinal.isRegular_succ hθ_reg.aleph0_le
    let S_big : Set ι := {i : ι | δ < a i}
    have hsmall_sub : S_bigᶜ ⊆ {i : ι | a i = θ} ∪ {i : ι | a i = δ} := fun i hi ↦
      (Order.succ_le_of_lt (ha.card_lt i)).eq_or_lt.imp Eq.symm fun h1 ↦
        le_antisymm (not_lt.mp hi) (Order.succ_le_of_lt h1)
    have hsmall_fin : #↑(S_bigᶜ) < ℵ₀ := by
      have h1 : #{i : ι | a i = θ} ≤ 1 := by
        rw [Cardinal.le_one_iff_subsingleton]
        exact ⟨fun x y ↦ Subtype.ext (ha_inj (x.property.trans y.property.symm))⟩
      have h2 : #{i : ι | a i = δ} ≤ 1 := by
        rw [Cardinal.le_one_iff_subsingleton]
        exact ⟨fun x y ↦ Subtype.ext (ha_inj (x.property.trans y.property.symm))⟩
      have hle : #↑(S_bigᶜ) ≤ 1 + 1 :=
        (Cardinal.mk_le_mk_of_subset hsmall_sub).trans
          ((Cardinal.mk_union_le _ _).trans (add_le_add h1 h2))
      exact hle.trans_lt (by norm_num)
    have hinf_big : ℵ₀ ≤ #S_big := by
      by_contra! hlt
      have htot : #ι ≤ #S_big + #↑(S_bigᶜ) := by
        have hEq : (Set.univ : Set ι) = S_big ∪ S_bigᶜ := (Set.union_compl_self S_big).symm
        calc #ι = #(Set.univ : Set ι) := (Cardinal.mk_univ (α := ι)).symm
          _ = #↑(S_big ∪ S_bigᶜ) := by rw [hEq]
          _ ≤ #S_big + #↑(S_bigᶜ) := Cardinal.mk_union_le S_big S_bigᶜ
      exact hinf.not_gt (htot.trans_lt (Cardinal.add_lt_aleph0 hlt hsmall_fin))
    let a_big : S_big → Cardinal.{u} := fun i ↦ a i.val
    have ha_big : IsProgressiveRegularFamily a_big :=
      isProgressiveRegularFamily_iff.mpr fun i ↦
        ⟨ha.isRegular i.val, (Cardinal.mk_set_le S_big).trans_lt (ha.card_lt i.val)⟩
    have hδ_big : ∀ i : S_big, Order.succ (Order.succ #S_big) < a_big i := fun i ↦
      (Order.succ_le_succ (Order.succ_le_succ (Cardinal.mk_set_le S_big))).trans_lt i.property
    obtain ⟨B_big, hB_big_gen, hB_big_sm⟩ :=
      exists_smooth_isPcfGenerator_of_two_succ_lt ha_big hinf_big hδ_big
    let B : ι → Set ι := fun x ↦ if hx : x ∈ S_big then Subtype.val '' B_big ⟨x, hx⟩ else {x}
    have hsmall_pcf : ∀ μ ∈ pcfSetOn a S_bigᶜ, μ ≤ δ := fun μ hμ ↦ by
      obtain ⟨U, hTU, hU⟩ := mem_pcfSetOn_iff.mp hμ
      rcases Ultrafilter.union_mem_iff.mp (U.sets_of_superset hTU hsmall_sub) with h1 | h2
      · exact (hU.unique (hasUltrafilterTrueCofinality_eq_const ha.pos hθ_reg
          (Order.lt_succ #ι) h1)).trans_le (Order.le_succ θ)
      · exact (hU.unique (hasUltrafilterTrueCofinality_eq_const ha.pos hδ_reg
          ((Order.lt_succ #ι).trans (Order.lt_succ θ)) h2)).le
    refine ⟨B, fun x ↦ ?_, fun x y hy ↦ ?_⟩
    · by_cases hx : x ∈ S_big
      · have hBx_eq : B x = Subtype.val '' B_big ⟨x, hx⟩ := by simp only [B, hx, ↓reduceDIte]
        have hBx_le : B x ∈ pcfLeIdeal a (a x) := by
          rw [hBx_eq, mem_pcfLeIdeal_iff_pcfSetOn, ← pcfSetOn_subtype_eq ha.pos S_big]
          exact mem_pcfLeIdeal_iff_pcfSetOn.mp (hB_big_gen ⟨x, hx⟩).mem_pcfLeIdeal
        rw [isPcfGenerator_iff]
        refine le_antisymm ?_ (sup_le (pcfLtIdeal_le_pcfLeIdeal a (a x))
          (Order.Ideal.principal_le_iff.mpr hBx_le))
        intro X hX
        let T : Set S_big := Subtype.val ⁻¹' X
        have hT_le : T ∈ pcfLeIdeal a_big (a x) := by
          rw [mem_pcfLeIdeal_iff_pcfSetOn, pcfSetOn_subtype_eq ha.pos S_big T]
          intro μ hμ
          exact mem_pcfLeIdeal_iff_pcfSetOn.mp hX μ
            (pcfSetOn_mono (Set.image_preimage_subset Subtype.val X) hμ)
        obtain ⟨E_big, hE_big_lt, hT_sub⟩ := (hB_big_gen ⟨x, hx⟩).mem_pcfLeIdeal_iff.mp hT_le
        have hE_lt : Subtype.val '' E_big ∈ pcfLtIdeal a (a x) := by
          rw [mem_pcfLtIdeal_iff_pcfSetOn, ← pcfSetOn_subtype_eq ha.pos S_big]
          exact mem_pcfLtIdeal_iff_pcfSetOn.mp hE_big_lt
        have hSc_lt : S_bigᶜ ∈ pcfLtIdeal a (a x) := by
          rw [mem_pcfLtIdeal_iff_pcfSetOn]
          exact fun μ hμ ↦ (hsmall_pcf μ hμ).trans_lt hx
        rw [Order.Ideal.mem_sup]
        refine ⟨S_bigᶜ ∪ Subtype.val '' E_big, (pcfLtIdeal a (a x)).sup_mem hSc_lt hE_lt,
          B x, Order.Ideal.mem_principal_self, fun y hyX ↦ ?_⟩
        by_cases hyS : y ∈ S_big
        · rcases hT_sub (show (⟨y, hyS⟩ : S_big) ∈ T from hyX) with hyE | hyB
          · exact Or.inl (Or.inr ⟨⟨y, hyS⟩, hyE, rfl⟩)
          · exact Or.inr (hBx_eq ▸ ⟨⟨y, hyS⟩, hyB, rfl⟩)
        · exact Or.inl (Or.inl hyS)
      · have hBx_eq : B x = {x} := by simp only [B, hx, ↓reduceDIte]
        have hx_le : a x ≤ δ := not_lt.mp hx
        have hBx_le : B x ∈ pcfLeIdeal a (a x) := by
          rw [hBx_eq, mem_pcfLeIdeal_iff_pcfSetOn]
          intro μ hμ
          obtain ⟨U, hU_mem, hU⟩ := mem_pcfSetOn_iff.mp hμ
          have hU_pure : U = pure x := by
            ext S
            constructor
            · intro hS
              obtain ⟨y, hyx, hyS⟩ := U.nonempty_of_mem (U.inter_sets hU_mem hS)
              exact Set.mem_singleton_iff.mp hyx ▸ hyS
            · intro hxS
              exact U.sets_of_superset hU_mem (Set.singleton_subset_iff.mpr hxS)
          subst hU_pure
          exact (hU.unique (hasUltrafilterTrueCofinality_pure ha.pos (ha.isRegular x))).le
        rw [isPcfGenerator_iff]
        refine le_antisymm ?_ (sup_le (pcfLtIdeal_le_pcfLeIdeal a (a x))
          (Order.Ideal.principal_le_iff.mpr hBx_le))
        intro X hX
        have hX_sub : X ⊆ S_bigᶜ := fun y hyX hyS ↦ by
          have hle : a y ≤ a x := mem_pcfLeIdeal_iff_pcfSetOn.mp hX (a y)
            (mem_pcfSetOn_iff.mpr ⟨pure y, hyX,
              hasUltrafilterTrueCofinality_pure ha.pos (ha.isRegular y)⟩)
          exact hyS.not_ge (hle.trans hx_le)
        rw [Order.Ideal.mem_sup]
        refine ⟨X \ {x}, ?_, B x, Order.Ideal.mem_principal_self, fun y hyX ↦ by
          by_cases hyx : y = x
          · exact Or.inr (hBx_eq ▸ hyx)
          · exact Or.inl ⟨hyX, hyx⟩⟩
        rw [mem_pcfLtIdeal_iff_pcfSetOn]
        intro μ hμ
        obtain ⟨U, hU_mem, hU⟩ := mem_pcfSetOn_iff.mp hμ
        have hsub' : X \ {x} ⊆ S_bigᶜ := Set.sdiff_subset.trans hX_sub
        have h12 := Ultrafilter.union_mem_iff.mp
          (U.sets_of_superset hU_mem (hsub'.trans hsmall_sub))
        have hle : μ ≤ a x := mem_pcfLeIdeal_iff_pcfSetOn.mp hX μ
          (pcfSetOn_mono Set.sdiff_subset hμ)
        have hne : μ ≠ a x := fun heq ↦ by
          have hmem_ax : {i : ι | a i = a x} ∈ U := by
            rcases h12 with h1 | h2
            · have hθ_eq : θ = a x :=
                (hU.unique (hasUltrafilterTrueCofinality_eq_const ha.pos hθ_reg
                  (Order.lt_succ #ι) h1)).symm.trans heq
              exact hθ_eq ▸ h1
            · have hδ_eq : δ = a x :=
                (hU.unique (hasUltrafilterTrueCofinality_eq_const ha.pos hδ_reg
                  ((Order.lt_succ #ι).trans (Order.lt_succ θ)) h2)).symm.trans heq
              exact hδ_eq ▸ h2
          obtain ⟨y, ⟨_, hyne⟩, hy_eq⟩ := U.nonempty_of_mem (U.inter_sets hU_mem hmem_ax)
          exact hyne (ha_inj hy_eq)
        exact hle.lt_of_ne hne
    · by_cases hx : x ∈ S_big
      · simp only [B, hx, ↓reduceDIte] at hy ⊢
        obtain ⟨⟨y', hyS⟩, hyB, rfl⟩ := hy
        simp only [hyS, ↓reduceDIte]
        exact Set.image_mono (hB_big_sm ⟨x, hx⟩ ⟨y', hyS⟩ hyB)
      · simp only [B, hx, ↓reduceDIte] at hy ⊢
        have hyx : y = x := Set.mem_singleton_iff.mp hy
        subst hyx
        simp only [hx, ↓reduceDIte]
        exact Set.Subset.rfl

end SmoothGenerators

end PaperLib.SetTheory.Pcf
