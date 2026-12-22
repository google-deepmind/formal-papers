/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Pcf.ScaleBoundedness
public import PaperLib.SetTheory.Pcf.ShelahDiamond

import PaperLib.SetTheory.Cardinal.ClubFilter
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Progressive PCF Theory: Diamond Stabilization, Ideal Generators, and Product Cofinality

Under standard Lean axioms, this module completes the progressive PCF spine on top of
`PaperLib.SetTheory.Pcf.ShelahDiamond` and `PaperLib.SetTheory.Pcf.ScaleBoundedness` for any
**progressive** family of regular cardinals (`IsProgressiveRegularFamily a`, requiring only
`#ι < a i` rather than `2 ^ #ι < a i`):

1. **Diamond-obeying sequences and stabilization**: Given `IsShelahDiamond (#ι⁺) lam 𝒞`,
   every sequence `f₀` in `∏ a` of length `lam` can be raised pointwise to a `<_{J_{<λ}}`-strictly
   increasing sequence `f` obeying `𝒞` (`ObeysDiamond`). Along any such sequence and for any
   `g : ∏ a`, the level sets `{i | g i < f α i}` stabilize modulo `pcfLtIdeal a lam`
   (`exists_stabilize_levelSet_of_obeysDiamond`).
2. **Shelah's Progressive PCF Generator Theorem**: Every `lam ∈ pcfSet a` for any progressive
   regular family `a` admits a single ideal generator `B` satisfying `IsPcfGenerator a lam B`
   (`exists_isPcfGenerator_of_isProgressiveRegularFamily`), proved by a 4-way split separating the
   small coordinates `#ι⁺, #ι⁺⁺, #ι⁺⁺⁺` from coordinates `> #ι⁺⁺⁺` where the Shelah diamond applies.
3. **Scales on generators and Product Cofinality Theorem**: Every set `B ∈ pcfLeIdeal a lam`
   outside `pcfLtIdeal a lam` carries a `lam`-scale modulo `pcfLtIdeal a lam`
   (`exists_isScaleOn_of_mem_pcfLeIdeal_of_isProgressiveRegularFamily`), yielding Shelah's product
   cofinality theorem `Order.cof (∀ i, (a i).ord.ToType) = max pcf(a)` for every nonempty
   progressive regular family (`cof_pi_eq_max_pcfSet_of_isProgressiveRegularFamily`).
4. **Concrete witness**: For the canonical countable family `a n = ℵ_{n+1}` on `ULift ℕ` (where
   `2 ^ ℵ₀` is unconstrained), `a` is progressive, has generators for every `lam ∈ pcfSet a`,
   and satisfies `Order.cof (∀ n, (a n).ord.ToType) = max pcf(a)`.

## References

* S. Shelah, *Cardinal Arithmetic* (1994), Oxford Logic Guides 29, Oxford University Press,
  Chapters I, II, VII, and VIII.
* U. Abraham and M. Magidor, *Cardinal Arithmetic*, Handbook of Set Theory (2010), 1149–1227.
-/

public section

open Cardinal Function Order Ordinal Set
open SetTheory.WadgeMeasurablePcfGen

universe u

namespace PaperLib.SetTheory.Pcf

section Helpers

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

private noncomputable def ptSup {α : Type u} {a : ι → Cardinal.{u}}
    (ha : ∀ i, (a i).IsRegular) (F : α → ∀ i, (a i).ord.ToType)
    (hα : ∀ i, #α < a i) : ∀ i, (a i).ord.ToType := fun i ↦ by
  classical
  have hbdd : BddAbove (Set.range fun x : α ↦ F x i) := by
    obtain ⟨u, hu⟩ := exists_ge_of_card_lt (ha i) (fun x ↦ F x i) (hα i)
    exact ⟨u, by rintro _ ⟨x, rfl⟩; exact hu x⟩
  exact Classical.choose (wellFounded_lt.has_min (upperBounds (Set.range fun x ↦ F x i)) hbdd)

private lemma le_ptSup {α : Type u} {a : ι → Cardinal.{u}}
    (ha : ∀ i, (a i).IsRegular) (F : α → ∀ i, (a i).ord.ToType)
    (hα : ∀ i, #α < a i) (x : α) (i : ι) : F x i ≤ ptSup ha F hα i := by
  classical
  have hbdd : BddAbove (Set.range fun y : α ↦ F y i) := by
    obtain ⟨u, hu⟩ := exists_ge_of_card_lt (ha i) (fun y ↦ F y i) (hα i)
    exact ⟨u, by rintro _ ⟨y, rfl⟩; exact hu y⟩
  exact (Classical.choose_spec
    (wellFounded_lt.has_min (upperBounds (Set.range fun y ↦ F y i)) hbdd)).1 ⟨x, rfl⟩

private lemma ptSup_le {α : Type u} {a : ι → Cardinal.{u}}
    (ha : ∀ i, (a i).IsRegular) (F : α → ∀ i, (a i).ord.ToType)
    (hα : ∀ i, #α < a i) {u : ∀ i, (a i).ord.ToType} (hu : ∀ x i, F x i ≤ u i) (i : ι) :
    ptSup ha F hα i ≤ u i := by
  classical
  have hbdd : BddAbove (Set.range fun y : α ↦ F y i) := by
    obtain ⟨v, hv⟩ := exists_ge_of_card_lt (ha i) (fun y ↦ F y i) (hα i)
    exact ⟨v, by rintro _ ⟨y, rfl⟩; exact hv y⟩
  have hmin := (Classical.choose_spec
    (wellFounded_lt.has_min (upperBounds (Set.range fun y ↦ F y i)) hbdd)).2
  exact le_of_not_gt (hmin (u i) (by rintro _ ⟨y, rfl⟩; exact hu y i))

/-- No monotone sequence of subsets of `ι` of regular length `θ > #ι` can strictly grow
unboundedly often. -/
private lemma false_of_strictly_growing_subsets {θ : Cardinal.{u}} (hθ : θ.IsRegular)
    (hι : #ι < θ) (A : θ.ord.ToType → Set ι) (hA_mono : Monotone A)
    (hA_strict : ∀ β : θ.ord.ToType, ∃ β' : θ.ord.ToType, β < β' ∧
      ∃ i : ι, i ∈ A β' ∧ i ∉ A β) : False := by
  classical
  have : Nonempty θ.ord.ToType := nonempty_toType hθ.pos
  let jump : θ.ord.ToType → θ.ord.ToType := fun β ↦ Classical.choose (hA_strict β)
  let chain : θ.ord.ToType → θ.ord.ToType := WellFounded.fix wellFounded_lt fun γ ch ↦
    if hne : (Set.Iio γ).Nonempty then
      Classical.choose (exists_gt_of_card_lt hθ
        (fun ξ : Set.Iio γ ↦ jump (ch ξ.val ξ.property))
        ((Cardinal.mk_Iio_lt γ (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
          (mk_ord_toType θ)))
    else Classical.arbitrary θ.ord.ToType
  have hchain_eq : ∀ γ, chain γ = if hne : (Set.Iio γ).Nonempty then
      Classical.choose (exists_gt_of_card_lt hθ
        (fun ξ : Set.Iio γ ↦ jump (chain ξ.val))
        ((Cardinal.mk_Iio_lt γ (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
          (mk_ord_toType θ)))
    else Classical.arbitrary θ.ord.ToType := fun γ ↦
    WellFounded.fix_eq wellFounded_lt _ γ
  have hchain_lt : ∀ ⦃γ₁ γ₂ : θ.ord.ToType⦄, γ₁ < γ₂ → jump (chain γ₁) < chain γ₂ := by
    intro γ₁ γ₂ hlt
    have hne : (Set.Iio γ₂).Nonempty := ⟨γ₁, hlt⟩
    rw [hchain_eq γ₂]
    simp only [hne, ↓reduceDIte]
    exact Classical.choose_spec (exists_gt_of_card_lt hθ
      (fun ξ : Set.Iio γ₂ ↦ jump (chain ξ.val))
      ((Cardinal.mk_Iio_lt γ₂ (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
        (mk_ord_toType θ))) ⟨γ₁, hlt⟩
  let witness : θ.ord.ToType → ι := fun γ ↦
    Classical.choose (Classical.choose_spec (hA_strict (chain γ))).2
  have hwit_spec : ∀ γ, witness γ ∈ A (jump (chain γ)) ∧ witness γ ∉ A (chain γ) := fun γ ↦
    Classical.choose_spec (Classical.choose_spec (hA_strict (chain γ))).2
  have hwit_inj : Function.Injective witness := by
    intro γ₁ γ₂ heq
    rcases lt_trichotomy γ₁ γ₂ with hlt | rfl | hgt
    · have h1 : witness γ₁ ∈ A (chain γ₂) := hA_mono (hchain_lt hlt).le (hwit_spec γ₁).1
      exact ((hwit_spec γ₂).2 (heq ▸ h1)).elim
    · rfl
    · have h1 : witness γ₂ ∈ A (chain γ₁) := hA_mono (hchain_lt hgt).le (hwit_spec γ₂).1
      exact ((hwit_spec γ₁).2 (heq.symm ▸ h1)).elim
  have hcard_le : θ ≤ #ι := by
    simpa only [mk_ord_toType] using Cardinal.mk_le_of_injective hwit_inj
  exact hcard_le.not_gt hι

/-- Restricting a family `a` to a subset `S ⊆ ι` preserves localized PCF sets on subsets `T ⊆ S`.
-/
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
        sets_of_superset := fun {R₁ R₂} hR₁ hsub ↦ U.sets_of_superset hR₁ (Set.image_mono hsub)
        inter_sets := fun {R₁ R₂} hR₁ hR₂ ↦ by
          change Subtype.val '' (R₁ ∩ R₂) ∈ U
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
      have h1 := idealLt_ultrafilterDualIdeal_iff.mp (hf_inc hαβ)
      change Subtype.val '' {i : S | f α i.val < f β i.val} ∈ U
      refine U.sets_of_superset (U.inter_sets h1 hSU) fun i ⟨hi1, hiS⟩ ↦ ⟨⟨i, hiS⟩, hi1, rfl⟩
    · let g' : ∀ i, (a i).ord.ToType := fun i ↦
        if hi : i ∈ S then g ⟨i, hi⟩ else Classical.arbitrary (a i).ord.ToType
      obtain ⟨α, hα⟩ := hf_cof g'
      refine ⟨α, ?_⟩
      rw [idealLt_ultrafilterDualIdeal_iff]
      have h1 := idealLt_ultrafilterDualIdeal_iff.mp hα
      change Subtype.val '' {i : S | g i < f α i.val} ∈ U
      refine U.sets_of_superset (U.inter_sets h1 hSU) fun i ⟨hgi, hiS⟩ ↦ ?_
      refine ⟨⟨i, hiS⟩, ?_, rfl⟩
      change g' i < f α i at hgi
      simp only [g', hiS, ↓reduceDIte] at hgi
      exact hgi

private lemma mem_pcfLtIdeal_subtype_iff {a : ι → Cardinal.{u}} (ha_pos : ∀ i, 0 < a i)
    (S : Set ι) (lam : Cardinal.{u}) (T : Set S) :
    T ∈ pcfLtIdeal (fun i : S ↦ a i.val) lam ↔ Subtype.val '' T ∈ pcfLtIdeal a lam := by
  rw [mem_pcfLtIdeal_iff_pcfSetOn, mem_pcfLtIdeal_iff_pcfSetOn, pcfSetOn_subtype_eq ha_pos S T]

private lemma mem_pcfLeIdeal_subtype_iff {a : ι → Cardinal.{u}} (ha_pos : ∀ i, 0 < a i)
    (S : Set ι) (lam : Cardinal.{u}) (T : Set S) :
    T ∈ pcfLeIdeal (fun i : S ↦ a i.val) lam ↔ Subtype.val '' T ∈ pcfLeIdeal a lam := by
  rw [mem_pcfLeIdeal_iff_pcfSetOn, mem_pcfLeIdeal_iff_pcfSetOn, pcfSetOn_subtype_eq ha_pos S T]

end Helpers

/-! ### Section 1: Diamond-obeying sequences and stabilization (Lemma 21) -/

section DiamondStabilization

variable {ι : Type u}

/-- A sequence `f : lam.ord.ToType → ∀ i, (a i).ord.ToType` **obeys** a diamond family
`𝒞 : lam.ord.ToType → Set (Set lam.ord.ToType)` if `f` is strictly `<_{J_{<λ}}`-increasing and,
at every stage `γ` and every `A ∈ 𝒞 γ`, some pointwise upper bound of `{f ξ : ξ ∈ A}` lies
strictly below `f γ` modulo `pcfLtIdeal a lam`. -/
def ObeysDiamond (a : ι → Cardinal.{u}) {lam : Cardinal.{u}}
    (𝒞 : lam.ord.ToType → Set (Set lam.ord.ToType))
    (f : lam.ord.ToType → ∀ i, (a i).ord.ToType) : Prop :=
  (∀ ⦃ξ γ : lam.ord.ToType⦄, ξ < γ → (pcfLtIdeal a lam).IdealLt (f ξ) (f γ)) ∧
  ∀ (γ : lam.ord.ToType) (A : Set lam.ord.ToType), A ∈ 𝒞 γ →
    ∃ u : ∀ i, (a i).ord.ToType,
      (∀ ξ ∈ A, ∀ i, f ξ i ≤ u i) ∧ (pcfLtIdeal a lam).IdealLt u (f γ)

/-- Definitional unfolding of `ObeysDiamond`. -/
theorem obeysDiamond_def (a : ι → Cardinal.{u}) {lam : Cardinal.{u}}
    (𝒞 : lam.ord.ToType → Set (Set lam.ord.ToType))
    (f : lam.ord.ToType → ∀ i, (a i).ord.ToType) :
    ObeysDiamond a 𝒞 f =
      ((∀ ⦃ξ γ : lam.ord.ToType⦄, ξ < γ → (pcfLtIdeal a lam).IdealLt (f ξ) (f γ)) ∧
        ∀ (γ : lam.ord.ToType) (A : Set lam.ord.ToType), A ∈ 𝒞 γ →
          ∃ u : ∀ i, (a i).ord.ToType,
            (∀ ξ ∈ A, ∀ i, f ξ i ≤ u i) ∧ (pcfLtIdeal a lam).IdealLt u (f γ)) := by
  rw [ObeysDiamond]

/-- Characterization of `ObeysDiamond`. -/
theorem obeysDiamond_iff {a : ι → Cardinal.{u}} {lam : Cardinal.{u}}
    {𝒞 : lam.ord.ToType → Set (Set lam.ord.ToType)}
    {f : lam.ord.ToType → ∀ i, (a i).ord.ToType} :
    ObeysDiamond a 𝒞 f ↔
      (∀ ⦃ξ γ : lam.ord.ToType⦄, ξ < γ → (pcfLtIdeal a lam).IdealLt (f ξ) (f γ)) ∧
      ∀ (γ : lam.ord.ToType) (A : Set lam.ord.ToType), A ∈ 𝒞 γ →
        ∃ u : ∀ i, (a i).ord.ToType,
          (∀ ξ ∈ A, ∀ i, f ξ i ≤ u i) ∧ (pcfLtIdeal a lam).IdealLt u (f γ) := by
  rw [ObeysDiamond]

/-- Given a Shelah diamond `𝒞` at `(Order.succ #ι, lam)` and any floor sequence `f₀`, there exists
a sequence `f` pointwise `≥ f₀` that obeys `𝒞`. -/
theorem exists_obeysDiamond_above {a : ι → Cardinal.{u}} (ha_reg : ∀ i, (a i).IsRegular)
    (hinf : ℵ₀ ≤ #ι) (ha_min : ∀ i, Order.succ #ι < a i)
    {lam : Cardinal.{u}} (hlam_reg : lam.IsRegular)
    {𝒞 : lam.ord.ToType → Set (Set lam.ord.ToType)}
    (h𝒞 : IsShelahDiamond (Order.succ #ι) lam 𝒞)
    (f₀ : lam.ord.ToType → ∀ i, (a i).ord.ToType) :
    ∃ f : lam.ord.ToType → ∀ i, (a i).ord.ToType,
      (∀ γ i, f₀ γ i ≤ f γ i) ∧ ObeysDiamond a 𝒞 f := by
  classical
  have ha_max : ∀ i, max ℵ₀ (Order.succ #ι) < a i := fun i ↦ by
    rw [max_eq_right (hinf.trans (Order.le_succ #ι))]
    exact ha_min i
  have h𝒞1 : ∀ γ, #(𝒞 γ) < lam ∧ ∀ A ∈ 𝒞 γ, A ⊆ Set.Iio γ ∧ #A < Order.succ #ι :=
    (isShelahDiamond_def _ _ _ ▸ h𝒞).1
  let fStep : ∀ γ : lam.ord.ToType, (∀ ξ < γ, ∀ i, (a i).ord.ToType) →
      ∀ i, (a i).ord.ToType := fun γ fih ↦
    let S : Set.Iio γ ⊕ 𝒞 γ → ∀ i, (a i).ord.ToType
      | Sum.inl ξ => fih ξ.val ξ.property
      | Sum.inr A =>
        ptSup ha_reg (fun ξ : A.val ↦ fih ξ.val (((h𝒞1 γ).2 A.val A.property).1 ξ.property))
          (fun i ↦ ((h𝒞1 γ).2 A.val A.property).2.trans (ha_min i))
    have hS_lt : #(Set.Iio γ ⊕ 𝒞 γ) < lam := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      have hIio : #(Set.Iio γ) < lam :=
        (Cardinal.mk_Iio_lt γ (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
          (mk_ord_toType lam)
      exact Cardinal.add_lt_of_lt hlam_reg.aleph0_le hIio (h𝒞1 γ).1
    let h := Classical.choose (pcfLtIdeal_bounded ha_reg ha_max lam hS_lt S)
    fun i ↦ max (f₀ γ i) (h i)
  let f : lam.ord.ToType → ∀ i, (a i).ord.ToType := WellFounded.fix wellFounded_lt fStep
  have hf_eq : ∀ γ, f γ = fStep γ (fun ξ _ ↦ f ξ) := fun γ ↦
    WellFounded.fix_eq wellFounded_lt fStep γ
  refine ⟨f, fun γ i ↦ ?_, ?_⟩
  · rw [hf_eq γ]; exact le_max_left _ _
  · rw [obeysDiamond_iff]
    have hspec : ∀ γ,
        let S : Set.Iio γ ⊕ 𝒞 γ → ∀ i, (a i).ord.ToType
          | Sum.inl ξ => f ξ.val
          | Sum.inr A =>
            ptSup ha_reg (fun ξ : A.val ↦ f ξ.val)
              (fun i ↦ ((h𝒞1 γ).2 A.val A.property).2.trans (ha_min i))
        ∀ x : Set.Iio γ ⊕ 𝒞 γ, (pcfLtIdeal a lam).IdealLt (S x) (f γ) := fun γ x ↦ by
      have hS_lt : #(Set.Iio γ ⊕ 𝒞 γ) < lam := by
        rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
        have hIio : #(Set.Iio γ) < lam :=
          (Cardinal.mk_Iio_lt γ (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
            (mk_ord_toType lam)
        exact Cardinal.add_lt_of_lt hlam_reg.aleph0_le hIio (h𝒞1 γ).1
      have hsp := Classical.choose_spec
        (pcfLtIdeal_bounded ha_reg ha_max lam hS_lt
          (fun y : Set.Iio γ ⊕ 𝒞 γ ↦ match y with
            | Sum.inl ξ => f ξ.val
            | Sum.inr A => ptSup ha_reg (fun ξ : A.val ↦ f ξ.val)
                (fun i ↦ ((h𝒞1 γ).2 A.val A.property).2.trans (ha_min i)))) x
      refine hsp.trans_idealLe (Order.Ideal.idealLe_of_le _ fun i ↦ ?_)
      rw [hf_eq γ]
      exact le_max_right _ _
    refine ⟨fun ξ γ hξγ ↦ hspec γ (Sum.inl ⟨ξ, hξγ⟩), fun γ A hA ↦ ?_⟩
    refine ⟨ptSup ha_reg (fun ξ : A ↦ f ξ.val) (fun i ↦ ((h𝒞1 γ).2 A hA).2.trans (ha_min i)),
      fun ξ hξA i ↦ le_ptSup ha_reg (fun y : A ↦ f y.val) _ ⟨ξ, hξA⟩ i,
      hspec γ (Sum.inr ⟨A, hA⟩)⟩

/-- **Diamond Stabilization Lemma (Shelah)**: along any sequence `f` obeying a Shelah diamond `𝒞`
at `(Order.succ #ι, lam)`, for every `g : ∀ i, (a i).ord.ToType`, the level sets
`{i | g i < f α i}` stabilize modulo `pcfLtIdeal a lam`. -/
theorem exists_stabilize_levelSet_of_obeysDiamond {a : ι → Cardinal.{u}}
    (ha_reg : ∀ i, (a i).IsRegular) (hinf : ℵ₀ ≤ #ι) (ha_min : ∀ i, Order.succ #ι < a i)
    {lam : Cardinal.{u}} (hlam_reg : lam.IsRegular)
    (hlam_unc : ℵ₀ < lam)
    {𝒞 : lam.ord.ToType → Set (Set lam.ord.ToType)}
    (h𝒞 : IsShelahDiamond (Order.succ #ι) lam 𝒞)
    {f : lam.ord.ToType → ∀ i, (a i).ord.ToType} (hf : ObeysDiamond a 𝒞 f)
    (g : ∀ i, (a i).ord.ToType) :
    ∃ α₀ : lam.ord.ToType, ∀ β : lam.ord.ToType,
      {i : ι | g i < f β i} \ {i : ι | g i < f α₀ i} ∈ pcfLtIdeal a lam := by
  classical
  have hf_inc := (obeysDiamond_iff.mp hf).1
  have hf_ob := (obeysDiamond_iff.mp hf).2
  let b : lam.ord.ToType → Set ι := fun α ↦ {i : ι | g i < f α i}
  -- First reduce to stabilizing for `α₀ < β`
  suffices hstab : ∃ α₀ : lam.ord.ToType, ∀ β : lam.ord.ToType, α₀ < β →
      b β \ b α₀ ∈ pcfLtIdeal a lam by
    obtain ⟨α₀, hα₀⟩ := hstab
    refine ⟨α₀, fun β ↦ ?_⟩
    rcases lt_trichotomy α₀ β with hlt | rfl | hgt
    · exact hα₀ β hlt
    · rw [Set.sdiff_self]; exact (pcfLtIdeal a lam).bot_mem
    · refine (pcfLtIdeal a lam).lower (fun i ⟨h1, h2⟩ ↦ ?_) (hf_inc hgt)
      exact fun hlt ↦ h2 (h1.trans hlt)
  by_contra hnot
  push Not at hnot
  choose k hk_gt hk_pos using hnot
  -- Define the closure club `C := {γ | ∀ ξ < γ, k ξ < γ}`
  let C : Set lam.ord.ToType := {γ : lam.ord.ToType | ∀ ξ < γ, k ξ < γ}
  have : Nonempty lam.ord.ToType := nonempty_toType hlam_reg.pos
  have : NoMaxOrder lam.ord.ToType := Cardinal.noMaxOrder hlam_reg.aleph0_le
  have hC_club : IsClub C := by
    refine ⟨?_, ?_⟩
    · rw [dirSupClosed_iff_of_linearOrder]
      intro S hSC hSne x hxlub ξ hξx
      have hex : ∃ y ∈ S, ξ < y := by
        by_contra hall
        push Not at hall
        exact (hxlub.2 hall).not_gt hξx
      obtain ⟨y, hyS, hξy⟩ := hex
      exact (hSC hyS ξ hξy).trans_le (hxlub.1 hyS)
    · intro γ₀
      let step : lam.ord.ToType → lam.ord.ToType := fun γ ↦
        max (Classical.choose (exists_gt γ))
          (Classical.choose (exists_gt_of_card_lt hlam_reg
            (fun ξ : Set.Iio γ ↦ k ξ.val)
            ((Cardinal.mk_Iio_lt γ (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
              (mk_ord_toType lam))))
      let seq : ℕ → lam.ord.ToType := Nat.rec γ₀ fun _ cur ↦ step cur
      have hseq_gt : ∀ n, seq n < seq (n + 1) := fun n ↦
        (Classical.choose_spec (exists_gt (seq n))).trans_le (le_max_left _ _)
      have hseq_k : ∀ n, ∀ ξ < seq n, k ξ < seq (n + 1) := fun n ξ hξ ↦
        (Classical.choose_spec (exists_gt_of_card_lt hlam_reg
          (fun y : Set.Iio (seq n) ↦ k y.val)
          ((Cardinal.mk_Iio_lt (seq n) (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
            (mk_ord_toType lam))) ⟨ξ, hξ⟩).trans_le (le_max_right _ _)
      have hseq_bdd : BddAbove (Set.range seq) := by
        by_contra hnb
        have hcof : IsCofinal (Set.range seq) := fun x ↦ by
          rw [not_bddAbove_iff] at hnb
          obtain ⟨y, hy, hxy⟩ := hnb x
          exact ⟨y, hy, hxy.le⟩
        have hle := Order.cof_le hcof
        rw [Ordinal.cof_toType, hlam_reg.cof_ord] at hle
        have hrng : #(Set.range seq) ≤ ℵ₀ := by
          simpa only [Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_id'] using
            Cardinal.mk_range_le_lift (f := seq)
        exact (hle.trans hrng).not_gt hlam_unc
      let γ := wfSup (Set.range seq)
      have hγ_lub : IsLUB (Set.range seq) γ := isLUB_wfSup hseq_bdd
      refine ⟨γ, fun ξ hξγ ↦ ?_, hγ_lub.1 ⟨0, rfl⟩⟩
      have hex_n : ∃ n : ℕ, ξ < seq n := by
        by_contra hall
        push Not at hall
        exact (hγ_lub.2 (by rintro _ ⟨n, rfl⟩; exact hall n)).not_gt hξγ
      obtain ⟨n, hn⟩ := hex_n
      exact (hseq_k n ξ hn).trans_le (hγ_lub.1 ⟨n + 1, rfl⟩)
  -- Apply Shelah's diamond to `C`
  obtain ⟨α, ⟨_, _⟩, D, hDC, hD_club, hD_type, hD_seg⟩ :=
    (isShelahDiamond_def _ _ _ ▸ h𝒞).2 C hC_club
  let θ : Cardinal.{u} := Order.succ #ι
  have hθ_reg : θ.IsRegular := Cardinal.isRegular_succ hinf
  have : NoMaxOrder θ.ord.ToType := Cardinal.noMaxOrder hθ_reg.aleph0_le
  have htype : Ordinal.type ((· < ·) : θ.ord.ToType → θ.ord.ToType → Prop) =
      Ordinal.type ((· < ·) : D → D → Prop) := by
    rw [Ordinal.type_toType, hD_type]
  obtain ⟨e⟩ := Ordinal.type_eq.mp htype
  let δ : θ.ord.ToType → lam.ord.ToType := fun ν ↦ (e ν).val
  have hδ_mono : StrictMono δ := fun _ _ hlt ↦ e.map_rel_iff.mpr hlt
  have hδ_mem_D : ∀ ν, δ ν ∈ D := fun ν ↦ (e ν).property
  have hδ_lt_α : ∀ ν, δ ν < α := fun ν ↦ hD_club.1 (hδ_mem_D ν)
  -- Define pointwise-monotone upper bounds `h ν := ptSup (f ↾ (D ∩ Set.Iio (δ ν)))`
  have hD_card : ∀ ν, #(D ∩ Set.Iio (δ ν) : Set lam.ord.ToType) < θ := fun ν ↦ by
    have hsub : D ∩ Set.Iio (δ ν) ⊆ δ '' Set.Iio ν := by
      intro x ⟨hxD, hxlt⟩
      refine ⟨e.symm ⟨x, hxD⟩, ?_, by simp only [δ, RelIso.apply_symm_apply]⟩
      have h1 : e (e.symm ⟨x, hxD⟩) < e ν := by
        change (e (e.symm ⟨x, hxD⟩)).val < (e ν).val
        have hxlt' : x < δ ν := hxlt
        simpa only [δ, RelIso.apply_symm_apply] using hxlt'
      exact e.map_rel_iff.mp h1
    have hIio : #(Set.Iio ν) < θ :=
      (Cardinal.mk_Iio_lt ν (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
        (mk_ord_toType θ)
    exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt (Cardinal.mk_image_le.trans_lt hIio)
  let h : θ.ord.ToType → ∀ i, (a i).ord.ToType := fun ν ↦
    ptSup ha_reg (fun ξ : (D ∩ Set.Iio (δ ν) : Set lam.ord.ToType) ↦ f ξ.val)
      (fun i ↦ (hD_card ν).trans (ha_min i))
  let E : θ.ord.ToType → Set ι := fun ν ↦ {i : ι | g i < h ν i}
  have hE_mono : Monotone E := fun ν₁ ν₂ hle i hi ↦ by
    refine hi.trans_le (ptSup_le ha_reg _ _ (fun ξ j ↦ ?_) i)
    exact le_ptSup ha_reg (fun y : (D ∩ Set.Iio (δ ν₂) : Set lam.ord.ToType) ↦ f y.val) _
      ⟨ξ.val, ξ.property.1, ξ.property.2.trans_le (hδ_mono.monotone hle)⟩ j
  have hE_strict : ∀ ν : θ.ord.ToType, ∃ ν' : θ.ord.ToType, ν < ν' ∧
      ∃ i : ι, i ∈ E ν' ∧ i ∉ E ν := fun ν ↦ by
    obtain ⟨γ_ν, hγ_lt, hseg_mem⟩ := hD_seg (δ ν) (hδ_lt_α ν)
    obtain ⟨z, hzD, hz_gt⟩ := hD_club.2.1 (max (δ ν) γ_ν) (max_lt (hδ_lt_α ν) hγ_lt)
    let ν₁ : θ.ord.ToType := e.symm ⟨z, hzD⟩
    have hδν₁ : δ ν₁ = z := by simp only [δ, ν₁, RelIso.apply_symm_apply]
    have hν_lt_ν₁ : ν < ν₁ := hδ_mono.lt_iff_lt.mp ((le_max_left _ _).trans_lt (hδν₁ ▸ hz_gt))
    have hγ_lt_ν₁ : γ_ν < δ ν₁ := (le_max_right _ _).trans_lt (hδν₁ ▸ hz_gt)
    obtain ⟨ν₂, hν₁ν₂⟩ := exists_gt ν₁
    obtain ⟨ν₃, hν₂ν₃⟩ := exists_gt ν₂
    have hk_lt_ν₂ : k (δ ν₁) < δ ν₂ := hDC (hδ_mem_D ν₂) (δ ν₁) (hδ_mono hν₁ν₂)
    -- `E ν \ b (δ ν₁) ∈ pcfLtIdeal a lam`
    obtain ⟨u, hu_ub, hu_lt⟩ := hf_ob γ_ν (D ∩ Set.Iio (δ ν)) hseg_mem
    have hh_lt_ν₁ : (pcfLtIdeal a lam).IdealLt (h ν) (f (δ ν₁)) := by
      have hle_u : (pcfLtIdeal a lam).IdealLe (h ν) u :=
        Order.Ideal.idealLe_of_le _ fun i ↦
          ptSup_le ha_reg (fun ξ : (D ∩ Set.Iio (δ ν) : Set lam.ord.ToType) ↦ f ξ.val) _
            (fun ξ j ↦ hu_ub ξ.val ξ.property j) i
      exact hle_u.trans_idealLt (hu_lt.trans (hf_inc hγ_lt_ν₁))
    have h1 : E ν \ b (δ ν₁) ∈ pcfLtIdeal a lam := by
      have hsub : E ν \ b (δ ν₁) ⊆ {i : ι | ¬ h ν i < f (δ ν₁) i} :=
        fun i ⟨hiE, hnb⟩ hlt ↦ hnb (hiE.trans hlt)
      exact (pcfLtIdeal a lam).lower hsub (Order.Ideal.idealLt_iff.mp hh_lt_ν₁)
    -- `b (k (δ ν₁)) \ E ν₃ ∈ pcfLtIdeal a lam`
    have h2 : b (k (δ ν₁)) \ E ν₃ ∈ pcfLtIdeal a lam := by
      have hsub : b (k (δ ν₁)) \ E ν₃ ⊆ {i : ι | ¬ f (k (δ ν₁)) i < f (δ ν₂) i} := by
        intro i ⟨hib, hnE⟩ hlt
        apply hnE
        have hle_h3 : f (δ ν₂) i ≤ h ν₃ i :=
          le_ptSup ha_reg (fun y : (D ∩ Set.Iio (δ ν₃) : Set lam.ord.ToType) ↦ f y.val) _
            ⟨δ ν₂, hδ_mem_D ν₂, hδ_mono hν₂ν₃⟩ i
        exact (hib.trans hlt).trans_le hle_h3
      exact (pcfLtIdeal a lam).lower hsub (Order.Ideal.idealLt_iff.mp (hf_inc hk_lt_ν₂))
    -- Hence `(E ν₃ \ E ν).Nonempty`
    have hdiff_ne : (E ν₃ \ E ν).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
      have hsub : b (k (δ ν₁)) \ b (δ ν₁) ⊆ (b (k (δ ν₁)) \ E ν₃) ∪ (E ν \ b (δ ν₁)) := by
        intro i ⟨hi1, hi2⟩
        by_cases hi3 : i ∈ E ν₃
        · exact Or.inr ⟨hemp hi3, hi2⟩
        · exact Or.inl ⟨hi1, hi3⟩
      exact hk_pos (δ ν₁) ((pcfLtIdeal a lam).lower hsub ((pcfLtIdeal a lam).sup_mem h2 h1))
    obtain ⟨i, hi3, hni⟩ := hdiff_ne
    exact ⟨ν₃, hν_lt_ν₁.trans (hν₁ν₂.trans hν₂ν₃), i, hi3, hni⟩
  exact false_of_strictly_growing_subsets hθ_reg (Order.lt_succ #ι) E hE_mono hE_strict

end DiamondStabilization

/-! ### Section 2: Shelah's Progressive PCF Generator Theorem (Theorem 19) -/

section ProgressiveGeneratorTheorem

variable {ι : Type u}

/-- Helper: `B ∈ pcfLeIdeal a lam` is a PCF generator iff every `X ∈ pcfLeIdeal a lam` satisfies
`X \ B ∈ pcfLtIdeal a lam`. -/
private lemma isPcfGenerator_of_forall_sdiff_mem {a : ι → Cardinal.{u}} {lam : Cardinal.{u}}
    {B : Set ι} (hB : B ∈ pcfLeIdeal a lam)
    (hsdiff : ∀ X ∈ pcfLeIdeal a lam, X \ B ∈ pcfLtIdeal a lam) :
    IsPcfGenerator a lam B := by
  rw [isPcfGenerator_iff]
  refine le_antisymm (fun X hX ↦ ?_)
    (sup_le (pcfLtIdeal_le_pcfLeIdeal a lam) (Order.Ideal.principal_le_iff.mpr hB))
  rw [Order.Ideal.mem_sup]
  refine ⟨X \ B, hsdiff X hX, B, Order.Ideal.mem_principal_self, fun i hiX ↦ ?_⟩
  by_cases hiB : i ∈ B
  · exact Or.inr hiB
  · exact Or.inl ⟨hiX, hiB⟩

/-- Core generator theorem when `#ι` is infinite and every `a i` exceeds `#ι⁺⁺⁺`. -/
private lemma exists_isPcfGenerator_of_three_succ_lt {a : ι → Cardinal.{u}}
    (ha_reg : ∀ i, (a i).IsRegular) (hinf : ℵ₀ ≤ #ι)
    (ha_min : ∀ i, Order.succ (Order.succ (Order.succ #ι)) < a i)
    {lam : Cardinal.{u}} (hlam : lam ∈ pcfSet a) :
    ∃ B : Set ι, IsPcfGenerator a lam B := by
  classical
  let θ : Cardinal.{u} := Order.succ #ι
  have hθ_reg : θ.IsRegular := Cardinal.isRegular_succ hinf
  have hθ_lt_a : ∀ i, θ < a i := fun i ↦
    ((Order.lt_succ θ).trans (Order.lt_succ (Order.succ θ))).trans (ha_min i)
  have ha_max : ∀ i, max ℵ₀ θ < a i := fun i ↦ by
    rw [max_eq_right (hinf.trans (Order.le_succ #ι))]
    exact hθ_lt_a i
  have hlam_reg : lam.IsRegular := isRegular_of_mem_pcfSet hlam
  have hlam_big : Order.succ (Order.succ θ) < lam :=
    lt_of_mem_pcfSetOn_of_forall_lt ha_reg (fun i _ ↦ ha_min i) (pcfSetOn_univ a ▸ hlam)
  have hlam_unc : ℵ₀ < lam :=
    (hinf.trans_lt ((Order.lt_succ #ι).trans
      ((Order.lt_succ θ).trans (Order.lt_succ (Order.succ θ))))).trans hlam_big
  have hθ_lt_lam : θ < lam :=
    ((Order.lt_succ θ).trans (Order.lt_succ (Order.succ θ))).trans hlam_big
  obtain ⟨𝒞, h𝒞⟩ := exists_shelahDiamond hθ_reg hlam_reg hlam_big
  by_contra hno_gen
  push Not at hno_gen
  -- No generator means every `B ∈ J_{≤λ}` has `c ∈ J_{≤λ}` with `c \ B ∉ J_{<λ}`
  have hjump_ex : ∀ B ∈ pcfLeIdeal a lam,
      ∃ c ∈ pcfLeIdeal a lam, c \ B ∉ pcfLtIdeal a lam := fun B hB ↦ by
    by_contra hall
    push Not at hall
    exact hno_gen B (isPcfGenerator_of_forall_sdiff_mem hB hall)
  -- Package `(f, b, g)` with invariants (I1)–(I3)
  let Good (f : lam.ord.ToType → ∀ i, (a i).ord.ToType) (b : Set ι)
      (g : ∀ i, (a i).ord.ToType) : Prop :=
    ObeysDiamond a 𝒞 f ∧ b ∈ pcfLeIdeal a lam ∧
    ∀ α : lam.ord.ToType, {i : ι | i ∉ b ∧ g i < f α i} ∈ pcfLtIdeal a lam
  -- Given any floor `f₀`, upgrade to a `Good` triple with `f ≥ f₀` pointwise
  have mkGood : ∀ f₀ : lam.ord.ToType → ∀ i, (a i).ord.ToType,
      ∃ (f : lam.ord.ToType → ∀ i, (a i).ord.ToType) (b : Set ι)
        (g : ∀ i, (a i).ord.ToType),
        (∀ α i, f₀ α i ≤ f α i) ∧ Good f b g := fun f₀ ↦ by
    obtain ⟨f, hf_ge, hf_ob⟩ := exists_obeysDiamond_above ha_reg hinf hθ_lt_a hlam_reg h𝒞 f₀
    obtain ⟨g, hg⟩ := pcfLeIdeal_bounded ha_reg ha_max lam
      (by rw [mk_ord_toType]) f
    obtain ⟨α₀, hα₀⟩ := exists_stabilize_levelSet_of_obeysDiamond ha_reg hinf hθ_lt_a
      hlam_reg hlam_unc h𝒞 hf_ob g
    let b : Set ι := {i : ι | g i < f α₀ i}
    have hb_le : b ∈ pcfLeIdeal a lam := by
      have hsub : b ⊆ {i : ι | ¬ f α₀ i < g i} :=
        fun i hi hlt ↦ (show g i < f α₀ i from hi).asymm hlt
      exact (pcfLeIdeal a lam).lower hsub (Order.Ideal.idealLt_iff.mp (hg α₀))
    refine ⟨f, b, g, hf_ge, hf_ob, hb_le, fun α ↦ ?_⟩
    have hsub : {i : ι | i ∉ b ∧ g i < f α i} ⊆ {i : ι | g i < f α i} \ b :=
      fun _ ⟨hnb, hlt⟩ ↦ ⟨hlt, hnb⟩
    exact (pcfLtIdeal a lam).lower hsub (hα₀ α)
  -- Given a `Good` triple `(f, b, g)`, extract a successor step `(f', b', g')` and `c`
  have succGood : ∀ (f : lam.ord.ToType → ∀ i, (a i).ord.ToType) (b : Set ι)
      (g : ∀ i, (a i).ord.ToType), Good f b g →
      ∃ (f' : lam.ord.ToType → ∀ i, (a i).ord.ToType) (b' : Set ι)
        (g' : ∀ i, (a i).ord.ToType) (c : Set ι),
        (∀ α i, f α i ≤ f' α i) ∧ Good f' b' g' ∧
        c ∈ pcfLeIdeal a lam ∧ c \ b ∉ pcfLtIdeal a lam ∧
        ∀ h : ∀ i, (a i).ord.ToType, ∃ α : lam.ord.ToType,
          {i : ι | i ∈ c ∧ ¬ h i < f' α i} ∈ pcfLtIdeal a lam := fun f b g hgood ↦ by
    obtain ⟨c, hc_le, hc_pos⟩ := hjump_ex b hgood.2.1
    have hc_not_lt : c ∉ pcfLtIdeal a lam := fun hlt ↦
      hc_pos ((pcfLtIdeal a lam).lower Set.sdiff_subset hlt)
    have hsc_or := (mem_pcfLeIdeal_iff_exists_isScaleOn ha_reg ha_max hlam_reg).mp hc_le
    obtain ⟨s, hs⟩ := hsc_or.resolve_left hc_not_lt
    let f₀ : lam.ord.ToType → ∀ i, (a i).ord.ToType := fun α i ↦ max (f α i) (s α i)
    obtain ⟨f', b', g', hf'_ge, hgood'⟩ := mkGood f₀
    refine ⟨f', b', g', c, fun α i ↦ (le_max_left _ _).trans (hf'_ge α i), hgood',
      hc_le, hc_pos, fun h ↦ ?_⟩
    obtain ⟨α, hα⟩ := (isScaleOn_iff.mp hs).2 h
    have hsub : {i : ι | i ∈ c ∧ ¬ h i < f' α i} ⊆ {i : ι | i ∈ c ∧ ¬ h i < s α i} :=
      fun i ⟨hic, hnot⟩ ↦
        ⟨hic, fun hlt ↦ hnot (hlt.trans_le ((le_max_right _ _).trans (hf'_ge α i)))⟩
    exact ⟨α, (pcfLtIdeal a lam).lower hsub hα⟩
  -- Build the `θ`-sequence of `Good` triples by well-founded recursion
  let State := {t : (lam.ord.ToType → ∀ i, (a i).ord.ToType) × Set ι ×
      (∀ i, (a i).ord.ToType) // Good t.1 t.2.1 t.2.2}
  have : ∀ i, Nonempty (a i).ord.ToType := fun i ↦ nonempty_toType (ha_reg i).pos
  let baseState : State :=
    let hex := mkGood (fun _ i ↦ Classical.arbitrary (a i).ord.ToType)
    let f := Classical.choose hex
    let b := Classical.choose (Classical.choose_spec hex)
    let g := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
    ⟨(f, b, g), (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))).2⟩
  let nextState (st : State) : State :=
    let hex := succGood st.val.1 st.val.2.1 st.val.2.2 st.property
    let f' := Classical.choose hex
    let b' := Classical.choose (Classical.choose_spec hex)
    let g' := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
    let hsp := Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex)))
    ⟨(f', b', g'), hsp.2.1⟩
  have hnext_ge : ∀ (st : State) α i, st.val.1 α i ≤ (nextState st).val.1 α i := fun st α i ↦ by
    dsimp only [nextState]
    exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (succGood st.val.1 st.val.2.1 st.val.2.2 st.property))))).1 α i
  let seqStep : ∀ β : θ.ord.ToType, (∀ ξ < β, State) → State := fun β ih ↦
    if hne : (Set.Iio β).Nonempty then
      if hlim : Order.IsSuccLimit β then
        let f₀ : lam.ord.ToType → ∀ i, (a i).ord.ToType := fun α ↦
          ptSup ha_reg (fun ξ : Set.Iio β ↦ (ih ξ.val ξ.property).val.1 α)
            (fun i ↦ ((Cardinal.mk_Iio_lt β
              (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
              (mk_ord_toType θ)).trans (hθ_lt_a i))
        let hex := mkGood f₀
        let f := Classical.choose hex
        let b := Classical.choose (Classical.choose_spec hex)
        let g := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
        ⟨(f, b, g),
          (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))).2⟩
      else
        have hmax : ∃ β₀ < β, ∀ ξ < β, ξ ≤ β₀ := by
          by_contra hnot
          push Not at hnot
          exact hlim (Order.isLimitElement_iff_isSuccLimit.mp ⟨hne, fun x hx ↦ by
            obtain ⟨y, hyβ, hxy⟩ := hnot x hx
            exact ⟨y, hxy, hyβ⟩⟩)
        nextState (ih (Classical.choose hmax) (Classical.choose_spec hmax).1)
    else baseState
  let seq : θ.ord.ToType → State := WellFounded.fix wellFounded_lt seqStep
  have hseq_eq : ∀ β, seq β = seqStep β (fun ξ _ ↦ seq ξ) := fun β ↦
    WellFounded.fix_eq wellFounded_lt seqStep β
  -- Pointwise monotonicity of `f β α i` in `β`
  have hf_mono : ∀ ⦃β₁ β₂ : θ.ord.ToType⦄, β₁ ≤ β₂ → ∀ α i,
      (seq β₁).val.1 α i ≤ (seq β₂).val.1 α i := by
    intro β₁ β₂ hle
    induction β₂ using WellFoundedLT.induction with
    | ind β₂ ih₂ =>
      rcases hle.eq_or_lt with rfl | hlt
      · intro _ _; exact le_rfl
      · intro α i
        rw [hseq_eq β₂]
        dsimp only [seqStep]
        have hne : (Set.Iio β₂).Nonempty := ⟨β₁, hlt⟩
        simp only [hne, ↓reduceDIte]
        split_ifs with hlim
        · let f₀ : lam.ord.ToType → ∀ i, (a i).ord.ToType := fun α' ↦
            ptSup ha_reg (fun ξ : Set.Iio β₂ ↦ (seq ξ.val).val.1 α')
              (fun j ↦ ((Cardinal.mk_Iio_lt β₂
                (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
                (mk_ord_toType θ)).trans (hθ_lt_a j))
          have hge := (Classical.choose_spec (Classical.choose_spec
            (Classical.choose_spec (mkGood f₀)))).1 α i
          exact (le_ptSup ha_reg (fun ξ : Set.Iio β₂ ↦ (seq ξ.val).val.1 α) _ ⟨β₁, hlt⟩ i).trans hge
        · have hmax : ∃ β₀ < β₂, ∀ ξ < β₂, ξ ≤ β₀ := by
            by_contra hnot
            push Not at hnot
            exact hlim (Order.isLimitElement_iff_isSuccLimit.mp ⟨hne, fun x hx ↦ by
              obtain ⟨y, hyβ, hxy⟩ := hnot x hx
              exact ⟨y, hxy, hyβ⟩⟩)
          let β₀ := Classical.choose hmax
          have hβ₀_spec := Classical.choose_spec hmax
          exact (ih₂ β₀ hβ₀_spec.1 (hβ₀_spec.2 β₁ hlt) α i).trans (hnext_ge (seq β₀) α i)
  -- Take pointwise supremum `G` of all `g β`
  let G : ∀ i, (a i).ord.ToType := ptSup ha_reg (fun β : θ.ord.ToType ↦ (seq β).val.2.2)
    (fun i ↦ by rw [mk_ord_toType]; exact hθ_lt_a i)
  have hg_le_G : ∀ β i, (seq β).val.2.2 i ≤ G i := fun β i ↦
    le_ptSup ha_reg (fun ξ : θ.ord.ToType ↦ (seq ξ).val.2.2) _ β i
  -- At each `β`, find immediate successor `β'` and `αSeq β` where `f β'` beats `G` on `c β`
  have : NoMaxOrder θ.ord.ToType := Cardinal.noMaxOrder hθ_reg.aleph0_le
  have hsucc_prop : ∀ β : θ.ord.ToType, ∃ (β' : θ.ord.ToType) (c : Set ι) (α : lam.ord.ToType),
      β < β' ∧ c \ (seq β).val.2.1 ∉ pcfLtIdeal a lam ∧
      {i : ι | i ∈ c ∧ ¬ G i < (seq β').val.1 α i} ∈ pcfLtIdeal a lam := fun β ↦ by
    obtain ⟨β', hββ', hβ'_min⟩ := wellFounded_lt.has_min (Set.Ioi β) (exists_gt β)
    have hne' : (Set.Iio β').Nonempty := ⟨β, hββ'⟩
    have hnotlim' : ¬ Order.IsSuccLimit β' := fun hlim' ↦ by
      obtain ⟨y, hβy, hyβ'⟩ := (Order.isLimitElement_iff_isSuccLimit.mpr hlim').2 β hββ'
      exact hβ'_min y hβy hyβ'
    have hmax_eq : ∀ (hmax : ∃ β₀ < β', ∀ ξ < β', ξ ≤ β₀), Classical.choose hmax = β := by
      intro hmax
      have hsp := Classical.choose_spec hmax
      refine le_antisymm ?_ (hsp.2 β hββ')
      by_contra hgt
      exact hβ'_min (Classical.choose hmax) (not_le.mp hgt) hsp.1
    have hseqβ' : seq β' = nextState (seq β) := by
      rw [hseq_eq β']
      dsimp only [seqStep]
      simp only [hne', hnotlim', ↓reduceDIte]
      exact congrArg (fun x ↦ nextState (seq x)) (hmax_eq _)
    let hex := succGood (seq β).val.1 (seq β).val.2.1 (seq β).val.2.2 (seq β).property
    let c := Classical.choose
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex)))
    have hsp := Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex)))
    obtain ⟨α, hα⟩ := hsp.2.2.2.2 G
    refine ⟨β', c, α, hββ', hsp.2.2.2.1, ?_⟩
    rw [hseqβ']
    exact hα
  choose succIdx cSeq αSeq hsucc_spec using hsucc_prop
  obtain ⟨α_top, hα_top⟩ := exists_gt_of_card_lt hlam_reg αSeq
    (by rw [mk_ord_toType]; exact hθ_lt_lam)
  -- `A β := {i | G i < f β α_top i}` is monotone and strictly grows at every `β`
  let A : θ.ord.ToType → Set ι := fun β ↦ {i : ι | G i < (seq β).val.1 α_top i}
  have hA_mono : Monotone A := fun β₁ β₂ hle i hi ↦ hi.trans_le (hf_mono hle α_top i)
  have hA_strict : ∀ β : θ.ord.ToType, ∃ β' : θ.ord.ToType, β < β' ∧
      ∃ i : ι, i ∈ A β' ∧ i ∉ A β := fun β ↦ by
    have h1 : {i : ι | i ∉ (seq β).val.2.1 ∧ (seq β).val.2.2 i < (seq β).val.1 α_top i} ∈
        pcfLtIdeal a lam := (seq β).property.2.2 α_top
    have h2 : {i : ι | i ∈ cSeq β ∧ ¬ G i < (seq (succIdx β)).val.1 (αSeq β) i} ∈
        pcfLtIdeal a lam := (hsucc_spec β).2.2
    have h3 : {i : ι | ¬ (seq (succIdx β)).val.1 (αSeq β) i < (seq (succIdx β)).val.1 α_top i} ∈
        pcfLtIdeal a lam := (obeysDiamond_iff.mp (seq (succIdx β)).property.1).1 (hα_top β)
    let bad := {i : ι | i ∉ (seq β).val.2.1 ∧ (seq β).val.2.2 i < (seq β).val.1 α_top i} ∪
      ({i : ι | i ∈ cSeq β ∧ ¬ G i < (seq (succIdx β)).val.1 (αSeq β) i} ∪
        {i : ι | ¬ (seq (succIdx β)).val.1 (αSeq β) i < (seq (succIdx β)).val.1 α_top i})
    have hbad_mem : bad ∈ pcfLtIdeal a lam :=
      (pcfLtIdeal a lam).sup_mem h1 ((pcfLtIdeal a lam).sup_mem h2 h3)
    have hne : ((cSeq β \ (seq β).val.2.1) \ bad).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
      exact (hsucc_spec β).2.1 ((pcfLtIdeal a lam).lower hemp hbad_mem)
    obtain ⟨i, ⟨hic, hnb⟩, hnbad⟩ := hne
    have hn1 : ¬ (i ∉ (seq β).val.2.1 ∧ (seq β).val.2.2 i < (seq β).val.1 α_top i) :=
      fun h ↦ hnbad (Or.inl h)
    have hn2 : ¬ (i ∈ cSeq β ∧ ¬ G i < (seq (succIdx β)).val.1 (αSeq β) i) :=
      fun h ↦ hnbad (Or.inr (Or.inl h))
    have hn3 : (seq (succIdx β)).val.1 (αSeq β) i < (seq (succIdx β)).val.1 α_top i :=
      not_not.mp fun h ↦ hnbad (Or.inr (Or.inr h))
    have hG_lt : G i < (seq (succIdx β)).val.1 (αSeq β) i :=
      not_not.mp fun h ↦ hn2 ⟨hic, h⟩
    have hi_succ : i ∈ A (succIdx β) := hG_lt.trans hn3
    have hi_not : i ∉ A β := fun hmem ↦
      hn1 ⟨hnb, (hg_le_G β i).trans_lt hmem⟩
    exact ⟨succIdx β, (hsucc_spec β).1, i, hi_succ, hi_not⟩
  exact false_of_strictly_growing_subsets hθ_reg (Order.lt_succ #ι) A hA_mono hA_strict

/-- **Shelah's Progressive PCF Generator Theorem (Theorem 19)**: for every progressive family of
regular cardinals `a : ι → Cardinal.{u}` (requiring only `#ι < a i`) and every `lam ∈ pcfSet a`,
there exists a single generator `B : Set ι` with `IsPcfGenerator a lam B`. -/
theorem exists_isPcfGenerator_of_isProgressiveRegularFamily {a : ι → Cardinal.{u}}
    (ha : IsProgressiveRegularFamily a) {lam : Cardinal.{u}} (hlam : lam ∈ pcfSet a) :
    ∃ B : Set ι, IsPcfGenerator a lam B := by
  classical
  -- Finite index set case
  by_cases hfin : Finite ι
  · let B : Set ι := {i : ι | a i ≤ lam}
    refine ⟨B, isPcfGenerator_of_forall_sdiff_mem ?_ ?_⟩
    · rw [mem_pcfLeIdeal_iff]
      intro U hBU μ hUμ
      obtain ⟨i, rfl⟩ := Ultrafilter.eq_pure_of_finite U
      have hiB : a i ≤ lam := hBU
      exact (hUμ.unique (hasUltrafilterTrueCofinality_pure ha.pos (ha.isRegular i))).symm ▸ hiB
    · intro X hX
      have hsub : X ⊆ B := fun i hiX ↦
        (mem_pcfLeIdeal_iff.mp hX) (pure i) hiX (a i)
          (hasUltrafilterTrueCofinality_pure ha.pos (ha.isRegular i))
      rw [Set.sdiff_eq_empty.mpr hsub]
      exact (pcfLtIdeal a lam).bot_mem
  -- Infinite index set: 4-way split at `#ι⁺, #ι⁺⁺, #ι⁺⁺⁺`
  have hinf : ℵ₀ ≤ #ι := Cardinal.infinite_iff.mp (not_finite_iff_infinite.mp hfin)
  let κ₁ : Cardinal.{u} := Order.succ #ι
  let κ₂ : Cardinal.{u} := Order.succ κ₁
  let κ₃ : Cardinal.{u} := Order.succ κ₂
  have hκ₁_reg : κ₁.IsRegular := Cardinal.isRegular_succ hinf
  have hκ₂_reg : κ₂.IsRegular := Cardinal.isRegular_succ (hinf.trans (Order.le_succ #ι))
  have hκ₃_reg : κ₃.IsRegular :=
    Cardinal.isRegular_succ (hinf.trans ((Order.le_succ #ι).trans (Order.le_succ κ₁)))
  have hι_lt₁ : #ι < κ₁ := Order.lt_succ #ι
  have hι_lt₂ : #ι < κ₂ := hι_lt₁.trans (Order.lt_succ κ₁)
  have hι_lt₃ : #ι < κ₃ := hι_lt₂.trans (Order.lt_succ κ₂)
  let S₁ : Set ι := {i : ι | a i = κ₁}
  let S₂ : Set ι := {i : ι | a i = κ₂}
  let S₃ : Set ι := {i : ι | a i = κ₃}
  let S₄ : Set ι := {i : ι | κ₃ < a i}
  have hS₁_le : S₁ ∈ pcfLeIdeal a κ₁ := by
    rw [mem_pcfLeIdeal_iff_pcfSetOn]
    intro μ hμ
    exact (Set.mem_singleton_iff.mp (pcfSetOn_eq_const_subset ha.pos hκ₁_reg hι_lt₁ hμ)).le
  have hS₂_le : S₂ ∈ pcfLeIdeal a κ₂ := by
    rw [mem_pcfLeIdeal_iff_pcfSetOn]
    intro μ hμ
    exact (Set.mem_singleton_iff.mp (pcfSetOn_eq_const_subset ha.pos hκ₂_reg hι_lt₂ hμ)).le
  have hS₃_le : S₃ ∈ pcfLeIdeal a κ₃ := by
    rw [mem_pcfLeIdeal_iff_pcfSetOn]
    intro μ hμ
    exact (Set.mem_singleton_iff.mp (pcfSetOn_eq_const_subset ha.pos hκ₃_reg hι_lt₃ hμ)).le
  have hlam_ge₁ : κ₁ ≤ lam := Order.succ_le_of_lt (ha.card_lt_of_mem_pcfSet hlam)
  have hmem_le_of_pure : ∀ X ∈ pcfLeIdeal a lam, ∀ i ∈ X, a i ≤ lam := fun X hX i hiX ↦
    (mem_pcfLeIdeal_iff.mp hX) (pure i) hiX (a i)
      (hasUltrafilterTrueCofinality_pure ha.pos (ha.isRegular i))
  rcases hlam_ge₁.eq_or_lt with rfl | hlam_gt₁
  · -- `lam = κ₁`: `S₁` is a generator
    refine ⟨S₁, isPcfGenerator_of_forall_sdiff_mem hS₁_le fun X hX ↦ ?_⟩
    have hsub : X ⊆ S₁ := fun i hiX ↦
      le_antisymm (hmem_le_of_pure X hX i hiX) (Order.succ_le_of_lt (ha.card_lt i))
    rw [Set.sdiff_eq_empty.mpr hsub]
    exact (pcfLtIdeal a κ₁).bot_mem
  have hlam_ge₂ : κ₂ ≤ lam := Order.succ_le_of_lt hlam_gt₁
  rcases hlam_ge₂.eq_or_lt with rfl | hlam_gt₂
  · -- `lam = κ₂`: `S₂` is a generator
    refine ⟨S₂, isPcfGenerator_of_forall_sdiff_mem hS₂_le fun X hX ↦ ?_⟩
    have hsub : X \ S₂ ⊆ S₁ := fun i ⟨hiX, hni₂⟩ ↦ by
      have hle := hmem_le_of_pure X hX i hiX
      have hge := Order.succ_le_of_lt (ha.card_lt i)
      rcases hge.eq_or_lt with heq | hgt
      · exact heq.symm
      · exact (hni₂ (le_antisymm hle (Order.succ_le_of_lt hgt))).elim
    exact (pcfLtIdeal a κ₂).lower hsub (pcfLeIdeal_le_pcfLtIdeal_of_lt (Order.lt_succ κ₁) hS₁_le)
  have hlam_ge₃ : κ₃ ≤ lam := Order.succ_le_of_lt hlam_gt₂
  rcases hlam_ge₃.eq_or_lt with rfl | hlam_gt₃
  · -- `lam = κ₃`: `S₃` is a generator
    refine ⟨S₃, isPcfGenerator_of_forall_sdiff_mem hS₃_le fun X hX ↦ ?_⟩
    have hsub : X \ S₃ ⊆ S₁ ∪ S₂ := fun i ⟨hiX, hni₃⟩ ↦ by
      have hle := hmem_le_of_pure X hX i hiX
      have hge₁ := Order.succ_le_of_lt (ha.card_lt i)
      rcases hge₁.eq_or_lt with heq₁ | hgt₁
      · exact Or.inl heq₁.symm
      · rcases (Order.succ_le_of_lt hgt₁).eq_or_lt with heq₂ | hgt₂
        · exact Or.inr heq₂.symm
        · exact (hni₃ (le_antisymm hle (Order.succ_le_of_lt hgt₂))).elim
    have h12 : S₁ ∪ S₂ ∈ pcfLtIdeal a κ₃ := (pcfLtIdeal a κ₃).sup_mem
      (pcfLeIdeal_le_pcfLtIdeal_of_lt ((Order.lt_succ κ₁).trans (Order.lt_succ κ₂)) hS₁_le)
      (pcfLeIdeal_le_pcfLtIdeal_of_lt (Order.lt_succ κ₂) hS₂_le)
    exact (pcfLtIdeal a κ₃).lower hsub h12
  · -- `κ₃ < lam`: reduce to `S₄`
    have h123 : S₁ ∪ S₂ ∪ S₃ ∈ pcfLtIdeal a lam :=
      (pcfLtIdeal a lam).sup_mem
        ((pcfLtIdeal a lam).sup_mem
          (pcfLeIdeal_le_pcfLtIdeal_of_lt
            (((Order.lt_succ κ₁).trans (Order.lt_succ κ₂)).trans hlam_gt₃) hS₁_le)
          (pcfLeIdeal_le_pcfLtIdeal_of_lt ((Order.lt_succ κ₂).trans hlam_gt₃) hS₂_le))
        (pcfLeIdeal_le_pcfLtIdeal_of_lt hlam_gt₃ hS₃_le)
    have hsplit : (Set.univ : Set ι) = (S₁ ∪ S₂ ∪ S₃) ∪ S₄ := by
      ext i
      simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, S₁, S₂, S₃, S₄, true_iff]
      rcases (Order.succ_le_of_lt (ha.card_lt i)).eq_or_lt with h1 | h1
      · exact Or.inl (Or.inl (Or.inl h1.symm))
      · rcases (Order.succ_le_of_lt h1).eq_or_lt with h2 | h2
        · exact Or.inl (Or.inl (Or.inr h2.symm))
        · rcases (Order.succ_le_of_lt h2).eq_or_lt with h3 | h3
          · exact Or.inl (Or.inr h3.symm)
          · exact Or.inr h3
    have hlam_S₄ : lam ∈ pcfSetOn a S₄ := by
      have h1 : lam ∈ pcfSetOn a ((S₁ ∪ S₂ ∪ S₃) ∪ S₄) := by
        rw [← hsplit, pcfSetOn_univ]; exact hlam
      rw [pcfSetOn_union] at h1
      exact h1.resolve_left fun hsmall ↦
        (mem_pcfLtIdeal_iff_pcfSetOn.mp h123 lam hsmall).false
    let a₄ : S₄ → Cardinal.{u} := fun i ↦ a i.val
    have hlam_a₄ : lam ∈ pcfSet a₄ := by
      rw [← pcfSetOn_univ, pcfSetOn_subtype_eq ha.pos S₄ Set.univ, Subtype.coe_image_univ]
      exact hlam_S₄
    have hex_B₄ : ∃ B₄ : Set S₄, IsPcfGenerator a₄ lam B₄ := by
      by_cases hfin₄ : Finite S₄
      · refine ⟨{i : S₄ | a₄ i ≤ lam}, isPcfGenerator_of_forall_sdiff_mem ?_ ?_⟩
        · rw [mem_pcfLeIdeal_iff]
          intro U hBU μ hUμ
          obtain ⟨i, rfl⟩ := Ultrafilter.eq_pure_of_finite U
          have hiB : a₄ i ≤ lam := hBU
          exact (hUμ.unique
            (hasUltrafilterTrueCofinality_pure (fun j : S₄ ↦ ha.pos j.val)
              (ha.isRegular i.val))).symm ▸ hiB
        · intro X hX
          have hsub : X ⊆ {i : S₄ | a₄ i ≤ lam} := fun i hiX ↦
            (mem_pcfLeIdeal_iff.mp hX) (pure i) hiX (a₄ i)
              (hasUltrafilterTrueCofinality_pure (fun j : S₄ ↦ ha.pos j.val) (ha.isRegular i.val))
          rw [Set.sdiff_eq_empty.mpr hsub]
          exact (pcfLtIdeal a₄ lam).bot_mem
      · have hinf₄ : ℵ₀ ≤ #S₄ := Cardinal.infinite_iff.mp (not_finite_iff_infinite.mp hfin₄)
        have hmin₄ : ∀ i : S₄, Order.succ (Order.succ (Order.succ #S₄)) < a₄ i := fun i ↦
          (Order.succ_le_succ (Order.succ_le_succ
            (Order.succ_le_succ (Cardinal.mk_subtype_le _)))).trans_lt i.property
        exact exists_isPcfGenerator_of_three_succ_lt
            (fun i ↦ ha.isRegular i.val) hinf₄ hmin₄ hlam_a₄
    obtain ⟨B₄, hB₄⟩ := hex_B₄
    refine ⟨Subtype.val '' B₄, isPcfGenerator_of_forall_sdiff_mem ?_ fun X hX ↦ ?_⟩
    · exact (mem_pcfLeIdeal_subtype_iff ha.pos S₄ lam B₄).mp hB₄.mem_pcfLeIdeal
    · let X₄ : Set S₄ := Subtype.val ⁻¹' X
      have hX₄_le : X₄ ∈ pcfLeIdeal a₄ lam := by
        rw [mem_pcfLeIdeal_subtype_iff ha.pos S₄ lam X₄]
        exact (pcfLeIdeal a lam).lower (Set.image_preimage_subset Subtype.val X) hX
      obtain ⟨C₄, hC₄_lt, hX₄_sub⟩ := hB₄.mem_pcfLeIdeal_iff.mp hX₄_le
      have hC₄_img : Subtype.val '' C₄ ∈ pcfLtIdeal a lam :=
        (mem_pcfLtIdeal_subtype_iff ha.pos S₄ lam C₄).mp hC₄_lt
      have hsub : X \ (Subtype.val '' B₄) ⊆ (S₁ ∪ S₂ ∪ S₃) ∪ (Subtype.val '' C₄) := by
        intro i ⟨hiX, hniB⟩
        rcases (hsplit ▸ Set.mem_univ i : i ∈ (S₁ ∪ S₂ ∪ S₃) ∪ S₄) with hsm | hiS₄
        · exact Or.inl hsm
        · have hiX₄ : (⟨i, hiS₄⟩ : S₄) ∈ X₄ := hiX
          rcases hX₄_sub hiX₄ with hiC₄ | hiB₄
          · exact Or.inr ⟨⟨i, hiS₄⟩, hiC₄, rfl⟩
          · exact (hniB ⟨⟨i, hiS₄⟩, hiB₄, rfl⟩).elim
      exact (pcfLtIdeal a lam).lower hsub ((pcfLtIdeal a lam).sup_mem h123 hC₄_img)

end ProgressiveGeneratorTheorem

/-! ### Section 3: Scales on Generators and Product Cofinality (Lemma 10) -/

section ProductCofinality

variable {ι : Type u}

/-- Constant-coordinate `κ`-scale on `{i | a i = κ}` modulo any ideal `J` when `κ > #ι` is regular.
-/
private lemma exists_isScaleOn_eq_const {a : ι → Cardinal.{u}} (ha_pos : ∀ i, 0 < a i)
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hι : #ι < κ) (J : Order.Ideal (Set ι))
    {B : Set ι} (hB : B ⊆ {i : ι | a i = κ}) :
    ∃ f : κ.ord.ToType → ∀ i, (a i).ord.ToType, IsScaleOn a J B κ f := by
  classical
  have : ∀ i, Nonempty (a i).ord.ToType := fun i ↦ nonempty_toType (ha_pos i)
  have : Nonempty κ.ord.ToType := nonempty_toType hκ.pos
  let f : κ.ord.ToType → ∀ i, (a i).ord.ToType := fun x i ↦
    if h : a i = κ then cast (congrArg (fun ν : Cardinal.{u} ↦ ν.ord.ToType) h.symm) x
    else Classical.arbitrary (a i).ord.ToType
  refine ⟨f, isScaleOn_iff.mpr ⟨fun α β hαβ ↦ ?_, fun g ↦ ?_⟩⟩
  · have hemp : {i : ι | i ∈ B ∧ ¬ f α i < f β i} = ∅ := Set.eq_empty_of_forall_notMem fun i hi ↦ by
      have hi' : a i = κ := hB hi.1
      apply hi.2
      simp only [f, hi', ↓reduceDIte]
      cases hi'
      exact hαβ
    rw [hemp]; exact J.bot_mem
  · let g' : ι → κ.ord.ToType := fun i ↦
      if h : a i = κ then cast (congrArg (fun ν : Cardinal.{u} ↦ ν.ord.ToType) h) (g i)
      else Classical.arbitrary κ.ord.ToType
    obtain ⟨u, hu⟩ := exists_gt_of_card_lt hκ g' hι
    refine ⟨u, ?_⟩
    have hemp : {i : ι | i ∈ B ∧ ¬ g i < f u i} = ∅ := Set.eq_empty_of_forall_notMem fun i hi ↦ by
      have hi' : a i = κ := hB hi.1
      have hui := hu i
      apply hi.2
      simp only [g', f, hi', ↓reduceDIte] at hui ⊢
      cases hi'
      exact hui
    rw [hemp]; exact J.bot_mem

/-- **Scale existence on every generator of a progressive regular family**: for any progressive
regular family `a`, any `lam ∈ pcfSet a`, and any `B ∈ pcfLeIdeal a lam`, either
`B ∈ pcfLtIdeal a lam` or `B` carries a `lam`-scale modulo `pcfLtIdeal a lam`. -/
theorem exists_isScaleOn_of_mem_pcfLeIdeal_of_isProgressiveRegularFamily
    {a : ι → Cardinal.{u}} (ha : IsProgressiveRegularFamily a)
    {lam : Cardinal.{u}} (hlam : lam ∈ pcfSet a)
    {B : Set ι} (hB : B ∈ pcfLeIdeal a lam) :
    B ∈ pcfLtIdeal a lam ∨ ∃ f, IsScaleOn a (pcfLtIdeal a lam) B lam f := by
  classical
  have hlam_reg : lam.IsRegular := isRegular_of_mem_pcfSet hlam
  by_cases hfin : Finite ι
  · let B_eq : Set ι := {i : ι | i ∈ B ∧ a i = lam}
    let B_lt : Set ι := {i : ι | i ∈ B ∧ a i < lam}
    have hB_sub : B ⊆ B_lt ∪ B_eq := fun i hiB ↦ by
      have hle : a i ≤ lam := (mem_pcfLeIdeal_iff.mp hB) (pure i) hiB (a i)
        (hasUltrafilterTrueCofinality_pure ha.pos (ha.isRegular i))
      exact hle.lt_or_eq.elim (fun h ↦ Or.inl ⟨hiB, h⟩) (fun h ↦ Or.inr ⟨hiB, h⟩)
    have hBlt_mem : B_lt ∈ pcfLtIdeal a lam := by
      rw [mem_pcfLtIdeal_iff]
      intro U hU μ hUμ
      obtain ⟨i, rfl⟩ := Ultrafilter.eq_pure_of_finite U
      have hi : i ∈ B_lt := hU
      exact (hUμ.unique (hasUltrafilterTrueCofinality_pure ha.pos (ha.isRegular i))).symm ▸ hi.2
    obtain ⟨f, hf⟩ := exists_isScaleOn_eq_const ha.pos hlam_reg (ha.card_lt_of_mem_pcfSet hlam)
      (pcfLtIdeal a lam) (B := B_eq) (fun _ h ↦ h.2)
    refine Or.inr ⟨f, isScaleOn_iff.mpr ⟨fun α β hαβ ↦ ?_, fun g ↦ ?_⟩⟩
    · have hsub : {i : ι | i ∈ B ∧ ¬ f α i < f β i} ⊆
          B_lt ∪ {i : ι | i ∈ B_eq ∧ ¬ f α i < f β i} := fun i ⟨hiB, hn⟩ ↦
        (hB_sub hiB).elim Or.inl (fun h ↦ Or.inr ⟨h, hn⟩)
      exact (pcfLtIdeal a lam).lower hsub ((pcfLtIdeal a lam).sup_mem hBlt_mem
        ((isScaleOn_iff.mp hf).1 hαβ))
    · obtain ⟨α, hα⟩ := (isScaleOn_iff.mp hf).2 g
      refine ⟨α, ?_⟩
      have hsub : {i : ι | i ∈ B ∧ ¬ g i < f α i} ⊆
          B_lt ∪ {i : ι | i ∈ B_eq ∧ ¬ g i < f α i} := fun i ⟨hiB, hn⟩ ↦
        (hB_sub hiB).elim Or.inl (fun h ↦ Or.inr ⟨h, hn⟩)
      exact (pcfLtIdeal a lam).lower hsub ((pcfLtIdeal a lam).sup_mem hBlt_mem hα)
  -- Infinite `ι`: split into `S₁ = {i | a i = #ι⁺}` and `S₂ = {i | #ι⁺ < a i}`
  have hinf : ℵ₀ ≤ #ι := Cardinal.infinite_iff.mp (not_finite_iff_infinite.mp hfin)
  let κ₁ : Cardinal.{u} := Order.succ #ι
  have hκ₁_reg : κ₁.IsRegular := Cardinal.isRegular_succ hinf
  let S₁ : Set ι := {i : ι | a i = κ₁}
  let S₂ : Set ι := {i : ι | κ₁ < a i}
  have hS₁_le : S₁ ∈ pcfLeIdeal a κ₁ := by
    rw [mem_pcfLeIdeal_iff_pcfSetOn]
    intro μ hμ
    exact (Set.mem_singleton_iff.mp
      (pcfSetOn_eq_const_subset ha.pos hκ₁_reg (Order.lt_succ #ι) hμ)).le
  rcases (Order.succ_le_of_lt (ha.card_lt_of_mem_pcfSet hlam)).eq_or_lt with rfl | hlam_gt₁
  · -- `lam = κ₁`: `B ⊆ S₁`, constant functions form a pointwise `κ₁`-scale
    have hB_sub : B ⊆ S₁ := fun i hiB ↦
      le_antisymm
        ((mem_pcfLeIdeal_iff.mp hB) (pure i) hiB (a i)
          (hasUltrafilterTrueCofinality_pure ha.pos (ha.isRegular i)))
        (Order.succ_le_of_lt (ha.card_lt i))
    exact Or.inr (exists_isScaleOn_eq_const ha.pos hκ₁_reg (Order.lt_succ #ι)
      (pcfLtIdeal a κ₁) hB_sub)
  · -- `κ₁ < lam`: `S₁ ∈ pcfLtIdeal a lam`, apply `mem_pcfLeIdeal_iff_exists_isScaleOn` on `S₂`
    have hS₁_lt : S₁ ∈ pcfLtIdeal a lam := pcfLeIdeal_le_pcfLtIdeal_of_lt hlam_gt₁ hS₁_le
    let a₂ : S₂ → Cardinal.{u} := fun i ↦ a i.val
    have ha₂_reg : ∀ i : S₂, (a₂ i).IsRegular := fun i ↦ ha.isRegular i.val
    have ha₂_min : ∀ i : S₂, max ℵ₀ (Order.succ #S₂) < a₂ i := fun i ↦
      (max_le (hinf.trans (Order.le_succ #ι))
        (Order.succ_le_succ (Cardinal.mk_subtype_le _))).trans_lt i.property
    let B₂ : Set S₂ := Subtype.val ⁻¹' B
    have hB₂_le : B₂ ∈ pcfLeIdeal a₂ lam := by
      rw [mem_pcfLeIdeal_subtype_iff ha.pos S₂ lam B₂]
      exact (pcfLeIdeal a lam).lower (Set.image_preimage_subset Subtype.val B) hB
    rcases (mem_pcfLeIdeal_iff_exists_isScaleOn ha₂_reg ha₂_min hlam_reg).mp hB₂_le with
      hB₂_lt | ⟨f₂, hf₂⟩
    · refine Or.inl ?_
      have hB₂_img : Subtype.val '' B₂ ∈ pcfLtIdeal a lam :=
        (mem_pcfLtIdeal_subtype_iff ha.pos S₂ lam B₂).mp hB₂_lt
      have hsub : B ⊆ S₁ ∪ Subtype.val '' B₂ := fun i hiB ↦ by
        rcases (Order.succ_le_of_lt (ha.card_lt i)).eq_or_lt with h1 | h1
        · exact Or.inl h1.symm
        · exact Or.inr ⟨⟨i, h1⟩, hiB, rfl⟩
      exact (pcfLtIdeal a lam).lower hsub ((pcfLtIdeal a lam).sup_mem hS₁_lt hB₂_img)
    · have : ∀ i, Nonempty (a i).ord.ToType := fun i ↦ nonempty_toType (ha.pos i)
      let f : lam.ord.ToType → ∀ i, (a i).ord.ToType := fun α i ↦
        if hi : i ∈ S₂ then f₂ α ⟨i, hi⟩ else Classical.arbitrary (a i).ord.ToType
      refine Or.inr ⟨f, isScaleOn_iff.mpr ⟨fun α β hαβ ↦ ?_, fun g ↦ ?_⟩⟩
      · have hbad₂ : Subtype.val '' {i : S₂ | i ∈ B₂ ∧ ¬ f₂ α i < f₂ β i} ∈ pcfLtIdeal a lam :=
          (mem_pcfLtIdeal_subtype_iff ha.pos S₂ lam _).mp ((isScaleOn_iff.mp hf₂).1 hαβ)
        have hsub : {i : ι | i ∈ B ∧ ¬ f α i < f β i} ⊆
            S₁ ∪ Subtype.val '' {i : S₂ | i ∈ B₂ ∧ ¬ f₂ α i < f₂ β i} := by
          intro i ⟨hiB, hnot⟩
          rcases (Order.succ_le_of_lt (ha.card_lt i)).eq_or_lt with h1 | h1
          · exact Or.inl h1.symm
          · have hiS₂ : i ∈ S₂ := h1
            refine Or.inr ⟨⟨i, hiS₂⟩, ⟨hiB, fun hlt ↦ hnot ?_⟩, rfl⟩
            simp only [f, hiS₂, ↓reduceDIte]
            exact hlt
        exact (pcfLtIdeal a lam).lower hsub ((pcfLtIdeal a lam).sup_mem hS₁_lt hbad₂)
      · obtain ⟨α, hα⟩ := (isScaleOn_iff.mp hf₂).2 (fun i : S₂ ↦ g i.val)
        refine ⟨α, ?_⟩
        have hbad₂ : Subtype.val '' {i : S₂ | i ∈ B₂ ∧ ¬ g i.val < f₂ α i} ∈ pcfLtIdeal a lam :=
          (mem_pcfLtIdeal_subtype_iff ha.pos S₂ lam _).mp hα
        have hsub : {i : ι | i ∈ B ∧ ¬ g i < f α i} ⊆
            S₁ ∪ Subtype.val '' {i : S₂ | i ∈ B₂ ∧ ¬ g i.val < f₂ α i} := by
          intro i ⟨hiB, hnot⟩
          rcases (Order.succ_le_of_lt (ha.card_lt i)).eq_or_lt with h1 | h1
          · exact Or.inl h1.symm
          · have hiS₂ : i ∈ S₂ := h1
            refine Or.inr ⟨⟨i, hiS₂⟩, ⟨hiB, fun hlt ↦ hnot ?_⟩, rfl⟩
            simp only [f, hiS₂, ↓reduceDIte]
            exact hlt
        exact (pcfLtIdeal a lam).lower hsub ((pcfLtIdeal a lam).sup_mem hS₁_lt hbad₂)

/-- Universal lower bound: any `μ ∈ pcfSet a` satisfies `μ ≤ Order.cof (∀ i, (a i).ord.ToType)`. -/
theorem le_cof_pi_of_mem_pcfSet {a : ι → Cardinal.{u}} {μ : Cardinal.{u}} (hμ : μ ∈ pcfSet a) :
    μ ≤ Order.cof (∀ i, (a i).ord.ToType) := by
  obtain ⟨U, hU⟩ := mem_pcfSet_iff.mp hμ
  obtain ⟨hJ, hμ_reg, f, hf_inc, hf_cof⟩ := hasUltrafilterTrueCofinality_iff.mp hU
  rw [Order.le_cof_iff]
  intro ℱ hℱ
  by_contra! hlt
  choose idx hidx using fun g : ℱ ↦ hf_cof g.val
  obtain ⟨β, hβ⟩ := exists_gt_of_card_lt hμ_reg idx hlt
  obtain ⟨g, hgmem, hfg⟩ := hℱ (f β)
  exact ((hidx ⟨g, hgmem⟩).trans (hf_inc (hβ ⟨g, hgmem⟩))).not_idealLe hJ
    ((ultrafilterDualIdeal U).idealLe_of_le hfg)

/-- **Shelah's Product Cofinality Theorem (Lemma 10)**: for every nonempty progressive regular
family `a : ι → Cardinal.{u}`, the cofinality of the direct product `∀ i, (a i).ord.ToType` equals
`max pcf(a)`. -/
theorem cof_pi_eq_max_pcfSet_of_isProgressiveRegularFamily [Nonempty ι]
    {a : ι → Cardinal.{u}} (ha : IsProgressiveRegularFamily a)
    {m : Cardinal.{u}} (hm : IsGreatest (pcfSet a) m) :
    Order.cof (∀ i, (a i).ord.ToType) = m := by
  classical
  refine le_antisymm ?_ (le_cof_pi_of_mem_pcfSet hm.1)
  have hm_reg : m.IsRegular := isRegular_of_mem_pcfSet hm.1
  -- Bound `#(pcfSet a) ≤ m` by mapping `κ < m` to `κ.ord < m.ord`
  have hex_surj : ∃ idxMap : m.ord.ToType → pcfSet a, Function.Surjective idxMap := by
    let φ : pcfSet a → Option m.ord.ToType := fun κ ↦
      if h : κ.val < m then some (Ordinal.ToType.mk ⟨κ.val.ord, Cardinal.ord_lt_ord.mpr h⟩)
      else none
    have hφ_inj : Function.Injective φ := by
      intro κ₁ κ₂ heq
      have h1 : κ₁.val ≤ m := hm.2 κ₁.property
      have h2 : κ₂.val ≤ m := hm.2 κ₂.property
      rcases h1.lt_or_eq with h1lt | h1eq <;> rcases h2.lt_or_eq with h2lt | h2eq
      · simp only [φ, h1lt, h2lt, ↓reduceDIte, Option.some.injEq] at heq
        have hord : κ₁.val.ord = κ₂.val.ord :=
          congrArg Subtype.val (Ordinal.ToType.mk.injective heq)
        exact Subtype.ext (Cardinal.ord_injective hord)
      · simp only [φ, h1lt, h2eq, lt_irrefl, ↓reduceDIte] at heq
        cases heq
      · simp only [φ, h1eq, h2lt, lt_irrefl, ↓reduceDIte] at heq
        cases heq
      · exact Subtype.ext (h1eq.trans h2eq.symm)
    have hopt_card : #(Option m.ord.ToType) = m := by
      rw [Cardinal.mk_option, mk_ord_toType, Cardinal.add_one_eq hm_reg.aleph0_le]
    obtain ⟨e⟩ := Cardinal.eq.mp (hopt_card.trans (mk_ord_toType m).symm)
    let emb : pcfSet a → m.ord.ToType := fun κ ↦ e (φ κ)
    have hemb_inj : Function.Injective emb := e.injective.comp hφ_inj
    have : Nonempty (pcfSet a) := ⟨⟨m, hm.1⟩⟩
    exact ⟨Function.invFun emb, fun κ ↦
      ⟨emb κ, Function.leftInverse_invFun hemb_inj κ⟩⟩
  obtain ⟨idxMap, hsurj⟩ := hex_surj
  -- For each `κ ∈ pcfSet a`, pick a generator `B` and a `κ`-cofinal sequence `f` on `B`
  have hgen_scale : ∀ κ ∈ pcfSet a, ∃ (B : Set ι) (f : κ.ord.ToType → ∀ i, (a i).ord.ToType),
      IsPcfGenerator a κ B ∧
      ∀ g : ∀ i, (a i).ord.ToType, ∃ α : κ.ord.ToType,
        {i : ι | i ∈ B ∧ ¬ g i < f α i} ∈ pcfLtIdeal a κ := fun κ hκ ↦ by
    obtain ⟨B, hB⟩ := exists_isPcfGenerator_of_isProgressiveRegularFamily ha hκ
    rcases exists_isScaleOn_of_mem_pcfLeIdeal_of_isProgressiveRegularFamily ha hκ hB.mem_pcfLeIdeal
      with hBlt | ⟨f, hf⟩
    · have : Nonempty κ.ord.ToType := nonempty_toType (isRegular_of_mem_pcfSet hκ).pos
      have : ∀ i, Nonempty (a i).ord.ToType := fun i ↦ nonempty_toType (ha.pos i)
      refine ⟨B, fun _ i ↦ Classical.arbitrary (a i).ord.ToType, hB, fun _ ↦
        ⟨Classical.arbitrary κ.ord.ToType, (pcfLtIdeal a κ).lower (fun _ h ↦ h.1) hBlt⟩⟩
    · exact ⟨B, f, hB, (isScaleOn_iff.mp hf).2⟩
  -- Every nonempty subset `t ⊆ ι` has a greatest element in `pcfSetOn a t`
  have hmax_on : ∀ t : Set ι, t.Nonempty → ∃ ν : Cardinal.{u}, IsGreatest (pcfSetOn a t) ν :=
    fun t ht ↦ by
      have : Nonempty t := ht.to_subtype
      have hat : IsProgressiveRegularFamily (fun i : t ↦ a i.val) :=
        isProgressiveRegularFamily_iff.mpr fun i ↦
          ⟨ha.isRegular i.val, (Cardinal.mk_subtype_le _).trans_lt (ha.card_lt i.val)⟩
      obtain ⟨ν, hν⟩ := exists_isGreatest_pcfSet_of_isProgressiveRegularFamily hat
      have heq : pcfSet (fun i : t ↦ a i.val) = pcfSetOn a t := by
        rw [← pcfSetOn_univ, pcfSetOn_subtype_eq ha.pos t Set.univ, Subtype.coe_image_univ]
      exact ⟨ν, heq ▸ hν⟩
  choose B f hB hf using fun x : m.ord.ToType ↦ hgen_scale (idxMap x).val (idxMap x).property
  let P : Type u := Σ x : m.ord.ToType, (idxMap x).val.ord.ToType
  let evalFin : {F : Finset P // F.Nonempty} → (∀ i, (a i).ord.ToType) := fun F i ↦
    F.val.sup' F.property fun p ↦ f p.1 p.2 i
  have hcover : ∀ (n : Cardinal.{u}) (t : Set ι), (∀ κ ∈ pcfSetOn a t, κ ≤ n) →
      ∀ g : ∀ i, (a i).ord.ToType, ∃ F : Finset P, ∀ i ∈ t, ∃ p ∈ F, g i < f p.1 p.2 i := by
    intro n
    induction n using WellFoundedLT.induction with
    | ind n ih =>
      intro t ht g
      by_cases hte : t = ∅
      · exact ⟨∅, fun _ hi ↦ False.elim (by rw [hte] at hi; exact hi)⟩
      · obtain ⟨ν, hν_mem, hν_max⟩ := hmax_on t (Set.ne_empty_iff_nonempty.mp hte)
        have hν_le : ν ≤ n := ht ν hν_mem
        have hν_pcf : ν ∈ pcfSet a := by
          rw [← pcfSetOn_univ]; exact pcfSetOn_mono (Set.subset_univ t) hν_mem
        obtain ⟨x, hx⟩ := hsurj ⟨ν, hν_pcf⟩
        have hx_val : (idxMap x).val = ν := congrArg Subtype.val hx
        have ht_le : t ∈ pcfLeIdeal a (idxMap x).val := by
          rw [hx_val, mem_pcfLeIdeal_iff_pcfSetOn]
          exact hν_max
        obtain ⟨C, hC_lt, ht_sub⟩ := (hB x).mem_pcfLeIdeal_iff.mp ht_le
        have ht1 : t \ B x ∈ pcfLtIdeal a (idxMap x).val :=
          (pcfLtIdeal a (idxMap x).val).lower (fun i ⟨hit, hniB⟩ ↦ (ht_sub hit).resolve_right hniB)
            hC_lt
        obtain ⟨α, hα⟩ := hf x g
        let t' : Set ι := (t \ B x) ∪ (t ∩ {i : ι | i ∈ B x ∧ ¬ g i < f x α i})
        have ht'_lt : t' ∈ pcfLtIdeal a (idxMap x).val :=
          (pcfLtIdeal a (idxMap x).val).sup_mem ht1
            ((pcfLtIdeal a (idxMap x).val).lower Set.inter_subset_right hα)
        by_cases ht'e : t' = ∅
        · refine ⟨{⟨x, α⟩}, fun i hit ↦ ⟨⟨x, α⟩, Finset.mem_singleton_self _, ?_⟩⟩
          by_cases hiB : i ∈ B x
          · by_contra hng
            exact absurd (ht'e ▸ (Or.inr ⟨hit, hiB, hng⟩ : i ∈ t')) (Set.notMem_empty i)
          · exact False.elim (absurd (ht'e ▸ (Or.inl ⟨hit, hiB⟩ : i ∈ t')) (Set.notMem_empty i))
        · obtain ⟨n', hn'_mem, hn'_max⟩ := hmax_on t' (Set.ne_empty_iff_nonempty.mp ht'e)
          have hn'_lt : n' < n :=
            (hx_val ▸ (mem_pcfLtIdeal_iff_pcfSetOn.mp ht'_lt) n' hn'_mem).trans_le hν_le
          obtain ⟨F', hF'⟩ := ih n' hn'_lt t' hn'_max g
          refine ⟨insert ⟨x, α⟩ F', fun i hit ↦ ?_⟩
          by_cases hiB : i ∈ B x
          · by_cases hlt : g i < f x α i
            · exact ⟨⟨x, α⟩, Finset.mem_insert_self _ _, hlt⟩
            · obtain ⟨p, hpF', hpg⟩ := hF' i (Or.inr ⟨hit, hiB, hlt⟩)
              exact ⟨p, Finset.mem_insert_of_mem hpF', hpg⟩
          · obtain ⟨p, hpF', hpg⟩ := hF' i (Or.inl ⟨hit, hiB⟩)
            exact ⟨p, Finset.mem_insert_of_mem hpF', hpg⟩
  have hcof_range : IsCofinal (Set.range evalFin) := fun g ↦ by
    obtain ⟨F, hF⟩ := hcover m Set.univ (fun κ hκ ↦ hm.2 (pcfSetOn_univ a ▸ hκ)) g
    obtain ⟨p₀, hp₀, _⟩ := hF (Classical.arbitrary ι) (Set.mem_univ _)
    have hFne : F.Nonempty := ⟨p₀, hp₀⟩
    refine ⟨evalFin ⟨F, hFne⟩,
      Set.mem_range_self (⟨F, hFne⟩ : {F : Finset P // F.Nonempty}), fun i ↦ ?_⟩
    obtain ⟨p, hpF, hpg⟩ := hF i (Set.mem_univ i)
    exact le_of_lt (lt_of_lt_of_le hpg (Finset.le_sup' (fun q : P ↦ f q.1 q.2 i) hpF))
  have hP_card : #P ≤ m := by
    calc #P = Cardinal.sum (fun x : m.ord.ToType ↦ #(idxMap x).val.ord.ToType) :=
        Cardinal.mk_sigma _
      _ ≤ #m.ord.ToType * ⨆ x : m.ord.ToType, #(idxMap x).val.ord.ToType :=
          Cardinal.sum_le_mk_mul_iSup _
      _ ≤ m * m := mul_le_mul' (mk_ord_toType m).le
          (ciSup_le' fun x ↦ (mk_ord_toType (idxMap x).val).trans_le (hm.2 (idxMap x).property))
      _ = m := Cardinal.mul_eq_self hm_reg.aleph0_le
  have hFin_card : #{F : Finset P // F.Nonempty} ≤ m := by
    refine (Cardinal.mk_subtype_le _).trans ?_
    by_cases hPinf : Infinite P
    · rw [Cardinal.mk_finset_of_infinite P]; exact hP_card
    · have : Finite P := not_infinite_iff_finite.mp hPinf
      have : Fintype P := Fintype.ofFinite P
      exact (mk_lt_aleph0 (Finset P)).le.trans hm_reg.aleph0_le
  exact (Order.cof_le hcof_range).trans (Cardinal.mk_range_le.trans hFin_card)

end ProductCofinality

/-! ### Section 4: Concrete non-vacuity witness -/

section Witness

/-- Concrete progressive family on `ULift ℕ`: `a n = ℵ_{n+1}` is progressive (without any
continuum assumption on `2 ^ ℵ₀`), has a greatest element `m = max pcf(a)` equal to
`Order.cof (∀ n, (a n).ord.ToType)`, and admits a PCF generator for every `lam ∈ pcfSet a`. -/
theorem progressive_pcf_aleph_nat :
    let a : ULift.{u} ℕ → Cardinal.{u} := fun n ↦ Cardinal.aleph ((n.down + 1 : ℕ) : Ordinal.{u})
    IsProgressiveRegularFamily a ∧
      (∃ m : Cardinal.{u}, IsGreatest (pcfSet a) m ∧ Order.cof (∀ i, (a i).ord.ToType) = m) ∧
      ∀ lam ∈ pcfSet a, ∃ B : Set (ULift.{u} ℕ), IsPcfGenerator a lam B := by
  intro a
  have ha : IsProgressiveRegularFamily a := by
    rw [isProgressiveRegularFamily_iff]
    intro n
    have hsucc : a n = Order.succ (Cardinal.aleph (n.down : Ordinal.{u})) := by
      dsimp only [a]
      rw [Nat.cast_add, Nat.cast_one, Cardinal.succ_aleph]
    refine ⟨?_, ?_⟩
    · rw [hsucc]
      exact Cardinal.isRegular_succ (Cardinal.aleph0_le_aleph _)
    · rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0, hsucc]
      exact (Cardinal.aleph0_le_aleph _).trans_lt (Order.lt_succ _)
  obtain ⟨m, hm⟩ := exists_isGreatest_pcfSet_of_isProgressiveRegularFamily ha
  exact ⟨ha, ⟨m, hm, cof_pi_eq_max_pcfSet_of_isProgressiveRegularFamily ha hm⟩,
    fun _ hlam ↦ exists_isPcfGenerator_of_isProgressiveRegularFamily ha hlam⟩

end Witness

end PaperLib.SetTheory.Pcf
