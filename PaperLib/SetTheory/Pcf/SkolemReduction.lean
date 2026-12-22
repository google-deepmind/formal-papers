/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Pcf.SshCovering

import PaperLib.SetTheory.Cardinal.ClubFilter
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Elementary Skolem-Closure Reduction, Shelah Ch. IX Claim 1.7, and Non-`cf(ω₁)`-Limit Discharge

Under standard Lean axioms, this module builds on `PaperLib.SetTheory.Pcf.SshCovering` to prove:

1. **Elementary Skolem-closure reduction (`[Sh:410, 2.5]`)**:
   If `lam` is an uncountable cardinal of countable cofinality (`lam.ord.cof = ℵ₀`), every `ν < lam`
   satisfies `Order.cof (CountableSubsetPoset ν.ord.ToType) ≤ Order.succ ν`, and countable
   regressive functions on regular cardinals below `lam` are dominated modulo `J^{bd}_lam` by a
   family of size `≤ Order.succ lam` (`HasRegDomFamilyOn lam Set.univ (Order.succ lam)`), then
   `Order.cof (CountableSubsetPoset lam.ord.ToType) ≤ Order.succ lam`
   (`cof_countableSubsetPoset_le_succ_of_hasRegDomFamilyOn`). The proof uses an explicit finite
   system of Skolem operations on `lam.ord.ToType` (avoiding `H(χ)` and elementary submodels).
2. **Shelah Ch. IX, Claim 1.7 (tail domination for countable sequences of `cf = ℵ₁` cardinals)**:
   Under `Cardinal.ShelahStrongHypothesis` and the inductive countable-covering hypothesis below
   `lam`, for every countable family `L` of singular cardinals `< lam` of cofinality `ℵ₁`, there
   exist lower bounds `β i < L i` such that countable regressive functions on
   `⋃ i, {x | β i ≤ cardIdx x ∧ cardIdx x < L i}` are dominated modulo `J^{bd}_lam` by a family
   of size `≤ Order.succ lam` (`hasRegDomFamilyOn_tail_union_of_cof_aleph_one`).
3. **Non-`cf(ω₁)`-limit covering discharge under `SSH`**:
   If `τ` is an uncountable cardinal of countable cofinality with no cardinals of cofinality `ℵ₁`
   in some upper interval `(θ, τ)`, then under `SSH` and the inductive hypothesis below `τ` we
   obtain `Order.cof (CountableSubsetPoset τ.ord.ToType) ≤ Order.succ τ`
   (`cof_countableSubsetPoset_le_succ_of_ssh_of_no_cof_aleph_one_above`). In particular, this
   discharges `Order.cof (CountableSubsetPoset τ.ord.ToType) ≤ Order.succ τ` unconditionally under
   `SSH` for every cardinal `τ < ℵ_{ω₁}`
   (`cof_countableSubsetPoset_le_succ_of_ssh_of_lt_aleph_omega1`),
   including `τ = ℵ_ω` (`cof_countableSubsetPoset_aleph_omega_of_ssh`).

## References

* S. Shelah, *Cardinal Arithmetic* (1994), Oxford Logic Guides 29, Oxford University Press,
  Chapter IX, §1 (Claim 1.7).
* S. Shelah, *More on cardinal arithmetic* (`[Sh:410]`), Arch. Math. Logic 32 (1993), 399–428,
  Conclusion 2.5.
-/

public section

open Cardinal Function Order Ordinal Set

universe u

namespace PaperLib.SetTheory.Pcf

/-! ### Section 1: Regressive domination families and Skolem-closure reduction (`[Sh:410, 2.5]`) -/

section SkolemReduction

/-- A subset `A ⊆ lam.ord.ToType` admits a regressive domination family of size `≤ μ` modulo the
bounded ideal on `lam.ord.ToType`: there exists a family `ℱ` of size `≤ μ` of regressive functions
on `IsRegIdx` such that every regressive function on any countable subset `S ⊆ A` is strictly
dominated by some `f ∈ ℱ` on a tail of `S`. -/
@[expose] def HasRegDomFamilyOn (lam : Cardinal.{u}) (A : Set lam.ord.ToType)
    (μ : Cardinal.{u}) : Prop :=
  ∃ ℱ : Set (lam.ord.ToType → lam.ord.ToType),
    #ℱ ≤ μ ∧
    (∀ f ∈ ℱ, ∀ x, IsRegIdx x → f x < x) ∧
    ∀ (S : Set lam.ord.ToType) (g : lam.ord.ToType → lam.ord.ToType),
      S ⊆ A → S.Countable → (∀ x ∈ S, IsRegIdx x → g x < x) →
      ∃ f ∈ ℱ, ∃ b : lam.ord.ToType, ∀ x ∈ S, b ≤ x → IsRegIdx x → g x < f x

/-- Definitional unfolding of `HasRegDomFamilyOn`. -/
theorem hasRegDomFamilyOn_def (lam : Cardinal.{u}) (A : Set lam.ord.ToType) (μ : Cardinal.{u}) :
    HasRegDomFamilyOn lam A μ =
      (∃ ℱ : Set (lam.ord.ToType → lam.ord.ToType),
        #ℱ ≤ μ ∧
        (∀ f ∈ ℱ, ∀ x, IsRegIdx x → f x < x) ∧
        ∀ (S : Set lam.ord.ToType) (g : lam.ord.ToType → lam.ord.ToType),
          S ⊆ A → S.Countable → (∀ x ∈ S, IsRegIdx x → g x < x) →
          ∃ f ∈ ℱ, ∃ b : lam.ord.ToType, ∀ x ∈ S, b ≤ x → IsRegIdx x → g x < f x) :=
  rfl

/-- Characterization of `HasRegDomFamilyOn`. -/
theorem hasRegDomFamilyOn_iff {lam : Cardinal.{u}} {A : Set lam.ord.ToType} {μ : Cardinal.{u}} :
    HasRegDomFamilyOn lam A μ ↔
      ∃ ℱ : Set (lam.ord.ToType → lam.ord.ToType),
        #ℱ ≤ μ ∧
        (∀ f ∈ ℱ, ∀ x, IsRegIdx x → f x < x) ∧
        ∀ (S : Set lam.ord.ToType) (g : lam.ord.ToType → lam.ord.ToType),
          S ⊆ A → S.Countable → (∀ x ∈ S, IsRegIdx x → g x < x) →
          ∃ f ∈ ℱ, ∃ b : lam.ord.ToType, ∀ x ∈ S, b ≤ x → IsRegIdx x → g x < f x :=
  Iff.rfl

private lemma nonempty_toType {κ : Cardinal.{u}} (hκ : 0 < κ) : Nonempty κ.ord.ToType :=
  Cardinal.mk_ne_zero_iff.mp ((mk_ord_toType κ).symm ▸ hκ.ne')

private lemma exists_gt_of_card_range_lt {α : Type*} {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {f : α → κ.ord.ToType} (hcard : #(Set.range f) < κ) :
    ∃ u : κ.ord.ToType, ∀ x, f x < u := by
  have hnc : ¬ IsCofinal (Set.range f) := fun hc ↦ by
    have hle := Order.cof_le hc
    rw [Ordinal.cof_toType, hκ.cof_ord] at hle
    exact hle.not_gt hcard
  rw [IsCofinal, not_forall] at hnc
  obtain ⟨u, hu⟩ := hnc
  exact ⟨u, fun x ↦ lt_of_not_ge fun hle ↦ hu ⟨f x, Set.mem_range_self x, hle⟩⟩

private noncomputable def regBoundOn {lam : Cardinal.{u}} (x : lam.ord.ToType)
    (S : Set lam.ord.ToType) : lam.ord.ToType := by
  classical
  exact if h : ∃ u < x, ∀ y ∈ S, y < x → y < u then Classical.choose h else x

private lemma regBoundOn_spec {lam : Cardinal.{u}} {x : lam.ord.ToType} {S : Set lam.ord.ToType}
    (hx : IsRegIdx x) (hS : #S < cardIdx x) :
    regBoundOn x S < x ∧ ∀ y ∈ S, y < x → y < regBoundOn x S := by
  classical
  have hex : ∃ u < x, ∀ y ∈ S, y < x → y < u := by
    obtain ⟨u, hux, hu⟩ := exists_lt_of_isRegIdx hx (fun y : ↑(S ∩ Set.Iio x) ↦ y.val)
      ((Cardinal.mk_le_mk_of_subset Set.inter_subset_left).trans_lt hS) (fun y ↦ y.property.2)
    exact ⟨u, hux, fun y hyS hyx ↦ hu ⟨y, hyS, hyx⟩⟩
  simpa only [regBoundOn, hex, ↓reduceDIte] using Classical.choose_spec hex

private lemma regBoundOn_lt {lam : Cardinal.{u}} {x : lam.ord.ToType} {S : Set lam.ord.ToType}
    (hx : IsRegIdx x) (hS : #S < cardIdx x) : regBoundOn x S < x :=
  (regBoundOn_spec hx hS).1

private lemma lt_regBoundOn {lam : Cardinal.{u}} {x y : lam.ord.ToType} {S : Set lam.ord.ToType}
    (hx : IsRegIdx x) (hS : #S < cardIdx x) (hyS : y ∈ S) (hyx : y < x) :
    y < regBoundOn x S :=
  (regBoundOn_spec hx hS).2 y hyS hyx

private structure SkolemOps (lam : Cardinal.{u}) where
  skPred : lam.ord.ToType → lam.ord.ToType
  skCard : lam.ord.ToType → lam.ord.ToType
  skEnc : lam.ord.ToType → lam.ord.ToType → lam.ord.ToType
  skDec : lam.ord.ToType → lam.ord.ToType → lam.ord.ToType
  skCof : lam.ord.ToType → lam.ord.ToType
  skCofMap : lam.ord.ToType → lam.ord.ToType → lam.ord.ToType
  skCofWit : lam.ord.ToType → lam.ord.ToType → lam.ord.ToType
  pred_spec : ∀ δ β, β < δ → ¬ Order.IsLimitElement δ → β ≤ skPred δ ∧ skPred δ < δ
  card_le : ∀ δ, skCard δ ≤ δ
  card_eq_self : ∀ δ, skCard δ = δ →
    (cardIdx δ).ord = Ordinal.typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop) δ
  enc_lt : ∀ δ β, β < δ → skEnc δ β < skCard δ
  dec_enc : ∀ δ β, β < δ → skDec δ (skEnc δ β) = β
  cof_lt : ∀ δ, skCard δ = δ → (cardIdx δ).IsSingular → skCof δ < δ
  cofWit_lt : ∀ δ β, skCard δ = δ → (cardIdx δ).IsSingular → β < δ → skCofWit δ β < skCof δ
  cofMap_gt : ∀ δ β, skCard δ = δ → (cardIdx δ).IsSingular → β < δ →
    β < skCofMap δ (skCofWit δ β) ∧ skCofMap δ (skCofWit δ β) < δ

private noncomputable def mkSkolemOps (lam : Cardinal.{u}) : SkolemOps lam := by
  classical
  have hpred_ex : ∀ δ : lam.ord.ToType, (Set.Iio δ).Nonempty → ¬ Order.IsLimitElement δ →
      ∃ p < δ, ∀ y < δ, y ≤ p := fun δ hne hlim ↦ by
    obtain ⟨y₀, hy₀⟩ := hne
    have hnot : ¬ ∀ y < δ, ∃ z, y < z ∧ z < δ := fun h ↦ hlim ⟨⟨y₀, hy₀⟩, h⟩
    push Not at hnot
    obtain ⟨p, hpδ, hpmax⟩ := hnot
    exact ⟨p, hpδ, fun y hyδ ↦ le_of_not_gt fun hpy ↦ (hpmax y hpy).not_gt hyδ⟩
  let skPred : lam.ord.ToType → lam.ord.ToType := fun δ ↦
    if h : (Set.Iio δ).Nonempty ∧ ¬ Order.IsLimitElement δ then
      Classical.choose (hpred_ex δ h.1 h.2)
    else δ
  let skCard : lam.ord.ToType → lam.ord.ToType := fun δ ↦
    Classical.choose (exists_idx_of_card_lt (cardIdx_lt δ))
  have hskCard_spec : ∀ δ,
      Ordinal.typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop) (skCard δ) =
        (cardIdx δ).ord ∧ cardIdx (skCard δ) = cardIdx δ :=
    fun δ ↦ Classical.choose_spec (exists_idx_of_card_lt (cardIdx_lt δ))
  have hskCard_le : ∀ δ, skCard δ ≤ δ := fun δ ↦ by
    by_contra! hlt
    have h1 := (Ordinal.typein_lt_typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop)).mpr hlt
    rw [(hskCard_spec δ).1] at h1
    have hcard : (Ordinal.typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop) δ).card =
        cardIdx δ := by rw [Ordinal.card_typein]; rfl
    exact (Cardinal.ord_card_le _).not_gt (hcard ▸ h1)
  let skBij : ∀ δ : lam.ord.ToType, Set.Iio (skCard δ) ≃ Set.Iio δ := fun δ ↦
    Classical.choice (Cardinal.eq.mp (hskCard_spec δ).2)
  let skEnc : lam.ord.ToType → lam.ord.ToType → lam.ord.ToType := fun δ y ↦
    if hy : y < δ then ((skBij δ).symm ⟨y, hy⟩).val else y
  let skDec : lam.ord.ToType → lam.ord.ToType → lam.ord.ToType := fun δ z ↦
    if hz : z < skCard δ then (skBij δ ⟨z, hz⟩).val else z
  have hcof_lt_lam : ∀ δ : lam.ord.ToType, (cardIdx δ).ord.cof < lam := fun δ ↦
    (Ordinal.cof_ord_le (cardIdx δ)).trans_lt (cardIdx_lt δ)
  let skCof : lam.ord.ToType → lam.ord.ToType := fun δ ↦
    Classical.choose (exists_idx_of_card_lt (hcof_lt_lam δ))
  have hskCof_spec : ∀ δ,
      Ordinal.typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop) (skCof δ) =
        (cardIdx δ).ord.cof.ord ∧ cardIdx (skCof δ) = (cardIdx δ).ord.cof :=
    fun δ ↦ Classical.choose_spec (exists_idx_of_card_lt (hcof_lt_lam δ))
  have hcofMap_ex : ∀ δ : lam.ord.ToType,
      skCard δ = δ → (cardIdx δ).IsSingular →
      ∃ c : Set.Iio (skCof δ) → Set.Iio δ, ∀ y : Set.Iio δ, ∃ j, y < c j := fun δ hcard hsing ↦ by
    have htype : Ordinal.type (· < · : Set.Iio δ → Set.Iio δ → Prop) = (cardIdx δ).ord := by
      rw [← (hskCard_spec δ).1, hcard]
      exact Ordinal.type_Iio_lt δ
    have hcof_eq : Order.cof (Set.Iio δ) = #(Set.Iio (skCof δ)) := by
      rw [← Ordinal.cof_type (Set.Iio δ), htype]
      exact (hskCof_spec δ).2.symm
    obtain ⟨C, hCcof, hCcard⟩ := Order.exists_cof_eq (Set.Iio δ)
    obtain ⟨e⟩ := Cardinal.eq.mp (hCcard.trans hcof_eq)
    have hnomax : NoMaxOrder (Set.Iio δ) := by
      rw [← Ordinal.isSuccPrelimit_type_lt_iff, htype]
      exact (Cardinal.isSuccLimit_ord hsing.aleph0_le).isSuccPrelimit
    refine ⟨fun j ↦ (e.symm j).val, fun y ↦ ?_⟩
    obtain ⟨y', hy'⟩ := exists_gt y
    obtain ⟨c, hcC, hy'c⟩ := hCcof y'
    refine ⟨e ⟨c, hcC⟩, hy'.trans_le ?_⟩
    simpa only [Equiv.symm_apply_apply] using hy'c
  let skCofMap : lam.ord.ToType → lam.ord.ToType → lam.ord.ToType := fun δ j ↦
    if h : skCard δ = δ ∧ (cardIdx δ).IsSingular then
      if hj : j < skCof δ then (Classical.choose (hcofMap_ex δ h.1 h.2) ⟨j, hj⟩).val else δ
    else δ
  let skCofWit : lam.ord.ToType → lam.ord.ToType → lam.ord.ToType := fun δ y ↦
    if h : skCard δ = δ ∧ (cardIdx δ).IsSingular then
      if hy : y < δ then
        (Classical.choose (Classical.choose_spec (hcofMap_ex δ h.1 h.2) ⟨y, hy⟩)).val
      else y
    else y
  refine ⟨skPred, skCard, skEnc, skDec, skCof, skCofMap, skCofWit,
    ?_, hskCard_le, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro δ β hβδ hnlim
    have h : (Set.Iio δ).Nonempty ∧ ¬ Order.IsLimitElement δ := ⟨⟨β, hβδ⟩, hnlim⟩
    dsimp only [skPred]
    simp only [h]
    exact ⟨(Classical.choose_spec (hpred_ex δ h.1 h.2)).2 β hβδ,
      (Classical.choose_spec (hpred_ex δ h.1 h.2)).1⟩
  · intro δ hcard
    have h1 := (hskCard_spec δ).1
    rw [hcard] at h1
    exact h1.symm
  · intro δ β hβδ
    dsimp only [skEnc]
    simp only [hβδ, ↓reduceDIte]
    exact ((skBij δ).symm ⟨β, hβδ⟩).property
  · intro δ β hβδ
    dsimp only [skDec, skEnc]
    simp only [hβδ, ↓reduceDIte]
    have hlt' : ((skBij δ).symm ⟨β, hβδ⟩).val < skCard δ := ((skBij δ).symm ⟨β, hβδ⟩).property
    simp only [hlt', ↓reduceDIte]
    exact congrArg Subtype.val ((skBij δ).apply_symm_apply ⟨β, hβδ⟩)
  · intro δ hcard hsing
    have h1 := (hskCard_spec δ).1
    rw [hcard] at h1
    rw [← Ordinal.typein_lt_typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop),
      (hskCof_spec δ).1, h1]
    exact Cardinal.ord_lt_ord.mpr hsing.cof_ord_lt
  · intro δ β hcard hsing hβδ
    have h : skCard δ = δ ∧ (cardIdx δ).IsSingular := ⟨hcard, hsing⟩
    dsimp only [skCofWit]
    simp only [h, hβδ, ↓reduceDIte]
    exact (Classical.choose (Classical.choose_spec (hcofMap_ex δ h.1 h.2) ⟨β, hβδ⟩)).property
  · intro δ β hcard hsing hβδ
    have h : skCard δ = δ ∧ (cardIdx δ).IsSingular := ⟨hcard, hsing⟩
    have hwit : skCofWit δ β =
        (Classical.choose (Classical.choose_spec (hcofMap_ex δ h.1 h.2) ⟨β, hβδ⟩)).val := by
      dsimp only [skCofWit]
      rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true hβδ)]
    rw [hwit]
    dsimp only [skCofMap]
    have hjlt : (Classical.choose (Classical.choose_spec (hcofMap_ex δ h.1 h.2) ⟨β, hβδ⟩)).val <
        skCof δ :=
      (Classical.choose (Classical.choose_spec (hcofMap_ex δ h.1 h.2) ⟨β, hβδ⟩)).property
    rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true hjlt)]
    exact ⟨Classical.choose_spec (Classical.choose_spec (hcofMap_ex δ h.1 h.2) ⟨β, hβδ⟩),
      (Classical.choose (hcofMap_ex δ h.1 h.2) _).property⟩

private def IsSkolemClosed {lam : Cardinal.{u}} (ops : SkolemOps lam)
    (S : Set lam.ord.ToType) : Prop :=
  (∀ x ∈ S, ops.skPred x ∈ S) ∧
  (∀ x ∈ S, ops.skCard x ∈ S) ∧
  (∀ x ∈ S, ∀ y ∈ S, ops.skEnc x y ∈ S) ∧
  (∀ x ∈ S, ∀ y ∈ S, ops.skDec x y ∈ S) ∧
  (∀ x ∈ S, ops.skCof x ∈ S) ∧
  (∀ x ∈ S, ∀ y ∈ S, ops.skCofMap x y ∈ S) ∧
  (∀ x ∈ S, ∀ y ∈ S, ops.skCofWit x y ∈ S)

private lemma isSkolemClosed_inter {lam : Cardinal.{u}} {ops : SkolemOps lam}
    {S T : Set lam.ord.ToType} (hS : IsSkolemClosed ops S) (hT : IsSkolemClosed ops T) :
    IsSkolemClosed ops (S ∩ T) :=
  ⟨fun _ h ↦ ⟨hS.1 _ h.1, hT.1 _ h.2⟩,
   fun _ h ↦ ⟨hS.2.1 _ h.1, hT.2.1 _ h.2⟩,
   fun _ hx _ hy ↦ ⟨hS.2.2.1 _ hx.1 _ hy.1, hT.2.2.1 _ hx.2 _ hy.2⟩,
   fun _ hx _ hy ↦ ⟨hS.2.2.2.1 _ hx.1 _ hy.1, hT.2.2.2.1 _ hx.2 _ hy.2⟩,
   fun _ h ↦ ⟨hS.2.2.2.2.1 _ h.1, hT.2.2.2.2.1 _ h.2⟩,
   fun _ hx _ hy ↦ ⟨hS.2.2.2.2.2.1 _ hx.1 _ hy.1, hT.2.2.2.2.2.1 _ hx.2 _ hy.2⟩,
   fun _ hx _ hy ↦ ⟨hS.2.2.2.2.2.2 _ hx.1 _ hy.1, hT.2.2.2.2.2.2 _ hx.2 _ hy.2⟩⟩

private lemma isSkolemClosed_iUnion_monotone {lam : Cardinal.{u}} {ops : SkolemOps lam}
    {ι : Type*} [LinearOrder ι] {S : ι → Set lam.ord.ToType}
    (hmono : Monotone S) (hcl : ∀ i, IsSkolemClosed ops (S i)) :
    IsSkolemClosed ops (⋃ i, S i) := by
  have hpair : ∀ {x y}, x ∈ ⋃ i, S i → y ∈ ⋃ i, S i → ∃ k, x ∈ S k ∧ y ∈ S k := by
    intro x y hx hy
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp hy
    exact ⟨max i j, hmono (le_max_left i j) hxi, hmono (le_max_right i j) hyj⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨i, (hcl i).1 x hxi⟩
  · intro x hx; obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨i, (hcl i).2.1 x hxi⟩
  · intro x hx y hy; obtain ⟨k, hxk, hyk⟩ := hpair hx hy
    exact Set.mem_iUnion.mpr ⟨k, (hcl k).2.2.1 x hxk y hyk⟩
  · intro x hx y hy; obtain ⟨k, hxk, hyk⟩ := hpair hx hy
    exact Set.mem_iUnion.mpr ⟨k, (hcl k).2.2.2.1 x hxk y hyk⟩
  · intro x hx; obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨i, (hcl i).2.2.2.2.1 x hxi⟩
  · intro x hx y hy; obtain ⟨k, hxk, hyk⟩ := hpair hx hy
    exact Set.mem_iUnion.mpr ⟨k, (hcl k).2.2.2.2.2.1 x hxk y hyk⟩
  · intro x hx y hy; obtain ⟨k, hxk, hyk⟩ := hpair hx hy
    exact Set.mem_iUnion.mpr ⟨k, (hcl k).2.2.2.2.2.2 x hxk y hyk⟩

private def skolemStep {lam : Cardinal.{u}} (ops : SkolemOps lam)
    (extra : Set (lam.ord.ToType → lam.ord.ToType)) (S : Set lam.ord.ToType) :
    Set lam.ord.ToType :=
  S ∪ (ops.skPred '' S) ∪ (ops.skCard '' S) ∪
    ((fun p : lam.ord.ToType × lam.ord.ToType ↦ ops.skEnc p.1 p.2) '' (S ×ˢ S)) ∪
    ((fun p : lam.ord.ToType × lam.ord.ToType ↦ ops.skDec p.1 p.2) '' (S ×ˢ S)) ∪
    (ops.skCof '' S) ∪
    ((fun p : lam.ord.ToType × lam.ord.ToType ↦ ops.skCofMap p.1 p.2) '' (S ×ˢ S)) ∪
    ((fun p : lam.ord.ToType × lam.ord.ToType ↦ ops.skCofWit p.1 p.2) '' (S ×ˢ S)) ∪
    ((fun p : (lam.ord.ToType → lam.ord.ToType) × lam.ord.ToType ↦ p.1 p.2) '' (extra ×ˢ S))

private def skolemClosure {lam : Cardinal.{u}} (ops : SkolemOps lam)
    (extra : Set (lam.ord.ToType → lam.ord.ToType)) (S₀ : Set lam.ord.ToType) :
    Set lam.ord.ToType :=
  ⋃ n : ℕ, (skolemStep ops extra)^[n] S₀

private lemma subset_skolemClosure {lam : Cardinal.{u}} (ops : SkolemOps lam)
    (extra : Set (lam.ord.ToType → lam.ord.ToType)) (S₀ : Set lam.ord.ToType) :
    S₀ ⊆ skolemClosure ops extra S₀ :=
  fun _ hx ↦ Set.mem_iUnion.mpr ⟨0, hx⟩

private lemma skolemStep_mono_self {lam : Cardinal.{u}} (ops : SkolemOps lam)
    (extra : Set (lam.ord.ToType → lam.ord.ToType)) (S : Set lam.ord.ToType) :
    S ⊆ skolemStep ops extra S :=
  fun _ hx ↦ Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx)))))))

private lemma skolemIter_mono {lam : Cardinal.{u}} (ops : SkolemOps lam)
    (extra : Set (lam.ord.ToType → lam.ord.ToType)) (S₀ : Set lam.ord.ToType) :
    Monotone (fun n : ℕ ↦ (skolemStep ops extra)^[n] S₀) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [Function.iterate_succ_apply']
    exact skolemStep_mono_self ops extra _

private lemma isSkolemClosed_skolemClosure {lam : Cardinal.{u}} (ops : SkolemOps lam)
    (extra : Set (lam.ord.ToType → lam.ord.ToType)) (S₀ : Set lam.ord.ToType) :
    IsSkolemClosed ops (skolemClosure ops extra S₀) := by
  have hpair : ∀ {x y}, x ∈ skolemClosure ops extra S₀ → y ∈ skolemClosure ops extra S₀ →
      ∃ n, x ∈ (skolemStep ops extra)^[n] S₀ ∧ y ∈ (skolemStep ops extra)^[n] S₀ := by
    intro x y hx hy
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx
    obtain ⟨m, hym⟩ := Set.mem_iUnion.mp hy
    exact ⟨max n m, skolemIter_mono ops extra S₀ (le_max_left n m) hxn,
      skolemIter_mono ops extra S₀ (le_max_right n m) hym⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx
    refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hxn, rfl⟩)))))))
  · intro x hx; obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx
    refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hxn, rfl⟩))))))
  · intro x hx y hy; obtain ⟨n, hxn, hyn⟩ := hpair hx hy
    refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(x, y), ⟨hxn, hyn⟩, rfl⟩)))))
  · intro x hx y hy; obtain ⟨n, hxn, hyn⟩ := hpair hx hy
    refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(x, y), ⟨hxn, hyn⟩, rfl⟩))))
  · intro x hx; obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx
    refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hxn, rfl⟩)))
  · intro x hx y hy; obtain ⟨n, hxn, hyn⟩ := hpair hx hy
    refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact Or.inl (Or.inl (Or.inr ⟨(x, y), ⟨hxn, hyn⟩, rfl⟩))
  · intro x hx y hy; obtain ⟨n, hxn, hyn⟩ := hpair hx hy
    refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact Or.inl (Or.inr ⟨(x, y), ⟨hxn, hyn⟩, rfl⟩)

private lemma apply_mem_skolemClosure {lam : Cardinal.{u}} (ops : SkolemOps lam)
    (extra : Set (lam.ord.ToType → lam.ord.ToType)) (S₀ : Set lam.ord.ToType)
    {f : lam.ord.ToType → lam.ord.ToType} (hf : f ∈ extra)
    {x : lam.ord.ToType} (hx : x ∈ skolemClosure ops extra S₀) :
    f x ∈ skolemClosure ops extra S₀ := by
  obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx
  refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
  rw [Function.iterate_succ_apply']
  exact Or.inr ⟨(f, x), ⟨hf, hxn⟩, rfl⟩

private lemma card_skolemStep_le {lam : Cardinal.{u}} (ops : SkolemOps lam)
    {extra : Set (lam.ord.ToType → lam.ord.ToType)} {S : Set lam.ord.ToType} {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hextra : #extra ≤ κ) (hS : #S ≤ κ) :
    #(skolemStep ops extra S) ≤ κ := by
  have hprod : #(S ×ˢ S) ≤ κ := by
    rw [Cardinal.mk_congr (Equiv.Set.prod S S), Cardinal.mk_prod, Cardinal.lift_id]
    exact (mul_le_mul' hS hS).trans_eq (Cardinal.mul_eq_self hκ)
  have hprodE : #(extra ×ˢ S) ≤ κ := by
    simp only [Cardinal.mk_congr (Equiv.Set.prod extra S), Cardinal.mk_prod, Cardinal.lift_id]
    exact (mul_le_mul' hextra hS).trans_eq (Cardinal.mul_eq_self hκ)
  have hadd : ∀ (A B : Set lam.ord.ToType), #A ≤ κ → #B ≤ κ → #(A ∪ B : Set lam.ord.ToType) ≤ κ :=
    fun A B hA hB ↦ (Cardinal.mk_union_le A B).trans
      ((add_le_add hA hB).trans_eq (Cardinal.add_eq_self hκ))
  exact hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _ hS
    (Cardinal.mk_image_le.trans hS))
    (Cardinal.mk_image_le.trans hS))
    (Cardinal.mk_image_le.trans hprod))
    (Cardinal.mk_image_le.trans hprod))
    (Cardinal.mk_image_le.trans hS))
    (Cardinal.mk_image_le.trans hprod))
    (Cardinal.mk_image_le.trans hprod))
    (Cardinal.mk_image_le.trans hprodE)

private lemma card_skolemClosure_le {lam : Cardinal.{u}} (ops : SkolemOps lam)
    {extra : Set (lam.ord.ToType → lam.ord.ToType)} {S₀ : Set lam.ord.ToType} {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hextra : #extra ≤ κ) (hS₀ : #S₀ ≤ κ) :
    #(skolemClosure ops extra S₀) ≤ κ := by
  have hiter : ∀ n : ℕ, #((skolemStep ops extra)^[n] S₀) ≤ κ := fun n ↦ by
    induction n with
    | zero => exact hS₀
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact card_skolemStep_le ops hκ hextra ih
  have hU := Cardinal.mk_iUnion_le_lift (fun n : ℕ ↦ (skolemStep ops extra)^[n] S₀)
  simp only [Cardinal.lift_id', mk_nat, Cardinal.lift_aleph0] at hU
  calc #(skolemClosure ops extra S₀)
    _ ≤ ℵ₀ * ⨆ n : ℕ, #((skolemStep ops extra)^[n] S₀) := hU
    _ ≤ ℵ₀ * κ := mul_le_mul_of_nonneg_left (ciSup_le' hiter) zero_le
    _ = κ := Cardinal.mul_eq_right hκ hκ Cardinal.aleph0_ne_zero

/-- Key elementary Skolem-closure inclusion lemma: if `K ⊆ N` are closed under `ops`,
`N ∩ Set.Iio b ⊆ K` for some `b` with `ℵ₀ < cardIdx b`, `K` is cofinal in `lam.ord.ToType`, and
every `δ ∈ K` with `IsRegIdx δ` and `b < δ` satisfies `∀ y ∈ N, y < δ → ∃ z ∈ K, y < z ∧ z < δ`,
then `N ⊆ K`. -/
private lemma subset_of_isSkolemClosed_of_reg_unbounded {lam : Cardinal.{u}}
    (ops : SkolemOps lam) {K N : Set lam.ord.ToType} {b : lam.ord.ToType}
    (hKN : K ⊆ N) (hK : IsSkolemClosed ops K) (hN : IsSkolemClosed ops N)
    (hb : ℵ₀ < cardIdx b) (hinit : N ∩ Set.Iio b ⊆ K)
    (hKcof : ∀ y : lam.ord.ToType, ∃ δ ∈ K, y < δ)
    (hreg : ∀ δ ∈ K, IsRegIdx δ → b < δ → ∀ y ∈ N, y < δ → ∃ z ∈ K, y < z ∧ z < δ) :
    N ⊆ K := by
  by_contra hnot
  have hne : (N \ K).Nonempty := Set.not_subset.mp hnot
  set β := wellFounded_lt.min (N \ K) hne
  have hβ_mem : β ∈ N \ K := wellFounded_lt.min_mem (N \ K) hne
  have hβN : β ∈ N := hβ_mem.1
  have hβnK : β ∉ K := hβ_mem.2
  have hβ_min : ∀ y ∈ N, y < β → y ∈ K := fun y hyN hyβ ↦ by
    by_contra hynK
    exact wellFounded_lt.not_lt_min (N \ K) (show y ∈ N \ K from ⟨hyN, hynK⟩) hyβ
  have hb_le_β : b ≤ β := by
    by_contra! hβb
    exact hβnK (hinit ⟨hβN, hβb⟩)
  have hδ_ne : {δ ∈ K | β < δ}.Nonempty := by
    obtain ⟨δ, hδK, hβδ⟩ := hKcof β
    exact ⟨δ, hδK, hβδ⟩
  set δ := wellFounded_lt.min {δ ∈ K | β < δ} hδ_ne
  have hδ_mem : δ ∈ {δ ∈ K | β < δ} := wellFounded_lt.min_mem {δ ∈ K | β < δ} hδ_ne
  have hδK : δ ∈ K := hδ_mem.1
  have hβδ : β < δ := hδ_mem.2
  have hδ_min : ∀ y ∈ K, y < δ → y < β := fun y hyK hyδ ↦ by
    by_contra! hβy
    rcases hβy.eq_or_lt with rfl | hlt
    · exact hβnK hyK
    · exact wellFounded_lt.not_lt_min {δ ∈ K | β < δ} (show y ∈ {δ ∈ K | β < δ} from ⟨hyK, hlt⟩)
        hyδ
  by_cases hlim : Order.IsLimitElement δ
  · rcases (ops.card_le δ).lt_or_eq with hcard_lt | hcard_eq
    · have hcard_lt_β : ops.skCard δ < β := hδ_min (ops.skCard δ) (hK.2.1 δ hδK) hcard_lt
      have hzN : ops.skEnc δ β ∈ N := hN.2.2.1 δ (hKN hδK) β hβN
      have hz_lt_β : ops.skEnc δ β < β := (ops.enc_lt δ β hβδ).trans hcard_lt_β
      have hzK : ops.skEnc δ β ∈ K := hβ_min _ hzN hz_lt_β
      have hβK : β ∈ K := ops.dec_enc δ β hβδ ▸ hK.2.2.2.1 δ hδK _ hzK
      exact hβnK hβK
    · by_cases hsing : (cardIdx δ).IsSingular
      · have hcof_lt_β : ops.skCof δ < β :=
          hδ_min (ops.skCof δ) (hK.2.2.2.2.1 δ hδK) (ops.cof_lt δ hcard_eq hsing)
        have hjN : ops.skCofWit δ β ∈ N := hN.2.2.2.2.2.2 δ (hKN hδK) β hβN
        have hj_lt_β : ops.skCofWit δ β < β :=
          (ops.cofWit_lt δ β hcard_eq hsing hβδ).trans hcof_lt_β
        have hjK : ops.skCofWit δ β ∈ K := hβ_min _ hjN hj_lt_β
        have hmapK : ops.skCofMap δ (ops.skCofWit δ β) ∈ K :=
          hK.2.2.2.2.2.1 δ hδK _ hjK
        obtain ⟨hgt, hlt⟩ := ops.cofMap_gt δ β hcard_eq hsing hβδ
        exact (hδ_min _ hmapK hlt).not_gt hgt
      · have hℵ₀_lt_δ : ℵ₀ < cardIdx δ :=
          hb.trans_le (cardIdx_mono (hb_le_β.trans hβδ.le))
        have hδ_reg : IsRegIdx δ :=
          ⟨ops.card_eq_self δ hcard_eq,
            Cardinal.IsRegular.of_not_isSingular hℵ₀_lt_δ.le hsing, hℵ₀_lt_δ⟩
        obtain ⟨z, hzK, hβz, hzδ⟩ := hreg δ hδK hδ_reg (hb_le_β.trans_lt hβδ) β hβN hβδ
        exact (hδ_min z hzK hzδ).not_gt hβz
  · obtain ⟨hβp, hpδ⟩ := ops.pred_spec δ β hβδ hlim
    have hpK : ops.skPred δ ∈ K := hK.1 δ hδK
    exact (hδ_min _ hpK hpδ).not_ge hβp

/-- **Elementary Skolem-closure reduction (`[Sh:410, 2.5]`)**: if `lam > ℵ₀` has `lam.ord.cof = ℵ₀`,
every `ν < lam` satisfies `Order.cof (CountableSubsetPoset ν.ord.ToType) ≤ Order.succ ν`, and
`HasRegDomFamilyOn lam Set.univ (Order.succ lam)`, then
`Order.cof (CountableSubsetPoset lam.ord.ToType) ≤ Order.succ lam`. -/
theorem cof_countableSubsetPoset_le_succ_of_hasRegDomFamilyOn {lam : Cardinal.{u}}
    (hlam_gt : ℵ₀ < lam) (hlam_cof : lam.ord.cof = ℵ₀)
    (hrec : ∀ ν < lam,
      Order.cof (PaperLib.Order.CountableSubsetPoset ν.ord.ToType) ≤ Order.succ ν)
    (hdom : HasRegDomFamilyOn lam Set.univ (Order.succ lam)) :
    Order.cof (PaperLib.Order.CountableSubsetPoset lam.ord.ToType) ≤ Order.succ lam := by
  classical
  have hlam_sing : lam.IsSingular := ⟨hlam_gt.le, (hlam_cof.trans_lt hlam_gt).ne⟩
  have hlam_nomax : NoMaxOrder lam.ord.ToType := Cardinal.noMaxOrder hlam_gt.le
  obtain ⟨ℱ, hℱ_card, hℱ_reg, hℱ_dom⟩ := hdom
  -- Index `ℱ` by `(Order.succ lam).ord.ToType`.
  have hℱ_ne : Nonempty ℱ := by
    obtain ⟨f, hf, _⟩ := hℱ_dom ∅ id (Set.empty_subset _) Set.countable_empty
      (fun _ hx ↦ False.elim hx)
    exact ⟨⟨f, hf⟩⟩
  obtain ⟨embℱ⟩ := (Cardinal.le_def ℱ (Order.succ lam).ord.ToType).mp
    (hℱ_card.trans_eq (mk_ord_toType (Order.succ lam)).symm)
  let F : (Order.succ lam).ord.ToType → lam.ord.ToType → lam.ord.ToType :=
    fun α ↦ (Function.invFun embℱ α).val
  have hF_reg : ∀ α x, IsRegIdx x → F α x < x := fun α x hx ↦
    hℱ_reg _ (Function.invFun embℱ α).property x hx
  have hF_dom : ∀ (S : Set lam.ord.ToType) (g : lam.ord.ToType → lam.ord.ToType),
      S.Countable → (∀ x ∈ S, IsRegIdx x → g x < x) →
      ∃ α : (Order.succ lam).ord.ToType, ∃ b : lam.ord.ToType,
        ∀ x ∈ S, b ≤ x → IsRegIdx x → g x < F α x := fun S g hScnt hg ↦ by
    obtain ⟨f, hfmem, b, hb⟩ := hℱ_dom S g (Set.subset_univ S) hScnt hg
    refine ⟨embℱ ⟨f, hfmem⟩, b, fun x hxS hbx hx ↦ ?_⟩
    have hinv : Function.invFun embℱ (embℱ ⟨f, hfmem⟩) = ⟨f, hfmem⟩ :=
      Function.leftInverse_invFun embℱ.injective ⟨f, hfmem⟩
    have hFeq : F (embℱ ⟨f, hfmem⟩) = f := by dsimp only [F]; rw [hinv]
    rw [hFeq]
    exact hb x hxS hbx hx
  -- Fix a cofinal `ω`-sequence `lamSeq : ℕ → lam.ord.ToType` with `ℵ₀ < cardIdx (lamSeq k)`.
  obtain ⟨xSeq, _, hxSeq_mono, hxSeq_cof, _, _, _, _⟩ :=
    Cardinal.exists_cofinal_card_lt_nat_of_cof_ord_eq_aleph0 hlam_gt hlam_cof
  obtain ⟨x₀, _, hx₀⟩ := exists_idx_of_card_lt (hlam_sing.isSuccLimit.succ_lt hlam_gt)
  let lamSeq : ℕ → lam.ord.ToType := fun k ↦ max x₀ (xSeq k)
  have hlamSeq_gt : ∀ k, ℵ₀ < cardIdx (lamSeq k) := fun k ↦
    ((Order.lt_succ ℵ₀).trans_eq hx₀.symm).trans_le (cardIdx_mono (le_max_left x₀ (xSeq k)))
  have hlamSeq_cof : ∀ y : lam.ord.ToType, ∃ k : ℕ, y < lamSeq k := fun y ↦ by
    obtain ⟨y', hy'⟩ := exists_gt y
    obtain ⟨_, ⟨k, rfl⟩, hy'k⟩ := hxSeq_cof y'
    exact ⟨k, hy'.trans_le (hy'k.trans (le_max_right x₀ (xSeq k)))⟩
  -- For each `β < lam⁺`, decompose `Set.Iio β = ⋃ n : ℕ, D β n` with `#(D β n) < lam`.
  have hD_ex : ∀ β : (Order.succ lam).ord.ToType,
      ∃ D : ℕ → Set (Order.succ lam).ord.ToType,
        (∀ n, #(D n) < lam) ∧ Set.Iio β ⊆ ⋃ n : ℕ, D n := fun β ↦ by
    have hβ_le : #(Set.Iio β) ≤ #lam.ord.ToType := by
      rw [mk_ord_toType]
      exact Order.le_of_lt_succ
        ((Cardinal.mk_Iio_lt β (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
          (mk_ord_toType (Order.succ lam)))
    obtain ⟨embβ⟩ := (Cardinal.le_def (Set.Iio β) lam.ord.ToType).mp hβ_le
    let D : ℕ → Set (Order.succ lam).ord.ToType := fun n ↦
      {α : (Order.succ lam).ord.ToType | ∃ h : α < β, embβ ⟨α, h⟩ < lamSeq n}
    refine ⟨D, fun n ↦ ?_, fun α hαβ ↦ ?_⟩
    · have hle : #(D n) ≤ cardIdx (lamSeq n) := by
        refine Cardinal.mk_le_of_injective
          (f := fun α : D n ↦ (⟨embβ ⟨α.val, α.property.1⟩, α.property.2⟩ : Set.Iio (lamSeq n))) ?_
        intro a₁ a₂ heq
        have h' : (⟨a₁.val, a₁.property.1⟩ : Set.Iio β) = ⟨a₂.val, a₂.property.1⟩ :=
          embβ.injective (Subtype.ext_iff.mp heq)
        exact Subtype.ext (congrArg (fun z : Set.Iio β ↦ z.val) h')
      exact hle.trans_lt (cardIdx_lt (lamSeq n))
    · obtain ⟨n, hn⟩ := hlamSeq_cof (embβ ⟨α, hαβ⟩)
      exact Set.mem_iUnion.mpr ⟨n, hαβ, hn⟩
  choose D hD_lt hD_cov using hD_ex
  -- For each `β < lam⁺` and `n : ℕ`, cover countable subsets of `D β n` by `≤ lam` countable sets.
  have h𝒢_ex : ∀ (β : (Order.succ lam).ord.ToType) (n : ℕ),
      ∃ 𝒢 : Set (Set (Order.succ lam).ord.ToType),
        #𝒢 ≤ lam ∧ (∀ Z ∈ 𝒢, Z.Countable) ∧
        ∀ A : Set (Order.succ lam).ord.ToType, A.Countable → A ⊆ D β n → ∃ Z ∈ 𝒢, A ⊆ Z := by
    intro β n
    obtain ⟨𝒞, h𝒞_cof, h𝒞_card⟩ :=
      Order.exists_cof_eq (PaperLib.Order.CountableSubsetPoset (D β n))
    have hmk : #(D β n) = #(#(D β n)).ord.ToType := (mk_ord_toType _).symm
    obtain ⟨e⟩ := Cardinal.eq.mp hmk
    have h𝒞_le : #𝒞 ≤ lam := by
      rw [h𝒞_card, (PaperLib.Order.CountableSubsetPoset.tukeyEquiv_of_equiv e).cof_congr]
      exact (hrec #(D β n) (hD_lt β n)).trans (Order.succ_le_of_lt (hD_lt β n))
    refine ⟨(fun C : PaperLib.Order.CountableSubsetPoset (D β n) ↦
        Subtype.val '' (C : Set (D β n))) '' 𝒞,
      Cardinal.mk_image_le.trans h𝒞_le, ?_, ?_⟩
    · rintro _ ⟨C, _, rfl⟩
      exact C.property.image Subtype.val
    · intro A hAcnt hAD
      let A' : PaperLib.Order.CountableSubsetPoset (D β n) :=
        PaperLib.Order.CountableSubsetPoset.ofCountable (Subtype.val ⁻¹' A)
          (hAcnt.preimage Subtype.val_injective)
      obtain ⟨C, hCmem, hAC⟩ := h𝒞_cof A'
      exact ⟨Subtype.val '' (C : Set (D β n)), ⟨C, hCmem, rfl⟩,
        fun x hxA ↦ ⟨⟨x, hAD hxA⟩, hAC hxA, rfl⟩⟩
  choose 𝒢 h𝒢_card h𝒢_cnt h𝒢_cov using h𝒢_ex
  -- Build the covering family `{Q m Z}` of size `≤ lam⁺` of `< lam`-sized Skolem-closed sets.
  let ops : SkolemOps lam := mkSkolemOps lam
  let Q : ℕ → Set (Order.succ lam).ord.ToType → Set lam.ord.ToType := fun m Z ↦
    skolemClosure ops (F '' Z) (Set.Iio (lamSeq m) ∪ Set.range lamSeq)
  have hQ_lt : ∀ m Z, Z.Countable → #(Q m Z) < lam := fun m Z hZcnt ↦ by
    have hκ : ℵ₀ ≤ cardIdx (lamSeq m) := (hlamSeq_gt m).le
    have hZle : #(F '' Z) ≤ cardIdx (lamSeq m) :=
      (Cardinal.mk_image_le.trans (Cardinal.mk_le_aleph0_iff.mpr hZcnt.to_subtype)).trans hκ
    have hS₀ : #(Set.Iio (lamSeq m) ∪ Set.range lamSeq : Set lam.ord.ToType) ≤
        cardIdx (lamSeq m) := by
      have hrng : #(Set.range lamSeq) ≤ ℵ₀ := by
        simpa only [mk_nat, Cardinal.lift_aleph0, Cardinal.lift_id'] using
          (Cardinal.mk_range_le_lift (f := lamSeq))
      exact (Cardinal.mk_union_le _ _).trans
        ((add_le_add le_rfl (hrng.trans hκ)).trans_eq (Cardinal.add_eq_self hκ))
    exact (card_skolemClosure_le ops hκ hZle hS₀).trans_lt (cardIdx_lt (lamSeq m))
  let Idx : Type u :=
    Σ p : ULift.{u} ℕ × (Order.succ lam).ord.ToType × ULift.{u} ℕ, 𝒢 p.2.1 p.2.2.down
  let 𝔔 : Set (Set lam.ord.ToType) := Set.range (fun i : Idx ↦ Q i.1.1.down i.2.val)
  have h𝔔_card : #𝔔 ≤ Order.succ lam := by
    have h1 : #(ULift.{u} ℕ × (Order.succ lam).ord.ToType × ULift.{u} ℕ) ≤ Order.succ lam := by
      simp only [Cardinal.mk_prod, Cardinal.mk_uLift, mk_nat, Cardinal.lift_aleph0,
        mk_ord_toType, Cardinal.lift_id]
      have hinf : ℵ₀ ≤ Order.succ lam := (hlam_gt.trans (Order.lt_succ lam)).le
      rw [Cardinal.mul_eq_left hinf hinf Cardinal.aleph0_ne_zero,
        Cardinal.mul_eq_right hinf hinf Cardinal.aleph0_ne_zero]
    have h2 : #Idx ≤ Order.succ lam := by
      calc #Idx = Cardinal.sum (fun p : ULift.{u} ℕ × (Order.succ lam).ord.ToType × ULift.{u} ℕ ↦
              #(𝒢 p.2.1 p.2.2.down)) := Cardinal.mk_sigma _
        _ ≤ #(ULift.{u} ℕ × (Order.succ lam).ord.ToType × ULift.{u} ℕ) *
            ⨆ p : ULift.{u} ℕ × (Order.succ lam).ord.ToType × ULift.{u} ℕ,
              #(𝒢 p.2.1 p.2.2.down) := Cardinal.sum_le_mk_mul_iSup _
        _ ≤ Order.succ lam * lam := mul_le_mul' h1 (ciSup_le' fun p ↦ h𝒢_card p.2.1 p.2.2.down)
        _ = Order.succ lam := Cardinal.mul_eq_left (hlam_gt.trans (Order.lt_succ lam)).le
            (Order.le_succ lam) (Cardinal.aleph0_pos.trans hlam_gt).ne'
    exact Cardinal.mk_range_le.trans h2
  -- Show `𝔔` covers every countable subset `A ⊆ lam.ord.ToType`.
  have hcov : HasCoveringFamily lam (Order.succ lam) ℵ₀ := by
    refine ⟨𝔔, h𝔔_card, ?_, ?_⟩
    · rintro _ ⟨⟨⟨m, β, n⟩, ⟨Z, hZmem⟩⟩, rfl⟩
      exact hQ_lt m.down Z (h𝒢_cnt β n.down Z hZmem)
    · intro A hA_card
      have hA_cnt : A.Countable := Cardinal.mk_le_aleph0_iff.mp hA_card
      -- For countable `N`, find `α` and `m` dominating `sup (N ∩ Iio δ)` above `lamSeq m`.
      have hdom_N : ∀ N : Set lam.ord.ToType, N.Countable →
          ∃ (α : (Order.succ lam).ord.ToType) (m : ℕ),
            ∀ δ ∈ N, lamSeq m ≤ δ → IsRegIdx δ → ∀ y ∈ N, y < δ → y < F α δ := fun N hNcnt ↦ by
        let g : lam.ord.ToType → lam.ord.ToType := fun δ ↦ regBoundOn δ N
        have hg : ∀ δ ∈ N, IsRegIdx δ → g δ < δ := fun δ _ hδ ↦
          regBoundOn_lt hδ ((Cardinal.mk_le_aleph0_iff.mpr hNcnt.to_subtype).trans_lt hδ.2.2)
        obtain ⟨α, b, hb⟩ := hF_dom N g hNcnt hg
        obtain ⟨m, hm⟩ := hlamSeq_cof b
        refine ⟨α, m, fun δ hδN hmδ hδ y hyN hyδ ↦ ?_⟩
        have h1 : y < g δ :=
          lt_regBoundOn hδ
            ((Cardinal.mk_le_aleph0_iff.mpr hNcnt.to_subtype).trans_lt hδ.2.2) hyN hyδ
        exact h1.trans (hb δ hδN (hm.le.trans hmδ) hδ)
      -- Build an increasing `ω₁`-chain `N` of countable Skolem-closed sets.
      let nextN : Set lam.ord.ToType → Set lam.ord.ToType := fun N ↦
        if hN : N.Countable then
          let α := Classical.choose (hdom_N N hN)
          skolemClosure ops ∅ (N ∪ F α '' N)
        else N
      let stepN : ∀ ζ : (ℵ₁ : Cardinal.{u}).ord.ToType,
          (∀ ξ < ζ, Set lam.ord.ToType) → Set lam.ord.ToType := fun ζ ih ↦
        if hne : (Set.Iio ζ).Nonempty then
          skolemClosure ops ∅ (⋃ ξ : Set.Iio ζ, nextN (ih ξ.val ξ.property))
        else skolemClosure ops ∅ (A ∪ Set.range lamSeq)
      let N : (ℵ₁ : Cardinal.{u}).ord.ToType → Set lam.ord.ToType :=
        WellFounded.fix wellFounded_lt stepN
      have hN_eq : ∀ ζ, N ζ = stepN ζ (fun ξ _ ↦ N ξ) := fun ζ ↦
        WellFounded.fix_eq wellFounded_lt stepN ζ
      have hnextN_cnt : ∀ S : Set lam.ord.ToType, S.Countable → (nextN S).Countable :=
        fun S hScnt ↦ by
          dsimp only [nextN]
          simp only [hScnt, ↓reduceDIte]
          have hU : (S ∪ F (Classical.choose (hdom_N S hScnt)) '' S).Countable :=
            hScnt.union (hScnt.image _)
          exact Cardinal.mk_le_aleph0_iff.mp (card_skolemClosure_le ops le_rfl
            (by rw [Cardinal.mk_eq_zero]; exact zero_le)
            (Cardinal.mk_le_aleph0_iff.mpr hU.to_subtype))
      have hN_cnt : ∀ ζ, (N ζ).Countable := fun ζ ↦
        WellFounded.induction (C := fun ζ ↦ (N ζ).Countable) wellFounded_lt ζ fun ζ ih ↦ by
          rw [hN_eq ζ]
          dsimp only [stepN]
          split_ifs with hne
          · have hIio_cnt : (Set.Iio ζ).Countable := by
              have hlt : #(Set.Iio ζ) < Order.succ (ℵ₀ : Cardinal.{u}) := by
                rw [Cardinal.succ_aleph0]
                exact (Cardinal.mk_Iio_lt ζ (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
                  (mk_ord_toType ℵ₁)
              exact Cardinal.mk_le_aleph0_iff.mp (Order.le_of_lt_succ hlt)
            have : Countable (Set.Iio ζ) := hIio_cnt.to_subtype
            have hU : (⋃ ξ : Set.Iio ζ, nextN (N ξ.val)).Countable :=
              Set.countable_iUnion fun ξ ↦ hnextN_cnt (N ξ.val) (ih ξ.val ξ.property)
            exact Cardinal.mk_le_aleph0_iff.mp (card_skolemClosure_le ops le_rfl
              (by rw [Cardinal.mk_eq_zero]; exact zero_le)
              (Cardinal.mk_le_aleph0_iff.mpr hU.to_subtype))
          · have hU : (A ∪ Set.range lamSeq).Countable := hA_cnt.union (Set.countable_range lamSeq)
            exact Cardinal.mk_le_aleph0_iff.mp (card_skolemClosure_le ops le_rfl
              (by rw [Cardinal.mk_eq_zero]; exact zero_le)
              (Cardinal.mk_le_aleph0_iff.mpr hU.to_subtype))
      have hN_cl : ∀ ζ, IsSkolemClosed ops (N ζ) := fun ζ ↦ by
        rw [hN_eq ζ]
        dsimp only [stepN]
        split_ifs <;> exact isSkolemClosed_skolemClosure ops ∅ _
      have hN_next_sub : ∀ ⦃ξ ζ : (ℵ₁ : Cardinal.{u}).ord.ToType⦄, ξ < ζ →
          nextN (N ξ) ⊆ N ζ := by
        intro ξ ζ hξζ
        rw [hN_eq ζ]
        dsimp only [stepN]
        have hne : (Set.Iio ζ).Nonempty := ⟨ξ, hξζ⟩
        simp only [hne, ↓reduceDIte]
        exact (Set.subset_iUnion (fun k : Set.Iio ζ ↦ nextN (N k.val)) ⟨ξ, hξζ⟩).trans
          (subset_skolemClosure ops ∅ _)
      have hN_mono : Monotone N := fun ξ ζ hξζ ↦ by
        rcases hξζ.eq_or_lt with rfl | hlt
        · exact Set.Subset.rfl
        · have hsub : N ξ ⊆ nextN (N ξ) := by
            dsimp only [nextN]
            simp only [hN_cnt ξ, ↓reduceDIte]
            exact Set.subset_union_left.trans (subset_skolemClosure ops ∅ _)
          exact hsub.trans (hN_next_sub hlt)
      have hN_base : ∀ ζ, A ∪ Set.range lamSeq ⊆ N ζ := fun ζ ↦ by
        obtain ⟨ζ₀, _, hζ₀_min⟩ := wellFounded_lt.has_min Set.univ ⟨ζ, Set.mem_univ ζ⟩
        have hζ₀_empty : ¬ (Set.Iio ζ₀).Nonempty :=
          fun ⟨k, hk⟩ ↦ hζ₀_min k (Set.mem_univ k) hk
        have h0 : A ∪ Set.range lamSeq ⊆ N ζ₀ := by
          rw [hN_eq ζ₀]
          dsimp only [stepN]
          simp only [hζ₀_empty, ↓reduceDIte]
          exact subset_skolemClosure ops ∅ _
        exact h0.trans (hN_mono (le_of_not_gt (hζ₀_min ζ (Set.mem_univ ζ))))
      -- Extract `α ζ` and `m ζ` at each stage `ζ < ω₁`.
      let αSeq : (ℵ₁ : Cardinal.{u}).ord.ToType → (Order.succ lam).ord.ToType :=
        fun ζ ↦ Classical.choose (hdom_N (N ζ) (hN_cnt ζ))
      let mSeq : (ℵ₁ : Cardinal.{u}).ord.ToType → ℕ :=
        fun ζ ↦ Classical.choose (Classical.choose_spec (hdom_N (N ζ) (hN_cnt ζ)))
      have hαm_spec : ∀ ζ δ, δ ∈ N ζ → lamSeq (mSeq ζ) ≤ δ → IsRegIdx δ →
          ∀ y ∈ N ζ, y < δ → y < F (αSeq ζ) δ := fun ζ ↦
        Classical.choose_spec (Classical.choose_spec (hdom_N (N ζ) (hN_cnt ζ)))
      have hF_in_next : ∀ ⦃ξ ζ : (ℵ₁ : Cardinal.{u}).ord.ToType⦄, ξ < ζ →
          ∀ δ ∈ N ξ, F (αSeq ξ) δ ∈ N ζ := fun ξ ζ hξζ δ hδ ↦ by
        apply hN_next_sub hξζ
        dsimp only [nextN]
        simp only [hN_cnt ξ, ↓reduceDIte]
        exact subset_skolemClosure ops ∅ _ (Or.inr ⟨δ, hδ, rfl⟩)
      -- Pigeonhole on `mSeq : ω₁ → ℕ`: find `m` with `{ζ | mSeq ζ = m}` cofinal in `ω₁`.
      have hm_ex : ∃ m : ℕ, IsCofinal {ζ : (ℵ₁ : Cardinal.{u}).ord.ToType | mSeq ζ = m} := by
        by_contra! hall
        have hbd : ∀ m : ℕ, ∃ b : (ℵ₁ : Cardinal.{u}).ord.ToType, ∀ ζ, mSeq ζ = m → ζ < b :=
          fun m ↦ by
            obtain ⟨b, hb⟩ := not_forall.mp (hall m)
            exact ⟨b, fun ζ hζ ↦ lt_of_not_ge fun hle ↦ hb ⟨ζ, hζ, hle⟩⟩
        choose b hb using hbd
        obtain ⟨ζ, hζ⟩ := exists_gt_of_card_range_lt Cardinal.isRegular_aleph_one (f := b) (by
          refine lt_of_le_of_lt ?_ Cardinal.aleph0_lt_aleph_one
          simpa only [mk_nat, Cardinal.lift_aleph0, Cardinal.lift_id'] using
            Cardinal.mk_range_le_lift (f := b))
        exact (hζ (mSeq ζ)).not_ge (hb (mSeq ζ) ζ rfl).le
      obtain ⟨m, hm_cof⟩ := hm_ex
      -- Bound `{αSeq ζ | ζ : ω₁}` below some `β < lam⁺`.
      obtain ⟨β, hβ⟩ := exists_gt_of_card_range_lt (Cardinal.isRegular_succ hlam_gt.le) (f := αSeq)
        ((Cardinal.mk_range_le.trans_eq (mk_ord_toType ℵ₁)).trans_lt
          ((Cardinal.aleph_one_le_iff.mpr hlam_gt).trans_lt (Order.lt_succ lam)))
      -- Pigeonhole on `n : ℕ` where `αSeq ζ ∈ D β n`.
      have hn_ex : ∃ n : ℕ,
          IsCofinal {ζ : (ℵ₁ : Cardinal.{u}).ord.ToType | mSeq ζ = m ∧ αSeq ζ ∈ D β n} := by
        by_contra! hall
        have hbd : ∀ n : ℕ, ∃ b : (ℵ₁ : Cardinal.{u}).ord.ToType,
            ∀ ζ, mSeq ζ = m → αSeq ζ ∈ D β n → ζ < b := fun n ↦ by
          obtain ⟨b, hb⟩ := not_forall.mp (hall n)
          exact ⟨b, fun ζ h1 h2 ↦ lt_of_not_ge fun hle ↦ hb ⟨ζ, ⟨h1, h2⟩, hle⟩⟩
        choose b hb using hbd
        obtain ⟨u, hu⟩ := exists_gt_of_card_range_lt Cardinal.isRegular_aleph_one (f := b) (by
          refine lt_of_le_of_lt ?_ Cardinal.aleph0_lt_aleph_one
          simpa only [mk_nat, Cardinal.lift_aleph0, Cardinal.lift_id'] using
            Cardinal.mk_range_le_lift (f := b))
        obtain ⟨ζ, hζm, huζ⟩ := hm_cof u
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hD_cov β (hβ ζ))
        exact (hu n).not_ge (huζ.trans (hb n ζ hζm hn).le)
      obtain ⟨n, hn_cof⟩ := hn_ex
      -- Pick a strictly increasing `ω`-sequence `ζ : ℕ → ω₁` inside `W'`.
      have hnomax₁ : NoMaxOrder (ℵ₁ : Cardinal.{u}).ord.ToType :=
        Cardinal.noMaxOrder Cardinal.isRegular_aleph_one.aleph0_le
      have hne₁ : Nonempty (ℵ₁ : Cardinal.{u}).ord.ToType :=
        nonempty_toType Cardinal.isRegular_aleph_one.pos
      have hnext_ζ : ∀ u : (ℵ₁ : Cardinal.{u}).ord.ToType,
          ∃ v : (ℵ₁ : Cardinal.{u}).ord.ToType, u < v ∧ mSeq v = m ∧ αSeq v ∈ D β n := fun u ↦ by
        obtain ⟨u', hu'⟩ := exists_gt u
        obtain ⟨v, ⟨hvm, hvD⟩, hu'v⟩ := hn_cof u'
        exact ⟨v, hu'.trans_le hu'v, hvm, hvD⟩
      let ζSeq : ℕ → (ℵ₁ : Cardinal.{u}).ord.ToType :=
        Nat.rec (Classical.choose (hnext_ζ (Classical.arbitrary _)))
          fun _ prev ↦ Classical.choose (hnext_ζ prev)
      have hζSeq_lt : ∀ k, ζSeq k < ζSeq (k + 1) := fun k ↦
        (Classical.choose_spec (hnext_ζ (ζSeq k))).1
      have hζSeq_spec : ∀ k, mSeq (ζSeq k) = m ∧ αSeq (ζSeq k) ∈ D β n := fun k ↦ by
        cases k with
        | zero => exact (Classical.choose_spec (hnext_ζ (Classical.arbitrary _))).2
        | succ k => exact (Classical.choose_spec (hnext_ζ (ζSeq k))).2
      -- Cover `{αSeq (ζSeq k) | k : ℕ}` by some `Z ∈ 𝒢 β n`.
      let A_α : Set (Order.succ lam).ord.ToType := Set.range (fun k : ℕ ↦ αSeq (ζSeq k))
      obtain ⟨Z, hZmem, hAZ⟩ := h𝒢_cov β n A_α (Set.countable_range _)
        (by rintro _ ⟨k, rfl⟩; exact (hζSeq_spec k).2)
      -- Apply the Key Skolem Lemma to `N_* = ⋃ k, N (ζSeq k)` and `K = Q m Z ∩ N_*`.
      let Nstar : Set lam.ord.ToType := ⋃ k : ℕ, N (ζSeq k)
      have hNstar_cl : IsSkolemClosed ops Nstar :=
        isSkolemClosed_iUnion_monotone (hN_mono.comp (strictMono_nat_of_lt_succ hζSeq_lt).monotone)
          (fun k ↦ hN_cl (ζSeq k))
      have hQ_cl : IsSkolemClosed ops (Q m Z) := isSkolemClosed_skolemClosure ops _ _
      have hK_cl : IsSkolemClosed ops (Q m Z ∩ Nstar) := isSkolemClosed_inter hQ_cl hNstar_cl
      have hNstar_sub : Nstar ⊆ Q m Z ∩ Nstar := by
        refine subset_of_isSkolemClosed_of_reg_unbounded ops Set.inter_subset_right hK_cl hNstar_cl
          (hlamSeq_gt m) ?_ ?_ ?_
        · intro x ⟨hxN, hxIio⟩
          exact ⟨subset_skolemClosure ops _ _ (Or.inl hxIio), hxN⟩
        · intro y
          obtain ⟨k, hk⟩ := hlamSeq_cof y
          refine ⟨lamSeq k, ⟨subset_skolemClosure ops _ _ (Or.inr ⟨k, rfl⟩),
            Set.mem_iUnion.mpr ⟨0, hN_base (ζSeq 0) (Or.inr ⟨k, rfl⟩)⟩⟩, hk⟩
        · intro δ ⟨hδQ, hδN⟩ hδ_reg hmδ y hyN hyδ
          obtain ⟨k₁, hδk₁⟩ := Set.mem_iUnion.mp hδN
          obtain ⟨k₂, hyk₂⟩ := Set.mem_iUnion.mp hyN
          let k := max k₁ k₂
          have hmono_k : Monotone (fun r : ℕ ↦ N (ζSeq r)) :=
            hN_mono.comp (strictMono_nat_of_lt_succ hζSeq_lt).monotone
          have hδk : δ ∈ N (ζSeq k) := hmono_k (le_max_left k₁ k₂) hδk₁
          have hyk : y ∈ N (ζSeq k) := hmono_k (le_max_right k₁ k₂) hyk₂
          have hm_eq : mSeq (ζSeq k) = m := (hζSeq_spec k).1
          have h1 : y < F (αSeq (ζSeq k)) δ :=
            hαm_spec (ζSeq k) δ hδk (hm_eq.symm ▸ hmδ.le) hδ_reg y hyk hyδ
          have h2 : F (αSeq (ζSeq k)) δ < δ := hF_reg (αSeq (ζSeq k)) δ hδ_reg
          have hmemQ : F (αSeq (ζSeq k)) δ ∈ Q m Z :=
            apply_mem_skolemClosure ops (F '' Z) _ ⟨αSeq (ζSeq k), hAZ ⟨k, rfl⟩, rfl⟩ hδQ
          have hmemN : F (αSeq (ζSeq k)) δ ∈ Nstar :=
            Set.mem_iUnion.mpr ⟨k + 1, hF_in_next (hζSeq_lt k) δ hδk⟩
          exact ⟨F (αSeq (ζSeq k)) δ, ⟨hmemQ, hmemN⟩, h1, h2⟩
      refine ⟨Q m Z, ⟨⟨(ULift.up m, β, ULift.up n), ⟨Z, hZmem⟩⟩, rfl⟩, ?_⟩
      intro x hxA
      have hxNstar : x ∈ Nstar := Set.mem_iUnion.mpr ⟨0, hN_base (ζSeq 0) (Or.inl hxA)⟩
      exact (hNstar_sub hxNstar).1
  exact cof_countableSubsetPoset_le_of_hasCoveringFamily (Order.le_succ lam) hlam_gt.le hcov hrec

end SkolemReduction

/-! ### Section 2: Shelah Ch. IX, Claim 1.7 -/

section Claim17

private lemma exists_embed_toType {μ lam : Cardinal.{u}} (hμ : μ < lam) :
    ∃ (xμ : lam.ord.ToType) (emb : μ.ord.ToType → lam.ord.ToType),
      Ordinal.typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop) xμ = μ.ord ∧
      cardIdx xμ = μ ∧
      StrictMono emb ∧
      (∀ y, Ordinal.typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop) (emb y) =
        Ordinal.typein (· < · : μ.ord.ToType → μ.ord.ToType → Prop) y) ∧
      (∀ y, emb y < xμ) ∧
      (∀ x < xμ, ∃ y, emb y = x) ∧
      (∀ y, cardIdx (emb y) = cardIdx y) ∧
      (∀ y, IsRegIdx (emb y) ↔ IsRegIdx y) := by
  obtain ⟨xμ, hxμ_ord, hxμ_card⟩ := exists_idx_of_card_lt hμ
  have hemb_ex : ∀ y : μ.ord.ToType, ∃ x : lam.ord.ToType,
      Ordinal.typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop) x =
        Ordinal.typein (· < · : μ.ord.ToType → μ.ord.ToType → Prop) y := fun y ↦ by
    refine Ordinal.typein_surj (· < · : lam.ord.ToType → lam.ord.ToType → Prop) ?_
    rw [Ordinal.type_toType]
    exact ((Ordinal.typein_lt_type (· < · : μ.ord.ToType → μ.ord.ToType → Prop) y).trans_eq
      (Ordinal.type_toType μ.ord)).trans (Cardinal.ord_lt_ord.mpr hμ)
  choose emb hemb using hemb_ex
  have hemb_mono : StrictMono emb := fun y₁ y₂ hlt ↦ by
    rw [← Ordinal.typein_lt_typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop),
      hemb y₁, hemb y₂]
    exact (Ordinal.typein_lt_typein (· < · : μ.ord.ToType → μ.ord.ToType → Prop)).mpr hlt
  have hemb_lt : ∀ y, emb y < xμ := fun y ↦ by
    rw [← Ordinal.typein_lt_typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop),
      hemb y, hxμ_ord]
    exact (Ordinal.typein_lt_type (· < · : μ.ord.ToType → μ.ord.ToType → Prop) y).trans_eq
      (Ordinal.type_toType μ.ord)
  have hemb_surj : ∀ x < xμ, ∃ y, emb y = x := fun x hx ↦ by
    have hlt : Ordinal.typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop) x <
        Ordinal.type (· < · : μ.ord.ToType → μ.ord.ToType → Prop) := by
      rw [Ordinal.type_toType, ← hxμ_ord]
      exact (Ordinal.typein_lt_typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop)).mpr hx
    obtain ⟨y, hy⟩ := Ordinal.typein_surj (· < · : μ.ord.ToType → μ.ord.ToType → Prop) hlt
    refine ⟨y, ?_⟩
    exact (Ordinal.typein_inj (· < · : lam.ord.ToType → lam.ord.ToType → Prop)).mp
      ((hemb y).trans hy)
  have hemb_card : ∀ y, cardIdx (emb y) = cardIdx y := fun y ↦ by
    have h1 : (Ordinal.typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop) (emb y)).card =
        cardIdx (emb y) := by rw [Ordinal.card_typein]; rfl
    have h2 : (Ordinal.typein (· < · : μ.ord.ToType → μ.ord.ToType → Prop) y).card =
        cardIdx y := by rw [Ordinal.card_typein]; rfl
    rw [← h1, hemb y, h2]
  have hemb_reg : ∀ y, IsRegIdx (emb y) ↔ IsRegIdx y := fun y ↦ by
    simp only [IsRegIdx, hemb_card y, hemb y]
  exact ⟨xμ, emb, hxμ_ord, hxμ_card, hemb_mono, hemb, hemb_lt, hemb_surj, hemb_card, hemb_reg⟩

private lemma exists_cofinal_aleph_one_above {η : Cardinal.{u}}
    (hη_gt : ℵ₁ < η) (hη_cof : η.ord.cof = ℵ₁) :
    ∃ c : (ℵ₁ : Cardinal.{u}).ord.ToType → η.ord.ToType,
      Monotone c ∧ IsCofinal (Set.range c) ∧ ∀ j, ℵ₁ < cardIdx (c j) := by
  classical
  have hη_sing : η.IsSingular :=
    ⟨(Cardinal.aleph0_lt_aleph_one.trans hη_gt).le, (hη_cof.trans_lt hη_gt).ne⟩
  obtain ⟨S, hScof, hScard⟩ := Order.exists_cof_eq η.ord.ToType
  have hSmk : #S = #(ℵ₁ : Cardinal.{u}).ord.ToType := by
    rw [hScard, Ordinal.cof_toType, hη_cof, mk_ord_toType]
  obtain ⟨eS⟩ := Cardinal.eq.mp hSmk.symm
  obtain ⟨x₀, _, hx₀⟩ := exists_idx_of_card_lt (hη_sing.isSuccLimit.succ_lt hη_gt)
  have hbdd : ∀ j : (ℵ₁ : Cardinal.{u}).ord.ToType, ∀ g : Set.Iio j → η.ord.ToType,
      ∃ u : η.ord.ToType, x₀ ≤ u ∧ (eS j).val ≤ u ∧ ∀ k : Set.Iio j, g k ≤ u := fun j g ↦ by
    have hcard : #(Set.range g) < η.ord.cof := by
      rw [hη_cof]
      exact Cardinal.mk_range_le.trans_lt
        ((Cardinal.mk_Iio_lt j (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
          (mk_ord_toType ℵ₁))
    have hnc : ¬ IsCofinal (Set.range g) := fun hc ↦ by
      have hle := Order.cof_le hc
      rw [Ordinal.cof_toType] at hle
      exact hle.not_gt hcard
    rw [IsCofinal, not_forall] at hnc
    obtain ⟨v, hv⟩ := hnc
    refine ⟨max (max x₀ (eS j).val) v, (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), fun k ↦ ?_⟩
    exact (le_of_not_gt fun hvk ↦ hv ⟨g k, Set.mem_range_self k, hvk.le⟩).trans (le_max_right _ _)
  let stepC : ∀ j : (ℵ₁ : Cardinal.{u}).ord.ToType,
      (∀ k < j, η.ord.ToType) → η.ord.ToType := fun j ih ↦
    Classical.choose (hbdd j fun k : Set.Iio j ↦ ih k.val k.property)
  let c : (ℵ₁ : Cardinal.{u}).ord.ToType → η.ord.ToType := WellFounded.fix wellFounded_lt stepC
  have hc_spec : ∀ j, x₀ ≤ c j ∧ (eS j).val ≤ c j ∧ ∀ k < j, c k ≤ c j := fun j ↦ by
    have hfix : c j = stepC j (fun k _ ↦ c k) := WellFounded.fix_eq wellFounded_lt stepC j
    rw [hfix]
    have hs := Classical.choose_spec (hbdd j fun k : Set.Iio j ↦ c k.val)
    exact ⟨hs.1, hs.2.1, fun k hkj ↦ hs.2.2 ⟨k, hkj⟩⟩
  refine ⟨c, fun i j hij ↦ hij.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) (fun h ↦ (hc_spec j).2.2 i h),
    fun y ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨s, hs, hys⟩ := hScof y
    refine ⟨c (eS.symm ⟨s, hs⟩), Set.mem_range_self _, hys.trans ?_⟩
    have hle := (hc_spec (eS.symm ⟨s, hs⟩)).2.1
    simpa only [Equiv.apply_symm_apply] using hle
  · exact ((Order.lt_succ ℵ₁).trans_eq hx₀.symm).trans_le (cardIdx_mono (hc_spec j).1)

/-- **Shelah, *Cardinal Arithmetic*, Chapter IX, Claim 1.7**: under
`Cardinal.ShelahStrongHypothesis` and the inductive countable-covering hypothesis below `lam`,
for every countable family `L` of singular cardinals `< lam` of cofinality `ℵ₁`, there exist lower
bounds `β i < L i` such that countable regressive functions on
`⋃ i, {x | β i ≤ cardIdx x ∧ cardIdx x < L i}` are dominated modulo `J^{bd}_lam` by a family of
size `≤ Order.succ lam`. -/
theorem hasRegDomFamilyOn_tail_union_of_cof_aleph_one
    (hssh : Cardinal.ShelahStrongHypothesis.{u}) {lam : Cardinal.{u}}
    (hlam_gt : ℵ₁ < lam)
    (hrec : ∀ ν < lam,
      Order.cof (PaperLib.Order.CountableSubsetPoset ν.ord.ToType) ≤ Order.succ ν)
    {ι : Type u} (hι : #ι ≤ ℵ₀) {L : ι → Cardinal.{u}}
    (hL : ∀ i, ℵ₁ < L i ∧ L i < lam ∧ (L i).ord.cof = ℵ₁) :
    ∃ β : ι → Cardinal.{u}, (∀ i, β i < L i) ∧
      HasRegDomFamilyOn lam
        (⋃ i : ι, {x : lam.ord.ToType | β i ≤ cardIdx x ∧ cardIdx x < L i})
        (Order.succ lam) := by
  classical
  by_cases hιne : Nonempty ι
  · -- For each `i`, get the `cf = ℵ₁` scale `F i`, embedding `emb i`, and cofinal `c i`.
    have hscale : ∀ i : ι,
        ∃ F : (Order.succ (L i)).ord.ToType → (L i).ord.ToType → (L i).ord.ToType,
          (∀ α y, IsRegIdx y → F α y < y) ∧
          (∀ ⦃α γ : (Order.succ (L i)).ord.ToType⦄, α < γ →
            ∃ b : (L i).ord.ToType, ∀ y, b ≤ y → IsRegIdx y → F α y < F γ y) ∧
          ∀ (S : Set (L i).ord.ToType) (g : (L i).ord.ToType → (L i).ord.ToType),
            #S ≤ ℵ₁ → (∀ y ∈ S, IsRegIdx y → g y < y) →
            ∃ α : (Order.succ (L i)).ord.ToType, ∃ b : (L i).ord.ToType,
              ∀ y ∈ S, b ≤ y → IsRegIdx y → g y < F α y := fun i ↦
      exists_regDomScale_of_cof_aleph_one_of_ssh hssh (hL i).1 (hL i).2.2
        (fun ν hν ↦ hrec ν (hν.trans (hL i).2.1))
    choose F hF_reg hF_inc hF_dom using hscale
    choose xL emb hxL_ord hxL_card hemb_mono hemb_ord hemb_lt hemb_surj hemb_card hemb_reg using
      fun i : ι ↦ exists_embed_toType (hL i).2.1
    choose c hc_mono hc_cof hc_gt using
      fun i : ι ↦ exists_cofinal_aleph_one_above (hL i).1 (hL i).2.2
    -- Pointwise cofinal family `P ⊆ ∏ i, (L i)⁺` of size `≤ lam⁺` via Piece 1.
    let a : ι → Cardinal.{u} := fun i ↦ Order.succ (L i)
    have ha : ∀ i, (a i).IsRegular ∧ ℵ₀ < a i ∧ a i ≤ lam := fun i ↦
      ⟨Cardinal.isRegular_succ (Cardinal.aleph0_lt_aleph_one.trans (hL i).1).le,
        (Cardinal.aleph0_lt_aleph_one.trans (hL i).1).trans (Order.lt_succ _),
        Order.succ_le_of_lt (hL i).2.1⟩
    obtain ⟨P, hP_cof, hP_card⟩ := Order.exists_cof_eq (∀ i, (a i).ord.ToType)
    have hP_le : #P ≤ Order.succ lam :=
      hP_card.trans_le (cof_pi_le_succ_of_ssh_of_countable hssh hι ha)
    -- Push `F i γ` to `lam.ord.ToType` and combine along `p ∈ P` into `G p`.
    let Flam : ∀ i : ι, (a i).ord.ToType → lam.ord.ToType → lam.ord.ToType := fun i γ x ↦
      if hx : x < xL i then emb i (F i γ (Classical.choose (hemb_surj i x hx))) else x
    have hFlam_eq : ∀ i γ y, Flam i γ (emb i y) = emb i (F i γ y) := fun i γ y ↦ by
      dsimp only [Flam]
      simp only [hemb_lt i y, ↓reduceDIte]
      have hy : Classical.choose (hemb_surj i (emb i y) (hemb_lt i y)) = y :=
        (hemb_mono i).injective (Classical.choose_spec (hemb_surj i (emb i y) (hemb_lt i y)))
      rw [hy]
    have hFlam_lt : ∀ i γ x, x < xL i → IsRegIdx x → Flam i γ x < x := fun i γ x hx hreg ↦ by
      obtain ⟨y, rfl⟩ := hemb_surj i x hx
      rw [hFlam_eq]
      exact hemb_mono i (hF_reg i γ y ((hemb_reg i y).mp hreg))
    let G : P → lam.ord.ToType → lam.ord.ToType := fun p x ↦
      regBoundOn x (Set.range (fun i : {i : ι | x < xL i} ↦ Flam i.val (p.val i.val) x))
    have hG_reg : ∀ p x, IsRegIdx x → G p x < x := fun p x hx ↦
      regBoundOn_lt hx ((Cardinal.mk_range_le.trans
        ((Cardinal.mk_set_le _).trans hι)).trans_lt hx.2.2)
    have hG_gt : ∀ p i x, x < xL i → IsRegIdx x → Flam i (p.val i) x < G p x :=
      fun p i x hx hreg ↦
        lt_regBoundOn hreg
          ((Cardinal.mk_range_le.trans ((Cardinal.mk_set_le _).trans hι)).trans_lt hreg.2.2)
          ⟨⟨i, hx⟩, rfl⟩ (hFlam_lt i (p.val i) x hx hreg)
    let A : (ℵ₁ : Cardinal.{u}).ord.ToType → Set lam.ord.ToType := fun j ↦
      ⋃ i : ι, {x : lam.ord.ToType | emb i (c i j) ≤ x ∧ x < xL i}
    -- Claim: some `j < ω₁` works for all countable regressive functions on `A j`.
    have hj_ex : ∃ j : (ℵ₁ : Cardinal.{u}).ord.ToType,
        ∀ (S : Set lam.ord.ToType) (g : lam.ord.ToType → lam.ord.ToType),
          S ⊆ A j → S.Countable → (∀ x ∈ S, IsRegIdx x → g x < x) →
          ∃ p : P, ∀ x ∈ S, IsRegIdx x → g x < G p x := by
      by_contra! hbad
      choose S g hSA hScnt hg hnotdom using hbad
      let Sstar : Set lam.ord.ToType := ⋃ j : (ℵ₁ : Cardinal.{u}).ord.ToType, S j
      have hSstar_card : #Sstar ≤ ℵ₁ := by
        calc #Sstar ≤ Cardinal.sum (fun j : (ℵ₁ : Cardinal.{u}).ord.ToType ↦ #(S j)) :=
              Cardinal.mk_iUnion_le_sum_mk
          _ ≤ #(ℵ₁ : Cardinal.{u}).ord.ToType * ⨆ j, #(S j) := Cardinal.sum_le_mk_mul_iSup _
          _ ≤ ℵ₁ * ℵ₀ := mul_le_mul' (mk_ord_toType ℵ₁).le
              (ciSup_le' fun j ↦ Cardinal.mk_le_aleph0_iff.mpr (hScnt j).to_subtype)
          _ = ℵ₁ := Cardinal.mul_eq_left Cardinal.isRegular_aleph_one.aleph0_le
              Cardinal.aleph0_lt_aleph_one.le Cardinal.aleph0_ne_zero
      have hSstar_gt : ∀ x ∈ Sstar, ℵ₁ < cardIdx x := fun x hx ↦ by
        obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
        obtain ⟨i, hci, _⟩ := Set.mem_iUnion.mp (hSA j hxj)
        exact (hc_gt i j).trans_le ((hemb_card i (c i j)).symm.trans_le (cardIdx_mono hci))
      let gstar : lam.ord.ToType → lam.ord.ToType := fun x ↦
        regBoundOn x (Set.range (fun j : {j :
            (ℵ₁ : Cardinal.{u}).ord.ToType | x ∈ S j} ↦ g j.val x))
      have hgstar_lt : ∀ x ∈ Sstar, IsRegIdx x → gstar x < x := fun x hx hreg ↦
        regBoundOn_lt hreg ((Cardinal.mk_range_le.trans
          ((Cardinal.mk_set_le _).trans_eq (mk_ord_toType ℵ₁))).trans_lt (hSstar_gt x hx))
      have hgstar_gt : ∀ j x, x ∈ S j → IsRegIdx x → g j x < gstar x := fun j x hxj hreg ↦
        lt_regBoundOn hreg ((Cardinal.mk_range_le.trans
          ((Cardinal.mk_set_le _).trans_eq (mk_ord_toType ℵ₁))).trans_lt
            (hSstar_gt x (Set.mem_iUnion.mpr ⟨j, hxj⟩)))
          ⟨⟨j, hxj⟩, rfl⟩ (hg j x hxj hreg)
      -- Dominate the pullback of `(Sstar, gstar)` below each `L i` by `F i (γ i)` above `b1 i`.
      have hdom_i : ∀ i : ι, ∃ (γ : (a i).ord.ToType) (b₁ : (L i).ord.ToType),
          ∀ y : (L i).ord.ToType, emb i y ∈ Sstar → b₁ ≤ y → IsRegIdx y →
            gstar (emb i y) < emb i (F i γ y) := fun i ↦ by
        let Ti : Set (L i).ord.ToType := emb i ⁻¹' Sstar
        have hTi_card : #Ti ≤ ℵ₁ :=
          (Cardinal.mk_le_of_injective (f := fun y : Ti ↦ (⟨emb i y.val, y.property⟩ : Sstar))
            (fun y₁ y₂ h ↦ Subtype.ext ((hemb_mono i).injective (Subtype.ext_iff.mp h)))).trans
            hSstar_card
        let gi : (L i).ord.ToType → (L i).ord.ToType := fun y ↦
          if h : gstar (emb i y) < xL i then
            Classical.choose (hemb_surj i (gstar (emb i y)) h)
          else y
        have hgi_reg : ∀ y ∈ Ti, IsRegIdx y → gi y < y := fun y hyTi hyreg ↦ by
          have hlt : gstar (emb i y) < emb i y :=
            hgstar_lt (emb i y) hyTi ((hemb_reg i y).mpr hyreg)
          have hltxL : gstar (emb i y) < xL i := hlt.trans (hemb_lt i y)
          dsimp only [gi]
          simp only [hltxL, ↓reduceDIte]
          have heq := Classical.choose_spec (hemb_surj i (gstar (emb i y)) hltxL)
          exact (hemb_mono i).lt_iff_lt.mp (heq.trans_lt hlt)
        obtain ⟨γ, b₁, hb₁⟩ := hF_dom i Ti gi hTi_card hgi_reg
        refine ⟨γ, b₁, fun y hyS hb₁y hyreg ↦ ?_⟩
        have hlt : gstar (emb i y) < emb i y :=
          hgstar_lt (emb i y) hyS ((hemb_reg i y).mpr hyreg)
        have hltxL : gstar (emb i y) < xL i := hlt.trans (hemb_lt i y)
        have h1 : gi y < F i γ y := hb₁ y hyS hb₁y hyreg
        have h2 : emb i (gi y) = gstar (emb i y) := by
          dsimp only [gi]
          simp only [hltxL, ↓reduceDIte]
          exact Classical.choose_spec (hemb_surj i (gstar (emb i y)) hltxL)
        exact h2 ▸ hemb_mono i h1
      choose γ b₁ hb₁ using hdom_i
      have hnomax_a : ∀ i, NoMaxOrder (a i).ord.ToType := fun i ↦
        Cardinal.noMaxOrder (ha i).1.aleph0_le
      choose γ' hγ' using fun i ↦ exists_gt (γ i)
      obtain ⟨p₀, hp₀mem, hp₀ge⟩ := hP_cof γ'
      let p : P := ⟨p₀, hp₀mem⟩
      have hγp : ∀ i, γ i < p.val i := fun i ↦ (hγ' i).trans_le (hp₀ge i)
      choose b₂ hb₂ using fun i ↦ hF_inc i (hγp i)
      have hji_ex : ∀ i : ι, ∃ ji : (ℵ₁ : Cardinal.{u}).ord.ToType,
          max (b₁ i) (b₂ i) ≤ c i ji := fun i ↦ by
        obtain ⟨_, ⟨ji, rfl⟩, hle⟩ := hc_cof i (max (b₁ i) (b₂ i))
        exact ⟨ji, hle⟩
      choose jSeq hjSeq using hji_ex
      obtain ⟨jstar, hjstar⟩ := exists_gt_of_card_range_lt Cardinal.isRegular_aleph_one (f := jSeq)
        ((Cardinal.mk_range_le.trans hι).trans_lt Cardinal.aleph0_lt_aleph_one)
      obtain ⟨x, hxS, hxreg, hnotlt⟩ := hnotdom jstar p
      obtain ⟨i, hci, hxxL⟩ := Set.mem_iUnion.mp (hSA jstar hxS)
      obtain ⟨y, rfl⟩ := hemb_surj i x hxxL
      have hciy : c i jstar ≤ y := (hemb_mono i).le_iff_le.mp hci
      have hby : max (b₁ i) (b₂ i) ≤ y :=
        (hjSeq i).trans ((hc_mono i (hjstar i).le).trans hciy)
      have hyreg : IsRegIdx y := (hemb_reg i y).mp hxreg
      have h1 : g jstar (emb i y) < gstar (emb i y) := hgstar_gt jstar (emb i y) hxS hxreg
      have h2 : gstar (emb i y) < emb i (F i (γ i) y) :=
        hb₁ i y (Set.mem_iUnion.mpr ⟨jstar, hxS⟩) ((le_max_left _ _).trans hby) hyreg
      have h3 : emb i (F i (γ i) y) < emb i (F i (p.val i) y) :=
        hemb_mono i (hb₂ i y ((le_max_right _ _).trans hby) hyreg)
      have h4 : emb i (F i (p.val i) y) < G p (emb i y) :=
        hFlam_eq i (p.val i) y ▸ hG_gt p i (emb i y) (hemb_lt i y) hxreg
      exact hnotlt.not_gt (h1.trans (h2.trans (h3.trans h4)))
    obtain ⟨j, hj⟩ := hj_ex
    -- Define `β i := Order.succ (cardIdx (c i j)) < L i`.
    let β : ι → Cardinal.{u} := fun i ↦ Order.succ (cardIdx (c i j))
    have hβ_lt : ∀ i, β i < L i := fun i ↦ by
      have hLi_sing : (L i).IsSingular :=
        ⟨(Cardinal.aleph0_lt_aleph_one.trans (hL i).1).le, ((hL i).2.2.trans_lt (hL i).1).ne⟩
      exact hLi_sing.isSuccLimit.succ_lt (cardIdx_lt (c i j))
    have hsub_A : (⋃ i : ι, {x : lam.ord.ToType | β i ≤ cardIdx x ∧ cardIdx x < L i}) ⊆ A j := by
      intro x hx
      obtain ⟨i, hβx, hxL⟩ := Set.mem_iUnion.mp hx
      refine Set.mem_iUnion.mpr ⟨i, ?_, ?_⟩
      · by_contra! hlt
        have hle := cardIdx_mono hlt.le
        rw [hemb_card i (c i j)] at hle
        exact (Order.lt_succ (cardIdx (c i j))).not_ge (hβx.trans hle)
      · by_contra! hge
        have hle := cardIdx_mono hge
        rw [hxL_card i] at hle
        exact hxL.not_ge hle
    have hlam_ne : Nonempty lam.ord.ToType :=
      nonempty_toType (Cardinal.aleph0_pos.trans (Cardinal.aleph0_lt_aleph_one.trans hlam_gt))
    refine ⟨β, hβ_lt, Set.range G, Cardinal.mk_range_le.trans hP_le, ?_, ?_⟩
    · rintro _ ⟨p, rfl⟩ x hx
      exact hG_reg p x hx
    · intro S g hS hScnt hg
      obtain ⟨p, hp⟩ := hj S g (hS.trans hsub_A) hScnt hg
      exact ⟨G p, Set.mem_range_self p, Classical.arbitrary lam.ord.ToType,
        fun x hxS _ hxreg ↦ hp x hxS hxreg⟩
  · rw [not_nonempty_iff] at hιne
    have hlam_ne : Nonempty lam.ord.ToType :=
      nonempty_toType (Cardinal.aleph0_pos.trans (Cardinal.aleph0_lt_aleph_one.trans hlam_gt))
    refine ⟨isEmptyElim, isEmptyElim, {fun x ↦ regBoundOn x ∅}, ?_, ?_, ?_⟩
    · rw [Cardinal.mk_singleton]
      exact Cardinal.one_le_iff_pos.mpr (zero_le.trans_lt (Order.lt_succ lam))
    · rintro _ rfl x hx
      exact regBoundOn_lt hx (by rw [Cardinal.mk_eq_zero]; exact hx.2.1.pos)
    · intro S _ hS _ _
      refine ⟨fun x ↦ regBoundOn x ∅, Set.mem_singleton _, Classical.arbitrary _,
        fun x hxS _ _ ↦ ?_⟩
      have hx' := hS hxS
      rw [Set.iUnion_of_empty] at hx'
      exact False.elim hx'

end Claim17

/-! ### Section 3: Non-`cf(ω₁)`-limit discharge and concrete `ℵ_ω` / `< ℵ_{ω₁}` corollaries -/

section NonCofAlephOneLimit

private lemma exists_aleph_eq_of_aleph0_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ∃ α : Ordinal.{u}, Cardinal.aleph α = κ :=
  Cardinal.mem_range_aleph_iff.mpr hκ

private lemma exists_cofinal_ord_of_iSup_lt {ι : Type u} {μ : Cardinal.{u}}
    {a : ι → Cardinal.{u}} (ha_lt : ∀ i, a i < μ) (ha_sup : ⨆ i, a i = μ) :
    ∃ f : ι → μ.ord.ToType,
      (∀ i, Ordinal.typein (· < · : μ.ord.ToType → μ.ord.ToType → Prop) (f i) = (a i).ord) ∧
      IsCofinal (Set.range f) := by
  have hf_ex : ∀ i : ι, ∃ y : μ.ord.ToType,
      Ordinal.typein (· < · : μ.ord.ToType → μ.ord.ToType → Prop) y = (a i).ord := fun i ↦
    Ordinal.typein_surj (· < ·)
      (by rw [Ordinal.type_toType]; exact Cardinal.ord_lt_ord.mpr (ha_lt i))
  choose f hf using hf_ex
  refine ⟨f, hf, fun y ↦ ?_⟩
  have hy_card : #(Set.Iio y) < ⨆ i, a i :=
    lt_of_lt_of_eq
      ((Cardinal.mk_Iio_lt y (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
        (mk_ord_toType μ)) ha_sup.symm
  have hex : ∃ i, #(Set.Iio y) < a i := by
    by_contra! hall; exact hy_card.not_ge (ciSup_le' hall)
  obtain ⟨i, hi⟩ := hex
  refine ⟨f i, Set.mem_range_self i, ?_⟩
  have hlt : Ordinal.typein (· < · : μ.ord.ToType → μ.ord.ToType → Prop) y <
      Ordinal.typein (· < · : μ.ord.ToType → μ.ord.ToType → Prop) (f i) := by
    rw [hf i, Cardinal.lt_ord, Ordinal.card_typein]; exact hi
  exact ((Ordinal.typein_lt_typein (· < · : μ.ord.ToType → μ.ord.ToType → Prop)).mp hlt).le

private lemma cof_ord_le_of_iSup_lt {ι : Type u} {μ : Cardinal.{u}}
    {a : ι → Cardinal.{u}} (ha_lt : ∀ i, a i < μ) (ha_sup : ⨆ i, a i = μ) :
    μ.ord.cof ≤ #ι := by
  obtain ⟨f, _, hf_cof⟩ := exists_cofinal_ord_of_iSup_lt ha_lt ha_sup
  have hle := Order.cof_le hf_cof
  rw [Ordinal.cof_toType] at hle
  exact hle.trans Cardinal.mk_range_le

private lemma cof_ord_eq_of_strictMono_iSup_aleph_one {μ : Cardinal.{u}}
    {a : (ℵ₁ : Cardinal.{u}).ord.ToType → Cardinal.{u}} (ha_mono : StrictMono a)
    (ha_lt : ∀ i, a i < μ) (ha_sup : ⨆ i, a i = μ) : μ.ord.cof = ℵ₁ := by
  obtain ⟨f, hf, hf_cof⟩ := exists_cofinal_ord_of_iSup_lt ha_lt ha_sup
  have hf_mono : StrictMono f := fun i j hij ↦ by
    rw [← Ordinal.typein_lt_typein (· < · : μ.ord.ToType → μ.ord.ToType → Prop), hf i, hf j]
    exact Cardinal.ord_lt_ord.mpr (ha_mono hij)
  have hc := Order.cof_congr_of_strictMono hf_mono hf_cof
  rw [Ordinal.cof_toType, Ordinal.cof_toType, Cardinal.isRegular_aleph_one.cof_ord] at hc
  exact hc.symm

private lemma cof_ord_aleph_add_omega_one (α : Ordinal.{u}) :
    (Cardinal.aleph (α + (ℵ₁ : Cardinal.{u}).ord)).ord.cof = ℵ₁ := by
  let lt₁ : (ℵ₁ : Cardinal.{u}).ord.ToType → (ℵ₁ : Cardinal.{u}).ord.ToType → Prop := (· < ·)
  let a : (ℵ₁ : Cardinal.{u}).ord.ToType → Cardinal.{u} := fun i ↦
    Cardinal.aleph (α + Ordinal.typein lt₁ i)
  have ha_mono : StrictMono a := fun i j hij ↦
    Cardinal.aleph_lt_aleph.mpr
      ((add_lt_add_iff_left α).mpr ((Ordinal.typein_lt_typein lt₁).mpr hij))
  have ha_lt : ∀ i, a i < Cardinal.aleph (α + (ℵ₁ : Cardinal.{u}).ord) := fun i ↦
    Cardinal.aleph_lt_aleph.mpr ((add_lt_add_iff_left α).mpr
      ((Ordinal.typein_lt_type lt₁ i).trans_eq (Ordinal.type_toType _)))
  have ha_sup : ⨆ i, a i = Cardinal.aleph (α + (ℵ₁ : Cardinal.{u}).ord) := by
    refine le_antisymm (ciSup_le' fun i ↦ (ha_lt i).le) ?_
    by_contra! hlt
    have hne₁ : Nonempty (ℵ₁ : Cardinal.{u}).ord.ToType :=
      nonempty_toType Cardinal.isRegular_aleph_one.pos
    have hinf : ℵ₀ ≤ ⨆ i, a i :=
      (Cardinal.aleph0_le_aleph _).trans
        (le_ciSup Cardinal.bddAbove_of_small (Classical.arbitrary _))
    obtain ⟨γ, hγ⟩ := exists_aleph_eq_of_aleph0_le hinf
    have hγ_lt : γ < α + (ℵ₁ : Cardinal.{u}).ord := Cardinal.aleph_lt_aleph.mp (hγ.trans_lt hlt)
    have hα_le_γ : α ≤ γ := Cardinal.aleph_le_aleph.mp (by
      rw [hγ]
      exact (Cardinal.aleph_le_aleph.mpr (le_add_of_nonneg_right zero_le)).trans
        (le_ciSup Cardinal.bddAbove_of_small (Classical.arbitrary _)))
    have hsub_lt : γ - α < (ℵ₁ : Cardinal.{u}).ord := (Ordinal.sub_lt_of_le hα_le_γ).mpr hγ_lt
    obtain ⟨i, hi⟩ := Ordinal.typein_surj lt₁ (by rwa [Ordinal.type_toType])
    have hnomax₁ : NoMaxOrder (ℵ₁ : Cardinal.{u}).ord.ToType :=
      Cardinal.noMaxOrder Cardinal.isRegular_aleph_one.aleph0_le
    obtain ⟨j, hij⟩ := exists_gt i
    have hγ_lt_aj : Cardinal.aleph γ < a j := by
      apply Cardinal.aleph_lt_aleph.mpr
      have hγeq : γ = α + (γ - α) := (Ordinal.add_sub_cancel_of_le hα_le_γ).symm
      rw [hγeq, ← hi]
      exact (add_lt_add_iff_left α).mpr ((Ordinal.typein_lt_typein lt₁).mpr hij)
    exact hγ_lt_aj.not_ge (hγ ▸ le_ciSup Cardinal.bddAbove_of_small j)
  exact cof_ord_eq_of_strictMono_iSup_aleph_one ha_mono ha_lt ha_sup

/-- **Non-`cf(ω₁)`-limit covering discharge under `SSH`**: if `τ > ℵ₀` has `τ.ord.cof = ℵ₀`,
every `ν < τ` satisfies `Order.cof (CountableSubsetPoset ν.ord.ToType) ≤ Order.succ ν`, and there
is some `θ < τ` with no cardinal of cofinality `ℵ₁` in `(θ, τ)`, then
`Order.cof (CountableSubsetPoset τ.ord.ToType) ≤ Order.succ τ`. -/
theorem cof_countableSubsetPoset_le_succ_of_ssh_of_no_cof_aleph_one_above
    (hssh : Cardinal.ShelahStrongHypothesis.{u}) {τ : Cardinal.{u}}
    (hτ_gt : ℵ₀ < τ) (hτ_cof : τ.ord.cof = ℵ₀)
    (hrec : ∀ ν < τ,
      Order.cof (PaperLib.Order.CountableSubsetPoset ν.ord.ToType) ≤ Order.succ ν)
    (hno : ∃ θ < τ, ∀ ν, θ < ν → ν < τ → ν.ord.cof ≠ ℵ₁) :
    Order.cof (PaperLib.Order.CountableSubsetPoset τ.ord.ToType) ≤ Order.succ τ := by
  classical
  let lt₁ : (ℵ₁ : Cardinal.{u}).ord.ToType → (ℵ₁ : Cardinal.{u}).ord.ToType → Prop := (· < ·)
  obtain ⟨θ, hθ_lt, hθ_no⟩ := hno
  let θ' := max ℵ₀ θ
  have hθ'_lt : θ' < τ := max_lt hτ_gt hθ_lt
  obtain ⟨α, hα⟩ := exists_aleph_eq_of_aleph0_le (le_max_left ℵ₀ θ)
  let η : Cardinal.{u} := Cardinal.aleph (α + (ℵ₁ : Cardinal.{u}).ord)
  have hθ_lt_η : θ < η :=
    (le_max_right ℵ₀ θ).trans_lt (hα ▸ Cardinal.aleph_lt_aleph.mpr
      (lt_add_of_pos_right α Cardinal.isRegular_aleph_one.ord_pos))
  have hτ_lt_η : τ < η := by
    by_contra! hη_le
    rcases hη_le.lt_or_eq with hlt | heq
    · exact hθ_no η hθ_lt_η hlt (cof_ord_aleph_add_omega_one α)
    · exact Cardinal.aleph0_lt_aleph_one.ne
        (hτ_cof.symm.trans (heq ▸ cof_ord_aleph_add_omega_one α))
  let R : Set τ.ord.ToType := {x : τ.ord.ToType | θ' < cardIdx x ∧ IsRegIdx x}
  have hR_cnt : #R ≤ ℵ₀ := by
    obtain ⟨γ, hγ⟩ := exists_aleph_eq_of_aleph0_le hτ_gt.le
    have hγ_lt : γ < α + (ℵ₁ : Cardinal.{u}).ord := Cardinal.aleph_lt_aleph.mp (hγ.trans_lt hτ_lt_η)
    have hα_lt_γ : α < γ := Cardinal.aleph_lt_aleph.mp (hα.trans_lt (hθ'_lt.trans_eq hγ.symm))
    have hsub_lt : γ - α < (ℵ₁ : Cardinal.{u}).ord := (Ordinal.sub_lt_of_le hα_lt_γ.le).mpr hγ_lt
    obtain ⟨j₀, hj₀⟩ := Ordinal.typein_surj lt₁ (by rwa [Ordinal.type_toType])
    have hmap : ∀ x : R, ∃ j : Set.Iio j₀,
        Cardinal.aleph (α + Ordinal.typein lt₁ j.val) = cardIdx x.val := fun x ↦ by
      obtain ⟨δ, hδ⟩ := exists_aleph_eq_of_aleph0_le x.property.2.2.1.aleph0_le
      have hαδ : α < δ := Cardinal.aleph_lt_aleph.mp (hα.trans_lt (x.property.1.trans_eq hδ.symm))
      have hδγ : δ < γ :=
        Cardinal.aleph_lt_aleph.mp (hδ.trans_lt ((cardIdx_lt x.val).trans_eq hγ.symm))
      have hsub_lt' : δ - α < γ - α := by
        rw [Ordinal.sub_lt_of_le hαδ.le, Ordinal.add_sub_cancel_of_le hα_lt_γ.le]
        exact hδγ
      obtain ⟨j, hj⟩ := Ordinal.typein_surj lt₁
        (by rw [Ordinal.type_toType]; exact hsub_lt'.trans hsub_lt)
      have hj_lt : j < j₀ :=
        (Ordinal.typein_lt_typein lt₁).mp (hj.trans_lt (hsub_lt'.trans_eq hj₀.symm))
      exact ⟨⟨j, hj_lt⟩, by rw [hj, Ordinal.add_sub_cancel_of_le hαδ.le, hδ]⟩
    choose φ hφ using hmap
    have hφ_inj : Function.Injective φ := fun x₁ x₂ heq ↦ by
      have hcard_eq : cardIdx x₁.val = cardIdx x₂.val := by rw [← hφ x₁, ← hφ x₂, heq]
      have hord_eq : Ordinal.typein (· < · : τ.ord.ToType → τ.ord.ToType → Prop) x₁.val =
          Ordinal.typein (· < · : τ.ord.ToType → τ.ord.ToType → Prop) x₂.val := by
        rw [← x₁.property.2.1, ← x₂.property.2.1, hcard_eq]
      exact Subtype.ext ((Ordinal.typein_inj (· < ·)).mp hord_eq)
    have hIio_le : #(Set.Iio j₀) ≤ ℵ₀ := Order.le_of_lt_succ (by
      rw [Cardinal.succ_aleph0]
      exact (Cardinal.mk_Iio_lt j₀ (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
        (mk_ord_toType ℵ₁))
    exact (Cardinal.mk_le_of_injective hφ_inj).trans hIio_le
  let a : R → Cardinal.{u} := fun x ↦ cardIdx x.val
  have ha : ∀ x : R, (a x).IsRegular ∧ ℵ₀ < a x ∧ a x ≤ τ := fun x ↦
    ⟨x.property.2.2.1, x.property.2.2.2, (cardIdx_lt x.val).le⟩
  obtain ⟨P, hP_cof, hP_card⟩ := Order.exists_cof_eq (∀ x : R, (a x).ord.ToType)
  have hP_le : #P ≤ Order.succ τ :=
    hP_card.trans_le (cof_pi_le_succ_of_ssh_of_countable hssh hR_cnt ha)
  choose xR embR hxR_ord _ hembR_mono _ hembR_lt hembR_surj _ _ using
    fun x : R ↦ exists_embed_toType (cardIdx_lt x.val)
  have hxR_eq : ∀ x : R, xR x = x.val := fun x ↦
    (Ordinal.typein_inj (· < · : τ.ord.ToType → τ.ord.ToType →
        Prop)).mp ((hxR_ord x).trans x.property.2.1)
  let G : P → τ.ord.ToType → τ.ord.ToType := fun p x ↦
    if hx : x ∈ R then embR ⟨x, hx⟩ (p.val ⟨x, hx⟩) else regBoundOn x ∅
  obtain ⟨xθ, _, hxθ⟩ := exists_idx_of_card_lt hθ'_lt
  have hτ_nomax : NoMaxOrder τ.ord.ToType := Cardinal.noMaxOrder hτ_gt.le
  obtain ⟨b₀, hb₀⟩ := exists_gt xθ
  have hdom : HasRegDomFamilyOn τ Set.univ (Order.succ τ) := by
    refine ⟨Set.range G, Cardinal.mk_range_le.trans hP_le, ?_, ?_⟩
    · rintro _ ⟨p, rfl⟩ x hx
      dsimp only [G]
      split_ifs with hxR
      · exact (hembR_lt ⟨x, hxR⟩ (p.val ⟨x, hxR⟩)).trans_eq (hxR_eq ⟨x, hxR⟩)
      · exact regBoundOn_lt hx (by rw [Cardinal.mk_eq_zero]; exact hx.2.1.pos)
    · intro S g _ _ hg
      let g' : ∀ x : R, (a x).ord.ToType := fun x ↦
        if h : g x.val < xR x then Classical.choose (hembR_surj x (g x.val) h)
        else Classical.choice (nonempty_toType (ha x).1.pos)
      have hnomax_a : ∀ x : R, NoMaxOrder (a x).ord.ToType := fun x ↦
        Cardinal.noMaxOrder (ha x).1.aleph0_le
      choose g'' hg'' using fun x : R ↦ exists_gt (g' x)
      obtain ⟨p₀, hp₀mem, hp₀ge⟩ := hP_cof g''
      refine ⟨G ⟨p₀, hp₀mem⟩, Set.mem_range_self _, b₀, fun x hxS hb₀x hxreg ↦ ?_⟩
      have hxR : x ∈ R := ⟨hxθ ▸ cardIdx_lt_of_isRegIdx hxreg (hb₀.trans_le hb₀x), hxreg⟩
      have hgx_lt : g x < xR ⟨x, hxR⟩ := (hxR_eq ⟨x, hxR⟩).symm ▸ hg x hxS hxreg
      have hg'_eq : embR ⟨x, hxR⟩ (g' ⟨x, hxR⟩) = g x := by
        dsimp only [g']; simp only [hgx_lt, ↓reduceDIte]
        exact Classical.choose_spec (hembR_surj ⟨x, hxR⟩ (g x) hgx_lt)
      dsimp only [G]; simp only [hxR, ↓reduceDIte]
      exact hg'_eq ▸ hembR_mono ⟨x, hxR⟩ ((hg'' ⟨x, hxR⟩).trans_le (hp₀ge ⟨x, hxR⟩))
  exact cof_countableSubsetPoset_le_succ_of_hasRegDomFamilyOn hτ_gt hτ_cof hrec hdom

/-- Under `Cardinal.ShelahStrongHypothesis`, every cardinal `τ < ℵ_{ω₁}` satisfies
`Order.cof (CountableSubsetPoset τ.ord.ToType) ≤ Order.succ τ`. -/
theorem cof_countableSubsetPoset_le_succ_of_ssh_of_lt_aleph_omega1
    (hssh : Cardinal.ShelahStrongHypothesis.{u}) {τ : Cardinal.{u}}
    (hτ : τ < Cardinal.aleph (ℵ₁ : Cardinal.{u}).ord) :
    Order.cof (PaperLib.Order.CountableSubsetPoset τ.ord.ToType) ≤ Order.succ τ := by
  induction τ using WellFoundedLT.induction with
  | ind τ ih =>
    by_cases hcnt : τ ≤ ℵ₀
    · have : Countable τ.ord.ToType :=
        Cardinal.mk_le_aleph0_iff.mp ((mk_ord_toType τ).trans_le hcnt)
      rw [Cardinal.cof_countableSubsetPoset_of_countable]
      exact Cardinal.one_le_iff_pos.mpr (zero_le.trans_lt (Order.lt_succ τ))
    · have hτ_gt : ℵ₀ < τ := lt_of_not_ge hcnt
      by_cases hcof : ℵ₀ < τ.ord.cof
      · rw [Cardinal.cof_countableSubsetPoset_eq_of_aleph0_lt_cof_ord hcof
          (fun μ hμ ↦ ih μ hμ (hμ.trans hτ))]
        exact Order.le_succ τ
      · have hτ_cof : τ.ord.cof = ℵ₀ := le_antisymm (not_lt.mp hcof) (by
          rw [← Ordinal.cof_toType]
          have : Nonempty τ.ord.ToType := nonempty_toType (Cardinal.aleph0_pos.trans hτ_gt)
          have : NoMaxOrder τ.ord.ToType := Cardinal.noMaxOrder hτ_gt.le
          exact Order.aleph0_le_cof)
        have hℵ₁_lt_τ : ℵ₁ < τ := (Cardinal.aleph_one_le_iff.mpr hτ_gt).lt_of_ne fun heq ↦
          Cardinal.aleph0_lt_aleph_one.ne
            (hτ_cof.symm.trans (heq ▸ Cardinal.isRegular_aleph_one.cof_ord))
        refine cof_countableSubsetPoset_le_succ_of_ssh_of_no_cof_aleph_one_above hssh hτ_gt hτ_cof
          (fun μ hμ ↦ ih μ hμ (hμ.trans hτ)) ⟨ℵ₁, hℵ₁_lt_τ, fun ν hν_gt hν_lt ↦ ?_⟩
        by_cases hsing : ν.IsSingular
        · obtain ⟨δ, hδ⟩ := exists_aleph_eq_of_aleph0_le hsing.aleph0_le
          have hδ_lt : δ < (ℵ₁ : Cardinal.{u}).ord :=
            Cardinal.aleph_lt_aleph.mp (hδ.trans_lt (hν_lt.trans hτ))
          have hδ_cnt : δ.card ≤ ℵ₀ := Order.le_of_lt_succ (by
            rw [Cardinal.succ_aleph0]; exact Cardinal.lt_ord.mp hδ_lt)
          have hδ_lim : Order.IsSuccLimit δ := by
            by_contra hnlim
            rcases eq_or_ne δ 0 with rfl | hne0
            · exact Cardinal.not_isSingular_aleph0 ((Cardinal.aleph_zero ▸ hδ) ▸ hsing)
            · have hnotp : ¬ Order.IsSuccPrelimit δ := fun hp ↦
                hnlim ⟨fun hmin ↦ hne0 (le_antisymm (hmin zero_le) zero_le), hp⟩
              have hex : ∃ β < δ, ∀ γ < δ, γ ≤ β := by
                by_contra! hall
                refine hnotp fun β hcov ↦ ?_
                obtain ⟨γ, hγδ, hβγ⟩ := hall β hcov.1
                exact hcov.2 hβγ hγδ
              obtain ⟨β, hβδ, hβmax⟩ := hex
              have hδeq : δ = β + 1 := le_antisymm
                (le_of_not_gt fun hlt ↦ (Order.lt_succ β).not_ge
                  (hβmax _ (Order.succ_eq_add_one β ▸ hlt)))
                (Order.succ_eq_add_one β ▸ Order.succ_le_of_lt hβδ)
              rw [hδeq, ← Cardinal.succ_aleph] at hδ
              exact hsing.not_isRegular (hδ ▸ Cardinal.isRegular_succ (Cardinal.aleph0_le_aleph β))
          let ltδ : δ.ToType → δ.ToType → Prop := (· < ·)
          have hsup : ⨆ x : δ.ToType, Cardinal.aleph (Ordinal.typein ltδ x) = ν := by
            rw [← hδ]
            refine le_antisymm (ciSup_le' fun x ↦ Cardinal.aleph_le_aleph.mpr
              ((Ordinal.typein_lt_type ltδ x).trans_eq (Ordinal.type_toType δ)).le) ?_
            by_contra! hlt
            have : Nonempty δ.ToType := Ordinal.nonempty_toType_iff.mpr hδ_lim.bot_lt.ne'
            let fδ : δ.ToType → Cardinal.{u} := fun x ↦ Cardinal.aleph (Ordinal.typein ltδ x)
            obtain ⟨γ, hγ⟩ := exists_aleph_eq_of_aleph0_le ((Cardinal.aleph0_le_aleph _).trans
              (le_ciSup (f := fδ) Cardinal.bddAbove_of_small (Classical.arbitrary _)))
            obtain ⟨x, hx⟩ := Ordinal.typein_surj ltδ
              (by rw [Ordinal.type_toType]
                  exact hδ_lim.succ_lt (Cardinal.aleph_lt_aleph.mp (hγ.trans_lt hlt)))
            have h1 : Cardinal.aleph γ < fδ x := by
              dsimp only [fδ]; rw [hx]; exact Cardinal.aleph_lt_aleph.mpr (Order.lt_succ γ)
            exact h1.not_ge (hγ ▸ le_ciSup (f := fδ) Cardinal.bddAbove_of_small x)
          have hν_cof_le : ν.ord.cof ≤ ℵ₀ :=
            (cof_ord_le_of_iSup_lt (fun x : δ.ToType ↦ hδ ▸ Cardinal.aleph_lt_aleph.mpr
              ((Ordinal.typein_lt_type ltδ x).trans_eq (Ordinal.type_toType δ))) hsup).trans
              (by rw [Cardinal.mk_toType]; exact hδ_cnt)
          exact (hν_cof_le.trans_lt Cardinal.aleph0_lt_aleph_one).ne
        · have hreg : ν.IsRegular :=
            Cardinal.IsRegular.of_not_isSingular (Cardinal.aleph0_lt_aleph_one.trans hν_gt).le hsing
          rw [hreg.cof_ord]
          exact hν_gt.ne'

/-- Concrete milestone under `Cardinal.ShelahStrongHypothesis`:
$\mathrm{cof}([\aleph_\omega]^{\le \omega}) = \aleph_{\omega + 1}$. -/
theorem cof_countableSubsetPoset_aleph_omega_of_ssh
    (hssh : Cardinal.ShelahStrongHypothesis.{u}) :
    Order.cof (PaperLib.Order.CountableSubsetPoset
      (Cardinal.aleph (Ordinal.omega0 : Ordinal.{u})).ord.ToType) =
      Order.succ (Cardinal.aleph (Ordinal.omega0 : Ordinal.{u})) := by
  have hlt : Cardinal.aleph (Ordinal.omega0 : Ordinal.{u}) <
      Cardinal.aleph (ℵ₁ : Cardinal.{u}).ord := by
    apply Cardinal.aleph_lt_aleph.mpr
    rw [← Cardinal.ord_aleph0]
    exact Cardinal.ord_lt_ord.mpr Cardinal.aleph0_lt_aleph_one
  have hgt : ℵ₀ < Cardinal.aleph (Ordinal.omega0 : Ordinal.{u}) :=
    Cardinal.aleph_zero ▸ Cardinal.aleph_lt_aleph.mpr Ordinal.omega0_pos
  have hsup : ⨆ n : ULift.{u} ℕ, Cardinal.aleph (n.down : Ordinal.{u}) =
      Cardinal.aleph (Ordinal.omega0 : Ordinal.{u}) := by
    refine le_antisymm (ciSup_le' fun n ↦
      Cardinal.aleph_le_aleph.mpr (Ordinal.natCast_lt_omega0 n.down).le) ?_
    by_contra! hlt'
    let fn : ULift.{u} ℕ → Cardinal.{u} := fun n ↦ Cardinal.aleph (n.down : Ordinal.{u})
    obtain ⟨γ, hγ⟩ := exists_aleph_eq_of_aleph0_le ((Cardinal.aleph0_le_aleph _).trans
      (le_ciSup (f := fn) Cardinal.bddAbove_of_small (ULift.up 0)))
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp (Cardinal.aleph_lt_aleph.mp (hγ.trans_lt hlt'))
    have h1 : Cardinal.aleph (n : Ordinal.{u}) < fn (ULift.up (n + 1)) :=
      Cardinal.aleph_lt_aleph.mpr (by exact_mod_cast Nat.lt_succ_self n)
    exact h1.not_ge (hγ ▸ le_ciSup (f := fn) Cardinal.bddAbove_of_small (ULift.up (n + 1)))
  have hcof : (Cardinal.aleph (Ordinal.omega0 : Ordinal.{u})).ord.cof = ℵ₀ := by
    have hle : (Cardinal.aleph (Ordinal.omega0 : Ordinal.{u})).ord.cof ≤ ℵ₀ :=
      (cof_ord_le_of_iSup_lt (fun n : ULift.{u} ℕ ↦
        Cardinal.aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 n.down)) hsup).trans_eq
        (by rw [Cardinal.mk_uLift, mk_nat, Cardinal.lift_aleph0])
    refine le_antisymm hle ?_
    rw [← Ordinal.cof_toType]
    have : Nonempty (Cardinal.aleph (Ordinal.omega0 : Ordinal.{u})).ord.ToType :=
      nonempty_toType (Cardinal.aleph0_pos.trans hgt)
    have : NoMaxOrder (Cardinal.aleph (Ordinal.omega0 : Ordinal.{u})).ord.ToType :=
      Cardinal.noMaxOrder hgt.le
    exact Order.aleph0_le_cof
  exact le_antisymm
    (cof_countableSubsetPoset_le_succ_of_ssh_of_lt_aleph_omega1 hssh hlt)
    (Cardinal.succ_le_cof_countableSubsetPoset_of_cof_ord_eq_aleph0 hgt hcof)

end NonCofAlephOneLimit

end PaperLib.SetTheory.Pcf
