/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Pcf.SkolemReduction

import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Shelah Ch. IX, Claim 1.4: Elementary Extraction of High-Cofinality Limit Obstacles

Under standard Lean axioms, this module formalizes Shelah's *Cardinal Arithmetic*, Chapter IX, §1,
Claim 1.4 via an explicit `ω₁`-stage closure recursion on `lam.ord.ToType` (avoiding `H(χ)` and
elementary submodels):

* If `lam > ℵ₀` has `lam.ord.cof = ℵ₀` and admits no regressive domination family of size `≤ lam⁺`
  on `Set.univ` (`¬ HasRegDomFamilyOn lam Set.univ (Order.succ lam)`), then under
  `Cardinal.ShelahStrongHypothesis` there exists a countable set `Λ ⊆ lam.ord.ToType` of
  limit-cardinal indices `< lam` of cofinality `> ℵ₁` (`IsHighCofLimitIdx`) forming an unbounded
  regressive obstacle (`HasUnboundedRegObstacle lam Λ`): for every choice of lower bounds
  `μ x < x`, the tail union `⋃ x : Λ, [μ x, x)` admits no regressive domination family of size
  `≤ lam⁺` (`exists_hasUnboundedRegObstacle_of_not_hasRegDomFamilyOn`).

## References

* S. Shelah, *Cardinal Arithmetic* (1994), Oxford Logic Guides 29, Oxford University Press,
  Chapter IX, §1 (Claim 1.4).
-/

public section

open Cardinal Function Order Ordinal Set

universe u

namespace PaperLib.SetTheory.Pcf

/-! ### Section 1: High-cofinality limit indices and unbounded regressive obstacles -/

section Obstacles

/-- An index `x : lam.ord.ToType` represents a limit cardinal `< lam` of cofinality `> ℵ₁` if `x`
is the initial ordinal of `cardIdx x`, `cardIdx x` is a limit cardinal, and
`ℵ₁ < (cardIdx x).ord.cof`. -/
@[expose] def IsHighCofLimitIdx {lam : Cardinal.{u}} (x : lam.ord.ToType) : Prop :=
  (cardIdx x).ord = Ordinal.typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop) x ∧
  Order.IsSuccLimit (cardIdx x) ∧ ℵ₁ < (cardIdx x).ord.cof

/-- Definitional unfolding of `IsHighCofLimitIdx`. -/
theorem isHighCofLimitIdx_def {lam : Cardinal.{u}} (x : lam.ord.ToType) :
    IsHighCofLimitIdx x =
      ((cardIdx x).ord = Ordinal.typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop) x ∧
       Order.IsSuccLimit (cardIdx x) ∧ ℵ₁ < (cardIdx x).ord.cof) :=
  rfl

/-- A countable set `Λ ⊆ lam.ord.ToType` of high-cofinality limit-cardinal indices is an
unbounded regressive obstacle for `lam` if for every choice of lower bounds `μ x < x` (`x ∈ Λ`),
the tail union `⋃ x : Λ, [μ x, x)` admits no regressive domination family of size `≤ lam⁺`. -/
@[expose] def HasUnboundedRegObstacle (lam : Cardinal.{u}) (Λ : Set lam.ord.ToType) : Prop :=
  Λ.Countable ∧ (∀ x ∈ Λ, IsHighCofLimitIdx x) ∧
  ∀ (μ : Λ → lam.ord.ToType), (∀ x : Λ, μ x < x.val) →
    ¬ HasRegDomFamilyOn lam (⋃ x : Λ, {y : lam.ord.ToType | μ x ≤ y ∧ y < x.val}) (Order.succ lam)

/-- Definitional unfolding of `HasUnboundedRegObstacle`. -/
theorem hasUnboundedRegObstacle_def (lam : Cardinal.{u}) (Λ : Set lam.ord.ToType) :
    HasUnboundedRegObstacle lam Λ =
      (Λ.Countable ∧ (∀ x ∈ Λ, IsHighCofLimitIdx x) ∧
       ∀ (μ : Λ → lam.ord.ToType), (∀ x : Λ, μ x < x.val) →
         ¬ HasRegDomFamilyOn lam (⋃ x : Λ, {y : lam.ord.ToType | μ x ≤ y ∧ y < x.val})
           (Order.succ lam)) :=
  rfl

/-! ### Private order and cardinal helpers -/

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

private lemma exists_embed_toType {μ lam : Cardinal.{u}} (hμ : μ < lam) :
    ∃ (xμ : lam.ord.ToType) (emb : μ.ord.ToType → lam.ord.ToType),
      Ordinal.typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop) xμ = μ.ord ∧
      cardIdx xμ = μ ∧
      StrictMono emb ∧
      (∀ y, emb y < xμ) ∧
      (∀ x < xμ, ∃ y, emb y = x) := by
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
    exact ⟨y, (Ordinal.typein_inj (· < · : lam.ord.ToType → lam.ord.ToType → Prop)).mp
      ((hemb y).trans hy)⟩
  exact ⟨xμ, emb, hxμ_ord, hxμ_card, hemb_mono, hemb_lt, hemb_surj⟩

private lemma exists_regDom_everywhere_of_countable
    (hssh : Cardinal.ShelahStrongHypothesis.{u}) {lam : Cardinal.{u}}
    {R : Set lam.ord.ToType} (hR_cnt : R.Countable) (hR_reg : ∀ x ∈ R, IsRegIdx x) :
    ∃ 𝒢 : Set (lam.ord.ToType → lam.ord.ToType),
      #𝒢 ≤ Order.succ lam ∧
      (∀ f ∈ 𝒢, ∀ x, IsRegIdx x → f x < x) ∧
      ∀ g : lam.ord.ToType → lam.ord.ToType, (∀ x ∈ R, g x < x) →
        ∃ f ∈ 𝒢, ∀ x ∈ R, g x < f x := by
  classical
  let a : R → Cardinal.{u} := fun x ↦ cardIdx x.val
  have hR_le : #R ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr hR_cnt.to_subtype
  have ha : ∀ x : R, (a x).IsRegular ∧ ℵ₀ < a x ∧ a x ≤ lam := fun x ↦
    ⟨(hR_reg x.val x.property).2.1, (hR_reg x.val x.property).2.2, (cardIdx_lt x.val).le⟩
  obtain ⟨P, hP_cof, hP_card⟩ := Order.exists_cof_eq (∀ x : R, (a x).ord.ToType)
  have hP_le : #P ≤ Order.succ lam :=
    hP_card.trans_le (cof_pi_le_succ_of_ssh_of_countable hssh hR_le ha)
  choose xR embR hxR_ord _ hembR_mono hembR_lt hembR_surj using
    fun x : R ↦ exists_embed_toType (cardIdx_lt x.val)
  have hxR_eq : ∀ x : R, xR x = x.val := fun x ↦
    (Ordinal.typein_inj (· < · : lam.ord.ToType → lam.ord.ToType → Prop)).mp
      ((hxR_ord x).trans (hR_reg x.val x.property).1)
  let G : P → lam.ord.ToType → lam.ord.ToType := fun p x ↦
    if hx : x ∈ R then embR ⟨x, hx⟩ (p.val ⟨x, hx⟩) else regBound0 x
  refine ⟨Set.range G, Cardinal.mk_range_le.trans hP_le, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩ x hx
    dsimp only [G]
    split_ifs with hxR
    · exact (hembR_lt ⟨x, hxR⟩ (p.val ⟨x, hxR⟩)).trans_eq (hxR_eq ⟨x, hxR⟩)
    · exact regBound0_lt hx
  · intro g hg
    let g' : ∀ x : R, (a x).ord.ToType := fun x ↦
      if h : g x.val < xR x then Classical.choose (hembR_surj x (g x.val) h)
      else Classical.choice (nonempty_toType (ha x).1.pos)
    have hnomax_a : ∀ x : R, NoMaxOrder (a x).ord.ToType := fun x ↦
      Cardinal.noMaxOrder (ha x).1.aleph0_le
    choose g'' hg'' using fun x : R ↦ exists_gt (g' x)
    obtain ⟨p₀, hp₀mem, hp₀ge⟩ := hP_cof g''
    refine ⟨G ⟨p₀, hp₀mem⟩, Set.mem_range_self _, fun x hxR ↦ ?_⟩
    have hgx_lt : g x < xR ⟨x, hxR⟩ := (hxR_eq ⟨x, hxR⟩).symm ▸ hg x hxR
    have hg'_eq : embR ⟨x, hxR⟩ (g' ⟨x, hxR⟩) = g x := by
      dsimp only [g']
      rw [dite_eq_left_of_eq_true (eq_true hgx_lt)]
      exact Classical.choose_spec (hembR_surj ⟨x, hxR⟩ (g x) hgx_lt)
    dsimp only [G]
    rw [dite_eq_left_of_eq_true (eq_true hxR)]
    exact hg'_eq ▸ hembR_mono ⟨x, hxR⟩ ((hg'' ⟨x, hxR⟩).trans_le (hp₀ge ⟨x, hxR⟩))

end Obstacles

/-! ### Section 2: Shelah Ch. IX, Claim 1.4 -/

section Claim14

/-- **Shelah, *Cardinal Arithmetic*, Chapter IX, Claim 1.4**: under
`Cardinal.ShelahStrongHypothesis`, if `lam > ℵ₀` has `lam.ord.cof = ℵ₀` and admits no regressive
domination family of size `≤ lam⁺` on `Set.univ`, then there exists an unbounded regressive
obstacle `Λ ⊆ lam.ord.ToType` (a countable set of limit-cardinal indices `< lam` of cofinality
`> ℵ₁`). -/
theorem exists_hasUnboundedRegObstacle_of_not_hasRegDomFamilyOn
    (hssh : Cardinal.ShelahStrongHypothesis.{u}) {lam : Cardinal.{u}}
    (hlam_gt : ℵ₀ < lam) (hlam_cof : lam.ord.cof = ℵ₀)
    (hnot : ¬ HasRegDomFamilyOn lam Set.univ (Order.succ lam)) :
    ∃ Λ : Set lam.ord.ToType, HasUnboundedRegObstacle lam Λ := by
  classical
  have hℵ₁_le_lam : ℵ₁ ≤ lam := Cardinal.aleph_one_le_iff.mpr hlam_gt
  have hlam_succ_inf : ℵ₀ ≤ Order.succ lam := (hlam_gt.trans (Order.lt_succ lam)).le
  have hℵ₁_le_succ : ℵ₁ ≤ Order.succ lam := hℵ₁_le_lam.trans (Order.le_succ lam)
  have hlam_ne : Nonempty lam.ord.ToType := nonempty_toType (Cardinal.aleph0_pos.trans hlam_gt)
  have hne₁ : Nonempty (ℵ₁ : Cardinal.{u}).ord.ToType :=
    nonempty_toType Cardinal.isRegular_aleph_one.pos
  have hnomax₁ : NoMaxOrder (ℵ₁ : Cardinal.{u}).ord.ToType :=
    Cardinal.noMaxOrder Cardinal.isRegular_aleph_one.aleph0_le
  -- Countable cofinal subset `C_lam ⊆ lam.ord.ToType`.
  obtain ⟨C_lam, hC_cof, hC_card⟩ := Order.exists_cof_eq lam.ord.ToType
  have hC_le : #C_lam ≤ ℵ₁ := by
    rw [hC_card, Ordinal.cof_toType, hlam_cof]
    exact Cardinal.aleph0_lt_aleph_one.le
  -- Closure operations on `lam.ord.ToType`: initial ordinal, cardinal predecessor, `≤ ℵ₁` cofinal.
  let initIdx : lam.ord.ToType → lam.ord.ToType := fun x ↦
    Classical.choose (exists_idx_of_card_lt (cardIdx_lt x))
  have hinit_spec : ∀ x,
      Ordinal.typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop) (initIdx x) =
        (cardIdx x).ord ∧
      cardIdx (initIdx x) = cardIdx x :=
    fun x ↦ Classical.choose_spec (exists_idx_of_card_lt (cardIdx_lt x))
  have hinit_le : ∀ x, initIdx x ≤ x := fun x ↦ by
    by_contra! hlt
    have h1 := (Ordinal.typein_lt_typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop)).mpr hlt
    rw [(hinit_spec x).1] at h1
    have hcard : (Ordinal.typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop) x).card =
        cardIdx x := by rw [Ordinal.card_typein]; rfl
    exact (Cardinal.ord_card_le _).not_gt (hcard ▸ h1)
  have hpred_ex : ∀ (x : lam.ord.ToType) (h : ∃ ν : Cardinal.{u}, Order.succ ν = cardIdx x),
      ∃ p : lam.ord.ToType,
        Ordinal.typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop) p =
          (Classical.choose h).ord ∧
        Order.succ (cardIdx p) = cardIdx x := fun x h ↦ by
    have hlt : Classical.choose h < lam :=
      ((Order.lt_succ _).trans_eq (Classical.choose_spec h)).trans (cardIdx_lt x)
    obtain ⟨p, hp_ord, hp_card⟩ := exists_idx_of_card_lt hlt
    exact ⟨p, hp_ord, hp_card.symm ▸ Classical.choose_spec h⟩
  let predIdx : lam.ord.ToType → lam.ord.ToType := fun x ↦
    if h : ∃ ν : Cardinal.{u}, Order.succ ν = cardIdx x then Classical.choose (hpred_ex x h) else x
  have hcofSet_ex : ∀ x : lam.ord.ToType, Order.cof (Set.Iio x) ≤ ℵ₁ →
      ∃ D : Set lam.ord.ToType, D ⊆ Set.Iio x ∧ #D ≤ ℵ₁ ∧
        ∀ y < x, ∃ d ∈ D, y ≤ d := fun x hle ↦ by
    obtain ⟨D₀, hD₀_cof, hD₀_card⟩ := Order.exists_cof_eq (Set.Iio x)
    refine ⟨Subtype.val '' D₀, by rintro _ ⟨d, _, rfl⟩; exact d.property,
      Cardinal.mk_image_le.trans (hD₀_card.trans_le hle), fun y hy ↦ ?_⟩
    obtain ⟨d, hd, hyd⟩ := hD₀_cof ⟨y, hy⟩
    exact ⟨d.val, ⟨d, hd, rfl⟩, hyd⟩
  let cofSet : lam.ord.ToType → Set lam.ord.ToType := fun x ↦
    if h : Order.cof (Set.Iio x) ≤ ℵ₁ then Classical.choose (hcofSet_ex x h) else ∅
  have hcofSet_card : ∀ x, #(cofSet x) ≤ ℵ₁ := fun x ↦ by
    dsimp only [cofSet]
    split_ifs with h
    · exact (Classical.choose_spec (hcofSet_ex x h)).2.1
    · simp
  -- Step function taking a set `N` (`#N ≤ ℵ₁`) to its next closure `(N', F')` unless an obstacle
  -- is already found among countable pieces of `N`.
  by_contra hno_obs
  have hno_obs' : ∀ Λ : Set lam.ord.ToType, ¬ HasUnboundedRegObstacle lam Λ := fun Λ h ↦
    hno_obs ⟨Λ, h⟩
  have hnot_obs_ex : ∀ Λ : Set lam.ord.ToType, Λ.Countable → (∀ x ∈ Λ, IsHighCofLimitIdx x) →
      ∃ (μ : Λ → lam.ord.ToType), (∀ x : Λ, μ x < x.val) ∧
        HasRegDomFamilyOn lam (⋃ x : Λ, {y : lam.ord.ToType | μ x ≤ y ∧ y < x.val})
          (Order.succ lam) := fun Λ hcnt hlim ↦ by
    have hn := hno_obs' Λ
    rw [HasUnboundedRegObstacle] at hn
    push Not at hn
    exact hn hcnt hlim
  -- Package one opaque closure step `hnext_ex` on any `N` (`#N ≤ ℵ₁`).
  have hnext_ex : ∀ (N : Set lam.ord.ToType), #N ≤ ℵ₁ →
      ∃ (N' : Set lam.ord.ToType) (F' : Set (lam.ord.ToType → lam.ord.ToType)),
        #N' ≤ ℵ₁ ∧ #F' ≤ Order.succ lam ∧
        (∀ f ∈ F', ∀ x, IsRegIdx x → f x < x) ∧
        N ⊆ N' ∧ (∀ x ∈ N, initIdx x ∈ N') ∧ (∀ x ∈ N, predIdx x ∈ N') ∧
        (∀ x ∈ N, cofSet x ⊆ N') ∧
        ∀ K : Set lam.ord.ToType, K ⊆ N → K.Countable →
          ∃ (Λc Rc : Set lam.ord.ToType) (μ : Λc → lam.ord.ToType)
            (F_lim G_reg : Set (lam.ord.ToType → lam.ord.ToType)),
            (∀ x ∈ K, IsHighCofLimitIdx x → x ∈ Λc) ∧
            (∀ x ∈ K, IsRegIdx x → x ∈ Rc) ∧
            (∀ x : Λc, μ x < x.val ∧ μ x ∈ N') ∧
            (∀ (S : Set lam.ord.ToType) (g : lam.ord.ToType → lam.ord.ToType),
              S ⊆ (⋃ x : Λc, {y : lam.ord.ToType | μ x ≤ y ∧ y < x.val}) → S.Countable →
              (∀ x ∈ S, IsRegIdx x → g x < x) →
              ∃ f₁ ∈ F_lim, ∃ b : lam.ord.ToType,
                ∀ x ∈ S, b ≤ x → IsRegIdx x → g x < f₁ x) ∧
            (∀ g : lam.ord.ToType → lam.ord.ToType, (∀ x ∈ Rc, IsRegIdx x → g x < x) →
              ∃ f₂ ∈ G_reg, ∀ x ∈ Rc, g x < f₂ x) ∧
            (∀ f₁ ∈ F_lim, ∀ f₂ ∈ G_reg, (fun z ↦ max (f₁ z) (f₂ z)) ∈ F') := by
    intro N hN
    let emb : N ↪ (ℵ₁ : Cardinal.{u}).ord.ToType :=
      Classical.choice ((Cardinal.le_def N (ℵ₁ : Cardinal.{u}).ord.ToType).mp
        (hN.trans_eq (mk_ord_toType ℵ₁).symm))
    let c : (ℵ₁ : Cardinal.{u}).ord.ToType → Set lam.ord.ToType := fun ζ ↦
      {x : lam.ord.ToType | ∃ hx : x ∈ N, emb ⟨x, hx⟩ < ζ}
    let Λc : (ℵ₁ : Cardinal.{u}).ord.ToType → Set lam.ord.ToType := fun ζ ↦
      {x ∈ c ζ | IsHighCofLimitIdx x}
    let Rc : (ℵ₁ : Cardinal.{u}).ord.ToType → Set lam.ord.ToType := fun ζ ↦
      {x ∈ c ζ | IsRegIdx x}
    have hc_cnt : ∀ ζ, (c ζ).Countable := fun ζ ↦ by
      refine Cardinal.mk_le_aleph0_iff.mp ?_
      have hinj : Function.Injective (fun x : c ζ ↦
          (⟨emb ⟨x.val, x.property.1⟩, x.property.2⟩ : Set.Iio ζ)) :=
        fun x₁ x₂ heq ↦ Subtype.ext (Subtype.mk.inj (emb.injective (Subtype.ext_iff.mp heq)))
      exact (Cardinal.mk_le_of_injective hinj).trans (mk_Iio_aleph_one_le_aleph0 ζ)
    choose μc hμc_lt hdom_lim using fun ζ ↦
      hnot_obs_ex (Λc ζ) ((hc_cnt ζ).mono (fun _ h ↦ h.1)) (fun _ h ↦ h.2)
    choose F_lim hF_card hF_reg hF_dom using hdom_lim
    choose G_reg hG_card hG_reg hG_dom using fun ζ ↦
      exists_regDom_everywhere_of_countable hssh (R := Rc ζ)
        ((hc_cnt ζ).mono (fun _ h ↦ h.1)) (fun _ h ↦ h.2)
    let N_new : Set lam.ord.ToType :=
      N ∪ (initIdx '' N) ∪ (predIdx '' N) ∪ (⋃ x : N, cofSet x.val) ∪
        (⋃ ζ : (ℵ₁ : Cardinal.{u}).ord.ToType, Set.range (μc ζ))
    let F_new : Set (lam.ord.ToType → lam.ord.ToType) :=
      ⋃ ζ : (ℵ₁ : Cardinal.{u}).ord.ToType,
        Set.range (fun p : F_lim ζ × G_reg ζ ↦ fun z ↦ max (p.1.val z) (p.2.val z))
    refine ⟨N_new, F_new, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 : #(initIdx '' N) ≤ ℵ₁ := Cardinal.mk_image_le.trans hN
      have h2 : #(predIdx '' N) ≤ ℵ₁ := Cardinal.mk_image_le.trans hN
      have h3 : #(⋃ x : N, cofSet x.val) ≤ ℵ₁ := by
        calc #(⋃ x : N, cofSet x.val) ≤ Cardinal.sum (fun x : N ↦ #(cofSet x.val)) :=
              Cardinal.mk_iUnion_le_sum_mk
          _ ≤ #N * ⨆ x : N, #(cofSet x.val) := Cardinal.sum_le_mk_mul_iSup _
          _ ≤ ℵ₁ * ℵ₁ := mul_le_mul' hN (ciSup_le' fun x ↦ hcofSet_card x.val)
          _ = ℵ₁ := Cardinal.mul_eq_self Cardinal.isRegular_aleph_one.aleph0_le
      have h4 : #(⋃ ζ : (ℵ₁ : Cardinal.{u}).ord.ToType, Set.range (μc ζ)) ≤ ℵ₁ := by
        calc #(⋃ ζ : (ℵ₁ : Cardinal.{u}).ord.ToType, Set.range (μc ζ))
            ≤ Cardinal.sum (fun ζ : (ℵ₁ : Cardinal.{u}).ord.ToType ↦ #(Set.range (μc ζ))) :=
              Cardinal.mk_iUnion_le_sum_mk
          _ ≤ #(ℵ₁ : Cardinal.{u}).ord.ToType *
                ⨆ ζ : (ℵ₁ : Cardinal.{u}).ord.ToType, #(Set.range (μc ζ)) :=
              Cardinal.sum_le_mk_mul_iSup _
          _ ≤ ℵ₁ * ℵ₁ := mul_le_mul' (mk_ord_toType ℵ₁).le (ciSup_le' fun ζ ↦
              Cardinal.mk_range_le.trans ((Cardinal.mk_le_aleph0_iff.mpr
                (((hc_cnt ζ).mono (show Λc ζ ⊆ c ζ from fun _ h ↦ h.1)).to_subtype)).trans
                  Cardinal.aleph0_lt_aleph_one.le))
          _ = ℵ₁ := Cardinal.mul_eq_self Cardinal.isRegular_aleph_one.aleph0_le
      have hadd : ∀ {A B : Set lam.ord.ToType}, #A ≤ ℵ₁ → #B ≤ ℵ₁ → #(A ∪ B : Set _) ≤ ℵ₁ :=
        fun hA hB ↦ (Cardinal.mk_union_le _ _).trans
          ((add_le_add hA hB).trans_eq
            (Cardinal.add_eq_self Cardinal.isRegular_aleph_one.aleph0_le))
      exact hadd (hadd (hadd (hadd hN h1) h2) h3) h4
    · calc #F_new
          ≤ Cardinal.sum (fun ζ : (ℵ₁ : Cardinal.{u}).ord.ToType ↦
              #(Set.range (fun p : F_lim ζ × G_reg ζ ↦ fun z ↦ max (p.1.val z) (p.2.val z)))) :=
            Cardinal.mk_iUnion_le_sum_mk
        _ ≤ #(ℵ₁ : Cardinal.{u}).ord.ToType *
              ⨆ ζ : (ℵ₁ : Cardinal.{u}).ord.ToType,
                #(Set.range (fun p : F_lim ζ × G_reg ζ ↦ fun z ↦ max (p.1.val z) (p.2.val z))) :=
            Cardinal.sum_le_mk_mul_iSup _
        _ ≤ ℵ₁ * Order.succ lam := by
            refine mul_le_mul' (mk_ord_toType ℵ₁).le (ciSup_le' fun ζ ↦ ?_)
            calc #(Set.range (fun p : F_lim ζ × G_reg ζ ↦ fun z ↦ max (p.1.val z) (p.2.val z)))
                ≤ #(F_lim ζ × G_reg ζ) := Cardinal.mk_range_le
              _ = #(F_lim ζ) * #(G_reg ζ) := by
                  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
              _ ≤ Order.succ lam * Order.succ lam := mul_le_mul' (hF_card ζ) (hG_card ζ)
              _ = Order.succ lam := Cardinal.mul_eq_self hlam_succ_inf
        _ = Order.succ lam := Cardinal.mul_eq_right hlam_succ_inf hℵ₁_le_succ
            Cardinal.isRegular_aleph_one.ne_zero
    · intro f hf x hx
      obtain ⟨ζ, p, rfl⟩ := Set.mem_iUnion.mp hf
      exact max_lt (hF_reg ζ p.1.val p.1.property x hx) (hG_reg ζ p.2.val p.2.property x hx)
    · exact fun x hx ↦ Or.inl (Or.inl (Or.inl (Or.inl hx)))
    · exact fun x hx ↦ Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩)))
    · exact fun x hx ↦ Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩))
    · exact fun x hx d hd ↦ Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hd⟩))
    · intro K hKN hKcnt
      obtain ⟨ζ, hζ⟩ := exists_gt_of_card_lt Cardinal.isRegular_aleph_one
        (fun z : K ↦ emb ⟨z.val, hKN z.property⟩)
        ((Cardinal.mk_le_aleph0_iff.mpr hKcnt.to_subtype).trans_lt Cardinal.aleph0_lt_aleph_one)
      refine ⟨Λc ζ, Rc ζ, μc ζ, F_lim ζ, G_reg ζ,
        fun x hxK hlim ↦ ⟨⟨hKN hxK, hζ ⟨x, hxK⟩⟩, hlim⟩,
        fun x hxK hreg ↦ ⟨⟨hKN hxK, hζ ⟨x, hxK⟩⟩, hreg⟩,
        fun x ↦ ⟨hμc_lt ζ x, Or.inr (Set.mem_iUnion.mpr ⟨ζ, x, rfl⟩)⟩,
        hF_dom ζ,
        fun g hg ↦ hG_dom ζ g (fun x hxRc ↦ hg x hxRc hxRc.2),
        fun f₁ hf₁ f₂ hf₂ ↦ Set.mem_iUnion.mpr ⟨ζ, (⟨f₁, hf₁⟩, ⟨f₂, hf₂⟩), rfl⟩⟩
  -- Build the `ω₁`-chain `(N β, F β)` by well-founded recursion on `β : ℵ₁.ord.ToType`.
  let recStep : ∀ β : (ℵ₁ : Cardinal.{u}).ord.ToType,
      (∀ r < β, {p : Set lam.ord.ToType × Set (lam.ord.ToType → lam.ord.ToType) //
        #p.1 ≤ ℵ₁ ∧ #p.2 ≤ Order.succ lam ∧ ∀ f ∈ p.2, ∀ x, IsRegIdx x → f x < x}) →
      {p : Set lam.ord.ToType × Set (lam.ord.ToType → lam.ord.ToType) //
        #p.1 ≤ ℵ₁ ∧ #p.2 ≤ Order.succ lam ∧ ∀ f ∈ p.2, ∀ x, IsRegIdx x → f x < x} :=
    fun β ih ↦
      let N_prev : Set lam.ord.ToType := C_lam ∪ ⋃ r : Set.Iio β, (ih r.val r.property).val.1
      have hN_prev : #N_prev ≤ ℵ₁ := by
        have hu : #(⋃ r : Set.Iio β, (ih r.val r.property).val.1) ≤ ℵ₁ := by
          calc #(⋃ r : Set.Iio β, (ih r.val r.property).val.1)
              ≤ Cardinal.sum (fun r : Set.Iio β ↦ #((ih r.val r.property).val.1)) :=
                Cardinal.mk_iUnion_le_sum_mk
            _ ≤ #(Set.Iio β) * ⨆ r : Set.Iio β, #((ih r.val r.property).val.1) :=
                Cardinal.sum_le_mk_mul_iSup _
            _ ≤ ℵ₁ * ℵ₁ := mul_le_mul'
                ((mk_Iio_aleph_one_le_aleph0 β).trans Cardinal.aleph0_lt_aleph_one.le)
                (ciSup_le' fun r ↦ (ih r.val r.property).property.1)
            _ = ℵ₁ := Cardinal.mul_eq_self Cardinal.isRegular_aleph_one.aleph0_le
        exact (Cardinal.mk_union_le _ _).trans
          ((add_le_add hC_le hu).trans_eq
            (Cardinal.add_eq_self Cardinal.isRegular_aleph_one.aleph0_le))
      let hs := hnext_ex N_prev hN_prev
      let N' := Classical.choose hs
      let F' := Classical.choose (Classical.choose_spec hs)
      have hsp := Classical.choose_spec (Classical.choose_spec hs)
      ⟨(N', F'), hsp.1, hsp.2.1, hsp.2.2.1⟩
  let seq := WellFounded.fix wellFounded_lt recStep
  let N : (ℵ₁ : Cardinal.{u}).ord.ToType → Set lam.ord.ToType := fun β ↦ (seq β).val.1
  let F : (ℵ₁ : Cardinal.{u}).ord.ToType → Set (lam.ord.ToType → lam.ord.ToType) :=
    fun β ↦ (seq β).val.2
  let N_prev_at : (ℵ₁ : Cardinal.{u}).ord.ToType → Set lam.ord.ToType := fun β ↦
    C_lam ∪ ⋃ r : Set.Iio β, N r.val
  have hN_prev_card : ∀ β, #(N_prev_at β) ≤ ℵ₁ := fun β ↦ by
    have hu : #(⋃ r : Set.Iio β, N r.val) ≤ ℵ₁ := by
      calc #(⋃ r : Set.Iio β, N r.val) ≤ Cardinal.sum (fun r : Set.Iio β ↦ #(N r.val)) :=
            Cardinal.mk_iUnion_le_sum_mk
        _ ≤ #(Set.Iio β) * ⨆ r : Set.Iio β, #(N r.val) := Cardinal.sum_le_mk_mul_iSup _
        _ ≤ ℵ₁ * ℵ₁ := mul_le_mul'
            ((mk_Iio_aleph_one_le_aleph0 β).trans Cardinal.aleph0_lt_aleph_one.le)
            (ciSup_le' fun r ↦ (seq r.val).property.1)
        _ = ℵ₁ := Cardinal.mul_eq_self Cardinal.isRegular_aleph_one.aleph0_le
    exact (Cardinal.mk_union_le _ _).trans
      ((add_le_add hC_le hu).trans_eq (Cardinal.add_eq_self Cardinal.isRegular_aleph_one.aleph0_le))
  have hseq_spec : ∀ β,
      N_prev_at β ⊆ N β ∧ (∀ x ∈ N_prev_at β, initIdx x ∈ N β) ∧
      (∀ x ∈ N_prev_at β, predIdx x ∈ N β) ∧ (∀ x ∈ N_prev_at β, cofSet x ⊆ N β) ∧
      ∀ K : Set lam.ord.ToType, K ⊆ N_prev_at β → K.Countable →
        ∃ (Λc Rc : Set lam.ord.ToType) (μ : Λc → lam.ord.ToType)
          (F_lim G_reg : Set (lam.ord.ToType → lam.ord.ToType)),
          (∀ x ∈ K, IsHighCofLimitIdx x → x ∈ Λc) ∧
          (∀ x ∈ K, IsRegIdx x → x ∈ Rc) ∧
          (∀ x : Λc, μ x < x.val ∧ μ x ∈ N β) ∧
          (∀ (S : Set lam.ord.ToType) (g : lam.ord.ToType → lam.ord.ToType),
            S ⊆ (⋃ x : Λc, {y : lam.ord.ToType | μ x ≤ y ∧ y < x.val}) → S.Countable →
            (∀ x ∈ S, IsRegIdx x → g x < x) →
            ∃ f₁ ∈ F_lim, ∃ b : lam.ord.ToType,
              ∀ x ∈ S, b ≤ x → IsRegIdx x → g x < f₁ x) ∧
          (∀ g : lam.ord.ToType → lam.ord.ToType, (∀ x ∈ Rc, IsRegIdx x → g x < x) →
            ∃ f₂ ∈ G_reg, ∀ x ∈ Rc, g x < f₂ x) ∧
          (∀ f₁ ∈ F_lim, ∀ f₂ ∈ G_reg, (fun z ↦ max (f₁ z) (f₂ z)) ∈ F β) := fun β ↦ by
    have hfix : seq β = recStep β (fun r _ ↦ seq r) := WellFounded.fix_eq wellFounded_lt recStep β
    have hsp := Classical.choose_spec
      (Classical.choose_spec (hnext_ex (N_prev_at β) (hN_prev_card β)))
    have hNeq : N β = Classical.choose (hnext_ex (N_prev_at β) (hN_prev_card β)) :=
      congrArg (fun q ↦ q.val.1) hfix
    have hFeq : F β = Classical.choose (Classical.choose_spec
        (hnext_ex (N_prev_at β) (hN_prev_card β))) := congrArg (fun q ↦ q.val.2) hfix
    rw [hNeq, hFeq]
    exact hsp.2.2.2
  have hN_mono : Monotone N := fun β₁ β₂ hle ↦ by
    rcases hle.eq_or_lt with rfl | hlt
    · exact Set.Subset.rfl
    · exact fun x hx ↦ (hseq_spec β₂).1 (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨⟨β₁, hlt⟩, hx⟩))
  let N_top : Set lam.ord.ToType := ⋃ β : (ℵ₁ : Cardinal.{u}).ord.ToType, N β
  let F_top : Set (lam.ord.ToType → lam.ord.ToType) := ⋃ β : (ℵ₁ : Cardinal.{u}).ord.ToType, F β
  have hC_sub_top : C_lam ⊆ N_top := fun x hx ↦
    Set.mem_iUnion.mpr ⟨Classical.arbitrary _, (hseq_spec _).1 (Or.inl hx)⟩
  have htop_init : ∀ x ∈ N_top, initIdx x ∈ N_top := fun x hx ↦ by
    obtain ⟨β, hxβ⟩ := Set.mem_iUnion.mp hx
    obtain ⟨β', hββ'⟩ := exists_gt β
    exact Set.mem_iUnion.mpr ⟨β', (hseq_spec β').2.1 x
      (Or.inr (Set.mem_iUnion.mpr ⟨⟨β, hββ'⟩, hxβ⟩))⟩
  have htop_pred : ∀ x ∈ N_top, predIdx x ∈ N_top := fun x hx ↦ by
    obtain ⟨β, hxβ⟩ := Set.mem_iUnion.mp hx
    obtain ⟨β', hββ'⟩ := exists_gt β
    exact Set.mem_iUnion.mpr ⟨β', (hseq_spec β').2.2.1 x
      (Or.inr (Set.mem_iUnion.mpr ⟨⟨β, hββ'⟩, hxβ⟩))⟩
  have htop_cof : ∀ x ∈ N_top, cofSet x ⊆ N_top := fun x hx d hd ↦ by
    obtain ⟨β, hxβ⟩ := Set.mem_iUnion.mp hx
    obtain ⟨β', hββ'⟩ := exists_gt β
    exact Set.mem_iUnion.mpr ⟨β', (hseq_spec β').2.2.2.1 x
      (Or.inr (Set.mem_iUnion.mpr ⟨⟨β, hββ'⟩, hxβ⟩)) hd⟩
  have hF_top_card : #F_top ≤ Order.succ lam := by
    calc #F_top ≤ Cardinal.sum (fun β : (ℵ₁ : Cardinal.{u}).ord.ToType ↦ #(F β)) :=
          Cardinal.mk_iUnion_le_sum_mk
      _ ≤ #(ℵ₁ : Cardinal.{u}).ord.ToType *
            ⨆ β : (ℵ₁ : Cardinal.{u}).ord.ToType, #(F β) := Cardinal.sum_le_mk_mul_iSup _
      _ ≤ ℵ₁ * Order.succ lam := mul_le_mul' (mk_ord_toType ℵ₁).le
          (ciSup_le' fun β ↦ (seq β).property.2.1)
      _ = Order.succ lam := Cardinal.mul_eq_right hlam_succ_inf hℵ₁_le_succ
          Cardinal.isRegular_aleph_one.ne_zero
  have hF_top_reg : ∀ f ∈ F_top, ∀ x, IsRegIdx x → f x < x := fun f hf x hx ↦ by
    obtain ⟨β, hfβ⟩ := Set.mem_iUnion.mp hf
    exact (seq β).property.2.2 f hfβ x hx
  -- Since `¬ HasRegDomFamilyOn lam Set.univ (Order.succ lam)`, `F_top` misses some `(S, g)`.
  have hmiss : ∃ (S : Set lam.ord.ToType) (g : lam.ord.ToType → lam.ord.ToType),
      S.Countable ∧ (∀ x ∈ S, IsRegIdx x) ∧ (∀ x ∈ S, g x < x) ∧
      ∀ f ∈ F_top, ∀ b : lam.ord.ToType, ∃ x ∈ S, b ≤ x ∧ ¬ g x < f x := by
    have hnot' : ¬ ∀ (S : Set lam.ord.ToType) (g : lam.ord.ToType → lam.ord.ToType),
        S ⊆ Set.univ → S.Countable → (∀ x ∈ S, IsRegIdx x → g x < x) →
        ∃ f ∈ F_top, ∃ b : lam.ord.ToType, ∀ x ∈ S, b ≤ x → IsRegIdx x → g x < f x := fun h ↦
      hnot ⟨F_top, hF_top_card, hF_top_reg, h⟩
    push Not at hnot'
    obtain ⟨S₀, g, _, hS₀_cnt, hg₀, hS₀_miss⟩ := hnot'
    refine ⟨{x ∈ S₀ | IsRegIdx x}, g, hS₀_cnt.mono (fun _ h ↦ h.1), fun _ h ↦ h.2,
      fun x hx ↦ hg₀ x hx.1 hx.2, fun f hf b ↦ ?_⟩
    obtain ⟨x, hxS₀, hbx, hxreg, hnotlt⟩ := hS₀_miss f hf b
    exact ⟨x, ⟨hxS₀, hxreg⟩, hbx, hnotlt.not_gt⟩
  obtain ⟨S, g, hS_cnt, hS_reg, hg_reg, hS_miss⟩ := hmiss
  let S_in : Set lam.ord.ToType := S ∩ N_top
  let S_out : Set lam.ord.ToType := S \ N_top
  -- For each `y ∈ S_out`, let `xOf y := min (N_top ∩ Set.Ioi y)`.
  have hx_ne : ∀ y : lam.ord.ToType, (N_top ∩ Set.Ioi y).Nonempty := fun y ↦ by
    have hnomax_lam : NoMaxOrder lam.ord.ToType := Cardinal.noMaxOrder hlam_gt.le
    obtain ⟨y', hy'⟩ := exists_gt y
    obtain ⟨c, hcC, hy'c⟩ := hC_cof y'
    exact ⟨c, hC_sub_top hcC, hy'.trans_le hy'c⟩
  let xOf : lam.ord.ToType → lam.ord.ToType := fun y ↦
    wellFounded_lt.min (N_top ∩ Set.Ioi y) (hx_ne y)
  have hxOf_mem : ∀ y, xOf y ∈ N_top := fun y ↦ (wellFounded_lt.min_mem _ (hx_ne y)).1
  have hxOf_gt : ∀ y, y < xOf y := fun y ↦ (wellFounded_lt.min_mem _ (hx_ne y)).2
  have hxOf_min : ∀ y z, z ∈ N_top → z < xOf y → z ≤ y := fun y z hz hzx ↦
    le_of_not_gt fun hyz ↦ wellFounded_lt.not_lt_min (N_top ∩ Set.Ioi y) ⟨hz, hyz⟩ hzx
  -- Show `IsHighCofLimitIdx (xOf y)` for every `y ∈ S_out`.
  have hxOf_lim : ∀ y ∈ S_out, IsHighCofLimitIdx (xOf y) := fun y ⟨hyS, hynN⟩ ↦ by
    have hyreg : IsRegIdx y := hS_reg y hyS
    have hinit_eq : initIdx (xOf y) = xOf y := by
      refine le_antisymm (hinit_le (xOf y)) (le_of_not_gt fun hlt ↦ hynN ?_)
      have hle_y : initIdx (xOf y) ≤ y := hxOf_min y _ (htop_init _ (hxOf_mem y)) hlt
      have hcard_eq : cardIdx y = cardIdx (xOf y) :=
        le_antisymm (cardIdx_mono (hxOf_gt y).le)
          ((hinit_spec (xOf y)).2 ▸ cardIdx_mono hle_y)
      have hord_eq : Ordinal.typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop) y =
          Ordinal.typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop) (initIdx (xOf y)) := by
        rw [← hyreg.1, hcard_eq, (hinit_spec (xOf y)).1]
      have hy_eq : y = initIdx (xOf y) :=
        (Ordinal.typein_inj (· < · : lam.ord.ToType → lam.ord.ToType → Prop)).mp hord_eq
      exact hy_eq ▸ htop_init _ (hxOf_mem y)
    have hord_x : (cardIdx (xOf y)).ord =
        Ordinal.typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop) (xOf y) := by
      have h1 := (hinit_spec (xOf y)).1
      rw [hinit_eq] at h1
      exact h1.symm
    have hcard_lt : cardIdx y < cardIdx (xOf y) := cardIdx_lt_of_ord_eq hord_x (hxOf_gt y)
    have hlim_x : Order.IsSuccLimit (cardIdx (xOf y)) := by
      by_contra hnlim
      have hpos_x : (0 : Cardinal.{u}) < cardIdx (xOf y) :=
        Cardinal.aleph0_pos.trans (hyreg.2.2.trans hcard_lt)
      obtain ⟨ν, hνlt, hνmax⟩ := exists_immPred ⟨0, hpos_x⟩ hnlim
      have hsucc_eq : Order.succ ν = cardIdx (xOf y) :=
        le_antisymm (Order.succ_le_of_lt hνlt)
          (le_of_not_gt fun hlt ↦ (Order.lt_succ ν).not_ge (hνmax _ hlt))
      have hex_succ : ∃ ν', Order.succ ν' = cardIdx (xOf y) := ⟨ν, hsucc_eq⟩
      have hpred_spec : Ordinal.typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop)
            (predIdx (xOf y)) = (Classical.choose hex_succ).ord ∧
          Order.succ (cardIdx (predIdx (xOf y))) = cardIdx (xOf y) := by
        dsimp only [predIdx]
        rw [dite_eq_left_of_eq_true (eq_true hex_succ)]
        exact Classical.choose_spec (hpred_ex (xOf y) hex_succ)
      have hpred_lt_card : cardIdx (predIdx (xOf y)) < cardIdx (xOf y) :=
        (Order.lt_succ _).trans_eq hpred_spec.2
      have hpred_lt_x : predIdx (xOf y) < xOf y := by
        rw [← Ordinal.typein_lt_typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop), ← hord_x,
          hpred_spec.1]
        have hch_eq : Classical.choose hex_succ = cardIdx (predIdx (xOf y)) :=
          Order.succ_injective ((Classical.choose_spec hex_succ).trans hpred_spec.2.symm)
        rw [hch_eq]
        exact Cardinal.ord_lt_ord.mpr hpred_lt_card
      have hpred_le_y : predIdx (xOf y) ≤ y := hxOf_min y _ (htop_pred _ (hxOf_mem y)) hpred_lt_x
      have hy_card_eq : cardIdx y = cardIdx (predIdx (xOf y)) :=
        le_antisymm (Order.le_of_lt_succ (hpred_spec.2.symm ▸ hcard_lt)) (cardIdx_mono hpred_le_y)
      have hch_eq : Classical.choose hex_succ = cardIdx (predIdx (xOf y)) :=
        Order.succ_injective ((Classical.choose_spec hex_succ).trans hpred_spec.2.symm)
      have hord_y : Ordinal.typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop) y =
          Ordinal.typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop) (predIdx (xOf y)) := by
        rw [← hyreg.1, hy_card_eq, hpred_spec.1, hch_eq]
      have hy_eq : y = predIdx (xOf y) :=
        (Ordinal.typein_inj (· < · : lam.ord.ToType → lam.ord.ToType → Prop)).mp hord_y
      exact hynN (hy_eq ▸ htop_pred _ (hxOf_mem y))
    have hcof_x : ℵ₁ < (cardIdx (xOf y)).ord.cof := by
      by_contra! hle
      have htype_Iio : Ordinal.type (· < · : Set.Iio (xOf y) → Set.Iio (xOf y) → Prop) =
          (cardIdx (xOf y)).ord := by
        rw [hord_x]
        exact Ordinal.type_Iio_lt (xOf y)
      have hcof_Iio : Order.cof (Set.Iio (xOf y)) ≤ ℵ₁ := by
        rw [← Ordinal.cof_type (Set.Iio (xOf y)), htype_Iio]
        exact hle
      have hnomax_Iio : NoMaxOrder (Set.Iio (xOf y)) := by
        rw [← Ordinal.isSuccPrelimit_type_lt_iff, htype_Iio]
        exact (Cardinal.isSuccLimit_ord (hyreg.2.2.trans hcard_lt).le).isSuccPrelimit
      obtain ⟨⟨y', hy'x⟩, hyy'⟩ := exists_gt (⟨y, hxOf_gt y⟩ : Set.Iio (xOf y))
      have hd_ex : ∃ d ∈ cofSet (xOf y), y' ≤ d ∧ d < xOf y := by
        have hspec := Classical.choose_spec (hcofSet_ex (xOf y) hcof_Iio)
        dsimp only [cofSet]
        rw [dite_eq_left_of_eq_true (eq_true hcof_Iio)]
        obtain ⟨d, hdmem, hy'd⟩ := hspec.2.2 y' hy'x
        exact ⟨d, hdmem, hy'd, hspec.1 hdmem⟩
      obtain ⟨d, hdmem, hy'd, hdx⟩ := hd_ex
      have hdN : d ∈ N_top := htop_cof (xOf y) (hxOf_mem y) hdmem
      have hyd : y < d := (show y < y' from hyy').trans_le hy'd
      exact hyd.not_ge (hxOf_min y d hdN hdx)
    exact ⟨hord_x, hlim_x, hcof_x⟩
  -- `K := S_in ∪ xOf '' S_out` is a countable subset of `N_top`, hence contained in `N β` for some
  -- `β < ω₁`, and thus in `N_prev_at β'` for any `β' > β`.
  let K : Set lam.ord.ToType := S_in ∪ (xOf '' S_out)
  have hK_cnt : K.Countable :=
    (hS_cnt.mono Set.inter_subset_left).union ((hS_cnt.mono Set.sdiff_subset).image xOf)
  have hK_sub : K ⊆ N_top := by
    rintro z (⟨_, hzN⟩ | ⟨y, _, rfl⟩)
    · exact hzN
    · exact hxOf_mem y
  have hβ_ex : ∃ β : (ℵ₁ : Cardinal.{u}).ord.ToType, K ⊆ N β := by
    choose βOf hβOf using fun z : K ↦ Set.mem_iUnion.mp (hK_sub z.property)
    obtain ⟨β, hβ⟩ := exists_gt_of_card_lt Cardinal.isRegular_aleph_one βOf
      ((Cardinal.mk_le_aleph0_iff.mpr hK_cnt.to_subtype).trans_lt Cardinal.aleph0_lt_aleph_one)
    exact ⟨β, fun z hzK ↦ hN_mono (hβ ⟨z, hzK⟩).le (hβOf ⟨z, hzK⟩)⟩
  obtain ⟨β, hK_Nβ⟩ := hβ_ex
  obtain ⟨β', hββ'⟩ := exists_gt β
  have hK_prev : K ⊆ N_prev_at β' := fun z hzK ↦
    Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨⟨β, hββ'⟩, hK_Nβ hzK⟩)
  -- Unpack the countable-piece domination step at `β'`.
  obtain ⟨Λc, Rc, μc, F_lim, G_reg, hK_Λ, hK_R, hμc_spec, hF_lim_dom, hG_reg_dom, hmax_Fβ'⟩ :=
    (hseq_spec β').2.2.2.2 K hK_prev hK_cnt
  -- Every `y ∈ S_out` lies in `[μc (xOf y), xOf y)`.
  have hSout_sub : S_out ⊆ ⋃ x : Λc, {y : lam.ord.ToType | μc x ≤ y ∧ y < x.val} := fun y hy ↦ by
    have hx_mem : xOf y ∈ Λc := hK_Λ (xOf y) (Or.inr ⟨y, hy, rfl⟩) (hxOf_lim y hy)
    refine Set.mem_iUnion.mpr ⟨⟨xOf y, hx_mem⟩, ?_, hxOf_gt y⟩
    exact hxOf_min y _ (Set.mem_iUnion.mpr ⟨β', (hμc_spec ⟨xOf y, hx_mem⟩).2⟩)
      (hμc_spec ⟨xOf y, hx_mem⟩).1
  -- Dominate `g` on a tail of `S_out` by `f₁ ∈ F_lim` and everywhere on `S_in` by `f₂ ∈ G_reg`.
  obtain ⟨f₁, hf₁, b₁, hb₁⟩ := hF_lim_dom S_out g hSout_sub
    (hS_cnt.mono Set.sdiff_subset) (fun y hy _ ↦ hg_reg y hy.1)
  have hSin_sub : S_in ⊆ Rc := fun y hy ↦ hK_R y (Or.inl hy) (hS_reg y hy.1)
  let g_in : lam.ord.ToType → lam.ord.ToType := fun y ↦
    if hy : y ∈ S_in then g y else regBound0 y
  obtain ⟨f₂, hf₂, hf₂_dom⟩ := hG_reg_dom g_in (fun y _ hyreg ↦ by
    dsimp only [g_in]
    split_ifs with hyin
    · exact hg_reg y hyin.1
    · exact regBound0_lt hyreg)
  -- Combine `max f₁ f₂ ∈ F_top` to contradict `hS_miss`.
  obtain ⟨y, hyS, hb₁y, hnotlt⟩ := hS_miss (fun z ↦ max (f₁ z) (f₂ z))
    (Set.mem_iUnion.mpr ⟨β', hmax_Fβ' f₁ hf₁ f₂ hf₂⟩) b₁
  by_cases hyN : y ∈ N_top
  · have hyin : y ∈ S_in := ⟨hyS, hyN⟩
    have h1 : g y < f₂ y := by
      have h2 := hf₂_dom y (hSin_sub hyin)
      dsimp only [g_in] at h2
      rw [dite_eq_left_of_eq_true (eq_true hyin)] at h2
      exact h2
    exact hnotlt (h1.trans_le (le_max_right _ _))
  · have hyout : y ∈ S_out := ⟨hyS, hyN⟩
    have h1 : g y < f₁ y := hb₁ y hyout hb₁y (hS_reg y hyS)
    exact hnotlt (h1.trans_le (le_max_left _ _))

end Claim14


end PaperLib.SetTheory.Pcf
