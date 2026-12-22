module

public import PaperLib.SetTheory.IteratedProperForcing.TwoStep.Basic

/-!
# Solovay–Tennenbaum Two-Step Chain Condition, Closure Permanence, and Maximal-Antichain Names

This module establishes the Solovay–Tennenbaum chain condition and `ccc` preservation theorems for
two-step iterated forcing `Forcing.TwoStep F` (`P * Q`), two-step `ω`-closure and `κ`-closure
permanence, the maximal-antichain name construction `Forcing.MaxAntichainName P R` (providing a
canonical non-product fibered forcing family with unconditional antichain mixing and forced chain
condition), and concrete `[Nontrivial]` positive and negative witnesses.

## Main declarations

- `Forcing.TwoStep.hasChainCondition`, `Forcing.TwoStep.hasCCC`,
  `Forcing.TwoStep.hasCCC_base_of_twoStep`, `Forcing.TwoStep.isOmegaClosed`,
  `Forcing.TwoStep.isClosedBelow`
- `Forcing.IsLocalName`, `Forcing.maxAntichainNameSetoid`, `Forcing.MaxAntichainName`,
  `Forcing.MaxAntichainName.RawLe`, `Forcing.MaxAntichainName.rawLe_congr`,
  `Forcing.MaxAntichainName.instPreorder`, `Forcing.MaxAntichainName.const`,
  `Forcing.MaxAntichainName.ofAntichain`, `Forcing.MaxAntichainName.const_le_const_iff`,
  `Forcing.MaxAntichainName.const_inj`, `Forcing.MaxAntichainName.instNontrivial`,
  `Forcing.MaxAntichainName.instOrderTop`, `Forcing.MaxAntichainName.const_top`,
  `Forcing.MaxAntichainName.fiberedForcing`, `Forcing.MaxAntichainName.res_const`,
  `Forcing.MaxAntichainName.exists_const_eq_res`,
  `Forcing.MaxAntichainName.hasAntichainMixing`,
  `Forcing.MaxAntichainName.hasForcedChainCondition`,
  `Forcing.MaxAntichainName.hasForcedChainCondition_aleph_one`,
  `Forcing.MaxAntichainName.instHasCCCTwoStep`
- `Forcing.nontrivial_and_hasCCC_twoStep_maxAntichainName`,
  `Forcing.nontrivial_and_isOmegaClosed_twoStep_nat_withTop`,
  `Forcing.nontrivial_and_not_hasCCC_twoStep_of_base`,
  `Forcing.nontrivial_and_not_hasCCC_twoStep_of_fiber`,
  `Forcing.nontrivial_and_not_isOmegaClosed_twoStep_of_base`,
  `Forcing.nontrivial_and_not_isOmegaClosed_twoStep_of_fiber`
-/

@[expose] public section

open scoped Cardinal Ordinal

universe u v

namespace Forcing
namespace TwoStep

/-! ### Solovay–Tennenbaum two-step chain condition and closure permanence -/

section ChainConditionAndClosure

private lemma iSup_lt_ord_of_isRegular {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {ι : Type u} (hι : #ι < κ) {g : ι → Ordinal.{u}} (hg : ∀ i, g i < κ.ord) :
    (⨆ i, g i) < κ.ord := Ordinal.iSup_lt_of_lt_cof (hκ.cof_ord.symm ▸ hι) hg

private lemma add_one_lt_ord_of_isRegular {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {α : Ordinal.{u}} (hα : α < κ.ord) : α + 1 < κ.ord :=
  (Cardinal.isSuccLimit_ord hκ.aleph0_le).add_one_lt hα

private noncomputable def strictOrdChain (f : Ordinal.{u} → Ordinal.{u}) :
    Ordinal.{u} → Ordinal.{u} :=
  (wellFounded_lt (α := Ordinal.{u})).fix fun ξ rec ↦
    ⨆ z : ξ.ToType, f (rec (Ordinal.ToType.toOrd z).val (Ordinal.ToType.toOrd z).property)

private lemma strictOrdChain_eq (f : Ordinal.{u} → Ordinal.{u}) (ξ : Ordinal.{u}) :
    strictOrdChain f ξ = ⨆ z : ξ.ToType, f (strictOrdChain f (Ordinal.ToType.toOrd z).val) :=
  WellFounded.fix_eq _ _ ξ

private lemma strictOrdChain_lt_ord {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {f : Ordinal.{u} → Ordinal.{u}} (hf : ∀ β < κ.ord, f β < κ.ord)
    {ξ : Ordinal.{u}} (hξ : ξ < κ.ord) : strictOrdChain f ξ < κ.ord := by
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    rw [strictOrdChain_eq]
    exact iSup_lt_ord_of_isRegular hκ ((Cardinal.mk_toType ξ).trans_lt (Cardinal.lt_ord.mp hξ))
      fun z ↦ hf _ (ih _ (Ordinal.ToType.toOrd z).property
          ((Ordinal.ToType.toOrd z).property.trans hξ))

private lemma exists_maxAntichain_in_lowerSet {P : Type u} [Preorder P] {S₀ : Set P}
    (hlow : IsLowerSet S₀) :
    ∃ A ⊆ S₀, IsAntichain Compat A ∧ ∀ d ∈ S₀, ∃ a ∈ A, Compat d a := by
  obtain ⟨M, hM⟩ := exists_maxAntichain_compat (P := S₀)
  obtain ⟨hanti, hpre⟩ := isMaxAntichain_compat_iff.mp hM
  refine ⟨Subtype.val '' M, by simp, ?_, fun d hd ↦ ?_⟩
  · rw [isAntichain_compat_iff]; rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne hc
    obtain ⟨r, hra, hrb⟩ := compat_iff.mp hc
    exact isAntichain_compat_iff.mp hanti ha hb (fun h ↦ hne (congrArg Subtype.val h))
      (compat_iff.mpr ⟨⟨r, hlow hra a.property⟩, hra, hrb⟩)
  · obtain ⟨a, ha, hc⟩ := isPredense_iff.mp hpre ⟨d, hd⟩
    obtain ⟨r, hrd, hra⟩ := compat_iff.mp hc
    exact ⟨a.val, Set.mem_image_of_mem _ ha, compat_iff.mpr ⟨r.val, hrd, hra⟩⟩

/-- **Solovay–Tennenbaum Two-Step Chain Condition Theorem**: if `κ` is a regular cardinal, `P`
satisfies the `κ`-chain condition, and `F : FiberedForcing P Q` satisfies `HasAntichainMixing` and
`HasForcedChainCondition κ`, then `TwoStep F` satisfies the `κ`-chain condition. -/
theorem hasChainCondition {P : Type u} [Preorder P] {Q : P → Type u}
    [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)] {F : FiberedForcing P Q}
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) [HasChainCondition P κ]
    (hmix : F.HasAntichainMixing) (hforced : F.HasForcedChainCondition κ) :
    HasChainCondition (TwoStep F) κ where
  card_lt_of_isAntichain A hA := by
    classical
    by_contra hge
    have hle : #(κ.ord.ToType) ≤ #A := by
      rw [Cardinal.mk_toType, Cardinal.card_ord]; exact not_lt.mp hge
    obtain ⟨emb⟩ := (Cardinal.le_def _ _).mp hle
    let q : Ordinal.{u} → TwoStep F := fun α ↦
      if hα : α ∈ Set.Iio κ.ord then (emb (Ordinal.ToType.mk ⟨α, hα⟩)).val
      else (emb (Ordinal.ToType.mk ⟨0, hκ.ord_pos⟩)).val
    have hq_eq : ∀ {α : Ordinal.{u}} (hα : α < κ.ord),
        q α = (emb (Ordinal.ToType.mk ⟨α, hα⟩)).val :=
      fun {α} hα ↦ dite_eq_left (show α ∈ Set.Iio κ.ord from hα)
    have hq_mem : ∀ {α : Ordinal.{u}}, α < κ.ord → q α ∈ A :=
      fun {α} hα ↦ hq_eq hα ▸ (emb (Ordinal.ToType.mk ⟨α, hα⟩)).property
    have hq_inj : ∀ {α₁ α₂ : Ordinal.{u}} (h₁ : α₁ < κ.ord) (h₂ : α₂ < κ.ord),
        α₁ ≠ α₂ → q α₁ ≠ q α₂ := fun h₁ h₂ hne heq ↦
      hne (congrArg Subtype.val ((Ordinal.ToType.mk).injective (emb.injective
        (Subtype.ext ((hq_eq h₁).symm.trans (heq.trans (hq_eq h₂)))))))
    let W : Set P := {r : P | ∃ β < κ.ord, ∀ α, β ≤ α → α < κ.ord → ¬ Compat r (q α).fst}
    have hlow_W : IsLowerSet W := fun _ _ hle' ⟨β, hβ, hinc⟩ ↦
      ⟨β, hβ, fun α hβα hα hc ↦ hinc α hβα hα (hc.of_le_left hle')⟩
    have hnot_dense_W : ¬ IsDense W := fun hdW ↦ by
      obtain ⟨M, hMW, hM_anti, hM_meet⟩ := exists_maxAntichain_in_lowerSet hlow_W
      choose β_m hβ_m_lt hβ_m_incompat using fun m : M ↦ hMW m.property
      let β_star := ⨆ m : M, β_m m
      have hβ_star_lt : β_star < κ.ord :=
        iSup_lt_ord_of_isRegular hκ (HasChainCondition.card_lt hM_anti) hβ_m_lt
      obtain ⟨d, hd, hdW_mem⟩ := isDense_iff.mp hdW (q β_star).fst
      obtain ⟨m, hmM, hcm⟩ := hM_meet d hdW_mem
      exact hβ_m_incompat ⟨m, hmM⟩ β_star
        (le_ciSup (f := β_m) Ordinal.bddAbove_of_small ⟨m, hmM⟩)
        hβ_star_lt (hcm.symm.of_le_right hd)
    rw [isDense_iff] at hnot_dense_W; push Not at hnot_dense_W
    obtain ⟨p_star, hp_star⟩ := hnot_dense_W
    let D : Ordinal.{u} → Set P := fun β ↦
      {r : P | r ≤ p_star ∧ ∃ α, β ≤ α ∧ α < κ.ord ∧ r ≤ (q α).fst}
    have hlow_D : ∀ β, IsLowerSet (D β) := fun _ _ _ hts ⟨hsp, α, hβα, hα, hsq⟩ ↦
      ⟨hts.trans hsp, α, hβα, hα, hts.trans hsq⟩
    have hex_A : ∀ β : Ordinal.{u},
        ∃ Aβ : Set P, (∀ a ∈ Aβ, a ≤ p_star) ∧ IsAntichain Compat Aβ ∧
          (β < κ.ord → Aβ ⊆ D β ∧ ∀ r ≤ p_star, ∃ a ∈ Aβ, Compat r a) := fun β ↦ by
      by_cases hβ : β < κ.ord
      · obtain ⟨Aβ, hsub, hanti, hmeet⟩ := exists_maxAntichain_in_lowerSet (hlow_D β)
        refine ⟨Aβ, fun a ha ↦ (hsub ha).1, hanti, fun _ ↦ ⟨hsub, fun r hrp ↦ ?_⟩⟩
        have hrW : ¬ (∃ β' < κ.ord, ∀ α, β' ≤ α → α < κ.ord → ¬ Compat r (q α).fst) := hp_star r hrp
        push Not at hrW; obtain ⟨α, hβα, hαlt, hc⟩ := hrW β hβ
        obtain ⟨s, hsr, hsq⟩ := compat_iff.mp hc
        obtain ⟨a, ha, hda⟩ := hmeet s ⟨hsr.trans hrp, α, hβα, hαlt, hsq⟩
        exact ⟨a, ha, hda.of_le_left hsr⟩
      · exact ⟨∅, by simp, IsAntichain.empty, fun hlt ↦ False.elim (hβ hlt)⟩
    choose Aβ hAβ_le hAβ_anti hAβ_spec using hex_A
    have hex_idx : ∀ (β : Ordinal.{u}) (a : Aβ β),
        ∃ α : Ordinal.{u}, β < κ.ord → β ≤ α ∧ α < κ.ord ∧ a.val ≤ (q α).fst := fun β a ↦
      if hβ : β < κ.ord then
        let ⟨α, hβα, hαlt, hle_q⟩ :=
            ((hAβ_spec β hβ).1 a.property).2; ⟨α, fun _ ↦ ⟨hβα, hαlt, hle_q⟩⟩
      else ⟨0, fun hlt ↦ False.elim (hβ hlt)⟩
    choose idx hidx using hex_idx
    let stepOrd : Ordinal.{u} → Ordinal.{u} := fun β ↦ max (β + 1) (⨆ a : Aβ β, idx β a + 1)
    have hstep_lt : ∀ β < κ.ord, stepOrd β < κ.ord := fun β hβ ↦
      max_lt (add_one_lt_ord_of_isRegular hκ hβ)
        (iSup_lt_ord_of_isRegular hκ (HasChainCondition.card_lt (hAβ_anti β)) fun a ↦
          add_one_lt_ord_of_isRegular hκ (hidx β a hβ).2.1)
    let β_seq := strictOrdChain stepOrd
    have hβ_lt : ∀ {ξ : Ordinal.{u}}, ξ < κ.ord → β_seq ξ < κ.ord :=
      fun hξ ↦ strictOrdChain_lt_ord hκ hstep_lt hξ
    have hidx_lt_next : ∀ {ξ ζ : Ordinal.{u}}, ξ < ζ →
        ∀ a : Aβ (β_seq ξ), idx (β_seq ξ) a < β_seq ζ := fun {ξ ζ} hξζ a ↦ by
      let z : ζ.ToType := Ordinal.ToType.mk ⟨ξ, hξζ⟩
      have hz : (Ordinal.ToType.toOrd z).val = ξ := by simp [z]
      have hle_step : idx (β_seq ξ) a + 1 ≤ stepOrd (β_seq ξ) :=
        (le_ciSup (f := fun b : Aβ (β_seq ξ) ↦ idx (β_seq ξ) b + 1)
          Ordinal.bddAbove_of_small a).trans (le_max_right _ _)
      have hstep_le : stepOrd (β_seq ξ) ≤ β_seq ζ := by
        change stepOrd (β_seq ξ) ≤ strictOrdChain stepOrd ζ; rw [strictOrdChain_eq stepOrd ζ]
        exact hz ▸ le_ciSup
          (f := fun w : ζ.ToType ↦ stepOrd (strictOrdChain stepOrd (Ordinal.ToType.toOrd w).val))
          Ordinal.bddAbove_of_small z
      exact (Order.lt_add_one_iff.mpr le_rfl).trans_le (hle_step.trans hstep_le)
    let ξ_ord : κ.ord.ToType → Ordinal.{u} := fun u ↦ (Ordinal.ToType.toOrd u).val
    have hξ_ord_lt : ∀ u : κ.ord.ToType, ξ_ord u < κ.ord :=
        fun u ↦ (Ordinal.ToType.toOrd u).property
    have hex_z : ∀ u : κ.ord.ToType,
        ∃ z : Q p_star, ∀ a : Aβ (β_seq (ξ_ord u)),
          F.res (hAβ_le _ a.val a.property) z ≤
            F.res (hidx _ a (hβ_lt (hξ_ord_lt u))).2.2 (q (idx (β_seq (ξ_ord u)) a)).snd :=
      fun u ↦
        let βu := β_seq (ξ_ord u)
        let ⟨z, _, hz⟩ := hmix p_star ⊤ (Aβ βu) (hAβ_le βu) (hAβ_anti βu)
          (fun a ↦ F.res (hidx βu a (hβ_lt (hξ_ord_lt u))).2.2 (q (idx βu a)).snd)
          (fun _ ↦ le_top.trans_eq (F.res_top _).symm)
        ⟨z, fun a ↦ (hz a).1⟩
    choose z_fam hz_fam using hex_z
    obtain ⟨r, hrp, u₁, u₂, hne_u, hcompat_z⟩ := hforced p_star z_fam
    have hwlog : ∀ (v₁ v₂ : κ.ord.ToType), ξ_ord v₁ < ξ_ord v₂ →
        Compat (F.res hrp (z_fam v₁)) (F.res hrp (z_fam v₂)) → False := by
      intro v₁ v₂ hlt_v hc_v
      let β₁ := β_seq (ξ_ord v₁); let β₂ := β_seq (ξ_ord v₂)
      have hβ₁ : β₁ < κ.ord := hβ_lt (hξ_ord_lt v₁); have hβ₂ : β₂ < κ.ord := hβ_lt (hξ_ord_lt v₂)
      obtain ⟨a, haA₁, hca⟩ := (hAβ_spec β₁ hβ₁).2 r hrp
      obtain ⟨r₁, hr₁r, hr₁a⟩ := compat_iff.mp hca
      obtain ⟨b, hbA₂, hcb⟩ := (hAβ_spec β₂ hβ₂).2 r₁ (hr₁r.trans hrp)
      obtain ⟨r₂, hr₂r₁, hr₂b⟩ := compat_iff.mp hcb
      have hr₂r : r₂ ≤ r := hr₂r₁.trans hr₁r
      obtain ⟨w₀, hw₀₁, hw₀₂⟩ := compat_iff.mp hc_v
      let w : Q r₂ := F.res hr₂r w₀
      have hα₁_lt_α₂ : idx β₁ ⟨a, haA₁⟩ < idx β₂ ⟨b, hbA₂⟩ :=
        (hidx_lt_next hlt_v ⟨a, haA₁⟩).trans_le (hidx β₂ ⟨b, hbA₂⟩ hβ₂).1
      have hbound : ∀ (v : κ.ord.ToType) (c : Aβ (β_seq (ξ_ord v)))
          (hr₂c : r₂ ≤ c.val) (hw₀ : w₀ ≤ F.res hrp (z_fam v)),
          (⟨r₂, w⟩ : TwoStep F) ≤ q (idx (β_seq (ξ_ord v)) c) := fun v c hr₂c hw₀ ↦ by
        let βv := β_seq (ξ_ord v); have hβv : βv < κ.ord := hβ_lt (hξ_ord_lt v)
        refine ⟨hr₂c.trans (hidx βv c hβv).2.2, ?_⟩
        have h₁ : w ≤ F.res (hr₂r.trans hrp) (z_fam v) := by
          change F.res hr₂r w₀ ≤ F.res (hr₂r.trans hrp) (z_fam v)
          rw [← F.res_trans hr₂r hrp]; exact (F.res hr₂r).monotone hw₀
        have h_eq : F.res (hr₂r.trans hrp) (z_fam v) =
            F.res (hr₂c.trans (hAβ_le βv c.val c.property)) (z_fam v) := rfl
        have h₂ : F.res (hr₂r.trans hrp) (z_fam v) ≤
            F.res (hr₂c.trans (hidx βv c hβv).2.2) (q (idx βv c)).snd := by
          rw [h_eq, ← F.res_trans hr₂c (hAβ_le βv c.val c.property), ← F.res_trans hr₂c
              (hidx βv c hβv).2.2]
          exact (F.res hr₂c).monotone (hz_fam v c)
        exact h₁.trans h₂
      exact isAntichain_compat_iff.mp hA (hq_mem (hidx β₁ ⟨a, haA₁⟩ hβ₁).2.1)
        (hq_mem (hidx β₂ ⟨b, hbA₂⟩ hβ₂).2.1)
        (hq_inj (hidx β₁ ⟨a, haA₁⟩ hβ₁).2.1 (hidx β₂ ⟨b, hbA₂⟩ hβ₂).2.1 hα₁_lt_α₂.ne)
        (compat_iff.mpr ⟨⟨r₂, w⟩, hbound v₁ ⟨a, haA₁⟩ (hr₂r₁.trans hr₁a) hw₀₁,
          hbound v₂ ⟨b, hbA₂⟩ hr₂b hw₀₂⟩)
    have hne_ord : ξ_ord u₁ ≠ ξ_ord u₂ := fun heq ↦
      hne_u ((Ordinal.ToType.mk (o := κ.ord)).symm.injective (Subtype.ext heq))
    exact (lt_or_gt_of_ne hne_ord).elim (fun h ↦ hwlog u₁ u₂ h hcompat_z)
      (fun h ↦ hwlog u₂ u₁ h hcompat_z.symm)

/-- **Solovay–Tennenbaum Countable Chain Condition Theorem (`ccc`)**: if `P` satisfies `HasCCC` and
`F : FiberedForcing P Q` satisfies `HasAntichainMixing` and `HasForcedChainCondition ℵ₁`, then
`TwoStep F` satisfies `HasCCC`. -/
theorem hasCCC {P : Type u} [Preorder P] {Q : P → Type u}
    [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)] {F : FiberedForcing P Q}
    [HasCCC P] (hmix : F.HasAntichainMixing)
    (hforced : F.HasForcedChainCondition (Cardinal.aleph 1)) : HasCCC (TwoStep F) :=
  (hasChainCondition Cardinal.isRegular_aleph_one hmix hforced).hasCCC

/-- Countable chain condition descent along `TwoStep.inl`. -/
theorem hasCCC_base_of_twoStep {P : Type u} [Preorder P] {Q : P → Type v}
    [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)] (F : FiberedForcing P Q)
    [h : HasCCC (TwoStep F)] : HasCCC P where
  countable_of_isAntichain _ hS :=
    Set.countable_of_injective_of_countable_image (inl F).injective.injOn
      (@HasCCC.countable (TwoStep F) _ h _
        (hS.image (inl F) fun {_ _} hc ↦ (compat_inl_iff F).mp hc))

/-- **Two-Step `ω`-Closure Theorem**: if `P` is `ω`-closed and `F : FiberedForcing P Q` satisfies
`HasOmegaChainBounds`, then `TwoStep F` is `ω`-closed. -/
theorem isOmegaClosed {P : Type u} [Preorder P] {Q : P → Type v}
    [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)] {F : FiberedForcing P Q}
    [IsOmegaClosed P] (hbounds : F.HasOmegaChainBounds) : IsOmegaClosed (TwoStep F) where
  exists_lowerBound_nat f hf := by
    have hp_anti : Antitone (fun n : ℕ ↦ (f n).fst) := fun _ _ hmn ↦ (hf hmn).1
    obtain ⟨q, hq⟩ := IsOmegaClosed.exists_lowerBound_nat (fun n ↦ (f n).fst) hp_anti
    obtain ⟨y, hy⟩ := hbounds (fun n ↦ (f n).fst) hp_anti q hq (fun n ↦ (f n).snd)
      fun n ↦ (hf (Nat.le_succ n)).2
    exact ⟨⟨q, y⟩, fun n ↦ ⟨hq n, hy n⟩⟩

/-- **Two-Step `κ`-Closure Theorem**: if `P` is `κ`-closed and `F : FiberedForcing P Q` satisfies
`HasChainBoundsBelow κ`, then `TwoStep F` is `κ`-closed. -/
theorem isClosedBelow {P : Type u} [Preorder P] {Q : P → Type u}
    [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)] {F : FiberedForcing P Q}
    {κ : Cardinal.{u}} [IsClosedBelow P κ] (hbounds : F.HasChainBoundsBelow κ) :
    IsClosedBelow (TwoStep F) κ where
  exists_lowerBound_ord _ hγ0 hγ f hf := by
    have hp_anti : Antitone (fun α ↦ (f α).fst) := fun _ _ hαβ ↦ (hf hαβ).1
    obtain ⟨q, hq⟩ := IsClosedBelow.exists_lowerBound_ord hγ0 hγ (fun α ↦ (f α).fst) hp_anti
    obtain ⟨y, hy⟩ := hbounds hγ0 hγ (fun α ↦ (f α).fst) hp_anti q hq (fun α ↦ (f α).snd)
      fun _ _ hαβ ↦ (hf hαβ).2
    exact ⟨⟨q, y⟩, fun α ↦ ⟨hq α, hy α⟩⟩

end ChainConditionAndClosure
end TwoStep

/-! ### Maximal-antichain names and concrete `[Nontrivial]` witnesses -/

section MaxAntichainName

/-- Locally-constant dense partial valuation `f : P → Option R` below `p : P`. -/
def IsLocalName {P : Type u} [Preorder P] {R : Type v} (p : P) (f : P → Option R) : Prop :=
  (∀ ⦃s t : P⦄ {c : R}, t ≤ s → f s = some c → f t = some c) ∧
    ∀ r ≤ p, ∃ s ≤ r, ∃ c : R, f s = some c

/-- Dense local agreement setoid on locally-constant dense valuations below `p : P`. -/
def maxAntichainNameSetoid (P : Type u) [Preorder P] (R : Type v) (p : P) :
    Setoid {f : P → Option R // IsLocalName p f} where
  r x y := ∀ r ≤ p, ∃ s ≤ r, ∃ c : R, x.val s = some c ∧ y.val s = some c
  iseqv :=
    { refl x r hrp := let ⟨s, hsr, c, hs⟩ := x.property.2 r hrp; ⟨s, hsr, c, hs, hs⟩
      symm h r hrp := let ⟨s, hsr, c, hx, hy⟩ := h r hrp; ⟨s, hsr, c, hy, hx⟩
      trans {x y z} h₁ h₂ r hrp := by
        obtain ⟨s₁, hs₁r, c₁, hx₁, hy₁⟩ := h₁ r hrp
        obtain ⟨s₂, hs₂s₁, c₂, hy₂, hz₂⟩ := h₂ s₁ (hs₁r.trans hrp)
        have hc : c₂ = c₁ := Option.some.inj (hy₂.symm.trans (y.property.1 hs₂s₁ hy₁))
        exact ⟨s₂, hs₂s₁.trans hs₁r, c₂, hc ▸ x.property.1 hs₂s₁ hx₁, hz₂⟩ }

/-- Maximal-antichain forcing names over `p : P` with values in `R`, constructed as the quotient of
locally-constant dense valuations below `p` modulo dense local agreement. -/
def MaxAntichainName (P : Type u) [Preorder P] (R : Type v) (p : P) : Type (max u v) :=
  Quotient (maxAntichainNameSetoid P R p)

namespace MaxAntichainName

/-- Dense local forced inequality on `{f : P → Option R // IsLocalName p f}`. -/
def RawLe {P : Type u} [Preorder P] {R : Type v} [Preorder R] {p : P}
    (y x : {f : P → Option R // IsLocalName p f}) : Prop :=
  ∀ r ≤ p, ∃ s ≤ r, ∃ cy cx : R, y.val s = some cy ∧ x.val s = some cx ∧ cy ≤ cx

/-- Congruence of `RawLe` across `maxAntichainNameSetoid`. -/
theorem rawLe_congr {P : Type u} [Preorder P] {R : Type v} [Preorder R] {p : P}
    {y₁ y₂ x₁ x₂ : {f : P → Option R // IsLocalName p f}}
    (hy : (maxAntichainNameSetoid P R p).r y₁ y₂)
    (hx : (maxAntichainNameSetoid P R p).r x₁ x₂) : RawLe y₁ x₁ ↔ RawLe y₂ x₂ := by
  have aux : ∀ {u₁ u₂ v₁ v₂ : {f : P → Option R // IsLocalName p f}},
      (maxAntichainNameSetoid P R p).r u₁ u₂ → (maxAntichainNameSetoid P R p).r v₁ v₂ →
      RawLe u₁ v₁ → RawLe u₂ v₂ := by
    intro u₁ u₂ v₁ v₂ hu hv huv r hrp
    obtain ⟨s₁, hs₁r, cu, hu₁, hu₂⟩ := hu r hrp
    obtain ⟨s₂, hs₂s₁, cu', cv', hu₁', hv₁', hle⟩ := huv s₁ (hs₁r.trans hrp)
    obtain ⟨s₃, hs₃s₂, cv, hv₁, hv₂⟩ := hv s₂ ((hs₂s₁.trans hs₁r).trans hrp)
    have hcu : cu = cu' := Option.some.inj ((u₁.property.1 hs₂s₁ hu₁).symm.trans hu₁')
    have hcv : cv' = cv := Option.some.inj ((v₁.property.1 hs₃s₂ hv₁').symm.trans hv₁)
    exact ⟨s₃, (hs₃s₂.trans hs₂s₁).trans hs₁r, cu, cv, u₂.property.1 (hs₃s₂.trans hs₂s₁) hu₂, hv₂,
      hcu ▸ hcv ▸ hle⟩
  exact ⟨aux hy hx, aux ((maxAntichainNameSetoid P R p).symm hy)
    ((maxAntichainNameSetoid P R p).symm hx)⟩

/-- Forced-order preorder on `MaxAntichainName P R p`. -/
instance instPreorder {P : Type u} [Preorder P] {R : Type v} [Preorder R] (p : P) :
    Preorder (MaxAntichainName P R p) where
  le := Quotient.lift₂ RawLe fun _ _ _ _ hy hx ↦ propext (rawLe_congr hy hx)
  le_refl := Quotient.ind fun x r hrp ↦
    let ⟨s, hsr, c, hs⟩ := x.property.2 r hrp; ⟨s, hsr, c, c, hs, hs, le_rfl⟩
  le_trans := Quotient.ind fun z ↦ Quotient.ind fun y ↦ Quotient.ind fun x hzy hyx r hrp ↦ by
    obtain ⟨s₁, hs₁r, cz, cy₁, hz₁, hy₁, hle₁⟩ := hzy r hrp
    obtain ⟨s₂, hs₂s₁, cy₂, cx, hy₂, hx₂, hle₂⟩ := hyx s₁ (hs₁r.trans hrp)
    have hcy : cy₁ = cy₂ := Option.some.inj ((y.property.1 hs₂s₁ hy₁).symm.trans hy₂)
    exact ⟨s₂, hs₂s₁.trans hs₁r, cz, cx, z.property.1 hs₂s₁ hz₁, hx₂, hle₁.trans (hcy ▸ hle₂)⟩

/-- Constant maximal-antichain name over `p : P` taking value `c : R`. -/
def const {P : Type u} [Preorder P] {R : Type v} (p : P) (c : R) : MaxAntichainName P R p :=
  Quotient.mk'' ⟨fun _ ↦ some c, fun _ _ _ _ h ↦ h, fun r _ ↦ ⟨r, le_rfl, c, rfl⟩⟩

/-- Maximal-antichain name constructed from an explicit forcing antichain `A` predense below `p`
and an assignment `v : A → R`. -/
noncomputable def ofAntichain {P : Type u} [Preorder P] {R : Type v} {p : P}
    {A : Set P} (hanti : IsAntichain Compat A)
    (hpre : ∀ r ≤ p, ∃ a ∈ A, Compat r a) (v : A → R) : MaxAntichainName P R p := by
  classical
  let g : P → Option R := fun s ↦
    if h : ∃ a : A, s ≤ a.val then some (v (Classical.choose h)) else none
  refine Quotient.mk'' ⟨g, fun {s t c} hts hs ↦ ?_, fun r hrp ↦ ?_⟩
  · change (if h : ∃ a : A, s ≤ a.val then some (v (Classical.choose h)) else none) = some c at hs
    change (if h : ∃ a : A, t ≤ a.val then some (v (Classical.choose h)) else none) = some c
    by_cases h_s : ∃ a : A, s ≤ a.val
    · have h_t : ∃ a : A, t ≤ a.val := let ⟨a, ha⟩ := h_s; ⟨a, hts.trans ha⟩
      rw [dite_eq_left h_s] at hs; rw [dite_eq_left h_t]
      have heq : Classical.choose h_t = Classical.choose h_s := Subtype.ext
        (hanti.eq (Classical.choose h_t).property (Classical.choose h_s).property
          (compat_iff.mpr ⟨t, Classical.choose_spec h_t, hts.trans (Classical.choose_spec h_s)⟩))
      exact heq ▸ hs
    · rw [dite_eq_right h_s] at hs; cases hs
  · obtain ⟨a, ha, hc⟩ := hpre r hrp; obtain ⟨s, hsr, hsa⟩ := compat_iff.mp hc
    have hex : ∃ a' : A, s ≤ a'.val := ⟨⟨a, ha⟩, hsa⟩
    refine ⟨s, hsr, v (Classical.choose hex), ?_⟩
    change (if h : ∃ a' : A, s ≤ a'.val then some (v (Classical.choose h)) else none) = _
    rw [dite_eq_left hex]

/-- Ordering on constant maximal-antichain names over `p` agrees with the order on `R`. -/
@[simp, grind =]
theorem const_le_const_iff {P : Type u} [Preorder P] {R : Type v} [Preorder R]
    {p : P} {c₁ c₂ : R} : const p c₁ ≤ const p c₂ ↔ c₁ ≤ c₂ :=
  ⟨fun h ↦ let ⟨_, _, _, _, h₁, h₂, hle⟩ := h p le_rfl
    (Option.some.inj h₁) ▸ (Option.some.inj h₂) ▸ hle,
    fun h r _ ↦ ⟨r, le_rfl, c₁, c₂, rfl, rfl, h⟩⟩

/-- Constant maximal-antichain names over `p` are injective in their fiber value. -/
@[simp]
theorem const_inj {P : Type u} [Preorder P] {R : Type v} {p : P} {c₁ c₂ : R} :
    const p c₁ = const p c₂ ↔ c₁ = c₂ :=
  ⟨fun h ↦ let ⟨_, _, _, h₁, h₂⟩ := Quotient.exact' h p le_rfl
    (Option.some.inj h₁).trans (Option.some.inj h₂).symm, congrArg (const p)⟩

/-- `MaxAntichainName P R p` is nontrivial whenever `R` is nontrivial. -/
instance instNontrivial {P : Type u} [Preorder P] {R : Type v} [Nontrivial R] (p : P) :
    Nontrivial (MaxAntichainName P R p) :=
  let ⟨c₁, c₂, hne⟩ := exists_pair_ne R; ⟨const p c₁, const p c₂, fun h ↦ hne (const_inj.mp h)⟩

/-- Greatest element of `MaxAntichainName P R p` given by `const p ⊤`. -/
instance instOrderTop {P : Type u} [Preorder P] {R : Type v} [Preorder R] [OrderTop R] (p : P) :
    OrderTop (MaxAntichainName P R p) where
  top := const p ⊤
  le_top := Quotient.ind fun x r hrp ↦
    let ⟨s, hsr, c, hs⟩ := x.property.2 r hrp; ⟨s, hsr, c, ⊤, hs, rfl, le_top⟩

/-- The constant name at `⊤ : R` is the greatest element `⊤` of `MaxAntichainName P R p`. -/
@[simp] theorem const_top {P : Type u} [Preorder P] {R : Type v} [Preorder R] [OrderTop R]
    (p : P) : const p (⊤ : R) = ⊤ := rfl

/-- Fibered forcing family of maximal-antichain names over `P` with values in `R`. -/
def fiberedForcing (P : Type u) [Preorder P]
    (R : Type v) [Preorder R] [OrderTop R] : FiberedForcing P (MaxAntichainName P R) where
  res {_ _} h :=
    { toFun := Quotient.map' (fun x ↦ ⟨x.val, x.property.1, fun r hr ↦ x.property.2 r (hr.trans h)⟩)
        fun _ _ hx r hr ↦ hx r (hr.trans h)
      monotone' := Quotient.ind₂ fun _ _ hyx r hr ↦ hyx r (hr.trans h) }
  res_refl _ := Quotient.ind fun x ↦ Quotient.sound' fun r hr ↦
    let ⟨s, hsr, c, hs⟩ := x.property.2 r hr; ⟨s, hsr, c, hs, hs⟩
  res_trans {_ _ _} h₂ h₁ := Quotient.ind fun x ↦ Quotient.sound' fun r hr ↦
    let ⟨s, hsr, c, hs⟩ := x.property.2 r ((hr.trans h₂).trans h₁); ⟨s, hsr, c, hs, hs⟩
  res_top {_ _} _ := Quotient.sound' fun r _ ↦ ⟨r, le_rfl, ⊤, rfl, rfl⟩

/-- Restricting a constant maximal-antichain name along `p' ≤ p` yields the constant name over
`p'` with the same fiber value. -/
@[simp]
theorem res_const {P : Type u} [Preorder P] {R : Type v} [Preorder R] [OrderTop R]
    {p' p : P} (h : p' ≤ p) (c : R) : (fiberedForcing P R).res h (const p c) = const p' c :=
  Quotient.sound' fun r _ ↦ ⟨r, le_rfl, c, rfl, rfl⟩

/-- Every maximal-antichain name over `p` restricts to a constant name below some `r ≤ p`. -/
theorem exists_const_eq_res {P : Type u} [Preorder P] {R : Type v} [Preorder R] [OrderTop R]
    {p : P} (x : MaxAntichainName P R p) :
    ∃ (r : P) (hr : r ≤ p) (c : R), (fiberedForcing P R).res hr x = const r c := by
  obtain ⟨x_raw, rfl⟩ := Quotient.exists_rep x; obtain ⟨s, hsp, c, hs⟩ := x_raw.property.2 p le_rfl
  exact ⟨s, hsp, c, Quotient.sound' fun r hrs ↦ ⟨r, le_rfl, c, x_raw.property.1 hrs hs, rfl⟩⟩

/-- Maximal-antichain names `MaxAntichainName.fiberedForcing P R` unconditionally satisfy
`HasAntichainMixing` for every base preorder `P` and fiber preorder `R` with greatest element `⊤`.
-/
theorem hasAntichainMixing (P : Type u) [Preorder P] (R : Type v) [Preorder R] [OrderTop R] :
    (fiberedForcing P R).HasAntichainMixing := by
  classical
  intro p x₀ A hA hanti y₀ hy₀
  obtain ⟨x, rfl⟩ := Quotient.exists_rep x₀
  choose y hy_rep using fun a : A ↦ Quotient.exists_rep (y₀ a)
  let Br : P → R → Prop := fun s c ↦ ∃ a : A, s ≤ a.val ∧ (y a).val s = some c
  have hBr_uniq : ∀ {s : P} {c₁ c₂ : R}, Br s c₁ → Br s c₂ → c₁ = c₂ := by
    rintro s c₁ c₂ ⟨a₁, hs₁, hc₁⟩ ⟨a₂, hs₂, hc₂⟩
    obtain rfl : a₁ = a₂ :=
        Subtype.ext (hanti.eq a₁.property a₂.property (compat_iff.mpr ⟨s, hs₁, hs₂⟩))
    exact Option.some.inj (hc₁.symm.trans hc₂)
  let g : P → Option R := fun s ↦
    if hb : ∃ c, Br s c then some (Classical.choose hb)
    else if ∀ a ∈ A, ¬ Compat s a then x.val s else none
  have hg_br : ∀ {s : P} {c : R}, Br s c → g s = some c := fun hc ↦ by
    have hb : ∃ c', Br _ c' := ⟨_, hc⟩
    change (if h : ∃ c', Br _ c' then some (Classical.choose h) else _) = _
    rw [dite_eq_left hb]; exact congrArg some (hBr_uniq (Classical.choose_spec hb) hc)
  have hg_disj : ∀ {s : P}, (∀ a ∈ A, ¬ Compat s a) → g s = x.val s := fun hd ↦ by
    have hnb : ¬ ∃ c, Br _ c := fun ⟨_, a, hsa, _⟩ ↦ hd a.val a.property (compat_of_le_right hsa)
    change (if h : ∃ c', Br _ c' then _ else if ∀ a ∈ A, ¬ Compat _ a then _ else none) = _
    rw [dite_eq_right hnb, ite_eq_left hd]
  have hg_loc : IsLocalName p g := by
    refine ⟨fun {s t c} hts hs ↦ ?_, fun r hrp ↦ ?_⟩
    · by_cases hb : ∃ c', Br s c'
      · obtain ⟨c', a, hsa, hc'⟩ := hb
        exact (hg_br ⟨a, hts.trans hsa, (y a).property.1 hts hc'⟩).trans
          ((hg_br ⟨a, hsa, hc'⟩).symm.trans hs)
      · by_cases hd : ∀ a ∈ A, ¬ Compat s a
        · rw [hg_disj hd] at hs
          rw [hg_disj fun a ha hc ↦ hd a ha (hc.of_le_left hts)]; exact x.property.1 hts hs
        · change (if h : ∃ c', Br s c' then _ else if ∀ a ∈ A, ¬ Compat s a then _ else none) =
            some c at hs
          rw [dite_eq_right hb, ite_eq_right hd] at hs; cases hs
    · by_cases hm : ∃ a ∈ A, Compat r a
      · obtain ⟨a, ha, hc⟩ := hm; obtain ⟨s₁, hs₁r, hs₁a⟩ := compat_iff.mp hc
        obtain ⟨s, hss₁, c, hs⟩ := (y ⟨a, ha⟩).property.2 s₁ hs₁a
        exact ⟨s, hss₁.trans hs₁r, c, hg_br ⟨⟨a, ha⟩, hss₁.trans hs₁a, hs⟩⟩
      · push Not at hm; obtain ⟨s, hsr, c, hs⟩ := x.property.2 r hrp
        exact ⟨s, hsr, c, (hg_disj fun a ha hc ↦ hm a ha (hc.of_le_left hsr)).trans hs⟩
  refine ⟨Quotient.mk'' ⟨g, hg_loc⟩, fun r hrp ↦ ?_, fun a₀ ↦ ?_⟩
  · by_cases hm : ∃ a ∈ A, Compat r a
    · obtain ⟨a, ha, hc⟩ := hm; obtain ⟨s₁, hs₁r, hs₁a⟩ := compat_iff.mp hc
      have hy_le : RawLe (y ⟨a, ha⟩) ⟨x.val, x.property.1, fun r hr ↦ x.property.2 r (hr.trans
          (hA a ha))⟩ := by
        have h := hy₀ ⟨a, ha⟩; rwa [← hy_rep ⟨a, ha⟩] at h
      obtain ⟨s, hss₁, cy, cx, hys, hxs, hle⟩ := hy_le s₁ hs₁a
      exact ⟨s, hss₁.trans hs₁r, cy, cx, hg_br ⟨⟨a, ha⟩, hss₁.trans hs₁a, hys⟩, hxs, hle⟩
    · push Not at hm; obtain ⟨s, hsr, c, hs⟩ := x.property.2 r hrp
      exact ⟨s, hsr, c, c, (hg_disj fun a ha hc ↦ hm a ha (hc.of_le_left hsr)).trans hs, hs, le_rfl⟩
  · have h_eq : (fiberedForcing P R).res (hA a₀.val a₀.property) (Quotient.mk'' ⟨g, hg_loc⟩) =
      y₀ a₀ := by
      rw [← hy_rep a₀]; refine Quotient.sound' fun r hra₀ ↦ ?_
      obtain ⟨s, hsr, c, hys⟩ := (y a₀).property.2 r hra₀
      exact ⟨s, hsr, c, hg_br ⟨a₀, hsr.trans hra₀, hys⟩, hys⟩
    exact ⟨h_eq.le, h_eq.ge⟩

/-- When `κ` is regular, `P` satisfies `[HasChainCondition P κ]`, and `#R < κ`, maximal-antichain
names `MaxAntichainName.fiberedForcing P R` satisfy `HasForcedChainCondition κ`. -/
theorem hasForcedChainCondition {P R : Type u} [Preorder P] [Preorder R] [OrderTop R]
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) [HasChainCondition P κ] (hR : #R < κ) :
    (fiberedForcing P R).HasForcedChainCondition κ := by
  by_contra hnot; rw [FiberedForcing.hasForcedChainCondition_iff] at hnot; push Not at hnot
  obtain ⟨p, z, hincompat⟩ := hnot
  rcases isEmpty_or_nonempty R with hEmp | _
  · obtain ⟨_, _, c, -⟩ := exists_const_eq_res (z (Ordinal.ToType.mk ⟨0, hκ.ord_pos⟩))
    exact hEmp.false c
  · let Rel : {r : P // r ≤ p} → R → κ.ord.ToType → Prop :=
      fun r c ξ ↦ (fiberedForcing P R).res r.property (z ξ) = const r.val c
    have hsingle : ∀ ⦃r₁ r₂ : {r : P // r ≤ p}⦄ ⦃c : R⦄ ⦃ξ₁ ξ₂ : κ.ord.ToType⦄,
        Rel r₁ c ξ₁ → Rel r₂ c ξ₂ → ξ₁ ≠ ξ₂ → ¬ Compat r₁ r₂ := by
      intro r₁ r₂ c ξ₁ ξ₂ h₁ h₂ hne hc; obtain ⟨t, htr₁, htr₂⟩ := compat_iff.mp hc
      have htr₁' : t.val ≤ r₁.val := htr₁; have htr₂' : t.val ≤ r₂.val := htr₂
      have hres₁ : (fiberedForcing P R).res t.property (z ξ₁) = const t.val c := by
        rw [← (fiberedForcing P R).res_trans htr₁' r₁.property, h₁, res_const]
      have hres₂ : (fiberedForcing P R).res t.property (z ξ₂) = const t.val c := by
        rw [← (fiberedForcing P R).res_trans htr₂' r₂.property, h₂, res_const]
      exact hincompat t.val t.property ξ₁ ξ₂ hne (hres₁.trans hres₂.symm ▸ Compat.refl _)
    have hSubCC : HasChainCondition {r : P // r ≤ p} κ := ⟨fun A hA ↦ by
      have hinj : A.InjOn Subtype.val := fun _ _ _ _ h ↦ Subtype.ext h
      have hanti : IsAntichain Compat (Subtype.val '' A) := by
        rw [isAntichain_compat_iff]; rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩ hne hc
        obtain ⟨t, ht₁, ht₂⟩ := compat_iff.mp hc
        exact isAntichain_compat_iff.mp hA ha₁ ha₂ (fun h ↦ hne (congrArg Subtype.val h))
          (compat_iff.mpr ⟨⟨t, ht₁.trans a₁.property⟩, ht₁, ht₂⟩)
      rw [← Cardinal.mk_image_eq_of_injOn Subtype.val A hinj]
      exact HasChainCondition.card_lt hanti⟩
    have hY : κ ≤ #(κ.ord.ToType) := by rw [Cardinal.mk_toType, Cardinal.card_ord]
    obtain ⟨ξ₀, hξ₀⟩ := @exists_forall_not_rel_of_hasChainCondition
      {r : P // r ≤ p} R κ.ord.ToType _ κ hSubCC hκ hR hY Rel hsingle
    obtain ⟨r, hr, c, hc⟩ := exists_const_eq_res (z ξ₀); exact hξ₀ ⟨r, hr⟩ c hc

/-- When `P` satisfies `[HasCCC P]` and `R` is countable (`[Countable R]`), maximal-antichain names
`MaxAntichainName.fiberedForcing P R` satisfy `HasForcedChainCondition ℵ₁`. -/
theorem hasForcedChainCondition_aleph_one {P R : Type u} [Preorder P] [Preorder R] [OrderTop R]
    [HasCCC P] [Countable R] :
    (fiberedForcing P R).HasForcedChainCondition (Cardinal.aleph 1) :=
  hasForcedChainCondition Cardinal.isRegular_aleph_one
    (Cardinal.lt_aleph_one_iff.mpr (Cardinal.mk_le_aleph0_iff.mpr ‹_›))

/-- Two-step iteration of a `ccc` base preorder `P` with maximal-antichain names in any countable
preorder `R` with `⊤` satisfies `HasCCC`. -/
instance instHasCCCTwoStep {P R : Type u} [Preorder P] [Preorder R] [OrderTop R]
    [HasCCC P] [Countable R] : HasCCC (TwoStep (fiberedForcing P R)) :=
  TwoStep.hasCCC (hasAntichainMixing P R) hasForcedChainCondition_aleph_one

end MaxAntichainName
end MaxAntichainName

section Witnesses

/-- Active `[Nontrivial]` witness for Solovay–Tennenbaum `ccc` preservation: the non-product
two-step iteration of `BinaryTreeCond` with maximal-antichain names in `BinaryTreeCond` is
simultaneously `[Nontrivial]` and `ccc` (`HasCCC`). -/
theorem nontrivial_and_hasCCC_twoStep_maxAntichainName :
    Nontrivial (TwoStep (MaxAntichainName.fiberedForcing BinaryTreeCond BinaryTreeCond)) ∧
      HasCCC (TwoStep (MaxAntichainName.fiberedForcing BinaryTreeCond BinaryTreeCond)) :=
  ⟨inferInstance, inferInstance⟩

/-- Active `[Nontrivial]` witness for two-step `ω`-closure: `TwoStep (FiberedForcing.const ℕ
(WithTop ℕ))` is `[Nontrivial]` and `ω`-closed (`IsOmegaClosed`). -/
theorem nontrivial_and_isOmegaClosed_twoStep_nat_withTop :
    Nontrivial (TwoStep (FiberedForcing.const ℕ (WithTop ℕ))) ∧
      IsOmegaClosed (TwoStep (FiberedForcing.const ℕ (WithTop ℕ))) :=
  ⟨inferInstance, TwoStep.isOmegaClosed FiberedForcing.hasOmegaChainBounds_const⟩

/-- Negative `[Nontrivial]` witness when the first stage fails `ccc`: iterating `{s : Set (Set ℕ) //
s ≠ ⊥}` with `BinaryTreeCond` fails `HasCCC`. -/
theorem nontrivial_and_not_hasCCC_twoStep_of_base :
    Nontrivial (TwoStep (FiberedForcing.const {s : Set (Set ℕ) // s ≠ ⊥} BinaryTreeCond)) ∧
      ¬ HasCCC (TwoStep (FiberedForcing.const {s : Set (Set ℕ) // s ≠ ⊥} BinaryTreeCond)) := by
  have hbase := nontrivial_not_hasCCC_nonzeroPowerset_set_nat
  have : Nontrivial {s : Set (Set ℕ) // s ≠ ⊥} := hbase.1
  exact ⟨inferInstance, fun h ↦ hbase.2.1 (@TwoStep.hasCCC_base_of_twoStep _ _ _ _ _ _ h)⟩

/-- Negative `[Nontrivial]` witness when the second stage fails `ccc`: iterating `BinaryTreeCond`
with `WithTop {s : Set (Set ℕ) // s ≠ ⊥}` fails `HasCCC`. -/
theorem nontrivial_and_not_hasCCC_twoStep_of_fiber :
    Nontrivial
      (TwoStep (FiberedForcing.const BinaryTreeCond (WithTop {s : Set (Set ℕ) // s ≠ ⊥}))) ∧
    ¬ HasCCC
      (TwoStep (FiberedForcing.const BinaryTreeCond (WithTop {s : Set (Set ℕ) // s ≠ ⊥}))) := by
  refine ⟨inferInstance, fun hccc ↦ not_hasCCC_nonzeroPowerset_set_nat ⟨fun A hA ↦ ?_⟩⟩
  let e : {s : Set (Set ℕ) // s ≠ ⊥} →
      TwoStep (FiberedForcing.const BinaryTreeCond (WithTop {s : Set (Set ℕ) // s ≠ ⊥})) :=
    fun u ↦ ⟨⊤, (u : WithTop {s : Set (Set ℕ) // s ≠ ⊥})⟩
  have he_inj : Function.Injective e := fun _ _ h ↦ WithTop.coe_injective (congrArg TwoStep.snd h)
  have hanti : IsAntichain Compat (e '' A) := by
    rw [isAntichain_compat_iff]; rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ hne hc
    obtain ⟨⟨_, w⟩, ⟨_, hw₁⟩, ⟨_, hw₂⟩⟩ := compat_iff.mp hc
    change w ≤ (u₁ : WithTop _) at hw₁; change w ≤ (u₂ : WithTop _) at hw₂
    obtain ⟨v, rfl⟩ := WithTop.ne_top_iff_exists.mp
      (ne_of_lt (lt_of_le_of_lt hw₁ (WithTop.coe_lt_top u₁)))
    exact isAntichain_compat_iff.mp hA hu₁ hu₂ (fun h ↦ hne (congrArg e h))
      (compat_iff.mpr ⟨v, WithTop.coe_le_coe.mp hw₁, WithTop.coe_le_coe.mp hw₂⟩)
  exact Set.countable_of_injective_of_countable_image he_inj.injOn
    (@HasCCC.countable _ _ hccc _ hanti)

/-- Negative `[Nontrivial]` witness when the first stage fails `ω`-closure: iterating
`BinaryTreeCond` with `WithTop ℕ` fails `IsOmegaClosed`. -/
theorem nontrivial_and_not_isOmegaClosed_twoStep_of_base :
    Nontrivial (TwoStep (FiberedForcing.const BinaryTreeCond (WithTop ℕ))) ∧
      ¬ IsOmegaClosed (TwoStep (FiberedForcing.const BinaryTreeCond (WithTop ℕ))) := by
  refine ⟨inferInstance, fun hclosed ↦ not_isOmegaClosed_binaryTreeCond ⟨fun f hf ↦ ?_⟩⟩
  obtain ⟨q, hq⟩ := hclosed.exists_lowerBound_nat
    (fun n ↦ TwoStep.inl (FiberedForcing.const BinaryTreeCond (WithTop ℕ)) (f n))
    (fun _ _ hmn ↦ (TwoStep.inl _).monotone (hf hmn))
  exact ⟨q.fst, fun n ↦ (hq n).1⟩

/-- Negative `[Nontrivial]` witness when the second stage fails `ω`-closure: iterating `ℕ` (which
is `ω`-closed) with `BinaryTreeCond` fails `IsOmegaClosed`. -/
theorem nontrivial_and_not_isOmegaClosed_twoStep_of_fiber :
    Nontrivial (TwoStep (FiberedForcing.const ℕ BinaryTreeCond)) ∧
      ¬ IsOmegaClosed (TwoStep (FiberedForcing.const ℕ BinaryTreeCond)) := by
  refine ⟨inferInstance, fun hclosed ↦ not_isOmegaClosed_binaryTreeCond ⟨fun f hf ↦ ?_⟩⟩
  obtain ⟨q, hq⟩ := hclosed.exists_lowerBound_nat
    (fun n ↦ (⟨0, f n⟩ : TwoStep (FiberedForcing.const ℕ BinaryTreeCond)))
    (fun _ _ hmn ↦ ⟨le_rfl, hf hmn⟩)
  exact ⟨q.snd, fun n ↦ (hq n).2⟩

end Witnesses
end Forcing
