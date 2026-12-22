module

public import PaperLib.SetTheory.CumulativeHierarchy.ElementarySubmodel

import Mathlib.ModelTheory.Skolem

/-!
# Continuous Elementary Chains in $H(\Theta)$ and Chain Exhaustion

This module develops downward Löwenheim–Skolem existence inside $H(\Theta)$
(`ZFSet.hereditarilyLt`), continuous increasing elementary chains
(`ZFSet.IsContinuousElementaryChain`), chain exhaustion (`ZFSet.existsUnique_lt_mem_succ_sdiff`),
and concrete non-vacuity and sharpness benchmarks on genuine ZFC sets `ZFSet.{u}` in
`FirstOrder.Language.setTheory`.

## Main declarations

* `ZFSet.mem_hereditarilyLt_of_subset_of_card_lt`: for regular `Θ`, every subset `S ⊆ H_ Θ` of
  cardinality `< Θ` belongs to `H_ Θ`.
* `ZFSet.exists_isElementarySubmodel_hereditarilyLt_card_eq`: downward Löwenheim–Skolem in `H_ Θ`
  yielding an elementary submodel `ℰ ≺ H_ Θ` of exact cardinality `μ` containing a given `seed`.
* `ZFSet.IsContinuousElementaryChain`, `ZFSet.isContinuousElementaryChain_def`: continuous
  increasing elementary chain of length `κ.ord` in `H_ Θ` seeded by `x` with step cardinality `lam`.
* `ZFSet.exists_isContinuousElementaryChain`: transfinite construction of continuous elementary
  chains for all regular `Θ > κ > lam ≥ ℵ₀` and `x ∈ H_ Θ`.
* `ZFSet.existsUnique_lt_mem_succ_sdiff`: chain exhaustion showing every element of a set
  `U ∈ ℰ 1` of cardinality `κ` enters at a unique successor step `ℰ (α + 1) \ ℰ α` (`α < κ.ord`).
* `ZFSet.exists_proper_countable_elementarySubmodel_aleph_one`,
  `ZFSet.exists_isContinuousElementaryChain_aleph_two`,
  `ZFSet.exists_big_set_and_maximal_disjoint_witness`: concrete non-vacuity and sharpness
  benchmarks in `H_ ℵ₁` and `H_ ℵ₂`.

## References

* Nathan Bowler, Attila Joó, *Circuit-partition of infinite matroids*, arXiv:2406.12811 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u

namespace ZFSet

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal

/-! ### 1. Downward Löwenheim–Skolem in `H_ Θ` and continuous elementary chains -/

section ContinuousChain

/-- When `Θ` is regular, every subset `S ⊆ H_ Θ` of cardinality `< Θ` belongs to `H_ Θ`. -/
theorem mem_hereditarilyLt_of_subset_of_card_lt {Θ : Cardinal.{u}} (hΘ : Θ.IsRegular)
    {S : ZFSet.{u}} (hsub : S ⊆ H_ Θ) (hcard : S.card < Θ) : S ∈ H_ Θ :=
  (mem_hereditarilyLt_iff_hereditarily hΘ).mpr <|
    hereditarily_iff.mpr ⟨hcard, fun _ hy ↦ hereditarily_card_lt_of_mem_hereditarilyLt (hsub hy)⟩

/-- **Downward Löwenheim–Skolem in `H_ Θ`**: for `ℵ₀ ≤ μ < Θ` and any `seed ⊆ H_ Θ` with
`seed.card ≤ μ`, there exists `ℰ ≺ H_ Θ` with `seed ⊆ ℰ` and `ℰ.card = μ`. -/
theorem exists_isElementarySubmodel_hereditarilyLt_card_eq {Θ μ : Cardinal.{u}}
    (hμ : Cardinal.aleph0 ≤ μ) (hμΘ : μ < Θ) {seed : ZFSet.{u}}
    (hsub : seed ⊆ H_ Θ) (hcard : seed.card ≤ μ) :
    ∃ ℰ : ZFSet.{u}, IsElementarySubmodel ℰ (H_ Θ) ∧ seed ⊆ ℰ ∧ ℰ.card = μ := by
  let s : Set (H_ Θ).toSubstructure := {y : (H_ Θ).toSubstructure | y.val ∈ seed}
  have hs_mk : #s = Cardinal.lift.{u + 1, u} seed.card := by
    rw [← ZFSet.cardinalMk_coe_sort]
    exact Cardinal.mk_congr
      { toFun := fun y ↦ ⟨y.val.val, y.property⟩
        invFun := fun z ↦ ⟨⟨z.val, hsub z.property⟩, z.property⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl), right_inv := fun _ ↦ Subtype.ext rfl }
  have hΘ_le : Θ ≤ (H_ Θ).card := by
    have hsub_ord : Θ.ord.toZFSet ⊆ H_ Θ := fun z hz ↦ by
      obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
      rw [mem_hereditarilyLt_iff, transitiveClosure_toZFSet, Ordinal.card_toZFSet]
      exact Cardinal.lt_ord.mp hβ
    simpa [Ordinal.card_toZFSet, Cardinal.card_ord] using card_mono hsub_ord
  have h1 : Cardinal.aleph0 ≤ Cardinal.lift.{u + 1, u} μ := by
    simpa using Cardinal.lift_le.{u + 1, u}.mpr hμ
  have h2 : Cardinal.lift.{u + 1} #s ≤ Cardinal.lift.{u + 1} (Cardinal.lift.{u + 1, u} μ) := by
    rw [hs_mk, Cardinal.lift_id, Cardinal.lift_id, Cardinal.lift_le]; exact hcard
  have h3 : Cardinal.lift.{u + 1} Language.setTheory.card ≤
      Cardinal.lift.{0} (Cardinal.lift.{u + 1, u} μ) := by
    rw [setTheory.card_eq_one, Cardinal.lift_one, Cardinal.lift_id'.{0, u + 1}]
    exact Cardinal.one_le_aleph0.trans h1
  have h4 : Cardinal.lift.{u + 1} (Cardinal.lift.{u + 1, u} μ) ≤
      Cardinal.lift.{u + 1} #((H_ Θ).toSubstructure) := by
    rw [cardinalMk_toSubstructure, Cardinal.lift_id, Cardinal.lift_id, Cardinal.lift_le]
    exact hμΘ.le.trans hΘ_le
  obtain ⟨S, hsS, hScard⟩ := FirstOrder.Language.exists_elementarySubstructure_card_eq
    Language.setTheory s (Cardinal.lift.{u + 1, u} μ) h1 h2 h3 h4
  rw [Cardinal.lift_id, Cardinal.lift_id] at hScard
  exact ⟨ofElementarySubstructure S, isElementarySubmodel_ofElementarySubstructure S,
    fun z hz ↦ (mem_ofElementarySubstructure_iff S).mpr ⟨hsub hz, hsS hz⟩,
    card_ofElementarySubstructure_eq S hScard⟩

/-- Predicate characterizing a continuous increasing chain `ℰ : Ordinal.{u} → ZFSet.{u}` of
length `κ.ord` of elementary submodels of `H_ Θ` seeded by `x` with step cardinality `lam`. -/
def IsContinuousElementaryChain (Θ κ lam : Cardinal.{u}) (x : ZFSet.{u})
    (ℰ : Ordinal.{u} → ZFSet.{u}) : Prop :=
  ℰ 0 = ∅ ∧
  (∀ α, 1 ≤ α → α < κ.ord → IsElementarySubmodel (ℰ α) (H_ Θ)) ∧
  (∀ α β, α ≤ β → β < κ.ord → ℰ α ⊆ ℰ β) ∧
  (∀ δ, Order.IsSuccLimit δ → δ < κ.ord → ∀ z, z ∈ ℰ δ ↔ ∃ α < δ, z ∈ ℰ α) ∧
  x ∈ ℰ 1 ∧
  (∀ α < κ.ord, ℰ α ∈ H_ Θ ∧ (ℰ α).card.ord.toZFSet ∪ {ℰ α} ⊆ ℰ (α + 1)) ∧
  (∀ α < κ.ord, (ℰ α).card = α.card * lam) ∧
  (∀ α < κ.ord, (ℰ α).card.ord.toZFSet ⊆ ℰ α)

/-- Definitional unfolding of `ZFSet.IsContinuousElementaryChain`. -/
theorem isContinuousElementaryChain_def (Θ κ lam : Cardinal.{u}) (x : ZFSet.{u})
    (ℰ : Ordinal.{u} → ZFSet.{u}) :
    IsContinuousElementaryChain Θ κ lam x ℰ =
      (ℰ 0 = ∅ ∧
      (∀ α, 1 ≤ α → α < κ.ord → IsElementarySubmodel (ℰ α) (H_ Θ)) ∧
      (∀ α β, α ≤ β → β < κ.ord → ℰ α ⊆ ℰ β) ∧
      (∀ δ, Order.IsSuccLimit δ → δ < κ.ord → ∀ z, z ∈ ℰ δ ↔ ∃ α < δ, z ∈ ℰ α) ∧
      x ∈ ℰ 1 ∧
      (∀ α < κ.ord, ℰ α ∈ H_ Θ ∧ (ℰ α).card.ord.toZFSet ∪ {ℰ α} ⊆ ℰ (α + 1)) ∧
      (∀ α < κ.ord, (ℰ α).card = α.card * lam) ∧
      (∀ α < κ.ord, (ℰ α).card.ord.toZFSet ⊆ ℰ α)) := rfl

private lemma one_add_lt_of_isSuccLimit {δ ξ : Ordinal.{u}} (hlim : Order.IsSuccLimit δ)
    (hξ : ξ < δ) : 1 + ξ < δ := by
  rcases lt_or_ge ξ Ordinal.omega0 with hfin | hinf
  · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hfin
    have hlt : (1 : Ordinal.{u}) + (n : Ordinal.{u}) < Ordinal.omega0 := by
      simpa [Nat.cast_add] using Ordinal.natCast_lt_omega0 (1 + n)
    exact hlt.trans_le (Ordinal.omega0_le_of_isSuccLimit hlim)
  · rwa [Ordinal.one_add_of_omega0_le hinf]

private lemma card_succ_mul_eq {α : Ordinal.{u}} {lam : Cardinal.{u}}
    (h1 : 1 ≤ α) (hlam : Cardinal.aleph0 ≤ lam) : (α + 1).card * lam = α.card * lam := by
  have h1c : (1 : Cardinal.{u}) ≤ α.card := by
    simpa [Ordinal.card_one] using Ordinal.card_le_card h1
  have hlam_le : lam ≤ α.card * lam := by simpa using mul_le_mul' h1c le_rfl
  rw [Ordinal.card_add, Ordinal.card_one, add_mul, one_mul,
    Cardinal.add_eq_max (hlam.trans hlam_le), max_eq_left hlam_le]

private lemma le_ordinalHeight_one_add {Θ : Cardinal.{u}} {δ : Ordinal.{u}}
    (hlim : Order.IsSuccLimit δ) {ℰ : Ordinal.{u} → ZFSet.{u}}
    (helem : ∀ α, 1 ≤ α → α < δ → IsElementarySubmodel (ℰ α) (H_ Θ))
    (hmono : ∀ α β, α ≤ β → β < δ → ℰ α ⊆ ℰ β)
    (hmem_succ : ∀ α < δ, ℰ α ∈ ℰ (α + 1)) : ∀ ξ < δ, ξ.toZFSet ∈ ℰ (1 + ξ + 1) := by
  let T : Ordinal.{u} → ZFSet.{u} := fun α ↦ (ℰ α).sep fun y ↦ y.IsOrdinal ∧ y ⊆ ℰ α
  let γ : Ordinal.{u} → Ordinal.{u} := fun α ↦ (T α).rank
  have hT_props : ∀ α, 1 ≤ α → α < δ → (γ α).toZFSet = T α ∧ T α ⊆ ℰ α ∧ T α ∈ ℰ (α + 1) := by
    intro α h1 hα
    have hE' := helem (α + 1) (h1.trans (Order.le_succ α)) (hlim.add_one_lt hα)
    have hmem := hmem_succ α hα
    have hord : (T α).IsOrdinal := isOrdinal_iff_forall_mem_isOrdinal.mpr
      ⟨fun y hy z hz ↦ let ⟨_, hyord, hysub⟩ := mem_sep.mp hy
          mem_sep.mpr ⟨hysub hz, hyord.mem hz, (hyord.subset_of_mem hz).trans hysub⟩,
        fun _ hy ↦ (mem_sep.mp hy).2.1⟩
    have hsub_def : (submodelSubstructure (H_ Θ) (ℰ (α + 1)) : Set (H_ Θ).toSubstructure).Definable
        Language.setTheory {v : Fin 1 → (H_ Θ).toSubstructure | (v 0).val ⊆ ℰ α} := by
      refine definable_of_iff (fun v ↦ ?_)
        (definable_ball_mem 0 (definable_mem_const (Fin.last 1) (hE'.subset hmem) hmem))
      simp only [Set.mem_ofPred_eq, Fin.snoc_last, subset_def]
    exact ⟨hord.toZFSet_rank_eq, sep_subset,
      hE'.sep_mem_of_definable hmem (definable_and (definable_isOrdinal 0) hsub_def)⟩
  have hγ_strict : ∀ α β, 1 ≤ α → α < β → β < δ → γ α < γ β := by
    intro α β h1 hαβ hβ
    obtain ⟨hγα, hTα_sub, hTα_mem⟩ := hT_props α h1 (hαβ.trans hβ)
    obtain ⟨hγβ, _, _⟩ := hT_props β (h1.trans hαβ.le) hβ
    have hmem : (γ α).toZFSet ∈ (γ β).toZFSet := by
      rw [hγα, hγβ]
      exact mem_sep.mpr ⟨hmono (α + 1) β (Order.succ_le_of_lt hαβ) hβ hTα_mem,
        hγα ▸ isOrdinal_toZFSet (γ α), hTα_sub.trans (hmono α β hαβ.le hβ)⟩
    exact Ordinal.toZFSet_mem_toZFSet_iff.mp hmem
  have hle_γ : ∀ η < δ, η ≤ γ (1 + η) := fun η ↦ by
    induction η using WellFoundedLT.induction with
    | ind η ih =>
        intro hη; refine le_of_forall_lt fun ζ hζη ↦ (ih ζ hζη (hζη.trans hη)).trans_lt ?_
        exact hγ_strict (1 + ζ) (1 + η) le_self_add
          ((add_lt_add_iff_left (1 : Ordinal.{u})).mpr hζη) (one_add_lt_of_isSuccLimit hlim hη)
  intro ξ hξ
  have h1ξ1_lt : 1 + ξ + 1 < δ := hlim.add_one_lt (one_add_lt_of_isSuccLimit hlim hξ)
  have hξ_lt : ξ < γ (1 + ξ + 1) := by
    have h1 := hle_γ (ξ + 1) (hlim.add_one_lt hξ)
    rw [← add_assoc] at h1; exact (Order.lt_add_one_iff.mpr le_rfl).trans_le h1
  obtain ⟨hγ_eq, hsub, _⟩ := hT_props (1 + ξ + 1) (le_self_add.trans (Order.le_succ _)) h1ξ1_lt
  exact hsub (hγ_eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hξ_lt)

private noncomputable def nextElemModel (Θ μ : Cardinal.{u}) (seed : ZFSet.{u}) : ZFSet.{u} :=
  @dite _ (Cardinal.aleph0 ≤ μ ∧ μ < Θ ∧ seed ⊆ H_ Θ ∧ seed.card ≤ μ) (Classical.dec _)
    (fun h ↦ Classical.choose
      (exists_isElementarySubmodel_hereditarilyLt_card_eq h.1 h.2.1 h.2.2.1 h.2.2.2))
    (fun _ ↦ ∅)

private lemma nextElemModel_spec {Θ μ : Cardinal.{u}} {seed : ZFSet.{u}}
    (hμ : Cardinal.aleph0 ≤ μ) (hμΘ : μ < Θ) (hsub : seed ⊆ H_ Θ) (hcard : seed.card ≤ μ) :
    IsElementarySubmodel (nextElemModel Θ μ seed) (H_ Θ) ∧
      seed ⊆ nextElemModel Θ μ seed ∧ (nextElemModel Θ μ seed).card = μ := by
  have h : Cardinal.aleph0 ≤ μ ∧ μ < Θ ∧ seed ⊆ H_ Θ ∧ seed.card ≤ μ := ⟨hμ, hμΘ, hsub, hcard⟩
  simpa [nextElemModel, dite_eq_left h] using
    Classical.choose_spec (exists_isElementarySubmodel_hereditarilyLt_card_eq hμ hμΘ hsub hcard)

private noncomputable def chainStep (Θ lam : Cardinal.{u}) (x : ZFSet.{u})
    (α : Ordinal.{u}) (f : ∀ γ < α, ZFSet.{u}) : ZFSet.{u} :=
  @dite _ (α = 0) (Classical.dec _) (fun _ ↦ ∅) fun _ ↦
    @dite _ (α = 1) (Classical.dec _)
      (fun _ ↦ nextElemModel Θ lam ({x} ∪ lam.ord.toZFSet)) fun _ ↦
      @dite _ (Order.IsSuccLimit α) (Classical.dec _)
        (fun _ ↦ ⋃ i : α.ToType, f i.toOrd.val (Set.mem_Iio.mp i.toOrd.property)) fun _ ↦
        @dite _ (∃ β, α = β + 1) (Classical.dec _)
          (fun hs ↦
            let β := Classical.choose hs
            let hβ : β < α := (Classical.choose_spec hs).symm ▸ Order.lt_add_one_iff.mpr le_rfl
            let Eprev := f β hβ
            nextElemModel Θ (α.card * lam) (Eprev ∪ Eprev.card.ord.toZFSet ∪ {Eprev}))
          (fun _ ↦ ∅)

private noncomputable def chainRec (Θ lam : Cardinal.{u}) (x : ZFSet.{u}) :
    Ordinal.{u} → ZFSet.{u} := WellFoundedLT.fix (chainStep Θ lam x)

private lemma chainRec_zero (Θ lam : Cardinal.{u}) (x : ZFSet.{u}) :
    chainRec Θ lam x 0 = ∅ := by rw [chainRec, WellFoundedLT.fix_eq, chainStep]; simp

private lemma chainRec_one (Θ lam : Cardinal.{u}) (x : ZFSet.{u}) :
    chainRec Θ lam x 1 = nextElemModel Θ lam ({x} ∪ lam.ord.toZFSet) := by
  rw [chainRec, WellFoundedLT.fix_eq, chainStep]; simp

private lemma chainRec_of_isSuccLimit (Θ lam : Cardinal.{u}) (x : ZFSet.{u})
    {δ : Ordinal.{u}} (hδ : Order.IsSuccLimit δ) :
    chainRec Θ lam x δ = ⋃ i : δ.ToType, chainRec Θ lam x i.toOrd.val := by
  have h0 : δ ≠ 0 := hδ.ne_bot
  have h1 : δ ≠ 1 := fun h ↦ Order.not_isSuccLimit_succ (0 : Ordinal.{u})
    (by simpa [Order.succ_eq_add_one, h] using hδ)
  rw [chainRec, WellFoundedLT.fix_eq, chainStep]; simp [h0, h1, hδ]

private lemma chainRec_succ_of_one_le (Θ lam : Cardinal.{u}) (x : ZFSet.{u})
    {β : Ordinal.{u}} (hβ : 1 ≤ β) :
    chainRec Θ lam x (β + 1) =
      nextElemModel Θ ((β + 1).card * lam)
        (chainRec Θ lam x β ∪ (chainRec Θ lam x β).card.ord.toZFSet ∪ {chainRec Θ lam x β}) := by
  have h1lt : (1 : Ordinal.{u}) < β + 1 := hβ.trans_lt (Order.lt_add_one_iff.mpr le_rfl)
  have h0 : β + 1 ≠ 0 := (zero_lt_one.trans h1lt).ne'; have h1 : β + 1 ≠ 1 := h1lt.ne'
  have hlim : ¬ Order.IsSuccLimit (β + 1) := by
    rw [← Order.succ_eq_add_one]; exact Order.not_isSuccLimit_succ β
  have hs : ∃ γ : Ordinal.{u}, β + 1 = γ + 1 := ⟨β, rfl⟩
  have hch : Classical.choose hs = β := by
    have hspec : Order.succ β = Order.succ (Classical.choose hs) := by
      have hc := Classical.choose_spec hs
      rw [Order.succ_eq_add_one, Order.succ_eq_add_one]; exact hc
    exact (Order.succ_injective hspec).symm
  rw [chainRec, WellFoundedLT.fix_eq, chainStep]
  simp only [h0, h1, hlim, dite_false, dite_true, hs]
  change nextElemModel Θ ((β + 1).card * lam)
    (chainRec Θ lam x (Classical.choose hs) ∪
      (chainRec Θ lam x (Classical.choose hs)).card.ord.toZFSet ∪
      {chainRec Θ lam x (Classical.choose hs)}) =
    nextElemModel Θ ((β + 1).card * lam)
      (chainRec Θ lam x β ∪ (chainRec Θ lam x β).card.ord.toZFSet ∪ {chainRec Θ lam x β})
  rw [hch]

private lemma isElementarySubmodel_iUnion_chain {Θ : Cardinal.{u}} {δ : Ordinal.{u}}
    (hlim : Order.IsSuccLimit δ) {ℰ : Ordinal.{u} → ZFSet.{u}}
    (helem : ∀ α, 1 ≤ α → α < δ → IsElementarySubmodel (ℰ α) (H_ Θ))
    (hmono : ∀ α β, α ≤ β → β < δ → ℰ α ⊆ ℰ β) :
    IsElementarySubmodel (⋃ i : δ.ToType, ℰ i.toOrd.val) (H_ Θ) := by
  let U : ZFSet.{u} := ⋃ i : δ.ToType, ℰ i.toOrd.val
  have h1lt : (1 : Ordinal.{u}) < δ := by simpa using hlim.add_one_lt hlim.bot_lt
  have hU_sub : U ⊆ H_ Θ := fun z hz ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    rcases eq_or_lt_of_le (show (0 : Ordinal.{u}) ≤ i.toOrd.val from zero_le) with h0 | hpos
    · exact (helem 1 le_rfl h1lt).subset
        (hmono i.toOrd.val 1 (h0.symm ▸ (zero_le : (0 : Ordinal.{u}) ≤ 1)) h1lt hi)
    · have h1i : (1 : Ordinal.{u}) ≤ i.toOrd.val := by
        simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt hpos
      exact (helem i.toOrd.val h1i i.toOrd.property).subset hi
  refine isElementarySubmodel_iff.mpr
    ⟨hU_sub, Substructure.isElementary_of_exists _ fun n φ x a hφ ↦ ?_⟩
  have hex : ∀ j : Fin n, ∃ α < δ, (x j : ZFSet.{u}) ∈ ℰ α := fun j ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (mem_submodelSubstructure_iff.mp (x j).property)
    exact ⟨i.toOrd.val, i.toOrd.property, hi⟩
  choose αs hαs_lt hαs_mem using hex
  have hmax_ex : ∀ m (f : Fin m → Ordinal.{u}), (∀ j, f j < δ) →
      ∃ γ < δ, 1 ≤ γ ∧ ∀ j, f j ≤ γ := fun m ↦ by
    induction m with
    | zero => exact fun _ _ ↦ ⟨1, h1lt, le_rfl, fun j ↦ Fin.elim0 j⟩
    | succ m ih =>
        intro f hf
        obtain ⟨γ, hγ, h1, hle⟩ := ih (f ∘ Fin.castSucc) (fun j ↦ hf (Fin.castSucc j))
        exact ⟨max γ (f (Fin.last m)), max_lt hγ (hf (Fin.last m)), h1.trans (le_max_left _ _),
          Fin.lastCases (le_max_right _ _) fun j ↦ (hle j).trans (le_max_left _ _)⟩
  obtain ⟨γ, hγ_lt, h1γ, hαs_le⟩ := hmax_ex n αs hαs_lt
  let E := (helem γ h1γ hγ_lt).toElementarySubstructure
  let xE : Fin n → E := fun j ↦ ⟨(x j).val, hmono (αs j) γ (hαs_le j) hγ_lt (hαs_mem j)⟩
  have hx_eq : E.subtype ∘ xE =
      ((↑) : submodelSubstructure (H_ Θ) U → (H_ Θ).toSubstructure) ∘ x := rfl
  have hexM : φ.ex.Realize (E.subtype ∘ Empty.elim) (E.subtype ∘ xE) :=
    BoundedFormula.realize_ex.mpr ⟨a, by
      rw [hx_eq]; rwa [Subsingleton.elim (E.subtype ∘ Empty.elim) default]⟩
  obtain ⟨c, hc⟩ :=
    BoundedFormula.realize_ex.mp ((E.subtype.map_boundedFormula φ.ex Empty.elim xE).mp hexM)
  have hcM := (E.subtype.map_boundedFormula φ Empty.elim (Fin.snoc xE c)).mpr hc
  rw [Fin.comp_snoc, hx_eq] at hcM
  have hcγ : (c.val : ZFSet.{u}) ∈ ℰ γ := c.property
  have hcU : (c.val : ZFSet.{u}) ∈ U :=
    mem_iUnion.mpr ⟨Ordinal.ToType.mk ⟨γ, Set.mem_Iio.mpr hγ_lt⟩,
      by simpa [Ordinal.ToType.mk.symm_apply_apply] using hcγ⟩
  exact ⟨⟨c.val, hcU⟩, by rwa [Subsingleton.elim default (E.subtype ∘ Empty.elim)]⟩

private lemma chainRec_one_step {Θ κ lam : Cardinal.{u}} {x : ZFSet.{u}}
    (hlam : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) (hκΘ : κ < Θ) (hx : x ∈ H_ Θ) :
    IsElementarySubmodel (chainRec Θ lam x 1) (H_ Θ) ∧
      ({x} ∪ lam.ord.toZFSet) ⊆ chainRec Θ lam x 1 ∧ (chainRec Θ lam x 1).card = lam := by
  have hseed_sub : ({x} ∪ lam.ord.toZFSet : ZFSet.{u}) ⊆ H_ Θ := fun z hz ↦ by
    rcases mem_union.mp hz with hz | hz
    · exact mem_singleton.mp hz ▸ hx
    · obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
      rw [mem_hereditarilyLt_iff, transitiveClosure_toZFSet, Ordinal.card_toZFSet]
      exact (Cardinal.lt_ord.mp hβ).trans (hlamκ.trans hκΘ)
  have hseed_card : ({x} ∪ lam.ord.toZFSet : ZFSet.{u}).card ≤ lam := card_union_le.trans <| by
    rw [card_singleton, Ordinal.card_toZFSet, Cardinal.card_ord, add_comm,
      Cardinal.add_eq_max hlam, max_eq_left (Cardinal.one_le_aleph0.trans hlam)]
  simpa [chainRec_one] using nextElemModel_spec hlam (hlamκ.trans hκΘ) hseed_sub hseed_card

private lemma chainRec_limit_card_and_ord {Θ lam : Cardinal.{u}} {x : ZFSet.{u}}
    {δ : Ordinal.{u}} (hlam : Cardinal.aleph0 ≤ lam) (hlim : Order.IsSuccLimit δ)
    (helem : ∀ β, 1 ≤ β → β < δ → IsElementarySubmodel (chainRec Θ lam x β) (H_ Θ))
    (hmono : ∀ β₁ β₂, β₁ ≤ β₂ → β₂ < δ → chainRec Θ lam x β₁ ⊆ chainRec Θ lam x β₂)
    (hcard : ∀ β < δ, (chainRec Θ lam x β).card = β.card * lam)
    (hord1 : lam.ord.toZFSet ⊆ chainRec Θ lam x 1)
    (hmem_succ : ∀ β < δ, chainRec Θ lam x β ∈ chainRec Θ lam x (β + 1)) :
    (chainRec Θ lam x δ).card = δ.card * lam ∧
      (chainRec Θ lam x δ).card.ord.toZFSet ⊆ chainRec Θ lam x δ := by
  have hδdef := chainRec_of_isSuccLimit Θ lam x hlim
  have hδ_mono : ∀ β < δ, chainRec Θ lam x β ⊆ chainRec Θ lam x δ := fun β hβ z hz ↦ by
    rw [hδdef, mem_iUnion]
    exact ⟨Ordinal.ToType.mk ⟨β, hβ⟩, by simpa [Ordinal.ToType.mk.symm_apply_apply] using hz⟩
  have hδ_inf : Cardinal.aleph0 ≤ δ.card := by
    simpa [Ordinal.card_omega0] using Ordinal.card_le_card (Ordinal.omega0_le_of_isSuccLimit hlim)
  have hcard_le : (chainRec Θ lam x δ).card ≤ δ.card * lam := by
    rw [hδdef]; refine (Cardinal.lift_id _ ▸ lift_card_iUnion_le_sum_card.{u, u}).trans ?_
    have hterm : ∀ i : δ.ToType, (chainRec Θ lam x i.toOrd.val).card ≤ δ.card * lam := fun i ↦
      (hcard i.toOrd.val i.toOrd.property).le.trans
        (mul_le_mul' (Ordinal.card_le_card i.toOrd.property.le) le_rfl)
    calc (Cardinal.sum fun i : δ.ToType ↦ (chainRec Θ lam x i.toOrd.val).card)
        ≤ Cardinal.sum fun _ : δ.ToType ↦ δ.card * lam := Cardinal.sum_le_sum _ _ hterm
      _ = #δ.ToType * (δ.card * lam) := by simp
      _ = (δ.card * δ.card) * lam := by rw [Cardinal.mk_toType, mul_assoc]
      _ = δ.card * lam := by rw [Cardinal.mul_eq_self hδ_inf]
  have h1lt : (1 : Ordinal.{u}) < δ := by simpa using hlim.add_one_lt hlim.bot_lt
  have hcard_ge : δ.card * lam ≤ (chainRec Θ lam x δ).card := by
    rw [Cardinal.mul_eq_max hδ_inf hlam, max_le_iff]
    refine ⟨?_, ?_⟩
    · have hinj : Function.Injective (fun i : ULift.{u + 1} δ.ToType ↦
          (⟨chainRec Θ lam x i.down.toOrd.val,
            hδ_mono (i.down.toOrd.val + 1) (hlim.add_one_lt i.down.toOrd.property)
              (hmem_succ i.down.toOrd.val i.down.toOrd.property)⟩ :
            (chainRec Θ lam x δ : Type (u + 1)))) := fun i j hij ↦ by
        have heq : chainRec Θ lam x i.down.toOrd.val = chainRec Θ lam x j.down.toOrd.val :=
          congrArg Subtype.val hij
        rcases lt_trichotomy i.down.toOrd.val j.down.toOrd.val with hlt | hordeq | hgt
        · exact (mem_irrefl _ (heq ▸ hmono _ _ (Order.succ_le_of_lt hlt) j.down.toOrd.property
            (hmem_succ i.down.toOrd.val i.down.toOrd.property))).elim
        · exact congrArg ULift.up (Ordinal.ToType.mk.symm.injective (Subtype.ext hordeq))
        · exact (mem_irrefl _ (heq.symm ▸
            hmono _ _ (Order.succ_le_of_lt hgt) i.down.toOrd.property
              (hmem_succ j.down.toOrd.val j.down.toOrd.property))).elim
      have hmk := Cardinal.mk_le_of_injective hinj
      rwa [Cardinal.mk_uLift, Cardinal.mk_toType, ZFSet.cardinalMk_coe_sort,
        Cardinal.lift_le] at hmk
    · have h1c : (chainRec Θ lam x 1).card = lam := by simpa using hcard 1 h1lt
      exact h1c.symm.trans_le (card_mono (hδ_mono 1 h1lt))
  have hcard_eq : (chainRec Θ lam x δ).card = δ.card * lam := le_antisymm hcard_le hcard_ge
  refine ⟨hcard_eq, ?_⟩
  rw [hcard_eq, Cardinal.mul_eq_max hδ_inf hlam]
  rcases le_or_gt δ.card lam with hle | hlt
  · rw [max_eq_right hle]; exact hord1.trans (hδ_mono 1 h1lt)
  · rw [max_eq_left hlt.le]; intro z hz
    obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    have hξ_lt : ξ < δ := hξ.trans_le (Cardinal.ord_card_le δ)
    exact hδ_mono (1 + ξ + 1) (hlim.add_one_lt (one_add_lt_of_isSuccLimit hlim hξ_lt))
      (le_ordinalHeight_one_add hlim helem hmono hmem_succ ξ hξ_lt)

/-- **Existence of Continuous Elementary Chains**: for cardinals `ℵ₀ ≤ lam < κ < Θ` with `Θ`
regular and any `x ∈ H_ Θ`, there exists `ℰ` satisfying `IsContinuousElementaryChain Θ κ lam x ℰ`.
-/
theorem exists_isContinuousElementaryChain {Θ κ lam : Cardinal.{u}} {x : ZFSet.{u}}
    (hlam : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) (hκΘ : κ < Θ) (hreg : Θ.IsRegular)
    (hx : x ∈ H_ Θ) :
    ∃ ℰ : Ordinal.{u} → ZFSet.{u}, IsContinuousElementaryChain Θ κ lam x ℰ := by
  have hκ_inf : Cardinal.aleph0 ≤ κ := hlam.trans hlamκ.le
  have hκ_lim : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hκ_inf
  have hstep_lt : ∀ α < κ.ord, α.card * lam < Θ := fun α hα ↦
    (Cardinal.mul_lt_of_lt hκ_inf (Cardinal.lt_ord.mp hα) hlamκ).trans hκΘ
  have hord_sub_H : ∀ {μ : Cardinal.{u}}, μ < Θ → μ.ord.toZFSet ⊆ H_ Θ := fun hμ z hz ↦ by
    obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    rw [mem_hereditarilyLt_iff, transitiveClosure_toZFSet, Ordinal.card_toZFSet]
    exact (Cardinal.lt_ord.mp hβ).trans hμ
  have h1step := chainRec_one_step hlam hlamκ hκΘ hx
  have hord1 : lam.ord.toZFSet ⊆ chainRec Θ lam x 1 :=
    fun _ h ↦ h1step.2.1 (mem_union.mpr (Or.inr h))
  have hmain : ∀ α < κ.ord,
      (1 ≤ α → IsElementarySubmodel (chainRec Θ lam x α) (H_ Θ)) ∧
      chainRec Θ lam x α ⊆ H_ Θ ∧ (∀ β ≤ α, chainRec Θ lam x β ⊆ chainRec Θ lam x α) ∧
      (chainRec Θ lam x α).card = α.card * lam ∧
      (chainRec Θ lam x α).card.ord.toZFSet ⊆ chainRec Θ lam x α ∧
      (∀ β < α, chainRec Θ lam x β ∈ chainRec Θ lam x (β + 1)) := by
    intro α; induction α using WellFoundedLT.induction with
    | ind α ih =>
      intro hα
      rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨β, hβα⟩ | hlim
      · have h0 := chainRec_zero Θ lam x
        exact ⟨fun h1 ↦ (not_lt_of_ge h1 zero_lt_one).elim, by simp [h0],
          fun β hβ ↦ (le_antisymm hβ zero_le) ▸ le_rfl,
          by simp [h0], by simp [h0], fun β hβ ↦ (not_lt_of_ge zero_le hβ).elim⟩
      · rw [Order.succ_eq_add_one] at hβα; subst hβα
        have hβ_lt : β < κ.ord := (Order.lt_add_one_iff.mpr le_rfl).trans hα
        rcases eq_or_lt_of_le (show (0 : Ordinal.{u}) ≤ β from zero_le) with hβ0 | hβpos
        · obtain rfl : β = 0 := hβ0.symm; rw [zero_add]
          refine ⟨fun _ ↦ h1step.1, h1step.1.subset, fun γ hγ ↦ ?_, by simpa using h1step.2.2,
            by rw [h1step.2.2]; exact hord1, fun γ hγ ↦ ?_⟩
          · rcases eq_or_lt_of_le hγ with rfl | hγlt
            · exact le_rfl
            · have hγ0 : γ = 0 :=
                le_antisymm (Order.lt_add_one_iff.mp (by simpa using hγlt)) zero_le
              rw [hγ0, chainRec_zero]; exact empty_subset _
          · have hγ0 : γ = 0 := le_antisymm (Order.lt_add_one_iff.mp (by simpa using hγ)) zero_le
            rw [hγ0, zero_add, chainRec_zero]; exact h1step.1.empty_mem hreg.aleph0_le
        · have h1β : 1 ≤ β := by simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt hβpos
          obtain ⟨_, ih_sub, ih_mono, ih_card, _, ih_mem⟩ :=
            ih β (Order.lt_add_one_iff.mpr le_rfl) hβ_lt
          have hEβ_H : chainRec Θ lam x β ∈ H_ Θ :=
            mem_hereditarilyLt_of_subset_of_card_lt hreg ih_sub (ih_card ▸ hstep_lt β hβ_lt)
          have hμ_eq : (β + 1).card * lam = β.card * lam := card_succ_mul_eq h1β hlam
          have hμ_ge : Cardinal.aleph0 ≤ (β + 1).card * lam := by
            rw [hμ_eq]
            have h1c : (1 : Cardinal.{u}) ≤ β.card := by
              simpa [Ordinal.card_one] using Ordinal.card_le_card h1β
            exact hlam.trans (by simpa using mul_le_mul' h1c le_rfl)
          let seed : ZFSet.{u} :=
            chainRec Θ lam x β ∪ (chainRec Θ lam x β).card.ord.toZFSet ∪ {chainRec Θ lam x β}
          have hseed_sub : seed ⊆ H_ Θ := fun z hz ↦ (mem_union.mp hz).elim
            (fun hz ↦ (mem_union.mp hz).elim (ih_sub ·) (hord_sub_H (ih_card ▸ hstep_lt β hβ_lt) ·))
            (fun hz ↦ mem_singleton.mp hz ▸ hEβ_H)
          have hseed_card : seed.card ≤ (β + 1).card * lam := by
            have h1 : (chainRec Θ lam x β ∪ (chainRec Θ lam x β).card.ord.toZFSet).card ≤
                (β + 1).card * lam :=
              card_union_le.trans (by rw [Ordinal.card_toZFSet, Cardinal.card_ord, ih_card, ← hμ_eq,
                Cardinal.add_eq_max hμ_ge, max_self])
            refine card_union_le.trans ?_; rw [card_singleton]
            calc (chainRec Θ lam x β ∪ (chainRec Θ lam x β).card.ord.toZFSet).card + 1
                ≤ (β + 1).card * lam + 1 := add_le_add h1 le_rfl
              _ = (β + 1).card * lam := by
                  rw [Cardinal.add_eq_max hμ_ge, max_eq_left (Cardinal.one_le_aleph0.trans hμ_ge)]
          have hspec := nextElemModel_spec hμ_ge (hstep_lt (β + 1) hα) hseed_sub hseed_card
          rw [← chainRec_succ_of_one_le Θ lam x h1β] at hspec
          refine ⟨fun _ ↦ hspec.1, hspec.1.subset, fun γ hγ ↦ ?_, hspec.2.2, ?_, fun γ hγ ↦ ?_⟩
          · exact (eq_or_lt_of_le hγ).elim (· ▸ le_rfl) fun hγlt z hz ↦ hspec.2.1
              (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
                (ih_mono γ (Order.lt_add_one_iff.mp hγlt) hz)))))
          · rw [hspec.2.2, hμ_eq, ← ih_card]
            exact fun z hz ↦ hspec.2.1 (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hz))))
          · exact (eq_or_lt_of_le (Order.lt_add_one_iff.mp hγ)).elim
              (· ▸ hspec.2.1 (mem_union.mpr (Or.inr (mem_singleton.mpr rfl)))) (ih_mem γ)
      · have helem_lt : ∀ β, 1 ≤ β → β < α → IsElementarySubmodel (chainRec Θ lam x β) (H_ Θ) :=
          fun β h1 hβ ↦ (ih β hβ (hβ.trans hα)).1 h1
        have hmono_lt : ∀ β₁ β₂, β₁ ≤ β₂ → β₂ < α → chainRec Θ lam x β₁ ⊆ chainRec Θ lam x β₂ :=
          fun β₁ β₂ h12 h2 ↦ (ih β₂ h2 (h2.trans hα)).2.2.1 β₁ h12
        have hmem_succ_lt : ∀ β < α, chainRec Θ lam x β ∈ chainRec Θ lam x (β + 1) := fun β hβ ↦
          (ih (β + 1) (hlim.add_one_lt hβ) ((hlim.add_one_lt hβ).trans hα)).2.2.2.2.2 β
            (Order.lt_add_one_iff.mpr le_rfl)
        have hδ_elem : IsElementarySubmodel (chainRec Θ lam x α) (H_ Θ) :=
          chainRec_of_isSuccLimit Θ lam x hlim ▸
            isElementarySubmodel_iUnion_chain hlim helem_lt hmono_lt
        have hδ_mono : ∀ β ≤ α, chainRec Θ lam x β ⊆ chainRec Θ lam x α := fun β hβ ↦
          (eq_or_lt_of_le hβ).elim (· ▸ le_rfl) fun hβlt z hz ↦ by
            rw [chainRec_of_isSuccLimit Θ lam x hlim, mem_iUnion]
            exact ⟨Ordinal.ToType.mk ⟨β, hβlt⟩,
              by simpa [Ordinal.ToType.mk.symm_apply_apply] using hz⟩
        obtain ⟨hcard_eq, hord_sub⟩ := chainRec_limit_card_and_ord hlam hlim helem_lt hmono_lt
          (fun β hβ ↦ (ih β hβ (hβ.trans hα)).2.2.2.1) hord1 hmem_succ_lt
        exact ⟨fun _ ↦ hδ_elem, hδ_elem.subset, hδ_mono, hcard_eq, hord_sub, hmem_succ_lt⟩
  refine ⟨chainRec Θ lam x, chainRec_zero Θ lam x, fun α h1 hα ↦ (hmain α hα).1 h1,
    fun α β hαβ hβ ↦ (hmain β hβ).2.2.1 α hαβ, ?_,
    h1step.2.1 (mem_union.mpr (Or.inl (mem_singleton.mpr rfl))), ?_,
    fun α hα ↦ (hmain α hα).2.2.2.1, fun α hα ↦ (hmain α hα).2.2.2.2.1⟩
  · intro δ hδlim _ z; rw [chainRec_of_isSuccLimit Θ lam x hδlim, mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.toOrd.val, i.toOrd.property, hi⟩,
      fun ⟨α, hα, hz⟩ ↦ ⟨Ordinal.ToType.mk ⟨α, hα⟩,
        by simpa [Ordinal.ToType.mk.symm_apply_apply] using hz⟩⟩
  · intro α hα; have hα1 : α + 1 < κ.ord := hκ_lim.add_one_lt hα
    refine ⟨mem_hereditarilyLt_of_subset_of_card_lt hreg (hmain α hα).2.1
        ((hmain α hα).2.2.2.1 ▸ hstep_lt α hα), fun z hz ↦ (mem_union.mp hz).elim
      (fun hz ↦ (hmain (α + 1) hα1).2.2.1 α (Order.le_succ α) ((hmain α hα).2.2.2.2.1 hz))
      (fun hz ↦ mem_singleton.mp hz ▸
        (hmain (α + 1) hα1).2.2.2.2.2 α (Order.lt_add_one_iff.mpr le_rfl))⟩

/-- **Chain Exhaustion**: given a continuous elementary chain `ℰ` of length `κ.ord` in `H_ Θ`
(`ℵ₀ ≤ Θ`, `ℵ₀ ≤ κ`) and a set `U ∈ ℰ 1` of cardinality `U.card = κ`, every `u ∈ U` appears at a
unique successor step `ℰ (α + 1) \ ℰ α` with `α < κ.ord`. -/
theorem existsUnique_lt_mem_succ_sdiff {Θ κ lam : Cardinal.{u}} {x U : ZFSet.{u}}
    {ℰ : Ordinal.{u} → ZFSet.{u}}
    (hΘ : Cardinal.aleph0 ≤ Θ) (hκ : Cardinal.aleph0 ≤ κ)
    (hchain : IsContinuousElementaryChain Θ κ lam x ℰ)
    (hU : U ∈ ℰ 1) (hUcard : U.card = κ) :
    ∀ u ∈ U, ∃! α : Ordinal.{u}, α < κ.ord ∧ u ∈ ℰ (α + 1) \ ℰ α := by
  obtain ⟨h0, helem, hmono, hcont, _, hstep, _, _⟩ := hchain
  have hκ_lim : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hκ
  have h1_lt : (1 : Ordinal.{u}) < κ.ord := by simpa using hκ_lim.add_one_lt hκ_lim.bot_lt
  obtain ⟨b, hb_mem, hb⟩ := (helem 1 le_rfl h1_lt).exists_isZFBijection_mem hΘ hU
  rw [hUcard] at hb; let e := hb.toEquiv; intro u hu; let ξ0 := e.symm ⟨u, hu⟩
  obtain ⟨ξ, hξ_lt, hξ_eq⟩ := Ordinal.mem_toZFSet_iff.mp ξ0.property
  have h1ξ1_lt : 1 + ξ + 1 < κ.ord := hκ_lim.add_one_lt (one_add_lt_of_isSuccLimit hκ_lim hξ_lt)
  have h1_le : 1 ≤ 1 + ξ + 1 := le_self_add.trans (Order.le_succ (1 + ξ))
  have hξ_in : ξ.toZFSet ∈ ℰ (1 + ξ + 1) :=
    le_ordinalHeight_one_add hκ_lim helem hmono
      (fun α hα ↦ (hstep α hα).2 (mem_union.mpr (Or.inr (mem_singleton.mpr rfl)))) ξ hξ_lt
  have hu_in : u ∈ ℰ (1 + ξ + 1) := by
    have hu_eq : (e ξ0).val = u := congrArg Subtype.val (e.apply_symm_apply ⟨u, hu⟩)
    rw [← hu_eq]
    exact (helem _ h1_le h1ξ1_lt).mem_of_isZFBijection_mem hΘ (hmono 1 _ h1_le h1ξ1_lt hb_mem)
      (hmono 1 _ h1_le h1ξ1_lt hU) hb ξ0.property (hξ_eq ▸ hξ_in) (e ξ0).property
      (hb.pair_toEquiv_mem ξ0)
  let S : Set Ordinal.{u} := {β : Ordinal.{u} | β < κ.ord ∧ u ∈ ℰ β}
  let β := sInf S
  have hβ_mem : β ∈ S := csInf_mem ⟨1 + ξ + 1, h1ξ1_lt, hu_in⟩
  rcases Ordinal.zero_or_succ_or_isSuccLimit β with h | ⟨α, hαβ⟩ | hlim
  · exact (notMem_empty u (h0 ▸ h ▸ hβ_mem.2)).elim
  · rw [Order.succ_eq_add_one] at hαβ
    have hα_lt : α < κ.ord := (Order.lt_add_one_iff.mpr le_rfl).trans (hαβ.symm ▸ hβ_mem.1)
    have hα_lt_β : α < β := hαβ ▸ Order.lt_add_one_iff.mpr le_rfl
    have hu_not_α : u ∉ ℰ α := fun huα ↦
      (csInf_le (OrderBot.bddBelow S) ⟨hα_lt, huα⟩).not_gt hα_lt_β
    refine ⟨α, ⟨hα_lt, mem_sdiff.mpr ⟨hαβ.symm ▸ hβ_mem.2, hu_not_α⟩⟩, ?_⟩
    rintro α' ⟨hα'_lt, hu'⟩; obtain ⟨hu_succ, hu_not⟩ := mem_sdiff.mp hu'
    rcases lt_trichotomy α' α with hlt | rfl | hgt
    · exact (hu_not_α (hmono (α' + 1) α (Order.succ_le_of_lt hlt) hα_lt hu_succ)).elim
    · rfl
    · exact (hu_not (hmono (α + 1) α' (Order.succ_le_of_lt hgt) hα'_lt (hαβ.symm ▸ hβ_mem.2))).elim
  · obtain ⟨α, hαβ, huα⟩ := (hcont β hlim hβ_mem.1 u).mp hβ_mem.2
    exact ((csInf_le (OrderBot.bddBelow S) ⟨hαβ.trans hβ_mem.1, huα⟩).not_gt hαβ).elim

end ContinuousChain

/-! ### 2. Non-vacuity and sharpness benchmarks -/

section Benchmarks

/-- Non-vacuity and sharpness of finite-subset closure: `H_ ℵ₁` contains a proper countable
elementary submodel `ℰ ≺ H_ ℵ₁` with `ℰ ⊆ ℰ` and `ℰ ∉ ℰ`. -/
theorem exists_proper_countable_elementarySubmodel_aleph_one :
    ∃ ℰ : ZFSet.{u},
      IsElementarySubmodel ℰ (H_ (Cardinal.aleph 1)) ∧
        ℰ.card = Cardinal.aleph0 ∧ ℰ ≠ H_ (Cardinal.aleph 1) ∧ ℰ ⊆ ℰ ∧ ℰ ∉ ℰ := by
  obtain ⟨ℰ, hℰ, _, hcard⟩ :=
    exists_isElementarySubmodel_hereditarilyLt_card_eq (Θ := Cardinal.aleph 1)
      (μ := Cardinal.aleph0) le_rfl (by simp) (empty_subset _) (by simp)
  have hne : ℰ ≠ H_ (Cardinal.aleph 1) := fun heq ↦ by
    have hlt : Cardinal.aleph0 < Cardinal.continuum :=
      Cardinal.two_power_aleph0 ▸ Cardinal.cantor Cardinal.aleph0
    rw [← card_hereditarilyLt_aleph_one, ← heq, hcard] at hlt; exact lt_irrefl _ hlt
  exact ⟨ℰ, hℰ, hcard, hne, le_rfl, mem_irrefl ℰ⟩

/-- Intended-domain non-vacuity of `IsContinuousElementaryChain`: unconditionally in every
universe `u`, there exists a continuous elementary chain of length `ω₁` in `H_ ℵ₂`. -/
theorem exists_isContinuousElementaryChain_aleph_two :
    ∃ ℰ : Ordinal.{u} → ZFSet.{u},
      IsContinuousElementaryChain (Cardinal.aleph 2) (Cardinal.aleph 1) Cardinal.aleph0 ∅ ℰ := by
  have h01 : (Cardinal.aleph0 : Cardinal.{u}) < Cardinal.aleph 1 := by simp
  have h12 : (Cardinal.aleph 1 : Cardinal.{u}) < Cardinal.aleph 2 :=
    Cardinal.aleph_lt_aleph.mpr (by exact_mod_cast (by decide : (1 : ℕ) < 2))
  have hsucc : Cardinal.aleph (2 : Ordinal.{u}) = Order.succ (Cardinal.aleph 1) := by
    rw [← one_add_one_eq_two, ← Cardinal.succ_aleph]
  have hreg2 : (Cardinal.aleph 2 : Cardinal.{u}).IsRegular :=
    hsucc ▸ Cardinal.isRegular_succ h01.le
  exact exists_isContinuousElementaryChain le_rfl h01 h12 hreg2
    (empty_mem_hereditarilyLt (h01.le.trans h12.le))

/-- Joint non-vacuity benchmark for Soukup's Big-Set and Maximal Pairwise Disjoint Theorems on
genuine objects inside `H_ ℵ₂`. -/
theorem exists_big_set_and_maximal_disjoint_witness :
    ∃ (ℰ 𝒳 𝒴 : ZFSet.{u}),
      IsElementarySubmodel ℰ (H_ (Cardinal.aleph 2)) ∧ ℰ.card.ord.toZFSet ⊆ ℰ ∧
      𝒳 ∈ ℰ ∧ (∀ X ∈ 𝒳, X.card ≤ Cardinal.aleph0) ∧ (∃ X ∈ 𝒳, X ≠ ∅ ∧ X ∩ ℰ = ∅) ∧
      𝒴 ∈ ℰ ∧ IsMaximalPairwiseDisjoint 𝒴 𝒳 ∧ ℰ.card < 𝒴.card ∧ (𝒴 ∩ ℰ).card = ℰ.card := by
  have h01 : (Cardinal.aleph0 : Cardinal.{u}) < Cardinal.aleph 1 := by simp
  have h12 : (Cardinal.aleph 1 : Cardinal.{u}) < Cardinal.aleph 2 :=
    Cardinal.aleph_lt_aleph.mpr (by exact_mod_cast (by decide : (1 : ℕ) < 2))
  have h02 : (Cardinal.aleph0 : Cardinal.{u}) ≤ Cardinal.aleph 2 := h01.le.trans h12.le
  let 𝒳 : ZFSet.{u} :=
    ZFSet.range fun i : (Ordinal.omega 1).ToType ↦ ({i.toOrd.val.toZFSet} : ZFSet.{u})
  have h𝒳_mem : ∀ X, X ∈ 𝒳 ↔ ∃ α < Ordinal.omega 1, X = {α.toZFSet} := fun X ↦ by
    rw [mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.toOrd.val, i.toOrd.property, hi.symm⟩,
      fun ⟨α, hα, hX⟩ ↦ ⟨Ordinal.ToType.mk ⟨α, hα⟩,
        by simpa [Ordinal.ToType.mk.symm_apply_apply] using hX.symm⟩⟩
  have h𝒳_H : 𝒳 ∈ H_ (Cardinal.aleph 2) := by
    let T : ZFSet.{u} := 𝒳 ∪ (Ordinal.omega 1).toZFSet
    have hT_tr : T.IsTransitive := fun y hy z hz ↦ (mem_union.mp hy).elim
      (fun hy ↦ let ⟨α, hα, h⟩ := (h𝒳_mem y).mp hy
        mem_union.mpr (Or.inr (mem_singleton.mp (h ▸ hz) ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hα)))
      (fun hy ↦ mem_union.mpr (Or.inr ((isOrdinal_toZFSet _).isTransitive.mem_trans hz hy)))
    have h𝒳_card : 𝒳.card ≤ Cardinal.aleph 1 := by
      have h := Cardinal.lift_le.mp (lift_card_range_le.{u, u}
        (f := fun i : (Ordinal.omega 1).ToType ↦ ({i.toOrd.val.toZFSet} : ZFSet.{u})))
      simpa [Cardinal.mk_toType, Ordinal.card_omega] using h
    exact mem_hereditarilyLt_iff.mpr ((card_mono (transitiveClosure_subset hT_tr
      (fun _ h ↦ mem_union.mpr (Or.inl h)))).trans_lt (card_union_le.trans_lt
      (Cardinal.add_lt_of_lt h02 (h𝒳_card.trans_lt h12)
        (by rw [Ordinal.card_toZFSet, Ordinal.card_omega]; exact h12))))
  obtain ⟨ℰ, hℰ, hseed, hℰcard⟩ :=
    exists_isElementarySubmodel_hereditarilyLt_card_eq (Θ := Cardinal.aleph 2)
      (μ := Cardinal.aleph0) le_rfl (h01.trans h12) (seed := {𝒳})
      (fun z hz ↦ mem_singleton.mp hz ▸ h𝒳_H) (by simp [Cardinal.one_le_aleph0])
  have h𝒳ℰ : 𝒳 ∈ ℰ := hseed (mem_singleton.mpr rfl)
  have hcard_sub : ℰ.card.ord.toZFSet ⊆ ℰ := by
    rw [hℰcard, Cardinal.ord_aleph0]; intro z hz
    obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hγ; exact hℰ.nat_toZFSet_mem h02 n
  have hctbl : ∀ X ∈ 𝒳, X.card ≤ Cardinal.aleph0 := fun X hX ↦ by
    obtain ⟨_, _, rfl⟩ := (h𝒳_mem X).mp hX; rw [card_singleton]; exact Cardinal.one_le_aleph0
  have hdisj : ∃ X ∈ 𝒳, X ≠ ∅ ∧ X ∩ ℰ = ∅ := by
    have hnot_sub : ¬ (Ordinal.omega 1).toZFSet ⊆ ℰ := fun hsub ↦ by
      have hle := card_mono hsub
      rw [Ordinal.card_toZFSet, Ordinal.card_omega, hℰcard] at hle; exact h01.not_ge hle
    obtain ⟨z, hzω, hzℰ⟩ : ∃ z, z ∈ (Ordinal.omega 1).toZFSet ∧ z ∉ ℰ := by
      by_contra! h; exact hnot_sub h
    obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hzω
    refine ⟨{α.toZFSet}, (h𝒳_mem _).mpr ⟨α, hα, rfl⟩,
      fun hemp ↦ notMem_empty α.toZFSet (hemp ▸ mem_singleton.mpr rfl),
      (eq_empty _).mpr fun w hw ↦ hzℰ (mem_singleton.mp (mem_inter.mp hw).1 ▸ (mem_inter.mp hw).2)⟩
  obtain ⟨𝒴, h𝒴ℰ, hmax⟩ := hℰ.exists_isMaximalPairwiseDisjoint_mem h𝒳ℰ
  obtain ⟨hlt, heq⟩ := hℰ.card_lt_and_card_inter_eq_of_isMaximalPairwiseDisjoint h02 hcard_sub
    hctbl hdisj h𝒴ℰ hmax
  exact ⟨ℰ, 𝒳, 𝒴, hℰ, hcard_sub, h𝒳ℰ, hctbl, hdisj, h𝒴ℰ, hmax, hlt, heq⟩

end Benchmarks

end ZFSet
