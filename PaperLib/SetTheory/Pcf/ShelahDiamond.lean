/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Cardinal.ClubGuessing

import PaperLib.SetTheory.Cardinal.ClubFilter

/-!
# Shelah's Diamond / Approachability Sequence for PCF Theory

Under standard Lean axioms, this module formalizes Shelah's guessing / approachability sequence
(often called a *Shelah diamond* in PCF theory; Shelah *Cardinal Arithmetic*, Ch. III / VII)
derived directly from Shelah's club-guessing theorem (`Cardinal.exists_clubGuessing_of_succ_lt`):

For any regular cardinals $\kappa, \lambda$ satisfying $\kappa^{++} < \lambda$, there exists a
sequence $\langle \mathcal{C}_\gamma : \gamma < \lambda \rangle$ such that:
1. Each $\mathcal{C}_\gamma \subseteq \mathcal{P}(\gamma)$ has cardinality
   $\#\mathcal{C}_\gamma < \lambda$,
2. Every $A \in \mathcal{C}_\gamma$ has cardinality $\#A < \kappa$, and
3. For every club $C \subseteq \lambda$, there exist
   $\alpha \in C \cap \mathrm{cofSet}(\lambda, \kappa)$
   and a relative club $D \subseteq C \cap (-\infty, \alpha)$ of order type $\kappa$ such that
   every bounded initial segment $D \cap (-\infty, \xi)$ ($\xi < \alpha$) belongs to
   $\mathcal{C}_\gamma$ for some $\gamma < \alpha$.

## Main definitions

* `PaperLib.SetTheory.Pcf.IsShelahDiamond`: predicate stating that a family
  `𝒞 : lam.ord.ToType → Set (Set lam.ord.ToType)` is a Shelah diamond at `(κ, lam)`.

## Main results

* `PaperLib.SetTheory.Pcf.exists_shelahDiamond`: existence of a Shelah diamond for all regular
  cardinals `κ, lam` with `Order.succ (Order.succ κ) < lam`.
* `PaperLib.SetTheory.Pcf.exists_shelahDiamond_aleph_three`: concrete non-vacuity witness at
  `(κ, lam) = (ℵ₀, ℵ_ 3)`.

## References

* S. Shelah, *Cardinal Arithmetic* (1994), Oxford Logic Guides 29, Oxford University Press.
* S. Shelah, *Advances in Cardinal Arithmetic* (`[Sh:420]`), NATO ASI Ser. C 411 (1993), 355–383.
-/

public section

open Cardinal Function Order Ordinal Set

universe u

namespace PaperLib.SetTheory.Pcf

/-- A sequence `𝒞 : lam.ord.ToType → Set (Set lam.ord.ToType)` is a **Shelah diamond** at
`(κ, lam)` if:
1. Every `𝒞 γ` has cardinality `< lam` and consists of subsets of `Set.Iio γ` of cardinality `< κ`;
2. Every club `C ⊆ lam.ord.ToType` contains a point `α ∈ C ∩ Cardinal.cofSet lam κ` and a relative
   club `D ⊆ C ∩ Set.Iio α` of order type `κ.ord` whose every proper initial segment
   `D ∩ Set.Iio ξ` (`ξ < α`) appears in `𝒞 γ` for some `γ < α`. -/
def IsShelahDiamond (κ lam : Cardinal.{u})
    (𝒞 : lam.ord.ToType → Set (Set lam.ord.ToType)) : Prop :=
  (∀ γ : lam.ord.ToType, #(𝒞 γ) < lam ∧ ∀ A ∈ 𝒞 γ, A ⊆ Set.Iio γ ∧ #A < κ) ∧
  ∀ C : Set lam.ord.ToType, IsClub C →
    ∃ α ∈ C ∩ Cardinal.cofSet lam κ, ∃ D : Set lam.ord.ToType,
      D ⊆ C ∧ Order.IsClubInIio D α ∧
      Ordinal.type ((· < ·) : D → D → Prop) = κ.ord ∧
      ∀ ξ < α, ∃ γ < α, D ∩ Set.Iio ξ ∈ 𝒞 γ

theorem isShelahDiamond_def (κ lam : Cardinal.{u})
    (𝒞 : lam.ord.ToType → Set (Set lam.ord.ToType)) :
    IsShelahDiamond κ lam 𝒞 =
      ((∀ γ : lam.ord.ToType, #(𝒞 γ) < lam ∧ ∀ A ∈ 𝒞 γ, A ⊆ Set.Iio γ ∧ #A < κ) ∧
        ∀ C : Set lam.ord.ToType, IsClub C →
          ∃ α ∈ C ∩ Cardinal.cofSet lam κ, ∃ D : Set lam.ord.ToType,
            D ⊆ C ∧ Order.IsClubInIio D α ∧
            Ordinal.type ((· < ·) : D → D → Prop) = κ.ord ∧
            ∀ ξ < α, ∃ γ < α, D ∩ Set.Iio ξ ∈ 𝒞 γ) := by
  rw [IsShelahDiamond]

section Helpers

private lemma nonempty_ord_toType {κ : Cardinal.{u}} (hκ : 0 < κ) : Nonempty κ.ord.ToType :=
  Cardinal.mk_ne_zero_iff.mp ((mk_ord_toType κ).symm ▸ hκ.ne')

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

private lemma isLUB_image_of_isNormal_isLUB {α β : Type u} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf_mono : StrictMono f)
    (hf_cont : ∀ j, Order.IsSuccLimit j → IsLUB (f '' Set.Iio j) (f j))
    {A : Set α} {a : α} (hAne : A.Nonempty) (ha : IsLUB A a) :
    IsLUB (f '' A) (f a) := by
  refine ⟨by rintro _ ⟨x, hxA, rfl⟩; exact hf_mono.monotone (ha.1 hxA), fun u hu ↦ ?_⟩
  by_cases haA : a ∈ A
  · exact hu ⟨a, haA, rfl⟩
  · have hlim : Order.IsSuccLimit a := by
      refine Order.isLimitElement_iff_isSuccLimit.mp ⟨?_, fun x hxa ↦ ?_⟩
      · obtain ⟨x₀, hx₀⟩ := hAne
        exact ⟨x₀, lt_of_le_of_ne (ha.1 hx₀) (fun h ↦ haA (h ▸ hx₀))⟩
      · by_contra hnot
        push Not at hnot
        have hle : a ≤ x := ha.2 fun y hyA ↦ by
          by_contra hxy
          have hxy' : x < y := lt_of_not_ge hxy
          have hya : y < a := lt_of_le_of_ne (ha.1 hyA) (fun h ↦ haA (h ▸ hyA))
          exact (hnot y hxy').not_gt hya
        exact hle.not_gt hxa
    refine (hf_cont a hlim).2 ?_
    rintro _ ⟨x, hxa, rfl⟩
    by_contra hnot
    have hgt : u < f x := lt_of_not_ge hnot
    have hle_a : a ≤ x := ha.2 fun y hyA ↦ by
      by_contra hxy
      exact (hgt.trans (hf_mono (lt_of_not_ge hxy))).not_ge (hu ⟨y, hyA, rfl⟩)
    exact hle_a.not_gt hxa

/-- Two strictly increasing, limit-continuous maps `μ.ord.ToType → lam.ord.ToType` with the same
least upper bound `δ` agree on a club in `μ.ord.ToType` when `μ` is regular uncountable. -/
private lemma isClub_eq_locus_of_strictMono_continuous {μ lam : Cardinal.{u}}
    (hμ_reg : μ.IsRegular) (hμ_unc : ℵ₀ < μ)
    {g h : μ.ord.ToType → lam.ord.ToType} {δ : lam.ord.ToType}
    (hg_mono : StrictMono g) (hg_lt : ∀ i, g i < δ) (hg_lub : IsLUB (Set.range g) δ)
    (hg_cont : ∀ j, Order.IsSuccLimit j → IsLUB (g '' Set.Iio j) (g j))
    (hh_mono : StrictMono h) (hh_lt : ∀ i, h i < δ) (hh_lub : IsLUB (Set.range h) δ)
    (hh_cont : ∀ j, Order.IsSuccLimit j → IsLUB (h '' Set.Iio j) (h j)) :
    IsClub {ρ : μ.ord.ToType | g ρ = h ρ} := by
  have : Nonempty μ.ord.ToType := nonempty_ord_toType hμ_reg.pos
  have : NoMaxOrder μ.ord.ToType := Cardinal.noMaxOrder hμ_reg.aleph0_le
  refine ⟨?_, ?_⟩
  · intro A hAE hAne _ x hAx
    have hge := isLUB_image_of_isNormal_isLUB hg_mono hg_cont hAne hAx
    have hhe := isLUB_image_of_isNormal_isLUB hh_mono hh_cont hAne hAx
    have himg : g '' A = h '' A := by
      ext y
      simp only [Set.mem_image]
      exact ⟨fun ⟨a, haA, hay⟩ ↦ ⟨a, haA, (hAE haA).symm.trans hay⟩,
        fun ⟨a, haA, hay⟩ ↦ ⟨a, haA, (hAE haA).trans hay⟩⟩
    rw [himg] at hge
    exact hge.unique hhe
  · intro ρ₀
    have hg_above : ∀ y < δ, ∃ i : μ.ord.ToType, y < g i := fun y hy ↦ by
      by_contra hnot
      push Not at hnot
      exact (hg_lub.2 (by rintro _ ⟨i, rfl⟩; exact hnot i)).not_gt hy
    have hh_above : ∀ y < δ, ∃ i : μ.ord.ToType, y < h i := fun y hy ↦ by
      by_contra hnot
      push Not at hnot
      exact (hh_lub.2 (by rintro _ ⟨i, rfl⟩; exact hnot i)).not_gt hy
    let step : μ.ord.ToType → μ.ord.ToType := fun a ↦
      let b := max a (Classical.choose (hh_above (g a) (hg_lt a)))
      max b (Classical.choose (hg_above (h b) (hh_lt b)))
    have hstep_ge : ∀ a, a ≤ step a := fun a ↦ (le_max_left _ _).trans (le_max_left _ _)
    have hg_lt_h_step : ∀ a, g a < h (step a) := fun a ↦ by
      let b := max a (Classical.choose (hh_above (g a) (hg_lt a)))
      have h1 : g a < h (Classical.choose (hh_above (g a) (hg_lt a))) :=
        Classical.choose_spec (hh_above (g a) (hg_lt a))
      exact h1.trans_le (hh_mono.monotone ((le_max_right _ _).trans (le_max_left _ _)))
    have hh_lt_g_step : ∀ a, h a < g (step a) := fun a ↦ by
      let b := max a (Classical.choose (hh_above (g a) (hg_lt a)))
      have h1 : h b < g (Classical.choose (hg_above (h b) (hh_lt b))) :=
        Classical.choose_spec (hg_above (h b) (hh_lt b))
      exact (hh_mono.monotone (le_max_left a _)).trans_lt
        (h1.trans_le (hg_mono.monotone (le_max_right _ _)))
    let seq : ℕ → μ.ord.ToType := Nat.rec ρ₀ fun _ cur ↦ step cur
    have hseq_bdd : BddAbove (Set.range seq) := by
      by_contra hnb
      have hcof : IsCofinal (Set.range seq) := fun x ↦ by
        rw [not_bddAbove_iff] at hnb
        obtain ⟨y, hy, hxy⟩ := hnb x
        exact ⟨y, hy, hxy.le⟩
      have hle := Order.cof_le hcof
      rw [Ordinal.cof_toType, hμ_reg.cof_ord] at hle
      have hrng : #(Set.range seq) ≤ ℵ₀ := by
        simpa only [Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_id'] using
          Cardinal.mk_range_le_lift (f := seq)
      exact (hle.trans hrng).not_gt hμ_unc
    let ρ := wfSup (Set.range seq)
    have hρ_lub : IsLUB (Set.range seq) ρ := isLUB_wfSup hseq_bdd
    have hρ_ge : ρ₀ ≤ ρ := hρ_lub.1 ⟨0, rfl⟩
    have hge := isLUB_image_of_isNormal_isLUB hg_mono hg_cont (Set.range_nonempty seq) hρ_lub
    have hhe := isLUB_image_of_isNormal_isLUB hh_mono hh_cont (Set.range_nonempty seq) hρ_lub
    have hle1 : g ρ ≤ h ρ := hge.2 (by
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact (hg_lt_h_step (seq n)).le.trans (hhe.1 ⟨seq (n + 1), ⟨n + 1, rfl⟩, rfl⟩))
    have hle2 : h ρ ≤ g ρ := hhe.2 (by
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact (hh_lt_g_step (seq n)).le.trans (hge.1 ⟨seq (n + 1), ⟨n + 1, rfl⟩, rfl⟩))
    exact ⟨ρ, le_antisymm hle1 hle2, hρ_ge⟩

/-- Every tail `Set.Ici σ₀` of `κ.ord.ToType` for an infinite cardinal `κ` has order type `κ.ord`.
-/
private lemma type_Ici_ord_toType {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (σ₀ : κ.ord.ToType) :
    Ordinal.type ((· < ·) : Set.Ici σ₀ → Set.Ici σ₀ → Prop) = κ.ord := by
  have hle0 : Ordinal.type ((· < ·) : Set.Ici σ₀ → Set.Ici σ₀ → Prop) ≤
      Ordinal.type ((· < ·) : κ.ord.ToType → κ.ord.ToType → Prop) :=
    RelEmbedding.ordinal_type_le ⟨Function.Embedding.subtype _, Iff.rfl⟩
  have hle : Ordinal.type ((· < ·) : Set.Ici σ₀ → Set.Ici σ₀ → Prop) ≤ κ.ord := by
    simpa only [Ordinal.type_toType] using hle0
  have hge : κ.ord ≤ Ordinal.type ((· < ·) : Set.Ici σ₀ → Set.Ici σ₀ → Prop) := by
    refine Cardinal.ord_le.mpr ?_
    rw [Ordinal.card_type]
    have hsplit : (Set.univ : Set κ.ord.ToType) = Set.Iio σ₀ ∪ Set.Ici σ₀ := by
      ext x; simp
    have hIio_lt : #(Set.Iio σ₀) < κ :=
      (Cardinal.mk_Iio_lt σ₀ (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
        (mk_ord_toType κ)
    by_contra! hIci_lt
    have htot : #(Set.univ : Set κ.ord.ToType) < κ := by
      rw [hsplit]
      exact (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ hIio_lt hIci_lt)
    rw [Cardinal.mk_univ, mk_ord_toType] at htot
    exact htot.false
  exact le_antisymm hle hge

/-- For a relative club `C` of order type `κ.ord` in `Set.Iio δ`, its unique order-preserving
enumeration `f : κ.ord.ToType → α` is strictly increasing, limit-continuous, strictly below `δ`,
and has least upper bound `δ`. -/
private lemma exists_enum_of_isClubInIio {α : Type u} [LinearOrder α] [WellFoundedLT α]
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) {δ : α} {C : Set α}
    (hC : Order.IsClubInIio C δ)
    (htype : Ordinal.type ((· < ·) : C → C → Prop) = κ.ord) :
    ∃ f : κ.ord.ToType → α,
      StrictMono f ∧ Set.range f = C ∧ (∀ i, f i < δ) ∧ IsLUB (Set.range f) δ ∧
      ∀ j, Order.IsSuccLimit j → IsLUB (f '' Set.Iio j) (f j) := by
  have : Nonempty κ.ord.ToType := nonempty_ord_toType hκ.pos
  have : Nonempty α := ⟨δ⟩
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hκ.aleph0_le
  have hteq : Ordinal.type ((· < ·) : κ.ord.ToType → κ.ord.ToType → Prop) =
      Ordinal.type ((· < ·) : C → C → Prop) := by rw [Ordinal.type_toType, htype]
  let e : κ.ord.ToType ≃o C := OrderIso.ofRelIsoLT (Ordinal.type_eq.mp hteq).some
  let f : κ.ord.ToType → α := fun i ↦ (e i).val
  have hf_mono : StrictMono f := fun _ _ h ↦ e.strictMono h
  have hf_range : Set.range f = C := by
    ext x
    simp only [Set.mem_range, f]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  have hf_lt : ∀ i, f i < δ := fun i ↦ hC.subset_Iio (e i).property
  have hf_lub : IsLUB (Set.range f) δ := by
    refine ⟨by rintro _ ⟨i, rfl⟩; exact (hf_lt i).le, fun u hu ↦ ?_⟩
    by_contra! hu_lt
    obtain ⟨z, hzC, huz⟩ := hC.exists_gt hu_lt
    rw [← hf_range] at hzC
    exact huz.not_ge (hu hzC)
  have hf_cont : ∀ j, Order.IsSuccLimit j → IsLUB (f '' Set.Iio j) (f j) := fun j hj ↦ by
    refine ⟨by rintro _ ⟨i, hij, rfl⟩; exact (hf_mono hij).le, fun u hu ↦ ?_⟩
    have hAne : (f '' Set.Iio j).Nonempty := hj.nonempty_Iio.image f
    have hbdd : BddAbove (f '' Set.Iio j) :=
      ⟨f j, by rintro _ ⟨i, hij, rfl⟩; exact (hf_mono hij).le⟩
    let s := wfSup (f '' Set.Iio j)
    have hslub : IsLUB (f '' Set.Iio j) s := isLUB_wfSup hbdd
    have hs_le_fj : s ≤ f j := hslub.2 (by rintro _ ⟨i, hij, rfl⟩; exact (hf_mono hij).le)
    have hs_lt_δ : s < δ := hs_le_fj.trans_lt (hf_lt j)
    have hs_mem : s ∈ C :=
        hC.isLUB_mem (by rintro _ ⟨i, _, rfl⟩; exact (e i).property) hAne hs_lt_δ hslub
    obtain ⟨k, hk⟩ : ∃ k, f k = s := by rw [← hf_range] at hs_mem; exact hs_mem
    have hjk : j ≤ k := by
      by_contra hkj
      have hkj' : k < j := lt_of_not_ge hkj
      obtain ⟨m, hkm, hmj⟩ := (Order.isLimitElement_iff_isSuccLimit.mpr hj).2 k hkj'
      have hfm_le : f m ≤ s := hslub.1 ⟨m, hmj, rfl⟩
      rw [← hk] at hfm_le
      exact (hf_mono hkm).not_ge hfm_le
    exact (hf_mono.monotone hjk).trans (hk.trans_le (hslub.2 hu))
  exact ⟨f, hf_mono, hf_range, hf_lt, hf_lub, hf_cont⟩

end Helpers

/-- **Shelah's Diamond / Approachability Sequence**: under standard Lean axioms, for any regular
cardinals `κ, lam` with `Order.succ (Order.succ κ) < lam`, there exists a Shelah diamond
`𝒞 : lam.ord.ToType → Set (Set lam.ord.ToType)`. -/
theorem exists_shelahDiamond {κ lam : Cardinal.{u}} (hκ : κ.IsRegular) (hlam : lam.IsRegular)
    (hlt : Order.succ (Order.succ κ) < lam) :
    ∃ 𝒞 : lam.ord.ToType → Set (Set lam.ord.ToType), IsShelahDiamond κ lam 𝒞 := by
  classical
  let μ : Cardinal.{u} := Order.succ (Order.succ κ)
  have hκ1_reg : (Order.succ κ).IsRegular := Cardinal.isRegular_succ hκ.aleph0_le
  have hμ_reg : μ.IsRegular := Cardinal.isRegular_succ hκ1_reg.aleph0_le
  have hκ_lt_μ : κ < μ := (Order.lt_succ κ).trans (Order.lt_succ (Order.succ κ))
  have hκ1_lt_μ : Order.succ κ < μ := Order.lt_succ (Order.succ κ)
  have hμ_unc : ℵ₀ < μ := hκ.aleph0_le.trans_lt hκ_lt_μ
  have hμ_lt_lam : μ < lam := hlt
  have hκ_lt_lam : κ < lam := hκ_lt_μ.trans hμ_lt_lam
  have : Nonempty κ.ord.ToType := nonempty_ord_toType hκ.pos
  have : Nonempty μ.ord.ToType := nonempty_ord_toType hμ_reg.pos
  have : Nonempty lam.ord.ToType := nonempty_ord_toType hlam.pos
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hκ.aleph0_le
  have : NoMaxOrder μ.ord.ToType := Cardinal.noMaxOrder hμ_reg.aleph0_le
  have : NoMaxOrder lam.ord.ToType := Cardinal.noMaxOrder hlam.aleph0_le
  -- Step 1: Club-guessing ladder system on `cofSet μ κ`
  have hS_stat : IsStationary (Cardinal.cofSet μ κ) :=
    Cardinal.isStationary_cofSet hκ hμ_reg hκ_lt_μ
  obtain ⟨C_cg, hC_cg_props, hC_cg_guess⟩ :=
    Cardinal.exists_clubGuessing_of_succ_lt hκ hμ_reg hκ1_lt_μ Subset.rfl hS_stat
  -- Enumeration `f α` of `C_cg α` for `α ∈ cofSet μ κ`
  have hf_ex : ∀ α : μ.ord.ToType, α ∈ Cardinal.cofSet μ κ →
      ∃ f : κ.ord.ToType → μ.ord.ToType,
        StrictMono f ∧ Set.range f = C_cg α ∧ (∀ i, f i < α) ∧ IsLUB (Set.range f) α ∧
        ∀ j, Order.IsSuccLimit j → IsLUB (f '' Set.Iio j) (f j) := fun α hα ↦
    exists_enum_of_isClubInIio hκ (hC_cg_props α hα).1 (hC_cg_props α hα).2.1
  let f : (α : μ.ord.ToType) → α ∈ Cardinal.cofSet μ κ → κ.ord.ToType → μ.ord.ToType :=
    fun α hα ↦ Classical.choose (hf_ex α hα)
  have hf_spec : ∀ α (hα : α ∈ Cardinal.cofSet μ κ),
      StrictMono (f α hα) ∧ Set.range (f α hα) = C_cg α ∧ (∀ i, f α hα i < α) ∧
      IsLUB (Set.range (f α hα)) α ∧
      ∀ j, Order.IsSuccLimit j → IsLUB (f α hα '' Set.Iio j) (f α hα j) :=
    fun α hα ↦ Classical.choose_spec (hf_ex α hα)
  -- Step 2: Continuous cofinal enumeration `g β` below each `β ∈ cofSet lam μ`
  have hg_ex : ∀ β : lam.ord.ToType, β ∈ Cardinal.cofSet lam μ →
      ∃ g : μ.ord.ToType → lam.ord.ToType,
        StrictMono g ∧ (∀ i, g i < β) ∧ IsLUB (Set.range g) β ∧
        ∀ j, Order.IsSuccLimit j → IsLUB (g '' Set.Iio j) (g j) := fun β hβ ↦
    Cardinal.exists_strictMono_continuous_cofinal_of_mem_cofSet hμ_reg hβ
  let g : (β : lam.ord.ToType) → β ∈ Cardinal.cofSet lam μ → μ.ord.ToType → lam.ord.ToType :=
    fun β hβ ↦ Classical.choose (hg_ex β hβ)
  have hg_spec : ∀ β (hβ : β ∈ Cardinal.cofSet lam μ),
      StrictMono (g β hβ) ∧ (∀ i, g β hβ i < β) ∧ IsLUB (Set.range (g β hβ)) β ∧
      ∀ j, Order.IsSuccLimit j → IsLUB (g β hβ '' Set.Iio j) (g β hβ j) :=
    fun β hβ ↦ Classical.choose_spec (hg_ex β hβ)
  -- Step 3: Define the diamond family `𝒞 γ`
  let tailSeg : (β : lam.ord.ToType) → β ∈ Cardinal.cofSet lam μ →
      (α : μ.ord.ToType) → α ∈ Cardinal.cofSet μ κ →
      κ.ord.ToType → κ.ord.ToType → Set lam.ord.ToType :=
    fun β hβ α hα σ₀ σ ↦ (fun τ ↦ g β hβ (f α hα τ)) '' {τ | σ₀ ≤ τ ∧ τ < σ}
  let 𝒞 : lam.ord.ToType → Set (Set lam.ord.ToType) := fun γ ↦
    {∅} ∪ {A : Set lam.ord.ToType |
      ∃ (β : lam.ord.ToType) (hβ : β ∈ Cardinal.cofSet lam μ)
        (α : μ.ord.ToType) (hα : α ∈ Cardinal.cofSet μ κ)
        (σ₀ σ : κ.ord.ToType), β ≤ γ ∧ A = tailSeg β hβ α hα σ₀ σ}
  refine ⟨𝒞, ?_, ?_⟩
  · -- Verify cardinality `< lam`, containment in `Set.Iio γ`, and `#A < κ`
    intro γ
    refine ⟨?_, ?_⟩
    · let idx := {β : Set.Iic γ // β.val ∈ Cardinal.cofSet lam μ} ×
        {α : μ.ord.ToType // α ∈ Cardinal.cofSet μ κ} × κ.ord.ToType × κ.ord.ToType
      let φ : idx → Set lam.ord.ToType :=
        fun ⟨⟨⟨β, _⟩, hβ⟩, ⟨α, hα⟩, σ₀, σ⟩ ↦ tailSeg β hβ α hα σ₀ σ
      have hsub : 𝒞 γ ⊆ {∅} ∪ Set.range φ := by
        rintro A (rfl | ⟨β, hβ, α, hα, σ₀, σ, hβγ, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨⟨⟨β, hβγ⟩, hβ⟩, ⟨α, hα⟩, σ₀, σ⟩, rfl⟩
      have hIic_lt : #(Set.Iic γ) < lam := by
        have hIio_lt : #(Set.Iio γ) < lam :=
          (Cardinal.mk_Iio_lt γ (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
            (mk_ord_toType lam)
        have hdecomp : Set.Iic γ = Set.Iio γ ∪ {γ} := by ext x; simp [le_iff_lt_or_eq]
        rw [hdecomp]
        exact (Cardinal.mk_union_le _ _).trans_lt
          (Cardinal.add_lt_of_lt hlam.aleph0_le hIio_lt
            (by rw [Cardinal.mk_singleton]; exact Cardinal.one_lt_aleph0.trans_le hlam.aleph0_le))
      have hidx_lt : #idx < lam := by
        have h1 : #{β : Set.Iic γ // β.val ∈ Cardinal.cofSet lam μ} < lam :=
          (Cardinal.mk_subtype_le _).trans_lt hIic_lt
        have h2 : #{α : μ.ord.ToType // α ∈ Cardinal.cofSet μ κ} < lam :=
          (Cardinal.mk_subtype_le _).trans_lt (by rw [mk_ord_toType]; exact hμ_lt_lam)
        have h3 : #κ.ord.ToType < lam := by rw [mk_ord_toType]; exact hκ_lt_lam
        simp only [idx, Cardinal.mk_prod, Cardinal.lift_id]
        exact Cardinal.mul_lt_of_lt hlam.aleph0_le h1
          (Cardinal.mul_lt_of_lt hlam.aleph0_le h2 (Cardinal.mul_lt_of_lt hlam.aleph0_le h3 h3))
      have hone_lt : (1 : Cardinal.{u}) < lam := Cardinal.one_lt_aleph0.trans_le hlam.aleph0_le
      calc #(𝒞 γ) ≤ #({∅} ∪ Set.range φ : Set (Set lam.ord.ToType)) :=
            Cardinal.mk_le_mk_of_subset hsub
        _ ≤ #({∅} : Set (Set lam.ord.ToType)) + #(Set.range φ) := Cardinal.mk_union_le _ _
        _ < lam := Cardinal.add_lt_of_lt hlam.aleph0_le (by simpa using hone_lt)
            (Cardinal.mk_range_le.trans_lt hidx_lt)
    · rintro A (rfl | ⟨β, hβ, α, hα, σ₀, σ, hβγ, rfl⟩)
      · exact ⟨Set.empty_subset _, by simpa using hκ.pos⟩
      · refine ⟨?_, ?_⟩
        · rintro _ ⟨τ, _, rfl⟩
          exact ((hg_spec β hβ).2.1 _).trans_le hβγ
        · have hsub_Iio : {τ : κ.ord.ToType | σ₀ ≤ τ ∧ τ < σ} ⊆ Set.Iio σ := fun _ h ↦ h.2
          have hIio_lt : #(Set.Iio σ) < κ :=
            (Cardinal.mk_Iio_lt σ (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
              (mk_ord_toType κ)
          exact (Cardinal.mk_image_le).trans_lt
            ((Cardinal.mk_le_mk_of_subset hsub_Iio).trans_lt hIio_lt)
  · -- Step 4: Given any club `C ⊆ lam.ord.ToType`, construct `h : μ.ord.ToType → C`
    intro C hC
    let arbLam : lam.ord.ToType := Classical.arbitrary lam.ord.ToType
    -- Helper: given a set of cardinality `< lam`, find an element of `C` strictly above all of it
    have exists_mem_C_above : ∀ (S : Set lam.ord.ToType), #S < lam →
        ∃ c ∈ C, ∀ x ∈ S, x < c := fun S hS ↦ by
      have hnc : ¬ IsCofinal S := fun hcof ↦ by
        have hle := Order.cof_le hcof
        rw [Ordinal.cof_toType, hlam.cof_ord] at hle
        exact hle.not_gt hS
      rw [IsCofinal, not_forall] at hnc
      obtain ⟨u, hu⟩ := hnc
      obtain ⟨c, hcC, huc⟩ := hC.isCofinal u
      refine ⟨c, hcC, fun x hxS ↦ ?_⟩
      have hxu : x < u := lt_of_not_ge fun hle ↦ hu ⟨x, hxS, hle⟩
      exact hxu.trans_le huc
    -- Helper: boundedness of `< lam`-sized sets in `lam.ord.ToType`
    have bddAbove_of_mk_lt : ∀ (S : Set lam.ord.ToType), #S < lam → BddAbove S := fun S hS ↦ by
      obtain ⟨c, _, hc⟩ := exists_mem_C_above S hS
      exact ⟨c, fun x hx ↦ (hc x hx).le⟩
    -- Named witness set for successor steps in the recursion
    let stepSet : ∀ (ρ : μ.ord.ToType), (∀ ξ < ρ, lam.ord.ToType) → Set lam.ord.ToType :=
      fun ρ ih ↦
        (Set.range fun ξ : Set.Iio ρ ↦ ih ξ.val ξ.property) ∪
        Set.range fun p : {α : μ.ord.ToType // α ∈ Cardinal.cofSet μ κ} ×
            κ.ord.ToType × κ.ord.ToType ↦
          if hdom : ∀ τ : κ.ord.ToType, p.2.1 ≤ τ → τ < p.2.2 → f p.1.val p.1.property τ < ρ then
            if hex : ∃ (β : lam.ord.ToType) (hβ : β ∈ Cardinal.cofSet lam μ),
                ∀ (τ : κ.ord.ToType) (h1 : p.2.1 ≤ τ) (h2 : τ < p.2.2),
                  g β hβ (f p.1.val p.1.property τ) =
                      ih (f p.1.val p.1.property τ) (hdom τ h1 h2) then
              Classical.choose hex
            else arbLam
          else arbLam
    have hstepSet_lt : ∀ (ρ : μ.ord.ToType) (ih : ∀ ξ < ρ, lam.ord.ToType),
        #(stepSet ρ ih) < lam := fun ρ ih ↦ by
      have h1 : #(Set.range fun ξ : Set.Iio ρ ↦ ih ξ.val ξ.property) < lam :=
        Cardinal.mk_range_le.trans_lt
          (((Cardinal.mk_Iio_lt ρ (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
            (mk_ord_toType μ)).trans hμ_lt_lam)
      have h2 : #({α : μ.ord.ToType // α ∈ Cardinal.cofSet μ κ} ×
          κ.ord.ToType × κ.ord.ToType) < lam := by
        have ha : #{α : μ.ord.ToType // α ∈ Cardinal.cofSet μ κ} < lam :=
          (Cardinal.mk_subtype_le _).trans_lt (by rw [mk_ord_toType]; exact hμ_lt_lam)
        have hk : #κ.ord.ToType < lam := by rw [mk_ord_toType]; exact hκ_lt_lam
        simp only [Cardinal.mk_prod, Cardinal.lift_id]
        exact Cardinal.mul_lt_of_lt hlam.aleph0_le ha
          (Cardinal.mul_lt_of_lt hlam.aleph0_le hk hk)
      exact (Cardinal.mk_union_le _ _).trans_lt
        (Cardinal.add_lt_of_lt hlam.aleph0_le h1 (Cardinal.mk_range_le.trans_lt h2))
    -- Transfinite recursion defining `h : μ.ord.ToType → lam.ord.ToType`
    let stepFun : ∀ ρ : μ.ord.ToType, (∀ ξ < ρ, lam.ord.ToType) → lam.ord.ToType := fun ρ ih ↦
      if Order.IsSuccLimit ρ then
        wfSup (Set.range fun ξ : Set.Iio ρ ↦ ih ξ.val ξ.property)
      else if (Set.Iio ρ).Nonempty then
        Classical.choose (exists_mem_C_above (stepSet ρ ih) (hstepSet_lt ρ ih))
      else
        Classical.choose (exists_mem_C_above ∅ (by simpa using hlam.pos))
    let h : μ.ord.ToType → lam.ord.ToType := WellFounded.fix wellFounded_lt stepFun
    have h_eq : ∀ ρ, h ρ = stepFun ρ (fun ξ _ ↦ h ξ) := fun ρ ↦
      WellFounded.fix_eq wellFounded_lt stepFun ρ
    -- Helper: image `h '' Set.Iio ρ` has cardinality `< lam`
    have hh_Iio_lt : ∀ ρ : μ.ord.ToType, #(h '' Set.Iio ρ) < lam := fun ρ ↦
      Cardinal.mk_image_le.trans_lt
        (((Cardinal.mk_Iio_lt ρ (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
          (mk_ord_toType μ)).trans hμ_lt_lam)
    have hh_img_eq : ∀ ρ : μ.ord.ToType,
        (Set.range fun ξ : Set.Iio ρ ↦ h ξ.val) = h '' Set.Iio ρ := fun ρ ↦ by
      ext y; simp [Set.mem_image]
    -- Show `h ρ ∈ C`, `StrictMono h`, and limit-continuity by well-founded induction
    have hh_props : ∀ ρ : μ.ord.ToType,
        h ρ ∈ C ∧ (∀ ξ < ρ, h ξ < h ρ) ∧
        (Order.IsSuccLimit ρ → IsLUB (h '' Set.Iio ρ) (h ρ)) := by
      intro ρ
      induction ρ using WellFoundedLT.induction with
      | ind ρ ih =>
        rw [h_eq ρ]
        dsimp only [stepFun]
        split_ifs with hlim hne
        · have hAne : (h '' Set.Iio ρ).Nonempty := hlim.nonempty_Iio.image h
          have hbdd : BddAbove (h '' Set.Iio ρ) := bddAbove_of_mk_lt _ (hh_Iio_lt ρ)
          have hlub : IsLUB (h '' Set.Iio ρ) (wfSup (h '' Set.Iio ρ)) := isLUB_wfSup hbdd
          rw [hh_img_eq ρ]
          refine ⟨hC.dirSupClosed (by rintro _ ⟨ξ, hξρ, rfl⟩; exact (ih ξ hξρ).1)
              hAne (.of_linearOrder _) hlub, ?_, fun _ ↦ hlub⟩
          intro ξ hξρ
          obtain ⟨η, hξη, hηρ⟩ := (Order.isLimitElement_iff_isSuccLimit.mpr hlim).2 ξ hξρ
          exact ((ih η hηρ).2.1 ξ hξη).trans_le (hlub.1 ⟨η, hηρ, rfl⟩)
        · have hspec := Classical.choose_spec
            (exists_mem_C_above (stepSet ρ (fun ξ _ ↦ h ξ)) (hstepSet_lt ρ (fun ξ _ ↦ h ξ)))
          refine ⟨hspec.1, fun ξ hξρ ↦ hspec.2 (h ξ) (Or.inl ⟨⟨ξ, hξρ⟩, rfl⟩),
            fun h' ↦ (hlim h').elim⟩
        · have hspec := Classical.choose_spec
            (exists_mem_C_above ∅ (by simpa using hlam.pos))
          refine ⟨hspec.1, fun ξ hξρ ↦ (hne ⟨ξ, hξρ⟩).elim, fun h' ↦ (hlim h').elim⟩
    have hh_mem_C : ∀ ρ, h ρ ∈ C := fun ρ ↦ (hh_props ρ).1
    have hh_mono : StrictMono h := fun _ _ hlt' ↦ (hh_props _).2.1 _ hlt'
    have hh_cont : ∀ ρ, Order.IsSuccLimit ρ → IsLUB (h '' Set.Iio ρ) (h ρ) :=
      fun ρ hρ ↦ (hh_props ρ).2.2 hρ
    -- Successor reflection bound for `h`
    have hh_witness_lt : ∀ (ρ : μ.ord.ToType) (hnotlim : ¬ Order.IsSuccLimit ρ)
        (hne : (Set.Iio ρ).Nonempty)
        (α : μ.ord.ToType) (hα : α ∈ Cardinal.cofSet μ κ) (σ₀ σ : κ.ord.ToType)
        (hdom : ∀ τ : κ.ord.ToType, σ₀ ≤ τ → τ < σ → f α hα τ < ρ),
        (∃ (β : lam.ord.ToType) (hβ : β ∈ Cardinal.cofSet lam μ),
          ∀ τ, σ₀ ≤ τ → τ < σ → g β hβ (f α hα τ) = h (f α hα τ)) →
        ∃ (β : lam.ord.ToType) (hβ : β ∈ Cardinal.cofSet lam μ),
          β < h ρ ∧ ∀ τ, σ₀ ≤ τ → τ < σ → g β hβ (f α hα τ) = h (f α hα τ) := by
      intro ρ hnotlim hne α hα σ₀ σ hdom hex
      have hρ_eq : h ρ = stepFun ρ (fun ξ _ ↦ h ξ) := h_eq ρ
      dsimp only [stepFun] at hρ_eq
      simp only [hnotlim, hne, ↓reduceIte] at hρ_eq
      have hspec := Classical.choose_spec
        (exists_mem_C_above (stepSet ρ (fun ξ _ ↦ h ξ)) (hstepSet_lt ρ (fun ξ _ ↦ h ξ)))
      have hhex : ∃ (β : lam.ord.ToType) (hβ : β ∈ Cardinal.cofSet lam μ),
          ∀ (τ : κ.ord.ToType) (_ : σ₀ ≤ τ) (_ : τ < σ),
            g β hβ (f α hα τ) = h (f α hα τ) := hex
      let β := Classical.choose hhex
      have hβ_spec := Classical.choose_spec hhex
      have hβ_mem_W : β ∈ stepSet ρ (fun ξ _ ↦ h ξ) := by
        refine Or.inr ⟨(⟨α, hα⟩, σ₀, σ), ?_⟩
        dsimp only
        split_ifs with h1
        · rfl
        · exact (h1 hdom).elim
      exact ⟨β, hβ_spec.1, hρ_eq ▸ hspec.2 β hβ_mem_W, hβ_spec.2⟩
    -- Step 5: Let `δ := wfSup (Set.range h)` and show `δ ∈ C ∩ cofSet lam μ`
    have hrange_lt : #(Set.range h) < lam :=
      Cardinal.mk_range_le.trans_lt (by rw [mk_ord_toType]; exact hμ_lt_lam)
    let δ : lam.ord.ToType := wfSup (Set.range h)
    have hδ_lub : IsLUB (Set.range h) δ := isLUB_wfSup (bddAbove_of_mk_lt _ hrange_lt)
    have hh_lt_δ : ∀ ρ, h ρ < δ := fun ρ ↦ by
      obtain ⟨ρ', hρρ'⟩ := exists_gt ρ
      exact (hh_mono hρρ').trans_le (hδ_lub.1 ⟨ρ', rfl⟩)
    have hδ_mem_cofSet : δ ∈ Cardinal.cofSet lam μ := by
      refine ⟨?_, ?_⟩
      · refine Order.isLimitElement_iff_isSuccLimit.mp ⟨⟨h (Classical.arbitrary _), hh_lt_δ _⟩,
          fun x hxδ ↦ ?_⟩
        by_contra hnot
        push Not at hnot
        have hle : δ ≤ x := hδ_lub.2 (by
          rintro _ ⟨ρ, rfl⟩
          by_contra hx
          exact (hnot (h ρ) (lt_of_not_ge hx)).not_gt (hh_lt_δ ρ))
        exact hle.not_gt hxδ
      · let hIio : μ.ord.ToType → Set.Iio δ := fun ρ ↦ ⟨h ρ, hh_lt_δ ρ⟩
        have hhIio_mono : StrictMono hIio := fun _ _ hlt' ↦ hh_mono hlt'
        have hhIio_cof : IsCofinal (Set.range hIio) := fun ⟨x, hxδ⟩ ↦ by
          by_contra hnot
          push Not at hnot
          have hle : δ ≤ x := hδ_lub.2 (by
            rintro _ ⟨ρ, rfl⟩
            exact (hnot ⟨h ρ, hh_lt_δ ρ⟩ ⟨ρ, rfl⟩).le)
          exact hle.not_gt hxδ
        rw [← Order.cof_congr_of_strictMono hhIio_mono hhIio_cof, Ordinal.cof_toType,
          hμ_reg.cof_ord]
    -- Step 6: Agreement club `E := {ρ | g δ hδ_mem_cofSet ρ = h ρ}` in `μ.ord.ToType`
    let E : Set μ.ord.ToType := {ρ | g δ hδ_mem_cofSet ρ = h ρ}
    have hE_club : IsClub E :=
      isClub_eq_locus_of_strictMono_continuous hμ_reg hμ_unc
        (hg_spec δ hδ_mem_cofSet).1 (hg_spec δ hδ_mem_cofSet).2.1
        (hg_spec δ hδ_mem_cofSet).2.2.1 (hg_spec δ hδ_mem_cofSet).2.2.2
        hh_mono hh_lt_δ hδ_lub hh_cont
    -- Apply club guessing on `μ` to `E`
    have hguess_ne : ({α ∈ Cardinal.cofSet μ κ | ∃ γ < α, C_cg α \ E ⊆ Set.Iio γ}).Nonempty :=
      (hC_cg_guess E hE_club).nonempty
    obtain ⟨α₀, hα₀, γ₀, hγ₀_lt, htail⟩ := hguess_ne
    -- Pick `σ₀ : κ.ord.ToType` with `γ₀ ≤ f α₀ hα₀ σ₀`
    have hex_σ₀ : ∃ σ₀ : κ.ord.ToType, γ₀ ≤ f α₀ hα₀ σ₀ := by
      by_contra hnot
      push Not at hnot
      have hle : α₀ ≤ γ₀ := (hf_spec α₀ hα₀).2.2.2.1.2 (by
        rintro _ ⟨τ, rfl⟩; exact (hnot τ).le)
      exact hle.not_gt hγ₀_lt
    obtain ⟨σ₀, hσ₀⟩ := hex_σ₀
    have hagree_tail : ∀ τ : κ.ord.ToType, σ₀ ≤ τ →
        g δ hδ_mem_cofSet (f α₀ hα₀ τ) = h (f α₀ hα₀ τ) := fun τ hτ ↦ by
      by_contra hneE
      have hmem_sdiff : f α₀ hα₀ τ ∈ C_cg α₀ \ E := by
        refine ⟨?_, hneE⟩
        rw [← (hf_spec α₀ hα₀).2.1]
        exact ⟨τ, rfl⟩
      have hlt_γ₀ : f α₀ hα₀ τ < γ₀ := htail hmem_sdiff
      exact hlt_γ₀.not_ge (hσ₀.trans ((hf_spec α₀ hα₀).1.monotone hτ))
    -- Step 7: Witness `α* := h α₀` and `D := (h ∘ f α₀ hα₀) '' Set.Ici σ₀`
    let α_star : lam.ord.ToType := h α₀
    let D : Set lam.ord.ToType := (fun τ ↦ h (f α₀ hα₀ τ)) '' Set.Ici σ₀
    have hhf_mono : StrictMono (fun τ ↦ h (f α₀ hα₀ τ)) := hh_mono.comp (hf_spec α₀ hα₀).1
    have hhf_lt : ∀ τ, h (f α₀ hα₀ τ) < α_star := fun τ ↦ hh_mono ((hf_spec α₀ hα₀).2.2.1 τ)
    have hhf_lub : IsLUB (Set.range fun τ ↦ h (f α₀ hα₀ τ)) α_star := by
      have h1 := isLUB_image_of_isNormal_isLUB hh_mono hh_cont
        (Set.range_nonempty (f α₀ hα₀)) (hf_spec α₀ hα₀).2.2.2.1
      refine ⟨by rintro _ ⟨τ, rfl⟩; exact (hhf_lt τ).le, fun u hu ↦ h1.2 ?_⟩
      rintro _ ⟨_, ⟨τ, rfl⟩, rfl⟩
      exact hu ⟨τ, rfl⟩
    have hD_sub_C : D ⊆ C := by rintro _ ⟨τ, _, rfl⟩; exact hh_mem_C _
    have hD_sub_Iio : D ⊆ Set.Iio α_star := by rintro _ ⟨τ, _, rfl⟩; exact hhf_lt τ
    have hD_cof : ∀ y < α_star, ∃ z ∈ D, y < z := fun y hy ↦ by
      have hex_τ : ∃ τ, y < h (f α₀ hα₀ τ) := by
        by_contra hnot
        push Not at hnot
        exact (hhf_lub.2 (by rintro _ ⟨τ, rfl⟩; exact hnot τ)).not_gt hy
      obtain ⟨τ, hτ⟩ := hex_τ
      exact ⟨h (f α₀ hα₀ (max σ₀ τ)), ⟨max σ₀ τ, Set.mem_Ici.mpr (le_max_left σ₀ τ), rfl⟩,
        hτ.trans_le (hhf_mono.monotone (le_max_right _ _))⟩
    have hD_club : Order.IsClubInIio D α_star := by
      refine ⟨hD_sub_Iio, hD_cof, fun A hAD hAne x hx_lt hAx ↦ ?_⟩
      -- Pull back `A` to `Set.Ici σ₀`
      let B : Set κ.ord.ToType := {τ | σ₀ ≤ τ ∧ h (f α₀ hα₀ τ) ∈ A}
      have hBne : B.Nonempty := by
        obtain ⟨a, haA⟩ := hAne
        obtain ⟨τ, hτ, rfl⟩ := hAD haA
        exact ⟨τ, hτ, haA⟩
      have hA_eq : A = (fun τ ↦ h (f α₀ hα₀ τ)) '' B := by
        ext a
        refine ⟨fun haA ↦ ?_, fun ⟨τ, hτB, hτa⟩ ↦ hτa ▸ hτB.2⟩
        obtain ⟨τ, hτ, rfl⟩ := hAD haA
        exact ⟨τ, ⟨hτ, haA⟩, rfl⟩
      have hB_bdd : BddAbove B := by
        obtain ⟨z, ⟨τ₁, _, rfl⟩, hxz⟩ := hD_cof x hx_lt
        refine ⟨τ₁, fun τ hτB ↦ ?_⟩
        exact (hhf_mono.le_iff_le).mp ((hAx.1 hτB.2).trans hxz.le)
      let τ_sup := wfSup B
      have hτ_lub : IsLUB B τ_sup := isLUB_wfSup hB_bdd
      have hσ₀_le : σ₀ ≤ τ_sup := by
        obtain ⟨τ, hτB⟩ := hBne
        exact hτB.1.trans (hτ_lub.1 hτB)
      have hhf_cont : ∀ j, Order.IsSuccLimit j →
          IsLUB ((fun τ ↦ h (f α₀ hα₀ τ)) '' Set.Iio j) (h (f α₀ hα₀ j)) := fun j hj ↦ by
        have h1 := isLUB_image_of_isNormal_isLUB hh_mono hh_cont
          (hj.nonempty_Iio.image (f α₀ hα₀)) ((hf_spec α₀ hα₀).2.2.2.2 j hj)
        simpa only [Set.image_image] using h1
      have hxlub := isLUB_image_of_isNormal_isLUB hhf_mono hhf_cont hBne hτ_lub
      rw [← hA_eq] at hxlub
      exact ⟨τ_sup, hσ₀_le, hxlub.unique hAx⟩
    have hD_type : Ordinal.type ((· < ·) : D → D → Prop) = κ.ord := by
      let eD : Set.Ici σ₀ ≃o D :=
        { toFun := fun τ ↦ ⟨h (f α₀ hα₀ τ.val), ⟨τ.val, τ.property, rfl⟩⟩
          invFun := fun y ↦
            let τ := Classical.choose y.property
            ⟨τ, (Classical.choose_spec y.property).1⟩
          left_inv := fun τ ↦ Subtype.ext (hhf_mono.injective
            (Classical.choose_spec (⟨τ.val, τ.property, rfl⟩ : h (f α₀ hα₀ τ.val) ∈ D)).2)
          right_inv := fun y ↦ Subtype.ext (Classical.choose_spec y.property).2
          map_rel_iff' := fun {a b} ↦ by
            change h (f α₀ hα₀ a.val) ≤ h (f α₀ hα₀ b.val) ↔ a.val ≤ b.val
            exact hhf_mono.le_iff_le }
      rw [← Ordinal.type_eq.mpr ⟨eD.toRelIsoLT⟩, type_Ici_ord_toType hκ.aleph0_le σ₀]
    have hα_star_cofSet : α_star ∈ Cardinal.cofSet lam κ := by
      refine ⟨?_, ?_⟩
      · refine Order.isLimitElement_iff_isSuccLimit.mp
          ⟨⟨h (f α₀ hα₀ σ₀), hhf_lt σ₀⟩, fun y hy ↦ ?_⟩
        obtain ⟨z, hzD, hyz⟩ := hD_cof y hy
        exact ⟨z, hyz, hD_sub_Iio hzD⟩
      · let ιD : Set.Ici σ₀ → Set.Iio α_star := fun τ ↦ ⟨h (f α₀ hα₀ τ.val), hhf_lt τ.val⟩
        have hιD_mono : StrictMono ιD := fun _ _ hlt' ↦ hhf_mono hlt'
        have hιD_cof : IsCofinal (Set.range ιD) := fun ⟨y, hy⟩ ↦ by
          obtain ⟨z, ⟨τ, hτ, rfl⟩, hyz⟩ := hD_cof y hy
          exact ⟨⟨h (f α₀ hα₀ τ), hhf_lt τ⟩, ⟨⟨τ, hτ⟩, rfl⟩, hyz.le⟩
        have heq_cof := Order.cof_congr_of_strictMono hιD_mono hιD_cof
        rw [← heq_cof]
        have hteq : Ordinal.type ((· < ·) : Set.Ici σ₀ → Set.Ici σ₀ → Prop) =
            Ordinal.type ((· < ·) : κ.ord.ToType → κ.ord.ToType → Prop) := by
          rw [type_Ici_ord_toType hκ.aleph0_le σ₀, Ordinal.type_toType]
        let eIci : Set.Ici σ₀ ≃o κ.ord.ToType := OrderIso.ofRelIsoLT (Ordinal.type_eq.mp hteq).some
        rw [Order.cof_congr_of_strictMono eIci.strictMono
          (fun x ↦ ⟨x, ⟨eIci.symm x, by simp⟩, le_rfl⟩), Ordinal.cof_toType, hκ.cof_ord]
    refine ⟨α_star, ⟨hh_mem_C α₀, hα_star_cofSet⟩, D, hD_sub_C, hD_club, hD_type, ?_⟩
    -- Step 8: Diamond reflection on every bounded initial segment `D ∩ Set.Iio ξ` (`ξ < α_star`)
    intro ξ hξ_lt
    obtain ⟨z₀, ⟨τ₀, _, rfl⟩, hξz₀⟩ := hD_cof ξ hξ_lt
    obtain ⟨σ, hσ_ge, hσ_min⟩ :=
      wellFounded_lt.has_min {τ : κ.ord.ToType | ξ ≤ h (f α₀ hα₀ τ)} ⟨τ₀, hξz₀.le⟩
    by_cases hσ_le : σ ≤ σ₀
    · -- Empty intersection `D ∩ Set.Iio ξ = ∅`
      have hemp : D ∩ Set.Iio ξ = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_and]
        rintro ⟨τ, hτ, rfl⟩ hxξ
        exact hxξ.not_ge (hσ_ge.trans (hhf_mono.monotone (hσ_le.trans hτ)))
      refine ⟨h (f α₀ hα₀ σ₀), hhf_lt σ₀, ?_⟩
      rw [hemp]
      exact Or.inl rfl
    · -- Nonempty tail-segment `D ∩ Set.Iio ξ = (h ∘ f α₀ hα₀) '' {τ | σ₀ ≤ τ ∧ τ < σ}`
      have hseg_eq : D ∩ Set.Iio ξ =
          (fun τ ↦ h (f α₀ hα₀ τ)) '' {τ : κ.ord.ToType | σ₀ ≤ τ ∧ τ < σ} := by
        ext x
        constructor
        · rintro ⟨⟨τ, hτ, rfl⟩, hxξ⟩
          refine ⟨τ, ⟨hτ, ?_⟩, rfl⟩
          by_contra hnot
          exact hxξ.not_ge (hσ_ge.trans (hhf_mono.monotone (not_lt.mp hnot)))
        · rintro ⟨τ, ⟨hτ_ge, hτ_lt⟩, rfl⟩
          refine ⟨⟨τ, hτ_ge, rfl⟩, ?_⟩
          by_contra hnot
          exact hσ_min τ (show ξ ≤ h (f α₀ hα₀ τ) from not_lt.mp hnot) hτ_lt
      -- Let `ρ := Order.succ (f α₀ hα₀ σ) < α₀`
      let ρ₀ : μ.ord.ToType := f α₀ hα₀ σ
      have hρ₀_lt : ρ₀ < α₀ := (hf_spec α₀ hα₀).2.2.1 σ
      obtain ⟨ρ, hρ₀_lt_ρ, hρ_min⟩ := wellFounded_lt.has_min (Set.Ioi ρ₀) ⟨α₀, hρ₀_lt⟩
      have hρ_lt_α₀ : ρ < α₀ := by
        obtain ⟨y, hρ₀y, hyα₀⟩ :=
          (Order.isLimitElement_iff_isSuccLimit.mpr hα₀.1).2 ρ₀ hρ₀_lt
        exact (le_of_not_gt (hρ_min y hρ₀y)).trans_lt hyα₀
      have hρ_notlim : ¬ Order.IsSuccLimit ρ := fun hρlim ↦ by
        obtain ⟨y, hρ₀y, hyρ⟩ :=
          (Order.isLimitElement_iff_isSuccLimit.mpr hρlim).2 ρ₀ hρ₀_lt_ρ
        exact hρ_min y hρ₀y hyρ
      have hρ_ne : (Set.Iio ρ).Nonempty := ⟨ρ₀, hρ₀_lt_ρ⟩
      have hdom : ∀ τ : κ.ord.ToType, σ₀ ≤ τ → τ < σ → f α₀ hα₀ τ < ρ := fun τ _ hτσ ↦
        ((hf_spec α₀ hα₀).1 hτσ).trans hρ₀_lt_ρ
      have hex_β : ∃ (β : lam.ord.ToType) (hβ : β ∈ Cardinal.cofSet lam μ),
          ∀ τ, σ₀ ≤ τ → τ < σ → g β hβ (f α₀ hα₀ τ) = h (f α₀ hα₀ τ) :=
        ⟨δ, hδ_mem_cofSet, fun τ hτ _ ↦ hagree_tail τ hτ⟩
      obtain ⟨β, hβ, hβ_lt, hβ_eq⟩ :=
        hh_witness_lt ρ hρ_notlim hρ_ne α₀ hα₀ σ₀ σ hdom hex_β
      refine ⟨h ρ, hh_mono hρ_lt_α₀, Or.inr ⟨β, hβ, α₀, hα₀, σ₀, σ, hβ_lt.le, ?_⟩⟩
      rw [hseg_eq]
      ext x
      simp only [tailSeg, Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun ⟨τ, ⟨h1, h2⟩, hx⟩ ↦ ⟨τ, ⟨h1, h2⟩, (hβ_eq τ h1 h2).trans hx⟩,
        fun ⟨τ, ⟨h1, h2⟩, hx⟩ ↦ ⟨τ, ⟨h1, h2⟩, (hβ_eq τ h1 h2).symm.trans hx⟩⟩

/-- Concrete non-vacuity witness: a Shelah diamond exists at `(ℵ₀, ℵ₃)`. -/
theorem exists_shelahDiamond_aleph_three :
    ∃ 𝒞 : (Cardinal.aleph (3 : Ordinal.{u})).ord.ToType →
        Set (Set (Cardinal.aleph (3 : Ordinal.{u})).ord.ToType),
      IsShelahDiamond (ℵ₀ : Cardinal.{u}) (Cardinal.aleph (3 : Ordinal.{u})) 𝒞 := by
  have h3_reg : (Cardinal.aleph (3 : Ordinal.{u})).IsRegular := by
    have h3 : (3 : Ordinal.{u}) = (2 : Ordinal.{u}) + 1 := by norm_num
    rw [h3]
    exact Cardinal.isRegular_aleph_add_one 2
  have hlt : Order.succ (Order.succ (ℵ₀ : Cardinal.{u})) < Cardinal.aleph (3 : Ordinal.{u}) := by
    rw [← Cardinal.aleph_zero, Cardinal.succ_aleph, Cardinal.succ_aleph]
    exact Cardinal.aleph_lt_aleph.mpr (by
      change ((2 : ℕ) : Ordinal.{u}) < ((3 : ℕ) : Ordinal.{u})
      exact_mod_cast (show 2 < 3 by omega))
  exact exists_shelahDiamond Cardinal.isRegular_aleph0 h3_reg hlt

end PaperLib.SetTheory.Pcf
