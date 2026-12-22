/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Cardinal.PseudoPower
public import PaperLib.SetTheory.Pcf.ProgressiveGenerators

import PaperLib.SetTheory.Cardinal.ClubFilter
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Shelah's Strong Hypothesis, Uncountable-Cofinality Covering, and Regressive Domination Scales

Under standard Lean axioms, this module builds the SSH product bounds and $\mathrm{cf}(\eta) =
\aleph_1$ covering/scale machinery above `PaperLib.SetTheory.Pcf.ProgressiveGenerators` and
`PaperLib.SetTheory.Cardinal.PseudoPower`:

1. **Countable and $\omega_1$-sequence PCF bounds under $\mathrm{SSH}$**:
   For any countable family of uncountable regular cardinals bounded by `τ` or any strictly
   increasing $\omega_1$-sequence of regular cardinals `> ℵ₁` bounded by `τ`, every
   `κ ∈ pcfSet a` satisfies `κ ≤ Order.succ τ` and
   `Order.cof (∀ i, (a i).ord.ToType) ≤ Order.succ τ`
   (`le_succ_of_mem_pcfSet_of_ssh_of_countable`, `cof_pi_le_succ_of_ssh_of_countable`,
   `le_succ_of_mem_pcfSet_of_ssh_of_strictMono_aleph_one`,
   `cof_pi_le_succ_of_ssh_of_strictMono_aleph_one`).
2. **Covering families and regressive domination scales at cofinality $\aleph_1$
   (Matet 2009, Proposition 3.3)**:
   Under $\mathrm{SSH}$ and the inductive countable-covering hypothesis below `η`, every singular
   cardinal `η` with `η.ord.cof = ℵ₁` satisfies $\mathrm{cov}(\eta, \eta, \aleph_2, 2) \le \eta^+$
   (`hasCoveringFamily_of_cof_aleph_one_of_ssh`), yielding a $<_{J^{\mathrm{bd}}_\eta}$-increasing
   sequence of length `η⁺` dominating every size-$\le \aleph_1$ regressive function on regular
   cardinals below `η` (`exists_regDomScale_of_cof_aleph_one_of_ssh`).

## References

* S. Shelah, *Cardinal Arithmetic* (1994), Oxford Logic Guides 29, Oxford University Press,
  Chapter II and Chapter IX, §1.
* P. Matet, *Large cardinals and covering numbers*, Fund. Math. 205 (2009), 45–75,
  Proposition 3.3.
-/

public section

open Cardinal Function Order Ordinal Set
open SetTheory.WadgeMeasurablePcfGen

universe u

namespace PaperLib.SetTheory.Pcf

/-! ### Section 1: SSH bounds on countable and ω₁-sequence progressive products -/

section SshProductBounds

private lemma nonempty_toType {κ : Cardinal.{u}} (hκ : 0 < κ) : Nonempty κ.ord.ToType :=
  Cardinal.mk_ne_zero_iff.mp ((mk_ord_toType κ).symm ▸ hκ.ne')

private lemma idealLt_ultrafilterDualIdeal_iff {ι : Type u} {α : ι → Type*} [∀ i, LT (α i)]
    {U : Ultrafilter ι} {f g : ∀ i, α i} :
    (ultrafilterDualIdeal U).IdealLt f g ↔ {i : ι | f i < g i} ∈ U := by
  rw [Order.Ideal.idealLt_iff, mem_ultrafilterDualIdeal_iff]
  rw [show {i : ι | ¬ f i < g i}ᶜ = {i : ι | f i < g i} by
    ext i; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]]

private lemma isTrueCofinality_restrict_of_mem {ι : Type u} {a : ι → Cardinal.{u}}
    {U : Ultrafilter ι} {κ : Cardinal.{u}} (hU : HasUltrafilterTrueCofinality a U κ)
    {S : Set ι} (hS : S ∈ U) (ha_pos : ∀ i, 0 < a i) :
    ∃ (J : Order.Ideal (Set S)),
      (∀ t : Set S, t ∈ J ↔ (Subtype.val '' t)ᶜ ∈ U) ∧
      Cardinal.IsTrueCofinality J (fun i : S ↦ (a i.val).ord.ToType) κ := by
  classical
  have : ∀ i, Nonempty (a i).ord.ToType := fun i ↦ nonempty_toType (ha_pos i)
  let V : Ultrafilter S := Ultrafilter.ofComplNotMemIff
    { sets := {t : Set S | Subtype.val '' t ∈ U}
      univ_sets := by
        change Subtype.val '' (Set.univ : Set S) ∈ U
        rwa [Subtype.coe_image_univ]
      sets_of_superset := fun hR hsub ↦ U.sets_of_superset hR (Set.image_mono hsub)
      inter_sets := fun hR₁ hR₂ ↦ by
        change Subtype.val '' (_ ∩ _) ∈ U
        rw [Set.image_inter Subtype.val_injective]
        exact U.inter_sets hR₁ hR₂ }
    (fun t ↦ by
      change Subtype.val '' tᶜ ∉ U ↔ Subtype.val '' t ∈ U
      have hcomp : Subtype.val '' tᶜ = S \ Subtype.val '' t := by
        ext x
        simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_sdiff, Subtype.exists]
        exact ⟨fun ⟨y, hy, hnt, hxy⟩ ↦ hxy ▸ ⟨hy, fun ⟨z, hz, hzt, hzy⟩ ↦
            hnt (by subst hzy; exact hzt)⟩,
          fun ⟨hx, hnx⟩ ↦ ⟨x, hx, fun h ↦ hnx ⟨x, hx, h, rfl⟩, rfl⟩⟩
      rw [hcomp, Set.sdiff_eq]
      exact ⟨fun h ↦ by_contra fun hnot ↦
          h (U.inter_sets hS (Ultrafilter.compl_mem_iff_notMem.mpr hnot)),
        fun ht hI ↦ Ultrafilter.compl_mem_iff_notMem.mp
          (U.sets_of_superset hI Set.inter_subset_right) ht⟩)
  let J : Order.Ideal (Set S) := ultrafilterDualIdeal V
  have hJ_iff : ∀ t : Set S, t ∈ J ↔ (Subtype.val '' t)ᶜ ∈ U := fun t ↦ by
    rw [mem_ultrafilterDualIdeal_iff]
    have hcomp : Subtype.val '' tᶜ = S ∩ (Subtype.val '' t)ᶜ := by
      ext x
      simp only [Set.mem_image, Set.mem_compl_iff, Subtype.exists, Set.mem_inter_iff]
      exact ⟨fun ⟨y, hyS, hnt, hxy⟩ ↦ hxy ▸ ⟨hyS, fun ⟨z, _, hzt, hzy⟩ ↦
          hnt (by subst hzy; exact hzt)⟩,
        fun ⟨hxS, hnx⟩ ↦ ⟨x, hxS, fun hxt ↦ hnx ⟨x, hxS, hxt, rfl⟩, rfl⟩⟩
    have hV : tᶜ ∈ V ↔ Subtype.val '' tᶜ ∈ U := Iff.rfl
    rw [hV, hcomp]
    exact ⟨fun h ↦ U.sets_of_superset h Set.inter_subset_right, fun h ↦ U.inter_sets hS h⟩
  have hJ_proper : J.IsProper := by
    rw [Order.Ideal.isProper_iff_top_notMem]
    intro htop
    have hmem : (Subtype.val '' (Set.univ : Set S))ᶜ ∈ U := (hJ_iff Set.univ).mp htop
    rw [Subtype.coe_image_univ] at hmem
    exact U.empty_notMem (Set.inter_compl_self S ▸ U.inter_sets hS hmem)
  obtain ⟨_, hκ_reg, f, hf_inc, hf_cof⟩ := hasUltrafilterTrueCofinality_iff.mp hU
  refine ⟨J, hJ_iff, hJ_proper, hκ_reg, fun x i ↦ f x i.val, ?_, ?_⟩
  · intro x y hxy
    rw [Order.Ideal.idealLt_iff, hJ_iff]
    have hlt := idealLt_ultrafilterDualIdeal_iff.mp (hf_inc hxy)
    refine U.sets_of_superset hlt fun i hi hmem ↦ ?_
    rcases hmem with ⟨⟨j, hjS⟩, hjnot, rfl⟩
    exact hjnot hi
  · intro g
    let g' : ∀ i : ι, (a i).ord.ToType := fun i ↦
      if hi : i ∈ S then g ⟨i, hi⟩ else Classical.arbitrary (a i).ord.ToType
    obtain ⟨x, hx⟩ := hf_cof g'
    refine ⟨x, ?_⟩
    rw [Order.Ideal.idealLt_iff, hJ_iff]
    have hlt := idealLt_ultrafilterDualIdeal_iff.mp hx
    refine U.sets_of_superset (U.inter_sets hS hlt) fun i ⟨hiS, hilt⟩ hmem ↦ ?_
    rcases hmem with ⟨⟨j, hjS⟩, hjnot, rfl⟩
    have : g' j = g ⟨j, hjS⟩ := by simp only [g', hjS, ↓reduceDIte]
    exact hjnot (this ▸ hilt)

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

private lemma aleph0_le_cof_ord_of_isSingular {μ : Cardinal.{u}} (hμ : μ.IsSingular) :
    ℵ₀ ≤ μ.ord.cof := by
  rw [← Ordinal.cof_toType]
  have : Nonempty μ.ord.ToType := nonempty_toType hμ.pos
  have : NoMaxOrder μ.ord.ToType := Cardinal.noMaxOrder hμ.aleph0_le
  exact Order.aleph0_le_cof

private lemma eq_of_const_mem_ultrafilter {ι : Type u} {a : ι → Cardinal.{u}}
    {U : Ultrafilter ι} {κ μ : Cardinal.{u}} (hU : HasUltrafilterTrueCofinality a U κ)
    (hμ_reg : μ.IsRegular) (hconst : {i : ι | a i = μ} ∈ U)
    (hcard : #{i : ι | a i = μ} < μ) : κ = μ := by
  have ha_pos : ∀ i, 0 < a i := fun i ↦ by
    by_contra h
    have h0 : a i = 0 := le_antisymm (not_lt.mp h) zero_le
    have hne : Nonempty (a i).ord.ToType := by
      obtain ⟨_, _, f, _, _⟩ := hasUltrafilterTrueCofinality_iff.mp hU
      have : Nonempty κ.ord.ToType := nonempty_toType hU.isRegular.pos
      exact ⟨f (Classical.arbitrary _) i⟩
    have hmk : #(a i).ord.ToType = 0 := by rw [mk_ord_toType, h0]
    exact (Cardinal.mk_ne_zero_iff.mpr hne) hmk
  obtain ⟨J, _, htcf⟩ := isTrueCofinality_restrict_of_mem hU hconst ha_pos
  have hconst_tcf :
      Cardinal.IsTrueCofinality J (fun i : {i : ι | a i = μ} ↦ (a i.val).ord.ToType) μ := by
    have hproper : J.IsProper := htcf.isProper
    let castIso : ∀ {c₁ c₂ : Cardinal.{u}}, c₁ = c₂ → c₁.ord.ToType ≃o c₂.ord.ToType :=
      fun h ↦ h ▸ OrderIso.refl _
    let e : ∀ i : {i : ι | a i = μ}, μ.ord.ToType ≃o (a i.val).ord.ToType :=
      fun i ↦ castIso i.property.symm
    refine ⟨hproper, hμ_reg, fun x i ↦ e i x, fun x y hxy ↦ ?_, fun g ↦ ?_⟩
    · exact Order.Ideal.idealLt_of_lt J fun i ↦ (e i).strictMono hxy
    · obtain ⟨u, hu⟩ := exists_gt_of_card_lt hμ_reg (fun i ↦ (e i).symm (g i)) hcard
      refine ⟨u, Order.Ideal.idealLt_of_lt J fun i ↦ ?_⟩
      simpa only [OrderIso.apply_symm_apply] using (e i).strictMono (hu i)
  exact htcf.eq hconst_tcf

private lemma le_pseudoPower_of_witness {μ κ : Cardinal.{u}} (hμ : μ.IsSingular)
    {S : Type u} {b : S → Cardinal.{u}} {J : Order.Ideal (Set S)}
    (hS_cof : #S ≤ μ.ord.cof) (hS_lt : #S < μ)
    (hb : ∀ i, (b i).IsRegular ∧ b i < μ)
    (hlim : ∀ ν < μ, {i : S | b i ≤ ν} ∈ J)
    (htcf : Cardinal.IsTrueCofinality J (fun i ↦ (b i).ord.ToType) κ) :
    κ ≤ Cardinal.pseudoPower μ := by
  rw [Cardinal.pseudoPower_def]
  have hbdd : BddAbove {κ' : Cardinal.{u} |
      ∃ (ι' : Type u) (a' : ι' → Cardinal.{u}) (J' : Order.Ideal (Set ι')),
        #ι' ≤ μ.ord.cof ∧ #ι' < μ ∧
        (∀ i, (a' i).IsRegular ∧ a' i < μ) ∧
        (∀ ν < μ, {i : ι' | a' i ≤ ν} ∈ J') ∧
        Cardinal.IsTrueCofinality J' (fun i ↦ (a' i).ord.ToType) κ'} := by
    refine ⟨μ ^ μ.ord.cof, ?_⟩
    rintro κ' ⟨ι', a', J', hι', _, ha', _, htcf'⟩
    have h1 : κ' ≤ #(∀ i : ι', (a' i).ord.ToType) := by
      simpa only [Cardinal.lift_id] using htcf'.le_cardinal_pi
    have hprod : #(∀ i : ι', (a' i).ord.ToType) = Cardinal.prod a' := by
      rw [Cardinal.mk_pi]
      simp only [mk_ord_toType]
    have hle_pow : Cardinal.prod a' ≤ μ ^ #ι' := by
      calc Cardinal.prod a' ≤ Cardinal.prod (fun _ : ι' ↦ μ) :=
            Cardinal.prod_le_prod a' (fun _ ↦ μ) fun i ↦ (ha' i).2.le
        _ = μ ^ #ι' := by simp only [Cardinal.prod_const, Cardinal.lift_id]
    exact h1.trans (hprod.trans_le (hle_pow.trans (Cardinal.power_le_power_left hμ.pos.ne' hι')))
  exact le_csSup hbdd ⟨S, b, J, hS_cof, hS_lt, hb, hlim, htcf⟩

/-- Under `Cardinal.ShelahStrongHypothesis`, every `κ ∈ pcfSet a` for a countable family `a` of
uncountable regular cardinals `≤ τ` satisfies `κ ≤ Order.succ τ`. -/
theorem le_succ_of_mem_pcfSet_of_ssh_of_countable
    (hssh : Cardinal.ShelahStrongHypothesis.{u}) {ι : Type u} (hι : #ι ≤ ℵ₀)
    {a : ι → Cardinal.{u}} {τ : Cardinal.{u}}
    (ha : ∀ i, (a i).IsRegular ∧ ℵ₀ < a i ∧ a i ≤ τ)
    {κ : Cardinal.{u}} (hκ : κ ∈ pcfSet a) : κ ≤ Order.succ τ := by
  obtain ⟨U, hU⟩ := mem_pcfSet_iff.mp hκ
  let S_bdd : Set Cardinal.{u} := {ν : Cardinal.{u} | ∃ X ∈ U, ∀ i ∈ X, a i ≤ ν}
  have hS_ne : S_bdd.Nonempty := ⟨τ, Set.univ, U.univ_sets, fun i _ ↦ (ha i).2.2⟩
  set μ : Cardinal.{u} := wellFounded_lt.min S_bdd hS_ne
  obtain ⟨X, hXU, hX_le⟩ := wellFounded_lt.min_mem S_bdd hS_ne
  have hμ_le_τ : μ ≤ τ := le_of_not_gt (wellFounded_lt.not_lt_min S_bdd
    (⟨Set.univ, U.univ_sets, fun i _ ↦ (ha i).2.2⟩ : τ ∈ S_bdd))
  have hμ_min : ∀ ν < μ, ¬ ∃ Y ∈ U, ∀ i ∈ Y, a i ≤ ν := fun ν hν hmem ↦
    wellFounded_lt.not_lt_min S_bdd hmem hν
  have hX_ne : X.Nonempty := U.nonempty_of_mem hXU
  obtain ⟨i₀, hi₀⟩ := hX_ne
  have hℵ₀_lt_μ : ℵ₀ < μ := (ha i₀).2.1.trans_le (hX_le i₀ hi₀)
  by_cases hμ_sing : μ.IsSingular
  · have hX_lt : ∀ i ∈ X, a i < μ := fun i hi ↦
      (hX_le i hi).lt_of_ne fun heq ↦ hμ_sing.not_isRegular (by
        have h' : a i = μ := heq
        rw [← h']
        exact (ha i).1)
    obtain ⟨J, hJ_iff, htcf⟩ := isTrueCofinality_restrict_of_mem hU hXU (fun i ↦ (ha i).1.pos)
    have hX_card : #X ≤ ℵ₀ := (Cardinal.mk_set_le X).trans hι
    have hlim : ∀ ν < μ, {i : X | a i.val ≤ ν} ∈ J := fun ν hν ↦ by
      rw [hJ_iff]
      by_contra hnot
      have hmem : Subtype.val '' {i : X | a i.val ≤ ν} ∈ U :=
        Ultrafilter.compl_notMem_iff.mp hnot
      exact hμ_min ν hν ⟨_, hmem, by rintro _ ⟨⟨i, _⟩, hi, rfl⟩; exact hi⟩
    have hκ_le : κ ≤ Cardinal.pseudoPower μ :=
      le_pseudoPower_of_witness hμ_sing (hX_card.trans (aleph0_le_cof_ord_of_isSingular hμ_sing))
        (hX_card.trans_lt hℵ₀_lt_μ) (fun i ↦ ⟨(ha i.val).1, hX_lt i.val i.property⟩) hlim htcf
    rw [hssh.pseudoPower_eq hμ_sing] at hκ_le
    exact hκ_le.trans (Order.succ_le_succ hμ_le_τ)
  · have hμ_reg : μ.IsRegular := Cardinal.IsRegular.of_not_isSingular hℵ₀_lt_μ.le hμ_sing
    have hpart : X = {i ∈ X | a i = μ} ∪ {i ∈ X | a i < μ} := by
      ext i
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      exact ⟨fun hi ↦ (hX_le i hi).eq_or_lt.imp (fun h ↦ ⟨hi, h⟩) (fun h ↦ ⟨hi, h⟩),
        fun h ↦ h.elim (fun h' ↦ h'.1) (fun h' ↦ h'.1)⟩
    rcases (Ultrafilter.union_mem_iff.mp (hpart ▸ hXU)) with heq_mem | hlt_mem
    · have hconst : {i : ι | a i = μ} ∈ U := U.sets_of_superset heq_mem fun _ h ↦ h.2
      have hcard : #{i : ι | a i = μ} < μ :=
        (Cardinal.mk_subtype_le _).trans_lt (hι.trans_lt hℵ₀_lt_μ)
      have hκ_eq : κ = μ := eq_of_const_mem_ultrafilter hU hμ_reg hconst hcard
      exact hκ_eq.trans_le (hμ_le_τ.trans (Order.le_succ τ))
    · let Y := {i ∈ X | a i < μ}
      let ν : Cardinal.{u} := ⨆ i : Y, a i.val
      have hν_lt : ν < μ := by
        refine Cardinal.iSup_lt_of_lt_cof_ord ?_ fun i ↦ i.property.2
        rw [hμ_reg.cof_ord]
        exact (Cardinal.mk_set_le Y).trans_lt (hι.trans_lt hℵ₀_lt_μ)
      exact False.elim (hμ_min ν hν_lt ⟨Y, hlt_mem, fun i hi ↦
        le_ciSup (Cardinal.bddAbove_of_small) (⟨i, hi⟩ : Y)⟩)

/-- Under `Cardinal.ShelahStrongHypothesis`, the direct product of any countable family of
uncountable regular cardinals `≤ τ` has cofinality `≤ Order.succ τ`. -/
theorem cof_pi_le_succ_of_ssh_of_countable
    (hssh : Cardinal.ShelahStrongHypothesis.{u}) {ι : Type u} (hι : #ι ≤ ℵ₀)
    {a : ι → Cardinal.{u}} {τ : Cardinal.{u}}
    (ha : ∀ i, (a i).IsRegular ∧ ℵ₀ < a i ∧ a i ≤ τ) :
    Order.cof (∀ i, (a i).ord.ToType) ≤ Order.succ τ := by
  by_cases hne : Nonempty ι
  · have hprog : IsProgressiveRegularFamily a :=
      isProgressiveRegularFamily_iff.mpr fun i ↦ ⟨(ha i).1, hι.trans_lt (ha i).2.1⟩
    obtain ⟨m, hm⟩ := exists_isGreatest_pcfSet_of_isProgressiveRegularFamily hprog
    rw [cof_pi_eq_max_pcfSet_of_isProgressiveRegularFamily hprog hm]
    exact le_succ_of_mem_pcfSet_of_ssh_of_countable hssh hι ha hm.1
  · rw [not_nonempty_iff] at hne
    have h1 : Order.cof (∀ i, (a i).ord.ToType) = 1 :=
      Order.cof_eq_one_iff.mpr ⟨fun i ↦ isEmptyElim i, fun _ i ↦ isEmptyElim i⟩
    rw [h1]
    exact Cardinal.one_le_iff_pos.mpr (zero_le.trans_lt (Order.lt_succ τ))

private lemma cof_ord_eq_of_strictMono_iSup {θ μ : Cardinal.{u}} (hθ : θ.IsRegular)
    {a : θ.ord.ToType → Cardinal.{u}} (ha_mono : StrictMono a)
    (ha_lt : ∀ i, a i < μ) (ha_sup : ⨆ i, a i = μ) :
    μ.ord.cof = θ := by
  have hf_ex : ∀ i : θ.ord.ToType, ∃ y : μ.ord.ToType,
      Ordinal.typein (· < · : μ.ord.ToType → μ.ord.ToType → Prop) y = (a i).ord := fun i ↦
    Ordinal.typein_surj (· < ·)
      (by rw [Ordinal.type_toType]; exact Cardinal.ord_lt_ord.mpr (ha_lt i))
  choose f hf using hf_ex
  have hf_mono : StrictMono f := fun i j hij ↦ by
    rw [← Ordinal.typein_lt_typein (· < ·), hf i, hf j]
    exact Cardinal.ord_lt_ord.mpr (ha_mono hij)
  have hf_cof : IsCofinal (Set.range f) := by
    intro y
    have hy_card : #(Set.Iio y) < ⨆ i, a i :=
      lt_of_lt_of_eq
        ((Cardinal.mk_Iio_lt y (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
          (mk_ord_toType μ)) ha_sup.symm
    have hex : ∃ i : θ.ord.ToType, #(Set.Iio y) < a i := by
      by_contra! hall
      exact hy_card.not_ge (ciSup_le' hall)
    obtain ⟨i, hi⟩ := hex
    refine ⟨f i, Set.mem_range_self i, ?_⟩
    have hlt : Ordinal.typein (· < · : μ.ord.ToType → μ.ord.ToType → Prop) y <
        Ordinal.typein (· < · : μ.ord.ToType → μ.ord.ToType → Prop) (f i) := by
      rw [hf i, Cardinal.lt_ord, Ordinal.card_typein]
      exact hi
    exact ((Ordinal.typein_lt_typein (· < · : μ.ord.ToType → μ.ord.ToType → Prop)).mp hlt).le
  have hc := Order.cof_congr_of_strictMono hf_mono hf_cof
  rw [Ordinal.cof_toType, Ordinal.cof_toType, hθ.cof_ord] at hc
  exact hc.symm

/-- Under `Cardinal.ShelahStrongHypothesis`, every `κ ∈ pcfSet a` for a strictly increasing
`ω₁`-sequence `a` of regular cardinals `> ℵ₁` bounded by `τ` satisfies `κ ≤ Order.succ τ`. -/
theorem le_succ_of_mem_pcfSet_of_ssh_of_strictMono_aleph_one
    (hssh : Cardinal.ShelahStrongHypothesis.{u})
    {a : (ℵ₁ : Cardinal.{u}).ord.ToType → Cardinal.{u}} {τ : Cardinal.{u}}
    (ha_mono : StrictMono a) (ha : ∀ i, (a i).IsRegular ∧ ℵ₁ < a i ∧ a i ≤ τ)
    {κ : Cardinal.{u}} (hκ : κ ∈ pcfSet a) : κ ≤ Order.succ τ := by
  obtain ⟨U, hU⟩ := mem_pcfSet_iff.mp hκ
  let S_bdd : Set Cardinal.{u} := {ν : Cardinal.{u} | ∃ X ∈ U, ∀ i ∈ X, a i ≤ ν}
  have hS_ne : S_bdd.Nonempty := ⟨τ, Set.univ, U.univ_sets, fun i _ ↦ (ha i).2.2⟩
  set μ : Cardinal.{u} := wellFounded_lt.min S_bdd hS_ne
  obtain ⟨X, hXU, hX_le⟩ := wellFounded_lt.min_mem S_bdd hS_ne
  have hμ_le_τ : μ ≤ τ := le_of_not_gt (wellFounded_lt.not_lt_min S_bdd
    (⟨Set.univ, U.univ_sets, fun i _ ↦ (ha i).2.2⟩ : τ ∈ S_bdd))
  have hμ_min : ∀ ν < μ, ¬ ∃ Y ∈ U, ∀ i ∈ Y, a i ≤ ν := fun ν hν hmem ↦
    wellFounded_lt.not_lt_min S_bdd hmem hν
  obtain ⟨i₀, hi₀⟩ := U.nonempty_of_mem hXU
  have hℵ₁_lt_μ : ℵ₁ < μ := (ha i₀).2.1.trans_le (hX_le i₀ hi₀)
  have hℵ₀_lt_μ : ℵ₀ < μ := Cardinal.aleph0_lt_aleph_one.trans hℵ₁_lt_μ
  by_cases hμ_sing : μ.IsSingular
  · have hX_lt : ∀ i ∈ X, a i < μ := fun i hi ↦
      (hX_le i hi).lt_of_ne fun heq ↦ hμ_sing.not_isRegular (by
        have h' : a i = μ := heq
        rw [← h']
        exact (ha i).1)
    by_cases hseg : ∃ β : (ℵ₁ : Cardinal.{u}).ord.ToType, Set.Iio β ∈ U
    · obtain ⟨β, hβU⟩ := hseg
      let S : Set (ℵ₁ : Cardinal.{u}).ord.ToType := X ∩ Set.Iio β
      have hSU : S ∈ U := U.inter_sets hXU hβU
      obtain ⟨J, hJ_iff, htcf⟩ := isTrueCofinality_restrict_of_mem hU hSU (fun i ↦ (ha i).1.pos)
      have hS_cnt : #S ≤ ℵ₀ := by
        have hlt : #(Set.Iio β) < Order.succ (ℵ₀ : Cardinal.{u}) := by
          rw [Cardinal.succ_aleph0]
          exact (Cardinal.mk_Iio_lt β (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
            (mk_ord_toType ℵ₁)
        exact (Cardinal.mk_le_mk_of_subset Set.inter_subset_right).trans (Order.le_of_lt_succ hlt)
      have hlim : ∀ ν < μ, {i : S | a i.val ≤ ν} ∈ J := fun ν hν ↦ by
        rw [hJ_iff]
        by_contra hnot
        have hmem : Subtype.val '' {i : S | a i.val ≤ ν} ∈ U :=
          Ultrafilter.compl_notMem_iff.mp hnot
        exact hμ_min ν hν ⟨_, hmem, by rintro _ ⟨⟨i, _⟩, hi, rfl⟩; exact hi⟩
      have hκ_le : κ ≤ Cardinal.pseudoPower μ :=
        le_pseudoPower_of_witness hμ_sing
          (hS_cnt.trans (aleph0_le_cof_ord_of_isSingular hμ_sing))
          (hS_cnt.trans_lt hℵ₀_lt_μ) (fun i ↦ ⟨(ha i.val).1, hX_lt i.val i.property.1⟩) hlim htcf
      rw [hssh.pseudoPower_eq hμ_sing] at hκ_le
      exact hκ_le.trans (Order.succ_le_succ hμ_le_τ)
    · push Not at hseg
      have hnomax : NoMaxOrder (ℵ₁ : Cardinal.{u}).ord.ToType :=
        Cardinal.noMaxOrder Cardinal.isRegular_aleph_one.aleph0_le
      have ha_lt_μ : ∀ i, a i < μ := fun i ↦ by
        by_contra! hge
        obtain ⟨j, hij⟩ := exists_gt i
        have hIci : Set.Ici j ∈ U := by
          have hc : (Set.Iio j)ᶜ = Set.Ici j := Set.compl_Iio
          exact hc ▸ Ultrafilter.compl_mem_iff_notMem.mpr (hseg j)
        obtain ⟨k, hkX, hkj⟩ := U.nonempty_of_mem (U.inter_sets hXU hIci)
        have h1 : μ < a k := hge.trans_lt (ha_mono (hij.trans_le hkj))
        exact h1.not_ge (hX_le k hkX)
      have ha_sup : ⨆ i, a i = μ := by
        refine le_antisymm (ciSup_le' fun i ↦ (ha_lt_μ i).le) ?_
        by_contra! hlt
        exact hμ_min (⨆ i, a i) hlt ⟨Set.univ, U.univ_sets, fun i _ ↦
          le_ciSup Cardinal.bddAbove_of_small i⟩
      have hcof_eq : μ.ord.cof = ℵ₁ :=
        cof_ord_eq_of_strictMono_iSup Cardinal.isRegular_aleph_one ha_mono ha_lt_μ ha_sup
      obtain ⟨J, hJ_iff, htcf⟩ := isTrueCofinality_restrict_of_mem hU hXU (fun i ↦ (ha i).1.pos)
      have hX_le_ℵ₁ : #X ≤ ℵ₁ := (Cardinal.mk_set_le X).trans_eq (mk_ord_toType ℵ₁)
      have hlim : ∀ ν < μ, {i : X | a i.val ≤ ν} ∈ J := fun ν hν ↦ by
        rw [hJ_iff]
        by_contra hnot
        have hmem : Subtype.val '' {i : X | a i.val ≤ ν} ∈ U :=
          Ultrafilter.compl_notMem_iff.mp hnot
        exact hμ_min ν hν ⟨_, hmem, by rintro _ ⟨⟨i, _⟩, hi, rfl⟩; exact hi⟩
      have hκ_le : κ ≤ Cardinal.pseudoPower μ :=
        le_pseudoPower_of_witness hμ_sing (hX_le_ℵ₁.trans_eq hcof_eq.symm)
          (hX_le_ℵ₁.trans_lt hℵ₁_lt_μ) (fun i ↦ ⟨(ha i.val).1, hX_lt i.val i.property⟩) hlim htcf
      rw [hssh.pseudoPower_eq hμ_sing] at hκ_le
      exact hκ_le.trans (Order.succ_le_succ hμ_le_τ)
  · have hμ_reg : μ.IsRegular := Cardinal.IsRegular.of_not_isSingular hℵ₀_lt_μ.le hμ_sing
    have hpart : X = {i ∈ X | a i = μ} ∪ {i ∈ X | a i < μ} := by
      ext i
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      exact ⟨fun hi ↦ (hX_le i hi).eq_or_lt.imp (fun h ↦ ⟨hi, h⟩) (fun h ↦ ⟨hi, h⟩),
        fun h ↦ h.elim (fun h' ↦ h'.1) (fun h' ↦ h'.1)⟩
    rcases (Ultrafilter.union_mem_iff.mp (hpart ▸ hXU)) with heq_mem | hlt_mem
    · have hconst : {i | a i = μ} ∈ U := U.sets_of_superset heq_mem fun _ h ↦ h.2
      have hcard : #{i | a i = μ} < μ :=
        ((Cardinal.mk_subtype_le _).trans_eq (mk_ord_toType ℵ₁)).trans_lt hℵ₁_lt_μ
      have hκ_eq : κ = μ := eq_of_const_mem_ultrafilter hU hμ_reg hconst hcard
      exact hκ_eq.trans_le (hμ_le_τ.trans (Order.le_succ τ))
    · let Y := {i ∈ X | a i < μ}
      let ν : Cardinal.{u} := ⨆ i : Y, a i.val
      have hν_lt : ν < μ := by
        refine Cardinal.iSup_lt_of_lt_cof_ord ?_ fun i ↦ i.property.2
        rw [hμ_reg.cof_ord]
        exact ((Cardinal.mk_set_le Y).trans_eq (mk_ord_toType ℵ₁)).trans_lt hℵ₁_lt_μ
      exact False.elim (hμ_min ν hν_lt ⟨Y, hlt_mem, fun i hi ↦
        le_ciSup Cardinal.bddAbove_of_small (⟨i, hi⟩ : Y)⟩)

/-- Under `Cardinal.ShelahStrongHypothesis`, the direct product of any strictly increasing
`ω₁`-sequence of regular cardinals `> ℵ₁` bounded by `τ` has cofinality `≤ Order.succ τ`. -/
theorem cof_pi_le_succ_of_ssh_of_strictMono_aleph_one
    (hssh : Cardinal.ShelahStrongHypothesis.{u})
    {a : (ℵ₁ : Cardinal.{u}).ord.ToType → Cardinal.{u}} {τ : Cardinal.{u}}
    (ha_mono : StrictMono a) (ha : ∀ i, (a i).IsRegular ∧ ℵ₁ < a i ∧ a i ≤ τ) :
    Order.cof (∀ i, (a i).ord.ToType) ≤ Order.succ τ := by
  have : Nonempty (ℵ₁ : Cardinal.{u}).ord.ToType :=
    nonempty_toType Cardinal.isRegular_aleph_one.pos
  have hprog : IsProgressiveRegularFamily a :=
    isProgressiveRegularFamily_iff.mpr fun i ↦
      ⟨(ha i).1, (mk_ord_toType ℵ₁).trans_lt (ha i).2.1⟩
  obtain ⟨m, hm⟩ := exists_isGreatest_pcfSet_of_isProgressiveRegularFamily hprog
  rw [cof_pi_eq_max_pcfSet_of_isProgressiveRegularFamily hprog hm]
  exact le_succ_of_mem_pcfSet_of_ssh_of_strictMono_aleph_one hssh ha_mono ha hm.1

end SshProductBounds

/-! ### Section 2: Covering families at `cf(η) = ℵ₁` and regressive domination scales -/

section CoveringAndScale

/-- A cardinal `η` admits a covering family of size `≤ μ` for `≤ θ`-sized subsets by `< η`-sized
sets (corresponding to $\mathrm{cov}(\eta, \eta, \theta^+, 2) \le \mu$). -/
@[expose] def HasCoveringFamily (η μ θ : Cardinal.{u}) : Prop :=
  ∃ ℱ : Set (Set η.ord.ToType),
    #ℱ ≤ μ ∧ (∀ B ∈ ℱ, #B < η) ∧ ∀ A : Set η.ord.ToType, #A ≤ θ → ∃ B ∈ ℱ, A ⊆ B

/-- Definitional unfolding of `HasCoveringFamily`. -/
theorem hasCoveringFamily_def (η μ θ : Cardinal.{u}) :
    HasCoveringFamily η μ θ =
      (∃ ℱ : Set (Set η.ord.ToType),
        #ℱ ≤ μ ∧ (∀ B ∈ ℱ, #B < η) ∧ ∀ A : Set η.ord.ToType, #A ≤ θ → ∃ B ∈ ℱ, A ⊆ B) :=
  rfl

/-- Characterization of `HasCoveringFamily`. -/
theorem hasCoveringFamily_iff {η μ θ : Cardinal.{u}} :
    HasCoveringFamily η μ θ ↔
      ∃ ℱ : Set (Set η.ord.ToType),
        #ℱ ≤ μ ∧ (∀ B ∈ ℱ, #B < η) ∧ ∀ A : Set η.ord.ToType, #A ≤ θ → ∃ B ∈ ℱ, A ⊆ B :=
  Iff.rfl

/-- Every covering family of `< η`-sized sets for countable subsets lifts, under the inductive
countable-covering hypothesis below `η`, to a cofinal family in
`PaperLib.Order.CountableSubsetPoset η.ord.ToType`. -/
theorem cof_countableSubsetPoset_le_of_hasCoveringFamily {η μ : Cardinal.{u}}
    (hη_le : η ≤ μ) (hη_inf : ℵ₀ ≤ η) (hcov : HasCoveringFamily η μ ℵ₀)
    (hrec : ∀ ν < η,
      Order.cof (PaperLib.Order.CountableSubsetPoset ν.ord.ToType) ≤ Order.succ ν) :
    Order.cof (PaperLib.Order.CountableSubsetPoset η.ord.ToType) ≤ μ := by
  obtain ⟨ℱ, hℱ_card, hℱ_lt, hℱ_cov⟩ := hcov
  have hB_cof : ∀ B : ℱ, ∃ 𝒢 : Set (PaperLib.Order.CountableSubsetPoset B.val),
      IsCofinal 𝒢 ∧ #𝒢 ≤ η := fun B ↦ by
    obtain ⟨𝒢, h𝒢_cof, h𝒢_card⟩ := Order.exists_cof_eq (PaperLib.Order.CountableSubsetPoset B.val)
    refine ⟨𝒢, h𝒢_cof, h𝒢_card.trans_le ?_⟩
    have hmk : #B.val = #(#B.val).ord.ToType := (mk_ord_toType #B.val).symm
    obtain ⟨e⟩ := Cardinal.eq.mp hmk
    have heq := (PaperLib.Order.CountableSubsetPoset.tukeyEquiv_of_equiv e).cof_congr
    rw [heq]
    exact (hrec #B.val (hℱ_lt B.val B.property)).trans (Order.succ_le_of_lt
        (hℱ_lt B.val B.property))
  choose 𝒢 h𝒢_cof h𝒢_card using hB_cof
  let 𝔓 : Set (PaperLib.Order.CountableSubsetPoset η.ord.ToType) :=
    ⋃ B : ℱ, (PaperLib.Order.CountableSubsetPoset.map Subtype.val) '' (𝒢 B)
  have h𝔓_cof : IsCofinal 𝔓 := by
    intro C
    have hC_card : #(C : Set η.ord.ToType) ≤ ℵ₀ :=
        Cardinal.mk_le_aleph0_iff.mpr C.property.to_subtype
    obtain ⟨B, hBmem, hCB⟩ := hℱ_cov (C : Set η.ord.ToType) hC_card
    let C' : PaperLib.Order.CountableSubsetPoset B :=
      PaperLib.Order.CountableSubsetPoset.ofCountable (Subtype.val ⁻¹' (C : Set η.ord.ToType))
        (C.property.preimage Subtype.val_injective)
    obtain ⟨D, hDmem, hCD⟩ := h𝒢_cof ⟨B, hBmem⟩ C'
    refine ⟨PaperLib.Order.CountableSubsetPoset.map Subtype.val D,
      Set.mem_iUnion.mpr ⟨⟨B, hBmem⟩, D, hDmem, rfl⟩, fun x hx ↦ ?_⟩
    exact PaperLib.Order.CountableSubsetPoset.mem_map.mpr ⟨⟨x, hCB hx⟩, hCD hx, rfl⟩
  have h𝔓_card : #𝔓 ≤ μ := by
    calc #𝔓 ≤ Cardinal.sum (fun B : ℱ ↦
            #((PaperLib.Order.CountableSubsetPoset.map Subtype.val) '' (𝒢 B))) :=
          Cardinal.mk_iUnion_le_sum_mk
      _ ≤ #ℱ * ⨆ B : ℱ, #((PaperLib.Order.CountableSubsetPoset.map Subtype.val) '' (𝒢 B)) :=
          Cardinal.sum_le_mk_mul_iSup _
      _ ≤ μ * η := mul_le_mul' hℱ_card
          (ciSup_le' fun B ↦ Cardinal.mk_image_le.trans (h𝒢_card B))
      _ ≤ μ * μ := mul_le_mul_of_nonneg_left hη_le zero_le
      _ = μ := Cardinal.mul_eq_self (hη_inf.trans hη_le)
  exact (Order.cof_le h𝔓_cof).trans h𝔓_card

/-- The cardinal `#(Set.Iio x)` associated with an index `x : lam.ord.ToType`. -/
@[expose] def cardIdx {lam : Cardinal.{u}} (x : lam.ord.ToType) : Cardinal.{u} := #(Set.Iio x)

/-- Definitional unfolding of `cardIdx`. -/
theorem cardIdx_def {lam : Cardinal.{u}} (x : lam.ord.ToType) :
    cardIdx x = #(Set.Iio x) := rfl

/-- An index `x : lam.ord.ToType` represents an uncountable regular cardinal `< lam` if `x` is
the initial ordinal of `cardIdx x`, `cardIdx x` is regular, and `ℵ₀ < cardIdx x`. -/
@[expose] def IsRegIdx {lam : Cardinal.{u}} (x : lam.ord.ToType) : Prop :=
  (cardIdx x).ord = Ordinal.typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop) x ∧
  (cardIdx x).IsRegular ∧ ℵ₀ < cardIdx x

/-- Definitional unfolding of `IsRegIdx`. -/
theorem isRegIdx_def {lam : Cardinal.{u}} (x : lam.ord.ToType) :
    IsRegIdx x =
      ((cardIdx x).ord = Ordinal.typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop) x ∧
       (cardIdx x).IsRegular ∧ ℵ₀ < cardIdx x) :=
  rfl

/-- For every index `x : lam.ord.ToType`, `cardIdx x < lam`. -/
theorem cardIdx_lt {lam : Cardinal.{u}} (x : lam.ord.ToType) : cardIdx x < lam :=
  (Cardinal.mk_Iio_lt x (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq (mk_ord_toType lam)

/-- Monotonicity of `cardIdx`. -/
theorem cardIdx_mono {lam : Cardinal.{u}} {x y : lam.ord.ToType} (hxy : x ≤ y) :
    cardIdx x ≤ cardIdx y :=
  Cardinal.mk_le_mk_of_subset fun _ hz ↦ hz.trans_le hxy

/-- Every index strictly below a regular-cardinal index `x` has strictly smaller `cardIdx`. -/
theorem cardIdx_lt_of_isRegIdx {lam : Cardinal.{u}} {x y : lam.ord.ToType}
    (hx : IsRegIdx x) (hyx : y < x) : cardIdx y < cardIdx x := by
  have h1 : Ordinal.typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop) y < (cardIdx x).ord :=
    hx.1.symm ▸ (Ordinal.typein_lt_typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop)).mpr hyx
  have h2 := Cardinal.lt_ord.mp h1
  rwa [Ordinal.card_typein] at h2

/-- Every cardinal `κ < lam` is represented by its initial-ordinal index in `lam.ord.ToType`. -/
theorem exists_idx_of_card_lt {lam κ : Cardinal.{u}} (hκ : κ < lam) :
    ∃ x : lam.ord.ToType,
      Ordinal.typein (· < · : lam.ord.ToType → lam.ord.ToType → Prop) x = κ.ord ∧
      cardIdx x = κ := by
  obtain ⟨x, hx⟩ := Ordinal.typein_surj (· < · : lam.ord.ToType → lam.ord.ToType → Prop)
    (by rw [Ordinal.type_toType]; exact Cardinal.ord_lt_ord.mpr hκ)
  refine ⟨x, hx, ?_⟩
  have hcard : #(Set.Iio x) = κ := by
    rw [← Cardinal.card_ord κ, ← hx, Ordinal.card_typein]
    rfl
  exact hcard

/-- Any family of fewer than `cardIdx x` elements strictly below a regular-cardinal index `x`
has a strict upper bound below `x`. -/
theorem exists_lt_of_isRegIdx {lam : Cardinal.{u}} {x : lam.ord.ToType}
    (hx : IsRegIdx x) {α : Type u} (g : α → lam.ord.ToType)
    (hα : #α < cardIdx x) (hg : ∀ a, g a < x) :
    ∃ u : lam.ord.ToType, u < x ∧ ∀ a, g a < u := by
  have htype : Ordinal.type (· < · : Set.Iio x → Set.Iio x → Prop) = (cardIdx x).ord := by
    rw [hx.1]
    exact Ordinal.type_Iio_lt x
  have hcof : Order.cof (Set.Iio x) = cardIdx x := by
    rw [← Ordinal.cof_type (Set.Iio x), htype, hx.2.1.cof_ord]
  let g' : α → Set.Iio x := fun a ↦ ⟨g a, hg a⟩
  have hnc : ¬ IsCofinal (Set.range g') := fun hc ↦
    (hcof ▸ Order.cof_le hc).not_gt (Cardinal.mk_range_le.trans_lt hα)
  rw [IsCofinal, not_forall] at hnc
  obtain ⟨u, hu⟩ := hnc
  exact ⟨u.val, u.property, fun a ↦ lt_of_not_ge fun hle ↦ hu ⟨g' a, Set.mem_range_self a, hle⟩⟩

private lemma exists_isLUB_of_bddAbove_toType {lam : Cardinal.{u}} {S : Set lam.ord.ToType}
    (hbdd : BddAbove S) : ∃ u : lam.ord.ToType, IsLUB S u := by
  obtain ⟨u, hu_ub, hu_min⟩ := wellFounded_lt.has_min (upperBounds S) hbdd
  exact ⟨u, hu_ub, fun v hv ↦ le_of_not_gt (hu_min v hv)⟩

private noncomputable def wfSupToType {lam : Cardinal.{u}} [Nonempty lam.ord.ToType]
    (S : Set lam.ord.ToType) : lam.ord.ToType := by
  classical
  exact if h : BddAbove S then Classical.choose (exists_isLUB_of_bddAbove_toType h)
    else Classical.arbitrary lam.ord.ToType

private lemma isLUB_wfSupToType {lam : Cardinal.{u}} [Nonempty lam.ord.ToType]
    {S : Set lam.ord.ToType} (hbdd : BddAbove S) : IsLUB S (wfSupToType S) := by
  classical
  simp only [wfSupToType, hbdd, ↓reduceDIte]
  exact Classical.choose_spec (exists_isLUB_of_bddAbove_toType hbdd)

private noncomputable def regBound {lam : Cardinal.{u}} (x : lam.ord.ToType)
    (S : Set lam.ord.ToType) : lam.ord.ToType := by
  classical
  exact if h : ∃ u < x, ∀ y ∈ S, y < x → y < u then Classical.choose h else x

private lemma regBound_lt {lam : Cardinal.{u}} {x : lam.ord.ToType} {S : Set lam.ord.ToType}
    (hx : IsRegIdx x) (hS : #S < cardIdx x) : regBound x S < x := by
  classical
  have hex : ∃ u < x, ∀ y ∈ S, y < x → y < u := by
    obtain ⟨u, hux, hu⟩ := exists_lt_of_isRegIdx hx (fun y : ↑(S ∩ Set.Iio x) ↦ y.val)
      ((Cardinal.mk_le_mk_of_subset Set.inter_subset_left).trans_lt hS) (fun y ↦ y.property.2)
    exact ⟨u, hux, fun y hyS hyx ↦ hu ⟨y, hyS, hyx⟩⟩
  simp only [regBound, hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).1

private lemma lt_regBound {lam : Cardinal.{u}} {x y : lam.ord.ToType} {S : Set lam.ord.ToType}
    (hx : IsRegIdx x) (hS : #S < cardIdx x) (hyS : y ∈ S) (hyx : y < x) :
    y < regBound x S := by
  classical
  have hex : ∃ u < x, ∀ z ∈ S, z < x → z < u := by
    obtain ⟨u, hux, hu⟩ := exists_lt_of_isRegIdx hx (fun z : ↑(S ∩ Set.Iio x) ↦ z.val)
      ((Cardinal.mk_le_mk_of_subset Set.inter_subset_left).trans_lt hS) (fun z ↦ z.property.2)
    exact ⟨u, hux, fun z hzS hzx ↦ hu ⟨z, hzS, hzx⟩⟩
  simp only [regBound, hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).2 y hyS hyx

private lemma bddAbove_of_card_lt_cof_ord {lam : Cardinal.{u}} {S : Set lam.ord.ToType}
    (hS : #S < lam.ord.cof) : BddAbove S := by
  have hnc : ¬ IsCofinal S := fun hc ↦ by
    have hle := Order.cof_le hc
    rw [Ordinal.cof_toType] at hle
    exact hle.not_gt hS
  rw [IsCofinal, not_forall] at hnc
  obtain ⟨u, hu⟩ := hnc
  exact ⟨u, fun x hx ↦ le_of_not_gt fun hux ↦ hu ⟨x, hx, hux.le⟩⟩

private lemma isClub_isLimitElement_aleph_one :
    IsClub {i : (ℵ₁ : Cardinal.{u}).ord.ToType | Order.IsLimitElement i} := by
  have hnomax : NoMaxOrder (ℵ₁ : Cardinal.{u}).ord.ToType :=
    Cardinal.noMaxOrder Cardinal.isRegular_aleph_one.aleph0_le
  have hne : Nonempty (ℵ₁ : Cardinal.{u}).ord.ToType :=
    nonempty_toType Cardinal.isRegular_aleph_one.pos
  refine ⟨?_, ?_⟩
  · rw [dirSupClosed_iff_of_linearOrder]
    intro S hS hSne x hxlub
    obtain ⟨s₀, hs₀⟩ := hSne
    refine ⟨?_, fun y hyx ↦ ?_⟩
    · by_cases hlt : s₀ < x
      · exact ⟨s₀, hlt⟩
      · have hsx : s₀ = x := le_antisymm (hxlub.1 hs₀) (le_of_not_gt hlt)
        exact hsx ▸ (hS hs₀).1
    · by_contra! hall
      have hsub : ∀ s ∈ S, s ≤ y := fun s hs ↦ by
        by_contra! hys
        have hsx : s ≤ x := hxlub.1 hs
        rcases hsx.lt_or_eq with hlt | rfl
        · exact (hall s hys).not_gt hlt
        · obtain ⟨z, hyz, hzs⟩ := (hS hs).2 y hys
          exact (hall z hyz).not_gt hzs
      exact hyx.not_ge (hxlub.2 hsub)
  · intro i
    let step : ℕ → (ℵ₁ : Cardinal.{u}).ord.ToType :=
      Nat.rec (Classical.choose (exists_gt i)) fun _ prev ↦ Classical.choose (exists_gt prev)
    have hstep_gt : ∀ n, step n < step (n + 1) := fun n ↦
      Classical.choose_spec (exists_gt (step n))
    have hstep_mono : StrictMono step := strictMono_nat_of_lt_succ hstep_gt
    have hcard : #(Set.range step) < (ℵ₁ : Cardinal.{u}).ord.cof := by
      rw [Cardinal.isRegular_aleph_one.cof_ord]
      have hle : #(Set.range step) ≤ ℵ₀ := by
        simpa only [mk_nat, Cardinal.lift_aleph0, Cardinal.lift_id'] using
          (Cardinal.mk_range_le_lift (f := step))
      exact hle.trans_lt Cardinal.aleph0_lt_aleph_one
    obtain ⟨u, hulub⟩ := exists_isLUB_of_bddAbove_toType (bddAbove_of_card_lt_cof_ord hcard)
    have hiu : i ≤ u :=
      (Classical.choose_spec (exists_gt i)).le.trans (hulub.1 ⟨0, rfl⟩)
    refine ⟨u, ⟨⟨step 0, (hstep_gt 0).trans_le (hulub.1 ⟨1, rfl⟩)⟩, fun y hyu ↦ ?_⟩, hiu⟩
    have hex : ∃ n, y < step n := by
      by_contra! hall
      exact hyu.not_ge (hulub.2 (by rintro _ ⟨n, rfl⟩; exact hall n))
    obtain ⟨n, hn⟩ := hex
    exact ⟨step n, hn, (hstep_gt n).trans_le (hulub.1 ⟨n + 1, rfl⟩)⟩

private lemma fodor_aleph_one {S : Set (ℵ₁ : Cardinal.{u}).ord.ToType}
    (hS : S ∈ Order.clubFilter (ℵ₁ : Cardinal.{u}).ord.ToType
      Order.cof_aleph_one_ord_toType_ne_aleph0)
    {r : (ℵ₁ : Cardinal.{u}).ord.ToType → (ℵ₁ : Cardinal.{u}).ord.ToType}
    (hr : Set.IsRegressiveOn r S) :
    ∃ k : (ℵ₁ : Cardinal.{u}).ord.ToType, IsCofinal {i ∈ S | r i = k} := by
  by_contra! hnot
  have hbd : ∀ k : (ℵ₁ : Cardinal.{u}).ord.ToType,
      ∃ b : (ℵ₁ : Cardinal.{u}).ord.ToType, ∀ i ∈ S, r i = k → i < b := fun k ↦ by
    have hk := hnot k
    rw [IsCofinal, not_forall] at hk
    obtain ⟨b, hb⟩ := hk
    exact ⟨b, fun i hiS hrik ↦ lt_of_not_ge fun hle ↦ hb ⟨i, ⟨hiS, hrik⟩, hle⟩⟩
  choose b hb using hbd
  have hfn := Order.isFineNormal_clubFilter_aleph_one.{u}
  have hmem : ∀ k, Set.Ici (b k) ∈ Order.clubFilter (ℵ₁ : Cardinal.{u}).ord.ToType
      Order.cof_aleph_one_ord_toType_ne_aleph0 := fun k ↦ hfn.Ici_mem (b k)
  have hdiag := hfn.1.diagInter_mem hmem
  have hinter : S ∩ Set.diagInter (fun k ↦ Set.Ici (b k)) ∈
      Order.clubFilter (ℵ₁ : Cardinal.{u}).ord.ToType
        Order.cof_aleph_one_ord_toType_ne_aleph0 :=
    Filter.inter_mem hS hdiag
  have : (Order.clubFilter (ℵ₁ : Cardinal.{u}).ord.ToType
      Order.cof_aleph_one_ord_toType_ne_aleph0).NeBot := hfn.1.neBot
  obtain ⟨i, hiS, hidiag⟩ := Filter.nonempty_of_mem hinter
  have hri_lt : r i < i := hr i hiS
  have hbi : b (r i) ≤ i := hidiag (r i) hri_lt
  exact (hb (r i) i hiS rfl).not_ge hbi

private lemma exists_continuous_cofinal_aleph_one {η : Cardinal.{u}}
    (hη_gt : ℵ₁ < η) (hη_cof : η.ord.cof = ℵ₁) :
    ∃ c : (ℵ₁ : Cardinal.{u}).ord.ToType → η.ord.ToType,
      StrictMono c ∧ IsCofinal (Set.range c) ∧
      (∀ i, ℵ₁ < cardIdx (c i)) ∧
      (∀ ⦃i j : (ℵ₁ : Cardinal.{u}).ord.ToType⦄, i < j →
        Order.succ (cardIdx (c i)) < cardIdx (c j)) ∧
      (∀ i, Order.IsLimitElement i → IsLUB (c '' Set.Iio i) (c i)) := by
  classical
  have hη_sing : η.IsSingular :=
    ⟨(Cardinal.aleph0_lt_aleph_one.trans hη_gt).le, (hη_cof.trans_lt hη_gt).ne⟩
  have hη_lim : Order.IsSuccLimit η := hη_sing.isSuccLimit
  obtain ⟨S, hScof, hScard⟩ := Order.exists_cof_eq η.ord.ToType
  have hSmk : #S = #(ℵ₁ : Cardinal.{u}).ord.ToType := by
    rw [hScard, Ordinal.cof_toType, hη_cof, mk_ord_toType]
  obtain ⟨eS⟩ := Cardinal.eq.mp hSmk.symm
  obtain ⟨x₀, _, hx₀⟩ := exists_idx_of_card_lt (hη_lim.succ_lt hη_gt)
  have hstep_ex : ∀ x : η.ord.ToType, ∀ y : η.ord.ToType,
      ∃ z : η.ord.ToType, x < z ∧ y ≤ z ∧ Order.succ (cardIdx x) < cardIdx z := fun x y ↦ by
    have hlt1 : Order.succ (cardIdx x) < η := hη_lim.succ_lt (cardIdx_lt x)
    have hlt2 : Order.succ (max (Order.succ (cardIdx x)) (cardIdx y)) < η :=
      hη_lim.succ_lt (max_lt hlt1 (cardIdx_lt y))
    obtain ⟨z, _, hz⟩ := exists_idx_of_card_lt hlt2
    have hx_lt_z : x < z := by
      by_contra! hzx
      have hle := cardIdx_mono hzx
      rw [hz] at hle
      exact ((Order.lt_succ (cardIdx x)).trans_le (le_max_left _ _) |>.trans
        (Order.lt_succ _)).not_ge hle
    have hy_le_z : y ≤ z := by
      by_contra! hzy
      have hle := cardIdx_mono hzy.le
      rw [hz] at hle
      exact ((le_max_right _ _).trans_lt (Order.lt_succ _)).not_ge hle
    refine ⟨z, hx_lt_z, hy_le_z, ?_⟩
    rw [hz]
    exact (le_max_left _ _).trans_lt (Order.lt_succ _)
  let nextIdx : η.ord.ToType → η.ord.ToType → η.ord.ToType :=
    fun x y ↦ Classical.choose (hstep_ex x y)
  have hnext_spec : ∀ x y,
      x < nextIdx x y ∧ y ≤ nextIdx x y ∧ Order.succ (cardIdx x) < cardIdx (nextIdx x y) :=
    fun x y ↦ Classical.choose_spec (hstep_ex x y)
  have : Nonempty η.ord.ToType := nonempty_toType hη_sing.pos
  have hpred_ex : ∀ i : (ℵ₁ : Cardinal.{u}).ord.ToType,
      (Set.Iio i).Nonempty → ¬ Order.IsLimitElement i → ∃ j < i, ∀ k < i, k ≤ j :=
    fun i hne hlim ↦ by
      obtain ⟨j₀, hj₀⟩ := hne
      have hnot : ¬ ∀ x < i, ∃ y, x < y ∧ y < i := fun h ↦ hlim ⟨⟨j₀, hj₀⟩, h⟩
      push Not at hnot
      obtain ⟨j, hji, hjmax⟩ := hnot
      exact ⟨j, hji, fun k hki ↦ le_of_not_gt fun hjk ↦ (hjmax k hjk).not_gt hki⟩
  let c : (ℵ₁ : Cardinal.{u}).ord.ToType → η.ord.ToType :=
    WellFounded.fix wellFounded_lt fun i ih ↦
      if hne : (Set.Iio i).Nonempty then
        if hlim : Order.IsLimitElement i then
          wfSupToType (Set.range (fun k : Set.Iio i ↦ ih k.val k.property))
        else
          let j := Classical.choose (hpred_ex i hne hlim)
          nextIdx (ih j (Classical.choose_spec (hpred_ex i hne hlim)).1) (eS j).val
      else
        nextIdx x₀ (eS i).val
  have hc_eq : ∀ i, c i =
      if hne : (Set.Iio i).Nonempty then
        if hlim : Order.IsLimitElement i then
          wfSupToType (Set.range (fun k : Set.Iio i ↦ c k.val))
        else
          let j := Classical.choose (hpred_ex i hne hlim)
          nextIdx (c j) (eS j).val
      else
        nextIdx x₀ (eS i).val := fun i ↦ WellFounded.fix_eq wellFounded_lt _ i
  have hlim_lub : ∀ i, Order.IsLimitElement i → IsLUB (c '' Set.Iio i) (c i) := fun i hlim ↦ by
    have hne : (Set.Iio i).Nonempty := hlim.1
    rw [hc_eq i]
    simp only [hne, hlim, ↓reduceDIte]
    have himg : c '' Set.Iio i = Set.range (fun k : Set.Iio i ↦ c k.val) := by
      ext y; simp [Set.mem_image, Set.mem_range]
    rw [himg]
    have hcard : #(Set.range (fun k : Set.Iio i ↦ c k.val)) < η.ord.cof := by
      rw [hη_cof]
      exact Cardinal.mk_range_le.trans_lt
        ((Cardinal.mk_Iio_lt i (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
          (mk_ord_toType ℵ₁))
    exact isLUB_wfSupToType (bddAbove_of_card_lt_cof_ord hcard)
  have hc_mono_aux : ∀ b : (ℵ₁ : Cardinal.{u}).ord.ToType, ∀ a < b, c a < c b := fun b ↦
    WellFounded.induction (C := fun b ↦ ∀ a < b, c a < c b) wellFounded_lt b fun b ih a hab ↦ by
      by_cases hlim : Order.IsLimitElement b
      · obtain ⟨k, hak, hkb⟩ := hlim.2 a hab
        exact (ih k hkb a hak).trans_le ((hlim_lub b hlim).1 ⟨k, hkb, rfl⟩)
      · have hne : (Set.Iio b).Nonempty := ⟨a, hab⟩
        rw [hc_eq b]
        simp only [hne, hlim, ↓reduceDIte]
        set j := Classical.choose (hpred_ex b hne hlim)
        have hj_spec := Classical.choose_spec (hpred_ex b hne hlim)
        have haj : a ≤ j := hj_spec.2 a hab
        rcases haj.lt_or_eq with hlt | rfl
        · exact (ih j hj_spec.1 a hlt).trans (hnext_spec (c j) (eS j).val).1
        · exact (hnext_spec (c j) (eS j).val).1
  have hc_mono : StrictMono c := fun a b hab ↦ hc_mono_aux b a hab
  have hc_succ_eq : ∀ i : (ℵ₁ : Cardinal.{u}).ord.ToType,
      ∃ s : (ℵ₁ : Cardinal.{u}).ord.ToType, i < s ∧ (∀ j, i < j → s ≤ j) ∧
        c s = nextIdx (c i) (eS i).val := fun i ↦ by
    have hnomax : NoMaxOrder (ℵ₁ : Cardinal.{u}).ord.ToType :=
      Cardinal.noMaxOrder Cardinal.isRegular_aleph_one.aleph0_le
    obtain ⟨s, his, hs_min⟩ := wellFounded_lt.has_min (Set.Ioi i) (exists_gt i)
    have hne : (Set.Iio s).Nonempty := ⟨i, his⟩
    have hnlim : ¬ Order.IsLimitElement s := fun hlim ↦ by
      obtain ⟨k, hik, hks⟩ := hlim.2 i his
      exact hs_min k hik hks
    refine ⟨s, his, fun j hij ↦ le_of_not_gt (hs_min j hij), ?_⟩
    rw [hc_eq s]
    simp only [hne, hnlim, ↓reduceDIte]
    set j' := Classical.choose (hpred_ex s hne hnlim)
    have hj'_spec := Classical.choose_spec (hpred_ex s hne hnlim)
    have hij' : i = j' := le_antisymm (hj'_spec.2 i his)
      (le_of_not_gt fun hlt ↦ hs_min j' hlt hj'_spec.1)
    rw [hij']
  have hc_succ : ∀ ⦃i j : (ℵ₁ : Cardinal.{u}).ord.ToType⦄, i < j →
      Order.succ (cardIdx (c i)) < cardIdx (c j) := by
    intro i j hij
    obtain ⟨s, _, hs_le, hs_eq⟩ := hc_succ_eq i
    have h1 : Order.succ (cardIdx (c i)) < cardIdx (c s) := by
      rw [hs_eq]
      exact (hnext_spec (c i) (eS i).val).2.2
    exact h1.trans_le (cardIdx_mono (hc_mono.monotone (hs_le j hij)))
  have hc_gt : ∀ i, ℵ₁ < cardIdx (c i) := fun i ↦ by
    obtain ⟨i₀, _, hi₀_min⟩ := wellFounded_lt.has_min Set.univ ⟨i, Set.mem_univ i⟩
    have hi₀_empty : ¬ (Set.Iio i₀).Nonempty := fun ⟨k, hk⟩ ↦ hi₀_min k (Set.mem_univ k) hk
    have hc0 : c i₀ = nextIdx x₀ (eS i₀).val := by
      rw [hc_eq i₀]
      simp only [hi₀_empty, ↓reduceDIte]
    have h0 : ℵ₁ < cardIdx (c i₀) := by
      rw [hc0]
      have hx0_gt : ℵ₁ < cardIdx x₀ := hx₀.symm ▸ Order.lt_succ ℵ₁
      exact hx0_gt.trans ((Order.lt_succ _).trans (hnext_spec x₀ (eS i₀).val).2.2)
    have hi₀_le : i₀ ≤ i := le_of_not_gt (hi₀_min i (Set.mem_univ i))
    exact h0.trans_le (cardIdx_mono (hc_mono.monotone hi₀_le))
  have hc_cof : IsCofinal (Set.range c) := fun y ↦ by
    obtain ⟨s, hs, hys⟩ := hScof y
    let i := eS.symm ⟨s, hs⟩
    have his : (eS i).val = s := by simp [i]
    obtain ⟨succ_i, _, _, hcs⟩ := hc_succ_eq i
    refine ⟨c succ_i, Set.mem_range_self succ_i, hys.trans ?_⟩
    rw [hcs, ← his]
    exact (hnext_spec (c i) (eS i).val).2.1
  exact ⟨c, hc_mono, hc_cof, hc_gt, hc_succ, hlim_lub⟩

/-- **Matet (2009), Proposition 3.3**: Under `Cardinal.ShelahStrongHypothesis` and the inductive
countable-covering hypothesis below `η`, every singular cardinal `η` of cofinality `ℵ₁` satisfies
`HasCoveringFamily η (Order.succ η) ℵ₁` ($\mathrm{cov}(\eta, \eta, \aleph_2, 2) \le \eta^+$). -/
theorem hasCoveringFamily_of_cof_aleph_one_of_ssh
    (hssh : Cardinal.ShelahStrongHypothesis.{u}) {η : Cardinal.{u}}
    (hη_gt : ℵ₁ < η) (hη_cof : η.ord.cof = ℵ₁)
    (hrec : ∀ ν < η,
      Order.cof (PaperLib.Order.CountableSubsetPoset ν.ord.ToType) ≤ Order.succ ν) :
    HasCoveringFamily η (Order.succ η) ℵ₁ := by
  classical
  have hη_sing : η.IsSingular :=
    ⟨(Cardinal.aleph0_lt_aleph_one.trans hη_gt).le, (hη_cof.trans_lt hη_gt).ne⟩
  have hη_lim : Order.IsSuccLimit η := hη_sing.isSuccLimit
  obtain ⟨c, hc_mono, hc_cof, hc_gt, hc_succ, hc_lim⟩ :=
    exists_continuous_cofinal_aleph_one hη_gt hη_cof
  let a : (ℵ₁ : Cardinal.{u}).ord.ToType → Cardinal.{u} := fun i ↦ Order.succ (cardIdx (c i))
  have ha_mono : StrictMono a := fun i j hij ↦
    (hc_succ hij).trans (Order.lt_succ (cardIdx (c j)))
  have ha : ∀ i, (a i).IsRegular ∧ ℵ₁ < a i ∧ a i ≤ η := fun i ↦
    ⟨Cardinal.isRegular_succ (Cardinal.aleph0_lt_aleph_one.trans (hc_gt i)).le,
      (hc_gt i).trans (Order.lt_succ _), (hη_lim.succ_lt (cardIdx_lt (c i))).le⟩
  have hcof_pi : Order.cof (∀ i, (a i).ord.ToType) ≤ Order.succ η :=
    cof_pi_le_succ_of_ssh_of_strictMono_aleph_one hssh ha_mono ha
  obtain ⟨F, hF_cof, hF_card⟩ := Order.exists_cof_eq (∀ i, (a i).ord.ToType)
  have hF_le : #F ≤ Order.succ η := hF_card.trans_le hcof_pi
  -- For each `i`, enumerate a cofinal family of countable subsets of `Set.Iio (c i)` by `a i`.
  have hX_ex : ∀ i : (ℵ₁ : Cardinal.{u}).ord.ToType,
      ∃ X : (a i).ord.ToType → Set η.ord.ToType,
        (∀ α, (X α).Countable) ∧
        ∀ A : Set η.ord.ToType, A.Countable → A ⊆ Set.Iio (c i) → ∃ α, A ⊆ X α := fun i ↦ by
    obtain ⟨𝒢, h𝒢_cof, h𝒢_card⟩ :=
      Order.exists_cof_eq (PaperLib.Order.CountableSubsetPoset (Set.Iio (c i)))
    have hmk_i : #(Set.Iio (c i)) = #(cardIdx (c i)).ord.ToType := (mk_ord_toType _).symm
    obtain ⟨e_i⟩ := Cardinal.eq.mp hmk_i
    have h𝒢_le : #𝒢 ≤ #(a i).ord.ToType := by
      rw [h𝒢_card, mk_ord_toType,
        (PaperLib.Order.CountableSubsetPoset.tukeyEquiv_of_equiv e_i).cof_congr]
      exact hrec (cardIdx (c i)) (cardIdx_lt (c i))
    have h𝒢_ne : Nonempty 𝒢 := by
      obtain ⟨C, hCmem, _⟩ := h𝒢_cof
        (PaperLib.Order.CountableSubsetPoset.ofCountable ∅ Set.countable_empty)
      exact ⟨⟨C, hCmem⟩⟩
    obtain ⟨emb⟩ := (Cardinal.le_def 𝒢 (a i).ord.ToType).mp h𝒢_le
    let surj : (a i).ord.ToType → 𝒢 := Function.invFun emb
    refine ⟨fun α ↦ Subtype.val '' ((surj α).val : Set (Set.Iio (c i))),
      fun α ↦ (surj α).val.property.image Subtype.val, ?_⟩
    intro A hA_cnt hA_sub
    let A' : PaperLib.Order.CountableSubsetPoset (Set.Iio (c i)) :=
      PaperLib.Order.CountableSubsetPoset.ofCountable (Subtype.val ⁻¹' A)
        (hA_cnt.preimage Subtype.val_injective)
    obtain ⟨D, hDmem, hAD⟩ := h𝒢_cof A'
    refine ⟨emb ⟨D, hDmem⟩, fun x hxA ↦ ?_⟩
    have hinv : surj (emb ⟨D, hDmem⟩) = ⟨D, hDmem⟩ := Function.leftInverse_invFun emb.injective _
    dsimp only
    rw [hinv]
    exact ⟨⟨x, hA_sub hxA⟩, hAD hxA, rfl⟩
  choose X hX_cnt hX_cov using hX_ex
  -- For each `f ∈ F` and `i`, enumerate `{X i α | α < f i}` by `Set.Iio (c i)`.
  have ht_ex : ∀ (f : F) (i : (ℵ₁ : Cardinal.{u}).ord.ToType),
      ∃ t : Set.Iio (c i) → Set η.ord.ToType,
        (∀ γ, (t γ).Countable) ∧ ∀ α < f.val i, ∃ γ : Set.Iio (c i), X i α = t γ := fun f i ↦ by
    have hcard_lt : #(Set.Iio (f.val i)) < a i :=
      (Cardinal.mk_Iio_lt (f.val i) (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
        (mk_ord_toType (a i))
    have hcard_le : #(Set.Iio (f.val i)) ≤ #(Set.Iio (c i)) := Order.le_of_lt_succ hcard_lt
    obtain ⟨emb⟩ := (Cardinal.le_def (Set.Iio (f.val i)) (Set.Iio (c i))).mp hcard_le
    let t : Set.Iio (c i) → Set η.ord.ToType := fun γ ↦
      if h : ∃ α : Set.Iio (f.val i), emb α = γ then X i (Classical.choose h).val else ∅
    refine ⟨t, fun γ ↦ ?_, fun α hα ↦ ?_⟩
    · dsimp only [t]
      split_ifs
      · exact hX_cnt i _
      · exact Set.countable_empty
    · refine ⟨emb ⟨α, hα⟩, ?_⟩
      have hex : ∃ α' : Set.Iio (f.val i), emb α' = emb ⟨α, hα⟩ := ⟨⟨α, hα⟩, rfl⟩
      dsimp only [t]
      simp only [hex, ↓reduceDIte]
      have heq : Classical.choose hex = ⟨α, hα⟩ := emb.injective (Classical.choose_spec hex)
      rw [heq]
  choose t ht_cnt ht_cov using ht_ex
  let Y : F → (ℵ₁ : Cardinal.{u}).ord.ToType → Set η.ord.ToType := fun f k ↦
    ⋃ (i : (ℵ₁ : Cardinal.{u}).ord.ToType) (γ : Set.Iio (c i)),
      if γ.val < c k then t f i γ else ∅
  have hY_lt : ∀ f k, #(Y f k) < η := fun f k ↦ by
    let Uf : (ℵ₁ : Cardinal.{u}).ord.ToType × Set.Iio (c k) → Set η.ord.ToType := fun p ↦
      if h : p.2.val < c p.1 then t f p.1 ⟨p.2.val, h⟩ else ∅
    have hsub : Y f k ⊆ ⋃ p, Uf p := by
      intro x hx
      simp only [Y, Set.mem_iUnion] at hx
      rcases hx with ⟨i, γ, hx'⟩
      by_cases hlt : γ.val < c k
      · simp only [hlt, ↓reduceIte] at hx'
        refine Set.mem_iUnion.mpr ⟨(i, ⟨γ.val, hlt⟩), ?_⟩
        dsimp only [Uf]
        split_ifs with h'
        · exact hx'
        · exact False.elim (h' γ.property)
      · simp only [hlt, ↓reduceIte] at hx'
        exact False.elim hx'
    have hcard_le : #(Y f k) ≤
        #((ℵ₁ : Cardinal.{u}).ord.ToType × Set.Iio (c k)) * ℵ₀ := by
      calc #(Y f k) ≤ #(⋃ p, Uf p) := Cardinal.mk_le_mk_of_subset hsub
        _ ≤ Cardinal.sum (fun p ↦ #(Uf p)) := Cardinal.mk_iUnion_le_sum_mk
        _ ≤ #((ℵ₁ : Cardinal.{u}).ord.ToType × Set.Iio (c k)) * ⨆ p, #(Uf p) :=
            Cardinal.sum_le_mk_mul_iSup _
        _ ≤ #((ℵ₁ : Cardinal.{u}).ord.ToType × Set.Iio (c k)) * ℵ₀ := by
            refine mul_le_mul_of_nonneg_left (ciSup_le' fun p ↦ ?_) zero_le
            dsimp only [Uf]
            split_ifs
            · exact Cardinal.mk_le_aleph0_iff.mpr (ht_cnt f p.1 _).to_subtype
            · exact Cardinal.mk_le_aleph0_iff.mpr Set.countable_empty.to_subtype
    have hprod_eq : #((ℵ₁ : Cardinal.{u}).ord.ToType × Set.Iio (c k)) * ℵ₀ = cardIdx (c k) := by
      rw [Cardinal.mk_prod, mk_ord_toType, Cardinal.lift_id, Cardinal.lift_id]
      change (ℵ₁ * cardIdx (c k)) * ℵ₀ = cardIdx (c k)
      have h1 : ℵ₁ * cardIdx (c k) = cardIdx (c k) :=
        Cardinal.mul_eq_right (Cardinal.aleph0_lt_aleph_one.trans (hc_gt k)).le
          (hc_gt k).le Cardinal.isRegular_aleph_one.ne_zero
      rw [h1]
      exact Cardinal.mul_eq_left (Cardinal.aleph0_lt_aleph_one.trans (hc_gt k)).le
        (Cardinal.aleph0_lt_aleph_one.trans (hc_gt k)).le Cardinal.aleph0_ne_zero
    exact (hcard_le.trans_eq hprod_eq).trans_lt (cardIdx_lt (c k))
  let ℱ : Set (Set η.ord.ToType) :=
    Set.range (fun p : F × (ℵ₁ : Cardinal.{u}).ord.ToType ↦ Y p.1 p.2)
  refine ⟨ℱ, ?_, ?_, ?_⟩
  · calc #ℱ ≤ #(F × (ℵ₁ : Cardinal.{u}).ord.ToType) := Cardinal.mk_range_le
      _ = #F * ℵ₁ := by rw [Cardinal.mk_prod, mk_ord_toType, Cardinal.lift_id, Cardinal.lift_id]
      _ ≤ Order.succ η * ℵ₁ := mul_le_mul_of_nonneg_right hF_le zero_le
      _ = Order.succ η := Cardinal.mul_eq_left
          (Cardinal.aleph0_lt_aleph_one.trans (hη_gt.trans (Order.lt_succ η))).le
          (hη_gt.trans (Order.lt_succ η)).le Cardinal.isRegular_aleph_one.ne_zero
  · rintro _ ⟨⟨f, k⟩, rfl⟩
    exact hY_lt f k
  · intro A hA_card
    by_cases hAne : A.Nonempty
    · have hA_le : #A ≤ #(ℵ₁ : Cardinal.{u}).ord.ToType := by rw [mk_ord_toType]; exact hA_card
      obtain ⟨emb⟩ := (Cardinal.le_def A (ℵ₁ : Cardinal.{u}).ord.ToType).mp hA_le
      have : Nonempty A := hAne.to_subtype
      let eA : (ℵ₁ : Cardinal.{u}).ord.ToType → η.ord.ToType := fun j ↦ (Function.invFun emb j).val
      have hA_rng : A ⊆ Set.range eA := fun x hx ↦
        ⟨emb ⟨x, hx⟩, by
          dsimp only [eA]
          exact congrArg Subtype.val (Function.leftInverse_invFun emb.injective ⟨x, hx⟩)⟩
      have hAi_cov : ∀ i : (ℵ₁ : Cardinal.{u}).ord.ToType,
          ∃ α : (a i).ord.ToType, Set.Iio (c i) ∩ (eA '' Set.Iio i) ⊆ X i α := fun i ↦ by
        have hIio_cnt : (Set.Iio i).Countable := by
          have hlt : #(Set.Iio i) < Order.succ (ℵ₀ : Cardinal.{u}) := by
            rw [Cardinal.succ_aleph0]
            exact (Cardinal.mk_Iio_lt i (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
              (mk_ord_toType ℵ₁)
          exact Cardinal.mk_le_aleph0_iff.mp (Order.le_of_lt_succ hlt)
        exact hX_cov i _ ((hIio_cnt.image eA).mono Set.inter_subset_right) Set.inter_subset_left
      choose g hg using hAi_cov
      have hnomax_a : ∀ i, NoMaxOrder (a i).ord.ToType := fun i ↦
        Cardinal.noMaxOrder (ha i).1.aleph0_le
      choose g' hg' using fun i ↦ exists_gt (g i)
      obtain ⟨f₀, hf₀mem, hf₀ge⟩ := hF_cof g'
      let f : F := ⟨f₀, hf₀mem⟩
      have hgf : ∀ i, g i < f.val i := fun i ↦ (hg' i).trans_le (hf₀ge i)
      choose γ hγ using fun i ↦ ht_cov f i (g i) (hgf i)
      let L : Set (ℵ₁ : Cardinal.{u}).ord.ToType := {i | Order.IsLimitElement i}
      have hr_ex : ∀ i, ∃ k : (ℵ₁ : Cardinal.{u}).ord.ToType,
          Order.IsLimitElement i → k < i ∧ (γ i).val < c k := fun i ↦ by
        by_cases hlim : Order.IsLimitElement i
        · have hlub := hc_lim i hlim
          have hex : ∃ k < i, (γ i).val < c k := by
            by_contra! hall
            exact (γ i).property.not_ge (hlub.2 (by rintro _ ⟨k, hki, rfl⟩; exact hall k hki))
          obtain ⟨k, hki, hγk⟩ := hex
          exact ⟨k, fun _ ↦ ⟨hki, hγk⟩⟩
        · exact ⟨i, fun h ↦ False.elim (hlim h)⟩
      choose r hr using hr_ex
      have hL_mem : L ∈ Order.clubFilter (ℵ₁ : Cardinal.{u}).ord.ToType
          Order.cof_aleph_one_ord_toType_ne_aleph0 :=
        Order.mem_clubFilter_iff.mpr ⟨L, Set.Subset.rfl, isClub_isLimitElement_aleph_one⟩
      have hr_reg : Set.IsRegressiveOn r L := fun i hi ↦ (hr i hi).1
      obtain ⟨k, hk_cof⟩ := fodor_aleph_one hL_mem hr_reg
      refine ⟨Y f k, ⟨(f, k), rfl⟩, fun x hxA ↦ ?_⟩
      obtain ⟨j, rfl⟩ := hA_rng hxA
      obtain ⟨_, ⟨i₁, rfl⟩, hxi₁⟩ := hc_cof (eA j)
      have hnomax₁ : NoMaxOrder (ℵ₁ : Cardinal.{u}).ord.ToType :=
        Cardinal.noMaxOrder Cardinal.isRegular_aleph_one.aleph0_le
      obtain ⟨i₂, hi₂⟩ := exists_gt (max j i₁)
      obtain ⟨i, ⟨hiL, hrik⟩, hi₂i⟩ := hk_cof i₂
      have hji : j < i := (le_max_left j i₁).trans_lt (hi₂.trans_le hi₂i)
      have hi₁i : i₁ < i := (le_max_right j i₁).trans_lt (hi₂.trans_le hi₂i)
      have hxci : eA j < c i := hxi₁.trans_lt (hc_mono hi₁i)
      have hxX : eA j ∈ X i (g i) := hg i ⟨hxci, ⟨j, hji, rfl⟩⟩
      rw [hγ i] at hxX
      have hγk : (γ i).val < c k := hrik ▸ (hr i hiL).2
      refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨γ i, ?_⟩⟩
      simp only [hγk, ↓reduceIte]
      exact hxX
    · rw [Set.not_nonempty_iff_eq_empty] at hAne
      obtain ⟨f₀, hf₀mem, _⟩ := hF_cof (fun i ↦
        Classical.choice (nonempty_toType (ha i).1.pos))
      have : Nonempty (ℵ₁ : Cardinal.{u}).ord.ToType :=
        nonempty_toType Cardinal.isRegular_aleph_one.pos
      exact ⟨Y ⟨f₀, hf₀mem⟩ (Classical.arbitrary _), ⟨(⟨f₀, hf₀mem⟩, Classical.arbitrary _), rfl⟩,
        hAne ▸ Set.empty_subset _⟩

/-- Under `Cardinal.ShelahStrongHypothesis` and the inductive countable-covering hypothesis below
`η`, every singular cardinal `η` with `η.ord.cof = ℵ₁` carries a `<_{J^{bd}_η}`-strictly
increasing sequence `F` of length `η⁺` of regressive functions on `IsRegIdx` dominating every
regressive function on any subset `S ⊆ η.ord.ToType` of size `≤ ℵ₁` modulo `J^{bd}_η`. -/
theorem exists_regDomScale_of_cof_aleph_one_of_ssh
    (hssh : Cardinal.ShelahStrongHypothesis.{u}) {η : Cardinal.{u}}
    (hη_gt : ℵ₁ < η) (hη_cof : η.ord.cof = ℵ₁)
    (hrec : ∀ ν < η,
      Order.cof (PaperLib.Order.CountableSubsetPoset ν.ord.ToType) ≤ Order.succ ν) :
    ∃ F : (Order.succ η).ord.ToType → η.ord.ToType → η.ord.ToType,
      (∀ α x, IsRegIdx x → F α x < x) ∧
      (∀ ⦃α β : (Order.succ η).ord.ToType⦄, α < β →
        ∃ b : η.ord.ToType, ∀ x, b ≤ x → IsRegIdx x → F α x < F β x) ∧
      ∀ (S : Set η.ord.ToType) (g : η.ord.ToType → η.ord.ToType),
        #S ≤ ℵ₁ → (∀ x ∈ S, IsRegIdx x → g x < x) →
        ∃ α : (Order.succ η).ord.ToType, ∃ b : η.ord.ToType,
          ∀ x ∈ S, b ≤ x → IsRegIdx x → g x < F α x := by
  classical
  have hη_sing : η.IsSingular :=
    ⟨(Cardinal.aleph0_lt_aleph_one.trans hη_gt).le, (hη_cof.trans_lt hη_gt).ne⟩
  have hη_lim : Order.IsSuccLimit η := hη_sing.isSuccLimit
  have hη_nomax : NoMaxOrder η.ord.ToType := Cardinal.noMaxOrder hη_sing.aleph0_le
  obtain ⟨ℱ, hℱ_card, hℱ_lt, hℱ_cov⟩ :=
    hasCoveringFamily_of_cof_aleph_one_of_ssh hssh hη_gt hη_cof hrec
  -- Enumerate `ℱ` by `(Order.succ η).ord.ToType`.
  have hℱ_ne : Nonempty ℱ := by
    obtain ⟨B, hBmem, _⟩ := hℱ_cov ∅ (by simp)
    exact ⟨⟨B, hBmem⟩⟩
  have hℱ_le : #ℱ ≤ #(Order.succ η).ord.ToType := by rw [mk_ord_toType]; exact hℱ_card
  obtain ⟨embℱ⟩ := (Cardinal.le_def ℱ (Order.succ η).ord.ToType).mp hℱ_le
  let H : (Order.succ η).ord.ToType → Set η.ord.ToType := fun α ↦ (Function.invFun embℱ α).val
  have hH_lt : ∀ α, #(H α) < η := fun α ↦ hℱ_lt _ (Function.invFun embℱ α).property
  have hH_cov : ∀ A : Set η.ord.ToType, #A ≤ ℵ₁ → ∃ α, A ⊆ H α := fun A hA ↦ by
    obtain ⟨B, hBmem, hAB⟩ := hℱ_cov A hA
    refine ⟨embℱ ⟨B, hBmem⟩, ?_⟩
    have hinv : Function.invFun embℱ (embℱ ⟨B, hBmem⟩) = ⟨B, hBmem⟩ :=
      Function.leftInverse_invFun embℱ.injective ⟨B, hBmem⟩
    dsimp only [H]
    rw [hinv]
    exact hAB
  -- Turn each `H α` into a regressive function `h α` bounding `H α ∩ Iio x`.
  let h : (Order.succ η).ord.ToType → η.ord.ToType → η.ord.ToType := fun α x ↦
    if #(H α) < cardIdx x then regBound x (H α) else regBound x ∅
  have hh_reg : ∀ α x, IsRegIdx x → h α x < x := fun α x hx ↦ by
    dsimp only [h]
    split_ifs with hlt
    · exact regBound_lt hx hlt
    · exact regBound_lt hx (by rw [Cardinal.mk_eq_zero]; exact hx.2.1.pos)
  have hh_dom : ∀ α x y, IsRegIdx x → #(H α) < cardIdx x → y ∈ H α → y < x → y < h α x := by
    intro α x y hx hlt hyH hyx
    dsimp only [h]
    simp only [hlt, ↓reduceIte]
    exact lt_regBound hx hlt hyH hyx
  -- Fix a cofinal `ω₁`-sequence `c` in `η.ord.ToType` and the index `x₁` of `ℵ₁`.
  obtain ⟨c, _, hc_cof, _, _, _⟩ := exists_continuous_cofinal_aleph_one hη_gt hη_cof
  obtain ⟨x₁, _, hx₁⟩ := exists_idx_of_card_lt hη_gt
  -- For each `α : (Order.succ η).ord.ToType`, fix an injection `eα : Set.Iio α ↪ η.ord.ToType`.
  have heα_ex : ∀ α : (Order.succ η).ord.ToType, Nonempty (Set.Iio α ↪ η.ord.ToType) := fun α ↦ by
    have hlt : #(Set.Iio α) < Order.succ η :=
      (Cardinal.mk_Iio_lt α (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
        (mk_ord_toType (Order.succ η))
    exact (Cardinal.le_def _ _).mp ((Order.le_of_lt_succ hlt).trans_eq (mk_ord_toType η).symm)
  let eα : ∀ α : (Order.succ η).ord.ToType, Set.Iio α ↪ η.ord.ToType :=
    fun α ↦ Classical.choice (heα_ex α)
  -- For `x` with `IsRegIdx x` and `ℵ₁ < cardIdx x`, the set `S_x` has size `< cardIdx x`.
  have hSx_card : ∀ (α : (Order.succ η).ord.ToType) (x : η.ord.ToType),
      IsRegIdx x → ℵ₁ < cardIdx x →
      #{β : Set.Iio α | ∃ j : (ℵ₁ : Cardinal.{u}).ord.ToType, c j < x ∧ eα α β < c j} <
        cardIdx x := by
    intro α x hx hx₁_lt
    let Jx := {j : (ℵ₁ : Cardinal.{u}).ord.ToType | c j < x}
    have hsub : {β : Set.Iio α | ∃ j, c j < x ∧ eα α β < c j} ⊆
        ⋃ j : Jx, {β : Set.Iio α | eα α β < c j.val} := by
      rintro β ⟨j, hcjx, hβj⟩
      exact Set.mem_iUnion.mpr ⟨⟨j, hcjx⟩, hβj⟩
    have hJx_lt : #Jx < cardIdx x :=
      ((Cardinal.mk_set_le Jx).trans_eq (mk_ord_toType ℵ₁)).trans_lt hx₁_lt
    have hsup_lt : (⨆ j : Jx, #{β : Set.Iio α | eα α β < c j.val}) < cardIdx x := by
      refine Cardinal.iSup_lt_of_lt_cof_ord (hx.2.1.cof_ord.symm ▸ hJx_lt) fun j ↦ ?_
      have hle_j : #{β : Set.Iio α | eα α β < c j.val} ≤ cardIdx (c j.val) := by
        refine Cardinal.mk_le_of_injective
          (f := fun β : ↑{β : Set.Iio α | eα α β < c j.val} ↦
            (⟨eα α β.val, β.property⟩ : Set.Iio (c j.val))) ?_
        intro b₁ b₂ heq
        exact Subtype.ext ((eα α).injective (Subtype.ext_iff.mp heq))
      exact hle_j.trans_lt (cardIdx_lt_of_isRegIdx hx j.property)
    calc #{β : Set.Iio α | ∃ j, c j < x ∧ eα α β < c j}
      _ ≤ #(⋃ j : Jx, {β : Set.Iio α | eα α β < c j.val}) := Cardinal.mk_le_mk_of_subset hsub
      _ ≤ Cardinal.sum (fun j : Jx ↦ #{β : Set.Iio α | eα α β < c j.val}) :=
            Cardinal.mk_iUnion_le_sum_mk
      _ ≤ #Jx * ⨆ j : Jx, #{β : Set.Iio α | eα α β < c j.val} := Cardinal.sum_le_mk_mul_iSup _
      _ < cardIdx x := Cardinal.mul_lt_of_lt hx.2.1.aleph0_le hJx_lt hsup_lt
  -- Build `F` by well-founded recursion on `α : (Order.succ η).ord.ToType`.
  let stepF : ∀ α : (Order.succ η).ord.ToType,
      (∀ β < α, η.ord.ToType → η.ord.ToType) → η.ord.ToType → η.ord.ToType :=
    fun α ih x ↦
      if ℵ₁ < cardIdx x then
        let Sx := {β : Set.Iio α |
          ∃ j : (ℵ₁ : Cardinal.{u}).ord.ToType, c j < x ∧ eα α β < c j}
        regBound x (insert (h α x) (Set.range fun β : Sx ↦ ih β.val.val β.val.property x))
      else h α x
  let F : (Order.succ η).ord.ToType → η.ord.ToType → η.ord.ToType :=
    WellFounded.fix wellFounded_lt stepF
  have hF_eq : ∀ α x, F α x = stepF α (fun β _ ↦ F β) x := fun α x ↦
    congrFun (WellFounded.fix_eq wellFounded_lt stepF α) x
  have hT_card : ∀ (α : (Order.succ η).ord.ToType) (x : η.ord.ToType),
      IsRegIdx x → ℵ₁ < cardIdx x →
      #((insert (h α x) (Set.range fun β : ↑{β : Set.Iio α |
          ∃ j : (ℵ₁ : Cardinal.{u}).ord.ToType, c j < x ∧ eα α β < c j} ↦ F β.val.val x)) :
          Set η.ord.ToType) < cardIdx x := fun α x hx hx₁_lt ↦ by
    have h1 : #((insert (h α x) (Set.range fun β : ↑{β : Set.Iio α |
          ∃ j : (ℵ₁ : Cardinal.{u}).ord.ToType, c j < x ∧ eα α β < c j} ↦ F β.val.val x)) :
          Set η.ord.ToType) ≤
        #{β : Set.Iio α | ∃ j : (ℵ₁ : Cardinal.{u}).ord.ToType, c j < x ∧ eα α β < c j} + 1 :=
      Cardinal.mk_insert_le.trans (by gcongr; exact Cardinal.mk_range_le)
    exact h1.trans_lt (Cardinal.add_lt_of_lt hx.2.1.aleph0_le (hSx_card α x hx hx₁_lt)
      (Cardinal.one_lt_aleph0.trans hx.2.2))
  have hF_reg : ∀ α x, IsRegIdx x → F α x < x := fun α x hx ↦ by
    rw [hF_eq α x]
    dsimp only [stepF]
    split_ifs with hx₁_lt
    · exact regBound_lt hx (hT_card α x hx hx₁_lt)
    · exact hh_reg α x hx
  have hF_gt_h : ∀ α x, IsRegIdx x → ℵ₁ < cardIdx x → h α x < F α x := fun α x hx hx₁_lt ↦ by
    rw [hF_eq α x]
    dsimp only [stepF]
    simp only [hx₁_lt, ↓reduceIte]
    exact lt_regBound hx (hT_card α x hx hx₁_lt) (Set.mem_insert _ _) (hh_reg α x hx)
  have hF_inc : ∀ ⦃α β : (Order.succ η).ord.ToType⦄, α < β →
      ∃ b : η.ord.ToType, ∀ x, b ≤ x → IsRegIdx x → F α x < F β x := by
    intro α β hαβ
    obtain ⟨y, hy⟩ := exists_gt (eα β ⟨α, hαβ⟩)
    obtain ⟨_, ⟨j, rfl⟩, hycj⟩ := hc_cof y
    have hecj : eα β ⟨α, hαβ⟩ < c j := hy.trans_le hycj
    obtain ⟨b, hb⟩ := exists_gt (max (c j) x₁)
    refine ⟨b, fun x hbx hx ↦ ?_⟩
    have hcjx : c j < x := (le_max_left _ _).trans_lt (hb.trans_le hbx)
    have hx₁x : x₁ < x := (le_max_right _ _).trans_lt (hb.trans_le hbx)
    have hx₁_lt : ℵ₁ < cardIdx x := hx₁ ▸ cardIdx_lt_of_isRegIdx hx hx₁x
    rw [hF_eq β x]
    dsimp only [stepF]
    simp only [hx₁_lt, ↓reduceIte]
    exact lt_regBound hx (hT_card β x hx hx₁_lt)
      (Set.mem_insert_of_mem _ ⟨⟨⟨α, hαβ⟩, j, hcjx, hecj⟩, rfl⟩) (hF_reg α x hx)
  have hF_dom : ∀ (S : Set η.ord.ToType) (g : η.ord.ToType → η.ord.ToType),
      #S ≤ ℵ₁ → (∀ x ∈ S, IsRegIdx x → g x < x) →
      ∃ α : (Order.succ η).ord.ToType, ∃ b : η.ord.ToType,
        ∀ x ∈ S, b ≤ x → IsRegIdx x → g x < F α x := by
    intro S g hS hg
    have hA_card : #(g '' S) ≤ ℵ₁ := Cardinal.mk_image_le.trans hS
    obtain ⟨α, hα⟩ := hH_cov (g '' S) hA_card
    obtain ⟨xα, _, hxα⟩ := exists_idx_of_card_lt (hH_lt α)
    obtain ⟨b, hb⟩ := exists_gt (max xα x₁)
    refine ⟨α, b, fun x hxS hbx hx ↦ ?_⟩
    have hxα_lt : #(H α) < cardIdx x :=
      hxα ▸ cardIdx_lt_of_isRegIdx hx ((le_max_left _ _).trans_lt (hb.trans_le hbx))
    have hx₁_lt : ℵ₁ < cardIdx x :=
      hx₁ ▸ cardIdx_lt_of_isRegIdx hx ((le_max_right _ _).trans_lt (hb.trans_le hbx))
    have h1 : g x < h α x := hh_dom α x (g x) hx hxα_lt (hα ⟨x, hxS, rfl⟩) (hg x hxS hx)
    exact h1.trans (hF_gt_h α x hx hx₁_lt)
  exact ⟨F, hF_reg, hF_inc, hF_dom⟩

end CoveringAndScale

end PaperLib.SetTheory.Pcf
