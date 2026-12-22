/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Filter.RudinFrolik
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Stratified Matrices of Filters and Ultrafilters

This module develops stratified matrices of proper filters and ultrafilters indexed by `α × K`,
where `α` is an ordered row index and `K` is the carrier type. Every non-maximal row of a
stratified filter matrix consists of uniform filters, every row of a uniform stratified ultrafilter
matrix is `κ`-discrete (`κ = #K`), every stratified filter matrix over a linear order `α` and an
infinite carrier `K` admits a single-set stratified refinement deciding any `X : Set K`, and hence
extends by a transfinite `2 ^ #K` construction to a stratified matrix of (uniform) ultrafilters.

## Main definitions

* `Filter.IsStratifiedFilterMatrix`: stratified matrices of proper filters indexed by `α × K`.
* `Ultrafilter.IsStratifiedUltrafilterMatrix`: stratified matrices of ultrafilters indexed by
  `α × K`.
* `Filter.natStratifiedMatrix`: concrete two-row stratified filter matrix on `Fin 2 × ℕ`.

## Main results

* `Filter.IsStratifiedFilterMatrix.isUniform_of_lt`, `Filter.IsStratifiedFilterMatrix.isUniform`:
  every entry in a non-maximal row of a stratified filter matrix is uniform.
* `Filter.exists_stratified_refining`: single-set stratified refinement deciding any `X : Set K`
  without extra assumptions on a possible last row.
* `Ultrafilter.IsStratifiedUltrafilterMatrix.isKappaDiscrete`: every row of a uniform stratified
  ultrafilter matrix on an infinite carrier is `κ`-discrete.
* `Ultrafilter.exists_stratified_ultrafilter_matrix`,
  `Ultrafilter.exists_stratified_uniform_ultrafilter_matrix`: transfinite `2 ^ #K` extension of
  stratified filter matrices to stratified (uniform) ultrafilter matrices.
* `Filter.isStratifiedFilterMatrix_natStratifiedMatrix`,
  `Filter.natStratifiedMatrix_le_uniformFilter`,
  `Ultrafilter.exists_stratified_uniform_ultrafilter_matrix_nat`,
  `Filter.not_isStratifiedFilterMatrix_const_pure`,
  `Filter.not_isStratifiedFilterMatrix_unstratified_nat`: non-vacuity and sharpness witnesses on
  `Fin 2 × ℕ`.

All results are proved under standard Lean axioms.

## References

* W. W. Comfort and S. Negrepontis, *The Theory of Ultrafilters*, Springer, 1974,
  doi:10.1007/978-3-642-65780-1, ISBN 3-540-06604-7.
* Z. Frolík, *Sums of ultrafilters*, Bull. Amer. Math. Soc. 73 (1967), 87–91,
  doi:10.1090/s0002-9904-1967-11653-7.
* T. Jech, *Set Theory*, Springer, 2003, doi:10.1007/3-540-44761-x, ISBN 978-3-540-44085-7.
* K. Kunen, *Ultrafilters and Independent Sets*, Trans. Amer. Math. Soc. 172 (1972), 299–306,
  doi:10.1090/s0002-9947-1972-0314619-7.
* Klaas Pieter Hart, *Long chains in the Rudin-Frol\'ik order for uncountable cardinals*,
  arXiv:2303.14252 (2023) (source licensed under CC BY 4.0).
-/

public section

open Function Set
open scoped Cardinal

universe u v

namespace Filter

section StratifiedFilterDefs

variable {α : Type u} {K : Type v} [LT α]

/-- An `α × K`-indexed matrix `ℱ : α → K → Filter K` is *stratified* if every entry `ℱ β η` is
proper (`NeBot`), every row `β` admits a pairwise disjoint family `F : K → Set K` with
`F η ∈ ℱ β η`, and whenever `β < δ`, every `F ∈ ℱ β η` belongs to `#K` many filters `ℱ δ ζ` in
row `δ`. -/
@[expose]
def IsStratifiedFilterMatrix (ℱ : α → K → Filter K) : Prop :=
  (∀ β η, (ℱ β η).NeBot) ∧
    (∀ β, ∃ F : K → Set K, Pairwise (Disjoint on F) ∧ ∀ η, F η ∈ ℱ β η) ∧
    ∀ ⦃β δ : α⦄, β < δ → ∀ η : K, ∀ F ∈ ℱ β η, #({ζ : K | F ∈ ℱ δ ζ} : Set K) = #K

/-- Definitional equality characterizing `Filter.IsStratifiedFilterMatrix`. -/
theorem isStratifiedFilterMatrix_def (ℱ : α → K → Filter K) :
    IsStratifiedFilterMatrix ℱ =
      ((∀ β η, (ℱ β η).NeBot) ∧
        (∀ β, ∃ F : K → Set K, Pairwise (Disjoint on F) ∧ ∀ η, F η ∈ ℱ β η) ∧
        ∀ ⦃β δ : α⦄, β < δ → ∀ η : K, ∀ F ∈ ℱ β η, #({ζ : K | F ∈ ℱ δ ζ} : Set K) = #K) := by
  rfl

/-- Logical equivalence unfolding `Filter.IsStratifiedFilterMatrix`. -/
@[simp, grind =]
theorem isStratifiedFilterMatrix_iff {ℱ : α → K → Filter K} :
    IsStratifiedFilterMatrix ℱ ↔
      (∀ β η, (ℱ β η).NeBot) ∧
        (∀ β, ∃ F : K → Set K, Pairwise (Disjoint on F) ∧ ∀ η, F η ∈ ℱ β η) ∧
        ∀ ⦃β δ : α⦄, β < δ → ∀ η : K, ∀ F ∈ ℱ β η, #({ζ : K | F ∈ ℱ δ ζ} : Set K) = #K :=
  Iff.rfl

/-- Every entry of a stratified filter matrix is a proper (`NeBot`) filter. -/
theorem IsStratifiedFilterMatrix.neBot {ℱ : α → K → Filter K}
    (hℱ : IsStratifiedFilterMatrix ℱ) (β : α) (η : K) : (ℱ β η).NeBot :=
  hℱ.1 β η

/-- Every row of a stratified filter matrix admits a pairwise disjoint family of member sets. -/
theorem IsStratifiedFilterMatrix.exists_pairwise_disjoint {ℱ : α → K → Filter K}
    (hℱ : IsStratifiedFilterMatrix ℱ) (β : α) :
    ∃ F : K → Set K, Pairwise (Disjoint on F) ∧ ∀ η, F η ∈ ℱ β η :=
  hℱ.2.1 β

/-- If `β < δ` in a stratified filter matrix, every `F ∈ ℱ β η` belongs to `#K` many filters in
row `δ`. -/
theorem IsStratifiedFilterMatrix.card_mem_eq {ℱ : α → K → Filter K}
    (hℱ : IsStratifiedFilterMatrix ℱ) {β δ : α} (hβδ : β < δ) (η : K) {F : Set K}
    (hF : F ∈ ℱ β η) : #({ζ : K | F ∈ ℱ δ ζ} : Set K) = #K :=
  hℱ.2.2 hβδ η F hF

/-- Every filter in a non-maximal row `β < δ` of a stratified filter matrix is uniform (this holds
for arbitrary carrier types `K`). -/
theorem IsStratifiedFilterMatrix.isUniform_of_lt {ℱ : α → K → Filter K}
    (hℱ : IsStratifiedFilterMatrix ℱ) {β δ : α} (hβδ : β < δ) (η : K) :
    (ℱ β η).IsUniform := by
  classical
  refine ⟨hℱ.neBot β η, fun s hs ↦ le_antisymm (Cardinal.mk_set_le s) ?_⟩
  obtain ⟨F, hdisj, hFmem⟩ := hℱ.exists_pairwise_disjoint δ
  let I : Set K := {ζ : K | s ∈ ℱ δ ζ}
  have hI_card : #I = #K := hℱ.card_mem_eq hβδ η hs
  have hne : ∀ ζ ∈ I, (s ∩ F ζ).Nonempty := fun ζ hζ ↦
    (hℱ.neBot δ ζ).nonempty_of_mem (inter_mem hζ (hFmem ζ))
  let f : I → s := fun ζ ↦ ⟨(hne ζ.val ζ.property).choose, (hne ζ.val ζ.property).choose_spec.1⟩
  have hfinj : Function.Injective f := by
    intro ζ₁ ζ₂ hEq
    have hx₁ : (hne ζ₁.val ζ₁.property).choose ∈ F ζ₁.val := (hne ζ₁.val ζ₁.property).choose_spec.2
    have hx₂ : (hne ζ₂.val ζ₂.property).choose ∈ F ζ₂.val := (hne ζ₂.val ζ₂.property).choose_spec.2
    have hval : (hne ζ₁.val ζ₁.property).choose = (hne ζ₂.val ζ₂.property).choose :=
        congrArg Subtype.val hEq
    by_contra hne_ζ
    have hne_val : ζ₁.val ≠ ζ₂.val := fun h ↦ hne_ζ (Subtype.ext h)
    exact Set.disjoint_left.mp (hdisj hne_val) hx₁ (hval ▸ hx₂)
  calc
    #K = #I := hI_card.symm
    _ ≤ #s := Cardinal.mk_le_of_injective hfinj

/-- When the row index `α` has no maximal element, every filter in a stratified filter matrix is
uniform. -/
theorem IsStratifiedFilterMatrix.isUniform [NoMaxOrder α] {ℱ : α → K → Filter K}
    (hℱ : IsStratifiedFilterMatrix ℱ) (β : α) (η : K) :
    (ℱ β η).IsUniform := by
  obtain ⟨δ, hβδ⟩ := exists_gt β
  exact hℱ.isUniform_of_lt hβδ η

end StratifiedFilterDefs

section RefiningLemma

private def refineStep {α : Type u} {K : Type v} [LT α] (ℱ : α → K → Filter K)
    (S : Set (α × K)) : Set (α × K) :=
  S ∪ {p | ∃ ε > p.1, ∃ F ∈ ℱ p.1 p.2,
    #({ζ : K | F ∈ ℱ ε ζ ∧ (ε, ζ) ∉ S} : Set K) < #K}

private lemma subset_refineStep {α : Type u} {K : Type v} [LT α] (ℱ : α → K → Filter K)
    (S : Set (α × K)) : S ⊆ refineStep ℱ S :=
  Set.subset_union_left

private lemma refineStep_mono {α : Type u} {K : Type v} [LT α] (ℱ : α → K → Filter K)
    {S T : Set (α × K)} (hST : S ⊆ T) : refineStep ℱ S ⊆ refineStep ℱ T := by
  rintro p (hp | ⟨ε, hε, F, hF, hlt⟩)
  · exact Or.inl (hST hp)
  · refine Or.inr ⟨ε, hε, F, hF, ?_⟩
    refine lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset ?_) hlt
    intro ζ hζ
    exact ⟨hζ.1, fun hmem ↦ hζ.2 (hST hmem)⟩

private noncomputable def refineSeq {α : Type u} {K : Type v} [LT α] (ℱ : α → K → Filter K)
    (X : Set K) : Ordinal.{v} → Set (α × K) :=
  WellFoundedLT.fix fun ξ f ↦
    {p | X ∈ ℱ p.1 p.2} ∪ ⋃ (δ : Ordinal.{v}) (hδ : δ < ξ), refineStep ℱ (f δ hδ)

private lemma refineSeq_eq {α : Type u} {K : Type v} [LT α] (ℱ : α → K → Filter K) (X : Set K)
    (ξ : Ordinal.{v}) :
    refineSeq ℱ X ξ =
      {p | X ∈ ℱ p.1 p.2} ∪ ⋃ (δ : Ordinal.{v}) (_ : δ < ξ), refineStep ℱ (refineSeq ℱ X δ) :=
  WellFoundedLT.fix_eq _ ξ

private lemma refineSeq_zero {α : Type u} {K : Type v} [LT α] (ℱ : α → K → Filter K) (X : Set K) :
    refineSeq ℱ X 0 = {p | X ∈ ℱ p.1 p.2} := by
  rw [refineSeq_eq]
  ext p
  simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
  exact ⟨fun h ↦ h.elim id fun ⟨δ, hδ, _⟩ ↦ (not_lt_bot hδ).elim, Or.inl⟩

private lemma refineSeq_base_subset {α : Type u} {K : Type v} [LT α] (ℱ : α → K → Filter K)
    (X : Set K) (ξ : Ordinal.{v}) :
    {p | X ∈ ℱ p.1 p.2} ⊆ refineSeq ℱ X ξ := by
  rw [refineSeq_eq]
  exact Set.subset_union_left

private lemma refineSeq_mono {α : Type u} {K : Type v} [LT α] (ℱ : α → K → Filter K) (X : Set K)
    {ξ₁ ξ₂ : Ordinal.{v}} (h : ξ₁ ≤ ξ₂) :
    refineSeq ℱ X ξ₁ ⊆ refineSeq ℱ X ξ₂ := by
  intro p hp
  rw [refineSeq_eq] at hp ⊢
  rcases hp with hp | hU
  · exact Or.inl hp
  · rcases Set.mem_iUnion₂.mp hU with ⟨δ, hδ, hpδ⟩
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨δ, hδ.trans_le h, hpδ⟩)

private lemma refineSeq_add_one {α : Type u} {K : Type v} [LT α] (ℱ : α → K → Filter K)
    (X : Set K) (ξ : Ordinal.{v}) :
    refineSeq ℱ X (ξ + 1) = refineStep ℱ (refineSeq ℱ X ξ) := by
  apply le_antisymm
  · intro p hp
    rw [refineSeq_eq] at hp
    rcases hp with hp | hU
    · exact subset_refineStep ℱ _ (refineSeq_base_subset ℱ X ξ hp)
    · rcases Set.mem_iUnion₂.mp hU with ⟨δ, hδ, hpδ⟩
      rw [Order.lt_add_one_iff] at hδ
      exact refineStep_mono ℱ (refineSeq_mono ℱ X hδ) hpδ
  · intro p hp
    rw [refineSeq_eq]
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨ξ, lt_add_one ξ, hp⟩)

private lemma refineSeq_limit {α : Type u} {K : Type v} [LT α] (ℱ : α → K → Filter K)
    (X : Set K) {ξ : Ordinal.{v}} (hξ : Order.IsSuccLimit ξ) :
    refineSeq ℱ X ξ = ⋃ (δ : Ordinal.{v}) (_ : δ < ξ), refineSeq ℱ X δ := by
  apply le_antisymm
  · intro p hp
    rw [refineSeq_eq] at hp
    rcases hp with hp | hU
    · exact Set.mem_iUnion₂.mpr ⟨0, hξ.bot_lt, refineSeq_base_subset ℱ X 0 hp⟩
    · rcases Set.mem_iUnion₂.mp hU with ⟨δ, hδ, hpδ⟩
      refine Set.mem_iUnion₂.mpr ⟨δ + 1, hξ.add_one_lt hδ, ?_⟩
      rwa [refineSeq_add_one]
  · intro p hp
    rcases Set.mem_iUnion₂.mp hp with ⟨δ, hδ, hpδ⟩
    exact refineSeq_mono ℱ X hδ.le hpδ

private lemma refineSeq_closure {α : Type u} {K : Type v} [LT α] [Infinite K]
    {ℱ : α → K → Filter K} (hℱ : IsStratifiedFilterMatrix ℱ) (X : Set K) :
    refineStep ℱ (refineSeq ℱ X (Order.succ #K).ord) =
      refineSeq ℱ X (Order.succ #K).ord := by
  classical
  let θ : Ordinal.{v} := (Order.succ #K).ord
  have hKinf : ℵ₀ ≤ #K := Cardinal.aleph0_le_mk K
  have hκreg : (Order.succ #K).IsRegular := Cardinal.isRegular_succ hKinf
  have hcof : θ.cof = Order.succ #K := hκreg.cof_ord
  have hθlim : Order.IsSuccLimit θ := Cardinal.isSuccLimit_ord (hKinf.trans (Order.le_succ #K))
  refine le_antisymm ?_ (subset_refineStep ℱ _)
  rintro p (hp | ⟨ε, hε, F, hF, hlt⟩)
  · exact hp
  · let S : Set K := {ζ : K | F ∈ ℱ ε ζ}
    let S₂ : Set K := {ζ : K | F ∈ ℱ ε ζ ∧ (ε, ζ) ∉ refineSeq ℱ X θ}
    let S₁ : Set K := {ζ : K | F ∈ ℱ ε ζ ∧ (ε, ζ) ∈ refineSeq ℱ X θ}
    have hS_card : #S = #K := hℱ.card_mem_eq hε p.2 hF
    have hSinf : S.Infinite := Cardinal.aleph0_le_mk_set.mp (hS_card ▸ hKinf)
    have hS₁_eq : S₁ = S \ S₂ := by
      ext ζ
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, S₁, S, S₂]
      tauto
    have hS₁_card : #S₁ = #K := by
      rw [hS₁_eq, Cardinal.mk_sdiff_eq_left hSinf (hlt.trans_eq hS_card.symm), hS_card]
    have hS₁_lt_cof : #S₁ < θ.cof := by
      rw [hS₁_card, hcof]
      exact Order.lt_succ #K
    have hex : ∀ ζ : S₁, ∃ δ : Ordinal.{v}, δ < θ ∧ (ε, ζ.val) ∈ refineSeq ℱ X δ := fun ζ ↦ by
      have hmem : (ε, ζ.val) ∈ refineSeq ℱ X θ := ζ.property.2
      rw [refineSeq_limit ℱ X hθlim] at hmem
      simp only [Set.mem_iUnion, exists_prop] at hmem
      exact hmem
    let f : S₁ → Ordinal.{v} := fun ζ ↦ (hex ζ).choose
    let ξ : Ordinal.{v} := ⨆ ζ : S₁, f ζ
    have hξ : ξ < θ := Ordinal.iSup_lt_of_lt_cof hS₁_lt_cof fun ζ ↦ (hex ζ).choose_spec.1
    have hsub_ξ : ∀ ζ ∈ S₁, (ε, ζ) ∈ refineSeq ℱ X ξ := fun ζ hζ ↦
      refineSeq_mono ℱ X (Ordinal.le_iSup f ⟨ζ, hζ⟩) (hex ⟨ζ, hζ⟩).choose_spec.2
    have hstep_ξ : p ∈ refineStep ℱ (refineSeq ℱ X ξ) := by
      refine Or.inr ⟨ε, hε, F, hF, ?_⟩
      refine lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset ?_) hlt
      intro ζ hζ
      exact ⟨hζ.1, fun hθmem ↦ hζ.2 (hsub_ξ ζ ⟨hζ.1, hθmem⟩)⟩
    rw [← refineSeq_add_one] at hstep_ξ
    exact refineSeq_mono ℱ X (hθlim.add_one_lt hξ).le hstep_ξ

private lemma card_mem_refineSeq_eq {α : Type u} {K : Type v} [LT α] [Infinite K]
    {ℱ : α → K → Filter K} (hℱ : IsStratifiedFilterMatrix ℱ) (X : Set K)
    {β ε : α} (hβε : β < ε) (η : K) {G F : Set K} (hG : G ∈ ℱ β η) (hF : F ∈ ℱ β η)
    {ξ : Ordinal.{v}} (hlt : #({ζ : K | F ∈ ℱ ε ζ ∧ (ε, ζ) ∉ refineSeq ℱ X ξ} : Set K) < #K) :
    #({ζ : K | G ∩ F ∈ ℱ ε ζ ∧ (ε, ζ) ∈ refineSeq ℱ X ξ} : Set K) = #K := by
  have hcard : #({ζ : K | G ∩ F ∈ ℱ ε ζ} : Set K) = #K :=
    hℱ.card_mem_eq hβε η (inter_mem hG hF)
  have hinf : ({ζ : K | G ∩ F ∈ ℱ ε ζ} : Set K).Infinite :=
    Cardinal.aleph0_le_mk_set.mp (hcard ▸ Cardinal.aleph0_le_mk K)
  let Sbad : Set K := {ζ : K | F ∈ ℱ ε ζ ∧ (ε, ζ) ∉ refineSeq ℱ X ξ}
  let I : Set K := {ζ : K | G ∩ F ∈ ℱ ε ζ ∧ (ε, ζ) ∈ refineSeq ℱ X ξ}
  have hI_eq : I = {ζ : K | G ∩ F ∈ ℱ ε ζ} \ Sbad := by
    ext ζ
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, I, Sbad]
    refine ⟨fun ⟨hGF, hξmem⟩ ↦ ⟨hGF, fun ⟨_, hnot⟩ ↦ hnot hξmem⟩, ?_⟩
    rintro ⟨hGF, hnot⟩
    refine ⟨hGF, by_contra fun hnotξ ↦ hnot ⟨?_, hnotξ⟩⟩
    exact mem_of_superset hGF Set.inter_subset_right
  change #I = #K
  rw [hI_eq, Cardinal.mk_sdiff_eq_left hinf (hlt.trans_eq hcard.symm), hcard]

private lemma nonempty_of_card_eq_mk {K : Type v} [Infinite K] {I : Set K} (hI : #I = #K) :
    I.Nonempty :=
  (Cardinal.aleph0_le_mk_set.mp (hI ▸ Cardinal.aleph0_le_mk K)).nonempty

private lemma card_inter_refineSeq_eq_of_le {α : Type u} {K : Type v} [LT α]
    {ℱ : α → K → Filter K} {X : Set K} {G : Set K} {γ : α} {δ ξ : Ordinal.{v}}
    (hδξ : δ ≤ ξ) (hcard : #({ζ : K | G ∈ ℱ γ ζ ∧ (γ, ζ) ∈ refineSeq ℱ X δ} : Set K) = #K) :
    #({ζ : K | G ∈ ℱ γ ζ ∧ (γ, ζ) ∈ refineSeq ℱ X ξ} : Set K) = #K := by
  refine le_antisymm (Cardinal.mk_set_le _) ?_
  rw [← hcard]
  exact Cardinal.mk_le_mk_of_subset fun ζ hζ ↦ ⟨hζ.1, refineSeq_mono ℱ X hδξ hζ.2⟩

private lemma refineSeq_inter_nonempty {α : Type u} {K : Type v} [LT α] [Infinite K]
    {ℱ : α → K → Filter K} (hℱ : IsStratifiedFilterMatrix ℱ) (X : Set K) :
    ∀ ξ : Ordinal.{v}, ∀ ⦃β : α⦄ ⦃η : K⦄, (β, η) ∈ refineSeq ℱ X ξ →
      ∀ G ∈ ℱ β η, (G ∩ X).Nonempty := by
  intro ξ
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    intro β η hmem G hG
    rw [refineSeq_eq] at hmem
    rcases hmem with hbase | hU
    · exact (hℱ.neBot β η).nonempty_of_mem (inter_mem hG hbase)
    · rcases Set.mem_iUnion₂.mp hU with ⟨δ, hδ, hstep⟩
      rcases hstep with hmem_δ | ⟨ε, hε, F, hF, hlt⟩
      · exact ih δ hδ hmem_δ G hG
      · have hI_card := card_mem_refineSeq_eq hℱ X hε η hG hF hlt
        obtain ⟨ζ, hGF_ε, hmem_δ⟩ := nonempty_of_card_eq_mk hI_card
        obtain ⟨x, hxGF, hxX⟩ := ih δ hδ hmem_δ (G ∩ F) hGF_ε
        exact ⟨x, hxGF.1, hxX⟩

private lemma refineSeq_card_mem {α : Type u} {K : Type v} [LinearOrder α] [Infinite K]
    {ℱ : α → K → Filter K} (hℱ : IsStratifiedFilterMatrix ℱ) (X : Set K) :
    ∀ ξ : Ordinal.{v}, ∀ ⦃β : α⦄ ⦃η : K⦄, (β, η) ∈ refineSeq ℱ X ξ →
      ∀ G ∈ ℱ β η, ∀ ⦃γ : α⦄, β < γ →
        #({ζ : K | G ∈ ℱ γ ζ ∧ (γ, ζ) ∈ refineSeq ℱ X ξ} : Set K) = #K := by
  intro ξ
  induction ξ using Ordinal.limitRecOn with
  | zero =>
    intro β η hmem G hG γ hβγ
    rw [refineSeq_zero] at hmem
    have hcard : #({ζ : K | G ∩ X ∈ ℱ γ ζ} : Set K) = #K :=
      hℱ.card_mem_eq hβγ η (inter_mem hG hmem)
    refine le_antisymm (Cardinal.mk_set_le _) ?_
    rw [← hcard]
    refine Cardinal.mk_le_mk_of_subset fun ζ hζ ↦ ?_
    refine ⟨mem_of_superset hζ Set.inter_subset_left, ?_⟩
    rw [refineSeq_zero]
    exact mem_of_superset hζ Set.inter_subset_right
  | add_one ξ ih =>
    intro β η hmem G hG γ hβγ
    rw [refineSeq_add_one] at hmem
    rcases hmem with hmem_ξ | ⟨ε, hε, F, hF, hlt⟩
    · exact card_inter_refineSeq_eq_of_le (lt_add_one ξ).le (ih hmem_ξ G hG hβγ)
    · rcases lt_trichotomy γ ε with hγε | rfl | hεγ
      · have hcard : #({ζ : K | G ∩ F ∈ ℱ γ ζ} : Set K) = #K :=
          hℱ.card_mem_eq hβγ η (inter_mem hG hF)
        refine le_antisymm (Cardinal.mk_set_le _) ?_
        rw [← hcard]
        refine Cardinal.mk_le_mk_of_subset fun ζ hζ ↦ ?_
        refine ⟨mem_of_superset hζ Set.inter_subset_left, ?_⟩
        rw [refineSeq_add_one]
        exact Or.inr ⟨ε, hγε, F, mem_of_superset hζ Set.inter_subset_right, hlt⟩
      · have hI_card := card_mem_refineSeq_eq hℱ X hβγ η hG hF hlt
        refine le_antisymm (Cardinal.mk_set_le _) ?_
        rw [← hI_card]
        refine Cardinal.mk_le_mk_of_subset fun ζ hζ ↦
          ⟨mem_of_superset hζ.1 Set.inter_subset_left,
            refineSeq_mono ℱ X (lt_add_one ξ).le hζ.2⟩
      · have hI_card := card_mem_refineSeq_eq hℱ X hε η hG hF hlt
        obtain ⟨ζ₀, hGF_ε, hmem_ξ⟩ := nonempty_of_card_eq_mk hI_card
        have hG_ε : G ∈ ℱ ε ζ₀ := mem_of_superset hGF_ε Set.inter_subset_left
        exact card_inter_refineSeq_eq_of_le (lt_add_one ξ).le (ih hmem_ξ G hG_ε hεγ)
  | limit ξ hξ ih =>
    intro β η hmem G hG γ hβγ
    rw [refineSeq_limit ℱ X hξ] at hmem
    rcases Set.mem_iUnion₂.mp hmem with ⟨δ, hδ, hmem_δ⟩
    exact card_inter_refineSeq_eq_of_le hδ.le (ih δ hδ hmem_δ G hG hβγ)

/-- **Single-set stratified refinement lemma**: given a stratified filter matrix
`ℱ : α → K → Filter K` on a linear order `α` and an infinite carrier `K`, and any subset
`X : Set K`, there exists a stratified filter matrix `𝒢` refining `ℱ` elementwise such that
every `𝒢 β η` decides `X` (contains either `X` or `Xᶜ`). No extra uniformity assumption on a
possible last row is required. -/
theorem exists_stratified_refining {α : Type u} {K : Type v} [LinearOrder α] [Infinite K]
    {ℱ : α → K → Filter K} (hℱ : IsStratifiedFilterMatrix ℱ) (X : Set K) :
    ∃ 𝒢 : α → K → Filter K, IsStratifiedFilterMatrix 𝒢 ∧ (∀ β η, 𝒢 β η ≤ ℱ β η) ∧
      (∀ β η, X ∈ 𝒢 β η ∨ Xᶜ ∈ 𝒢 β η) := by
  classical
  let θ : Ordinal.{v} := (Order.succ #K).ord
  let Cbar : Set (α × K) := refineSeq ℱ X θ
  let S : α → K → Set K := fun β η ↦ if (β, η) ∈ Cbar then X else Xᶜ
  let 𝒢 : α → K → Filter K := fun β η ↦ ℱ β η ⊓ principal (S β η)
  have hneBot : ∀ β η, (𝒢 β η).NeBot := fun β η ↦ by
    rw [inf_principal_neBot_iff]
    intro G hG
    dsimp only [S]
    split_ifs with hmem
    · exact refineSeq_inter_nonempty hℱ X θ hmem G hG
    · by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub : G ⊆ X := fun x hx ↦ by_contra fun hxX ↦ by
        have hxempty : x ∈ G ∩ Xᶜ := ⟨hx, hxX⟩
        rw [hempty] at hxempty
        exact hxempty
      exact hmem (refineSeq_base_subset ℱ X θ (mem_of_superset hG hsub))
  have hle : ∀ β η, 𝒢 β η ≤ ℱ β η := fun _ _ ↦ inf_le_left
  have hdec : ∀ β η, X ∈ 𝒢 β η ∨ Xᶜ ∈ 𝒢 β η := fun β η ↦ by
    have hS : S β η ∈ 𝒢 β η := mem_inf_of_right (mem_principal_self _)
    dsimp only [S] at hS
    split_ifs at hS
    · exact Or.inl hS
    · exact Or.inr hS
  have hdisj : ∀ β, ∃ F : K → Set K, Pairwise (Disjoint on F) ∧ ∀ η, F η ∈ 𝒢 β η := fun β ↦ by
    obtain ⟨F, hFdisj, hFmem⟩ := hℱ.exists_pairwise_disjoint β
    exact ⟨F, hFdisj, fun η ↦ hle β η (hFmem η)⟩
  have hstrat : ∀ ⦃β δ : α⦄, β < δ → ∀ η : K, ∀ H ∈ 𝒢 β η,
      #({ζ : K | H ∈ 𝒢 δ ζ} : Set K) = #K := by
    intro β δ hβδ η H hH
    rcases mem_inf_iff.mp hH with ⟨G, hG, T, hT, rfl⟩
    rw [mem_principal] at hT
    refine le_antisymm (Cardinal.mk_set_le _) ?_
    by_cases hmem : (β, η) ∈ Cbar
    · have hS_eq : S β η = X := ite_eq_left_iff.mpr fun h ↦ (h hmem).elim
      have hcard := refineSeq_card_mem hℱ X θ hmem G hG hβδ
      rw [← hcard]
      refine Cardinal.mk_le_mk_of_subset fun ζ ⟨hGδ, hζC⟩ ↦ ?_
      have hSδ : X ∈ 𝒢 δ ζ := by
        have hS : S δ ζ ∈ 𝒢 δ ζ := mem_inf_of_right (mem_principal_self _)
        dsimp only [S] at hS
        rwa [ite_eq_left_iff.mpr fun h ↦ (h hζC).elim] at hS
      exact inter_mem (hle δ ζ hGδ) (mem_of_superset hSδ (hS_eq ▸ hT))
    · have hS_eq : S β η = Xᶜ := ite_eq_right_iff.mpr fun h ↦ (hmem h).elim
      have hnot_step : (β, η) ∉ refineStep ℱ Cbar := by
        rwa [refineSeq_closure hℱ X]
      have hnot_lt : ¬ #({ζ : K | G ∈ ℱ δ ζ ∧ (δ, ζ) ∉ Cbar} : Set K) < #K :=
        fun hlt ↦ hnot_step (Or.inr ⟨δ, hβδ, G, hG, hlt⟩)
      have hcard : #({ζ : K | G ∈ ℱ δ ζ ∧ (δ, ζ) ∉ Cbar} : Set K) = #K :=
        le_antisymm (Cardinal.mk_set_le _) (not_lt.mp hnot_lt)
      rw [← hcard]
      refine Cardinal.mk_le_mk_of_subset fun ζ ⟨hGδ, hζC⟩ ↦ ?_
      have hSδ : Xᶜ ∈ 𝒢 δ ζ := by
        have hS : S δ ζ ∈ 𝒢 δ ζ := mem_inf_of_right (mem_principal_self _)
        dsimp only [S] at hS
        rwa [ite_eq_right_iff.mpr fun h ↦ (hζC h).elim] at hS
      exact inter_mem (hle δ ζ hGδ) (mem_of_superset hSδ (hS_eq ▸ hT))
  exact ⟨𝒢, ⟨hneBot, hdisj, hstrat⟩, hle, hdec⟩

end RefiningLemma

end Filter

namespace Ultrafilter

section StratifiedUltrafilterDefs

variable {α : Type u} {K : Type v} [LT α]

/-- A matrix `U : α → K → Ultrafilter K` of ultrafilters is *stratified* if the underlying matrix
of filters `fun β η ↦ (U β η : Filter K)` is stratified. -/
@[expose]
def IsStratifiedUltrafilterMatrix (U : α → K → Ultrafilter K) : Prop :=
  Filter.IsStratifiedFilterMatrix (fun β η ↦ (U β η : Filter K))

/-- Definitional equality characterizing `Ultrafilter.IsStratifiedUltrafilterMatrix`. -/
theorem isStratifiedUltrafilterMatrix_def (U : α → K → Ultrafilter K) :
    IsStratifiedUltrafilterMatrix U =
      Filter.IsStratifiedFilterMatrix (fun β η ↦ (U β η : Filter K)) := by
  rfl

/-- Logical equivalence unfolding `Ultrafilter.IsStratifiedUltrafilterMatrix`. -/
@[simp, grind =]
theorem isStratifiedUltrafilterMatrix_iff {U : α → K → Ultrafilter K} :
    IsStratifiedUltrafilterMatrix U ↔
      (∀ β, ∃ F : K → Set K, Pairwise (Disjoint on F) ∧ ∀ η, F η ∈ U β η) ∧
        ∀ ⦃β δ : α⦄, β < δ → ∀ η : K, ∀ F ∈ U β η,
          #({ζ : K | F ∈ U δ ζ} : Set K) = #K := by
  simp only [IsStratifiedUltrafilterMatrix, Filter.isStratifiedFilterMatrix_iff,
    Ultrafilter.mem_coe]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun β η ↦ (U β η).neBot, h⟩⟩

/-- Every row of a stratified ultrafilter matrix admits a pairwise disjoint family of members. -/
theorem IsStratifiedUltrafilterMatrix.exists_pairwise_disjoint {U : α → K → Ultrafilter K}
    (hU : IsStratifiedUltrafilterMatrix U) (β : α) :
    ∃ F : K → Set K, Pairwise (Disjoint on F) ∧ ∀ η, F η ∈ U β η :=
  hU.2.1 β

/-- If `β < δ` in a stratified ultrafilter matrix, every `F ∈ U β η` belongs to `#K` many
ultrafilters in row `δ`. -/
theorem IsStratifiedUltrafilterMatrix.card_mem_eq {U : α → K → Ultrafilter K}
    (hU : IsStratifiedUltrafilterMatrix U) {β δ : α} (hβδ : β < δ) (η : K) {F : Set K}
    (hF : F ∈ U β η) : #({ζ : K | F ∈ U δ ζ} : Set K) = #K :=
  hU.2.2 hβδ η F hF

/-- If `U` is a stratified ultrafilter matrix on an infinite type `K` and every `U β η` is uniform,
then every row `U β` is `κ`-discrete. -/
theorem IsStratifiedUltrafilterMatrix.isKappaDiscrete [Infinite K]
    {U : α → K → Ultrafilter K} (hU : IsStratifiedUltrafilterMatrix U)
    (hUnif : ∀ β η, (U β η).IsUniform) (β : α) :
    IsKappaDiscrete (U β) := by
  classical
  obtain ⟨F, hdisj, hmem⟩ := hU.exists_pairwise_disjoint β
  obtain ⟨η₀⟩ := Infinite.nonempty K
  let R : Set K := (⋃ η' : K, F η')ᶜ
  let G : K → Set K := fun η ↦ if η = η₀ then F η₀ ∪ R else F η
  have hG_sub : ∀ η, F η ⊆ G η := fun η ↦ by
    dsimp only [G]
    split_ifs with hη
    · rw [hη]
      exact Set.subset_union_left
    · exact Subset.rfl
  have hG_mem : ∀ η, G η ∈ U β η := fun η ↦ Filter.mem_of_superset (hmem η) (hG_sub η)
  refine ⟨G, ?_, ?_, ?_, hG_mem⟩
  · intro η₁ η₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    dsimp only [G] at hx₁ hx₂
    by_cases h₁ : η₁ = η₀ <;> by_cases h₂ : η₂ = η₀
    · exact hne (h₁.trans h₂.symm)
    · rw [ite_eq_left_iff.mpr fun h ↦ (h h₁).elim] at hx₁
      rw [ite_eq_right_iff.mpr fun h ↦ (h₂ h).elim] at hx₂
      rcases hx₁ with hxF | hxR
      · exact Set.disjoint_left.mp (hdisj (h₁ ▸ hne)) hxF hx₂
      · exact hxR (Set.mem_iUnion.mpr ⟨η₂, hx₂⟩)
    · rw [ite_eq_right_iff.mpr fun h ↦ (h₁ h).elim] at hx₁
      rw [ite_eq_left_iff.mpr fun h ↦ (h h₂).elim] at hx₂
      rcases hx₂ with hxF | hxR
      · exact Set.disjoint_left.mp (hdisj (h₂ ▸ hne)) hx₁ hxF
      · exact hxR (Set.mem_iUnion.mpr ⟨η₁, hx₁⟩)
    · rw [ite_eq_right_iff.mpr fun h ↦ (h₁ h).elim] at hx₁
      rw [ite_eq_right_iff.mpr fun h ↦ (h₂ h).elim] at hx₂
      exact Set.disjoint_left.mp (hdisj hne) hx₁ hx₂
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx : x ∈ ⋃ η' : K, F η'
    · rcases Set.mem_iUnion.mp hx with ⟨η, hη⟩
      exact ⟨η, hG_sub η hη⟩
    · refine ⟨η₀, ?_⟩
      dsimp only [G]
      rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      exact Or.inr hx
  · intro η
    exact hUnif β η (G η) (hG_mem η)

end StratifiedUltrafilterDefs

section TransfiniteExtension

private lemma isStratifiedFilterMatrix_iInf_of_directed {α : Type u} {K : Type v} {ι : Type*}
    [LT α] [Nonempty ι] {G : ι → α → K → Filter K}
    (hdir : ∀ β η, Directed (· ≥ ·) (fun i ↦ G i β η))
    (hG : ∀ i, Filter.IsStratifiedFilterMatrix (G i)) :
    Filter.IsStratifiedFilterMatrix (fun β η ↦ ⨅ i : ι, G i β η) := by
  refine ⟨?_, ?_, ?_⟩
  · intro β η
    exact Filter.iInf_neBot_of_directed' (hdir β η) fun i ↦ (hG i).neBot β η
  · intro β
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    obtain ⟨F, hdisj, hmem⟩ := (hG i₀).exists_pairwise_disjoint β
    exact ⟨F, hdisj, fun η ↦ iInf_le (fun i ↦ G i β η) i₀ (hmem η)⟩
  · intro β δ hβδ η F hF
    rw [Filter.mem_iInf_of_directed (hdir β η)] at hF
    obtain ⟨i, hiF⟩ := hF
    refine le_antisymm (Cardinal.mk_set_le _) ?_
    rw [← (hG i).card_mem_eq hβδ η hiF]
    refine Cardinal.mk_le_mk_of_subset fun ζ hζ ↦ ?_
    exact iInf_le (fun j ↦ G j δ ζ) i hζ

/-- **Stratified ultrafilter extension theorem**: every stratified filter matrix
`ℱ : α → K → Filter K` with linearly ordered row index `α` and infinite carrier `K` can be refined
to a stratified matrix `U : α → K → Ultrafilter K` of ultrafilters. -/
theorem exists_stratified_ultrafilter_matrix {α : Type u} {K : Type v} [LinearOrder α]
    [Infinite K] {ℱ : α → K → Filter K} (hℱ : Filter.IsStratifiedFilterMatrix ℱ) :
    ∃ U : α → K → Ultrafilter K,
      IsStratifiedUltrafilterMatrix U ∧ ∀ β η, (U β η : Filter K) ≤ ℱ β η := by
  classical
  let θ : Ordinal.{v} := (#(Set K)).ord
  obtain ⟨e⟩ := Cardinal.eq.mp (Cardinal.mk_ord_toType #(Set K))
  let enumSet : Ordinal.{v} → Set K := fun μ ↦
    if h : μ < θ then e (Ordinal.ToType.mk ⟨μ, h⟩) else ∅
  let State := { M : α → K → Filter K // Filter.IsStratifiedFilterMatrix M }
  let succStep : Ordinal.{v} → State → State := fun μ prev ↦
    ⟨Classical.choose (Filter.exists_stratified_refining prev.property (enumSet μ)),
      (Classical.choose_spec (Filter.exists_stratified_refining prev.property (enumSet μ))).1⟩
  let limitStep : ∀ ν : Ordinal.{v}, Order.IsSuccLimit ν → (∀ μ < ν, State) → State :=
    fun ν hν f ↦
      if hanti : ∀ (μ₁ μ₂ : Ordinal.{v}) (h₁ : μ₁ < ν) (h₂ : μ₂ < ν),
          μ₁ ≤ μ₂ → ∀ β η, (f μ₂ h₂).val β η ≤ (f μ₁ h₁).val β η then
        have hne : Nonempty (Set.Iio ν) := ⟨⟨0, hν.bot_lt⟩⟩
        ⟨fun β η ↦ ⨅ μ : Set.Iio ν, (f μ.val μ.property).val β η,
          @isStratifiedFilterMatrix_iInf_of_directed α K (Set.Iio ν) _ hne
            (fun μ β η ↦ (f μ.val μ.property).val β η)
            (fun β η μ₁ μ₂ ↦ by
              rcases le_total μ₁.val μ₂.val with hle | hle
              · exact ⟨μ₂, hanti μ₁.val μ₂.val μ₁.property μ₂.property hle β η, le_rfl⟩
              · exact ⟨μ₁, le_rfl, hanti μ₂.val μ₁.val μ₂.property μ₁.property hle β η⟩)
            (fun μ ↦ (f μ.val μ.property).property)⟩
      else ⟨ℱ, hℱ⟩
  let Φ : Ordinal.{v} → State := fun ν ↦ Ordinal.limitRecOn ν ⟨ℱ, hℱ⟩ succStep limitStep
  have hΦ_zero : Φ 0 = ⟨ℱ, hℱ⟩ := Ordinal.limitRecOn_zero _ _ _
  have hΦ_add_one : ∀ μ : Ordinal.{v}, Φ (μ + 1) = succStep μ (Φ μ) := fun μ ↦
    Ordinal.limitRecOn_add_one μ _ _ _
  have hΦ_limit : ∀ {ν : Ordinal.{v}} (hν : Order.IsSuccLimit ν),
      Φ ν = limitStep ν hν (fun μ _ ↦ Φ μ) := fun {ν} hν ↦
    Ordinal.limitRecOn_limit ν _ _ _ hν
  have hΦ_succ_le : ∀ μ : Ordinal.{v}, ∀ β η, (Φ (μ + 1)).val β η ≤ (Φ μ).val β η := fun μ β η ↦ by
    rw [hΦ_add_one]
    exact (Classical.choose_spec
      (Filter.exists_stratified_refining (Φ μ).property (enumSet μ))).2.1 β η
  have hΦ_succ_dec : ∀ μ : Ordinal.{v}, ∀ β η,
      enumSet μ ∈ (Φ (μ + 1)).val β η ∨ (enumSet μ)ᶜ ∈ (Φ (μ + 1)).val β η := fun μ β η ↦ by
    rw [hΦ_add_one]
    exact (Classical.choose_spec
      (Filter.exists_stratified_refining (Φ μ).property (enumSet μ))).2.2 β η
  have hΦ_anti : ∀ ν₂ ν₁ : Ordinal.{v}, ν₁ ≤ ν₂ → ∀ β η, (Φ ν₂).val β η ≤ (Φ ν₁).val β η := by
    intro ν₂
    induction ν₂ using Ordinal.limitRecOn with
    | zero =>
      intro ν₁ hν₁ β η
      rw [nonpos_iff_eq_zero.mp hν₁]
    | add_one μ ih =>
      intro ν₁ hν₁ β η
      rcases lt_or_eq_of_le hν₁ with hlt | rfl
      · rw [Order.lt_add_one_iff] at hlt
        exact (hΦ_succ_le μ β η).trans (ih ν₁ hlt β η)
      · exact le_rfl
    | limit ν hν ih =>
      intro ν₁ hν₁ β η
      have hanti : ∀ (μ₁ μ₂ : Ordinal.{v}), μ₁ < ν → μ₂ < ν →
          μ₁ ≤ μ₂ → ∀ β' η', (Φ μ₂).val β' η' ≤ (Φ μ₁).val β' η' :=
        fun μ₁ μ₂ _ h₂ hle β' η' ↦ ih μ₂ h₂ μ₁ hle β' η'
      have hlim_eq : (Φ ν).val β η = ⨅ μ : Set.Iio ν, (Φ μ.val).val β η := by
        rw [hΦ_limit hν]
        dsimp only [limitStep]
        split_ifs
        rfl
      rcases lt_or_eq_of_le hν₁ with hlt | rfl
      · rw [hlim_eq]
        exact iInf_le (fun μ : Set.Iio ν ↦ (Φ μ.val).val β η) ⟨ν₁, hlt⟩
      · exact le_rfl
  have hset_ge : ℵ₀ ≤ #(Set K) := by
    rw [Cardinal.mk_set]
    exact (Cardinal.aleph0_le_mk K).trans (Cardinal.cantor #K).le
  have hθlim : Order.IsSuccLimit θ := Cardinal.isSuccLimit_ord hset_ge
  have hdec_θ : ∀ β η (X : Set K), X ∈ (Φ θ).val β η ∨ Xᶜ ∈ (Φ θ).val β η := by
    intro β η X
    let p : Set.Iio θ := Ordinal.ToType.mk.symm (e.symm X)
    have hX : enumSet p.val = X := by
      have hp_lt : p.val < θ := Set.mem_Iio.mp p.property
      dsimp only [enumSet]
      split_ifs
      have hp : (⟨p.val, hp_lt⟩ : Set.Iio θ) = p := rfl
      rw [hp, Ordinal.ToType.mk.apply_symm_apply, e.apply_symm_apply]
    have hle_θ : (Φ θ).val β η ≤ (Φ (p.val + 1)).val β η :=
      hΦ_anti θ (p.val + 1) (hθlim.add_one_lt p.property).le β η
    rcases hΦ_succ_dec p.val β η with hmem | hcmem
    · exact Or.inl (hle_θ (hX ▸ hmem))
    · exact Or.inr (hle_θ (hX ▸ hcmem))
  let U : α → K → Ultrafilter K := fun β η ↦
    Ultrafilter.ofComplNotMemIff ((Φ θ).val β η) fun X ↦
      ⟨fun hnot ↦ (hdec_θ β η X).resolve_right hnot,
        fun hmem ↦ by
          have hnb : ((Φ θ).val β η).NeBot := (Φ θ).property.neBot β η
          exact Filter.compl_notMem hmem⟩
  refine ⟨U, (Φ θ).property, fun β η ↦ ?_⟩
  have h0 := hΦ_anti θ 0 bot_le β η
  rw [hΦ_zero] at h0
  exact h0

/-- **Uniform stratified ultrafilter extension theorem**: if in addition every filter `ℱ β η` in a
stratified filter matrix refines `Filter.uniformFilter K`, then the resulting stratified ultrafilter
matrix `U` consists exclusively of uniform ultrafilters. -/
theorem exists_stratified_uniform_ultrafilter_matrix {α : Type u} {K : Type v}
    [LinearOrder α] [Infinite K] {ℱ : α → K → Filter K}
    (hℱ : Filter.IsStratifiedFilterMatrix ℱ) (hUnif : ∀ β η, ℱ β η ≤ Filter.uniformFilter K) :
    ∃ U : α → K → Ultrafilter K,
      IsStratifiedUltrafilterMatrix U ∧ (∀ β η, (U β η : Filter K) ≤ ℱ β η) ∧
        ∀ β η, (U β η).IsUniform := by
  obtain ⟨U, hU, hle⟩ := exists_stratified_ultrafilter_matrix hℱ
  refine ⟨U, hU, hle, fun β η ↦ ?_⟩
  exact (isUniform_iff_le_uniformFilter (U β η)).mpr ((hle β η).trans (hUnif β η))

end TransfiniteExtension

end Ultrafilter

section Witnesses

namespace Filter

/-- Concrete two-row stratified filter matrix on `ℕ`: row `0` concentrates on the `η`-th pairing
fiber `{k : ℕ | k.unpair.1 = η}` refined by `Filter.cofinite`, and row `1` concentrates on the
sub-fiber `{k : ℕ | k.unpair.1 = ζ.unpair.1 ∧ k.unpair.2.unpair.1 = ζ.unpair.2}` refined by
`Filter.cofinite`. -/
@[expose]
def natStratifiedMatrix : Fin 2 → ℕ → Filter ℕ
  | 0, η => cofinite ⊓ principal {k : ℕ | k.unpair.1 = η}
  | 1, ζ => cofinite ⊓
      principal {k : ℕ | k.unpair.1 = ζ.unpair.1 ∧ k.unpair.2.unpair.1 = ζ.unpair.2}

/-- Evaluation of `Filter.natStratifiedMatrix` at row `0`. -/
@[simp]
theorem natStratifiedMatrix_zero (η : ℕ) :
    natStratifiedMatrix 0 η = cofinite ⊓ principal {k : ℕ | k.unpair.1 = η} := by
  rfl

/-- Evaluation of `Filter.natStratifiedMatrix` at row `1`. -/
@[simp]
theorem natStratifiedMatrix_one (ζ : ℕ) :
    natStratifiedMatrix 1 ζ = cofinite ⊓
      principal {k : ℕ | k.unpair.1 = ζ.unpair.1 ∧ k.unpair.2.unpair.1 = ζ.unpair.2} := by
  rfl

private lemma infinite_row0_fiber (η : ℕ) : ({k : ℕ | k.unpair.1 = η} : Set ℕ).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ Nat.pair η n) ?_ fun n ↦ ?_
  · intro n₁ n₂ hEq
    have := congrArg (fun k ↦ k.unpair.2) hEq
    simpa [Nat.unpair_pair] using this
  · simp [Nat.unpair_pair]

private lemma infinite_row1_fiber (ζ : ℕ) :
    ({k : ℕ | k.unpair.1 = ζ.unpair.1 ∧ k.unpair.2.unpair.1 = ζ.unpair.2} : Set ℕ).Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ Nat.pair ζ.unpair.1 (Nat.pair ζ.unpair.2 n)) ?_ fun n ↦ ?_
  · intro n₁ n₂ hEq
    have := congrArg (fun k ↦ k.unpair.2.unpair.2) hEq
    simpa [Nat.unpair_pair] using this
  · simp [Nat.unpair_pair]

/-- Positive non-vacuity witness on `Fin 2 × ℕ`: `Filter.natStratifiedMatrix` is a stratified
filter matrix. -/
theorem isStratifiedFilterMatrix_natStratifiedMatrix :
    IsStratifiedFilterMatrix natStratifiedMatrix := by
  refine ⟨?_, ?_, ?_⟩
  · intro β η
    fin_cases β
    · simpa [cofinite_inf_principal_neBot_iff] using infinite_row0_fiber η
    · simpa [cofinite_inf_principal_neBot_iff] using infinite_row1_fiber η
  · intro β
    fin_cases β
    · refine ⟨fun η ↦ {k : ℕ | k.unpair.1 = η}, ?_, fun η ↦ ?_⟩
      · intro η₁ η₂ hne
        rw [Function.onFun, Set.disjoint_left]
        intro k hk₁ hk₂
        exact hne (hk₁.symm.trans hk₂)
      · exact mem_inf_of_right (mem_principal_self _)
    · refine ⟨fun ζ ↦ {k : ℕ | k.unpair.1 = ζ.unpair.1 ∧ k.unpair.2.unpair.1 = ζ.unpair.2},
        ?_, fun ζ ↦ ?_⟩
      · intro ζ₁ ζ₂ hne
        rw [Function.onFun, Set.disjoint_left]
        intro k hk₁ hk₂
        apply hne
        have h1 : ζ₁.unpair.1 = ζ₂.unpair.1 := hk₁.1.symm.trans hk₂.1
        have h2 : ζ₁.unpair.2 = ζ₂.unpair.2 := hk₁.2.symm.trans hk₂.2
        have hp : ζ₁.unpair = ζ₂.unpair := Prod.ext h1 h2
        simpa [Nat.pair_unpair] using congrArg (fun p ↦ Nat.pair p.1 p.2) hp
      · exact mem_inf_of_right (mem_principal_self _)
  · intro β δ hβδ η F hF
    fin_cases β <;> fin_cases δ
    · exact (lt_irrefl _ hβδ).elim
    · change F ∈ natStratifiedMatrix 0 η at hF
      rw [natStratifiedMatrix_zero, mem_inf_iff] at hF
      rcases hF with ⟨S, hS, T, hT, rfl⟩
      rw [mem_principal] at hT
      have hsub : {ζ : ℕ | ζ.unpair.1 = η} ⊆ {ζ : ℕ | S ∩ T ∈ natStratifiedMatrix 1 ζ} := by
        intro ζ hζη
        rw [Set.mem_ofPred_eq, natStratifiedMatrix_one]
        exact inter_mem (mem_inf_of_left hS)
          (mem_inf_of_right (mem_principal.mpr fun k hk ↦ hT (hζη ▸ hk.1)))
      have hinf : ({ζ : ℕ | ζ.unpair.1 = η} : Set ℕ).Infinite := infinite_row0_fiber η
      have hcard_eq : #({ζ : ℕ | ζ.unpair.1 = η} : Set ℕ) = #ℕ :=
        le_antisymm (Cardinal.mk_set_le _)
          (Cardinal.mk_nat.symm ▸ Cardinal.aleph0_le_mk_set.mpr hinf)
      refine le_antisymm (Cardinal.mk_set_le _) ?_
      rw [← hcard_eq]
      exact Cardinal.mk_le_mk_of_subset hsub
    · exact absurd hβδ (by decide)
    · exact (lt_irrefl _ hβδ).elim

/-- Every entry of `Filter.natStratifiedMatrix` refines `Filter.uniformFilter ℕ`. -/
theorem natStratifiedMatrix_le_uniformFilter (β : Fin 2) (η : ℕ) :
    natStratifiedMatrix β η ≤ uniformFilter ℕ := by
  rw [uniformFilter_nat_eq_cofinite]
  fin_cases β <;> exact inf_le_left

/-- Negative witness: the constant matrix `fun _ _ ↦ (pure 0 : Filter ℕ)` is not a stratified
filter matrix because row `0` lacks pairwise disjoint member sets. -/
theorem not_isStratifiedFilterMatrix_const_pure :
    ¬ IsStratifiedFilterMatrix (fun (_ : Fin 2) (_ : ℕ) ↦ (pure 0 : Filter ℕ)) := by
  intro h
  obtain ⟨F, hdisj, hmem⟩ := h.exists_pairwise_disjoint 0
  have h0 : (0 : ℕ) ∈ F 0 := mem_pure.mp (hmem 0)
  have h1 : (0 : ℕ) ∈ F 1 := mem_pure.mp (hmem 1)
  exact Set.disjoint_left.mp (hdisj (by decide : (0 : ℕ) ≠ 1)) h0 h1

/-- Negative witness: a matrix of pairwise disjoint cofinite-principal filters with identical rows
is not stratified because sets in row `0` belong to only one filter in row `1`. -/
theorem not_isStratifiedFilterMatrix_unstratified_nat :
    ¬ IsStratifiedFilterMatrix
      (fun (_ : Fin 2) (η : ℕ) ↦ cofinite ⊓ principal {k : ℕ | k.unpair.1 = η}) := by
  intro h
  let F0 : Set ℕ := {k : ℕ | k.unpair.1 = 0}
  have hF0 : F0 ∈ cofinite ⊓ principal {k : ℕ | k.unpair.1 = 0} :=
    mem_inf_of_right (mem_principal_self _)
  have hcard := h.card_mem_eq (by decide : (0 : Fin 2) < 1) 0 hF0
  have hsub : {ζ : ℕ | F0 ∈ cofinite ⊓ principal {k : ℕ | k.unpair.1 = ζ}} ⊆ {0} := by
    intro ζ hζ
    rw [Set.mem_ofPred_eq, mem_inf_iff] at hζ
    rcases hζ with ⟨S, hS, T, hT, hEq⟩
    rw [mem_principal] at hT
    have hne : (cofinite ⊓ principal {k : ℕ | k.unpair.1 = ζ}).NeBot :=
      cofinite_inf_principal_neBot_iff.mpr (infinite_row0_fiber ζ)
    obtain ⟨k, hkS, hkζ⟩ := inf_principal_neBot_iff.mp hne S hS
    have hkST : k ∈ S ∩ T := ⟨hkS, hT hkζ⟩
    rw [← hEq] at hkST
    rw [Set.mem_singleton_iff]
    exact hkζ.symm.trans hkST
  have hle : #({ζ : ℕ | F0 ∈ cofinite ⊓ principal {k : ℕ | k.unpair.1 = ζ}} : Set ℕ) ≤ 1 := by
    simpa [Cardinal.mk_singleton] using Cardinal.mk_le_mk_of_subset hsub
  rw [hcard, Cardinal.mk_nat] at hle
  exact (Cardinal.one_lt_aleph0).not_ge hle

end Filter

namespace Ultrafilter

/-- Positive non-vacuity witness on `Fin 2 × ℕ`: `Filter.natStratifiedMatrix` refines to a
stratified matrix of uniform ultrafilters whose rows are `κ`-discrete. -/
theorem exists_stratified_uniform_ultrafilter_matrix_nat :
    ∃ U : Fin 2 → ℕ → Ultrafilter ℕ,
      IsStratifiedUltrafilterMatrix U ∧
        (∀ β η, (U β η : Filter ℕ) ≤ Filter.natStratifiedMatrix β η) ∧
        (∀ β η, (U β η).IsUniform) ∧
        (∀ β, IsKappaDiscrete (U β)) := by
  obtain ⟨U, hU, hle, hUnif⟩ := exists_stratified_uniform_ultrafilter_matrix
    Filter.isStratifiedFilterMatrix_natStratifiedMatrix Filter.natStratifiedMatrix_le_uniformFilter
  exact ⟨U, hU, hle, hUnif, hU.isKappaDiscrete hUnif⟩

end Ultrafilter

end Witnesses

end
