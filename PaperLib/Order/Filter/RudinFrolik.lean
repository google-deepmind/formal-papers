module

public import PaperLib.Order.Filter.BoundedUltralimit
public import PaperLib.Order.Filter.Character.Uniform
public import PaperLib.Order.Filter.RudinKeisler
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.Topology.Compactification.StoneCech

/-!
# Uniform Ultrafilters, Frolík Sums, and the Rudin--Frolík Order

This module develops generalized Fréchet filters (`Filter.uniformFilter`), uniform filters and
ultrafilters (`Filter.IsUniform`, `Ultrafilter.IsUniform`, factored onto the canonical
`PaperLib.Filter.IsProperUniform` and `PaperLib.Ultrafilter.IsUniform` from
`PaperLib.Order.Filter.Character.Uniform`), $\kappa$-discrete families of ultrafilters
(`Ultrafilter.IsKappaDiscrete`), Frolík sums and closure homeomorphisms (`Ultrafilter.frolikSum`,
`Ultrafilter.frolikSumHomeomorphClosure`), the Rudin--Frolík order on `Ultrafilter α`
(`Ultrafilter.RudinFrolikLe`, `Ultrafilter.RudinFrolikLt`), and the corresponding `StoneCech`
identification for discrete spaces (`StoneCech.ultrafilterHomeomorph`, `StoneCech.IsKappaDiscrete`,
`StoneCech.frolikSum`, `StoneCech.RudinFrolikLe`, `StoneCech.RudinFrolikLt`).

## Main declarations

* `Filter.uniformFilter`, `Filter.mem_uniformFilter_iff`, `Filter.uniformFilter_neBot`,
  `Filter.uniformFilter_le_cofinite`, `Filter.uniformFilter_nat_eq_cofinite`: the generalized
  Fréchet filter of subsets whose complements have cardinality strictly below `#α`.
* `Filter.IsUniform`, `Ultrafilter.IsUniform`, `Ultrafilter.isUniform_iff_le_uniformFilter`,
  `Ultrafilter.IsUniform.isFree`, `Ultrafilter.isUniform_iff_isFree_of_card_eq_aleph0`,
  `Ultrafilter.exists_isUniform_of_mem`, `Ultrafilter.exists_isFree_not_isUniform_aleph1`:
  uniformity for filters and ultrafilters, equivalence with `Ultrafilter.IsFree` on countable
  infinite carriers, and separation from freeness on `(ℵ₁ : Cardinal.{0}).ord.ToType`.
* `Ultrafilter.IsKappaDiscrete`, `Ultrafilter.IsKappaDiscrete.injective`,
  `Ultrafilter.frolikSum`, `Ultrafilter.frolikSum_eq_extend`, `Ultrafilter.continuous_frolikSum`,
  `Ultrafilter.isClosedEmbedding_frolikSum_of_pairwise_disjoint`,
  `Ultrafilter.range_frolikSum_eq_closure`, `Ultrafilter.frolikSumHomeomorphClosure`:
  $\kappa$-discrete families, Frolík sums, uniformity preservation, and homeomorphisms onto
  closures in `Ultrafilter β`.
* `Ultrafilter.RudinFrolikLe`, `Ultrafilter.RudinFrolikLt`,
  `Ultrafilter.RudinFrolikLe.rudinKeislerLe`, `Ultrafilter.rudinKeislerLt_frolikSum_of_isFree`,
  `Ultrafilter.rudinFrolikLt_frolikSum_of_isFree`, `Ultrafilter.rudinFrolikLe_refl`,
  `Ultrafilter.RudinFrolikLe.trans`, `Ultrafilter.RudinFrolikLe.rudinKeislerEquiv`,
  `Ultrafilter.exists_rudinFrolikLt_hyperfilter_nat`, `Ultrafilter.not_rudinFrolikLt_pure_zero_one`:
  the Rudin--Frolík preorder and strict order, relation to the Rudin--Keisler order, and
  concrete witnesses on `ℕ`.
* `StoneCech.ultrafilterHomeomorph`, `StoneCech.IsKappaDiscrete`, `StoneCech.frolikSum`,
  `StoneCech.RudinFrolikLe`, `StoneCech.RudinFrolikLt`, `StoneCech.isKappaDiscrete_map_iff`,
  `StoneCech.frolikSum_ultrafilterHomeomorph`, `StoneCech.rudinFrolikLe_ultrafilterHomeomorph_iff`,
  `StoneCech.rudinFrolikLt_ultrafilterHomeomorph_iff`,
  `StoneCech.isClosedEmbedding_frolikSum_of_isKappaDiscrete`:
  identification of `Ultrafilter α` with `StoneCech α` for discrete `α` and transfer of
  $\kappa$-discreteness, Frolík sums, closed embeddings, and the Rudin--Frolík order.

## References

* Klaas Pieter Hart, *Long chains in the Rudin-Frol\'ik order for uncountable cardinals*,
  arXiv:2303.14252 (2023) (source licensed under CC BY 4.0).
-/

public section

open Cardinal Function Set Topology

section UniformFilters

namespace Filter

section UniformFilter

/-- The generalized Fréchet (uniform) filter on an infinite type `α`, consisting of all subsets
whose complement has cardinality strictly less than `#α`. -/
@[expose]
def uniformFilter (α : Type*) [Infinite α] : Filter α :=
  Filter.comk (fun s : Set α ↦ #(s : Set α) < #α)
    (by
      rw [Cardinal.mk_eq_zero]
      exact Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_mk α))
    (fun _ ht _ hsub ↦ (Cardinal.mk_le_mk_of_subset hsub).trans_lt ht)
    (fun s hs t ht ↦ (Cardinal.mk_union_le s t).trans_lt
      (Cardinal.add_lt_of_lt (Cardinal.aleph0_le_mk α) hs ht))

variable {α : Type*}

/-- Characterization of membership in `Filter.uniformFilter`: `s ∈ uniformFilter α` holds if and
only if `#(sᶜ : Set α) < #α`. -/
@[simp, grind =]
theorem mem_uniformFilter_iff [Infinite α] {s : Set α} :
    s ∈ uniformFilter α ↔ #(sᶜ : Set α) < #α :=
  Iff.rfl

/-- Eventuality characterization for `Filter.uniformFilter`. -/
@[simp, grind =]
theorem eventually_uniformFilter [Infinite α] {p : α → Prop} :
    (∀ᶠ x in uniformFilter α, p x) ↔ #({x : α | ¬ p x} : Set α) < #α :=
  Iff.rfl

/-- On any infinite type `α`, `Filter.uniformFilter α` is a proper (`NeBot`) filter. -/
instance uniformFilter_neBot (α : Type*) [Infinite α] : (uniformFilter α).NeBot := by
  rw [Filter.neBot_iff, Ne, ← Filter.empty_mem_iff_bot, mem_uniformFilter_iff, Set.compl_empty,
    Cardinal.mk_univ]
  exact lt_irrefl _

/-- On any infinite type `α`, `Filter.uniformFilter α` refines `Filter.cofinite`. -/
theorem uniformFilter_le_cofinite (α : Type*) [Infinite α] :
    uniformFilter α ≤ Filter.cofinite := by
  intro s hs
  rw [mem_uniformFilter_iff]
  exact ((Filter.mem_cofinite.mp hs).mk_lt_aleph0).trans_le (Cardinal.aleph0_le_mk α)

/-- On any infinite type `α` of cardinality `ℵ₀`, `Filter.uniformFilter α` equals
`Filter.cofinite`. -/
theorem uniformFilter_eq_cofinite_of_card_eq_aleph0 [Infinite α] (hcard : #α = ℵ₀) :
    uniformFilter α = Filter.cofinite := by
  refine le_antisymm (uniformFilter_le_cofinite α) fun s hs ↦ ?_
  rw [mem_uniformFilter_iff, hcard, mk_set_lt_aleph0_iff] at hs
  exact Filter.mem_cofinite.mpr hs

/-- On `ℕ`, `Filter.uniformFilter ℕ` coincides with `Filter.cofinite`. -/
theorem uniformFilter_nat_eq_cofinite :
    uniformFilter ℕ = Filter.cofinite :=
  uniformFilter_eq_cofinite_of_card_eq_aleph0 Cardinal.mk_nat

end UniformFilter

section FilterIsUniform

variable {α : Type*}

/-- A filter `F` on `α` is *uniform* if `F` is proper (`F.NeBot`) and every member `s ∈ F` has
cardinality `#α`. -/
abbrev IsUniform (F : Filter α) : Prop :=
  PaperLib.Filter.IsProperUniform F

/-- Definitional equality characterizing `Filter.IsUniform`. -/
theorem isUniform_def (F : Filter α) :
    F.IsUniform = (F.NeBot ∧ ∀ s ∈ F, #(s : Set α) = #α) :=
  PaperLib.Filter.isProperUniform_def F

/-- Logical equivalence unfolding `Filter.IsUniform`. -/
@[grind =]
theorem isUniform_iff {F : Filter α} :
    F.IsUniform ↔ F.NeBot ∧ ∀ s ∈ F, #(s : Set α) = #α :=
  PaperLib.Filter.isProperUniform_iff

/-- Every uniform filter is proper (`NeBot`). -/
lemma IsUniform.neBot {F : Filter α} (hF : F.IsUniform) : F.NeBot :=
  PaperLib.Filter.IsProperUniform.neBot hF

/-- Every member of a uniform filter on `α` has cardinality `#α`. -/
theorem IsUniform.mk_mem {F : Filter α} (hF : F.IsUniform) {s : Set α} (hs : s ∈ F) :
    #(s : Set α) = #α :=
  PaperLib.Filter.IsProperUniform.card_eq hF hs

/-- On an infinite type `α`, every member of a uniform filter is infinite. -/
theorem IsUniform.infinite_of_mem [Infinite α] {F : Filter α} (hF : F.IsUniform)
    {s : Set α} (hs : s ∈ F) :
    s.Infinite := by
  rw [← Cardinal.aleph0_le_mk_set, hF.mk_mem hs]
  exact Cardinal.aleph0_le_mk α

/-- On an infinite type `α`, no finite subset belongs to a uniform filter. -/
theorem IsUniform.notMem_of_finite [Infinite α] {F : Filter α} (hF : F.IsUniform)
    {s : Set α} (hs : s.Finite) :
    s ∉ F :=
  fun hmem ↦ hF.infinite_of_mem hmem hs

/-- On an infinite type `α`, every uniform filter has proper infimum with `Filter.uniformFilter α`.
-/
theorem IsUniform.inf_uniformFilter_neBot [Infinite α] {F : Filter α} (hF : F.IsUniform) :
    (F ⊓ uniformFilter α).NeBot := by
  rw [Filter.inf_neBot_iff]
  intro s hs t ht
  rw [mem_uniformFilter_iff] at ht
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hsub : s ⊆ tᶜ := Set.subset_compl_iff_disjoint_right.mpr
    (Set.disjoint_iff_inter_eq_empty.mpr hempty)
  have hlt : #(s : Set α) < #α := (Cardinal.mk_le_mk_of_subset hsub).trans_lt ht
  exact hlt.ne (hF.mk_mem hs)

/-- On an infinite type `α`, every uniform filter has proper infimum with `Filter.cofinite`. -/
theorem IsUniform.inf_cofinite_neBot [Infinite α] {F : Filter α} (hF : F.IsUniform) :
    (F ⊓ Filter.cofinite).NeBot :=
  @Filter.neBot_of_le _ _ _ hF.inf_uniformFilter_neBot
    (inf_le_inf_left F (uniformFilter_le_cofinite α))

/-- On an infinite type `α`, `Filter.uniformFilter α` is uniform. -/
theorem isUniform_uniformFilter (α : Type*) [Infinite α] :
    (uniformFilter α).IsUniform := by
  refine ⟨uniformFilter_neBot α, fun s hs ↦ ?_⟩
  rw [mem_uniformFilter_iff] at hs
  have hcompl := Cardinal.mk_compl_of_infinite sᶜ hs
  rwa [compl_compl] at hcompl

/-- Any proper filter on an infinite type `α` refining `Filter.uniformFilter α` is uniform. -/
theorem isUniform_of_le_uniformFilter [Infinite α] {F : Filter α} [F.NeBot]
    (hF : F ≤ uniformFilter α) :
    F.IsUniform := by
  refine ⟨‹F.NeBot›, fun s hs ↦ ?_⟩
  refine le_antisymm (Cardinal.mk_set_le s) (le_of_not_gt fun hlt ↦ ?_)
  have hc : sᶜ ∈ uniformFilter α := by
    rw [mem_uniformFilter_iff, compl_compl]
    exact hlt
  exact ‹F.NeBot›.ne (Filter.empty_mem_iff_bot.mp
    (Set.inter_compl_self s ▸ Filter.inter_mem hs (hF hc)))

/-- Uniformity of filters is upward-monotone: if `F` is uniform and `F ≤ G`, then `G` is uniform.
-/
theorem IsUniform.mono {F G : Filter α} (hF : F.IsUniform) (hFG : F ≤ G) :
    G.IsUniform :=
  ⟨@Filter.neBot_of_le _ _ _ hF.1 hFG, fun s hs ↦ hF.2 s (hFG hs)⟩

/-- Sharpness witness for `Filter.IsUniform`: `(⊤ : Filter ℕ)` is uniform, even though it does
not refine `Filter.cofinite`. -/
theorem isUniform_top_not_le_cofinite_nat :
    (⊤ : Filter ℕ).IsUniform ∧ ¬ ((⊤ : Filter ℕ) ≤ Filter.cofinite) := by
  refine ⟨⟨⟨by simp⟩, fun s hs ↦ ?_⟩, fun hle ↦ ?_⟩
  · rw [Filter.mem_top.mp hs, Cardinal.mk_univ]
  · have hmem : ({(0 : ℕ)}ᶜ : Set ℕ) ∈ (⊤ : Filter ℕ) :=
      hle ((Set.finite_singleton 0).compl_mem_cofinite)
    rw [Filter.mem_top] at hmem
    have h0 : (0 : ℕ) ∈ ({(0 : ℕ)}ᶜ : Set ℕ) := by
      rw [hmem]
      trivial
    exact h0 rfl

end FilterIsUniform

end Filter

namespace Ultrafilter

section UltrafilterIsUniform

variable {α : Type*}

/-- An ultrafilter `U` on `α` is *uniform* if every member `s ∈ U` has cardinality `#α`. -/
abbrev IsUniform (U : Ultrafilter α) : Prop :=
  PaperLib.Ultrafilter.IsUniform U

/-- Definitional equality characterizing `Ultrafilter.IsUniform`. -/
theorem isUniform_def (U : Ultrafilter α) :
    U.IsUniform = (∀ s ∈ U, #(s : Set α) = #α) :=
  PaperLib.Ultrafilter.isUniform_def U

/-- Logical equivalence unfolding `Ultrafilter.IsUniform`. -/
@[grind =]
theorem isUniform_iff {U : Ultrafilter α} :
    U.IsUniform ↔ ∀ s ∈ U, #(s : Set α) = #α :=
  PaperLib.Ultrafilter.isUniform_iff

/-- Every uniform ultrafilter has a uniform underlying filter (`Filter.IsUniform`). -/
theorem IsUniform.filter_isUniform {U : Ultrafilter α} (hU : U.IsUniform) :
    (U : Filter α).IsUniform :=
  PaperLib.Ultrafilter.isUniform_coe_iff.mpr hU

/-- An ultrafilter `U` is uniform if and only if its underlying filter is uniform. -/
theorem isUniform_iff_filter_isUniform (U : Ultrafilter α) :
    U.IsUniform ↔ (U : Filter α).IsUniform :=
  PaperLib.Ultrafilter.isUniform_coe_iff.symm

/-- On an infinite type `α`, an ultrafilter `U` is uniform if and only if it refines
`Filter.uniformFilter α`. -/
theorem isUniform_iff_le_uniformFilter [Infinite α] (U : Ultrafilter α) :
    U.IsUniform ↔ (U : Filter α) ≤ Filter.uniformFilter α := by
  refine ⟨fun hU s hs ↦ ?_, fun hle ↦ ?_⟩
  · rw [Filter.mem_uniformFilter_iff] at hs
    by_contra hnot
    have hcmem : sᶜ ∈ U := U.compl_mem_iff_notMem.mpr hnot
    exact hs.ne (hU sᶜ hcmem)
  · exact (Filter.isUniform_of_le_uniformFilter hle).2

/-- On an infinite type `α`, every uniform filter `F : Filter α` is refined by a uniform
ultrafilter `U : Ultrafilter α`. -/
theorem _root_.Filter.IsUniform.exists_ultrafilter_le_isUniform [Infinite α] {F : Filter α}
    (hF : F.IsUniform) :
    ∃ U : Ultrafilter α, (U : Filter α) ≤ F ∧ U.IsUniform := by
  have hne : (F ⊓ Filter.uniformFilter α).NeBot := hF.inf_uniformFilter_neBot
  let U : Ultrafilter α := Ultrafilter.of (F ⊓ Filter.uniformFilter α)
  have hU_le : (U : Filter α) ≤ F ⊓ Filter.uniformFilter α := Ultrafilter.of_le _
  exact ⟨U, hU_le.trans inf_le_left,
    (isUniform_iff_le_uniformFilter U).mpr (hU_le.trans inf_le_right)⟩

/-- On an infinite type `α`, every uniform ultrafilter is free (`Ultrafilter.IsFree`). -/
theorem IsUniform.isFree [Infinite α] {U : Ultrafilter α} (hU : U.IsUniform) :
    U.IsFree :=
  PaperLib.Ultrafilter.IsUniform.isFree hU

/-- On an infinite type `α` of cardinality `ℵ₀`, an ultrafilter is uniform if and only if it is
free. -/
theorem isUniform_iff_isFree_of_card_eq_aleph0 {α : Type*} (hcard : #α = ℵ₀)
    (U : Ultrafilter α) :
    U.IsUniform ↔ U.IsFree := by
  have : Infinite α := Cardinal.infinite_iff.mpr hcard.ge
  have : Countable α := Cardinal.mk_le_aleph0_iff.mp hcard.le
  exact PaperLib.Ultrafilter.isUniform_iff_isFree

/-- On an infinite type `α`, every subset `s` of cardinality `#α` belongs to some uniform
ultrafilter `U`. -/
theorem exists_isUniform_of_mem [Infinite α] {s : Set α} (hs : #(s : Set α) = #α) :
    ∃ U : Ultrafilter α, U.IsUniform ∧ s ∈ U := by
  have hne : (Filter.uniformFilter α ⊓ Filter.principal s).NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro t ht
    rw [Filter.mem_uniformFilter_iff] at ht
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hdj : Disjoint s t := Set.disjoint_iff_inter_eq_empty.mpr
      (Set.inter_comm s t ▸ hempty)
    have hsub : s ⊆ tᶜ := Set.subset_compl_iff_disjoint_right.mpr hdj
    have hlt : #(s : Set α) < #α := (Cardinal.mk_le_mk_of_subset hsub).trans_lt ht
    exact hlt.ne hs
  let U : Ultrafilter α := Ultrafilter.of (Filter.uniformFilter α ⊓ Filter.principal s)
  have hU_le : (U : Filter α) ≤ Filter.uniformFilter α ⊓ Filter.principal s :=
    Ultrafilter.of_le _
  refine ⟨U, ?_, Filter.le_principal_iff.mp (hU_le.trans inf_le_right)⟩
  exact (isUniform_iff_le_uniformFilter U).mpr (hU_le.trans inf_le_left)

/-- Every infinite type admits a uniform ultrafilter. -/
theorem exists_isUniform (α : Type*) [Infinite α] :
    ∃ U : Ultrafilter α, U.IsUniform :=
  PaperLib.Ultrafilter.exists_isUniform α

/-- Positive witness: `Filter.hyperfilter ℕ` is a uniform ultrafilter on `ℕ`. -/
theorem isUniform_hyperfilter_nat : (Filter.hyperfilter ℕ).IsUniform :=
  PaperLib.Ultrafilter.isUniform_iff_isFree.mpr (isFree_hyperfilter ℕ)

/-- Negative witness: `pure 0` is not a uniform ultrafilter on `ℕ`. -/
theorem not_isUniform_pure_nat : ¬ (pure 0 : Ultrafilter ℕ).IsUniform :=
  PaperLib.Ultrafilter.not_isUniform_pure_nat

/-- Sharpness witness for `[Infinite α]` in `IsUniform.isFree`: on `Unit`, `pure ()` is uniform
but not free. -/
theorem isUniform_pure_unit_not_isFree :
    (pure () : Ultrafilter Unit).IsUniform ∧ ¬ (pure () : Ultrafilter Unit).IsFree := by
  refine ⟨fun s hs ↦ ?_, not_isFree_pure ()⟩
  rw [Ultrafilter.mem_pure] at hs
  have huniv : s = Set.univ := Set.eq_univ_of_forall fun () ↦ hs
  rw [huniv, Cardinal.mk_univ]

/-- Witness separating `Ultrafilter.IsFree` from `Ultrafilter.IsUniform` on
`(ℵ₁ : Cardinal.{0}).ord.ToType`: there exists a free ultrafilter concentrating on a countably
infinite subset, hence not uniform. -/
theorem exists_isFree_not_isUniform_aleph1 :
    ∃ U : Ultrafilter (ℵ₁ : Cardinal.{0}).ord.ToType, U.IsFree ∧ ¬ U.IsUniform := by
  let Ω₁ := (ℵ₁ : Cardinal.{0}).ord.ToType
  have hcard : #Ω₁ = ℵ₁ := Cardinal.mk_ord_toType ℵ₁
  have hinf : Infinite Ω₁ := Cardinal.infinite_iff.mpr
    (hcard ▸ Cardinal.aleph0_lt_aleph_one.le)
  let f : ℕ ↪ Ω₁ := Infinite.natEmbedding Ω₁
  let s : Set Ω₁ := Set.range f
  have hsinf : s.Infinite := Set.infinite_range_of_injective f.injective
  have hne : (Filter.cofinite ⊓ Filter.principal s).NeBot :=
    Filter.cofinite_inf_principal_neBot_iff.mpr hsinf
  let U : Ultrafilter Ω₁ := Ultrafilter.of (Filter.cofinite ⊓ Filter.principal s)
  have hU_le : (U : Filter Ω₁) ≤ Filter.cofinite ⊓ Filter.principal s := Ultrafilter.of_le _
  refine ⟨U, (isFree_iff U).mpr (hU_le.trans inf_le_left), fun hunif ↦ ?_⟩
  have hs_mem : s ∈ U := Filter.le_principal_iff.mp (hU_le.trans inf_le_right)
  have hs_card : #(s : Set Ω₁) = ℵ₀ := by
    simpa [s] using Cardinal.mk_range_eq_of_injective f.injective
  have heq : ℵ₀ = ℵ₁ := hs_card.symm.trans ((hunif s hs_mem).trans hcard)
  exact Cardinal.aleph0_lt_aleph_one.ne heq

end UltrafilterIsUniform

end Ultrafilter

end UniformFilters

section KappaDiscreteAndFrolikSum

namespace Ultrafilter

section KappaDiscreteDefs

variable {α β : Type*}

/-- A family `X : α → Ultrafilter α` is *`κ`-discrete* (with `κ = #α`) if there exists a
partition `U : α → Set α` of `α` into pairwise disjoint subsets of cardinality `#α` such that
`U i ∈ X i` for every `i : α`. -/
@[expose]
def IsKappaDiscrete (X : α → Ultrafilter α) : Prop :=
  ∃ U : α → Set α,
    Pairwise (Disjoint on U) ∧ (⋃ i, U i) = Set.univ ∧ (∀ i, #(U i : Set α) = #α) ∧
      ∀ i, U i ∈ X i

/-- Definitional equality characterizing `Ultrafilter.IsKappaDiscrete`. -/
theorem isKappaDiscrete_def (X : α → Ultrafilter α) :
    IsKappaDiscrete X =
      (∃ U : α → Set α,
        Pairwise (Disjoint on U) ∧ (⋃ i, U i) = Set.univ ∧ (∀ i, #(U i : Set α) = #α) ∧
          ∀ i, U i ∈ X i) :=
  rfl

/-- Logical equivalence unfolding `Ultrafilter.IsKappaDiscrete`. -/
@[simp, grind =]
theorem isKappaDiscrete_iff {X : α → Ultrafilter α} :
    IsKappaDiscrete X ↔
      ∃ U : α → Set α,
        Pairwise (Disjoint on U) ∧ (⋃ i, U i) = Set.univ ∧ (∀ i, #(U i : Set α) = #α) ∧
          ∀ i, U i ∈ X i :=
  Iff.rfl

/-- Any family of ultrafilters separated by pairwise disjoint member sets is injective. -/
theorem injective_of_pairwise_disjoint {X : α → Ultrafilter β}
    (hU : ∃ U : α → Set β, Pairwise (Disjoint on U) ∧ ∀ i, U i ∈ X i) :
    Function.Injective X := by
  rcases hU with ⟨U, hdisj, hmem⟩
  intro i j hEq
  by_contra hne
  have hj : U j ∈ X i := hEq ▸ hmem j
  have hinter : (U i ∩ U j).Nonempty :=
    Filter.nonempty_of_mem (Filter.inter_mem (hmem i) hj)
  exact (Set.not_disjoint_iff_nonempty_inter.mpr hinter) (hdisj hne)

/-- Every `κ`-discrete family of ultrafilters `X : α → Ultrafilter α` is injective. -/
theorem IsKappaDiscrete.injective {X : α → Ultrafilter α} (hX : IsKappaDiscrete X) :
    Function.Injective X := by
  rcases hX with ⟨U, hdisj, -, -, hmem⟩
  exact injective_of_pairwise_disjoint ⟨U, hdisj, hmem⟩

section PartitionHelper

universe u

private lemma exists_partition_of_card_eq {α : Type u} {ι : Type u} [Infinite α]
    {T : Set α} (hT : #(T : Set α) = #α) (hι : #ι = #α) :
    ∃ W : ι → Set α, Pairwise (Disjoint on W) ∧ (⋃ i, W i) = T ∧ ∀ i, #(W i : Set α) = #α := by
  classical
  have hprod : #(ι × α) = #(T : Set α) := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hι,
      Cardinal.mul_mk_eq_max, max_self, hT]
  obtain ⟨e⟩ := Cardinal.eq.mp hprod
  let W : ι → Set α := fun i ↦ Set.range fun j : α ↦ (e (i, j) : α)
  refine ⟨W, ?_, ?_, ?_⟩
  · intro i₁ i₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨j₁, rfl⟩ ⟨j₂, hEq⟩
    exact hne (congrArg Prod.fst (e.injective (Subtype.ext hEq.symm)))
  · ext x
    simp only [Set.mem_iUnion, Set.mem_range, W]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨i, j, rfl⟩
      exact (e (i, j)).property
    · exact ⟨(e.symm ⟨x, hx⟩).1, (e.symm ⟨x, hx⟩).2,
        congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
  · intro i
    have hinj : Function.Injective (fun j : α ↦ (e (i, j) : α)) :=
      Subtype.coe_injective.comp (e.injective.comp (Prod.mk_right_injective i))
    simpa [W] using Cardinal.mk_range_eq_of_injective hinj

end PartitionHelper

/-- On any infinite type `α`, there exists a `κ`-discrete family of uniform (hence free)
ultrafilters `X : α → Ultrafilter α`. -/
theorem exists_isKappaDiscrete_isUniform (α : Type*) [Infinite α] :
    ∃ X : α → Ultrafilter α, IsKappaDiscrete X ∧ ∀ i, (X i).IsUniform := by
  classical
  obtain ⟨U, hdisj, hcov, hcard⟩ :=
    exists_partition_of_card_eq (Cardinal.mk_univ (α := α)) rfl
  choose X hXunif hXmem using fun i ↦ exists_isUniform_of_mem (hcard i)
  exact ⟨X, ⟨U, hdisj, hcov, hcard, hXmem⟩, hXunif⟩

end KappaDiscreteDefs

section FrolikSumDefs

variable {α β γ : Type*}

/-- The Frolík sum `Ultrafilter.frolikSum X u` of a family `X : α → Ultrafilter β` along an
ultrafilter `u : Ultrafilter α`, defined by `u.bind X`. -/
@[expose]
def frolikSum (X : α → Ultrafilter β) (u : Ultrafilter α) : Ultrafilter β :=
  u.bind X

/-- Definitional equality characterizing `Ultrafilter.frolikSum` via `Ultrafilter.bind`. -/
theorem frolikSum_def (X : α → Ultrafilter β) (u : Ultrafilter α) :
    frolikSum X u = u.bind X :=
  rfl

/-- Membership characterization for `Ultrafilter.frolikSum`. -/
@[simp, grind =]
theorem mem_frolikSum_iff {X : α → Ultrafilter β} {u : Ultrafilter α} {s : Set β} :
    s ∈ frolikSum X u ↔ {i : α | s ∈ X i} ∈ u :=
  Iff.rfl

/-- Evaluating `Ultrafilter.frolikSum X` at a principal ultrafilter `pure a` returns `X a`. -/
@[simp]
theorem frolikSum_pure (X : α → Ultrafilter β) (a : α) :
    frolikSum X (pure a) = X a := by
  ext s
  rfl

/-- The Frolík sum of `pure : α → Ultrafilter α` along `u` equals `u`. -/
@[simp]
theorem frolikSum_pure_self (u : Ultrafilter α) :
    frolikSum (pure : α → Ultrafilter α) u = u := by
  ext s
  rfl

/-- Eventual equality of families `X =ᶠ[u] Y` implies equality of their Frolík sums along `u`. -/
theorem frolikSum_congr {X Y : α → Ultrafilter β} {u : Ultrafilter α}
    (h : ∀ᶠ i in (u : Filter α), X i = Y i) :
    frolikSum X u = frolikSum Y u := by
  ext s
  rw [mem_frolikSum_iff, mem_frolikSum_iff]
  refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
  · filter_upwards [hs, h] with i hi hEq using hEq ▸ hi
  · filter_upwards [hs, h] with i hi hEq using hEq.symm ▸ hi

/-- Associativity of Frolík sums under composition. -/
theorem frolikSum_frolikSum (Y : β → Ultrafilter γ) (X : α → Ultrafilter β) (u : Ultrafilter α) :
    frolikSum Y (frolikSum X u) = frolikSum (fun i ↦ frolikSum Y (X i)) u := by
  ext s
  rfl

/-- Continuity of `Ultrafilter.frolikSum X : Ultrafilter α → Ultrafilter β`. -/
@[continuity, fun_prop]
theorem continuous_frolikSum (X : α → Ultrafilter β) :
    Continuous (frolikSum X) := by
  rw [continuous_generateFrom_iff]
  rintro _ ⟨s, rfl⟩
  have hpre : frolikSum X ⁻¹' {u : Ultrafilter β | s ∈ u} =
      {u : Ultrafilter α | {i : α | s ∈ X i} ∈ u} := by
    ext u
    exact mem_frolikSum_iff
  rw [hpre]
  exact ultrafilter_isOpen_basic _

/-- The Frolík sum `Ultrafilter.frolikSum X` coincides with the Stone--Čech continuous extension
`Ultrafilter.extend X` on `Ultrafilter α`. -/
theorem frolikSum_eq_extend (X : α → Ultrafilter β) (u : Ultrafilter α) :
    frolikSum X u = Ultrafilter.extend X u := by
  have hfun : frolikSum X = Ultrafilter.extend X := by
    refine Continuous.ext_on denseRange_pure (continuous_frolikSum X)
      (continuous_ultrafilter_extend X) ?_
    rintro _ ⟨a, rfl⟩
    rw [frolikSum_pure, ultrafilter_extend_pure]
  exact congrFun hfun u

/-- If every `X i` is uniform, then `frolikSum X u` is uniform for every `u : Ultrafilter α`. -/
theorem frolikSum_isUniform_of_forall {X : α → Ultrafilter β}
    (hX : ∀ i, (X i).IsUniform) (u : Ultrafilter α) :
    (frolikSum X u).IsUniform := by
  intro s hs
  rw [mem_frolikSum_iff] at hs
  obtain ⟨i, hi⟩ := Filter.nonempty_of_mem hs
  exact hX i s hi

section FrolikSumUniv

universe u v

/-- If `X : α → Ultrafilter β` is separated by pairwise disjoint member sets, `u` is uniform,
and `#β ≤ #α` (after universe lifting), then `frolikSum X u` is uniform. -/
theorem frolikSum_isUniform_of_pairwise_disjoint {α : Type u} {β : Type v}
    {X : α → Ultrafilter β}
    (hU : ∃ U : α → Set β, Pairwise (Disjoint on U) ∧ ∀ i, U i ∈ X i)
    {u : Ultrafilter α} (hu : u.IsUniform)
    (hcard : Cardinal.lift.{u, v} #β ≤ Cardinal.lift.{v, u} #α) :
    (frolikSum X u).IsUniform := by
  classical
  rcases hU with ⟨U, hdisj, hmem⟩
  intro s hs
  rw [mem_frolikSum_iff] at hs
  have hA : #({i : α | s ∈ X i} : Set α) = #α := hu _ hs
  have hne : ∀ i ∈ ({i : α | s ∈ X i} : Set α), (s ∩ U i).Nonempty := fun i hi ↦
    Filter.nonempty_of_mem (Filter.inter_mem hi (hmem i))
  let f : ({i : α | s ∈ X i} : Set α) → s := fun i ↦
    ⟨(hne i.val i.property).choose, (hne i.val i.property).choose_spec.1⟩
  have hfinj : Function.Injective f := by
    intro i₁ i₂ hEq
    have hx₁ : (hne i₁.val i₁.property).choose ∈ U i₁.val := (hne i₁.val i₁.property).choose_spec.2
    have hx₂ : (hne i₂.val i₂.property).choose ∈ U i₂.val := (hne i₂.val i₂.property).choose_spec.2
    have hval : (hne i₁.val i₁.property).choose = (hne i₂.val i₂.property).choose :=
        congrArg Subtype.val hEq
    by_contra hne_i
    have hne_val : i₁.val ≠ i₂.val := fun h ↦ hne_i (Subtype.ext h)
    exact Set.disjoint_left.mp (hdisj hne_val) hx₁ (hval ▸ hx₂)
  have hle : Cardinal.lift.{u, v} #β ≤ Cardinal.lift.{u, v} #(s : Set β) :=
    calc
      Cardinal.lift.{u, v} #β ≤ Cardinal.lift.{v, u} #α := hcard
      _ = Cardinal.lift.{v, u} #({i : α | s ∈ X i} : Set α) := by rw [hA]
      _ ≤ Cardinal.lift.{u, v} #(s : Set β) := Cardinal.lift_mk_le_lift_mk_of_injective hfinj
  exact le_antisymm (Cardinal.mk_set_le s) (Cardinal.lift_le.mp hle)

end FrolikSumUniv

/-- If `X : α → Ultrafilter α` is `κ`-discrete and `u : Ultrafilter α` is uniform, then
`frolikSum X u` is uniform. -/
theorem frolikSum_isUniform_of_isKappaDiscrete {X : α → Ultrafilter α}
    (hX : IsKappaDiscrete X) {u : Ultrafilter α} (hu : u.IsUniform) :
    (frolikSum X u).IsUniform := by
  rcases hX with ⟨U, hdisj, -, -, hmem⟩
  exact frolikSum_isUniform_of_pairwise_disjoint ⟨U, hdisj, hmem⟩ hu le_rfl

end FrolikSumDefs

section ClosureHomeomorphism

variable {α β : Type*}

/-- If `U : α → Set β` are pairwise disjoint member sets with `U i ∈ X i`, then a union
`⋃ i ∈ A, U i` belongs to `frolikSum X u` if and only if `A ∈ u`. -/
theorem biUnion_mem_frolikSum_iff {X : α → Ultrafilter β} {U : α → Set β}
    (hdisj : Pairwise (Disjoint on U)) (hmem : ∀ i, U i ∈ X i)
    (u : Ultrafilter α) (A : Set α) :
    (⋃ i ∈ A, U i) ∈ frolikSum X u ↔ A ∈ u := by
  rw [mem_frolikSum_iff]
  have hEq : {j : α | (⋃ i ∈ A, U i) ∈ X j} = A := by
    ext j
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
    · by_contra hjA
      have hdj : Disjoint (⋃ i ∈ A, U i) (U j) := Set.disjoint_iUnion₂_left.mpr fun i hi ↦
        hdisj (fun h ↦ hjA (h ▸ hi))
      have hempty : (⋃ i ∈ A, U i) ∩ U j = ∅ := Set.disjoint_iff_inter_eq_empty.mp hdj
      exact (X j).empty_notMem (hempty ▸ Filter.inter_mem hj (hmem j))
    · exact Filter.mem_of_superset (hmem j) (Set.subset_biUnion_of_mem hj)
  rw [hEq]

/-- If `X : α → Ultrafilter β` is separated by pairwise disjoint member sets `U i ∈ X i`, then
`Ultrafilter.frolikSum X` is injective. -/
theorem injective_frolikSum_of_pairwise_disjoint {X : α → Ultrafilter β}
    (hU : ∃ U : α → Set β, Pairwise (Disjoint on U) ∧ ∀ i, U i ∈ X i) :
    Function.Injective (frolikSum X) := by
  rcases hU with ⟨U, hdisj, hmem⟩
  intro u₁ u₂ hEq
  ext A
  rw [← biUnion_mem_frolikSum_iff hdisj hmem u₁ A,
    ← biUnion_mem_frolikSum_iff hdisj hmem u₂ A, hEq]

/-- If `X : α → Ultrafilter β` is separated by pairwise disjoint member sets `U i ∈ X i`, then
`Ultrafilter.frolikSum X : Ultrafilter α → Ultrafilter β` is a closed embedding. -/
theorem isClosedEmbedding_frolikSum_of_pairwise_disjoint {X : α → Ultrafilter β}
    (hU : ∃ U : α → Set β, Pairwise (Disjoint on U) ∧ ∀ i, U i ∈ X i) :
    Topology.IsClosedEmbedding (frolikSum X) :=
  (continuous_frolikSum X).isClosedEmbedding (injective_frolikSum_of_pairwise_disjoint hU)

/-- For any family `X : α → Ultrafilter β`, the range of `Ultrafilter.frolikSum X` equals the
closure of `Set.range X` in `Ultrafilter β`. -/
theorem range_frolikSum_eq_closure (X : α → Ultrafilter β) :
    Set.range (frolikSum X) = closure (Set.range X) := by
  refine le_antisymm ?_ ?_
  · have hsub : frolikSum X '' closure (Set.range (pure : α → Ultrafilter α)) ⊆
        closure (frolikSum X '' Set.range (pure : α → Ultrafilter α)) :=
      image_closure_subset_closure_image (continuous_frolikSum X)
    rw [denseRange_pure.closure_range, Set.image_univ, ← Set.range_comp] at hsub
    have hcomp : frolikSum X ∘ (pure : α → Ultrafilter α) = X := funext (frolikSum_pure X)
    rwa [hcomp] at hsub
  · have hclosed : IsClosed (Set.range (frolikSum X)) :=
      (isCompact_range (continuous_frolikSum X)).isClosed
    refine hclosed.closure_subset_iff.mpr ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨pure a, frolikSum_pure X a⟩

/-- Given a family `X : α → Ultrafilter β` separated by pairwise disjoint member sets `U i ∈ X i`,
`Ultrafilter.frolikSum X` induces a homeomorphism from `Ultrafilter α` onto
`closure (Set.range X)`. -/
@[expose]
noncomputable def frolikSumHomeomorphClosure {X : α → Ultrafilter β}
    (hU : ∃ U : α → Set β, Pairwise (Disjoint on U) ∧ ∀ i, U i ∈ X i) :
    Ultrafilter α ≃ₜ closure (Set.range X) :=
  let hEmb := isClosedEmbedding_frolikSum_of_pairwise_disjoint hU
  hEmb.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr (range_frolikSum_eq_closure X))

/-- Unfolding the coercion of `Ultrafilter.frolikSumHomeomorphClosure` to `Ultrafilter β`. -/
@[simp]
theorem coe_frolikSumHomeomorphClosure_apply {X : α → Ultrafilter β}
    (hU : ∃ U : α → Set β, Pairwise (Disjoint on U) ∧ ∀ i, U i ∈ X i) (u : Ultrafilter α) :
    (frolikSumHomeomorphClosure hU u : Ultrafilter β) = frolikSum X u :=
  rfl

/-- Evaluating `Ultrafilter.frolikSumHomeomorphClosure` at `pure a` returns `X a` in
`closure (Set.range X)`. -/
@[simp]
theorem frolikSumHomeomorphClosure_pure {X : α → Ultrafilter β}
    (hU : ∃ U : α → Set β, Pairwise (Disjoint on U) ∧ ∀ i, U i ∈ X i) (a : α) :
    frolikSumHomeomorphClosure hU (pure a) = ⟨X a, subset_closure ⟨a, rfl⟩⟩ :=
  Subtype.ext (frolikSum_pure X a)

/-- Injectivity of `Ultrafilter.frolikSum X` for a `κ`-discrete family `X`. -/
theorem IsKappaDiscrete.injective_frolikSum {X : α → Ultrafilter α} (hX : IsKappaDiscrete X) :
    Function.Injective (frolikSum X) := by
  rcases hX with ⟨U, hdisj, -, -, hmem⟩
  exact injective_frolikSum_of_pairwise_disjoint ⟨U, hdisj, hmem⟩

/-- `Ultrafilter.frolikSum X` is a closed embedding for every `κ`-discrete family `X`. -/
theorem IsKappaDiscrete.isClosedEmbedding_frolikSum {X : α → Ultrafilter α}
    (hX : IsKappaDiscrete X) :
    Topology.IsClosedEmbedding (frolikSum X) := by
  rcases hX with ⟨U, hdisj, -, -, hmem⟩
  exact isClosedEmbedding_frolikSum_of_pairwise_disjoint ⟨U, hdisj, hmem⟩

/-- Homeomorphism `Ultrafilter α ≃ₜ closure (Set.range X)` induced by a `κ`-discrete family
`X : α → Ultrafilter α`. -/
@[expose]
noncomputable def IsKappaDiscrete.frolikSumHomeomorphClosure {X : α → Ultrafilter α}
    (hX : IsKappaDiscrete X) :
    Ultrafilter α ≃ₜ closure (Set.range X) :=
  Ultrafilter.frolikSumHomeomorphClosure
    (by rcases hX with ⟨U, hdisj, -, -, hmem⟩; exact ⟨U, hdisj, hmem⟩)

/-- Unfolding the coercion of `IsKappaDiscrete.frolikSumHomeomorphClosure` to `Ultrafilter α`. -/
@[simp]
theorem IsKappaDiscrete.coe_frolikSumHomeomorphClosure_apply {X : α → Ultrafilter α}
    (hX : IsKappaDiscrete X) (u : Ultrafilter α) :
    (hX.frolikSumHomeomorphClosure u : Ultrafilter α) = frolikSum X u :=
  rfl

end ClosureHomeomorphism

end Ultrafilter

end KappaDiscreteAndFrolikSum

section RudinFrolikOrder

namespace Ultrafilter

section OrderDefs

variable {α : Type*}

/-- The Rudin--Frolík preorder `u ≤_RF v` on `Ultrafilter α`: there exists a `κ`-discrete family
`X : α → Ultrafilter α` such that `v = frolikSum X u`. -/
@[expose]
def RudinFrolikLe (u v : Ultrafilter α) : Prop :=
  ∃ X : α → Ultrafilter α, IsKappaDiscrete X ∧ v = frolikSum X u

/-- Definitional equality characterizing `Ultrafilter.RudinFrolikLe`. -/
theorem rudinFrolikLe_def (u v : Ultrafilter α) :
    u.RudinFrolikLe v = (∃ X : α → Ultrafilter α, IsKappaDiscrete X ∧ v = frolikSum X u) :=
  rfl

/-- Logical equivalence unfolding `Ultrafilter.RudinFrolikLe`. -/
@[simp, grind =]
theorem rudinFrolikLe_iff {u v : Ultrafilter α} :
    u.RudinFrolikLe v ↔ ∃ X : α → Ultrafilter α, IsKappaDiscrete X ∧ v = frolikSum X u :=
  Iff.rfl

/-- The strict Rudin--Frolík order `u <_RF v` on `Ultrafilter α`: `u.RudinFrolikLe v` and
`¬ v.RudinFrolikLe u`. -/
@[expose]
def RudinFrolikLt (u v : Ultrafilter α) : Prop :=
  u.RudinFrolikLe v ∧ ¬ v.RudinFrolikLe u

/-- Definitional equality characterizing `Ultrafilter.RudinFrolikLt`. -/
theorem rudinFrolikLt_def (u v : Ultrafilter α) :
    u.RudinFrolikLt v = (u.RudinFrolikLe v ∧ ¬ v.RudinFrolikLe u) :=
  rfl

/-- Logical equivalence unfolding `Ultrafilter.RudinFrolikLt`. -/
@[simp, grind =]
theorem rudinFrolikLt_iff {u v : Ultrafilter α} :
    u.RudinFrolikLt v ↔ u.RudinFrolikLe v ∧ ¬ v.RudinFrolikLe u :=
  Iff.rfl

end OrderDefs

section OrderProperties

variable {α β : Type*}

/-- If `X : α → Ultrafilter β` is separated by pairwise disjoint member sets `U i ∈ X i`, then
there exists a map `π : β → α` pushing `frolikSum X u` forward to `u` and sending each `U i`
constantly to `i`. -/
private lemma exists_proj_of_pairwise_disjoint {X : α → Ultrafilter β}
    {U : α → Set β} (hdisj : Pairwise (Disjoint on U)) (hmem : ∀ i, U i ∈ X i)
    (u : Ultrafilter α) :
    ∃ π : β → α, Ultrafilter.map π (frolikSum X u) = u ∧ ∀ i, ∀ y ∈ U i, π y = i := by
  classical
  obtain ⟨i₀⟩ : Nonempty α := Filter.nonempty_of_neBot (f := (u : Filter α))
  let π : β → α := fun y ↦ if h : ∃ i, y ∈ U i then h.choose else i₀
  have hpi : ∀ i, ∀ y ∈ U i, π y = i := fun i y hy ↦ by
    have hex : ∃ k, y ∈ U k := ⟨i, hy⟩
    have hspec : y ∈ U hex.choose := hex.choose_spec
    have hEq : hex.choose = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) hspec hy
    simp only [π, dite_eq_left hex, hEq]
  have hmap : Ultrafilter.map π (frolikSum X u) = u := by
    ext A
    rw [Ultrafilter.mem_map, mem_frolikSum_iff]
    have hEq : {i : α | π ⁻¹' A ∈ X i} = A := by
      ext i
      simp only [Set.mem_ofPred_eq]
      refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
      · obtain ⟨y, hypre, hyU⟩ := Filter.nonempty_of_mem (Filter.inter_mem hi (hmem i))
        rw [Set.mem_preimage, hpi i y hyU] at hypre
        exact hypre
      · refine Filter.mem_of_superset (hmem i) fun y hy ↦ ?_
        rw [Set.mem_preimage, hpi i y hy]
        exact hi
    rw [hEq]
  exact ⟨π, hmap, hpi⟩

/-- Rudin--Frolík reducibility implies Rudin--Keisler reducibility: `u.RudinFrolikLe v` implies
`u.RudinKeislerLe v`. -/
theorem RudinFrolikLe.rudinKeislerLe {u v : Ultrafilter α} (h : u.RudinFrolikLe v) :
    u.RudinKeislerLe v := by
  rcases h with ⟨X, ⟨U, hdisj, -, -, hmem⟩, rfl⟩
  obtain ⟨π, hmap, -⟩ := exists_proj_of_pairwise_disjoint hdisj hmem u
  exact (rudinKeislerLe_iff).mpr ⟨π, hmap⟩

/-- If `X : α → Ultrafilter β` is separated by pairwise disjoint member sets and every `X i` is
free, then `u` is strictly Rudin--Keisler below `frolikSum X u`. -/
theorem rudinKeislerLt_frolikSum_of_isFree {X : α → Ultrafilter β}
    (hU : ∃ U : α → Set β, Pairwise (Disjoint on U) ∧ ∀ i, U i ∈ X i)
    (hfree : ∀ i, (X i).IsFree) (u : Ultrafilter α) :
    u.RudinKeislerLt (frolikSum X u) := by
  rcases hU with ⟨U, hdisj, hmem⟩
  obtain ⟨π, hmap, hpi⟩ := exists_proj_of_pairwise_disjoint hdisj hmem u
  have hnot : ¬ ((frolikSum X u : Filter β).IsInjMod π) := by
    rw [Filter.isInjMod_iff]
    rintro ⟨S, hS, hinj⟩
    rw [Ultrafilter.mem_coe, mem_frolikSum_iff] at hS
    obtain ⟨i, hiS⟩ := Filter.nonempty_of_mem hS
    have hSU : S ∩ U i ∈ X i := Filter.inter_mem hiS (hmem i)
    obtain ⟨y₀, hy₀⟩ := Filter.nonempty_of_mem hSU
    have hsub : S ∩ U i ⊆ {y₀} := fun y hy ↦ by
      rw [Set.mem_singleton_iff]
      exact hinj hy.1 hy₀.1 ((hpi i y hy.2).trans (hpi i y₀ hy₀.2).symm)
    have hfin : (S ∩ U i).Finite := (Set.finite_singleton y₀).subset hsub
    exact (isFree_iff_notMem_of_finite (X i)).mp (hfree i) (S ∩ U i) hfin hSU
  have hlt := (rudinKeislerLt_map_iff_not_isInjMod π (frolikSum X u)).mpr hnot
  rwa [hmap] at hlt

/-- If `X : α → Ultrafilter α` is `κ`-discrete and every `X i` is free, then `u` is strictly
Rudin--Frolík below `frolikSum X u`. -/
theorem rudinFrolikLt_frolikSum_of_isFree {X : α → Ultrafilter α}
    (hX : IsKappaDiscrete X) (hfree : ∀ i, (X i).IsFree) (u : Ultrafilter α) :
    u.RudinFrolikLt (frolikSum X u) := by
  rcases hX with ⟨U, hdisj, hcov, hcard, hmem⟩
  refine ⟨⟨X, ⟨U, hdisj, hcov, hcard, hmem⟩, rfl⟩, fun hrev ↦ ?_⟩
  have hlt := rudinKeislerLt_frolikSum_of_isFree ⟨U, hdisj, hmem⟩ hfree u
  exact hlt.not_rudinKeislerLe hrev.rudinKeislerLe

private lemma exists_mem_compl_card_eq [Infinite α] (u : Ultrafilter α) :
    ∃ S : Set α, S ∈ u ∧ #S = #α ∧ #(Sᶜ : Set α) = #α := by
  classical
  have hsum : #(α ⊕ α) = #α := Cardinal.add_mk_eq_self
  obtain ⟨eSum⟩ := Cardinal.eq.mp hsum
  let A : Set α := Set.range (eSum ∘ Sum.inl)
  let B : Set α := Set.range (eSum ∘ Sum.inr)
  have hdisjAB : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hEq⟩
    exact Sum.inl_ne_inr (eSum.injective hEq.symm)
  have hunionAB : A ∪ B = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true, A, B, Function.comp_apply]
    cases h : eSum.symm x with
    | inl a => exact Or.inl ⟨a, by rw [← h, eSum.apply_symm_apply]⟩
    | inr b => exact Or.inr ⟨b, by rw [← h, eSum.apply_symm_apply]⟩
  have hAcard : #A = #α := by
    simpa [A] using Cardinal.mk_range_eq_of_injective (eSum.injective.comp Sum.inl_injective)
  have hBcard : #B = #α := by
    simpa [B] using Cardinal.mk_range_eq_of_injective (eSum.injective.comp Sum.inr_injective)
  rcases Ultrafilter.union_mem_iff.mp (hunionAB ▸ Filter.univ_mem : A ∪ B ∈ u) with hAu | hBu
  · have hAc : Aᶜ = B := by
      ext x
      refine ⟨fun hx ↦ ?_, fun hx hxA ↦ Set.disjoint_left.mp hdisjAB hxA hx⟩
      rcases (Set.mem_union x A B).mp (hunionAB ▸ Set.mem_univ x) with hxA | hxB
      · exact (hx hxA).elim
      · exact hxB
    exact ⟨A, hAu, hAcard, hAc ▸ hBcard⟩
  · have hBc : Bᶜ = A := by
      ext x
      refine ⟨fun hx ↦ ?_, fun hx hxB ↦ Set.disjoint_right.mp hdisjAB hxB hx⟩
      rcases (Set.mem_union x A B).mp (hunionAB ▸ Set.mem_univ x) with hxA | hxB
      · exact hxA
      · exact (hx hxB).elim
    exact ⟨B, hBu, hBcard, hBc ▸ hAcard⟩

/-- Reflexivity of the Rudin--Frolík preorder on any infinite type `α`. -/
theorem rudinFrolikLe_refl [Infinite α] (u : Ultrafilter α) :
    u.RudinFrolikLe u := by
  classical
  obtain ⟨S, hSu, -, hSc⟩ := exists_mem_compl_card_eq u
  obtain ⟨W, hW_disj, hW_union, hW_card⟩ := exists_partition_of_card_eq hSc rfl
  have hW_sub : ∀ i, W i ⊆ Sᶜ := fun i x hx ↦ hW_union ▸ Set.mem_iUnion.mpr ⟨i, hx⟩
  let U : α → Set α := fun i ↦ if i ∈ S then insert i (W i) else W i
  have hmem_in : ∀ {x i}, x ∈ U i → x ∈ S → x = i := fun {x i} hxi hxS ↦ by
    dsimp only [U] at hxi
    split_ifs at hxi with hi
    · rcases Set.mem_insert_iff.mp hxi with rfl | hxW
      · rfl
      · exact (hW_sub i hxW hxS).elim
    · exact (hW_sub i hxi hxS).elim
  have hmem_out : ∀ {x i}, x ∈ U i → x ∉ S → x ∈ W i := fun {x i} hxi hxS ↦ by
    dsimp only [U] at hxi
    split_ifs at hxi with hi
    · rcases Set.mem_insert_iff.mp hxi with rfl | hxW
      · exact (hxS hi).elim
      · exact hxW
    · exact hxi
  have hU_disj : Pairwise (Disjoint on U) := fun i₁ i₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    by_cases hxS : x ∈ S
    · exact hne ((hmem_in hx₁ hxS).symm.trans (hmem_in hx₂ hxS))
    · exact Set.disjoint_left.mp (hW_disj hne) (hmem_out hx₁ hxS) (hmem_out hx₂ hxS)
  have hU_cov : (⋃ i, U i) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx : x ∈ S
    · exact ⟨x, by dsimp only [U]; rw [ite_eq_left hx]; exact Set.mem_insert x (W x)⟩
    · rcases Set.mem_iUnion.mp (hW_union ▸ hx : x ∈ ⋃ i, W i) with ⟨i, hiW⟩
      refine ⟨i, ?_⟩
      dsimp only [U]
      split_ifs <;> simp [hiW]
  have hU_card : ∀ i, #(U i : Set α) = #α := fun i ↦ by
    refine le_antisymm (Cardinal.mk_set_le (U i)) ?_
    rw [← hW_card i]
    refine Cardinal.mk_le_mk_of_subset ?_
    dsimp only [U]
    split_ifs <;> [exact Set.subset_insert i (W i); exact Subset.rfl]
  have hW_ne : ∀ i, (W i).Nonempty := fun i ↦ by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h0 : #(W i : Set α) = 0 := by rw [hempty, Cardinal.mk_eq_zero]
    exact (Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_mk α)).ne' (h0 ▸ (hW_card i).symm)
  let X : α → Ultrafilter α := fun i ↦ if i ∈ S then pure i else pure (hW_ne i).choose
  have hX_mem : ∀ i, U i ∈ X i := fun i ↦ by
    dsimp only [U, X]
    split_ifs with hi
    · exact Set.mem_insert i (W i)
    · exact (hW_ne i).choose_spec
  refine ⟨X, ⟨U, hU_disj, hU_cov, hU_card, hX_mem⟩, ?_⟩
  have hcongr : ∀ᶠ i in (u : Filter α), (pure i : Ultrafilter α) = X i := by
    filter_upwards [hSu] with i hi
    dsimp only [X]
    rw [ite_eq_left hi]
  exact (frolikSum_pure_self u).symm.trans (frolikSum_congr hcongr)

/-- Composition of `κ`-discrete families via `Ultrafilter.frolikSum` preserves
`κ`-discreteness. -/
theorem IsKappaDiscrete.frolikSum_comp {X Y : α → Ultrafilter α}
    (hX : IsKappaDiscrete X) (hY : IsKappaDiscrete Y) :
    IsKappaDiscrete (fun i ↦ frolikSum Y (X i)) := by
  rcases hX with ⟨U, hU_disj, hU_cov, hU_card, hU_mem⟩
  rcases hY with ⟨V, hV_disj, hV_cov, hV_card, hV_mem⟩
  let W : α → Set α := fun i ↦ ⋃ j ∈ U i, V j
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · intro i₁ i₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    rcases Set.mem_iUnion₂.mp hx₁ with ⟨j₁, hj₁, hxj₁⟩
    rcases Set.mem_iUnion₂.mp hx₂ with ⟨j₂, hj₂, hxj₂⟩
    have hj_eq : j₁ = j₂ := by
      by_contra hj_ne
      exact Set.disjoint_left.mp (hV_disj hj_ne) hxj₁ hxj₂
    exact Set.disjoint_left.mp (hU_disj hne) hj₁ (hj_eq ▸ hj₂)
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, W]
    rcases Set.mem_iUnion.mp (hV_cov ▸ Set.mem_univ x) with ⟨j, hxj⟩
    rcases Set.mem_iUnion.mp (hU_cov ▸ Set.mem_univ j) with ⟨i, hji⟩
    exact ⟨i, j, hji, hxj⟩
  · intro i
    obtain ⟨j₀, hj₀⟩ := Filter.nonempty_of_mem (hU_mem i)
    refine le_antisymm (Cardinal.mk_set_le (W i)) ?_
    rw [← hV_card j₀]
    exact Cardinal.mk_le_mk_of_subset (Set.subset_biUnion_of_mem hj₀)
  · intro i
    rw [mem_frolikSum_iff]
    refine Filter.mem_of_superset (hU_mem i) fun j hj ↦ ?_
    exact Filter.mem_of_superset (hV_mem j) (Set.subset_biUnion_of_mem hj)

/-- Transitivity of the Rudin--Frolík preorder on `Ultrafilter α`. -/
theorem RudinFrolikLe.trans {u v w : Ultrafilter α}
    (huv : u.RudinFrolikLe v) (hvw : v.RudinFrolikLe w) :
    u.RudinFrolikLe w := by
  rcases huv with ⟨X, hX, rfl⟩
  rcases hvw with ⟨Y, hY, rfl⟩
  exact ⟨fun i ↦ frolikSum Y (X i), hX.frolikSum_comp hY, frolikSum_frolikSum Y X u⟩

/-- Mutual Rudin--Frolík reducibility implies Rudin--Keisler equivalence. -/
theorem RudinFrolikLe.rudinKeislerEquiv {u v : Ultrafilter α}
    (huv : u.RudinFrolikLe v) (hvu : v.RudinFrolikLe u) :
    u.RudinKeislerEquiv v :=
  rudinKeislerLe_and_symm_iff_rudinKeislerEquiv.mp ⟨huv.rudinKeislerLe, hvu.rudinKeislerLe⟩

/-- Strict Rudin--Frolík inequality implies weak Rudin--Frolík reducibility. -/
lemma RudinFrolikLt.rudinFrolikLe {u v : Ultrafilter α} (h : u.RudinFrolikLt v) :
    u.RudinFrolikLe v :=
  h.1

/-- Strict Rudin--Frolík inequality excludes reverse Rudin--Frolík reducibility. -/
lemma RudinFrolikLt.not_rudinFrolikLe {u v : Ultrafilter α} (h : u.RudinFrolikLt v) :
    ¬ v.RudinFrolikLe u :=
  h.2

/-- Irreflexivity of the strict Rudin--Frolík order. -/
theorem rudinFrolikLt_irrefl (u : Ultrafilter α) : ¬ u.RudinFrolikLt u :=
  fun h ↦ h.2 h.1

/-- Asymmetry of the strict Rudin--Frolík order. -/
theorem RudinFrolikLt.asymm {u v : Ultrafilter α} (h : u.RudinFrolikLt v) :
    ¬ v.RudinFrolikLt u :=
  fun h' ↦ h.2 h'.1

/-- Mixed transitivity of `<_RF` and `≤_RF`. -/
theorem RudinFrolikLt.trans_le {u v w : Ultrafilter α}
    (huv : u.RudinFrolikLt v) (hvw : v.RudinFrolikLe w) :
    u.RudinFrolikLt w :=
  ⟨huv.1.trans hvw, fun hwu ↦ huv.2 (hvw.trans hwu)⟩

/-- Mixed transitivity of `≤_RF` and `<_RF`. -/
theorem RudinFrolikLe.trans_lt {u v w : Ultrafilter α}
    (huv : u.RudinFrolikLe v) (hvw : v.RudinFrolikLt w) :
    u.RudinFrolikLt w :=
  ⟨huv.trans hvw.1, fun hwu ↦ hvw.2 (hwu.trans huv)⟩

/-- Transitivity of the strict Rudin--Frolík order. -/
theorem RudinFrolikLt.trans {u v w : Ultrafilter α}
    (huv : u.RudinFrolikLt v) (hvw : v.RudinFrolikLt w) :
    u.RudinFrolikLt w :=
  huv.trans_le hvw.1

/-- On any infinite type `α`, every principal ultrafilter `pure a` is Rudin--Frolík below every
ultrafilter `v : Ultrafilter α`. -/
theorem rudinFrolikLe_pure_of_infinite [Infinite α] (a : α) (v : Ultrafilter α) :
    (pure a : Ultrafilter α).RudinFrolikLe v := by
  classical
  obtain ⟨S, hSv, hS_card, hSc_card⟩ := exists_mem_compl_card_eq v
  have hca : #(({a}ᶜ : Set α) : Type _) = #α :=
    Cardinal.mk_compl_of_infinite {a}
      ((Cardinal.mk_singleton a).trans_lt
        (Cardinal.one_lt_aleph0.trans_le (Cardinal.aleph0_le_mk α)))
  obtain ⟨W, hW_disj, hW_union, hW_card⟩ := exists_partition_of_card_eq hSc_card hca
  have hW_sub : ∀ k : ({a}ᶜ : Set α), W k ⊆ Sᶜ :=
    fun k x hx ↦ hW_union ▸ Set.mem_iUnion.mpr ⟨k, hx⟩
  let U : α → Set α := fun i ↦
    if h : i = a then S else W ⟨i, Set.mem_compl_singleton_iff.mpr h⟩
  have hU_disj : Pairwise (Disjoint on U) := fun i₁ i₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    by_cases h₁ : i₁ = a <;> by_cases h₂ : i₂ = a
    · exact hne (h₁.trans h₂.symm)
    · change x ∈ if h : i₁ = a then S else _ at hx₁
      change x ∈ if h : i₂ = a then S else _ at hx₂
      rw [dite_eq_left h₁] at hx₁
      rw [dite_eq_right h₂] at hx₂
      exact hW_sub _ hx₂ hx₁
    · change x ∈ if h : i₁ = a then S else _ at hx₁
      change x ∈ if h : i₂ = a then S else _ at hx₂
      rw [dite_eq_right h₁] at hx₁
      rw [dite_eq_left h₂] at hx₂
      exact hW_sub _ hx₁ hx₂
    · change x ∈ if h : i₁ = a then S else _ at hx₁
      change x ∈ if h : i₂ = a then S else _ at hx₂
      rw [dite_eq_right h₁] at hx₁
      rw [dite_eq_right h₂] at hx₂
      have hne' : (⟨i₁, Set.mem_compl_singleton_iff.mpr h₁⟩ : ({a}ᶜ : Set α)) ≠
          ⟨i₂, Set.mem_compl_singleton_iff.mpr h₂⟩ := fun h ↦ hne (congrArg Subtype.val h)
      exact Set.disjoint_left.mp (hW_disj hne') hx₁ hx₂
  have hU_cov : (⋃ i, U i) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx : x ∈ S
    · exact ⟨a, by change x ∈ if h : a = a then S else _; rw [dite_eq_left rfl]; exact hx⟩
    · rcases Set.mem_iUnion.mp (hW_union ▸ hx : x ∈ ⋃ k, W k) with ⟨k, hk⟩
      have hk_ne : k.val ≠ a := Set.mem_compl_singleton_iff.mp k.property
      refine ⟨k.val, ?_⟩
      change x ∈ if h : k.val = a then S else W ⟨k.val, Set.mem_compl_singleton_iff.mpr h⟩
      rw [dite_eq_right hk_ne]
      exact hk
  have hU_card : ∀ i, #(U i : Set α) = #α := fun i ↦ by
    by_cases hi : i = a
    · change #(if h : i = a then S else _ : Set α) = #α
      rw [dite_eq_left hi]
      exact hS_card
    · change #(if h : i = a then S else _ : Set α) = #α
      rw [dite_eq_right hi]
      exact hW_card _
  have hW_ne : ∀ k : ({a}ᶜ : Set α), (W k).Nonempty := fun k ↦ by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h0 : #(W k : Set α) = 0 := by rw [hempty, Cardinal.mk_eq_zero]
    exact (Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_mk α)).ne' (h0 ▸ (hW_card k).symm)
  let X : α → Ultrafilter α := fun i ↦
    if h : i = a then v else pure (hW_ne ⟨i, Set.mem_compl_singleton_iff.mpr h⟩).choose
  have hX_mem : ∀ i, U i ∈ X i := fun i ↦ by
    by_cases hi : i = a
    · change (if h : i = a then S else _) ∈ if h : i = a then v else _
      rw [dite_eq_left hi, dite_eq_left hi]
      exact hSv
    · change (if h : i = a then S else _) ∈ if h : i = a then v else _
      rw [dite_eq_right hi, dite_eq_right hi, Ultrafilter.mem_pure]
      exact (hW_ne ⟨i, Set.mem_compl_singleton_iff.mpr hi⟩).choose_spec
  refine ⟨X, ⟨U, hU_disj, hU_cov, hU_card, hX_mem⟩, ?_⟩
  rw [frolikSum_pure]
  change v = if h : a = a then v else _
  rw [dite_eq_left rfl]

/-- On any infinite type `α`, there exists no maximal element in the Rudin--Frolík order: for
every `u : Ultrafilter α`, there exists `v : Ultrafilter α` with `u.RudinFrolikLt v`. -/
theorem exists_rudinFrolikLt [Infinite α] (u : Ultrafilter α) :
    ∃ v : Ultrafilter α, u.RudinFrolikLt v := by
  obtain ⟨X, hX, hXunif⟩ := exists_isKappaDiscrete_isUniform α
  exact ⟨frolikSum X u,
    rudinFrolikLt_frolikSum_of_isFree hX (fun i ↦ (hXunif i).isFree) u⟩

/-- Positive witness on `ℕ`: there exists an ultrafilter strictly Rudin--Frolík above
`Filter.hyperfilter ℕ`. -/
theorem exists_rudinFrolikLt_hyperfilter_nat :
    ∃ v : Ultrafilter ℕ, (Filter.hyperfilter ℕ).RudinFrolikLt v :=
  exists_rudinFrolikLt (Filter.hyperfilter ℕ)

/-- Positive witness on `ℕ`: `pure 0` is strictly Rudin--Frolík below `Filter.hyperfilter ℕ`. -/
theorem rudinFrolikLt_pure_hyperfilter_nat :
    (pure 0 : Ultrafilter ℕ).RudinFrolikLt (Filter.hyperfilter ℕ) :=
  ⟨rudinFrolikLe_pure_of_infinite 0 (Filter.hyperfilter ℕ),
    fun h ↦ not_rudinKeislerLe_hyperfilter_pure_nat h.rudinKeislerLe⟩

/-- Negative witness on `ℕ`: `pure 0` is not strictly Rudin--Frolík below `pure 1`. -/
theorem not_rudinFrolikLt_pure_zero_one :
    ¬ (pure 0 : Ultrafilter ℕ).RudinFrolikLt (pure 1 : Ultrafilter ℕ) :=
  fun h ↦ h.2 (rudinFrolikLe_pure_of_infinite 1 (pure 0))

/-- Sharpness witness for `[Infinite α]` in `rudinFrolikLe_refl`: on `Fin 2`, `pure 0` is not
Rudin--Frolík below itself because `Fin 2` admits no `κ`-discrete family. -/
theorem not_rudinFrolikLe_refl_fin_two :
    ¬ (pure 0 : Ultrafilter (Fin 2)).RudinFrolikLe (pure 0 : Ultrafilter (Fin 2)) := by
  rintro ⟨X, ⟨U, hdisj, -, hcard, -⟩, -⟩
  have h01 : Disjoint (U 0) (U 1) := hdisj (by decide)
  have hle : #(U 0 ∪ U 1 : Set (Fin 2)) ≤ #(Fin 2) := Cardinal.mk_set_le _
  rw [Cardinal.mk_union_of_disjoint h01, hcard 0, hcard 1, Cardinal.mk_fintype,
    Fintype.card_fin] at hle
  norm_num at hle

end OrderProperties

end Ultrafilter

end RudinFrolikOrder

section StoneCechCorrespondence

namespace StoneCech

section DiscreteHomeomorph

variable {α : Type*} [TopologicalSpace α] [DiscreteTopology α]

/-- Canonical homeomorphism `Ultrafilter α ≃ₜ StoneCech α` for a discrete topological space `α`.
-/
@[expose]
noncomputable def ultrafilterHomeomorph : Ultrafilter α ≃ₜ StoneCech α where
  toFun := Ultrafilter.extend stoneCechUnit
  invFun := stoneCechExtend (continuous_of_discreteTopology (f := (pure : α → Ultrafilter α)))
  left_inv u := by
    have hcomp :
        (stoneCechExtend (continuous_of_discreteTopology (f := (pure : α → Ultrafilter α))) ∘
          Ultrafilter.extend (stoneCechUnit : α → StoneCech α)) = id := by
      refine Continuous.ext_on denseRange_pure
        ((continuous_stoneCechExtend _).comp (continuous_ultrafilter_extend _)) continuous_id ?_
      rintro _ ⟨a, rfl⟩
      simp
    exact congrFun hcomp u
  right_inv x := by
    have hcomp :
        (Ultrafilter.extend (stoneCechUnit : α → StoneCech α) ∘
          stoneCechExtend (continuous_of_discreteTopology (f := (pure : α → Ultrafilter α)))) =
          id := by
      refine stoneCech_hom_ext
        ((continuous_ultrafilter_extend _).comp
          (continuous_stoneCechExtend
            (continuous_of_discreteTopology (f := (pure : α → Ultrafilter α)))))
        continuous_id ?_
      ext a
      simp
    exact congrFun hcomp x
  continuous_toFun := continuous_ultrafilter_extend stoneCechUnit
  continuous_invFun := continuous_stoneCechExtend _

/-- Definitional unfolding of `StoneCech.ultrafilterHomeomorph` as
`Ultrafilter.extend stoneCechUnit`. -/
theorem ultrafilterHomeomorph_def :
    ⇑(ultrafilterHomeomorph (α := α)) = Ultrafilter.extend stoneCechUnit :=
  rfl

/-- `StoneCech.ultrafilterHomeomorph` sends `pure a` to `stoneCechUnit a`. -/
@[simp]
theorem ultrafilterHomeomorph_pure (a : α) :
    ultrafilterHomeomorph (pure a) = stoneCechUnit a :=
  ultrafilter_extend_pure stoneCechUnit a

/-- The inverse of `StoneCech.ultrafilterHomeomorph` sends `stoneCechUnit a` to `pure a`. -/
@[simp]
theorem ultrafilterHomeomorph_symm_stoneCechUnit (a : α) :
    (ultrafilterHomeomorph (α := α)).symm (stoneCechUnit a) = pure a :=
  stoneCechExtend_stoneCechUnit (continuous_of_discreteTopology (f := (pure : α → Ultrafilter α)))
    a

end DiscreteHomeomorph

section ClosureBridge

private lemma closure_pure_image_eq {α : Type*} (s : Set α) :
    closure (pure '' s : Set (Ultrafilter α)) = {u : Ultrafilter α | s ∈ u} := by
  refine le_antisymm ?_ ?_
  · refine (ultrafilter_isClosed_basic s).closure_subset_iff.mpr ?_
    rintro _ ⟨a, ha, rfl⟩
    exact ha
  · intro u hu
    rw [mem_closure_iff]
    intro o ho huo
    rcases (TopologicalSpace.IsTopologicalBasis.mem_nhds_iff ultrafilterBasis_is_basis).mp
        (ho.mem_nhds huo) with ⟨_, ⟨t, rfl⟩, hut, hto⟩
    obtain ⟨a, has, hat⟩ := Filter.nonempty_of_mem (Filter.inter_mem hu hut)
    exact ⟨pure a, hto hat, a, has, rfl⟩

variable {α : Type*} [TopologicalSpace α] [DiscreteTopology α]

/-- An ultrafilter `u` contains `s : Set α` if and only if `ultrafilterHomeomorph u` lies in the
closure of `stoneCechUnit '' s` in `StoneCech α`. -/
theorem ultrafilterHomeomorph_mem_closure_image_iff (u : Ultrafilter α) (s : Set α) :
    ultrafilterHomeomorph u ∈ closure (stoneCechUnit '' s) ↔ s ∈ u := by
  have himg : stoneCechUnit '' s = ultrafilterHomeomorph '' (pure '' s) := by
    rw [Set.image_image]
    ext x
    simp
  rw [himg, ← ultrafilterHomeomorph.image_closure, Set.mem_image]
  refine ⟨fun ⟨v, hvcl, hvEq⟩ ↦ ?_, fun hu ↦ ?_⟩
  · have hvu : v = u := ultrafilterHomeomorph.injective hvEq
    rw [← hvu]
    simpa [closure_pure_image_eq s] using hvcl
  · refine ⟨u, ?_, rfl⟩
    rw [closure_pure_image_eq s]
    exact hu

/-- A point `x : StoneCech α` lies in the closure of `stoneCechUnit '' s` if and only if
`s ∈ ultrafilterHomeomorph.symm x`. -/
theorem mem_closure_stoneCechUnit_image_iff (x : StoneCech α) (s : Set α) :
    x ∈ closure (stoneCechUnit '' s) ↔ s ∈ ultrafilterHomeomorph.symm x := by
  simpa using ultrafilterHomeomorph_mem_closure_image_iff (ultrafilterHomeomorph.symm x) s

end ClosureBridge

section StoneCechKappaDiscrete

variable {α : Type*} [TopologicalSpace α]

/-- A family `X : α → StoneCech α` in the Stone--Čech compactification of `α` is *`κ`-discrete*
if there exists a partition `U : α → Set α` of `α` into pairwise disjoint sets of cardinality `#α`
such that `X i ∈ closure (stoneCechUnit '' U i)` for every `i : α`. -/
@[expose]
def IsKappaDiscrete (X : α → StoneCech α) : Prop :=
  ∃ U : α → Set α,
    Pairwise (Disjoint on U) ∧ (⋃ i, U i) = Set.univ ∧ (∀ i, #(U i : Set α) = #α) ∧
      ∀ i, X i ∈ closure (stoneCechUnit '' U i)

/-- Definitional equality characterizing `StoneCech.IsKappaDiscrete`. -/
theorem isKappaDiscrete_def (X : α → StoneCech α) :
    IsKappaDiscrete X =
      (∃ U : α → Set α,
        Pairwise (Disjoint on U) ∧ (⋃ i, U i) = Set.univ ∧ (∀ i, #(U i : Set α) = #α) ∧
          ∀ i, X i ∈ closure (stoneCechUnit '' U i)) :=
  rfl

/-- Logical equivalence unfolding `StoneCech.IsKappaDiscrete`. -/
@[simp, grind =]
theorem isKappaDiscrete_iff {X : α → StoneCech α} :
    IsKappaDiscrete X ↔
      ∃ U : α → Set α,
        Pairwise (Disjoint on U) ∧ (⋃ i, U i) = Set.univ ∧ (∀ i, #(U i : Set α) = #α) ∧
          ∀ i, X i ∈ closure (stoneCechUnit '' U i) :=
  Iff.rfl

end StoneCechKappaDiscrete

section StoneCechRudinFrolik

variable {α : Type*} [TopologicalSpace α] [DiscreteTopology α]

/-- The Frolík sum `StoneCech.frolikSum X u` on `StoneCech α` for a discrete space `α`, defined
via the Stone--Čech universal extension `stoneCechExtend`. -/
@[expose]
noncomputable def frolikSum (X : α → StoneCech α) (u : StoneCech α) : StoneCech α :=
  stoneCechExtend (continuous_of_discreteTopology (f := X)) u

/-- Definitional equality characterizing `StoneCech.frolikSum`. -/
theorem frolikSum_def (X : α → StoneCech α) (u : StoneCech α) :
    frolikSum X u = stoneCechExtend (continuous_of_discreteTopology (f := X)) u :=
  rfl

/-- Evaluating `StoneCech.frolikSum X` at `stoneCechUnit a` returns `X a`. -/
@[simp]
theorem frolikSum_stoneCechUnit (X : α → StoneCech α) (a : α) :
    frolikSum X (stoneCechUnit a) = X a :=
  stoneCechExtend_stoneCechUnit _ a

/-- Continuity of `StoneCech.frolikSum X : StoneCech α → StoneCech α`. -/
@[continuity, fun_prop]
theorem continuous_frolikSum (X : α → StoneCech α) :
    Continuous (frolikSum X) :=
  continuous_stoneCechExtend _

/-- The Rudin--Frolík preorder on `StoneCech α` for a discrete space `α`. -/
@[expose]
def RudinFrolikLe (u v : StoneCech α) : Prop :=
  ∃ X : α → StoneCech α, IsKappaDiscrete X ∧ v = frolikSum X u

/-- Definitional equality characterizing `StoneCech.RudinFrolikLe`. -/
theorem rudinFrolikLe_def (u v : StoneCech α) :
    u.RudinFrolikLe v = (∃ X : α → StoneCech α, IsKappaDiscrete X ∧ v = frolikSum X u) :=
  rfl

/-- Logical equivalence unfolding `StoneCech.RudinFrolikLe`. -/
@[simp, grind =]
theorem rudinFrolikLe_iff {u v : StoneCech α} :
    u.RudinFrolikLe v ↔ ∃ X : α → StoneCech α, IsKappaDiscrete X ∧ v = frolikSum X u :=
  Iff.rfl

/-- The strict Rudin--Frolík order on `StoneCech α` for a discrete space `α`. -/
@[expose]
def RudinFrolikLt (u v : StoneCech α) : Prop :=
  u.RudinFrolikLe v ∧ ¬ v.RudinFrolikLe u

/-- Definitional equality characterizing `StoneCech.RudinFrolikLt`. -/
theorem rudinFrolikLt_def (u v : StoneCech α) :
    u.RudinFrolikLt v = (u.RudinFrolikLe v ∧ ¬ v.RudinFrolikLe u) :=
  rfl

/-- Logical equivalence unfolding `StoneCech.RudinFrolikLt`. -/
@[simp, grind =]
theorem rudinFrolikLt_iff {u v : StoneCech α} :
    u.RudinFrolikLt v ↔ u.RudinFrolikLe v ∧ ¬ v.RudinFrolikLe u :=
  Iff.rfl

/-- A family `X : α → Ultrafilter α` is `κ`-discrete if and only if its image
`ultrafilterHomeomorph ∘ X` in `StoneCech α` is `κ`-discrete. -/
theorem isKappaDiscrete_map_iff (X : α → Ultrafilter α) :
    IsKappaDiscrete (ultrafilterHomeomorph ∘ X) ↔ Ultrafilter.IsKappaDiscrete X := by
  simp only [isKappaDiscrete_iff, Function.comp_apply,
    ultrafilterHomeomorph_mem_closure_image_iff]
  rfl

/-- A family `X : α → StoneCech α` is `κ`-discrete in `StoneCech α` if and only if
`ultrafilterHomeomorph.symm ∘ X` is `κ`-discrete in `Ultrafilter α`. -/
theorem isKappaDiscrete_symm_comp_iff (X : α → StoneCech α) :
    Ultrafilter.IsKappaDiscrete (ultrafilterHomeomorph.symm ∘ X) ↔ IsKappaDiscrete X := by
  have hcomp : ultrafilterHomeomorph ∘ (ultrafilterHomeomorph.symm ∘ X) = X := by
    ext i
    simp
  rw [← isKappaDiscrete_map_iff (ultrafilterHomeomorph.symm ∘ X), hcomp]

/-- `StoneCech.ultrafilterHomeomorph` intertwines `Ultrafilter.frolikSum` and
`StoneCech.frolikSum`. -/
theorem frolikSum_ultrafilterHomeomorph (X : α → Ultrafilter α) (u : Ultrafilter α) :
    frolikSum (ultrafilterHomeomorph ∘ X) (ultrafilterHomeomorph u) =
      ultrafilterHomeomorph (Ultrafilter.frolikSum X u) := by
  have hfun :
      (fun v : Ultrafilter α ↦ frolikSum (ultrafilterHomeomorph ∘ X) (ultrafilterHomeomorph v)) =
        (fun v : Ultrafilter α ↦ ultrafilterHomeomorph (Ultrafilter.frolikSum X v)) := by
    refine Continuous.ext_on denseRange_pure
      ((continuous_frolikSum _).comp ultrafilterHomeomorph.continuous)
      (ultrafilterHomeomorph.continuous.comp (Ultrafilter.continuous_frolikSum X)) ?_
    rintro _ ⟨a, rfl⟩
    simp
  exact congrFun hfun u

/-- `StoneCech.ultrafilterHomeomorph.symm` intertwines `StoneCech.frolikSum` and
`Ultrafilter.frolikSum`. -/
theorem ultrafilterHomeomorph_symm_frolikSum (X : α → StoneCech α) (u : StoneCech α) :
    ultrafilterHomeomorph.symm (frolikSum X u) =
      Ultrafilter.frolikSum (ultrafilterHomeomorph.symm ∘ X) (ultrafilterHomeomorph.symm u) := by
  apply ultrafilterHomeomorph.injective
  have hcomp : ultrafilterHomeomorph ∘ (ultrafilterHomeomorph.symm ∘ X) = X := by
    ext i
    simp
  rw [ultrafilterHomeomorph.apply_symm_apply, ← frolikSum_ultrafilterHomeomorph,
    ultrafilterHomeomorph.apply_symm_apply, hcomp]

/-- `StoneCech.ultrafilterHomeomorph` is an order isomorphism for the Rudin--Frolík preorder. -/
theorem rudinFrolikLe_ultrafilterHomeomorph_iff (u v : Ultrafilter α) :
    (ultrafilterHomeomorph u).RudinFrolikLe (ultrafilterHomeomorph v) ↔ u.RudinFrolikLe v := by
  refine ⟨?_, ?_⟩
  · rintro ⟨Y, hY, hEq⟩
    refine ⟨ultrafilterHomeomorph.symm ∘ Y, (isKappaDiscrete_symm_comp_iff Y).mpr hY, ?_⟩
    have hEq' := congrArg ultrafilterHomeomorph.symm hEq
    simpa [ultrafilterHomeomorph_symm_frolikSum] using hEq'
  · rintro ⟨X, hX, rfl⟩
    exact ⟨ultrafilterHomeomorph ∘ X, (isKappaDiscrete_map_iff X).mpr hX,
      (frolikSum_ultrafilterHomeomorph X u).symm⟩

/-- `StoneCech.ultrafilterHomeomorph` is an order isomorphism for the strict Rudin--Frolík order.
-/
theorem rudinFrolikLt_ultrafilterHomeomorph_iff (u v : Ultrafilter α) :
    (ultrafilterHomeomorph u).RudinFrolikLt (ultrafilterHomeomorph v) ↔ u.RudinFrolikLt v := by
  simp only [rudinFrolikLt_iff, Ultrafilter.rudinFrolikLt_iff,
    rudinFrolikLe_ultrafilterHomeomorph_iff]

/-- For every `κ`-discrete family `X : α → StoneCech α`, `StoneCech.frolikSum X` is a closed
embedding of `StoneCech α` into itself. -/
theorem isClosedEmbedding_frolikSum_of_isKappaDiscrete {X : α → StoneCech α}
    (hX : IsKappaDiscrete X) :
    Topology.IsClosedEmbedding (frolikSum X) := by
  have hX₀ : Ultrafilter.IsKappaDiscrete (ultrafilterHomeomorph.symm ∘ X) :=
    (isKappaDiscrete_symm_comp_iff X).mpr hX
  have hfun : frolikSum X =
      ultrafilterHomeomorph ∘ Ultrafilter.frolikSum (ultrafilterHomeomorph.symm ∘ X) ∘
        ultrafilterHomeomorph.symm := by
    ext u
    simp [← ultrafilterHomeomorph_symm_frolikSum]
  rw [hfun]
  exact ultrafilterHomeomorph.isClosedEmbedding.comp
    ((Ultrafilter.IsKappaDiscrete.isClosedEmbedding_frolikSum hX₀).comp
      ultrafilterHomeomorph.symm.isClosedEmbedding)

/-- For any `X : α → StoneCech α`, the range of `StoneCech.frolikSum X` equals
`closure (Set.range X)`. -/
theorem range_frolikSum_eq_closure (X : α → StoneCech α) :
    Set.range (frolikSum X) = closure (Set.range X) := by
  refine le_antisymm ?_ ?_
  · have hsub : frolikSum X '' closure (Set.range (stoneCechUnit : α → StoneCech α)) ⊆
        closure (frolikSum X '' Set.range (stoneCechUnit : α → StoneCech α)) :=
      image_closure_subset_closure_image (continuous_frolikSum X)
    rw [denseRange_stoneCechUnit.closure_range, Set.image_univ, ← Set.range_comp] at hsub
    have hcomp : frolikSum X ∘ (stoneCechUnit : α → StoneCech α) = X :=
      funext (frolikSum_stoneCechUnit X)
    rwa [hcomp] at hsub
  · have hclosed : IsClosed (Set.range (frolikSum X)) :=
      (isCompact_range (continuous_frolikSum X)).isClosed
    refine hclosed.closure_subset_iff.mpr ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨stoneCechUnit a, frolikSum_stoneCechUnit X a⟩

/-- Reflexivity of `StoneCech.RudinFrolikLe` on an infinite discrete space `α`. -/
theorem rudinFrolikLe_refl [Infinite α] (u : StoneCech α) :
    u.RudinFrolikLe u := by
  have h := Ultrafilter.rudinFrolikLe_refl (ultrafilterHomeomorph.symm u)
  rw [← rudinFrolikLe_ultrafilterHomeomorph_iff, ultrafilterHomeomorph.apply_symm_apply] at h
  exact h

/-- Transitivity of `StoneCech.RudinFrolikLe`. -/
theorem RudinFrolikLe.trans {u v w : StoneCech α}
    (huv : u.RudinFrolikLe v) (hvw : v.RudinFrolikLe w) :
    u.RudinFrolikLe w := by
  have huv' : (ultrafilterHomeomorph.symm u).RudinFrolikLe (ultrafilterHomeomorph.symm v) :=
    (rudinFrolikLe_ultrafilterHomeomorph_iff _ _).mp (by simpa using huv)
  have hvw' : (ultrafilterHomeomorph.symm v).RudinFrolikLe (ultrafilterHomeomorph.symm w) :=
    (rudinFrolikLe_ultrafilterHomeomorph_iff _ _).mp (by simpa using hvw)
  have huw := huv'.trans hvw'
  rw [← rudinFrolikLe_ultrafilterHomeomorph_iff, ultrafilterHomeomorph.apply_symm_apply,
    ultrafilterHomeomorph.apply_symm_apply] at huw
  exact huw

/-- Every `κ`-discrete family `X : α → StoneCech α` in the Stone--Čech compactification of a
discrete space `α` is injective. -/
theorem IsKappaDiscrete.injective {X : α → StoneCech α} (hX : IsKappaDiscrete X) :
    Function.Injective X := by
  have hX₀ : Ultrafilter.IsKappaDiscrete (ultrafilterHomeomorph.symm ∘ X) :=
    (isKappaDiscrete_symm_comp_iff X).mpr hX
  intro i j hEq
  exact hX₀.injective (congrArg ultrafilterHomeomorph.symm hEq)

/-- Irreflexivity of `StoneCech.RudinFrolikLt`. -/
theorem rudinFrolikLt_irrefl (u : StoneCech α) : ¬ u.RudinFrolikLt u :=
  fun h ↦ h.2 h.1

/-- Asymmetry of `StoneCech.RudinFrolikLt`. -/
theorem RudinFrolikLt.asymm {u v : StoneCech α} (h : u.RudinFrolikLt v) :
    ¬ v.RudinFrolikLt u :=
  fun h' ↦ h.2 h'.1

/-- Positive witness in `StoneCech ℕ`: there exists a point strictly Rudin--Frolík above
`ultrafilterHomeomorph (Filter.hyperfilter ℕ)`. -/
theorem exists_rudinFrolikLt_nat :
    ∃ v : StoneCech ℕ, (ultrafilterHomeomorph (Filter.hyperfilter ℕ)).RudinFrolikLt v := by
  obtain ⟨v, hv⟩ := Ultrafilter.exists_rudinFrolikLt_hyperfilter_nat
  exact ⟨ultrafilterHomeomorph v, (rudinFrolikLt_ultrafilterHomeomorph_iff _ _).mpr hv⟩

/-- Negative witness in `StoneCech ℕ`: `stoneCechUnit 0` is not strictly Rudin--Frolík below
`stoneCechUnit 1`. -/
theorem not_rudinFrolikLt_stoneCechUnit_zero_one :
    ¬ (stoneCechUnit (0 : ℕ)).RudinFrolikLt (stoneCechUnit (1 : ℕ)) := by
  rw [← ultrafilterHomeomorph_pure (0 : ℕ), ← ultrafilterHomeomorph_pure (1 : ℕ),
    rudinFrolikLt_ultrafilterHomeomorph_iff]
  exact Ultrafilter.not_rudinFrolikLt_pure_zero_one

end StoneCechRudinFrolik

end StoneCech

end StoneCechCorrespondence
