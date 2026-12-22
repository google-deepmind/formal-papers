module

public import PaperLib.Order.Filter.FubiniSum
public import PaperLib.Order.Filter.GoodUltrafilter.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Goodness of Fubini Products of Ultrafilters

This module establishes Keisler's product theorem for good ultrafilters: if `U : Ultrafilter α` is
sequentially countably incomplete and good for the cofinite semilattice on `γ` (or `κ`-good), and
`V : Ultrafilter β` is any ultrafilter, then the Fubini tensor product `U.fubiniProd V` on `α × β`
is also sequentially countably incomplete and good for the cofinite semilattice on `γ` (respectively
`κ`-good).

## Main declarations

- `PaperLib.Ultrafilter.isSeqCountablyIncomplete_fubiniProd_left` : `U.fubiniProd V` is
  sequentially countably incomplete whenever `U` is.
- `PaperLib.Ultrafilter.isSeqCountablyIncomplete_fubiniProd_right` : `U.fubiniProd V` is
  sequentially countably incomplete whenever `V` is.
- `PaperLib.Ultrafilter.isGood_fubiniProd_of_isSeqCountablyIncomplete` : Keisler's theorem for
  semilattice goodness of `U.fubiniProd V` over
  `PaperLib.Filter.toSublattice (Filter.cofinite : Filter γ)`.
- `PaperLib.Ultrafilter.isKappaGood_fubiniProd_of_isSeqCountablyIncomplete` : Keisler's theorem for
  `κ`-goodness of `U.fubiniProd V`.

## References

* H. J. Keisler, *Ideals with prescribed degrees of goodness*, Annals of Mathematics **81**
  (1965), 112–116, DOI: 10.2307/1970386.
* W. W. Comfort and S. Negrepontis, *The Theory of Ultrafilters*, Grundlehren der mathematischen
  Wissenschaften **211**, Springer-Verlag, Berlin, 1974, DOI: 10.1007/978-3-642-65780-1.
* Karel Hrbacek, Mikhail G. Katz, *Constructing nonstandard hulls and Loeb measures in internal
  set theories*, arXiv:2301.00367 (2023) (source licensed under CC BY 4.0).
-/

public section

universe u v w

open Filter Set

namespace PaperLib.Ultrafilter

section CountablyIncomplete

variable {α : Type u} {β : Type v}

/-- If `U : Ultrafilter α` is sequentially countably incomplete, then so is the Fubini product
`U.fubiniProd V` for any ultrafilter `V : Ultrafilter β`. -/
theorem isSeqCountablyIncomplete_fubiniProd_left {U : Ultrafilter α}
    (hU : PaperLib.Filter.IsSeqCountablyIncomplete (U : Filter α)) (V : Ultrafilter β) :
    PaperLib.Filter.IsSeqCountablyIncomplete
      ((U.fubiniProd V : Ultrafilter (α × β)) : Filter (α × β)) := by
  obtain ⟨K, hK_mem, hK_inter⟩ := hU
  refine ⟨fun n ↦ K n ×ˢ Set.univ, fun n ↦ ?_, ?_⟩
  · exact _root_.Ultrafilter.mem_coe.mpr
      (_root_.Ultrafilter.prod_mem_fubiniProd_iff.mpr
        ⟨_root_.Ultrafilter.mem_coe.mp (hK_mem n), Filter.univ_mem⟩)
  · ext ⟨a, b⟩
    simp only [Set.mem_iInter, Set.mem_prod, Set.mem_univ, and_true, Set.mem_empty_iff_false,
      iff_false]
    intro ha
    have : a ∈ ⋂ n, K n := Set.mem_iInter.mpr ha
    rw [hK_inter] at this
    exact this

/-- If `V : Ultrafilter β` is sequentially countably incomplete, then so is the Fubini product
`U.fubiniProd V` for any ultrafilter `U : Ultrafilter α`. -/
theorem isSeqCountablyIncomplete_fubiniProd_right (U : Ultrafilter α) {V : Ultrafilter β}
    (hV : PaperLib.Filter.IsSeqCountablyIncomplete (V : Filter β)) :
    PaperLib.Filter.IsSeqCountablyIncomplete
      ((U.fubiniProd V : Ultrafilter (α × β)) : Filter (α × β)) := by
  obtain ⟨K, hK_mem, hK_inter⟩ := hV
  refine ⟨fun n ↦ Set.univ ×ˢ K n, fun n ↦ ?_, ?_⟩
  · exact _root_.Ultrafilter.mem_coe.mpr
      (_root_.Ultrafilter.prod_mem_fubiniProd_iff.mpr
        ⟨Filter.univ_mem, _root_.Ultrafilter.mem_coe.mp (hK_mem n)⟩)
  · ext ⟨a, b⟩
    simp only [Set.mem_iInter, Set.mem_prod, Set.mem_univ, true_and, Set.mem_empty_iff_false,
      iff_false]
    intro hb
    have : b ∈ ⋂ n, K n := Set.mem_iInter.mpr hb
    rw [hK_inter] at this
    exact this

end CountablyIncomplete

section KeislerGood

variable {α : Type u} {β : Type v} {γ : Type w}

private lemma powcofEquivFinset_symm_union [DecidableEq γ] (s t : Finset γ) :
    (PaperLib.Filter.powcofEquivFinset γ).symm (s ∪ t) =
      (PaperLib.Filter.powcofEquivFinset γ).symm s ⊓
        (PaperLib.Filter.powcofEquivFinset γ).symm t := by
  apply Subtype.ext
  change ((s ∪ t : Finset γ) : Set γ)ᶜ = ((s : Set γ)ᶜ) ∩ ((t : Set γ)ᶜ)
  rw [Finset.coe_union, Set.compl_union]

private lemma powcofEquivFinset_symm_anti {s t : Finset γ} (hst : s ⊆ t) :
    (PaperLib.Filter.powcofEquivFinset γ).symm t ≤
      (PaperLib.Filter.powcofEquivFinset γ).symm s := by
  rw [PaperLib.Filter.toSublattice_le_iff]
  change ((t : Set γ)ᶜ) ⊆ (s : Set γ)ᶜ
  exact Set.compl_subset_compl.mpr (Finset.coe_subset.mpr hst)

private lemma powcofEquivFinset_anti
    {x y : PaperLib.Filter.toSublattice (Filter.cofinite : Filter γ)} (hxy : x ≤ y) :
    PaperLib.Filter.powcofEquivFinset γ y ⊆ PaperLib.Filter.powcofEquivFinset γ x := by
  intro c hc
  rw [PaperLib.Filter.powcofEquivFinset_apply, Set.Finite.mem_toFinset,
    Set.mem_compl_iff] at hc ⊢
  exact fun hcx ↦ hc ((PaperLib.Filter.toSublattice_le_iff.mp hxy) hcx)

private lemma mem_infHom_of_forall_singleton {U : Ultrafilter α}
    (gU : InfHom (PaperLib.Filter.toSublattice (Filter.cofinite : Filter γ))
      (PaperLib.Filter.toSublattice (U : Filter α)))
    {a : α} {t : Finset γ} (ht : t.Nonempty)
    (hmem : ∀ c ∈ t, a ∈ (gU ((PaperLib.Filter.powcofEquivFinset γ).symm {c}) : Set α)) :
    a ∈ (gU ((PaperLib.Filter.powcofEquivFinset γ).symm t) : Set α) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty ht).elim
  | @insert c s hcs ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact hmem c (Finset.mem_singleton_self c)
    · have h1 : a ∈ (gU ((PaperLib.Filter.powcofEquivFinset γ).symm {c}) : Set α) :=
        hmem c (Finset.mem_insert_self c s)
      have h2 : a ∈ (gU ((PaperLib.Filter.powcofEquivFinset γ).symm s) : Set α) :=
        ih hs fun d hd ↦ hmem d (Finset.mem_insert_of_mem hd)
      have h_eq : insert c s = ({c} : Finset γ) ∪ s := by ext x; simp
      have hinf : gU ((PaperLib.Filter.powcofEquivFinset γ).symm {c} ⊓
          (PaperLib.Filter.powcofEquivFinset γ).symm s) =
          gU ((PaperLib.Filter.powcofEquivFinset γ).symm {c}) ⊓
            gU ((PaperLib.Filter.powcofEquivFinset γ).symm s) :=
        gU.map_inf' _ _
      rw [h_eq, powcofEquivFinset_symm_union, hinf, PaperLib.Filter.toSublattice_inf_coe]
      exact ⟨h1, h2⟩

/-- **Keisler's Product Theorem (Semilattice Form)**: If `U : Ultrafilter α` is sequentially
countably incomplete and good for the cofinite sublattice on `γ`, and `V : Ultrafilter β` is any
ultrafilter, then `U.fubiniProd V` is good for the cofinite sublattice on `γ`. -/
theorem isGood_fubiniProd_of_isSeqCountablyIncomplete {U : Ultrafilter α}
    (hU_inc : PaperLib.Filter.IsSeqCountablyIncomplete (U : Filter α))
    (hU_good : PaperLib.Filter.IsGood (U : Filter α)
      (PaperLib.Filter.toSublattice (Filter.cofinite : Filter γ)))
    (V : Ultrafilter β) :
    PaperLib.Filter.IsGood ((U.fubiniProd V : Ultrafilter (α × β)) : Filter (α × β))
      (PaperLib.Filter.toSublattice (Filter.cofinite : Filter γ)) := by
  classical
  obtain ⟨K, hK_anti, hK_mem, hK_inter⟩ := hU_inc.exists_antitone
  intro f
  let f' : Finset γ → Set (α × β) := fun s ↦
    (f ((PaperLib.Filter.powcofEquivFinset γ).symm s) : Set (α × β)) ∩ (K s.card ×ˢ Set.univ)
  have hf'_mem : ∀ s : Finset γ, f' s ∈ U.fubiniProd V := by
    intro s
    have h1 :
        (f ((PaperLib.Filter.powcofEquivFinset γ).symm s) : Set (α × β)) ∈ U.fubiniProd V := by
      exact _root_.Ultrafilter.mem_coe.mp
        (PaperLib.Filter.mem_toSublattice.mp
          (f ((PaperLib.Filter.powcofEquivFinset γ).symm s)).property)
    have h2 : K s.card ×ˢ Set.univ ∈ U.fubiniProd V :=
      _root_.Ultrafilter.prod_mem_fubiniProd_iff.mpr
        ⟨_root_.Ultrafilter.mem_coe.mp (hK_mem s.card), Filter.univ_mem⟩
    exact (U.fubiniProd V).inter_sets h1 h2
  have hf'_anti : ∀ ⦃s t : Finset γ⦄, s ⊆ t → f' t ⊆ f' s := by
    intro s t hst p hp
    refine ⟨?_, ?_, trivial⟩
    · exact (PaperLib.Filter.toSublattice_le_iff.mp
        (f.monotone (powcofEquivFinset_symm_anti hst))) hp.1
    · exact hK_anti (Finset.card_le_card hst) hp.2.1
  let fU : PaperLib.Filter.toSublattice (Filter.cofinite : Filter γ) →o
      PaperLib.Filter.toSublattice (U : Filter α) :=
    ⟨fun x ↦ ⟨{a : α | {b : β | (a, b) ∈ f' (PaperLib.Filter.powcofEquivFinset γ x)} ∈ V},
        PaperLib.Filter.mem_toSublattice.mpr (_root_.Ultrafilter.mem_coe.mpr
          (_root_.Ultrafilter.mem_fubiniProd_iff.mp
            (hf'_mem (PaperLib.Filter.powcofEquivFinset γ x))))⟩,
      fun x y hxy a ha ↦ V.sets_of_superset ha fun b hb ↦
        hf'_anti (powcofEquivFinset_anti hxy) hb⟩
  obtain ⟨gU, hgU_le⟩ := hU_good fU
  let G : Finset γ → Set α := fun s ↦
    (gU ((PaperLib.Filter.powcofEquivFinset γ).symm s) : Set α)
  have hG_mem : ∀ s : Finset γ, G s ∈ U := fun s ↦
    _root_.Ultrafilter.mem_coe.mp
      (PaperLib.Filter.mem_toSublattice.mp
        (gU ((PaperLib.Filter.powcofEquivFinset γ).symm s)).property)
  have hG_union : ∀ s t : Finset γ, G (s ∪ t) = G s ∩ G t := by
    intro s t
    have hinf : gU ((PaperLib.Filter.powcofEquivFinset γ).symm s ⊓
        (PaperLib.Filter.powcofEquivFinset γ).symm t) =
        gU ((PaperLib.Filter.powcofEquivFinset γ).symm s) ⊓
          gU ((PaperLib.Filter.powcofEquivFinset γ).symm t) :=
      gU.map_inf' _ _
    change (gU ((PaperLib.Filter.powcofEquivFinset γ).symm (s ∪ t)) : Set α) = _
    rw [powcofEquivFinset_symm_union, hinf, PaperLib.Filter.toSublattice_inf_coe]
  have hG_le : ∀ s : Finset γ, ∀ a ∈ G s, {b : β | (a, b) ∈ f' s} ∈ V := by
    intro s a ha
    have h1 := (PaperLib.Filter.toSublattice_le_iff.mp
      (hgU_le ((PaperLib.Filter.powcofEquivFinset γ).symm s))) ha
    simpa [fU] using h1
  have hG_sub_K : ∀ s : Finset γ, G s ⊆ K s.card := by
    intro s a ha
    obtain ⟨b, hb⟩ := V.nonempty_of_mem (hG_le s a ha)
    exact hb.2.1
  have hfin : ∀ a : α, Set.Finite {c : γ | a ∈ G {c}} := by
    intro a
    by_contra hinf
    have ha_not : a ∉ ⋂ n, K n := by rw [hK_inter]; exact Set.notMem_empty a
    simp only [Set.mem_iInter, not_forall] at ha_not
    obtain ⟨N, hN⟩ := ha_not
    obtain ⟨t, ht_sub, ht_card⟩ := Set.Infinite.exists_subset_card_eq hinf (max N 1)
    have ht_ne : t.Nonempty := Finset.card_pos.mp (by omega)
    have ha_Gt : a ∈ G t := mem_infHom_of_forall_singleton gU ht_ne fun c hc ↦ ht_sub hc
    have ha_K : a ∈ K t.card := hG_sub_K t ha_Gt
    exact hN (hK_anti (by omega : N ≤ t.card) ha_K)
  let F : α → Finset γ := fun a ↦ (hfin a).toFinset
  have hmem_F : ∀ a c, c ∈ F a ↔ a ∈ G {c} := fun a c ↦ (hfin a).mem_toFinset
  let gSet : Finset γ → Set (α × β) := fun s ↦ {p : α × β | s ⊆ F p.1 ∧ p ∈ f' (F p.1)}
  have hgSet_mem : ∀ s : Finset γ, gSet s ∈ U.fubiniProd V := by
    intro s
    rw [_root_.Ultrafilter.mem_fubiniProd_iff]
    refine U.sets_of_superset (hG_mem s) fun a ha ↦ ?_
    have hs_sub : s ⊆ F a := by
      intro c hc
      rw [hmem_F]
      have h_eq : s ∪ {c} = s := Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hc)
      have ha' : a ∈ G s ∩ G {c} := by rw [← hG_union, h_eq]; exact ha
      exact ha'.2
    have ha_GF : a ∈ G (F a) := by
      rcases (F a).eq_empty_or_nonempty with hFa | hFa
      · have hs_empty : s = ∅ := Finset.subset_empty.mp (hFa ▸ hs_sub)
        rwa [hFa, ← hs_empty]
      · exact mem_infHom_of_forall_singleton gU hFa fun c hc ↦ (hmem_F a c).mp hc
    exact V.sets_of_superset (hG_le (F a) a ha_GF) fun b hb ↦ ⟨hs_sub, hb⟩
  have hgSet_union : ∀ s t : Finset γ, gSet (s ∪ t) = gSet s ∩ gSet t := by
    intro s t
    ext p
    simp only [gSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.union_subset_iff]
    tauto
  refine ⟨⟨fun x ↦ ⟨gSet (PaperLib.Filter.powcofEquivFinset γ x),
      PaperLib.Filter.mem_toSublattice.mpr (_root_.Ultrafilter.mem_coe.mpr
        (hgSet_mem (PaperLib.Filter.powcofEquivFinset γ x)))⟩, fun x y ↦ ?_⟩, fun x ↦ ?_⟩
  · apply Subtype.ext
    have h_inf : PaperLib.Filter.powcofEquivFinset γ (x ⊓ y) =
        PaperLib.Filter.powcofEquivFinset γ x ∪ PaperLib.Filter.powcofEquivFinset γ y := by
      ext c
      simp only [PaperLib.Filter.powcofEquivFinset_apply, Set.Finite.mem_toFinset,
        Set.mem_compl_iff, PaperLib.Filter.toSublattice_inf_coe, Set.mem_inter_iff,
        not_and_or, Finset.mem_union]
    change gSet (PaperLib.Filter.powcofEquivFinset γ (x ⊓ y)) =
      gSet (PaperLib.Filter.powcofEquivFinset γ x) ∩
        gSet (PaperLib.Filter.powcofEquivFinset γ y)
    rw [h_inf, hgSet_union]
  · rw [PaperLib.Filter.toSublattice_le_iff]
    intro p hp
    have h1 : p ∈ f' (PaperLib.Filter.powcofEquivFinset γ x) := hf'_anti hp.1 hp.2
    have h2 := h1.1
    rw [Equiv.symm_apply_apply] at h2
    exact h2

/-- **Keisler's Product Theorem (`κ`-Goodness Form)**: If `U : Ultrafilter α` is sequentially
countably incomplete and `κ`-good, and `V : Ultrafilter β` is any ultrafilter, then
`U.fubiniProd V` is `κ`-good. -/
theorem isKappaGood_fubiniProd_of_isSeqCountablyIncomplete {U : Ultrafilter α}
    (hU_inc : PaperLib.Filter.IsSeqCountablyIncomplete (U : Filter α)) {κ : Cardinal.{w}}
    (hU_good : PaperLib.Filter.IsKappaGood (U : Filter α) κ) (V : Ultrafilter β) :
    PaperLib.Filter.IsKappaGood
      ((U.fubiniProd V : Ultrafilter (α × β)) : Filter (α × β)) κ :=
  fun _ hγ ↦ isGood_fubiniProd_of_isSeqCountablyIncomplete hU_inc (hU_good _ hγ) V

end KeislerGood

end PaperLib.Ultrafilter
