module

public import PaperLib.Probability.ConditionallyFreeProbability.Cumulant.Basic
public import TauCeti.Probability.FreeProbability.Cumulant.Product

import Mathlib.Algebra.Algebra.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conditionally Free Cumulants: Products as Arguments, Order-Three Formula, and Separation

For any map `f : α → β` monotone on a finite subset `s : Finset α`, this module proves the
Krawczyk–Speicher / Bożejko–Leinert–Speicher formula for conditionally free cumulants and
inner–outer partition cumulants with products as arguments
(`ProbabilityTheory.cFreeCumulant_fiberProd` and
`ProbabilityTheory.partitionCFreeCumulant_fiberProd`), deduces strictly monotone reindexing
invariance (`ProbabilityTheory.cFreeCumulant_comp_of_strictMonoOn`) and scalar scaling
(`ProbabilityTheory.cFreeCumulant_smul`), establishes the explicit third-order conditionally free
cumulant formula (`ProbabilityTheory.cFreeCumulant_triple`) in which the first inner `ψ`-cumulant
appears on the partition `{{i, k}, {j}}`, and exhibits an explicit rational witness on `ℚ × ℚ`
separating conditionally free, free, and Boolean cumulants at order three.

## Main declarations

- `ProbabilityTheory.cFreeCumulant_fiberProd`, `ProbabilityTheory.partitionCFreeCumulant_fiberProd`:
  products-as-arguments formulas along monotone maps on finite sets.
- `ProbabilityTheory.cFreeCumulant_comp_of_strictMonoOn`,
  `ProbabilityTheory.cFreeCumulant_eq_cFreeCumulant_comp_orderEmbOfFin`: order-preserving reindexing
  invariance and reduction to `Fin #s`.
- `ProbabilityTheory.cFreeCumulant_smul`: simultaneous scalar multiplication of all letters.
- `ProbabilityTheory.cFreeCumulant_triple`: explicit third-order conditionally free cumulant
  formula for `i < j < k`.
- `ProbabilityTheory.exists_cFreeCumulant_ne_freeCumulant_and_ne_booleanCumulant`: explicit witness
  on `ℚ × ℚ` separating `cFreeCumulant φ ψ`, `freeCumulant φ`, and `booleanCumulant φ` at order 3.
-/

public section

namespace ProbabilityTheory

open Finset Function TauCeti

section ProductsAsArguments

variable {R A α β : Type*} [CommRing R] [Monoid A] [LinearOrder α] [LinearOrder β]
  {s : Finset α} {f : α → β}

private lemma card_lt_of_mem_parts_of_ne_top {π : NoncrossingPartition s} (hπ : π ≠ ⊤)
    {B : Finset α} (hB : B ∈ π.val.parts) : #B < #s := by
  refine card_lt_card (ssubset_of_subset_of_ne (π.val.le hB) fun hBs ↦ hπ ?_)
  exact Subtype.ext ((Finpartition.eq_top_of_mem_parts (hBs ▸ hB)).trans
    NoncrossingPartition.coe_top.symm)

private lemma mem_parts_of_mem_restrict {P Q : Finpartition s} (hle : Q ≤ P)
    {D : Finset α} (hD : D ∈ P.parts) {B : Finset α} (hB : B ∈ (Q.restrict (P.le hD)).parts) :
    B ∈ Q.parts := by
  rw [← Finpartition.bind_restrict hle, Finpartition.mem_bind]; exact ⟨D, hD, hB⟩

private lemma restrict_comap_bot (hf : MonotoneOn f s) (ρ : NoncrossingPartition (s.image f))
    {D : Finset α} (hD : D ∈ (NoncrossingPartition.comap hf ρ).val.parts) :
    (NoncrossingPartition.comap hf ⊥).val.restrict ((NoncrossingPartition.comap hf ρ).val.le hD) =
      (NoncrossingPartition.comap
        (hf.mono (coe_subset.2 ((NoncrossingPartition.comap hf ρ).val.le hD))) ⊥).val := by
  have hDs : D ⊆ s := (NoncrossingPartition.comap hf ρ).val.le hD
  refine Finpartition.ext_of_part fun x hx ↦ ?_
  rw [Finpartition.part_restrict _ _ hx, NoncrossingPartition.coe_comap,
    NoncrossingPartition.coe_bot, Finpartition.part_comap_bot (hDs hx),
    NoncrossingPartition.coe_comap, NoncrossingPartition.coe_bot, Finpartition.part_comap_bot hx]
  ext z; simp only [mem_inter, mem_filter]
  exact ⟨fun ⟨⟨_, hfz⟩, hzD⟩ ↦ ⟨hzD, hfz⟩, fun ⟨hzD, hfz⟩ ↦ ⟨⟨hDs hzD, hfz⟩, hzD⟩⟩

private lemma sup_comap_bot_eq_iff (hf : MonotoneOn f s) (ρ : NoncrossingPartition (s.image f))
    (π : NoncrossingPartition s) (hπle : π ≤ NoncrossingPartition.comap hf ρ) :
    π ⊔ NoncrossingPartition.comap hf ⊥ = NoncrossingPartition.comap hf ρ ↔
      ∀ D : (NoncrossingPartition.comap hf ρ).val.parts,
        (NoncrossingPartition.comap hf ρ).iicOrderIso ⟨π, Set.mem_Iic.2 hπle⟩ D ⊔
          NoncrossingPartition.comap
            (hf.mono (coe_subset.2 ((NoncrossingPartition.comap hf ρ).val.le D.property))) ⊥ =
                ⊤ := by
  set e := NoncrossingPartition.comap hf
  set iso := (e ρ).iicOrderIso
  have hσle : e ⊥ ≤ e ρ := e.monotone bot_le
  have hisoσ : ∀ D : (e ρ).val.parts, iso ⟨e ⊥, Set.mem_Iic.2 hσle⟩ D =
      NoncrossingPartition.comap (hf.mono (coe_subset.2 ((e ρ).val.le D.property))) ⊥ := fun D ↦
    Subtype.ext <| (NoncrossingPartition.coe_iicOrderIso_apply _ _ D).trans
      (restrict_comap_bot hf ρ D.property)
  have hiso_top : ∀ D : (e ρ).val.parts, iso ⟨e ρ, Set.mem_Iic.2 le_rfl⟩ D = ⊤ := fun D ↦
    Subtype.ext <| by
      rw [NoncrossingPartition.coe_iicOrderIso_apply, NoncrossingPartition.coe_top]
      exact Finpartition.eq_top_of_mem_parts (by
        rw [Finpartition.parts_restrict, mem_erase]
        exact ⟨((e ρ).val.nonempty_of_mem_parts D.property).ne_empty,
          mem_image.2 ⟨D.val, D.property, inter_self D.val⟩⟩)
  constructor
  · intro hsup D
    rw [← hisoσ D, eq_top_iff]
    let Q : (B : (e ρ).val.parts) → NoncrossingPartition B.val := fun B ↦
      iso ⟨π, Set.mem_Iic.2 hπle⟩ B ⊔ iso ⟨e ⊥, Set.mem_Iic.2 hσle⟩ B
    have hπQ : (⟨π, Set.mem_Iic.2 hπle⟩ : Set.Iic (e ρ)) ≤ iso.symm Q := by
      rw [← iso.le_iff_le, OrderIso.apply_symm_apply]; exact fun _ ↦ le_sup_left
    have hσQ : (⟨e ⊥, Set.mem_Iic.2 hσle⟩ : Set.Iic (e ρ)) ≤ iso.symm Q := by
      rw [← iso.le_iff_le, OrderIso.apply_symm_apply]; exact fun _ ↦ le_sup_right
    have htop : e ρ ≤ (iso.symm Q).val :=
      hsup.symm.trans_le (sup_le (Subtype.coe_le_coe.2 hπQ) (Subtype.coe_le_coe.2 hσQ))
    have heq : iso.symm Q = ⟨e ρ, Set.mem_Iic.2 le_rfl⟩ :=
      Subtype.ext (le_antisymm (Set.mem_Iic.1 (iso.symm Q).property) htop)
    have hQD : Q D = iso ⟨e ρ, Set.mem_Iic.2 le_rfl⟩ D := by
      rw [← heq, OrderIso.apply_symm_apply]
    rw [hiso_top D] at hQD; exact hQD.ge
  · intro hall
    refine le_antisymm (sup_le hπle hσle) ?_
    let τ : Set.Iic (e ρ) := ⟨π ⊔ e ⊥, Set.mem_Iic.2 (sup_le hπle hσle)⟩
    have htop : ∀ D : (e ρ).val.parts, iso τ D = ⊤ := fun D ↦ le_antisymm le_top <| by
      rw [← hall D, ← hisoσ D]
      exact sup_le (iso.monotone (Subtype.coe_le_coe.1 (le_sup_left : π ≤ π ⊔ e ⊥)) D)
        (iso.monotone (Subtype.coe_le_coe.1 (le_sup_right : e ⊥ ≤ π ⊔ e ⊥)) D)
    have hle : (⟨e ρ, Set.mem_Iic.2 le_rfl⟩ : Set.Iic (e ρ)) ≤ τ := by
      rw [← iso.le_iff_le]; intro D; rw [hiso_top D, htop D]
    exact Subtype.coe_le_coe.2 hle

private lemma image_mem_parts_of_mem_comap (hf : MonotoneOn f s)
    {ρ : NoncrossingPartition (s.image f)} {D : Finset α}
    (hD : D ∈ (NoncrossingPartition.comap hf ρ).val.parts) :
    D.image f ∈ ρ.val.parts ∧ D = {x ∈ s | f x ∈ D.image f} := by
  obtain ⟨D₀, rfl, hD₀⟩ : ∃ D₀, D₀ = D ∧ D₀ ∈ (NoncrossingPartition.comap hf ρ).val.parts :=
    ⟨D, rfl, hD⟩
  rw [NoncrossingPartition.coe_comap, Finpartition.parts_comap, mem_image] at hD₀
  obtain ⟨C, hC, rfl⟩ := hD₀
  rw [Finpartition.image_filter_mem_of_mem_parts hC]
  exact ⟨hC, rfl⟩

private lemma isInnerBlock_iff_restrict_of_outer (hf : MonotoneOn f s)
    {ρ : NoncrossingPartition (s.image f)} {π : NoncrossingPartition s}
    (hπle : π ≤ NoncrossingPartition.comap hf ρ)
    {D : Finset α} (hD : D ∈ (NoncrossingPartition.comap hf ρ).val.parts)
    (houter : ¬ ρ.val.IsInnerBlock (D.image f))
    {B : Finset α} (hB : B ∈ (π.val.restrict ((NoncrossingPartition.comap hf ρ).val.le hD)).parts) :
    π.val.IsInnerBlock B ↔
      (π.val.restrict ((NoncrossingPartition.comap hf ρ).val.le hD)).IsInnerBlock B := by
  set e := NoncrossingPartition.comap hf
  have hDs : D ⊆ s := (e ρ).val.le hD
  have hBπ : B ∈ π.val.parts := mem_parts_of_mem_restrict (Subtype.coe_le_coe.2 hπle) hD hB
  obtain ⟨hC, hDeq⟩ := image_mem_parts_of_mem_comap hf hD
  rw [π.property.isInnerBlock_iff_forall, (π.property.restrict hDs).isInnerBlock_iff_forall]
  refine ⟨fun ⟨_, A, hA, hAB, u, hu, v, hv, hfor⟩ ↦ ?_,
    fun ⟨_, A, hA, hAB, u, hu, v, hv, hfor⟩ ↦ ?_⟩
  · obtain ⟨D', hD', hAD'⟩ := (Subtype.coe_le_coe.2 hπle) hA
    by_cases hDD' : D' = D
    · subst hDD'
      refine ⟨hB, A, ?_, hAB, u, hu, v, hv, hfor⟩
      rw [Finpartition.parts_restrict, mem_erase]
      exact ⟨(π.val.nonempty_of_mem_parts hA).ne_empty,
        mem_image.2 ⟨A, hA, inter_eq_left.2 hAD'⟩⟩
    · exfalso
      apply houter
      obtain ⟨hC', hD'eq⟩ := image_mem_parts_of_mem_comap hf hD'
      have hCC' : D'.image f ≠ D.image f := fun heq ↦ hDD' (by rw [hD'eq, heq, ← hDeq])
      obtain ⟨x₀, hx₀B⟩ := π.val.nonempty_of_mem_parts hBπ
      have hx₀D : x₀ ∈ D := (π.val.restrict hDs).le hB hx₀B
      obtain ⟨hux₀, hx₀v⟩ := hfor x₀ hx₀B
      have huD' : u ∈ D' := hAD' hu
      have hvD' : v ∈ D' := hAD' hv
      have hfu_ne : f u ≠ f x₀ := fun heq ↦
        hCC' (ρ.val.eq_of_mem_parts hC' hC (mem_image_of_mem f huD')
            (heq ▸ mem_image_of_mem f hx₀D))
      have hfv_ne : f x₀ ≠ f v := fun heq ↦
        hCC' (ρ.val.eq_of_mem_parts hC' hC (mem_image_of_mem f hvD')
          (heq.symm ▸ mem_image_of_mem f hx₀D))
      refine (ρ.val.isInnerBlock_iff _).2 ⟨hC, f x₀, mem_image_of_mem f hx₀D,
        f u, mem_image_of_mem f ((e ρ).val.le hD' huD'),
        f v, mem_image_of_mem f ((e ρ).val.le hD' hvD'),
        lt_of_le_of_ne (hf ((e ρ).val.le hD' huD') (hDs hx₀D) hux₀.le) hfu_ne,
        lt_of_le_of_ne (hf (hDs hx₀D) ((e ρ).val.le hD' hvD') hx₀v.le) hfv_ne,
        (ρ.val.sameBlock_iff _ _).2 ⟨D'.image f, hC', mem_image_of_mem f huD',
          mem_image_of_mem f hvD'⟩, fun hsame ↦ ?_⟩
      obtain ⟨E, hE, hfvE, hfx₀E⟩ := (ρ.val.sameBlock_iff _ _).1 hsame
      exact hCC' ((ρ.val.eq_of_mem_parts hC' hE (mem_image_of_mem f hvD') hfvE).trans
        (ρ.val.eq_of_mem_parts hE hC hfx₀E (mem_image_of_mem f hx₀D)))
  · exact ⟨hBπ, A, mem_parts_of_mem_restrict (Subtype.coe_le_coe.2 hπle) hD hA, hAB,
      u, hu, v, hv, hfor⟩

private def splitFinpartition {V : Finset α} (L U : Finset α) (hLU : Disjoint L U)
    (hU : L ∪ U = V) (hL : L ≠ ∅) (hUn : U ≠ ∅) : Finpartition V where
  parts := {L, U}
  supIndep := Set.PairwiseDisjoint.supIndep fun X hX Y hY hXY ↦ by
    simp only [mem_coe, mem_insert, mem_singleton] at hX hY
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;>
      [exact (hXY rfl).elim; exact hLU; exact hLU.symm; exact (hXY rfl).elim]
  sup_parts := by simpa [sup_insert, sup_singleton] using hU
  bot_notMem := by simp [bot_eq_empty, hL.symm, hUn.symm]

private lemma isInnerBlock_of_comap_inner (hf : MonotoneOn f s)
    {ρ : NoncrossingPartition (s.image f)} {π : NoncrossingPartition s}
    (hπ : π ⊔ NoncrossingPartition.comap hf ⊥ = NoncrossingPartition.comap hf ρ)
    {D : Finset α} (hD : D ∈ (NoncrossingPartition.comap hf ρ).val.parts)
    (hinner : ρ.val.IsInnerBlock (D.image f))
    {B : Finset α} (hB : B ∈ (π.val.restrict ((NoncrossingPartition.comap hf ρ).val.le hD)).parts) :
    π.val.IsInnerBlock B := by
  set e := NoncrossingPartition.comap hf
  have hπle : π ≤ e ρ := le_sup_left.trans_eq hπ
  have hDs : D ⊆ s := (e ρ).val.le hD
  have hBπ : B ∈ π.val.parts := mem_parts_of_mem_restrict (Subtype.coe_le_coe.2 hπle) hD hB
  obtain ⟨_, C', hC', hC'ne, y₁, hy₁C', y₂, hy₂C', hfor⟩ :=
    (ρ.property.isInnerBlock_iff_forall _).1 hinner
  set D' : Finset α := {x ∈ s | f x ∈ C'}
  have hD' : D' ∈ (e ρ).val.parts := by
    rw [NoncrossingPartition.coe_comap, Finpartition.parts_comap]; exact mem_image_of_mem _ hC'
  have hD's : D' ⊆ s := (e ρ).val.le hD'
  have hD'img : D'.image f = C' := Finpartition.image_filter_mem_of_mem_parts hC'
  have hD'ne : D' ≠ D := fun heq ↦ hC'ne (by rw [← hD'img, heq])
  obtain ⟨x₀, hx₀B⟩ := π.val.nonempty_of_mem_parts hBπ
  have hx₀D : x₀ ∈ D := (π.val.restrict hDs).le hB hx₀B
  have hy₀C : f x₀ ∈ D.image f := mem_image_of_mem f hx₀D
  obtain ⟨hy₁y₀, hy₀y₂⟩ := hfor (f x₀) hy₀C
  set L : Finset α := {x ∈ D' | f x < f x₀}
  set U : Finset α := {x ∈ D' | f x₀ < f x}
  have hLU_disj : Disjoint L U :=
    disjoint_left.2 fun x hxL hxU ↦ lt_asymm (mem_filter.1 hxL).2 (mem_filter.1 hxU).2
  have hLU_union : L ∪ U = D' := by
    ext x; simp only [L, U, mem_union, mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hxD' ↦ ?_⟩
    have hfx_ne : f x ≠ f x₀ := fun heq ↦
      hC'ne (ρ.val.eq_of_mem_parts hC' hinner.mem_parts (hD'img ▸ mem_image_of_mem f hxD')
        (heq ▸ hy₀C))
    exact (lt_or_gt_of_ne hfx_ne).imp (⟨hxD', ·⟩) (⟨hxD', ·⟩)
  have hLne : L.Nonempty := by
    obtain ⟨x₁, hx₁s, rfl⟩ := mem_image.1 (ρ.val.le hC' hy₁C')
    exact ⟨x₁, mem_filter.2 ⟨mem_filter.2 ⟨hx₁s, hy₁C'⟩, hy₁y₀⟩⟩
  have hUne : U.Nonempty := by
    obtain ⟨x₂, hx₂s, rfl⟩ := mem_image.1 (ρ.val.le hC' hy₂C')
    exact ⟨x₂, mem_filter.2 ⟨mem_filter.2 ⟨hx₂s, hy₂C'⟩, hy₀y₂⟩⟩
  let P : Finpartition D' :=
    splitFinpartition L U hLU_disj hLU_union hLne.ne_empty hUne.ne_empty
  have hPint : P.IsIntervalPartition := by
    rw [Finpartition.isIntervalPartition_iff]
    intro X hX a ha b hb c hc hab hbc haX hcX
    simp only [P, splitFinpartition, mem_insert, mem_singleton] at hX
    rcases hX with rfl | rfl
    · exact mem_filter.2 ⟨hb, (hf (hD's hb) (hD's hc) hbc).trans_lt (mem_filter.1 hcX).2⟩
    · exact mem_filter.2 ⟨hb, (mem_filter.1 haX).2.trans_le (hf (hD's ha) (hD's hb) hab)⟩
  let Q : NoncrossingPartition D' := ⟨P, hPint.isNoncrossing⟩
  have hQne : Q ≠ ⊤ := fun htop ↦ by
    have hLmem : L ∈ (⊤ : Finpartition D').parts := by
      rw [← NoncrossingPartition.coe_top, ← htop]; exact mem_insert_self L {U}
    obtain ⟨z, hzU⟩ := hUne
    exact disjoint_left.1 hLU_disj
      (mem_singleton.1 (Finpartition.parts_top_subset D' hLmem) ▸ (mem_filter.1 hzU).1) hzU
  have hσQ : NoncrossingPartition.comap (hf.mono (coe_subset.2 hD's)) ⊥ ≤ Q := fun F hF ↦ by
    rw [NoncrossingPartition.coe_comap, NoncrossingPartition.coe_bot, Finpartition.parts_comap,
      Finpartition.parts_bot, mem_image] at hF
    obtain ⟨_, hmem, rfl⟩ := hF
    obtain ⟨y, hy, rfl⟩ := mem_map.1 hmem
    have hy_ne : y ≠ f x₀ := fun heq ↦
      hC'ne (ρ.val.eq_of_mem_parts hC' hinner.mem_parts (hD'img ▸ hy) (heq ▸ hy₀C))
    rcases lt_or_gt_of_ne hy_ne with hlt | hgt
    · exact ⟨L, mem_insert_self L {U}, fun x hx ↦
        mem_filter.2 ⟨(mem_filter.1 hx).1, (mem_singleton.1 (mem_filter.1 hx).2).symm ▸ hlt⟩⟩
    · exact ⟨U, mem_insert_of_mem (mem_singleton_self U), fun x hx ↦
        mem_filter.2 ⟨(mem_filter.1 hx).1, (mem_singleton.1 (mem_filter.1 hx).2).symm ▸ hgt⟩⟩
  have hnotle' : ¬ π.val.restrict hD's ≤ P := fun hle ↦
    hQne (top_le_iff.1 (((sup_comap_bot_eq_iff hf ρ π hπle).1 hπ ⟨D', hD'⟩) ▸
      sup_le (Subtype.coe_le_coe.1 (by rwa [NoncrossingPartition.coe_iicOrderIso_apply])) hσQ))
  have hex : ∃ A ∈ (π.val.restrict hD's).parts, ¬ A ⊆ L ∧ ¬ A ⊆ U := by
    by_contra! hall
    exact hnotle' fun A hA ↦ if hAL : A ⊆ L then ⟨L, mem_insert_self L {U}, hAL⟩
      else ⟨U, mem_insert_of_mem (mem_singleton_self U), hall A hA hAL⟩
  obtain ⟨A, hA, hAnL, hAnU⟩ := hex
  have hAD' : A ⊆ D' := (π.val.restrict hD's).le hA
  obtain ⟨v, hvA, hvL⟩ := not_subset.1 hAnL
  obtain ⟨u, huA, huU⟩ := not_subset.1 hAnU
  have hvU : v ∈ U := (mem_union.1 (hLU_union.symm ▸ hAD' hvA)).resolve_left hvL
  have huL : u ∈ L := (mem_union.1 (hLU_union.symm ▸ hAD' huA)).resolve_right huU
  have hAπ : A ∈ π.val.parts := mem_parts_of_mem_restrict (Subtype.coe_le_coe.2 hπle) hD' hA
  have hAB : A ≠ B := fun heq ↦
    hD'ne ((e ρ).val.eq_of_mem_parts hD' hD (hAD' (heq ▸ hx₀B)) hx₀D)
  refine (π.val.isInnerBlock_iff B).2 ⟨hBπ, x₀, hx₀B, u, hD's (hAD' huA), v, hD's (hAD' hvA),
    hf.reflect_lt (hD's (hAD' huA)) (hDs hx₀D) (mem_filter.1 huL).2,
    hf.reflect_lt (hDs hx₀D) (hD's (hAD' hvA)) (mem_filter.1 hvU).2,
    (π.val.sameBlock_iff _ _).2 ⟨A, hAπ, huA, hvA⟩, fun hsame ↦ ?_⟩
  obtain ⟨E, hE, hvE, hx₀E⟩ := (π.val.sameBlock_iff _ _).1 hsame
  exact hAB ((π.val.eq_of_mem_parts hAπ hE hvA hvE).trans (π.val.eq_of_mem_parts hE hBπ hx₀E hx₀B))

private lemma fiberProd_eqOn_filter (a : α → A) (s : Finset α) (f : α → β) (C : Finset β) :
    Set.EqOn (fiberProd a {x ∈ s | f x ∈ C} f) (fiberProd a s f) C := fun y hy ↦ by
  rw [fiberProd_def, fiberProd_def, show {x ∈ {x ∈ s | f x ∈ C} | f x = y} = {x ∈ s | f x = y} by
    ext x; simp only [mem_filter]
    exact ⟨fun ⟨⟨hxs, _⟩, hfx⟩ ↦ ⟨hxs, hfx⟩, fun ⟨hxs, hfx⟩ ↦ ⟨⟨hxs, hfx ▸ mem_coe.1 hy⟩, hfx⟩⟩]

private lemma sum_filter_sup_comap_bot_eq (φ ψ : A → R) (a : α → A) (hf : MonotoneOn f s)
    (ρ : NoncrossingPartition (s.image f)) :
    (∑ π : NoncrossingPartition s with π ⊔ NoncrossingPartition.comap hf ⊥ =
        NoncrossingPartition.comap hf ρ, partitionCFreeCumulant φ ψ a π.val) =
      ∏ C ∈ ρ.val.parts,
        if ρ.val.IsOuterBlock C then
          ∑ τ : NoncrossingPartition {x ∈ s | f x ∈ C} with
              τ ⊔ NoncrossingPartition.comap (hf.mono (coe_subset.2 (filter_subset _ s))) ⊥ = ⊤,
            partitionCFreeCumulant φ ψ a τ.val
        else
          freeCumulant ψ (fiberProd a s f) C := by
  set e := NoncrossingPartition.comap hf
  set iso := (e ρ).iicOrderIso
  let T : (D : (e ρ).val.parts) → Type _ := fun D ↦
    {τ : NoncrossingPartition D.val //
      τ ⊔ NoncrossingPartition.comap (hf.mono (coe_subset.2 ((e ρ).val.le D.property))) ⊥ = ⊤}
  let equiv : {π : NoncrossingPartition s // π ⊔ e ⊥ = e ρ} ≃ ((D : (e ρ).val.parts) → T D) :=
    { toFun := fun π D ↦
        ⟨iso ⟨π.val, Set.mem_Iic.2 (le_sup_left.trans_eq π.property)⟩ D,
          (sup_comap_bot_eq_iff hf ρ π.val (le_sup_left.trans_eq π.property)).1 π.property D⟩
      invFun := fun Q ↦
        ⟨(iso.symm fun D ↦ (Q D).val).val,
          (sup_comap_bot_eq_iff hf ρ (iso.symm fun D ↦ (Q D).val).val
            (Set.mem_Iic.1 (iso.symm fun D ↦ (Q D).val).property)).2 fun D ↦ by
            rw [congrFun (iso.apply_symm_apply fun D ↦ (Q D).val) D]; exact (Q D).property⟩
      left_inv := fun π ↦ Subtype.ext <| by
        change (iso.symm (iso ⟨π.val, Set.mem_Iic.2 (le_sup_left.trans_eq π.property)⟩)).val = π.val
        exact congrArg Subtype.val
          (iso.symm_apply_apply ⟨π.val, Set.mem_Iic.2 (le_sup_left.trans_eq π.property)⟩)
      right_inv := fun Q ↦ funext fun D ↦ Subtype.ext
        (congrFun (iso.apply_symm_apply fun D ↦ (Q D).val) D) }
  have hsub0 :
      (∑ π : NoncrossingPartition s with π ⊔ e ⊥ = e ρ, partitionCFreeCumulant φ ψ a π.val) =
        ∑ π : {π : NoncrossingPartition s // π ⊔ e ⊥ = e ρ},
          partitionCFreeCumulant φ ψ a π.val.val :=
    sum_subtype _ (fun π : NoncrossingPartition s ↦ by rw [mem_filter, and_iff_right (mem_univ π)])
      (fun π : NoncrossingPartition s ↦ partitionCFreeCumulant φ ψ a π.val)
  rw [hsub0]
  have hprod_eval : ∀ π : {π : NoncrossingPartition s // π ⊔ e ⊥ = e ρ},
      partitionCFreeCumulant φ ψ a π.val.val =
        ∏ D : (e ρ).val.parts,
          if ρ.val.IsOuterBlock (D.val.image f) then
            partitionCFreeCumulant φ ψ a (equiv π D).val.val
          else
            ∏ B ∈ (equiv π D).val.val.parts, freeCumulant ψ a B := fun π ↦ by
    have hπle : π.val ≤ e ρ := le_sup_left.trans_eq π.property
    rw [partitionCFreeCumulant_eq_prod_parts]
    conv_lhs => arg 1; rw [← Finpartition.bind_restrict (Subtype.coe_le_coe.2 hπle)]
    rw [Finpartition.prod_parts_bind, ← univ_eq_attach]
    refine prod_congr rfl fun D _ ↦ ?_
    obtain ⟨hCmem, _⟩ := image_mem_parts_of_mem_comap hf D.property
    have hequiv_coe : (equiv π D).val.val = π.val.val.restrict ((e ρ).val.le D.property) :=
      NoncrossingPartition.coe_iicOrderIso_apply (e ρ) ⟨π.val, Set.mem_Iic.2 hπle⟩ D
    by_cases houter : ρ.val.IsOuterBlock (D.val.image f)
    · rw [ite_eq_left houter, partitionCFreeCumulant_eq_prod_parts]
      refine prod_congr (congrArg Finpartition.parts hequiv_coe.symm) fun B hB ↦ ?_
      have hB' : B ∈ (π.val.val.restrict ((e ρ).val.le D.property)).parts := hequiv_coe ▸ hB
      have hBπ : B ∈ π.val.val.parts :=
          mem_parts_of_mem_restrict (Subtype.coe_le_coe.2 hπle) D.property hB'
      have hiff : π.val.val.IsOuterBlock B ↔ (equiv π D).val.val.IsOuterBlock B := by
        rw [hequiv_coe]
        simp only [Finpartition.isOuterBlock_iff, hB', hBπ, true_and]
        exact not_congr (isInnerBlock_iff_restrict_of_outer hf hπle D.property
            houter.not_isInnerBlock hB')
      rw [if_congr hiff rfl rfl]
    · rw [ite_eq_right houter]
      have hinner : ρ.val.IsInnerBlock (D.val.image f) := by
        rw [Finpartition.isOuterBlock_iff, not_and_or, not_not] at houter
        exact houter.resolve_left (not_not.2 hCmem)
      refine prod_congr (congrArg Finpartition.parts hequiv_coe.symm) fun B hB ↦ ?_
      exact ite_eq_right fun h ↦
        h.not_isInnerBlock (isInnerBlock_of_comap_inner hf π.property D.property hinner
            (hequiv_coe ▸ hB))
  let g : (D : (e ρ).val.parts) → T D → R := fun D τ ↦
    if ρ.val.IsOuterBlock (D.val.image f) then partitionCFreeCumulant φ ψ a τ.val.val
    else ∏ B ∈ τ.val.val.parts, freeCumulant ψ a B
  rw [sum_congr rfl fun π _ ↦ hprod_eval π,
    Fintype.sum_equiv equiv _ (fun Q ↦ ∏ D : (e ρ).val.parts, g D (Q D)) (fun _ ↦ rfl),
    ← Fintype.prod_sum g]
  let F₀ : (D : Finset α) → D ⊆ s → R := fun D hD ↦
    if ρ.val.IsOuterBlock (D.image f) then
      ∑ τ : NoncrossingPartition D with
          τ ⊔ NoncrossingPartition.comap (hf.mono (coe_subset.2 hD)) ⊥ = ⊤,
        partitionCFreeCumulant φ ψ a τ.val
    else freeCumulant ψ (fiberProd a s f) (D.image f)
  have hfactor : ∀ D : (e ρ).val.parts, (∑ τ : T D, g D τ) =
      F₀ D.val ((e ρ).val.le D.property) := fun D ↦ by
    obtain ⟨_, hDeq⟩ := image_mem_parts_of_mem_comap hf D.property
    dsimp only [F₀]
    by_cases houter : ρ.val.IsOuterBlock (D.val.image f)
    · rw [ite_eq_left houter,
        sum_congr rfl fun τ _ ↦ show g D τ = partitionCFreeCumulant φ ψ a τ.val.val from
          ite_eq_left houter]
      exact (sum_subtype _ (fun τ : NoncrossingPartition D.val ↦
        by rw [mem_filter, and_iff_right (mem_univ τ)])
        (fun τ : NoncrossingPartition D.val ↦ partitionCFreeCumulant φ ψ a τ.val)).symm
    · rw [ite_eq_right houter,
        sum_congr rfl fun τ _ ↦ show g D τ = ∏ B ∈ τ.val.val.parts, freeCumulant ψ a B from
          ite_eq_right houter]
      have hsub : (∑ τ : T D, ∏ B ∈ τ.val.val.parts, freeCumulant ψ a B) =
          ∑ τ : NoncrossingPartition D.val with
              τ ⊔ NoncrossingPartition.comap (hf.mono (coe_subset.2
                  ((e ρ).val.le D.property))) ⊥ = ⊤,
            ∏ B ∈ τ.val.parts, freeCumulant ψ a B :=
        (sum_subtype _ (fun τ : NoncrossingPartition D.val ↦
          by rw [mem_filter, and_iff_right (mem_univ τ)])
          (fun τ : NoncrossingPartition D.val ↦ ∏ B ∈ τ.val.parts, freeCumulant ψ a B)).symm
      have heqOn : Set.EqOn (fiberProd a D.val f) (fiberProd a s f) (D.val.image f) := by
        have h := fiberProd_eqOn_filter a s f (D.val.image f); rwa [← hDeq] at h
      rw [hsub, ← freeCumulant_fiberProd_eq_sum_prod ψ a (hf.mono (coe_subset.2
          ((e ρ).val.le D.property))),
        freeCumulant_congr ψ heqOn]
  let F : Finset α → R := fun D ↦ if hD : D ⊆ s then F₀ D hD else 0
  have hatt : (∏ D ∈ (e ρ).val.parts.attach, F₀ D.val ((e ρ).val.le D.property)) =
      ∏ D ∈ (ρ.val.comap f).parts, F D := by
    have hstep := (prod_congr rfl fun D (_ : D ∈ (e ρ).val.parts.attach) ↦
      (dite_eq_left ((e ρ).val.le D.property) (t := F₀ D.val) (e := fun _ ↦ 0)).symm).trans
        (prod_attach (e ρ).val.parts F)
    rw [hstep, NoncrossingPartition.coe_comap]
  rw [prod_congr rfl fun D _ ↦ hfactor D, univ_eq_attach, hatt, Finpartition.prod_parts_comap]
  refine prod_congr rfl fun C hC ↦ ?_
  have himg : ({x ∈ s | f x ∈ C}).image f = C := Finpartition.image_filter_mem_of_mem_parts hC
  dsimp only [F, F₀]
  rw [dite_eq_left (filter_subset (fun x ↦ f x ∈ C) s)]
  by_cases hC_out : ρ.val.IsOuterBlock C
  · rw [ite_eq_left (himg.symm ▸ hC_out), ite_eq_left hC_out]
  · rw [ite_eq_right (himg.symm ▸ hC_out), ite_eq_right hC_out, himg]

/-- *Conditionally free cumulants with products as arguments*: for a monotone map `f` on `s`,
`cFreeCumulant φ ψ (fiberProd a s f) (s.image f) =`
`∑ π : NoncrossingPartition s with π ⊔ NoncrossingPartition.comap hf ⊥ = ⊤,`
`partitionCFreeCumulant φ ψ a π.1`. -/
theorem cFreeCumulant_fiberProd (φ ψ : A → R) (a : α → A) (hf : MonotoneOn f s) :
    cFreeCumulant φ ψ (fiberProd a s f) (s.image f) =
      ∑ π : NoncrossingPartition s with π ⊔ NoncrossingPartition.comap hf ⊥ = ⊤,
        partitionCFreeCumulant φ ψ a π.val := by
  induction hn : #(s.image f) using Nat.strong_induction_on generalizing s with | _ n ih =>
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have huniv : (univ.filter fun π : NoncrossingPartition (∅ : Finset α) ↦
        π ⊔ NoncrossingPartition.comap hf ⊥ = ⊤) = {⊤} := by
      ext π; rw [mem_filter, mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim π ⊤, fun _ ↦ ⟨mem_univ _, Subsingleton.elim _ _⟩⟩
    rw [show cFreeCumulant φ ψ (fiberProd a ∅ f) ((∅ : Finset α).image f) = 1 by
        rw [image_empty, cFreeCumulant_empty],
      huniv, sum_singleton, NoncrossingPartition.coe_top, partitionCFreeCumulant_top,
      cFreeCumulant_empty]
  · have himg_ne : (s.image f).Nonempty := hs.image f
    set e := NoncrossingPartition.comap hf
    have htot :
        ∑ ρ : NoncrossingPartition (s.image f),
          (∑ π : NoncrossingPartition s with π ⊔ e ⊥ = e ρ, partitionCFreeCumulant φ ψ a π.val) =
        ∑ ρ : NoncrossingPartition (s.image f),
          partitionCFreeCumulant φ ψ (fiberProd a s f) ρ.val := by
      rw [← apply_prod_eq_sum_partitionCFreeCumulant φ ψ (fiberProd a s f) himg_ne,
        ← partitionMoment_top φ (fiberProd a s f) himg_ne, ← partitionMoment_comap φ a hf ⊤,
        Finpartition.comap_top, partitionMoment_top φ a hs,
        apply_prod_eq_sum_partitionCFreeCumulant φ ψ a hs,
        sum_comm' (t' := (univ : Finset (NoncrossingPartition s)))
          (s' := fun π ↦ univ.filter fun ρ : NoncrossingPartition (s.image f) ↦ π ⊔ e ⊥ = e ρ)
          (fun ρ π ↦ by simp)]
      refine sum_congr rfl fun π _ ↦ ?_
      obtain ⟨ρ₀, hρ₀⟩ := (NoncrossingPartition.exists_comap_eq_iff (hf := hf)).2
        (le_sup_right (a := π))
      rw [show (univ.filter fun ρ : NoncrossingPartition (s.image f) ↦ π ⊔ e ⊥ = e ρ) = {ρ₀} by
        ext ρ; rw [mem_filter, mem_singleton, ← hρ₀, e.injective.eq_iff, eq_comm]
        exact ⟨And.right, fun h ↦ ⟨mem_univ _, h⟩⟩, sum_singleton]
    have hproper : ∀ ρ ∈ (univ : Finset (NoncrossingPartition (s.image f))).erase ⊤,
        (∑ π : NoncrossingPartition s with π ⊔ e ⊥ = e ρ, partitionCFreeCumulant φ ψ a π.val) =
        partitionCFreeCumulant φ ψ (fiberProd a s f) ρ.val := fun ρ hρ ↦ by
      rw [sum_filter_sup_comap_bot_eq φ ψ a hf ρ, partitionCFreeCumulant_eq_prod_parts]
      refine prod_congr rfl fun C hC ↦ ?_
      split_ifs
      · have himgC := Finpartition.image_filter_mem_of_mem_parts hC
        have hlt : #(({x ∈ s | f x ∈ C}).image f) < n := by
          rw [himgC, ← hn]; exact card_lt_of_mem_parts_of_ne_top (mem_erase.1 hρ).1 hC
        rw [← ih _ hlt (hf.mono (coe_subset.2 (filter_subset (fun x ↦ f x ∈ C) s))) rfl]
        conv_lhs => rw [himgC]
        exact cFreeCumulant_congr φ ψ (fiberProd_eqOn_filter a s f C)
      · rfl
    rw [← sum_erase_add _ _ (mem_univ (⊤ : NoncrossingPartition (s.image f)))] at htot
    conv_rhs at htot => rw [← sum_erase_add _ _ (mem_univ (⊤ : NoncrossingPartition (s.image f)))]
    rw [sum_congr rfl hproper, NoncrossingPartition.comap_top, NoncrossingPartition.coe_top,
      partitionCFreeCumulant_top] at htot
    exact (add_left_cancel htot).symm

/-- *Partition conditionally free cumulants with products as arguments*: for any monotone map `f`
on `s` and any non-crossing partition `ρ` of `s.image f`,
`partitionCFreeCumulant φ ψ (fiberProd a s f) ρ.1 =`
`∑ π : NoncrossingPartition s with π ⊔ NoncrossingPartition.comap hf ⊥ =`
`NoncrossingPartition.comap hf ρ, partitionCFreeCumulant φ ψ a π.1`. -/
theorem partitionCFreeCumulant_fiberProd (φ ψ : A → R) (a : α → A) (hf : MonotoneOn f s)
    (ρ : NoncrossingPartition (s.image f)) :
    partitionCFreeCumulant φ ψ (fiberProd a s f) ρ.val =
      ∑ π : NoncrossingPartition s with π ⊔ NoncrossingPartition.comap hf ⊥ =
        NoncrossingPartition.comap hf ρ, partitionCFreeCumulant φ ψ a π.val := by
  symm
  rw [sum_filter_sup_comap_bot_eq φ ψ a hf ρ, partitionCFreeCumulant_eq_prod_parts]
  refine prod_congr rfl fun C hC ↦ ?_
  split_ifs
  · have himgC := Finpartition.image_filter_mem_of_mem_parts hC
    rw [← cFreeCumulant_fiberProd φ ψ a
      (hf.mono (coe_subset.2 (filter_subset (fun x ↦ f x ∈ C) s)))]
    conv_lhs => rw [himgC]
    exact cFreeCumulant_congr φ ψ (fiberProd_eqOn_filter a s f C)
  · rfl

/-- *Order-preserving reindexing invariance*: for a map `e : α → β` strictly monotone on `s`,
`cFreeCumulant φ ψ (b ∘ e) s = cFreeCumulant φ ψ b (s.image e)`. -/
theorem cFreeCumulant_comp_of_strictMonoOn (φ ψ : A → R) {e : α → β} (he : StrictMonoOn e s)
    (b : β → A) :
    cFreeCumulant φ ψ (b ∘ e) s = cFreeCumulant φ ψ b (s.image e) := by
  have hfib : ∀ x ∈ s, {y ∈ s | e y = e x} = {x} := fun x hx ↦
    eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨hx, rfl⟩,
      fun y hy ↦ he.injOn (mem_filter.1 hy).1 hx (mem_filter.1 hy).2⟩
  have hσ : NoncrossingPartition.comap he.monotoneOn ⊥ = ⊥ := by
    refine Subtype.ext <| Finpartition.ext_of_part fun x hx ↦ ?_
    simp only [NoncrossingPartition.coe_comap, NoncrossingPartition.coe_bot,
      Finpartition.part_comap_bot hx, hfib x hx]
    exact (Finpartition.part_eq_of_mem _ (Finpartition.mem_bot_iff.2 ⟨x, hx, rfl⟩)
      (mem_singleton_self x)).symm
  have hb : Set.EqOn b (fiberProd (b ∘ e) s e) (s.image e) := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy; simp [fiberProd_def, hfib x hx]
  have hflt : (univ.filter fun π : NoncrossingPartition s ↦
      π ⊔ NoncrossingPartition.comap he.monotoneOn ⊥ = ⊤) = {⊤} := by
    ext π; rw [mem_filter, mem_singleton, hσ, sup_bot_eq]
    exact ⟨And.right, fun h ↦ ⟨mem_univ _, h⟩⟩
  rw [cFreeCumulant_congr φ ψ hb, cFreeCumulant_fiberProd φ ψ (b ∘ e) he.monotoneOn, hflt,
    sum_singleton, NoncrossingPartition.coe_top, partitionCFreeCumulant_top]

/-- Reduction of a conditionally free cumulant on `s` to `Fin #s` via `Finset.orderEmbOfFin`. -/
theorem cFreeCumulant_eq_cFreeCumulant_comp_orderEmbOfFin (φ ψ : A → R) (b : α → A)
    (s : Finset α) :
    cFreeCumulant φ ψ b s = cFreeCumulant φ ψ (b ∘ s.orderEmbOfFin rfl) univ := by
  rw [cFreeCumulant_comp_of_strictMonoOn φ ψ ((s.orderEmbOfFin rfl).strictMono.strictMonoOn _),
    image_orderEmbOfFin_univ]

end ProductsAsArguments

section ScalingAndTriple

variable {R A α : Type*} [CommRing R] [LinearOrder α]

/-- Scaling each letter scales the conditionally free cumulant by the product of the scalars. -/
@[simp]
theorem cFreeCumulant_smul [Semiring A] [Algebra R A] (φ ψ : A →ₗ[R] R) (c : α → R) (a : α → A)
    (s : Finset α) :
    cFreeCumulant φ ψ (fun i ↦ c i • a i) s = (∏ i ∈ s, c i) * cFreeCumulant φ ψ a s := by
  simp only [cFreeCumulant_eq_cFreeCumulant_comp_orderEmbOfFin φ ψ _ s,
    ← cFreeCumulantMultilinear_apply, Function.comp_def]
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  congr 1
  simp only [RingHom.id_apply]
  rw [← prod_image (s.orderEmbOfFin rfl).injective.injOn, image_orderEmbOfFin_univ]

private lemma booleanCumulant_fin_three [Monoid A] (φ : A → R) (a : Fin 3 → A) :
    booleanCumulant φ a univ =
      φ (a 0 * a 1 * a 2) - φ (a 0 * a 1) * φ (a 2) - φ (a 0) * φ (a 1 * a 2) +
        φ (a 0) * φ (a 1) * φ (a 2) := by
  have hs1 : 1 < #(univ : Finset (Fin 3)) := by decide
  have hrec := booleanCumulant_eq_sub φ a hs1
  have hmin : ∀ hs0 : (univ : Finset (Fin 3)).Nonempty,
      (univ : Finset (Fin 3)).min' hs0 = 0 := fun _ ↦
    (min'_eq_iff _ _ _).2 ⟨mem_univ 0, fun x _ ↦ Fin.zero_le x⟩
  have her : (univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have hmin' : ∀ hs' : ((univ : Finset (Fin 3)).erase 0).Nonempty,
      ((univ : Finset (Fin 3)).erase 0).min' hs' = 1 := fun _ ↦
    (min'_eq_iff _ _ _).2 ⟨by decide, fun x hx ↦ by
      fin_cases x <;> [exact absurd hx (by decide); decide; decide]⟩
  simp only [hmin, hmin'] at hrec
  rw [her, booleanCumulant_pair _ _ (by decide : (1 : Fin 3) < 2),
    booleanCumulant_pair _ _ (by decide : (1 : Fin 3) < 2)] at hrec
  simp only [update_self, show update a 1 (a 0 * a 1) 2 = a 2 from rfl] at hrec
  rw [hrec]; ring

private lemma cFreeCumulant_fin_three [Monoid A] (φ ψ : A → R) (a : Fin 3 → A) :
    cFreeCumulant φ ψ a univ =
      φ (a 0 * a 1 * a 2) - φ (a 0 * a 1) * φ (a 2) - φ (a 0) * φ (a 1 * a 2) -
        (φ (a 0 * a 2) - φ (a 0) * φ (a 2)) * ψ (a 1) + φ (a 0) * φ (a 1) * φ (a 2) := by
  let π₃ : NoncrossingPartition (univ : Finset (Fin 3)) :=
    ⟨splitFinpartition {0, 2} {1} (by decide) (by decide) (by decide) (by decide), by
      rw [Finpartition.isNoncrossing_iff_sameBlock]
      intro _ _ _ _ _ _ _ _ hab hbc hcd; omega⟩
  have hdiff : ∀ π ∈ (univ : Finset (NoncrossingPartition (univ : Finset (Fin 3)))).erase ⊤,
      partitionCFreeCumulant φ ψ a π.val - partitionCFreeCumulant φ (fun _ ↦ 0) a π.val =
        if π = π₃ then (φ (a 0 * a 2) - φ (a 0) * φ (a 2)) * ψ (a 1) else 0 :=
    fun π hπ ↦ by
      by_cases hint : π.val.IsIntervalPartition
      · have hne : π ≠ π₃ := fun h ↦ by
          rw [h, Finpartition.isIntervalPartition_iff] at hint
          exact absurd hint (by decide)
        have hout_eq : ∏ B ∈ π.val.outerBlocks, cFreeCumulant φ ψ a B =
            ∏ B ∈ π.val.outerBlocks, cFreeCumulant φ (fun _ ↦ 0) a B :=
          prod_congr rfl fun B hB ↦ by
            have hlt := card_lt_of_mem_parts_of_ne_top (mem_erase.1 hπ).1
              (π.val.outerBlocks_subset_parts hB)
            have hpos := card_pos.2 (π.val.nonempty_of_mem_parts
                (π.val.outerBlocks_subset_parts hB))
            rw [card_univ, Fintype.card_fin] at hlt
            rcases (by omega : #B = 1 ∨ #B = 2) with h1 | h2
            · obtain ⟨x, rfl⟩ := card_eq_one.1 h1; simp
            · obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 h2
              rcases huv.lt_or_gt with h | h
              · rw [cFreeCumulant_pair _ _ _ h, cFreeCumulant_pair _ _ _ h]
              · rw [pair_comm, cFreeCumulant_pair _ _ _ h, cFreeCumulant_pair _ _ _ h]
        rw [ite_eq_right hne, partitionCFreeCumulant_def, partitionCFreeCumulant_def,
          Finpartition.innerBlocks_eq_empty_of_isIntervalPartition hint, prod_empty, prod_empty,
          mul_one, mul_one, hout_eq, sub_self]
      · obtain ⟨B, hB⟩ := ne_empty_iff_nonempty.1
          (mt π.property.innerBlocks_eq_empty_iff_isIntervalPartition.1 hint)
        obtain ⟨hBp, A, hAp, hAB, i, hiA, k, hkA, hfor⟩ :=
          (π.property.isInnerBlock_iff_forall B).1 ((π.val.mem_innerBlocks_iff B).1 hB)
        obtain ⟨j, hjB⟩ := π.val.nonempty_of_mem_parts hBp
        obtain ⟨hij, hjk⟩ := hfor j hjB
        obtain ⟨rfl, rfl, rfl⟩ : i = 0 ∧ j = 1 ∧ k = 2 := by
          fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
        have hB1 : B = {1} := eq_singleton_iff_unique_mem.2 ⟨hjB, fun w hw ↦ by
          obtain ⟨hw1, hw2⟩ := hfor w hw; fin_cases w <;> simp_all⟩
        have hA02 : A = {0, 2} := by
          ext x; simp only [mem_insert, mem_singleton]
          constructor
          · intro hx
            fin_cases x
            · exact Or.inl rfl
            · exact absurd hx (fun h1A ↦ hAB (π.val.eq_of_mem_parts hAp hBp h1A hjB))
            · exact Or.inr rfl
          · rintro (rfl | rfl) <;> assumption
        have heqπ : π = π₃ := Subtype.ext (Finpartition.ext (by
          ext C; simp only [π₃, splitFinpartition, mem_insert, mem_singleton]
          refine ⟨fun hC ↦ ?_, fun hC ↦ by
            rcases hC with rfl | rfl <;> [exact hA02 ▸ hAp; exact hB1 ▸ hBp]⟩
          obtain ⟨x, hx⟩ := π.val.nonempty_of_mem_parts hC
          fin_cases x
          · exact Or.inl (π.val.eq_of_mem_parts hC hAp hx hiA |>.trans hA02)
          · exact Or.inr (π.val.eq_of_mem_parts hC hBp hx hjB |>.trans hB1)
          · exact Or.inl (π.val.eq_of_mem_parts hC hAp hx hkA |>.trans hA02)))
        subst heqπ
        have hmin_eq : ∀ hV : (univ : Finset (Fin 3)).Nonempty,
            (univ : Finset (Fin 3)).min' hV = 0 := fun hV ↦
          (min'_eq_iff _ _ _).2 ⟨mem_univ 0, fun x _ ↦ Fin.zero_le x⟩
        have hmax_eq : ∀ hV : (univ : Finset (Fin 3)).Nonempty,
            (univ : Finset (Fin 3)).max' hV = 2 := fun hV ↦
          (max'_eq_iff _ _ _).2 ⟨mem_univ 2, fun x _ ↦ by fin_cases x <;> decide⟩
        have hprime : π₃.val.IsNCPrime :=
            (Finpartition.isNCPrime_iff π₃.val).2 ⟨π₃.property, fun hV ↦ by
          rw [hmin_eq hV, hmax_eq hV, π₃.val.sameBlock_iff]
          exact ⟨{0, 2}, by simp [π₃, splitFinpartition], by decide, by decide⟩⟩
        have hob : π₃.val.outerBlockPrime univ_nonempty = {0, 2} := by
          rw [Finpartition.outerBlockPrime_def, hmin_eq univ_nonempty]
          exact π₃.val.part_eq_of_mem (by simp [π₃, splitFinpartition]) (by decide)
        rw [ite_eq_left rfl, partitionCFreeCumulant_def, partitionCFreeCumulant_def,
          Finpartition.outerBlocks_eq_singleton_outerBlockPrime hprime univ_nonempty,
          Finpartition.innerBlocks_eq_erase_outerBlockPrime hprime univ_nonempty, hob,
          show π₃.val.parts.erase {0, 2} = {{1}} by
            change ({{0, 2}, {1}} : Finset (Finset (Fin 3))).erase {0, 2} = {{1}}; decide,
          prod_singleton, prod_singleton, prod_singleton, prod_singleton,
          cFreeCumulant_pair φ ψ a (by decide : (0 : Fin 3) < 2),
          cFreeCumulant_pair φ (fun _ ↦ 0) a (by decide : (0 : Fin 3) < 2),
          freeCumulant_singleton, freeCumulant_singleton, mul_zero, sub_zero]
  have hπ₃_mem : π₃ ∈ (univ : Finset (NoncrossingPartition (univ : Finset (Fin 3)))).erase ⊤ := by
    refine mem_erase.2 ⟨fun h ↦ ?_, mem_univ _⟩
    have htc : #(⊤ : NoncrossingPartition (univ : Finset (Fin 3))).val.parts = 1 := by
      rw [NoncrossingPartition.coe_top, Finpartition.parts_top univ_nonempty.ne_empty,
        card_singleton]
    exact absurd (htc ▸ congrArg (fun P : NoncrossingPartition _ ↦ #P.val.parts) h)
      (by change #({{0, 2}, {1}} : Finset (Finset (Fin 3))) ≠ 1; decide)
  have hsub : cFreeCumulant φ (fun _ ↦ 0) a univ - cFreeCumulant φ ψ a univ =
      (φ (a 0 * a 2) - φ (a 0) * φ (a 2)) * ψ (a 1) := by
    rw [cFreeCumulant_def, cFreeCumulant_def, ite_eq_left univ_nonempty, ite_eq_left univ_nonempty,
      sub_sub_sub_cancel_left, ← sum_sub_distrib, sum_congr rfl hdiff, sum_ite_eq',
      ite_eq_left hπ₃_mem]
  have hzero_inner : ∀ B ⊆ (univ : Finset (Fin 3)), B.Nonempty →
      freeCumulant (fun _ : A ↦ (0 : R)) a B = 0 := fun B _ hB ↦ by
    rw [freeCumulant_eq_sum_mu_mul_partitionMoment]
    exact sum_eq_zero fun σ _ ↦ by
      obtain ⟨C, hC⟩ := Finpartition.parts_nonempty σ.val hB.ne_empty
      rw [partitionMoment_def, prod_eq_zero hC rfl, mul_zero]
  have hbool : cFreeCumulant φ (fun _ ↦ 0) a univ =
      φ (a 0 * a 1 * a 2) - φ (a 0 * a 1) * φ (a 2) - φ (a 0) * φ (a 1 * a 2) +
        φ (a 0) * φ (a 1) * φ (a 2) := by
    rw [cFreeCumulant_eq_booleanCumulant_of_freeCumulant_eq_zero φ _ a hzero_inner,
      booleanCumulant_fin_three]
  linear_combination hbool - hsub

/-- The third conditionally free cumulant of `i < j < k`. -/
theorem cFreeCumulant_triple [Monoid A] (φ ψ : A → R) (a : α → A) {i j k : α}
    (hij : i < j) (hjk : j < k) :
    cFreeCumulant φ ψ a {i, j, k} =
      φ (a i * a j * a k) - φ (a i * a j) * φ (a k) - φ (a i) * φ (a j * a k) -
        (φ (a i * a k) - φ (a i) * φ (a k)) * ψ (a j) + φ (a i) * φ (a j) * φ (a k) := by
  let e : Fin 3 → α := ![i, j, k]
  have he : StrictMonoOn e (univ : Finset (Fin 3)) := fun u _ v _ huv ↦ by
    fin_cases u <;> fin_cases v <;> simp [e, hij, hjk, hij.trans hjk] at huv ⊢
  have himg : (univ : Finset (Fin 3)).image e = {i, j, k} := by
    ext x; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    exact ⟨by rintro ⟨u, rfl⟩; fin_cases u <;> simp [e],
      by rintro (rfl | rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]⟩
  rw [← himg, ← cFreeCumulant_comp_of_strictMonoOn φ ψ he a, cFreeCumulant_fin_three]
  rfl

end ScalingAndTriple

section Witness

/-- *Order-three separation witness*: on the nontrivial unital `ℚ`-algebra `ℚ × ℚ`, there exist
normalized `ℚ`-linear functionals `φ, ψ : ℚ × ℚ →ₗ[ℚ] ℚ` (`φ 1 = 1`, `ψ 1 = 1`) and a word
`a : Fin 3 → ℚ × ℚ` such that `cFreeCumulant φ ψ a univ` is distinct from both
`freeCumulant φ a univ` and `booleanCumulant φ a univ`. -/
theorem exists_cFreeCumulant_ne_freeCumulant_and_ne_booleanCumulant :
    ∃ (φ ψ : ℚ × ℚ →ₗ[ℚ] ℚ) (a : Fin 3 → ℚ × ℚ),
      φ 1 = 1 ∧ ψ 1 = 1 ∧
      cFreeCumulant φ ψ a univ ≠ freeCumulant φ a univ ∧
      cFreeCumulant φ ψ a univ ≠ booleanCumulant φ a univ := by
  let φ : ℚ × ℚ →ₗ[ℚ] ℚ := (1 / 2 : ℚ) • LinearMap.fst ℚ ℚ ℚ + (1 / 2 : ℚ) • LinearMap.snd ℚ ℚ ℚ
  let ψ : ℚ × ℚ →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ ℚ
  let a : Fin 3 → ℚ × ℚ := fun _ ↦ (2, 0)
  have hcf : cFreeCumulant φ ψ a univ = -1 := by
    rw [cFreeCumulant_fin_three]; norm_num [φ, ψ, a]
  have hfr : freeCumulant φ a univ = 0 := by
    rw [← cFreeCumulant_self φ a univ, cFreeCumulant_fin_three]; norm_num [φ, a]
  have hbo : booleanCumulant φ a univ = 1 := by
    rw [booleanCumulant_fin_three]; norm_num [φ, a]
  exact ⟨φ, ψ, a, by norm_num [φ], rfl, by rw [hcf, hfr]; norm_num, by rw [hcf, hbo]; norm_num⟩

end Witness

end ProbabilityTheory
