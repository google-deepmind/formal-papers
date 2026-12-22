module

public import Mathlib.Algebra.Pointwise.Stabilizer
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.GroupAction.SubMulAction

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Linarith

/-!
# Combinatorial `t`-Packings, Free `G`-Invariant Packings, and Non-Free Subset Bounds

Combinatorial `t`-`(v, k, 1)` packings (`Finset.IsTPacking`), packing numbers
(`Finset.packingNum`), `G`-invariant families (`Finset.IsInvariant`), free `G`-invariant
`t`-`(v, k, 1)` packings (`Finset.IsFreeInvariantTPacking`) and packing numbers
(`Finset.freeInvariantPackingNumOn`, `Finset.freeInvariantPackingNum`), non-free `t`-subset counts
(`MulAction.nonFreeSubsetCount`), the non-free subset obstruction bounding
`freeInvariantPackingNum` via `v.choose t - nonFreeSubsetCount`, and concrete realizations on
`Fin 4`.

## Main declarations

- `Finset.IsTPacking`, `Finset.packingNum`, `Finset.isTPacking_iff_pairwise_inter_card_lt`,
  `Equiv.isTPacking_map_iff`, `Finset.IsTPacking.card_mul_choose_le`, `Finset.packingNum_congr`.
- `Finset.IsInvariant`, `Finset.IsFreeInvariantTPacking`, `Finset.freeInvariantPackingNumOn`,
  `Finset.freeInvariantPackingNum`, `Finset.IsFreeInvariantTPacking.card_eq_mul_card_orbits`,
  `Equiv.isInvariant_map_iff`, `Equiv.isFreeInvariantTPacking_map_iff`,
  `Finset.freeInvariantPackingNumOn_congr`, `Finset.freeInvariantPackingNum_congr`.
- `MulAction.nonFreeSubsetCount`, `Finset.IsFreeInvariantTPacking.stabilizer_subset_eq_bot`,
  `Finset.freeInvariantPackingNum_mul_choose_le_sub_nonFree`,
  `Finset.freeInvariantPackingNum_le_sub_nonFree_div`.
- `Finset.isTPacking_disjointPairs_fin_four`, `Finset.not_isTPacking_intersectingPairs_fin_four`,
  `Finset.packingNum_fin_four_two_one`, `Finset.packingNum_fin_four_two_two`.

## References

* Yeow Meng Chee, *A $G$-Invariant Erdős--Hanani Theorem with Applications to Optical Orthogonal
  and Constant-Weight Codes*, arXiv:2610.10973 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

namespace Finset

section PackingDefs

variable {V : Type*} [Fintype V]

/-- A finite family `B : Finset (Finset V)` is a `t`-`(v, k, 1)`-*packing* if
`Fintype.card V = v`, `#β = k` for all `β ∈ B`, and every `t`-subset of `V` lies in `≤ 1` block.
-/
def IsTPacking (t v k : ℕ) (B : Finset (Finset V)) : Prop :=
  Fintype.card V = v ∧ (∀ β ∈ B, #β = k) ∧
    ∀ T : Finset V, #T = t → (by classical exact #(B.filter (T ⊆ ·))) ≤ 1

/-- Definitional unfolding of `Finset.IsTPacking` without requiring `[DecidableEq V]`. -/
lemma isTPacking_def (t v k : ℕ) (B : Finset (Finset V)) :
    B.IsTPacking t v k ↔
      Fintype.card V = v ∧ (∀ β ∈ B, #β = k) ∧
        ∀ T : Finset V, #T = t → (by classical exact #(B.filter (T ⊆ ·))) ≤ 1 := Iff.rfl

/-- Characterization of `Finset.IsTPacking` using an explicit `[DecidableEq V]` instance. -/
@[simp, grind =]
lemma isTPacking_iff [DecidableEq V] {t v k : ℕ} {B : Finset (Finset V)} :
    B.IsTPacking t v k ↔
      Fintype.card V = v ∧ (∀ β ∈ B, #β = k) ∧
        ∀ T : Finset V, #T = t → #(B.filter (T ⊆ ·)) ≤ 1 := by
  rw [isTPacking_def]; congr!

/-- The point carrier `V` of a `t`-`(v, k, 1)`-packing has cardinality `v`. -/
lemma IsTPacking.card_ground {t v k : ℕ} {B : Finset (Finset V)} (hB : B.IsTPacking t v k) :
    Fintype.card V = v := hB.1

/-- Every block `β ∈ B` of a `t`-`(v, k, 1)`-packing has cardinality `k`. -/
lemma IsTPacking.card_block {t v k : ℕ} {B : Finset (Finset V)} (hB : B.IsTPacking t v k)
    {β : Finset V} (hβ : β ∈ B) : #β = k := hB.2.1 β hβ

/-- Every `t`-element subset `T ⊆ V` lies in at most one block of a `t`-`(v, k, 1)`-packing. -/
lemma IsTPacking.card_filter_subset_le [DecidableEq V] {t v k : ℕ} {B : Finset (Finset V)}
    (hB : B.IsTPacking t v k) {T : Finset V} (hT : #T = t) : #(B.filter (T ⊆ ·)) ≤ 1 :=
  (isTPacking_iff.mp hB).2.2 T hT

/-- The empty family `∅` is a `t`-`(v, k, 1)`-packing whenever `Fintype.card V = v`. -/
lemma isTPacking_empty {t v k : ℕ} (hv : Fintype.card V = v) :
    (∅ : Finset (Finset V)).IsTPacking t v k := by
  classical
  exact isTPacking_iff.mpr ⟨hv, fun _ h ↦ False.elim (notMem_empty _ h), fun _ _ ↦ by simp⟩

/-- Any subfamily `B' ⊆ B` of a `t`-`(v, k, 1)`-packing is again a `t`-`(v, k, 1)`-packing. -/
lemma IsTPacking.subset {t v k : ℕ} {B B' : Finset (Finset V)} (hB : B.IsTPacking t v k)
    (hsub : B' ⊆ B) : B'.IsTPacking t v k := by
  classical
  rw [isTPacking_iff]
  exact ⟨hB.card_ground, fun _ hβ ↦ hB.card_block (hsub hβ), fun T hT ↦
    (card_le_card (filter_subset_filter (T ⊆ ·) hsub)).trans (hB.card_filter_subset_le hT)⟩

/-- Distinct blocks `β₁ ≠ β₂` of a `t`-`(v, k, 1)`-packing intersect in `< t` points. -/
theorem IsTPacking.card_inter_lt_of_ne [DecidableEq V] {t v k : ℕ} {B : Finset (Finset V)}
    (hB : B.IsTPacking t v k) {β₁ β₂ : Finset V} (h₁ : β₁ ∈ B) (h₂ : β₂ ∈ B)
    (hne : β₁ ≠ β₂) : #(β₁ ∩ β₂) < t := by
  by_contra! hle
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hle
  have hpair : {β₁, β₂} ⊆ B.filter (T ⊆ ·) := fun β hβ ↦ by
    simp only [mem_insert, mem_singleton] at hβ
    rcases hβ with rfl | rfl
    · exact mem_filter.mpr ⟨h₁, hTsub.trans inter_subset_left⟩
    · exact mem_filter.mpr ⟨h₂, hTsub.trans inter_subset_right⟩
  have hcard : 2 ≤ #(B.filter (T ⊆ ·)) := (card_pair hne).symm ▸ card_le_card hpair
  exact absurd (hB.card_filter_subset_le hTcard) (by omega)

/-- A `k`-uniform family `B` on `V` (`Fintype.card V = v`) is a `t`-`(v, k, 1)`-packing iff
distinct blocks intersect in `< t` points. -/
theorem isTPacking_iff_pairwise_inter_card_lt [DecidableEq V] {t v k : ℕ}
    {B : Finset (Finset V)} :
    B.IsTPacking t v k ↔
      Fintype.card V = v ∧ (∀ β ∈ B, #β = k) ∧
        (B : Set (Finset V)).Pairwise fun β₁ β₂ ↦ #(β₁ ∩ β₂) < t := by
  refine ⟨fun h ↦ ⟨h.card_ground, fun _ ↦ h.card_block, fun _ h₁ _ h₂ hne ↦
    h.card_inter_lt_of_ne h₁ h₂ hne⟩, fun ⟨hv, hk, hpair⟩ ↦ ?_⟩
  rw [isTPacking_iff]
  refine ⟨hv, hk, fun T hT ↦ card_le_one.mpr fun β₁ h₁ β₂ h₂ ↦ ?_⟩
  rw [mem_filter] at h₁ h₂; by_contra hne
  have hlt := hpair h₁.1 h₂.1 hne
  have hle : t ≤ #(β₁ ∩ β₂) := hT ▸ card_le_card (subset_inter h₁.2 h₂.2)
  omega

/-- For `1 ≤ t`, a `k`-uniform family `B` on `V` (`Fintype.card V = v`) is a
`t`-`(v, k, 1)`-packing iff distinct blocks intersect in `≤ t - 1` points. -/
theorem isTPacking_iff_pairwise_inter_card_le_sub_one [DecidableEq V] {t v k : ℕ} (ht : 1 ≤ t)
    {B : Finset (Finset V)} :
    B.IsTPacking t v k ↔
      Fintype.card V = v ∧ (∀ β ∈ B, #β = k) ∧
        (B : Set (Finset V)).Pairwise fun β₁ β₂ ↦ #(β₁ ∩ β₂) ≤ t - 1 := by
  rw [isTPacking_iff_pairwise_inter_card_lt]; simp only [Nat.lt_iff_le_pred ht]

end PackingDefs

end Finset

section EquivPackingMap

open Finset

namespace Equiv

private lemma map_mapEmbedding_symm_map {V W : Type*} (e : V ≃ W) (B : Finset (Finset V)) :
    (B.map (Finset.mapEmbedding e.toEmbedding).toEmbedding).map
      (Finset.mapEmbedding e.symm.toEmbedding).toEmbedding = B := by
  ext β; simp only [mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
  refine ⟨?_, fun hβ ↦ ⟨β.map e.toEmbedding, ⟨β, hβ, rfl⟩, e.finsetCongr.symm_apply_apply β⟩⟩
  rintro ⟨_, ⟨β₀, hβ₀, rfl⟩, rfl⟩
  simpa only [← Equiv.finsetCongr_apply, ← Equiv.finsetCongr_symm,
    e.finsetCongr.symm_apply_apply] using hβ₀

/-- Transporting a `t`-`(v, k, 1)`-packing along `e : V ≃ W` yields a `t`-`(v, k, 1)`-packing. -/
lemma isTPacking_map {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W) {t v k : ℕ}
    {B : Finset (Finset V)} (h : B.IsTPacking t v k) :
    (B.map (Finset.mapEmbedding e.toEmbedding).toEmbedding).IsTPacking t v k := by
  classical
  rw [isTPacking_iff] at h ⊢
  refine ⟨(Fintype.card_congr e.symm).trans h.1, fun γ hγ ↦ ?_, fun T hT ↦ ?_⟩
  · rcases mem_map.mp hγ with ⟨β, hβ, rfl⟩; simpa using h.2.1 β hβ
  · refine le_trans (le_of_eq ?_) (h.2.2 (T.map e.symm.toEmbedding) (by simpa using hT))
    refine Finset.card_bij (fun γ _ ↦ γ.map e.symm.toEmbedding) ?_ ?_ ?_
    · intro γ hγ; rw [mem_filter, mem_map] at hγ
      rcases hγ with ⟨⟨β, hβ, rfl⟩, hsub⟩
      rw [RelEmbedding.coe_toEmbedding, mapEmbedding_apply] at hsub ⊢
      rw [mem_filter, ← Equiv.finsetCongr_apply e β, ← Equiv.finsetCongr_apply e.symm,
        ← Equiv.finsetCongr_symm, e.finsetCongr.symm_apply_apply]
      have hsub' := (map_subset_map (f := e.symm.toEmbedding)).mpr hsub
      rw [← Equiv.finsetCongr_apply e β, ← Equiv.finsetCongr_apply e.symm (e.finsetCongr β),
        ← Equiv.finsetCongr_symm, e.finsetCongr.symm_apply_apply] at hsub'
      exact ⟨hβ, hsub'⟩
    · intro _ _ _ _ heq; exact map_injective e.symm.toEmbedding heq
    · intro β hβ; rw [mem_filter] at hβ
      refine ⟨β.map e.toEmbedding, mem_filter.mpr ⟨mem_map_of_mem _ hβ.1, ?_⟩,
        e.finsetCongr.symm_apply_apply β⟩
      have hsub' := (map_subset_map (f := e.toEmbedding)).mpr hβ.2
      rw [← Equiv.finsetCongr_apply e.symm T, ← Equiv.finsetCongr_symm,
        ← Equiv.finsetCongr_apply e, e.finsetCongr.apply_symm_apply] at hsub'
      exact hsub'

/-- Transporting a block family along `e : V ≃ W` preserves and reflects `Finset.IsTPacking`. -/
@[simp, grind =]
theorem isTPacking_map_iff {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W) {t v k : ℕ}
    {B : Finset (Finset V)} :
    (B.map (Finset.mapEmbedding e.toEmbedding).toEmbedding).IsTPacking t v k ↔
      B.IsTPacking t v k :=
  ⟨fun h ↦ by simpa [map_mapEmbedding_symm_map] using e.symm.isTPacking_map h, e.isTPacking_map⟩

end Equiv

end EquivPackingMap

namespace Finset

section PackingBounds

variable {V W : Type*}

private lemma card_mul_choose_le_of_isTPacking [Fintype V] {t v k : ℕ}
    {B S : Finset (Finset V)} (hB : B.IsTPacking t v k) (hSt : ∀ T ∈ S, #T = t)
    (hS : ∀ β ∈ B, β.powersetCard t ⊆ S) : #B * k.choose t ≤ #S := by
  classical
  have hsum : ∑ T ∈ S, #(B.filter (T ⊆ ·)) = #B * k.choose t := by
    calc ∑ T ∈ S, #(B.filter (T ⊆ ·))
        = ∑ T ∈ S, ∑ β ∈ B, if T ⊆ β then 1 else 0 := sum_congr rfl fun _ _ ↦ card_filter _ _
      _ = ∑ β ∈ B, ∑ T ∈ S, if T ⊆ β then 1 else 0 := sum_comm
      _ = ∑ β ∈ B, #(S.filter (· ⊆ β)) := sum_congr rfl fun _ _ ↦ (card_filter _ _).symm
      _ = ∑ β ∈ B, #(β.powersetCard t) := by
          refine sum_congr rfl fun β hβ ↦ congrArg card ?_
          ext T; simp only [mem_filter, mem_powersetCard]
          exact ⟨fun ⟨hTS, hTβ⟩ ↦ ⟨hTβ, hSt T hTS⟩,
            fun ⟨hTβ, hTc⟩ ↦ ⟨hS β hβ (mem_powersetCard.mpr ⟨hTβ, hTc⟩), hTβ⟩⟩
      _ = ∑ _β ∈ B, k.choose t :=
          sum_congr rfl fun β hβ ↦ by rw [card_powersetCard, hB.card_block hβ]
      _ = #B * k.choose t := by simp
  rw [← hsum]
  calc ∑ T ∈ S, #(B.filter (T ⊆ ·))
      ≤ ∑ _T ∈ S, 1 := sum_le_sum fun T hT ↦ hB.card_filter_subset_le (hSt T hT)
    _ = #S := by simp

/-- Johnson-type binomial packing bound: `#B * k.choose t ≤ v.choose t` for every
`t`-`(v, k, 1)`-packing `B`. -/
theorem IsTPacking.card_mul_choose_le [Fintype V] {t v k : ℕ} {B : Finset (Finset V)}
    (hB : B.IsTPacking t v k) : #B * k.choose t ≤ v.choose t := by
  have hle := card_mul_choose_le_of_isTPacking hB (S := (univ : Finset V).powersetCard t)
    (fun _ hT ↦ (mem_powersetCard.mp hT).2)
    (fun _ _ T hT ↦ mem_powersetCard.mpr ⟨subset_univ T, (mem_powersetCard.mp hT).2⟩)
  rwa [card_powersetCard, card_univ, hB.card_ground] at hle

/-- Real quotient packing upper bound (`t ≤ k`): `(#B : ℝ) ≤ (v.choose t : ℝ) / (k.choose t : ℝ)`.
-/
theorem IsTPacking.card_le_choose_div [Fintype V] {t v k : ℕ} {B : Finset (Finset V)}
    (hB : B.IsTPacking t v k) (htk : t ≤ k) :
    (#B : ℝ) ≤ (v.choose t : ℝ) / (k.choose t : ℝ) := by
  refine (le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos htk))).mpr ?_
  exact_mod_cast hB.card_mul_choose_le

/-- The complete `k`-uniform family `(univ : Finset V).powersetCard k` is always a
`k`-`(Fintype.card V, k, 1)`-packing. -/
theorem isTPacking_powersetCard_univ [Fintype V] (k : ℕ) :
    ((univ : Finset V).powersetCard k).IsTPacking k (Fintype.card V) k := by
  classical
  rw [isTPacking_iff]
  refine ⟨rfl, fun _ hβ ↦ (mem_powersetCard.mp hβ).2, fun T hT ↦ ?_⟩
  refine card_le_one.mpr fun β₁ h₁ β₂ h₂ ↦ ?_
  rw [mem_filter, mem_powersetCard] at h₁ h₂
  exact (eq_of_subset_of_card_le h₁.2 (by rw [hT, h₁.1.2])).symm.trans
    (eq_of_subset_of_card_le h₂.2 (by rw [hT, h₂.1.2]))

/-- The *`t`-packing number* `Finset.packingNum V k t` is the maximum number of blocks in a
`t`-`(Fintype.card V, k, 1)`-packing on `V`. -/
noncomputable def packingNum (V : Type*) [Fintype V] (k t : ℕ) : ℕ :=
  by classical
  exact (((univ : Finset V).powersetCard k).powerset.filter
    (fun B ↦ B.IsTPacking t (Fintype.card V) k)).sup card

/-- Definitional unfolding of `Finset.packingNum`. -/
lemma packingNum_def (V : Type*) [Fintype V] (k t : ℕ) :
    packingNum V k t =
      by classical
      exact (((univ : Finset V).powersetCard k).powerset.filter
        (fun B ↦ B.IsTPacking t (Fintype.card V) k)).sup card := rfl

/-- There exists a `t`-`(Fintype.card V, k, 1)`-packing on `V` attaining `Finset.packingNum V k t`.
-/
theorem exists_isTPacking_card_eq_packingNum (V : Type*) [Fintype V] (k t : ℕ) :
    ∃ B : Finset (Finset V), B.IsTPacking t (Fintype.card V) k ∧ #B = packingNum V k t := by
  classical
  let S := ((univ : Finset V).powersetCard k).powerset.filter
    (fun B ↦ B.IsTPacking t (Fintype.card V) k)
  obtain ⟨B, hB, hsup⟩ := exists_mem_eq_sup S
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), isTPacking_empty rfl⟩⟩ card
  exact ⟨B, (mem_filter.mp hB).2, hsup.symm.trans (packingNum_def V k t).symm⟩

/-- Every `t`-`(Fintype.card V, k, 1)`-packing on `V` has at most `Finset.packingNum V k t` blocks.
-/
theorem IsTPacking.card_le_packingNum [Fintype V] {t k : ℕ} {B : Finset (Finset V)}
    (hB : B.IsTPacking t (Fintype.card V) k) : #B ≤ packingNum V k t := by
  classical
  rw [packingNum_def]
  exact le_sup (mem_filter.mpr ⟨mem_powerset.mpr fun β hβ ↦
    mem_powersetCard.mpr ⟨subset_univ β, hB.card_block hβ⟩, hB⟩)

/-- Binomial product upper bound on `Finset.packingNum`. -/
theorem packingNum_mul_choose_le (V : Type*) [Fintype V] (k t : ℕ) :
    packingNum V k t * k.choose t ≤ (Fintype.card V).choose t := by
  obtain ⟨B, hB, hcard⟩ := exists_isTPacking_card_eq_packingNum V k t
  exact hcard ▸ hB.card_mul_choose_le

/-- Real quotient upper bound on `Finset.packingNum` when `t ≤ k`. -/
theorem packingNum_le_choose_div (V : Type*) [Fintype V] {k t : ℕ} (htk : t ≤ k) :
    (packingNum V k t : ℝ) ≤ ((Fintype.card V).choose t : ℝ) / (k.choose t : ℝ) := by
  obtain ⟨B, hB, hcard⟩ := exists_isTPacking_card_eq_packingNum V k t
  exact hcard ▸ hB.card_le_choose_div htk

/-- The packing number `Finset.packingNum V k t` is invariant under equivalences `e : V ≃ W`. -/
theorem packingNum_congr [Fintype V] [Fintype W] (e : V ≃ W) (k t : ℕ) :
    packingNum V k t = packingNum W k t := by
  refine le_antisymm ?_ ?_
  · obtain ⟨B, hB, hcard⟩ := exists_isTPacking_card_eq_packingNum V k t
    have hW : (B.map (Finset.mapEmbedding e.toEmbedding).toEmbedding).IsTPacking
        t (Fintype.card W) k := (Fintype.card_congr e) ▸ e.isTPacking_map hB
    simpa [hcard] using hW.card_le_packingNum
  · obtain ⟨B, hB, hcard⟩ := exists_isTPacking_card_eq_packingNum W k t
    have hV : (B.map (Finset.mapEmbedding e.symm.toEmbedding).toEmbedding).IsTPacking
        t (Fintype.card V) k := (Fintype.card_congr e.symm) ▸ e.symm.isTPacking_map hB
    simpa [hcard] using hV.card_le_packingNum

/-- At `t = k`, `Finset.packingNum V k k = (Fintype.card V).choose k`. -/
theorem packingNum_self_eq_choose (V : Type*) [Fintype V] (k : ℕ) :
    packingNum V k k = (Fintype.card V).choose k := by
  refine le_antisymm ?_ ?_
  · simpa using packingNum_mul_choose_le V k k
  · simpa [card_powersetCard] using (isTPacking_powersetCard_univ (V := V) k).card_le_packingNum

end PackingBounds

section FreeInvariantPackings

/-- A family `F : Finset (Finset V)` is *`G`-invariant* if `g • β ∈ F` for all `g : G`, `β ∈ F`.
-/
def IsInvariant (G : Type*) [Group G] {V : Type*} [DecidableEq V] [MulAction G V]
    (F : Finset (Finset V)) : Prop :=
  ∀ g : G, ∀ β ∈ F, g • β ∈ F

/-- Propositional equality unfolding `Finset.IsInvariant`. -/
lemma isInvariant_def (G : Type*) [Group G] {V : Type*} [DecidableEq V] [MulAction G V]
    (F : Finset (Finset V)) : F.IsInvariant G = (∀ g : G, ∀ β ∈ F, g • β ∈ F) := rfl

/-- Characterization of `Finset.IsInvariant` by closure under `g • β`. -/
@[simp, grind =]
lemma isInvariant_iff {G : Type*} [Group G] {V : Type*} [DecidableEq V] [MulAction G V]
    {F : Finset (Finset V)} : F.IsInvariant G ↔ ∀ g : G, ∀ β ∈ F, g • β ∈ F := Iff.rfl

/-- The empty family `∅ : Finset (Finset V)` is `G`-invariant. -/
lemma isInvariant_empty (G : Type*) [Group G] {V : Type*} [DecidableEq V] [MulAction G V] :
    (∅ : Finset (Finset V)).IsInvariant G := fun _ _ h ↦ False.elim (notMem_empty _ h)

/-- The complete `k`-subset family `(univ : Finset V).powersetCard k` is `G`-invariant. -/
lemma isInvariant_powersetCard_univ (G : Type*) [Group G] {V : Type*} [Fintype V] [DecidableEq V]
    [MulAction G V] (k : ℕ) :
    ((univ : Finset V).powersetCard k).IsInvariant G := fun _ β hβ ↦ by
  rw [mem_powersetCard] at hβ ⊢; exact ⟨subset_univ _, by rw [card_smul_finset, hβ.2]⟩

/-- Translating a block of a `G`-invariant family stays in the family. -/
lemma IsInvariant.smul_mem {G : Type*} [Group G] {V : Type*} [DecidableEq V] [MulAction G V]
    {F : Finset (Finset V)} (hF : F.IsInvariant G) (g : G) {β : Finset V} (hβ : β ∈ F) :
    g • β ∈ F := hF g β hβ

/-- The intersection of two `G`-invariant families is `G`-invariant. -/
lemma IsInvariant.inter {G : Type*} [Group G] {V : Type*} [DecidableEq V] [MulAction G V]
    {F₁ F₂ : Finset (Finset V)} (hF₁ : F₁.IsInvariant G) (hF₂ : F₂.IsInvariant G) :
    (F₁ ∩ F₂).IsInvariant G := fun g _ hβ ↦
  mem_inter.mpr ⟨hF₁.smul_mem g (mem_inter.mp hβ).1, hF₂.smul_mem g (mem_inter.mp hβ).2⟩

/-- Canonical `SubMulAction G (Finset V)` on the carrier of a `G`-invariant block family `F`. -/
def IsInvariant.subMulAction {G : Type*} [Group G] {V : Type*} [DecidableEq V] [MulAction G V]
    {F : Finset (Finset V)} (hF : F.IsInvariant G) : SubMulAction G (Finset V) where
  carrier := (F : Set (Finset V))
  smul_mem' g _ hβ := hF.smul_mem g hβ

/-- Membership in `hF.subMulAction` coincides with membership in `F`. -/
@[simp, grind =]
lemma IsInvariant.mem_subMulAction_iff {G : Type*} [Group G] {V : Type*} [DecidableEq V]
    [MulAction G V] {F : Finset (Finset V)} (hF : F.IsInvariant G) {β : Finset V} :
    β ∈ hF.subMulAction ↔ β ∈ F := Iff.rfl

/-- The cardinality of `hF.subMulAction` equals `#F`. -/
lemma IsInvariant.natCard_subMulAction {G : Type*} [Group G] {V : Type*} [DecidableEq V]
    [MulAction G V] {F : Finset (Finset V)} (hF : F.IsInvariant G) :
    Nat.card hF.subMulAction = #F :=
  (Set.ncard_def (F : Set (Finset V))).symm.trans (Set.ncard_coe_finset F)

/-- A family `B` is a *free `G`-invariant `t`-`(v, k, 1)`-packing* if it is a `t`-`(v, k, 1)`
packing, is `G`-invariant, and every block `β ∈ B` has trivial stabilizer. -/
def IsFreeInvariantTPacking (G : Type*) [Group G] {V : Type*} [Fintype V] [DecidableEq V]
    [MulAction G V] (t v k : ℕ) (B : Finset (Finset V)) : Prop :=
  B.IsTPacking t v k ∧ B.IsInvariant G ∧ ∀ β ∈ B, MulAction.stabilizer G β = ⊥

/-- Propositional equality unfolding `Finset.IsFreeInvariantTPacking`. -/
lemma isFreeInvariantTPacking_def (G : Type*) [Group G] {V : Type*} [Fintype V] [DecidableEq V]
    [MulAction G V] (t v k : ℕ) (B : Finset (Finset V)) :
    B.IsFreeInvariantTPacking G t v k =
      (B.IsTPacking t v k ∧ B.IsInvariant G ∧ ∀ β ∈ B, MulAction.stabilizer G β = ⊥) := rfl

/-- Characterization of a free `G`-invariant `t`-`(v, k, 1)`-packing. -/
@[simp, grind =]
lemma isFreeInvariantTPacking_iff {G : Type*} [Group G] {V : Type*} [Fintype V] [DecidableEq V]
    [MulAction G V] {t v k : ℕ} {B : Finset (Finset V)} :
    B.IsFreeInvariantTPacking G t v k ↔
      B.IsTPacking t v k ∧ B.IsInvariant G ∧ ∀ β ∈ B, MulAction.stabilizer G β = ⊥ := Iff.rfl

/-- The empty family `∅` is a free `G`-invariant `t`-`(v, k, 1)`-packing when `card V = v`. -/
lemma isFreeInvariantTPacking_empty (G : Type*) [Group G] {V : Type*} [Fintype V] [DecidableEq V]
    [MulAction G V] {t v k : ℕ} (hv : Fintype.card V = v) :
    (∅ : Finset (Finset V)).IsFreeInvariantTPacking G t v k :=
  ⟨isTPacking_empty hv, isInvariant_empty G, fun _ h ↦ False.elim (notMem_empty _ h)⟩

private lemma stabilizer_subMulAction_eq_bot {G : Type*} [Group G] {V : Type*} [DecidableEq V]
    [MulAction G V] {F : Finset (Finset V)} (hF : F.IsInvariant G)
    (hfree : ∀ β ∈ F, MulAction.stabilizer G β = ⊥) (β : hF.subMulAction) :
    MulAction.stabilizer G β = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦ ?_
  have hg' : g ∈ MulAction.stabilizer G β.val := by
    rw [MulAction.mem_stabilizer_iff] at hg ⊢; exact congrArg Subtype.val hg
  rwa [hfree β.val β.property, Subgroup.mem_bot] at hg'

section Projections

variable {G : Type*} [Group G] {V : Type*} [Fintype V] [DecidableEq V] [MulAction G V]
  {t v k : ℕ} {B : Finset (Finset V)}

/-- A free `G`-invariant `t`-`(v, k, 1)`-packing is a `t`-`(v, k, 1)`-packing. -/
lemma IsFreeInvariantTPacking.isTPacking (hB : B.IsFreeInvariantTPacking G t v k) :
    B.IsTPacking t v k := hB.1

/-- A free `G`-invariant `t`-`(v, k, 1)`-packing is `G`-invariant. -/
lemma IsFreeInvariantTPacking.isInvariant (hB : B.IsFreeInvariantTPacking G t v k) :
    B.IsInvariant G := hB.2.1

/-- Every block of a free `G`-invariant `t`-`(v, k, 1)`-packing has trivial stabilizer. -/
lemma IsFreeInvariantTPacking.stabilizer_eq_bot (hB : B.IsFreeInvariantTPacking G t v k)
    {β : Finset V} (hβ : β ∈ B) : MulAction.stabilizer G β = ⊥ := hB.2.2 β hβ

/-- The point carrier `V` of a free `G`-invariant `t`-`(v, k, 1)`-packing has cardinality `v`. -/
lemma IsFreeInvariantTPacking.card_ground (hB : B.IsFreeInvariantTPacking G t v k) :
    Fintype.card V = v := hB.isTPacking.card_ground

/-- Every block of a free `G`-invariant `t`-`(v, k, 1)`-packing has cardinality `k`. -/
lemma IsFreeInvariantTPacking.card_block (hB : B.IsFreeInvariantTPacking G t v k)
    {β : Finset V} (hβ : β ∈ B) : #β = k := hB.isTPacking.card_block hβ

/-- Translating a block of a free `G`-invariant `t`-`(v, k, 1)`-packing stays in `B`. -/
lemma IsFreeInvariantTPacking.smul_mem (hB : B.IsFreeInvariantTPacking G t v k) (g : G)
    {β : Finset V} (hβ : β ∈ B) : g • β ∈ B := hB.isInvariant.smul_mem g hβ

/-- Rewriting the ground-set cardinality parameter of `Finset.IsFreeInvariantTPacking`. -/
lemma IsFreeInvariantTPacking.of_card_ground_eq {v' : ℕ}
    (hB : B.IsFreeInvariantTPacking G t v k) (hv : v = v') :
    B.IsFreeInvariantTPacking G t v' k := hv ▸ hB

/-- Orbit decomposition of a free `G`-invariant `t`-`(v, k, 1)`-packing `B`:
`#B = Nat.card G * Nat.card (MulAction.orbitRel.Quotient G hB.isInvariant.subMulAction)`. -/
theorem IsFreeInvariantTPacking.card_eq_mul_card_orbits
    (hB : B.IsFreeInvariantTPacking G t v k) :
    #B = Nat.card G * Nat.card (MulAction.orbitRel.Quotient G hB.isInvariant.subMulAction) := by
  have heq := MulAction.selfEquivOrbitsQuotientProd
    (stabilizer_subMulAction_eq_bot hB.isInvariant hB.2.2)
  rw [← hB.isInvariant.natCard_subMulAction, Nat.card_congr heq, Nat.card_prod, mul_comm]

/-- In any free `G`-invariant `t`-`(v, k, 1)`-packing `B`, `Nat.card G ∣ #B`. -/
theorem IsFreeInvariantTPacking.natCard_dvd_card (hB : B.IsFreeInvariantTPacking G t v k) :
    Nat.card G ∣ #B :=
  ⟨Nat.card (MulAction.orbitRel.Quotient G hB.isInvariant.subMulAction),
    hB.card_eq_mul_card_orbits⟩

/-- In any free `G`-invariant `t`-`(v, k, 1)`-packing `B`, `∃ q, #B = Nat.card G * q`. -/
theorem IsFreeInvariantTPacking.exists_card_eq_mul (hB : B.IsFreeInvariantTPacking G t v k) :
    ∃ q : ℕ, #B = Nat.card G * q := hB.natCard_dvd_card

end Projections

/-- Maximum block count in a free `G`-invariant `t`-`(Fintype.card V, k, 1)`-packing in `F`. -/
noncomputable def freeInvariantPackingNumOn (G : Type*) [Group G] {V : Type*} [Fintype V]
    [DecidableEq V] [MulAction G V] (k t : ℕ) (F : Finset (Finset V)) : ℕ :=
  by classical
  exact (F.powerset.filter
    (fun B ↦ B.IsFreeInvariantTPacking G t (Fintype.card V) k)).sup card

/-- Definitional unfolding of `Finset.freeInvariantPackingNumOn`. -/
lemma freeInvariantPackingNumOn_def (G : Type*) [Group G] {V : Type*} [Fintype V] [DecidableEq V]
    [MulAction G V] (k t : ℕ) (F : Finset (Finset V)) :
    freeInvariantPackingNumOn G k t F =
      by classical
      exact (F.powerset.filter
        (fun B ↦ B.IsFreeInvariantTPacking G t (Fintype.card V) k)).sup card := rfl

/-- Maximum block count `P_G(v, k, t)` in a free `G`-invariant `t`-`(card V, k, 1)`-packing on
`V`. -/
noncomputable def freeInvariantPackingNum (G V : Type*) [Group G] [Fintype V] [DecidableEq V]
    [MulAction G V] (k t : ℕ) : ℕ :=
  freeInvariantPackingNumOn G k t ((univ : Finset V).powersetCard k)

/-- Definitional unfolding of `Finset.freeInvariantPackingNum`. -/
lemma freeInvariantPackingNum_def (G V : Type*) [Group G] [Fintype V] [DecidableEq V]
    [MulAction G V] (k t : ℕ) :
    freeInvariantPackingNum G V k t =
      freeInvariantPackingNumOn G k t ((univ : Finset V).powersetCard k) := rfl

/-- Relative free invariant packing number on `(univ : Finset V).powersetCard k` equals
`Finset.freeInvariantPackingNum G V k t`. -/
lemma freeInvariantPackingNumOn_powersetCard_univ (G V : Type*) [Group G] [Fintype V]
    [DecidableEq V] [MulAction G V] (k t : ℕ) :
    freeInvariantPackingNumOn G k t ((univ : Finset V).powersetCard k) =
      freeInvariantPackingNum G V k t := rfl

section FreePackingNumProps

/-- There exists a free `G`-invariant `t`-`(Fintype.card V, k, 1)`-packing `B ⊆ F` attaining
`Finset.freeInvariantPackingNumOn G k t F`. -/
theorem exists_isFreeInvariantTPacking_subset_card_eq (G : Type*) [Group G] {V : Type*}
    [Fintype V] [DecidableEq V] [MulAction G V] (k t : ℕ) (F : Finset (Finset V)) :
    ∃ B ⊆ F, B.IsFreeInvariantTPacking G t (Fintype.card V) k ∧
      #B = freeInvariantPackingNumOn G k t F := by
  classical
  let S := F.powerset.filter (fun B ↦ B.IsFreeInvariantTPacking G t (Fintype.card V) k)
  obtain ⟨B, hB, hsup⟩ := exists_mem_eq_sup S
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), isFreeInvariantTPacking_empty G rfl⟩⟩
    card
  rw [mem_filter, mem_powerset] at hB
  exact ⟨B, hB.1, hB.2, hsup.symm.trans (freeInvariantPackingNumOn_def G k t F).symm⟩

/-- There exists a free `G`-invariant `t`-`(Fintype.card V, k, 1)`-packing on `V` attaining
`Finset.freeInvariantPackingNum G V k t`. -/
theorem exists_isFreeInvariantTPacking_card_eq (G V : Type*) [Group G] [Fintype V] [DecidableEq V]
    [MulAction G V] (k t : ℕ) :
    ∃ B : Finset (Finset V), B.IsFreeInvariantTPacking G t (Fintype.card V) k ∧
      #B = freeInvariantPackingNum G V k t := by
  obtain ⟨B, -, hB, hcard⟩ :=
    exists_isFreeInvariantTPacking_subset_card_eq G k t ((univ : Finset V).powersetCard k)
  exact ⟨B, hB, hcard⟩

/-- Any free `G`-invariant `t`-`(Fintype.card V, k, 1)`-packing `B ⊆ F` satisfies
`#B ≤ freeInvariantPackingNumOn G k t F`. -/
theorem IsFreeInvariantTPacking.card_le_freeInvariantPackingNumOn {G : Type*} [Group G] {V : Type*}
    [Fintype V] [DecidableEq V] [MulAction G V] {t k : ℕ} {B F : Finset (Finset V)}
    (hB : B.IsFreeInvariantTPacking G t (Fintype.card V) k) (hsub : B ⊆ F) :
    #B ≤ freeInvariantPackingNumOn G k t F := by
  classical
  rw [freeInvariantPackingNumOn_def]
  exact le_sup (mem_filter.mpr ⟨mem_powerset.mpr hsub, hB⟩)

/-- Any free `G`-invariant `t`-`(Fintype.card V, k, 1)`-packing on `V` satisfies
`#B ≤ freeInvariantPackingNum G V k t`. -/
theorem IsFreeInvariantTPacking.card_le_freeInvariantPackingNum {G : Type*} [Group G] {V : Type*}
    [Fintype V] [DecidableEq V] [MulAction G V] {t k : ℕ} {B : Finset (Finset V)}
    (hB : B.IsFreeInvariantTPacking G t (Fintype.card V) k) :
    #B ≤ freeInvariantPackingNum G V k t :=
  hB.card_le_freeInvariantPackingNumOn fun _ hβ ↦
    mem_powersetCard.mpr ⟨subset_univ _, hB.card_block hβ⟩

/-- Relative free `G`-invariant packing number on `F` is bounded above by
`Finset.freeInvariantPackingNum G V k t`. -/
theorem freeInvariantPackingNumOn_le_freeInvariantPackingNum (G : Type*) [Group G] {V : Type*}
    [Fintype V] [DecidableEq V] [MulAction G V] (k t : ℕ) (F : Finset (Finset V)) :
    freeInvariantPackingNumOn G k t F ≤ freeInvariantPackingNum G V k t := by
  obtain ⟨B, -, hB, hcard⟩ := exists_isFreeInvariantTPacking_subset_card_eq G k t F
  exact hcard ▸ hB.card_le_freeInvariantPackingNum

/-- Every free `G`-invariant packing is a packing:
`freeInvariantPackingNum G V k t ≤ packingNum V k t`. -/
theorem freeInvariantPackingNum_le_packingNum (G V : Type*) [Group G] [Fintype V] [DecidableEq V]
    [MulAction G V] (k t : ℕ) : freeInvariantPackingNum G V k t ≤ packingNum V k t := by
  obtain ⟨B, hB, hcard⟩ := exists_isFreeInvariantTPacking_card_eq G V k t
  exact hcard ▸ hB.isTPacking.card_le_packingNum

/-- Binomial product upper bound on `Finset.freeInvariantPackingNum`. -/
theorem freeInvariantPackingNum_mul_choose_le (G V : Type*) [Group G] [Fintype V] [DecidableEq V]
    [MulAction G V] (k t : ℕ) :
    freeInvariantPackingNum G V k t * k.choose t ≤ (Fintype.card V).choose t :=
  (Nat.mul_le_mul_right _ (freeInvariantPackingNum_le_packingNum G V k t)).trans
    (packingNum_mul_choose_le V k t)

end FreePackingNumProps

end FreeInvariantPackings

end Finset

section EquivariantTransport

open Finset

namespace Equiv

variable {G G' V W : Type*} [Group G] [Group G'] [DecidableEq V] [DecidableEq W]
  [MulAction G V] [MulAction G' W]

private lemma map_smul_finset_of_map_smul (eG : G ≃* G') (eV : V ≃ W)
    (he : ∀ (g : G) (x : V), eV (g • x) = eG g • eV x) (g : G) (β : Finset V) :
    (g • β).map eV.toEmbedding = eG g • β.map eV.toEmbedding := by
  ext y; simp only [mem_map, Equiv.coe_toEmbedding, mem_smul_finset]
  exact ⟨fun ⟨_, ⟨x, hx, hax⟩, hay⟩ ↦ ⟨eV x, ⟨x, hx, rfl⟩, by rw [← he, hax, hay]⟩,
    fun ⟨_, ⟨x, hx, hbx⟩, hby⟩ ↦ ⟨g • x, ⟨x, hx, rfl⟩, by rw [he, hbx, hby]⟩⟩

private lemma stabilizer_map_finset_eq_bot_iff (eG : G ≃* G') (eV : V ≃ W)
    (he : ∀ (g : G) (x : V), eV (g • x) = eG g • eV x) (β : Finset V) :
    MulAction.stabilizer G' (β.map eV.toEmbedding) = ⊥ ↔ MulAction.stabilizer G β = ⊥ := by
  simp only [Subgroup.eq_bot_iff_forall, MulAction.mem_stabilizer_iff]
  refine ⟨fun h g hg ↦ eG.injective ((h (eG g)
      (by rw [← map_smul_finset_of_map_smul eG eV he, hg])).trans (map_one eG).symm),
    fun h g' hg' ↦ ?_⟩
  have hg : eG.symm g' • β = β := map_injective eV.toEmbedding
    (by rw [map_smul_finset_of_map_smul eG eV he, eG.apply_symm_apply, hg'])
  exact (eG.apply_symm_apply g').symm.trans (by rw [h (eG.symm g') hg, map_one])

/-- Transporting a block family along an equivariant bijection preserves `Finset.IsInvariant`. -/
theorem isInvariant_map_iff (eG : G ≃* G') (eV : V ≃ W)
    (he : ∀ (g : G) (x : V), eV (g • x) = eG g • eV x) {F : Finset (Finset V)} :
    (F.map (Finset.mapEmbedding eV.toEmbedding).toEmbedding).IsInvariant G' ↔
      F.IsInvariant G := by
  constructor
  · intro hF g β hβ
    have hmem := hF.smul_mem (eG g) (mem_map_of_mem _ hβ)
    simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, mem_map] at hmem
    rw [← map_smul_finset_of_map_smul eG eV he] at hmem
    rcases hmem with ⟨γ, hγ, hEq⟩; rwa [map_injective eV.toEmbedding hEq] at hγ
  · intro hF g' γ hγ; rcases mem_map.mp hγ with ⟨β, hβ, rfl⟩
    simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
    rw [← eG.apply_symm_apply g', ← map_smul_finset_of_map_smul eG eV he]
    exact mem_map_of_mem _ (hF.smul_mem (eG.symm g') hβ)

/-- Transporting a block family along an equivariant bijection preserves
`Finset.IsFreeInvariantTPacking`. -/
theorem isFreeInvariantTPacking_map_iff [Fintype V] [Fintype W] (eG : G ≃* G')
    (eV : V ≃ W) (he : ∀ (g : G) (x : V), eV (g • x) = eG g • eV x) {t v k : ℕ}
    {B : Finset (Finset V)} :
    (B.map (Finset.mapEmbedding eV.toEmbedding).toEmbedding).IsFreeInvariantTPacking G' t v k ↔
      B.IsFreeInvariantTPacking G t v k := by
  simp only [isFreeInvariantTPacking_iff, eV.isTPacking_map_iff, eV.isInvariant_map_iff eG he,
    mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun β _ ↦ stabilizer_map_finset_eq_bot_iff eG eV he β

end Equiv

end EquivariantTransport

namespace Finset

section EquivariantPackingNumCongr

variable {G G' V W : Type*} [Group G] [Group G'] [DecidableEq V] [DecidableEq W]
  [MulAction G V] [MulAction G' W]

omit [DecidableEq V] [DecidableEq W] in
private lemma map_smul_equiv_symm (eG : G ≃* G') (eV : V ≃ W)
    (he : ∀ (g : G) (x : V), eV (g • x) = eG g • eV x) (g' : G') (y : W) :
    eV.symm (g' • y) = eG.symm g' • eV.symm y := by
  apply eV.injective
  rw [eV.apply_symm_apply, he, eG.apply_symm_apply, eV.apply_symm_apply]

/-- Relative free `G`-invariant packing number `Finset.freeInvariantPackingNumOn` is preserved
under equivariant bijections `(eG : G ≃* G')`, `(eV : V ≃ W)`. -/
theorem freeInvariantPackingNumOn_congr [Fintype V] [Fintype W] (eG : G ≃* G') (eV : V ≃ W)
    (he : ∀ (g : G) (x : V), eV (g • x) = eG g • eV x) (k t : ℕ) (F : Finset (Finset V)) :
    freeInvariantPackingNumOn G' k t (F.map (Finset.mapEmbedding eV.toEmbedding).toEmbedding) =
      freeInvariantPackingNumOn G k t F := by
  refine le_antisymm ?_ ?_
  · obtain ⟨B', hB'sub, hB', hcard⟩ := exists_isFreeInvariantTPacking_subset_card_eq G' k t
      (F.map (Finset.mapEmbedding eV.toEmbedding).toEmbedding)
    let B := B'.map (Finset.mapEmbedding eV.symm.toEmbedding).toEmbedding
    have hBsub : B ⊆ F := fun β hβ ↦ by
      rcases mem_map.mp hβ with ⟨γ, hγ, rfl⟩
      rcases mem_map.mp (hB'sub hγ) with ⟨β₀, hβ₀, rfl⟩
      simpa only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, ← Equiv.finsetCongr_apply,
        ← Equiv.finsetCongr_symm, eV.finsetCongr.symm_apply_apply] using hβ₀
    have hB : B.IsFreeInvariantTPacking G t (Fintype.card V) k := by
      rw [eV.symm.isFreeInvariantTPacking_map_iff eG.symm (map_smul_equiv_symm eG eV he)]
      rwa [Fintype.card_congr eV]
    exact hcard ▸ (card_map _ : #B = #B') ▸ hB.card_le_freeInvariantPackingNumOn hBsub
  · obtain ⟨B, hBsub, hB, hcard⟩ := exists_isFreeInvariantTPacking_subset_card_eq G k t F
    let B' := B.map (Finset.mapEmbedding eV.toEmbedding).toEmbedding
    have hB' : B'.IsFreeInvariantTPacking G' t (Fintype.card W) k := by
      rw [eV.isFreeInvariantTPacking_map_iff eG he, ← Fintype.card_congr eV]; exact hB
    exact hcard ▸ (card_map _ : #B' = #B) ▸
      hB'.card_le_freeInvariantPackingNumOn (map_subset_map.mpr hBsub)

/-- The free `G`-invariant packing number `Finset.freeInvariantPackingNum` is invariant under
equivariant bijections `(eG : G ≃* G')`, `(eV : V ≃ W)`. -/
theorem freeInvariantPackingNum_congr [Fintype V] [Fintype W] (eG : G ≃* G') (eV : V ≃ W)
    (he : ∀ (g : G) (x : V), eV (g • x) = eG g • eV x) (k t : ℕ) :
    freeInvariantPackingNum G' W k t = freeInvariantPackingNum G V k t := by
  have huniv : ((univ : Finset V).powersetCard k).map
      (Finset.mapEmbedding eV.toEmbedding).toEmbedding = (univ : Finset W).powersetCard k := by
    ext γ; simp only [mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply, mem_powersetCard,
      subset_univ, true_and]
    refine ⟨fun ⟨β, hβ, hEq⟩ ↦ hEq ▸ by simpa using hβ, fun hγ ↦ ⟨γ.map eV.symm.toEmbedding,
      by simpa using hγ, by simpa only [← Equiv.finsetCongr_apply, ← Equiv.finsetCongr_symm] using
        eV.finsetCongr.apply_symm_apply γ⟩⟩
  rw [freeInvariantPackingNum_def, freeInvariantPackingNum_def, ← huniv]
  exact freeInvariantPackingNumOn_congr eG eV he k t ((univ : Finset V).powersetCard k)

end EquivariantPackingNumCongr

end Finset

namespace MulAction

section NonFreeSubsetCount

open Finset

/-- The number `MulAction.nonFreeSubsetCount G V t` (written $\nu_t(G)$) of `t`-element subsets
`T ⊆ V` whose setwise stabilizer `MulAction.stabilizer G T` is nontrivial. -/
noncomputable def nonFreeSubsetCount (G V : Type*) [Group G] [Fintype V] [DecidableEq V]
    [MulAction G V] (t : ℕ) : ℕ :=
  by classical
  exact (((univ : Finset V).powersetCard t).filter (fun T ↦ MulAction.stabilizer G T ≠ ⊥)).card

/-- Definitional unfolding of `MulAction.nonFreeSubsetCount`. -/
lemma nonFreeSubsetCount_def (G V : Type*) [Group G] [Fintype V] [DecidableEq V] [MulAction G V]
    (t : ℕ) :
    nonFreeSubsetCount G V t =
      by classical
      exact (((univ : Finset V).powersetCard t).filter
        (fun T ↦ MulAction.stabilizer G T ≠ ⊥)).card := rfl

/-- The number of non-free `t`-subsets of `V` is at most `(Fintype.card V).choose t`. -/
theorem nonFreeSubsetCount_le_choose (G V : Type*) [Group G] [Fintype V] [DecidableEq V]
    [MulAction G V] (t : ℕ) : nonFreeSubsetCount G V t ≤ (Fintype.card V).choose t := by
  classical
  rw [nonFreeSubsetCount_def]
  exact (card_filter_le _ _).trans (by rw [card_powersetCard, card_univ])

/-- For a subsingleton group `G`, `MulAction.nonFreeSubsetCount G V t = 0`. -/
theorem nonFreeSubsetCount_of_subsingleton (G V : Type*) [Group G] [Subsingleton G] [Fintype V]
    [DecidableEq V] [MulAction G V] (t : ℕ) : nonFreeSubsetCount G V t = 0 := by
  simp [nonFreeSubsetCount_def, Subgroup.eq_bot_of_subsingleton]

/-- For the trivial subgroup `⊥ : Subgroup G`,
`MulAction.nonFreeSubsetCount (⊥ : Subgroup G) V t = 0`. -/
theorem nonFreeSubsetCount_bot {G : Type*} [Group G] (V : Type*) [Fintype V] [DecidableEq V]
    [MulAction G V] (t : ℕ) : nonFreeSubsetCount (⊥ : Subgroup G) V t = 0 :=
  nonFreeSubsetCount_of_subsingleton (⊥ : Subgroup G) V t

end NonFreeSubsetCount

end MulAction

namespace Finset

section NonFreeObstruction

/-- Every `t`-element subset contained in a block of a free `G`-invariant `t`-`(v, k, 1)`-packing
has trivial stabilizer in `G`. -/
theorem IsFreeInvariantTPacking.stabilizer_subset_eq_bot {G V : Type*} [Group G] [Fintype V]
    [DecidableEq V] [MulAction G V] {t v k : ℕ} {B : Finset (Finset V)}
    (hB : B.IsFreeInvariantTPacking G t v k) {β T : Finset V} (hβ : β ∈ B) (hTβ : T ⊆ β)
    (hT : #T = t) : MulAction.stabilizer G T = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦ ?_
  rw [MulAction.mem_stabilizer_iff] at hg
  have hTgb : T ⊆ g • β := hg ▸ smul_finset_subset_smul_finset_iff.mpr hTβ
  have hpair : {β, g • β} ⊆ B.filter (T ⊆ ·) := fun γ hγ ↦ by
    simp only [mem_insert, mem_singleton] at hγ
    rcases hγ with rfl | rfl
    · exact mem_filter.mpr ⟨hβ, hTβ⟩
    · exact mem_filter.mpr ⟨hB.smul_mem g hβ, hTgb⟩
  have hle : #(B.filter (T ⊆ ·)) ≤ 1 := hB.isTPacking.card_filter_subset_le hT
  have heq : g • β = β := by
    by_contra hne
    have h2 : 2 ≤ #(B.filter (T ⊆ ·)) :=
      (card_pair fun heq ↦ hne heq.symm).symm ▸ card_le_card hpair
    omega
  rwa [← Subgroup.mem_bot, ← hB.stabilizer_eq_bot hβ, MulAction.mem_stabilizer_iff]

/-- In any free `G`-invariant `t`-`(v, k, 1)`-packing `B`,
`#B * k.choose t ≤ v.choose t - MulAction.nonFreeSubsetCount G V t`. -/
theorem IsFreeInvariantTPacking.card_mul_choose_le_sub_nonFree {G V : Type*} [Group G] [Fintype V]
    [DecidableEq V] [MulAction G V] {t v k : ℕ} {B : Finset (Finset V)}
    (hB : B.IsFreeInvariantTPacking G t v k) :
    #B * k.choose t ≤ v.choose t - MulAction.nonFreeSubsetCount G V t := by
  classical
  let freeS := ((univ : Finset V).powersetCard t).filter (fun T ↦ MulAction.stabilizer G T = ⊥)
  have hle := card_mul_choose_le_of_isTPacking hB.isTPacking (S := freeS)
    (fun T hT ↦ (mem_powersetCard.mp (mem_filter.mp hT).1).2)
    (fun β hβ T hT ↦ by
      rw [mem_powersetCard] at hT
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ T, hT.2⟩,
        hB.stabilizer_subset_eq_bot hβ hT.1 hT.2⟩)
  have hsplit : #freeS + MulAction.nonFreeSubsetCount G V t = v.choose t := by
    rw [MulAction.nonFreeSubsetCount_def]
    simpa only [freeS, ne_eq, card_powersetCard, card_univ, hB.card_ground] using
      card_filter_add_card_filter_not (fun T : Finset V ↦ MulAction.stabilizer G T = ⊥)
        (s := (univ : Finset V).powersetCard t)
  omega

/-- Non-free subset upper bound on `Finset.freeInvariantPackingNum`:
`freeInvariantPackingNum G V k t * k.choose t ≤ (card V).choose t - nonFreeSubsetCount G V t`. -/
theorem freeInvariantPackingNum_mul_choose_le_sub_nonFree (G V : Type*) [Group G] [Fintype V]
    [DecidableEq V] [MulAction G V] (k t : ℕ) :
    freeInvariantPackingNum G V k t * k.choose t ≤
      (Fintype.card V).choose t - MulAction.nonFreeSubsetCount G V t := by
  obtain ⟨B, hB, hcard⟩ := exists_isFreeInvariantTPacking_card_eq G V k t
  exact hcard ▸ hB.card_mul_choose_le_sub_nonFree

/-- Real quotient form of the non-free subset upper bound when `t ≤ k`. -/
theorem freeInvariantPackingNum_le_sub_nonFree_div (G V : Type*) [Group G] [Fintype V]
    [DecidableEq V] [MulAction G V] {k t : ℕ} (htk : t ≤ k) :
    (freeInvariantPackingNum G V k t : ℝ) ≤
      (((Fintype.card V).choose t : ℝ) - (MulAction.nonFreeSubsetCount G V t : ℝ)) /
        (k.choose t : ℝ) := by
  refine (le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos htk))).mpr ?_
  have hreal : ((freeInvariantPackingNum G V k t * k.choose t : ℕ) : ℝ) ≤
      (((Fintype.card V).choose t - MulAction.nonFreeSubsetCount G V t : ℕ) : ℝ) := by
    exact_mod_cast freeInvariantPackingNum_mul_choose_le_sub_nonFree G V k t
  rwa [Nat.cast_mul, Nat.cast_sub (MulAction.nonFreeSubsetCount_le_choose G V t)] at hreal

end NonFreeObstruction

section FinFourWitnesses

/-- Positive `IsTPacking` witness on `Fin 4`: `{{0, 1}, {2, 3}}` is a `1`-`(4, 2, 1)`-packing. -/
theorem isTPacking_disjointPairs_fin_four :
    ({({0, 1} : Finset (Fin 4)), {2, 3}} : Finset (Finset (Fin 4))).IsTPacking 1 4 2 := by
  rw [isTPacking_iff_pairwise_inter_card_lt]
  refine ⟨by simp, by decide, fun β₁ h₁ β₂ h₂ hne ↦ ?_⟩
  revert β₁ β₂ h₁ h₂ hne; decide

/-- Negative `IsTPacking` witness on `Fin 4`: `{{0, 1}, {0, 2}}` is not a `1`-`(4, 2, 1)`-packing.
-/
theorem not_isTPacking_intersectingPairs_fin_four :
    ¬ ({({0, 1} : Finset (Fin 4)), {0, 2}} : Finset (Finset (Fin 4))).IsTPacking 1 4 2 := by
  rw [isTPacking_iff_pairwise_inter_card_lt]
  rintro ⟨-, -, hpair⟩
  have hlt := hpair (by simp) (by simp) (by decide : ({0, 1} : Finset (Fin 4)) ≠ {0, 2})
  revert hlt; decide

/-- Exact packing number `packingNum (Fin 4) 2 1 = 2`. -/
theorem packingNum_fin_four_two_one : packingNum (Fin 4) 2 1 = 2 := by
  refine le_antisymm ?_ ?_
  · have h := packingNum_mul_choose_le (Fin 4) 2 1
    simp only [Fintype.card_fin, Nat.choose_one_right] at h; omega
  · have hcard : #({({0, 1} : Finset (Fin 4)), {2, 3}} : Finset (Finset (Fin 4))) = 2 := by decide
    exact hcard ▸ isTPacking_disjointPairs_fin_four.card_le_packingNum

/-- Exact packing number `packingNum (Fin 4) 2 2 = 6`. -/
theorem packingNum_fin_four_two_two : packingNum (Fin 4) 2 2 = 6 := by
  rw [packingNum_self_eq_choose, Fintype.card_fin]; decide

end FinFourWitnesses

end Finset
