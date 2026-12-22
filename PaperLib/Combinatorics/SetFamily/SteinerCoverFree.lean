module

public import PaperLib.Combinatorics.BlockDesign.TDesign
public import PaperLib.Combinatorics.SetFamily.CoverFree
public import Mathlib.Data.Finset.Slice

import PaperLib.Combinatorics.BlockDesign.SteinerTriple
import Mathlib.Tactic.Positivity

/-!
# Steiner Systems on Ground Subsets and Even Uniform `2`-Cover-Free Weight Bound

This module develops Steiner systems on finite ground subsets (`Finset.IsSteinerSystemOn`) and on
finite types (`Finset.IsSteinerSystem`), bridges them to combinatorial `t`-designs
(`Finset.IsTDesign`), establishes the `3`-member union characterization and cone/augmentation
invariance of uniform `2`-cover-free set families (`Finset.IsCoverFree 2 ℱ`), proves the star bound
and equality characterization for `2`-uniform `2`-cover-free families (`t = 1`), and proves the
Erdős–Frankl–Füredi weight double-counting bound and tight-family degree/privateness/intersection
equations for `(2 * t)`-uniform `2`-cover-free families (`t ≥ 2`, `2 * t + 1 < n`).

## Main declarations

- `Finset.IsSteinerSystemOn`, `Finset.isSteinerSystemOn_def`, `Finset.isSteinerSystemOn_iff`,
  `Finset.IsSteinerSystem`, `Finset.isSteinerSystem_def`, `Finset.isSteinerSystem_iff`,
  `Finset.isSteinerSystem_iff_isTDesign`, `Finset.isSteinerSystemOn_univ_iff`,
  `Finset.isSteinerSystemOn_self_iff`, `Finset.isSteinerSystemOn_powersetCard_self`,
  `Finset.IsSteinerSystemOn.le_card_of_le`,
  `Finset.IsSteinerSystemOn.card_filter_subset_mul_choose_eq`,
  `Finset.IsSteinerSystemOn.card_mul_choose_eq`, `Finset.IsSteinerSystemOn.card_eq_choose_div`,
  `Finset.IsSteinerSystemOn.card_inter_lt`, `Finset.IsSteinerSystem.card_mul_choose_eq`,
  `Finset.IsSteinerSystem.card_eq_choose_div`, `Finset.IsSteinerSystem.card_inter_lt`,
  `Finset.isSteinerSystemOn_map_embedding_iff`, `Equiv.isSteinerSystemOn_map_iff`,
  `Equiv.isSteinerSystem_map_iff`: Steiner systems on finite ground subsets `U : Finset α` and
  ambient `[Fintype α]`, bridge to `Finset.IsTDesign`, block-counting identities, pairwise
  intersection bound, and embedding/equivalence transport.
- `Finset.isCoverFree_two_iff_of_uniform`, `Finset.IsSteinerSystemOn.isCoverFree_two`,
  `Finset.IsSteinerSystem.isCoverFree_two`, `Finset.isCoverFree_image_insert_iff`,
  `Finset.isCoverFree_two_image_insert_iff_of_subset_powersetCard`,
  `Finset.IsSteinerSystemOn.isCoverFree_two_image_insert`: `3`-member union characterization of
  uniform `2`-cover-free families, `2`-cover-freeness of `S(t, 2t - 1, v)` Steiner systems, and
  cone/augmentation invariance.
- `Finset.card_le_pred_and_eq_of_two_uniform_isCoverFree_two`: star bound and equality rigidity for
  `2`-uniform `2`-cover-free families (`t = 1`).
- `Finset.card_mul_choose_le_and_tight_of_even_isCoverFree_two`: Erdős–Frankl–Füredi weight
  double-counting bound `#ℱ * (2 * t - 1).choose t ≤ (n - 1).choose t` and tight-family degree,
  privateness, and pairwise intersection (`#(F₁ ∩ F₂) ≤ t`) equations for `(2 * t)`-uniform
  `2`-cover-free families (`t ≥ 2`, `2 * t + 1 < n`).
- `Finset.exists_nontrivial_isSteinerSystemOn`, `Finset.exists_nontrivial_not_isSteinerSystemOn`,
  `Finset.exists_nontrivial_isSteinerSystem`, `Finset.exists_nontrivial_not_isSteinerSystem`:
  `[Nontrivial]` positive and negative witnesses for `Finset.IsSteinerSystemOn` and
  `Finset.IsSteinerSystem`.

## References

* Yunjing Shan, Junling Zhou, *On cover-free families of finite vector spaces*, arXiv:2407.20614
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Finset

/-! ### 1. Steiner Systems on Finite Ground Subsets -/

section SteinerSystemOn

variable {α β : Type*}

/-- A finite family `𝒮 : Finset (Finset α)` is a *Steiner system* `S(t, k, #U)` on the finite
ground subset `U : Finset α` if every block `S ∈ 𝒮` satisfies `S ⊆ U` and `#S = k`, and every
`t`-element subset `T ⊆ U` is contained in a unique block of `𝒮`. -/
def IsSteinerSystemOn (t k : ℕ) (U : Finset α) (𝒮 : Finset (Finset α)) : Prop :=
  (∀ S ∈ 𝒮, S ⊆ U ∧ #S = k) ∧ ∀ T : Finset α, T ⊆ U → #T = t → ∃! S, S ∈ 𝒮 ∧ T ⊆ S

/-- Definitional unfolding of `Finset.IsSteinerSystemOn`. -/
theorem isSteinerSystemOn_def (t k : ℕ) (U : Finset α) (𝒮 : Finset (Finset α)) :
    IsSteinerSystemOn t k U 𝒮 ↔
      (∀ S ∈ 𝒮, S ⊆ U ∧ #S = k) ∧ ∀ T : Finset α, T ⊆ U → #T = t → ∃! S, S ∈ 𝒮 ∧ T ⊆ S :=
  Iff.rfl

/-- Filter-cardinality characterization of `Finset.IsSteinerSystemOn`. -/
@[simp, grind =]
theorem isSteinerSystemOn_iff [DecidableEq α] {t k : ℕ} {U : Finset α} {𝒮 : Finset (Finset α)} :
    IsSteinerSystemOn t k U 𝒮 ↔
      (∀ S ∈ 𝒮, S ⊆ U ∧ #S = k) ∧ ∀ T : Finset α, T ⊆ U → #T = t → #(𝒮.filter (T ⊆ ·)) = 1 := by
  rw [isSteinerSystemOn_def]
  refine and_congr_right fun _ ↦ forall₃_congr fun T _ _ ↦ ?_
  rw [card_eq_one]
  refine ⟨fun ⟨S, ⟨hS, hTS⟩, huniq⟩ ↦ ⟨S, eq_singleton_iff_unique_mem.mpr
    ⟨mem_filter.mpr ⟨hS, hTS⟩, fun S' hS' ↦ huniq S' (mem_filter.mp hS')⟩⟩,
    fun ⟨S, hSing⟩ ↦ ?_⟩
  obtain ⟨hmem, huniq⟩ := eq_singleton_iff_unique_mem.mp hSing
  exact ⟨S, mem_filter.mp hmem, fun S' hS' ↦ huniq S' (mem_filter.mpr hS')⟩

/-- Every block of a Steiner system on `U` is contained in `U`. -/
theorem IsSteinerSystemOn.subset_ground {t k : ℕ} {U : Finset α} {𝒮 : Finset (Finset α)}
    (h : IsSteinerSystemOn t k U 𝒮) {S : Finset α} (hS : S ∈ 𝒮) : S ⊆ U := (h.1 S hS).1

/-- Every block of a Steiner system `S(t, k, #U)` has cardinality `k`. -/
theorem IsSteinerSystemOn.card_eq {t k : ℕ} {U : Finset α} {𝒮 : Finset (Finset α)}
    (h : IsSteinerSystemOn t k U 𝒮) {S : Finset α} (hS : S ∈ 𝒮) : #S = k := (h.1 S hS).2

/-- The underlying set of a Steiner system `S(t, k, #U)` is `k`-uniform (`Set.Sized k`). -/
theorem IsSteinerSystemOn.sized {t k : ℕ} {U : Finset α} {𝒮 : Finset (Finset α)}
    (h : IsSteinerSystemOn t k U 𝒮) : (𝒮 : Set (Finset α)).Sized k := fun _ hS ↦ h.card_eq hS

/-- Every Steiner system `S(t, k, #U)` on `U` is a subfamily of `U.powersetCard k`. -/
theorem IsSteinerSystemOn.subset_powersetCard {t k : ℕ} {U : Finset α}
    {𝒮 : Finset (Finset α)} (h : IsSteinerSystemOn t k U 𝒮) : 𝒮 ⊆ U.powersetCard k :=
  fun S hS ↦ mem_powersetCard.mpr (h.1 S hS)

/-- Every `t`-element subset `T ⊆ U` lies in exactly one block of `𝒮`. -/
theorem IsSteinerSystemOn.card_filter_subset_eq [DecidableEq α] {t k : ℕ} {U : Finset α}
    {𝒮 : Finset (Finset α)} (h : IsSteinerSystemOn t k U 𝒮) {T : Finset α} (hTU : T ⊆ U)
    (hT : #T = t) : #(𝒮.filter (T ⊆ ·)) = 1 := (isSteinerSystemOn_iff.mp h).2 T hTU hT

/-- On a finite type `α`, a Steiner system on `Finset.univ` is equivalently a
`t`-`(Fintype.card α, k, 1)`-design (`Finset.IsTDesign`). -/
theorem isSteinerSystemOn_univ_iff [Fintype α] {t k : ℕ} {𝒮 : Finset (Finset α)} :
    IsSteinerSystemOn t k Finset.univ 𝒮 ↔ 𝒮.IsTDesign t (Fintype.card α) k 1 := by
  classical
  rw [isSteinerSystemOn_iff, isTDesign_iff]; simp [subset_univ]

/-- A finite family `𝒮 : Finset (Finset α)` on a finite type `α` is a *Steiner system*
`S(t, k, Fintype.card α)` if it is a Steiner system on `Finset.univ` (every block `S ∈ 𝒮` has
`#S = k`, and every `t`-element subset `T : Finset α` lies in a unique block of `𝒮`). -/
def IsSteinerSystem [Fintype α] (t k : ℕ) (𝒮 : Finset (Finset α)) : Prop :=
  IsSteinerSystemOn t k Finset.univ 𝒮

/-- Definitional unfolding of `Finset.IsSteinerSystem` as `IsSteinerSystemOn t k Finset.univ`. -/
theorem isSteinerSystem_def [Fintype α] (t k : ℕ) (𝒮 : Finset (Finset α)) :
    IsSteinerSystem t k 𝒮 ↔ IsSteinerSystemOn t k Finset.univ 𝒮 :=
  Iff.rfl

/-- Explicit filter-cardinality characterization of `Finset.IsSteinerSystem`. -/
@[simp, grind =]
theorem isSteinerSystem_iff [Fintype α] [DecidableEq α] {t k : ℕ} {𝒮 : Finset (Finset α)} :
    IsSteinerSystem t k 𝒮 ↔
      (∀ S ∈ 𝒮, #S = k) ∧ ∀ T : Finset α, #T = t → #(𝒮.filter (T ⊆ ·)) = 1 := by
  simp [isSteinerSystem_def, subset_univ]

/-- Bridge between `Finset.IsSteinerSystem` and `Finset.IsTDesign` with replication index `1`. -/
theorem isSteinerSystem_iff_isTDesign [Fintype α] {t k : ℕ} {𝒮 : Finset (Finset α)} :
    IsSteinerSystem t k 𝒮 ↔ 𝒮.IsTDesign t (Fintype.card α) k 1 :=
  isSteinerSystemOn_univ_iff

/-- Every block of an ambient Steiner system `S(t, k, Fintype.card α)` has cardinality `k`. -/
theorem IsSteinerSystem.card_eq [Fintype α] {t k : ℕ} {𝒮 : Finset (Finset α)}
    (h : IsSteinerSystem t k 𝒮) {S : Finset α} (hS : S ∈ 𝒮) : #S = k :=
  IsSteinerSystemOn.card_eq h hS

/-- The underlying set of an ambient Steiner system `S(t, k, Fintype.card α)` is `k`-uniform. -/
theorem IsSteinerSystem.sized [Fintype α] {t k : ℕ} {𝒮 : Finset (Finset α)}
    (h : IsSteinerSystem t k 𝒮) : (𝒮 : Set (Finset α)).Sized k :=
  IsSteinerSystemOn.sized h

/-- Characterization of degenerate `k = t` Steiner systems: `IsSteinerSystemOn t t U 𝒮` holds iff
`𝒮 = U.powersetCard t`. -/
theorem isSteinerSystemOn_self_iff {t : ℕ} {U : Finset α} {𝒮 : Finset (Finset α)} :
    IsSteinerSystemOn t t U 𝒮 ↔ 𝒮 = U.powersetCard t := by
  classical
  rw [isSteinerSystemOn_iff]
  refine ⟨fun ⟨hsub, hcov⟩ ↦ Subset.antisymm (fun S hS ↦ mem_powersetCard.mpr (hsub S hS))
    fun T hT ↦ ?_, ?_⟩
  · obtain ⟨hTU, hTcard⟩ := mem_powersetCard.mp hT
    obtain ⟨S, hS⟩ := card_pos.mp (by rw [hcov T hTU hTcard]; omega)
    obtain ⟨hS𝒮, hTS⟩ := mem_filter.mp hS
    rwa [eq_of_subset_of_card_le hTS (by rw [(hsub S hS𝒮).2, hTcard])]
  · rintro rfl
    refine ⟨fun S hS ↦ mem_powersetCard.mp hS, fun T hTU hT ↦ ?_⟩
    have heq : (U.powersetCard t).filter (T ⊆ ·) = {T} := by
      ext S; simp only [mem_filter, mem_powersetCard, mem_singleton]
      exact ⟨fun ⟨⟨_, hSc⟩, hTS⟩ ↦ (eq_of_subset_of_card_le hTS (by omega)).symm,
        fun hST ↦ ⟨⟨hST ▸ hTU, hST ▸ hT⟩, hST ▸ Subset.rfl⟩⟩
    rw [heq, card_singleton]

/-- For every `U : Finset α` and `t : ℕ`, `U.powersetCard t` is a Steiner system `S(t, t, #U)`. -/
theorem isSteinerSystemOn_powersetCard_self (t : ℕ) (U : Finset α) :
    IsSteinerSystemOn t t U (U.powersetCard t) :=
  isSteinerSystemOn_self_iff.mpr rfl

/-- Any Steiner system on `U` with `t ≤ #U` is nonempty and satisfies `t ≤ k` and `k ≤ #U`. -/
theorem IsSteinerSystemOn.le_of_le_card {t k : ℕ} {U : Finset α} {𝒮 : Finset (Finset α)}
    (h : IsSteinerSystemOn t k U 𝒮) (htU : t ≤ #U) : 𝒮.Nonempty ∧ t ≤ k ∧ k ≤ #U := by
  classical
  obtain ⟨T, hTU, hT⟩ := exists_subset_card_eq htU
  obtain ⟨S, hS⟩ := card_pos.mp (by rw [h.card_filter_subset_eq hTU hT]; omega)
  obtain ⟨hS𝒮, hTS⟩ := mem_filter.mp hS
  exact ⟨⟨S, hS𝒮⟩, hT ▸ h.card_eq hS𝒮 ▸ card_le_card hTS,
    h.card_eq hS𝒮 ▸ card_le_card (h.subset_ground hS𝒮)⟩

/-- Any Steiner system on `U` with `t ≤ #U` is nonempty. -/
theorem IsSteinerSystemOn.nonempty {t k : ℕ} {U : Finset α} {𝒮 : Finset (Finset α)}
    (h : IsSteinerSystemOn t k U 𝒮) (htU : t ≤ #U) : 𝒮.Nonempty := (h.le_of_le_card htU).1

/-- In any Steiner system `S(t, k, #U)` with `t ≤ #U`, `k ≤ #U`. -/
theorem IsSteinerSystemOn.le_card_of_le {t k : ℕ} {U : Finset α} {𝒮 : Finset (Finset α)}
    (h : IsSteinerSystemOn t k U 𝒮) (htU : t ≤ #U) : k ≤ #U := (h.le_of_le_card htU).2.2

/-- Subdesign double-counting identity on `U`: for any `A ⊆ U` with `#A ≤ t`,
`#(𝒮.filter (A ⊆ ·)) * (k - #A).choose (t - #A) = (#U - #A).choose (t - #A)`. -/
theorem IsSteinerSystemOn.card_filter_subset_mul_choose_eq [DecidableEq α] {t k : ℕ}
    {U : Finset α} {𝒮 : Finset (Finset α)} (h : IsSteinerSystemOn t k U 𝒮) {A : Finset α}
    (hAU : A ⊆ U) (hAt : #A ≤ t) :
    #(𝒮.filter (A ⊆ ·)) * (k - #A).choose (t - #A) = (#U - #A).choose (t - #A) := by
  have hsum1 : ∑ T ∈ (U.powersetCard t).filter (A ⊆ ·), #(𝒮.filter (T ⊆ ·)) =
      (#U - #A).choose (t - #A) := by
    calc ∑ T ∈ (U.powersetCard t).filter (A ⊆ ·), #(𝒮.filter (T ⊆ ·))
        = ∑ _T ∈ (U.powersetCard t).filter (A ⊆ ·), 1 := sum_congr rfl fun T hT ↦
            h.card_filter_subset_eq (mem_powersetCard.mp (mem_filter.mp hT).1).1
              (mem_powersetCard.mp (mem_filter.mp hT).1).2
      _ = #((U.powersetCard t).filter (A ⊆ ·)) := by simp
      _ = (#U - #A).choose (t - #A) := card_filter_powersetCard_subset A U t hAU hAt
  have hsum2 : ∑ T ∈ (U.powersetCard t).filter (A ⊆ ·), #(𝒮.filter (T ⊆ ·)) =
      #(𝒮.filter (A ⊆ ·)) * (k - #A).choose (t - #A) := by
    calc ∑ T ∈ (U.powersetCard t).filter (A ⊆ ·), #(𝒮.filter (T ⊆ ·))
        = ∑ T ∈ (U.powersetCard t).filter (A ⊆ ·), ∑ S ∈ 𝒮, if T ⊆ S then 1 else 0 :=
          sum_congr rfl fun _ _ ↦ card_filter _ _
      _ = ∑ S ∈ 𝒮, ∑ T ∈ (U.powersetCard t).filter (A ⊆ ·), if T ⊆ S then 1 else 0 := sum_comm
      _ = ∑ S ∈ 𝒮, #(((U.powersetCard t).filter (A ⊆ ·)).filter (· ⊆ S)) :=
          sum_congr rfl fun _ _ ↦ (card_filter _ _).symm
      _ = ∑ S ∈ 𝒮.filter (A ⊆ ·), #(((U.powersetCard t).filter (A ⊆ ·)).filter (· ⊆ S)) := by
          symm; refine sum_subset (filter_subset _ 𝒮) fun S hS hnot ↦ ?_
          rw [mem_filter, not_and] at hnot; rw [card_eq_zero, filter_eq_empty_iff]
          exact fun T hT hTS ↦ hnot hS ((mem_filter.mp hT).2.trans hTS)
      _ = ∑ _S ∈ 𝒮.filter (A ⊆ ·), (k - #A).choose (t - #A) := sum_congr rfl fun S hS ↦ by
          obtain ⟨hS𝒮, hAS⟩ := mem_filter.mp hS
          have hSU : S ⊆ U := h.subset_ground hS𝒮
          have heq : ((U.powersetCard t).filter (A ⊆ ·)).filter (· ⊆ S) =
              (S.powersetCard t).filter (A ⊆ ·) := by
            ext T; simp only [mem_filter, mem_powersetCard]
            exact ⟨fun ⟨⟨⟨_, hTc⟩, hAT⟩, hTS⟩ ↦ ⟨⟨hTS, hTc⟩, hAT⟩,
              fun ⟨⟨hTS, hTc⟩, hAT⟩ ↦ ⟨⟨⟨hTS.trans hSU, hTc⟩, hAT⟩, hTS⟩⟩
          rw [heq, card_filter_powersetCard_subset A S t hAS hAt, h.card_eq hS𝒮]
      _ = #(𝒮.filter (A ⊆ ·)) * (k - #A).choose (t - #A) := by simp
  exact hsum2.symm.trans hsum1

/-- Block-counting identity for Steiner systems: `#𝒮 * k.choose t = (#U).choose t`. -/
theorem IsSteinerSystemOn.card_mul_choose_eq {t k : ℕ} {U : Finset α} {𝒮 : Finset (Finset α)}
    (h : IsSteinerSystemOn t k U 𝒮) : #𝒮 * k.choose t = (#U).choose t := by
  classical simpa using h.card_filter_subset_mul_choose_eq (empty_subset U) (Nat.zero_le t)

/-- Explicit block-count formula `#𝒮 = (#U).choose t / k.choose t` when `t ≤ k`. -/
theorem IsSteinerSystemOn.card_eq_choose_div {t k : ℕ} {U : Finset α} {𝒮 : Finset (Finset α)}
    (h : IsSteinerSystemOn t k U 𝒮) (htk : t ≤ k) : #𝒮 = (#U).choose t / k.choose t := by
  rw [← h.card_mul_choose_eq, Nat.mul_div_cancel _ (Nat.choose_pos htk)]

/-- Any two distinct blocks of a Steiner system `S(t, k, #U)` intersect in strictly fewer than `t`
elements. -/
theorem IsSteinerSystemOn.card_inter_lt [DecidableEq α] {t k : ℕ} {U : Finset α}
    {𝒮 : Finset (Finset α)} (h : IsSteinerSystemOn t k U 𝒮) {S₁ S₂ : Finset α}
    (h₁ : S₁ ∈ 𝒮) (h₂ : S₂ ∈ 𝒮) (hne : S₁ ≠ S₂) : #(S₁ ∩ S₂) < t := by
  by_contra! hge
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hge
  have hTU : T ⊆ U := hTsub.trans (inter_subset_left.trans (h.subset_ground h₁))
  have hm₁ : S₁ ∈ 𝒮.filter (T ⊆ ·) := mem_filter.mpr ⟨h₁, hTsub.trans inter_subset_left⟩
  have hm₂ : S₂ ∈ 𝒮.filter (T ⊆ ·) := mem_filter.mpr ⟨h₂, hTsub.trans inter_subset_right⟩
  have hle : 2 ≤ #(𝒮.filter (T ⊆ ·)) :=
    (card_pair hne).symm ▸ card_le_card (insert_subset hm₁ (singleton_subset_iff.mpr hm₂))
  have heq := h.card_filter_subset_eq hTU hTcard; omega

/-- Mapping a ground set `U` and block family `𝒮` along an embedding `f : α ↪ β` preserves and
reflects `Finset.IsSteinerSystemOn`. -/
theorem isSteinerSystemOn_map_embedding_iff {t k : ℕ} {U : Finset α} {𝒮 : Finset (Finset α)}
    (f : α ↪ β) :
    IsSteinerSystemOn t k (map f U) (map (Finset.mapEmbedding f).toEmbedding 𝒮) ↔
      IsSteinerSystemOn t k U 𝒮 := by
  classical
  let F : Finset α ↪ Finset β := (Finset.mapEmbedding f).toEmbedding
  have hF : ∀ S : Finset α, F S = map f S := fun _ ↦ rfl
  rw [isSteinerSystemOn_iff, isSteinerSystemOn_iff]
  refine ⟨fun ⟨hsub, hcov⟩ ↦ ⟨fun S hS ↦ ?_, fun T hTU hT ↦ ?_⟩,
    fun ⟨hsub, hcov⟩ ↦ ⟨fun S' hS' ↦ ?_, fun T' hT'U hT' ↦ ?_⟩⟩
  · obtain ⟨hSU, hSc⟩ := hsub (F S) (mem_map_of_mem F hS)
    rw [hF] at hSU hSc; exact ⟨map_subset_map.mp hSU, (card_map f).symm.trans hSc⟩
  · rw [← hcov (map f T) (map_subset_map.mpr hTU) ((card_map f).trans hT)]
    refine card_bij (fun S _ ↦ F S) (fun S hS ↦ ?_) (fun _ _ _ _ h ↦ F.injective h) fun S' hS' ↦ ?_
    · obtain ⟨hS𝒮, hTS⟩ := mem_filter.mp hS
      exact mem_filter.mpr ⟨mem_map_of_mem F hS𝒮, map_subset_map.mpr hTS⟩
    · obtain ⟨hS'm, hTS'⟩ := mem_filter.mp hS'
      obtain ⟨S, hS𝒮, rfl⟩ := mem_map.mp hS'm
      exact ⟨S, mem_filter.mpr ⟨hS𝒮, map_subset_map.mp hTS'⟩, rfl⟩
  · obtain ⟨S, hS, rfl⟩ := mem_map.mp hS'
    exact ⟨map_subset_map.mpr (hsub S hS).1, (card_map f).trans (hsub S hS).2⟩
  · let T : Finset α := U.filter (fun x ↦ f x ∈ T')
    have hTmap : map f T = T' := by
      ext y; rw [mem_map]
      refine ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ (mem_filter.mp hx).2, fun hy ↦ ?_⟩
      obtain ⟨x, hxU, rfl⟩ := mem_map.mp (hT'U hy)
      exact ⟨x, mem_filter.mpr ⟨hxU, hy⟩, rfl⟩
    have hfil : ∀ S ∈ 𝒮, U.filter (fun x ↦ f x ∈ F S) = S := fun S hS ↦ by
      ext x; simp only [hF, mem_filter, mem_map, f.injective.eq_iff, exists_eq_right]
      exact ⟨fun h ↦ h.2, fun hxS ↦ ⟨(hsub S hS).1 hxS, hxS⟩⟩
    rw [← hcov T (filter_subset _ U) (by rw [← card_map f, hTmap, hT']), ← hTmap]
    refine card_bij (fun S' _ ↦ U.filter (fun x ↦ f x ∈ S')) (fun S' hS' ↦ ?_) ?_ ?_
    · obtain ⟨hS'm, hTS'⟩ := mem_filter.mp hS'
      obtain ⟨S, hS𝒮, rfl⟩ := mem_map.mp hS'm
      rw [hfil S hS𝒮]; exact mem_filter.mpr ⟨hS𝒮, map_subset_map.mp hTS'⟩
    · intro S₁' h₁ S₂' h₂ heq
      obtain ⟨S₁, hS₁, rfl⟩ := mem_map.mp (mem_filter.mp h₁).1
      obtain ⟨S₂, hS₂, rfl⟩ := mem_map.mp (mem_filter.mp h₂).1
      rw [hfil S₁ hS₁, hfil S₂ hS₂] at heq; exact congrArg F heq
    · intro S hS
      obtain ⟨hS𝒮, hTS⟩ := mem_filter.mp hS
      exact ⟨F S, mem_filter.mpr ⟨mem_map_of_mem F hS𝒮, map_subset_map.mpr hTS⟩, hfil S hS𝒮⟩

/-- Forward transport of `Finset.IsSteinerSystemOn` along an embedding `f : α ↪ β`. -/
theorem IsSteinerSystemOn.map_embedding {t k : ℕ} {U : Finset α} {𝒮 : Finset (Finset α)}
    (h : IsSteinerSystemOn t k U 𝒮) (f : α ↪ β) :
    IsSteinerSystemOn t k (map f U) (map (Finset.mapEmbedding f).toEmbedding 𝒮) :=
  (isSteinerSystemOn_map_embedding_iff f).mpr h

/-- Image form of embedding transport for `Finset.IsSteinerSystemOn`. -/
theorem isSteinerSystemOn_image_embedding_iff [DecidableEq β] {t k : ℕ} {U : Finset α}
    {𝒮 : Finset (Finset α)} (f : α ↪ β) :
    IsSteinerSystemOn t k (image f U) (𝒮.image (fun S ↦ image f S)) ↔
      IsSteinerSystemOn t k U 𝒮 := by
  have hU : image f U = map f U := by ext y; simp
  have h𝒮 : 𝒮.image (fun S ↦ image f S) = map (Finset.mapEmbedding f).toEmbedding 𝒮 := by
    ext S'; simp [Finset.map_eq_image]
  rw [hU, h𝒮, isSteinerSystemOn_map_embedding_iff]

/-- Any ambient Steiner system `S(t, k, Fintype.card α)` with `t ≤ Fintype.card α` is nonempty. -/
theorem IsSteinerSystem.nonempty [Fintype α] {t k : ℕ} {𝒮 : Finset (Finset α)}
    (h : IsSteinerSystem t k 𝒮) (ht : t ≤ Fintype.card α) : 𝒮.Nonempty :=
  IsSteinerSystemOn.nonempty h (by simpa using ht)

/-- Block-counting identity `#𝒮 * k.choose t = (Fintype.card α).choose t` for `IsSteinerSystem`. -/
theorem IsSteinerSystem.card_mul_choose_eq [Fintype α] {t k : ℕ} {𝒮 : Finset (Finset α)}
    (h : IsSteinerSystem t k 𝒮) : #𝒮 * k.choose t = (Fintype.card α).choose t := by
  simpa using IsSteinerSystemOn.card_mul_choose_eq h

/-- Explicit block-count formula `#𝒮 = (Fintype.card α).choose t / k.choose t` when `t ≤ k`. -/
theorem IsSteinerSystem.card_eq_choose_div [Fintype α] {t k : ℕ} {𝒮 : Finset (Finset α)}
    (h : IsSteinerSystem t k 𝒮) (htk : t ≤ k) : #𝒮 = (Fintype.card α).choose t / k.choose t := by
  simpa using IsSteinerSystemOn.card_eq_choose_div h htk

/-- Distinct blocks of `IsSteinerSystem t k 𝒮` intersect in fewer than `t` elements. -/
theorem IsSteinerSystem.card_inter_lt [Fintype α] [DecidableEq α] {t k : ℕ}
    {𝒮 : Finset (Finset α)} (h : IsSteinerSystem t k 𝒮) {S₁ S₂ : Finset α}
    (h₁ : S₁ ∈ 𝒮) (h₂ : S₂ ∈ 𝒮) (hne : S₁ ≠ S₂) : #(S₁ ∩ S₂) < t :=
  IsSteinerSystemOn.card_inter_lt h h₁ h₂ hne

/-- Positive `[Nontrivial]` witness for `Finset.IsSteinerSystemOn`: the Fano plane
`SteinerTriple.fanoBlocks` is a Steiner system `S(2, 3, 7)` on `Finset.univ : Finset (Fin 7)`. -/
theorem exists_nontrivial_isSteinerSystemOn :
    ∃ (α : Type) (_ : Nontrivial α) (U : Finset α) (𝒮 : Finset (Finset α)),
      IsSteinerSystemOn 2 3 U 𝒮 :=
  ⟨Fin 7, inferInstance, univ, SteinerTriple.fanoBlocks, isSteinerSystemOn_univ_iff.mpr
    ((isBIBD_def 7 3 1 _).mp (SteinerTriple.isBIBD _))⟩

/-- Negative `[Nontrivial]` witness for `Finset.IsSteinerSystemOn`: `∅` is not a Steiner system
`S(2, 3, 7)` on `Finset.univ : Finset (Fin 7)`. -/
theorem exists_nontrivial_not_isSteinerSystemOn :
    ∃ (α : Type) (_ : Nontrivial α) (U : Finset α) (𝒮 : Finset (Finset α)),
      ¬ IsSteinerSystemOn 2 3 U 𝒮 :=
  ⟨Fin 7, inferInstance, univ, ∅, fun h ↦ not_nonempty_empty (h.nonempty (by simp))⟩

/-- Positive `[Nontrivial]` witness for `Finset.IsSteinerSystem`: `SteinerTriple.fanoBlocks` is a
Steiner system `S(2, 3, 7)` on `Fin 7`. -/
theorem exists_nontrivial_isSteinerSystem :
    ∃ (α : Type) (_ : Fintype α) (_ : Nontrivial α) (𝒮 : Finset (Finset α)),
      IsSteinerSystem 2 3 𝒮 :=
  ⟨Fin 7, inferInstance, inferInstance, SteinerTriple.fanoBlocks, isSteinerSystem_iff_isTDesign.mpr
    ((isBIBD_def 7 3 1 _).mp (SteinerTriple.isBIBD _))⟩

/-- Negative `[Nontrivial]` witness for `Finset.IsSteinerSystem`: `∅` is not a Steiner system
`S(2, 3, 7)` on `Fin 7`. -/
theorem exists_nontrivial_not_isSteinerSystem :
    ∃ (α : Type) (_ : Fintype α) (_ : Nontrivial α) (𝒮 : Finset (Finset α)),
      ¬ IsSteinerSystem 2 3 𝒮 :=
  ⟨Fin 7, inferInstance, inferInstance, ∅, fun h ↦ not_nonempty_empty (h.nonempty (by decide))⟩

end SteinerSystemOn

/-! ### 2. Uniform `2`-Cover-Free Families and Extremal Constructions -/

section UniformConstructions

variable {α : Type*}

/-- For a `k`-uniform set family `ℱ` with `1 ≤ k`, `ℱ` is `2`-cover-free if and only if for all
pairwise distinct `F₀, F₁, F₂ ∈ ℱ`, `F₀` is not contained in `F₁ ∪ F₂`. -/
theorem isCoverFree_two_iff_of_uniform [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    {ℱ : Finset (Finset α)} (hunif : ∀ F ∈ ℱ, #F = k) :
    ℱ.IsCoverFree 2 ↔
      ∀ F₀ ∈ ℱ, ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₀ ≠ F₁ → F₀ ≠ F₂ → F₁ ≠ F₂ → ¬ F₀ ⊆ F₁ ∪ F₂ := by
  rw [isCoverFree_iff]
  refine ⟨fun ⟨_, hcov⟩ F₀ hF₀ F₁ hF₁ F₂ hF₂ h01 h02 _ hsub ↦ ?_,
    fun h3 ↦ ⟨fun F hF ↦ card_pos.mp (by rw [hunif F hF]; omega),
      fun F₀ hF₀ ℬ hℬ hℬcard hsub ↦ ?_⟩⟩
  · have hℬsub : ({F₁, F₂} : Finset (Finset α)) ⊆ ℱ.erase F₀ := fun B hB ↦ by
      rcases mem_insert.mp hB with rfl | hB₂
      · exact mem_erase.mpr ⟨h01.symm, hF₁⟩
      · rw [mem_singleton.mp hB₂]; exact mem_erase.mpr ⟨h02.symm, hF₂⟩
    exact hcov F₀ hF₀ {F₁, F₂} hℬsub (card_insert_le F₁ {F₂}) (by simpa using hsub)
  · rcases (by omega : #ℬ = 0 ∨ #ℬ = 1 ∨ #ℬ = 2) with h0 | h1 | h2
    · rw [card_eq_zero.mp h0, biUnion_empty, subset_empty] at hsub
      have := hunif F₀ hF₀; rw [hsub, card_empty] at this; omega
    · obtain ⟨F₁, rfl⟩ := card_eq_one.mp h1
      obtain ⟨hne, hF₁⟩ := mem_erase.mp (hℬ (mem_singleton_self F₁))
      exact hne (eq_of_subset_of_card_le (by simpa using hsub)
        (by rw [hunif F₁ hF₁, hunif F₀ hF₀])).symm
    · obtain ⟨F₁, F₂, h12, rfl⟩ := card_eq_two.mp h2
      obtain ⟨h10, hF₁⟩ := mem_erase.mp (hℬ (mem_insert_self F₁ {F₂}))
      obtain ⟨h20, hF₂⟩ := mem_erase.mp (hℬ (mem_insert_of_mem (mem_singleton_self F₂)))
      exact h3 F₀ hF₀ F₁ hF₁ F₂ hF₂ h10.symm h20.symm h12 (by simpa using hsub)

/-- Every Steiner system `S(t, 2t - 1, #U)` with `1 ≤ t` is `2`-cover-free. -/
theorem IsSteinerSystemOn.isCoverFree_two {t : ℕ} {U : Finset α} {𝒮 : Finset (Finset α)}
    (ht : 1 ≤ t) (h : IsSteinerSystemOn t (2 * t - 1) U 𝒮) : 𝒮.IsCoverFree 2 := by
  classical
  rw [isCoverFree_two_iff_of_uniform (by omega : 1 ≤ 2 * t - 1) (fun F hF ↦ h.card_eq hF)]
  intro F₀ h₀ F₁ h₁ F₂ h₂ h01 h02 _ hsub
  have hunion : F₀ ⊆ (F₀ ∩ F₁) ∪ (F₀ ∩ F₂) := fun x hx ↦
    (mem_union.mp (hsub hx)).elim (fun hx₁ ↦ mem_union_left _ (mem_inter.mpr ⟨hx, hx₁⟩))
      (fun hx₂ ↦ mem_union_right _ (mem_inter.mpr ⟨hx, hx₂⟩))
  have hc₀ := (card_le_card hunion).trans (card_union_le _ _)
  have := h.card_inter_lt h₀ h₁ h01; have := h.card_inter_lt h₀ h₂ h02
  have := h.card_eq h₀; omega

/-- Every ambient Steiner system `S(t, 2t - 1, Fintype.card α)` (`1 ≤ t`) is `2`-cover-free. -/
theorem IsSteinerSystem.isCoverFree_two [Fintype α] {t : ℕ} {𝒮 : Finset (Finset α)}
    (ht : 1 ≤ t) (h : IsSteinerSystem t (2 * t - 1) 𝒮) : 𝒮.IsCoverFree 2 :=
  IsSteinerSystemOn.isCoverFree_two ht h

/-- Adjoining a fresh element `x` (`∀ A ∈ ℱ, x ∉ A`) to every member of a family `ℱ` of nonempty
sets preserves and reflects `r`-cover-freeness for every `r`. -/
theorem isCoverFree_image_insert_iff [DecidableEq α] {r : ℕ} {x : α} {ℱ : Finset (Finset α)}
    (hne : ∀ A ∈ ℱ, A.Nonempty) (hx : ∀ A ∈ ℱ, x ∉ A) :
    (ℱ.image (insert x)).IsCoverFree r ↔ ℱ.IsCoverFree r := by
  rw [isCoverFree_iff, isCoverFree_iff]
  have hinj : Set.InjOn (insert x) (ℱ : Set (Finset α)) := fun A₁ h₁ A₂ h₂ heq ↦ by
    have h' := congrArg (fun S : Finset α ↦ S.erase x) heq
    rwa [erase_insert (hx A₁ h₁), erase_insert (hx A₂ h₂)] at h'
  refine ⟨fun ⟨_, hcov'⟩ ↦ ⟨hne, fun A hA ℬ hℬ hℬcard hsub ↦ ?_⟩,
    fun ⟨_, hcov⟩ ↦ ⟨fun A' hA' ↦ ?_, fun A' hA' ℬ' hℬ' hℬ'card hsub' ↦ ?_⟩⟩
  · have hℬ'sub : ℬ.image (insert x) ⊆ (ℱ.image (insert x)).erase (insert x A) := fun B' hB' ↦ by
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hB'
      obtain ⟨hBA, hBℱ⟩ := mem_erase.mp (hℬ hB)
      exact mem_erase.mpr ⟨fun heq ↦ hBA (hinj hBℱ hA heq), mem_image_of_mem _ hBℱ⟩
    refine hcov' (insert x A) (mem_image_of_mem _ hA) _ hℬ'sub (card_image_le.trans hℬcard)
      fun y hy ↦ ?_
    rcases mem_insert.mp hy with hyx | hyA
    · rcases ℬ.eq_empty_or_nonempty with rfl | ⟨B₀, hB₀⟩
      · obtain ⟨z, hz⟩ := hne A hA; exact absurd (hsub hz) (by simp)
      · exact mem_biUnion.mpr ⟨insert x B₀, mem_image_of_mem _ hB₀, hyx ▸ mem_insert_self x B₀⟩
    · obtain ⟨B, hB, hyB⟩ := mem_biUnion.mp (hsub hyA)
      exact mem_biUnion.mpr ⟨insert x B, mem_image_of_mem _ hB, mem_insert_of_mem hyB⟩
  · obtain ⟨A, _, rfl⟩ := mem_image.mp hA'; exact insert_nonempty x A
  · obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
    have hℬsub : ℬ'.image (·.erase x) ⊆ ℱ.erase A := fun B hB ↦ by
      obtain ⟨B', hB', rfl⟩ := mem_image.mp hB
      obtain ⟨hne', hB'img⟩ := mem_erase.mp (hℬ' hB')
      obtain ⟨B₀, hB₀, rfl⟩ := mem_image.mp hB'img
      rw [erase_insert (hx B₀ hB₀)]
      exact mem_erase.mpr ⟨fun heq ↦ hne' (congrArg (insert x) heq), hB₀⟩
    refine hcov A hA _ hℬsub (card_image_le.trans hℬ'card) fun y hyA ↦ ?_
    obtain ⟨B', hB', hyB'⟩ := mem_biUnion.mp (hsub' (mem_insert_of_mem hyA))
    exact mem_biUnion.mpr ⟨B'.erase x, mem_image_of_mem _ hB',
      mem_erase.mpr ⟨fun h ↦ hx A hA (h ▸ hyA), hyB'⟩⟩

/-- Coning a `k`-uniform family `ℱ ⊆ U.powersetCard k` by `x ∉ U` yields a `(k + 1)`-uniform
subfamily of `(insert x U).powersetCard (k + 1)`. -/
theorem image_insert_subset_powersetCard_succ [DecidableEq α] {k : ℕ} {x : α} {U : Finset α}
    {ℱ : Finset (Finset α)} (hxU : x ∉ U) (hsub : ℱ ⊆ U.powersetCard k) :
    ℱ.image (insert x) ⊆ (insert x U).powersetCard (k + 1) := fun A' hA' ↦ by
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
  obtain ⟨hAU, hAc⟩ := mem_powersetCard.mp (hsub hA)
  exact mem_powersetCard.mpr ⟨insert_subset_insert x hAU,
    by rw [card_insert_of_notMem (fun hxA ↦ hxU (hAU hxA)), hAc]⟩

/-- Coning a subfamily `ℱ ⊆ U.powersetCard k` by `x ∉ U` preserves cardinality. -/
theorem card_image_insert_of_subset_powersetCard [DecidableEq α] {k : ℕ} {x : α} {U : Finset α}
    {ℱ : Finset (Finset α)} (hxU : x ∉ U) (hsub : ℱ ⊆ U.powersetCard k) :
    #(ℱ.image (insert x)) = #ℱ := by
  refine card_image_of_injOn fun A₁ h₁ A₂ h₂ heq ↦ ?_
  have h' := congrArg (fun S : Finset α ↦ S.erase x) heq
  rwa [erase_insert (fun hx ↦ hxU ((mem_powersetCard.mp (hsub h₁)).1 hx)),
    erase_insert (fun hx ↦ hxU ((mem_powersetCard.mp (hsub h₂)).1 hx))] at h'

/-- Cone/augmentation equivalence for `2`-cover-freeness of `k`-uniform families (`1 ≤ k`,
`x ∉ U`). -/
theorem isCoverFree_two_image_insert_iff_of_subset_powersetCard [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) {x : α} {U : Finset α} {ℱ : Finset (Finset α)} (hxU : x ∉ U)
    (hsub : ℱ ⊆ U.powersetCard k) :
    (ℱ.image (insert x)).IsCoverFree 2 ↔ ℱ.IsCoverFree 2 :=
  isCoverFree_image_insert_iff
    (fun A hA ↦ card_pos.mp (by rw [(mem_powersetCard.mp (hsub hA)).2]; omega))
    (fun A hA hxA ↦ hxU ((mem_powersetCard.mp (hsub hA)).1 hxA))

/-- Coning a Steiner system `S(t, 2t - 1, #(U.erase x))` on `U.erase x` by `x ∈ U` (`1 ≤ t`)
yields a `2`-cover-free `(2 * t)`-uniform family on `U`. -/
theorem IsSteinerSystemOn.isCoverFree_two_image_insert [DecidableEq α] {t : ℕ} (ht : 1 ≤ t)
    {x : α} {U : Finset α} {𝒮 : Finset (Finset α)}
    (h : IsSteinerSystemOn t (2 * t - 1) (U.erase x) 𝒮) :
    (𝒮.image (insert x)).IsCoverFree 2 :=
  (isCoverFree_two_image_insert_iff_of_subset_powersetCard (by omega : 1 ≤ 2 * t - 1)
    (notMem_erase x U) h.subset_powersetCard).mpr (h.isCoverFree_two ht)

end UniformConstructions

/-! ### 3. Erdős–Frankl–Füredi Theorem: Even Base Case at `t = 1` (`k = 2`) -/

section EvenBaseCase

variable {α : Type*} [DecidableEq α]

private lemma exists_deg_one_of_two_uniform_isCoverFree_two {ℱ : Finset (Finset α)}
    (hunif : ∀ e ∈ ℱ, #e = 2) (hcf : ℱ.IsCoverFree 2) {e : Finset α} (he : e ∈ ℱ) :
    ∃ v ∈ e, #(ℱ.filter (v ∈ ·)) = 1 := by
  by_contra! hno
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hunif e he)
  have ha_mem : {a, b} ∈ ℱ.filter (a ∈ ·) := mem_filter.mpr ⟨he, mem_insert_self a {b}⟩
  have hb_mem : {a, b} ∈ ℱ.filter (b ∈ ·) :=
    mem_filter.mpr ⟨he, mem_insert_of_mem (mem_singleton_self b)⟩
  have hpos_a : 0 < #((ℱ.filter (a ∈ ·)).erase {a, b}) := by
    have := card_pos.mpr ⟨{a, b}, ha_mem⟩; have := hno a (mem_insert_self a {b})
    rw [card_erase_of_mem ha_mem]; omega
  obtain ⟨e₁, he₁⟩ := card_pos.mp hpos_a
  obtain ⟨he₁_ne, he₁_fil⟩ := mem_erase.mp he₁
  obtain ⟨he₁_ℱ, ha_e₁⟩ := mem_filter.mp he₁_fil
  have hpos_b : 0 < #((ℱ.filter (b ∈ ·)).erase {a, b}) := by
    have := card_pos.mpr ⟨{a, b}, hb_mem⟩
    have := hno b (mem_insert_of_mem (mem_singleton_self b))
    rw [card_erase_of_mem hb_mem]; omega
  obtain ⟨e₂, he₂⟩ := card_pos.mp hpos_b
  obtain ⟨he₂_ne, he₂_fil⟩ := mem_erase.mp he₂
  obtain ⟨he₂_ℱ, hb_e₂⟩ := mem_filter.mp he₂_fil
  have he₁_ne_e₂ : e₁ ≠ e₂ := fun heq ↦ by
    subst heq
    exact he₁_ne (eq_of_subset_of_card_le (insert_subset ha_e₁ (singleton_subset_iff.mpr hb_e₂))
      (by rw [hunif e₁ he₁_ℱ, card_pair hab])).symm
  exact (isCoverFree_two_iff_of_uniform (by omega : 1 ≤ 2) hunif).mp hcf
    {a, b} he e₁ he₁_ℱ e₂ he₂_ℱ he₁_ne.symm he₂_ne.symm he₁_ne_e₂
    (insert_subset (mem_union_left _ ha_e₁) (singleton_subset_iff.mpr (mem_union_right _ hb_e₂)))

/-- Every `2`-uniform `2`-cover-free family `ℱ ⊆ X.powersetCard 2` on `#X = n ≥ 2` has cardinality
at most `n - 1`, with equality if and only if `ℱ` is a star `{ {x, y} | y ∈ X \ {x} }` (equivalently
`𝒮.image (insert x)` for the unique `S(1, 1, n - 1)` Steiner system `𝒮` on `X.erase x`). -/
theorem card_le_pred_and_eq_of_two_uniform_isCoverFree_two {X : Finset α} {n : ℕ}
    (hX : #X = n) (hn : 2 ≤ n) {ℱ : Finset (Finset α)} (hsub : ℱ ⊆ X.powersetCard 2)
    (hcf : ℱ.IsCoverFree 2) :
    #ℱ ≤ n - 1 ∧
      (#ℱ = n - 1 → ∃ x ∈ X, ∃ 𝒮 : Finset (Finset α),
        IsSteinerSystemOn 1 1 (X.erase x) 𝒮 ∧ ℱ = 𝒮.image (insert x)) := by
  have hunif : ∀ e ∈ ℱ, #e = 2 := fun e he ↦ (mem_powersetCard.mp (hsub he)).2
  have hsubX : ∀ e ∈ ℱ, e ⊆ X := fun e he ↦ (mem_powersetCard.mp (hsub he)).1
  have hex : ∀ e, e ∈ ℱ → ∃ v ∈ e, #(ℱ.filter (v ∈ ·)) = 1 :=
    fun e he ↦ exists_deg_one_of_two_uniform_isCoverFree_two hunif hcf he
  obtain ⟨x_def, _⟩ := card_pos.mp (by omega : 0 < #X)
  let ψ (e : Finset α) : α := if he : e ∈ ℱ then Classical.choose (hex e he) else x_def
  have hψ_mem : ∀ {e}, e ∈ ℱ → ψ e ∈ e := fun he ↦ by
    simp only [ψ, he, ↓reduceDIte]; exact (Classical.choose_spec (hex _ he)).1
  have hψ_deg : ∀ {e}, e ∈ ℱ → #(ℱ.filter (ψ e ∈ ·)) = 1 := fun he ↦ by
    simp only [ψ, he, ↓reduceDIte]; exact (Classical.choose_spec (hex _ he)).2
  have hψ_uniq : ∀ {e e'}, e ∈ ℱ → e' ∈ ℱ → ψ e ∈ e' → e' = e := fun {e e'} he he' hmem ↦ by
    obtain ⟨f₀, hf₀⟩ := card_eq_one.mp (hψ_deg he)
    have h₁ : e ∈ ({f₀} : Finset (Finset α)) := hf₀ ▸ mem_filter.mpr ⟨he, hψ_mem he⟩
    have h₂ : e' ∈ ({f₀} : Finset (Finset α)) := hf₀ ▸ mem_filter.mpr ⟨he', hmem⟩
    exact (mem_singleton.mp h₂).trans (mem_singleton.mp h₁).symm
  have hψ_inj : Set.InjOn ψ (ℱ : Set (Finset α)) := fun _ h₁ _ h₂ heq ↦
    (hψ_uniq h₁ h₂ (heq ▸ hψ_mem h₂)).symm
  have hother_notMem : ∀ {e}, e ∈ ℱ → ∀ u ∈ e.erase (ψ e), u ∉ ℱ.image ψ := fun he u hu himg ↦ by
    obtain ⟨hne, hue⟩ := mem_erase.mp hu; obtain ⟨e₁, he₁, rfl⟩ := mem_image.mp himg
    exact hne (congrArg ψ (hψ_uniq he₁ he hue)).symm
  have himg_sub_of : ∀ {e₀}, e₀ ∈ ℱ → ∀ {u₀}, u₀ ∈ e₀.erase (ψ e₀) →
      ℱ.image ψ ⊆ X.erase u₀ := fun {e₀} he₀ {u₀} hu₀ v hv ↦ by
    obtain ⟨e, he, rfl⟩ := mem_image.mp hv
    exact mem_erase.mpr ⟨fun hv_eq ↦ hother_notMem he₀ _ hu₀ (hv_eq ▸ hv), hsubX e he (hψ_mem he)⟩
  have hle : #ℱ ≤ n - 1 := by
    rcases ℱ.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
    · simp
    · obtain ⟨u₀, hu₀⟩ := card_pos.mp
        (by rw [card_erase_of_mem (hψ_mem he₀), hunif e₀ he₀]; omega)
      calc #ℱ = #(ℱ.image ψ) := (card_image_of_injOn hψ_inj).symm
        _ ≤ #(X.erase u₀) := card_le_card (himg_sub_of he₀ hu₀)
        _ = n - 1 := by rw [card_erase_of_mem (hsubX e₀ he₀ (mem_of_mem_erase hu₀)), hX]
  refine ⟨hle, fun hcard ↦ ?_⟩
  obtain ⟨e₀, he₀⟩ := card_pos.mp (by omega : 0 < #ℱ)
  obtain ⟨x₀, hx₀⟩ := card_pos.mp (by rw [card_erase_of_mem (hψ_mem he₀), hunif e₀ he₀]; omega)
  have hx₀X : x₀ ∈ X := hsubX e₀ he₀ (mem_of_mem_erase hx₀)
  have himg_eq : ℱ.image ψ = X.erase x₀ := eq_of_subset_of_card_le (himg_sub_of he₀ hx₀)
    (by rw [card_erase_of_mem hx₀X, hX, card_image_of_injOn hψ_inj, hcard])
  refine ⟨x₀, hx₀X, (X.erase x₀).powersetCard 1,
    isSteinerSystemOn_powersetCard_self 1 (X.erase x₀), eq_of_subset_of_card_le (fun e he ↦ ?_) ?_⟩
  · obtain ⟨u, hu⟩ := card_pos.mp (by rw [card_erase_of_mem (hψ_mem he), hunif e he]; omega)
    have hu_not_img : u ∉ X.erase x₀ := himg_eq ▸ hother_notMem he u hu
    have hux₀ : u = x₀ := by
      by_contra hne; exact hu_not_img (mem_erase.mpr ⟨hne, hsubX e he (mem_of_mem_erase hu)⟩)
    subst hux₀
    have her_eq : e.erase (ψ e) = {u} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hu)
      (by rw [card_singleton, card_erase_of_mem (hψ_mem he), hunif e he])).symm
    have hv_mem : ψ e ∈ X.erase u := himg_eq ▸ mem_image_of_mem ψ he
    have he_eq : e = insert u {ψ e} := by
      calc e = insert (ψ e) (e.erase (ψ e)) := (insert_erase (hψ_mem he)).symm
        _ = {ψ e, u} := by rw [her_eq]
        _ = {u, ψ e} := pair_comm (ψ e) u
    rw [he_eq]
    exact mem_image.mpr ⟨{ψ e}, mem_powersetCard.mpr ⟨singleton_subset_iff.mpr hv_mem,
      card_singleton _⟩, rfl⟩
  · rw [card_image_insert_of_subset_powersetCard (notMem_erase x₀ X) Subset.rfl,
      card_powersetCard, card_erase_of_mem hx₀X, hX, Nat.choose_one_right, hcard]

end EvenBaseCase

/-! ### 4. Erdős–Frankl–Füredi Weight Double-Counting for `t ≥ 2` -/

section EvenWeightBound

variable {α : Type*} [DecidableEq α]

private def starSub (ℱ : Finset (Finset α)) (S : Finset α) : Finset (Finset α) :=
  ℱ.filter (S ⊆ ·)

private def privSets (ℱ : Finset (Finset α)) (t : ℕ) (F : Finset α) : Finset (Finset α) :=
  (F.powersetCard t).filter (fun T ↦ #(starSub ℱ T) = 1)

private def nonPrivSets (ℱ : Finset (Finset α)) (t : ℕ) (F : Finset α) : Finset (Finset α) :=
  (F.powersetCard t).filter (fun T ↦ 1 < #(starSub ℱ T))

private def auxFam (X : Finset α) (ℱ : Finset (Finset α)) (t : ℕ) (F T : Finset α) :
    Finset (Finset α) :=
  (X.powersetCard t).filter fun A ↦
    Disjoint A T ∧ #(A ∩ F) = t - 1 ∧
      ∃ e ∈ F \ T, 1 < #(starSub ℱ (insert e T)) ∧ F = insert e (T ∪ (A ∩ F))

private lemma choose_two_mul_eq {t : ℕ} (ht : 1 ≤ t) :
    (2 * t).choose t = 2 * (2 * t - 1).choose t := by
  have hp := Nat.choose_succ_succ (2 * t - 1) (t - 1)
  rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show 2 * t - 1 + 1 = 2 * t by omega,
    show t - 1 + 1 = t by omega] at hp
  have hsymm : (2 * t - 1).choose (t - 1) = (2 * t - 1).choose t := by
    rw [← Nat.choose_symm (by omega : t ≤ 2 * t - 1)]; congr 1; omega
  omega

private lemma mul_choose_pred_eq {n t : ℕ} (hn : 1 ≤ n) :
    n * (n - 1).choose t = (n - t) * n.choose t := by
  rcases n with _ | m
  · omega
  · simp only [Nat.add_sub_cancel]
    rcases t with _ | s
    · simp
    · rcases lt_or_ge m (s + 1) with hlt | hle
      · rw [Nat.choose_eq_zero_of_lt hlt, show m + 1 - (s + 1) = 0 by omega, mul_zero, zero_mul]
      · have hp := Nat.choose_succ_succ m s; have habs := Nat.add_one_mul_choose_eq m s
        have htot : (m + 1 - (s + 1)) * (m + 1).choose (s + 1) +
            (s + 1) * (m + 1).choose (s + 1) = (m + 1) * (m + 1).choose (s + 1) := by
          rw [← Nat.add_mul, show m + 1 - (s + 1) + (s + 1) = m + 1 by omega]
        nlinarith

private lemma card_mul_choose_lt_of_card_le_two {α : Type*} {t n : ℕ} (ht : 2 ≤ t)
    (hn : 2 * t + 1 < n) {ℱ : Finset (Finset α)} (hc : #ℱ ≤ 2) :
    #ℱ * (2 * t - 1).choose t < (n - 1).choose t := by
  have hp := Nat.choose_succ_succ (2 * t) (t - 1)
  rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show t - 1 + 1 = t by omega] at hp
  have hpos : 0 < (2 * t).choose (t - 1) := Nat.choose_pos (by omega)
  have h2t := choose_two_mul_eq (by omega : 1 ≤ t)
  have hmono : (2 * t + 1).choose t ≤ (n - 1).choose t := Nat.choose_le_choose t (by omega)
  have hmul := Nat.mul_le_mul_right ((2 * t - 1).choose t) hc; omega

private lemma card_union_le_pred_of_three_le {X : Finset α} {t n : ℕ} (ht : 1 ≤ t) (hX : #X = n)
    {ℱ : Finset (Finset α)} (hsub : ℱ ⊆ X.powersetCard (2 * t)) (hcf : ℱ.IsCoverFree 2)
    (h3 : 3 ≤ #ℱ) {F₁ F₂ : Finset α} (h₁ : F₁ ∈ ℱ) (h₂ : F₂ ∈ ℱ) (hne : F₁ ≠ F₂) :
    #(F₁ ∪ F₂) ≤ n - 1 := by
  obtain ⟨F₃, hF₃⟩ := card_pos.mp (by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, h₂⟩), card_erase_of_mem h₁]; omega :
      0 < #((ℱ.erase F₁).erase F₂))
  obtain ⟨h32, hF₃'⟩ := mem_erase.mp hF₃; obtain ⟨h31, h₃⟩ := mem_erase.mp hF₃'
  have hun : F₁ ∪ F₂ ⊆ X :=
    union_subset (mem_powersetCard.mp (hsub h₁)).1 (mem_powersetCard.mp (hsub h₂)).1
  rcases eq_or_lt_of_le (hX ▸ card_le_card hun : #(F₁ ∪ F₂) ≤ n) with heq | hlt
  · exfalso
    exact (isCoverFree_two_iff_of_uniform (by omega : 1 ≤ 2 * t)
      (fun F hF ↦ (mem_powersetCard.mp (hsub hF)).2)).mp hcf F₃ h₃ F₁ h₁ F₂ h₂ h31 h32 hne
      ((eq_of_subset_of_card_le hun (by omega)) ▸ (mem_powersetCard.mp (hsub h₃)).1)
  · omega

private lemma card_starSub_eq_one_or_of_union_eq {X : Finset α} {t : ℕ} (ht : 1 ≤ t)
    {ℱ : Finset (Finset α)} (hsub : ℱ ⊆ X.powersetCard (2 * t)) (hcf : ℱ.IsCoverFree 2)
    {F A B : Finset α} (hF : F ∈ ℱ) (hu : A ∪ B = F) :
    #(starSub ℱ A) = 1 ∨ #(starSub ℱ B) = 1 := by
  by_contra! hnot
  have hFA : F ∈ starSub ℱ A := mem_filter.mpr ⟨hF, hu ▸ subset_union_left⟩
  have hFB : F ∈ starSub ℱ B := mem_filter.mpr ⟨hF, hu ▸ subset_union_right⟩
  obtain ⟨F₁, hF₁⟩ := card_pos.mp (by
    have := card_pos.mpr ⟨F, hFA⟩; have := hnot.1; rw [card_erase_of_mem hFA]; omega :
      0 < #((starSub ℱ A).erase F))
  obtain ⟨h1F, hF₁s⟩ := mem_erase.mp hF₁; obtain ⟨hF₁ℱ, hAF₁⟩ := mem_filter.mp hF₁s
  obtain ⟨F₂, hF₂⟩ := card_pos.mp (by
    have := card_pos.mpr ⟨F, hFB⟩; have := hnot.2; rw [card_erase_of_mem hFB]; omega :
      0 < #((starSub ℱ B).erase F))
  obtain ⟨h2F, hF₂s⟩ := mem_erase.mp hF₂; obtain ⟨hF₂ℱ, hBF₂⟩ := mem_filter.mp hF₂s
  have hunif : ∀ G ∈ ℱ, #G = 2 * t := fun G hG ↦ (mem_powersetCard.mp (hsub hG)).2
  have h12 : F₁ ≠ F₂ := fun heq ↦ by
    subst heq
    exact h1F (eq_of_subset_of_card_le (hu ▸ union_subset hAF₁ hBF₂)
      (by rw [hunif F₁ hF₁ℱ, hunif F hF])).symm
  exact (isCoverFree_two_iff_of_uniform (by omega : 1 ≤ 2 * t) hunif).mp hcf
    F hF F₁ hF₁ℱ F₂ hF₂ℱ h1F.symm h2F.symm h12
    (hu ▸ union_subset (hAF₁.trans subset_union_left) (hBF₂.trans subset_union_right))

private lemma privSets_props {X : Finset α} {t : ℕ} (ht : 1 ≤ t) {ℱ : Finset (Finset α)}
    (hsub : ℱ ⊆ X.powersetCard (2 * t)) (hcf : ℱ.IsCoverFree 2) {F : Finset α} (hF : F ∈ ℱ) :
    #(privSets ℱ t F) + #(nonPrivSets ℱ t F) = 2 * (2 * t - 1).choose t ∧
      (2 * t - 1).choose t ≤ #(privSets ℱ t F) := by
  have hFc : #F = 2 * t := (mem_powersetCard.mp (hsub hF)).2
  have hpart : #(privSets ℱ t F) + #(nonPrivSets ℱ t F) = #(F.powersetCard t) := by
    rw [privSets, nonPrivSets, ← card_union_of_disjoint
      (disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
    congr 1; ext T; simp only [mem_union, mem_filter, mem_powersetCard]
    refine ⟨fun h ↦ h.elim And.left And.left, fun ⟨hTF, hTc⟩ ↦ ?_⟩
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (card_pos.mpr ⟨F, mem_filter.mpr ⟨hF, hTF⟩⟩) :
      1 ≤ #(starSub ℱ T)) with heq | hlt
    · exact Or.inl ⟨⟨hTF, hTc⟩, heq.symm⟩
    · exact Or.inr ⟨⟨hTF, hTc⟩, hlt⟩
  rw [card_powersetCard, hFc, choose_two_mul_eq ht] at hpart
  have hle : #(nonPrivSets ℱ t F) ≤ #(privSets ℱ t F) := by
    refine card_le_card_of_injOn (fun T ↦ F \ T) (fun T hT ↦ ?_) (fun T₁ h₁ T₂ h₂ heq ↦ ?_)
    · obtain ⟨hTp, hgt⟩ := mem_filter.mp hT; obtain ⟨hTF, hTc⟩ := mem_powersetCard.mp hTp
      have hsdiff : F \ T ∈ F.powersetCard t :=
        mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hTF, hFc, hTc]; omega⟩
      rcases card_starSub_eq_one_or_of_union_eq ht hsub hcf hF (union_sdiff_of_subset hTF)
        with h1 | h1
      · omega
      · exact mem_filter.mpr ⟨hsdiff, h1⟩
    · have heq' : F \ T₁ = F \ T₂ := heq
      rw [← sdiff_sdiff_eq_self (mem_powersetCard.mp (mem_filter.mp h₁).1).1, heq',
        sdiff_sdiff_eq_self (mem_powersetCard.mp (mem_filter.mp h₂).1).1]
  exact ⟨hpart, by omega⟩

private lemma sum_card_auxFam_ge {X : Finset α} {t n : ℕ} (ht : 2 ≤ t) (hX : #X = n)
    {ℱ : Finset (Finset α)} (hsub : ℱ ⊆ X.powersetCard (2 * t)) {T : Finset α}
    (hT : T ∈ X.powersetCard t) :
    ((n - 2 * t : ℕ) : ℝ) * ((t : ℝ) * (#(starSub ℱ T) : ℝ) - ((n - t : ℕ) : ℝ)) ≤
      ∑ F ∈ starSub ℱ T, (#(auxFam X ℱ t F T) : ℝ) := by
  obtain ⟨hTX, hTc⟩ := mem_powersetCard.mp hT
  let extPts (F : Finset α) : Finset α :=
    (F \ T).filter (fun e ↦ 1 < #(starSub ℱ (insert e T)))
  have haux_ge : ∀ F ∈ starSub ℱ T, (n - 2 * t) * #(extPts F) ≤ #(auxFam X ℱ t F T) := by
    intro F hF
    obtain ⟨hFℱ, hTF⟩ := mem_filter.mp hF
    obtain ⟨hFX, hFc⟩ := mem_powersetCard.mp (hsub hFℱ)
    rw [mul_comm, ← (by rw [card_sdiff_of_subset hFX, hX, hFc] : #(X \ F) = n - 2 * t),
      ← card_product]
    refine card_le_card_of_injOn (fun p : α × α ↦ insert p.2 ((F \ T).erase p.1))
      (fun p hp ↦ ?_) (fun p₁ h₁ p₂ h₂ heq ↦ ?_)
    · obtain ⟨hp1, hp2⟩ := mem_product.mp hp
      obtain ⟨hp1_sdiff, hp1_deg⟩ := mem_filter.mp hp1
      obtain ⟨hp1_F, _⟩ := mem_sdiff.mp hp1_sdiff; obtain ⟨hp2_X, hp2_nF⟩ := mem_sdiff.mp hp2
      let D := (F \ T).erase p.1
      have hDF : D ⊆ F := (erase_subset _ _).trans sdiff_subset
      have hDc : #D = t - 1 := by
        rw [card_erase_of_mem hp1_sdiff, card_sdiff_of_subset hTF, hFc, hTc]; omega
      have hAX : insert p.2 D ∈ X.powersetCard t := mem_powersetCard.mpr
        ⟨insert_subset hp2_X (hDF.trans hFX),
          by rw [card_insert_of_notMem (fun h ↦ hp2_nF (hDF h)), hDc]; omega⟩
      have hdisj : Disjoint (insert p.2 D) T :=
        disjoint_insert_left.mpr ⟨fun h ↦ hp2_nF (hTF h),
          disjoint_of_subset_left (erase_subset _ _) disjoint_sdiff_self_left⟩
      have hinter : (insert p.2 D) ∩ F = D := by
        ext z; simp only [mem_inter, mem_insert]
        exact ⟨fun ⟨hz, hzF⟩ ↦ hz.resolve_left (fun h ↦ hp2_nF (h ▸ hzF)),
          fun hzD ↦ ⟨Or.inr hzD, hDF hzD⟩⟩
      refine mem_filter.mpr ⟨hAX, hdisj, by rw [hinter, hDc], p.1, hp1_sdiff, hp1_deg, ?_⟩
      rw [hinter]; ext z; simp only [D, mem_insert, mem_union, mem_erase, mem_sdiff]
      exact ⟨fun hzF ↦ if hzT : z ∈ T then Or.inr (Or.inl hzT)
        else if hzp : z = p.1 then Or.inl hzp else Or.inr (Or.inr ⟨hzp, hzF, hzT⟩),
        fun h ↦ h.elim (fun hzp ↦ hzp ▸ hp1_F) (fun h ↦ h.elim (hTF ·) (·.2.1))⟩
    · obtain ⟨h1a, h1b⟩ := mem_product.mp h₁; obtain ⟨_, h2b⟩ := mem_product.mp h₂
      have hp1_sdiff := (mem_filter.mp h1a).1
      have hp1_nF := (mem_sdiff.mp h1b).2; have hp2_nF := (mem_sdiff.mp h2b).2
      have hDF₁ : (F \ T).erase p₁.1 ⊆ F := (erase_subset _ _).trans sdiff_subset
      have hDF₂ : (F \ T).erase p₂.1 ⊆ F := (erase_subset _ _).trans sdiff_subset
      have hsdiff_eq : ∀ (x : α) (D : Finset α), x ∉ F → D ⊆ F → (insert x D) \ F = {x} :=
        fun x D hxF hDF ↦ by
          ext z; simp only [mem_sdiff, mem_insert, mem_singleton]
          exact ⟨fun ⟨hz, hznF⟩ ↦ hz.resolve_right (fun hzD ↦ hznF (hDF hzD)),
            fun hzx ↦ ⟨Or.inl hzx, hzx ▸ hxF⟩⟩
      have hx_eq : p₁.2 = p₂.2 := singleton_injective (by
        have h' := congrArg (fun S : Finset α ↦ S \ F) heq
        rwa [hsdiff_eq p₁.2 _ hp1_nF hDF₁, hsdiff_eq p₂.2 _ hp2_nF hDF₂] at h')
      have hinter_eq : ∀ (x : α) (D : Finset α), x ∉ F → D ⊆ F → (insert x D) ∩ F = D :=
        fun x D hxF hDF ↦ by
          ext z; simp only [mem_inter, mem_insert]
          exact ⟨fun ⟨hz, hzF⟩ ↦ hz.resolve_left (fun h ↦ hxF (h ▸ hzF)),
            fun hzD ↦ ⟨Or.inr hzD, hDF hzD⟩⟩
      have hD_eq : (F \ T).erase p₁.1 = (F \ T).erase p₂.1 := by
        have h' := congrArg (fun S : Finset α ↦ S ∩ F) heq
        rwa [hinter_eq p₁.2 _ hp1_nF hDF₁, hinter_eq p₂.2 _ hp2_nF hDF₂] at h'
      have he_eq : p₁.1 = p₂.1 := by
        have hm : p₁.1 ∉ (F \ T).erase p₂.1 := hD_eq ▸ notMem_erase p₁.1 (F \ T)
        by_contra hne; exact hm (mem_erase.mpr ⟨hne, hp1_sdiff⟩)
      exact Prod.ext he_eq hx_eq
  have hsum_ext : t * #(starSub ℱ T) ≤ (∑ F ∈ starSub ℱ T, #(extPts F)) + (n - t) := by
    have hdeg_eq : ∀ e ∈ X \ T,
        ∑ F ∈ starSub ℱ T, (if e ∈ F then 1 else 0) = #(starSub ℱ (insert e T)) := fun e _ ↦ by
      rw [← card_filter]; congr 1; ext F; simp only [starSub, mem_filter, insert_subset_iff]; tauto
    have h1 : t * #(starSub ℱ T) = ∑ e ∈ X \ T, #(starSub ℱ (insert e T)) := by
      calc t * #(starSub ℱ T)
          = ∑ F ∈ starSub ℱ T, #(F \ T) := by
            rw [mul_comm, ← smul_eq_mul, ← sum_const]
            refine sum_congr rfl fun F hF ↦ ?_
            obtain ⟨hFℱ, hTF⟩ := mem_filter.mp hF
            rw [card_sdiff_of_subset hTF, (mem_powersetCard.mp (hsub hFℱ)).2, hTc]; omega
        _ = ∑ F ∈ starSub ℱ T, ∑ e ∈ X \ T, if e ∈ F then 1 else 0 := sum_congr rfl fun F hF ↦ by
            obtain ⟨hFℱ, _⟩ := mem_filter.mp hF; rw [← card_filter]
            congr 1; ext e; simp only [mem_sdiff, mem_filter]
            exact ⟨fun ⟨heF, heT⟩ ↦ ⟨⟨(mem_powersetCard.mp (hsub hFℱ)).1 heF, heT⟩, heF⟩,
              fun ⟨⟨_, heT⟩, heF⟩ ↦ ⟨heF, heT⟩⟩
        _ = ∑ e ∈ X \ T, ∑ F ∈ starSub ℱ T, if e ∈ F then 1 else 0 := sum_comm
        _ = ∑ e ∈ X \ T, #(starSub ℱ (insert e T)) := sum_congr rfl hdeg_eq
    have h2 : ∑ F ∈ starSub ℱ T, #(extPts F) =
        ∑ e ∈ X \ T, if 1 < #(starSub ℱ (insert e T)) then #(starSub ℱ (insert e T)) else 0 := by
      calc ∑ F ∈ starSub ℱ T, #(extPts F)
          = ∑ F ∈ starSub ℱ T, ∑ e ∈ X \ T,
              if e ∈ F ∧ 1 < #(starSub ℱ (insert e T)) then 1 else 0 := sum_congr rfl fun F hF ↦ by
            obtain ⟨hFℱ, _⟩ := mem_filter.mp hF; rw [← card_filter]
            congr 1; ext e; simp only [extPts, mem_filter, mem_sdiff]
            exact ⟨fun ⟨⟨heF, heT⟩, hd⟩ ↦
                ⟨⟨(mem_powersetCard.mp (hsub hFℱ)).1 heF, heT⟩, heF, hd⟩,
              fun ⟨⟨_, heT⟩, heF, hd⟩ ↦ ⟨⟨heF, heT⟩, hd⟩⟩
        _ = ∑ e ∈ X \ T, ∑ F ∈ starSub ℱ T,
              if e ∈ F ∧ 1 < #(starSub ℱ (insert e T)) then 1 else 0 := sum_comm
        _ = _ := sum_congr rfl fun e he ↦ by
            by_cases hd : 1 < #(starSub ℱ (insert e T))
            · simp only [hd, and_true, ↓reduceIte]; exact hdeg_eq e he
            · simp [hd]
    have h1_eq : (∑ _e ∈ X \ T, (1 : ℕ)) = n - t := by simp [card_sdiff_of_subset hTX, hX, hTc]
    rw [h1, h2, ← h1_eq, ← sum_add_distrib]
    refine sum_le_sum fun e _ ↦ ?_
    set m := #(starSub ℱ (insert e T))
    by_cases hm : 1 < m <;> simp only [hm, ↓reduceIte] <;> omega
  have hsum_nat : (n - 2 * t) * (t * #(starSub ℱ T)) ≤
      (∑ F ∈ starSub ℱ T, #(auxFam X ℱ t F T)) + (n - 2 * t) * (n - t) :=
    (Nat.mul_le_mul_left _ hsum_ext).trans (by
      rw [Nat.mul_add, mul_sum]; exact Nat.add_le_add_right (sum_le_sum haux_ge) _)
  have hreal : ((n - 2 * t : ℕ) : ℝ) * ((t : ℝ) * (#(starSub ℱ T) : ℝ)) ≤
      (∑ F ∈ starSub ℱ T, (#(auxFam X ℱ t F T) : ℝ)) +
        ((n - 2 * t : ℕ) : ℝ) * ((n - t : ℕ) : ℝ) := by exact_mod_cast hsum_nat
  linarith

private lemma auxFam_starSub_inter_eq_one {X : Finset α} {t : ℕ} (ht : 1 ≤ t)
    {ℱ : Finset (Finset α)} (hsub : ℱ ⊆ X.powersetCard (2 * t)) (hcf : ℱ.IsCoverFree 2)
    {F T A : Finset α} (hF : F ∈ ℱ) (hA : A ∈ auxFam X ℱ t F T) :
    #(starSub ℱ (A ∩ F)) = 1 := by
  obtain ⟨_, _, _, e, _, he_deg, hFeq⟩ := mem_filter.mp hA
  have hu : (insert e T) ∪ (A ∩ F) = F := by
    ext z; exact ⟨fun hz ↦ by rw [hFeq]; simpa [or_assoc] using hz,
      fun hzF ↦ by have hz' : z ∈ insert e (T ∪ (A ∩ F)) := hFeq ▸ hzF; simpa [or_assoc] using hz'⟩
  rcases card_starSub_eq_one_or_of_union_eq ht hsub hcf hF hu with h1 | h1
  · omega
  · exact h1

private lemma auxFam_notMem_of_starSub_pos {X : Finset α} {t : ℕ} (ht : 1 ≤ t)
    {ℱ : Finset (Finset α)} (hsub : ℱ ⊆ X.powersetCard (2 * t)) (hcf : ℱ.IsCoverFree 2)
    {A : Finset α} (hAt : A ∈ X.powersetCard t) (hpos : 1 ≤ #(starSub ℱ A))
    {F T : Finset α} (hF : F ∈ ℱ) : A ∉ auxFam X ℱ t F T := by
  intro hA
  obtain ⟨F₀, hF₀⟩ := card_pos.mp hpos; obtain ⟨hF₀ℱ, hAF₀⟩ := mem_filter.mp hF₀
  obtain ⟨G, hG⟩ := card_eq_one.mp (auxFam_starSub_inter_eq_one ht hsub hcf hF hA)
  have hF_in : F ∈ ({G} : Finset (Finset α)) := hG ▸ mem_filter.mpr ⟨hF, inter_subset_right⟩
  have hF₀_in : F₀ ∈ ({G} : Finset (Finset α)) :=
    hG ▸ mem_filter.mpr ⟨hF₀ℱ, inter_subset_left.trans hAF₀⟩
  have hFF₀ : F₀ = F := (mem_singleton.mp hF₀_in).trans (mem_singleton.mp hF_in).symm
  subst hFF₀
  have hint_card : #(A ∩ F₀) = t - 1 := (mem_filter.mp hA).2.2.1
  rw [inter_eq_left.mpr hAF₀, (mem_powersetCard.mp hAt).2] at hint_card; omega

private lemma card_filter_auxFam_le_sub {X : Finset α} {t n : ℕ} (ht : 2 ≤ t)
    (hn : 2 * t + 1 < n) (hX : #X = n) {ℱ : Finset (Finset α)}
    (hsub : ℱ ⊆ X.powersetCard (2 * t)) (hcf : ℱ.IsCoverFree 2) (h3 : 3 ≤ #ℱ)
    {A : Finset α} (hAt : A ∈ X.powersetCard t)
    (hinj : Set.InjOn (fun F ↦ A ∩ F)
      ((ℱ.filter (fun F ↦ ∃ T ∈ F.powersetCard t, A ∈ auxFam X ℱ t F T)) : Set (Finset α)))
    (himg_sub : (ℱ.filter (fun F ↦ ∃ T ∈ F.powersetCard t, A ∈ auxFam X ℱ t F T)).image
      (fun F ↦ A ∩ F) ⊆ A.powersetCard (t - 1))
    (hpowA : #(A.powersetCard (t - 1)) = t)
    (hle_t : #(ℱ.filter (fun F ↦ ∃ T ∈ F.powersetCard t, A ∈ auxFam X ℱ t F T)) ≤ t) :
    #(ℱ.filter (fun F ↦ ∃ T ∈ F.powersetCard t, A ∈ auxFam X ℱ t F T)) ≤ n - 2 * t := by
  obtain ⟨hAX, hAc⟩ := mem_powersetCard.mp hAt
  let hit := ℱ.filter (fun F ↦ ∃ T ∈ F.powersetCard t, A ∈ auxFam X ℱ t F T)
  change #hit ≤ n - 2 * t
  by_cases hlt3 : n < 3 * t
  · rcases hit.eq_empty_or_nonempty with h_emp | ⟨F₁, hF₁⟩
    · rw [h_emp, card_empty]; omega
    · obtain ⟨hF₁ℱ, T₁, _, hA₁⟩ := mem_filter.mp hF₁
      have hno_sup : ∀ G ∈ ℱ, ¬ A ⊆ G := fun G hG hAG ↦
        auxFam_notMem_of_starSub_pos (by omega) hsub hcf hAt
          (card_pos.mpr ⟨G, mem_filter.mpr ⟨hG, hAG⟩⟩) hF₁ℱ hA₁
      obtain ⟨_, _, hint₁, e₁, _, he₁_deg, hF₁_eq⟩ := mem_filter.mp hA₁
      have hF₁_in_e : F₁ ∈ starSub ℱ (insert e₁ T₁) :=
        mem_filter.mpr ⟨hF₁ℱ, by rw [hF₁_eq]; exact insert_subset_insert e₁ subset_union_left⟩
      obtain ⟨F₂, hF₂_er⟩ := card_pos.mp
        (by rw [card_erase_of_mem hF₁_in_e]; omega : 0 < #((starSub ℱ (insert e₁ T₁)).erase F₁))
      obtain ⟨h21, hF₂_in⟩ := mem_erase.mp hF₂_er
      obtain ⟨hF₂ℱ, he₁T₁_F₂⟩ := mem_filter.mp hF₂_in
      obtain ⟨x, hx_eq⟩ := card_eq_one.mp
        (by have := card_sdiff_add_card_inter A F₁; omega : #(A \ F₁) = 1)
      have hxA : x ∈ A := (mem_sdiff.mp (hx_eq ▸ mem_singleton_self x)).1
      have hxnF₁ : x ∉ F₁ := (mem_sdiff.mp (hx_eq ▸ mem_singleton_self x)).2
      have hA_decomp : A = insert x (A ∩ F₁) := by
        have hs := (sdiff_union_inter A F₁).symm; rwa [hx_eq, singleton_union] at hs
      have htriple_ge : 3 * t ≤ n + #(A ∩ F₁ ∩ F₂) := by
        obtain ⟨hF₂X, hF₂c⟩ := mem_powersetCard.mp (hsub hF₂ℱ)
        have hmod := card_union_add_card_inter A F₂
        by_cases hxF₂ : x ∈ F₂
        · have hun_eq : A ∪ F₂ = F₁ ∪ F₂ := by
            ext z; simp only [mem_union]; refine ⟨?_, ?_⟩
            · rintro (hzA | hzF₂)
              · rcases mem_insert.mp (hA_decomp ▸ hzA) with rfl | hzint
                · exact Or.inr hxF₂
                · exact Or.inl (mem_inter.mp hzint).2
              · exact Or.inr hzF₂
            · rintro (hzF₁ | hzF₂)
              · rcases mem_insert.mp (hF₁_eq ▸ hzF₁) with hze | hzu
                · exact Or.inr (he₁T₁_F₂ (hze ▸ mem_insert_self e₁ T₁))
                · rcases mem_union.mp hzu with hzT₁ | hzint
                  · exact Or.inr (he₁T₁_F₂ (mem_insert_of_mem hzT₁))
                  · exact Or.inl (mem_inter.mp hzint).1
              · exact Or.inr hzF₂
          have hun_le : #(A ∪ F₂) ≤ n - 1 :=
            hun_eq ▸ card_union_le_pred_of_three_le (by omega) hX hsub hcf h3 hF₁ℱ hF₂ℱ h21.symm
          have hint_ins' : A ∩ F₂ = insert x ((A ∩ F₁) ∩ F₂) := by
            ext z; simp only [mem_inter, mem_insert]
            exact ⟨fun ⟨hzA, hzF₂⟩ ↦ (mem_insert.mp (hA_decomp ▸ hzA)).elim Or.inl
              (fun hzint ↦ Or.inr ⟨mem_inter.mp hzint, hzF₂⟩),
              fun h ↦ h.elim (fun hzx : z = x ↦ ⟨hzx.symm ▸ hxA, hzx.symm ▸ hxF₂⟩)
                (fun ⟨⟨hzA, _⟩, hzF₂⟩ ↦ ⟨hzA, hzF₂⟩)⟩
          have hcard_int : #(A ∩ F₂) = #(A ∩ F₁ ∩ F₂) + 1 := by
            rw [hint_ins', card_insert_of_notMem
              (fun h ↦ hxnF₁ (mem_inter.mp (mem_inter.mp h).1).2)]
          omega
        · have hun_le : #(A ∪ F₂) ≤ n := hX ▸ card_le_card (union_subset hAX hF₂X)
          have hint_eq : A ∩ F₂ = A ∩ F₁ ∩ F₂ := by
            ext z; simp only [mem_inter]
            exact ⟨fun ⟨hzA, hzF₂⟩ ↦ ⟨⟨hzA, (mem_inter.mp ((mem_insert.mp (hA_decomp ▸ hzA))
              |>.resolve_left (fun h : z = x ↦ hxF₂ (h ▸ hzF₂)))).2⟩, hzF₂⟩,
              fun ⟨⟨hzA, _⟩, hzF₂⟩ ↦ ⟨hzA, hzF₂⟩⟩
          have hcard_int := congrArg card hint_eq; omega
      let K := A ∩ F₁ ∩ F₂
      have hK_disj : Disjoint (hit.image (fun F ↦ A ∩ F)) (K.image (fun g ↦ A.erase g)) := by
        rw [disjoint_left]; intro D hD₁ hD₂
        obtain ⟨F₃, hF₃_hit, rfl⟩ := mem_image.mp hD₁; obtain ⟨g, hgK, heq_er⟩ := mem_image.mp hD₂
        have hF₃ℱ : F₃ ∈ ℱ := (mem_filter.mp hF₃_hit).1
        have hgA : g ∈ A := (mem_inter.mp (mem_inter.mp hgK).1).1
        have hgF₁ : g ∈ F₁ := (mem_inter.mp (mem_inter.mp hgK).1).2
        have hgF₂ : g ∈ F₂ := (mem_inter.mp hgK).2
        have hAer_F₃ : A.erase g ⊆ F₃ := heq_er ▸ inter_subset_right
        have hcov1 : F₁ ⊆ F₂ ∪ F₃ := fun z hzF₁ ↦ by
          rcases mem_insert.mp (hF₁_eq ▸ hzF₁) with hze | hzu
          · exact mem_union_left _ (he₁T₁_F₂ (hze ▸ mem_insert_self e₁ T₁))
          · rcases mem_union.mp hzu with hzT₁ | hzAF₁
            · exact mem_union_left _ (he₁T₁_F₂ (mem_insert_of_mem hzT₁))
            · exact if hzg : z = g then mem_union_left _ (hzg ▸ hgF₂)
                else mem_union_right _ (hAer_F₃ (mem_erase.mpr ⟨hzg, (mem_inter.mp hzAF₁).1⟩))
        exact (isCoverFree_two_iff_of_uniform (by omega : 1 ≤ 2 * t)
          (fun G hG ↦ (mem_powersetCard.mp (hsub hG)).2)).mp hcf F₁ hF₁ℱ F₂ hF₂ℱ F₃ hF₃ℱ h21.symm
          (fun heq ↦ hno_sup F₃ hF₃ℱ (insert_erase hgA ▸ insert_subset (heq ▸ hgF₁) hAer_F₃))
          (fun heq ↦ hno_sup F₃ hF₃ℱ (insert_erase hgA ▸ insert_subset (heq ▸ hgF₂) hAer_F₃)) hcov1
      have hK_sub : K.image (fun g ↦ A.erase g) ⊆ A.powersetCard (t - 1) := fun D hD ↦ by
        obtain ⟨g, hgK, rfl⟩ := mem_image.mp hD
        exact mem_powersetCard.mpr ⟨erase_subset g A,
          by rw [card_erase_of_mem (mem_inter.mp (mem_inter.mp hgK).1).1, hAc]⟩
      have hK_inj : Set.InjOn (fun g ↦ A.erase g) (K : Set α) := fun g₁ hg₁ g₂ _ heq ↦ by
        have heq' : A.erase g₁ = A.erase g₂ := heq
        have hnot : g₁ ∉ A.erase g₂ := heq' ▸ notMem_erase g₁ A
        by_contra hne
        exact hnot (mem_erase.mpr ⟨hne, (mem_inter.mp (mem_inter.mp hg₁).1).1⟩)
      have hsum_le : #hit + #(A ∩ F₁ ∩ F₂) ≤ t := by
        calc #hit + #(A ∩ F₁ ∩ F₂)
            = #(hit.image (fun F ↦ A ∩ F)) + #(K.image (fun g ↦ A.erase g)) := by
              rw [card_image_of_injOn hinj, card_image_of_injOn hK_inj]
          _ = #(hit.image (fun F ↦ A ∩ F) ∪ K.image (fun g ↦ A.erase g)) :=
              (card_union_of_disjoint hK_disj).symm
          _ ≤ #(A.powersetCard (t - 1)) := card_le_card (union_subset himg_sub hK_sub)
          _ = t := hpowA
      change #hit ≤ n - 2 * t; omega
  · exact hle_t.trans (by omega)

private lemma card_filter_auxFam_le_min {X : Finset α} {t n : ℕ} (ht : 2 ≤ t)
    (hn : 2 * t + 1 < n) (hX : #X = n) {ℱ : Finset (Finset α)}
    (hsub : ℱ ⊆ X.powersetCard (2 * t)) (hcf : ℱ.IsCoverFree 2) (h3 : 3 ≤ #ℱ)
    {A : Finset α} (hAt : A ∈ X.powersetCard t) :
    #(ℱ.filter (fun F ↦ ∃ T ∈ F.powersetCard t, A ∈ auxFam X ℱ t F T)) ≤ min t (n - 2 * t) ∧
      ∀ F ∈ ℱ, #((F.powersetCard t).filter (fun T ↦ A ∈ auxFam X ℱ t F T)) ≤ t + 1 := by
  obtain ⟨_, hAc⟩ := mem_powersetCard.mp hAt
  let hit := ℱ.filter (fun F ↦ ∃ T ∈ F.powersetCard t, A ∈ auxFam X ℱ t F T)
  have hhit_props : ∀ F ∈ hit, #(A ∩ F) = t - 1 ∧ #(starSub ℱ (A ∩ F)) = 1 := fun F hF ↦ by
    obtain ⟨hFℱ, T, _, hA⟩ := mem_filter.mp hF
    exact ⟨(mem_filter.mp hA).2.2.1, auxFam_starSub_inter_eq_one (by omega) hsub hcf hFℱ hA⟩
  have hinj : Set.InjOn (fun F ↦ A ∩ F) (hit : Set (Finset α)) := fun F₁ h₁ F₂ h₂ heq ↦ by
    obtain ⟨G, hG⟩ := card_eq_one.mp (hhit_props F₁ h₁).2
    have hm₁ : F₁ ∈ ({G} : Finset (Finset α)) :=
      hG ▸ mem_filter.mpr ⟨(mem_filter.mp h₁).1, inter_subset_right⟩
    have heq' : A ∩ F₁ = A ∩ F₂ := heq
    have hm₂ : F₂ ∈ ({G} : Finset (Finset α)) :=
      hG ▸ mem_filter.mpr ⟨(mem_filter.mp h₂).1, heq' ▸ inter_subset_right⟩
    exact (mem_singleton.mp hm₁).trans (mem_singleton.mp hm₂).symm
  have himg_sub : hit.image (fun F ↦ A ∩ F) ⊆ A.powersetCard (t - 1) := fun D hD ↦ by
    obtain ⟨F, hF, rfl⟩ := mem_image.mp hD
    exact mem_powersetCard.mpr ⟨inter_subset_left, (hhit_props F hF).1⟩
  have hpowA : #(A.powersetCard (t - 1)) = t := by
    rw [card_powersetCard, hAc, ← Nat.choose_symm (by omega : t - 1 ≤ t),
      show t - (t - 1) = 1 by omega, Nat.choose_one_right]
  have hle_t : #hit ≤ t :=
    (card_image_of_injOn hinj).symm.trans_le ((card_le_card himg_sub).trans_eq hpowA)
  refine ⟨le_min hle_t
    (card_filter_auxFam_le_sub ht hn hX hsub hcf h3 hAt hinj himg_sub hpowA hle_t), fun F hF ↦ ?_⟩
  let TF := (F.powersetCard t).filter (fun T ↦ A ∈ auxFam X ℱ t F T)
  rcases TF.eq_empty_or_nonempty with h_emp | ⟨T₀, hT₀⟩
  · change #TF ≤ t + 1; rw [h_emp, card_empty]; omega
  · have hint : #(A ∩ F) = t - 1 := (mem_filter.mp (mem_filter.mp hT₀).2).2.2.1
    have hsub_sdiff : TF ⊆ (F \ (A ∩ F)).powersetCard t := fun T hT ↦ by
      obtain ⟨hTp, hAT⟩ := mem_filter.mp hT; obtain ⟨hTF, hTc⟩ := mem_powersetCard.mp hTp
      have hdisj : Disjoint A T := (mem_filter.mp hAT).2.1
      exact mem_powersetCard.mpr ⟨fun z hzT ↦ mem_sdiff.mpr ⟨hTF hzT, fun hzint ↦
        disjoint_left.mp hdisj (mem_inter.mp hzint).1 hzT⟩, hTc⟩
    have hcard_sd : #(F \ (A ∩ F)) = t + 1 := by
      rw [card_sdiff_of_subset inter_subset_right, (mem_powersetCard.mp (hsub hF)).2, hint]; omega
    calc #TF ≤ #((F \ (A ∩ F)).powersetCard t) := card_le_card hsub_sdiff
      _ = (t + 1).choose t := by rw [card_powersetCard, hcard_sd]
      _ = t + 1 := by
        rw [← Nat.choose_symm (by omega : t ≤ t + 1), show t + 1 - t = 1 by omega,
          Nat.choose_one_right]

private noncomputable def weightVal (X : Finset α) (ℱ : Finset (Finset α)) (t n : ℕ)
    (T A : Finset α) : ℝ :=
  let d := #(starSub ℱ T)
  let t₀ := min t (n - 2 * t)
  if d = 1 then if A = T then 1 else 0
  else if d * t ≤ n - t then if A = T then (t : ℝ) / (n - t : ℕ) else 0
  else if A = T then 1 / (d : ℝ)
    else (#((starSub ℱ T).filter (fun F' ↦ A ∈ auxFam X ℱ t F' T)) : ℝ) /
      ((d : ℝ) * (t + 1 : ℝ) * (t₀ : ℝ))

private lemma sum_weightVal_over_A_props {X : Finset α} {t n : ℕ} (ht : 2 ≤ t)
    (hn : 2 * t + 1 < n) (hX : #X = n) {ℱ : Finset (Finset α)}
    (hsub : ℱ ⊆ X.powersetCard (2 * t)) {T : Finset α} (hT : T ∈ X.powersetCard t) :
    (#(starSub ℱ T) = 1 → ∑ A ∈ X.powersetCard t, weightVal X ℱ t n T A = 1) ∧
      (1 < #(starSub ℱ T) →
        (t : ℝ) / (n - t : ℕ) ≤ ∑ A ∈ X.powersetCard t, weightVal X ℱ t n T A) ∧
      (n - t < #(starSub ℱ T) * t →
        (t : ℝ) / (n - t : ℕ) < ∑ A ∈ X.powersetCard t, weightVal X ℱ t n T A) := by
  set d := #(starSub ℱ T)
  set t₀ := min t (n - 2 * t)
  have hd_eq1 : d = 1 → ∑ A ∈ X.powersetCard t, weightVal X ℱ t n T A = 1 := fun hd1 ↦ by
    rw [sum_congr rfl (fun A _ ↦ by simp [weightVal, d, hd1] : ∀ A ∈ X.powersetCard t,
      weightVal X ℱ t n T A = if A = T then 1 else 0), sum_ite_eq' _ T]; simp [hT]
  have hd_case3 : n - t < d * t →
      (t : ℝ) / (n - t : ℕ) < ∑ A ∈ X.powersetCard t, weightVal X ℱ t n T A := fun hgt ↦ by
    have hd_gt1 : 1 < d := by nlinarith [show t < n - t by omega]
    have hd_ne1 : d ≠ 1 := by omega
    have hd_not_le : ¬ d * t ≤ n - t := by omega
    have hfil_T : #((starSub ℱ T).filter (fun F' ↦ T ∈ auxFam X ℱ t F' T)) = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; intro F' _ hmem
      have hdisj := disjoint_self.mp (mem_filter.mp hmem).2.1
      have hTc := (mem_powersetCard.mp hT).2; rw [hdisj] at hTc; simp at hTc; omega
    have hw_split : ∑ A ∈ X.powersetCard t, weightVal X ℱ t n T A = 1 / (d : ℝ) +
        (∑ A ∈ X.powersetCard t, (#((starSub ℱ T).filter (fun F' ↦ A ∈ auxFam X ℱ t F' T)) : ℝ)) /
          ((d : ℝ) * (t + 1 : ℝ) * (t₀ : ℝ)) := by
      have hsum_div : (∑ A ∈ X.powersetCard t,
          (#((starSub ℱ T).filter (fun F' ↦ A ∈ auxFam X ℱ t F' T)) : ℝ)) /
            ((d : ℝ) * (t + 1 : ℝ) * (t₀ : ℝ)) = ∑ A ∈ X.powersetCard t,
              (#((starSub ℱ T).filter (fun F' ↦ A ∈ auxFam X ℱ t F' T)) : ℝ) /
                ((d : ℝ) * (t + 1 : ℝ) * (t₀ : ℝ)) := by simp_rw [div_eq_mul_inv, sum_mul]
      rw [← add_sum_erase _ _ hT, hsum_div, ← add_sum_erase (X.powersetCard t) _ hT]
      have hwT : weightVal X ℱ t n T T = 1 / (d : ℝ) := by simp [weightVal, d, hd_ne1, hd_not_le]
      rw [hwT, hfil_T]; simp only [CharP.cast_eq_zero, zero_div, zero_add]; congr 1
      exact sum_congr rfl fun A hA ↦ by
        simp [weightVal, d, t₀, hd_ne1, hd_not_le, (mem_erase.mp hA).1]
    have hsum_swap : ∑ A ∈ X.powersetCard t,
        (#((starSub ℱ T).filter (fun F' ↦ A ∈ auxFam X ℱ t F' T)) : ℝ) =
        ∑ F' ∈ starSub ℱ T, (#(auxFam X ℱ t F' T) : ℝ) := by
      norm_cast
      calc ∑ A ∈ X.powersetCard t, #((starSub ℱ T).filter (fun F' ↦ A ∈ auxFam X ℱ t F' T))
          = ∑ A ∈ X.powersetCard t, ∑ F' ∈ starSub ℱ T,
              if A ∈ auxFam X ℱ t F' T then 1 else 0 := sum_congr rfl fun _ _ ↦ card_filter _ _
        _ = ∑ F' ∈ starSub ℱ T, ∑ A ∈ X.powersetCard t,
              if A ∈ auxFam X ℱ t F' T then 1 else 0 := sum_comm
        _ = ∑ F' ∈ starSub ℱ T, #(auxFam X ℱ t F' T) := sum_congr rfl fun F' _ ↦ by
            rw [← card_filter, filter_mem_eq_inter,
              inter_eq_right.mpr (by rw [auxFam]; exact filter_subset _ _)]
    have hnt2_pos : (0 : ℝ) < ((n - 2 * t : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 2 * t)
    have ht0_pos : (0 : ℝ) < (t₀ : ℝ) := by exact_mod_cast (by omega : 0 < min t (n - 2 * t))
    have ht0_le : (t₀ : ℝ) ≤ ((n - 2 * t : ℕ) : ℝ) := by exact_mod_cast Nat.min_le_right t _
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hnt_pos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - t)
    have hgt_r : ((n - t : ℕ) : ℝ) < (d : ℝ) * (t : ℝ) := by exact_mod_cast hgt
    have haux_sum := sum_card_auxFam_ge ht hX hsub hT
    have hquot_ge : ((t : ℝ) * (d : ℝ) - ((n - t : ℕ) : ℝ)) / ((d : ℝ) * (t + 1 : ℝ)) ≤
        (∑ F' ∈ starSub ℱ T, (#(auxFam X ℱ t F' T) : ℝ)) /
          ((d : ℝ) * (t + 1 : ℝ) * (t₀ : ℝ)) := by
      have := mul_le_mul_of_nonneg_left ht0_le (by linarith : 0 ≤ (t : ℝ) * (d : ℝ) - (n - t : ℕ))
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hm_gt : (t + 1 : ℝ) < ((n - t : ℕ) : ℝ) := by exact_mod_cast (by omega : t + 1 < n - t)
    have hdiff : 1 / (d : ℝ) + ((t : ℝ) * (d : ℝ) - ((n - t : ℕ) : ℝ)) / ((d : ℝ) * (t + 1 : ℝ)) -
        (t : ℝ) / ((n - t : ℕ) : ℝ) = (((t : ℝ) * (d : ℝ) - ((n - t : ℕ) : ℝ)) *
          (((n - t : ℕ) : ℝ) - ((t : ℝ) + 1))) / ((d : ℝ) * (t + 1 : ℝ) * ((n - t : ℕ) : ℝ)) := by
      field_simp; ring
    rw [hw_split, hsum_swap]
    linarith [div_pos (mul_pos (by linarith : 0 < (t : ℝ) * (d : ℝ) - ((n - t : ℕ) : ℝ))
      (by linarith : 0 < ((n - t : ℕ) : ℝ) - ((t : ℝ) + 1)))
      (by positivity : 0 < (d : ℝ) * (t + 1 : ℝ) * ((n - t : ℕ) : ℝ))]
  refine ⟨hd_eq1, fun hdgt ↦ ?_, hd_case3⟩
  by_cases hle : d * t ≤ n - t
  · have hd_ne1 : d ≠ 1 := by omega
    rw [sum_congr rfl (fun A _ ↦ by simp [weightVal, d, hd_ne1, hle] : ∀ A ∈ X.powersetCard t,
      weightVal X ℱ t n T A = if A = T then (t : ℝ) / (n - t : ℕ) else 0), sum_ite_eq' _ T]
    simp [hT]
  · exact (hd_case3 (by omega)).le

private lemma sum_weightVal_over_T_le_one_of_zero {X : Finset α} {t n : ℕ} (ht : 2 ≤ t)
    (hn : 2 * t + 1 < n) (hX : #X = n) {ℱ : Finset (Finset α)}
    (hsub : ℱ ⊆ X.powersetCard (2 * t)) (hcf : ℱ.IsCoverFree 2) (h3 : 3 ≤ #ℱ)
    {A : Finset α} (hAt : A ∈ X.powersetCard t) (hdA0 : #(starSub ℱ A) = 0) :
    ∑ T ∈ X.powersetCard t, (#(starSub ℱ T) : ℝ) * weightVal X ℱ t n T A ≤ 1 := by
  set t₀ := min t (n - 2 * t)
  have ht0_pos : (0 : ℝ) < (t₀ : ℝ) := by exact_mod_cast (by omega : 0 < min t (n - 2 * t))
  have ht1_pos : (0 : ℝ) < (t + 1 : ℝ) := by positivity
  have hterm_le : ∀ T ∈ X.powersetCard t,
      (#(starSub ℱ T) : ℝ) * weightVal X ℱ t n T A ≤
        (#((starSub ℱ T).filter (fun F' ↦ A ∈ auxFam X ℱ t F' T)) : ℝ) /
          ((t + 1 : ℝ) * (t₀ : ℝ)) := fun T _ ↦ by
    by_cases hTA : A = T
    · subst hTA
      simpa [hdA0] using (by positivity : (0 : ℝ) ≤
        (#((starSub ℱ A).filter (fun F' ↦ A ∈ auxFam X ℱ t F' A)) : ℝ) /
          ((t + 1 : ℝ) * (t₀ : ℝ)))
    · set dT := #(starSub ℱ T)
      have hnonneg : (0 : ℝ) ≤
          (#((starSub ℱ T).filter (fun F' ↦ A ∈ auxFam X ℱ t F' T)) : ℝ) /
            ((t + 1 : ℝ) * (t₀ : ℝ)) := by positivity
      by_cases hd1 : dT = 1
      · simp [weightVal, dT, hd1, hTA, hnonneg]
      · by_cases hleT : dT * t ≤ n - t
        · simp [weightVal, dT, hd1, hleT, hTA, hnonneg]
        · have hdT_pos : 0 < dT := by
            have : 0 < t := by omega
            nlinarith
          have hdT_ne0 : (dT : ℝ) ≠ 0 := by exact_mod_cast hdT_pos.ne'
          have hw_val : weightVal X ℱ t n T A =
              (#((starSub ℱ T).filter (fun F' ↦ A ∈ auxFam X ℱ t F' T)) : ℝ) /
                ((dT : ℝ) * ((t + 1 : ℝ) * (t₀ : ℝ))) := by
            simp only [weightVal, dT, t₀, hd1, hleT, hTA, ↓reduceIte, mul_assoc]
          have heq_w : (#(starSub ℱ T) : ℝ) * weightVal X ℱ t n T A =
              (#((starSub ℱ T).filter (fun F' ↦ A ∈ auxFam X ℱ t F' T)) : ℝ) /
                ((t + 1 : ℝ) * (t₀ : ℝ)) := by
            change (dT : ℝ) * weightVal X ℱ t n T A = _; rw [hw_val]; field_simp
          exact heq_w.le
  obtain ⟨hhit_le, hTF_le⟩ := card_filter_auxFam_le_min ht hn hX hsub hcf h3 hAt
  have htot_nat : ∑ T ∈ X.powersetCard t,
      #((starSub ℱ T).filter (fun F' ↦ A ∈ auxFam X ℱ t F' T)) ≤ (t + 1) * t₀ := by
    have hcount : ∑ T ∈ X.powersetCard t,
        #((starSub ℱ T).filter (fun F' ↦ A ∈ auxFam X ℱ t F' T)) =
          ∑ F ∈ ℱ, #((F.powersetCard t).filter (fun T ↦ A ∈ auxFam X ℱ t F T)) := by
      calc ∑ T ∈ X.powersetCard t, #((starSub ℱ T).filter (fun F' ↦ A ∈ auxFam X ℱ t F' T))
          = ∑ T ∈ X.powersetCard t, ∑ F ∈ ℱ,
              if T ⊆ F ∧ A ∈ auxFam X ℱ t F T then 1 else 0 := sum_congr rfl fun T _ ↦ by
            rw [← card_filter]; congr 1; ext F; simp [starSub, and_assoc]
        _ = ∑ F ∈ ℱ, ∑ T ∈ X.powersetCard t,
              if T ⊆ F ∧ A ∈ auxFam X ℱ t F T then 1 else 0 := sum_comm
        _ = _ := sum_congr rfl fun F hF ↦ by
            have hFX : F ⊆ X := (mem_powersetCard.mp (hsub hF)).1
            rw [← card_filter]; congr 1; ext T; simp only [mem_filter, mem_powersetCard]
            exact ⟨fun ⟨⟨_, hTc⟩, hTF, hA⟩ ↦ ⟨⟨hTF, hTc⟩, hA⟩,
              fun ⟨⟨hTF, hTc⟩, hA⟩ ↦ ⟨⟨hTF.trans hFX, hTc⟩, hTF, hA⟩⟩
    rw [hcount]
    let hit := ℱ.filter (fun F ↦ ∃ T ∈ F.powersetCard t, A ∈ auxFam X ℱ t F T)
    have hsub_hit : ∑ F ∈ ℱ, #((F.powersetCard t).filter (fun T ↦ A ∈ auxFam X ℱ t F T)) =
        ∑ F ∈ hit, #((F.powersetCard t).filter (fun T ↦ A ∈ auxFam X ℱ t F T)) := by
      symm; refine sum_subset (filter_subset _ ℱ) fun F hF hnot ↦ ?_
      rw [mem_filter, not_and] at hnot; have hno := hnot hF; push Not at hno
      rw [card_eq_zero, filter_eq_empty_iff]; exact hno
    rw [hsub_hit]
    calc ∑ F ∈ hit, #((F.powersetCard t).filter (fun T ↦ A ∈ auxFam X ℱ t F T))
        ≤ ∑ _F ∈ hit, (t + 1) := sum_le_sum fun F hF ↦ hTF_le F (mem_filter.mp hF).1
      _ = #hit * (t + 1) := by simp
      _ ≤ t₀ * (t + 1) := Nat.mul_le_mul_right _ hhit_le
      _ = (t + 1) * t₀ := Nat.mul_comm _ _
  calc ∑ T ∈ X.powersetCard t, (#(starSub ℱ T) : ℝ) * weightVal X ℱ t n T A
      ≤ ∑ T ∈ X.powersetCard t, (#((starSub ℱ T).filter (fun F' ↦ A ∈ auxFam X ℱ t F' T)) : ℝ) /
          ((t + 1 : ℝ) * (t₀ : ℝ)) := sum_le_sum hterm_le
    _ = (∑ T ∈ X.powersetCard t,
          (#((starSub ℱ T).filter (fun F' ↦ A ∈ auxFam X ℱ t F' T)) : ℝ)) /
            ((t + 1 : ℝ) * (t₀ : ℝ)) := by simp_rw [div_eq_mul_inv, sum_mul]
    _ ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast htot_nat

private lemma sum_weightVal_over_FT_le_one {X : Finset α} {t n : ℕ} (ht : 2 ≤ t)
    (hn : 2 * t + 1 < n) (hX : #X = n) {ℱ : Finset (Finset α)}
    (hsub : ℱ ⊆ X.powersetCard (2 * t)) (hcf : ℱ.IsCoverFree 2) (h3 : 3 ≤ #ℱ)
    {A : Finset α} (hAt : A ∈ X.powersetCard t) :
    (∑ F ∈ ℱ, ∑ T ∈ F.powersetCard t, weightVal X ℱ t n T A ≤ 1) ∧
      ((∀ T ∈ X.powersetCard t, #(starSub ℱ T) * t ≤ n - t) →
        ∑ F ∈ ℱ, ∑ T ∈ F.powersetCard t, weightVal X ℱ t n T A =
          if #(starSub ℱ A) = 0 then 0
          else if #(starSub ℱ A) = 1 then 1
          else ((#(starSub ℱ A) * t : ℕ) : ℝ) / (n - t : ℕ)) := by
  have hswap : ∀ f : Finset α → ℝ,
      ∑ F ∈ ℱ, ∑ T ∈ F.powersetCard t, f T =
        ∑ T ∈ X.powersetCard t, (#(starSub ℱ T) : ℝ) * f T := fun f ↦ by
    calc ∑ F ∈ ℱ, ∑ T ∈ F.powersetCard t, f T
        = ∑ F ∈ ℱ, ∑ T ∈ X.powersetCard t, if T ⊆ F then f T else 0 := sum_congr rfl fun F hF ↦ by
          have hFX : F ⊆ X := (mem_powersetCard.mp (hsub hF)).1
          rw [← sum_filter]; congr 1; ext T; simp only [mem_filter, mem_powersetCard]
          exact ⟨fun hTF ↦ ⟨⟨hTF.1.trans hFX, hTF.2⟩, hTF.1⟩, fun ⟨⟨_, hTc⟩, hTF⟩ ↦ ⟨hTF, hTc⟩⟩
      _ = ∑ T ∈ X.powersetCard t, ∑ F ∈ ℱ, if T ⊆ F then f T else 0 := sum_comm
      _ = _ := sum_congr rfl fun T _ ↦ by rw [← sum_filter, starSub, sum_const, nsmul_eq_mul]
  rw [hswap]
  have hnt_pos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - t)
  have hno_case3 : (∀ T ∈ X.powersetCard t, #(starSub ℱ T) * t ≤ n - t) →
      ∑ T ∈ X.powersetCard t, (#(starSub ℱ T) : ℝ) * weightVal X ℱ t n T A =
        if #(starSub ℱ A) = 0 then 0
        else if #(starSub ℱ A) = 1 then 1
        else ((#(starSub ℱ A) * t : ℕ) : ℝ) / (n - t : ℕ) := fun hle_all ↦ by
    have hzero_off : ∀ T ∈ (X.powersetCard t).erase A,
        (#(starSub ℱ T) : ℝ) * weightVal X ℱ t n T A = 0 := fun T hT ↦ by
      obtain ⟨hTA, hTX⟩ := mem_erase.mp hT
      have hAT : A ≠ T := hTA.symm; have hleT := hle_all T hTX
      by_cases hd1 : #(starSub ℱ T) = 1 <;> simp [weightVal, hd1, hleT, hAT]
    rw [← add_sum_erase _ _ hAt, sum_eq_zero hzero_off, add_zero]
    set dA := #(starSub ℱ A)
    by_cases hd0 : dA = 0
    · simp [hd0]
    · by_cases hd1 : dA = 1
      · simp [weightVal, dA, hd1]
      · simp only [weightVal, dA, hd0, hd1, hle_all A hAt, ↓reduceIte]; push_cast; ring
  refine ⟨?_, hno_case3⟩
  by_cases hposA : 1 ≤ #(starSub ℱ A)
  · have hzero_off : ∀ T ∈ (X.powersetCard t).erase A,
        (#(starSub ℱ T) : ℝ) * weightVal X ℱ t n T A = 0 := fun T hT ↦ by
      have hAT : A ≠ T := (mem_erase.mp hT).1.symm
      have hfil0 : #((starSub ℱ T).filter (fun F' ↦ A ∈ auxFam X ℱ t F' T)) = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        exact fun F' hF' ↦
          auxFam_notMem_of_starSub_pos (by omega) hsub hcf hAt hposA (mem_filter.mp hF').1
      by_cases hd1 : #(starSub ℱ T) = 1
      · simp [weightVal, hd1, hAT]
      · by_cases hleT : #(starSub ℱ T) * t ≤ n - t <;> simp [weightVal, hd1, hleT, hAT, hfil0]
    rw [← add_sum_erase _ _ hAt, sum_eq_zero hzero_off, add_zero]
    set dA := #(starSub ℱ A)
    by_cases hd1 : dA = 1
    · simp [weightVal, dA, hd1]
    · by_cases hleA : dA * t ≤ n - t
      · simp only [weightVal, dA, hd1, hleA, ↓reduceIte]
        rw [mul_div_assoc', div_le_one hnt_pos]; exact_mod_cast hleA
      · have hdA_ne0 : (dA : ℝ) ≠ 0 := by exact_mod_cast (by omega : dA ≠ 0)
        simp only [weightVal, dA, hd1, hleA, ↓reduceIte, one_div]; rw [mul_inv_cancel₀ hdA_ne0]
  · exact sum_weightVal_over_T_le_one_of_zero ht hn hX hsub hcf h3 hAt (by omega)

private lemma card_inter_le_of_forall_starSub_pos {X : Finset α} {t n : ℕ} (ht : 2 ≤ t)
    (hn : 2 * t + 1 < n) (hX : #X = n) {ℱ : Finset (Finset α)}
    (hsub : ℱ ⊆ X.powersetCard (2 * t)) (hcf : ℱ.IsCoverFree 2) (h3 : 3 ≤ #ℱ)
    (hA_pos : ∀ A ∈ X.powersetCard t, 1 ≤ #(ℱ.filter (A ⊆ ·)))
    {F₁ F₂ : Finset α} (h₁ : F₁ ∈ ℱ) (h₂ : F₂ ∈ ℱ) (hne : F₁ ≠ F₂) : #(F₁ ∩ F₂) ≤ t := by
  by_contra! hgt_int
  obtain ⟨U, hU_sub, hUc⟩ := exists_subset_card_eq (by omega : t + 1 ≤ #(F₁ ∩ F₂))
  have hUF₁ : U ⊆ F₁ := hU_sub.trans inter_subset_left
  have hUF₂ : U ⊆ F₂ := hU_sub.trans inter_subset_right
  obtain ⟨hF₁X, hF₁c⟩ := mem_powersetCard.mp (hsub h₁)
  have hF₂X : F₂ ⊆ X := (mem_powersetCard.mp (hsub h₂)).1
  have hun_le := card_union_le_pred_of_three_le (by omega) hX hsub hcf h3 h₁ h₂ hne
  obtain ⟨y, hy⟩ := card_pos.mp
    (by rw [card_sdiff_of_subset (union_subset hF₁X hF₂X), hX]; omega : 0 < #(X \ (F₁ ∪ F₂)))
  obtain ⟨hyX, hyn12⟩ := mem_sdiff.mp hy
  have hAt : insert y (F₁ \ U) ∈ X.powersetCard t := mem_powersetCard.mpr
    ⟨insert_subset hyX (sdiff_subset.trans hF₁X), by
      rw [card_insert_of_notMem (fun h ↦ hyn12 (mem_union_left _ (sdiff_subset h))),
        card_sdiff_of_subset hUF₁, hF₁c, hUc]; omega⟩
  obtain ⟨F₃, hF₃⟩ := card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hA_pos _ hAt))
  obtain ⟨h₃, hAF₃⟩ := mem_filter.mp hF₃
  have hyF₃ : y ∈ F₃ := hAF₃ (mem_insert_self _ _)
  exact (isCoverFree_two_iff_of_uniform (by omega : 1 ≤ 2 * t)
    (fun G hG ↦ (mem_powersetCard.mp (hsub hG)).2)).mp hcf F₁ h₁ F₂ h₂ F₃ h₃ hne
    (fun h ↦ hyn12 (mem_union_left _ (h ▸ hyF₃))) (fun h ↦ hyn12 (mem_union_right _ (h ▸ hyF₃)))
    fun z hz ↦ if hzU : z ∈ U then mem_union_left _ (hUF₂ hzU)
      else mem_union_right _ (hAF₃ (mem_insert_of_mem (mem_sdiff.mpr ⟨hz, hzU⟩)))

private lemma privSets_partition_and_sum {X : Finset α} {t n : ℕ} (ht : 2 ≤ t)
    (hn : 2 * t + 1 < n) (hX : #X = n) {ℱ : Finset (Finset α)}
    (hsub : ℱ ⊆ X.powersetCard (2 * t)) {F : Finset α} (hF : F ∈ ℱ) :
    F.powersetCard t = privSets ℱ t F ∪ nonPrivSets ℱ t F ∧
      Disjoint (privSets ℱ t F) (nonPrivSets ℱ t F) ∧
      ∑ T ∈ privSets ℱ t F, ∑ A ∈ X.powersetCard t, weightVal X ℱ t n T A =
        (#(privSets ℱ t F) : ℝ) := by
  have hFX : F ⊆ X := (mem_powersetCard.mp (hsub hF)).1
  refine ⟨?_, disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega, ?_⟩
  · ext T; simp only [privSets, nonPrivSets, mem_union, mem_filter, mem_powersetCard]
    refine ⟨fun ⟨hTF, hTc⟩ ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (card_pos.mpr ⟨F, mem_filter.mpr ⟨hF, hTF⟩⟩) :
      1 ≤ #(starSub ℱ T)) with heq | hlt
    · exact Or.inl ⟨⟨hTF, hTc⟩, heq.symm⟩
    · exact Or.inr ⟨⟨hTF, hTc⟩, hlt⟩
  · rw [show (#(privSets ℱ t F) : ℝ) = ∑ _T ∈ privSets ℱ t F, (1 : ℝ) by simp]
    exact sum_congr rfl fun T hT ↦ (sum_weightVal_over_A_props ht hn hX hsub
      (powersetCard_mono hFX (mem_filter.mp hT).1)).1 (mem_filter.mp hT).2

/-- **Erdős–Frankl–Füredi Weight Bound and Tightness Equations** (`t ≥ 2`, `2 * t + 1 < n`): for
every `(2 * t)`-uniform `2`-cover-free family `ℱ ⊆ X.powersetCard (2 * t)` on `#X = n`,
`#ℱ * (2 * t - 1).choose t ≤ (n - 1).choose t`. Moreover, if equality holds, then `3 ≤ #ℱ`, every
block `F ∈ ℱ` contains `(2 * t - 1).choose t` private `t`-subsets and `(2 * t - 1).choose t`
non-private `t`-subsets, every `t`-subset `A ∈ X.powersetCard t` has `#(ℱ.filter (A ⊆ ·)) ≥ 1` with
`#(ℱ.filter (A ⊆ ·)) * t = n - t` whenever `1 < #(ℱ.filter (A ⊆ ·))`, and any two distinct blocks
`F₁, F₂ ∈ ℱ` satisfy `#(F₁ ∩ F₂) ≤ t`. -/
theorem card_mul_choose_le_and_tight_of_even_isCoverFree_two {X : Finset α} {t n : ℕ}
    (ht : 2 ≤ t) (hn : 2 * t + 1 < n) (hX : #X = n) {ℱ : Finset (Finset α)}
    (hsub : ℱ ⊆ X.powersetCard (2 * t)) (hcf : ℱ.IsCoverFree 2) :
    #ℱ * (2 * t - 1).choose t ≤ (n - 1).choose t ∧
      (#ℱ * (2 * t - 1).choose t = (n - 1).choose t →
        3 ≤ #ℱ ∧
          (∀ F ∈ ℱ,
            #((F.powersetCard t).filter (fun T ↦ #(ℱ.filter (T ⊆ ·)) = 1)) =
              (2 * t - 1).choose t ∧
            #((F.powersetCard t).filter (fun T ↦ 1 < #(ℱ.filter (T ⊆ ·)))) =
              (2 * t - 1).choose t) ∧
          (∀ A ∈ X.powersetCard t,
            1 ≤ #(ℱ.filter (A ⊆ ·)) ∧
              (1 < #(ℱ.filter (A ⊆ ·)) → #(ℱ.filter (A ⊆ ·)) * t = n - t)) ∧
          (∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ≠ F₂ → #(F₁ ∩ F₂) ≤ t)) := by
  by_cases hle2 : #ℱ ≤ 2
  · have hlt := card_mul_choose_lt_of_card_le_two ht hn hle2
    exact ⟨hlt.le, fun heq ↦ absurd heq hlt.ne⟩
  · have h3 : 3 ≤ #ℱ := by omega
    set c := (2 * t - 1).choose t
    have hnt_pos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - t)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hgap_pos : (0 : ℝ) < 1 - (t : ℝ) / ((n - t : ℕ) : ℝ) := by
      rw [sub_pos, div_lt_one hnt_pos]; exact_mod_cast (by omega : t < n - t)
    have hn_eq : ((n - t : ℕ) : ℝ) + (t : ℝ) = (n : ℝ) :=
      by exact_mod_cast Nat.sub_add_cancel (by omega : t ≤ n)
    have hid_of : ∀ F ∈ ℱ, (#(privSets ℱ t F) : ℝ) +
        (#(nonPrivSets ℱ t F) : ℝ) * ((t : ℝ) / ((n - t : ℕ) : ℝ)) -
          (c : ℝ) * ((n : ℝ) / ((n - t : ℕ) : ℝ)) =
        ((#(privSets ℱ t F) : ℝ) - (c : ℝ)) * (1 - (t : ℝ) / ((n - t : ℕ) : ℝ)) := fun F hF ↦ by
      have hsum_r : (#(privSets ℱ t F) : ℝ) + (#(nonPrivSets ℱ t F) : ℝ) = 2 * (c : ℝ) :=
        by exact_mod_cast (privSets_props (by omega) hsub hcf hF).1
      have hnon : (#(nonPrivSets ℱ t F) : ℝ) = 2 * (c : ℝ) - (#(privSets ℱ t F) : ℝ) := by linarith
      rw [hnon, ← hn_eq]; field_simp; ring
    have hF_low1 : ∀ F ∈ ℱ, (c : ℝ) * ((n : ℝ) / ((n - t : ℕ) : ℝ)) ≤
        (#(privSets ℱ t F) : ℝ) + (#(nonPrivSets ℱ t F) : ℝ) * ((t : ℝ) / ((n - t : ℕ) : ℝ)) :=
      fun F hF ↦ by
        have hge_r : (c : ℝ) ≤ (#(privSets ℱ t F) : ℝ) :=
          by exact_mod_cast (privSets_props (by omega) hsub hcf hF).2
        nlinarith [hid_of F hF]
    have hF_low2 : ∀ F ∈ ℱ,
        (#(privSets ℱ t F) : ℝ) + (#(nonPrivSets ℱ t F) : ℝ) * ((t : ℝ) / ((n - t : ℕ) : ℝ)) ≤
          ∑ T ∈ F.powersetCard t, ∑ A ∈ X.powersetCard t, weightVal X ℱ t n T A := fun F hF ↦ by
      obtain ⟨hpart, hdisj, hpsum⟩ := privSets_partition_and_sum ht hn hX hsub hF
      rw [hpart, sum_union hdisj, hpsum]
      have hnon_ge : (#(nonPrivSets ℱ t F) : ℝ) * ((t : ℝ) / ((n - t : ℕ) : ℝ)) ≤
          ∑ T ∈ nonPrivSets ℱ t F, ∑ A ∈ X.powersetCard t, weightVal X ℱ t n T A := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun T hT ↦ (sum_weightVal_over_A_props ht hn hX hsub (powersetCard_mono
          (mem_powersetCard.mp (hsub hF)).1 (mem_filter.mp hT).1)).2.1 (mem_filter.mp hT).2
      linarith
    have htot_swap : ∑ F ∈ ℱ, ∑ T ∈ F.powersetCard t, ∑ A ∈ X.powersetCard t,
        weightVal X ℱ t n T A =
        ∑ A ∈ X.powersetCard t, ∑ F ∈ ℱ, ∑ T ∈ F.powersetCard t, weightVal X ℱ t n T A :=
      (sum_congr rfl fun _ _ ↦ sum_comm).trans sum_comm
    have hA_up : ∀ A ∈ X.powersetCard t,
        ∑ F ∈ ℱ, ∑ T ∈ F.powersetCard t, weightVal X ℱ t n T A ≤ 1 :=
      fun A hAt ↦ (sum_weightVal_over_FT_le_one ht hn hX hsub hcf h3 hAt).1
    have hbinom_eq : (n.choose t : ℝ) = ((n - 1).choose t : ℝ) * ((n : ℝ) / ((n - t : ℕ) : ℝ)) := by
      have hid_r : (n : ℝ) * ((n - 1).choose t : ℝ) = ((n - t : ℕ) : ℝ) * (n.choose t : ℝ) :=
        by exact_mod_cast mul_choose_pred_eq (by omega : 1 ≤ n) (t := t)
      rw [mul_div_assoc', eq_div_iff hnt_pos.ne']; linarith
    have hchain1 : (#ℱ : ℝ) * (c : ℝ) * ((n : ℝ) / ((n - t : ℕ) : ℝ)) ≤
        ∑ F ∈ ℱ, ((#(privSets ℱ t F) : ℝ) +
          (#(nonPrivSets ℱ t F) : ℝ) * ((t : ℝ) / ((n - t : ℕ) : ℝ))) := by
      rw [show (#ℱ : ℝ) * (c : ℝ) * ((n : ℝ) / ((n - t : ℕ) : ℝ)) =
        ∑ _F ∈ ℱ, (c : ℝ) * ((n : ℝ) / ((n - t : ℕ) : ℝ)) by simp [mul_assoc]]
      exact sum_le_sum hF_low1
    have hchain2 := sum_le_sum hF_low2
    have hchain3 : ∑ A ∈ X.powersetCard t,
        ∑ F ∈ ℱ, ∑ T ∈ F.powersetCard t, weightVal X ℱ t n T A ≤ (n.choose t : ℝ) :=
      (sum_le_sum hA_up).trans_eq (by simp [card_powersetCard, hX])
    have htot_le := hchain1.trans (hchain2.trans (htot_swap.trans_le (hchain3.trans_eq hbinom_eq)))
    refine ⟨by exact_mod_cast le_of_mul_le_mul_right htot_le (div_pos hn_pos hnt_pos),
      fun heq_nat ↦ ?_⟩
    have heq_real : (#ℱ : ℝ) * (c : ℝ) = ((n - 1).choose t : ℝ) := by exact_mod_cast heq_nat
    have hlow_all : ((n - 1).choose t : ℝ) * ((n : ℝ) / ((n - t : ℕ) : ℝ)) ≤
        ∑ F ∈ ℱ, ((#(privSets ℱ t F) : ℝ) +
          (#(nonPrivSets ℱ t F) : ℝ) * ((t : ℝ) / ((n - t : ℕ) : ℝ))) :=
      by simpa [heq_real] using hchain1
    have hblocks : ∀ F ∈ ℱ,
        #((F.powersetCard t).filter (fun T ↦ #(ℱ.filter (T ⊆ ·)) = 1)) = c ∧
          #((F.powersetCard t).filter (fun T ↦ 1 < #(ℱ.filter (T ⊆ ·)))) = c := by
      have hstart : ∑ _F ∈ ℱ, (c : ℝ) * ((n : ℝ) / ((n - t : ℕ) : ℝ)) =
          ((n - 1).choose t : ℝ) * ((n : ℝ) / ((n - t : ℕ) : ℝ)) := by simp [← mul_assoc, heq_real]
      have heq1 := le_antisymm (hchain2.trans (htot_swap.trans_le
        (hchain3.trans_eq (hbinom_eq.trans hstart.symm)))) (sum_le_sum hF_low1)
      intro F hF
      have hFeq := (sum_eq_sum_iff_of_le hF_low1).mp heq1.symm F hF
      have hsum_r : (#(privSets ℱ t F) : ℝ) + (#(nonPrivSets ℱ t F) : ℝ) = 2 * (c : ℝ) :=
        by exact_mod_cast (privSets_props (by omega) hsub hcf hF).1
      have hpriv_r : (#(privSets ℱ t F) : ℝ) = (c : ℝ) := by nlinarith [hid_of F hF]
      exact ⟨by exact_mod_cast hpriv_r,
        by exact_mod_cast (by linarith : (#(nonPrivSets ℱ t F) : ℝ) = c)⟩
    have hA_deg : ∀ A ∈ X.powersetCard t,
        1 ≤ #(ℱ.filter (A ⊆ ·)) ∧
          (1 < #(ℱ.filter (A ⊆ ·)) → #(ℱ.filter (A ⊆ ·)) * t = n - t) := by
      have heq2 := le_antisymm
        (htot_swap.trans_le (hchain3.trans (hbinom_eq.trans_le hlow_all))) hchain2
      have hrhs : ∑ _A ∈ X.powersetCard t, (1 : ℝ) = (n.choose t : ℝ) := by
        simp [card_powersetCard, hX]
      have heq3 := le_antisymm (sum_le_sum hA_up)
        ((hrhs.trans hbinom_eq).trans_le (hlow_all.trans (hchain2.trans_eq htot_swap)))
      have hno_gt : ∀ T ∈ X.powersetCard t, #(starSub ℱ T) * t ≤ n - t := fun T hT ↦ by
        by_contra! hgt
        obtain ⟨F, hFT⟩ := card_pos.mp (by nlinarith [show 0 < t by omega] : 0 < #(starSub ℱ T))
        obtain ⟨hF, hTF⟩ := mem_filter.mp hFT
        have hT_non : T ∈ nonPrivSets ℱ t F :=
          mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hTF, (mem_powersetCard.mp hT).2⟩,
            by nlinarith [show t < n - t by omega]⟩
        obtain ⟨hpart, hdisj, hpsum⟩ := privSets_partition_and_sum ht hn hX hsub hF
        have hFeq := (sum_eq_sum_iff_of_le hF_low2).mp heq2.symm F hF
        rw [hpart, sum_union hdisj, hpsum] at hFeq
        have hnon_gt : (#(nonPrivSets ℱ t F) : ℝ) * ((t : ℝ) / ((n - t : ℕ) : ℝ)) <
            ∑ S ∈ nonPrivSets ℱ t F, ∑ A ∈ X.powersetCard t, weightVal X ℱ t n S A := by
          rw [← nsmul_eq_mul, ← sum_const]
          exact sum_lt_sum (fun S hS ↦ (sum_weightVal_over_A_props ht hn hX hsub
            (powersetCard_mono (mem_powersetCard.mp (hsub hF)).1 (mem_filter.mp hS).1)).2.1
            (mem_filter.mp hS).2) ⟨T, hT_non, (sum_weightVal_over_A_props ht hn hX hsub hT).2.2 hgt⟩
        linarith
      intro A hAt
      have hA_eq1 := (sum_eq_sum_iff_of_le hA_up).mp heq3 A hAt
      rw [(sum_weightVal_over_FT_le_one ht hn hX hsub hcf h3 hAt).2 hno_gt] at hA_eq1
      set dA := #(starSub ℱ A)
      by_cases hd0 : dA = 0
      · simp [hd0] at hA_eq1
      · refine ⟨Nat.pos_of_ne_zero hd0, fun hdgt ↦ ?_⟩
        have hd1 : dA ≠ 1 := hdgt.ne'
        simp only [hd0, hd1, ↓reduceIte] at hA_eq1
        exact_mod_cast (div_eq_one_iff_eq hnt_pos.ne').mp hA_eq1
    exact ⟨h3, hblocks, hA_deg, fun F₁ h₁ F₂ h₂ hne ↦ card_inter_le_of_forall_starSub_pos ht hn hX
      hsub hcf h3 (fun A hA ↦ (hA_deg A hA).1) h₁ h₂ hne⟩

end EvenWeightBound
end Finset

section EquivTransport
open Finset

namespace Equiv

/-- Equivalence transport for `Finset.IsSteinerSystemOn`. -/
@[simp, grind =]
theorem isSteinerSystemOn_map_iff {α β : Type*} (e : α ≃ β) {t k : ℕ} {U : Finset α}
    {𝒮 : Finset (Finset α)} :
    IsSteinerSystemOn t k (map e.toEmbedding U)
      (map (mapEmbedding e.toEmbedding).toEmbedding 𝒮) ↔ IsSteinerSystemOn t k U 𝒮 :=
  isSteinerSystemOn_map_embedding_iff e.toEmbedding

/-- Equivalence transport for `Finset.IsSteinerSystem`. -/
@[simp, grind =]
theorem isSteinerSystem_map_iff {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) {t k : ℕ}
    {𝒮 : Finset (Finset α)} :
    IsSteinerSystem t k (map (mapEmbedding e.toEmbedding).toEmbedding 𝒮) ↔
      IsSteinerSystem t k 𝒮 := by
  have hU : map e.toEmbedding (univ : Finset α) = (univ : Finset β) := by ext y; simp
  rw [isSteinerSystem_def, isSteinerSystem_def, ← hU]; exact e.isSteinerSystemOn_map_iff

end Equiv
end EquivTransport
