module

public import PaperLib.Combinatorics.SetFamily.CoverFree
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Private Subsets, Füredi's Threshold Bound, and the Alon–Asodi Lower Bound

This module develops the structural and quantitative lower-bound theory for $r$-cover-free set
families on finite ground sets:
1. Exact-$r$-subset and $r$-tuple union characterizations of `Finset.IsCoverFree` requiring no
   separate nonemptiness assumption once the family is non-degenerate (`r + 1 ≤ ℱ.card` or
   `2 ≤ ℱ.card`).
2. Füredi's quadratic lower bound `(r + 2).choose 2 + 1 ≤ coverFreeThreshold r` on the
   Erdős–Frankl–Füredi threshold (`r ≥ 1`), implying `ℱ.card ≤ X.card` whenever
   `X.card ≤ (r + 2).choose 2`.
3. One-step deletion-projection, global greedy size-capping, Erdős–Frankl–Füredi private-subset
   chunking, the continuous binomial prefix bound, and Füredi's local $t$-peeling dichotomy.
4. The Alon–Asodi lower bound (Alon–Asodi 2005, Lemma 2.8): for `2 ≤ d`, `2 ≤ r ≤ 2 * √d`, and
   any `r`-cover-free family `ℱ` of `d` subsets of a finite ground set `X`,
   `(1 / 10) * (r ^ 2 * log (d - r / 2) / log r) < X.card`, together with intended-domain
   non-vacuity and `r = 1` boundary sharpness witnesses.

## Main declarations

- `Finset.isCoverFree_iff_card_eq`, `Finset.isCoverFree_iff_forall_fin`: exact-$r$-subfamily and
  `Fin r`-indexed union characterizations of `Finset.IsCoverFree`.
- `Finset.choose_add_two_two_succ_le_coverFreeThreshold`,
  `Finset.coverFreeMax_le_self_of_le_choose`, `Finset.IsCoverFree.card_le_of_le_choose`,
  `Finset.IsCoverFree.card_le_card_of_subset_of_le_choose`: Füredi's quadratic threshold bound and
  its linear family-size consequences.
- `Finset.IsCoverFree.injOn_sdiff_of_mem`, `Finset.IsCoverFree.image_sdiff_erase`,
  `Finset.IsCoverFree.exists_size_cap_projection`: deletion-projection and global greedy
  size-capping.
- `Finset.IsCoverFree.card_le_sum_choose_of_card_le_mul`,
  `Finset.IsCoverFree.one_add_card_le_sum_range_choose`,
  `Finset.sum_range_choose_le_exp_mul_div_pow`,
  `Finset.IsCoverFree.card_le_or_card_mul_choose_le_choose`: private-subset chunking, continuous
  binomial prefix estimates, and Füredi's local $t$-peeling bound.
- `Finset.IsCoverFree.alon_asodi_lt_card`, `Finset.IsCoverFree.alon_asodi_lt_fintype_card`,
  `Finset.alon_asodi_lt_card_of_forall_card_eq`,
  `Finset.exists_isCoverFree_alon_asodi_witness`,
  `Finset.exists_isCoverFree_one_not_alon_asodi`: the Alon–Asodi lower bound and boundary
  sharpness witnesses.

## References

* Matěj Trödler, Jan Volec, Jan Vybíral, *A tight lower bound on the minimal dispersion*,
  arXiv:2311.10666 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Finset

/-! ### Exact-$r$ and Indexed Characterizations -/

section ExactEquiv

variable {α : Type*} [DecidableEq α] {r : ℕ} {ℱ : Finset (Finset α)}

/-- When `r + 1 ≤ ℱ.card`, `ℱ` is `r`-cover-free if and only if no member `A ∈ ℱ` is covered by
the union of an `r`-element subfamily of `ℱ.erase A` (with no separate nonemptiness assumption on
members of `ℱ`). -/
theorem isCoverFree_iff_card_eq (hcard : r + 1 ≤ ℱ.card) :
    ℱ.IsCoverFree r ↔ ∀ A ∈ ℱ, ∀ ℬ ⊆ ℱ.erase A, ℬ.card = r → ¬ A ⊆ ℬ.biUnion id := by
  rw [isCoverFree_iff]
  refine ⟨fun ⟨_, hcov⟩ A hA ℬ hℬ hℬcard ↦ hcov A hA ℬ hℬ hℬcard.le, fun hexact ↦ ⟨?_, ?_⟩⟩
  · intro A hA
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have herase : r ≤ (ℱ.erase A).card := by have := Finset.card_erase_of_mem hA; omega
    obtain ⟨ℬ, hℬsub, hℬcard⟩ := Finset.exists_subset_card_eq herase
    exact hexact A hA ℬ hℬsub hℬcard (hne ▸ Finset.empty_subset _)
  · intro A hA ℬ₀ hℬ₀sub hℬ₀card hcov
    have hsdiff : (ℱ.erase A \ ℬ₀).card + ℬ₀.card = (ℱ.erase A).card :=
      Finset.card_sdiff_add_card_eq_card hℬ₀sub
    have hrem : r - ℬ₀.card ≤ (ℱ.erase A \ ℬ₀).card := by
      have := Finset.card_erase_of_mem hA; omega
    obtain ⟨𝒞, h𝒞sub, h𝒞card⟩ := Finset.exists_subset_card_eq hrem
    let ℬ := ℬ₀ ∪ 𝒞
    have hℬsub : ℬ ⊆ ℱ.erase A := Finset.union_subset hℬ₀sub (h𝒞sub.trans sdiff_subset)
    have hdisj : Disjoint ℬ₀ 𝒞 :=
      (Finset.disjoint_sdiff (s := ℬ₀) (t := ℱ.erase A)).mono_right h𝒞sub
    have hℬcard : ℬ.card = r := by rw [Finset.card_union_of_disjoint hdisj, h𝒞card]; omega
    exact hexact A hA ℬ hℬsub hℬcard (hcov.trans fun x hx ↦ by
      obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨B, Finset.mem_union_left _ hB, hxB⟩)

/-- When `2 ≤ ℱ.card`, `ℱ` is `r`-cover-free if and only if no member `A ∈ ℱ` is covered by the
union of an `r`-tuple `g : Fin r → Finset α` with values in `ℱ.erase A`. -/
theorem isCoverFree_iff_forall_fin (hcard : 2 ≤ ℱ.card) :
    ℱ.IsCoverFree r ↔
      ∀ A ∈ ℱ, ∀ g : Fin r → Finset α, (∀ i, g i ∈ ℱ.erase A) → ¬ A ⊆ Finset.univ.biUnion g := by
  rw [isCoverFree_iff]
  refine ⟨fun ⟨_, hcov⟩ A hA g hg hsub ↦ ?_, fun hfin ↦ ⟨?_, ?_⟩⟩
  · refine hcov A hA (Finset.univ.image g) (Finset.image_subset_iff.mpr fun i _ ↦ hg i)
      (Finset.card_image_le.trans (by simp)) (hsub.trans fun x hx ↦ ?_)
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨g i, Finset.mem_image_of_mem g (Finset.mem_univ i), hxi⟩
  · intro A hA
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    obtain ⟨B₀, hB₀⟩ := Finset.card_pos.mp
      (by have := Finset.card_erase_of_mem hA; omega : 0 < (ℱ.erase A).card)
    exact hfin A hA (fun _ ↦ B₀) (fun _ ↦ hB₀) (hne ▸ Finset.empty_subset _)
  · intro A hA ℬ₀ hℬ₀sub hℬ₀card hcov
    obtain ⟨B₀, hB₀⟩ := Finset.card_pos.mp
      (by have := Finset.card_erase_of_mem hA; omega : 0 < (ℱ.erase A).card)
    let e : Fin ℬ₀.card ≃ ℬ₀ := (Fintype.equivFinOfCardEq (Fintype.card_coe ℬ₀)).symm
    let g : Fin r → Finset α := fun i ↦
      if h : i.val < ℬ₀.card then (e ⟨i.val, h⟩).val else B₀
    have hg : ∀ i, g i ∈ ℱ.erase A := fun i ↦ by
      dsimp only [g]; split_ifs with h
      · exact hℬ₀sub (e ⟨i.val, h⟩).prop
      · exact hB₀
    refine hfin A hA g hg (hcov.trans fun x hx ↦ ?_)
    obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.mp hx
    let j : Fin ℬ₀.card := e.symm ⟨B, hB⟩
    have hj_lt : j.val < r := lt_of_lt_of_le j.isLt hℬ₀card
    refine Finset.mem_biUnion.mpr ⟨⟨j.val, hj_lt⟩, Finset.mem_univ _, ?_⟩
    have hgj : g ⟨j.val, hj_lt⟩ = B := by
      simp only [g, j.isLt, ↓reduceDIte, Fin.eta]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨B, hB⟩)
    rwa [hgj]

end ExactEquiv

/-! ### Füredi's Quadratic Threshold Lower Bound -/

section FurediThreshold

/-- Füredi's quadratic lower bound on the Erdős–Frankl–Füredi threshold: for every `r ≥ 1`,
`(r + 2).choose 2 + 1 ≤ coverFreeThreshold r`. -/
theorem choose_add_two_two_succ_le_coverFreeThreshold {r : ℕ} (hr : 1 ≤ r) :
    (r + 2).choose 2 + 1 ≤ coverFreeThreshold r := by
  induction r, hr using Nat.le_induction with
  | base =>
    rw [coverFreeThreshold_one]
    norm_num [Nat.choose]
  | succ m hm ih =>
    obtain ⟨ℱ, hℱ, hcard⟩ := exists_isCoverFree_card_eq_succ_threshold (m + 1)
    have hgt : coverFreeThreshold (m + 1) < ℱ.card := by omega
    obtain ⟨A, hA⟩ := Finset.card_pos.mp (by omega : 0 < ℱ.card)
    have hAcard : m + 2 ≤ A.card := hℱ.succ_le_card_of_threshold hgt hA
    have hstep : A.card + coverFreeThreshold m ≤ coverFreeThreshold (m + 1) := by
      simpa using hℱ.card_add_threshold_pred_le_threshold (by omega) hgt hA
    have hchoose : (m + 1 + 2).choose 2 = (m + 2).choose 2 + (m + 2) := by
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, Nat.choose_succ_succ (m + 2) 1,
        Nat.choose_one_right, add_comm]
    omega

/-- Whenever `1 ≤ r` and `n ≤ (r + 2).choose 2`, every `r`-cover-free family on `Fin n` has at most
`n` members: `coverFreeMax n r ≤ n`. -/
theorem coverFreeMax_le_self_of_le_choose {n r : ℕ} (hr : 1 ≤ r) (hn : n ≤ (r + 2).choose 2) :
    coverFreeMax n r ≤ n :=
  lt_coverFreeThreshold_iff.mp
    (lt_of_le_of_lt hn (choose_add_two_two_succ_le_coverFreeThreshold hr))

/-- On a finite ground type `α` with `Fintype.card α ≤ (r + 2).choose 2` (`1 ≤ r`), every
`r`-cover-free family `ℱ` satisfies `ℱ.card ≤ Fintype.card α`. -/
theorem IsCoverFree.card_le_of_le_choose {α : Type*} [Fintype α] {r : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : ℱ.IsCoverFree r) (hr : 1 ≤ r)
    (hn : Fintype.card α ≤ (r + 2).choose 2) :
    ℱ.card ≤ Fintype.card α :=
  (hℱ.card_le_coverFreeMax rfl).trans (coverFreeMax_le_self_of_le_choose hr hn)

/-- For any finite subset `X : Finset α` with `X.card ≤ (r + 2).choose 2` (`1 ≤ r`), every
`r`-cover-free family `ℱ` of subsets of `X` satisfies `ℱ.card ≤ X.card`. -/
theorem IsCoverFree.card_le_card_of_subset_of_le_choose {α : Type*} {X : Finset α} {r : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : ℱ.IsCoverFree r) (hsub : ∀ A ∈ ℱ, A ⊆ X)
    (hr : 1 ≤ r) (hX : X.card ≤ (r + 2).choose 2) :
    ℱ.card ≤ X.card := by
  classical
  let f : {x : α // x ∈ X} ↪ α := Function.Embedding.subtype (· ∈ X)
  let 𝒢 : Finset (Finset {x : α // x ∈ X}) := ℱ.image (fun A ↦ A.subtype (· ∈ X))
  have hsub_eq : ∀ {A : Finset α}, A ⊆ X → (A.subtype (· ∈ X)).map f = A := fun hAX ↦ by
    ext y; rw [Finset.mem_map]
    exact ⟨fun ⟨⟨z, _⟩, hz, heq⟩ ↦ heq ▸ Finset.mem_subtype.mp hz,
      fun hy ↦ ⟨⟨y, hAX hy⟩, Finset.mem_subtype.mpr hy, rfl⟩⟩
  have hmap : 𝒢.map (Finset.mapEmbedding f).toEmbedding = ℱ := by
    ext A; simp only [𝒢, Finset.mem_map, Finset.mem_image]
    refine ⟨?_, fun hA ↦ ⟨A.subtype (· ∈ X), ⟨A, hA, rfl⟩, hsub_eq (hsub A hA)⟩⟩
    rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩
    have hBeq : (Finset.mapEmbedding f).toEmbedding (B.subtype (· ∈ X)) = B := hsub_eq (hsub B hB)
    rwa [hBeq]
  have h𝒢 : 𝒢.IsCoverFree r := by rw [← isCoverFree_map_embedding_iff f, hmap]; exact hℱ
  have h𝒢card : 𝒢.card = ℱ.card := by
    rw [← Finset.card_map (Finset.mapEmbedding f).toEmbedding, hmap]
  simpa [h𝒢card, Fintype.card_coe] using
    h𝒢.card_le_of_le_choose hr (by simpa [Fintype.card_coe] using hX)

end FurediThreshold

/-! ### Greedy Size-Capping, Private-Subset Chunking, and Local $t$-Peeling -/

section SizeCapAndPeeling

variable {α : Type*}

/-- Deleting a fixed member `A ∈ ℱ` from an `r`-cover-free family (`2 ≤ r`) induces an injective
set-difference map `B ↦ B \ A` on `ℱ.erase A`. -/
theorem IsCoverFree.injOn_sdiff_of_mem [DecidableEq α] {r : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : ℱ.IsCoverFree r) (hr : 2 ≤ r) {A : Finset α} (hA : A ∈ ℱ) :
    Set.InjOn (· \ A) (ℱ.erase A : Set (Finset α)) := by
  intro B₁ hB₁ B₂ hB₂ heq
  dsimp only at heq
  rw [Finset.mem_coe, Finset.mem_erase] at hB₁ hB₂
  by_contra hne
  have hmem : ∀ C ∈ ({A, B₂} : Finset (Finset α)), C ∈ ℱ ∧ C ≠ B₁ := fun C hC ↦ by
    rcases Finset.mem_insert.mp hC with rfl | hC'
    · exact ⟨hA, hB₁.1.symm⟩
    · rw [Finset.mem_singleton.mp hC']; exact ⟨hB₂.2, Ne.symm hne⟩
  obtain ⟨x, hxB₁, hx⟩ := (isCoverFree_def r ℱ).mp hℱ |>.2 B₁ hB₁.2 {A, B₂} hmem
    (Finset.card_le_two.trans hr)
  have hxdiff : x ∈ B₁ \ A := Finset.mem_sdiff.mpr ⟨hxB₁, hx A (Finset.mem_insert_self _ _)⟩
  rw [heq, Finset.mem_sdiff] at hxdiff
  exact hx B₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hxdiff.1

/-- Projecting `ℱ.erase A` onto the complement of `A ∈ ℱ` sends an `r`-cover-free family (`2 ≤ r`)
to an `(r - 1)`-cover-free family. -/
theorem IsCoverFree.image_sdiff_erase [DecidableEq α] {r : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : ℱ.IsCoverFree r) (hr : 2 ≤ r) {A : Finset α} (hA : A ∈ ℱ) :
    ((ℱ.erase A).image (· \ A)).IsCoverFree (r - 1) := by
  have hinj := hℱ.injOn_sdiff_of_mem hr hA
  rw [isCoverFree_def]
  refine ⟨fun S hS ↦ ?_, fun S hS ℋ hℋ hℋcard ↦ ?_⟩
  · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hS
    rw [Finset.mem_erase] at hB
    obtain ⟨x, hxB, hx⟩ := (isCoverFree_def r ℱ).mp hℱ |>.2 B hB.2 {A}
      (fun C hC ↦ by rw [Finset.mem_singleton.mp hC]; exact ⟨hA, hB.1.symm⟩)
      (by simp only [Finset.card_singleton]; omega)
    exact ⟨x, Finset.mem_sdiff.mpr ⟨hxB, hx A (Finset.mem_singleton_self _)⟩⟩
  · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hS
    rw [Finset.mem_erase] at hB
    let ℬ₀ := (ℱ.erase A).filter (fun C ↦ C \ A ∈ ℋ)
    have hℬ₀_img : ℬ₀.image (· \ A) = ℋ := by
      ext T; simp only [ℬ₀, Finset.mem_image, Finset.mem_filter]
      refine ⟨fun ⟨_, ⟨_, hCT⟩, heq⟩ ↦ heq ▸ hCT, fun hT ↦ ?_⟩
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp (hℋ T hT).1
      exact ⟨C, ⟨hC, hT⟩, rfl⟩
    have hℬ₀_card : ℬ₀.card = ℋ.card := by
      rw [← hℬ₀_img,
        Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
    have hℬ_mem : ∀ C ∈ insert A ℬ₀, C ∈ ℱ ∧ C ≠ B := fun C hC ↦ by
      rcases Finset.mem_insert.mp hC with rfl | hC₀
      · exact ⟨hA, hB.1.symm⟩
      · rw [Finset.mem_filter, Finset.mem_erase] at hC₀
        exact ⟨hC₀.1.2, fun heq ↦ (hℋ (C \ A) hC₀.2).2 (congrArg (· \ A) heq)⟩
    obtain ⟨x, hxB, hx⟩ := (isCoverFree_def r ℱ).mp hℱ |>.2 B hB.2 (insert A ℬ₀) hℬ_mem
      ((Finset.card_insert_le A ℬ₀).trans (by omega))
    refine ⟨x, Finset.mem_sdiff.mpr ⟨hxB, hx A (Finset.mem_insert_self _ _)⟩, fun T hT hxT ↦ ?_⟩
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp (hℋ T hT).1
    exact hx C (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hC, hT⟩))
      (Finset.mem_sdiff.mp hxT).1

/-- Global greedy size-capping projection: for any `r`-cover-free family `ℱ` (`1 ≤ r`) of subsets
of a finite ground set `X`, setting `m₁ = (r + 1) / 2` and `k = X.card / m₁`, at most `m₁ - 1`
iterated deletion-projections produce `a < m₁`, `Y ⊆ X`, and an `(r - a)`-cover-free family `𝒢` of
subsets of `Y` with `𝒢.card + a = ℱ.card` and `G.card ≤ k` for every `G ∈ 𝒢`. -/
theorem IsCoverFree.exists_size_cap_projection {X : Finset α} {ℱ : Finset (Finset α)} {r : ℕ}
    (hℱ : ℱ.IsCoverFree r) (hr : 1 ≤ r) (hsub : ∀ F ∈ ℱ, F ⊆ X) :
    ∃ a < (r + 1) / 2, ∃ Y ⊆ X, ∃ 𝒢 : Finset (Finset α),
      𝒢.IsCoverFree (r - a) ∧ 𝒢.card + a = ℱ.card ∧
        ∀ G ∈ 𝒢, G ⊆ Y ∧ G.card ≤ X.card / ((r + 1) / 2) := by
  classical
  set m₁ := (r + 1) / 2
  set k := X.card / m₁
  have hm₁_pos : 1 ≤ m₁ := by omega
  have hstep_claim : ∀ t ≤ m₁ - 1,
      (∃ a ≤ t, ∃ Y ⊆ X, ∃ 𝒢 : Finset (Finset α),
        𝒢.IsCoverFree (r - a) ∧ 𝒢.card + a = ℱ.card ∧ ∀ G ∈ 𝒢, G ⊆ Y ∧ G.card ≤ k) ∨
      (∃ Y ⊆ X, ∃ 𝒢 : Finset (Finset α),
        𝒢.IsCoverFree (r - t) ∧ 𝒢.card + t = ℱ.card ∧ (∀ G ∈ 𝒢, G ⊆ Y) ∧
          Y.card + t * (k + 1) ≤ X.card) := by
    intro t ht
    induction t with
    | zero => exact Or.inr ⟨X, Subset.rfl, ℱ, by simpa using hℱ, by simp, hsub, by simp⟩
    | succ t ih =>
      rcases ih (by omega) with ⟨a, ha, Y, hYX, 𝒢, h𝒢, hcard, hG⟩ |
          ⟨Y, hYX, 𝒢, h𝒢, hcard, hGY, hYcard⟩
      · exact Or.inl ⟨a, by omega, Y, hYX, 𝒢, h𝒢, hcard, hG⟩
      · by_cases hall : ∀ G ∈ 𝒢, G.card ≤ k
        · exact Or.inl ⟨t, by omega, Y, hYX, 𝒢, h𝒢, hcard, fun G hG ↦ ⟨hGY G hG, hall G hG⟩⟩
        · push Not at hall
          obtain ⟨A, hA, hAk⟩ := hall
          have hr_t : 2 ≤ r - t := by omega
          set 𝒢' := (𝒢.erase A).image (· \ A)
          have h𝒢' : 𝒢'.IsCoverFree (r - (t + 1)) := by
            have h1 := h𝒢.image_sdiff_erase hr_t hA
            rwa [show r - t - 1 = r - (t + 1) by omega] at h1
          have hcard' : 𝒢'.card + (t + 1) = ℱ.card := by
            have h1 : 𝒢'.card = (𝒢.erase A).card :=
              Finset.card_image_of_injOn (h𝒢.injOn_sdiff_of_mem hr_t hA)
            have h2 := Finset.card_erase_add_one hA
            omega
          have hY'card : (Y \ A).card + (t + 1) * (k + 1) ≤ X.card := by
            have hsdiff := Finset.card_sdiff_add_card_eq_card (hGY A hA)
            have hmul : (t + 1) * (k + 1) = t * (k + 1) + (k + 1) := by ring
            omega
          refine Or.inr ⟨Y \ A, sdiff_subset.trans hYX, 𝒢', h𝒢', hcard', ?_, hY'card⟩
          intro G' hG'
          obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hG'
          exact Finset.sdiff_subset_sdiff (hGY B (Finset.mem_of_mem_erase hB)) Subset.rfl
  rcases hstep_claim (m₁ - 1) le_rfl with ⟨a, ha, Y, hYX, 𝒢, h𝒢, hcard, hG⟩ |
      ⟨Y, hYX, 𝒢, h𝒢, hcard, hGY, hYcard⟩
  · exact ⟨a, by omega, Y, hYX, 𝒢, h𝒢, hcard, hG⟩
  · have hlt : X.card < m₁ * (k + 1) :=
      Nat.lt_mul_div_succ X.card (by omega : 0 < m₁)
    have hm₁_mul : m₁ * (k + 1) = (m₁ - 1) * (k + 1) + (k + 1) := by
      have hm₁_eq : m₁ = m₁ - 1 + 1 := by omega
      calc m₁ * (k + 1) = (m₁ - 1 + 1) * (k + 1) := congrArg (· * (k + 1)) hm₁_eq
        _ = (m₁ - 1) * (k + 1) + (k + 1) := by ring
    have hY_le_k : Y.card ≤ k := by omega
    refine ⟨m₁ - 1, by omega, Y, hYX, 𝒢, h𝒢, hcard, fun G hG ↦ ⟨hGY G hG, ?_⟩⟩
    exact (Finset.card_le_card (hGY G hG)).trans hY_le_k

private lemma exists_biUnion_card_le [DecidableEq α] {r₁ p : ℕ} (hr₁ : 1 ≤ r₁) (hp : 1 ≤ p)
    {G : Finset α} (hGne : G.Nonempty) (hGcard : G.card ≤ r₁ * p) :
    ∃ 𝒞 : Finset (Finset α),
      𝒞.card ≤ r₁ ∧ (∀ T ∈ 𝒞, T.Nonempty ∧ T.card ≤ p) ∧ 𝒞.biUnion id = G := by
  induction r₁, hr₁ using Nat.le_induction generalizing G with
  | base =>
    exact ⟨{G}, by simp, fun T hT ↦ by rw [Finset.mem_singleton.mp hT]; exact ⟨hGne, by omega⟩,
      by simp⟩
  | succ m hm ih =>
    by_cases hle : G.card ≤ p
    · exact ⟨{G}, by rw [Finset.card_singleton]; omega,
        fun T hT ↦ by rw [Finset.mem_singleton.mp hT]; exact ⟨hGne, hle⟩, by simp⟩
    · obtain ⟨T₀, hT₀sub, hT₀card⟩ := Finset.exists_subset_card_eq (by omega : p ≤ G.card)
      have hsdiff := Finset.card_sdiff_add_card_eq_card hT₀sub
      have hmp : (m + 1) * p = m * p + p := by ring
      obtain ⟨𝒞', h𝒞'card, h𝒞'mem, h𝒞'union⟩ :=
        ih (Finset.card_pos.mp (by omega)) (by omega : (G \ T₀).card ≤ m * p)
      refine ⟨insert T₀ 𝒞', by have := Finset.card_insert_le T₀ 𝒞'; omega, fun T hT ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hT with rfl | hT'
        · exact ⟨Finset.card_pos.mp (by omega), by omega⟩
        · exact h𝒞'mem T hT'
      · rw [Finset.biUnion_insert, id_eq, h𝒞'union, Finset.union_sdiff_of_subset hT₀sub]

/-- Erdős–Frankl–Füredi private-subset chunking bound: if `𝒢` is an `r₁`-cover-free family
(`1 ≤ r₁`) of subsets of `Y` with `G.card ≤ r₁ * p` (`1 ≤ p`) for every `G ∈ 𝒢`, then each member
admits a private nonempty subset of size at most `p`, giving
`𝒢.card ≤ ∑ j ∈ Finset.Icc 1 p, Y.card.choose j`. -/
theorem IsCoverFree.card_le_sum_choose_of_card_le_mul {Y : Finset α} {𝒢 : Finset (Finset α)}
    {r₁ p : ℕ} (h𝒢 : 𝒢.IsCoverFree r₁) (hr₁ : 1 ≤ r₁) (hp : 1 ≤ p)
    (hsub : ∀ G ∈ 𝒢, G ⊆ Y) (hcard : ∀ G ∈ 𝒢, G.card ≤ r₁ * p) :
    𝒢.card ≤ ∑ j ∈ Finset.Icc 1 p, Y.card.choose j := by
  classical
  have hex : ∀ G ∈ 𝒢, ∃ T ⊆ G, 1 ≤ T.card ∧ T.card ≤ p ∧ ∀ H ∈ 𝒢.erase G, ¬ T ⊆ H := by
    intro G hG
    obtain ⟨𝒞, h𝒞card, h𝒞mem, h𝒞union⟩ :=
      exists_biUnion_card_le hr₁ hp (h𝒢.nonempty_of_mem hG) (hcard G hG)
    by_contra hno; push Not at hno
    have hall : ∀ T ∈ 𝒞, ∃ H ∈ 𝒢.erase G, T ⊆ H := fun T hT ↦
      hno T (h𝒞union ▸ Finset.subset_biUnion_of_mem id hT)
        (Finset.card_pos.mpr (h𝒞mem T hT).1) (h𝒞mem T hT).2
    choose f hf_mem hf_sub using hall
    let ℬ := 𝒞.attach.image (fun T ↦ f T.val T.property)
    have hℬ_sub : ℬ ⊆ 𝒢.erase G := fun H hH ↦ by
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hH; exact hf_mem T.val T.property
    have hℬ_card : ℬ.card ≤ r₁ :=
      Finset.card_image_le.trans (Finset.card_attach.trans_le h𝒞card)
    have hcov : G ⊆ ℬ.biUnion id := fun x hx ↦ by
      obtain ⟨T, hT, hxT⟩ := Finset.mem_biUnion.mp (h𝒞union ▸ hx)
      exact Finset.mem_biUnion.mpr
        ⟨f T hT, Finset.mem_image.mpr ⟨⟨T, hT⟩, Finset.mem_attach _ _, rfl⟩, hf_sub T hT hxT⟩
    exact (isCoverFree_iff.mp h𝒢).2 G hG ℬ hℬ_sub hℬ_card hcov
  choose τ hτ_sub hτ_lo hτ_hi hτ_priv using hex
  let imgs := 𝒢.attach.image (fun G ↦ τ G.val G.property)
  have hinj : Set.InjOn (fun G : {G // G ∈ 𝒢} ↦ τ G.val G.property)
      (𝒢.attach : Set {G // G ∈ 𝒢}) := by
    intro G₁ _ G₂ _ heq; dsimp only at heq; ext1; by_contra hne
    have hsub₂ : τ G₁.val G₁.property ⊆ G₂.val := by rw [heq]; exact hτ_sub G₂.val G₂.property
    exact hτ_priv G₁.val G₁.property G₂.val (Finset.mem_erase.mpr ⟨Ne.symm hne, G₂.property⟩) hsub₂
  have himg_sub : imgs ⊆ (Finset.Icc 1 p).biUnion Y.powersetCard := fun T hT ↦ by
    obtain ⟨G, _, rfl⟩ := Finset.mem_image.mp hT
    exact Finset.mem_biUnion.mpr ⟨(τ G.val G.property).card,
      Finset.mem_Icc.mpr ⟨hτ_lo G.val G.property, hτ_hi G.val G.property⟩,
      Finset.mem_powersetCard.mpr ⟨(hτ_sub G.val G.property).trans (hsub G.val G.property), rfl⟩⟩
  calc 𝒢.card = imgs.card := by rw [Finset.card_image_of_injOn hinj, Finset.card_attach]
    _ ≤ ((Finset.Icc 1 p).biUnion Y.powersetCard).card := Finset.card_le_card himg_sub
    _ ≤ ∑ j ∈ Finset.Icc 1 p, (Y.powersetCard j).card := Finset.card_biUnion_le
    _ = ∑ j ∈ Finset.Icc 1 p, Y.card.choose j := by simp

/-- Monotone ground-set form of private-subset chunking: under `Y.card ≤ n`,
`1 + 𝒢.card ≤ ∑ j ∈ Finset.range (p + 1), n.choose j`. -/
theorem IsCoverFree.one_add_card_le_sum_range_choose {Y : Finset α} {𝒢 : Finset (Finset α)}
    {n r₁ p : ℕ} (h𝒢 : 𝒢.IsCoverFree r₁) (hr₁ : 1 ≤ r₁) (hp : 1 ≤ p)
    (hsub : ∀ G ∈ 𝒢, G ⊆ Y) (hY : Y.card ≤ n) (hcard : ∀ G ∈ 𝒢, G.card ≤ r₁ * p) :
    1 + 𝒢.card ≤ ∑ j ∈ Finset.range (p + 1), n.choose j := by
  have h1 := h𝒢.card_le_sum_choose_of_card_le_mul hr₁ hp hsub hcard
  have h2 : ∑ j ∈ Finset.Icc 1 p, Y.card.choose j ≤ ∑ j ∈ Finset.Icc 1 p, n.choose j :=
    Finset.sum_le_sum fun j _ ↦ Nat.choose_le_choose j hY
  have hrange : Finset.range (p + 1) = insert 0 (Finset.Icc 1 p) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp), Nat.choose_zero_right]
  omega

private lemma exists_peeled_pair [DecidableEq α] {t : ℕ} (ht : 1 ≤ t) (ℋ : Finset (Finset α))
    (A : Finset α) :
    ∃ (𝒞 : Finset (Finset α)) (S : Finset α),
      𝒞 ⊆ ℋ ∧ S ⊆ A ∧ A ⊆ S ∪ 𝒞.biUnion id ∧
        𝒞.card * t + S.card ≤ A.card ∧ ∀ H ∈ ℋ, (S ∩ H).card < t := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | ind m ih =>
    by_cases hall : ∀ H ∈ ℋ, (A ∩ H).card < t
    · exact ⟨∅, A, Finset.empty_subset _, Subset.rfl, by simp, by simp [hn], hall⟩
    · push Not at hall
      obtain ⟨H₀, hH₀, hH₀card⟩ := hall
      let A' := A \ H₀
      have hsplit : A'.card + (A ∩ H₀).card = A.card := Finset.card_sdiff_add_card_inter A H₀
      obtain ⟨𝒞', S, h𝒞'sub, hSA', hcov', hcard', hinter⟩ := ih A'.card (by omega) A' rfl
      refine ⟨insert H₀ 𝒞', S, Finset.insert_subset hH₀ h𝒞'sub, hSA'.trans sdiff_subset, ?_, ?_,
        hinter⟩
      · intro x hxA
        by_cases hxH₀ : x ∈ H₀
        · exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨H₀, Finset.mem_insert_self _ _, hxH₀⟩)
        · rcases Finset.mem_union.mp (hcov' (Finset.mem_sdiff.mpr ⟨hxA, hxH₀⟩)) with hxS | hxC
          · exact Finset.mem_union_left _ hxS
          · obtain ⟨H, hH, hxH⟩ := Finset.mem_biUnion.mp hxC
            exact Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨H, Finset.mem_insert_of_mem hH, hxH⟩)
      · have hins := Nat.mul_le_mul_right t (Finset.card_insert_le H₀ 𝒞')
        have hmul : (𝒞'.card + 1) * t = 𝒞'.card * t + t := by ring
        omega

private lemma choose_succ_le_mul_choose : ∀ n s : ℕ, n.choose (s + 1) ≤ n * n.choose s
  | 0, _ => by simp
  | u + 1, s => by
    have h1 : (u + 1).choose (s + 1) * (s + 1) = (u + 1) * u.choose s := by
      simpa [mul_comm] using (Nat.add_one_mul_choose_eq u s).symm
    exact ((Nat.le_mul_of_pos_right _ (Nat.succ_pos s)).trans h1.le).trans
      (Nat.mul_le_mul_left (u + 1) (Nat.choose_le_succ u s))

private lemma sub_mul_add_choose_le_max {t : ℕ} (ht : 1 ≤ t) (D : ℕ) :
    ∀ {n m : ℕ}, m ≤ n → (n - m) * D + m.choose t ≤ max (n.choose t) (n * D) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
  intro n; induction n with
  | zero => intro m hm; obtain rfl := Nat.eq_zero_of_le_zero hm; simp
  | succ n ih =>
    intro m hm
    rcases eq_or_lt_of_le hm with rfl | hlt
    · simp
    · rcases m.eq_zero_or_pos with rfl | _
      · simp
      · have hmn : m ≤ n := Nat.le_of_lt_succ hlt
        have hstep : (n + 1 - m) * D + m.choose (s + 1) =
            ((n - m) * D + m.choose (s + 1)) + D := by
          rw [show n + 1 - m = n - m + 1 by omega]; ring
        refine (hstep ▸ Nat.add_le_add_right (ih hmn) D).trans ?_
        rw [← Nat.add_max_add_right, max_le_iff]
        refine ⟨?_, le_max_of_le_right (by ring_nf; exact le_rfl)⟩
        by_cases hD : D ≤ n.choose s
        · refine le_max_of_le_left ?_
          have hp : (n + 1).choose (s + 1) = n.choose s + n.choose (s + 1) :=
            Nat.choose_succ_succ n s
          omega
        · refine le_max_of_le_right ?_
          have habs := (choose_succ_le_mul_choose n s).trans
            (Nat.mul_le_mul_left n (by omega : n.choose s ≤ D))
          have hmul : (n + 1) * D = n * D + D := by ring
          omega

/-- Füredi's local $t$-peeling bound: for an `r₁`-cover-free family `𝒢` of subsets of `Y`
(`Y.card ≤ n`) with `1 ≤ t`, `∀ G ∈ 𝒢, G.card ≤ k`, `k / t ≤ r₁`, and `t ≤ r₁ - k / t + 1`, either
`𝒢.card ≤ n` or `𝒢.card * (r₁ - k / t + 1).choose t ≤ n.choose t`. -/
theorem IsCoverFree.card_le_or_card_mul_choose_le_choose {Y : Finset α} {𝒢 : Finset (Finset α)}
    {n r₁ k t : ℕ} (h𝒢 : 𝒢.IsCoverFree r₁) (hsub : ∀ G ∈ 𝒢, G ⊆ Y) (hY : Y.card ≤ n)
    (ht : 1 ≤ t) (hk : ∀ G ∈ 𝒢, G.card ≤ k) (hqmax : k / t ≤ r₁)
    (hR : t ≤ r₁ - k / t + 1) :
    𝒢.card ≤ n ∨ 𝒢.card * (r₁ - k / t + 1).choose t ≤ n.choose t := by
  classical
  choose 𝒞 S h𝒞_sub hS_sub hG_cov hcard_peel hS_inter using
    fun G : Finset α ↦ exists_peeled_pair ht (𝒢.erase G) G
  let p_priv (G : Finset α) : Prop := ∃ x ∈ S G, ∀ H ∈ 𝒢.erase G, x ∉ H
  let 𝒢₁ := 𝒢.filter p_priv
  let 𝒢₂ := 𝒢.filter (fun G ↦ ¬ p_priv G)
  have hsplit_card : 𝒢₁.card + 𝒢₂.card = 𝒢.card :=
    Finset.card_filter_add_card_filter_not (s := 𝒢) (p := p_priv)
  choose π hπ_mem hπ_out using fun G : {G // G ∈ 𝒢₁} ↦ (Finset.mem_filter.mp G.property).2
  let P := 𝒢₁.attach.image π
  have hπ_inj : Set.InjOn π (𝒢₁.attach : Set {G // G ∈ 𝒢₁}) := by
    intro G₁ _ G₂ _ heq; ext1; by_contra hne
    exact hπ_out G₁ G₂.val (Finset.mem_erase.mpr ⟨Ne.symm hne,
        (Finset.mem_filter.mp G₂.property).1⟩)
      (heq ▸ hS_sub G₂.val (hπ_mem G₂))
  have hP_card : P.card = 𝒢₁.card := by rw [Finset.card_image_of_injOn hπ_inj, Finset.card_attach]
  have hP_sub : P ⊆ Y := fun x hx ↦ by
    obtain ⟨G, _, rfl⟩ := Finset.mem_image.mp hx
    exact hsub G.val (Finset.mem_filter.mp G.property).1 (hS_sub G.val (hπ_mem G))
  have hk₁_le : 𝒢₁.card ≤ n := by have := Finset.card_le_card hP_sub; omega
  set R := r₁ - k / t + 1
  have hS_sub_sdiff : ∀ G ∈ 𝒢₂, S G ⊆ Y \ P := fun G hG x hxS ↦ by
    obtain ⟨hG_mem, hG_not⟩ := Finset.mem_filter.mp hG
    refine Finset.mem_sdiff.mpr ⟨hsub G hG_mem (hS_sub G hxS), fun hxP ↦ ?_⟩
    obtain ⟨G₁, _, rfl⟩ := Finset.mem_image.mp hxP
    have hne : G ≠ G₁.val := fun heq ↦ hG_not (heq ▸ (Finset.mem_filter.mp G₁.property).2)
    exact hπ_out G₁ G (Finset.mem_erase.mpr ⟨hne, hG_mem⟩) (hS_sub G hxS)
  have hR_le_S : ∀ G ∈ 𝒢₂, R ≤ (S G).card := fun G hG ↦ by
    obtain ⟨hG_mem, hG_not⟩ := Finset.mem_filter.mp hG
    have hex_H : ∀ x ∈ S G, ∃ H ∈ 𝒢.erase G, x ∈ H := fun x hx ↦ by
      by_contra hno; push Not at hno; exact hG_not ⟨x, hx, hno⟩
    choose f hf_mem hf_in using hex_H
    by_contra hlt
    have hC_le : (𝒞 G).card ≤ k / t := (Nat.le_div_iff_mul_le (by omega : 0 < t)).mpr
      (by have := hk G hG_mem; have := hcard_peel G; omega)
    let ℬ := 𝒞 G ∪ (S G).attach.image (fun x ↦ f x.val x.property)
    have hℬ_sub : ℬ ⊆ 𝒢.erase G := Finset.union_subset (h𝒞_sub G) fun H hH ↦ by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hH; exact hf_mem x.val x.property
    have hℬ_card : ℬ.card ≤ r₁ := by
      dsimp only [ℬ]
      have h1 := Finset.card_union_le (𝒞 G) ((S G).attach.image (fun x ↦ f x.val x.property))
      have h2 : ((S G).attach.image (fun x ↦ f x.val x.property)).card ≤ (S G).card :=
        Finset.card_image_le.trans (by simp)
      omega
    have hcov : G ⊆ ℬ.biUnion id := fun x hxG ↦ by
      rcases Finset.mem_union.mp (hG_cov G hxG) with hxS | hxC
      · exact Finset.mem_biUnion.mpr ⟨f x hxS, Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨⟨x, hxS⟩, Finset.mem_attach _ _, rfl⟩), hf_in x hxS⟩
      · obtain ⟨H, hH, hxH⟩ := Finset.mem_biUnion.mp hxC
        exact Finset.mem_biUnion.mpr ⟨H, Finset.mem_union_left _ hH, hxH⟩
    exact (isCoverFree_iff.mp h𝒢).2 G hG_mem ℬ hℬ_sub hℬ_card hcov
  have hdisj : (𝒢₂ : Set (Finset α)).PairwiseDisjoint (fun G ↦ (S G).powersetCard t) := by
    intro G₁ _ G₂ hG₂ hne
    refine Finset.disjoint_left.mpr fun T hT₁ hT₂ ↦ ?_
    obtain ⟨hT₁sub, hTcard⟩ := Finset.mem_powersetCard.mp hT₁
    obtain ⟨hT₂sub, _⟩ := Finset.mem_powersetCard.mp hT₂
    exact not_lt_of_ge
      (hTcard ▸ Finset.card_le_card (Finset.subset_inter hT₁sub (hT₂sub.trans (hS_sub G₂))))
      (hS_inter G₁ G₂ (Finset.mem_erase.mpr ⟨hne.symm, (Finset.mem_filter.mp hG₂).1⟩))
  have h𝒢₂_bound : 𝒢₂.card * R.choose t ≤ (n - 𝒢₁.card).choose t := by
    have hsum1 : 𝒢₂.card * R.choose t ≤ ∑ G ∈ 𝒢₂, ((S G).powersetCard t).card := by
      calc 𝒢₂.card * R.choose t = ∑ _ ∈ 𝒢₂, R.choose t := by simp
        _ ≤ ∑ G ∈ 𝒢₂, ((S G).powersetCard t).card := Finset.sum_le_sum fun G hG ↦ by
          rw [Finset.card_powersetCard]; exact Nat.choose_le_choose t (hR_le_S G hG)
    have hsub_union : 𝒢₂.biUnion (fun G ↦ (S G).powersetCard t) ⊆ (Y \ P).powersetCard t :=
      fun T hT ↦ by
        obtain ⟨G, hG, hTG⟩ := Finset.mem_biUnion.mp hT
        exact Finset.powersetCard_mono (hS_sub_sdiff G hG) hTG
    have hsdiff_le : (Y \ P).card ≤ n - 𝒢₁.card := by
      have := Finset.card_sdiff_add_card_eq_card hP_sub; omega
    calc 𝒢₂.card * R.choose t
        ≤ (𝒢₂.biUnion (fun G ↦ (S G).powersetCard t)).card :=
          (Finset.card_biUnion hdisj).symm ▸ hsum1
      _ ≤ ((Y \ P).powersetCard t).card := Finset.card_le_card hsub_union
      _ = (Y \ P).card.choose t := Finset.card_powersetCard t (Y \ P)
      _ ≤ (n - 𝒢₁.card).choose t := Nat.choose_le_choose t hsdiff_le
  set D := R.choose t
  have htot : 𝒢.card * D ≤ max (n.choose t) (n * D) := by
    calc 𝒢.card * D = 𝒢₁.card * D + 𝒢₂.card * D := by rw [← hsplit_card, add_mul]
      _ ≤ 𝒢₁.card * D + (n - 𝒢₁.card).choose t := Nat.add_le_add_left h𝒢₂_bound _
      _ = (n - (n - 𝒢₁.card)) * D + (n - 𝒢₁.card).choose t := by rw [Nat.sub_sub_self hk₁_le]
      _ ≤ max (n.choose t) (n * D) := sub_mul_add_choose_le_max ht D (Nat.sub_le n 𝒢₁.card)
  rcases le_max_iff.mp htot with hchoose | hmul
  · exact Or.inr hchoose
  · exact Or.inl (Nat.le_of_mul_le_mul_right hmul (Nat.choose_pos hR))

/-- Continuous binomial prefix bound: for integers `1 ≤ p ≤ N`,
`(∑ j ∈ Finset.range (p + 1), (N.choose j : ℝ)) ≤ (Real.exp 1 * N / p) ^ p`. -/
theorem sum_range_choose_le_exp_mul_div_pow {N p : ℕ} (hp : 1 ≤ p) (hpN : p ≤ N) :
    (∑ j ∈ Finset.range (p + 1), (N.choose j : ℝ)) ≤ (Real.exp 1 * (N : ℝ) / (p : ℝ)) ^ p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let x : ℝ := (p : ℝ) / (N : ℝ)
  have hx_pos : 0 < x := div_pos hp_pos hN_pos
  have hx_le_one : x ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hpN)
  refine le_of_mul_le_mul_left ?_ (pow_pos hx_pos p)
  have hrhs : x ^ p * (Real.exp 1 * (N : ℝ) / (p : ℝ)) ^ p = (Real.exp 1) ^ p := by
    rw [← mul_pow]; congr 1
    have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    dsimp only [x]; field_simp
  rw [hrhs, Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.range (p + 1),
      x ^ p * (N.choose j : ℝ) ≤ (N.choose j : ℝ) * x ^ j := fun j hj ↦ by
    have hjp : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : x ^ p ≤ x ^ j := by
      rw [(Nat.add_sub_of_le hjp).symm, pow_add]
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hx_pos.le hx_le_one) (by positivity)).trans_eq
        (mul_one _)
    linarith [mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg (N.choose j))]
  have hsub_sum : ∑ j ∈ Finset.range (p + 1), (N.choose j : ℝ) * x ^ j ≤
      ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * x ^ j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦ by positivity
  have hbinom : (∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * x ^ j) = (x + 1) ^ N := by
    rw [add_pow]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hexp : (x + 1) ^ N ≤ (Real.exp 1) ^ p := by
    refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) N).trans ?_
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    exact le_of_eq (congrArg Real.exp (by
      dsimp only [x]; have : (N : ℝ) ≠ 0 := hN_pos.ne'; field_simp))
  exact ((Finset.sum_le_sum hterm).trans hsub_sum).trans (hbinom.le.trans hexp)

private lemma mul_one_add_log_div_le {u P M : ℝ} (hu : 0 < u) (huP : u ≤ P) (hPM : P ≤ M) :
    u * (1 + Real.log (M / u)) ≤ P * (1 + Real.log (M / P)) := by
  have hP : 0 < P := lt_of_lt_of_le hu huP
  have hM : 0 < M := lt_of_lt_of_le hP hPM
  have hsplit : M / u = (M / P) * (P / u) := by
    have : P ≠ 0 := hP.ne'; have : u ≠ 0 := hu.ne'; field_simp
  have hlog_add : Real.log (M / u) = Real.log (M / P) + Real.log (P / u) := by
    rw [hsplit, Real.log_mul (div_pos hM hP).ne' (div_pos hP hu).ne']
  have hlog_Pu : u * Real.log (P / u) ≤ P - u := by
    have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hP hu)) hu.le
    have : u ≠ 0 := hu.ne'
    have h3 : u * (P / u - 1) = P - u := by field_simp
    linarith
  have hmul_MP : u * Real.log (M / P) ≤ P * Real.log (M / P) :=
    mul_le_mul_of_nonneg_right huP (Real.log_nonneg ((one_le_div hP).mpr hPM))
  rw [hlog_add]; linarith

end SizeCapAndPeeling

/-! ### The Alon–Asodi Lower Bound -/

section AlonAsodi

private lemma log_one_add_card_le_of_eff {α : Type*} {Y : Finset α}
    {𝒢 : Finset (Finset α)} {n r₁ k : ℕ} {M P : ℝ}
    (h𝒢 : 𝒢.IsCoverFree r₁) (hr₁ : 1 ≤ r₁) (hsub : ∀ G ∈ 𝒢, G ⊆ Y) (hY : Y.card ≤ n)
    (hk : ∀ G ∈ 𝒢, G.card ≤ k) (hnM : (n : ℝ) ≤ M)
    (hpP : ((k / r₁ + 1 : ℕ) : ℝ) ≤ P) (hPM : P + 1 < M) :
    Real.log (1 + (𝒢.card : ℝ)) ≤ P * (1 + Real.log (M / P)) := by
  set p := k / r₁ + 1
  set N₀ := ⌊M⌋₊
  have hp_pos : 1 ≤ p := Nat.le_add_left 1 _
  have hp_real_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hM_pos : 0 < M := by linarith
  have hN₀_le_M : (N₀ : ℝ) ≤ M := Nat.floor_le hM_pos.le
  have hP_le_N₀ : P ≤ (N₀ : ℝ) := by linarith [Nat.sub_one_lt_floor M]
  have hp_le_N₀ : p ≤ N₀ := Nat.cast_le.mp (hpP.trans hP_le_N₀)
  have hcard_p : ∀ G ∈ 𝒢, G.card ≤ r₁ * p := fun G hG ↦
    (hk G hG).trans (Nat.lt_mul_div_succ k hr₁).le
  have heff := h𝒢.one_add_card_le_sum_range_choose hr₁ hp_pos hsub
    (hY.trans (Nat.le_floor hnM)) hcard_p
  have hcast : (1 : ℝ) + (𝒢.card : ℝ) ≤ ∑ j ∈ Finset.range (p + 1), (N₀.choose j : ℝ) := by
    exact_mod_cast heff
  have hle_pow := hcast.trans (sum_range_choose_le_exp_mul_div_pow hp_pos hp_le_N₀)
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := lt_of_lt_of_le hp_real_pos (hpP.trans hP_le_N₀)
  have hlog1 : Real.log (1 + (𝒢.card : ℝ)) ≤
      (p : ℝ) * Real.log (Real.exp 1 * (N₀ : ℝ) / (p : ℝ)) := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hle_pow
  have hlog_base : Real.log (Real.exp 1 * (N₀ : ℝ) / (p : ℝ)) ≤ 1 + Real.log (M / (p : ℝ)) := by
    have h1 : Real.exp 1 * (N₀ : ℝ) / (p : ℝ) ≤ Real.exp 1 * (M / (p : ℝ)) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hN₀_le_M hp_real_pos.le) (Real.exp_pos 1).le
    have h2 := Real.log_le_log (by positivity) h1
    rwa [Real.log_mul (Real.exp_pos 1).ne' (div_pos hM_pos hp_real_pos).ne', Real.log_exp] at h2
  exact (hlog1.trans (mul_le_mul_of_nonneg_left hlog_base hp_real_pos.le)).trans
    (mul_one_add_log_div_le hp_real_pos hpP (hP_le_N₀.trans hN₀_le_M))

private lemma peeling_bound_q_and_R {n r a : ℕ} (hr : 5 ≤ r) (ha : a < (r + 1) / 2)
    {t : ℕ} (ht : 1 ≤ t) (hn : 5 * n ≤ t * r ^ 2) :
    (n / ((r + 1) / 2)) / t ≤ r - a ∧
      3 ≤ (r - a) - (n / ((r + 1) / 2)) / t + 1 ∧
      r + 13 ≤ 10 * ((r - a) - (n / ((r + 1) / 2)) / t + 1) := by
  have hm₁t_le : (((r + 1) / 2) * t) * ((n / ((r + 1) / 2)) / t) ≤ n := by
    rw [Nat.div_div_eq_div_mul]
    exact Nat.mul_div_le n (((r + 1) / 2) * t)
  have h5mq : 5 * ((r + 1) / 2) * ((n / ((r + 1) / 2)) / t) ≤ r ^ 2 := by
    refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < t)
    calc t * (5 * ((r + 1) / 2) * ((n / ((r + 1) / 2)) / t))
        = 5 * ((((r + 1) / 2) * t) * ((n / ((r + 1) / 2)) / t)) := by ring
      _ ≤ 5 * n := Nat.mul_le_mul_left 5 hm₁t_le
      _ ≤ t * r ^ 2 := hn
  rcases Nat.even_or_odd' r with ⟨u, rfl | rfl⟩
  · set q_max := (n / ((2 * u + 1) / 2)) / t
    have hu : 3 ≤ u := by omega
    have hm₁_eq : (2 * u + 1) / 2 = u := by omega
    rw [hm₁_eq] at h5mq
    have hq_le : 5 * q_max ≤ 4 * u := by
      refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < u)
      calc u * (5 * q_max) = 5 * u * q_max := by ring
        _ ≤ (2 * u) ^ 2 := h5mq
        _ = u * (4 * u) := by ring
    exact ⟨by omega, by omega, by omega⟩
  · set q_max := (n / ((2 * u + 1 + 1) / 2)) / t
    have hu : 2 ≤ u := by omega
    have hm₁_eq : (2 * u + 1 + 1) / 2 = u + 1 := by omega
    rw [hm₁_eq] at h5mq
    have hq_lt : 5 * q_max < 4 * (u + 1) := by
      refine Nat.lt_of_mul_lt_mul_left (a := u + 1) ?_
      calc (u + 1) * (5 * q_max) = 5 * (u + 1) * q_max := by ring
        _ ≤ (2 * u + 1) ^ 2 := h5mq
        _ < (u + 1) * (4 * (u + 1)) := by
          rw [show (2 * u + 1) ^ 2 = 4 * u ^ 2 + 4 * u + 1 by ring,
            show (u + 1) * (4 * (u + 1)) = 4 * u ^ 2 + 8 * u + 4 by ring]
          omega
    have hR3 : 3 ≤ 2 * u + 1 - a - q_max + 1 := by
      by_cases hu4 : u ≤ 3
      · rcases (by omega : u = 2 ∨ u = 3) with rfl | rfl <;>
          · norm_num at h5mq; omega
      · omega
    exact ⟨by omega, hR3, by omega⟩

private lemma six_mul_choose_three (n : ℕ) :
    6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  by_cases hn : n < 3
  · rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> rfl
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have a1 := Nat.add_one_mul_choose_eq (m + 2) 2
    have a2 := Nat.add_one_mul_choose_eq (m + 1) 1
    have a3 : (m + 1).choose 1 = m + 1 := Nat.choose_one_right (m + 1)
    have h1 : 6 * (m + 3).choose 3 = (m + 3) * (m + 2) * (m + 1) := by
      calc 6 * (m + 3).choose 3 = 2 * ((m + 3).choose 3 * 3) := by ring
        _ = 2 * ((m + 3) * (m + 2).choose 2) := by rw [← a1]
        _ = (m + 3) * ((m + 2).choose 2 * 2) := by ring
        _ = (m + 3) * ((m + 2) * (m + 1).choose 1) := by rw [← a2]
        _ = (m + 3) * (m + 2) * (m + 1) := by rw [a3]; ring
    simpa [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega] using h1

private lemma twenty_four_mul_choose_four (n : ℕ) :
    24 * n.choose 4 = n * (n - 1) * (n - 2) * (n - 3) := by
  by_cases hn : n < 4
  · rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl <;> rfl
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have a1 := Nat.add_one_mul_choose_eq (m + 3) 3
    have a2 := six_mul_choose_three (m + 3)
    rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega] at a2
    have h1 : 24 * (m + 4).choose 4 = (m + 4) * (m + 3) * (m + 2) * (m + 1) := by
      calc 24 * (m + 4).choose 4 = 6 * ((m + 4).choose 4 * 4) := by ring
        _ = 6 * ((m + 4) * (m + 3).choose 3) := by rw [← a1]
        _ = (m + 4) * (6 * (m + 3).choose 3) := by ring
        _ = (m + 4) * (m + 3) * (m + 2) * (m + 1) := by rw [a2]; ring
    simpa [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
      show m + 4 - 3 = m + 1 by omega] using h1

private lemma sum_Icc_three_choose_le_cube (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 3, n.choose j ≤ n ^ 3 := by
  rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
    Finset.Icc_self, Finset.sum_singleton]
  by_cases hn : n < 2
  · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> rfl
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have h2 : 2 * (m + 2).choose 2 = (m + 2) * (m + 1) := by
      simpa [Nat.choose_one_right, mul_comm] using (Nat.add_one_mul_choose_eq (m + 1) 1).symm
    have h3 := six_mul_choose_three (m + 2)
    rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega] at h3
    have hc1 : (m + 2).choose 1 = m + 2 := Nat.choose_one_right (m + 2)
    refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < 6)
    have hlhs : 6 * ((m + 2).choose 1 + (m + 2).choose 2 + (m + 2).choose 3) =
        (m + 2) ^ 3 + 5 * (m + 2) := by
      calc 6 * ((m + 2).choose 1 + (m + 2).choose 2 + (m + 2).choose 3)
          = 6 * (m + 2).choose 1 + 3 * (2 * (m + 2).choose 2) + 6 * (m + 2).choose 3 := by ring
        _ = 6 * (m + 2) + 3 * ((m + 2) * (m + 1)) + (m + 2) * (m + 1) * m := by rw [hc1, h2, h3]
        _ = (m + 2) ^ 3 + 5 * (m + 2) := by ring
    have hrhs : (m + 2) ^ 3 + 5 * (m + 2) ≤ 6 * (m + 2) ^ 3 := by
      have : m + 2 ≤ (m + 2) ^ 3 := Nat.le_self_pow (by omega) (m + 2)
      omega
    exact hlhs.trans_le hrhs

private lemma sum_Icc_four_choose_le_pow_four (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 4, n.choose j ≤ n ^ 4 := by
  rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton]
  by_cases hn : n < 3
  · rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> norm_num [Nat.choose]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have h2 : 2 * (m + 3).choose 2 = (m + 3) * (m + 2) := by
      simpa [Nat.choose_one_right, mul_comm] using (Nat.add_one_mul_choose_eq (m + 2) 1).symm
    have h3 := six_mul_choose_three (m + 3)
    have h4 := twenty_four_mul_choose_four (m + 3)
    rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega] at h3
    rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
      show m + 3 - 3 = m by omega] at h4
    have hc1 : (m + 3).choose 1 = m + 3 := Nat.choose_one_right (m + 3)
    refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < 24)
    set S := (m + 3).choose 1 + (m + 3).choose 2 + (m + 3).choose 3 + (m + 3).choose 4
    have hlhs : 24 * S + 2 * (m + 3) ^ 3 =
        (m + 3) ^ 4 + 11 * (m + 3) ^ 2 + 14 * (m + 3) := by
      calc 24 * S + 2 * (m + 3) ^ 3
          = 24 * (m + 3).choose 1 + 12 * (2 * (m + 3).choose 2) +
              4 * (6 * (m + 3).choose 3) + 24 * (m + 3).choose 4 + 2 * (m + 3) ^ 3 := by
                dsimp only [S]; ring
        _ = 24 * (m + 3) + 12 * ((m + 3) * (m + 2)) + 4 * ((m + 3) * (m + 2) * (m + 1)) +
              (m + 3) * (m + 2) * (m + 1) * m + 2 * (m + 3) ^ 3 := by rw [hc1, h2, h3, h4]
        _ = (m + 3) ^ 4 + 11 * (m + 3) ^ 2 + 14 * (m + 3) := by ring
    have hp1 : 9 * (m + 3) ^ 2 ≤ (m + 3) ^ 4 := by
      calc 9 * (m + 3) ^ 2 ≤ (m + 3) ^ 2 * (m + 3) ^ 2 :=
            Nat.mul_le_mul_right _ (by calc 9 = 3 ^ 2 := by norm_num
              _ ≤ (m + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2)
        _ = (m + 3) ^ 4 := by ring
    have hp2 : 27 * (m + 3) ≤ (m + 3) ^ 4 := by
      calc 27 * (m + 3) ≤ (m + 3) ^ 3 * (m + 3) :=
            Nat.mul_le_mul_right _ (by calc 27 = 3 ^ 3 := by norm_num
              _ ≤ (m + 3) ^ 3 := Nat.pow_le_pow_left (by omega) 3)
        _ = (m + 3) ^ 4 := by ring
    omega

private lemma subcase3a_choose_lt {n r R : ℕ} (hr : 5 ≤ r) (h5n : 5 * n ≤ 3 * r ^ 2)
    (hR3 : 3 ≤ R) (h10R : r + 13 ≤ 10 * R) :
    n.choose 3 < (r ^ 5 + 1) * R.choose 3 := by
  have hR_poly : 27 * r ≤ 125 * (R * (R - 1) * (R - 2)) := by
    by_cases hr27 : r ≤ 27
    · have h12 : 6 ≤ R * (R - 1) := Nat.mul_le_mul hR3 (by omega : 2 ≤ R - 1)
      have h123 : 6 ≤ R * (R - 1) * (R - 2) :=
        by simpa using Nat.mul_le_mul h12 (by omega : 1 ≤ R - 2)
      omega
    · have hprod1 : (r + 13) * (r + 3) ≤ (10 * R) * (10 * (R - 1)) :=
        Nat.mul_le_mul h10R (by omega)
      have hprod2 : (r + 13) * (r + 3) * (r - 7) ≤
          (10 * R) * (10 * (R - 1)) * (10 * (R - 2)) :=
        Nat.mul_le_mul hprod1 (by omega)
      have h651 : 216 ≤ (r + 3) * (r - 7) :=
        (by norm_num : 216 ≤ 31 * 21).trans (Nat.mul_le_mul (by omega) (by omega))
      have hlo : 216 * r ≤ (r + 13) * (r + 3) * (r - 7) := by
        calc 216 * r ≤ (r + 13) * 216 := by omega
          _ ≤ (r + 13) * ((r + 3) * (r - 7)) := Nat.mul_le_mul_left _ h651
          _ = (r + 13) * (r + 3) * (r - 7) := by ring
      have hrhs : (10 * R) * (10 * (R - 1)) * (10 * (R - 2)) =
          1000 * (R * (R - 1) * (R - 2)) := by ring
      have hlo' : 216 * r ≤ 1000 * (R * (R - 1) * (R - 2)) :=
        hlo.trans (hrhs ▸ hprod2)
      omega
  refine Nat.lt_of_mul_lt_mul_left (a := 125 * 6) ?_
  have hn_prod : n * (n - 1) * (n - 2) ≤ n ^ 3 := by
    calc n * (n - 1) * (n - 2)
        ≤ n * n * n := Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.sub_le n 1)) (Nat.sub_le n 2)
      _ = n ^ 3 := by ring
  have hR_pos : 0 < R * (R - 1) * (R - 2) := by
    have h12 : 6 ≤ R * (R - 1) := Nat.mul_le_mul hR3 (by omega : 2 ≤ R - 1)
    have h123 : 6 ≤ R * (R - 1) * (R - 2) :=
      by simpa using Nat.mul_le_mul h12 (by omega : 1 ≤ R - 2)
    omega
  calc (125 * 6) * n.choose 3 = 125 * (6 * n.choose 3) := by ring
    _ = 125 * (n * (n - 1) * (n - 2)) := by rw [six_mul_choose_three]
    _ ≤ 125 * n ^ 3 := Nat.mul_le_mul_left 125 hn_prod
    _ = (5 * n) ^ 3 := by ring
    _ ≤ (3 * r ^ 2) ^ 3 := Nat.pow_le_pow_left h5n 3
    _ = r ^ 5 * (27 * r) := by ring
    _ ≤ r ^ 5 * (125 * (R * (R - 1) * (R - 2))) := Nat.mul_le_mul_left (r ^ 5) hR_poly
    _ < (r ^ 5 + 1) * (125 * (R * (R - 1) * (R - 2))) :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
    _ = (125 * 6) * ((r ^ 5 + 1) * R.choose 3) := by rw [← six_mul_choose_three]; ring

private lemma subcase3c_choose_lt {n r R : ℕ} (hr : 33 ≤ r) (h5n : 5 * n ≤ 4 * r ^ 2)
    (h10R : r + 13 ≤ 10 * R) :
    n.choose 4 < (r ^ 7 + 1) * R.choose 4 := by
  have hR5 : 5 ≤ R := by omega
  have hR_pos_prod : 120 ≤ R * (R - 1) * (R - 2) * (R - 3) := by
    have p1 : 20 ≤ R * (R - 1) := Nat.mul_le_mul hR5 (by omega : 4 ≤ R - 1)
    have p2 : 60 ≤ R * (R - 1) * (R - 2) := Nat.mul_le_mul p1 (by omega : 3 ≤ R - 2)
    exact Nat.mul_le_mul p2 (by omega : 2 ≤ R - 3)
  have hR_poly : 256 * r ≤ 625 * (R * (R - 1) * (R - 2) * (R - 3)) := by
    by_cases hr292 : r ≤ 292
    · omega
    · have hp1 : (r - 17) * (r - 17) ≤ (10 * R) * (10 * (R - 1)) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hp2 : (r - 17) * (r - 17) ≤ (10 * (R - 2)) * (10 * (R - 3)) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hp3 : ((r - 17) * (r - 17)) * ((r - 17) * (r - 17)) ≤
          ((10 * R) * (10 * (R - 1))) * ((10 * (R - 2)) * (10 * (R - 3))) :=
        Nat.mul_le_mul hp1 hp2
      have hsq : 8192 ≤ (r - 17) * (r - 17) :=
        (by norm_num : 8192 ≤ 276 * 276).trans (Nat.mul_le_mul (by omega) (by omega))
      have hlo : 4096 * r ≤ ((r - 17) * (r - 17)) * ((r - 17) * (r - 17)) := by
        calc 4096 * r ≤ 4096 * (2 * (r - 17)) := Nat.mul_le_mul_left 4096 (by omega)
          _ = 8192 * (r - 17) := by ring
          _ ≤ ((r - 17) * (r - 17)) * (r - 17) := Nat.mul_le_mul_right _ hsq
          _ ≤ ((r - 17) * (r - 17)) * ((r - 17) * (r - 17)) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
      have hrhs : ((10 * R) * (10 * (R - 1))) * ((10 * (R - 2)) * (10 * (R - 3))) =
          10000 * (R * (R - 1) * (R - 2) * (R - 3)) := by ring
      have hlo' : 4096 * r ≤ 10000 * (R * (R - 1) * (R - 2) * (R - 3)) :=
        hlo.trans (hrhs ▸ hp3)
      omega
  refine Nat.lt_of_mul_lt_mul_left (a := 625 * 24) ?_
  have hn_prod : n * (n - 1) * (n - 2) * (n - 3) ≤ n ^ 4 := by
    calc n * (n - 1) * (n - 2) * (n - 3)
        ≤ n * n * n * n := Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.sub_le n 1)) (Nat.sub_le n 2))
          (Nat.sub_le n 3)
      _ = n ^ 4 := by ring
  calc (625 * 24) * n.choose 4 = 625 * (24 * n.choose 4) := by ring
    _ = 625 * (n * (n - 1) * (n - 2) * (n - 3)) := by rw [twenty_four_mul_choose_four]
    _ ≤ 625 * n ^ 4 := Nat.mul_le_mul_left 625 hn_prod
    _ = (5 * n) ^ 4 := by ring
    _ ≤ (4 * r ^ 2) ^ 4 := Nat.pow_le_pow_left h5n 4
    _ = r ^ 7 * (256 * r) := by ring
    _ ≤ r ^ 7 * (625 * (R * (R - 1) * (R - 2) * (R - 3))) :=
      Nat.mul_le_mul_left (r ^ 7) hR_poly
    _ < (r ^ 7 + 1) * (625 * (R * (R - 1) * (R - 2) * (R - 3))) :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by omega)
    _ = (625 * 24) * ((r ^ 7 + 1) * R.choose 4) := by rw [← twenty_four_mul_choose_four]; ring

private lemma alon_asodi_case_gt_five {α : Type*} {X : Finset α}
    {ℱ : Finset (Finset α)} {r d : ℕ} (hr5 : 5 ≤ r) (hcard : ℱ.card = d)
    (hsub : ∀ F ∈ ℱ, F ⊆ X) (hℱ : ℱ.IsCoverFree r)
    (hdr_pos : 0 < (d : ℝ) - (r : ℝ) / 2)
    (hL5 : 5 < Real.log ((d : ℝ) - (r : ℝ) / 2) / Real.log (r : ℝ))
    (hnot : (X.card : ℝ) ≤
      (1 / 10 : ℝ) * (r : ℝ) ^ 2 * (Real.log ((d : ℝ) - (r : ℝ) / 2) / Real.log (r : ℝ))) :
    False := by
  set n := X.card
  set L : ℝ := Real.log ((d : ℝ) - (r : ℝ) / 2) / Real.log (r : ℝ)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogr_pos : 0 < Real.log (r : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < r))
  have hL_pos : 0 < L := lt_trans (by norm_num) hL5
  have hL_mul : L * Real.log (r : ℝ) = Real.log ((d : ℝ) - (r : ℝ) / 2) :=
    div_mul_cancel₀ _ hlogr_pos.ne'
  obtain ⟨a, ha_lt, Y, hYX, 𝒢, h𝒢, h𝒢_add, hGY⟩ :=
    hℱ.exists_size_cap_projection (by omega) hsub
  set m₁ := (r + 1) / 2
  set k := n / m₁
  set r₁ := r - a
  have hY_le_n : Y.card ≤ n := Finset.card_le_card hYX
  have hG_sub : ∀ G ∈ 𝒢, G ⊆ Y := fun G hG ↦ (hGY G hG).1
  have hG_card : ∀ G ∈ 𝒢, G.card ≤ k := fun G hG ↦ (hGY G hG).2
  have hr₁_pos : 1 ≤ r₁ := by omega
  have hm₁r₁ : r ^ 2 + r ≤ 4 * (m₁ * r₁) := by
    have hprod := Nat.mul_le_mul (by omega : r ≤ 2 * m₁) (by omega : r + 1 ≤ 2 * r₁)
    linarith [show r * (r + 1) = r ^ 2 + r by ring,
      show 2 * m₁ * (2 * r₁) = 4 * (m₁ * r₁) by ring]
  have hdr_lt_𝒢 : (d : ℝ) - (r : ℝ) / 2 < (𝒢.card : ℝ) := by
    have h2a_real : 2 * (a : ℝ) < (r : ℝ) := by exact_mod_cast (show 2 * a < r by omega)
    have hadd_real : (𝒢.card : ℝ) + (a : ℝ) = (d : ℝ) := by exact_mod_cast (hcard ▸ h𝒢_add)
    linarith
  have hpow_lt_𝒢 : ∀ m : ℕ, (m : ℝ) < L → r ^ m + 1 ≤ 𝒢.card := fun m hm ↦ by
    have hlog_pow : Real.log ((r : ℝ) ^ m) < Real.log ((d : ℝ) - (r : ℝ) / 2) := by
      rw [Real.log_pow, ← hL_mul]; exact mul_lt_mul_of_pos_right hm hlogr_pos
    have hp1 : ((r ^ m : ℕ) : ℝ) < (𝒢.card : ℝ) := by
      simpa using ((Real.log_lt_log_iff (by positivity) hdr_pos).mp hlog_pow).trans hdr_lt_𝒢
    exact Nat.succ_le_of_lt (Nat.cast_lt.mp hp1)
  set M : ℝ := (1 / 10 : ℝ) * (r : ℝ) ^ 2 * L with hM_def
  set P : ℝ := (2 / 5 : ℝ) * L + 1 with hP_def
  have hp_le_P : ((k / r₁ + 1 : ℕ) : ℝ) ≤ P := by
    have hm₁_pos_r : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr₁_pos_r : (0 : ℝ) < (r₁ : ℝ) := Nat.cast_pos.mpr hr₁_pos
    have hmr_ge : (r : ℝ) ^ 2 ≤ 4 * ((m₁ : ℝ) * (r₁ : ℝ)) := by
      exact_mod_cast (show r ^ 2 ≤ 4 * (m₁ * r₁) by omega)
    have h1 : ((k / r₁ : ℕ) : ℝ) ≤ (n : ℝ) / ((m₁ : ℝ) * (r₁ : ℝ)) := by
      refine (Nat.cast_div_le (m := k) (n := r₁)).trans ?_
      rw [← div_div]
      exact div_le_div_of_nonneg_right Nat.cast_div_le hr₁_pos_r.le
    have h2 : (n : ℝ) / ((m₁ : ℝ) * (r₁ : ℝ)) ≤ (2 / 5 : ℝ) * L := by
      rw [div_le_iff₀ (mul_pos hm₁_pos_r hr₁_pos_r)]
      have hmul_L := mul_le_mul_of_nonneg_right hmr_ge hL_pos.le
      linarith [hM_def, show (2 / 5 : ℝ) * L * ((m₁ : ℝ) * (r₁ : ℝ)) =
        (1 / 10 : ℝ) * (4 * ((m₁ : ℝ) * (r₁ : ℝ)) * L) by ring]
    have hcast_p : ((k / r₁ + 1 : ℕ) : ℝ) = ((k / r₁ : ℕ) : ℝ) + 1 := by push_cast; rfl
    linarith [hP_def]
  have hr_sq_ge25 : (25 : ℝ) ≤ (r : ℝ) ^ 2 := by
    exact_mod_cast (Nat.pow_le_pow_left hr5 2)
  have hP_pos : 0 < P := by linarith [hP_def]
  have hPM : P + 1 < M := by
    have := mul_le_mul_of_nonneg_right hr_sq_ge25 hL_pos.le
    linarith [hM_def, hP_def]
  have hL_lt_log1 : L * Real.log (r : ℝ) < Real.log (1 + (𝒢.card : ℝ)) := by
    rw [hL_mul]; exact Real.log_lt_log hdr_pos (by linarith)
  -- Subcase 3a: `5 < L ≤ 6`
  by_cases hL6 : L ≤ 6
  · have h5n : 5 * n ≤ 3 * r ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hL6 (sq_nonneg (r : ℝ))
      exact_mod_cast (show 5 * (n : ℝ) ≤ 3 * (r : ℝ) ^ 2 by linarith [hM_def])
    have h𝒢_ge : r ^ 5 + 1 ≤ 𝒢.card := hpow_lt_𝒢 5 (by exact_mod_cast hL5)
    have hr2_le : r ^ 2 ≤ r ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have hpeel_qR : k / 3 ≤ r₁ ∧ 3 ≤ r₁ - k / 3 + 1 ∧ r + 13 ≤ 10 * (r₁ - k / 3 + 1) :=
      peeling_bound_q_and_R hr5 ha_lt (t := 3) (by omega) h5n
    obtain ⟨hq_le, hR3, h10R⟩ := hpeel_qR
    rcases h𝒢.card_le_or_card_mul_choose_le_choose hG_sub hY_le_n (by omega) hG_card hq_le hR3 with
        hle_n | hchoose_le
    · omega
    · exact not_lt_of_ge hchoose_le
        ((subcase3a_choose_lt hr5 h5n hR3 h10R).trans_le
          (Nat.mul_le_mul_right ((r₁ - k / 3 + 1).choose 3) h𝒢_ge))
  push Not at hL6
  -- Subcase 3b: `6 < L ≤ 15 / 2`
  by_cases hL75 : L ≤ 15 / 2
  · have h4n : 4 * n ≤ 3 * r ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hL75 (sq_nonneg (r : ℝ))
      exact_mod_cast (show 4 * (n : ℝ) ≤ 3 * (r : ℝ) ^ 2 by linarith [hM_def])
    set p := k / r₁ + 1
    have hp_le3 : p ≤ 3 := by
      have hn_lt : n < m₁ * (3 * r₁) := by
        refine Nat.lt_of_mul_lt_mul_left (a := 4) ?_
        calc 4 * n ≤ 3 * r ^ 2 := h4n
          _ < 3 * (r ^ 2 + r) := by omega
          _ ≤ 3 * (4 * (m₁ * r₁)) := Nat.mul_le_mul_left 3 hm₁r₁
          _ = 4 * (m₁ * (3 * r₁)) := by ring
      have hk_lt : k < 3 * r₁ := Nat.div_lt_of_lt_mul hn_lt
      have : k / r₁ < 3 := Nat.div_lt_of_lt_mul (by linarith)
      omega
    have hcard_p : ∀ G ∈ 𝒢, G.card ≤ r₁ * p := fun G hG ↦
      (hG_card G hG).trans (Nat.lt_mul_div_succ k hr₁_pos).le
    have heff := h𝒢.card_le_sum_choose_of_card_le_mul hr₁_pos (Nat.le_add_left 1 _) hG_sub hcard_p
    have hsum_le : ∑ j ∈ Finset.Icc 1 p, Y.card.choose j ≤ n ^ 3 :=
      ((Finset.sum_le_sum fun j _ ↦ Nat.choose_le_choose j hY_le_n).trans
        (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hp_le3))).trans
        (sum_Icc_three_choose_le_cube n)
    have hn3_lt : n ^ 3 < r ^ 6 := by
      refine Nat.lt_of_mul_lt_mul_left (a := 64) ?_
      have hr6_pos : 0 < r ^ 6 := by positivity
      calc 64 * n ^ 3 = (4 * n) ^ 3 := by ring
        _ ≤ (3 * r ^ 2) ^ 3 := Nat.pow_le_pow_left h4n 3
        _ = 27 * r ^ 6 := by ring
        _ < 64 * r ^ 6 := by omega
    have h𝒢_ge : r ^ 6 + 1 ≤ 𝒢.card := hpow_lt_𝒢 6 (by exact_mod_cast hL6)
    exact not_lt_of_ge (heff.trans hsum_le) (hn3_lt.trans_le (by omega))
  push Not at hL75
  -- Subcase 3c: `15 / 2 < L ≤ 8`
  by_cases hL8 : L ≤ 8
  · by_cases hr32 : r ≤ 32
    · have hlog_eff : Real.log (1 + (𝒢.card : ℝ)) ≤ P * (1 + Real.log (M / P)) :=
        log_one_add_card_le_of_eff h𝒢 hr₁_pos hG_sub hY_le_n hG_card hnot hp_le_P hPM
      have hMP_lt : M / P < (r : ℝ) ^ 2 / 5 := by
        rw [div_lt_div_iff₀ hP_pos (by norm_num)]
        have := mul_le_mul_of_nonneg_left hL8 (sq_nonneg (r : ℝ))
        have : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
        linarith [show (r : ℝ) ^ 2 * P = (2 / 5 : ℝ) * ((r : ℝ) ^ 2 * L) + (r : ℝ) ^ 2 by
          rw [hP_def]; ring,
          show M * 5 = (1 / 2 : ℝ) * ((r : ℝ) ^ 2 * L) by rw [hM_def]; ring]
      have hlog_MP : Real.log (M / P) < 2 * Real.log (r : ℝ) - Real.log 5 := by
        have h1 := Real.log_lt_log (div_pos (by linarith) hP_pos) hMP_lt
        have hrhs : Real.log ((r : ℝ) ^ 2 / 5) = 2 * Real.log (r : ℝ) - Real.log 5 := by
          rw [Real.log_div (by positivity) (by norm_num), Real.log_pow, Nat.cast_ofNat]
        rwa [hrhs] at h1
      have hlogr_32 : Real.log (r : ℝ) < 7 / 2 := by
        have h1 : Real.log (r : ℝ) ≤ 5 * Real.log 2 := by
          simpa [Real.log_pow] using
            Real.log_le_log hr_pos (by exact_mod_cast hr32 : (r : ℝ) ≤ (2 : ℝ) ^ 5)
        linarith [Real.log_two_lt_d9]
      have hP_bound : P * (1 + Real.log (M / P)) < L * Real.log (r : ℝ) := by
        have h1 : P * (1 + Real.log (M / P)) < P * (2 * Real.log (r : ℝ) - 1 / 2) :=
          mul_lt_mul_of_pos_left (by linarith [Real.log_five_gt_d9]) hP_pos
        have h2 : (2 - (1 / 5 : ℝ) * L) * Real.log (r : ℝ) < (1 / 5 : ℝ) * L + 1 / 2 := by
          calc (2 - (1 / 5 : ℝ) * L) * Real.log (r : ℝ)
              ≤ (1 / 2 : ℝ) * Real.log (r : ℝ) :=
                mul_le_mul_of_nonneg_right (by linarith) hlogr_pos.le
            _ < (1 / 2 : ℝ) * (7 / 2) := by linarith
            _ < (1 / 5 : ℝ) * L + 1 / 2 := by linarith
        have hid : P * (2 * Real.log (r : ℝ) - 1 / 2) =
            L * Real.log (r : ℝ) + (2 - (1 / 5 : ℝ) * L) * Real.log (r : ℝ) -
              ((1 / 5 : ℝ) * L + 1 / 2) := by
          rw [hP_def]; ring
        exact h1.trans (by linarith)
      linarith
    · have hr33 : 33 ≤ r := by omega
      have h5n : 5 * n ≤ 4 * r ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hL8 (sq_nonneg (r : ℝ))
        exact_mod_cast (show 5 * (n : ℝ) ≤ 4 * (r : ℝ) ^ 2 by linarith [hM_def])
      have h𝒢_ge : r ^ 7 + 1 ≤ 𝒢.card := hpow_lt_𝒢 7 (by norm_num; linarith)
      have hr2_le : r ^ 2 ≤ r ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
      have hpeel_qR : k / 4 ≤ r₁ ∧ 3 ≤ r₁ - k / 4 + 1 ∧ r + 13 ≤ 10 * (r₁ - k / 4 + 1) :=
        peeling_bound_q_and_R hr5 ha_lt (t := 4) (by omega) h5n
      obtain ⟨hq_le, _, h10R⟩ := hpeel_qR
      rcases h𝒢.card_le_or_card_mul_choose_le_choose hG_sub hY_le_n (by omega) hG_card hq_le
          (by omega) with hle_n | hchoose_le
      · omega
      · exact not_lt_of_ge hchoose_le
          ((subcase3c_choose_lt hr33 h5n h10R).trans_le
            (Nat.mul_le_mul_right ((r₁ - k / 4 + 1).choose 4) h𝒢_ge))
  push Not at hL8
  -- Subcase 3d: `8 < L ≤ 10`
  by_cases hL10 : L ≤ 10
  · have hn_sq : n ≤ r ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hL10 (sq_nonneg (r : ℝ))
      exact_mod_cast (show (n : ℝ) ≤ (r : ℝ) ^ 2 by linarith [hM_def])
    set p := k / r₁ + 1
    have hp_le4 : p ≤ 4 := by
      have hn_lt : n < m₁ * (4 * r₁) := by
        calc n ≤ r ^ 2 := hn_sq
          _ < r ^ 2 + r := by omega
          _ ≤ 4 * (m₁ * r₁) := hm₁r₁
          _ = m₁ * (4 * r₁) := by ring
      have hk_lt : k < 4 * r₁ := Nat.div_lt_of_lt_mul hn_lt
      have : k / r₁ < 4 := Nat.div_lt_of_lt_mul (by linarith)
      omega
    have hcard_p : ∀ G ∈ 𝒢, G.card ≤ r₁ * p := fun G hG ↦
      (hG_card G hG).trans (Nat.lt_mul_div_succ k hr₁_pos).le
    have heff := h𝒢.card_le_sum_choose_of_card_le_mul hr₁_pos (Nat.le_add_left 1 _) hG_sub hcard_p
    have hsum_le : ∑ j ∈ Finset.Icc 1 p, Y.card.choose j ≤ r ^ 8 := by
      have h12 := ((Finset.sum_le_sum fun j _ ↦ Nat.choose_le_choose j hY_le_n).trans
        (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hp_le4))).trans
        (sum_Icc_four_choose_le_pow_four n)
      exact h12.trans (by calc n ^ 4 ≤ (r ^ 2) ^ 4 := Nat.pow_le_pow_left hn_sq 4
        _ = r ^ 8 := by ring)
    have h𝒢_ge : r ^ 8 + 1 ≤ 𝒢.card := hpow_lt_𝒢 8 (by exact_mod_cast hL8)
    exact not_lt_of_ge (heff.trans hsum_le) (by omega)
  push Not at hL10
  -- Subcase 3e: `10 < L`
  have hlog_eff : Real.log (1 + (𝒢.card : ℝ)) ≤ P * (1 + Real.log (M / P)) :=
    log_one_add_card_le_of_eff h𝒢 hr₁_pos hG_sub hY_le_n hG_card hnot hp_le_P hPM
  have hMP_lt : M / P < (r : ℝ) ^ 2 / 4 := by
    rw [div_lt_div_iff₀ hP_pos (by norm_num)]
    have : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
    linarith [show (r : ℝ) ^ 2 * P = (2 / 5 : ℝ) * ((r : ℝ) ^ 2 * L) + (r : ℝ) ^ 2 by
      rw [hP_def]; ring,
      show M * 4 = (2 / 5 : ℝ) * ((r : ℝ) ^ 2 * L) by rw [hM_def]; ring]
  have hlog_MP : Real.log (M / P) < 2 * Real.log (r : ℝ) - Real.log 4 := by
    have h1 := Real.log_lt_log (div_pos (by linarith) hP_pos) hMP_lt
    have hrhs : Real.log ((r : ℝ) ^ 2 / 4) = 2 * Real.log (r : ℝ) - Real.log 4 := by
      rw [Real.log_div (by positivity) (by norm_num), Real.log_pow, Nat.cast_ofNat]
    rwa [hrhs] at h1
  have hlog4 : 1 < Real.log 4 := by rw [Real.log_four_eq]; linarith [Real.log_two_gt_d9]
  have hP_bound : P * (1 + Real.log (M / P)) < L * Real.log (r : ℝ) := by
    have h1 : P * (1 + Real.log (M / P)) < P * (2 * Real.log (r : ℝ)) :=
      mul_lt_mul_of_pos_left (by linarith) hP_pos
    have h2 : P * (2 * Real.log (r : ℝ)) < L * Real.log (r : ℝ) := by
      have := mul_lt_mul_of_pos_right (show (4 / 5 : ℝ) * L + 2 < L by linarith) hlogr_pos
      linarith [show P * (2 * Real.log (r : ℝ)) =
        ((4 / 5 : ℝ) * L + 2) * Real.log (r : ℝ) by rw [hP_def]; ring]
    exact h1.trans h2
  linarith

/-- The Alon–Asodi lower bound (Alon–Asodi 2005, Lemma 2.8), subset-ground-set form: for any finite
ground set `X : Finset α` and any `r`-cover-free family `ℱ` of `d` subsets of `X` with
`2 ≤ d`, `2 ≤ r`, and `(r : ℝ) ≤ 2 * Real.sqrt d` (which forces `1 ≤ d - r / 2`),
`(1 / 10) * (r ^ 2 * Real.log (d - r / 2) / Real.log r) < X.card`. -/
theorem IsCoverFree.alon_asodi_lt_card {α : Type*} {X : Finset α} {ℱ : Finset (Finset α)}
    {r d : ℕ} (hd : 2 ≤ d) (hr : 2 ≤ r) (hrd : (r : ℝ) ≤ 2 * Real.sqrt d) (hcard : ℱ.card = d)
    (hsub : ∀ F ∈ ℱ, F ⊆ X) (hℱ : ℱ.IsCoverFree r) :
    (1 / 10 : ℝ) * ((r : ℝ) ^ 2 * Real.log ((d : ℝ) - (r : ℝ) / 2) / Real.log (r : ℝ)) <
      (X.card : ℝ) := by
  classical
  set n := X.card
  set L : ℝ := Real.log ((d : ℝ) - (r : ℝ) / 2) / Real.log (r : ℝ)
  have hr_cast : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hlogr_pos : 0 < Real.log (r : ℝ) := Real.log_pos (by linarith)
  have hrsq_le_4d_real : (r : ℝ) ^ 2 ≤ 4 * (d : ℝ) := by
    have hsq := pow_le_pow_left₀ hr_pos.le hrd 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)] at hsq; linarith
  have hrsq_le_4d : r ^ 2 ≤ 4 * d := by exact_mod_cast hrsq_le_4d_real
  have hd_pos : 1 ≤ d := by omega
  have hr_le_d : (r : ℝ) / 2 ≤ (d : ℝ) - 1 := by
    have h2r : r ≤ 2 * (d - 1) := by
      rcases (by omega : d = 2 ∨ d = 3 ∨ 4 ≤ d) with rfl | rfl | hd4
      · have : r ≤ 2 := by nlinarith
        omega
      · have : r ≤ 3 := by nlinarith
        omega
      · rcases (by omega : r = 2 ∨ 3 ≤ r) with rfl | hr3
        · omega
        · have : 3 * r ≤ r ^ 2 := by
            simpa [sq] using Nat.mul_le_mul_right r hr3
          omega
    have h2r_real : (r : ℝ) ≤ 2 * ((d : ℝ) - 1) := by
      have : (r : ℝ) ≤ 2 * ((d - 1 : ℕ) : ℝ) := by exact_mod_cast h2r
      rwa [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at this
    linarith
  have hdr_ge_one : 1 ≤ (d : ℝ) - (r : ℝ) / 2 := by linarith
  have hdr_pos : 0 < (d : ℝ) - (r : ℝ) / 2 := by linarith
  obtain ⟨F₀, hF₀⟩ := Finset.card_pos.mp (by omega : 0 < ℱ.card)
  have hn_pos : 1 ≤ n :=
    Finset.card_pos.mpr ((hℱ.nonempty_of_mem hF₀).mono (hsub F₀ hF₀))
  have hd_le_pow : d ≤ 2 ^ n := by
    have hle := Finset.card_le_card (s := ℱ) (t := X.powerset)
      (fun F hF ↦ Finset.mem_powerset.mpr (hsub F hF))
    rwa [hcard, Finset.card_powerset] at hle
  suffices hgoal : (1 / 10 : ℝ) * (r : ℝ) ^ 2 * L < (n : ℝ) by
    convert hgoal using 1; ring
  by_contra hnot; push Not at hnot
  -- Case 1: `d - r / 2 ≤ 1` (i.e., `d = 2, r = 2`, so `d - r / 2 = 1`)
  by_cases hdr1 : (d : ℝ) - (r : ℝ) / 2 ≤ 1
  · have hL_nonpos : L ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hdr_pos.le hdr1) hlogr_pos.le
    have hn_nonpos : (n : ℝ) ≤ 0 :=
      hnot.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hL_nonpos)
    have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    linarith
  push Not at hdr1
  have hlog_dr_pos : 0 < Real.log ((d : ℝ) - (r : ℝ) / 2) := Real.log_pos hdr1
  have hL_mul : L * Real.log (r : ℝ) = Real.log ((d : ℝ) - (r : ℝ) / 2) :=
    div_mul_cancel₀ _ hlogr_pos.ne'
  -- Case 2: `r ∈ {2, 3, 4}`
  by_cases hr4 : r ≤ 4
  · have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hcr : (r : ℝ) ^ 2 * Real.log 2 < 10 * Real.log (r : ℝ) := by
      rcases (by omega : r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl
      · norm_num; linarith
      · norm_num
        have hlt : Real.log ((2 : ℝ) ^ 9) < Real.log ((3 : ℝ) ^ 10) :=
          Real.log_lt_log (by positivity) (by norm_num)
        rw [Real.log_pow, Real.log_pow] at hlt; norm_num at hlt; linarith
      · norm_num
        have hlt : Real.log ((2 : ℝ) ^ 16) < Real.log ((4 : ℝ) ^ 10) :=
          Real.log_lt_log (by positivity) (by norm_num)
        rw [Real.log_pow, Real.log_pow] at hlt; norm_num at hlt; linarith
    have hn_log2 : (n : ℝ) * Real.log 2 < Real.log ((d : ℝ) - (r : ℝ) / 2) := by
      have h1 : 10 * Real.log (r : ℝ) * (n : ℝ) ≤
          (r : ℝ) ^ 2 * Real.log ((d : ℝ) - (r : ℝ) / 2) := by
        have := mul_le_mul_of_nonneg_left hnot (by positivity : 0 ≤ 10 * Real.log (r : ℝ))
        linarith [mul_comm L (Real.log (r : ℝ)),
          show (10 * Real.log (r : ℝ)) * ((1 / 10 : ℝ) * (r : ℝ) ^ 2 * L) =
            (r : ℝ) ^ 2 * (L * Real.log (r : ℝ)) by ring,
          congrArg ((r : ℝ) ^ 2 * ·) hL_mul]
      have h2 : 10 * Real.log (r : ℝ) * ((n : ℝ) * Real.log 2) ≤
          ((r : ℝ) ^ 2 * Real.log 2) * Real.log ((d : ℝ) - (r : ℝ) / 2) := by
        have := mul_le_mul_of_nonneg_right h1 hlog2_pos.le; linarith
      exact lt_of_mul_lt_mul_left
        (lt_of_le_of_lt h2 (mul_lt_mul_of_pos_right hcr hlog_dr_pos)) (by positivity)
    rw [← Real.log_pow] at hn_log2
    have hpow_lt := (Real.log_lt_log_iff (by positivity) hdr_pos).mp hn_log2
    have hd_pow_real : (d : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hd_le_pow
    linarith
  have hr5 : 5 ≤ r := by omega
  -- Case 3: `5 ≤ r` and `L ≤ 5`
  by_cases hL5 : L ≤ 5
  · have h2n_le : 2 * n ≤ r ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hL5 (sq_nonneg (r : ℝ))
      exact_mod_cast (show 2 * (n : ℝ) ≤ (r : ℝ) ^ 2 by linarith)
    have hn_choose : n ≤ (r + 2).choose 2 := by
      have hch : 2 * (r + 2).choose 2 = (r + 2) * (r + 1) := by
        simpa [Nat.choose_one_right, mul_comm] using (Nat.add_one_mul_choose_eq (r + 1) 1).symm
      have hlt : r ^ 2 ≤ (r + 2) * (r + 1) := by
        rw [show (r + 2) * (r + 1) = r ^ 2 + 3 * r + 2 by ring]; omega
      omega
    have hd_le_n : d ≤ n :=
      hcard ▸ hℱ.card_le_card_of_subset_of_le_choose hsub (by omega) hn_choose
    have hd_le_n_real : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd_le_n
    have h2d_le_sq : 2 * (d : ℝ) ≤ (r : ℝ) ^ 2 := by
      exact_mod_cast (Nat.mul_le_mul_left 2 hd_le_n).trans h2n_le
    have hdr_lt_sq : (d : ℝ) - (r : ℝ) / 2 < (r : ℝ) ^ 2 := by linarith
    have hL_lt_two : L < 2 := (div_lt_iff₀ hlogr_pos).mpr
      (by simpa [Real.log_pow] using Real.log_lt_log hdr_pos hdr_lt_sq)
    have hr_sq_pos : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
    have hn_lt_fifth : (n : ℝ) < (1 / 5 : ℝ) * (r : ℝ) ^ 2 := by
      have := mul_lt_mul_of_pos_left hL_lt_two hr_sq_pos
      linarith
    linarith
  push Not at hL5
  exact alon_asodi_case_gt_five hr5 hcard hsub hℱ hdr_pos hL5 hnot

/-- The Alon–Asodi lower bound on an ambient finite type `α`: for any `r`-cover-free family `ℱ` of
`d` subsets of `α` with `2 ≤ d`, `2 ≤ r`, and `(r : ℝ) ≤ 2 * Real.sqrt d`,
`(1 / 10) * (r ^ 2 * Real.log (d - r / 2) / Real.log r) < Fintype.card α`. -/
theorem IsCoverFree.alon_asodi_lt_fintype_card {α : Type*} [Fintype α]
    {ℱ : Finset (Finset α)} {r d : ℕ} (hd : 2 ≤ d) (hr : 2 ≤ r)
    (hrd : (r : ℝ) ≤ 2 * Real.sqrt d) (hcard : ℱ.card = d) (hℱ : ℱ.IsCoverFree r) :
    (1 / 10 : ℝ) * ((r : ℝ) ^ 2 * Real.log ((d : ℝ) - (r : ℝ) / 2) / Real.log (r : ℝ)) <
      (Fintype.card α : ℝ) := by
  simpa [Finset.card_univ] using
    hℱ.alon_asodi_lt_card hd hr hrd hcard (X := Finset.univ) (fun _ _ ↦ Finset.subset_univ _)

/-- Exact-$r$-subset form of the Alon–Asodi lower bound: when `r + 1 ≤ d`, `2 ≤ r`, and
`(r : ℝ) ≤ 2 * Real.sqrt d` (forcing `2 ≤ d`), any family `ℱ` of `d` subsets of `X` in which no
member `F ∈ ℱ` is covered by the union of `r` members of `ℱ.erase F` satisfies
`(1 / 10) * (r ^ 2 * Real.log (d - r / 2) / Real.log r) < X.card`. -/
theorem alon_asodi_lt_card_of_forall_card_eq {α : Type*} [DecidableEq α]
    {X : Finset α} {ℱ : Finset (Finset α)} {r d : ℕ}
    (hrd_card : r + 1 ≤ d) (hr : 2 ≤ r) (hrd : (r : ℝ) ≤ 2 * Real.sqrt d)
    (hcard : ℱ.card = d) (hsub : ∀ F ∈ ℱ, F ⊆ X)
    (hcov : ∀ F ∈ ℱ, ∀ ℬ ⊆ ℱ.erase F, ℬ.card = r → ¬ F ⊆ ℬ.biUnion id) :
    (1 / 10 : ℝ) * ((r : ℝ) ^ 2 * Real.log ((d : ℝ) - (r : ℝ) / 2) / Real.log (r : ℝ)) <
      (X.card : ℝ) :=
  ((isCoverFree_iff_card_eq (hcard.symm ▸ hrd_card)).mpr hcov).alon_asodi_lt_card
    (by omega) hr hrd hcard hsub

/-- Intended-domain joint non-vacuity witness for the Alon–Asodi lower bound: on `Fin 4` with
`r = 2` and `d = 4`, the singleton family jointly satisfies `2 ≤ d`, `2 ≤ r`,
`(r : ℝ) ≤ 2 * Real.sqrt d`, `ℱ.card = d`, and `ℱ.IsCoverFree r`. -/
theorem exists_isCoverFree_alon_asodi_witness :
    ∃ r d : ℕ, ∃ ℱ : Finset (Finset (Fin 4)),
      r = 2 ∧ d = 4 ∧ 2 ≤ d ∧ 2 ≤ r ∧ (r : ℝ) ≤ 2 * Real.sqrt d ∧ ℱ.card = d ∧
        ℱ.IsCoverFree r := by
  refine ⟨2, 4, (Finset.univ : Finset (Fin 4)).image singleton, rfl, rfl, by norm_num, le_rfl,
    ?_, ?_, isCoverFree_singletons 2 _⟩
  · rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  · rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ,
      Fintype.card_fin]

/-- Sharpness of `2 ≤ r` in the Alon–Asodi lower bound: at `r = 1`, `Real.log 1 = 0`, and on
`Fin 4` the `2`-element subsets form a `1`-cover-free family of cardinality `d = 6 > 4` satisfying
`1 ≤ 2 * √6` while refuting both Füredi's linear size bound and the cleared-denominator Alon–Asodi
inequality `(1 / 10) * r ^ 2 * Real.log (d - r / 2) < Fintype.card (Fin 4) * Real.log r`. -/
theorem exists_isCoverFree_one_not_alon_asodi :
    ∃ ℱ : Finset (Finset (Fin 4)),
      ℱ.IsCoverFree 1 ∧ ℱ.card = 6 ∧ (1 : ℝ) ≤ 2 * Real.sqrt (6 : ℕ) ∧
        Fintype.card (Fin 4) < ℱ.card ∧
        ¬ ((1 / 10 : ℝ) * (1 : ℝ) ^ 2 * Real.log ((6 : ℝ) - (1 : ℝ) / 2) <
            (Fintype.card (Fin 4) : ℝ) * Real.log (1 : ℝ)) := by
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isCoverFree_gt_card_fin_four
  refine ⟨ℱ, hℱ, hcard, ?_, by rw [Fintype.card_fin, hcard]; norm_num, ?_⟩
  · have h1 : (1 : ℝ) ≤ Real.sqrt (6 : ℕ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  · rw [Real.log_one, mul_zero, not_lt]
    have hlog_pos : 0 < Real.log ((6 : ℝ) - (1 : ℝ) / 2) := Real.log_pos (by norm_num)
    positivity

end AlonAsodi

end Finset
