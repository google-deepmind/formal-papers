module

public import PaperLib.Combinatorics.SetFamily.Sunflower
public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Data.Finset.Slice

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Deza's Exact-Intersection Sunflower Theorem and Fano-Plane Sharpness

This module proves Deza's (1974) exact-intersection sunflower theorem over arbitrary ground types
and establishes sharpness of the quadratic threshold `n ^ 2 - n + 2` at `n = 3, t = 1` via the
Fano plane:

1. **Deza's theorem** (`Finset.isSunflower_of_sized_isIntersectingOf_singleton` and
   `Finset.exists_isSunflowerWithCore_of_sized_isIntersectingOf_singleton`):
   for any type `α` with decidable equality and any `n`-uniform `{t}`-intersecting family
   `ℱ : Finset (Finset α)` with `t < n` and `#ℱ ≥ n ^ 2 - n + 2`, the family `ℱ` is a sunflower
   (and its unique core has cardinality `t`). The proof proceeds by induction on `t`, handling the
   disjoint (`t = 0`), singleton-intersection (`t = 1`), and codimension-one (`t = n - 1`) cases
   directly and combining inductive maximum-degree bounds, double counting, and an integer-weighted
   sum-of-squares inequality (the Deza–Frankl–Füredi method) for `2 ≤ t ≤ n - 2`.
2. **Fano-plane sharpness** (`Finset.fanoLines`, `Finset.deza_bound_sharp_three`):
   the `7` lines of the Fano plane on `Fin 7` form a `3`-uniform `{1}`-intersecting family of
   cardinality `3 ^ 2 - 3 + 1 = 7` that is not a sunflower, showing that the threshold
   `n ^ 2 - n + 2` cannot be reduced by `1`.

All results are proved unconditionally under standard Lean axioms.

## Main declarations

- `Finset.isSunflower_of_sized_isIntersectingOf_singleton`: Deza's exact-intersection sunflower
  theorem (`#ℱ ≥ n ^ 2 - n + 2` forces `Sunflower.IsSunflower`).
- `Finset.exists_isSunflowerWithCore_of_sized_isIntersectingOf_singleton`: core-cardinality
  refinement extracting `C : Finset α` with `#C = t` and `Sunflower.IsSunflowerWithCore C`.
- `Finset.fanoLines`, `Finset.fanoLines_def`, `Finset.card_fanoLines`, `Finset.sized_fanoLines`,
  `Finset.isIntersectingOf_fanoLines`, `Finset.not_isSunflower_fanoLines`: the `7` lines of the
  Fano plane on `Fin 7` and their combinatorial properties.
- `Finset.deza_bound_sharp_three`: sharpness of `n ^ 2 - n + 2` at `n = 3, t = 1`.

## References

* Jeremy Chizewer, *On Restricted Intersections and the Sunflower Problem*, arXiv:2307.01374
  (2023) (source licensed under CC BY 4.0).
-/

public section

open PaperLib

namespace Finset

section DezaTheorem

variable {α : Type*} [DecidableEq α]

private lemma card_inter_eq_of_isIntersectingOf_singleton {ℱ : Finset (Finset α)} {t : ℕ}
    (hInt : Set.IsIntersectingOf {t} (ℱ : Set (Finset α))) {A B : Finset α}
    (hA : A ∈ ℱ) (hB : B ∈ ℱ) (hne : A ≠ B) :
    #(A ∩ B) = t :=
  Set.mem_singleton_iff.mp (hInt hA hB hne)

private lemma isSunflowerWithCore_of_subset_all {ℱ : Finset (Finset α)} {K : Finset α} {t : ℕ}
    (hInt : Set.IsIntersectingOf {t} (ℱ : Set (Finset α))) (hK : #K = t)
    (hsub : ∀ F ∈ ℱ, K ⊆ F) :
    Sunflower.IsSunflowerWithCore K (ℱ : Set (Finset α)) := by
  rw [Sunflower.isSunflowerWithCore_iff]
  intro A hA B hB hne
  have hA' : A ∈ ℱ := mem_coe.mp hA
  have hB' : B ∈ ℱ := mem_coe.mp hB
  have hKsub : K ⊆ A ∩ B := subset_inter (hsub A hA') (hsub B hB')
  have hcard : #(A ∩ B) = #K := by
    rw [card_inter_eq_of_isIntersectingOf_singleton hInt hA' hB' hne, hK]
  exact (eq_of_subset_of_card_le hKsub hcard.le).symm

private lemma sum_card_star_sub_one {ℱ : Finset (Finset α)} {F₀ : Finset α} {t : ℕ}
    (hInt : Set.IsIntersectingOf {t} (ℱ : Set (Finset α))) (hF₀ : F₀ ∈ ℱ) :
    ∑ x ∈ F₀, (#(ℱ.filter (x ∈ ·)) - 1) = (#ℱ - 1) * t := by
  have hterm : ∀ x ∈ F₀, #(ℱ.filter (x ∈ ·)) - 1 = #((ℱ.erase F₀).filter (x ∈ ·)) := by
    intro x hx
    have hmem : F₀ ∈ ℱ.filter (x ∈ ·) := mem_filter.mpr ⟨hF₀, hx⟩
    have heq : (ℱ.erase F₀).filter (x ∈ ·) = (ℱ.filter (x ∈ ·)).erase F₀ := by
      ext F
      simp [and_assoc]
    rw [heq, card_erase_of_mem hmem]
  rw [sum_congr rfl hterm]
  calc
    ∑ x ∈ F₀, #((ℱ.erase F₀).filter (x ∈ ·))
        = ∑ x ∈ F₀, ∑ F ∈ ℱ.erase F₀, if x ∈ F then 1 else 0 :=
            sum_congr rfl fun x _ ↦ card_filter (x ∈ ·) (ℱ.erase F₀)
    _ = ∑ F ∈ ℱ.erase F₀, ∑ x ∈ F₀, if x ∈ F then 1 else 0 := sum_comm
    _ = ∑ F ∈ ℱ.erase F₀, #(F₀ ∩ F) := by
            refine sum_congr rfl fun F _ ↦ ?_
            rw [← card_filter, filter_mem_eq_inter]
    _ = ∑ _F ∈ ℱ.erase F₀, t := by
            refine sum_congr rfl fun F hF ↦ ?_
            exact card_inter_eq_of_isIntersectingOf_singleton hInt hF₀
              (mem_of_mem_erase hF) (ne_of_mem_erase hF).symm
    _ = #(ℱ.erase F₀) * t := by simp
    _ = (#ℱ - 1) * t := by rw [card_erase_of_mem hF₀]

private lemma isSunflower_case_one {ℱ : Finset (Finset α)} {n : ℕ} (hn : 1 < n)
    (hℱ : (ℱ : Set (Finset α)).Sized n)
    (hInt : Set.IsIntersectingOf {1} (ℱ : Set (Finset α)))
    (hCard : n ^ 2 - n + 2 ≤ #ℱ) :
    Sunflower.IsSunflower (ℱ : Set (Finset α)) := by
  by_contra hns
  have hne : ℱ.Nonempty := card_pos.mp (by omega)
  obtain ⟨F₀, hF₀⟩ := hne
  have hdeg : ∀ x ∈ F₀, #(ℱ.filter (x ∈ ·)) ≤ n := by
    intro x _hx
    have hexB : ∃ B ∈ ℱ, x ∉ B := by
      by_contra hAll
      push Not at hAll
      have hsub : ∀ F ∈ ℱ, {x} ⊆ F := fun F hF ↦ singleton_subset_iff.mpr (hAll F hF)
      apply hns
      rw [Sunflower.isSunflower_def]
      exact ⟨{x}, isSunflowerWithCore_of_subset_all hInt (card_singleton x) hsub⟩
    obtain ⟨B, hB, hxB⟩ := hexB
    have hmap : Set.MapsTo (· ∩ B) (ℱ.filter (x ∈ ·) : Set (Finset α))
        (B.powersetCard 1 : Set (Finset α)) := by
      intro F hF
      obtain ⟨hFℱ, hxF⟩ := mem_filter.mp (mem_coe.mp hF)
      have hFB : F ≠ B := fun heq ↦ hxB (heq ▸ hxF)
      exact mem_coe.mpr (mem_powersetCard.mpr ⟨inter_subset_right,
        card_inter_eq_of_isIntersectingOf_singleton hInt hFℱ hB hFB⟩)
    have hinj : Set.InjOn (· ∩ B) (ℱ.filter (x ∈ ·) : Set (Finset α)) := by
      intro F₁ hF₁ F₂ hF₂ hEq
      dsimp only at hEq
      obtain ⟨hF₁ℱ, hxF₁⟩ := mem_filter.mp (mem_coe.mp hF₁)
      obtain ⟨hF₂ℱ, hxF₂⟩ := mem_filter.mp (mem_coe.mp hF₂)
      have hF₁B : F₁ ≠ B := fun heq ↦ hxB (heq ▸ hxF₁)
      have hcard1 : #(F₁ ∩ B) = 1 :=
        card_inter_eq_of_isIntersectingOf_singleton hInt hF₁ℱ hB hF₁B
      obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < #(F₁ ∩ B))
      have hy₁ : y ∈ F₁ := (mem_inter.mp hy).1
      have hyB : y ∈ B := (mem_inter.mp hy).2
      have hy₂ : y ∈ F₂ := (mem_inter.mp (hEq ▸ hy)).1
      have hxy : x ≠ y := fun heq ↦ hxB (heq ▸ hyB)
      have hpair : ({x, y} : Finset α) ⊆ F₁ ∩ F₂ := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz'
        · exact mem_inter.mpr ⟨hxF₁, hxF₂⟩
        · rw [mem_singleton.mp hz']
          exact mem_inter.mpr ⟨hy₁, hy₂⟩
      have h2 : 2 ≤ #(F₁ ∩ F₂) := by
        calc
          2 = #({x, y} : Finset α) := (card_pair hxy).symm
          _ ≤ #(F₁ ∩ F₂) := card_le_card hpair
      by_contra hFne
      have h1 := card_inter_eq_of_isIntersectingOf_singleton hInt hF₁ℱ hF₂ℱ hFne
      omega
    calc
      #(ℱ.filter (x ∈ ·)) ≤ #(B.powersetCard 1) := card_le_card_of_injOn (· ∩ B) hmap hinj
      _ = (#B).choose 1 := card_powersetCard 1 B
      _ = n := by rw [Nat.choose_one_right, hℱ hB]
  have hsum := sum_card_star_sub_one hInt hF₀
  have hle : ∑ x ∈ F₀, (#(ℱ.filter (x ∈ ·)) - 1) ≤ ∑ _x ∈ F₀, (n - 1) :=
    sum_le_sum fun x hx ↦ Nat.sub_le_sub_right (hdeg x hx) 1
  simp only [sum_const, nsmul_eq_mul, mul_one] at hle hsum
  rw [hℱ hF₀] at hle
  have hbound : #ℱ - 1 ≤ n * (n - 1) := hsum ▸ hle
  zify [show 1 ≤ #ℱ by omega, show 1 ≤ n by omega,
    show n ≤ n ^ 2 by nlinarith] at hCard hbound
  nlinarith

private lemma isSunflower_case_pred {ℱ : Finset (Finset α)} {t : ℕ} (ht : 1 ≤ t)
    (hℱ : (ℱ : Set (Finset α)).Sized (t + 1))
    (hInt : Set.IsIntersectingOf {t} (ℱ : Set (Finset α)))
    (hCard : (t + 1) ^ 2 - (t + 1) + 2 ≤ #ℱ) :
    Sunflower.IsSunflower (ℱ : Set (Finset α)) := by
  have h2 : 1 < #ℱ := by
    have : 2 ≤ (t + 1) ^ 2 - (t + 1) + 2 := Nat.le_add_left 2 _
    omega
  obtain ⟨F₁, hF₁, F₂, hF₂, hF₁₂⟩ := one_lt_card.mp h2
  let K : Finset α := F₁ ∩ F₂
  let U : Finset α := F₁ ∪ F₂
  have hKcard : #K = t := card_inter_eq_of_isIntersectingOf_singleton hInt hF₁ hF₂ hF₁₂
  have hUcard : #U = t + 2 := by
    have h := card_union_add_card_inter F₁ F₂
    change #U + #K = #F₁ + #F₂ at h
    rw [hℱ hF₁, hℱ hF₂, hKcard] at h
    omega
  by_cases hAll : ∀ F ∈ ℱ, K ⊆ F
  · rw [Sunflower.isSunflower_def]
    exact ⟨K, isSunflowerWithCore_of_subset_all hInt hKcard hAll⟩
  · push Not at hAll
    obtain ⟨F₃, hF₃, hKF₃⟩ := hAll
    have hSdiff₁ : #(F₁ \ K) = 1 := by
      have h := card_sdiff_add_card_inter F₁ K
      have hinter : F₁ ∩ K = K := inter_eq_right.mpr inter_subset_left
      rw [hinter, hℱ hF₁, hKcard] at h
      omega
    have hSdiff₂ : #(F₂ \ K) = 1 := by
      have h := card_sdiff_add_card_inter F₂ K
      have hinter : F₂ ∩ K = K := inter_eq_right.mpr inter_subset_right
      rw [hinter, hℱ hF₂, hKcard] at h
      omega
    have hSubU : ∀ F ∈ ℱ, ¬ K ⊆ F → #(F ∩ K) = t - 1 ∧ F ⊆ U := by
      intro F hF hKF
      have hFF₁ : F ≠ F₁ := fun heq ↦ hKF (heq ▸ inter_subset_left)
      have hFF₂ : F ≠ F₂ := fun heq ↦ hKF (heq ▸ inter_subset_right)
      have hFKlt : #(F ∩ K) < t := by
        rw [← hKcard]
        exact card_lt_card (ssubset_iff_subset_ne.mpr
          ⟨inter_subset_right, fun heq ↦ hKF (heq ▸ inter_subset_left)⟩)
      have hpart₁ : F ∩ F₁ = (F ∩ K) ∪ (F ∩ (F₁ \ K)) := by
        ext x
        simp only [K, mem_inter, mem_union, mem_sdiff]
        tauto
      have hdisj₁ : Disjoint (F ∩ K) (F ∩ (F₁ \ K)) := by
        rw [disjoint_left]
        intro x hx₁ hx₂
        exact (mem_sdiff.mp (mem_inter.mp hx₂).2).2 (mem_inter.mp hx₁).2
      have hcard₁ : #(F ∩ F₁) = #(F ∩ K) + #(F ∩ (F₁ \ K)) := by
        rw [hpart₁, card_union_of_disjoint hdisj₁]
      have hFF₁card : #(F ∩ F₁) = t :=
        card_inter_eq_of_isIntersectingOf_singleton hInt hF hF₁ hFF₁
      have hle₁ : #(F ∩ (F₁ \ K)) ≤ 1 := by
        calc
          #(F ∩ (F₁ \ K)) ≤ #(F₁ \ K) := card_le_card inter_subset_right
          _ = 1 := hSdiff₁
      have hFKcard : #(F ∩ K) = t - 1 := by omega
      have hFsub₁ : F₁ \ K ⊆ F := by
        have hEq : F ∩ (F₁ \ K) = F₁ \ K :=
          eq_of_subset_of_card_le inter_subset_right (by omega)
        exact hEq ▸ inter_subset_left
      have hpart₂ : F ∩ F₂ = (F ∩ K) ∪ (F ∩ (F₂ \ K)) := by
        ext x
        simp only [K, mem_inter, mem_union, mem_sdiff]
        tauto
      have hdisj₂ : Disjoint (F ∩ K) (F ∩ (F₂ \ K)) := by
        rw [disjoint_left]
        intro x hx₁ hx₂
        exact (mem_sdiff.mp (mem_inter.mp hx₂).2).2 (mem_inter.mp hx₁).2
      have hcard₂ : #(F ∩ F₂) = #(F ∩ K) + #(F ∩ (F₂ \ K)) := by
        rw [hpart₂, card_union_of_disjoint hdisj₂]
      have hFF₂card : #(F ∩ F₂) = t :=
        card_inter_eq_of_isIntersectingOf_singleton hInt hF hF₂ hFF₂
      have hFsub₂ : F₂ \ K ⊆ F := by
        have hEq : F ∩ (F₂ \ K) = F₂ \ K :=
          eq_of_subset_of_card_le inter_subset_right (by omega)
        exact hEq ▸ inter_subset_left
      have hd₁ : Disjoint (F ∩ K) (F₁ \ K) := by
        rw [disjoint_left]
        intro x hx₁ hx₂
        exact (mem_sdiff.mp hx₂).2 (mem_inter.mp hx₁).2
      have hd₂ : Disjoint ((F ∩ K) ∪ (F₁ \ K)) (F₂ \ K) := by
        rw [disjoint_left]
        intro x hx₁ hx₂
        obtain ⟨hxF₂, hxK⟩ := mem_sdiff.mp hx₂
        rcases mem_union.mp hx₁ with h | h
        · exact hxK (mem_inter.mp h).2
        · exact hxK (mem_inter.mpr ⟨(mem_sdiff.mp h).1, hxF₂⟩)
      have hunionSub : (F ∩ K) ∪ (F₁ \ K) ∪ (F₂ \ K) ⊆ F :=
        union_subset (union_subset inter_subset_left hFsub₁) hFsub₂
      have hunionCard : #((F ∩ K) ∪ (F₁ \ K) ∪ (F₂ \ K)) = t + 1 := by
        rw [card_union_of_disjoint hd₂, card_union_of_disjoint hd₁,
          hFKcard, hSdiff₁, hSdiff₂]
        omega
      have hFeq : (F ∩ K) ∪ (F₁ \ K) ∪ (F₂ \ K) = F :=
        eq_of_subset_of_card_le hunionSub (by rw [hℱ hF, hunionCard])
      refine ⟨hFKcard, ?_⟩
      rw [← hFeq]
      intro x hx
      rcases mem_union.mp hx with h | h
      · rcases mem_union.mp h with h' | h'
        · exact mem_union_left F₂ (mem_inter.mp (mem_inter.mp h').2).1
        · exact mem_union_left F₂ (mem_sdiff.mp h').1
      · exact mem_union_right F₁ (mem_sdiff.mp h).1
    obtain ⟨hF₃K, hF₃U⟩ := hSubU F₃ hF₃ hKF₃
    have hAllU : ∀ F ∈ ℱ, F ⊆ U := by
      intro F hF
      by_cases hKF : K ⊆ F
      · by_contra hFU
        obtain ⟨c, hcF, hcU⟩ := not_subset.mp hFU
        have hcF₃ : c ∉ F₃ := fun h ↦ hcU (hF₃U h)
        have hcK : c ∉ K := fun h ↦ hcU (mem_union_left F₂ (mem_inter.mp h).1)
        have hFF₃ : F ≠ F₃ := fun heq ↦ hcF₃ (heq ▸ hcF)
        have hinsSub : insert c K ⊆ F := insert_subset hcF hKF
        have hinsEq : insert c K = F := by
          refine eq_of_subset_of_card_le hinsSub ?_
          rw [card_insert_of_notMem hcK, hKcard, hℱ hF]
        have hinterEq : F ∩ F₃ = F₃ ∩ K := by
          rw [← hinsEq]
          ext x
          simp only [mem_inter, mem_insert]
          constructor
          · rintro ⟨rfl | hxK, hxF₃⟩
            · exact absurd hxF₃ hcF₃
            · exact ⟨hxF₃, hxK⟩
          · rintro ⟨hxF₃, hxK⟩
            exact ⟨Or.inr hxK, hxF₃⟩
        have hcardEq : #(F ∩ F₃) = t :=
          card_inter_eq_of_isIntersectingOf_singleton hInt hF hF₃ hFF₃
        rw [hinterEq, hF₃K] at hcardEq
        omega
      · exact (hSubU F hF hKF).2
    have hℱsub : ℱ ⊆ U.powersetCard (t + 1) := by
      intro F hF
      exact mem_powersetCard.mpr ⟨hAllU F hF, hℱ hF⟩
    have hle : #ℱ ≤ t + 2 := by
      calc
        #ℱ ≤ #(U.powersetCard (t + 1)) := card_le_card hℱsub
        _ = (t + 2).choose (t + 1) := by rw [card_powersetCard, hUcard]
        _ = t + 2 := Nat.choose_succ_self_right (t + 1)
    have hge : t + 3 ≤ (t + 1) ^ 2 - (t + 1) + 2 := by
      zify [show t + 1 ≤ (t + 1) ^ 2 by nlinarith]
      nlinarith
    omega

private lemma max_degree_le_of_ih {ℱ : Finset (Finset α)} {n t : ℕ}
    (ht : 2 ≤ t) (hnt : t + 2 ≤ n)
    (hℱ : (ℱ : Set (Finset α)).Sized n)
    (hInt : Set.IsIntersectingOf {t} (ℱ : Set (Finset α)))
    (hns : ¬ Sunflower.IsSunflower (ℱ : Set (Finset α)))
    (hIH : ∀ 𝒢 : Finset (Finset α), (𝒢 : Set (Finset α)).Sized (n - 1) →
      Set.IsIntersectingOf {t - 1} (𝒢 : Set (Finset α)) →
      (n - 1) ^ 2 - (n - 1) + 2 ≤ #𝒢 → Sunflower.IsSunflower (𝒢 : Set (Finset α)))
    (x : α) :
    #(ℱ.filter (x ∈ ·)) ≤ (n - 1) ^ 2 - (n - 1) + 1 := by
  by_contra hgt
  push Not at hgt
  let 𝒮 : Finset (Finset α) := ℱ.filter (x ∈ ·)
  let ℒ : Finset (Finset α) := 𝒮.image (·.erase x)
  have hℒcard : #ℒ = #𝒮 := by
    refine card_image_of_injOn fun A hA B hB hEq ↦ ?_
    have hxA : x ∈ A := (mem_filter.mp (mem_coe.mp hA)).2
    have hxB : x ∈ B := (mem_filter.mp (mem_coe.mp hB)).2
    rw [← insert_erase hxA, ← insert_erase hxB, hEq]
  have hℒsz : (ℒ : Set (Finset α)).Sized (n - 1) := by
    intro P hP
    obtain ⟨A, hA, rfl⟩ := mem_image.mp (mem_coe.mp hP)
    obtain ⟨hAℱ, hxA⟩ := mem_filter.mp hA
    rw [card_erase_of_mem hxA, hℱ hAℱ]
  have hℒint : Set.IsIntersectingOf {t - 1} (ℒ : Set (Finset α)) := by
    intro P₁ hP₁ P₂ hP₂ hPne
    obtain ⟨A₁, hA₁, rfl⟩ := mem_image.mp (mem_coe.mp hP₁)
    obtain ⟨A₂, hA₂, rfl⟩ := mem_image.mp (mem_coe.mp hP₂)
    obtain ⟨hA₁ℱ, hxA₁⟩ := mem_filter.mp hA₁
    obtain ⟨hA₂ℱ, hxA₂⟩ := mem_filter.mp hA₂
    have hAne : A₁ ≠ A₂ := fun heq ↦ hPne (congrArg (·.erase x) heq)
    have heq : A₁.erase x ∩ A₂.erase x = (A₁ ∩ A₂).erase x := by
      ext y
      simp only [mem_inter, mem_erase]
      tauto
    rw [Set.mem_singleton_iff, heq, card_erase_of_mem (mem_inter.mpr ⟨hxA₁, hxA₂⟩),
      card_inter_eq_of_isIntersectingOf_singleton hInt hA₁ℱ hA₂ℱ hAne]
  have hℒge : (n - 1) ^ 2 - (n - 1) + 2 ≤ #ℒ := by
    rw [hℒcard]
    exact hgt
  have hℒsun : Sunflower.IsSunflower (ℒ : Set (Finset α)) := hIH ℒ hℒsz hℒint hℒge
  rw [Sunflower.isSunflower_def] at hℒsun
  obtain ⟨K', hK'⟩ := hℒsun
  have hℒnontriv : (ℒ : Set (Finset α)).Nontrivial := by
    have h2 : 1 < #ℒ := by
      have : 2 ≤ (n - 1) ^ 2 - (n - 1) + 2 := Nat.le_add_left 2 _
      omega
    obtain ⟨P₁, hP₁, P₂, hP₂, hne⟩ := one_lt_card.mp h2
    exact ⟨P₁, mem_coe.mpr hP₁, P₂, mem_coe.mpr hP₂, hne⟩
  obtain ⟨P₁, hP₁, P₂, hP₂, hP₁₂⟩ := id hℒnontriv
  have hK'eq : P₁ ∩ P₂ = K' := Sunflower.isSunflowerWithCore_iff.mp hK' hP₁ hP₂ hP₁₂
  have hK'card : #K' = t - 1 := by
    rw [← hK'eq]
    exact Set.mem_singleton_iff.mp (hℒint hP₁ hP₂ hP₁₂)
  have hxK' : x ∉ K' := by
    obtain ⟨A₁, _, rfl⟩ := mem_image.mp (mem_coe.mp hP₁)
    rw [← hK'eq]
    exact fun h ↦ (mem_erase.mp (mem_inter.mp h).1).1 rfl
  let K : Finset α := insert x K'
  have hKcard : #K = t := by
    rw [card_insert_of_notMem hxK', hK'card]
    omega
  have hKsub : ∀ F ∈ 𝒮, K ⊆ F := by
    intro F hF
    have hPF : F.erase x ∈ (ℒ : Set (Finset α)) := mem_coe.mpr (mem_image_of_mem _ hF)
    have hK'sub : K' ⊆ F.erase x := hK'.core_le_of_nontrivial hℒnontriv hPF
    exact insert_subset (mem_filter.mp hF).2 (hK'sub.trans (erase_subset x F))
  have h𝒮core : ∀ F₁ ∈ 𝒮, ∀ F₂ ∈ 𝒮, F₁ ≠ F₂ → F₁ ∩ F₂ = K := by
    intro F₁ hF₁ F₂ hF₂ hne
    have hP₁' : F₁.erase x ∈ (ℒ : Set (Finset α)) := mem_coe.mpr (mem_image_of_mem _ hF₁)
    have hP₂' : F₂.erase x ∈ (ℒ : Set (Finset α)) := mem_coe.mpr (mem_image_of_mem _ hF₂)
    have hPne' : F₁.erase x ≠ F₂.erase x := fun hEq ↦ hne <| by
      rw [← insert_erase (mem_filter.mp hF₁).2, ← insert_erase (mem_filter.mp hF₂).2, hEq]
    have hEq' : F₁.erase x ∩ F₂.erase x = K' :=
      Sunflower.isSunflowerWithCore_iff.mp hK' hP₁' hP₂' hPne'
    ext y
    by_cases hy : y = x
    · subst hy
      simp [K, (mem_filter.mp hF₁).2, (mem_filter.mp hF₂).2]
    · have : y ∈ F₁ ∩ F₂ ↔ y ∈ F₁.erase x ∩ F₂.erase x := by simp [hy]
      rw [this, hEq']
      simp [K, hy]
  have hexB : ∃ B ∈ ℱ, ¬ K ⊆ B := by
    by_contra hAll
    push Not at hAll
    apply hns
    rw [Sunflower.isSunflower_def]
    exact ⟨K, isSunflowerWithCore_of_subset_all hInt hKcard hAll⟩
  obtain ⟨B, hB, hKB⟩ := hexB
  let r : ℕ := #(B ∩ K)
  have hrlt : r < t := by
    rw [← hKcard]
    exact card_lt_card (ssubset_iff_subset_ne.mpr
      ⟨inter_subset_right, fun heq ↦ hKB (heq ▸ inter_subset_left)⟩)
  have hpieceCard : ∀ F ∈ 𝒮, #((F \ K) ∩ (B \ K)) = t - r := by
    intro F hF
    have hFB : F ≠ B := fun heq ↦ hKB (heq ▸ hKsub F hF)
    have hFBcard : #(F ∩ B) = t :=
      card_inter_eq_of_isIntersectingOf_singleton hInt (mem_filter.mp hF).1 hB hFB
    have hpart : F ∩ B = (B ∩ K) ∪ ((F \ K) ∩ (B \ K)) := by
      ext y
      simp only [mem_inter, mem_union, mem_sdiff]
      constructor
      · intro ⟨hyF, hyB⟩
        by_cases hyK : y ∈ K
        · exact Or.inl ⟨hyB, hyK⟩
        · exact Or.inr ⟨⟨hyF, hyK⟩, ⟨hyB, hyK⟩⟩
      · rintro (⟨hyB, hyK⟩ | ⟨⟨hyF, _⟩, ⟨hyB, _⟩⟩)
        · exact ⟨hKsub F hF hyK, hyB⟩
        · exact ⟨hyF, hyB⟩
    have hdisj : Disjoint (B ∩ K) ((F \ K) ∩ (B \ K)) := by
      rw [disjoint_left]
      intro y hy₁ hy₂
      exact (mem_sdiff.mp (mem_inter.mp hy₂).1).2 (mem_inter.mp hy₁).2
    have hadd : #(F ∩ B) = r + #((F \ K) ∩ (B \ K)) := by
      rw [hpart, card_union_of_disjoint hdisj]
    omega
  have hpieceDisj : (𝒮 : Set (Finset α)).PairwiseDisjoint (fun F ↦ (F \ K) ∩ (B \ K)) := by
    intro F₁ hF₁ F₂ hF₂ hne
    rw [Function.onFun, disjoint_left]
    intro y hy₁ hy₂
    have hyF₁ : y ∈ F₁ := (mem_sdiff.mp (mem_inter.mp hy₁).1).1
    have hyK : y ∉ K := (mem_sdiff.mp (mem_inter.mp hy₁).1).2
    have hyF₂ : y ∈ F₂ := (mem_sdiff.mp (mem_inter.mp hy₂).1).1
    exact hyK (h𝒮core F₁ (mem_coe.mp hF₁) F₂ (mem_coe.mp hF₂) hne ▸ mem_inter.mpr ⟨hyF₁, hyF₂⟩)
  have hbiSub : 𝒮.biUnion (fun F ↦ (F \ K) ∩ (B \ K)) ⊆ B \ K :=
    biUnion_subset.mpr fun _ _ ↦ inter_subset_right
  have hBdiff : #(B \ K) = n - r := by
    have h := card_sdiff_add_card_inter B K
    rw [hℱ hB] at h
    omega
  have hmul : #𝒮 * (t - r) ≤ n - r := by
    calc
      #𝒮 * (t - r) = ∑ _F ∈ 𝒮, (t - r) := by simp
      _ = ∑ F ∈ 𝒮, #((F \ K) ∩ (B \ K)) := sum_congr rfl fun F hF ↦ (hpieceCard F hF).symm
      _ = #(𝒮.biUnion (fun F ↦ (F \ K) ∩ (B \ K))) := (card_biUnion hpieceDisj).symm
      _ ≤ #(B \ K) := card_le_card hbiSub
      _ = n - r := hBdiff
  have hle : #𝒮 ≤ n - 1 := by
    have hs : 1 ≤ t - r := by omega
    have h1 : #𝒮 * (t - r) ≤ (n - t + 1) * (t - r) := by
      have : n - r = (n - t) + (t - r) := by omega
      have : n - t ≤ (n - t) * (t - r) := Nat.le_mul_of_pos_right (n - t) hs
      nlinarith
    have h2 : #𝒮 ≤ n - t + 1 := Nat.le_of_mul_le_mul_right h1 hs
    omega
  have hlt : n - 1 < (n - 1) ^ 2 - (n - 1) + 2 := by
    zify [show 1 ≤ n by omega, show n - 1 ≤ (n - 1) ^ 2 by nlinarith]
    nlinarith
  omega

private lemma weight_sum_sq_eq {ℱ : Finset (Finset α)} {n t : ℕ} (htn : t ≤ n)
    (hℱ : (ℱ : Set (Finset α)).Sized n)
    (hInt : Set.IsIntersectingOf {t} (ℱ : Set (Finset α)))
    (w : Finset α → ℤ) :
    ∑ z ∈ ℱ.biUnion id, (∑ F ∈ ℱ.filter (z ∈ ·), w F) ^ 2 =
      (t : ℤ) * (∑ F ∈ ℱ, w F) ^ 2 + ((n - t : ℕ) : ℤ) * ∑ F ∈ ℱ, (w F) ^ 2 := by
  let V : Finset α := ℱ.biUnion id
  have hstep1 : ∀ z ∈ V, (∑ F ∈ ℱ.filter (z ∈ ·), w F) ^ 2 =
      ∑ F ∈ ℱ, ∑ G ∈ ℱ, if z ∈ F ∩ G then w F * w G else 0 := by
    intro z _
    rw [sq, sum_mul_sum, sum_filter]
    refine sum_congr rfl fun F _ ↦ ?_
    by_cases hzF : z ∈ F
    · simp only [hzF, ↓reduceIte, sum_filter, mem_inter, true_and]
    · simp only [hzF, ↓reduceIte, mem_inter, false_and, sum_const_zero]
  rw [sum_congr rfl hstep1, sum_comm]
  have hstep2 : ∑ F ∈ ℱ, ∑ z ∈ V, ∑ G ∈ ℱ, (if z ∈ F ∩ G then w F * w G else 0) =
      ∑ F ∈ ℱ, ∑ G ∈ ℱ, (#(F ∩ G) : ℤ) * (w F * w G) := by
    refine sum_congr rfl fun F hF ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun G _ ↦ ?_
    have hsubV : F ∩ G ⊆ V := inter_subset_left.trans (subset_biUnion_of_mem id hF)
    have hfilt : V.filter (· ∈ F ∩ G) = F ∩ G := by
      ext z
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun hz ↦ hsubV hz
    rw [← sum_filter, hfilt, sum_const, nsmul_eq_mul]
  rw [hstep2]
  have hstep3 : ∀ F ∈ ℱ, ∀ G ∈ ℱ, (#(F ∩ G) : ℤ) * (w F * w G) =
      (t : ℤ) * (w F * w G) + (if F = G then ((n - t : ℕ) : ℤ) * (w F * w G) else 0) := by
    intro F hF G hG
    by_cases hFG : F = G
    · subst hFG
      rw [inter_self, hℱ hF, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have hnt : (n : ℤ) = (t : ℤ) + ((n - t : ℕ) : ℤ) := by
        exact_mod_cast (Nat.add_sub_of_le htn).symm
      rw [hnt, add_mul]
    · rw [card_inter_eq_of_isIntersectingOf_singleton hInt hF hG hFG,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hFG), add_zero]
  have hsplit : ∑ F ∈ ℱ, ∑ G ∈ ℱ, (#(F ∩ G) : ℤ) * (w F * w G) =
      (∑ F ∈ ℱ, ∑ G ∈ ℱ, (t : ℤ) * (w F * w G)) +
        ∑ F ∈ ℱ, ∑ G ∈ ℱ, if F = G then ((n - t : ℕ) : ℤ) * (w F * w G) else 0 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun F hF ↦ ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun G hG ↦ hstep3 F hF G hG
  rw [hsplit]
  congr 1
  · rw [sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun F _ ↦ ?_
    rw [mul_sum]
  · rw [mul_sum]
    refine sum_congr rfl fun F hF ↦ ?_
    rw [sum_ite_eq ℱ F (fun G ↦ ((n - t : ℕ) : ℤ) * (w F * w G)),
      ite_eq_left_iff.mpr (fun h ↦ absurd hF h), sq]

private lemma quadratic_contradiction {t u m d : ℤ}
    (ht : 2 ≤ t) (hu : 2 ≤ u)
    (hm : (t + u) ^ 2 - (t + u) + 2 ≤ m)
    (hda : (t + u - 1) * t + 2 ≤ d)
    (hdD : d ≤ (t + u) ^ 2 - 3 * (t + u) + 3)
    (hR : (d * (t * (m - d))) ^ 2 ≤
      t * (d * (t * (m - d)) - (m - d) * (u + (t - 1) * d)) ^ 2 +
        u * (d * (t * (m - d)) ^ 2 + (m - d) * (u + (t - 1) * d) ^ 2)) :
    False := by
  let n : ℤ := t + u
  let m₀ : ℤ := n ^ 2 - n + 2
  let a : ℤ := (n - 1) * t + 2
  let D : ℤ := n ^ 2 - 3 * n + 3
  have hDa_eq : D - a = (u - 2) * t + u ^ 2 - 3 * u + 1 := by
    simp only [D, a, n]; ring
  have hDa_nonneg : 0 ≤ D - a := by linarith
  have hu3 : 3 ≤ u := by nlinarith
  have hn5 : 5 ≤ n := by omega
  have hDa_pos : 0 < D - a := by nlinarith
  have hm0_le : m₀ ≤ m := hm
  have hD_lt_m0 : D < m₀ := by
    have : m₀ - D = 2 * n - 1 := by simp only [m₀, D]; ring
    linarith
  have hmd_pos : 0 < m - d := by linarith
  have hd_gt_2u : 2 * u < d := by
    have h1 : a - 2 * u = t * (t - 1) + (t - 2) * u + 2 := by simp only [a, n]; ring
    have h2 : 0 < t * (t - 1) + (t - 2) * u + 2 := by nlinarith
    linarith
  have hB_pos : 0 < u + (t - 1) * d := by nlinarith
  have hR_factor :
      t * (d * (t * (m - d)) - (m - d) * (u + (t - 1) * d)) ^ 2 +
        u * (d * (t * (m - d)) ^ 2 + (m - d) * (u + (t - 1) * d) ^ 2) -
        (d * (t * (m - d))) ^ 2 =
      -(m - d) * (u + (t - 1) * d) *
        (t * (d - u) * (m - d) - u * (u + (t - 1) * d)) := by ring
  have hHd_nonpos : t * (d - u) * (m - d) - u * (u + (t - 1) * d) ≤ 0 := by
    have hprod_nonpos :
        (m - d) * (u + (t - 1) * d) *
          (t * (d - u) * (m - d) - u * (u + (t - 1) * d)) ≤ 0 := by
      linarith
    have hfac_pos : 0 < (m - d) * (u + (t - 1) * d) := mul_pos hmd_pos hB_pos
    clear hR hR_factor
    nlinarith
  clear hR hR_factor
  let H0 : ℤ → ℤ := fun y ↦ t * (y - u) * (m₀ - y) - u * (u + (t - 1) * y)
  have hH0d_nonpos : H0 d ≤ 0 := by
    have hdu_pos : 0 < d - u := by linarith
    have htdu_pos : 0 < t * (d - u) := mul_pos (by omega) hdu_pos
    have hdiff : t * (d - u) * (m₀ - d) ≤ t * (d - u) * (m - d) :=
      mul_le_mul_of_nonneg_left (by linarith) htdu_pos.le
    dsimp only [H0]
    linarith
  have hH0a_pos : 0 < H0 a := by
    have h1 : H0 a = u * ((t * (n - 2) + 1) * a - (t * (n - 1) + 1) * u) := by
      simp only [H0, m₀, a, n]; ring
    have h2 : 2 * u < a := by
      have : a - 2 * u = t * (t - 1) + (t - 2) * u + 2 := by simp only [a, n]; ring
      nlinarith
    have h3 : 0 < t * (n - 2) + 1 := by nlinarith
    have h4 : (t * (n - 2) + 1) * (2 * u) < (t * (n - 2) + 1) * a :=
      mul_lt_mul_of_pos_left h2 h3
    have h5 : 0 < (t * (n - 2) + 1) * (2 * u) - (t * (n - 1) + 1) * u := by
      have : (t * (n - 2) + 1) * (2 * u) - (t * (n - 1) + 1) * u =
          u * (t * (n - 3) + 1) := by ring
      rw [this]
      exact mul_pos (by omega) (by nlinarith)
    rw [h1]
    exact mul_pos (by omega) (by linarith)
  have hH0D_pos : 0 < H0 D := by
    have h1 : H0 D = (t * (2 * n - 1 - u) + u) * D - u * (u + t * (2 * n - 1)) := by
      simp only [H0, m₀, D, n]; ring
    have h2 : (n - 1) * u < D := by
      have : D - (n - 1) * u = (n - 1) * (t - 2) + 1 := by simp only [D, n]; ring
      nlinarith
    have h3 : t * (n + 1) + u ≤ t * (2 * n - 1 - u) + u := by
      have : (2 * n - 1 - u) - (n + 1) = t - 2 := by simp only [n]; ring
      nlinarith
    have h3pos : 0 < t * (n + 1) + u := by nlinarith
    have hDpos : 0 < D := by
      have : 0 < (n - 1) * u := mul_pos (by omega) (by omega)
      linarith
    have h4 : (t * (n + 1) + u) * ((n - 1) * u) < (t * (2 * n - 1 - u) + u) * D := by
      have h4a : (t * (n + 1) + u) * ((n - 1) * u) < (t * (n + 1) + u) * D :=
        mul_lt_mul_of_pos_left h2 h3pos
      have h4b : (t * (n + 1) + u) * D ≤ (t * (2 * n - 1 - u) + u) * D :=
        mul_le_mul_of_nonneg_right h3 hDpos.le
      linarith
    have h5 : 0 < (t * (n + 1) + u) * ((n - 1) * u) - u * (u + t * (2 * n - 1)) := by
      have : (t * (n + 1) + u) * ((n - 1) * u) - u * (u + t * (2 * n - 1)) =
          u * (n - 2) * (t * n + u) := by ring
      rw [this]
      exact mul_pos (mul_pos (by omega) (by omega)) (by nlinarith)
    rw [h1]
    linarith
  have hconc : (D - a) * H0 d =
      (D - d) * H0 a + (d - a) * H0 D + t * (D - a) * (d - a) * (D - d) := by
    simp only [H0]; ring
  have hda' : 0 ≤ d - a := by linarith
  have hDd' : 0 ≤ D - d := by linarith
  have hterm3 : 0 ≤ t * (D - a) * (d - a) * (D - d) := by
    have h1 : 0 ≤ t * (D - a) := mul_nonneg (by omega) hDa_pos.le
    have h2 : 0 ≤ t * (D - a) * (d - a) := mul_nonneg h1 hda'
    exact mul_nonneg h2 hDd'
  have hsum_pos : 0 < (D - d) * H0 a + (d - a) * H0 D := by
    rcases lt_or_eq_of_le hda' with hlt | heq
    · have : 0 ≤ (D - d) * H0 a := mul_nonneg hDd' hH0a_pos.le
      have : 0 < (d - a) * H0 D := mul_pos hlt hH0D_pos
      linarith
    · have hDd_pos : 0 < D - d := by linarith
      have : 0 < (D - d) * H0 a := mul_pos hDd_pos hH0a_pos
      have : (d - a) * H0 D = 0 := by rw [← heq, zero_mul]
      linarith
  have hpos : 0 < (D - a) * H0 d := by linarith
  have hnonpos : (D - a) * H0 d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hDa_pos.le hH0d_nonpos
  linarith

/-- **Deza's exact-intersection sunflower theorem**: if `ℱ` is an `n`-uniform `{t}`-intersecting
family of finite subsets of `α` with `t < n` and `#ℱ ≥ n ^ 2 - n + 2`, then `ℱ` is a sunflower. -/
theorem isSunflower_of_sized_isIntersectingOf_singleton {ℱ : Finset (Finset α)} {n t : ℕ}
    (ht : t < n) (hℱ : (ℱ : Set (Finset α)).Sized n)
    (hInt : Set.IsIntersectingOf {t} (ℱ : Set (Finset α)))
    (hCard : n ^ 2 - n + 2 ≤ #ℱ) :
    Sunflower.IsSunflower (ℱ : Set (Finset α)) := by
  induction t generalizing n ℱ with
  | zero =>
      rw [Sunflower.isSunflower_def]
      refine ⟨∅, ?_⟩
      rw [Sunflower.isSunflowerWithCore_iff]
      intro A hA B hB hne
      exact card_eq_zero.mp (card_inter_eq_of_isIntersectingOf_singleton hInt hA hB hne)
  | succ t ih =>
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt ht) with rfl | hlt
      · rcases eq_or_ne t 0 with rfl | ht0
        · exact isSunflower_case_one (by omega) hℱ hInt hCard
        · exact isSunflower_case_pred (by omega) hℱ hInt hCard
      · rcases eq_or_ne t 0 with rfl | ht0
        · exact isSunflower_case_one (by omega) hℱ hInt hCard
        · by_contra hns
          have ht2 : 2 ≤ t + 1 := by omega
          have hnt : (t + 1) + 2 ≤ n := by omega
          have hdeg_le : ∀ x : α, #(ℱ.filter (x ∈ ·)) ≤ (n - 1) ^ 2 - (n - 1) + 1 :=
            max_degree_le_of_ih ht2 hnt hℱ hInt hns (fun 𝒢 h𝒢sz h𝒢int h𝒢card ↦
              ih (by omega) h𝒢sz h𝒢int h𝒢card)
          have hne : ℱ.Nonempty := card_pos.mp (by omega)
          obtain ⟨F₀, hF₀⟩ := hne
          have hsum := sum_card_star_sub_one hInt hF₀
          have hex_x₀ : ∃ x₀ ∈ F₀, (n - 1) * (t + 1) + 2 ≤ #(ℱ.filter (x₀ ∈ ·)) := by
            by_contra hAll
            push Not at hAll
            have hle : ∑ x ∈ F₀, (#(ℱ.filter (x ∈ ·)) - 1) ≤
                ∑ _x ∈ F₀, (n - 1) * (t + 1) :=
              sum_le_sum fun x hx ↦ by
                have := hAll x hx
                omega
            simp only [sum_const, nsmul_eq_mul] at hle
            rw [hℱ hF₀, hsum] at hle
            have hge : n * (n - 1) + 1 ≤ #ℱ - 1 := by
              zify [show 1 ≤ #ℱ by omega, show 1 ≤ n by omega,
                show n ≤ n ^ 2 by nlinarith] at hCard ⊢
              nlinarith
            have h1 : (n * (n - 1) + 1) * (t + 1) ≤ (#ℱ - 1) * (t + 1) :=
              Nat.mul_le_mul_right (t + 1) hge
            nlinarith
          obtain ⟨x₀, hx₀, hda⟩ := hex_x₀
          let 𝒮 : Finset (Finset α) := ℱ.filter (x₀ ∈ ·)
          let 𝒯 : Finset (Finset α) := ℱ.filter (x₀ ∉ ·)
          let d : ℕ := #𝒮
          have hdD : d ≤ (n - 1) ^ 2 - (n - 1) + 1 := hdeg_le x₀
          have hd_le_m : d ≤ #ℱ := card_le_card (filter_subset _ ℱ)
          have h𝒯card : #𝒯 = #ℱ - d := by
            have h := sum_filter_add_sum_filter_not ℱ (fun F ↦ x₀ ∈ F) (fun _ ↦ (1 : ℕ))
            simp only [sum_const, nsmul_eq_mul, mul_one] at h
            change d + #𝒯 = #ℱ at h
            omega
          let u : ℕ := n - (t + 1)
          let A : ℤ := ((t + 1 : ℕ) : ℤ) * ((#ℱ : ℤ) - (d : ℤ))
          let B : ℤ := (u : ℤ) + (((t + 1 : ℕ) : ℤ) - 1) * (d : ℤ)
          let w : Finset α → ℤ := fun F ↦ if x₀ ∈ F then A else -B
          have hx₀V : x₀ ∈ ℱ.biUnion id := mem_biUnion.mpr ⟨F₀, hF₀, hx₀⟩
          have hsq_le : (∑ F ∈ 𝒮, w F) ^ 2 ≤
              ∑ z ∈ ℱ.biUnion id, (∑ F ∈ ℱ.filter (z ∈ ·), w F) ^ 2 :=
            single_le_sum (f := fun z ↦ (∑ F ∈ ℱ.filter (z ∈ ·), w F) ^ 2)
              (fun z _ ↦ sq_nonneg _) hx₀V
          have hsq_eq := weight_sum_sq_eq (le_of_lt ht) hℱ hInt w
          have h𝒮sum : ∑ F ∈ 𝒮, w F = (d : ℤ) * A := by
            have : ∑ F ∈ 𝒮, w F = ∑ _F ∈ 𝒮, A :=
              sum_congr rfl fun F hF ↦
                ite_eq_left_iff.mpr fun h ↦ absurd (mem_filter.mp hF).2 h
            rw [this, sum_const, nsmul_eq_mul]
          have hℱsum : ∑ F ∈ ℱ, w F = (d : ℤ) * A - ((#ℱ : ℤ) - (d : ℤ)) * B := by
            rw [← sum_filter_add_sum_filter_not ℱ (fun F ↦ x₀ ∈ F) w]
            have h1 : ∑ F ∈ 𝒮, w F = (d : ℤ) * A := h𝒮sum
            have h2 : ∑ F ∈ 𝒯, w F = -((#𝒯 : ℤ) * B) := by
              have : ∑ F ∈ 𝒯, w F = ∑ _F ∈ 𝒯, (-B) :=
                sum_congr rfl fun F hF ↦
                  ite_eq_right_iff.mpr fun h ↦ absurd h (mem_filter.mp hF).2
              rw [this, sum_const, nsmul_eq_mul, mul_neg]
            have h𝒯z : (#𝒯 : ℤ) = (#ℱ : ℤ) - (d : ℤ) := by
              rw [h𝒯card, Nat.cast_sub hd_le_m]
            change (∑ F ∈ 𝒮, w F) + (∑ F ∈ 𝒯, w F) = _
            rw [h1, h2, h𝒯z]
            ring
          have hℱsq : ∑ F ∈ ℱ, (w F) ^ 2 = (d : ℤ) * A ^ 2 + ((#ℱ : ℤ) - (d : ℤ)) * B ^ 2 := by
            rw [← sum_filter_add_sum_filter_not ℱ (fun F ↦ x₀ ∈ F) (fun F ↦ (w F) ^ 2)]
            have h1 : ∑ F ∈ 𝒮, (w F) ^ 2 = (d : ℤ) * A ^ 2 := by
              have : ∑ F ∈ 𝒮, (w F) ^ 2 = ∑ _F ∈ 𝒮, A ^ 2 :=
                sum_congr rfl fun F hF ↦ by simp [w, (mem_filter.mp hF).2]
              rw [this, sum_const, nsmul_eq_mul]
            have h2 : ∑ F ∈ 𝒯, (w F) ^ 2 = (#𝒯 : ℤ) * B ^ 2 := by
              have : ∑ F ∈ 𝒯, (w F) ^ 2 = ∑ _F ∈ 𝒯, B ^ 2 :=
                sum_congr rfl fun F hF ↦ by simp [w, (mem_filter.mp hF).2]
              rw [this, sum_const, nsmul_eq_mul]
            have h𝒯z : (#𝒯 : ℤ) = (#ℱ : ℤ) - (d : ℤ) := by
              rw [h𝒯card, Nat.cast_sub hd_le_m]
            change (∑ F ∈ 𝒮, (w F) ^ 2) + (∑ F ∈ 𝒯, (w F) ^ 2) = _
            rw [h1, h2, h𝒯z]
          rw [hsq_eq, h𝒮sum, hℱsum, hℱsq] at hsq_le
          dsimp only [A, B, u] at hsq_le
          have hn_eq : (n : ℤ) = ((t + 1 : ℕ) : ℤ) + ((n - (t + 1) : ℕ) : ℤ) := by
            exact_mod_cast (Nat.add_sub_of_le (le_of_lt ht)).symm
          have hm_z : (((t + 1 : ℕ) : ℤ) + ((n - (t + 1) : ℕ) : ℤ)) ^ 2 -
              (((t + 1 : ℕ) : ℤ) + ((n - (t + 1) : ℕ) : ℤ)) + 2 ≤ (#ℱ : ℤ) := by
            rw [← hn_eq]
            zify [show n ≤ n ^ 2 by nlinarith] at hCard
            exact hCard
          have hda_z : ((((t + 1 : ℕ) : ℤ) + ((n - (t + 1) : ℕ) : ℤ)) - 1) *
              ((t + 1 : ℕ) : ℤ) + 2 ≤ (d : ℤ) := by
            rw [← hn_eq]
            zify [show 1 ≤ n by omega] at hda
            exact hda
          have hdD_z : (d : ℤ) ≤ (((t + 1 : ℕ) : ℤ) + ((n - (t + 1) : ℕ) : ℤ)) ^ 2 -
              3 * (((t + 1 : ℕ) : ℤ) + ((n - (t + 1) : ℕ) : ℤ)) + 3 := by
            rw [← hn_eq]
            zify [show 1 ≤ n by omega, show n - 1 ≤ (n - 1) ^ 2 by nlinarith] at hdD
            exact hdD.trans_eq (by ring)
          exact quadratic_contradiction (t := ((t + 1 : ℕ) : ℤ))
            (u := ((n - (t + 1) : ℕ) : ℤ)) (m := (#ℱ : ℤ)) (d := (d : ℤ))
            (Nat.ofNat_le_cast.mpr ht2) (Nat.ofNat_le_cast.mpr (Nat.le_sub_of_add_le' hnt))
            hm_z hda_z hdD_z hsq_le

/-- Core-cardinality refinement of Deza's exact-intersection sunflower theorem: under the same
hypotheses, `ℱ` is a sunflower whose core `C` has cardinality `t`. -/
theorem exists_isSunflowerWithCore_of_sized_isIntersectingOf_singleton {ℱ : Finset (Finset α)}
    {n t : ℕ} (ht : t < n) (hℱ : (ℱ : Set (Finset α)).Sized n)
    (hInt : Set.IsIntersectingOf {t} (ℱ : Set (Finset α)))
    (hCard : n ^ 2 - n + 2 ≤ #ℱ) :
    ∃ C : Finset α, #C = t ∧ Sunflower.IsSunflowerWithCore C (ℱ : Set (Finset α)) := by
  have hsun := isSunflower_of_sized_isIntersectingOf_singleton ht hℱ hInt hCard
  rw [Sunflower.isSunflower_def] at hsun
  obtain ⟨C, hC⟩ := hsun
  have h2 : 1 < #ℱ := by
    have : 2 ≤ n ^ 2 - n + 2 := Nat.le_add_left 2 _
    omega
  obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.mp h2
  have hCeq : A ∩ B = C := Sunflower.isSunflowerWithCore_iff.mp hC hA hB hAB
  exact ⟨C, hCeq ▸ card_inter_eq_of_isIntersectingOf_singleton hInt hA hB hAB, hC⟩

end DezaTheorem

section FanoSharpness

/-- The `7` lines of the Fano plane on `Fin 7`, realized as the cyclic shifts of `{0, 1, 3}`
modulo `7`. -/
def fanoLines : Finset (Finset (Fin 7)) :=
  {({0, 1, 3} : Finset (Fin 7)), {1, 2, 4}, {2, 3, 5}, {3, 4, 6},
    {0, 4, 5}, {1, 5, 6}, {0, 2, 6}}

/-- Definitional unfolding of `Finset.fanoLines`. -/
theorem fanoLines_def :
    fanoLines = {({0, 1, 3} : Finset (Fin 7)), {1, 2, 4}, {2, 3, 5}, {3, 4, 6},
      {0, 4, 5}, {1, 5, 6}, {0, 2, 6}} := by
  rfl

private def fanoLine (i : Fin 7) : Finset (Fin 7) :=
  {i, i + 1, i + 3}

private lemma exists_fanoLine_of_mem {L : Finset (Fin 7)} (hL : L ∈ fanoLines) :
    ∃ i : Fin 7, fanoLine i = L := by
  rw [fanoLines_def] at hL
  simp only [mem_insert, mem_singleton] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨6, by decide⟩

/-- The Fano plane has exactly `7` lines. -/
@[simp]
theorem card_fanoLines : #fanoLines = 7 := by
  rw [fanoLines_def]
  decide

/-- Every line of the Fano plane has cardinality `3`. -/
theorem sized_fanoLines : (fanoLines : Set (Finset (Fin 7))).Sized 3 := by
  have hcard : ∀ i : Fin 7, #(fanoLine i) = 3 := by decide
  intro L hL
  obtain ⟨i, rfl⟩ := exists_fanoLine_of_mem (mem_coe.mp hL)
  exact hcard i

/-- Any two distinct lines of the Fano plane intersect in exactly `1` point. -/
theorem isIntersectingOf_fanoLines :
    Set.IsIntersectingOf {1} (fanoLines : Set (Finset (Fin 7))) := by
  have hinter : ∀ i j : Fin 7, i ≠ j → #(fanoLine i ∩ fanoLine j) = 1 := by decide
  intro L₁ hL₁ L₂ hL₂ hne
  obtain ⟨i, rfl⟩ := exists_fanoLine_of_mem (mem_coe.mp hL₁)
  obtain ⟨j, rfl⟩ := exists_fanoLine_of_mem (mem_coe.mp hL₂)
  exact Set.mem_singleton_iff.mpr (hinter i j fun hij ↦ hne (hij ▸ rfl))

/-- The `7` lines of the Fano plane do not form a sunflower. -/
theorem not_isSunflower_fanoLines :
    ¬ Sunflower.IsSunflower (fanoLines : Set (Finset (Fin 7))) := by
  rw [Sunflower.isSunflower_def]
  rintro ⟨C, hC⟩
  let L₀ : Finset (Fin 7) := {0, 1, 3}
  let L₁ : Finset (Fin 7) := {1, 2, 4}
  let L₂ : Finset (Fin 7) := {2, 3, 5}
  have h0 : L₀ ∈ (fanoLines : Set (Finset (Fin 7))) := by
    rw [mem_coe, fanoLines_def]; decide
  have h1 : L₁ ∈ (fanoLines : Set (Finset (Fin 7))) := by
    rw [mem_coe, fanoLines_def]; decide
  have h2 : L₂ ∈ (fanoLines : Set (Finset (Fin 7))) := by
    rw [mem_coe, fanoLines_def]; decide
  have h01 : L₀ ≠ L₁ := by decide
  have h02 : L₀ ≠ L₂ := by decide
  have hEq : L₀ ∩ L₁ = L₀ ∩ L₂ :=
    (Sunflower.isSunflowerWithCore_iff.mp hC h0 h1 h01).trans
      (Sunflower.isSunflowerWithCore_iff.mp hC h0 h2 h02).symm
  have hNe : L₀ ∩ L₁ ≠ L₀ ∩ L₂ := by decide
  exact hNe hEq

/-- Sharpness of Deza's threshold `n ^ 2 - n + 2` at `n = 3`, `t = 1`: the Fano plane yields a
`3`-uniform `{1}`-intersecting family of cardinality `3 ^ 2 - 3 + 1 = 7` that is not a
sunflower. -/
theorem deza_bound_sharp_three :
    ∃ ℱ : Finset (Finset (Fin 7)),
      (ℱ : Set (Finset (Fin 7))).Sized 3 ∧
      Set.IsIntersectingOf {1} (ℱ : Set (Finset (Fin 7))) ∧
      #ℱ = 3 ^ 2 - 3 + 1 ∧
      ¬ Sunflower.IsSunflower (ℱ : Set (Finset (Fin 7))) :=
  ⟨fanoLines, sized_fanoLines, isIntersectingOf_fanoLines, card_fanoLines,
    not_isSunflower_fanoLines⟩

end FanoSharpness

end Finset
