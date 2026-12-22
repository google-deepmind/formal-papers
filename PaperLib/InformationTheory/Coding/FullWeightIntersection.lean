/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.WordIntersection

import PaperLib.Combinatorics.SetFamily.WeightedIntersection

/-!
# Full-Weight Word $t$-Intersecting Families: Frankl–Füredi and Frankl–Tokushige Dichotomy

This module establishes the classical Frankl–Füredi (1980), Frankl–Tokushige (1999), and
Ahlswede–Khachatrian (1998) dichotomy for full-weight (`k = n`, nowhere-zero) word
$t$-intersecting families (`InformationTheory.IsWordTIntersecting`) on finite Hamming spaces
`ι → α`, proved under standard Lean axioms:

1. **Full-weight (`k = n`) upper bound**: proves
   `InformationTheory.card_le_pow_sub_of_isWordTIntersecting_full`, showing
   `#F ≤ (Fintype.card α - 1) ^ (Fintype.card ι - t)` for nowhere-zero word `t`-intersecting codes
   whenever `t ≤ 1 ∨ Fintype.card α ≤ 2 ∨ Fintype.card ι ≤ t + 1 ∨ t + 2 ≤ Fintype.card α`, by
   iterating `InformationTheory.valueCompress` toward a fixed nonzero symbol and applying the
   weighted $t$-intersection bound `Finset.sum_sub_pow_le_of_isTIntersecting`.
2. **Sharpness construction below the alphabet threshold**: proves
   `InformationTheory.exists_isWordTIntersecting_full_gt_pow_sub`, constructing an explicit
   nowhere-zero word `t`-intersecting ball strictly exceeding
   `(Fintype.card α - 1) ^ (Fintype.card ι - t)` whenever `2 ≤ t`,
   `3 ≤ Fintype.card α ≤ t + 1`, and `t + 2 ≤ Fintype.card ι`.
3. **Concrete `[Nontrivial]` witness**: certifies full-weight exceedance on `Fin 4 → ZMod 3` at
   `t = 2` (`InformationTheory.wordTIntersecting_full_gt_witness_fin_four_zmod_three`).

## Main results

- `InformationTheory.card_le_pow_sub_of_isWordTIntersecting_full`: Frankl–Tokushige /
  Ahlswede–Khachatrian full-weight word $t$-intersection upper bound.
- `InformationTheory.exists_isWordTIntersecting_full_gt_pow_sub`: Frankl–Füredi /
  Ahlswede–Khachatrian sharpness ball exceeding `(q - 1) ^ (n - t)` for `3 ≤ q ≤ t + 1`.
- `InformationTheory.wordTIntersecting_full_gt_witness_fin_four_zmod_three`: concrete
  `[Nontrivial]` exceedance witness on `Fin 4 → ZMod 3`.

## References

- P. Frankl and N. Tokushige, *The Erdős–Ko–Rado Theorem for Integer Sequences*, Combinatorica
  **19** (1999), no. 1, 55–63, `doi:10.1007/s004930050045`.
- P. Frankl and N. Tokushige, *Weighted multiply intersecting families*, Studia Sci. Math. Hungar.
  **40** (2003), no. 3, 287–291, `doi:10.1556/sscmath.40.2003.3.2`.
- R. Ahlswede and L. H. Khachatrian, *The Diametric Theorem in Hamming Spaces—Optimal Anticodes*,
  Adv. in Appl. Math. **20** (1998), no. 4, 429–449, `doi:10.1006/aama.1998.0588`.
- F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Math. Library 16, North-Holland, 1977, `ISBN 0-444-85193-3`,
  `doi:10.1016/s0924-6509(08)x7030-8`.
- J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed.,
  Springer-Verlag, 1999, `ISBN 978-0-387-98585-5`, `doi:10.1007/978-1-4757-6568-7`.
* Xuan Wang, Tuvi Etzion, Denis Krotov, Minjia Shi, *Maximum Size $t$-Intersecting Families and
  Anticodes*, arXiv:2503.15116 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset Function TauCeti

namespace InformationTheory

/-! ### 1. Compression-iteration and slice helpers -/

section CompressionHelpers

private def targetCoordSet {ι α : Type*} [Fintype ι] [DecidableEq α]
    (a : α) (x : ι → α) : Finset ι :=
  Finset.univ.filter fun i : ι ↦ x i = a

private lemma exists_ne_zero_of_one_lt_card {α : Type*} [Fintype α] [Zero α]
    (hq : 1 < Fintype.card α) : ∃ c : α, c ≠ 0 := by
  classical
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hq
  exact if ha0 : a = 0 then ⟨b, ha0 ▸ hab.symm⟩ else ⟨a, ha0⟩

private noncomputable def nonTargetCount {ι α : Type*} [Fintype ι] [Zero α] [DecidableEq α]
    (a : α) (F : Finset (ι → α)) : ℕ :=
  ∑ x ∈ F, (Finset.univ.filter fun j : ι ↦ x j ≠ 0 ∧ x j ≠ a).card

private lemma nonTargetCount_valueCompress_lt {ι α : Type*} [Fintype ι] [DecidableEq ι] [Zero α]
    [DecidableEq α] {i : ι} {b a : α} (hb : b ≠ 0) (hba : b ≠ a) {F : Finset (ι → α)}
    (hne : valueCompress i b a F ≠ F) :
    nonTargetCount a (valueCompress i b a F) < nonTargetCount a F := by
  let φ : (ι → α) → ℕ := fun x ↦ (Finset.univ.filter fun j : ι ↦ x j ≠ 0 ∧ x j ≠ a).card
  have hsum : nonTargetCount a (valueCompress i b a F) = ∑ x ∈ F, φ
      (if x i = b ∧ Function.update x i a ∉ F then Function.update x i a else x) :=
    sum_valueCompress i b a F φ
  have hle : ∀ x ∈ F, φ (if x i = b ∧ Function.update x i a ∉ F then
      Function.update x i a else x) ≤ φ x := fun x _ ↦ by
    split_ifs with h
    · refine card_le_card fun j hj ↦ ?_
      rw [mem_filter] at hj ⊢
      by_cases hji : j = i
      · simp [hji] at hj
      · simpa [Function.update_of_ne hji] using hj
    · exact le_rfl
  obtain ⟨x₀, hx₀, hxi, hupd⟩ := exists_mem_of_valueCompress_ne hne
  have hlt : φ (if x₀ i = b ∧ Function.update x₀ i a ∉ F then Function.update x₀ i a else x₀) <
      φ x₀ := by
    simp only [hxi, hupd, not_false_eq_true, and_self, ↓reduceIte]
    have hmem : i ∈ Finset.univ.filter (fun j : ι ↦ x₀ j ≠ 0 ∧ x₀ j ≠ a) :=
      mem_filter.mpr ⟨mem_univ i, hxi ▸ hb, hxi ▸ hba⟩
    have herase : (Finset.univ.filter fun j : ι ↦
        Function.update x₀ i a j ≠ 0 ∧ Function.update x₀ i a j ≠ a) =
        (Finset.univ.filter fun j : ι ↦ x₀ j ≠ 0 ∧ x₀ j ≠ a).erase i := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_erase]
      by_cases hji : j = i <;> simp [hji]
    change (Finset.univ.filter fun j : ι ↦
      Function.update x₀ i a j ≠ 0 ∧ Function.update x₀ i a j ≠ a).card < φ x₀
    rw [herase]
    exact card_erase_lt_of_mem hmem
  rw [hsum]
  exact Finset.sum_lt_sum hle ⟨x₀, hx₀, hlt⟩

private lemma update_mem_of_forall_valueCompress_eq {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Zero α] [DecidableEq α] (a : α) {F : Finset (ι → α)}
    (hcomp : ∀ (i : ι) (b : α), b ≠ 0 → b ≠ a → valueCompress i b a F = F) :
    ∀ x ∈ F, ∀ i : ι, x i ≠ 0 → Function.update x i a ∈ F := by
  intro x hx i hxi
  by_cases hxa : x i = a
  · rwa [Function.update_eq_self_iff.mpr hxa.symm]
  · by_contra hnot
    have hmem : Function.update x i a ∈ valueCompress i (x i) a F := by
      rw [valueCompress_def, mem_image]
      exact ⟨x, hx, by simp [hnot]⟩
    rw [hcomp i (x i) hxi hxa] at hmem
    exact hnot hmem

private lemma ite_mem_of_compressed {ι α : Type*} [DecidableEq ι] [Zero α] {a : α}
    {F : Finset (ι → α)} (hcomp : ∀ x ∈ F, ∀ i : ι, x i ≠ 0 → Function.update x i a ∈ F)
    {S : Finset ι} {x : ι → α} (hx : x ∈ F) (hxS : ∀ i ∈ S, x i ≠ 0) :
    (fun i ↦ if i ∈ S then a else x i) ∈ F := by
  induction S using Finset.induction with
  | empty => simpa using hx
  | @insert j S hjS ih =>
    have hjx : x j ≠ 0 := hxS j (mem_insert_self j S)
    have hprev := ih fun i hi ↦ hxS i (mem_insert_of_mem hi)
    have hupd : Function.update (fun i ↦ if i ∈ S then a else x i) j a =
        fun i ↦ if i ∈ insert j S then a else x i := by
      ext i; by_cases hi : i = j <;> simp [Function.update_of_ne, hi]
    rw [← hupd]
    exact hcomp _ hprev j (by simpa [hjS] using hjx)

private lemma exists_compressed_wordTIntersecting {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Zero α] [DecidableEq α] (a : α) (ha : a ≠ 0) (F : Finset (ι → α)) {k t : ℕ}
    (hFk : F ⊆ weightShell ι α k) (hFt : IsWordTIntersecting F t) :
    ∃ G : Finset (ι → α), #G = #F ∧ G ⊆ weightShell ι α k ∧ IsWordTIntersecting G t ∧
      ∀ x ∈ G, ∀ i : ι, x i ≠ 0 → Function.update x i a ∈ G := by
  let w := nonTargetCount a F
  have hw : nonTargetCount a F = w := rfl
  clear_value w
  induction w using Nat.strong_induction_on generalizing F with
  | ind w ih =>
    by_cases hcomp : ∀ (i : ι) (b : α), b ≠ 0 → b ≠ a → valueCompress i b a F = F
    · exact ⟨F, rfl, hFk, hFt, update_mem_of_forall_valueCompress_eq a hcomp⟩
    · push Not at hcomp
      obtain ⟨i, b, hb0, hba, hne⟩ := hcomp
      have hlt : nonTargetCount a (valueCompress i b a F) < w :=
        hw ▸ nonTargetCount_valueCompress_lt hb0 hba hne
      obtain ⟨G, hGcard, hGsub, hGint, hGcomp⟩ := ih _ hlt (valueCompress i b a F)
        (subset_weightShell_valueCompress hb0 ha hFk)
        (isWordTIntersecting_valueCompress i hb0 ha hFt) rfl
      exact ⟨G, hGcard.trans (card_valueCompress i b a F), hGsub, hGint, hGcomp⟩

private lemma compressed_oneSet_isTIntersecting {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Zero α] [DecidableEq α] {a : α} (ha : a ≠ 0) {G : Finset (ι → α)} {t : ℕ}
    (hGint : IsWordTIntersecting G t)
    (hGcomp : ∀ x ∈ G, ∀ i : ι, x i ≠ 0 → Function.update x i a ∈ G) :
    ((G.image (targetCoordSet a) : Finset (Finset ι)) : Set (Finset ι)).IsTIntersecting t := by
  intro X hX Y hY
  obtain ⟨x, hx, rfl⟩ := mem_image.mp (mem_coe.mp hX)
  obtain ⟨y, hy, rfl⟩ := mem_image.mp (mem_coe.mp hY)
  let S : Finset ι := Finset.univ.filter fun i : ι ↦ x i = y i ∧ x i ≠ a ∧ x i ≠ 0
  have hx' : (fun i ↦ if i ∈ S then a else x i) ∈ G :=
    ite_mem_of_compressed hGcomp hx fun i hi ↦ (mem_filter.mp hi).2.2.2
  have hagree : nonzeroAgreeCount (fun i ↦ if i ∈ S then a else x i) y =
      #(targetCoordSet a x ∩ targetCoordSet a y) := by
    rw [nonzeroAgreeCount_def]; congr 1; ext i
    simp only [S, targetCoordSet, mem_filter, mem_univ, true_and, mem_inter]
    by_cases hiS : x i = y i ∧ x i ≠ a ∧ x i ≠ 0
    · simp only [eq_true hiS, ↓reduceIte]
      exact ⟨fun h ↦ absurd h.1.symm (hiS.1 ▸ hiS.2.1), fun h ↦ absurd h.1 hiS.2.1⟩
    · simp only [eq_false hiS, ↓reduceIte]
      by_cases hxa : x i = a
      · by_cases hya : y i = a
        · simp [hxa, hya, ha]
        · simp [hxa, hya, Ne.symm hya]
      · by_cases hx0 : x i = 0
        · simp only [hx0, ne_self_iff_false, and_false, false_iff, not_and]
          exact fun hx0a _ ↦ hxa (hx0.symm ▸ hx0a)
        · have hne : x i ≠ y i := fun h ↦ hiS ⟨h, hxa, hx0⟩
          simp [hxa, hne]
  rw [← hagree]
  exact isWordTIntersecting_iff.mp hGint _ hx' y hy

private lemma card_filter_oneSet_eq_le {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [Zero α] [DecidableEq α] {a : α} (ha : a ≠ 0) {G : Finset (ι → α)} {k : ℕ}
    (hGk : G ⊆ weightShell ι α k) (A : Finset ι) :
    #(G.filter fun x : ι → α ↦ targetCoordSet a x = A) ≤
      (Fintype.card ι - #A).choose (k - #A) * (Fintype.card α - 2) ^ (k - #A) := by
  let R := {i : ι // i ∉ A}
  let E : Finset α := (Finset.univ.erase 0).erase a
  let WR : Finset (R → α) := (Finset.univ : Finset (R → α)).filter fun f ↦
    (Finset.univ.filter fun r : R ↦ f r ≠ 0).card = k - #A ∧ ∀ r, f r ≠ 0 → f r ∈ E
  let restMap : (ι → α) → (R → α) := fun x r ↦ x r.val
  have hinj : Set.InjOn restMap ((G.filter fun x ↦ targetCoordSet a x = A) : Set (ι → α)) :=
    fun x hx y hy hxy ↦ by
      rw [mem_coe, mem_filter] at hx hy
      ext i
      by_cases hi : i ∈ A
      · have hxi : i ∈ targetCoordSet a x := hx.2.symm ▸ hi
        have hyi : i ∈ targetCoordSet a y := hy.2.symm ▸ hi
        exact ((mem_filter.mp hxi).2).trans ((mem_filter.mp hyi).2).symm
      · exact congrFun hxy ⟨i, hi⟩
  have himg_sub : (G.filter fun x ↦ targetCoordSet a x = A).image restMap ⊆ WR := fun f hf ↦ by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hf
    rw [mem_filter] at hx
    rw [mem_filter]
    have hxA : ∀ i ∈ A, x i ≠ 0 := fun i hi ↦ by
      have hxi : i ∈ targetCoordSet a x := hx.2.symm ▸ hi
      exact (mem_filter.mp hxi).2 ▸ ha
    have hwt := hammingNorm_eq_card_add_compl hxA
    rw [(mem_weightShell _ _).mp (hGk hx.1)] at hwt
    refine ⟨mem_univ _, ?_, fun r hr ↦ mem_erase.mpr ⟨fun hxa ↦ r.property ?_, ?_⟩⟩
    · dsimp only [restMap, R] at hwt ⊢
      omega
    · have hr1 : r.val ∈ targetCoordSet a x := mem_filter.mpr ⟨mem_univ _, hxa⟩
      rw [hx.2] at hr1
      exact hr1
    · exact mem_erase.mpr ⟨hr, mem_univ _⟩
  have hcardR : Fintype.card R = Fintype.card ι - #A := by
    dsimp only [R]
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have hE0 : (0 : α) ∉ E := fun h ↦ notMem_erase 0 _ (mem_of_mem_erase h)
  have hEcard : #E = Fintype.card α - 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ha, mem_univ _⟩), card_erase_of_mem (mem_univ _),
      card_univ]
    omega
  calc #(G.filter fun x ↦ targetCoordSet a x = A)
      = #((G.filter fun x ↦ targetCoordSet a x = A).image restMap) :=
          (card_image_of_injOn hinj).symm
    _ ≤ #WR := card_le_card himg_sub
    _ = (Fintype.card ι - #A).choose (k - #A) * (Fintype.card α - 2) ^ (k - #A) := by
        simpa [WR, hcardR, hEcard] using card_filter_fun_weight_subset (R := R) E hE0 (k - #A)

end CompressionHelpers

/-! ### 2. Full-weight (`k = n`) nonzero `t`-intersection dichotomy -/

section FullWeight

private lemma fullWeight_le_one_of_card_le_two {ι α : Type*} [Fintype ι] [Fintype α] [Zero α]
    {F : Finset (ι → α)} {t : ℕ}
    (hfull : ∀ x ∈ F, ∀ i : ι, x i ≠ 0) (htn : t ≤ Fintype.card ι)
    (hq : Fintype.card α ≤ 2) :
    #F ≤ (Fintype.card α - 1) ^ (Fintype.card ι - t) := by
  classical
  have hcard1 : #F ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
    ext i
    by_contra hne
    have hcard3 : ({0, x i, y i} : Finset α).card = 3 := by
      rw [card_insert_of_notMem (by simp [(hfull x hx i).symm, (hfull y hy i).symm]),
        card_insert_of_notMem (by simpa using hne), card_singleton]
    have h3 : 3 ≤ Fintype.card α := hcard3 ▸ card_le_univ _
    omega
  rcases Nat.eq_or_lt_of_le (Fintype.card_pos_iff.mpr ⟨0⟩ : 1 ≤ Fintype.card α) with hq1 | _
  · rcases Nat.eq_zero_or_pos (Fintype.card ι) with hn0 | hn_pos
    · rcases Nat.eq_zero_or_pos t with rfl | _
      · simpa [← hq1, hn0] using hcard1
      · omega
    · obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hn_pos
      rcases F.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
      · simp
      · have h2 : 2 ≤ Fintype.card α :=
          Fintype.one_lt_card_iff.mpr ⟨0, x₀ i₀, (hfull x₀ hx₀ i₀).symm⟩
        omega
  · have : Fintype.card α = 2 := by omega
    simpa [this] using hcard1

private lemma fullWeight_le_of_add_two_le_card {ι α : Type*} [Fintype ι] [Fintype α] [Zero α]
    [DecidableEq α] {F : Finset (ι → α)} {t : ℕ}
    (hFull : F ⊆ weightShell ι α (Fintype.card ι)) (hFt : IsWordTIntersecting F t)
    (htq : t + 2 ≤ Fintype.card α) :
    #F ≤ (Fintype.card α - 1) ^ (Fintype.card ι - t) := by
  classical
  set n := Fintype.card ι
  set q := Fintype.card α
  obtain ⟨a₀, ha₀⟩ := exists_ne_zero_of_one_lt_card (α := α) (by omega)
  obtain ⟨G, hGcard, hGsub, hGint, hGcomp⟩ :=
    exists_compressed_wordTIntersecting a₀ ha₀ F hFull hFt
  rw [← hGcard]
  let ℱ₁ : Finset (Finset ι) := G.image (targetCoordSet a₀)
  have hℱ₁_int : (ℱ₁ : Set (Finset ι)).IsTIntersecting t :=
    compressed_oneSet_isTIntersecting ha₀ hGint hGcomp
  have hpart : #G = ∑ A ∈ ℱ₁, #(G.filter fun x ↦ targetCoordSet a₀ x = A) := by
    rw [← card_biUnion]
    · congr 1; ext x; simp only [mem_biUnion, mem_filter, ℱ₁, mem_image]
      exact ⟨fun hx ↦ ⟨targetCoordSet a₀ x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
    · intro A _ B _ hne
      exact Finset.disjoint_left.mpr fun x h₁ h₂ ↦
        hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
  have hfib : ∀ A ∈ ℱ₁, #(G.filter fun x ↦ targetCoordSet a₀ x = A) ≤ ((q - 1) - 1) ^ (n - #A) :=
    fun A _ ↦ by
      have hle := card_filter_oneSet_eq_le ha₀ hGsub A
      rw [Nat.choose_self, one_mul] at hle
      simpa [n, q, Nat.sub_sub] using hle
  rw [hpart]
  exact (sum_le_sum hfib).trans (Finset.sum_sub_pow_le_of_isTIntersecting (by omega) hℱ₁_int)

private lemma fullWeight_le_of_le_succ {ι α : Type*} [Fintype ι] [Fintype α] [Zero α]
    [DecidableEq α] {F : Finset (ι → α)} {t : ℕ}
    (hFull : F ⊆ weightShell ι α (Fintype.card ι)) (hFt : IsWordTIntersecting F t)
    (hfull : ∀ x ∈ F, ∀ i : ι, x i ≠ 0) (htn : t ≤ Fintype.card ι)
    (hnt1 : Fintype.card ι ≤ t + 1) (hgt : 2 < Fintype.card α) :
    #F ≤ (Fintype.card α - 1) ^ (Fintype.card ι - t) := by
  classical
  have hFt' := isWordTIntersecting_iff.mp hFt
  rcases eq_or_lt_of_le htn with hnt | htn_lt
  · have hcard1 : #F ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
      have ha := hFt' x hx y hy
      rw [nonzeroAgreeCount_def] at ha
      have hcard_ge : Fintype.card ι ≤ (Finset.univ.filter fun i : ι ↦ x i = y i ∧ x i ≠ 0).card :=
        by omega
      have hall := eq_univ_of_card _ (le_antisymm (card_le_univ _) hcard_ge)
      ext i
      have hi' : i ∈ Finset.univ.filter fun j : ι ↦ x j = y j ∧ x j ≠ 0 := by
        rw [hall]; exact mem_univ i
      exact (mem_filter.mp hi').2.1
    simpa [← hnt] using hcard1
  · by_cases hcard1 : #F ≤ 1
    · exact hcard1.trans (Nat.one_le_pow _ _ (by omega))
    · push Not at hcard1
      obtain ⟨x₁, hx₁, x₂, hx₂, hx₁₂⟩ := one_lt_card.mp hcard1
      have hdist_le : ∀ x ∈ F, ∀ y ∈ F, hammingDist x y ≤ 1 := fun x hx y hy ↦ by
        have hdec := hammingDist_add_card_commonSupport_add_nonzeroAgreeCount x y
        have hwx := (mem_weightShell _ _).mp (hFull hx)
        have hwy := (mem_weightShell _ _).mp (hFull hy)
        have hagree := hFt' x hx y hy
        have hcs : (Finset.univ.filter fun i : ι ↦ x i ≠ 0 ∧ y i ≠ 0) = Finset.univ :=
          filter_true_of_mem fun i _ ↦ ⟨hfull x hx i, hfull y hy i⟩
        rw [hcs, card_univ] at hdec
        omega
      have hsub : ∀ i : ι, x₁ i ≠ x₂ i → ∀ z ∈ F, ∀ j ≠ i, z j = x₁ j := by
        intro i₀ hi₀ z hz j hj
        have hdist12 : hammingDist x₁ x₂ = 1 :=
          le_antisymm (hdist_le x₁ hx₁ x₂ hx₂) (hammingDist_pos.mpr hx₁₂)
        have hf12 : (Finset.univ.filter fun k : ι ↦ x₁ k ≠ x₂ k) = {i₀} :=
          ((Finset.eq_of_subset_of_card_le
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ i₀, hi₀⟩))
            (by rw [card_singleton]; exact hdist12.le)) : ({i₀} : Finset ι) = _).symm
        have hx12_j : x₁ j = x₂ j := by
          by_contra hne
          have hmem : j ∈ Finset.univ.filter (fun k : ι ↦ x₁ k ≠ x₂ k) :=
            mem_filter.mpr ⟨mem_univ _, hne⟩
          rw [hf12, mem_singleton] at hmem; exact hj hmem
        have hdist_pair : ∀ y ∈ F, z j ≠ y j → z i₀ ≠ y i₀ → False := fun y hy hzj' hzi₀' ↦ by
          have hsub2 : ({j, i₀} : Finset ι) ⊆ Finset.univ.filter fun k : ι ↦ z k ≠ y k := by
            intro k hk
            rcases mem_insert.mp hk with rfl | hk'
            · exact mem_filter.mpr ⟨mem_univ _, hzj'⟩
            · rw [mem_singleton.mp hk']; exact mem_filter.mpr ⟨mem_univ _, hzi₀'⟩
          have hc2 := (card_pair hj).symm ▸ card_le_card hsub2
          have hd := hdist_le z hz y hy
          rw [hammingDist] at hd
          omega
        by_contra hzj
        have hzi₀ : z i₀ = x₁ i₀ := by
          by_contra hne
          exact hdist_pair x₁ hx₁ hzj hne
        exact hdist_pair x₂ hx₂ (by rwa [← hx12_j]) (by rwa [hzi₀])
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx₁₂
      have hinj : Set.InjOn (fun z : ι → α ↦ z i₀) (F : Set (ι → α)) :=
        fun z₁ hz₁ z₂ hz₂ heq ↦ funext fun j ↦
          if hj : j = i₀ then hj ▸ heq
          else (hsub i₀ hi₀ z₁ (mem_coe.mp hz₁) j hj).trans
            (hsub i₀ hi₀ z₂ (mem_coe.mp hz₂) j hj).symm
      have himg : F.image (fun z : ι → α ↦ z i₀) ⊆ Finset.univ.erase (0 : α) := fun a ha ↦ by
        obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
        exact mem_erase.mpr ⟨hfull z hz i₀, mem_univ _⟩
      calc #F = #(F.image fun z : ι → α ↦ z i₀) := (card_image_of_injOn hinj).symm
        _ ≤ #(Finset.univ.erase (0 : α)) := card_le_card himg
        _ = Fintype.card α - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ]
        _ = (Fintype.card α - 1) ^ (Fintype.card ι - t) := by
            rw [show Fintype.card ι - t = 1 by omega, pow_one]

/-- **Full-Weight (`k = n`) Nonzero `t`-Intersection Bound**:
for any word `t`-intersecting code `F ⊆ weightShell ι α (Fintype.card ι)` (nowhere-zero words,
after Frankl–Tokushige and Ahlswede–Khachatrian),
`#F ≤ (Fintype.card α - 1) ^ (Fintype.card ι - t)` holds whenever
`t ≤ 1 ∨ Fintype.card α ≤ 2 ∨ Fintype.card ι ≤ t + 1 ∨ t + 2 ≤ Fintype.card α`. -/
theorem card_le_pow_sub_of_isWordTIntersecting_full {ι α : Type*} [Fintype ι] [Fintype α] [Zero α]
    [DecidableEq α] {F : Finset (ι → α)} {t : ℕ}
    (hFull : F ⊆ weightShell ι α (Fintype.card ι)) (hFt : IsWordTIntersecting F t)
    (hcond : t ≤ 1 ∨ Fintype.card α ≤ 2 ∨ Fintype.card ι ≤ t + 1 ∨ t + 2 ≤ Fintype.card α) :
    #F ≤ (Fintype.card α - 1) ^ (Fintype.card ι - t) := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hx₀n : hammingNorm x₀ = Fintype.card ι := (mem_weightShell _ _).mp (hFull hx₀)
  have htn : t ≤ Fintype.card ι :=
    (isWordTIntersecting_iff.mp hFt x₀ hx₀ x₀ hx₀).trans (by rw [nonzeroAgreeCount_self, hx₀n])
  have hfull : ∀ x ∈ F, ∀ i : ι, x i ≠ 0 := fun x hx i ↦ by
    have hcard : (Finset.univ.filter fun j : ι ↦ x j ≠ 0).card = Fintype.card ι :=
      (mem_weightShell _ _).mp (hFull hx)
    have hi : i ∈ Finset.univ.filter fun j : ι ↦ x j ≠ 0 := by
      rw [eq_univ_of_card _ hcard]; exact mem_univ i
    exact (mem_filter.mp hi).2
  rcases hcond with ht1 | hq2 | hnt1 | ht2q
  · rcases Nat.eq_zero_or_pos t with rfl | _
    · have hsub : F ⊆ Fintype.piFinset fun _ : ι ↦ Finset.univ.erase (0 : α) := fun x hx ↦ by
        rw [Fintype.mem_piFinset]; exact fun i ↦ mem_erase.mpr ⟨hfull x hx i, mem_univ _⟩
      simpa using (card_le_card hsub).trans_eq (by simp [Fintype.card_piFinset])
    · have : t = 1 := by omega
      subst this
      rcases le_or_gt (Fintype.card α) 2 with hle | hgt
      · exact fullWeight_le_one_of_card_le_two hfull htn hle
      · exact fullWeight_le_of_add_two_le_card hFull hFt (by omega)
  · exact fullWeight_le_one_of_card_le_two hfull htn hq2
  · rcases le_or_gt (Fintype.card α) 2 with hle | hgt
    · exact fullWeight_le_one_of_card_le_two hfull htn hle
    · exact fullWeight_le_of_le_succ hFull hFt hfull htn hnt1 hgt
  · exact fullWeight_le_of_add_two_le_card hFull hFt ht2q

private noncomputable def akFullBall {ι α : Type*} [Fintype ι] [Fintype α] [Zero α]
    [DecidableEq α] (X : Finset ι) (a₁ : α) (t : ℕ) : Finset (ι → α) :=
  (weightShell ι α (Fintype.card ι)).filter fun x ↦ t + 1 ≤ (X.filter fun i ↦ x i = a₁).card

private lemma isWordTIntersecting_akFullBall {ι α : Type*} [Fintype ι] [Fintype α] [Zero α]
    [DecidableEq α] {X : Finset ι} {a₁ : α} {t : ℕ} (ha₁ : a₁ ≠ 0) (hX : #X = t + 2) :
    IsWordTIntersecting (akFullBall (α := α) X a₁ t) t := by
  classical
  rw [isWordTIntersecting_iff]
  intro x hx y hy
  have hxF := mem_filter.mp hx
  have hyF := mem_filter.mp hy
  let Ax := X.filter fun i ↦ x i = a₁
  let Ay := X.filter fun i ↦ y i = a₁
  have hxAx : t + 1 ≤ #Ax := hxF.2
  have hyAy : t + 1 ≤ #Ay := hyF.2
  have hunion : #(Ax ∪ Ay) ≤ t + 2 :=
    (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans_eq hX
  have hinter := card_union_add_card_inter Ax Ay
  have hsub : Ax ∩ Ay ⊆ Finset.univ.filter fun i : ι ↦ x i = y i ∧ x i ≠ 0 := fun i hi ↦ by
    rw [mem_inter] at hi
    have h1 := (mem_filter.mp hi.1).2
    have h2 := (mem_filter.mp hi.2).2
    exact mem_filter.mpr ⟨mem_univ _, h1.trans h2.symm, h1.symm ▸ ha₁⟩
  rw [nonzeroAgreeCount_def]
  exact (by omega : t ≤ #(Ax ∩ Ay)).trans (card_le_card hsub)

private lemma card_akFullBall {ι α : Type*} [Fintype ι] [Fintype α] [Zero α] [DecidableEq α]
    {X : Finset ι} {a₁ : α} {t : ℕ} (ha₁ : a₁ ≠ 0) (hq2 : 2 ≤ Fintype.card α)
    (hX : #X = t + 2) :
    #(akFullBall (α := α) X a₁ t) =
      (1 + (t + 2) * (Fintype.card α - 2)) * (Fintype.card α - 1) ^ (Fintype.card ι - (t + 2)) := by
  classical
  set n := Fintype.card ι
  set q := Fintype.card α
  let NZC : Finset ({i : ι // i ∉ X} → α) := Fintype.piFinset fun _ ↦ Finset.univ.erase (0 : α)
  let F_top : Finset (X → α) := {fun _ ↦ a₁}
  let F_one : Finset (X → α) :=
    (X ×ˢ (Finset.univ.erase (0 : α)).erase a₁).image
      fun p j ↦ if j.val = p.1 then p.2 else a₁
  have hinj_one : Set.InjOn (fun p : ι × α ↦ fun j : X ↦ if j.val = p.1 then p.2 else a₁)
      ((X ×ˢ (Finset.univ.erase (0 : α)).erase a₁ : Finset (ι × α)) : Set (ι × α)) := by
    rintro ⟨i₁, b₁⟩ hp₁ ⟨i₂, b₂⟩ hp₂ heq
    rw [mem_coe, mem_product, mem_erase, mem_erase] at hp₁ hp₂
    by_cases hi : i₁ = i₂
    · subst hi
      have hval := congrFun heq ⟨i₁, hp₁.1⟩
      simp only [↓reduceIte] at hval
      exact Prod.ext rfl hval
    · have hval := congrFun heq ⟨i₁, hp₁.1⟩
      simp only [↓reduceIte, hi] at hval
      exact absurd hval hp₁.2.1
  have hcard_one : #F_one = (t + 2) * (q - 2) := by
    rw [card_image_of_injOn hinj_one, card_product, hX,
      card_erase_of_mem (mem_erase.mpr ⟨ha₁, mem_univ _⟩), card_erase_of_mem (mem_univ _),
      card_univ]
    rw [show Fintype.card α - 1 - 1 = q - 2 by omega]
  have hdisj : Disjoint F_top F_one := Finset.disjoint_left.mpr fun f hf1 hf2 ↦ by
    rw [mem_singleton.mp hf1] at hf2
    obtain ⟨⟨i, b⟩, hp, hEq⟩ := mem_image.mp hf2
    rw [mem_product, mem_erase, mem_erase] at hp
    have hval := congrFun hEq ⟨i, hp.1⟩
    simp only [↓reduceIte] at hval
    exact hp.2.1 hval
  have hbij : #(akFullBall (α := α) X a₁ t) = #((F_top ∪ F_one) ×ˢ NZC) := by
    refine Finset.card_bij'
      (fun x _ ↦ (fun i : X ↦ x i.val, fun i : {i : ι // i ∉ X} ↦ x i.val))
      (fun p _ i ↦ if hi : i ∈ X then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩) ?_ ?_ ?_ ?_
    · intro x hx
      rw [akFullBall, mem_filter, mem_weightShell] at hx
      have hxfull : ∀ i : ι, x i ≠ 0 := fun i ↦ by
        have hi : i ∈ Finset.univ.filter fun j : ι ↦ x j ≠ 0 := by
          rw [eq_univ_of_card _ hx.1]; exact mem_univ i
        exact (mem_filter.mp hi).2
      rw [mem_product, mem_union, Fintype.mem_piFinset]
      refine ⟨?_, fun i ↦ mem_erase.mpr ⟨hxfull i.val, mem_univ _⟩⟩
      have hXcard := card_filter_add_card_filter_not (s := X) (fun i ↦ x i = a₁)
      rw [hX] at hXcard
      rcases Nat.eq_zero_or_pos (X.filter fun i ↦ ¬ x i = a₁).card with h0 | _
      · left; rw [mem_singleton]; ext ⟨i, hi⟩
        by_contra hne
        exact notMem_empty i ((card_eq_zero.mp h0) ▸ mem_filter.mpr ⟨hi, hne⟩)
      · right
        obtain ⟨i₀, hi₀⟩ :=
          card_eq_one.mp (by have := hx.2; omega : (X.filter fun i ↦ ¬ x i = a₁).card = 1)
        have hi₀_mem := hi₀ ▸ mem_singleton_self i₀
        rw [mem_image]
        refine ⟨(i₀, x i₀), mem_product.mpr ⟨(mem_filter.mp hi₀_mem).1,
          mem_erase.mpr ⟨(mem_filter.mp hi₀_mem).2,
            mem_erase.mpr ⟨hxfull i₀, mem_univ _⟩⟩⟩, ?_⟩
        ext ⟨j, hj⟩
        by_cases hji : j = i₀
        · subst hji; simp
        · simp only [hji, ↓reduceIte]
          by_contra hne
          have hmem : j ∈ X.filter fun i ↦ ¬ x i = a₁ := mem_filter.mpr ⟨hj, Ne.symm hne⟩
          rw [hi₀, mem_singleton] at hmem; exact hji hmem
    · intro p hp
      rw [mem_product, mem_union, Fintype.mem_piFinset] at hp
      rw [akFullBall, mem_filter, mem_weightShell]
      let f : ι → α := fun i ↦ if hi : i ∈ X then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
      have hfX : ∀ i : X, f i.val ≠ 0 ∧ (t + 1 ≤ (X.filter fun j ↦ f j = a₁).card) := by
        rcases hp.1 with hp_top | hp_one
        · have hp1 : p.1 = fun _ ↦ a₁ := mem_singleton.mp hp_top
          intro i; refine ⟨by simp [f, i.property, hp1, ha₁], ?_⟩
          have hsub : (X.filter fun j ↦ f j = a₁) = X :=
            filter_true_of_mem fun j hj ↦ by simp [f, hj, hp1]
          rw [hsub, hX]; omega
        · obtain ⟨⟨i₀, b⟩, hpb, hp_eq⟩ := mem_image.mp hp_one
          rw [mem_product, mem_erase, mem_erase] at hpb
          have hcount : X.filter (fun j ↦ f j = a₁) = X.erase i₀ := by
            ext j; simp only [mem_filter, mem_erase]
            refine ⟨fun ⟨hjX, hj⟩ ↦ ⟨fun hji ↦ ?_, hjX⟩, fun ⟨hji, hjX⟩ ↦ ⟨hjX, ?_⟩⟩
            · subst hji
              have hval := congrFun hp_eq ⟨j, hjX⟩
              simp only [↓reduceIte] at hval
              simp only [f, dite_eq_left_of_eq_true (eq_true hjX), ← hval] at hj
              exact hpb.2.1 hj
            · have hval := congrFun hp_eq ⟨j, hjX⟩
              simp only [hji, ↓reduceIte] at hval
              simp only [f, dite_eq_left_of_eq_true (eq_true hjX), ← hval]
          intro i
          refine ⟨?_, by rw [hcount, card_erase_of_mem hpb.1, hX]; omega⟩
          simp only [f, dite_eq_left_of_eq_true (eq_true i.property), ← hp_eq]
          by_cases hi : i.val = i₀
          · simp [hi, hpb.2.2.1]
          · simp [hi, ha₁]
      have hf_nz : ∀ i : ι, f i ≠ 0 := fun i ↦ by
        by_cases hi : i ∈ X
        · exact (hfX ⟨i, hi⟩).1
        · simp only [f, dite_eq_right_of_eq_false (eq_false hi)]
          exact (mem_erase.mp (hp.2 ⟨i, hi⟩)).1
      refine ⟨?_, ?_⟩
      · have hall : (Finset.univ.filter fun i : ι ↦ f i ≠ 0) = Finset.univ :=
          filter_true_of_mem fun i _ ↦ hf_nz i
        rw [hammingNorm, hall, card_univ]
      · obtain ⟨iX, hiX⟩ := card_pos.mp (by omega : 0 < #X)
        exact (hfX ⟨iX, hiX⟩).2
    · intro x _; ext i; by_cases hi : i ∈ X <;> simp [hi]
    · intro p _; ext1 <;> funext i <;> simp [i.property]
  have hNZC : #NZC = (q - 1) ^ (n - (t + 2)) := by
    rw [Fintype.card_piFinset, prod_const, card_univ, card_erase_of_mem (mem_univ _), card_univ,
      show Fintype.card {i : ι // i ∉ X} = n - (t + 2) from by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, hX]]
  rw [hbij, card_product, card_union_of_disjoint hdisj, card_singleton, hcard_one, hNZC]

/-- **Sharpness Witness for `card_le_pow_sub_of_isWordTIntersecting_full`**: whenever `2 ≤ t`,
`3 ≤ Fintype.card α ≤ t + 1`, and `t + 2 ≤ Fintype.card ι`, there exists a full-weight
word `t`-intersecting code `F ⊆ weightShell ι α (Fintype.card ι)` strictly exceeding
`(Fintype.card α - 1) ^ (Fintype.card ι - t)`. -/
theorem exists_isWordTIntersecting_full_gt_pow_sub {ι α : Type*} [Fintype ι] [Fintype α] [Zero α]
    [DecidableEq α] {t : ℕ} (ht : 2 ≤ t) (hq3 : 3 ≤ Fintype.card α)
    (hqt : Fintype.card α ≤ t + 1) (htn : t + 2 ≤ Fintype.card ι) :
    ∃ F : Finset (ι → α), F ⊆ weightShell ι α (Fintype.card ι) ∧
      IsWordTIntersecting F t ∧
      (Fintype.card α - 1) ^ (Fintype.card ι - t) < #F := by
  classical
  set n := Fintype.card ι
  set q := Fintype.card α
  -- Step 1: Choose a `(t + 2)`-element coordinate set `X` and a nonzero symbol `a₁`.
  obtain ⟨X, -, hX⟩ := (Finset.univ : Finset ι).exists_subset_card_eq (by simpa using htn)
  obtain ⟨a₁, ha₁⟩ := exists_ne_zero_of_one_lt_card (α := α) (by omega)
  -- Step 2: Take the full-weight ball `akFullBall X a₁ t` and compare its cardinality.
  refine ⟨akFullBall X a₁ t, filter_subset _ _, isWordTIntersecting_akFullBall ha₁ hX, ?_⟩
  rw [card_akFullBall ha₁ (by omega) hX]
  have hpow_split : (q - 1) ^ (n - t) = (q - 1) ^ 2 * (q - 1) ^ (n - (t + 2)) := by
    rw [← pow_add, show 2 + (n - (t + 2)) = n - t by omega]
  have hpow_pos : 0 < (q - 1) ^ (n - (t + 2)) := pow_pos (by omega) _
  have hlt_coeff : (q - 1) ^ 2 < 1 + (t + 2) * (q - 2) := by
    rw [← Nat.sub_add_cancel ht]
    zify [show 1 ≤ q by omega, show 2 ≤ q by omega, ht]
    nlinarith
  rw [hpow_split]
  exact Nat.mul_lt_mul_of_pos_right hlt_coeff hpow_pos

end FullWeight

/-! ### 3. Concrete `[Nontrivial]` witness -/

section Witnesses

/-- Concrete `[Nontrivial]` witness on `Fin 4 → ZMod 3` (`t = 2, n = 4, q = 3`) showing full-weight
word `2`-intersection exceeding `(3 - 1) ^ (4 - 2) = 4`. -/
theorem wordTIntersecting_full_gt_witness_fin_four_zmod_three :
    Nontrivial (Fin 4 → ZMod 3) ∧
      ∃ F : Finset (Fin 4 → ZMod 3), F ⊆ weightShell (Fin 4) (ZMod 3) 4 ∧
        IsWordTIntersecting F 2 ∧ (Fintype.card (ZMod 3) - 1) ^ (4 - 2) < #F :=
  ⟨inferInstance, by
    simpa using exists_isWordTIntersecting_full_gt_pow_sub (ι := Fin 4) (α := ZMod 3)
      (t := 2) le_rfl (by decide) (by decide) (by decide)⟩

end Witnesses

end InformationTheory
