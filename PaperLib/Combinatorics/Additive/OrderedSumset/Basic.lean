module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProgressionFourier
public import PaperLib.Combinatorics.Additive.SubproductStabilizer
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Set-Indexed Sumsets, Ordered Arithmetic Progressions, and Nathanson's Theorem for `h • A`

This module provides foundational additive-combinatorics infrastructure for set-indexed sumsets,
restricted sumsets, arithmetic progressions in linearly ordered commutative additive groups, and
Nathanson's direct and inverse theorem for iterated sumsets `h • A`:

1. **Set-indexed sumsets and restricted sumsets (`Finset.setSumset`,
   `Finset.setRestrictedSumset`)**: definitions, membership, monotonicity, homomorphism and integer
   dilation equivariance, subset-sum characterizations of `A.val.subsumSet h`, negation symmetry,
   and complement symmetry `(A.card - h)` vs `h`.
2. **Ordered arithmetic progressions (`Finset.IsArithProgression`)**: small-cardinality base cases
   (`#I ≤ 2`), negation invariance, and gap-constancy characterizations via `Finset.orderEmbOfFin`.
3. **Nathanson's theorem for `h • A`**: `Finset.card_nsmul_ge_of_nonempty` and
   `Finset.isArithProgression_of_card_nsmul_eq`, together with `Finset.min'_nsmul` and
   `Finset.max'_nsmul`.

## Main declarations

* `Finset.setSumset`, `Finset.setRestrictedSumset`, `Finset.setSumset_def`,
  `Finset.setRestrictedSumset_def`, `Finset.mem_setSumset`, `Finset.mem_setRestrictedSumset`,
  `Finset.setSumset_image`, `Finset.setRestrictedSumset_image_of_injOn`,
  `Finset.setSumset_image_mul_int`, `Finset.setRestrictedSumset_image_mul_int`.
* `Finset.val_subsumSet_eq_image_powersetCard`, `Finset.mem_val_subsumSet_iff`,
  `Finset.val_subsumSet_neg`, `Finset.val_subsumSet_compl`, `Finset.card_val_subsumSet_compl`.
* `Finset.isArithProgression_of_card_le_two`, `Finset.isArithProgression_neg_iff`,
  `Finset.isArithProgression_iff_eq_image_range_min'`,
  `Finset.isArithProgression_iff_forall_gap_eq`, `Finset.Icc_int_eq_image_range`,
  `Finset.Icc_nat_eq_image_range`.
* `Finset.min'_nsmul`, `Finset.max'_nsmul`, `Finset.card_nsmul_ge_of_nonempty`,
  `Finset.isArithProgression_of_card_nsmul_eq`.

## References

* Jagannath Bhanja, *A Note on Sumsets and Restricted Sumsets*, arXiv:2106.04091 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace Finset

/-! ### Set-indexed sumsets and restricted sumsets -/

section SetSumset

variable {α β : Type*} [AddCommMonoid α] [DecidableEq α] [AddCommMonoid β] [DecidableEq β]

/-- The `H`-sumset `⋃_{h ∈ H} h • A` of a finite set `A` over a finite index set `H : Finset ℕ`. -/
def setSumset (H : Finset ℕ) (A : Finset α) : Finset α :=
  H.biUnion fun h ↦ h • A

lemma setSumset_def (H : Finset ℕ) (A : Finset α) :
    H.setSumset A = H.biUnion fun h ↦ h • A := by
  rw [setSumset]

@[simp, grind =]
lemma mem_setSumset {H : Finset ℕ} {A : Finset α} {x : α} :
    x ∈ H.setSumset A ↔ ∃ h ∈ H, x ∈ h • A := by
  simp [setSumset]

@[simp]
lemma setSumset_empty_left (A : Finset α) : (∅ : Finset ℕ).setSumset A = ∅ := by
  simp [setSumset]

@[simp]
lemma setSumset_singleton_left (h : ℕ) (A : Finset α) :
    ({h} : Finset ℕ).setSumset A = h • A := by
  simp [setSumset]

lemma setSumset_zero_left (A : Finset α) : ({0} : Finset ℕ).setSumset A = {0} := by
  ext x; simp

lemma setSumset_insert_left (h : ℕ) (H : Finset ℕ) (A : Finset α) :
    (insert h H).setSumset A = h • A ∪ H.setSumset A := by
  simp [setSumset]

lemma setSumset_union_left (H₁ H₂ : Finset ℕ) (A : Finset α) :
    (H₁ ∪ H₂).setSumset A = H₁.setSumset A ∪ H₂.setSumset A := by
  ext x
  simp only [mem_setSumset, mem_union]
  exact ⟨fun ⟨h, hh, hx⟩ ↦ hh.elim (fun h1 ↦ Or.inl ⟨h, h1, hx⟩) (fun h2 ↦ Or.inr ⟨h, h2, hx⟩),
    fun h ↦ h.elim (fun ⟨k, hk, hx⟩ ↦ ⟨k, Or.inl hk, hx⟩) (fun ⟨k, hk, hx⟩ ↦ ⟨k, Or.inr hk, hx⟩)⟩

@[gcongr]
lemma setSumset_subset_setSumset_left {H₁ H₂ : Finset ℕ} (hH : H₁ ⊆ H₂) (A : Finset α) :
    H₁.setSumset A ⊆ H₂.setSumset A := by
  intro x hx
  obtain ⟨h, hh, hmem⟩ := mem_setSumset.mp hx
  exact mem_setSumset.mpr ⟨h, hH hh, hmem⟩

@[gcongr]
lemma setSumset_subset_setSumset_right (H : Finset ℕ) {A₁ A₂ : Finset α} (hA : A₁ ⊆ A₂) :
    H.setSumset A₁ ⊆ H.setSumset A₂ :=
  biUnion_mono fun _ _ ↦ nsmul_subset_nsmul_left hA

lemma setSumset_nonempty_of_nonempty {H : Finset ℕ} {A : Finset α}
    (hH : H.Nonempty) (hA : A.Nonempty) : (H.setSumset A).Nonempty := by
  obtain ⟨h, hh⟩ := hH
  exact (hA.nsmul (n := h)).mono (subset_biUnion_of_mem _ hh)

/-- Additive monoid homomorphisms commute with `Finset.setSumset`. -/
lemma setSumset_image {F : Type*} [FunLike F α β] [AddMonoidHomClass F α β]
    (f : F) (H : Finset ℕ) (A : Finset α) :
    H.setSumset (A.image f) = (H.setSumset A).image f := by
  ext y
  simp only [mem_setSumset, mem_image]
  constructor
  · rintro ⟨h, hh, hy⟩
    rw [← image_nsmul f A h] at hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    exact ⟨a, ⟨h, hh, ha⟩, rfl⟩
  · rintro ⟨a, ⟨h, hh, ha⟩, rfl⟩
    refine ⟨h, hh, ?_⟩
    rw [← image_nsmul f A h]
    exact mem_image_of_mem f ha

/-- The `H`-restricted sumset `⋃_{h ∈ H} h \hat{} A` of a finite set `A` over `H : Finset ℕ`. -/
def setRestrictedSumset (H : Finset ℕ) (A : Finset α) : Finset α :=
  H.biUnion fun h ↦ A.val.subsumSet h

lemma setRestrictedSumset_def (H : Finset ℕ) (A : Finset α) :
    H.setRestrictedSumset A = H.biUnion fun h ↦ A.val.subsumSet h := by
  rw [setRestrictedSumset]

@[simp, grind =]
lemma mem_setRestrictedSumset {H : Finset ℕ} {A : Finset α} {x : α} :
    x ∈ H.setRestrictedSumset A ↔ ∃ h ∈ H, x ∈ A.val.subsumSet h := by
  simp [setRestrictedSumset]

@[simp]
lemma setRestrictedSumset_empty_left (A : Finset α) :
    (∅ : Finset ℕ).setRestrictedSumset A = ∅ := by
  simp [setRestrictedSumset]

@[simp]
lemma setRestrictedSumset_singleton_left (h : ℕ) (A : Finset α) :
    ({h} : Finset ℕ).setRestrictedSumset A = A.val.subsumSet h := by
  simp [setRestrictedSumset]

lemma setRestrictedSumset_zero_left (A : Finset α) :
    ({0} : Finset ℕ).setRestrictedSumset A = {0} := by
  simp [setRestrictedSumset]

lemma setRestrictedSumset_insert_left (h : ℕ) (H : Finset ℕ) (A : Finset α) :
    (insert h H).setRestrictedSumset A = A.val.subsumSet h ∪ H.setRestrictedSumset A := by
  simp [setRestrictedSumset]

lemma setRestrictedSumset_union_left (H₁ H₂ : Finset ℕ) (A : Finset α) :
    (H₁ ∪ H₂).setRestrictedSumset A = H₁.setRestrictedSumset A ∪ H₂.setRestrictedSumset A := by
  ext x
  simp only [mem_setRestrictedSumset, mem_union]
  exact ⟨fun ⟨h, hh, hx⟩ ↦ hh.elim (fun h1 ↦ Or.inl ⟨h, h1, hx⟩) (fun h2 ↦ Or.inr ⟨h, h2, hx⟩),
    fun h ↦ h.elim (fun ⟨k, hk, hx⟩ ↦ ⟨k, Or.inl hk, hx⟩) (fun ⟨k, hk, hx⟩ ↦ ⟨k, Or.inr hk, hx⟩)⟩

@[gcongr]
lemma setRestrictedSumset_subset_setRestrictedSumset_left {H₁ H₂ : Finset ℕ} (hH : H₁ ⊆ H₂)
    (A : Finset α) : H₁.setRestrictedSumset A ⊆ H₂.setRestrictedSumset A := by
  intro x hx
  obtain ⟨h, hh, hmem⟩ := mem_setRestrictedSumset.mp hx
  exact mem_setRestrictedSumset.mpr ⟨h, hH hh, hmem⟩

@[gcongr]
lemma setRestrictedSumset_subset_setRestrictedSumset_right (H : Finset ℕ) {A₁ A₂ : Finset α}
    (hA : A₁ ⊆ A₂) : H.setRestrictedSumset A₁ ⊆ H.setRestrictedSumset A₂ :=
  biUnion_mono fun _ _ ↦ Multiset.subsumSet_mono (val_le_iff.mpr hA)

lemma setRestrictedSumset_nonempty_of_mem_le {H : Finset ℕ} {A : Finset α} {h : ℕ}
    (hh : h ∈ H) (hA : h ≤ A.card) : (H.setRestrictedSumset A).Nonempty :=
  (Multiset.subsumSet_nonempty_iff.mpr hA).mono (subset_biUnion_of_mem _ hh)

/-- Characterization of `A.val.subsumSet h` as sums over `h`-element subsets
`B ∈ A.powersetCard h`. -/
lemma val_subsumSet_eq_image_powersetCard (h : ℕ) (A : Finset α) :
    A.val.subsumSet h = (A.powersetCard h).image fun B ↦ ∑ x ∈ B, x := by
  ext x
  simp only [Multiset.mem_subsumSet, mem_image, mem_powersetCard]
  constructor
  · rintro ⟨T, hTA, hTc, rfl⟩
    have hTnd : T.Nodup := Multiset.nodup_of_le hTA A.nodup
    refine ⟨⟨T, hTnd⟩, ⟨val_le_iff.mp hTA, hTc⟩, ?_⟩
    simp
  · rintro ⟨B, ⟨hBA, hBc⟩, rfl⟩
    refine ⟨B.val, val_le_iff.mpr hBA, hBc, ?_⟩
    simp

@[grind =]
lemma mem_val_subsumSet_iff {h : ℕ} {A : Finset α} {x : α} :
    x ∈ A.val.subsumSet h ↔ ∃ B ⊆ A, B.card = h ∧ ∑ b ∈ B, b = x := by
  rw [val_subsumSet_eq_image_powersetCard]
  simp only [mem_image, mem_powersetCard]
  exact ⟨fun ⟨B, ⟨hBA, hBc⟩, hsum⟩ ↦ ⟨B, hBA, hBc, hsum⟩,
    fun ⟨B, hBA, hBc, hsum⟩ ↦ ⟨B, ⟨hBA, hBc⟩, hsum⟩⟩

/-- Additive monoid homomorphisms injective on `A` commute with `A.val.subsumSet h`. -/
lemma val_subsumSet_image_of_injOn {F : Type*} [FunLike F α β] [AddMonoidHomClass F α β]
    (f : F) {A : Finset α} (hf : Set.InjOn f (A : Set α)) (h : ℕ) :
    (A.image f).val.subsumSet h = (A.val.subsumSet h).image f := by
  ext y
  simp only [mem_val_subsumSet_iff, mem_image]
  constructor
  · rintro ⟨B', hB'sub, hB'c, rfl⟩
    have hB'ex : ∀ b' ∈ B', ∃ a ∈ A, f a = b' := fun b' hb' ↦ mem_image.mp (hB'sub hb')
    choose g hg using hB'ex
    let B : Finset α := B'.attach.image fun b' ↦ g b'.val b'.property
    have hBA : B ⊆ A := by
      intro a ha
      obtain ⟨b', _, rfl⟩ := mem_image.mp ha
      exact (hg b'.val b'.property).1
    have hBimg : B.image f = B' := by
      ext b'
      simp only [B, mem_image, mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨_, ⟨b'', hb'', rfl⟩, rfl⟩
        rwa [(hg b'' hb'').2]
      · intro hb'
        exact ⟨g b' hb', ⟨b', hb', rfl⟩, (hg b' hb').2⟩
    have hinjB : Set.InjOn f (B : Set α) := hf.mono hBA
    have hBc : B.card = h := by
      rw [← hB'c, ← hBimg, card_image_of_injOn hinjB]
    refine ⟨∑ b ∈ B, b, ⟨B, hBA, hBc, rfl⟩, ?_⟩
    rw [map_sum f, ← hBimg, sum_image (fun x hx y hy hxy ↦ hinjB hx hy hxy)]
  · rintro ⟨x, ⟨B, hBA, hBc, rfl⟩, rfl⟩
    have hinjB : Set.InjOn f (B : Set α) := hf.mono hBA
    refine ⟨B.image f, image_subset_image hBA, ?_, ?_⟩
    · rw [card_image_of_injOn hinjB, hBc]
    · rw [sum_image (fun x hx y hy hxy ↦ hinjB hx hy hxy), map_sum f]

/-- Additive monoid homomorphisms injective on `A` commute with `Finset.setRestrictedSumset`. -/
lemma setRestrictedSumset_image_of_injOn {F : Type*} [FunLike F α β] [AddMonoidHomClass F α β]
    (f : F) (H : Finset ℕ) {A : Finset α} (hf : Set.InjOn f (A : Set α)) :
    H.setRestrictedSumset (A.image f) = (H.setRestrictedSumset A).image f := by
  ext y
  simp only [mem_setRestrictedSumset, mem_image]
  constructor
  · rintro ⟨h, hh, hy⟩
    rw [val_subsumSet_image_of_injOn f hf h] at hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact ⟨x, ⟨h, hh, hx⟩, rfl⟩
  · rintro ⟨x, ⟨h, hh, hx⟩, rfl⟩
    refine ⟨h, hh, ?_⟩
    rw [val_subsumSet_image_of_injOn f hf h]
    exact mem_image_of_mem f hx

/-- Integer dilation `c • A` commutes with `Finset.setSumset` for every `c : ℤ`. -/
lemma setSumset_image_mul_int (c : ℤ) (H : Finset ℕ) (A : Finset ℤ) :
    H.setSumset (A.image (c * ·)) = (H.setSumset A).image (c * ·) :=
  setSumset_image (AddMonoidHom.mulLeft c) H A

/-- Integer dilation `c • A` commutes with `Finset.setRestrictedSumset` for every `c ≠ 0`. -/
lemma setRestrictedSumset_image_mul_int {c : ℤ} (hc : c ≠ 0) (H : Finset ℕ) (A : Finset ℤ) :
    H.setRestrictedSumset (A.image (c * ·)) = (H.setRestrictedSumset A).image (c * ·) :=
  setRestrictedSumset_image_of_injOn (AddMonoidHom.mulLeft c) H fun _ _ _ _ hxy ↦
    mul_left_cancel₀ hc hxy

end SetSumset

/-! ### Negation and complement symmetry in commutative additive groups -/

section GroupSymmetry

private def negAddHom (G : Type*) [AddCommGroup G] : G →+ G where
  toFun := (- ·)
  map_zero' := neg_zero
  map_add' := neg_add

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

lemma nsmul_neg_finset (h : ℕ) (A : Finset G) : h • A.image (- ·) = (h • A).image (- ·) :=
  (image_nsmul (negAddHom G) A h).symm

lemma val_subsumSet_neg (h : ℕ) (A : Finset G) :
    (A.image (- ·)).val.subsumSet h = (A.val.subsumSet h).image (- ·) :=
  val_subsumSet_image_of_injOn (negAddHom G) (fun _ _ _ _ ↦ neg_inj.mp) h

/-- Complement symmetry for restricted sumsets: `(A.card - h)`-element subset sums are
obtained from `h`-element subset sums by subtracting from `∑ a ∈ A, a`. -/
lemma val_subsumSet_compl {h : ℕ} {A : Finset G} (hh : h ≤ A.card) :
    A.val.subsumSet (A.card - h) = (A.val.subsumSet h).image (fun x ↦ (∑ a ∈ A, a) - x) := by
  ext y
  simp only [mem_val_subsumSet_iff, mem_image]
  constructor
  · rintro ⟨B, hBA, hBc, rfl⟩
    refine ⟨∑ a ∈ A \ B, a, ⟨A \ B, sdiff_subset, ?_, rfl⟩, ?_⟩
    · rw [card_sdiff_of_subset hBA, hBc]; omega
    · have hs : ∑ x ∈ A \ B, x + ∑ x ∈ B, x = ∑ x ∈ A, x := sum_sdiff hBA
      exact (eq_sub_of_add_eq' hs).symm
  · rintro ⟨x, ⟨B, hBA, hBc, rfl⟩, rfl⟩
    refine ⟨A \ B, sdiff_subset, ?_, ?_⟩
    · rw [card_sdiff_of_subset hBA, hBc]
    · have hs : ∑ x ∈ A \ B, x + ∑ x ∈ B, x = ∑ x ∈ A, x := sum_sdiff hBA
      exact eq_sub_of_add_eq hs

lemma card_val_subsumSet_compl {h : ℕ} {A : Finset G} (hh : h ≤ A.card) :
    (A.val.subsumSet (A.card - h)).card = (A.val.subsumSet h).card := by
  rw [val_subsumSet_compl hh, card_image_of_injective]
  intro x y hxy
  exact sub_right_inj.mp hxy

end GroupSymmetry

/-! ### Ordered arithmetic progressions -/

section OrderedAP

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- Any finset of cardinality at most `2` in a commutative additive group is an arithmetic
progression. -/
private lemma isArithProgression_of_card_le_two {α : Type*} [AddCommGroup α] (I : Finset α)
    (hI : I.card ≤ 2) : I.IsArithProgression := by
  classical
  rcases Nat.le_succ_iff.mp hI with h01 | h2
  · rcases Nat.le_succ_iff.mp h01 with h0 | h1
    · rw [card_eq_zero.mp (Nat.le_zero.mp h0)]
      exact isArithProgression_empty
    · obtain ⟨a, ha⟩ := card_eq_one.mp (by omega : I.card = 1)
      rw [ha]
      exact isArithProgression_singleton a
  · obtain ⟨a, b, _, rfl⟩ := card_eq_two.mp h2
    refine ⟨a, b - a, 2, fun x ↦ ?_⟩
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, by simp⟩
      · exact ⟨1, by omega, by simp⟩
    · rintro ⟨k, hk, rfl⟩
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> simp

/-- Negation preserves and reflects `Finset.IsArithProgression`. -/
@[simp]
lemma isArithProgression_neg_iff {α : Type*} [AddCommGroup α] [DecidableEq α] (I : Finset α) :
    (I.image (- ·)).IsArithProgression ↔ I.IsArithProgression := by
  let negH : α →+ α := { toFun := (- ·), map_zero' := neg_zero, map_add' := neg_add }
  constructor
  · intro h
    have himg : (I.image (- ·)).image (- ·) = I := by
      ext x; simp
    have h' := h.image negH
    change ((I.image (- ·)).image (- ·)).IsArithProgression at h'
    rwa [himg] at h'
  · intro h
    exact h.image negH

/-- A nonempty finset `I` in a linearly ordered commutative additive group is an arithmetic
progression if and only if `I = (Finset.range I.card).image (fun k ↦ I.min' hI + k • d)` for some
nonnegative step `d : G`. -/
lemma isArithProgression_iff_eq_image_range_min' {I : Finset G} (hI : I.Nonempty) :
    I.IsArithProgression ↔
      ∃ d : G, 0 ≤ d ∧ I = (Finset.range I.card).image (fun k ↦ I.min' hI + k • d) := by
  constructor
  · intro hAP
    rw [isArithProgression_iff_exists_image_range] at hAP
    obtain ⟨a, d, L, hIeq⟩ := hAP
    have hLpos : 0 < L := by
      rcases Nat.eq_zero_or_pos L with rfl | hpos
      · rw [range_zero, image_empty] at hIeq
        exact (hI.ne_empty hIeq).elim
      · exact hpos
    by_cases hd0 : d = 0
    · subst hd0
      have hI_sing : I = {a} := by
        rw [hIeq]
        ext x
        simp only [mem_image, mem_range, nsmul_zero, add_zero, mem_singleton]
        exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, hLpos, h.symm⟩⟩
      refine ⟨0, le_rfl, ?_⟩
      subst hI_sing
      simp
    · rcases lt_or_gt_of_ne hd0 with hdneg | hdpos
      · have hd'pos : 0 < -d := neg_pos.mpr hdneg
        have hIeq' : I = (Finset.range L).image (fun k ↦ (a + (L - 1) • d) + k • (-d)) := by
          rw [hIeq]
          ext x
          simp only [mem_image, mem_range]
          constructor
          · rintro ⟨k, hk, rfl⟩
            refine ⟨L - 1 - k, by omega, ?_⟩
            have hsum : k + (L - 1 - k) = L - 1 := by omega
            have h1 : (L - 1) • d + (L - 1 - k) • (-d) =
                (L - 1) • d - (L - 1 - k) • d := by
              rw [smul_neg, sub_eq_add_neg]
            have h2 : (L - 1) • d = k • d + (L - 1 - k) • d := by
              rw [← add_nsmul, hsum]
            rw [add_assoc, h1, h2, add_sub_cancel_right]
          · rintro ⟨k, hk, rfl⟩
            refine ⟨L - 1 - k, by omega, ?_⟩
            have hsum : (L - 1 - k) + k = L - 1 := by omega
            have h2 : (L - 1) • d = (L - 1 - k) • d + k • d := by
              rw [← add_nsmul, hsum]
            rw [add_assoc, smul_neg, ← sub_eq_add_neg, h2, add_sub_cancel_right]
        have hmono : StrictMono (fun k : ℕ ↦ (a + (L - 1) • d) + k • (-d)) := by
          intro i j hij
          refine add_lt_add_right ?_ _
          exact nsmul_lt_nsmul_left hd'pos hij
        have hcard : I.card = L := by
          rw [hIeq', card_image_of_injective _ hmono.injective, card_range]
        have hmin : I.min' hI = a + (L - 1) • d := by
          apply le_antisymm
          · exact min'_le _ _ (hIeq' ▸ mem_image.mpr ⟨0, mem_range.mpr hLpos, by simp⟩)
          · refine le_min' _ _ _ fun x hx ↦ ?_
            rw [hIeq'] at hx
            obtain ⟨k, _, rfl⟩ := mem_image.mp hx
            exact le_add_of_nonneg_right (nsmul_nonneg hd'pos.le k)
        exact ⟨-d, hd'pos.le, by rw [hcard, hmin, hIeq']⟩
      · have hmono : StrictMono (fun k : ℕ ↦ a + k • d) := by
          intro i j hij
          refine add_lt_add_right ?_ _
          exact nsmul_lt_nsmul_left hdpos hij
        have hcard : I.card = L := by
          rw [hIeq, card_image_of_injective _ hmono.injective, card_range]
        have hmin : I.min' hI = a := by
          apply le_antisymm
          · exact min'_le _ _ (hIeq ▸ mem_image.mpr ⟨0, mem_range.mpr hLpos, by simp⟩)
          · refine le_min' _ _ _ fun x hx ↦ ?_
            rw [hIeq] at hx
            obtain ⟨k, _, rfl⟩ := mem_image.mp hx
            exact le_add_of_nonneg_right (nsmul_nonneg hdpos.le k)
        exact ⟨d, hdpos.le, by rw [hcard, hmin, hIeq]⟩
  · rintro ⟨d, _, hIeq⟩
    exact hIeq ▸ isArithProgression_image_range (I.min' hI) d I.card

omit [AddCommGroup G] [IsOrderedAddMonoid G] in
private lemma exists_fin_of_mem_orderEmb {I : Finset G} (x : G) (hx : x ∈ I) :
    ∃ i : Fin I.card, I.orderEmbOfFin rfl i = x := by
  have hxrange : x ∈ Set.range (I.orderEmbOfFin rfl) := by
    rw [range_orderEmbOfFin]; exact hx
  exact hxrange

omit [IsOrderedAddMonoid G] in
private lemma card_le_one_of_eq_image_zero_step {I : Finset G} (hI : I.Nonempty)
    (hIeq : I = (Finset.range I.card).image (fun k : ℕ ↦ I.min' hI + k • (0 : G))) :
    I.card ≤ 1 := by
  have hsub : I ⊆ {I.min' hI} := by
    intro x hx
    rw [hIeq] at hx
    obtain ⟨k, _, rfl⟩ := mem_image.mp hx
    simp
  exact (card_le_card hsub).trans (by simp)

/-- A finset `I` of cardinality at least `2` in a linearly ordered commutative additive group is
an arithmetic progression if and only if all consecutive differences in its sorted enumeration
`I.orderEmbOfFin rfl` are equal. -/
lemma isArithProgression_iff_forall_gap_eq {I : Finset G} (hI : 2 ≤ I.card) :
    I.IsArithProgression ↔
      ∃ d : G, 0 < d ∧ ∀ (i : ℕ) (hi : i + 1 < I.card),
        I.orderEmbOfFin rfl ⟨i + 1, hi⟩ - I.orderEmbOfFin rfl ⟨i, Nat.lt_of_succ_lt hi⟩ = d := by
  have hIne : I.Nonempty := card_pos.mp (by omega)
  constructor
  · intro hAP
    obtain ⟨d, hd0, hIeq⟩ := (isArithProgression_iff_eq_image_range_min' hIne).mp hAP
    have hdpos : 0 < d := by
      rcases eq_or_lt_of_le hd0 with rfl | hlt
      · have hle1 := card_le_one_of_eq_image_zero_step hIne hIeq
        omega
      · exact hlt
    let g : Fin I.card → G := fun i ↦ I.min' hIne + (i : ℕ) • d
    have hg_mem : ∀ i : Fin I.card, g i ∈ I := fun i ↦ by
      rw [hIeq]
      exact mem_image.mpr ⟨i.val, mem_range.mpr i.isLt, rfl⟩
    have hg_mono : StrictMono g := by
      intro i j hij
      exact add_lt_add_right (nsmul_lt_nsmul_left hdpos hij) _
    have hg_eq : g = I.orderEmbOfFin rfl := orderEmbOfFin_unique rfl hg_mem hg_mono
    refine ⟨d, hdpos, fun i hi ↦ ?_⟩
    rw [← hg_eq]
    simp [g, succ_nsmul]
  · rintro ⟨d, hdpos, hgap⟩
    have hform : ∀ (i : ℕ) (hi : i < I.card),
        I.orderEmbOfFin rfl ⟨i, hi⟩ = I.min' hIne + i • d := by
      intro i hi
      induction i with
      | zero =>
        rw [zero_nsmul, add_zero]
        exact orderEmbOfFin_zero rfl (by omega)
      | succ j ih =>
        have hj : j < I.card := Nat.lt_of_succ_lt hi
        have hstep := hgap j hi
        have ih' := ih hj
        have hstep' : I.orderEmbOfFin rfl ⟨j + 1, hi⟩ = d + I.orderEmbOfFin rfl ⟨j, hj⟩ :=
          sub_eq_iff_eq_add.mp hstep
        rw [hstep', ih', succ_nsmul]
        abel
    refine (isArithProgression_iff_eq_image_range_min' hIne).mpr ⟨d, hdpos.le, ?_⟩
    ext x
    rw [mem_image]
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := exists_fin_of_mem_orderEmb x hx
      exact ⟨j.val, mem_range.mpr j.isLt, (hj ▸ hform j.val j.isLt).symm⟩
    · rintro ⟨k, hk, rfl⟩
      rw [mem_range] at hk
      rw [← hform k hk]
      exact orderEmbOfFin_mem I rfl ⟨k, hk⟩

/-- An integer interval `Finset.Icc a b` is the image of `Finset.range (b - a + 1)` under
translation. -/
lemma Icc_int_eq_image_range {a b : ℤ} (hab : a ≤ b) :
    Finset.Icc a b = (Finset.range (Int.toNat (b - a + 1))).image (fun k : ℕ ↦ a + (k : ℤ)) := by
  ext x
  simp only [mem_Icc, mem_image, mem_range]
  constructor
  · rintro ⟨hax, hxb⟩
    exact ⟨Int.toNat (x - a), by omega, by omega⟩
  · rintro ⟨k, hk, rfl⟩
    omega

lemma Icc_nat_eq_image_range {a b : ℕ} (hab : a ≤ b) :
    Finset.Icc a b = (Finset.range (b - a + 1)).image (fun k : ℕ ↦ a + k) := by
  ext x
  simp only [mem_Icc, mem_image, mem_range]
  constructor
  · rintro ⟨hax, hxb⟩
    exact ⟨x - a, by omega, by omega⟩
  · rintro ⟨k, hk, rfl⟩
    omega

end OrderedAP

/-! ### Nathanson's direct and inverse theorem for `h • A` -/

section NathansonSumset

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

lemma min'_nsmul {A : Finset G} (hA : A.Nonempty) (h : ℕ) :
    (h • A).min' (hA.nsmul (n := h)) = h • A.min' hA := by
  induction h with
  | zero => simp
  | succ n ih =>
    apply le_antisymm
    · exact min'_le _ _ (nsmul_mem_nsmul (min'_mem _ hA) (n := n + 1))
    · refine le_min' _ _ _ fun x hx ↦ ?_
      rw [succ_nsmul] at hx
      obtain ⟨y, hy, a, ha, rfl⟩ := mem_add.mp hx
      have hy_ge : n • A.min' hA ≤ y := ih ▸ min'_le _ y hy
      have ha_ge : A.min' hA ≤ a := min'_le _ a ha
      rw [succ_nsmul]
      exact add_le_add hy_ge ha_ge

lemma max'_nsmul {A : Finset G} (hA : A.Nonempty) (h : ℕ) :
    (h • A).max' (hA.nsmul (n := h)) = h • A.max' hA := by
  induction h with
  | zero => simp
  | succ n ih =>
    apply le_antisymm
    · refine max'_le _ _ _ fun x hx ↦ ?_
      rw [succ_nsmul] at hx
      obtain ⟨y, hy, a, ha, rfl⟩ := mem_add.mp hx
      have hy_le : y ≤ n • A.max' hA := ih ▸ le_max' _ y hy
      have ha_le : a ≤ A.max' hA := le_max' _ a ha
      rw [succ_nsmul]
      exact add_le_add hy_le ha_le
    · exact le_max' _ _ (nsmul_mem_nsmul (max'_mem _ hA) (n := n + 1))

private lemma card_nsmul_add_card_sub_one_le {A : Finset G} (hA : A.Nonempty) (n : ℕ) :
    (n • A).card + (A.card - 1) ≤ ((n + 1) • A).card := by
  let m : G := A.min' hA
  let M : G := A.max' hA
  let L : Finset G := (n • A).image (· + m)
  let R : Finset G := (A.erase m).image (n • M + ·)
  have hL_sub : L ⊆ (n + 1) • A := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    rw [succ_nsmul]
    exact add_mem_add hy (min'_mem _ hA)
  have hR_sub : R ⊆ (n + 1) • A := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    rw [succ_nsmul]
    exact add_mem_add (nsmul_mem_nsmul (max'_mem _ hA) (n := n)) (erase_subset _ _ ha)
  have hdisj : Disjoint L R := by
    rw [disjoint_left]
    intro x hxL hxR
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hxL
    obtain ⟨a, ha, haeq⟩ := mem_image.mp hxR
    have hy_le : y ≤ n • M := (max'_nsmul hA n) ▸ le_max' _ y hy
    have hm_lt : m < a := lt_of_le_of_ne (min'_le _ a (erase_subset _ _ ha))
      (ne_of_mem_erase ha).symm
    exact (add_lt_add_of_le_of_lt hy_le hm_lt).ne haeq.symm
  have hLcard : L.card = (n • A).card :=
    card_image_of_injective _ (add_left_injective m)
  have hRcard : R.card = A.card - 1 := by
    rw [card_image_of_injective _ (add_right_injective (n • M)), card_erase_of_mem (min'_mem _ hA)]
  calc (n • A).card + (A.card - 1) = L.card + R.card := by rw [hLcard, hRcard]
    _ = (L ∪ R).card := (card_union_of_disjoint hdisj).symm
    _ ≤ ((n + 1) • A).card := card_le_card (union_subset hL_sub hR_sub)

/-- **Nathanson's lower bound for `h • A`**: for any nonempty finite subset `A` of a linearly
ordered commutative additive group and any `h : ℕ`, `h * (#A - 1) + 1 ≤ #(h • A)`. -/
theorem card_nsmul_ge_of_nonempty {A : Finset G} (hA : A.Nonempty) (h : ℕ) :
    h * (A.card - 1) + 1 ≤ (h • A).card := by
  induction h with
  | zero => simp
  | succ n ih =>
    calc (n + 1) * (A.card - 1) + 1 = (n * (A.card - 1) + 1) + (A.card - 1) := by ring
      _ ≤ (n • A).card + (A.card - 1) := Nat.add_le_add_right ih _
      _ ≤ ((n + 1) • A).card := card_nsmul_add_card_sub_one_le hA n

private lemma isArithProgression_of_card_two_nsmul_eq {A : Finset G}
    (heq : (2 • A).card = 2 * (A.card - 1) + 1) : A.IsArithProgression := by
  by_cases hcard2 : A.card ≤ 2
  · exact isArithProgression_of_card_le_two A hcard2
  have hk3 : 3 ≤ A.card := by omega
  set k := A.card
  let a := A.orderEmbOfFin rfl
  let c : Fin (2 * k - 1) → G := fun idx ↦
    if h : idx.val < k then a ⟨0, by omega⟩ + a ⟨idx.val, h⟩
    else a ⟨idx.val - (k - 1), by omega⟩ + a ⟨k - 1, by omega⟩
  have hc_lt : ∀ {n : ℕ} (hn : n < 2 * k - 1) (h : n < k),
      c ⟨n, hn⟩ = a ⟨0, by omega⟩ + a ⟨n, h⟩ := by
    intro n hn h
    dsimp [c]
    split_ifs
    rfl
  have hc_ge : ∀ {n : ℕ} (hn : n < 2 * k - 1) (h : ¬ n < k),
      c ⟨n, hn⟩ = a ⟨n - (k - 1), by omega⟩ + a ⟨k - 1, by omega⟩ := by
    intro n hn h
    dsimp [c]
    split_ifs
    rfl
  have hc_mem : ∀ idx : Fin (2 * k - 1), c idx ∈ 2 • A := by
    intro idx
    rw [two_nsmul]
    by_cases h : idx.val < k
    · rw [hc_lt idx.isLt h]
      exact add_mem_add (orderEmbOfFin_mem A rfl _) (orderEmbOfFin_mem A rfl _)
    · rw [hc_ge idx.isLt h]
      exact add_mem_add (orderEmbOfFin_mem A rfl _) (orderEmbOfFin_mem A rfl _)
  have hc_mono : StrictMono c := by
    intro i j hij
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · rw [hc_lt i.isLt hi, hc_lt j.isLt hj]
      exact add_lt_add_right (a.strictMono (Fin.mk_lt_mk.mpr hij)) _
    · rw [hc_lt i.isLt hi, hc_ge j.isLt hj]
      have h1 : a ⟨i.val, hi⟩ ≤ a ⟨k - 1, by omega⟩ :=
        a.monotone (Fin.mk_le_mk.mpr (by omega))
      have h2 : a ⟨0, by omega⟩ < a ⟨j.val - (k - 1), by omega⟩ :=
        a.strictMono (Fin.mk_lt_mk.mpr (by omega))
      calc a ⟨0, by omega⟩ + a ⟨i.val, hi⟩
          ≤ a ⟨0, by omega⟩ + a ⟨k - 1, by omega⟩ := add_le_add_right h1 _
        _ < a ⟨j.val - (k - 1), by omega⟩ + a ⟨k - 1, by omega⟩ := add_lt_add_left h2 _
    · exact False.elim (by omega)
    · rw [hc_ge i.isLt hi, hc_ge j.isLt hj]
      exact add_lt_add_left (a.strictMono (Fin.mk_lt_mk.mpr (by omega))) _
  have h2k_eq : (2 • A).card = 2 * k - 1 := by omega
  have hc_emb : c = (2 • A).orderEmbOfFin h2k_eq :=
    orderEmbOfFin_unique h2k_eq hc_mem hc_mono
  let z0 : Fin (2 * k - 1) := ⟨0, by omega⟩
  let zk : Fin (2 * k - 1) := ⟨k, by omega⟩
  let S_int : Finset G := (Finset.Ioc z0 zk).image c
  let S_shift : Finset G := (Finset.univ : Finset (Fin k)).image fun j ↦
    a ⟨1, by omega⟩ + a j
  have hS_shift_sub : S_shift ⊆ S_int := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    have hmem2A : a ⟨1, by omega⟩ + a j ∈ 2 • A := by
      rw [two_nsmul]
      exact add_mem_add (orderEmbOfFin_mem A rfl _) (orderEmbOfFin_mem A rfl _)
    have hrange : a ⟨1, by omega⟩ + a j ∈ Set.range ((2 • A).orderEmbOfFin h2k_eq) := by
      rw [range_orderEmbOfFin]
      exact hmem2A
    obtain ⟨idx, hidx⟩ := hrange
    rw [← hc_emb] at hidx
    have hlo : c z0 < c idx := by
      rw [hidx]
      change c ⟨0, by omega⟩ < _
      rw [hc_lt (by omega) (by omega)]
      exact add_lt_add_of_lt_of_le (a.strictMono (Fin.mk_lt_mk.mpr (by omega)))
        (a.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))
    have hhi : c idx ≤ c zk := by
      rw [hidx]
      change _ ≤ c ⟨k, by omega⟩
      rw [hc_ge (by omega) (Nat.lt_irrefl k)]
      have hidx_eq : (⟨k - (k - 1), by omega⟩ : Fin k) = ⟨1, by omega⟩ :=
        Fin.ext (by dsimp [k]; omega)
      rw [hidx_eq]
      exact add_le_add_right (a.monotone (Fin.mk_le_mk.mpr (by omega))) _
    have hid_gt : z0 < idx := hc_mono.lt_iff_lt.mp hlo
    have hid_le : idx ≤ zk := hc_mono.le_iff_le.mp hhi
    exact mem_image.mpr ⟨idx, mem_Ioc.mpr ⟨hid_gt, hid_le⟩, hidx⟩
  have hcard_int : S_int.card = k := by
    rw [card_image_of_injective _ hc_mono.injective, Fin.card_Ioc]
    simp [z0, zk]
  have hcard_shift : S_shift.card = k := by
    rw [card_image_of_injective _ (fun i j hij ↦ a.injective (add_left_cancel hij)), card_fin]
  have hS_eq : S_shift = S_int :=
    eq_of_subset_of_card_le hS_shift_sub (by rw [hcard_int, hcard_shift])
  let g₁ : Fin k → G := fun j ↦ a ⟨1, by omega⟩ + a j
  let g₂ : Fin k → G := fun j ↦ c ⟨j.val + 1, by omega⟩
  have hg₁_mem : ∀ j, g₁ j ∈ S_shift := fun j ↦ mem_image.mpr ⟨j, mem_univ j, rfl⟩
  have hg₂_mem : ∀ j, g₂ j ∈ S_shift := fun j ↦ by
    rw [hS_eq]
    exact mem_image.mpr ⟨⟨j.val + 1, by omega⟩, mem_Ioc.mpr ⟨Fin.mk_lt_mk.mpr (by omega),
      Fin.mk_le_mk.mpr (by omega)⟩, rfl⟩
  have hg₁_mono : StrictMono g₁ := fun i j hij ↦ add_lt_add_right (a.strictMono hij) _
  have hg₂_mono : StrictMono g₂ := fun i j hij ↦ hc_mono (Fin.mk_lt_mk.mpr (by omega))
  have hg_eq : g₁ = g₂ :=
    (orderEmbOfFin_unique hcard_shift hg₁_mem hg₁_mono).trans
      (orderEmbOfFin_unique hcard_shift hg₂_mem hg₂_mono).symm
  refine (isArithProgression_iff_forall_gap_eq (by omega)).mpr
    ⟨a ⟨1, by omega⟩ - a ⟨0, by omega⟩,
      sub_pos.mpr (a.strictMono (Fin.mk_lt_mk.mpr (by omega))), fun i hi ↦ ?_⟩
  have hpt := congr_fun hg_eq ⟨i, Nat.lt_of_succ_lt hi⟩
  have hi1 : i + 1 < k := hi
  dsimp [g₁, g₂] at hpt
  rw [hc_lt (by omega) hi1] at hpt
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (a ⟨i + 1, hi⟩), hpt, add_comm])

/-- **Nathanson's inverse theorem for `h • A`**: if `A` is a nonempty finite subset of a
linearly ordered commutative additive group, `2 ≤ h`, and `#(h • A) = h * (#A - 1) + 1`, then
`A` is a finite arithmetic progression. -/
theorem isArithProgression_of_card_nsmul_eq {A : Finset G} (hA : A.Nonempty) {h : ℕ}
    (hh : 2 ≤ h) (heq : (h • A).card = h * (A.card - 1) + 1) : A.IsArithProgression := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hh
  induction m with
  | zero => exact isArithProgression_of_card_two_nsmul_eq heq
  | succ k ih =>
    have hk2 : 2 ≤ k + 2 := by omega
    have hstep := card_nsmul_ge_of_nonempty hA (k + 2)
    have hstep_succ := card_nsmul_add_card_sub_one_le hA (k + 2)
    have h3eq : k + 1 + 2 = (k + 2) + 1 := by omega
    rw [h3eq] at heq
    have hmul : ((k + 2) + 1) * (A.card - 1) + 1 =
        ((k + 2) * (A.card - 1) + 1) + (A.card - 1) := by
      ring
    have heq' : ((k + 2) • A).card = (k + 2) * (A.card - 1) + 1 := by omega
    exact ih hk2 heq'

end NathansonSumset

end Finset
