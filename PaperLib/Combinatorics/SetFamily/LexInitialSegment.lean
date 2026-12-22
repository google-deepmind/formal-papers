module

public import PaperLib.Combinatorics.SetFamily.UpwardShift
public import Mathlib.Combinatorics.Colex

import Mathlib.Combinatorics.SetFamily.KruskalKatona

/-!
# Lexicographic Order on Finite Sets, Lexicographic Initial Segments, and Hilton's Lemma

This module develops the strict lexicographic order `Finset.lexLt` on finite subsets of a linearly
ordered type, its contravariant and covariant dualities with Mathlib's colexicographic order
`Colex (Finset (Fin n))` via order-reversal (`Finset.revSet`) and order-reversed complementation
(`Finset.revCompl`), lexicographic initial segments on uniform set families (`Finset.IsLexInitSeg`,
`Finset.lexInitSeg`) together with their cardinality, totality, left-compressedness, and
prefix-containment characterizations, Hilton's lemma (1976) on preservation of cross-intersection
under passage to lexicographic initial segments of the same cardinalities, and the uniform
star-size dichotomy corollary ensuring that at most one of two cross-intersecting `k`-uniform
families (`2 * k ≤ n`) exceeds `(n - 1).choose (k - 1)` in size.

## Main declarations

- `Finset.lexLt`, `Finset.lexLt_def`, `Finset.lexLt_iff`, `Finset.decidableRelLexLt`,
  `Finset.instIrreflLexLt`, `Finset.instAsymmLexLt`, `Finset.instIsTransLexLt`,
  `Finset.instTrichotomousLexLt`, `Finset.instIsStrictTotalOrderLexLt`,
  `Finset.lexLt_iff_min'_sdiff`, `Finset.lexLt_insert_erase_of_lt`, `Finset.lexLt_coordShift`,
  `Finset.lexLt_uvCompress_singleton`: strict lexicographic order on `Finset α`, decidability,
  strict total order instances, symmetric-difference and set-difference characterizations, and
  strict decrease under elementary left-shifts.
- `Finset.revSet`, `Finset.revCompl`, `Finset.revComplRelIso`,
  `Finset.lexLt_iff_toColex_revSet`, `Finset.lexLt_iff_toColex_revCompl`: order-reversed subset and
  order-reversed complement maps on `Finset (Fin n)` and their contravariant/covariant bridges to
  `Colex (Finset (Fin n))`.
- `Finset.IsLexInitSeg`, `Finset.lexInitSeg`, `Finset.mem_lexInitSeg`, `Finset.sized_lexInitSeg`,
  `Finset.card_lexInitSeg`, `Finset.card_lexInitSeg_of_le`, `Finset.isLexInitSeg_lexInitSeg`,
  `Finset.isLexInitSeg_iff_eq_lexInitSeg`, `Finset.isLexInitSeg_iff_colex_image_revCompl`,
  `Finset.IsLexInitSeg.total`, `Finset.lexInitSeg_mono`, `Finset.isLeftCompressed_lexInitSeg`,
  `Finset.lexInitSeg_choose_sub`, `Finset.lexInitSeg_choose_pred`: lexicographic initial segments,
  exact cardinalities, duality with `Colex.IsInitSeg`, left-compressedness, and prefix-star
  evaluations.
- `Finset.lexInitSeg_crossIntersecting`, `Finset.IsLexInitSeg.crossIntersecting`,
  `Finset.exists_isLexInitSeg_crossIntersecting`,
  `Finset.not_choose_pred_lt_of_crossIntersecting_fin`,
  `Finset.not_choose_pred_lt_of_crossIntersecting`: Hilton's lemma on `Fin n` and arbitrary finite
  types, together with the one-large star-bound corollary and sharpness witnesses.

## References

* Yongjiang Wu, Yongtao Li, Tingzeng Wu, Lihua Feng, *Non-uniform pairwise cross
  $t$-intersecting families*, arXiv:2508.19725 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped symmDiff FinsetFamily

namespace Finset

/-! ### 1. Strict lexicographic order on finite sets -/

section LexOrder
variable {α : Type*} [LinearOrder α]

/-- Strict lexicographic order on finite subsets of a linearly ordered type: `lexLt A B` holds when
the symmetric difference `A ∆ B` is nonempty and its minimum element belongs to `A`. This orders
sets by preferring smaller elements first (so `{0, 2}` precedes `{1, 2}`). -/
def lexLt (A B : Finset α) : Prop :=
  ∃ h : (A ∆ B).Nonempty, (A ∆ B).min' h ∈ A

/-- Definitional unfolding of `Finset.lexLt`. -/
theorem lexLt_def (A B : Finset α) :
    lexLt A B = (∃ h : (A ∆ B).Nonempty, (A ∆ B).min' h ∈ A) := rfl

/-- Symmetric-difference minimum characterization of `Finset.lexLt`. -/
@[grind =] theorem lexLt_iff {A B : Finset α} :
    lexLt A B ↔ ∃ h : (A ∆ B).Nonempty, (A ∆ B).min' h ∈ A := Iff.rfl

/-- Decidability of `Finset.lexLt` over any linearly ordered type. -/
@[instance_reducible] def decidableRelLexLt : DecidableRel (lexLt : Finset α → Finset α → Prop) :=
  fun A B ↦ decidable_of_iff (∃ h : (A ∆ B).Nonempty, (A ∆ B).min' h ∈ A) lexLt_iff.symm

attribute [instance] decidableRelLexLt

/-- First-difference witness characterization of `Finset.lexLt`: `lexLt A B` holds iff there exists
`a ∈ A` with `a ∉ B` such that every `b < a` belongs to `A` iff it belongs to `B`. -/
theorem lexLt_iff_exists_mem_notMem_forall_lt {A B : Finset α} :
    lexLt A B ↔ ∃ a ∈ A, a ∉ B ∧ ∀ b < a, (b ∈ A ↔ b ∈ B) := by
  rw [lexLt_iff]
  constructor
  · rintro ⟨h, hmA⟩
    set m := (A ∆ B).min' h
    have hmB : m ∉ B := by
      rcases mem_symmDiff.mp (min'_mem (A ∆ B) h) with ⟨_, hmB⟩ | ⟨_, hmA'⟩
      · exact hmB
      · exact (hmA' hmA).elim
    refine ⟨m, hmA, hmB, fun b hbm ↦ ?_⟩
    have hb_not : b ∉ A ∆ B := fun hb ↦ (min'_le (A ∆ B) b hb).not_gt hbm
    rw [mem_symmDiff] at hb_not; tauto
  · rintro ⟨a, haA, haB, heq⟩
    have hne : (A ∆ B).Nonempty := ⟨a, mem_symmDiff.mpr (Or.inl ⟨haA, haB⟩)⟩
    refine ⟨hne, ?_⟩
    have hm_le : (A ∆ B).min' hne ≤ a :=
      min'_le (A ∆ B) a (mem_symmDiff.mpr (Or.inl ⟨haA, haB⟩))
    rcases hm_le.eq_or_lt with hma | hma
    · rwa [hma]
    · have := mem_symmDiff.mp (min'_mem (A ∆ B) hne); have := heq _ hma; tauto

/-- Irreflexivity of `Finset.lexLt`. -/
theorem lexLt_irrefl (A : Finset α) : ¬ lexLt A A := fun ⟨h, _⟩ ↦ by simp at h

/-- `Std.Irrefl` instance for `Finset.lexLt`. -/
instance instIrreflLexLt : Std.Irrefl (lexLt : Finset α → Finset α → Prop) := ⟨lexLt_irrefl⟩

/-- Asymmetry of `Finset.lexLt`. -/
theorem lexLt_asymm {A B : Finset α} (h : lexLt A B) : ¬ lexLt B A := by
  obtain ⟨hne, hmA⟩ := h
  rintro ⟨hne', hmB⟩
  have heq : (B ∆ A).min' hne' = (A ∆ B).min' hne := by congr 1; exact symmDiff_comm B A
  rw [heq] at hmB
  rcases mem_symmDiff.mp (min'_mem (A ∆ B) hne) with ⟨_, hnotB⟩ | ⟨_, hnotA⟩
  · exact hnotB hmB
  · exact hnotA hmA

/-- `Std.Asymm` instance for `Finset.lexLt`. -/
instance instAsymmLexLt : Std.Asymm (lexLt : Finset α → Finset α → Prop) := ⟨fun _ _ ↦ lexLt_asymm⟩

/-- Transitivity of `Finset.lexLt`. -/
theorem lexLt_trans {A B C : Finset α} (hAB : lexLt A B) (hBC : lexLt B C) : lexLt A C := by
  rw [lexLt_iff_exists_mem_notMem_forall_lt] at hAB hBC ⊢
  obtain ⟨a, haA, haB, hpreAB⟩ := hAB
  obtain ⟨b, hbB, hbC, hpreBC⟩ := hBC
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact ⟨a, haA, fun haC ↦ haB ((hpreBC a hab).mpr haC),
      fun x hxa ↦ (hpreAB x hxa).trans (hpreBC x (hxa.trans hab))⟩
  · exact (haB hbB).elim
  · exact ⟨b, (hpreAB b hba).mpr hbB, hbC,
      fun x hxb ↦ (hpreAB x (hxb.trans hba)).trans (hpreBC x hxb)⟩

/-- `IsTrans` instance for `Finset.lexLt`. -/
instance instIsTransLexLt : IsTrans (Finset α) lexLt := ⟨fun _ _ _ ↦ lexLt_trans⟩

/-- Trichotomy of `Finset.lexLt`. -/
theorem lexLt_trichotomous (A B : Finset α) : lexLt A B ∨ A = B ∨ lexLt B A := by
  by_cases hAB : A = B
  · exact Or.inr (Or.inl hAB)
  · have hne : (A ∆ B).Nonempty := symmDiff_nonempty.mpr hAB
    rcases mem_symmDiff.mp (min'_mem (A ∆ B) hne) with ⟨hmA, _⟩ | ⟨hmB, _⟩
    · exact Or.inl ⟨hne, hmA⟩
    · have hne' : (B ∆ A).Nonempty := symmDiff_nonempty.mpr (Ne.symm hAB)
      have heq : (B ∆ A).min' hne' = (A ∆ B).min' hne := by congr 1; exact symmDiff_comm B A
      exact Or.inr (Or.inr ⟨hne', heq ▸ hmB⟩)

/-- `Std.Trichotomous` instance for `Finset.lexLt`. -/
instance instTrichotomousLexLt : Std.Trichotomous (lexLt : Finset α → Finset α → Prop) where
  trichotomous A B hAB hBA :=
    (lexLt_trichotomous A B).elim (fun h ↦ (hAB h).elim) (fun h ↦ h.elim id fun h' ↦ (hBA h').elim)

/-- `IsStrictTotalOrder` instance for `Finset.lexLt`. -/
instance instIsStrictTotalOrderLexLt : IsStrictTotalOrder (Finset α) lexLt where

/-- Equivalent characterization of `lexLt` via set-difference minima on distinct sets of equal
cardinality: if `#A = #B` and `A ≠ B`, then `lexLt A B` holds iff
`(A \ B).min' ... < (B \ A).min' ...`. -/
theorem lexLt_iff_min'_sdiff {A B : Finset α} (hcard : #A = #B) (hne : A ≠ B) :
    lexLt A B ↔
      (A \ B).min' (sdiff_nonempty.mpr fun hsub ↦ hne (eq_of_subset_of_card_le hsub hcard.ge)) <
        (B \ A).min'
          (sdiff_nonempty.mpr fun hsub ↦ hne.symm (eq_of_subset_of_card_le hsub hcard.le)) := by
  have hAB : (A \ B).Nonempty :=
    sdiff_nonempty.mpr fun hsub ↦ hne (eq_of_subset_of_card_le hsub hcard.ge)
  have hBA : (B \ A).Nonempty :=
    sdiff_nonempty.mpr fun hsub ↦ hne.symm (eq_of_subset_of_card_le hsub hcard.le)
  have hsymm : (A ∆ B).Nonempty := symmDiff_nonempty.mpr hne
  rw [lexLt_iff]
  set x := (A \ B).min' hAB
  set y := (B \ A).min' hBA
  have hx : x ∈ A \ B := min'_mem (A \ B) hAB
  have hy : y ∈ B \ A := min'_mem (B \ A) hBA
  have hxy_ne : x ≠ y := fun h ↦ (mem_sdiff.mp hx).2 (h ▸ (mem_sdiff.mp hy).1)
  constructor
  · rintro ⟨_, hmA⟩
    set m := (A ∆ B).min' hsymm
    have hmAB : m ∈ A \ B := by
      rcases mem_symmDiff.mp (min'_mem (A ∆ B) hsymm) with h1 | h2
      · exact mem_sdiff.mpr h1
      · exact (h2.2 hmA).elim
    have hmx : m ≤ x := min'_le (A ∆ B) x (symmDiff_subset_sdiff hx)
    have hxm' : x ≤ m := min'_le (A \ B) m hmAB
    have hmy : m ≤ y := min'_le (A ∆ B) y (symmDiff_subset_sdiff' hy)
    exact (le_antisymm hxm' hmx ▸ hmy).lt_of_ne hxy_ne
  · intro hlt
    refine ⟨hsymm, ?_⟩
    have hmin_eq : (A ∆ B).min' hsymm = x :=
      le_antisymm (min'_le (A ∆ B) x (symmDiff_subset_sdiff hx)) <|
        le_min' (A ∆ B) hsymm x fun z hz ↦ (mem_symmDiff.mp hz).elim
          (fun hz1 ↦ min'_le (A \ B) z (mem_sdiff.mpr hz1))
          (fun hz2 ↦ hlt.le.trans (min'_le (B \ A) z (mem_sdiff.mpr hz2)))
    exact hmin_eq ▸ (mem_sdiff.mp hx).1

/-- Inserting `i ∉ F` into `F.erase j` for `i < j` produces a strictly lexicographically smaller
set `insert i (F.erase j)`. -/
theorem lexLt_insert_erase_of_lt [DecidableEq α] {i j : α} {F : Finset α} (hij : i < j)
    (hi : i ∉ F) : lexLt (insert i (F.erase j)) F := by
  rw [lexLt_iff_exists_mem_notMem_forall_lt]
  refine ⟨i, mem_insert_self i (F.erase j), hi, fun b hbi ↦ ?_⟩
  rw [mem_insert, mem_erase]
  exact ⟨fun h ↦ h.elim (fun h' ↦ (hbi.ne h').elim) And.right,
    fun hbF ↦ Or.inr ⟨(hbi.trans hij).ne, hbF⟩⟩

/-- Applying `UV.compress {i} {j} F` when `i < j`, `i ∉ F`, and `j ∈ F` produces a set strictly
lexicographically below `F`. -/
theorem lexLt_uvCompress_singleton [DecidableEq α] {i j : α} {F : Finset α} (hij : i < j)
    (hi : i ∉ F) (hj : j ∈ F) : lexLt (UV.compress {i} {j} F) F := by
  have hcond : Disjoint {i} F ∧ ({j} : Finset α) ≤ F := by simp [hi, hj]
  have heq : UV.compress {i} {j} F = insert i (F.erase j) := by
    rw [UV.compress, ite_eq_left hcond]
    ext x; simp only [mem_sdiff, mem_union, mem_singleton, mem_insert, mem_erase]
    exact ⟨fun ⟨hx, hxj⟩ ↦ hx.elim (fun hxF ↦ Or.inr ⟨hxj, hxF⟩) Or.inl,
      fun hx ↦ hx.elim (fun hxi ↦ ⟨Or.inr hxi, hxi ▸ hij.ne⟩) fun ⟨hxj, hxF⟩ ↦ ⟨Or.inl hxF, hxj⟩⟩
  exact heq ▸ lexLt_insert_erase_of_lt hij hi

/-- Elementary left-shift decrease in `lexLt`: if `i < j`, `i ∉ F`, and `j ∈ F`, then the shifted
singleton family `coordShift i j {F}` equals `{insert i (F.erase j)}` and its member satisfies
`lexLt (insert i (F.erase j)) F`. -/
theorem lexLt_coordShift [DecidableEq α] {i j : α} {F : Finset α} (hij : i < j)
    (hi : i ∉ F) (hj : j ∈ F) :
    coordShift i j ({F} : Finset (Finset α)) = {insert i (F.erase j)} ∧
      lexLt (insert i (F.erase j)) F := by
  refine ⟨?_, lexLt_insert_erase_of_lt hij hi⟩
  ext G; simp only [mem_coordShift, mem_singleton]
  constructor
  · rintro (⟨rfl, hfix⟩ | ⟨_, hiG, hjG, hins⟩)
    · exact (hi (hfix hi hj ▸ mem_insert_self i (G.erase j))).elim
    · rw [← hins, erase_insert (mt mem_of_mem_erase hjG), insert_erase hiG]
  · rintro rfl
    refine Or.inr ⟨fun heq ↦ hi (heq ▸ mem_insert_self i (F.erase j)),
      mem_insert_self i (F.erase j), ?_, ?_⟩
    · simp [hij.ne']
    · rw [erase_insert (mt mem_of_mem_erase hi), insert_erase hj]

end LexOrder

/-! ### 2. Duality between `lexLt` on `Fin n` and `Colex (Finset (Fin n))` -/

section ColexDuality
variable {n : ℕ}

/-- Image of a finite subset `A ⊆ Fin n` under the order-reversing involution `Fin.rev`. -/
def revSet (A : Finset (Fin n)) : Finset (Fin n) := A.image Fin.rev

/-- Definitional unfolding of `Finset.revSet`. -/
theorem revSet_def (A : Finset (Fin n)) : revSet A = A.image Fin.rev := rfl

@[simp, grind =] theorem mem_revSet {x : Fin n} {A : Finset (Fin n)} :
    x ∈ revSet A ↔ x.rev ∈ A := by
  rw [revSet_def, mem_image]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rwa [← hyx, Fin.rev_rev], fun hx ↦ ⟨x.rev, hx, Fin.rev_rev x⟩⟩

@[simp] theorem revSet_empty : revSet (∅ : Finset (Fin n)) = ∅ := by simp [revSet_def]

@[simp] theorem revSet_univ : revSet (univ : Finset (Fin n)) = univ := by ext x; simp

@[simp] theorem revSet_revSet (A : Finset (Fin n)) : revSet (revSet A) = A := by ext x; simp

/-- Injectivity of `Finset.revSet`. -/
theorem revSet_injective : Function.Injective (@revSet n) :=
  Function.Involutive.injective revSet_revSet

@[simp] theorem revSet_inj {A B : Finset (Fin n)} : revSet A = revSet B ↔ A = B :=
  revSet_injective.eq_iff

@[simp] theorem card_revSet (A : Finset (Fin n)) : #(revSet A) = #A :=
  card_image_of_injective A Fin.rev_injective

@[simp] theorem revSet_compl (A : Finset (Fin n)) : revSet Aᶜ = (revSet A)ᶜ := by ext x; simp

@[simp] theorem revSet_inter (A B : Finset (Fin n)) : revSet (A ∩ B) = revSet A ∩ revSet B := by
  ext x; simp

@[simp]
theorem revSet_disjoint_iff {A B : Finset (Fin n)} :
    Disjoint (revSet A) (revSet B) ↔ Disjoint A B := by
  rw [disjoint_left, disjoint_left]
  exact ⟨fun h x hxA hxB ↦
      @h x.rev (mem_revSet.mpr (by rwa [Fin.rev_rev])) (mem_revSet.mpr (by rwa [Fin.rev_rev])),
    fun h x hxA hxB ↦ h (mem_revSet.mp hxA) (mem_revSet.mp hxB)⟩

/-- Order-reversed complement `(A.image Fin.rev)ᶜ` of a finite subset `A ⊆ Fin n`. This maps
`(Finset (Fin n), lexLt)` covariantly onto `Colex (Finset (Fin n))`. -/
def revCompl (A : Finset (Fin n)) : Finset (Fin n) := (A.image Fin.rev)ᶜ

/-- Definitional unfolding of `Finset.revCompl`. -/
theorem revCompl_def (A : Finset (Fin n)) : revCompl A = (A.image Fin.rev)ᶜ := rfl

/-- Relation between `revCompl` and `revSet`: `revCompl A = (revSet A)ᶜ`. -/
theorem revCompl_eq_compl_revSet (A : Finset (Fin n)) : revCompl A = (revSet A)ᶜ := rfl

@[simp, grind =] theorem mem_revCompl {x : Fin n} {A : Finset (Fin n)} :
    x ∈ revCompl A ↔ x.rev ∉ A := by
  rw [revCompl_eq_compl_revSet, mem_compl, mem_revSet]

@[simp] theorem revCompl_empty : revCompl (∅ : Finset (Fin n)) = univ := by ext x; simp

@[simp] theorem revCompl_univ : revCompl (univ : Finset (Fin n)) = ∅ := by ext x; simp

@[simp] theorem revCompl_revCompl (A : Finset (Fin n)) : revCompl (revCompl A) = A := by ext x; simp

/-- Injectivity of `Finset.revCompl`. -/
theorem revCompl_injective : Function.Injective (@revCompl n) :=
  Function.Involutive.injective revCompl_revCompl

@[simp] theorem revCompl_inj {A B : Finset (Fin n)} : revCompl A = revCompl B ↔ A = B :=
  revCompl_injective.eq_iff

@[simp] theorem card_revCompl (A : Finset (Fin n)) : #(revCompl A) = n - #A := by
  rw [revCompl_eq_compl_revSet, card_compl, Fintype.card_fin, card_revSet]

/-- Contravariant duality between `lexLt` and `Colex` via `revSet`: `lexLt A B` holds iff
`toColex (revSet B) < toColex (revSet A)`. -/
theorem lexLt_iff_toColex_revSet {A B : Finset (Fin n)} :
    lexLt A B ↔ toColex (revSet B) < toColex (revSet A) := by
  rw [lexLt_iff_exists_mem_notMem_forall_lt, Colex.lt_iff_exists_filter_lt]
  constructor
  · rintro ⟨a, haA, haB, hpre⟩
    refine ⟨a.rev, mem_sdiff.mpr ⟨mem_revSet.mpr (by simpa), mem_revSet.not.mpr (by simpa)⟩, ?_⟩
    ext x; simp only [mem_filter, mem_revSet]
    exact and_congr_left fun hxa ↦ (hpre x.rev (Fin.rev_lt_iff.mp hxa)).symm
  · rintro ⟨w, hw, hflt⟩
    rcases mem_sdiff.mp hw with ⟨hwA, hwB⟩
    rw [mem_revSet] at hwA hwB
    refine ⟨w.rev, hwA, hwB, fun b hbw ↦ ?_⟩
    have hiff := Finset.ext_iff.mp hflt b.rev
    simpa [Fin.lt_rev_iff.mpr hbw] using hiff.symm

/-- Covariant duality between `lexLt` and `Colex` via `revCompl`: `lexLt A B` holds iff
`toColex (revCompl A) < toColex (revCompl B)`. -/
theorem lexLt_iff_toColex_revCompl {A B : Finset (Fin n)} :
    lexLt A B ↔ toColex (revCompl A) < toColex (revCompl B) := by
  rw [lexLt_iff_exists_mem_notMem_forall_lt, Colex.lt_iff_exists_filter_lt]
  constructor
  · rintro ⟨a, haA, haB, hpre⟩
    refine ⟨a.rev, mem_sdiff.mpr ⟨mem_revCompl.mpr (by simpa), mem_revCompl.not.mpr (by simpa)⟩, ?_⟩
    ext x; simp only [mem_filter, mem_revCompl]
    exact and_congr_left fun hxa ↦ (hpre x.rev (Fin.rev_lt_iff.mp hxa)).not
  · rintro ⟨w, hw, hflt⟩
    rcases mem_sdiff.mp hw with ⟨hwB, hwA⟩
    rw [mem_revCompl] at hwB hwA; push Not at hwA
    refine ⟨w.rev, hwA, hwB, fun b hbw ↦ ?_⟩
    have hiff := Finset.ext_iff.mp hflt b.rev
    simp only [mem_filter, mem_revCompl, Fin.rev_rev, Fin.lt_rev_iff.mpr hbw, and_true] at hiff
    exact not_iff_not.mp hiff

/-- Order isomorphism `(Finset (Fin n), lexLt) ≃r (Colex (Finset (Fin n)), (· < ·))` induced by
`revCompl`. -/
def revComplRelIso (n : ℕ) :
    ((lexLt : Finset (Fin n) → Finset (Fin n) → Prop)) ≃r
      ((· < ·) : Colex (Finset (Fin n)) → Colex (Finset (Fin n)) → Prop) where
  toFun A := toColex (revCompl A)
  invFun s := revCompl (ofColex s)
  left_inv A := revCompl_revCompl A
  right_inv s := by simp
  map_rel_iff' := lexLt_iff_toColex_revCompl.symm

@[simp] theorem revComplRelIso_apply (A : Finset (Fin n)) :
    revComplRelIso n A = toColex (revCompl A) := rfl

@[simp] theorem revComplRelIso_symm_apply (s : Colex (Finset (Fin n))) :
    (revComplRelIso n).symm s = revCompl (ofColex s) := rfl

end ColexDuality

/-! ### 3. Lexicographic initial segments -/

section LexInitSeg

/-- A finite family `𝒜` of finite subsets of a linearly ordered type `α` is a *lexicographic initial
segment* of `k`-element sets if `𝒜` is `k`-uniform (`Set.Sized k`) and downward closed under `lexLt`
among `k`-element subsets of `α`. -/
def IsLexInitSeg {α : Type*} [LinearOrder α] (𝒜 : Finset (Finset α)) (k : ℕ) : Prop :=
  (𝒜 : Set (Finset α)).Sized k ∧ ∀ ⦃A B : Finset α⦄, A ∈ 𝒜 → #B = k → lexLt B A → B ∈ 𝒜

/-- Definitional unfolding of `Finset.IsLexInitSeg`. -/
theorem isLexInitSeg_def {α : Type*} [LinearOrder α] (𝒜 : Finset (Finset α)) (k : ℕ) :
    IsLexInitSeg 𝒜 k =
      ((𝒜 : Set (Finset α)).Sized k ∧
        ∀ ⦃A B : Finset α⦄, A ∈ 𝒜 → #B = k → lexLt B A → B ∈ 𝒜) := rfl

/-- Unfolding equivalence for `Finset.IsLexInitSeg`. -/
@[grind =] theorem isLexInitSeg_iff {α : Type*} [LinearOrder α] {𝒜 : Finset (Finset α)} {k : ℕ} :
    IsLexInitSeg 𝒜 k ↔
      (𝒜 : Set (Finset α)).Sized k ∧ ∀ ⦃A B : Finset α⦄, A ∈ 𝒜 → #B = k → lexLt B A → B ∈ 𝒜 :=
  Iff.rfl

/-- Every `k`-uniform lexicographic initial segment is `k`-sized. -/
theorem IsLexInitSeg.sized {α : Type*} [LinearOrder α] {𝒜 : Finset (Finset α)} {k : ℕ}
    (h : IsLexInitSeg 𝒜 k) : (𝒜 : Set (Finset α)).Sized k := h.1

/-- Downward closure of `IsLexInitSeg` under `lexLt` on `k`-sets. -/
theorem IsLexInitSeg.mem_of_lexLt {α : Type*} [LinearOrder α] {𝒜 : Finset (Finset α)} {k : ℕ}
    (h : IsLexInitSeg 𝒜 k) {A B : Finset α} (hA : A ∈ 𝒜) (hB : #B = k) (hlt : lexLt B A) :
    B ∈ 𝒜 := h.2 hA hB hlt

@[simp] theorem isLexInitSeg_empty {α : Type*} [LinearOrder α] (k : ℕ) :
    IsLexInitSeg (∅ : Finset (Finset α)) k :=
  ⟨by simp [Set.Sized], fun _ _ hA ↦ (notMem_empty _ hA).elim⟩

/-- Any two `k`-uniform lexicographic initial segments on the same linearly ordered ground type are
comparable by inclusion. -/
theorem IsLexInitSeg.total {α : Type*} [LinearOrder α] {𝒜₁ 𝒜₂ : Finset (Finset α)} {k : ℕ}
    (h₁ : IsLexInitSeg 𝒜₁ k) (h₂ : IsLexInitSeg 𝒜₂ k) : 𝒜₁ ⊆ 𝒜₂ ∨ 𝒜₂ ⊆ 𝒜₁ := by
  simp_rw [← sdiff_eq_empty_iff_subset]
  by_contra! h
  obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := h
  rw [mem_sdiff] at hA hB
  rcases lexLt_trichotomous A B with hAB | rfl | hBA
  · exact hA.2 (h₂.mem_of_lexLt hB.1 (h₁.sized hA.1) hAB)
  · exact hB.2 hA.1
  · exact hB.2 (h₁.mem_of_lexLt hA.1 (h₂.sized hB.1) hBA)

/-- Two `k`-uniform lexicographic initial segments of the same cardinality are equal. -/
theorem IsLexInitSeg.eq_of_card_eq {α : Type*} [LinearOrder α] {𝒜₁ 𝒜₂ : Finset (Finset α)} {k : ℕ}
    (h₁ : IsLexInitSeg 𝒜₁ k) (h₂ : IsLexInitSeg 𝒜₂ k) (hcard : #𝒜₁ = #𝒜₂) : 𝒜₁ = 𝒜₂ :=
  (h₁.total h₂).elim (fun h ↦ eq_of_subset_of_card_le h hcard.ge)
    fun h ↦ (eq_of_subset_of_card_le h hcard.le).symm

/-- Every `k`-uniform lexicographic initial segment is left-compressed. -/
theorem IsLexInitSeg.isLeftCompressed {α : Type*} [LinearOrder α] {𝒜 : Finset (Finset α)} {k : ℕ}
    (h𝒜 : IsLexInitSeg 𝒜 k) : IsLeftCompressed 𝒜 := by
  rw [isLeftCompressed_iff_forall_mem_insert_erase]
  intro i j hij A hA hj hi
  have hcard : #(insert i (A.erase j)) = k := by
    rw [card_insert_of_notMem (mt mem_of_mem_erase hi), card_erase_of_mem hj, h𝒜.sized hA,
      Nat.sub_add_cancel (by rw [← h𝒜.sized hA]; exact card_pos.mpr ⟨j, hj⟩)]
  exact h𝒜.mem_of_lexLt hA hcard (lexLt_insert_erase_of_lt hij hi)

/-- Covariant bridge between `IsLexInitSeg` on `Fin n` and Mathlib's `Colex.IsInitSeg`: for
`k ≤ n`, `𝒜` is a `k`-uniform lexicographic initial segment iff `𝒜.image revCompl` is an
`(n - k)`-uniform colexicographic initial segment. -/
theorem isLexInitSeg_iff_colex_image_revCompl {n k : ℕ} (hk : k ≤ n)
    {𝒜 : Finset (Finset (Fin n))} :
    IsLexInitSeg 𝒜 k ↔ Colex.IsInitSeg (𝒜.image revCompl) (n - k) := by
  constructor
  · rintro ⟨hsz, hdown⟩
    refine ⟨fun C hC ↦ ?_, fun C D hC ⟨hlt, hDcard⟩ ↦ ?_⟩
    · rcases mem_image.mp (mem_coe.mp hC) with ⟨A, hA, rfl⟩
      rw [card_revCompl, hsz hA]
    · rcases mem_image.mp hC with ⟨A, hA, rfl⟩
      refine mem_image.mpr ⟨revCompl D, hdown hA ?_ ?_, revCompl_revCompl D⟩
      · have hDle : #D ≤ n := (card_le_univ D).trans_eq (Fintype.card_fin n)
        rw [card_revCompl, hDcard]; omega
      · rwa [lexLt_iff_toColex_revCompl, revCompl_revCompl]
  · rintro ⟨hsz, hdown⟩
    refine ⟨fun A hA ↦ ?_, fun A B hA hB hlt ↦ ?_⟩
    · have hc : #(revCompl A) = n - k := hsz (mem_image_of_mem revCompl hA)
      have hAle : #A ≤ n := (card_le_univ A).trans_eq (Fintype.card_fin n)
      rw [card_revCompl] at hc; omega
    · rcases mem_image.mp
        (hdown (mem_image_of_mem revCompl hA)
          ⟨lexLt_iff_toColex_revCompl.mp hlt, by rw [card_revCompl, hB]⟩) with ⟨_, hB', hBeq⟩
      rwa [← revCompl_inj.mp hBeq]

/-- The lexicographic initial segment `ℒ(n, k, m)` of the first `m` `k`-element subsets of `Fin n`
under `Finset.lexLt`. -/
def lexInitSeg (n k m : ℕ) : Finset (Finset (Fin n)) :=
  ((univ : Finset (Fin n)).powersetCard k).filter fun A ↦
    #{B ∈ (univ : Finset (Fin n)).powersetCard k | lexLt B A} < m

/-- Definitional unfolding of `Finset.lexInitSeg`. -/
theorem lexInitSeg_def (n k m : ℕ) :
    lexInitSeg n k m =
      ((univ : Finset (Fin n)).powersetCard k).filter fun A ↦
        #{B ∈ (univ : Finset (Fin n)).powersetCard k | lexLt B A} < m := rfl

/-- Membership characterization for `Finset.lexInitSeg`. -/
@[simp, grind =] theorem mem_lexInitSeg {n k m : ℕ} {A : Finset (Fin n)} :
    A ∈ lexInitSeg n k m ↔
      #A = k ∧ #{B ∈ (univ : Finset (Fin n)).powersetCard k | lexLt B A} < m := by
  simp [lexInitSeg_def]

@[simp] theorem lexInitSeg_zero (n k : ℕ) : lexInitSeg n k 0 = ∅ := by ext A; simp

/-- When `n.choose k ≤ m`, `lexInitSeg n k m` equals `univ.powersetCard k`. -/
theorem lexInitSeg_eq_powersetCard_of_le {n k m : ℕ} (hm : n.choose k ≤ m) :
    lexInitSeg n k m = (univ : Finset (Fin n)).powersetCard k := by
  ext A; simp only [mem_lexInitSeg, mem_powersetCard_univ]
  refine ⟨And.left, fun hA ↦ ⟨hA, ?_⟩⟩
  have hssub : {B ∈ (univ : Finset (Fin n)).powersetCard k | lexLt B A} ⊂
      (univ : Finset (Fin n)).powersetCard k :=
    (ssubset_iff_of_subset (filter_subset _ _)).mpr
      ⟨A, mem_powersetCard_univ.mpr hA, fun hmem ↦ lexLt_irrefl A (mem_filter.mp hmem).2⟩
  exact (card_lt_card hssub).trans_le (by simpa using hm)

/-- Every `lexInitSeg n k m` is `k`-uniform (`Set.Sized k`). -/
theorem sized_lexInitSeg (n k m : ℕ) : (lexInitSeg n k m : Set (Finset (Fin n))).Sized k :=
  fun _ hA ↦ (mem_lexInitSeg.mp hA).1

/-- Monotonicity of `lexInitSeg n k m` in the length parameter `m`. -/
theorem lexInitSeg_mono {n k m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    lexInitSeg n k m₁ ⊆ lexInitSeg n k m₂ := fun _ hA ↦
  mem_lexInitSeg.mpr ⟨(mem_lexInitSeg.mp hA).1, (mem_lexInitSeg.mp hA).2.trans_le h⟩

/-- Every `lexInitSeg n k m` satisfies `IsLexInitSeg`. -/
theorem isLexInitSeg_lexInitSeg (n k m : ℕ) : IsLexInitSeg (lexInitSeg n k m) k := by
  refine ⟨sized_lexInitSeg n k m, fun A B hA hB hBA ↦ ?_⟩
  rw [mem_lexInitSeg] at hA ⊢
  exact ⟨hB, (card_le_card fun C hC ↦ mem_filter.mpr
    ⟨(mem_filter.mp hC).1, lexLt_trans (mem_filter.mp hC).2 hBA⟩).trans_lt hA.2⟩

/-- Every `lexInitSeg n k m` is left-compressed. -/
theorem isLeftCompressed_lexInitSeg (n k m : ℕ) : IsLeftCompressed (lexInitSeg n k m) :=
  (isLexInitSeg_lexInitSeg n k m).isLeftCompressed

/-- Exact cardinality of `lexInitSeg n k m`: `#(lexInitSeg n k m) = min m (n.choose k)`. -/
@[simp] theorem card_lexInitSeg (n k m : ℕ) : #(lexInitSeg n k m) = min m (n.choose k) := by
  set U : Finset (Colex (Finset (Fin n))) :=
    ((univ : Finset (Fin n)).powersetCard k).image fun A ↦ toColex (revCompl A)
  have hU_card : #U = n.choose k := by
    rw [card_image_of_injective _ fun A B h ↦ revCompl_injective (toColex_inj.mp h),
      card_powersetCard, card_univ, Fintype.card_fin]
  let f : Fin (n.choose k) ↪o Colex (Finset (Fin n)) := U.orderEmbOfFin hU_card
  have hf_mem : ∀ i : Fin (n.choose k), f i ∈ U := U.orderEmbOfFin_mem hU_card
  have hf_surj : ∀ u ∈ U, ∃ i : Fin (n.choose k), f i = u := fun u hu ↦ by
    have hu' : u ∈ (U : Set (Colex (Finset (Fin n)))) := hu
    rwa [← U.range_orderEmbOfFin hU_card] at hu'
  have hrank : ∀ i : Fin (n.choose k),
      #{B ∈ (univ : Finset (Fin n)).powersetCard k |
          lexLt B (revCompl (ofColex (f i)))} = i.val := fun i ↦ by
    have heq_set :
        {B ∈ (univ : Finset (Fin n)).powersetCard k | lexLt B (revCompl (ofColex (f i)))} =
          (finInitialSegment (n.choose k) i.val).image fun j ↦ revCompl (ofColex (f j)) := by
      ext B; simp only [mem_filter, mem_powersetCard_univ, mem_image, mem_finInitialSegment]
      constructor
      · rintro ⟨hBk, hlt⟩
        obtain ⟨j, hj⟩ := hf_surj _ (mem_image_of_mem _ (mem_powersetCard_univ.mpr hBk))
        refine ⟨j, ?_, by rw [hj, ofColex_toColex, revCompl_revCompl]⟩
        have hlt' := lexLt_iff_toColex_revCompl.mp hlt
        rw [revCompl_revCompl, toColex_ofColex, ← hj] at hlt'
        exact f.lt_iff_lt.mp hlt'
      · rintro ⟨j, hji, rfl⟩
        rcases mem_image.mp (hf_mem j) with ⟨C, hCk, hCeq⟩
        have hrev : revCompl (ofColex (f j)) = C := by
          rw [← hCeq, ofColex_toColex, revCompl_revCompl]
        rw [hrev]
        refine ⟨mem_powersetCard_univ.mp hCk, lexLt_iff_toColex_revCompl.mpr ?_⟩
        rw [hCeq, revCompl_revCompl, toColex_ofColex]
        exact f.lt_iff_lt.mpr hji
    rw [heq_set, card_image_of_injective _ fun j₁ j₂ h ↦
        f.injective (by simpa using congrArg (fun X ↦ toColex (revCompl X)) h),
      card_finInitialSegment_of_le i.isLt.le]
  have himg : lexInitSeg n k m =
      (finInitialSegment (n.choose k) m).image fun i ↦ revCompl (ofColex (f i)) := by
    ext A; simp only [mem_lexInitSeg, mem_image, mem_finInitialSegment]
    constructor
    · rintro ⟨hAk, hlt⟩
      obtain ⟨i, hi⟩ := hf_surj _ (mem_image_of_mem _ (mem_powersetCard_univ.mpr hAk))
      have hA_eq : revCompl (ofColex (f i)) = A := by rw [hi, ofColex_toColex, revCompl_revCompl]
      exact ⟨i, by have hr := hrank i; rw [hA_eq] at hr; rwa [← hr], hA_eq⟩
    · rintro ⟨i, him, rfl⟩
      rcases mem_image.mp (hf_mem i) with ⟨C, hCk, hCeq⟩
      exact ⟨by rw [← hCeq, ofColex_toColex, revCompl_revCompl]; exact mem_powersetCard_univ.mp hCk,
        (hrank i).trans_lt him⟩
  rw [himg, card_image_of_injective _ fun i j hij ↦
      f.injective (by simpa using congrArg (fun X ↦ toColex (revCompl X)) hij),
    card_finInitialSegment, min_comm]

/-- When `m ≤ n.choose k`, `#(lexInitSeg n k m) = m`. -/
theorem card_lexInitSeg_of_le {n k m : ℕ} (hm : m ≤ n.choose k) : #(lexInitSeg n k m) = m := by
  rw [card_lexInitSeg, min_eq_left hm]

/-- Strict inclusion between lexicographic initial segments when `m₁ < m₂ ≤ n.choose k`. -/
theorem lexInitSeg_ssubset_of_lt {n k m₁ m₂ : ℕ} (hlt : m₁ < m₂) (hm₂ : m₂ ≤ n.choose k) :
    lexInitSeg n k m₁ ⊂ lexInitSeg n k m₂ := by
  refine (lexInitSeg_mono hlt.le).ssubset_of_ne fun heq ↦ ?_
  have hc := congrArg card heq
  rw [card_lexInitSeg_of_le (hlt.le.trans hm₂), card_lexInitSeg_of_le hm₂] at hc
  exact hlt.ne hc

/-- Characterization of `IsLexInitSeg` on `Fin n`: `𝒜` is a `k`-uniform lexicographic initial
segment iff `𝒜 = lexInitSeg n k #𝒜`. -/
theorem isLexInitSeg_iff_eq_lexInitSeg {n k : ℕ} {𝒜 : Finset (Finset (Fin n))} :
    IsLexInitSeg 𝒜 k ↔ 𝒜 = lexInitSeg n k #𝒜 := by
  refine ⟨fun h𝒜 ↦ ?_, fun heq ↦ heq ▸ isLexInitSeg_lexInitSeg n k #𝒜⟩
  have hle : #𝒜 ≤ n.choose k := by simpa [Fintype.card_fin] using h𝒜.sized.card_le
  exact h𝒜.eq_of_card_eq (isLexInitSeg_lexInitSeg n k #𝒜) (card_lexInitSeg_of_le hle).symm

private lemma card_filter_prefix_powersetCard {n k s : ℕ} (hsk : s ≤ k) (hsn : s ≤ n) :
    #({A ∈ (univ : Finset (Fin n)).powersetCard k | ∀ x : Fin n, x.val < s → x ∈ A}) =
      (n - s).choose (k - s) := by
  set P := finInitialSegment n s
  have hP_card : #P = s := card_finInitialSegment_of_le hsn
  have heq : {A ∈ (univ : Finset (Fin n)).powersetCard k | ∀ x : Fin n, x.val < s → x ∈ A} =
      ((univ \ P).powersetCard (k - s)).image fun C ↦ P ∪ C := by
    ext A; simp only [mem_filter, mem_image, mem_powersetCard]
    constructor
    · rintro ⟨⟨_, hAk⟩, hpre⟩
      have hPA : P ⊆ A := fun x hx ↦ hpre x (mem_finInitialSegment.mp hx)
      refine ⟨A \ P, ⟨sdiff_subset_sdiff (subset_univ A) Subset.rfl, ?_⟩, union_sdiff_of_subset hPA⟩
      rw [card_sdiff_of_subset hPA, hAk, hP_card]
    · rintro ⟨C, ⟨hCU, hCcard⟩, rfl⟩
      have hdisj : Disjoint P C := disjoint_sdiff_self_right.mono_right hCU
      rw [card_union_of_disjoint hdisj, hP_card, hCcard, Nat.add_sub_of_le hsk]
      exact ⟨⟨subset_univ _, rfl⟩, fun x hx ↦ mem_union_left C (mem_finInitialSegment.mpr hx)⟩
  rw [heq, card_image_of_injOn, card_powersetCard, card_sdiff_of_subset (subset_univ P),
    card_univ, Fintype.card_fin, hP_card]
  intro C₁ hC₁ C₂ hC₂ hU
  have hd₁ : Disjoint P C₁ := disjoint_sdiff_self_right.mono_right (mem_powersetCard.mp hC₁).1
  have hd₂ : Disjoint P C₂ := disjoint_sdiff_self_right.mono_right (mem_powersetCard.mp hC₂).1
  dsimp only at hU
  rw [← union_sdiff_cancel_left hd₁, ← union_sdiff_cancel_left hd₂, hU]

/-- Exact prefix characterization of `lexInitSeg`: for `s ≤ k`, the lexicographic initial segment of
length `(n - s).choose (k - s)` consists of all `k`-element subsets of `Fin n` containing every
`x : Fin n` with `x.val < s`. -/
theorem lexInitSeg_choose_sub {n k s : ℕ} (hsk : s ≤ k) :
    lexInitSeg n k ((n - s).choose (k - s)) =
      ((univ : Finset (Fin n)).powersetCard k).filter fun A ↦ ∀ x : Fin n, x.val < s → x ∈ A := by
  by_cases hkn : k ≤ n
  · set 𝒮 := ((univ : Finset (Fin n)).powersetCard k).filter
      fun A ↦ ∀ x : Fin n, x.val < s → x ∈ A
    have h𝒮_card : #𝒮 = (n - s).choose (k - s) :=
      card_filter_prefix_powersetCard hsk (hsk.trans hkn)
    have h𝒮_init : IsLexInitSeg 𝒮 k := by
      refine ⟨fun A hA ↦ (mem_powersetCard.mp (mem_filter.mp hA).1).2, fun A B hA hB hBA ↦ ?_⟩
      rw [mem_filter, mem_powersetCard_univ]
      refine ⟨hB, fun x hxs ↦ ?_⟩
      rcases lexLt_iff_exists_mem_notMem_forall_lt.mp hBA with ⟨a, -, haA, hpre⟩
      have hxa : x < a := by
        by_contra! hle; exact haA ((mem_filter.mp hA).2 a (lt_of_le_of_lt hle hxs))
      exact (hpre x hxa).mpr ((mem_filter.mp hA).2 x hxs)
    exact h𝒮_card ▸ (isLexInitSeg_iff_eq_lexInitSeg.mp h𝒮_init).symm
  · have hemp : (univ : Finset (Fin n)).powersetCard k = ∅ := by
      rw [← card_eq_zero, card_powersetCard, card_univ, Fintype.card_fin]
      exact Nat.choose_eq_zero_of_lt (lt_of_not_ge hkn)
    simp [lexInitSeg_def, hemp]

/-- Principal-star specialization of `lexInitSeg_choose_sub` at `s = 1`: for `1 ≤ k` and
`[NeZero n]`, `lexInitSeg n k ((n - 1).choose (k - 1))` is the principal star of `k`-element
subsets of `Fin n` containing `0`. -/
theorem lexInitSeg_choose_pred {n k : ℕ} [NeZero n] (hk : 1 ≤ k) :
    lexInitSeg n k ((n - 1).choose (k - 1)) =
      ((univ : Finset (Fin n)).powersetCard k).filter fun A ↦ (0 : Fin n) ∈ A := by
  rw [lexInitSeg_choose_sub hk]
  refine filter_congr fun A _ ↦ ⟨fun h ↦ h 0 (by rw [Fin.val_zero]; exact Nat.zero_lt_one),
    fun h0 x hx ↦ ?_⟩
  rwa [show x = 0 from Fin.ext (by rw [Fin.val_zero]; omega)]

end LexInitSeg

/-! ### 4. Hilton's lemma on lexicographic initial segments -/

section HiltonLemma
private lemma mem_image_revCompl {n : ℕ} {𝒜 : Finset (Finset (Fin n))} {A : Finset (Fin n)} :
    A ∈ 𝒜.image revCompl ↔ revCompl A ∈ 𝒜 :=
  mem_image.trans ⟨fun ⟨_, hB, hBA⟩ ↦ by rwa [← hBA, revCompl_revCompl],
    fun h ↦ ⟨revCompl A, h, revCompl_revCompl A⟩⟩

private lemma mem_image_revSet {n : ℕ} {𝒜 : Finset (Finset (Fin n))} {A : Finset (Fin n)} :
    A ∈ 𝒜.image revSet ↔ revSet A ∈ 𝒜 :=
  mem_image.trans ⟨fun ⟨_, hB, hBA⟩ ↦ by rwa [← hBA, revSet_revSet],
    fun h ↦ ⟨revSet A, h, revSet_revSet A⟩⟩

private lemma image_revCompl_eq_compls_image_revSet {n : ℕ} (𝒜 : Finset (Finset (Fin n))) :
    𝒜.image revCompl = (𝒜.image revSet)ᶜˢ := by
  ext A; rw [mem_image_revCompl, mem_compls, mem_image_revSet, revCompl_eq_compl_revSet,
    revSet_compl]

private lemma crossIntersecting_image_revSet {n : ℕ} {𝒜 ℬ : Finset (Finset (Fin n))}
    (h : Set.CrossIntersecting (𝒜 : Set (Finset (Fin n))) (ℬ : Set (Finset (Fin n)))) :
    Set.CrossIntersecting ((𝒜.image revSet : Finset (Finset (Fin n))) : Set (Finset (Fin n)))
      ((ℬ.image revSet : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := fun A hA B hB ↦ by
  rw [mem_coe, mem_image_revSet] at hA hB; rw [← revSet_disjoint_iff]; exact h hA hB

private lemma isInitSeg_shadow_iterate {n d r : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h : Colex.IsInitSeg 𝒜 r) : Colex.IsInitSeg (∂^[d] 𝒜) (r - d) := by
  induction d generalizing r 𝒜 with
  | zero => simpa using h
  | succ d ih =>
    rw [Function.iterate_succ_apply, show r - (d + 1) = r - 1 - d by omega]
    exact ih h.shadow

private lemma isInitSeg_powersetCard_sdiff_image_revSet {n k : ℕ}
    {𝒜 : Finset (Finset (Fin n))} (h𝒜 : IsLexInitSeg 𝒜 k) :
    Colex.IsInitSeg (((univ : Finset (Fin n)).powersetCard k) \ 𝒜.image revSet) k := by
  refine ⟨fun B hB ↦ mem_powersetCard_univ.mp (mem_sdiff.mp hB).1, fun B C hB ⟨hlt, hCcard⟩ ↦ ?_⟩
  rcases mem_sdiff.mp hB with ⟨hBk, hBnot⟩
  refine mem_sdiff.mpr ⟨mem_powersetCard_univ.mpr hCcard, fun hCmem ↦ hBnot ?_⟩
  rw [mem_image_revSet] at hCmem ⊢
  exact h𝒜.mem_of_lexLt hCmem (by rw [card_revSet, mem_powersetCard_univ.mp hBk])
    (by rwa [lexLt_iff_toColex_revSet, revSet_revSet, revSet_revSet])

/-- **Hilton's Lemma** (1976) on `Fin n`: if `ℱ` and `ℱ'` are cross-intersecting `k`-uniform
families on `Fin n`, then the lexicographic initial segments `lexInitSeg n k #ℱ` and
`lexInitSeg n k #ℱ'` of the same cardinalities are also cross-intersecting. -/
theorem lexInitSeg_crossIntersecting {n k : ℕ} {ℱ ℱ' : Finset (Finset (Fin n))}
    (hℱ : (ℱ : Set (Finset (Fin n))).Sized k) (hℱ' : (ℱ' : Set (Finset (Fin n))).Sized k)
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset (Fin n))) (ℱ' : Set (Finset (Fin n)))) :
    Set.CrossIntersecting (lexInitSeg n k #ℱ : Set (Finset (Fin n)))
      (lexInitSeg n k #ℱ' : Set (Finset (Fin n))) := by
  rcases eq_empty_or_nonempty ℱ with rfl | ⟨F₀, hF₀⟩
  · simp
  rcases eq_empty_or_nonempty ℱ' with rfl | ⟨_, _⟩
  · simp
  have hkn : k ≤ n := by simpa [hℱ hF₀, Fintype.card_fin] using card_le_univ F₀
  by_cases h2k : 2 * k ≤ n
  · set ℒ := lexInitSeg n k #ℱ
    set ℒ' := lexInitSeg n k #ℱ'
    have hℒ_card : #ℒ = #ℱ := card_lexInitSeg_of_le (by simpa [Fintype.card_fin] using hℱ.card_le)
    have hℒ'_card : #ℒ' = #ℱ' :=
      card_lexInitSeg_of_le (by simpa [Fintype.card_fin] using hℱ'.card_le)
    have h𝒞 : Colex.IsInitSeg (ℒ.image revCompl) (n - k) :=
      (isLexInitSeg_iff_colex_image_revCompl hkn).mp (isLexInitSeg_lexInitSeg n k #ℱ)
    have hℱ_rev :
        ((ℱ.image revCompl : Finset (Finset (Fin n))) : Set (Finset (Fin n))).Sized (n - k) :=
      fun C hC ↦ by rcases mem_image.mp (mem_coe.mp hC) with ⟨A, hA, rfl⟩; rw [card_revCompl, hℱ hA]
    have hcard_eq : #(ℒ.image revCompl) = #(ℱ.image revCompl) := by
      rw [card_image_of_injective _ revCompl_injective,
        card_image_of_injective _ revCompl_injective, hℒ_card]
    have hkk : #(∂^[n - 2 * k] (ℒ.image revCompl)) ≤ #(∂^[n - 2 * k] (ℱ.image revCompl)) :=
      iterated_kk hℱ_rev hcard_eq.le h𝒞
    have hsum_ℱ : #ℱ' + #(∂^[n - 2 * k] (ℱ.image revCompl)) ≤ n.choose k := by
      have hsz₁ : ((ℱ.image revSet : Finset (Finset (Fin n))) : Set (Finset (Fin n))).Sized k :=
        fun C hC ↦ by rcases mem_image.mp (mem_coe.mp hC) with ⟨A, hA, rfl⟩; rw [card_revSet, hℱ hA]
      have hsz₂ : ((ℱ'.image revSet : Finset (Finset (Fin n))) : Set (Finset (Fin n))).Sized k :=
        fun C hC ↦ by
          rcases mem_image.mp (mem_coe.mp hC) with ⟨A, hA, rfl⟩; rw [card_revSet, hℱ' hA]
      have htot := card_add_card_shadow_iterate_compls_le_choose_fin (by omega : k + k ≤ n)
        hsz₁ hsz₂ (crossIntersecting_image_revSet hcross)
      rwa [← image_revCompl_eq_compls_image_revSet, card_image_of_injective _ revSet_injective,
        show n - k - k = n - 2 * k by omega] at htot
    set 𝒮 := ∂^[n - 2 * k] (ℒ.image revCompl)
    set 𝒟 := ((univ : Finset (Fin n)).powersetCard k) \ ℒ'.image revSet
    have h𝒮_init : Colex.IsInitSeg 𝒮 k := by
      simpa [𝒮, show n - k - (n - 2 * k) = k by omega] using
        isInitSeg_shadow_iterate (d := n - 2 * k) h𝒞
    have h𝒟_init : Colex.IsInitSeg 𝒟 k :=
      isInitSeg_powersetCard_sdiff_image_revSet (isLexInitSeg_lexInitSeg n k #ℱ')
    have hℒ'_sub : ℒ'.image revSet ⊆ (univ : Finset (Fin n)).powersetCard k := fun C hC ↦ by
      rcases mem_image.mp hC with ⟨B, hB, rfl⟩
      exact mem_powersetCard_univ.mpr ((card_revSet B).trans (sized_lexInitSeg n k #ℱ' hB))
    have h𝒟_card : #𝒟 = n.choose k - #ℱ' := by
      rw [card_sdiff_of_subset hℒ'_sub, card_powersetCard, card_univ, Fintype.card_fin,
        card_image_of_injective _ revSet_injective, hℒ'_card]
    have hsub : 𝒮 ⊆ 𝒟 := (h𝒮_init.total h𝒟_init).elim id fun h2 ↦
      (eq_of_subset_of_card_le h2 (by omega : #𝒮 ≤ #𝒟)).symm.subset
    intro A hA B hB hdisj
    have hBrev_sub : revSet B ⊆ revCompl A := fun x hx ↦
      mem_revCompl.mpr (disjoint_right.mp hdisj (mem_revSet.mp hx))
    have hB_shad : revSet B ∈ 𝒮 := mem_shadow_iterate_iff_exists_sdiff.mpr
      ⟨revCompl A, mem_image_of_mem revCompl hA, hBrev_sub, by
        rw [card_sdiff_of_subset hBrev_sub, card_revCompl, card_revSet,
          sized_lexInitSeg n k #ℱ hA, sized_lexInitSeg n k #ℱ' hB]; omega⟩
    exact (mem_sdiff.mp (hsub hB_shad)).2 (mem_image_of_mem revSet hB)
  · intro A hA B hB hdisj
    have hAB : #(A ∪ B) ≤ n := (card_le_univ (A ∪ B)).trans_eq (Fintype.card_fin n)
    rw [card_union_of_disjoint hdisj, sized_lexInitSeg n k #ℱ hA,
      sized_lexInitSeg n k #ℱ' hB] at hAB; omega

private lemma lexLt_image_orderIso {α β : Type*} [LinearOrder α] [LinearOrder β] (e : α ≃o β)
    {A B : Finset α} : lexLt (A.image e) (B.image e) ↔ lexLt A B := by
  rw [lexLt_iff_exists_mem_notMem_forall_lt, lexLt_iff_exists_mem_notMem_forall_lt]
  constructor
  · rintro ⟨y, hyA, hyB, hpre⟩
    rcases mem_image.mp hyA with ⟨a, haA, rfl⟩
    refine ⟨a, haA, fun haB ↦ hyB (mem_image_of_mem e haB), fun b hba ↦ ?_⟩
    simpa [e.injective.eq_iff] using hpre (e b) (e.lt_iff_lt.mpr hba)
  · rintro ⟨a, haA, haB, hpre⟩
    refine ⟨e a, mem_image_of_mem e haA, ?_, fun y hya ↦ ?_⟩
    · rintro hyB; rcases mem_image.mp hyB with ⟨a', ha'B, heq⟩
      exact haB (e.injective heq ▸ ha'B)
    · obtain ⟨b, rfl⟩ : ∃ b, e b = y := ⟨e.symm y, e.apply_symm_apply y⟩
      simpa [e.injective.eq_iff] using hpre b (e.lt_iff_lt.mp hya)

private lemma isLexInitSeg_image_orderIso {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) {k : ℕ} {𝒜 : Finset (Finset α)} (h𝒜 : IsLexInitSeg 𝒜 k) :
    IsLexInitSeg (𝒜.image fun A ↦ A.image e) k := by
  refine ⟨fun C hC ↦ ?_, fun C D hC hDk hlt ↦ ?_⟩
  · rcases mem_image.mp (mem_coe.mp hC) with ⟨A, hA, rfl⟩
    rw [card_image_of_injective A e.injective, h𝒜.sized hA]
  · rcases mem_image.mp hC with ⟨A, hA, rfl⟩
    let B : Finset α := D.image e.symm
    have hBD : B.image e = D := by ext y; simp [B]
    have hBk : #B = k := by rw [← hDk, ← hBD, card_image_of_injective B e.injective]
    rw [← hBD] at hlt ⊢
    exact mem_image_of_mem (fun S ↦ S.image e)
      (h𝒜.mem_of_lexLt hA hBk ((lexLt_image_orderIso e).mp hlt))

/-- `IsLexInitSeg` formulation of **Hilton's Lemma** on any finite linearly ordered ground type `α`:
if `ℱ, ℱ'` are cross-intersecting `k`-uniform families on `α` and `ℒ, ℒ'` are `k`-uniform
lexicographic initial segments on `α` with `#ℒ ≤ #ℱ` and `#ℒ' ≤ #ℱ'`, then `ℒ` and `ℒ'` are
cross-intersecting. -/
theorem IsLexInitSeg.crossIntersecting {α : Type*} [LinearOrder α] [Finite α]
    {k : ℕ} {ℱ ℱ' ℒ ℒ' : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized k) (hℱ' : (ℱ' : Set (Finset α)).Sized k)
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset α)) (ℱ' : Set (Finset α)))
    (hℒ : IsLexInitSeg ℒ k) (hℒ' : IsLexInitSeg ℒ' k)
    (hle : #ℒ ≤ #ℱ) (hle' : #ℒ' ≤ #ℱ') :
    Set.CrossIntersecting (ℒ : Set (Finset α)) (ℒ' : Set (Finset α)) := by
  cases nonempty_fintype α
  set n := Fintype.card α
  let e : α ≃o Fin n := (Fintype.orderIsoFinOfCardEq (α := α) rfl).symm
  let mapSet : Finset α → Finset (Fin n) := fun A ↦ A.image e
  have hmap_inj : Function.Injective mapSet := fun A B h ↦ by
    ext x; simpa [mapSet, e.injective.eq_iff] using Finset.ext_iff.mp h (e x)
  set ℱ₁ := ℱ.image mapSet
  set ℱ₁' := ℱ'.image mapSet
  have hℱ₁_sz : (ℱ₁ : Set (Finset (Fin n))).Sized k := fun C hC ↦ by
    rcases mem_image.mp (mem_coe.mp hC) with ⟨A, hA, rfl⟩
    rw [card_image_of_injective A e.injective, hℱ hA]
  have hℱ₁'_sz : (ℱ₁' : Set (Finset (Fin n))).Sized k := fun C hC ↦ by
    rcases mem_image.mp (mem_coe.mp hC) with ⟨A, hA, rfl⟩
    rw [card_image_of_injective A e.injective, hℱ' hA]
  have hcross₁ :
      Set.CrossIntersecting (ℱ₁ : Set (Finset (Fin n))) (ℱ₁' : Set (Finset (Fin n))) := by
    intro C hC D hD hdisj
    rcases mem_image.mp (mem_coe.mp hC) with ⟨A, hA, rfl⟩
    rcases mem_image.mp (mem_coe.mp hD) with ⟨B, hB, rfl⟩
    exact hcross hA hB (disjoint_left.mpr fun x hxA hxB ↦
      disjoint_left.mp hdisj (mem_image_of_mem e hxA) (mem_image_of_mem e hxB))
  have hhilton := lexInitSeg_crossIntersecting hℱ₁_sz hℱ₁'_sz hcross₁
  have hsub₁ : ℒ.image mapSet ⊆ lexInitSeg n k #ℱ₁ := by
    rw [isLexInitSeg_iff_eq_lexInitSeg.mp (isLexInitSeg_image_orderIso e hℒ)]
    refine lexInitSeg_mono ?_
    rwa [card_image_of_injective _ hmap_inj, card_image_of_injective _ hmap_inj]
  have hsub₁' : ℒ'.image mapSet ⊆ lexInitSeg n k #ℱ₁' := by
    rw [isLexInitSeg_iff_eq_lexInitSeg.mp (isLexInitSeg_image_orderIso e hℒ')]
    refine lexInitSeg_mono ?_
    rwa [card_image_of_injective _ hmap_inj, card_image_of_injective _ hmap_inj]
  intro A hA B hB hdisj
  refine hhilton (hsub₁ (mem_image_of_mem mapSet hA)) (hsub₁' (mem_image_of_mem mapSet hB)) ?_
  rw [disjoint_left]
  rintro y hyA hyB
  rcases mem_image.mp hyA with ⟨a, haA, rfl⟩
  rcases mem_image.mp hyB with ⟨b, hbB, heq⟩
  exact disjoint_left.mp hdisj haA (e.injective heq ▸ hbB)

/-- Existence of cross-intersecting lexicographic initial segments of the same cardinalities on any
finite linearly ordered ground type `α`. -/
theorem exists_isLexInitSeg_crossIntersecting {α : Type*} [LinearOrder α] [Finite α]
    {k : ℕ} {ℱ ℱ' : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized k) (hℱ' : (ℱ' : Set (Finset α)).Sized k)
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset α)) (ℱ' : Set (Finset α))) :
    ∃ ℒ ℒ' : Finset (Finset α),
      IsLexInitSeg ℒ k ∧ IsLexInitSeg ℒ' k ∧ #ℒ = #ℱ ∧ #ℒ' = #ℱ' ∧
        Set.CrossIntersecting (ℒ : Set (Finset α)) (ℒ' : Set (Finset α)) := by
  cases nonempty_fintype α
  set n := Fintype.card α
  let e : α ≃o Fin n := (Fintype.orderIsoFinOfCardEq (α := α) rfl).symm
  have hunmap_inj : Function.Injective (fun C : Finset (Fin n) ↦ C.image e.symm) := fun C D h ↦ by
    ext x; simpa [e.symm.injective.eq_iff] using Finset.ext_iff.mp h (e.symm x)
  set ℒ := (lexInitSeg n k #ℱ).image fun C ↦ C.image e.symm
  set ℒ' := (lexInitSeg n k #ℱ').image fun C ↦ C.image e.symm
  have hℒ_card : #ℒ = #ℱ :=
    (card_image_of_injective _ hunmap_inj).trans (card_lexInitSeg_of_le hℱ.card_le)
  have hℒ'_card : #ℒ' = #ℱ' :=
    (card_image_of_injective _ hunmap_inj).trans (card_lexInitSeg_of_le hℱ'.card_le)
  have hℒ_init : IsLexInitSeg ℒ k :=
    isLexInitSeg_image_orderIso e.symm (isLexInitSeg_lexInitSeg n k #ℱ)
  have hℒ'_init : IsLexInitSeg ℒ' k :=
    isLexInitSeg_image_orderIso e.symm (isLexInitSeg_lexInitSeg n k #ℱ')
  exact ⟨ℒ, ℒ', hℒ_init, hℒ'_init, hℒ_card, hℒ'_card,
    hℒ_init.crossIntersecting hℱ hℱ' hcross hℒ'_init hℒ_card.le hℒ'_card.le⟩

end HiltonLemma

/-! ### 5. At most one cross-intersecting family exceeds a star -/

section OneLargeCorollary

/-- Star-size dichotomy for cross-intersecting `k`-uniform families on `Fin n` (`2 * k ≤ n`): at
most one of `#ℱ` and `#ℱ'` can exceed `(n - 1).choose (k - 1)` (proved directly via Hilton's lemma
and the principal star `lexInitSeg n k ((n - 1).choose (k - 1))`, including `k = 0`). -/
theorem not_choose_pred_lt_of_crossIntersecting_fin {n k : ℕ} (hn : 2 * k ≤ n)
    {ℱ ℱ' : Finset (Finset (Fin n))}
    (hℱ : (ℱ : Set (Finset (Fin n))).Sized k) (hℱ' : (ℱ' : Set (Finset (Fin n))).Sized k)
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset (Fin n))) (ℱ' : Set (Finset (Fin n)))) :
    ¬ ((n - 1).choose (k - 1) < #ℱ ∧ (n - 1).choose (k - 1) < #ℱ') := by
  rintro ⟨hgt, hgt'⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hle : #ℱ ≤ 1 := by simpa [Fintype.card_fin] using hℱ.card_le
    simp only [Nat.zero_sub, Nat.choose_zero_right] at hgt; omega
  · have hn_pos : 0 < n := by omega
    have _ : NeZero n := ⟨hn_pos.ne'⟩
    have hhilton := lexInitSeg_crossIntersecting hℱ hℱ' hcross
    set m₀ := (n - 1).choose (k - 1)
    have hℱ_le : #ℱ ≤ n.choose k := by simpa [Fintype.card_fin] using hℱ.card_le
    obtain ⟨F, hF_mem, hF_not⟩ := exists_of_ssubset (lexInitSeg_ssubset_of_lt hgt hℱ_le)
    have hstar : lexInitSeg n k m₀ =
        ((univ : Finset (Fin n)).powersetCard k).filter fun A ↦ (0 : Fin n) ∈ A :=
      lexInitSeg_choose_pred hk_pos
    have hFk : #F = k := sized_lexInitSeg n k #ℱ hF_mem
    have h0_not : (0 : Fin n) ∉ F := fun h0 ↦
      hF_not (hstar ▸ mem_filter.mpr ⟨mem_powersetCard_univ.mpr hFk, h0⟩)
    have hrem_card : #((univ : Finset (Fin n)).erase 0 \ F) = n - 1 - k := by
      rw [card_sdiff_of_subset (subset_erase.mpr ⟨subset_univ F, h0_not⟩),
        card_erase_of_mem (mem_univ 0), card_univ, Fintype.card_fin, hFk]
    obtain ⟨T, hT_sub, hT_card⟩ :=
      exists_subset_card_eq (s := (univ : Finset (Fin n)).erase 0 \ F) (n := k - 1)
        (by rw [hrem_card]; omega)
    let G : Finset (Fin n) := insert 0 T
    have h0_not_T : (0 : Fin n) ∉ T := fun h0T ↦ notMem_erase 0 univ (mem_sdiff.mp (hT_sub h0T)).1
    have hGk : #G = k := by
      rw [card_insert_of_notMem h0_not_T, hT_card, Nat.sub_add_cancel hk_pos]
    have hG_mem' : G ∈ lexInitSeg n k #ℱ' := lexInitSeg_mono hgt'.le
      (hstar ▸ mem_filter.mpr ⟨mem_powersetCard_univ.mpr hGk, mem_insert_self 0 T⟩)
    have hFG_disj : Disjoint F G := disjoint_right.mpr fun x hxG hxF ↦
      (mem_insert.mp hxG).elim (fun hx0 ↦ h0_not (hx0 ▸ hxF))
        fun hxT ↦ (mem_sdiff.mp (hT_sub hxT)).2 hxF
    exact hhilton hF_mem hG_mem' hFG_disj

/-- General `[Fintype α] [DecidableEq α]` star-size dichotomy for cross-intersecting `k`-uniform
families: if `2 * k ≤ Fintype.card α`, then `#ℱ` and `#ℱ'` cannot both exceed
`(Fintype.card α - 1).choose (k - 1)`. -/
theorem not_choose_pred_lt_of_crossIntersecting {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hn : 2 * k ≤ Fintype.card α) {ℱ ℱ' : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized k) (hℱ' : (ℱ' : Set (Finset α)).Sized k)
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset α)) (ℱ' : Set (Finset α))) :
    ¬ ((Fintype.card α - 1).choose (k - 1) < #ℱ ∧
        (Fintype.card α - 1).choose (k - 1) < #ℱ') := by
  set n := Fintype.card α
  let e : α ≃ Fin n := Fintype.equivFin α
  set ℱ₁ : Finset (Finset (Fin n)) := ℱ.map e.finsetCongr.toEmbedding
  set ℱ₁' : Finset (Finset (Fin n)) := ℱ'.map e.finsetCongr.toEmbedding
  have hℱ₁ : (ℱ₁ : Set (Finset (Fin n))).Sized k := fun A' hA' ↦ by
    obtain ⟨A, hA, rfl⟩ := mem_map.mp hA'; simpa [Equiv.finsetCongr_apply] using hℱ hA
  have hℱ₁' : (ℱ₁' : Set (Finset (Fin n))).Sized k := fun B' hB' ↦ by
    obtain ⟨B, hB, rfl⟩ := mem_map.mp hB'; simpa [Equiv.finsetCongr_apply] using hℱ' hB
  have hcross₁ :
      Set.CrossIntersecting (ℱ₁ : Set (Finset (Fin n))) (ℱ₁' : Set (Finset (Fin n))) := by
    intro A' hA' B' hB' hdisj
    obtain ⟨A, hA, rfl⟩ := mem_map.mp hA'; obtain ⟨B, hB, rfl⟩ := mem_map.mp hB'
    simp only [Equiv.coe_toEmbedding, Equiv.finsetCongr_apply, disjoint_map] at hdisj
    exact hcross hA hB hdisj
  have hnot := not_choose_pred_lt_of_crossIntersecting_fin hn hℱ₁ hℱ₁' hcross₁
  rwa [card_map, card_map] at hnot

end OneLargeCorollary

/-! ### 6. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` positive and negative witnesses for `Finset.IsLexInitSeg` on `Fin 4`
(`k = 2`): `{{0, 1}, {0, 2}}` is a `2`-uniform lexicographic initial segment (equal to
`lexInitSeg 4 2 2`), whereas `{{0, 1}, {1, 2}}` is `2`-uniform and not a lexicographic initial
segment because `{0, 2} <_{lex} {1, 2}`. -/
theorem exists_isLexInitSeg_and_not_isLexInitSeg_fin_four :
    Nontrivial (Fin 4) ∧
      IsLexInitSeg ({{0, 1}, {0, 2}} : Finset (Finset (Fin 4))) 2 ∧
      ¬ IsLexInitSeg ({{0, 1}, {1, 2}} : Finset (Finset (Fin 4))) 2 := by
  refine ⟨inferInstance, ?_, ?_⟩
  · have heq : ({{0, 1}, {0, 2}} : Finset (Finset (Fin 4))) = lexInitSeg 4 2 2 := by decide
    exact heq ▸ isLexInitSeg_lexInitSeg 4 2 2
  · intro h
    have h12 : ({1, 2} : Finset (Fin 4)) ∈ ({{0, 1}, {1, 2}} : Finset (Finset (Fin 4))) := by simp
    have hcard : #({0, 2} : Finset (Fin 4)) = 2 := by decide
    have hlt : lexLt ({0, 2} : Finset (Fin 4)) ({1, 2} : Finset (Fin 4)) := by decide
    have hmem := h.mem_of_lexLt h12 hcard hlt
    revert hmem; decide

/-- Sharpness of the ambient threshold `2 * k ≤ n` in
`Finset.not_choose_pred_lt_of_crossIntersecting_fin` at `n = 2 * k - 1` (`n = 3`, `k = 2`): taking
both families equal to `(univ : Finset (Fin 3)).powersetCard 2` gives two `2`-uniform
cross-intersecting families on `Fin 3` of cardinality `3 > (3 - 1).choose (2 - 1) = 2`. -/
theorem exists_crossIntersecting_gt_choose_pred_fin_three :
    let ℱ : Finset (Finset (Fin 3)) := (univ : Finset (Fin 3)).powersetCard 2
    Nontrivial (Fin 3) ∧
      (ℱ : Set (Finset (Fin 3))).Sized 2 ∧
      Set.CrossIntersecting (ℱ : Set (Finset (Fin 3))) (ℱ : Set (Finset (Fin 3))) ∧
      (3 - 1).choose (2 - 1) < #ℱ := by
  dsimp only
  refine ⟨inferInstance, Set.sized_powersetCard _ _, ?_, by decide⟩
  intro A hA B hB hdisj
  have hAB : #(A ∪ B) ≤ 3 := (card_le_univ (A ∪ B)).trans_eq (Fintype.card_fin 3)
  rw [card_union_of_disjoint hdisj, mem_powersetCard_univ.mp hA,
    mem_powersetCard_univ.mp hB] at hAB; omega

end Witnesses

end Finset
