module

public import PaperLib.Combinatorics.Words.InfiniteWord
public import PaperLib.Combinatorics.Words.SubwordPoset
public import Mathlib.Data.Set.Card

import Mathlib.Data.List.Sublists

/-!
# Generalized Sequence Saturation: Core Definitions, Sparsity, Saturation, and Irreducibility

Foundational definitions and structural properties for generalized Davenport–Schinzel sequences
and sequence saturation over arbitrary alphabets as well as doubly infinite sequences `ℤ → α`.

## Main declarations

* `Combinatorics.SequenceSaturation.IsSeqIso`: letter-renaming isomorphism between finite
  sequences, with equivalence properties, reversal symmetry, decidability, and alphabet-injection
  characterization.
* `Combinatorics.SequenceSaturation.distinctLetterCount`: number of distinct letters in a word.
* `Combinatorics.SequenceSaturation.ContainsSeqCopy`,
  `Combinatorics.SequenceSaturation.AvoidsSeq`,
  `Combinatorics.SequenceSaturation.ContainsSeqCopyBi`,
  `Combinatorics.SequenceSaturation.AvoidsSeqBi`: scattered subsequence pattern containment and
  avoidance, bridged to `SubwordEmbedding`.
* `Combinatorics.SequenceSaturation.IsRSparse`, `Combinatorics.SequenceSaturation.IsRSparseBi`:
  $r$-sparsity (pairwise distinct letters in every contiguous window of length at most $r$).
* `Combinatorics.SequenceSaturation.insertAt`, `Combinatorics.SequenceSaturation.insertAtBi`,
  `Combinatorics.SequenceSaturation.IsSeqSemisaturated`,
  `Combinatorics.SequenceSaturation.IsSeqSaturated`,
  `Combinatorics.SequenceSaturation.IsSeqSaturatedBi`: finite and doubly infinite $u$-saturation
  and $u$-semisaturation.
* `Combinatorics.SequenceSaturation.IsSeqIrreducible`,
  `Combinatorics.SequenceSaturation.IsSeqStronglyIrreducible`: irreducibility and strong
  irreducibility with block-localization theorems.

## References

* Shihan Kanungo, *Upper Bounds for Sequence Saturation*, arXiv:2512.17683 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics.SequenceSaturation

open scoped List

/-! ### 1. Sequence Isomorphism and Distinct-Letter Count -/

section IsSeqIso

variable {α β γ : Type*}

/-- Two finite sequences are isomorphic (`IsSeqIso u v`) if they have the same length and agree
on all pairwise letter equalities. -/
def IsSeqIso (u : List α) (v : List β) : Prop :=
  ∃ h : u.length = v.length, ∀ i j : Fin u.length, u[i] = u[j] ↔ v[i.cast h] = v[j.cast h]

/-- Definitional unfolding of `IsSeqIso`. -/
theorem isSeqIso_def (u : List α) (v : List β) :
    IsSeqIso u v =
      ∃ h : u.length = v.length,
        ∀ i j : Fin u.length, u[i] = u[j] ↔ v[i.cast h] = v[j.cast h] :=
  rfl

/-- Unfolding equivalence for `IsSeqIso`. -/
theorem isSeqIso_iff {u : List α} {v : List β} :
    IsSeqIso u v ↔
      ∃ h : u.length = v.length,
        ∀ i j : Fin u.length, u[i] = u[j] ↔ v[i.cast h] = v[j.cast h] :=
  Iff.rfl

/-- Isomorphic sequences have the same length. -/
theorem IsSeqIso.length_eq {u : List α} {v : List β} (h : IsSeqIso u v) : u.length = v.length :=
  h.1

/-- Reflexivity of `IsSeqIso`. -/
@[simp]
theorem isSeqIso_self (u : List α) : IsSeqIso u u :=
  ⟨rfl, fun _ _ ↦ Iff.rfl⟩

/-- Empty sequences are isomorphic over any alphabets. -/
@[simp]
theorem isSeqIso_nil_left {v : List β} : IsSeqIso ([] : List α) v ↔ v = [] := by
  refine ⟨fun ⟨h, _⟩ ↦ List.eq_nil_of_length_eq_zero h.symm, fun hv ↦ ?_⟩
  subst hv; exact ⟨rfl, fun i _ ↦ Fin.elim0 i⟩

/-- Empty sequences are isomorphic over any alphabets (right-hand form). -/
@[simp]
theorem isSeqIso_nil_right {u : List α} : IsSeqIso u ([] : List β) ↔ u = [] := by
  refine ⟨fun ⟨h, _⟩ ↦ List.eq_nil_of_length_eq_zero h, fun hu ↦ ?_⟩
  subst hu; exact ⟨rfl, fun i _ ↦ Fin.elim0 i⟩

/-- Symmetry of `IsSeqIso`. -/
theorem IsSeqIso.symm {u : List α} {v : List β} (h : IsSeqIso u v) : IsSeqIso v u := by
  obtain ⟨hlen, hiff⟩ := h
  refine ⟨hlen.symm, fun i j ↦ ?_⟩
  simpa using (hiff (i.cast hlen.symm) (j.cast hlen.symm)).symm

/-- Transitivity of `IsSeqIso`. -/
theorem IsSeqIso.trans {u : List α} {v : List β} {w : List γ}
    (huv : IsSeqIso u v) (hvw : IsSeqIso v w) : IsSeqIso u w := by
  obtain ⟨h₁, hi₁⟩ := huv; obtain ⟨h₂, hi₂⟩ := hvw
  exact ⟨h₁.trans h₂, fun i j ↦ (hi₁ i j).trans (hi₂ (i.cast h₁) (j.cast h₁))⟩

/-- `IsSeqIso` commutes with `List.reverse`. -/
theorem IsSeqIso.reverse {u : List α} {v : List β} (h : IsSeqIso u v) :
    IsSeqIso u.reverse v.reverse := by
  obtain ⟨hlen, hiff⟩ := h
  refine ⟨by simp [hlen], fun i j ↦ ?_⟩
  have hi : (i : ℕ) < u.length := by simpa using i.isLt
  have hj : (j : ℕ) < u.length := by simpa using j.isLt
  have hrev := hiff ⟨u.length - 1 - i.val, by omega⟩ ⟨u.length - 1 - j.val, by omega⟩
  simp only [Fin.getElem_fin, Fin.val_cast, List.getElem_reverse, ← hlen]
  exact hrev

@[simp, grind =]
theorem isSeqIso_reverse_iff {u : List α} {v : List β} :
    IsSeqIso u.reverse v.reverse ↔ IsSeqIso u v :=
  ⟨fun h ↦ by simpa using h.reverse, fun h ↦ h.reverse⟩

/-- Prefix truncation preserves `IsSeqIso`. -/
theorem IsSeqIso.take {u : List α} {v : List β} (h : IsSeqIso u v) (k : ℕ) :
    IsSeqIso (u.take k) (v.take k) := by
  obtain ⟨hlen, hiff⟩ := h
  refine ⟨by simp [hlen], fun i j ↦ ?_⟩
  have hi : (i : ℕ) < u.length := lt_of_lt_of_le i.isLt (List.length_take_le' _ _)
  have hj : (j : ℕ) < u.length := lt_of_lt_of_le j.isLt (List.length_take_le' _ _)
  simpa [List.getElem_take] using hiff ⟨i.val, hi⟩ ⟨j.val, hj⟩

/-- Suffix truncation preserves `IsSeqIso`. -/
theorem IsSeqIso.drop {u : List α} {v : List β} (h : IsSeqIso u v) (k : ℕ) :
    IsSeqIso (u.drop k) (v.drop k) := by
  obtain ⟨hlen, hiff⟩ := h
  refine ⟨by simp [hlen], fun i j ↦ ?_⟩
  have hi : k + (i : ℕ) < u.length := by have := i.isLt; simp at this; omega
  have hj : k + (j : ℕ) < u.length := by have := j.isLt; simp at this; omega
  simpa [List.getElem_drop] using hiff ⟨k + i.val, hi⟩ ⟨k + j.val, hj⟩

/-- Mapping a word along a function injective on its letters preserves sequence isomorphism. -/
theorem isSeqIso_of_injOn {f : α → β} {u : List α} (hf : Set.InjOn f {x | x ∈ u}) :
    IsSeqIso u (u.map f) := by
  refine ⟨by simp, fun i j ↦ ?_⟩
  simp only [Fin.getElem_fin, Fin.val_cast, List.getElem_map]
  exact ⟨fun h ↦ congrArg f h, fun h ↦ hf (List.getElem_mem _) (List.getElem_mem _) h⟩

/-- Mapping a word along a globally injective function preserves sequence isomorphism. -/
theorem isSeqIso_map_of_injective {f : α → β} (hf : Function.Injective f) (u : List α) :
    IsSeqIso u (u.map f) :=
  isSeqIso_of_injOn (fun _ _ _ _ h ↦ hf h)

/-- An injective map on the ambient letter set reflects `IsSeqIso`. -/
theorem isSeqIso_map_left_iff {f : α → γ} {u : List α} {v : List β}
    (hf : Set.InjOn f {x | x ∈ u}) : IsSeqIso (u.map f) v ↔ IsSeqIso u v :=
  ⟨fun h ↦ (isSeqIso_of_injOn hf).trans h, fun h ↦ (isSeqIso_of_injOn hf).symm.trans h⟩

/-- An injective map on the right letter set reflects `IsSeqIso`. -/
theorem isSeqIso_map_right_iff {f : β → γ} {u : List α} {v : List β}
    (hf : Set.InjOn f {x | x ∈ v}) : IsSeqIso u (v.map f) ↔ IsSeqIso u v :=
  ⟨fun h ↦ h.trans (isSeqIso_of_injOn hf).symm, fun h ↦ h.trans (isSeqIso_of_injOn hf)⟩

/-- For nonempty codomain `β`, `IsSeqIso u v` holds iff `v` arises from `u` by an injective map on
the occurring letters of `u`. -/
theorem isSeqIso_iff_exists_injOn [Nonempty β] {u : List α} {v : List β} :
    IsSeqIso u v ↔ ∃ f : α → β, Set.InjOn f {x | x ∈ u} ∧ u.map f = v := by
  classical
  refine ⟨fun ⟨hlen, hiff⟩ ↦ ?_, fun ⟨f, hf, hmap⟩ ↦ hmap ▸ isSeqIso_of_injOn hf⟩
  let dflt : β := Classical.arbitrary β
  let f : α → β := fun a ↦
    if ha : ∃ i : Fin u.length, u[i] = a then v[ha.choose.cast hlen] else dflt
  have hf_at : ∀ i : Fin u.length, f u[i] = v[i.cast hlen] := fun i ↦ by
    have hex : ∃ k : Fin u.length, u[k] = u[i] := ⟨i, rfl⟩
    simp only [f, hex, ↓reduceDIte]
    exact (hiff hex.choose i).mp hex.choose_spec
  refine ⟨f, fun a ha b hb hab ↦ ?_, List.ext_getElem (by simp [hlen]) fun k hk₁ hk₂ ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
    exact (hiff ⟨i, hi⟩ ⟨j, hj⟩).mpr ((hf_at ⟨i, hi⟩).symm.trans (hab.trans (hf_at ⟨j, hj⟩)))
  · have hku : k < u.length := by simpa using hk₁
    simpa [List.getElem_map] using hf_at ⟨k, hku⟩

/-- When `u ≠ []`, `IsSeqIso u v` holds iff `v` arises from `u` by an injective map on the
letters occurring in `u` (without assuming `[Nonempty β]`). -/
theorem isSeqIso_iff_exists_injOn_of_ne_nil {u : List α} {v : List β} (hu : u ≠ []) :
    IsSeqIso u v ↔ ∃ f : α → β, Set.InjOn f {x | x ∈ u} ∧ u.map f = v := by
  refine ⟨fun h ↦ ?_, fun ⟨f, hf, hmap⟩ ↦ hmap ▸ isSeqIso_of_injOn hf⟩
  have hvpos : 0 < v.length := by rw [← h.length_eq]; exact List.length_pos_of_ne_nil hu
  have : Nonempty β := ⟨v[0]⟩
  exact isSeqIso_iff_exists_injOn.mp h

/-- Computable decidability of `IsSeqIso` over alphabets with decidable equality. -/
instance instDecidableIsSeqIso [DecidableEq α] [DecidableEq β] (u : List α) (v : List β) :
    Decidable (IsSeqIso u v) :=
  if h : u.length = v.length then
    decidable_of_iff
      (∀ i j : Fin u.length, u[i] = u[j] ↔ v[i.cast h] = v[j.cast h])
      ⟨fun H ↦ ⟨h, H⟩, fun ⟨_, H⟩ ↦ H⟩
  else isFalse (fun ⟨h', _⟩ ↦ h h')

/-- Number of distinct letters occurring in a finite sequence `u`. -/
noncomputable def distinctLetterCount (u : List α) : ℕ := Set.ncard {x : α | x ∈ u}

theorem distinctLetterCount_def (u : List α) :
    distinctLetterCount u = Set.ncard {x : α | x ∈ u} := rfl

@[simp, grind =]
theorem distinctLetterCount_nil : distinctLetterCount ([] : List α) = 0 := by
  simp [distinctLetterCount]

@[simp, grind =]
theorem distinctLetterCount_singleton (a : α) : distinctLetterCount [a] = 1 := by
  simp [distinctLetterCount]

/-- Over a decidable alphabet, `distinctLetterCount u` equals `u.toFinset.card`. -/
theorem distinctLetterCount_eq_toFinset_card [DecidableEq α] (u : List α) :
    distinctLetterCount u = u.toFinset.card := by
  rw [distinctLetterCount, ← u.coe_toFinset, Set.ncard_coe_finset]

/-- Over a decidable alphabet, `distinctLetterCount u` equals `u.dedup.length`. -/
theorem distinctLetterCount_eq_dedup_length [DecidableEq α] (u : List α) :
    distinctLetterCount u = u.dedup.length := by
  rw [distinctLetterCount_eq_toFinset_card, ← List.toFinset_card_of_nodup (List.nodup_dedup u)]
  congr 1; ext x; simp

theorem distinctLetterCount_le_length (u : List α) : distinctLetterCount u ≤ u.length := by
  classical
  rw [distinctLetterCount_eq_toFinset_card]
  exact List.toFinset_card_le u

theorem distinctLetterCount_pos_iff {u : List α} : 0 < distinctLetterCount u ↔ u ≠ [] := by
  classical
  rw [distinctLetterCount_eq_toFinset_card, Finset.card_pos, List.toFinset_nonempty_iff]

@[simp, grind =]
theorem distinctLetterCount_reverse (u : List α) :
    distinctLetterCount u.reverse = distinctLetterCount u := by
  simp [distinctLetterCount]

/-- An injective map on letters of `u` preserves `distinctLetterCount`. -/
theorem distinctLetterCount_map_of_injOn {f : α → β} {u : List α}
    (hf : Set.InjOn f {x | x ∈ u}) : distinctLetterCount (u.map f) = distinctLetterCount u := by
  classical
  have himg : (u.map f).toFinset = u.toFinset.image f := by
    ext y; simp [List.mem_map]
  rw [distinctLetterCount_eq_toFinset_card, distinctLetterCount_eq_toFinset_card, himg,
    Finset.card_image_of_injOn]
  intro a ha b hb h
  exact hf (by simpa using ha) (by simpa using hb) h

/-- Sequence isomorphism preserves the distinct-letter count. -/
theorem IsSeqIso.distinctLetterCount_eq {u : List α} {v : List β} (h : IsSeqIso u v) :
    distinctLetterCount u = distinctLetterCount v := by
  rcases eq_or_ne u [] with rfl | hu
  · obtain rfl := isSeqIso_nil_left.mp h; simp
  · obtain ⟨f, hf, rfl⟩ := (isSeqIso_iff_exists_injOn_of_ne_nil hu).mp h
    exact (distinctLetterCount_map_of_injOn hf).symm

/-- `distinctLetterCount` is monotone under scattered sublist inclusion. -/
theorem distinctLetterCount_le_of_sublist {u v : List α} (h : u <+ v) :
    distinctLetterCount u ≤ distinctLetterCount v := by
  classical
  rw [distinctLetterCount_eq_toFinset_card, distinctLetterCount_eq_toFinset_card]
  exact Finset.card_le_card (fun _ hx ↦ List.mem_toFinset.mpr (h.subset (List.mem_toFinset.mp hx)))

end IsSeqIso

/-! ### 2. Subsequence Copy Containment, Avoidance, and Bi-Infinite Analogues -/

section Containment

variable {α β γ : Type*}

/-- `ContainsSeqCopy s u` holds when `s` contains a scattered subsequence isomorphic to `u`. -/
def ContainsSeqCopy (s : List β) (u : List α) : Prop :=
  ∃ v : List β, v <+ s ∧ IsSeqIso u v

theorem containsSeqCopy_def (s : List β) (u : List α) :
    ContainsSeqCopy s u = ∃ v : List β, v <+ s ∧ IsSeqIso u v := rfl

theorem containsSeqCopy_iff {s : List β} {u : List α} :
    ContainsSeqCopy s u ↔ ∃ v : List β, v <+ s ∧ IsSeqIso u v := Iff.rfl

/-- `AvoidsSeq s u` holds when `s` contains no scattered subsequence isomorphic to `u`. -/
def AvoidsSeq (s : List β) (u : List α) : Prop :=
  ¬ ContainsSeqCopy s u

theorem avoidsSeq_def (s : List β) (u : List α) : AvoidsSeq s u = ¬ ContainsSeqCopy s u := rfl

@[simp, grind =]
theorem avoidsSeq_iff_not_containsSeqCopy {s : List β} {u : List α} :
    AvoidsSeq s u ↔ ¬ ContainsSeqCopy s u := Iff.rfl

@[simp]
theorem containsSeqCopy_nil_right (s : List β) : ContainsSeqCopy s ([] : List α) :=
  ⟨[], List.nil_sublist s, by simp⟩

theorem not_avoidsSeq_nil_right (s : List β) : ¬ AvoidsSeq s ([] : List α) := by
  simp

@[simp]
theorem containsSeqCopy_nil_left_iff {u : List α} : ContainsSeqCopy ([] : List β) u ↔ u = [] := by
  refine ⟨fun ⟨v, hv, hiso⟩ ↦ ?_, fun hu ↦ ?_⟩
  · obtain rfl := List.eq_nil_of_sublist_nil hv; exact isSeqIso_nil_right.mp hiso
  · subst hu; exact containsSeqCopy_nil_right []

theorem avoidsSeq_nil_left_iff {u : List α} : AvoidsSeq ([] : List β) u ↔ u ≠ [] := by
  simp [avoidsSeq_iff_not_containsSeqCopy]

/-- Order-embedding characterization of `ContainsSeqCopy`. -/
theorem containsSeqCopy_iff_exists_orderEmbedding {s : List β} {u : List α} :
    ContainsSeqCopy s u ↔
      ∃ e : Fin u.length ↪o Fin s.length, ∀ i j : Fin u.length, u[i] = u[j] ↔ s[e i] = s[e j] := by
  refine ⟨fun ⟨v, hv, hlen, hiff⟩ ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hv
    simp only [List.get_eq_getElem] at hf
    refine ⟨(Fin.castOrderIso hlen).toOrderEmbedding.trans f, fun i j ↦ ?_⟩
    simpa [← hf] using hiff i j
  · let v : List β := List.ofFn fun i : Fin u.length ↦ s[e i]
    have hlen : v.length = u.length := by simp [v]
    have hsub : v <+ s := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mpr
      ⟨(Fin.castOrderIso hlen).toOrderEmbedding.trans e, fun ix ↦ by
        simp only [List.get_eq_getElem, v, List.getElem_ofFn]
        congr 2⟩
    refine ⟨v, hsub, ⟨hlen.symm, fun i j ↦ ?_⟩⟩
    simpa [v] using he i j

/-- Bridge from `ContainsSeqCopy` to `SubwordEmbedding` in `SubwordPoset`. -/
theorem containsSeqCopy_iff_exists_subwordEmbedding {s : List β} {u : List α} :
    ContainsSeqCopy s u ↔
      ∃ v : List β, Nonempty (SubwordEmbedding (toSubword v) (toSubword s)) ∧ IsSeqIso u v := by
  refine ⟨fun ⟨v, hv, hiso⟩ ↦ ⟨v, Subword.le_iff_nonempty_embedding.mp hv, hiso⟩,
    fun ⟨v, hv, hiso⟩ ↦ ⟨v, Subword.le_iff_nonempty_embedding.mpr hv, hiso⟩⟩

/-- When `β` is nonempty, `ContainsSeqCopy s u` iff an injection on `u`'s letters maps `u` onto
a sublist of `s`. -/
theorem containsSeqCopy_iff_exists_sublist_map [Nonempty β] {s : List β} {u : List α} :
    ContainsSeqCopy s u ↔ ∃ f : α → β, Set.InjOn f {x | x ∈ u} ∧ u.map f <+ s := by
  refine ⟨fun ⟨v, hv, hiso⟩ ↦ ?_, fun ⟨f, hf, hsub⟩ ↦ ⟨u.map f, hsub, isSeqIso_of_injOn hf⟩⟩
  obtain ⟨f, hf, rfl⟩ := isSeqIso_iff_exists_injOn.mp hiso
  exact ⟨f, hf, hv⟩

/-- When `u ≠ []`, `ContainsSeqCopy s u` iff an injection on `u`'s letters maps `u` onto a
sublist of `s`. -/
theorem containsSeqCopy_iff_exists_sublist_map_of_ne_nil {s : List β} {u : List α} (hu : u ≠ []) :
    ContainsSeqCopy s u ↔ ∃ f : α → β, Set.InjOn f {x | x ∈ u} ∧ u.map f <+ s := by
  refine ⟨fun ⟨v, hv, hiso⟩ ↦ ?_, fun ⟨f, hf, hsub⟩ ↦ ⟨u.map f, hsub, isSeqIso_of_injOn hf⟩⟩
  obtain ⟨f, hf, rfl⟩ := (isSeqIso_iff_exists_injOn_of_ne_nil hu).mp hiso
  exact ⟨f, hf, hv⟩

theorem ContainsSeqCopy.mono_sublist {s₁ s₂ : List β} {u : List α}
    (hsub : s₁ <+ s₂) (h : ContainsSeqCopy s₁ u) : ContainsSeqCopy s₂ u := by
  obtain ⟨v, hv, hiso⟩ := h; exact ⟨v, hv.trans hsub, hiso⟩

theorem AvoidsSeq.anti_sublist {s₁ s₂ : List β} {u : List α}
    (hsub : s₁ <+ s₂) (h : AvoidsSeq s₂ u) : AvoidsSeq s₁ u :=
  fun hc ↦ h (hc.mono_sublist hsub)

theorem ContainsSeqCopy.congr_right {s : List β} {u₁ : List α} {u₂ : List γ}
    (hiso : IsSeqIso u₁ u₂) : ContainsSeqCopy s u₁ ↔ ContainsSeqCopy s u₂ :=
  ⟨fun ⟨v, hv, huv⟩ ↦ ⟨v, hv, hiso.symm.trans huv⟩,
   fun ⟨v, hv, huv⟩ ↦ ⟨v, hv, hiso.trans huv⟩⟩

theorem AvoidsSeq.congr_right {s : List β} {u₁ : List α} {u₂ : List γ}
    (hiso : IsSeqIso u₁ u₂) : AvoidsSeq s u₁ ↔ AvoidsSeq s u₂ :=
  not_congr (ContainsSeqCopy.congr_right hiso)

theorem ContainsSeqCopy.congr_left {s₁ : List β} {s₂ : List γ} {u : List α}
    (hiso : IsSeqIso s₁ s₂) : ContainsSeqCopy s₁ u ↔ ContainsSeqCopy s₂ u := by
  constructor <;> intro h <;> rw [containsSeqCopy_iff_exists_orderEmbedding] at h ⊢ <;>
    obtain ⟨e, he⟩ := h
  · exact ⟨e.trans (Fin.castOrderIso hiso.length_eq).toOrderEmbedding,
      fun i j ↦ (he i j).trans (hiso.2 (e i) (e j))⟩
  · exact ⟨e.trans (Fin.castOrderIso hiso.symm.length_eq).toOrderEmbedding,
      fun i j ↦ (he i j).trans (hiso.symm.2 (e i) (e j))⟩

theorem AvoidsSeq.congr_left {s₁ : List β} {s₂ : List γ} {u : List α}
    (hiso : IsSeqIso s₁ s₂) : AvoidsSeq s₁ u ↔ AvoidsSeq s₂ u :=
  not_congr (ContainsSeqCopy.congr_left hiso)

@[simp, grind =]
theorem containsSeqCopy_reverse_iff {s : List β} {u : List α} :
    ContainsSeqCopy s.reverse u.reverse ↔ ContainsSeqCopy s u :=
  ⟨fun ⟨v, hv, hiso⟩ ↦
      ⟨v.reverse, by simpa using List.reverse_sublist.mpr hv, by simpa using hiso.reverse⟩,
   fun ⟨v, hv, hiso⟩ ↦ ⟨v.reverse, List.reverse_sublist.mpr hv, hiso.reverse⟩⟩

@[grind =]
theorem avoidsSeq_reverse_iff {s : List β} {u : List α} :
    AvoidsSeq s.reverse u.reverse ↔ AvoidsSeq s u :=
  not_congr containsSeqCopy_reverse_iff

theorem containsSeqCopy_map_of_injOn {f : β → γ} {s : List β} {u : List α}
    (hf : Set.InjOn f {x | x ∈ s}) : ContainsSeqCopy (s.map f) u ↔ ContainsSeqCopy s u :=
  ContainsSeqCopy.congr_left (isSeqIso_of_injOn hf).symm

theorem avoidsSeq_map_of_injOn {f : β → γ} {s : List β} {u : List α}
    (hf : Set.InjOn f {x | x ∈ s}) : AvoidsSeq (s.map f) u ↔ AvoidsSeq s u :=
  not_congr (containsSeqCopy_map_of_injOn hf)

theorem length_le_of_containsSeqCopy {s : List β} {u : List α} (h : ContainsSeqCopy s u) :
    u.length ≤ s.length := by
  obtain ⟨v, hv, hiso⟩ := h; rw [hiso.length_eq]; exact hv.length_le

theorem distinctLetterCount_le_of_containsSeqCopy {s : List β} {u : List α}
    (h : ContainsSeqCopy s u) : distinctLetterCount u ≤ distinctLetterCount s := by
  obtain ⟨v, hv, hiso⟩ := h
  rw [hiso.distinctLetterCount_eq]
  exact distinctLetterCount_le_of_sublist hv

theorem avoidsSeq_of_length_lt {s : List β} {u : List α} (h : s.length < u.length) :
    AvoidsSeq s u :=
  fun hc ↦ Nat.not_le_of_gt h (length_le_of_containsSeqCopy hc)

theorem avoidsSeq_of_distinctLetterCount_lt {s : List β} {u : List α}
    (h : distinctLetterCount s < distinctLetterCount u) : AvoidsSeq s u :=
  fun hc ↦ Nat.not_le_of_gt h (distinctLetterCount_le_of_containsSeqCopy hc)

/-- Computable decidability of `ContainsSeqCopy` over decidable alphabets. -/
instance instDecidableContainsSeqCopy [DecidableEq α] [DecidableEq β]
    (s : List β) (u : List α) : Decidable (ContainsSeqCopy s u) :=
  decidable_of_iff
    (∃ v ∈ s.sublistsLen u.length, IsSeqIso u v)
    ⟨fun ⟨v, hv, hiso⟩ ↦ ⟨v, (List.mem_sublistsLen.mp hv).1, hiso⟩,
     fun ⟨v, hv, hiso⟩ ↦ ⟨v, List.mem_sublistsLen.mpr ⟨hv, hiso.length_eq.symm⟩, hiso⟩⟩

instance instDecidableAvoidsSeq [DecidableEq α] [DecidableEq β]
    (s : List β) (u : List α) : Decidable (AvoidsSeq s u) :=
  inferInstanceAs (Decidable (¬ ContainsSeqCopy s u))

/-- Doubly infinite sequence copy containment: `w : ℤ → β` contains a copy of `u` via a strictly
increasing embedding `Fin u.length ↪o ℤ` preserving letter equalities. -/
def ContainsSeqCopyBi (w : ℤ → β) (u : List α) : Prop :=
  ∃ e : Fin u.length ↪o ℤ, ∀ i j : Fin u.length, u[i] = u[j] ↔ w (e i) = w (e j)

theorem containsSeqCopyBi_def (w : ℤ → β) (u : List α) :
    ContainsSeqCopyBi w u =
      ∃ e : Fin u.length ↪o ℤ, ∀ i j : Fin u.length, u[i] = u[j] ↔ w (e i) = w (e j) :=
  rfl

theorem containsSeqCopyBi_iff {w : ℤ → β} {u : List α} :
    ContainsSeqCopyBi w u ↔
      ∃ e : Fin u.length ↪o ℤ, ∀ i j : Fin u.length, u[i] = u[j] ↔ w (e i) = w (e j) :=
  Iff.rfl

/-- Doubly infinite sequence pattern avoidance. -/
def AvoidsSeqBi (w : ℤ → β) (u : List α) : Prop := ¬ ContainsSeqCopyBi w u

theorem avoidsSeqBi_def (w : ℤ → β) (u : List α) :
    AvoidsSeqBi w u = ¬ ContainsSeqCopyBi w u := rfl

@[simp, grind =]
theorem avoidsSeqBi_iff_not_containsSeqCopyBi {w : ℤ → β} {u : List α} :
    AvoidsSeqBi w u ↔ ¬ ContainsSeqCopyBi w u := Iff.rfl

theorem ContainsSeqCopyBi.congr_right {w : ℤ → β} {u₁ : List α} {u₂ : List γ}
    (hiso : IsSeqIso u₁ u₂) : ContainsSeqCopyBi w u₁ ↔ ContainsSeqCopyBi w u₂ := by
  constructor <;> rintro ⟨e, he⟩
  · refine ⟨(Fin.castOrderIso hiso.symm.length_eq).toOrderEmbedding.trans e, fun i j ↦ ?_⟩
    exact (hiso.symm.2 i j).trans (he _ _)
  · refine ⟨(Fin.castOrderIso hiso.length_eq).toOrderEmbedding.trans e, fun i j ↦ ?_⟩
    exact (hiso.2 i j).trans (he _ _)

theorem AvoidsSeqBi.congr_right {w : ℤ → β} {u₁ : List α} {u₂ : List γ}
    (hiso : IsSeqIso u₁ u₂) : AvoidsSeqBi w u₁ ↔ AvoidsSeqBi w u₂ :=
  not_congr (ContainsSeqCopyBi.congr_right hiso)

theorem containsSeqCopyBi_comp_of_injective {w : ℤ → β} {f : β → γ}
    (hf : Function.Injective f) {u : List α} :
    ContainsSeqCopyBi (f ∘ w) u ↔ ContainsSeqCopyBi w u := by
  constructor <;> rintro ⟨e, he⟩ <;> refine ⟨e, fun i j ↦ ?_⟩
  · exact (he i j).trans ⟨fun h ↦ hf h, fun h ↦ congrArg f h⟩
  · exact (he i j).trans ⟨fun h ↦ congrArg f h, fun h ↦ hf h⟩

/-- Any copy inside a finite contiguous slice `InfiniteWord.biSlice w a n` witnesses
`ContainsSeqCopyBi w u`. -/
theorem containsSeqCopyBi_of_biSlice {w : ℤ → β} {u : List α} {a : ℤ} {n : ℕ}
    (h : ContainsSeqCopy (InfiniteWord.biSlice w a n) u) : ContainsSeqCopyBi w u := by
  rw [containsSeqCopy_iff_exists_orderEmbedding] at h
  obtain ⟨e, he⟩ := h
  let sh : Fin (InfiniteWord.biSlice w a n).length ↪o ℤ :=
    { toFun := fun k ↦ a + (k.val : ℤ)
      inj' := fun _ _ h ↦ Fin.ext (Nat.cast_inj.mp (add_left_cancel h))
      map_rel_iff' := @fun x y ↦
        ⟨fun h ↦ Fin.le_def.mpr (Nat.cast_le.mp (le_of_add_le_add_left (a := a) h)),
         fun h ↦ Int.add_le_add_left (by exact_mod_cast Fin.le_def.mp h) a⟩ }
  refine ⟨e.trans sh, fun i j ↦ ?_⟩
  change u[i] = u[j] ↔ w (a + ((e i).val : ℤ)) = w (a + ((e j).val : ℤ))
  simpa [InfiniteWord.getElem_biSlice] using he i j

end Containment

/-! ### 3. r-Sparsity, Single-Letter Insertions, and Saturation -/

section SparsityAndSaturation

variable {α β γ : Type*}

/-- A finite sequence `s` is `r`-sparse if every contiguous window of length at most `r` has
pairwise distinct elements. -/
def IsRSparse (r : ℕ) (s : List α) : Prop :=
  ∀ i : ℕ, ((s.drop i).take r).Nodup

theorem isRSparse_def (r : ℕ) (s : List α) :
    IsRSparse r s = ∀ i : ℕ, ((s.drop i).take r).Nodup := rfl

theorem isRSparse_iff {r : ℕ} {s : List α} :
    IsRSparse r s ↔ ∀ i : ℕ, ((s.drop i).take r).Nodup := Iff.rfl

@[simp]
theorem isRSparse_zero (s : List α) : IsRSparse 0 s := fun _ ↦ by simp

@[simp]
theorem isRSparse_one (s : List α) : IsRSparse 1 s := fun i ↦ by
  rcases Nat.lt_or_ge i s.length with hi | hi
  · rw [List.take_one_drop_eq_of_lt_length hi]; exact List.nodup_singleton _
  · rw [List.drop_eq_nil_of_le hi]; simp

@[simp]
theorem isRSparse_nil (r : ℕ) : IsRSparse r ([] : List α) := fun _ ↦ by simp

/-- Pairwise index-distance characterization of `IsRSparse`. -/
theorem isRSparse_iff_forall_lt {r : ℕ} {s : List α} :
    IsRSparse r s ↔ ∀ i j : Fin s.length, i < j → (j : ℕ) - i < r → s[i] ≠ s[j] := by
  refine ⟨fun hs i j hij hdiff heq ↦ ?_, fun h i ↦ ?_⟩
  · have hnodup := hs i.val
    rw [List.nodup_iff_injective_getElem] at hnodup
    have hlen : (j : ℕ) - i < ((s.drop i.val).take r).length := by
      simp [List.length_take, List.length_drop]; omega
    have h0len : 0 < ((s.drop i.val).take r).length := by omega
    have hij' : i.val < j.val := hij
    have hget :
        ((s.drop i.val).take r)[0]'h0len = ((s.drop i.val).take r)[(j : ℕ) - i]'hlen := by
      simp only [List.getElem_take, List.getElem_drop, Nat.add_zero]
      have hidx_eq : (⟨i.val + (j.val - i.val), by omega⟩ : Fin s.length) = j :=
          Fin.ext (by dsimp; omega)
      exact heq.trans (congrArg (fun k : Fin s.length ↦ s[k]) hidx_eq.symm)
    have hidx := congrArg Fin.val (@hnodup ⟨0, h0len⟩ ⟨(j : ℕ) - i, hlen⟩ hget)
    simp at hidx; exact Nat.ne_of_lt hij (by omega)
  · rw [List.nodup_iff_injective_getElem]
    have hlt_abs : ∀ a b : Fin ((s.drop i).take r).length, a < b →
        ((s.drop i).take r)[a] = ((s.drop i).take r)[b] → False := fun a b hlt hab ↦ by
      have ha := a.isLt; have hb := b.isLt
      simp [List.length_take, List.length_drop] at ha hb
      have heq : s[i + a.val] = s[i + b.val] := by
        simpa [List.getElem_take, List.getElem_drop] using hab
      exact h ⟨i + a.val, by omega⟩ ⟨i + b.val, by omega⟩ (by simp [hlt]) (by simp; omega) heq
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hlt_abs a b hlt hab
    · exact hlt_abs b a hlt hab.symm

/-- For `r = 2`, `r`-sparsity is equivalent to the adjacent-distinctness (`List.IsChain (· ≠ ·)`)
property. -/
theorem isRSparse_two_iff_isChain {s : List α} : IsRSparse 2 s ↔ s.IsChain (· ≠ ·) := by
  rw [isRSparse_iff_forall_lt, List.isChain_iff_getElem]
  refine ⟨fun h i hi ↦ h ⟨i, by omega⟩ ⟨i + 1, hi⟩ (by simp) (by simp), fun h i j hij hdiff ↦ ?_⟩
  have hj : (j : ℕ) = i.val + 1 := by omega
  simpa [hj] using h i.val (hj ▸ j.isLt)

/-- `r`-sparsity is monotone downward in `r`. -/
theorem IsRSparse.mono {r₁ r₂ : ℕ} {s : List α} (hr : r₁ ≤ r₂) (hs : IsRSparse r₂ s) :
    IsRSparse r₁ s := by
  rw [isRSparse_iff_forall_lt] at hs ⊢
  exact fun i j hij hdiff ↦ hs i j hij (lt_of_lt_of_le hdiff hr)

theorem isRSparse_iff_nodup_of_length_le {r : ℕ} {s : List α} (h : s.length ≤ r) :
    IsRSparse r s ↔ s.Nodup :=
  ⟨fun hs ↦ by simpa [List.take_of_length_le h] using hs 0,
   fun hnd i ↦ ((hnd.drop).take)⟩

theorem IsRSparse.sublist_nodup_of_length_le {r : ℕ} {s : List α} (hs : IsRSparse r s)
    {i j : ℕ} (hij : j - i ≤ r) : ((s.drop i).take (j - i)).Nodup := by
  have heq : (s.drop i).take (j - i) = ((s.drop i).take r).take (j - i) := by
    rw [List.take_take, Nat.min_eq_left hij]
  rw [heq]
  exact (hs i).take

theorem IsRSparse.take {r : ℕ} {s : List α} (hs : IsRSparse r s) (k : ℕ) :
    IsRSparse r (s.take k) := by
  intro i
  rw [List.drop_take]
  have heq : ((s.drop i).take (k - i)).take r = ((s.drop i).take r).take (k - i) := by
    rw [List.take_take, Nat.min_comm, List.take_take]
  rw [heq]
  exact (hs i).take

theorem IsRSparse.drop {r : ℕ} {s : List α} (hs : IsRSparse r s) (k : ℕ) :
    IsRSparse r (s.drop k) := fun i ↦ by
  rw [List.drop_drop]; exact hs (k + i)

theorem IsRSparse.reverse {r : ℕ} {s : List α} (hs : IsRSparse r s) :
    IsRSparse r s.reverse := by
  rw [isRSparse_iff_forall_lt] at hs ⊢
  intro i j hij hdiff
  have hi_lt : (i : ℕ) < s.length := by simpa using i.isLt
  have hj_lt : (j : ℕ) < s.length := by simpa using j.isLt
  have hi : s.length - 1 - j.val < s.length := by omega
  have hj : s.length - 1 - i.val < s.length := by omega
  have hlt : (⟨s.length - 1 - j.val, hi⟩ : Fin s.length) < ⟨s.length - 1 - i.val, hj⟩ := by
    change s.length - 1 - j.val < s.length - 1 - i.val; omega
  have hd : (s.length - 1 - i.val) - (s.length - 1 - j.val) < r := by
    change j.val - i.val < r at hdiff; omega
  have h1 : s.reverse[i] = s[s.length - 1 - i.val]'hj := by
    rw [Fin.getElem_fin, List.getElem_reverse]
  have h2 : s.reverse[j] = s[s.length - 1 - j.val]'hi := by
    rw [Fin.getElem_fin, List.getElem_reverse]
  rw [h1, h2]
  exact (hs _ _ hlt hd).symm

@[simp, grind =]
theorem isRSparse_reverse_iff {r : ℕ} {s : List α} : IsRSparse r s.reverse ↔ IsRSparse r s :=
  ⟨fun h ↦ by simpa using h.reverse, fun h ↦ h.reverse⟩

theorem IsRSparse.map_of_injOn {f : α → β} {r : ℕ} {s : List α}
    (hf : Set.InjOn f {x | x ∈ s}) (hs : IsRSparse r s) : IsRSparse r (s.map f) := by
  rw [isRSparse_iff_forall_lt] at hs ⊢
  intro i j hij hdiff heq
  rw [Fin.getElem_fin, Fin.getElem_fin, List.getElem_map, List.getElem_map] at heq
  exact hs ⟨i.val, by simpa using i.isLt⟩ ⟨j.val, by simpa using j.isLt⟩ hij hdiff
    (hf (List.getElem_mem _) (List.getElem_mem _) heq)

theorem IsRSparse.of_isSeqIso {r : ℕ} {s : List α} {t : List β}
    (hiso : IsSeqIso s t) (hs : IsRSparse r s) : IsRSparse r t := by
  rw [isRSparse_iff_forall_lt] at hs ⊢
  intro i j hij hdiff heq
  have hi : (i : ℕ) < s.length := by rw [hiso.length_eq]; exact i.isLt
  have hj : (j : ℕ) < s.length := by rw [hiso.length_eq]; exact j.isLt
  exact hs ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij hdiff ((hiso.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩).mpr heq)

/-- Concatenation of two `r`-sparse sequences over disjoint alphabets remains `r`-sparse. -/
theorem isRSparse_append_disjoint {r : ℕ} {s₁ s₂ : List α} (h₁ : IsRSparse r s₁)
    (h₂ : IsRSparse r s₂) (hdisj : ∀ x ∈ s₁, x ∉ s₂) : IsRSparse r (s₁ ++ s₂) := by
  rw [isRSparse_iff_forall_lt] at h₁ h₂ ⊢
  intro i j hij hdiff
  rw [Fin.getElem_fin, Fin.getElem_fin]
  by_cases hi : i.val < s₁.length <;> by_cases hj : j.val < s₁.length
  · rw [List.getElem_append_left hi, List.getElem_append_left hj]
    exact h₁ ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij hdiff
  · have hj_ge : s₁.length ≤ j.val := Nat.le_of_not_lt hj
    have hj_len : j.val - s₁.length < s₂.length := by have := j.isLt; simp at this; omega
    rw [List.getElem_append_left hi, List.getElem_append_right hj_ge]
    exact fun heq ↦ hdisj (s₁[i.val]'hi) (List.getElem_mem hi)
      (heq ▸ List.getElem_mem hj_len)
  · exfalso; have : i.val < j.val := hij; omega
  · have hi_ge : s₁.length ≤ i.val := Nat.le_of_not_lt hi
    have hj_ge : s₁.length ≤ j.val := Nat.le_of_not_lt hj
    have hlen := j.isLt; simp at hlen
    rw [List.getElem_append_right hi_ge, List.getElem_append_right hj_ge]
    exact h₂ ⟨i.val - s₁.length, by omega⟩ ⟨j.val - s₁.length, by omega⟩
      (by change i.val - s₁.length < j.val - s₁.length; have : i.val < j.val := hij; omega)
      (by change (j.val - s₁.length) - (i.val - s₁.length) < r; have : j.val - i.val < r :=
          hdiff; omega)

instance instDecidableIsRSparse [DecidableEq α] (r : ℕ) (s : List α) :
    Decidable (IsRSparse r s) :=
  decidable_of_iff
    (∀ i : Fin (s.length + 1), ((s.drop i.val).take r).Nodup)
    ⟨fun h i ↦ if hi : i ≤ s.length then h ⟨i, Nat.lt_succ_of_le hi⟩
      else by rw [List.drop_eq_nil_of_le (le_of_not_ge hi)]; simp,
     fun h i ↦ h i.val⟩

/-- Insert letter `a` at position `i : Fin (s.length + 1)` inside `s`. -/
def insertAt (s : List α) (i : Fin (s.length + 1)) (a : α) : List α :=
  s.take i.val ++ a :: s.drop i.val

theorem insertAt_def (s : List α) (i : Fin (s.length + 1)) (a : α) :
    insertAt s i a = s.take i.val ++ a :: s.drop i.val := rfl

@[simp, grind =]
theorem length_insertAt (s : List α) (i : Fin (s.length + 1)) (a : α) :
    (insertAt s i a).length = s.length + 1 := by
  simp [insertAt, List.length_take, List.length_drop]; omega

theorem sublist_insertAt (s : List α) (i : Fin (s.length + 1)) (a : α) :
    s <+ insertAt s i a := by
  have h := List.take_append_drop i.val s
  rw [insertAt]
  conv_lhs => rw [← h]
  exact List.Sublist.append_left (List.sublist_cons_self a (s.drop i.val)) (s.take i.val)

@[simp]
theorem insertAt_zero (s : List α) (a : α) : insertAt s 0 a = a :: s := by
  simp [insertAt]

@[simp]
theorem insertAt_last (s : List α) (a : α) :
    insertAt s (Fin.last s.length) a = s ++ [a] := by
  simp [insertAt]

@[simp]
theorem mem_insertAt_iff {s : List α} {i : Fin (s.length + 1)} {a x : α} :
    x ∈ insertAt s i a ↔ x = a ∨ x ∈ s := by
  rw [insertAt, List.mem_append, List.mem_cons]
  constructor
  · rintro (h | rfl | h)
    · exact Or.inr (List.mem_of_mem_take h)
    · exact Or.inl rfl
    · exact Or.inr (List.mem_of_mem_drop h)
  · rintro (rfl | h)
    · exact Or.inr (Or.inl rfl)
    · rw [← List.take_append_drop i.val s, List.mem_append] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

theorem insertAt_map (f : α → β) (s : List α) (i : Fin (s.length + 1)) (a : α) :
    (insertAt s i a).map f =
      insertAt (s.map f) ⟨i.val, by simp [i.isLt]⟩ (f a) := by
  simp [insertAt, List.map_take, List.map_drop]

theorem insertAt_reverse (s : List α) (i : Fin (s.length + 1)) (a : α) :
    (insertAt s i a).reverse =
      insertAt s.reverse ⟨s.length - i.val, by rw [List.length_reverse]; omega⟩ a := by
  have hi : i.val ≤ s.length := Nat.lt_succ_iff.mp i.isLt
  simp only [insertAt, List.reverse_append, List.reverse_cons, List.append_assoc,
    List.reverse_take, List.reverse_drop]
  congr 2

theorem insertAt_append_left {s₁ s₂ : List α} {i : Fin (s₁.length + 1)} (a : α) :
    insertAt (s₁ ++ s₂) ⟨i.val, by simp; omega⟩ a = insertAt s₁ i a ++ s₂ := by
  have hi : i.val ≤ s₁.length := Nat.lt_succ_iff.mp i.isLt
  simp [insertAt, List.take_append_of_le_length hi, List.drop_append_of_le_length hi]

theorem insertAt_append_right {s₁ s₂ : List α} {i : Fin (s₂.length + 1)} (a : α) :
    insertAt (s₁ ++ s₂) ⟨s₁.length + i.val, by simp; omega⟩ a = s₁ ++ insertAt s₂ i a := by
  simp only [insertAt, List.take_append, List.drop_append,
    List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append, List.append_assoc,
    List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- Doubly infinite single-letter insertion between index `i` and `i + 1`. -/
def insertAtBi (w : ℤ → α) (i : ℤ) (a : α) : ℤ → α :=
  fun k ↦ if k ≤ i then w k else if k = i + 1 then a else w (k - 1)

theorem insertAtBi_def (w : ℤ → α) (i : ℤ) (a : α) :
    insertAtBi w i a = fun k ↦ if k ≤ i then w k else if k = i + 1 then a else w (k - 1) := rfl

@[simp, grind =]
theorem insertAtBi_apply (w : ℤ → α) (i : ℤ) (a : α) (k : ℤ) :
    insertAtBi w i a k = if k ≤ i then w k else if k = i + 1 then a else w (k - 1) := rfl

theorem insertAtBi_comp (f : α → β) (w : ℤ → α) (i : ℤ) (a : α) :
    f ∘ insertAtBi w i a = insertAtBi (f ∘ w) i (f a) := by
  ext k; dsimp [Function.comp, insertAtBi]; split_ifs <;> rfl

/-- Doubly infinite `r`-sparsity: every `r`-element contiguous slice `biSlice w i r` is `Nodup`. -/
def IsRSparseBi (r : ℕ) (w : ℤ → α) : Prop :=
  ∀ i : ℤ, (InfiniteWord.biSlice w i r).Nodup

theorem isRSparseBi_def (r : ℕ) (w : ℤ → α) :
    IsRSparseBi r w = ∀ i : ℤ, (InfiniteWord.biSlice w i r).Nodup := rfl

theorem isRSparseBi_iff {r : ℕ} {w : ℤ → α} :
    IsRSparseBi r w ↔ ∀ i : ℤ, (InfiniteWord.biSlice w i r).Nodup := Iff.rfl

theorem isRSparseBi_iff_forall_lt {r : ℕ} {w : ℤ → α} :
    IsRSparseBi r w ↔ ∀ i j : ℤ, i < j → j - i < r → w i ≠ w j := by
  refine ⟨fun hw i j hij hdiff heq ↦ ?_, fun h i ↦ ?_⟩
  · have hnd := hw i
    rw [List.nodup_iff_injective_getElem] at hnd
    have hj : (j - i).toNat < (InfiniteWord.biSlice w i r).length := by simp; omega
    have h0 : 0 < (InfiniteWord.biSlice w i r).length := by simp; omega
    have hget :
        (InfiniteWord.biSlice w i r)[0]'h0 = (InfiniteWord.biSlice w i r)[(j - i).toNat]'hj := by
      simp only [InfiniteWord.getElem_biSlice, Nat.cast_zero, add_zero]
      rw [show i + ((j - i).toNat : ℤ) = j by omega]
      exact heq
    have hidx := congrArg Fin.val (@hnd ⟨0, h0⟩ ⟨(j - i).toNat, hj⟩ hget)
    simp at hidx; omega
  · rw [List.nodup_iff_injective_getElem]
    have hlt_abs : ∀ a b : Fin (InfiniteWord.biSlice w i r).length, a < b →
        (InfiniteWord.biSlice w i r)[a] = (InfiniteWord.biSlice w i r)[b] → False :=
      fun a b hlt hab ↦ by
        have ha : a.val < r := by simpa using a.isLt
        have hb : b.val < r := by simpa using b.isLt
        have heq : w (i + a.val) = w (i + b.val) := by
            simpa [InfiniteWord.getElem_biSlice] using hab
        exact h (i + a.val) (i + b.val) (by omega) (by omega) heq
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hlt_abs a b hlt hab
    · exact hlt_abs b a hlt hab.symm

theorem isRSparseBi_comp_of_injective {r : ℕ} {w : ℤ → α} {f : α → β}
    (hf : Function.Injective f) : IsRSparseBi r (f ∘ w) ↔ IsRSparseBi r w := by
  simp only [isRSparseBi_iff_forall_lt, Function.comp_apply, ne_eq, hf.eq_iff]

/-- `s` is `u`-semisaturated over alphabet `A` if it is `r`-sparse, uses letters in `A`, and
every single-letter insertion from `A` either violates `r`-sparsity or creates a copy of `u`. -/
def IsSeqSemisaturated (A : Set α) (u : List β) (s : List α) : Prop :=
  IsRSparse (distinctLetterCount u) s ∧
    (∀ x ∈ s, x ∈ A) ∧
    ∀ (i : Fin (s.length + 1)) (a : α), a ∈ A →
      ¬ IsRSparse (distinctLetterCount u) (insertAt s i a) ∨ ContainsSeqCopy (insertAt s i a) u

theorem isSeqSemisaturated_def (A : Set α) (u : List β) (s : List α) :
    IsSeqSemisaturated A u s =
      (IsRSparse (distinctLetterCount u) s ∧
        (∀ x ∈ s, x ∈ A) ∧
        ∀ (i : Fin (s.length + 1)) (a : α), a ∈ A →
          ¬ IsRSparse (distinctLetterCount u) (insertAt s i a) ∨
            ContainsSeqCopy (insertAt s i a) u) := rfl

theorem isSeqSemisaturated_iff {A : Set α} {u : List β} {s : List α} :
    IsSeqSemisaturated A u s ↔
      IsRSparse (distinctLetterCount u) s ∧
        (∀ x ∈ s, x ∈ A) ∧
        ∀ (i : Fin (s.length + 1)) (a : α), a ∈ A →
          ¬ IsRSparse (distinctLetterCount u) (insertAt s i a) ∨
            ContainsSeqCopy (insertAt s i a) u := Iff.rfl

/-- `s` is `u`-saturated over alphabet `A` if it is `u`-semisaturated over `A` and avoids `u`. -/
def IsSeqSaturated (A : Set α) (u : List β) (s : List α) : Prop :=
  IsSeqSemisaturated A u s ∧ AvoidsSeq s u

theorem isSeqSaturated_def (A : Set α) (u : List β) (s : List α) :
    IsSeqSaturated A u s = (IsSeqSemisaturated A u s ∧ AvoidsSeq s u) := rfl

theorem isSeqSaturated_iff {A : Set α} {u : List β} {s : List α} :
    IsSeqSaturated A u s ↔ IsSeqSemisaturated A u s ∧ AvoidsSeq s u := Iff.rfl

/-- Doubly infinite `u`-saturation over alphabet `A`. -/
def IsSeqSaturatedBi (A : Set α) (u : List β) (w : ℤ → α) : Prop :=
  IsRSparseBi (distinctLetterCount u) w ∧
    (∀ i : ℤ, w i ∈ A) ∧
    AvoidsSeqBi w u ∧
    ∀ (i : ℤ) (a : α), a ∈ A →
      ¬ IsRSparseBi (distinctLetterCount u) (insertAtBi w i a) ∨
        ContainsSeqCopyBi (insertAtBi w i a) u

theorem isSeqSaturatedBi_def (A : Set α) (u : List β) (w : ℤ → α) :
    IsSeqSaturatedBi A u w =
      (IsRSparseBi (distinctLetterCount u) w ∧
        (∀ i : ℤ, w i ∈ A) ∧
        AvoidsSeqBi w u ∧
        ∀ (i : ℤ) (a : α), a ∈ A →
          ¬ IsRSparseBi (distinctLetterCount u) (insertAtBi w i a) ∨
            ContainsSeqCopyBi (insertAtBi w i a) u) := rfl

theorem isSeqSaturatedBi_iff {A : Set α} {u : List β} {w : ℤ → α} :
    IsSeqSaturatedBi A u w ↔
      IsRSparseBi (distinctLetterCount u) w ∧
        (∀ i : ℤ, w i ∈ A) ∧
        AvoidsSeqBi w u ∧
        ∀ (i : ℤ) (a : α), a ∈ A →
          ¬ IsRSparseBi (distinctLetterCount u) (insertAtBi w i a) ∨
            ContainsSeqCopyBi (insertAtBi w i a) u := Iff.rfl

theorem IsSeqSemisaturated.congr_pattern {A : Set α} {u₁ : List β} {u₂ : List γ} {s : List α}
    (h : IsSeqIso u₁ u₂) : IsSeqSemisaturated A u₁ s ↔ IsSeqSemisaturated A u₂ s := by
  simp only [IsSeqSemisaturated, h.distinctLetterCount_eq, ContainsSeqCopy.congr_right h]

theorem IsSeqSaturated.congr_pattern {A : Set α} {u₁ : List β} {u₂ : List γ} {s : List α}
    (h : IsSeqIso u₁ u₂) : IsSeqSaturated A u₁ s ↔ IsSeqSaturated A u₂ s := by
  simp only [IsSeqSaturated, IsSeqSemisaturated.congr_pattern h, AvoidsSeq.congr_right h]

theorem IsSeqSaturatedBi.congr_pattern {A : Set α} {u₁ : List β} {u₂ : List γ} {w : ℤ → α}
    (h : IsSeqIso u₁ u₂) : IsSeqSaturatedBi A u₁ w ↔ IsSeqSaturatedBi A u₂ w := by
  simp only [IsSeqSaturatedBi, h.distinctLetterCount_eq,
    AvoidsSeqBi.congr_right h, ContainsSeqCopyBi.congr_right h]

theorem IsSeqSemisaturated.reverse {A : Set α} {u : List β} {s : List α}
    (h : IsSeqSemisaturated A u s) : IsSeqSemisaturated A u.reverse s.reverse := by
  refine ⟨by simpa using h.1.reverse, fun x hx ↦ h.2.1 x (by simpa using hx), fun i a ha ↦ ?_⟩
  have hrev_idx : s.length - i.val < s.length + 1 := by have := i.isLt; simp at this; omega
  have h' := h.2.2 ⟨s.length - i.val, hrev_idx⟩ a ha
  have hins :
      insertAt s.reverse i a = (insertAt s ⟨s.length - i.val, hrev_idx⟩ a).reverse := by
    rw [insertAt_reverse]
    congr 1; ext; simp; have := i.isLt; simp at this; omega
  rw [hins]
  simpa [distinctLetterCount_reverse] using h'

theorem IsSeqSaturated.reverse {A : Set α} {u : List β} {s : List α}
    (h : IsSeqSaturated A u s) : IsSeqSaturated A u.reverse s.reverse :=
  ⟨h.1.reverse, avoidsSeq_reverse_iff.mpr h.2⟩

/-- Transport `IsSeqSemisaturated` along an alphabet bijection `e : α₁ ≃ α₂`. -/
theorem IsSeqSemisaturated.map_equiv {α₁ α₂ : Type*} (e : α₁ ≃ α₂) {A₁ : Set α₁} {A₂ : Set α₂}
    (hA : ∀ x, x ∈ A₁ ↔ e x ∈ A₂) {u : List β} {s : List α₁}
    (hs : IsSeqSemisaturated A₁ u s) : IsSeqSemisaturated A₂ u (s.map e) := by
  refine ⟨hs.1.map_of_injOn (fun _ _ _ _ h ↦ e.injective h), ?_, fun i b hb ↦ ?_⟩
  · intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact (hA x).mp (hs.2.1 x hx)
  · have ha : e.symm b ∈ A₁ := (hA _).mpr (by simpa using hb)
    have hstep := hs.2.2 ⟨i.val, by simpa using i.isLt⟩ (e.symm b) ha
    have hinj : Set.InjOn e {x | x ∈ insertAt s ⟨i.val, by simpa using i.isLt⟩ (e.symm b)} :=
      fun _ _ _ _ h ↦ e.injective h
    have hmap :
        (insertAt s ⟨i.val, by simpa using i.isLt⟩ (e.symm b)).map e = insertAt (s.map e) i b := by
      rw [insertAt_map]; simp
    rcases hstep with hsp | hcont
    · left; exact fun hc ↦ hsp (IsRSparse.of_isSeqIso (hmap ▸ (isSeqIso_of_injOn hinj).symm) hc)
    · right; rwa [← hmap, containsSeqCopy_map_of_injOn hinj]

/-- Transport `IsSeqSaturated` along an alphabet equivalence `e : α₁ ≃ α₂`. -/
theorem IsSeqSaturated.map_equiv {α₁ α₂ : Type*} (e : α₁ ≃ α₂) {A₁ : Set α₁} {A₂ : Set α₂}
    (hA : ∀ x, x ∈ A₁ ↔ e x ∈ A₂) {u : List β} {s : List α₁}
    (hs : IsSeqSaturated A₁ u s) : IsSeqSaturated A₂ u (s.map e) :=
  ⟨hs.1.map_equiv e hA,
   (avoidsSeq_map_of_injOn (fun _ _ _ _ h ↦ e.injective h)).mpr hs.2⟩

/-- Transport `IsSeqSaturatedBi` along an alphabet equivalence `e : α₁ ≃ α₂`. -/
theorem IsSeqSaturatedBi.map_equiv {α₁ α₂ : Type*} (e : α₁ ≃ α₂) {A₁ : Set α₁} {A₂ : Set α₂}
    (hA : ∀ x, x ∈ A₁ ↔ e x ∈ A₂) {u : List β} {w : ℤ → α₁}
    (hw : IsSeqSaturatedBi A₁ u w) : IsSeqSaturatedBi A₂ u (e ∘ w) := by
  refine ⟨(isRSparseBi_comp_of_injective e.injective).mpr hw.1, fun i ↦ (hA _).mp (hw.2.1 i), ?_,
    fun i b hb ↦ ?_⟩
  · simpa [AvoidsSeqBi, containsSeqCopyBi_comp_of_injective e.injective] using hw.2.2.1
  · have ha : e.symm b ∈ A₁ := (hA _).mpr (by simpa using hb)
    have hstep := hw.2.2.2 i (e.symm b) ha
    have hcomp : e ∘ insertAtBi w i (e.symm b) = insertAtBi (e ∘ w) i b := by
      rw [insertAtBi_comp, e.apply_symm_apply]
    rw [← hcomp, isRSparseBi_comp_of_injective e.injective,
      containsSeqCopyBi_comp_of_injective e.injective]
    exact hstep

end SparsityAndSaturation

/-! ### 4. Irreducibility and Block Localization -/

section Irreducibility

variable {α β γ : Type*}

/-- A sequence `u` is irreducible if it cannot be split into two nonempty contiguous parts with
disjoint letter sets. -/
def IsSeqIrreducible (u : List α) : Prop :=
  ∀ u₁ u₂ : List α, u = u₁ ++ u₂ → u₁ ≠ [] → u₂ ≠ [] → ∃ x : α, x ∈ u₁ ∧ x ∈ u₂

theorem isSeqIrreducible_def (u : List α) :
    IsSeqIrreducible u =
      ∀ u₁ u₂ : List α, u = u₁ ++ u₂ → u₁ ≠ [] → u₂ ≠ [] → ∃ x : α, x ∈ u₁ ∧ x ∈ u₂ := rfl

theorem isSeqIrreducible_iff {u : List α} :
    IsSeqIrreducible u ↔
      ∀ u₁ u₂ : List α, u = u₁ ++ u₂ → u₁ ≠ [] → u₂ ≠ [] → ∃ x : α, x ∈ u₁ ∧ x ∈ u₂ := Iff.rfl

/-- A sequence `u` is strongly irreducible if for any two distinct letters occurring in `u`,
neither occurs wholly before the other. -/
def IsSeqStronglyIrreducible (u : List α) : Prop :=
  ∀ a ∈ u, ∀ b ∈ u, a ≠ b → ∃ i j : Fin u.length, u[i] = a ∧ u[j] = b ∧ j < i

theorem isSeqStronglyIrreducible_def (u : List α) :
    IsSeqStronglyIrreducible u =
      ∀ a ∈ u, ∀ b ∈ u, a ≠ b → ∃ i j : Fin u.length, u[i] = a ∧ u[j] = b ∧ j < i := rfl

theorem isSeqStronglyIrreducible_iff {u : List α} :
    IsSeqStronglyIrreducible u ↔
      ∀ a ∈ u, ∀ b ∈ u, a ≠ b → ∃ i j : Fin u.length, u[i] = a ∧ u[j] = b ∧ j < i := Iff.rfl

/-- Equivalence with the paper's "neither all `a` before all `b` nor vice versa" phrasing. -/
theorem isSeqStronglyIrreducible_iff_not_all_before {u : List α} :
    IsSeqStronglyIrreducible u ↔
      ∀ a ∈ u, ∀ b ∈ u, a ≠ b →
        ¬ (∀ i j : Fin u.length, u[i] = a → u[j] = b → i < j) ∧
        ¬ (∀ i j : Fin u.length, u[i] = b → u[j] = a → i < j) := by
  refine ⟨fun h a ha b hb hne ↦ ⟨fun hab ↦ ?_, fun hba ↦ ?_⟩, fun h a ha b hb hne ↦ ?_⟩
  · obtain ⟨i, j, hi, hj, hlt⟩ := h a ha b hb hne; exact Nat.lt_asymm hlt (hab i j hi hj)
  · obtain ⟨i, j, hi, hj, hlt⟩ := h b hb a ha hne.symm; exact Nat.lt_asymm hlt (hba i j hi hj)
  · have h1 := (h a ha b hb hne).1
    push Not at h1
    obtain ⟨i, j, hi, hj, hij⟩ := h1
    have hneq : i ≠ j := fun heq ↦ hne (hi.symm.trans (heq ▸ hj))
    exact ⟨i, j, hi, hj, lt_of_le_of_ne hij hneq.symm⟩

/-- Every strongly irreducible sequence is irreducible. -/
theorem IsSeqStronglyIrreducible.isSeqIrreducible {u : List α}
    (h : IsSeqStronglyIrreducible u) : IsSeqIrreducible u := by
  intro u₁ u₂ hu h₁ h₂
  by_contra hdisj
  push Not at hdisj
  obtain ⟨a, ha₁⟩ := List.exists_mem_of_ne_nil u₁ h₁
  obtain ⟨b, hb₂⟩ := List.exists_mem_of_ne_nil u₂ h₂
  have hab : a ≠ b := fun heq ↦ hdisj a ha₁ (heq ▸ hb₂)
  obtain ⟨i, j, hi, hj, hlt⟩ := h a (hu ▸ List.mem_append_left u₂ ha₁)
    b (hu ▸ List.mem_append_right u₁ hb₂) hab
  have hlt_val : j.val < i.val := hlt
  by_cases hi1 : i.val < u₁.length
  · have hj1 : j.val < u₁.length := lt_trans hlt_val hi1
    have hj_mem : u[j.val]'j.isLt ∈ u₁ := by
      have : u[j.val]'j.isLt = u₁[j.val]'hj1 := by simp [hu, List.getElem_append_left hj1]
      rw [this]; exact List.getElem_mem hj1
    exact hdisj b (hj ▸ hj_mem) hb₂
  · have hi_ge : u₁.length ≤ i.val := Nat.le_of_not_lt hi1
    have hi_len : i.val - u₁.length < u₂.length := by have := i.isLt; simp [hu] at this; omega
    have hi_mem : u[i.val]'i.isLt ∈ u₂ := by
      have : u[i.val]'i.isLt = u₂[i.val - u₁.length]'hi_len := by
        simp [hu, List.getElem_append_right hi_ge]
      rw [this]; exact List.getElem_mem hi_len
    exact hdisj a ha₁ (hi ▸ hi_mem)

theorem IsSeqIrreducible.congr {u : List α} {v : List β} (hiso : IsSeqIso u v)
    (h : IsSeqIrreducible u) : IsSeqIrreducible v := by
  intro v₁ v₂ hv hv₁ hv₂
  let u₁ := u.take v₁.length; let u₂ := u.drop v₁.length
  have hu : u = u₁ ++ u₂ := (List.take_append_drop v₁.length u).symm
  have hv1_le : v₁.length ≤ u.length := by rw [hiso.length_eq, hv]; simp
  have hlen1 : u₁.length = v₁.length := by simp [u₁, hv1_le]
  have hu₁ : u₁ ≠ [] := fun h0 ↦ hv₁ (List.eq_nil_of_length_eq_zero (by rw [← hlen1, h0]; rfl))
  have hu₂ : u₂ ≠ [] := fun h0 ↦ hv₂ (by
    have hl : v.length = v₁.length + v₂.length := by simp [hv]
    have hlen_u2 : u₂.length = v₂.length := by simp [u₂, hiso.length_eq, hl]
    exact List.eq_nil_of_length_eq_zero (by rw [← hlen_u2, h0]; rfl))
  obtain ⟨x, hx₁, hx₂⟩ := h u₁ u₂ hu hu₁ hu₂
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx₁
  obtain ⟨j, hj, hxj⟩ := List.mem_iff_getElem.mp hx₂
  have hi_u : i < u.length := lt_of_lt_of_le hi (List.length_take_le' _ _)
  have hj_u : v₁.length + j < u.length := by have := hj; simp [u₂] at this; omega
  have heq_u : u[i]'hi_u = u[v₁.length + j]'hj_u := by
    have h1 : u[i]'hi_u = u₁[i]'hi := by simp [u₁]
    have h2 : u[v₁.length + j]'hj_u = u₂[j]'hj := by simp [u₂]
    rw [h1, h2, hxj]
  have hv_eq := (hiso.2 ⟨i, hi_u⟩ ⟨v₁.length + j, hj_u⟩).mp heq_u
  have hi_v1 : i < v₁.length := hlen1 ▸ hi
  have hj_v2 : j < v₂.length := by have := hj; simp [u₂, hiso.length_eq, hv] at this; omega
  refine ⟨v₁[i]'hi_v1, List.getElem_mem _, ?_⟩
  have hl1 : v[(⟨i, hi_u⟩ : Fin u.length).cast hiso.length_eq] = v₁[i]'hi_v1 := by
    simp only [Fin.getElem_fin, Fin.val_cast, hv]
    exact List.getElem_append_left hi_v1
  have hl2 : v[(⟨v₁.length + j, hj_u⟩ : Fin u.length).cast hiso.length_eq] = v₂[j]'hj_v2 := by
    simp only [Fin.getElem_fin, Fin.val_cast, hv]
    simp [List.getElem_append_right (Nat.le_add_right v₁.length j)]
  rw [← hl1, hv_eq, hl2]
  exact List.getElem_mem _

theorem IsSeqIrreducible.reverse {u : List α} (h : IsSeqIrreducible u) :
    IsSeqIrreducible u.reverse := by
  intro u₁ u₂ hu h₁ h₂
  have h' : u = u₂.reverse ++ u₁.reverse := by
    have := congrArg List.reverse hu; simpa [List.reverse_append] using this
  obtain ⟨x, hx₂, hx₁⟩ := h u₂.reverse u₁.reverse h' (by simpa using h₂) (by simpa using h₁)
  exact ⟨x, by simpa using hx₁, by simpa using hx₂⟩

theorem IsSeqStronglyIrreducible.congr {u : List α} {v : List β} (hiso : IsSeqIso u v)
    (h : IsSeqStronglyIrreducible u) : IsSeqStronglyIrreducible v := by
  intro a ha b hb hne
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  have hi' : i < u.length := hiso.length_eq.symm ▸ hi
  have hj' : j < u.length := hiso.length_eq.symm ▸ hj
  have hne' : u[i]'hi' ≠ u[j]'hj' := fun heq ↦ hne ((hiso.2 ⟨i, hi'⟩ ⟨j, hj'⟩).mp heq)
  obtain ⟨i₀, j₀, hi₀, hj₀, hlt⟩ := h _ (List.getElem_mem _) _ (List.getElem_mem _) hne'
  exact ⟨i₀.cast hiso.length_eq, j₀.cast hiso.length_eq,
    (hiso.2 i₀ ⟨i, hi'⟩).mp hi₀, (hiso.2 j₀ ⟨j, hj'⟩).mp hj₀, by simpa using hlt⟩

theorem IsSeqStronglyIrreducible.reverse {u : List α} (h : IsSeqStronglyIrreducible u) :
    IsSeqStronglyIrreducible u.reverse := by
  intro a ha b hb hne
  obtain ⟨i, j, hi, hj, hlt⟩ := h b (by simpa using hb) a (by simpa using ha) hne.symm
  have hlt_val : j.val < i.val := hlt
  have hi_rev : u.length - 1 - j.val < u.reverse.length := by simp; omega
  have hj_rev : u.length - 1 - i.val < u.reverse.length := by simp; omega
  refine ⟨⟨u.length - 1 - j.val, hi_rev⟩, ⟨u.length - 1 - i.val, hj_rev⟩, ?_, ?_, ?_⟩
  · have hjlt := j.isLt
    simp only [Fin.getElem_fin, List.getElem_reverse]
    have hidx : (⟨u.length - 1 - (u.length - 1 - j.val), by omega⟩ : Fin u.length) = j :=
      Fin.ext (by dsimp; omega)
    exact (congrArg (fun k : Fin u.length ↦ u[k]) hidx).trans hj
  · have hilt := i.isLt
    simp only [Fin.getElem_fin, List.getElem_reverse]
    have hidx : (⟨u.length - 1 - (u.length - 1 - i.val), by omega⟩ : Fin u.length) = i :=
      Fin.ext (by dsimp; omega)
    exact (congrArg (fun k : Fin u.length ↦ u[k]) hidx).trans hi
  · change u.length - 1 - i.val < u.length - 1 - j.val; omega

/-- If `u` is irreducible and embeds into `s₁ ++ s₂` over disjoint letter sets, it embeds into
either `s₁` or `s₂`. -/
theorem IsSeqIrreducible.exists_containsSeqCopy_of_append_disjoint {u : List α}
    (hu : IsSeqIrreducible u) {s₁ s₂ : List β} (hdisj : ∀ x ∈ s₁, x ∉ s₂)
    (hcont : ContainsSeqCopy (s₁ ++ s₂) u) : ContainsSeqCopy s₁ u ∨ ContainsSeqCopy s₂ u := by
  obtain ⟨v, hv, hiso⟩ := hcont
  obtain ⟨v₁, v₂, rfl, hv₁, hv₂⟩ := List.sublist_append_iff.mp hv
  rcases eq_or_ne v₁ [] with rfl | hv₁_ne
  · right; exact ⟨v₂, hv₂, by simpa using hiso⟩
  rcases eq_or_ne v₂ [] with rfl | hv₂_ne
  · left; exact ⟨v₁, hv₁, by simpa using hiso⟩
  exfalso
  have hu' : IsSeqIrreducible (v₁ ++ v₂) := hu.congr hiso
  obtain ⟨y, hy₁, hy₂⟩ := hu' v₁ v₂ rfl hv₁_ne hv₂_ne
  exact hdisj y (hv₁.subset hy₁) (hv₂.subset hy₂)

/-- If `u` is irreducible (`u ≠ []`) and embeds into a concatenation of pairwise letter-disjoint
blocks `bs`, then `u` embeds into some block `b ∈ bs`. -/
theorem IsSeqIrreducible.exists_containsSeqCopy_of_flatten_disjoint {u : List α}
    (hu : IsSeqIrreducible u) (hne : u ≠ []) (bs : List (List β))
    (hdisj : bs.Pairwise fun b₁ b₂ ↦ ∀ x ∈ b₁, x ∉ b₂)
    (hcont : ContainsSeqCopy bs.flatten u) : ∃ b ∈ bs, ContainsSeqCopy b u := by
  induction bs with
  | nil =>
    simp only [List.flatten_nil, containsSeqCopy_nil_left_iff] at hcont
    exact absurd hcont hne
  | cons b bs ih =>
    rw [List.pairwise_cons] at hdisj
    rw [List.flatten_cons] at hcont
    have hdisj_head : ∀ x ∈ b, x ∉ bs.flatten := fun x hx hflat ↦ by
      obtain ⟨b', hb', hxb'⟩ := List.mem_flatten.mp hflat
      exact hdisj.1 b' hb' x hx hxb'
    rcases hu.exists_containsSeqCopy_of_append_disjoint hdisj_head hcont with hb | hbs
    · exact ⟨b, by simp, hb⟩
    · obtain ⟨b', hb', hc⟩ := ih hdisj.2 hbs
      exact ⟨b', List.mem_cons_of_mem b hb', hc⟩

/-- In a finite sequence `s`, if every occurrence of `x` precedes every occurrence of `y`, then
no copy of a strongly irreducible sequence `u` in `s` can use both `x` and `y`. -/
theorem IsSeqStronglyIrreducible.not_both_mem_of_all_lt {u : List α}
    (hu : IsSeqStronglyIrreducible u) {s : List β} {x y : β}
    (hord : ∀ p q : Fin s.length, s[p] = x → s[q] = y → p < q)
    {e : Fin u.length ↪o Fin s.length}
    (he : ∀ i j : Fin u.length, u[i] = u[j] ↔ s[e i] = s[e j])
    {i j : Fin u.length} (hi : s[e i] = x) (hj : s[e j] = y) : False := by
  have hne : u[i] ≠ u[j] := fun heq ↦ by
    have hs : s[e i] = s[e j] := (he i j).mp heq
    have hxy : x = y := hi.symm.trans (hs.trans hj)
    exact lt_irrefl (e i) (hord (e i) (e i) hi (hxy ▸ hi))
  obtain ⟨i', j', hi', hj', hlt⟩ :=
    hu u[i] (List.getElem_mem _) u[j] (List.getElem_mem _) hne
  have hsx : s[e i'] = x := ((he i' i).mp hi').trans hi
  have hsy : s[e j'] = y := ((he j' j).mp hj').trans hj
  exact lt_asymm (e.strictMono hlt) (hord (e i') (e j') hsx hsy)

/-- Doubly infinite version of `IsSeqStronglyIrreducible.not_both_mem_of_all_lt`. -/
theorem IsSeqStronglyIrreducible.not_both_mem_of_all_lt_bi {u : List α}
    (hu : IsSeqStronglyIrreducible u) {w : ℤ → β} {x y : β}
    (hord : ∀ p q : ℤ, w p = x → w q = y → p < q)
    {e : Fin u.length ↪o ℤ}
    (he : ∀ i j : Fin u.length, u[i] = u[j] ↔ w (e i) = w (e j))
    {i j : Fin u.length} (hi : w (e i) = x) (hj : w (e j) = y) : False := by
  have hne : u[i] ≠ u[j] := fun heq ↦ by
    have hw : w (e i) = w (e j) := (he i j).mp heq
    have hxy : x = y := hi.symm.trans (hw.trans hj)
    exact lt_irrefl (e i) (hord (e i) (e i) hi (hxy ▸ hi))
  obtain ⟨i', j', hi', hj', hlt⟩ :=
    hu u[i] (List.getElem_mem _) u[j] (List.getElem_mem _) hne
  have hwx : w (e i') = x := ((he i' i).mp hi').trans hi
  have hwy : w (e j') = y := ((he j' j).mp hj').trans hj
  exact lt_asymm (e.strictMono hlt) (hord (e i') (e j') hwx hwy)

end Irreducibility

end Combinatorics.SequenceSaturation
