/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset
public import TauCeti.Combinatorics.Young.RobinsonSchensted

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Greene's Theorem and Shape Preservation under Order Reversal

This module formalizes **Greene's theorem (1974)** on $k$-increasing subwords of finite words and
the shape of the Robinson--Schensted insertion tableau, together with Knuth invariance of Greene's
invariant and shape preservation under simultaneous word reversal and order reversal.

A position subset `S : Finset (Fin w.length)` is a **$k$-increasing subword**
(`Plactic.IsKIncreasingSubword w k S`) if it admits a coloring `c : ↥S → Fin k` weakly increasing
on each color class. **Greene's invariant** (`Plactic.greeneInc w k`) is the maximum cardinality of
such a subset. Direct Knuth invariance reduces `greeneInc w k` to
`greeneInc ((robinsonSchensted w).1.reverse.flatten) k`, which equals
`∑ i ∈ Finset.range k, ((robinsonSchensted w).1.getD i []).length`.

## Main declarations

- `Plactic.IsKIncreasingSubword`, `Plactic.isKIncreasingSubword_def`,
  `Plactic.isKIncreasingSubword_iff`, `Plactic.isKIncreasingSubword_empty`,
  `Plactic.isKIncreasingSubword_zero_iff`: $k$-increasing subwords of a word.
- `Plactic.greeneInc`, `Plactic.greeneInc_def`, `Plactic.le_greeneInc_iff`,
  `Plactic.greeneInc_le_iff`, `Plactic.greeneInc_zero`, `Plactic.greeneInc_nil`: Greene's
  $k$-increasing invariant and its extremal characterization.
- `Plactic.greeneInc_knuth_acb`, `Plactic.greeneInc_knuth_bac`: Knuth invariance of `greeneInc`.
- `Plactic.greeneInc_rowBump`, `Plactic.greeneInc_rowInsert`,
  `Plactic.greeneInc_eq_greeneInc_robinsonSchensted`, `Plactic.greeneInc_tableauReadingWord`:
  reduction to the insertion-tableau reading word and exact tableau evaluation.
- `Plactic.greeneInc_eq_sum_rowLen`: **Greene's theorem**.
- `Plactic.greeneInc_one`, `Plactic.greeneInc_reverse_map_of_strictAntiOn`,
  `Plactic.length_getD_robinsonSchensted_reverse_map`,
  `Plactic.map_length_robinsonSchensted_reverse_map`, `Plactic.greeneInc_map_of_strictMonoOn`:
  Schensted's $k = 1$ theorem, shape preservation under simultaneous word and order reversal, and
  order-preserving map invariance.
- `Plactic.robinsonSchensted_fst_three_one_two_one_four`,
  `Plactic.greeneInc_three_one_two_one_four_one`, `Plactic.greeneInc_three_one_two_one_four_two`,
  `Plactic.map_length_robinsonSchensted_reverse_complement_witness`: concrete witnesses.

## References

* C. Greene, *An extension of Schensted's theorem*, Adv. Math. 14 (1974), 254--265.
* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Section 3.1 and Appendix A.1.
* B. E. Sagan, *The Symmetric Group*, 2nd ed., Springer GTM 203 (2001), Section 3.5.
* Bruce E. Sagan, Alexander N. Wilson, *Centralizers in the plactic monoid*, arXiv:2410.20460
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Plactic

open TauCeti
open List

/-! ### 1. $k$-Increasing Subwords and Greene's Invariant -/

section Definitions
variable {α : Type*} [LE α]

/-- A subset of positions `S : Finset (Fin w.length)` is a **`k`-increasing subword** of `w` if it
admits a coloring `c : ↥S → Fin k` weakly increasing on each color class. -/
def IsKIncreasingSubword (w : List α) (k : ℕ) (S : Finset (Fin w.length)) : Prop :=
  ∃ c : ↥S → Fin k, ∀ i j : ↥S, i.val < j.val → c i = c j → w[i.val] ≤ w[j.val]

/-- Unfolding characterization of `Plactic.IsKIncreasingSubword`. -/
theorem isKIncreasingSubword_def (w : List α) (k : ℕ) (S : Finset (Fin w.length)) :
    IsKIncreasingSubword w k S ↔
      ∃ c : ↥S → Fin k, ∀ i j : ↥S, i.val < j.val → c i = c j → w[i.val] ≤ w[j.val] := Iff.rfl

@[simp, grind =]
theorem isKIncreasingSubword_iff (w : List α) (k : ℕ) (S : Finset (Fin w.length)) :
    IsKIncreasingSubword w k S ↔
      ∃ c : ↥S → Fin k, ∀ i j : ↥S, i.val < j.val → c i = c j → w[i.val] ≤ w[j.val] := Iff.rfl

/-- The empty subset of positions is `k`-increasing in every word. -/
theorem isKIncreasingSubword_empty (w : List α) (k : ℕ) :
    IsKIncreasingSubword w k (∅ : Finset (Fin w.length)) :=
  ⟨fun i ↦ (Finset.notMem_empty i.val i.property).elim,
    fun i ↦ (Finset.notMem_empty i.val i.property).elim⟩

/-- Only the empty set of positions is `0`-increasing. -/
theorem isKIncreasingSubword_zero_iff (w : List α) (S : Finset (Fin w.length)) :
    IsKIncreasingSubword w 0 S ↔ S = ∅ :=
  ⟨fun ⟨c, _⟩ ↦ Finset.eq_empty_of_forall_notMem fun i hi ↦ (c ⟨i, hi⟩).elim0,
    fun h ↦ h ▸ isKIncreasingSubword_empty w 0⟩

/-- **Greene's `k`-increasing invariant** of `w : List α`: maximum cardinality of a `k`-increasing
subword of `w`. -/
noncomputable def greeneInc (w : List α) (k : ℕ) : ℕ :=
  (@Finset.filter (Finset (Fin w.length)) (IsKIncreasingSubword w k)
    (Classical.decPred _) Finset.univ).sup Finset.card

/-- Defining formula for `Plactic.greeneInc`. -/
theorem greeneInc_def (w : List α) (k : ℕ) :
    greeneInc w k =
      (@Finset.filter (Finset (Fin w.length)) (IsKIncreasingSubword w k)
        (Classical.decPred _) Finset.univ).sup Finset.card := rfl

/-- Any `k`-increasing subword of `w` has cardinality at most `greeneInc w k`. -/
theorem card_le_greeneInc {w : List α} {k : ℕ} {S : Finset (Fin w.length)}
    (hS : IsKIncreasingSubword w k S) : S.card ≤ greeneInc w k := by
  classical
  rw [greeneInc_def]
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)

/-- Upper-bound characterization of `Plactic.greeneInc`. -/
theorem greeneInc_le_iff {w : List α} {k m : ℕ} :
    greeneInc w k ≤ m ↔ ∀ S : Finset (Fin w.length), IsKIncreasingSubword w k S → S.card ≤ m := by
  classical
  refine ⟨fun h _ hS ↦ (card_le_greeneInc hS).trans h, fun h ↦ ?_⟩
  rw [greeneInc_def]; exact Finset.sup_le fun S hS ↦ h S (Finset.mem_filter.mp hS).2

/-- Lower-bound characterization of `Plactic.greeneInc`. -/
theorem le_greeneInc_iff {w : List α} {k m : ℕ} :
    m ≤ greeneInc w k ↔ ∃ S : Finset (Fin w.length), IsKIncreasingSubword w k S ∧ m ≤ S.card := by
  refine ⟨fun hm ↦ ?_, fun ⟨S, hS, hm⟩ ↦ hm.trans (card_le_greeneInc hS)⟩
  by_cases hm0 : m = 0
  · exact ⟨∅, isKIncreasingSubword_empty w k, by omega⟩
  · by_contra hno; push Not at hno
    have hle := greeneInc_le_iff.mpr fun S hS ↦ Nat.le_sub_one_of_lt (hno S hS); omega

/-- For `k = 0`, Greene's invariant vanishes on every word. -/
@[simp] theorem greeneInc_zero (w : List α) : greeneInc w 0 = 0 :=
  Nat.eq_zero_of_le_zero <| greeneInc_le_iff.mpr fun S hS ↦ by
    rw [(isKIncreasingSubword_zero_iff w S).mp hS, Finset.card_empty]

/-- Greene's invariant vanishes on the empty word. -/
@[simp] theorem greeneInc_nil (k : ℕ) : greeneInc ([] : List α) k = 0 :=
  Nat.eq_zero_of_le_zero <| greeneInc_le_iff.mpr fun S _ ↦ by simpa using Finset.card_le_univ S

/-- Greene's invariant is monotone in `k`. -/
theorem greeneInc_mono (w : List α) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    greeneInc w k₁ ≤ greeneInc w k₂ :=
  greeneInc_le_iff.mpr fun S hS ↦ by
    obtain ⟨c, hc⟩ := (isKIncreasingSubword_iff w k₁ S).mp hS
    exact card_le_greeneInc ((isKIncreasingSubword_iff w k₂ S).mpr
      ⟨fun i ↦ Fin.castLE hk (c i), fun i j hij hcij ↦ hc i j hij (Fin.castLE_injective hk hcij)⟩)

/-- Greene's invariant is at most the length of the word. -/
theorem greeneInc_le_length (w : List α) (k : ℕ) : greeneInc w k ≤ w.length :=
  greeneInc_le_iff.mpr fun S _ ↦ by simpa using Finset.card_le_univ S

end Definitions

/-! ### 2. Order-Preserving and Order-Reversing Transport -/

section MapTransport

private theorem greeneInc_le_of_equiv {α β : Type*} [LE α] [LE β]
    {u : List α} {v : List β} (e : Fin u.length ≃ Fin v.length)
    (h1 : ∀ i j : Fin v.length, i < j → e.symm i < e.symm j →
      u[(e.symm i).val] ≤ u[(e.symm j).val] → v[i.val] ≤ v[j.val])
    (h2 : ∀ i j : Fin v.length, i < j → e.symm j < e.symm i →
      u[(e.symm j).val] ≤ u[(e.symm i).val] → v[i.val] ≤ v[j.val])
    (k : ℕ) : greeneInc u k ≤ greeneInc v k := by
  refine greeneInc_le_iff.mpr fun S hS ↦ ?_
  obtain ⟨c, hc⟩ := (isKIncreasingSubword_iff u k S).mp hS
  rw [← Finset.card_map e.toEmbedding]
  refine card_le_greeneInc ((isKIncreasingSubword_iff v k (S.map e.toEmbedding)).mpr ?_)
  refine ⟨fun i ↦ c ⟨e.symm i.val, Finset.mem_map_equiv.mp i.property⟩, fun i j hij hcij ↦ ?_⟩
  rcases lt_trichotomy (e.symm i.val) (e.symm j.val) with hlt | heq | hgt
  · exact h1 i.val j.val hij hlt (hc ⟨_, Finset.mem_map_equiv.mp i.property⟩
      ⟨_, Finset.mem_map_equiv.mp j.property⟩ hlt hcij)
  · exact absurd (e.symm.injective heq) hij.ne
  · exact h2 i.val j.val hij hgt (hc ⟨_, Finset.mem_map_equiv.mp j.property⟩
      ⟨_, Finset.mem_map_equiv.mp i.property⟩ hgt hcij.symm)

/-- Applying `f` satisfying `a ≤ b ↔ f a ≤ f b` on the letters of `w` preserves `greeneInc`. -/
theorem greeneInc_map_of_le_iff {α β : Type*} [LE α] [LE β]
    {w : List α} {f : α → β} (hf : ∀ a ∈ w, ∀ b ∈ w, a ≤ b ↔ f a ≤ f b) (k : ℕ) :
    greeneInc (w.map f) k = greeneInc w k := by
  refine le_antisymm ?_ ?_
  · refine greeneInc_le_of_equiv (finCongr (length_map f)) (fun i j _ _ h ↦ ?_)
      (fun _ _ hij hgt _ ↦ absurd hij hgt.not_gt) k
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast, getElem_map] at h
    exact (hf _ (getElem_mem _) _ (getElem_mem _)).mpr h
  · refine greeneInc_le_of_equiv (finCongr (length_map f).symm) (fun i j _ _ h ↦ ?_)
      (fun _ _ hij hgt _ ↦ absurd hij hgt.not_gt) k
    simp only [getElem_map]; exact (hf _ (getElem_mem _) _ (getElem_mem _)).mp h

/-- Applying a map that is strictly monotone on the letters of `w` preserves `greeneInc`. -/
theorem greeneInc_map_of_strictMonoOn {α β : Type*} [LinearOrder α] [Preorder β]
    {w : List α} {f : α → β} (hf : ∀ a ∈ w, ∀ b ∈ w, a < b → f a < f b) (k : ℕ) :
    greeneInc (w.map f) k = greeneInc w k :=
  greeneInc_map_of_le_iff (fun a ha b hb ↦ ⟨fun hab ↦
    (eq_or_lt_of_le hab).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ (hf a ha b hb hlt).le,
    fun hfab ↦ by by_contra hba; exact absurd (hf b hb a ha (not_le.mp hba)) (not_lt_of_ge hfab)⟩) k

/-- Simultaneously reversing `w` and applying `f` with `a ≤ b ↔ f b ≤ f a` preserves `greeneInc`. -/
theorem greeneInc_reverse_map_of_le_iff {α β : Type*} [LE α] [LE β]
    {w : List α} {f : α → β} (hf : ∀ a ∈ w, ∀ b ∈ w, a ≤ b ↔ f b ≤ f a) (k : ℕ) :
    greeneInc (w.map f).reverse k = greeneInc w k := by
  have hlen : (w.map f).reverse.length = w.length := by simp
  refine le_antisymm ?_ ?_
  · refine greeneInc_le_of_equiv ((finCongr hlen).trans Fin.revPerm)
      (fun i j hij hlt _ ↦ absurd (Fin.rev_lt_rev.mpr hij) hlt.not_gt) (fun i j _ _ h ↦ ?_) k
    simp only [Equiv.symm_trans_apply, finCongr_symm, finCongr_apply, Fin.revPerm_symm,
      Fin.revPerm_apply, Fin.val_cast, Fin.val_rev, getElem_reverse, length_map, getElem_map] at h
    simp only [show w.length - 1 - (w.length - (i.val + 1)) = i.val by omega,
      show w.length - 1 - (w.length - (j.val + 1)) = j.val by omega] at h
    exact (hf _ (getElem_mem _) _ (getElem_mem _)).mpr h
  · refine greeneInc_le_of_equiv (Fin.revPerm.trans (finCongr hlen.symm))
      (fun i j hij hlt _ ↦ by rw [Fin.lt_def] at hij hlt; simp [Fin.val_rev] at hlt; omega)
      (fun i j _ _ h ↦ ?_) k
    simp only [Equiv.symm_trans_apply, finCongr_symm, finCongr_apply, Fin.revPerm_symm,
      Fin.revPerm_apply, Fin.val_rev, Fin.val_cast] at h
    simp only [getElem_reverse, length_map, getElem_map,
      show w.length - 1 - i.val = w.length - (i.val + 1) by omega,
      show w.length - 1 - j.val = w.length - (j.val + 1) by omega]
    exact (hf _ (getElem_mem _) _ (getElem_mem _)).mp h

/-- Simultaneously reversing `w` and applying a strictly antitone map preserves `greeneInc`. -/
theorem greeneInc_reverse_map_of_strictAntiOn {α β : Type*} [LinearOrder α] [Preorder β]
    {w : List α} {f : α → β} (hf : ∀ a ∈ w, ∀ b ∈ w, a < b → f b < f a) (k : ℕ) :
    greeneInc (w.map f).reverse k = greeneInc w k :=
  greeneInc_reverse_map_of_le_iff (fun a ha b hb ↦ ⟨fun hab ↦
    (eq_or_lt_of_le hab).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ (hf a ha b hb hlt).le,
    fun hfba ↦ by by_contra hba; exact absurd (hf b hb a ha (not_le.mp hba)) (not_lt_of_ge hfba)⟩) k

end MapTransport

/-! ### 3. Knuth Invariance of Greene's Invariant -/

section KnuthInvariance
variable {α : Type*}

private def ValidColoring [LE α] {N k : ℕ} (f : Fin N → α) (c : Fin N → Option (Fin k)) : Prop :=
  ∀ i j : Fin N, i < j → ∀ t : Fin k, c i = some t → c j = some t → f i ≤ f j

private lemma exists_validColoring_of_isKIncreasingSubword [LE α] {w : List α} {k : ℕ}
    {S : Finset (Fin w.length)} (hS : IsKIncreasingSubword w k S) :
    ∃ c : Fin w.length → Option (Fin k),
      ValidColoring (fun i ↦ w[i.val]) c ∧ (Finset.univ.filter fun i ↦ (c i).isSome) = S := by
  classical
  obtain ⟨col, hcol⟩ := (isKIncreasingSubword_iff w k S).mp hS
  refine ⟨fun i ↦ if h : i ∈ S then some (col ⟨i, h⟩) else none, fun i j hij t hci hcj ↦ ?_, ?_⟩
  · have hi : i ∈ S := by by_contra h; simp [h] at hci
    have hj : j ∈ S := by by_contra h; simp [h] at hcj
    simp only [hi, hj, ↓reduceDIte, Option.some.injEq] at hci hcj
    exact hcol ⟨i, hi⟩ ⟨j, hj⟩ hij (hci.trans hcj.symm)
  · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs with h <;> simp [h]

private lemma isKIncreasingSubword_of_validColoring [LE α] {w : List α} {k : ℕ}
    {c : Fin w.length → Option (Fin k)} (hc : ValidColoring (fun i ↦ w[i.val]) c) :
    IsKIncreasingSubword w k (Finset.univ.filter fun i ↦ (c i).isSome) :=
  (isKIncreasingSubword_iff w k _).mpr
    ⟨fun i ↦ (c i.val).get (Finset.mem_filter.mp i.property).2, fun i j hij hcij ↦
      hc i.val j.val hij _ (Option.some_get _).symm
        ((Option.some_get _).symm.trans (congrArg some hcij.symm))⟩

private lemma validColoring_swap_adj [LE α] {N k : ℕ} {f g : Fin N → α} {p₀ p₁ : Fin N}
    (hp : p₀.val + 1 = p₁.val) (hg : ∀ i : Fin N, g i = f (Equiv.swap p₀ p₁ i))
    {c : Fin N → Option (Fin k)} (hc : ValidColoring f c)
    (hdiff : ∀ t : Fin k, ¬ (c p₀ = some t ∧ c p₁ = some t)) :
    ValidColoring g (c ∘ Equiv.swap p₀ p₁) ∧
      (Finset.univ.filter fun i ↦ ((c ∘ Equiv.swap p₀ p₁) i).isSome).card =
        (Finset.univ.filter fun i ↦ (c i).isSome).card := by
  refine ⟨fun i j hij t hci hcj ↦ ?_, Finset.card_nbij' (Equiv.swap p₀ p₁) (Equiv.swap p₀ p₁)
    (fun i hi ↦ by simpa [Function.comp_apply] using hi)
    (fun i hi ↦ by simpa [Function.comp_apply] using hi)
    (fun i _ ↦ Equiv.swap_apply_self p₀ p₁ i) (fun i _ ↦ Equiv.swap_apply_self p₀ p₁ i)⟩
  dsimp only [Function.comp_apply] at hci hcj
  have hnot : ¬ (i = p₀ ∧ j = p₁) := by
    rintro ⟨rfl, rfl⟩; simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at hci hcj
    exact hdiff t ⟨hcj, hci⟩
  have hlt : Equiv.swap p₀ p₁ i < Equiv.swap p₀ p₁ j := by
    rw [Fin.lt_def] at hij ⊢; simp only [Equiv.swap_apply_def]
    split_ifs <;> simp_all only [Fin.ext_iff, true_and, not_true_eq_false, false_and,
      not_false_eq_true] <;> omega
  rw [hg i, hg j]; exact hc _ _ hlt t hci hcj

private lemma pos_cases_three {N : ℕ} {p₀ p₁ p₂ : Fin N}
    (hp01 : p₀.val + 1 = p₁.val) (hp12 : p₁.val + 1 = p₂.val) (q : Fin N) :
    q < p₀ ∨ q = p₀ ∨ q = p₁ ∨ q = p₂ ∨ p₂ < q := by
  by_cases h0 : q.val < p₀.val
  · exact Or.inl (Fin.lt_def.mpr h0)
  by_cases h0e : q.val = p₀.val
  · exact Or.inr (Or.inl (Fin.ext h0e))
  by_cases h1e : q.val = p₁.val
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h1e)))
  by_cases h2e : q.val = p₂.val
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h2e))))
  exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.lt_def.mpr (by omega)))))

private lemma validColoring_color_t_patch [Preorder α] {N k : ℕ} {g : Fin N → α}
    {p₀ p₁ p₂ : Fin N} {a b d : α} (hp01 : p₀.val + 1 = p₁.val) (hp12 : p₁.val + 1 = p₂.val)
    (hab : a ≤ b) (hbd : b ≤ d) (hg1 : g p₁ = a) (hg2 : g p₂ = b)
    {col' : Fin N → Option (Fin k)} {r : Fin k}
    (hne0 : ∀ q : Fin N, col' q = some r → q ≠ p₀)
    (hle_a : ∀ q < p₀, col' q = some r → g q ≤ a)
    (hge_d : ∀ q, p₂ < q → col' q = some r → d ≤ g q)
    (hsame : ∀ i j : Fin N, i < j → (j < p₀ ∨ p₂ < i) →
      col' i = some r → col' j = some r → g i ≤ g j)
    {i j : Fin N} (hij : i < j) (hci : col' i = some r) (hcj : col' j = some r) : g i ≤ g j := by
  have hi0' : i.val ≠ p₀.val := fun h ↦ hne0 i hci (Fin.ext h)
  rcases pos_cases_three hp01 hp12 j with hj0 | rfl | rfl | rfl | hj2
  · exact hsame i j hij (Or.inl hj0) hci hcj
  · exact absurd rfl (hne0 j hcj)
  · rw [hg1]; exact hle_a i (Fin.lt_def.mpr (by rw [Fin.lt_def] at hij; omega)) hci
  · rcases lt_or_eq_of_le (show i.val ≤ p₁.val by rw [Fin.lt_def] at hij; omega) with h | h
    · rw [hg2]; exact (hle_a i (Fin.lt_def.mpr (by omega)) hci).trans hab
    · rw [Fin.ext h, hg1, hg2]; exact hab
  · rcases pos_cases_three hp01 hp12 i with hi0 | rfl | rfl | rfl | hi2
    · exact (hle_a i hi0 hci).trans (hab.trans (hbd.trans (hge_d j hj2 hcj)))
    · exact absurd rfl (hne0 i hci)
    · rw [hg1]; exact (hab.trans hbd).trans (hge_d j hj2 hcj)
    · rw [hg2]; exact hbd.trans (hge_d j hj2 hcj)
    · exact hsame i j hij (Or.inr hi2) hci hcj

private lemma validColoring_acb_none_case [Preorder α] {N k : ℕ} {f g : Fin N → α}
    {p₀ p₁ p₂ : Fin N} {a b c : α} (hp01 : p₀.val + 1 = p₁.val) (hp12 : p₁.val + 1 = p₂.val)
    (hab : a ≤ b) (hbc : b < c) (hf0 : f p₀ = a) (hf1 : f p₁ = c) (hg1 : g p₁ = a) (hg2 : g p₂ = b)
    (hother : ∀ i : Fin N, i ≠ p₀ → i ≠ p₁ → i ≠ p₂ → g i = f i)
    {col : Fin N → Option (Fin k)} (hcol : ValidColoring f col)
    {t : Fin k} (hcol0 : col p₀ = some t) (hcol1 : col p₁ = some t) (hcol2 : col p₂ = none) :
    ∃ col' : Fin N → Option (Fin k), ValidColoring g col' ∧
      (Finset.univ.filter fun i ↦ (col' i).isSome).card =
        (Finset.univ.filter fun i ↦ (col i).isSome).card := by
  classical
  have hp01_lt : p₀ < p₁ := Fin.lt_def.mpr (by omega)
  have hp12_lt : p₁ < p₂ := Fin.lt_def.mpr (by omega)
  have hp02_lt : p₀ < p₂ := hp01_lt.trans hp12_lt
  let col' : Fin N → Option (Fin k) := fun i ↦
    if i = p₀ then none else if i = p₂ then some t else col i
  have hcard : (Finset.univ.filter fun i ↦ (col' i).isSome).card =
      (Finset.univ.filter fun i ↦ (col i).isSome).card := by
    have hsupp : (Finset.univ.filter fun i ↦ (col' i).isSome) =
        insert p₂ ((Finset.univ.filter fun i ↦ (col i).isSome).erase p₀) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_erase, ne_eq]
      dsimp only [col']; by_cases hi0 : i = p₀ <;> by_cases hi2 : i = p₂ <;> simp_all
    have hp0m : p₀ ∈ Finset.univ.filter fun i ↦ (col i).isSome := by simp [hcol0]
    rw [hsupp, Finset.card_insert_of_notMem (by simp [hcol2]), Finset.card_erase_of_mem hp0m]
    have hpos := Finset.card_pos.mpr ⟨p₀, hp0m⟩; omega
  refine ⟨col', fun i j hij r hci hcj ↦ ?_, hcard⟩
  have hne0 : ∀ q : Fin N, col' q = some r → q ≠ p₀ := fun q hcq h ↦ by simp [col', h] at hcq
  by_cases hrt : r = t
  · subst hrt
    have hoth : ∀ q : Fin N, q < p₀ ∨ p₂ < q → g q = f q ∧ col q = col' q := fun q hq ↦
      hq.elim (fun h ↦ ⟨hother q h.ne (h.trans hp01_lt).ne (h.trans hp02_lt).ne,
          by simp [col', h.ne, (h.trans hp02_lt).ne]⟩)
        (fun h ↦ ⟨hother q (hp02_lt.trans h).ne' (hp12_lt.trans h).ne' h.ne',
          by simp [col', (hp02_lt.trans h).ne', h.ne']⟩)
    refine validColoring_color_t_patch hp01 hp12 hab hbc.le hg1 hg2 hne0
      (fun q hq hcq ↦ by
        rw [(hoth q (Or.inl hq)).1, ← hf0]
        exact hcol q p₀ hq r ((hoth q (Or.inl hq)).2 ▸ hcq) hcol0)
      (fun q hq hcq ↦ by
        rw [(hoth q (Or.inr hq)).1, ← hf1]
        exact hcol p₁ q (hp12_lt.trans hq) r hcol1 ((hoth q (Or.inr hq)).2 ▸ hcq))
      (fun a b hab' hside ha hb ↦ by
        rcases hside with h | h
        · have ha' := hoth a (Or.inl (hab'.trans h)); have hb' := hoth b (Or.inl h)
          rw [ha'.1, hb'.1]; exact hcol a b hab' r (ha'.2 ▸ ha) (hb'.2 ▸ hb)
        · have ha' := hoth a (Or.inr h); have hb' := hoth b (Or.inr (h.trans hab'))
          rw [ha'.1, hb'.1]; exact hcol a b hab' r (ha'.2 ▸ ha) (hb'.2 ▸ hb))
      hij hci hcj
  · have hne : ∀ q : Fin N, col' q = some r → q ≠ p₀ ∧ q ≠ p₁ ∧ q ≠ p₂ ∧ col q = some r := by
      intro q hcq; have hq0 := hne0 q hcq
      have hq2 : q ≠ p₂ := fun h ↦ by
        simp only [col', h, hp02_lt.ne', ↓reduceIte, Option.some.injEq] at hcq; exact hrt hcq.symm
      have hcq' : col q = some r := by simpa [col', hq0, hq2] using hcq
      exact ⟨hq0, fun h ↦ by rw [h, hcol1] at hcq'; exact hrt (Option.some.inj hcq').symm,
        hq2, hcq'⟩
    obtain ⟨hi0, hi1, hi2, hci0⟩ := hne i hci; obtain ⟨hj0, hj1, hj2, hcj0⟩ := hne j hcj
    rw [hother i hi0 hi1 hi2, hother j hj0 hj1 hj2]; exact hcol i j hij r hci0 hcj0

private lemma validColoring_acb_some_case [Preorder α] {N k : ℕ} {f g : Fin N → α}
    {p₀ p₁ p₂ : Fin N} {a b c : α} (hp01 : p₀.val + 1 = p₁.val) (hp12 : p₁.val + 1 = p₂.val)
    (hab : a ≤ b) (hbc : b < c) (hf0 : f p₀ = a) (hf1 : f p₁ = c) (hf2 : f p₂ = b)
    (hg0 : g p₀ = c) (hg1 : g p₁ = a) (hg2 : g p₂ = b)
    (hother : ∀ i : Fin N, i ≠ p₀ → i ≠ p₁ → i ≠ p₂ → g i = f i)
    {col : Fin N → Option (Fin k)} (hcol : ValidColoring f col)
    {t s : Fin k} (hcol0 : col p₀ = some t) (hcol1 : col p₁ = some t) (hcol2 : col p₂ = some s) :
    ∃ col' : Fin N → Option (Fin k), ValidColoring g col' ∧
      (Finset.univ.filter fun i ↦ (col' i).isSome).card =
        (Finset.univ.filter fun i ↦ (col i).isSome).card := by
  have hp01_lt : p₀ < p₁ := Fin.lt_def.mpr (by omega)
  have hp12_lt : p₁ < p₂ := Fin.lt_def.mpr (by omega)
  have hp02_lt : p₀ < p₂ := hp01_lt.trans hp12_lt
  have hst : s ≠ t := fun h ↦ hbc.not_ge (hf1 ▸ hf2 ▸ hcol p₁ p₂ hp12_lt t hcol1 (h ▸ hcol2))
  let col' : Fin N → Option (Fin k) := fun i ↦
    if i = p₀ then some s else if i = p₁ then some t else if i = p₂ then some t
    else if p₂ < i then (col i).map (Equiv.swap s t) else col i
  have hsupp : (Finset.univ.filter fun i ↦ (col' i).isSome) =
      Finset.univ.filter fun i ↦ (col i).isSome := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [col']; split_ifs with h0 h1 h2 _ <;> simp [*, Option.isSome_map]
  refine ⟨col', fun i j hij r hci hcj ↦ ?_, congrArg Finset.card hsupp⟩
  have hlt : ∀ q < p₀, col' q = some r → g q = f q ∧ col q = some r := fun q hq hcq ↦
    ⟨hother q hq.ne (hq.trans hp01_lt).ne (hq.trans hp02_lt).ne,
      by simpa [col', hq.ne, (hq.trans hp01_lt).ne, (hq.trans hp02_lt).ne,
        (hq.trans hp02_lt).not_gt] using hcq⟩
  have hgt : ∀ q, p₂ < q → col' q = some r → g q = f q ∧ col q = some (Equiv.swap s t r) := by
    intro q hq hcq
    refine ⟨hother q (hp02_lt.trans hq).ne' (hp12_lt.trans hq).ne' hq.ne', ?_⟩
    simp only [col', (hp02_lt.trans hq).ne', (hp12_lt.trans hq).ne', hq.ne', hq, ↓reduceIte,
      Option.map_eq_some_iff] at hcq
    obtain ⟨r₀, hcr₀, hsw⟩ := hcq; rw [← hsw, Equiv.swap_apply_self, hcr₀]
  have hsame : ∀ a b : Fin N, a < b → (b < p₀ ∨ p₂ < a) →
      col' a = some r → col' b = some r → g a ≤ g b := fun a b hab' hside ha hb ↦ by
    rcases hside with h | h
    · rw [(hlt a (hab'.trans h) ha).1, (hlt b h hb).1]
      exact hcol a b hab' r (hlt a (hab'.trans h) ha).2 (hlt b h hb).2
    · rw [(hgt a h ha).1, (hgt b (h.trans hab') hb).1]
      exact hcol a b hab' _ (hgt a h ha).2 (hgt b (h.trans hab') hb).2
  by_cases hrs : r = s
  · subst hrs
    have hne1 : ∀ q, col' q = some r → q ≠ p₁ := fun q hcq h ↦ by
      simp [col', h, hp01_lt.ne', hst.symm] at hcq
    have hne2 : ∀ q, col' q = some r → q ≠ p₂ := fun q hcq h ↦ by
      simp [col', h, hp02_lt.ne', hp12_lt.ne', hst.symm] at hcq
    have hle_b : ∀ q < p₀, col' q = some r → g q ≤ b := fun q hq hcq ↦ by
      rw [(hlt q hq hcq).1, ← hf2]; exact hcol q p₂ (hq.trans hp02_lt) r (hlt q hq hcq).2 hcol2
    have hge_c : ∀ q, p₂ < q → col' q = some r → c ≤ g q := fun q hq hcq ↦ by
      have hq' := (hgt q hq hcq).2; rw [Equiv.swap_apply_left] at hq'
      rw [(hgt q hq hcq).1, ← hf1]; exact hcol p₁ q (hp12_lt.trans hq) t hcol1 hq'
    rcases pos_cases_three hp01 hp12 j with hj0 | rfl | rfl | rfl | hj2
    · exact hsame i j hij (Or.inl hj0) hci hcj
    · rw [hg0]; exact (hle_b i hij hci).trans hbc.le
    · exact absurd rfl (hne1 j hcj)
    · exact absurd rfl (hne2 j hcj)
    · rcases pos_cases_three hp01 hp12 i with hi0 | rfl | rfl | rfl | hi2
      · exact (hle_b i hi0 hci).trans (hbc.le.trans (hge_c j hj2 hcj))
      · rw [hg0]; exact hge_c j hj2 hcj
      · exact absurd rfl (hne1 i hci)
      · exact absurd rfl (hne2 i hci)
      · exact hsame i j hij (Or.inr hi2) hci hcj
  · by_cases hrt : r = t
    · subst hrt
      refine validColoring_color_t_patch hp01 hp12 hab le_rfl hg1 hg2
        (fun q hcq h ↦ by simp [col', h, hst] at hcq)
        (fun q hq hcq ↦ by
          rw [(hlt q hq hcq).1, ← hf0]; exact hcol q p₀ hq r (hlt q hq hcq).2 hcol0)
        (fun q hq hcq ↦ by
          have hq' := (hgt q hq hcq).2; rw [Equiv.swap_apply_right] at hq'
          rw [(hgt q hq hcq).1, ← hf2]; exact hcol p₂ q hq s hcol2 hq')
        hsame hij hci hcj
    · have hne : ∀ q : Fin N, col' q = some r → g q = f q ∧ col q = some r := fun q hcq ↦ by
        rcases pos_cases_three hp01 hp12 q with hq | rfl | rfl | rfl | hq
        · exact hlt q hq hcq
        · simp [col'] at hcq; exact absurd hcq.symm hrs
        · simp [col', hp01_lt.ne'] at hcq; exact absurd hcq.symm hrt
        · simp [col', hp02_lt.ne'] at hcq; exact absurd hcq.symm hrt
        · have hq' := hgt q hq hcq; rw [Equiv.swap_apply_of_ne_of_ne hrs hrt] at hq'; exact hq'
      rw [(hne i hci).1, (hne j hcj).1]; exact hcol i j hij r (hne i hci).2 (hne j hcj).2

private lemma getElem_append_triple_eq (x y : List α) (u v w : α) :
    (x ++ [u, v, w] ++ y).length = x.length + 3 + y.length ∧
      (∀ h : x.length < (x ++ [u, v, w] ++ y).length, (x ++ [u, v, w] ++ y)[x.length] = u) ∧
      (∀ h : x.length + 1 < (x ++ [u, v, w] ++ y).length,
        (x ++ [u, v, w] ++ y)[x.length + 1] = v) ∧
      (∀ h : x.length + 2 < (x ++ [u, v, w] ++ y).length,
        (x ++ [u, v, w] ++ y)[x.length + 2] = w) ∧
      (∀ i (hi : i < (x ++ [u, v, w] ++ y).length)
        (h0 : i ≠ x.length) (h1 : i ≠ x.length + 1) (h2 : i ≠ x.length + 2),
          (x ++ [u, v, w] ++ y)[i] = if hlt : i < x.length then x[i]
            else y[i - (x.length + 3)]'(by
              simp only [length_append, length_cons, length_nil] at hi; omega)) := by
  refine ⟨by simp only [length_append, length_cons, length_nil],
    fun h ↦ by rw [getElem_append_left (by simp), getElem_append_right le_rfl]; simp,
    fun h ↦ by rw [getElem_append_left (by simp), getElem_append_right (Nat.le_succ _)]; simp,
    fun h ↦ by rw [getElem_append_left (by simp), getElem_append_right (by omega)]; simp,
    fun i hi h0 h1 h2 ↦ ?_⟩
  by_cases hlt : i < x.length
  · simp [hlt, getElem_append_left]
  · simp only [hlt, ↓reduceDIte]; rw [getElem_append_right (by simp; omega)]; simp

private lemma greeneInc_le_of_cast_transfer [LE α] {u v : List α} {N k : ℕ}
    (hu : u.length = N) (hv : v.length = N)
    (h : ∀ c : Fin N → Option (Fin k), ValidColoring (fun i ↦ u[i.val]'(hu ▸ i.isLt)) c →
      ∃ c' : Fin N → Option (Fin k), ValidColoring (fun i ↦ v[i.val]'(hv ▸ i.isLt)) c' ∧
        (Finset.univ.filter fun i ↦ (c' i).isSome).card =
          (Finset.univ.filter fun i ↦ (c i).isSome).card) :
    greeneInc u k ≤ greeneInc v k := by
  have hcast : ∀ {M₁ M₂ : ℕ} (hm : M₁ = M₂) (c : Fin M₂ → Option (Fin k)),
      (Finset.univ.filter fun i : Fin M₁ ↦ (c (i.cast hm)).isSome).card =
        (Finset.univ.filter fun i : Fin M₂ ↦ (c i).isSome).card := fun hm c ↦
    Finset.card_nbij (fun i ↦ i.cast hm) (fun _ hi ↦ by simpa using hi)
      (fun _ _ _ _ heq ↦ Fin.cast_injective _ heq)
      (fun i hi ↦ ⟨i.cast hm.symm, by simpa using hi, by ext; rfl⟩)
  refine greeneInc_le_iff.mpr fun S hS ↦ ?_
  obtain ⟨col, hcol, hsupp⟩ := exists_validColoring_of_isKIncreasingSubword hS
  obtain ⟨c', hc', hcard⟩ := h (fun i ↦ col (i.cast hu.symm))
    fun i j hij t hci hcj ↦ hcol (i.cast hu.symm) (j.cast hu.symm) hij t hci hcj
  rw [← hsupp, ← hcast hu.symm col, ← hcard, ← hcast hv c']
  exact card_le_greeneInc (isKIncreasingSubword_of_validColoring
    (c := fun i ↦ c' (i.cast hv)) fun i j hij t hci hcj ↦
      hc' (i.cast hv) (j.cast hv) hij t hci hcj)

/-- **First Knuth invariance**: replacing `a c b` by `c a b` with `a ≤ b < c` anywhere in a word
preserves `Plactic.greeneInc`. -/
theorem greeneInc_knuth_acb [Preorder α] {a b c : α} (hab : a ≤ b) (hbc : b < c)
    (x y : List α) (k : ℕ) :
    greeneInc (x ++ [a, c, b] ++ y) k = greeneInc (x ++ [c, a, b] ++ y) k := by
  let u := x ++ [a, c, b] ++ y; let v := x ++ [c, a, b] ++ y
  obtain ⟨hu, hu0, hu1, hu2, huo⟩ := getElem_append_triple_eq x y a c b
  obtain ⟨hv, hv0, hv1, hv2, hvo⟩ := getElem_append_triple_eq x y c a b
  let N := x.length + 3 + y.length
  let p₀ : Fin N := ⟨x.length, by omega⟩; let p₁ : Fin N := ⟨x.length + 1, by omega⟩
  let p₂ : Fin N := ⟨x.length + 2, by omega⟩
  let f : Fin N → α := fun i ↦ u[i.val]'(hu ▸ i.isLt); let g : Fin N → α :=
    fun i ↦ v[i.val]'(hv ▸ i.isLt)
  have ⟨hf0, hf1, hf2⟩ : f p₀ = a ∧ f p₁ = c ∧ f p₂ = b :=
    ⟨hu0 (hu ▸ p₀.isLt), hu1 (hu ▸ p₁.isLt), hu2 (hu ▸ p₂.isLt)⟩
  have ⟨hg0, hg1, hg2⟩ : g p₀ = c ∧ g p₁ = a ∧ g p₂ = b :=
    ⟨hv0 (hv ▸ p₀.isLt), hv1 (hv ▸ p₁.isLt), hv2 (hv ▸ p₂.isLt)⟩
  have hother : ∀ i : Fin N, i ≠ p₀ → i ≠ p₁ → i ≠ p₂ → g i = f i := fun i h0 h1 h2 ↦ by
    have hn0 : i.val ≠ x.length := fun h ↦ h0 (Fin.ext h)
    have hn1 : i.val ≠ x.length + 1 := fun h ↦ h1 (Fin.ext h)
    have hn2 : i.val ≠ x.length + 2 := fun h ↦ h2 (Fin.ext h)
    dsimp only [f, g]; rw [hvo i.val (hv ▸ i.isLt) hn0 hn1 hn2, huo i.val (hu ▸ i.isLt) hn0 hn1 hn2]
  have hswap_fg : ∀ i : Fin N, g i = f (Equiv.swap p₀ p₁ i) := fun i ↦ by
    simp only [Equiv.swap_apply_def]; split_ifs with h0 h1
    · rw [h0, hg0, hf1]
    · rw [h1, hg1, hf0]
    · exact if h2 : i = p₂ then by rw [h2, hg2, hf2] else hother i h0 h1 h2
  refine le_antisymm (greeneInc_le_of_cast_transfer hu hv fun col hcol ↦ ?_)
    (greeneInc_le_of_cast_transfer hv hu fun col hcol ↦ ?_)
  · by_cases hshare : ∀ t : Fin k, ¬ (col p₀ = some t ∧ col p₁ = some t)
    · exact ⟨_, validColoring_swap_adj (by rfl) hswap_fg hcol hshare⟩
    push Not at hshare; obtain ⟨t, h0, h1⟩ := hshare
    cases h2 : col p₂ with
    | none => exact validColoring_acb_none_case (by rfl) (by rfl) hab hbc hf0 hf1 hg1 hg2
                hother hcol h0 h1 h2
    | some s => exact validColoring_acb_some_case (by rfl) (by rfl) hab hbc hf0 hf1 hf2 hg0 hg1
                  hg2 hother hcol h0 h1 h2
  · have hswap_gf : ∀ i : Fin N, f i = g (Equiv.swap p₀ p₁ i) := fun i ↦ by
      rw [hswap_fg (Equiv.swap p₀ p₁ i), Equiv.swap_apply_self]
    have hlt_g : g p₁ < g p₀ := by rw [hg1, hg0]; exact hab.trans_lt hbc
    exact ⟨_, validColoring_swap_adj (by rfl) hswap_gf hcol fun t ⟨h0, h1⟩ ↦
      (not_le_of_gt hlt_g) (hcol p₀ p₁ (Fin.lt_def.mpr (Nat.lt_succ_self x.length)) t h0 h1)⟩

/-- **Second Knuth invariance**: replacing `b a c` by `b c a` with `a < b ≤ c` anywhere in a word
preserves `Plactic.greeneInc`. -/
theorem greeneInc_knuth_bac [Preorder α] {a b c : α} (hab : a < b) (hbc : b ≤ c)
    (x y : List α) (k : ℕ) :
    greeneInc (x ++ [b, a, c] ++ y) k = greeneInc (x ++ [b, c, a] ++ y) k := by
  let d : α → OrderDual α := OrderDual.toDual
  have hd := greeneInc_knuth_acb (α := OrderDual α) (OrderDual.toDual_le_toDual.mpr hbc)
    (OrderDual.toDual_lt_toDual.mpr hab) (y.reverse.map d) (x.reverse.map d) k
  rwa [show y.reverse.map d ++ [d c, d a, d b] ++ x.reverse.map d =
        ((x ++ [b, a, c] ++ y).map d).reverse by simp [List.append_assoc],
    show y.reverse.map d ++ [d a, d c, d b] ++ x.reverse.map d =
        ((x ++ [b, c, a] ++ y).map d).reverse by simp [List.append_assoc],
    greeneInc_reverse_map_of_le_iff (fun _ _ _ _ ↦ Iff.rfl),
    greeneInc_reverse_map_of_le_iff (fun _ _ _ _ ↦ Iff.rfl)] at hd

end KnuthInvariance

/-! ### 4. Tableau Reading-Word Reduction and Evaluation -/

section TableauReduction

private def flattenPos {α : Type*} : List (List α) → ℕ → ℕ × ℕ
  | [], _ => (0, 0)
  | row :: rows, p =>
    if p < row.length then (0, p) else let rc := flattenPos rows (p - row.length); (rc.1 + 1, rc.2)

private lemma flattenPos_spec {α : Type*} {L : List (List α)} {p : ℕ} (hp : p < L.flatten.length) :
    ∃ hr : (flattenPos L p).1 < L.length, ∃ hc : (flattenPos L p).2 < L[(flattenPos L p).1].length,
      L.flatten[p] = L[(flattenPos L p).1][(flattenPos L p).2] := by
  induction L generalizing p with
  | nil => simp at hp
  | cons row rows ih =>
    by_cases h : p < row.length
    · exact ⟨by simp [flattenPos, h], by simp [flattenPos, h],
        by simp [flattenPos, h, getElem_append_left]⟩
    · obtain ⟨hr, hc, heq⟩ :=
        ih (p := p - row.length) (by simp only [flatten_cons, length_append] at hp; omega)
      exact ⟨by simpa [flattenPos, h] using Nat.succ_lt_succ hr, by simpa [flattenPos, h] using hc,
        by simpa [flattenPos, h, getElem_append_right (not_lt.mp h)] using heq⟩

private lemma flattenPos_rev_spec {α : Type*} {T : List (List α)} {p : ℕ}
    (hp : p < T.reverse.flatten.length) :
    (flattenPos T.reverse p).1 < T.length ∧
      ∃ hi : T.length - 1 - (flattenPos T.reverse p).1 < T.length,
        ∃ hc : (flattenPos T.reverse p).2 < T[T.length - 1 - (flattenPos T.reverse p).1].length,
          T.reverse.flatten[p] =
            T[T.length - 1 - (flattenPos T.reverse p).1][(flattenPos T.reverse p).2] := by
  obtain ⟨hr, hc, heq⟩ := flattenPos_spec hp
  have hrt : (flattenPos T.reverse p).1 < T.length := by simpa using hr
  exact ⟨hrt, by omega, by simpa [getElem_reverse] using hc, by simpa [getElem_reverse] using heq⟩

private lemma flattenPos_lt_of_lt {α : Type*} {L : List (List α)} {p₁ p₂ : ℕ}
    (hp₁ : p₁ < L.flatten.length) (hp₂ : p₂ < L.flatten.length) (hlt : p₁ < p₂) :
    (flattenPos L p₁).1 < (flattenPos L p₂).1 ∨
      ((flattenPos L p₁).1 = (flattenPos L p₂).1 ∧ (flattenPos L p₁).2 < (flattenPos L p₂).2) := by
  induction L generalizing p₁ p₂ with
  | nil => simp at hp₁
  | cons row rows ih =>
    by_cases h1 : p₁ < row.length
    · by_cases h2 : p₂ < row.length
      · exact Or.inr ⟨by simp [flattenPos, h1, h2], by simp [flattenPos, h1, h2, hlt]⟩
      · exact Or.inl (by simp [flattenPos, h1, h2])
    · have h2 : ¬ p₂ < row.length := by omega
      simp only [flattenPos, h1, h2, ↓reduceIte]
      rcases ih (p₁ := p₁ - row.length) (p₂ := p₂ - row.length)
          (by simp only [flatten_cons, length_append] at hp₁; omega)
          (by simp only [flatten_cons, length_append] at hp₂; omega) (by omega) with h | ⟨he, h⟩
      · exact Or.inl (Nat.succ_lt_succ h)
      · exact Or.inr ⟨congrArg Nat.succ he, h⟩

private lemma finset_eq_range_card_of_downward {A : Finset ℕ}
    (hdown : ∀ m ∈ A, ∀ a < m, a ∈ A) : A = Finset.range A.card := by
  refine Finset.eq_of_subset_of_card_le (fun m hm ↦ Finset.mem_range.mpr ?_) (by simp)
  have hle := Finset.card_le_card fun a ha ↦
    (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))).elim (hdown m hm a) (· ▸ hm)
  rw [Finset.card_range] at hle; omega

variable {α : Type*} [LinearOrder α]

private lemma greeneInc_slide_right_of_sortedLE {y₀ x : α} {l p : List α} (s : List α)
    (hs : (y₀ :: l).SortedLE) (hxy : x < y₀) (k : ℕ) :
    greeneInc (p ++ (y₀ :: l) ++ [x] ++ s) k = greeneInc (p ++ [y₀, x] ++ l ++ s) k := by
  induction l using List.reverseRecOn generalizing s with
  | nil => simp [List.append_assoc]
  | append_singleton l z ih =>
    have hp := List.sortedLE_append.mp (by rwa [← List.cons_append] at hs)
    have hlast := hp.2.2 _ (List.getLast_mem (List.cons_ne_nil y₀ l)) _ List.mem_cons_self
    have hy0_le : y₀ ≤ (y₀ :: l).getLast (List.cons_ne_nil y₀ l) :=
      (List.mem_cons.mp (List.getLast_mem (List.cons_ne_nil y₀ l))).elim
        (fun h ↦ h.symm.le) ((List.sortedLE_cons.mp hp.1).1 _)
    have hdrop := List.dropLast_concat_getLast (List.cons_ne_nil y₀ l)
    rw [show p ++ (y₀ :: (l ++ [z])) ++ [x] ++ s = (p ++ (y₀ :: l).dropLast) ++
          [(y₀ :: l).getLast (List.cons_ne_nil y₀ l), z, x] ++ s by
        rw [← List.cons_append]; nth_rw 1 [← hdrop]; simp [List.append_assoc],
      ← greeneInc_knuth_bac (hxy.trans_le hy0_le) hlast (p ++ (y₀ :: l).dropLast) s k,
      show (p ++ (y₀ :: l).dropLast) ++ [(y₀ :: l).getLast (List.cons_ne_nil y₀ l), x, z] ++ s =
          p ++ (y₀ :: l) ++ [x] ++ ([z] ++ s) by
        conv_rhs => rw [← hdrop]
        simp [List.append_assoc],
      ih ([z] ++ s) hp.1]
    simp [List.append_assoc]

private lemma greeneInc_slide_left_of_sortedLE {before p : List α} (s : List α) (x : α) {y : α}
    (hb : before.SortedLE) (hle : ∀ z ∈ before, z ≤ x) (hxy : x < y) (k : ℕ) :
    greeneInc (p ++ before ++ [y, x] ++ s) k = greeneInc (p ++ [y] ++ before ++ [x] ++ s) k := by
  induction before using List.reverseRecOn generalizing x s with
  | nil => simp [List.append_assoc]
  | append_singleton before u ih =>
    have hba := List.sortedLE_append.mp hb
    have hux : u ≤ x := hle u (by simp)
    rw [show p ++ (before ++ [u]) ++ [y, x] ++ s = (p ++ before) ++ [u, y, x] ++ s by
        simp [List.append_assoc],
      greeneInc_knuth_acb hux hxy (p ++ before) s k,
      show (p ++ before) ++ [y, u, x] ++ s = p ++ before ++ [y, u] ++ ([x] ++ s) by
        simp [List.append_assoc],
      ih ([x] ++ s) u hba.1 (fun z hz ↦ hba.2.2 z hz u List.mem_cons_self) (hux.trans_lt hxy)]
    simp [List.append_assoc]

/-- Bumping a letter `x` into a weakly increasing row inside any surrounding context preserves
`Plactic.greeneInc`. -/
theorem greeneInc_rowBump {row : List α} (hrow : row.SortedLE) (p s : List α) (x : α) (k : ℕ) :
    greeneInc (p ++ row ++ [x] ++ s) k =
      greeneInc (p ++ (rowBump x row).2.toList ++ (rowBump x row).1 ++ s) k := by
  cases hb : (rowBump x row).2 with
  | none =>
    rw [rowBump_of_forall_le x row ((rowBump_snd_eq_none_iff x row).mp hb)]
    simp [List.append_assoc]
  | some y =>
    obtain ⟨before, after, hrow_eq, hres_eq, hle, hxy⟩ :=
      (rowBump_eq_some_iff x y row (rowBump x row).1).mp (Prod.ext rfl hb)
    have hba := List.sortedLE_append.mp (hrow_eq ▸ hrow)
    rw [show p ++ row ++ [x] ++ s = (p ++ before) ++ (y :: after) ++ [x] ++ s by
        rw [hrow_eq]; simp [List.append_assoc],
      greeneInc_slide_right_of_sortedLE s hba.2.1 hxy k,
      show (p ++ before) ++ [y, x] ++ after ++ s = p ++ before ++ [y, x] ++ (after ++ s) by
        simp [List.append_assoc],
      greeneInc_slide_left_of_sortedLE (after ++ s) x hba.1 hle hxy k, hres_eq]
    simp [List.append_assoc]

private lemma greeneInc_append_rowInsert {T : List (List α)} (hT : ∀ row ∈ T, row.SortedLE)
    (x : α) (s : List α) (k : ℕ) :
    greeneInc (T.reverse.flatten ++ [x] ++ s) k =
      greeneInc ((rowInsert x T).reverse.flatten ++ s) k := by
  induction T generalizing x s with
  | nil => simp [rowInsert_nil]
  | cons row rows ih =>
    rw [show (row :: rows).reverse.flatten ++ [x] ++ s = rows.reverse.flatten ++ row ++ [x] ++ s by
        simp [List.reverse_cons, List.flatten_append, List.append_assoc],
      greeneInc_rowBump (hT row mem_cons_self) rows.reverse.flatten s x k]
    cases hb : (rowBump x row).2 with
    | none =>
      rw [rowInsert_cons_of_eq_none rows hb]
      simp [List.reverse_cons, List.flatten_append, List.append_assoc]
    | some y =>
      rw [rowInsert_cons_of_eq_some rows hb,
        show rows.reverse.flatten ++ (some y).toList ++ (rowBump x row).1 ++ s =
          rows.reverse.flatten ++ [y] ++ ((rowBump x row).1 ++ s) by simp [List.append_assoc],
        show ((rowBump x row).1 :: rowInsert y rows).reverse.flatten ++ s =
          (rowInsert y rows).reverse.flatten ++ ((rowBump x row).1 ++ s) by
            simp [List.reverse_cons, List.flatten_append, List.append_assoc]]
      exact ih (fun r hr ↦ hT r (mem_cons_of_mem _ hr)) y ((rowBump x row).1 ++ s)

/-- Appending `x` to the reading word of `T` preserves `greeneInc` under `rowInsert x T`. -/
theorem greeneInc_rowInsert {T : List (List α)} (hT : T.IsTableauRows) (x : α) (k : ℕ) :
    greeneInc (T.reverse.flatten ++ [x]) k = greeneInc ((rowInsert x T).reverse.flatten) k := by
  simpa using greeneInc_append_rowInsert hT.sortedLE x [] k

private lemma greeneInc_append_eq_robinsonSchensted (w s : List α) (k : ℕ) :
    greeneInc (w ++ s) k = greeneInc ((robinsonSchensted w).1.reverse.flatten ++ s) k := by
  induction w using List.reverseRecOn generalizing s with
  | nil => simp [robinsonSchensted_nil]
  | append_singleton w x ih =>
    rw [List.append_assoc, ih ([x] ++ s), ← List.append_assoc,
      greeneInc_append_rowInsert (isTableauRows_robinsonSchensted_fst w).sortedLE x s k,
      robinsonSchensted_append_singleton]

/-- `greeneInc w k` equals `greeneInc` of the reading word of `(robinsonSchensted w).1`. -/
theorem greeneInc_eq_greeneInc_robinsonSchensted (w : List α) (k : ℕ) :
    greeneInc w k = greeneInc ((robinsonSchensted w).1.reverse.flatten) k := by
  simpa using greeneInc_append_eq_robinsonSchensted w [] k

/-! #### Lower and upper bounds on the reading word of a tableau -/

private lemma sum_rowLen_le_validColoring {T : List (List α)} (hT : T.IsTableauRows) (k : ℕ) :
    ∃ c : Fin T.reverse.flatten.length → Option (Fin k),
      ValidColoring (fun i ↦ T.reverse.flatten[i.val]) c ∧
        (∑ i ∈ Finset.range k, (T.getD i []).length) ≤
          (Finset.univ.filter fun i ↦ (c i).isSome).card := by
  induction T generalizing k with
  | nil => exact ⟨fun _ ↦ none, fun _ _ _ _ h ↦ by simp at h, by simp⟩
  | cons row rows ih =>
    cases k with
    | zero => exact ⟨fun _ ↦ none, fun _ _ _ _ h ↦ by simp at h, by simp⟩
    | succ k =>
      obtain ⟨-, hrow, -, hrows⟩ := isTableauRows_cons.mp hT
      obtain ⟨c₀, hc₀, hcard₀⟩ := ih hrows k
      let m := rows.reverse.flatten.length
      have hw : (row :: rows).reverse.flatten = rows.reverse.flatten ++ row := by simp
      have hlen : (row :: rows).reverse.flatten.length = m + row.length := by rw [hw, length_append]
      let c : Fin (row :: rows).reverse.flatten.length → Option (Fin (k + 1)) := fun j ↦
        if h : j.val < m then (c₀ ⟨j.val, h⟩).map Fin.castSucc else some (Fin.last k)
      refine ⟨c, fun i j hij r hci hcj ↦ ?_, ?_⟩
      · dsimp only; by_cases h1 : i.val < m <;> by_cases h2 : j.val < m
        · simp only [c, h1, h2, ↓reduceDIte, Option.map_eq_some_iff] at hci hcj
          obtain ⟨r₁, hr₁, rfl⟩ := hci; obtain ⟨r₂, hr₂, heqr⟩ := hcj
          rw [List.getElem_of_eq hw, List.getElem_of_eq hw,
            getElem_append_left h1, getElem_append_left h2]
          exact hc₀ ⟨i.val, h1⟩ ⟨j.val, h2⟩ hij r₁ hr₁ ((Fin.castSucc_injective k heqr) ▸ hr₂)
        · simp only [c, h1, h2, ↓reduceDIte, Option.map_eq_some_iff, Option.some.injEq] at hci hcj
          obtain ⟨r₁, -, rfl⟩ := hci; exact absurd hcj.symm (Fin.castSucc_lt_last _).ne
        · exfalso; rw [Fin.lt_def] at hij; omega
        · have hi0 : i.val < m + row.length := hlen ▸ i.isLt
          have hj0 : j.val < m + row.length := hlen ▸ j.isLt
          rw [List.getElem_of_eq hw, List.getElem_of_eq hw,
            getElem_append_right (not_lt.mp h1), getElem_append_right (not_lt.mp h2)]
          exact (List.pairwise_iff_getElem.mp (List.sortedLE_iff_pairwise.mp hrow))
            _ _ (by omega) (by omega) (by rw [Fin.lt_def] at hij; omega)
      · have hsplit : (Finset.univ.filter fun j ↦ (c j).isSome).card =
            (Finset.univ.filter fun j : Fin m ↦ (c₀ j).isSome).card + row.length := by
          rw [Finset.card_filter, Fintype.sum_equiv (finCongr hlen) _
            (fun j : Fin (m + row.length) ↦ if (c (j.cast hlen.symm)).isSome then 1 else 0)
            (fun _ ↦ by simp), Fin.sum_univ_add]
          congr 1
          · rw [Finset.card_filter]; exact Finset.sum_congr rfl fun j _ ↦ by simp [c, j.isLt]
          · simp [c]
        rw [Finset.sum_range_succ']; simp only [getD_cons_zero, getD_cons_succ]
        exact (Nat.add_le_add_right hcard₀ row.length).trans_eq hsplit.symm

private lemma colCount_double_sum {T : List (List α)} (hT : T.IsTableauRows) (k : ℕ) :
    (∑ j ∈ Finset.range (T.headD []).length,
        min k ((Finset.range T.length).filter fun i ↦ j < (T.getD i []).length).card) =
      ∑ i ∈ Finset.range k, (T.getD i []).length := by
  have hanti : Antitone fun i ↦ (T.getD i []).length :=
    antitone_nat_of_succ_le hT.length_getD_succ_le
  have hcol_eq : ∀ j : ℕ,
      min k ((Finset.range T.length).filter fun i ↦ j < (T.getD i []).length).card =
        ∑ i ∈ Finset.range k, if j < (T.getD i []).length then 1 else 0 := fun j ↦ by
    let A := (Finset.range T.length).filter fun i ↦ j < (T.getD i []).length
    have hA : A = Finset.range A.card := finset_eq_range_card_of_downward fun m hm a ham ↦ by
      have hm' := Finset.mem_filter.mp hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ham.trans (Finset.mem_range.mp hm'.1)),
        hm'.2.trans_le (hanti ham.le)⟩
    have hiff : ∀ i : ℕ, i < A.card ↔ j < (T.getD i []).length := fun i ↦ by
      rw [← Finset.mem_range, ← hA]; simp only [A, Finset.mem_filter, Finset.mem_range]
      exact ⟨(·.2), fun h ↦ ⟨by
        by_contra hle; rw [List.getD_eq_default T [] (Nat.not_lt.mp hle)] at h; simp at h, h⟩⟩
    rw [← Finset.card_range (min k A.card), show Finset.range (min k A.card) =
        (Finset.range k).filter fun i ↦ j < (T.getD i []).length from by
      ext i; simp only [Finset.mem_range, Finset.mem_filter, lt_min_iff, hiff], Finset.card_filter]
  simp_rw [hcol_eq]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hle : (T.getD i []).length ≤ (T.headD []).length := by
    have hhead : T[0]?.getD [] = T.headD [] := by cases T <;> rfl
    simpa [List.getD_eq_getElem?_getD, hhead] using hanti (Nat.zero_le i)
  rw [← Finset.card_filter,
    show (Finset.range (T.headD []).length).filter (fun j ↦ j < (T.getD i []).length) =
      Finset.range (T.getD i []).length from by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨(·.2), fun h ↦ ⟨h.trans_le hle, h⟩⟩, Finset.card_range]

private lemma greeneInc_tableauReadingWord_le {T : List (List α)} (hT : T.IsTableauRows) (k : ℕ) :
    greeneInc (T.reverse.flatten) k ≤ ∑ i ∈ Finset.range k, (T.getD i []).length := by
  refine greeneInc_le_iff.mpr fun S hS ↦ ?_
  obtain ⟨c, hc⟩ := (isKIncreasingSubword_iff T.reverse.flatten k S).mp hS
  have hanti : Antitone fun i ↦ (T.getD i []).length :=
    antitone_nat_of_succ_le hT.length_getD_succ_le
  have hhead : T.getD 0 [] = T.headD [] := by cases T <;> rfl
  have hcol_lt : ∀ p : Fin T.reverse.flatten.length,
      (flattenPos T.reverse p.val).2 < (T.headD []).length := fun p ↦ by
    obtain ⟨_, hi, hcol, -⟩ := flattenPos_rev_spec p.isLt
    have hle := hanti (Nat.zero_le (T.length - 1 - (flattenPos T.reverse p.val).1))
    dsimp only at hle; rw [List.getD_eq_getElem _ _ hi, hhead] at hle; exact hcol.trans_le hle
  have hdec : ∀ p₁ p₂ : Fin T.reverse.flatten.length, p₁ < p₂ →
      (flattenPos T.reverse p₁.val).2 = (flattenPos T.reverse p₂.val).2 →
        T.reverse.flatten[p₂.val] < T.reverse.flatten[p₁.val] := fun p₁ p₂ hp hceq ↦ by
    obtain ⟨hr₁, hi₁, hc₁, heq₁⟩ := flattenPos_rev_spec p₁.isLt
    obtain ⟨hr₂, hi₂, hc₂, heq₂⟩ := flattenPos_rev_spec p₂.isLt
    have hr12 := (flattenPos_lt_of_lt p₁.isLt p₂.isLt hp).resolve_right (fun ⟨_,
      hclt⟩ ↦ hclt.ne hceq)
    have habove := (List.pairwise_iff_getElem.mp hT.isChain.pairwise) _ _ hi₂ hi₁ (by omega)
    rw [heq₁, heq₂]; simpa only [hceq] using habove.getElem_lt _ (hceq ▸ hc₂) hc₁
  have hfiber_le : ∀ j : ℕ,
      (S.filter fun p ↦ (flattenPos T.reverse p.val).2 = j).card ≤
        min k ((Finset.range T.length).filter fun i ↦ j < (T.getD i []).length).card := fun j ↦ by
    let Sj := S.filter fun p ↦ (flattenPos T.reverse p.val).2 = j
    have hneq : ∀ a b : ↥Sj, a.val < b.val →
        c ⟨a.val, (Finset.mem_filter.mp a.property).1⟩ ≠
          c ⟨b.val, (Finset.mem_filter.mp b.property).1⟩ :=
      fun a b hab hce ↦ (hdec a.val b.val hab ((Finset.mem_filter.mp a.property).2.trans
        (Finset.mem_filter.mp b.property).2.symm)).not_ge (hc ⟨_,
          (Finset.mem_filter.mp a.property).1⟩
          ⟨_, (Finset.mem_filter.mp b.property).1⟩ hab hce)
    refine le_min ?_ (Finset.card_le_card_of_injOn
      (fun p ↦ T.length - 1 - (flattenPos T.reverse p.val).1) (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_))
    · rw [← Fintype.card_coe Sj]
      simpa using Fintype.card_le_of_injective
        (fun p : ↥Sj ↦ c ⟨p.val, (Finset.mem_filter.mp p.property).1⟩) fun p₁ p₂ heqc ↦ by
          by_contra hne; rcases lt_or_gt_of_ne (fun h ↦ hne (Subtype.ext h)) with hlt | hlt
          · exact hneq p₁ p₂ hlt heqc
          · exact hneq p₂ p₁ hlt heqc.symm
    · obtain ⟨_, hi, hcol, -⟩ := flattenPos_rev_spec p.isLt
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩)
      rwa [List.getD_eq_getElem _ _ hi, ← (Finset.mem_filter.mp hp).2]
    · obtain ⟨hr₁, -⟩ := flattenPos_rev_spec p₁.isLt; obtain ⟨hr₂, -⟩ := flattenPos_rev_spec p₂.isLt
      have hpos_eq : flattenPos T.reverse p₁.val = flattenPos T.reverse p₂.val :=
        Prod.ext (by dsimp only at heq; omega)
          ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
      · rcases flattenPos_lt_of_lt p₁.isLt p₂.isLt hlt with h | ⟨-, h⟩ <;> simp [hpos_eq] at h
      · rcases flattenPos_lt_of_lt p₂.isLt p₁.isLt hlt with h | ⟨-, h⟩ <;> simp [hpos_eq] at h
  calc S.card
    _ = ∑ j ∈ Finset.range (T.headD []).length,
        (S.filter fun p ↦ (flattenPos T.reverse p.val).2 = j).card :=
      Finset.card_eq_sum_card_fiberwise fun p _ ↦ Finset.mem_range.mpr (hcol_lt p)
    _ ≤ ∑ j ∈ Finset.range (T.headD []).length,
        min k ((Finset.range T.length).filter fun i ↦ j < (T.getD i []).length).card :=
      Finset.sum_le_sum fun j _ ↦ hfiber_le j
    _ = ∑ i ∈ Finset.range k, (T.getD i []).length := colCount_double_sum hT k

/-- **Greene's invariant on the row reading word of a tableau**: `greeneInc (T.reverse.flatten) k`
equals the sum of the lengths of the first `k` rows of `T`. -/
theorem greeneInc_tableauReadingWord {T : List (List α)} (hT : T.IsTableauRows) (k : ℕ) :
    greeneInc (T.reverse.flatten) k = ∑ i ∈ Finset.range k, (T.getD i []).length := by
  refine le_antisymm (greeneInc_tableauReadingWord_le hT k) ?_
  obtain ⟨c, hc, hcard⟩ := sum_rowLen_le_validColoring hT k
  exact hcard.trans (card_le_greeneInc (isKIncreasingSubword_of_validColoring hc))

end TableauReduction

/-! ### 5. Greene's Theorem and Shape Preservation Corollaries -/

section GreeneTheorem

private lemma length_le_of_nil_notMem_of_length_getD {γ δ : Type*}
    {A : List (List γ)} {B : List (List δ)}
    (hB : [] ∉ B) (heq : ∀ i : ℕ, (A.getD i []).length = (B.getD i []).length) :
    B.length ≤ A.length := by
  by_contra hlt; have hlt' := Nat.lt_of_not_ge hlt
  have h0 := heq A.length
  rw [List.getD_eq_default A [] le_rfl, List.getD_eq_getElem B [] hlt'] at h0
  exact (fun h : B[A.length] = [] ↦ hB (h ▸ List.getElem_mem hlt'))
    (List.length_eq_zero_iff.mp h0.symm)

variable {α : Type*} [LinearOrder α]

/-- **Greene's Theorem (1974)**: `greeneInc w k` equals the sum of the lengths of the first `k`
rows of `(robinsonSchensted w).1`. -/
theorem greeneInc_eq_sum_rowLen (w : List α) (k : ℕ) :
    greeneInc w k = ∑ i ∈ Finset.range k, ((robinsonSchensted w).1.getD i []).length := by
  rw [greeneInc_eq_greeneInc_robinsonSchensted,
    greeneInc_tableauReadingWord (isTableauRows_robinsonSchensted_fst w)]

/-- **Schensted's theorem** (`k = 1`): `greeneInc w 1` equals the length of the first row of
`(robinsonSchensted w).1`. -/
theorem greeneInc_one (w : List α) : greeneInc w 1 = ((robinsonSchensted w).1.headD []).length := by
  have hhead : (robinsonSchensted w).1.getD 0 [] = (robinsonSchensted w).1.headD [] := by
    cases (robinsonSchensted w).1 <;> rfl
  rw [greeneInc_eq_sum_rowLen, Finset.sum_range_one, hhead]

/-- Simultaneously reversing `w` and applying a strictly antitone map preserves each row length of
the insertion tableau. -/
theorem length_getD_robinsonSchensted_reverse_map {β : Type*} [LinearOrder β]
    {w : List α} {f : α → β} (hf : ∀ a ∈ w, ∀ b ∈ w, a < b → f b < f a) (i : ℕ) :
    ((robinsonSchensted (w.map f).reverse).1.getD i []).length =
      ((robinsonSchensted w).1.getD i []).length := by
  have h1 := greeneInc_eq_sum_rowLen (w.map f).reverse (i + 1)
  have h0 := greeneInc_eq_sum_rowLen (w.map f).reverse i
  have g1 := greeneInc_eq_sum_rowLen w (i + 1); have g0 := greeneInc_eq_sum_rowLen w i
  rw [greeneInc_reverse_map_of_strictAntiOn hf] at h1 h0
  rw [Finset.sum_range_succ] at h1 g1; omega

/-- Simultaneously reversing `w` and applying a strictly antitone map preserves the full shape
(row-length list) of the insertion tableau. -/
theorem map_length_robinsonSchensted_reverse_map {β : Type*} [LinearOrder β]
    {w : List α} {f : α → β} (hf : ∀ a ∈ w, ∀ b ∈ w, a < b → f b < f a) :
    (robinsonSchensted (w.map f).reverse).1.map List.length =
      (robinsonSchensted w).1.map List.length := by
  have hlen := length_getD_robinsonSchensted_reverse_map hf
  have hle1 := length_le_of_nil_notMem_of_length_getD
    (isTableauRows_robinsonSchensted_fst _).nil_notMem fun i ↦ (hlen i).symm
  have hle2 := length_le_of_nil_notMem_of_length_getD
    (isTableauRows_robinsonSchensted_fst _).nil_notMem hlen
  refine List.ext_getElem (by simp [le_antisymm hle1 hle2]) fun i hi1 hi2 ↦ ?_
  simpa only [List.getElem_map, List.getD_eq_getElem _ [] (by simpa using hi1),
    List.getD_eq_getElem _ [] (by simpa using hi2)] using hlen i

end GreeneTheorem

/-! ### 6. Concrete Witnesses -/

section Witnesses

/-- Concrete Robinson--Schensted insertion tableau of `[3, 1, 2, 1, 4]` over `ℕ`,
equal to `[[1, 1, 4], [2], [3]]` (shape `[3, 1, 1]`). -/
theorem robinsonSchensted_fst_three_one_two_one_four :
    (robinsonSchensted ([3, 1, 2, 1, 4] : List ℕ)).1 = [[1, 1, 4], [2], [3]] := by
  have hstep : ∀ (w : List ℕ) (x : ℕ),
      (robinsonSchensted (w ++ [x])).1 = rowInsert x (robinsonSchensted w).1 := fun w x ↦
    congrArg Prod.fst (robinsonSchensted_append_singleton w x)
  have h1 : (robinsonSchensted ([3] : List ℕ)).1 = [[3]] := by
    have h := hstep [] 3; simpa [robinsonSchensted_nil, rowInsert_nil] using h
  have h2 : (robinsonSchensted ([3, 1] : List ℕ)).1 = [[1], [3]] := by
    rw [show ([3, 1] : List ℕ) = [3] ++ [1] from rfl, hstep, h1,
      rowInsert_cons_of_eq_some [] (by rw [rowBump_cons_of_lt [] (by decide)]),
      rowBump_cons_of_lt [] (by decide), rowInsert_nil]
  have h3 : (robinsonSchensted ([3, 1, 2] : List ℕ)).1 = [[1, 2], [3]] := by
    rw [show ([3, 1, 2] : List ℕ) = [3, 1] ++ [2] from rfl, hstep, h2,
      rowInsert_cons_of_eq_none [[3]] (by rw [rowBump_cons_of_le [] (by decide), rowBump_nil]),
      rowBump_cons_of_le [] (by decide), rowBump_nil]
  have h4 : (robinsonSchensted ([3, 1, 2, 1] : List ℕ)).1 = [[1, 1], [2], [3]] := by
    rw [show ([3, 1, 2, 1] : List ℕ) = [3, 1, 2] ++ [1] from rfl, hstep, h3,
      rowInsert_cons_of_eq_some [[3]]
        (by rw [rowBump_cons_of_le [2] (by decide), rowBump_cons_of_lt [] (by decide)]),
      rowBump_cons_of_le [2] (by decide), rowBump_cons_of_lt [] (by decide),
      rowInsert_cons_of_eq_some [] (by rw [rowBump_cons_of_lt [] (by decide)]),
      rowBump_cons_of_lt [] (by decide), rowInsert_nil]
  rw [show ([3, 1, 2, 1, 4] : List ℕ) = [3, 1, 2, 1] ++ [4] from rfl, hstep, h4,
    rowInsert_cons_of_eq_none [[2], [3]]
      (by rw [rowBump_cons_of_le [1] (by decide), rowBump_cons_of_le [] (by decide), rowBump_nil]),
    rowBump_cons_of_le [1] (by decide), rowBump_cons_of_le [] (by decide), rowBump_nil]

/-- Concrete Greene's invariant witness at `k = 1`: `greeneInc [3, 1, 2, 1, 4] 1 = 3`. -/
theorem greeneInc_three_one_two_one_four_one : greeneInc ([3, 1, 2, 1, 4] : List ℕ) 1 = 3 := by
  rw [greeneInc_one, robinsonSchensted_fst_three_one_two_one_four]; decide

/-- Concrete Greene's invariant witness at `k = 2`: `greeneInc [3, 1, 2, 1, 4] 2 = 4`. -/
theorem greeneInc_three_one_two_one_four_two : greeneInc ([3, 1, 2, 1, 4] : List ℕ) 2 = 4 := by
  rw [greeneInc_eq_sum_rowLen, robinsonSchensted_fst_three_one_two_one_four]; decide

/-- Concrete shape-preservation witness under `x ↦ 5 - x` on `[3, 1, 2, 1, 4]`. -/
theorem map_length_robinsonSchensted_reverse_complement_witness :
    (robinsonSchensted (([3, 1, 2, 1, 4] : List ℕ).map (5 - ·)).reverse).1.map List.length =
      [3, 1, 1] := by
  rw [map_length_robinsonSchensted_reverse_map (by decide),
    robinsonSchensted_fst_three_one_two_one_four]; decide
end Witnesses
end Plactic
