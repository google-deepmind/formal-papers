module

public import PaperLib.Combinatorics.Enumerative.Krattenthaler
public import PaperLib.Combinatorics.Enumerative.Narayana
public import Mathlib.Algebra.Group.Embedding

import Mathlib.Algebra.Group.Nat.Range

/-!
# Dyck-Word Peak Enumeration, Narayana Polynomials, and Symmetric Prefixes

Develops the peak-finset algebra of Mathlib's `DyckWord` under concatenation (`+`), nesting
(`DyckWord.nest`), and reflection (`DyckWord.reflect`), establishes the Narayana enumeration of
Dyck words of semilength `n` with `k` peaks by identifying their peak generating polynomial with
the block-count polynomial of `TauCeti.NoncrossingPartition`, and classifies symmetric Dyck words
via Dyck prefixes and run counts.

## Main declarations

- `DyckWord.IsPeak.lt_two_mul_semilength`, `DyckWord.not_isPeak_zero`, `DyckWord.peakFinset_zero`,
  `DyckWord.isPeak_add_iff`, `DyckWord.peakFinset_add`, `DyckWord.card_peakFinset_add`,
  `DyckWord.peakFinset_nest_zero`, `DyckWord.isPeak_nest_iff`, `DyckWord.peakFinset_nest`,
  `DyckWord.card_peakFinset_nest`, `DyckWord.card_peakFinset_pos_of_ne_zero`,
  `DyckWord.card_peakFinset_le_semilength`, `DyckWord.card_peakFinset_reflect`.
- `DyckWord.dyckPeakPoly`, `DyckWord.dyckPeakPoly_def`, `DyckWord.dyckPeakPoly_zero`,
  `DyckWord.succSemilengthEquiv`, `DyckWord.dyckPeakPoly_succ`, `DyckWord.ncPeakPoly`,
  `DyckWord.ncPeakPoly_def`, `DyckWord.ncPeakPoly_eq_dyckPeakPoly`,
  `DyckWord.card_dyckWord_peakFinset_eq_narayana`, `DyckWord.card_filter_peakFinset_eq_narayana`,
  `DyckWord.card_dyckWord_peakFinset_three_two`, `DyckWord.card_dyckWord_peakFinset_three_zero`,
  `DyckWord.exists_peakFinset_card_two_three`, `DyckWord.exists_peakFinset_card_ne_two_three`.
- `DyckWord.IsSymmetric`, `DyckWord.isSymmetric_def`, `DyckWord.isSymmetric_zero`,
  `DyckWord.isSymmetric_nest_iff`, `DyckWord.isSymmetric_iff_rev_map_flip`,
  `DyckWord.IsDyckPrefix`, `DyckWord.isDyckPrefix_def`, `DyckWord.isDyckPrefix_nil`,
  `DyckWord.isDyckPrefix_take`, `DyckWord.isDyckPrefix_append`, `DyckWord.isDyckPrefix_cons_U`,
  `DyckWord.head?_eq_some_U_of_isDyckPrefix`, `DyckWord.IsDyckPrefix.count_D_le_count_U`,
  `DyckWord.symmetricOfPrefix`, `DyckWord.toList_symmetricOfPrefix`,
  `DyckWord.semilength_symmetricOfPrefix`, `DyckWord.isSymmetric_symmetricOfPrefix`,
  `DyckWord.isDyckPrefix_take_semilength`, `DyckWord.symmetricDyckEquivPrefix`,
  `DyckWord.dyckRunCount`, `DyckWord.dyckRunCount_nil`, `DyckWord.dyckRunCount_singleton`,
  `DyckWord.dyckRunCount_cons_cons`, `DyckWord.dyckRunCount_eq_zero_iff`,
  `DyckWord.dyckRunCount_reverse_map_flip`, `DyckWord.dyckRunCount_eq_two_mul_peaks_add`,
  `DyckWord.card_peakFinset_symmetricOfPrefix`,
  `DyckWord.peakFinset_card_eq_dyckRunCount_take_semilength`, `DyckWord.exists_isSymmetric_three`,
  `DyckWord.exists_not_isSymmetric_three`, `DyckWord.exists_isDyckPrefix_three`,
  `DyckWord.exists_not_isDyckPrefix_three`.

## References

* Hyunsoo Cho, JiSun Huh, Hayan Nam, Jaebum Sohn, *Combinatorics on Bounded Free Motzkin Paths
  and its Applications*, arXiv:2205.15554 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open DyckStep Finset

namespace DyckWord

/-! ### Peak-finset algebra (`add`, `nest`, `reflect`) -/

section PeakAlgebra

private theorem toList_add (p q : DyckWord) : (p + q).toList = p.toList ++ q.toList := rfl

private theorem toList_nest (p : DyckWord) : p.nest.toList = [U] ++ p.toList ++ [D] := rfl

private theorem semilength_eq_zero_iff (p : DyckWord) : p.semilength = 0 ↔ p = 0 :=
  ⟨fun h ↦ toList_eq_nil.mp (List.length_eq_zero_iff.mp
      (by rw [← p.two_mul_semilength_eq_length, h])),
    fun h ↦ by subst h; exact semilength_zero⟩

private theorem IsPeak.add_one_lt_two_mul_semilength {p : DyckWord} {k : ℕ} (hk : p.IsPeak k) :
    k + 1 < 2 * p.semilength := by
  have hlt := hk.add_one_lt_length; rw [← p.two_mul_semilength_eq_length] at hlt; exact hlt

/-- Every peak index `k` of a Dyck word `p` satisfies `k < 2 * p.semilength`. -/
theorem IsPeak.lt_two_mul_semilength {p : DyckWord} {k : ℕ} (hk : p.IsPeak k) :
    k < 2 * p.semilength :=
  Nat.lt_of_succ_lt hk.add_one_lt_two_mul_semilength

/-- The empty Dyck word `0` has no peaks. -/
theorem not_isPeak_zero (k : ℕ) : ¬ (0 : DyckWord).IsPeak k := by
  rw [isPeak_def, toList_eq_nil.mpr rfl]; simp

/-- The peak finset of the empty Dyck word `0` is empty. -/
@[simp, grind =]
theorem peakFinset_zero : (0 : DyckWord).peakFinset = ∅ := by
  ext k; simp [mem_peakFinset, not_isPeak_zero]

/-- A peak of `p + q` occurs either in `p` or shifted by `2 * p.semilength` in `q`; no peak can
straddle the concatenation boundary because a nonempty Dyck word ends with `D`. -/
theorem isPeak_add_iff (p q : DyckWord) (k : ℕ) :
    (p + q).IsPeak k ↔ p.IsPeak k ∨ (2 * p.semilength ≤ k ∧ q.IsPeak (k - 2 * p.semilength)) := by
  rw [isPeak_def, isPeak_def, isPeak_def, toList_add]
  have hlen : p.toList.length = 2 * p.semilength := p.two_mul_semilength_eq_length.symm
  rcases lt_trichotomy (k + 1) (2 * p.semilength) with hlt | heq | hgt
  · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
    exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, _⟩ ↦ by omega⟩
  · have hne : p.toList ≠ [] := by rw [← List.length_pos_iff, hlen]; omega
    have hD : p.toList[k]? = some D := by
      rw [show k = p.toList.length - 1 by omega,
        List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_of_ne_nil hne) one_pos),
        ← List.getLast_eq_getElem hne, p.getLast_eq_D hne]
    rw [List.getElem?_append_left (by omega), hD]
    refine ⟨fun h ↦ by { cases h.1 }, fun h ↦ ?_⟩
    rcases h with ⟨h1, _⟩ | ⟨_, _⟩
    · cases h1
    · omega
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlen,
      show k + 1 - 2 * p.semilength = k - 2 * p.semilength + 1 by omega]
    refine ⟨fun h ↦ Or.inr ⟨by omega, h⟩, fun h ↦ h.elim ?_ And.right⟩
    rintro ⟨h1, h2⟩
    exact absurd ((isPeak_def p k).mpr ⟨h1, h2⟩).add_one_lt_two_mul_semilength (by omega)

/-- The peak finset of `p + q` is the disjoint union of `p.peakFinset` and the right-shifted
image of `q.peakFinset` under `addLeftEmbedding (2 * p.semilength)`. -/
theorem peakFinset_add (p q : DyckWord) :
    (p + q).peakFinset = p.peakFinset ∪ q.peakFinset.map (addLeftEmbedding (2 * p.semilength)) := by
  ext k; simp only [mem_peakFinset, mem_union, mem_map, addLeftEmbedding_apply, isPeak_add_iff]
  refine ⟨?_, ?_⟩
  · rintro (h | ⟨_, hq⟩)
    · exact Or.inl h
    · exact Or.inr ⟨k - 2 * p.semilength, hq, by omega⟩
  · rintro (h | ⟨j, hj, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Nat.le_add_right _ _, by simpa using hj⟩

/-- Peak count is additive under Dyck-word concatenation. -/
@[simp, grind =]
theorem card_peakFinset_add (p q : DyckWord) :
    (p + q).peakFinset.card = p.peakFinset.card + q.peakFinset.card := by
  have hsub : p.peakFinset ⊆ Finset.range (2 * p.semilength) := fun k hk ↦
    Finset.mem_range.mpr ((mem_peakFinset p k).mp hk).lt_two_mul_semilength
  have hdisj : Disjoint p.peakFinset (q.peakFinset.map (addLeftEmbedding (2 * p.semilength))) :=
    (Finset.disjoint_range_addLeftEmbedding (2 * p.semilength) q.peakFinset).mono_left hsub
  rw [peakFinset_add, Finset.card_union_of_disjoint hdisj, Finset.card_map]

/-- The unique peak of the single-arch word `nest 0` (`UD`) sits at index `0`. -/
@[simp, grind =]
theorem peakFinset_nest_zero : (nest (0 : DyckWord)).peakFinset = {0} := by
  ext k; rw [mem_peakFinset, isPeak_def, toList_nest, toList_eq_nil.mpr rfl]
  rcases k with _ | _ | k <;> simp

/-- Peak characterization for `p.nest`: `nest 0` has a single peak at `0`, while for `p ≠ 0`
the peaks of `p.nest` are precisely the peaks of `p` shifted by `1`. -/
theorem isPeak_nest_iff (p : DyckWord) (k : ℕ) :
    p.nest.IsPeak k ↔ (p = 0 ∧ k = 0) ∨ (1 ≤ k ∧ p.IsPeak (k - 1)) := by
  by_cases hp : p = 0
  · subst hp; rw [← mem_peakFinset, peakFinset_nest_zero, Finset.mem_singleton]
    simp [not_isPeak_zero]
  · have hne : p.toList ≠ [] := toList_ne_nil.mpr hp
    rw [isPeak_def, toList_nest]
    rcases k with _ | j
    · have h0 : ([U] ++ p.toList ++ [D])[1]? = some U := by
        rw [List.append_assoc, List.singleton_append, List.getElem?_cons_succ,
          List.getElem?_append_left (List.length_pos_of_ne_nil hne),
          List.getElem?_eq_getElem (List.length_pos_of_ne_nil hne),
          ← List.head_eq_getElem_zero hne, p.head_eq_U hne]
      rw [h0]; simp [hp]
    · simp only [hp, false_and, false_or, le_add_iff_nonneg_left, zero_le, true_and,
        Nat.add_sub_cancel, isPeak_def]
      rw [List.append_assoc, List.singleton_append, List.getElem?_cons_succ,
        List.getElem?_cons_succ]
      rcases lt_trichotomy (j + 1) p.toList.length with hlt | heq | hgt
      · rw [List.getElem?_append_left (by omega), List.getElem?_append_left hlt]
      · have hD : p.toList[j]? = some D := by
          rw [show j = p.toList.length - 1 by omega,
            List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_of_ne_nil hne) one_pos),
            ← List.getLast_eq_getElem hne, p.getLast_eq_D hne]
        rw [List.getElem?_append_left (by omega), hD]; simp
      · have hle : p.toList.length ≤ j := by omega
        rw [List.getElem?_append_right hle, List.getElem?_append_right (by omega)]
        rcases Nat.eq_or_lt_of_le hle with hj | hj
        · rw [← hj, Nat.sub_self]; simp
        · have h1 : ([D][j - p.toList.length]? : Option DyckStep) = none :=
            List.getElem?_eq_none (by simp; omega)
          have h2 : p.toList[j]? = none := List.getElem?_eq_none hj.le
          simp [h1, h2]

/-- The peak finset of `p.nest` is `{0}` when `p = 0`, and `p.peakFinset.map (addLeftEmbedding 1)`
otherwise. -/
theorem peakFinset_nest (p : DyckWord) :
    p.nest.peakFinset = if p = 0 then {0} else p.peakFinset.map (addLeftEmbedding 1) := by
  split_ifs with hp
  · subst hp; exact peakFinset_nest_zero
  · ext k; simp only [mem_peakFinset, isPeak_nest_iff, hp, false_and, false_or, mem_map,
      addLeftEmbedding_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, hpk⟩; exact ⟨k - 1, hpk, by omega⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨by omega, by simpa [Nat.add_sub_cancel] using hj⟩

/-- Nesting preserves peak count for nonempty Dyck words and creates one peak on `0`. -/
@[simp, grind =]
theorem card_peakFinset_nest (p : DyckWord) :
    p.nest.peakFinset.card = if p = 0 then 1 else p.peakFinset.card := by
  rw [peakFinset_nest]; split_ifs <;> simp

/-- Every nonempty Dyck word has at least one peak. -/
theorem card_peakFinset_pos_of_ne_zero {p : DyckWord} (hp : p ≠ 0) : 0 < p.peakFinset.card := by
  rw [← nest_insidePart_add_outsidePart hp, card_peakFinset_add, card_peakFinset_nest]
  split_ifs with hin
  · omega
  · have := semilength_insidePart_lt hp; have := card_peakFinset_pos_of_ne_zero hin; omega
termination_by p.semilength

/-- The number of peaks of a Dyck word never exceeds its semilength. -/
theorem card_peakFinset_le_semilength (p : DyckWord) : p.peakFinset.card ≤ p.semilength := by
  by_cases hp : p = 0
  · subst hp; simp
  · have hsum := semilength_insidePart_add_semilength_outsidePart_add_one hp
    have hin_lt := semilength_insidePart_lt hp
    have hout_lt := semilength_outsidePart_lt hp
    have hin := card_peakFinset_le_semilength p.insidePart
    have hout := card_peakFinset_le_semilength p.outsidePart
    conv_lhs => rw [← nest_insidePart_add_outsidePart hp]
    rw [card_peakFinset_add, card_peakFinset_nest]
    split_ifs <;> omega
termination_by p.semilength

/-- Reflection of a Dyck word preserves its number of peaks. -/
@[simp, grind =]
theorem card_peakFinset_reflect (p : DyckWord) :
    (PaperLib.DyckWord.reflect p).peakFinset.card = p.peakFinset.card := by
  refine Finset.card_nbij' (fun k ↦ 2 * p.semilength - 2 - k)
    (fun k ↦ 2 * p.semilength - 2 - k) ?_ ?_ ?_ ?_
  · intro k hk; rw [mem_coe, mem_peakFinset] at hk ⊢
    have hlt : k + 1 < 2 * p.semilength := by
      simpa [PaperLib.DyckWord.semilength_reflect] using hk.add_one_lt_two_mul_semilength
    exact (isPeak_reflect_iff p hlt).mp hk
  · intro k hk; rw [mem_coe, mem_peakFinset] at hk ⊢
    have hlt := hk.add_one_lt_two_mul_semilength; dsimp only
    rw [isPeak_reflect_iff p (by omega), show 2 * p.semilength - 2 - (2 * p.semilength - 2 - k) = k
      by omega]
    exact hk
  · intro k hk; rw [mem_coe, mem_peakFinset] at hk
    have hlt : k + 1 < 2 * p.semilength := by
      simpa [PaperLib.DyckWord.semilength_reflect] using hk.add_one_lt_two_mul_semilength
    dsimp only; omega
  · intro k hk; rw [mem_coe, mem_peakFinset] at hk
    have hlt := hk.add_one_lt_two_mul_semilength; dsimp only; omega

end PeakAlgebra

/-! ### Narayana peak enumeration on `DyckWord` -/

section NarayanaEnumeration

/-- Peak-count generating polynomial `∑ p, X ^ p.peakFinset.card` over Dyck words of semilength
`n`. -/
noncomputable def dyckPeakPoly (n : ℕ) : Polynomial ℚ :=
  ∑ p : {p : DyckWord // p.semilength = n}, Polynomial.X ^ p.val.peakFinset.card

/-- Definitional expansion of `DyckWord.dyckPeakPoly`. -/
theorem dyckPeakPoly_def (n : ℕ) :
    dyckPeakPoly n = ∑ p : {p : DyckWord // p.semilength =
        n}, Polynomial.X ^ p.val.peakFinset.card :=
  rfl

private instance instUniqueSemilengthZero : Unique {p : DyckWord // p.semilength = 0} where
  default := ⟨0, semilength_zero⟩
  uniq p := Subtype.ext ((semilength_eq_zero_iff p.val).mp p.property)

/-- At semilength `0`, the peak generating polynomial is `1`. -/
@[simp]
theorem dyckPeakPoly_zero : dyckPeakPoly 0 = 1 := by
  rw [dyckPeakPoly_def, Fintype.sum_unique]
  change Polynomial.X ^ (0 : DyckWord).peakFinset.card = 1
  simp

/-- First-return sigma decomposition of Dyck words of semilength `n + 1` via `insidePart` and
`outsidePart`. -/
def succSemilengthEquiv (n : ℕ) :
    {p : DyckWord // p.semilength = n + 1} ≃
      Σ i : Fin (n + 1), {q : DyckWord // q.semilength = i} ×
        {r : DyckWord // r.semilength = n - i} where
  toFun p :=
    have hp : p.val ≠ 0 := fun h ↦ by have := p.property; rw [h, semilength_zero] at this; omega
    have hsum := semilength_insidePart_add_semilength_outsidePart_add_one hp
    ⟨⟨p.val.insidePart.semilength, by have := p.property; omega⟩,
      ⟨p.val.insidePart, rfl⟩,
      ⟨p.val.outsidePart, by have := p.property; dsimp only; omega⟩⟩
  invFun s :=
    ⟨s.2.1.val.nest + s.2.2.val, by
      have hi := s.1.isLt
      rw [semilength_add, semilength_nest, s.2.1.property, s.2.2.property]; omega⟩
  left_inv p := by
    apply Subtype.ext
    have hp : p.val ≠ 0 := fun h ↦ by have := p.property; rw [h, semilength_zero] at this; omega
    exact nest_insidePart_add_outsidePart hp
  right_inv s := by
    have hext : ∀ {s₁ s₂ : Σ i : Fin (n + 1), {q : DyckWord // q.semilength = i} ×
        {r : DyckWord // r.semilength = n - i}},
        s₁.1 = s₂.1 → s₁.2.1.val = s₂.2.1.val → s₁.2.2.val = s₂.2.2.val → s₁ = s₂ := by
      rintro ⟨i₁, q₁, r₁⟩ ⟨i₂, q₂, r₂⟩ hi hq hr
      dsimp only at hi hq hr; subst hi
      exact congrArg (Sigma.mk i₁) (Prod.ext (Subtype.ext hq) (Subtype.ext hr))
    refine hext (Fin.ext ?_) ?_ ?_
    · dsimp only; rw [insidePart_add nest_ne_zero, insidePart_nest, s.2.1.property]
    · dsimp only; rw [insidePart_add nest_ne_zero, insidePart_nest]
    · dsimp only; rw [outsidePart_add nest_ne_zero, outsidePart_nest, zero_add]

@[simp, grind =]
theorem succSemilengthEquiv_symm_apply (n : ℕ)
    (s : Σ i : Fin (n + 1), {q : DyckWord // q.semilength = i} ×
      {r : DyckWord // r.semilength = n - i}) :
    ((succSemilengthEquiv n).symm s).val = s.2.1.val.nest + s.2.2.val :=
  rfl

/-- First-return recurrence for the Dyck-word peak generating polynomial. -/
theorem dyckPeakPoly_succ (n : ℕ) :
    dyckPeakPoly (n + 1) = ∑ i : Fin (n + 1),
      (if (i : ℕ) = 0 then Polynomial.X else dyckPeakPoly i) * dyckPeakPoly (n - i) := by
  rw [dyckPeakPoly_def]
  refine Fintype.sum_equiv (succSemilengthEquiv n) _ (fun s ↦
    (if (s.1 : ℕ) = 0 then Polynomial.X else Polynomial.X ^ s.2.1.val.peakFinset.card) *
      Polynomial.X ^ s.2.2.val.peakFinset.card) (fun p ↦ ?_) |>.trans ?_
  · have hp_eq : p.val = ((succSemilengthEquiv n p).2.1.val.nest +
        (succSemilengthEquiv n p).2.2.val) :=
      (congrArg Subtype.val ((succSemilengthEquiv n).left_inv p)).symm
    conv_lhs => rw [hp_eq]
    rw [card_peakFinset_add, card_peakFinset_nest, pow_add]
    congr 1
    have hzero : (succSemilengthEquiv n p).2.1.val = 0 ↔ ((succSemilengthEquiv n p).1 : ℕ) = 0 := by
      rw [← semilength_eq_zero_iff, (succSemilengthEquiv n p).2.1.property]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd (hzero.mp h1) h2
    · exact absurd (hzero.mpr h2) h1
    · rfl
  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type]
    dsimp only
    trans (∑ x : {q : DyckWord // q.semilength = (i : ℕ)},
          if (i : ℕ) = 0 then Polynomial.X else Polynomial.X ^ x.val.peakFinset.card) *
        ∑ y : {r : DyckWord // r.semilength = n - (i : ℕ)}, Polynomial.X ^ y.val.peakFinset.card
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [Finset.mul_sum]
    · congr 1
      by_cases hi : (i : ℕ) = 0
      · simp only [hi, ↓reduceIte]
        have huniq : Unique {q : DyckWord // q.semilength = (i : ℕ)} := by
          rw [hi]; exact instUniqueSemilengthZero
        rw [Fintype.sum_unique]
      · simp only [hi, ↓reduceIte, dyckPeakPoly_def]

/-- Block-count generating polynomial `∑ P ∈ NC(s), X ^ #P.parts` on noncrossing partitions of a
linearly ordered finite set `s`. -/
noncomputable def ncPeakPoly {α : Type*} [LinearOrder α] (s : Finset α) : Polynomial ℚ :=
  ∑ P : TauCeti.NoncrossingPartition s, Polynomial.X ^ #P.val.parts

/-- Definitional expansion of `DyckWord.ncPeakPoly`. -/
theorem ncPeakPoly_def {α : Type*} [LinearOrder α] (s : Finset α) :
    ncPeakPoly s = ∑ P : TauCeti.NoncrossingPartition s, Polynomial.X ^ #P.val.parts :=
  rfl

private theorem ncPeakPoly_empty {α : Type*} [LinearOrder α] :
    ncPeakPoly (∅ : Finset α) = 1 := by
  rw [ncPeakPoly_def, Fintype.sum_unique, Finpartition.parts_eq_empty_iff.2 rfl]; simp

private theorem ncPeakPoly_eq_of_card_eq {α β : Type*} [LinearOrder α] [LinearOrder β]
    {s : Finset α} {t : Finset β} (h : #s = #t) : ncPeakPoly s = ncPeakPoly t := by
  rw [ncPeakPoly_def, ncPeakPoly_def]
  exact TauCeti.NoncrossingPartition.sum_comp_card_parts_eq_of_card_eq h fun k ↦ Polynomial.X ^ k

private theorem sum_X_mul_prod_filter_parts {α : Type*} [LinearOrder α]
    (t : Finset α) (m : α) (hm : t.Nonempty → m ∈ t) :
    ∑ P : TauCeti.NoncrossingPartition t,
        Polynomial.X * ∏ _B ∈ P.val.parts with m ∉ _B, (Polynomial.X : Polynomial ℚ) =
      if #t = 0 then Polynomial.X else ncPeakPoly t := by
  by_cases ht : #t = 0
  · obtain rfl := Finset.card_eq_zero.1 ht
    rw [ite_eq_left ht, Fintype.sum_unique, Finpartition.parts_eq_empty_iff.2 rfl]; simp
  · rw [ite_eq_right ht, ncPeakPoly_def]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    have h := P.val.prod_parts_eq_mul_prod_filter_notMem
      (hm (Finset.nonempty_of_ne_empty fun h ↦ ht (by simp [h])))
      fun _ ↦ (Polynomial.X : Polynomial ℚ)
    rw [Finset.prod_const] at h; exact h.symm

private theorem ncPeakPoly_eq_sum {α : Type*} [LinearOrder α] {s : Finset α} (hs : s.Nonempty) :
    ncPeakPoly s = ∑ x ∈ s,
      (if #{y ∈ s | y < x} = 0 then Polynomial.X else ncPeakPoly {y ∈ s | y < x}) *
        ncPeakPoly {y ∈ s | x < y} := by
  have h := TauCeti.NoncrossingPartition.sum_mul_prod_eq_sum_mul_sum
    (M := Polynomial ℚ) hs (fun _ ↦ Polynomial.X) (fun _ ↦ Polynomial.X)
  have hL := sum_X_mul_prod_filter_parts s (s.min' hs) fun _ ↦ s.min'_mem hs
  rw [ite_eq_right hs.card_pos.ne'] at hL
  beta_reduce at h
  rw [hL] at h
  rw [h]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  · refine sum_X_mul_prod_filter_parts _ _ fun hne ↦ ?_
    obtain ⟨y, hy⟩ := hne
    obtain ⟨hys, hyx⟩ := Finset.mem_filter.1 hy
    exact Finset.mem_filter.2 ⟨s.min'_mem hs, (s.min'_le y hys).trans_lt hyx⟩
  · simp [ncPeakPoly_def]

/-- The block-count generating polynomial of `TauCeti.NoncrossingPartition (Finset.univ : Finset
(Fin n))` equals `dyckPeakPoly n` for every `n : ℕ`. -/
theorem ncPeakPoly_eq_dyckPeakPoly (n : ℕ) :
    ncPeakPoly (Finset.univ : Finset (Fin n)) = dyckPeakPoly n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  cases n with
  | zero =>
    have hempty : (Finset.univ : Finset (Fin 0)) = ∅ := Finset.univ_eq_empty
    rw [hempty, ncPeakPoly_empty, dyckPeakPoly_zero]
  | succ n =>
    rw [ncPeakPoly_eq_sum Finset.univ_nonempty, dyckPeakPoly_succ]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hlt : #{y : Fin (n + 1) | y < x} = (x : ℕ) := by
      have hset : (Finset.univ.filter fun y : Fin (n + 1) ↦ y < x) = Finset.Iio x := by
        ext y; simp
      rw [hset, Fin.card_Iio]
    have hgt : #{y : Fin (n + 1) | x < y} = n - (x : ℕ) := by
      have hset : (Finset.univ.filter fun y : Fin (n + 1) ↦ x < y) = Finset.Ioi x := by
        ext y; simp
      rw [hset, Fin.card_Ioi]; omega
    congr 1
    · rw [hlt]
      split_ifs with hx0
      · rfl
      · rw [ncPeakPoly_eq_of_card_eq (t := (Finset.univ : Finset (Fin x)))
            (by rw [hlt, Finset.card_univ, Fintype.card_fin]), ih x x.isLt]
    · rw [ncPeakPoly_eq_of_card_eq (t := (Finset.univ : Finset (Fin (n - x))))
          (by rw [hgt, Finset.card_univ, Fintype.card_fin]), ih (n - x) (by omega)]

private theorem coeff_dyckPeakPoly (n k : ℕ) :
    (dyckPeakPoly n).coeff k =
      ((Finset.univ.filter fun p : {p : DyckWord // p.semilength = n} ↦
        p.val.peakFinset.card = k).card : ℚ) := by
  rw [dyckPeakPoly_def, Polynomial.finsetSum_coeff, Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Polynomial.coeff_X_pow]
  by_cases h : p.val.peakFinset.card = k <;> simp [h, Ne.symm]

private theorem coeff_ncPeakPoly {α : Type*} [LinearOrder α] (s : Finset α) (k : ℕ) :
    (ncPeakPoly s).coeff k = (PaperLib.Nat.narayanaNumber s.card k : ℚ) := by
  rw [ncPeakPoly_def, Polynomial.finsetSum_coeff,
    PaperLib.Nat.narayanaNumber_eq_card_noncrossingPartition, Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [Polynomial.coeff_X_pow]
  by_cases h : #P.val.parts = k <;> simp [h, Ne.symm]

/-- **Narayana peak enumeration (Finset form)**: the number of Dyck words of semilength `n` with
exactly `k` peaks equals `PaperLib.Nat.narayanaNumber n k`. -/
theorem card_filter_peakFinset_eq_narayana (n k : ℕ) :
    (Finset.univ.filter fun p : {p : DyckWord // p.semilength = n} ↦
      p.val.peakFinset.card = k).card = PaperLib.Nat.narayanaNumber n k := by
  have h := congrArg (fun f : Polynomial ℚ ↦ f.coeff k) (ncPeakPoly_eq_dyckPeakPoly n)
  rw [coeff_ncPeakPoly, coeff_dyckPeakPoly, Finset.card_univ, Fintype.card_fin] at h
  exact_mod_cast h.symm

/-- **Narayana peak enumeration (Fintype form)**: `Fintype.card` of Dyck words of semilength `n`
with `k` peaks equals `PaperLib.Nat.narayanaNumber n k`. -/
theorem card_dyckWord_peakFinset_eq_narayana (n k : ℕ) :
    Fintype.card {p : {p : DyckWord // p.semilength = n} // p.val.peakFinset.card = k} =
      PaperLib.Nat.narayanaNumber n k := by
  rw [Fintype.card_subtype]; exact card_filter_peakFinset_eq_narayana n k

/-- Concrete small evaluation: there are `N(3, 2) = 3` Dyck words of semilength `3` having `2`
peaks. -/
theorem card_dyckWord_peakFinset_three_two :
    Fintype.card {p : {p : DyckWord // p.semilength = 3} // p.val.peakFinset.card = 2} = 3 := by
  rw [card_dyckWord_peakFinset_eq_narayana, PaperLib.Nat.narayanaNumber_def]; decide

/-- Negative boundary evaluation: no Dyck word of semilength `3` has `0` peaks (`N(3, 0) = 0`). -/
theorem card_dyckWord_peakFinset_three_zero :
    Fintype.card {p : {p : DyckWord // p.semilength = 3} // p.val.peakFinset.card = 0} = 0 := by
  rw [card_dyckWord_peakFinset_eq_narayana, PaperLib.Nat.narayanaNumber_def]; decide

/-- Positive witness for semilength `3` and peak count `2`: `UUDDUD` has semilength `3` and
`2` peaks. -/
theorem exists_peakFinset_card_two_three :
    ∃ p : DyckWord, p.semilength = 3 ∧ p.peakFinset.card = 2 := by
  refine ⟨nest (nest 0) + nest 0, by simp, ?_⟩; simp [nest_ne_zero]

/-- Negative witness for semilength `3` and peak count `2`: `UUUDDD` has semilength `3` and
only `1` peak. -/
theorem exists_peakFinset_card_ne_two_three :
    ∃ p : DyckWord, p.semilength = 3 ∧ p.peakFinset.card ≠ 2 := by
  refine ⟨nest (nest (nest 0)), by simp, ?_⟩; simp [nest_ne_zero]

end NarayanaEnumeration

/-! ### Symmetric Dyck words, Dyck prefixes, and run counts -/

section SymmetricAndPrefix

/-- A Dyck word `p` is *symmetric* if it equals its own reflection `PaperLib.DyckWord.reflect p`. -/
def IsSymmetric (p : DyckWord) : Prop :=
  PaperLib.DyckWord.reflect p = p

/-- Definitional characterization of `DyckWord.IsSymmetric`. -/
theorem isSymmetric_def (p : DyckWord) : p.IsSymmetric ↔ PaperLib.DyckWord.reflect p = p :=
  Iff.rfl

/-- `DyckWord.IsSymmetric` is decidable. -/
instance instDecidablePredIsSymmetric : DecidablePred IsSymmetric := fun p ↦
  inferInstanceAs (Decidable (PaperLib.DyckWord.reflect p = p))

/-- The empty Dyck word `0` is symmetric. -/
@[simp]
theorem isSymmetric_zero : (0 : DyckWord).IsSymmetric := by
  rw [isSymmetric_def, PaperLib.DyckWord.reflect_zero]

/-- Wrapping a Dyck word in an outer arch preserves symmetry iff the inner word is symmetric. -/
@[simp, grind =]
theorem isSymmetric_nest_iff (p : DyckWord) : p.nest.IsSymmetric ↔ p.IsSymmetric := by
  rw [isSymmetric_def, isSymmetric_def, PaperLib.DyckWord.reflect_nest]
  exact ⟨fun h ↦ by simpa [insidePart_nest] using congrArg insidePart h, fun h ↦ congrArg nest h⟩

/-- List-level characterization of symmetric Dyck words:
`p.toList.reverse.map PaperLib.DyckStep.flip = p.toList`. -/
theorem isSymmetric_iff_rev_map_flip (p : DyckWord) :
    p.IsSymmetric ↔ p.toList.reverse.map PaperLib.DyckStep.flip = p.toList := by
  rw [isSymmetric_def, DyckWord.ext_iff, PaperLib.DyckWord.toList_reflect]

/-- A list of `DyckStep`s is a *Dyck prefix* if every prefix has at least as many `U`s as `D`s. -/
def IsDyckPrefix (l : List DyckStep) : Prop :=
  ∀ i, (l.take i).count D ≤ (l.take i).count U

/-- Definitional characterization of `DyckWord.IsDyckPrefix`. -/
theorem isDyckPrefix_def (l : List DyckStep) :
    IsDyckPrefix l ↔ ∀ i, (l.take i).count D ≤ (l.take i).count U := Iff.rfl

/-- `DyckWord.IsDyckPrefix` is decidable. -/
instance instDecidablePredIsDyckPrefix : DecidablePred IsDyckPrefix := fun l ↦
  have hiff : IsDyckPrefix l ↔
      ∀ i : Fin (l.length + 1), (l.take i).count D ≤ (l.take i).count U := by
    refine ⟨fun h i ↦ h i, fun h i ↦ ?_⟩
    by_cases hi : i ≤ l.length
    · exact h ⟨i, Nat.lt_succ_of_le hi⟩
    · have hlen := h ⟨l.length, Nat.lt_succ_self l.length⟩
      dsimp only at hlen
      rw [List.take_length] at hlen
      rwa [List.take_of_length_le (by omega)]
  decidable_of_iff _ hiff.symm

/-- The empty list is a Dyck prefix. -/
@[simp]
theorem isDyckPrefix_nil : IsDyckPrefix [] := fun i ↦ by simp

/-- Any prefix of a Dyck prefix is again a Dyck prefix. -/
theorem isDyckPrefix_take {l : List DyckStep} (hl : IsDyckPrefix l) (k : ℕ) :
    IsDyckPrefix (l.take k) := fun i ↦ by rw [List.take_take]; exact hl (min i k)

/-- Concatenation of two Dyck prefixes is a Dyck prefix. -/
theorem isDyckPrefix_append {l₁ l₂ : List DyckStep} (h1 : IsDyckPrefix l₁) (h2 : IsDyckPrefix l₂) :
    IsDyckPrefix (l₁ ++ l₂) := fun i ↦ by
  rw [List.take_append, List.count_append, List.count_append]
  exact add_le_add (h1 i) (h2 (i - l₁.length))

/-- Prepending `U` to a Dyck prefix produces a Dyck prefix. -/
theorem isDyckPrefix_cons_U {l : List DyckStep} (hl : IsDyckPrefix l) :
    IsDyckPrefix (U :: l) := fun i ↦ by
  cases i with
  | zero => simp
  | succ j =>
    rw [List.take_succ_cons, List.count_cons, List.count_cons]
    have hle := hl j
    simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq, reduceCtorEq]; omega

/-- Any nonempty Dyck prefix starts with `U`. -/
theorem head?_eq_some_U_of_isDyckPrefix {l : List DyckStep} (hl : IsDyckPrefix l) (hne : l ≠ []) :
    l.head? = some U := by
  cases l with
  | nil => exact absurd rfl hne
  | cons s t =>
    have h1 := hl 1
    simp only [List.take_succ_cons, List.take_zero, List.count_cons, List.count_nil, zero_add] at h1
    cases s with | U => rfl | D => simp at h1

/-- A Dyck prefix has at least as many `U` steps as `D` steps overall. -/
theorem IsDyckPrefix.count_D_le_count_U {l : List DyckStep} (hl : IsDyckPrefix l) :
    l.count D ≤ l.count U := by simpa using hl l.length

/-- Symmetrize a Dyck prefix `l` into the symmetric Dyck word
`l ++ l.reverse.map PaperLib.DyckStep.flip`. -/
def symmetricOfPrefix (l : List DyckStep) (hl : IsDyckPrefix l) : DyckWord where
  toList := l ++ l.reverse.map PaperLib.DyckStep.flip
  count_U_eq_count_D := by
    have hU : ∀ m : List DyckStep,
        (m.map PaperLib.DyckStep.flip).count U = m.count D := fun m ↦ by
      induction m with | nil => rfl | cons s t ih => cases s <;> simp [ih]
    have hD : ∀ m : List DyckStep,
        (m.map PaperLib.DyckStep.flip).count D = m.count U := fun m ↦ by
      induction m with | nil => rfl | cons s t ih => cases s <;> simp [ih]
    rw [List.count_append, List.count_append, hU, hD, List.count_reverse, List.count_reverse,
      Nat.add_comm]
  count_D_le_count_U i := by
    have hU : ∀ m : List DyckStep,
        (m.map PaperLib.DyckStep.flip).count U = m.count D := fun m ↦ by
      induction m with | nil => rfl | cons s t ih => cases s <;> simp [ih]
    have hD : ∀ m : List DyckStep,
        (m.map PaperLib.DyckStep.flip).count D = m.count U := fun m ↦ by
      induction m with | nil => rfl | cons s t ih => cases s <;> simp [ih]
    rw [List.take_append, List.count_append, List.count_append]
    by_cases hi : i ≤ l.length
    · rw [Nat.sub_eq_zero_of_le hi, List.take_zero, List.count_nil, List.count_nil]; exact hl i
    · rw [List.take_of_length_le (by omega), ← List.map_take, List.take_reverse, hD, hU,
        List.count_reverse, List.count_reverse]
      set k := l.length - (i - l.length)
      have hpre := hl k
      have hDl : l.count D = (l.take k).count D + (l.drop k).count D := by
        rw [← List.count_append, List.take_append_drop]
      have hUl : l.count U = (l.take k).count U + (l.drop k).count U := by
        rw [← List.count_append, List.take_append_drop]
      omega

/-- The step list of `symmetricOfPrefix l hl` is
`l ++ l.reverse.map PaperLib.DyckStep.flip`. -/
@[simp, grind =]
theorem toList_symmetricOfPrefix (l : List DyckStep) (hl : IsDyckPrefix l) :
    (symmetricOfPrefix l hl).toList = l ++ l.reverse.map PaperLib.DyckStep.flip := rfl

/-- The semilength of `symmetricOfPrefix l hl` equals `l.length`. -/
@[simp, grind =]
theorem semilength_symmetricOfPrefix (l : List DyckStep) (hl : IsDyckPrefix l) :
    (symmetricOfPrefix l hl).semilength = l.length := by
  have h2 := (symmetricOfPrefix l hl).two_mul_semilength_eq_length
  rw [toList_symmetricOfPrefix, List.length_append, List.length_map, List.length_reverse] at h2
  omega

/-- Every word `symmetricOfPrefix l hl` is symmetric. -/
@[simp]
theorem isSymmetric_symmetricOfPrefix (l : List DyckStep) (hl : IsDyckPrefix l) :
    (symmetricOfPrefix l hl).IsSymmetric := by
  rw [isSymmetric_iff_rev_map_flip, toList_symmetricOfPrefix, List.reverse_append,
    List.map_append, ← List.map_reverse, List.reverse_reverse, List.map_map]
  have hcomp : PaperLib.DyckStep.flip ∘ PaperLib.DyckStep.flip = id :=
    funext PaperLib.DyckStep.flip_flip
  rw [hcomp, List.map_id]

/-- The first `p.semilength` steps of any Dyck word `p` form a Dyck prefix. -/
theorem isDyckPrefix_take_semilength (p : DyckWord) :
    IsDyckPrefix (p.toList.take p.semilength) := fun i ↦ by
  rw [List.take_take]; exact p.count_D_le_count_U (min i p.semilength)

/-- Explicit bijection between symmetric Dyck words of semilength `m` and Dyck prefixes of length
`m`. -/
def symmetricDyckEquivPrefix (m : ℕ) :
    {p : DyckWord // p.semilength = m ∧ p.IsSymmetric} ≃
      {l : List DyckStep // l.length = m ∧ IsDyckPrefix l} where
  toFun p :=
    ⟨p.val.toList.take p.val.semilength,
      by rw [List.length_take, ← p.val.two_mul_semilength_eq_length, p.property.1]; omega,
      isDyckPrefix_take_semilength p.val⟩
  invFun l :=
    ⟨symmetricOfPrefix l.val l.property.2,
      by rw [semilength_symmetricOfPrefix, l.property.1],
      isSymmetric_symmetricOfPrefix l.val l.property.2⟩
  left_inv p := by
    apply Subtype.ext; apply DyckWord.ext
    rw [toList_symmetricOfPrefix]
    have hrev : p.val.toList.reverse.map PaperLib.DyckStep.flip = p.val.toList :=
      (isSymmetric_iff_rev_map_flip p.val).mp p.property.2
    have hlen : p.val.toList.length = 2 * p.val.semilength :=
        p.val.two_mul_semilength_eq_length.symm
    have hdrop : (p.val.toList.take p.val.semilength).reverse.map PaperLib.DyckStep.flip =
        p.val.toList.drop p.val.semilength := by
      conv_rhs => rw [← hrev, ← List.map_drop, List.drop_reverse, hlen]
      rw [show 2 * p.val.semilength - p.val.semilength = p.val.semilength by omega]
    rw [hdrop, List.take_append_drop]
  right_inv l := by
    apply Subtype.ext; dsimp only
    rw [semilength_symmetricOfPrefix, toList_symmetricOfPrefix, List.take_left]

@[simp, grind =]
theorem symmetricDyckEquivPrefix_apply (m : ℕ)
    (p : {p : DyckWord // p.semilength = m ∧ p.IsSymmetric}) :
    (symmetricDyckEquivPrefix m p).val = p.val.toList.take p.val.semilength := rfl

@[simp, grind =]
theorem symmetricDyckEquivPrefix_symm_apply (m : ℕ)
    (l : {l : List DyckStep // l.length = m ∧ IsDyckPrefix l}) :
    ((symmetricDyckEquivPrefix m).symm l).val = symmetricOfPrefix l.val l.property.2 := rfl

/-- Number of maximal constant runs of `U` or `D` in a list of `DyckStep`s (`0` on `[]`). -/
def dyckRunCount : List DyckStep → ℕ
  | [] => 0
  | [_] => 1
  | a :: b :: t => (if a = b then 0 else 1) + dyckRunCount (b :: t)

@[simp] theorem dyckRunCount_nil : dyckRunCount [] = 0 := rfl

@[simp] theorem dyckRunCount_singleton (a : DyckStep) : dyckRunCount [a] = 1 := rfl

/-- Recurrence of `dyckRunCount` on a list of length at least `2`. -/
@[simp, grind =]
theorem dyckRunCount_cons_cons (a b : DyckStep) (t : List DyckStep) :
    dyckRunCount (a :: b :: t) = (if a = b then 0 else 1) + dyckRunCount (b :: t) := rfl

/-- `dyckRunCount l` vanishes if and only if `l` is empty. -/
theorem dyckRunCount_eq_zero_iff (l : List DyckStep) : dyckRunCount l = 0 ↔ l = [] := by
  cases l with
  | nil => simp
  | cons a t =>
    cases t with
    | nil => simp
    | cons b r =>
      have hpos : 0 < dyckRunCount (b :: r) := by
        induction r generalizing b with
        | nil => simp
        | cons c s ih => rw [dyckRunCount_cons_cons]; exact Nat.add_pos_right _ (ih c)
      rw [dyckRunCount_cons_cons]; simp only [reduceCtorEq, iff_false]; omega

private theorem dyckRunCount_map_flip (l : List DyckStep) :
    dyckRunCount (l.map PaperLib.DyckStep.flip) = dyckRunCount l := by
  match l with
  | [] => simp
  | [a] => simp
  | a :: b :: t =>
    rw [List.map_cons, List.map_cons, dyckRunCount_cons_cons, dyckRunCount_cons_cons,
      ← List.map_cons, dyckRunCount_map_flip (b :: t)]
    cases a <;> cases b <;> simp

private theorem dyckRunCount_append_singleton (l : List DyckStep) (c : DyckStep) :
    dyckRunCount (l ++ [c]) =
      if l = [] then 1 else dyckRunCount l + if l.getLast? = some c then 0 else 1 := by
  match l with
  | [] => simp
  | [a] =>
    simp only [List.cons_append, List.nil_append, reduceCtorEq, ↓reduceIte, dyckRunCount_cons_cons,
      dyckRunCount_singleton, List.getLast?_singleton, Option.some.injEq]; omega
  | a :: b :: t =>
    have ih := dyckRunCount_append_singleton (b :: t) c
    simp only [List.cons_ne_nil, ↓reduceIte] at ih ⊢
    rw [List.cons_append, List.cons_append, dyckRunCount_cons_cons, ← List.cons_append, ih,
      dyckRunCount_cons_cons, List.getLast?_cons_cons]; omega

private theorem dyckRunCount_reverse (l : List DyckStep) :
    dyckRunCount l.reverse = dyckRunCount l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.reverse_cons, dyckRunCount_append_singleton]
    cases t with
    | nil => simp
    | cons b r =>
      simp only [List.reverse_eq_nil_iff, List.cons_ne_nil, ↓reduceIte, List.getLast?_reverse,
        List.head?_cons, Option.some.injEq, dyckRunCount_cons_cons] at ih ⊢
      rw [ih]; cases a <;> cases b <;> simp <;> omega

/-- Reversing and flipping all steps preserves `dyckRunCount`. -/
@[grind =]
theorem dyckRunCount_reverse_map_flip (l : List DyckStep) :
    dyckRunCount (l.reverse.map PaperLib.DyckStep.flip) = dyckRunCount l := by
  rw [dyckRunCount_map_flip, dyckRunCount_reverse]

private theorem card_filter_listPeak_cons_cons (a b : DyckStep) (t : List DyckStep) :
    ((Finset.range (a :: b :: t).length).filter
        (fun k ↦ (a :: b :: t)[k]? = some U ∧ (a :: b :: t)[k + 1]? = some D)).card =
      (if a = U ∧ b = D then 1 else 0) +
        ((Finset.range (b :: t).length).filter
          (fun k ↦ (b :: t)[k]? = some U ∧ (b :: t)[k + 1]? = some D)).card := by
  let P : ℕ → Prop := fun k ↦ (a :: b :: t)[k]? = some U ∧ (a :: b :: t)[k + 1]? = some D
  let Q : ℕ → Prop := fun k ↦ (b :: t)[k]? = some U ∧ (b :: t)[k + 1]? = some D
  have hsplit : (Finset.range (a :: b :: t).length).filter P =
      (if P 0 then {0} else ∅) ∪
        ((Finset.range (b :: t).length).filter Q).map (addLeftEmbedding 1) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_map,
      addLeftEmbedding_apply]
    rcases k with _ | j
    · simp only [Nat.add_eq_zero_iff, one_ne_zero]
      split_ifs with h0
      · simpa [P] using h0
      · simp [h0]
    · have hj : P (j + 1) ↔ Q j := by simp [P, Q]
      constructor
      · rintro ⟨hk, hP⟩; right
        simp only [List.length_cons] at hk
        exact ⟨j, ⟨by simp only [List.length_cons]; omega, hj.mp hP⟩, by omega⟩
      · rintro (h0 | ⟨i, ⟨hi, hQ⟩, heq⟩)
        · split_ifs at h0 <;> simp at h0
        · have hij : i = j := by omega
          subst hij; simp only [List.length_cons] at hi
          exact ⟨by simp only [List.length_cons]; omega, hj.mpr hQ⟩
  have hdisj : Disjoint (if P 0 then ({0} : Finset ℕ) else ∅)
      (((Finset.range (b :: t).length).filter Q).map (addLeftEmbedding 1)) := by
    rw [Finset.disjoint_left]
    rintro k hk hmap
    simp only [Finset.mem_map, addLeftEmbedding_apply] at hmap
    rcases hmap with ⟨_, _, rfl⟩
    split_ifs at hk <;> simp at hk
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map]
  congr 1
  have hP0 : P 0 ↔ a = U ∧ b = D := by simp [P]
  split_ifs with h1 h2 h2 <;> simp_all

/-- General run-count formula for any nonempty list `l : List DyckStep`: `dyckRunCount l` equals
twice the number of `(U, D)` transitions in `l`, plus `1` if `l` begins with `D`, plus `1` if `l`
ends with `U`. -/
theorem dyckRunCount_eq_two_mul_peaks_add {l : List DyckStep} (hl : l ≠ []) :
    dyckRunCount l =
      2 * ((Finset.range l.length).filter
        (fun k ↦ l[k]? = some U ∧ l[k + 1]? = some D)).card +
        (if l.head? = some D then 1 else 0) + (if l.getLast? = some U then 1 else 0) := by
  match l with
  | [] => exact absurd rfl hl
  | [a] =>
    have h0 : ((Finset.range [a].length).filter
        (fun k ↦ [a][k]? = some U ∧ [a][k + 1]? = some D)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k hk; simp only [List.length_singleton, Finset.mem_range] at hk
      have hk0 : k = 0 := by omega
      subst hk0; simp
    rw [dyckRunCount_singleton, h0]; cases a <;> simp
  | a :: b :: t =>
    have ih := dyckRunCount_eq_two_mul_peaks_add (l := b :: t) (List.cons_ne_nil b t)
    rw [dyckRunCount_cons_cons, ih, card_filter_listPeak_cons_cons, List.getLast?_cons_cons,
      List.head?_cons, List.head?_cons]
    cases a <;> cases b <;> simp <;> omega

/-- **Peak count of a symmetrized Dyck prefix**: for every Dyck prefix `l`, the peak count of
`symmetricOfPrefix l hl` equals `dyckRunCount l`. -/
theorem card_peakFinset_symmetricOfPrefix (l : List DyckStep) (hl : IsDyckPrefix l) :
    (symmetricOfPrefix l hl).peakFinset.card = dyckRunCount l := by
  by_cases hne : l = []
  · subst hne
    have h0 : symmetricOfPrefix [] hl = 0 := by
      apply DyckWord.ext; rw [toList_symmetricOfPrefix, toList_eq_nil.mpr rfl]; simp
    rw [h0, peakFinset_zero, Finset.card_empty, dyckRunCount_nil]
  · set p := symmetricOfPrefix l hl
    have hsym : p.IsSymmetric := isSymmetric_symmetricOfPrefix l hl
    have hsemi : p.semilength = l.length := semilength_symmetricOfPrefix l hl
    have hlen_pos : 0 < l.length := List.length_pos_of_ne_nil hne
    have hhead : l.head? = some U := head?_eq_some_U_of_isDyckPrefix hl hne
    have hrun := dyckRunCount_eq_two_mul_peaks_add hne
    rw [hhead] at hrun
    simp only [Option.some.injEq, reduceCtorEq, ↓reduceIte, add_zero] at hrun
    let A := p.peakFinset.filter (· < l.length - 1)
    let B := p.peakFinset.filter (· = l.length - 1)
    let C := p.peakFinset.filter (l.length ≤ ·)
    have hAB : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hAC : Disjoint A C := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hBC : Disjoint B C := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hunion : p.peakFinset = A ∪ B ∪ C := by
      ext k; simp only [A, B, C, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun hk ↦ ?_, fun h ↦ by rcases h with (⟨hk, _⟩ | ⟨hk, _⟩) | ⟨hk, _⟩ <;> exact hk⟩
      rcases lt_trichotomy k (l.length - 1) with h1 | h2 | h3
      · exact Or.inl (Or.inl ⟨hk, h1⟩)
      · exact Or.inl (Or.inr ⟨hk, h2⟩)
      · exact Or.inr ⟨hk, by omega⟩
    have hp_list : p.toList = l ++ l.reverse.map PaperLib.DyckStep.flip :=
      toList_symmetricOfPrefix l hl
    have hA_eq : A = (Finset.range l.length).filter
        (fun k ↦ l[k]? = some U ∧ l[k + 1]? = some D) := by
      ext k; simp only [A, Finset.mem_filter, mem_peakFinset, isPeak_def, hp_list, Finset.mem_range]
      refine ⟨fun ⟨⟨h1, h2⟩, hk⟩ ↦ ?_, fun ⟨_, h1, h2⟩ ↦ ?_⟩
      · rw [List.getElem?_append_left (by omega)] at h1 h2; exact ⟨by omega, h1, h2⟩
      · have hk1 : k + 1 < l.length := by
          by_contra! hge; rw [List.getElem?_eq_none hge] at h2; cases h2
        rw [List.getElem?_append_left (by omega), List.getElem?_append_left hk1]
        exact ⟨⟨h1, h2⟩, by omega⟩
    have hB_eq : B.card = if l.getLast? = some U then 1 else 0 := by
      have hlast_opt : l.getLast? = some (l.getLast hne) := List.getLast?_eq_getLast_of_ne_nil hne
      have hmemB : l.length - 1 ∈ p.peakFinset ↔ l.getLast hne = U := by
        rw [mem_peakFinset, isPeak_def, hp_list]
        have hlast_idx : (l ++ l.reverse.map PaperLib.DyckStep.flip)[l.length - 1]? =
            some (l.getLast hne) := by
          rw [List.getElem?_append_left (by omega),
            List.getElem?_eq_getElem (Nat.sub_lt hlen_pos one_pos), ← List.getLast_eq_getElem hne]
        have hmid_idx : (l ++ l.reverse.map PaperLib.DyckStep.flip)[l.length - 1 + 1]? =
            some (PaperLib.DyckStep.flip (l.getLast hne)) := by
          rw [show l.length - 1 + 1 = l.length by omega, List.getElem?_append_right le_rfl,
            Nat.sub_self]
          conv_lhs => rw [← List.dropLast_append_getLast hne]
          simp
        rw [hlast_idx, hmid_idx]
        cases l.getLast hne <;> simp [PaperLib.DyckStep.flip_U, PaperLib.DyckStep.flip_D]
      rw [hlast_opt]
      by_cases hU : l.getLast hne = U
      · have hB1 : B = {l.length - 1} := by
          ext k; simp only [B, Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ by subst h; exact ⟨hmemB.mpr hU, rfl⟩⟩
        simp [hU, hB1]
      · have hD : l.getLast hne = D := (DyckStep.dichotomy _).resolve_left hU
        have hB0 : B = ∅ := by
          ext k; simp only [B, Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨hk, rfl⟩; exact hU (hmemB.mp hk)
        simp [hD, hB0]
    have hreflect_pk : ∀ {k}, k + 1 < 2 * l.length →
        p.IsPeak k → p.IsPeak (2 * l.length - 2 - k) := by
      intro k hk hpk
      have h' : (PaperLib.DyckWord.reflect p).IsPeak (2 * l.length - 2 - k) := by
        rw [isPeak_reflect_iff p (by rw [hsemi]; omega), hsemi,
          show 2 * l.length - 2 - (2 * l.length - 2 - k) = k by omega]
        exact hpk
      rwa [hsym] at h'
    have hAC_card : C.card = A.card := by
      refine Finset.card_nbij' (fun k ↦ 2 * l.length - 2 - k)
        (fun k ↦ 2 * l.length - 2 - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [C, A, Finset.mem_coe, Finset.mem_filter, mem_peakFinset] at hk ⊢
        have hlt : k + 1 < 2 * l.length := by simpa [hsemi] using hk.1.add_one_lt_two_mul_semilength
        exact ⟨hreflect_pk hlt hk.1, by omega⟩
      · intro k hk; simp only [A, C, Finset.mem_coe, Finset.mem_filter, mem_peakFinset] at hk ⊢
        exact ⟨hreflect_pk (by omega) hk.1, by omega⟩
      · intro k hk; simp only [C, Finset.mem_coe, Finset.mem_filter, mem_peakFinset] at hk
        have hlt : k + 1 < 2 * l.length := by simpa [hsemi] using hk.1.add_one_lt_two_mul_semilength
        dsimp only; omega
      · intro k hk; simp only [A, Finset.mem_coe, Finset.mem_filter] at hk; dsimp only; omega
    rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
      Finset.card_union_of_disjoint hAB, hAC_card, hB_eq, hA_eq]
    omega

/-- For every symmetric Dyck word `p`, `p.peakFinset.card` equals `dyckRunCount` of its
half-length prefix `p.toList.take p.semilength`. -/
theorem peakFinset_card_eq_dyckRunCount_take_semilength {p : DyckWord} (hp : p.IsSymmetric) :
    p.peakFinset.card = dyckRunCount (p.toList.take p.semilength) := by
  have hp_eq : symmetricOfPrefix (p.toList.take p.semilength) (isDyckPrefix_take_semilength p) =
      p :=
    congrArg Subtype.val ((symmetricDyckEquivPrefix p.semilength).left_inv ⟨p, rfl, hp⟩)
  conv_lhs => rw [← hp_eq]
  exact card_peakFinset_symmetricOfPrefix (p.toList.take p.semilength)
    (isDyckPrefix_take_semilength p)

/-- Positive witness for `IsSymmetric` at semilength `3`: `UUUDDD` is symmetric. -/
theorem exists_isSymmetric_three : ∃ p : DyckWord, p.semilength = 3 ∧ p.IsSymmetric :=
  ⟨nest (nest (nest 0)), by simp, by simp⟩

/-- Negative witness for `IsSymmetric` at semilength `3`: `UUDDUD` is not symmetric. -/
theorem exists_not_isSymmetric_three : ∃ p : DyckWord, p.semilength = 3 ∧ ¬ p.IsSymmetric := by
  refine ⟨nest (nest 0) + nest 0, by simp, fun h ↦ ?_⟩
  rw [isSymmetric_iff_rev_map_flip] at h
  have hlist : (nest (nest 0) + nest 0).toList = [U, U, D, D, U, D] := rfl
  rw [hlist] at h
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, PaperLib.DyckStep.flip_U, PaperLib.DyckStep.flip_D] at h
  exact absurd h (by decide)

/-- Positive witness for `IsDyckPrefix` of length `3`: `[U, U, D]` is a Dyck prefix. -/
theorem exists_isDyckPrefix_three : ∃ l : List DyckStep, l.length = 3 ∧ IsDyckPrefix l :=
  ⟨[U, U, D], rfl, by decide⟩

/-- Negative witness for `IsDyckPrefix` of length `3`: `[U, D, D]` starts with `U` yet is not a
Dyck prefix. -/
theorem exists_not_isDyckPrefix_three : ∃ l : List DyckStep, l.length = 3 ∧ ¬ IsDyckPrefix l :=
  ⟨[U, D, D], rfl, by decide⟩

end SymmetricAndPrefix

end DyckWord
