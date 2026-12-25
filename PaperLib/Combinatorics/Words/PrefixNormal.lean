module

public import Mathlib.Data.List.Palindrome
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Infix

/-!
# Binary Prefix-Normal and Suffix-Normal Words

This module develops the foundational theory of prefix-normal and suffix-normal finite binary
words over `Fin 2`, together with the general maximum-factor, prefix, and suffix letter-count
functions on finite lists `List α`.

## Main declarations

- `List.maxFactorCount`, `List.prefCount`, `List.suffCount`: maximum count of a letter `a` in any
  length-`k` contiguous factor, length-`k` prefix, and length-`k` suffix of `w : List α`.
- `List.maxOnes`, `List.prefOnes`, `List.suffOnes`: specialization to occurrences of `1 : Fin 2`.
- `List.IsPrefixNormal`, `List.IsSuffixNormal`, `List.PrefixNormalEquiv`: prefix normality,
  suffix normality, and prefix-normal equivalence on binary words.
- `List.prefixNormalForm`, `List.suffixNormalForm`: canonical prefix-normal and suffix-normal
  representatives in each prefix-normal equivalence class, with existence and uniqueness theorems.

## References

* Pamela Fleischmann, Mitja Kulczynski, Dirk Nowotka, Danny Bøgsted Poulsen, *On Collapsing
  Prefix Normal Words*, arXiv:1905.11847 (2019) (source licensed under CC BY 4.0).
-/

public section

namespace List

section InfixSlice

variable {α : Type*}

/-- Every length-`k` slice `(w.drop i).take k` with `i + k ≤ w.length` is a length-`k` factor
of `w`. -/
private lemma drop_take_infix_of_le {w : List α} {i k : ℕ} (hik : i + k ≤ w.length) :
    (w.drop i).take k <:+: w ∧ ((w.drop i).take k).length = k := by
  refine ⟨?_, by simp; omega⟩
  refine ⟨w.take i, w.drop (i + k), ?_⟩
  have hd : w.drop (i + k) = (w.drop i).drop k := by
    rw [List.drop_drop, Nat.add_comm]
  rw [List.append_assoc, hd, List.take_append_drop, List.take_append_drop]

/-- A word `u` is a contiguous factor of `w` of length `k` if and only if `u = (w.drop i).take k`
for some `i < w.length + 1 - k`. -/
lemma infix_and_length_iff_exists_drop_take {u w : List α} {k : ℕ} (hk : k ≤ w.length) :
    (u <:+: w ∧ u.length = k) ↔ ∃ i ∈ Finset.range (w.length + 1 - k), (w.drop i).take k = u := by
  constructor
  · rintro ⟨⟨s, t, rfl⟩, rfl⟩
    refine ⟨s.length, Finset.mem_range.mpr (by simp; omega), ?_⟩
    simp [List.append_assoc]
  · rintro ⟨i, hi, rfl⟩
    have hik : i + k ≤ w.length := by
      rw [Finset.mem_range] at hi
      omega
    exact drop_take_infix_of_le hik

end InfixSlice

section LetterCounts

variable {α : Type*} [DecidableEq α]

private theorem foldl_factorCount (a : α) (w : List α) (acc : ℕ) :
    w.foldl (fun n x ↦ n + if x == a then 1 else 0) acc = acc + w.count a := by
  induction w generalizing acc with
  | nil => simp
  | cons x w ih =>
    rw [List.foldl_cons, ih, List.count_cons]
    omega

private theorem foldl_reverseCounts (a : α) (w : List α) (init : ℕ) (acc : List ℕ) :
    (w.foldl (fun (p : ℕ × List ℕ) x ↦
      let n := p.1 + if x == a then 1 else 0
      (n, n :: p.2)) (init, init :: acc)).2.reverse =
      acc.reverse ++ w.scanl (fun n x ↦ n + if x == a then 1 else 0) init := by
  induction w generalizing init acc with
  | nil => simp
  | cons x w ih =>
    simp only [List.foldl_cons]
    rw [ih]
    simp only [List.reverse_cons, List.scanl_cons, List.append_assoc, List.singleton_append]

private theorem factorPrefixCounts_getD (a : α) (w : List α) (i : ℕ) (hi : i ≤ w.length) :
    ((w.foldl (fun (p : ℕ × List ℕ) x ↦
      let n := p.1 + if x == a then 1 else 0
      (n, n :: p.2)) (0, [0])).2.reverse.toArray)[i]?.getD 0 =
      (w.take i).count a := by
  have h := foldl_reverseCounts a w 0 []
  simp only [List.reverse_nil, List.nil_append] at h
  rw [h, List.getElem?_toArray, List.getElem?_scanl, ite_eq_left hi, Option.getD_some,
    foldl_factorCount, zero_add]

/-- Maximum number of occurrences of `a` in any length-`k` contiguous factor of `w`
(totalized to `0` when `w.length < k`). Compute a prefix count array once and obtain each window
count by subtracting the counts at its two endpoints. -/
@[expose] def maxFactorCount (a : α) (w : List α) (k : ℕ) : ℕ :=
  if w.length < k then 0 else
    let counts : Array ℕ := (w.foldl (fun (p : ℕ × List ℕ) x ↦
      let n := p.1 + if x == a then 1 else 0
      (n, n :: p.2)) (0, [0])).2.reverse.toArray
    (Finset.range (w.length + 1 - k)).sup fun i ↦
      counts[i + k]?.getD 0 - counts[i]?.getD 0

lemma maxFactorCount_def (a : α) (w : List α) (k : ℕ) :
    maxFactorCount a w k =
      (Finset.range (w.length + 1 - k)).sup fun i ↦ ((w.drop i).take k).count a := by
  by_cases h : w.length < k
  · rw [maxFactorCount, ite_eq_left h]
    have hzero : w.length + 1 - k = 0 := by omega
    simp [hzero]
  · rw [maxFactorCount, ite_eq_right h]
    refine Finset.sup_congr rfl ?_
    intro i hi
    have hlen : i + k ≤ w.length := by
      rw [Finset.mem_range] at hi
      omega
    rw [factorPrefixCounts_getD a w (i + k) hlen, factorPrefixCounts_getD a w i (by omega),
      List.take_add, List.count_append, Nat.add_sub_cancel_left]

/-- Number of occurrences of `a` in the length-`k` prefix of `w`. -/
@[expose] def prefCount (a : α) (w : List α) (k : ℕ) : ℕ :=
  (w.take k).count a

lemma prefCount_def (a : α) (w : List α) (k : ℕ) :
    prefCount a w k = (w.take k).count a := rfl

/-- Number of occurrences of `a` in the length-`k` suffix of `w`. -/
@[expose] def suffCount (a : α) (w : List α) (k : ℕ) : ℕ :=
  (w.drop (w.length - k)).count a

lemma suffCount_def (a : α) (w : List α) (k : ℕ) :
    suffCount a w k = (w.drop (w.length - k)).count a := rfl

@[simp] lemma maxFactorCount_zero (a : α) (w : List α) :
    maxFactorCount a w 0 = 0 := by
  rw [maxFactorCount_def]
  exact Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ ↦ by simp)

lemma maxFactorCount_eq_zero_of_lt (a : α) {w : List α} {k : ℕ} (hk : w.length < k) :
    maxFactorCount a w k = 0 := by
  have h0 : w.length + 1 - k = 0 := by omega
  simp [maxFactorCount_def, h0]

@[simp] lemma prefCount_zero (a : α) (w : List α) : prefCount a w 0 = 0 := by
  simp [prefCount_def]

@[simp] lemma suffCount_zero (a : α) (w : List α) : suffCount a w 0 = 0 := by
  simp [suffCount_def]

@[simp] lemma prefCount_of_le {a : α} {w : List α} {k : ℕ} (hk : w.length ≤ k) :
    prefCount a w k = w.count a := by
  simp [prefCount_def, List.take_of_length_le hk]

@[simp] lemma suffCount_of_le {a : α} {w : List α} {k : ℕ} (hk : w.length ≤ k) :
    suffCount a w k = w.count a := by
  have h0 : w.length - k = 0 := by omega
  simp [suffCount_def, h0]

lemma prefCount_nil (a : α) (k : ℕ) : prefCount a [] k = 0 := by
  simp

lemma suffCount_nil (a : α) (k : ℕ) : suffCount a [] k = 0 := by
  simp

@[simp] lemma maxFactorCount_nil (a : α) (k : ℕ) : maxFactorCount a [] k = 0 := by
  rcases k with _ | k
  · simp
  · exact maxFactorCount_eq_zero_of_lt a (by simp)

/-- Reversal symmetry between suffix counts and prefix counts. -/
theorem suffCount_eq_prefCount_reverse (a : α) (w : List α) (k : ℕ) :
    suffCount a w k = prefCount a w.reverse k := by
  rw [suffCount_def, prefCount_def, List.take_reverse, List.count_reverse]

/-- Reversal symmetry between prefix counts and suffix counts. -/
theorem prefCount_eq_suffCount_reverse (a : α) (w : List α) (k : ℕ) :
    prefCount a w k = suffCount a w.reverse k := by
  simpa using (suffCount_eq_prefCount_reverse a w.reverse k).symm

/-- Upper bound characterization of `List.maxFactorCount` over all length-`k` factors. -/
theorem maxFactorCount_le_iff {a : α} {w : List α} {k m : ℕ} (hk : k ≤ w.length) :
    maxFactorCount a w k ≤ m ↔ ∀ u : List α, u <:+: w → u.length = k → u.count a ≤ m := by
  rw [maxFactorCount_def, Finset.sup_le_iff]
  constructor
  · intro h u hu hul
    obtain ⟨i, hi, rfl⟩ := (infix_and_length_iff_exists_drop_take hk).mp ⟨hu, hul⟩
    exact h i hi
  · intro h i hi
    obtain ⟨hinf, hlen⟩ := (infix_and_length_iff_exists_drop_take hk).mpr ⟨i, hi, rfl⟩
    exact h _ hinf hlen

/-- Every contiguous factor `u <:+: w` has at most `maxFactorCount a w u.length` copies of `a`. -/
theorem infix_count_le_maxFactorCount (a : α) {u w : List α} (hu : u <:+: w) :
    u.count a ≤ maxFactorCount a w u.length :=
  (maxFactorCount_le_iff hu.length_le).mp le_rfl u hu rfl

/-- When `k ≤ w.length`, `maxFactorCount a w k` is attained by some length-`k` factor of `w`. -/
theorem exists_infix_count_eq_maxFactorCount (a : α) {w : List α} {k : ℕ} (hk : k ≤ w.length) :
    ∃ u : List α, u <:+: w ∧ u.length = k ∧ u.count a = maxFactorCount a w k := by
  have hne : (Finset.range (w.length + 1 - k)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨i, hi, hsup⟩ :=
    Finset.exists_mem_eq_sup (Finset.range (w.length + 1 - k)) hne
      (fun i ↦ ((w.drop i).take k).count a)
  obtain ⟨hinf, hlen⟩ := (infix_and_length_iff_exists_drop_take hk).mpr ⟨i, hi, rfl⟩
  exact ⟨(w.drop i).take k, hinf, hlen,
    hsup.symm.trans (maxFactorCount_def a w k).symm⟩

/-- Prefix letter counts never exceed maximum factor letter counts. -/
theorem prefCount_le_maxFactorCount (a : α) {w : List α} {k : ℕ} (hk : k ≤ w.length) :
    prefCount a w k ≤ maxFactorCount a w k := by
  rw [prefCount_def]
  have h := infix_count_le_maxFactorCount a (List.take_prefix k w).isInfix
  simpa [List.length_take_of_le hk] using h

/-- Suffix letter counts never exceed maximum factor letter counts. -/
theorem suffCount_le_maxFactorCount (a : α) {w : List α} {k : ℕ} (hk : k ≤ w.length) :
    suffCount a w k ≤ maxFactorCount a w k := by
  rw [suffCount_def]
  have h := infix_count_le_maxFactorCount a (List.drop_suffix (w.length - k) w).isInfix
  have hlen : (w.drop (w.length - k)).length = k := by simp; omega
  simpa [hlen] using h

/-- Reversal preserves `List.maxFactorCount`. -/
@[simp] theorem maxFactorCount_reverse (a : α) (w : List α) (k : ℕ) :
    maxFactorCount a w.reverse k = maxFactorCount a w k := by
  by_cases hk : k ≤ w.length
  · have hkr : k ≤ w.reverse.length := by simpa using hk
    apply le_antisymm
    · rw [maxFactorCount_le_iff hkr]
      intro u hu hul
      have hur : u.reverse <:+: w := by simpa using List.IsInfix.reverse hu
      simpa [List.count_reverse, hul] using infix_count_le_maxFactorCount a hur
    · rw [maxFactorCount_le_iff hk]
      intro u hu hul
      have hur : u.reverse <:+: w.reverse := List.IsInfix.reverse hu
      simpa [List.count_reverse, hul] using infix_count_le_maxFactorCount a hur
  · have hlt : w.length < k := Nat.lt_of_not_le hk
    have hltr : w.reverse.length < k := by simpa using hlt
    rw [maxFactorCount_eq_zero_of_lt a hltr, maxFactorCount_eq_zero_of_lt a hlt]

/-- At full word length `w.length`, `maxFactorCount a w w.length` equals `w.count a`. -/
@[simp] theorem maxFactorCount_length (a : α) (w : List α) :
    maxFactorCount a w w.length = w.count a := by
  apply le_antisymm
  · rw [maxFactorCount_le_iff le_rfl]
    intro u hu hul
    rw [List.IsInfix.eq_of_length hu hul]
  · exact infix_count_le_maxFactorCount a List.infix_rfl

/-- `List.maxFactorCount` is monotone on `[0, w.length]`. -/
theorem maxFactorCount_mono (a : α) {w : List α} {k₁ k₂ : ℕ}
    (h₁₂ : k₁ ≤ k₂) (h₂ : k₂ ≤ w.length) :
    maxFactorCount a w k₁ ≤ maxFactorCount a w k₂ := by
  obtain ⟨u, ⟨s, t, hst⟩, hul, huc⟩ :=
    exists_infix_count_eq_maxFactorCount a (le_trans h₁₂ h₂)
  rw [← huc]
  have hstlen : s.length + t.length = w.length - k₁ := by
    have := congrArg List.length hst
    simp only [List.length_append, hul] at this
    omega
  let d₁ : ℕ := min s.length (k₂ - k₁)
  let d₂ : ℕ := k₂ - k₁ - d₁
  have hd₁ : d₁ ≤ s.length := min_le_left _ _
  have hd₂ : d₂ ≤ t.length := by dsimp [d₂, d₁]; omega
  let s' := s.drop (s.length - d₁)
  let t' := t.take d₂
  let u' := s' ++ u ++ t'
  have hs't' : u' <:+: w := by
    refine ⟨s.take (s.length - d₁), t.drop d₂, ?_⟩
    rw [← hst]
    simp only [u', s', t', List.append_assoc]
    rw [← List.append_assoc (s.take (s.length - d₁)), List.take_append_drop, List.take_append_drop]
  have hu'len : u'.length = k₂ := by
    have hs' : s'.length = d₁ := by dsimp [s']; rw [List.length_drop]; omega
    have ht' : t'.length = d₂ := by dsimp [t']; rw [List.length_take_of_le hd₂]
    simp only [u', List.length_append, hs', hul, ht']
    dsimp [d₂, d₁]
    omega
  have hle : u.count a ≤ u'.count a := by
    simp only [u', List.count_append]
    omega
  exact le_trans hle (hu'len ▸ infix_count_le_maxFactorCount a hs't')

/-- Subadditivity of `List.maxFactorCount` within `[0, w.length]`. -/
theorem maxFactorCount_subadditive (a : α) {w : List α} {k₁ k₂ : ℕ}
    (hk : k₁ + k₂ ≤ w.length) :
    maxFactorCount a w (k₁ + k₂) ≤ maxFactorCount a w k₁ + maxFactorCount a w k₂ := by
  obtain ⟨u, hu, hul, huc⟩ := exists_infix_count_eq_maxFactorCount a hk
  rw [← huc]
  have hsplit : u.take k₁ ++ u.drop k₁ = u := List.take_append_drop k₁ u
  have h1 : (u.take k₁).count a ≤ maxFactorCount a w k₁ := by
    have hinf : u.take k₁ <:+: w := (List.take_prefix k₁ u).isInfix.trans hu
    have hlen : (u.take k₁).length = k₁ := List.length_take_of_le (by omega)
    simpa [hlen] using infix_count_le_maxFactorCount a hinf
  have h2 : (u.drop k₁).count a ≤ maxFactorCount a w k₂ := by
    have hinf : u.drop k₁ <:+: w := (List.drop_suffix k₁ u).isInfix.trans hu
    have hlen : (u.drop k₁).length = k₂ := by simp [hul]
    simpa [hlen] using infix_count_le_maxFactorCount a hinf
  calc u.count a
      = (u.take k₁ ++ u.drop k₁).count a := by rw [hsplit]
    _ = (u.take k₁).count a + (u.drop k₁).count a := List.count_append
    _ ≤ maxFactorCount a w k₁ + maxFactorCount a w k₂ := Nat.add_le_add h1 h2

lemma maxFactorCount_one_le (a : α) (w : List α) : maxFactorCount a w 1 ≤ 1 := by
  by_cases hw : 1 ≤ w.length
  · rw [maxFactorCount_le_iff hw]
    intro u _ hul
    exact (List.count_le_length).trans_eq hul
  · rw [maxFactorCount_eq_zero_of_lt a (by omega)]
    omega

/-- Adding `1` to the factor length increases `maxFactorCount` by at most `1`. -/
theorem maxFactorCount_le_add_one (a : α) (w : List α) (k : ℕ) :
    maxFactorCount a w (k + 1) ≤ maxFactorCount a w k + 1 := by
  by_cases hk : k + 1 ≤ w.length
  · exact (maxFactorCount_subadditive a hk).trans
      (Nat.add_le_add_left (maxFactorCount_one_le a w) _)
  · rw [maxFactorCount_eq_zero_of_lt a (by omega)]
    omega

/-- Prefix-suffix partition identity for letter counts. -/
theorem prefCount_add_suffCount_sub (a : α) (w : List α) {k : ℕ} (hk : k ≤ w.length) :
    prefCount a w k + suffCount a w (w.length - k) = w.count a := by
  rw [prefCount_def, suffCount_def]
  have hsub : w.length - (w.length - k) = k := by omega
  rw [hsub, ← List.count_append, List.take_append_drop]

/-- Monotonicity of `List.prefCount`. -/
theorem prefCount_mono (a : α) (w : List α) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    prefCount a w k₁ ≤ prefCount a w k₂ := by
  rw [prefCount_def, prefCount_def]
  have hp : w.take k₁ <+: w.take k₂ := by
    have heq : (w.take k₂).take k₁ = w.take k₁ := by
      rw [List.take_take, Nat.min_eq_left h]
    exact heq ▸ List.take_prefix k₁ (w.take k₂)
  exact hp.sublist.count_le a

/-- Unit-step bound for `List.prefCount`. -/
theorem prefCount_succ_le (a : α) (w : List α) (k : ℕ) :
    prefCount a w (k + 1) ≤ prefCount a w k + 1 := by
  by_cases hk : k < w.length
  · rw [prefCount_def, prefCount_def, List.take_succ_eq_append_getElem hk, List.count_append,
      List.count_singleton]
    split_ifs <;> omega
  · have hle : w.length ≤ k := Nat.le_of_not_lt hk
    rw [prefCount_of_le (by omega), prefCount_of_le hle]
    omega

/-- Monotonicity of `List.suffCount`. -/
theorem suffCount_mono (a : α) (w : List α) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    suffCount a w k₁ ≤ suffCount a w k₂ := by
  rw [suffCount_eq_prefCount_reverse, suffCount_eq_prefCount_reverse]
  exact prefCount_mono a w.reverse h

/-- Unit-step bound for `List.suffCount`. -/
theorem suffCount_succ_le (a : α) (w : List α) (k : ℕ) :
    suffCount a w (k + 1) ≤ suffCount a w k + 1 := by
  rw [suffCount_eq_prefCount_reverse, suffCount_eq_prefCount_reverse]
  exact prefCount_succ_le a w.reverse k

/-- Exact step formula for `prefCount` at `k + 1 ≤ w.length`. -/
lemma prefCount_succ_of_lt (a : α) {w : List α} {k : ℕ} (hk : k < w.length) :
    prefCount a w (k + 1) = prefCount a w k + if w[k] = a then 1 else 0 := by
  rw [prefCount_def, prefCount_def, List.take_succ_eq_append_getElem hk, List.count_append,
    List.count_singleton]
  by_cases h : w[k] = a <;> simp [h]

end LetterCounts

section BinaryPrefixNormal

/-- Maximum number of `1 : Fin 2` occurrences in any length-`k` factor of `w`. -/
@[expose] def maxOnes (w : List (Fin 2)) (k : ℕ) : ℕ :=
  maxFactorCount 1 w k

lemma maxOnes_def (w : List (Fin 2)) (k : ℕ) : maxOnes w k = maxFactorCount 1 w k := rfl

/-- Number of `1 : Fin 2` occurrences in the length-`k` prefix of `w`. -/
@[expose] def prefOnes (w : List (Fin 2)) (k : ℕ) : ℕ :=
  prefCount 1 w k

lemma prefOnes_def (w : List (Fin 2)) (k : ℕ) : prefOnes w k = prefCount 1 w k := rfl

/-- Number of `1 : Fin 2` occurrences in the length-`k` suffix of `w`. -/
@[expose] def suffOnes (w : List (Fin 2)) (k : ℕ) : ℕ :=
  suffCount 1 w k

lemma suffOnes_def (w : List (Fin 2)) (k : ℕ) : suffOnes w k = suffCount 1 w k := rfl

@[simp] lemma maxOnes_zero (w : List (Fin 2)) : maxOnes w 0 = 0 :=
  maxFactorCount_zero 1 w

@[simp] lemma prefOnes_zero (w : List (Fin 2)) : prefOnes w 0 = 0 :=
  prefCount_zero 1 w

@[simp] lemma suffOnes_zero (w : List (Fin 2)) : suffOnes w 0 = 0 :=
  suffCount_zero 1 w

@[simp] lemma maxOnes_length (w : List (Fin 2)) : maxOnes w w.length = w.count 1 :=
  maxFactorCount_length 1 w

@[simp] lemma prefOnes_of_le {w : List (Fin 2)} {k : ℕ} (hk : w.length ≤ k) :
    prefOnes w k = w.count 1 :=
  prefCount_of_le hk

@[simp] lemma suffOnes_of_le {w : List (Fin 2)} {k : ℕ} (hk : w.length ≤ k) :
    suffOnes w k = w.count 1 :=
  suffCount_of_le hk

@[simp] lemma maxOnes_reverse (w : List (Fin 2)) (k : ℕ) :
    maxOnes w.reverse k = maxOnes w k :=
  maxFactorCount_reverse 1 w k

/-- Reversal symmetry between binary suffix-ones and prefix-ones counts. -/
theorem suffOnes_eq_prefOnes_reverse (w : List (Fin 2)) (k : ℕ) :
    suffOnes w k = prefOnes w.reverse k :=
  suffCount_eq_prefCount_reverse 1 w k

/-- Reversal symmetry between binary prefix-ones and suffix-ones counts. -/
theorem prefOnes_eq_suffOnes_reverse (w : List (Fin 2)) (k : ℕ) :
    prefOnes w k = suffOnes w.reverse k :=
  prefCount_eq_suffCount_reverse 1 w k

lemma prefOnes_le_maxOnes {w : List (Fin 2)} {k : ℕ} (hk : k ≤ w.length) :
    prefOnes w k ≤ maxOnes w k :=
  prefCount_le_maxFactorCount 1 hk

lemma suffOnes_le_maxOnes {w : List (Fin 2)} {k : ℕ} (hk : k ≤ w.length) :
    suffOnes w k ≤ maxOnes w k :=
  suffCount_le_maxFactorCount 1 hk

/-- A binary word `w` is uniquely determined by its length and its `prefOnes` function. -/
theorem eq_of_prefOnes_eq {u v : List (Fin 2)} (hlen : u.length = v.length)
    (hp : ∀ k ≤ u.length, u.prefOnes k = v.prefOnes k) : u = v := by
  refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
  have hp₁ := hp i (Nat.le_of_lt hi₁)
  have hp₂ := hp (i + 1) hi₁
  rw [prefOnes_def, prefOnes_def, prefCount_succ_of_lt 1 hi₁,
    prefCount_succ_of_lt 1 hi₂] at hp₂
  rw [prefOnes_def, prefOnes_def] at hp₁
  have h1 : (if u[i] = (1 : Fin 2) then 1 else 0) = if v[i] = (1 : Fin 2) then 1 else 0 := by
    omega
  by_cases hu : u[i] = 1 <;> by_cases hv : v[i] = 1
  · exact hu.trans hv.symm
  · simp [hu, hv] at h1
  · simp [hu, hv] at h1
  · exact Fin.ext (by
      have h1u := u[i].isLt
      have h1v := v[i].isLt
      simp [Fin.ext_iff] at hu hv; omega)

/-- A binary word `w` is *prefix normal* if every prefix achieves the maximum number of `1`s among
all factors of the same length. -/
@[expose] def IsPrefixNormal (w : List (Fin 2)) : Prop :=
  ∀ k ≤ w.length, w.maxOnes k = w.prefOnes k

lemma isPrefixNormal_def (w : List (Fin 2)) :
    IsPrefixNormal w = ∀ k ≤ w.length, w.maxOnes k = w.prefOnes k := rfl

/-- Decidability of `List.IsPrefixNormal` by bounded quantification over factor lengths. -/
instance instDecidableIsPrefixNormal (w : List (Fin 2)) : Decidable w.IsPrefixNormal :=
  Nat.decidableBallLE w.length fun k _ ↦ w.maxOnes k = w.prefOnes k

/-- A binary word `w` is *suffix normal* if every suffix achieves the maximum number of `1`s among
all factors of the same length. -/
@[expose] def IsSuffixNormal (w : List (Fin 2)) : Prop :=
  ∀ k ≤ w.length, w.maxOnes k = w.suffOnes k

lemma isSuffixNormal_def (w : List (Fin 2)) :
    IsSuffixNormal w = ∀ k ≤ w.length, w.maxOnes k = w.suffOnes k := rfl

/-- Decidability of `List.IsSuffixNormal` by bounded quantification over factor lengths. -/
instance instDecidableIsSuffixNormal (w : List (Fin 2)) : Decidable w.IsSuffixNormal :=
  Nat.decidableBallLE w.length fun k _ ↦ w.maxOnes k = w.suffOnes k

/-- Two binary words `u` and `v` are *prefix-normal equivalent* (`u ≡_n v`) if they have the same
length and identical maximum-ones functions. -/
@[expose] def PrefixNormalEquiv (u v : List (Fin 2)) : Prop :=
  u.length = v.length ∧ ∀ k ≤ u.length, u.maxOnes k = v.maxOnes k

lemma prefixNormalEquiv_def (u v : List (Fin 2)) :
    PrefixNormalEquiv u v = (u.length = v.length ∧ ∀ k ≤ u.length, u.maxOnes k = v.maxOnes k) :=
  rfl

/-- Decidability of `List.PrefixNormalEquiv` by comparing lengths and bounded factor counts. -/
instance instDecidablePrefixNormalEquiv (u v : List (Fin 2)) :
    Decidable (PrefixNormalEquiv u v) :=
  inferInstanceAs (Decidable (u.length = v.length ∧ ∀ k ≤ u.length, u.maxOnes k = v.maxOnes k))

/-- Reflexivity of `List.PrefixNormalEquiv`. -/
theorem prefixNormalEquiv_refl (w : List (Fin 2)) : PrefixNormalEquiv w w :=
  ⟨rfl, fun _ _ ↦ rfl⟩

/-- Symmetry of `List.PrefixNormalEquiv`. -/
theorem prefixNormalEquiv_symm {u v : List (Fin 2)} (h : PrefixNormalEquiv u v) :
    PrefixNormalEquiv v u :=
  ⟨h.1.symm, fun k hk ↦ (h.2 k (h.1 ▸ hk)).symm⟩

/-- Transitivity of `List.PrefixNormalEquiv`. -/
theorem prefixNormalEquiv_trans {u v w : List (Fin 2)}
    (huv : PrefixNormalEquiv u v) (hvw : PrefixNormalEquiv v w) :
    PrefixNormalEquiv u w :=
  ⟨huv.1.trans hvw.1, fun k hk ↦ (huv.2 k hk).trans (hvw.2 k (huv.1 ▸ hk))⟩

/-- `List.PrefixNormalEquiv` is an equivalence relation on `List (Fin 2)`. -/
theorem equivalence_prefixNormalEquiv : Equivalence PrefixNormalEquiv :=
  ⟨prefixNormalEquiv_refl, prefixNormalEquiv_symm, prefixNormalEquiv_trans⟩

/-- Every binary word is prefix-normal equivalent to its reversal. -/
@[simp] theorem prefixNormalEquiv_reverse (w : List (Fin 2)) :
    PrefixNormalEquiv w.reverse w :=
  ⟨w.length_reverse, fun k _ ↦ maxOnes_reverse w k⟩

/-- A reversed word `w.reverse` is prefix normal if and only if `w` is suffix normal. -/
@[simp] theorem isPrefixNormal_reverse_iff (w : List (Fin 2)) :
    w.reverse.IsPrefixNormal ↔ w.IsSuffixNormal := by
  simp only [isPrefixNormal_def, isSuffixNormal_def, List.length_reverse, maxOnes_reverse,
    suffOnes_eq_prefOnes_reverse]

/-- A reversed word `w.reverse` is suffix normal if and only if `w` is prefix normal. -/
@[simp] theorem isSuffixNormal_reverse_iff (w : List (Fin 2)) :
    w.reverse.IsSuffixNormal ↔ w.IsPrefixNormal := by
  simpa using (isPrefixNormal_reverse_iff w.reverse).symm

/-- Palindromes are prefix normal if and only if they are suffix normal. -/
theorem Palindrome.isPrefixNormal_iff_isSuffixNormal {w : List (Fin 2)} (hp : w.Palindrome) :
    w.IsPrefixNormal ↔ w.IsSuffixNormal := by
  have hr : w.reverse = w := hp.reverse_eq
  calc w.IsPrefixNormal
      ↔ w.reverse.IsPrefixNormal := by rw [hr]
    _ ↔ w.IsSuffixNormal := isPrefixNormal_reverse_iff w

/-- If `w` is prefix normal, its `maxOnes` function agrees with `prefOnes` on `[0, w.length]`. -/
lemma IsPrefixNormal.maxOnes_eq_prefOnes {w : List (Fin 2)} (hw : w.IsPrefixNormal)
    {k : ℕ} (hk : k ≤ w.length) : w.maxOnes k = w.prefOnes k :=
  hw k hk

/-- If `w` is suffix normal, its `maxOnes` function agrees with `suffOnes` on `[0, w.length]`. -/
lemma IsSuffixNormal.maxOnes_eq_suffOnes {w : List (Fin 2)} (hw : w.IsSuffixNormal)
    {k : ℕ} (hk : k ≤ w.length) : w.maxOnes k = w.suffOnes k :=
  hw k hk

/-- Two prefix-normal equivalent prefix-normal words are equal. -/
theorem eq_of_isPrefixNormal_of_prefixNormalEquiv {u v : List (Fin 2)}
    (hu : u.IsPrefixNormal) (hv : v.IsPrefixNormal) (heq : PrefixNormalEquiv u v) :
    u = v := by
  refine eq_of_prefOnes_eq heq.1 fun k hk ↦ ?_
  rw [← hu k hk, heq.2 k hk, hv k (heq.1 ▸ hk)]

/-- Two prefix-normal equivalent suffix-normal words are equal. -/
theorem eq_of_isSuffixNormal_of_prefixNormalEquiv {u v : List (Fin 2)}
    (hu : u.IsSuffixNormal) (hv : v.IsSuffixNormal) (heq : PrefixNormalEquiv u v) :
    u = v := by
  have hur : u.reverse.IsPrefixNormal := (isPrefixNormal_reverse_iff u).mpr hu
  have hvr : v.reverse.IsPrefixNormal := (isPrefixNormal_reverse_iff v).mpr hv
  have heqr : PrefixNormalEquiv u.reverse v.reverse := by
    refine ⟨by simpa using heq.1, fun k hk ↦ ?_⟩
    simpa [maxOnes_reverse] using heq.2 k (by simpa using hk)
  exact List.reverse_injective (eq_of_isPrefixNormal_of_prefixNormalEquiv hur hvr heqr)

/-- Canonical prefix-normal word constructed from the increments of `w.maxOnes`. -/
@[expose] def prefixNormalForm (w : List (Fin 2)) : List (Fin 2) :=
  List.ofFn fun i : Fin w.length ↦ if w.maxOnes i.val < w.maxOnes (i.val + 1) then 1 else 0

lemma prefixNormalForm_def (w : List (Fin 2)) :
    prefixNormalForm w =
      List.ofFn fun i : Fin w.length ↦ if w.maxOnes i.val < w.maxOnes (i.val + 1) then 1 else 0 :=
        rfl

/-- The canonical prefix-normal form has the same length as `w`. -/
@[simp] theorem prefixNormalForm_length (w : List (Fin 2)) :
    w.prefixNormalForm.length = w.length := by
  simp [prefixNormalForm_def]

/-- On `[0, w.length]`, the `prefOnes` function of `w.prefixNormalForm` equals `w.maxOnes`. -/
theorem prefOnes_prefixNormalForm (w : List (Fin 2)) {k : ℕ} (hk : k ≤ w.length) :
    w.prefixNormalForm.prefOnes k = w.maxOnes k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < w.prefixNormalForm.length := by
      rw [prefixNormalForm_length]
      omega
    rw [prefOnes_def, prefCount_succ_of_lt 1 hk_lt, ← prefOnes_def, ih (Nat.le_of_lt hk)]
    have hget : w.prefixNormalForm[k] =
        if w.maxOnes k < w.maxOnes (k + 1) then (1 : Fin 2) else 0 := by
      simp [prefixNormalForm_def]
    have hmono : w.maxOnes k ≤ w.maxOnes (k + 1) := maxFactorCount_mono 1 (Nat.le_succ k) hk
    have hstep : w.maxOnes (k + 1) ≤ w.maxOnes k + 1 := maxFactorCount_le_add_one 1 w k
    rw [hget]
    split_ifs <;> simp_all <;> omega

/-- On `[0, w.length]`, the `maxOnes` function of `w.prefixNormalForm` equals `w.maxOnes`. -/
theorem maxOnes_prefixNormalForm (w : List (Fin 2)) {k : ℕ} (hk : k ≤ w.length) :
    w.prefixNormalForm.maxOnes k = w.maxOnes k := by
  apply le_antisymm
  · have hk' : k ≤ w.prefixNormalForm.length := by simpa using hk
    rw [maxOnes_def, maxFactorCount_le_iff hk']
    intro u hu hul
    obtain ⟨i, hi, rfl⟩ := (infix_and_length_iff_exists_drop_take hk').mp ⟨hu, hul⟩
    have hik : i + k ≤ w.length := by
      rw [Finset.mem_range, prefixNormalForm_length] at hi
      omega
    have hinfix : ((w.prefixNormalForm.drop i).take k).length = k := by
      simp [prefixNormalForm_length]; omega
    have hcount :
        ((w.prefixNormalForm.drop i).take k).count 1 + w.prefixNormalForm.prefOnes i =
          w.prefixNormalForm.prefOnes (i + k) := by
      rw [prefOnes_def, prefOnes_def, prefCount_def, prefCount_def]
      have hsplit : w.prefixNormalForm.take (i + k) =
          w.prefixNormalForm.take i ++ (w.prefixNormalForm.drop i).take k := by
        rw [List.take_add]
      rw [hsplit, List.count_append, Nat.add_comm]
    rw [prefOnes_prefixNormalForm w (by omega), prefOnes_prefixNormalForm w hik] at hcount
    have hsub : w.maxOnes (i + k) ≤ w.maxOnes i + w.maxOnes k :=
      maxFactorCount_subadditive 1 hik
    omega
  · calc w.maxOnes k
        = w.prefixNormalForm.prefOnes k := (prefOnes_prefixNormalForm w hk).symm
      _ ≤ w.prefixNormalForm.maxOnes k := prefOnes_le_maxOnes (by simpa using hk)

/-- `prefixNormalForm w` is always prefix normal. -/
theorem isPrefixNormal_prefixNormalForm (w : List (Fin 2)) :
    w.prefixNormalForm.IsPrefixNormal := by
  intro k hk
  have hk' : k ≤ w.length := by simpa using hk
  rw [maxOnes_prefixNormalForm w hk', prefOnes_prefixNormalForm w hk']

/-- `prefixNormalForm w` is always prefix-normal equivalent to `w`. -/
theorem prefixNormalEquiv_prefixNormalForm (w : List (Fin 2)) :
    PrefixNormalEquiv w.prefixNormalForm w :=
  ⟨prefixNormalForm_length w, fun k hk ↦ maxOnes_prefixNormalForm w (by simpa using hk)⟩

/-- Uniqueness of the prefix-normal representative in each equivalence class. -/
theorem eq_prefixNormalForm_of_isPrefixNormal {u w : List (Fin 2)}
    (hu : u.IsPrefixNormal) (heq : PrefixNormalEquiv u w) :
    u = w.prefixNormalForm :=
  eq_of_isPrefixNormal_of_prefixNormalEquiv hu (isPrefixNormal_prefixNormalForm w)
    (prefixNormalEquiv_trans heq (prefixNormalEquiv_symm (prefixNormalEquiv_prefixNormalForm w)))

/-- Canonical suffix-normal representative of the class of `w`, defined as the reversal of
`w.prefixNormalForm`. -/
@[expose] def suffixNormalForm (w : List (Fin 2)) : List (Fin 2) :=
  w.prefixNormalForm.reverse

lemma suffixNormalForm_def (w : List (Fin 2)) :
    suffixNormalForm w = w.prefixNormalForm.reverse := rfl

/-- The canonical suffix-normal form has the same length as `w`. -/
@[simp] theorem suffixNormalForm_length (w : List (Fin 2)) :
    w.suffixNormalForm.length = w.length := by
  simp [suffixNormalForm_def]

/-- `suffixNormalForm w` is always suffix normal. -/
theorem isSuffixNormal_suffixNormalForm (w : List (Fin 2)) :
    w.suffixNormalForm.IsSuffixNormal := by
  rw [suffixNormalForm_def, isSuffixNormal_reverse_iff]
  exact isPrefixNormal_prefixNormalForm w

/-- `suffixNormalForm w` is always prefix-normal equivalent to `w`. -/
theorem prefixNormalEquiv_suffixNormalForm (w : List (Fin 2)) :
    PrefixNormalEquiv w.suffixNormalForm w :=
  prefixNormalEquiv_trans (prefixNormalEquiv_reverse w.prefixNormalForm)
    (prefixNormalEquiv_prefixNormalForm w)

/-- Uniqueness of the suffix-normal representative in each equivalence class. -/
theorem eq_suffixNormalForm_of_isSuffixNormal {u w : List (Fin 2)}
    (hu : u.IsSuffixNormal) (heq : PrefixNormalEquiv u w) :
    u = w.suffixNormalForm :=
  eq_of_isSuffixNormal_of_prefixNormalEquiv hu (isSuffixNormal_suffixNormalForm w)
    (prefixNormalEquiv_trans heq (prefixNormalEquiv_symm (prefixNormalEquiv_suffixNormalForm w)))

/-- Positive witness: `110101` is prefix normal. -/
theorem isPrefixNormal_witness_pos : IsPrefixNormal [1, 1, 0, 1, 0, 1] := by
  decide

/-- Negative witness: `101101` is not prefix normal. -/
theorem not_isPrefixNormal_witness_neg : ¬ IsPrefixNormal [1, 0, 1, 1, 0, 1] := by
  decide

/-- Positive witness: `[0, 0, 1, 1]` is suffix normal. -/
theorem isSuffixNormal_witness_pos : IsSuffixNormal [0, 0, 1, 1] := by
  decide

/-- Equivalence witness: `[1, 0, 1, 1, 0, 1]` and `[1, 1, 0, 1, 0, 1]` are prefix-normal
equivalent. -/
theorem prefixNormalEquiv_witness :
    PrefixNormalEquiv [1, 0, 1, 1, 0, 1] [1, 1, 0, 1, 0, 1] := by
  decide

end BinaryPrefixNormal

end List
